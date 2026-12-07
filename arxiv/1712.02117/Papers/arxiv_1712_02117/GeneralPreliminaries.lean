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

public import Mathlib.Algebra.Lie.Basic
public import Papers.arxiv_1712_02117.GeneralJetCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Arbitrary-Dimension Lie–Bäcklund Prolongations, Theorem 1.2, and Repaired Theorem 1.1

This module completes the arbitrary-dimension, arbitrary-system Section 1 formalization of
Bashingwa–Kara (`arXiv:1712.02117v1`, `main.tex`, lines 195–207) on top of
`GeneralJetCalculus.lean`, under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

- **Definition 1.1 (`main.tex:157-159`) & Lie–Bäcklund prolongations, Theorem 1.2 & Repaired
  Theorem 1.1** (`main.tex:195-207`): `evolLB`, `IsGenRecursionOp` (general nonlinear systems),
  `isGenEvolSymm_iff_isGenSymmetryLB`, `isGenLinearRecursionOp_iff_isGenRecursionOp`,
  `GenLieBacklundOp`, `genProlongChar`, `genProlongCoeffLB`, `genProlongCoeffLB_single`,
  `genProlongCoeffLB_add_single`, `genProlongDerivLB`, `genTotalDeriv_genProlongDerivLB`,
  `genProlongDerivLB_bracket`, `IsGenSymmetryLB`, `genTransformFlux`, `genAssocAction`,
  `theorem_1_2_general_iff`, `theorem_1_2_general` (Theorem 1.2), `genAssocAction_commutator`,
  `theorem_1_1_repaired_general`, and `theorem_1_1_repaired_mod_trivial_general` (repaired
  Theorem 1.1).
- **Bridges to `(3+1)`-D heat equation & non-vacuity benchmarks**: `fullToGenEquiv`,
  `fullToGenPoly`, `heatGenLinDiffOp`, `proposition_1_1_heat_bridge`,
  `theorem_1_2_heat_bridge`, `proposition_1_1_general_nonvacuity_1d_heat`, and
  `theorem_1_2_general_nonvacuity_1d_heat`.

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 1: Definition 1.1 (`main.tex:157-159`), Theorem 1.1
  (`main.tex:195`) and Theorem 1.2 (`main.tex:197-207`), plus bridges to the `(3+1)`-D
  diffusion-equation specializations in `WeylCalculus.lean`, `JetCalculus.lean`,
  `RecursionOperators.lean`, and `ConservationLawsFoundations.lean`.

## Formalization notes

- Theorem 1.1 (`main.tex:195`) is formalized in its repaired Kara–Mahomed invariance-preservation
  form (`theorem_1_1_repaired_general`, `theorem_1_1_repaired_mod_trivial_general`), matching the
  counterexamples in `Errata.lean`.
- Together with `GeneralJetCalculus.lean`, Proposition 1.1 and Theorem 1.2 hold in arbitrary
  dimension `n` and arbitrary number `m` of dependent variables for arbitrary differential equation
  systems `Δ(x, u_{(α)}) = 0`.
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

open scoped ContDiff Matrix

/-! ### 4. General Lie–Bäcklund Prolongation, Theorem 1.2, and Repaired Theorem 1.1 -/

/-- Formal Lie–Bäcklund operator `X = ∑ i, ξ^i ∂_{x_i} + ∑ a, η^a ∂_{u^a} + ...` on `n`
independent and `m` dependent variables (`main.tex`, Theorem 1.2, lines 197–207). -/
@[ext]
structure GenLieBacklundOp (n m : ℕ) where
  /-- Base-coordinate differential polynomial coefficients `ξ^0, ..., ξ^{n-1}`. -/
  ξ : Fin n → GenJetPoly n m
  /-- Dependent-variable differential polynomial coefficients `η^0, ..., η^{m-1}`. -/
  η : Fin m → GenJetPoly n m

namespace GenLieBacklundOp

instance {n m : ℕ} : Zero (GenLieBacklundOp n m) := ⟨⟨0, 0⟩⟩
instance {n m : ℕ} : Add (GenLieBacklundOp n m) := ⟨fun X Y ↦ ⟨X.ξ + Y.ξ, X.η + Y.η⟩⟩
instance {n m : ℕ} : Neg (GenLieBacklundOp n m) := ⟨fun X ↦ ⟨-X.ξ, -X.η⟩⟩
instance {n m : ℕ} : Sub (GenLieBacklundOp n m) := ⟨fun X Y ↦ ⟨X.ξ - Y.ξ, X.η - Y.η⟩⟩
instance {n m : ℕ} : SMul ℝ (GenLieBacklundOp n m) := ⟨fun c X ↦ ⟨c • X.ξ, c • X.η⟩⟩

@[simp] theorem zero_ξ {n m : ℕ} (i : Fin n) : (0 : GenLieBacklundOp n m).ξ i = 0 := rfl
@[simp] theorem zero_η {n m : ℕ} (a : Fin m) : (0 : GenLieBacklundOp n m).η a = 0 := rfl
@[simp] theorem add_ξ {n m : ℕ} (X Y : GenLieBacklundOp n m) (i : Fin n) :
    (X + Y).ξ i = X.ξ i + Y.ξ i := rfl
@[simp] theorem add_η {n m : ℕ} (X Y : GenLieBacklundOp n m) (a : Fin m) :
    (X + Y).η a = X.η a + Y.η a := rfl
@[simp] theorem smul_ξ {n m : ℕ} (c : ℝ) (X : GenLieBacklundOp n m) (i : Fin n) :
    (c • X).ξ i = c • X.ξ i := rfl
@[simp] theorem smul_η {n m : ℕ} (c : ℝ) (X : GenLieBacklundOp n m) (a : Fin m) :
    (c • X).η a = c • X.η a := rfl

instance {n m : ℕ} : AddCommGroup (GenLieBacklundOp n m) where
  add_assoc _ _ _ :=
    GenLieBacklundOp.ext (funext fun _ ↦ add_assoc ..) (funext fun _ ↦ add_assoc ..)
  zero_add _ := GenLieBacklundOp.ext (funext fun _ ↦ zero_add _) (funext fun _ ↦ zero_add _)
  add_zero _ := GenLieBacklundOp.ext (funext fun _ ↦ add_zero _) (funext fun _ ↦ add_zero _)
  neg_add_cancel _ := GenLieBacklundOp.ext (funext fun _ ↦ neg_add_cancel _)
    (funext fun _ ↦ neg_add_cancel _)
  add_comm _ _ := GenLieBacklundOp.ext (funext fun _ ↦ add_comm ..) (funext fun _ ↦ add_comm ..)
  sub_eq_add_neg _ _ := GenLieBacklundOp.ext (funext fun _ ↦ sub_eq_add_neg ..)
    (funext fun _ ↦ sub_eq_add_neg ..)
  nsmul := nsmulRec
  zsmul := zsmulRec

instance {n m : ℕ} : Module ℝ (GenLieBacklundOp n m) where
  one_smul x :=
    GenLieBacklundOp.ext (funext fun _ ↦ one_smul ℝ (x.ξ _)) (funext fun _ ↦ one_smul ℝ (x.η _))
  mul_smul c₁ c₂ x :=
    GenLieBacklundOp.ext (funext fun _ ↦ mul_smul c₁ c₂ (x.ξ _))
      (funext fun _ ↦ mul_smul c₁ c₂ (x.η _))
  smul_zero c := GenLieBacklundOp.ext (funext fun _ ↦ smul_zero c) (funext fun _ ↦ smul_zero c)
  smul_add c _ _ :=
    GenLieBacklundOp.ext (funext fun _ ↦ smul_add c _ _) (funext fun _ ↦ smul_add c _ _)
  add_smul c₁ c₂ _ :=
    GenLieBacklundOp.ext (funext fun _ ↦ add_smul c₁ c₂ _) (funext fun _ ↦ add_smul c₁ c₂ _)
  zero_smul _ :=
    GenLieBacklundOp.ext (funext fun _ ↦ zero_smul ℝ _) (funext fun _ ↦ zero_smul ℝ _)

end GenLieBacklundOp

/-- Evolutionary characteristic `Q^a_X = η^a - ∑ j, ξ^j u^a_j` of `X : GenLieBacklundOp n m`. -/
def genProlongChar {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m) : GenJetPoly n m :=
  X.η a - ∑ j : Fin n, X.ξ j * genJetU1 a j

theorem genProlongChar_eq {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m) :
    genProlongChar X a = X.η a - ∑ j : Fin n, X.ξ j * genJetU1 a j := by
  rfl

/-- Arbitrary-order prolongation coefficient `ζ^a_α = D^α(Q^a_X) + ∑ j, ξ^j u^a_{α + e_j}`. -/
def genProlongCoeffLB {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m)
    (α : Fin n → ℕ) : GenJetPoly n m :=
  genTotalIter α (genProlongChar X a) +
    ∑ j : Fin n, X.ξ j * MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single j 1))

theorem genProlongCoeffLB_def {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m) (α : Fin n → ℕ) :
    genProlongCoeffLB X a α =
      genTotalIter α (genProlongChar X a) +
        ∑ j : Fin n, X.ξ j * MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single j 1)) := by
  rfl

@[simp]
theorem genProlongCoeffLB_zero {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m) :
    genProlongCoeffLB X a 0 = X.η a := by
  simp [genProlongCoeffLB, genProlongChar, genJetU1_def]

/-- General prolongation recursion formula (`main.tex:201`):
`ζ^a_{α + e_i} = D_i(ζ^a_α) - ∑ j, u^a_{α + e_j} D_i(ξ^j)`. -/
theorem genProlongCoeffLB_add_single {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m)
    (α : Fin n → ℕ) (i : Fin n) :
    genProlongCoeffLB X a (α + Pi.single i 1) =
      genTotalDeriv i (genProlongCoeffLB X a α) -
        ∑ j : Fin n, MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single j 1)) *
          genTotalDeriv i (X.ξ j) := by
  simp only [genProlongCoeffLB, map_add, map_sum, Derivation.leibniz, smul_eq_mul,
    genTotalDeriv_genTotalIter, genTotalDeriv_uDeriv]
  have hcomm (j : Fin n) :
      α + Pi.single i 1 + Pi.single j 1 = α + Pi.single j 1 + Pi.single i 1 :=
    add_right_comm α (Pi.single i 1) (Pi.single j 1)
  have hsum : (∑ x : Fin n,
      (X.ξ x * MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single x 1 + Pi.single i 1)) +
        MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single x 1)) * genTotalDeriv i (X.ξ x))) =
      ∑ x : Fin n,
          X.ξ x * MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single i 1 + Pi.single x 1)) +
      ∑ x : Fin n,
          MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single x 1)) * genTotalDeriv i (X.ξ x) := by
    simp only [hcomm, Finset.sum_add_distrib]
  rw [hsum]
  ring

/-- First-order prolongation formula (`main.tex:200`):
`ζ^a_i = D_i(η^a) - ∑ j, u^a_j D_i(ξ^j)`. -/
theorem genProlongCoeffLB_single {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m) (i : Fin n) :
    genProlongCoeffLB X a (Pi.single i 1) =
      genTotalDeriv i (X.η a) - ∑ j : Fin n, genJetU1 a j * genTotalDeriv i (X.ξ j) := by
  simpa [genJetU1_def] using genProlongCoeffLB_add_single X a 0 i

@[simp]
theorem genProlongCoeffLB_zero_op {n m : ℕ} (a : Fin m) (α : Fin n → ℕ) :
    genProlongCoeffLB (0 : GenLieBacklundOp n m) a α = 0 := by
  simp [genProlongCoeffLB, genProlongChar]

@[simp]
theorem genProlongCoeffLB_add_op {n m : ℕ} (X Y : GenLieBacklundOp n m) (a : Fin m)
    (α : Fin n → ℕ) :
    genProlongCoeffLB (X + Y) a α =
      genProlongCoeffLB X a α + genProlongCoeffLB Y a α := by
  simp only [genProlongCoeffLB, genProlongChar, GenLieBacklundOp.add_ξ, GenLieBacklundOp.add_η,
    add_mul, Finset.sum_add_distrib]
  rw [show X.η a + Y.η a -
      (∑ j : Fin n, X.ξ j * genJetU1 a j + ∑ j : Fin n, Y.ξ j * genJetU1 a j) =
      (X.η a - ∑ j : Fin n, X.ξ j * genJetU1 a j) +
      (Y.η a - ∑ j : Fin n, Y.ξ j * genJetU1 a j) by ring, genTotalIter_add]
  ring

@[simp]
theorem genProlongCoeffLB_smul_op {n m : ℕ} (c : ℝ) (X : GenLieBacklundOp n m) (a : Fin m)
    (α : Fin n → ℕ) :
    genProlongCoeffLB (c • X) a α = c • genProlongCoeffLB X a α := by
  simp only [genProlongCoeffLB, genProlongChar, GenLieBacklundOp.smul_ξ, GenLieBacklundOp.smul_η,
    smul_mul_assoc, ← Finset.smul_sum, ← smul_sub, genTotalIter_smul, smul_add]

/-- Infinite prolongation of `X : GenLieBacklundOp n m` as an `ℝ`-derivation on
`GenJetPoly n m`. -/
def genProlongDerivLB {n m : ℕ} (X : GenLieBacklundOp n m) :
    Derivation ℝ (GenJetPoly n m) (GenJetPoly n m) :=
  MvPolynomial.mkDerivation ℝ fun v ↦
    match v with
    | GenJetVar.base i => X.ξ i
    | GenJetVar.uDeriv a α => genProlongCoeffLB X a α

@[simp]
theorem genProlongDerivLB_base {n m : ℕ} (X : GenLieBacklundOp n m) (i : Fin n) :
    genProlongDerivLB X (MvPolynomial.X (GenJetVar.base i)) = X.ξ i := by
  simp [genProlongDerivLB]

@[simp]
theorem genProlongDerivLB_uDeriv {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m)
    (α : Fin n → ℕ) :
    genProlongDerivLB X (MvPolynomial.X (GenJetVar.uDeriv a α)) = genProlongCoeffLB X a α := by
  simp [genProlongDerivLB]

@[simp]
theorem genProlongDerivLB_jetU0 {n m : ℕ} (X : GenLieBacklundOp n m) (a : Fin m) :
    genProlongDerivLB X (genJetU0 a) = X.η a := by
  rw [genJetU0_def, genProlongDerivLB_uDeriv, genProlongCoeffLB_zero]

theorem genProlongDerivLB_zero_op {n m : ℕ} :
    genProlongDerivLB (0 : GenLieBacklundOp n m) = 0 := by
  ext v; cases v <;> simp

theorem genProlongDerivLB_add_op {n m : ℕ} (X Y : GenLieBacklundOp n m) :
    genProlongDerivLB (X + Y) = genProlongDerivLB X + genProlongDerivLB Y := by
  ext v; cases v <;> simp

theorem genProlongDerivLB_smul_op {n m : ℕ} (c : ℝ) (X : GenLieBacklundOp n m) :
    genProlongDerivLB (c • X) = c • genProlongDerivLB X := by
  ext v; cases v <;> simp

@[simp]
theorem genProlongDerivLB_smul_apply {n m : ℕ} (c : ℝ) (X : GenLieBacklundOp n m)
    (F : GenJetPoly n m) :
    genProlongDerivLB (c • X) F = c • genProlongDerivLB X F := by
  rw [genProlongDerivLB_smul_op]; rfl

/-- Fundamental commutator identity in arbitrary dimension and dependent variables:
`D_i(X(F)) = X(D_i(F)) + ∑ k, D_i(ξ^k) D_k(F)`. -/
theorem genTotalDeriv_genProlongDerivLB {n m : ℕ} (X : GenLieBacklundOp n m) (i : Fin n)
    (F : GenJetPoly n m) :
    genTotalDeriv i (genProlongDerivLB X F) = genProlongDerivLB X (genTotalDeriv i F) +
      ∑ k : Fin n, genTotalDeriv i (X.ξ k) * genTotalDeriv k F := by
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp only [map_add, hP, hQ, mul_add, Finset.sum_add_distrib]; ring
  | mul_X P v hP =>
    cases v with
    | base j =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, genProlongDerivLB_base,
        genTotalDeriv_base, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      have hite : (∑ k : Fin n, genTotalDeriv i (X.ξ k) *
          (P * (if j = k then (1 : GenJetPoly n m) else 0))) =
          genTotalDeriv i (X.ξ j) * P := by
        rw [Finset.sum_eq_single j]
        · simp [mul_comm]
        · intro b _ hbj; simp [Ne.symm hbj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      have hid (c : Prop) [Decidable c] :
          genProlongDerivLB X (if c then (1 : GenJetPoly n m) else 0) = 0 := by
        split_ifs <;> simp
      have hsum_b : (∑ k : Fin n, MvPolynomial.X (GenJetVar.base j) *
          (genTotalDeriv i (X.ξ k) * genTotalDeriv k P)) =
          ∑ k : Fin n, genTotalDeriv i (X.ξ k) *
            (MvPolynomial.X (GenJetVar.base j) * genTotalDeriv k P) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hite, hid, hsum_b]
      by_cases hij : j = i
      · subst hij; simp; ring
      · simp [hij]; ring
    | uDeriv a α =>
      simp only [Derivation.leibniz, smul_eq_mul, map_add, hP, genProlongDerivLB_uDeriv,
        genTotalDeriv_uDeriv, genProlongCoeffLB_add_single, mul_add, mul_sub,
        Finset.sum_add_distrib]
      have hcomm : (∑ k : Fin n, genTotalDeriv i (X.ξ k) *
          (P * MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single k 1)))) =
          ∑ j : Fin n, P * (MvPolynomial.X (GenJetVar.uDeriv a (α + Pi.single j 1)) *
            genTotalDeriv i (X.ξ j)) := Finset.sum_congr rfl fun _ _ ↦ by ring
      have hcomm2 : (∑ k : Fin n, MvPolynomial.X (GenJetVar.uDeriv a α) *
          (genTotalDeriv i (X.ξ k) * genTotalDeriv k P)) =
          ∑ k : Fin n, genTotalDeriv i (X.ξ k) *
            (MvPolynomial.X (GenJetVar.uDeriv a α) * genTotalDeriv k P) :=
        Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hcomm]; simp only [Finset.mul_sum]; rw [hcomm2]; ring

instance {n m : ℕ} : Bracket (GenLieBacklundOp n m) (GenLieBacklundOp n m) where
  bracket X Y :=
    { ξ := fun i ↦ genProlongDerivLB X (Y.ξ i) - genProlongDerivLB Y (X.ξ i)
      η := fun a ↦ genProlongDerivLB X (Y.η a) - genProlongDerivLB Y (X.η a) }

@[simp] theorem GenLieBacklundOp.bracket_ξ {n m : ℕ} (X Y : GenLieBacklundOp n m) (i : Fin n) :
    ⁅X, Y⁆.ξ i = genProlongDerivLB X (Y.ξ i) - genProlongDerivLB Y (X.ξ i) := rfl
@[simp] theorem GenLieBacklundOp.bracket_η {n m : ℕ} (X Y : GenLieBacklundOp n m) (a : Fin m) :
    ⁅X, Y⁆.η a = genProlongDerivLB X (Y.η a) - genProlongDerivLB Y (X.η a) := rfl

private theorem genTotalDeriv_comp_genProlongDerivLB {n m : ℕ} (A B : GenLieBacklundOp n m)
    (i : Fin n) (F : GenJetPoly n m) :
    genTotalDeriv i (genProlongDerivLB A (genProlongDerivLB B F)) -
        genProlongDerivLB A (genProlongDerivLB B (genTotalDeriv i F)) =
      ∑ k : Fin n, genTotalDeriv i (genProlongDerivLB A (B.ξ k)) * genTotalDeriv k F +
      ∑ k : Fin n, genTotalDeriv i (A.ξ k) * genTotalDeriv k (genProlongDerivLB B F) -
      ∑ k : Fin n, ∑ m' : Fin n, genTotalDeriv i (A.ξ m') * genTotalDeriv m' (B.ξ k) *
        genTotalDeriv k F +
      ∑ k : Fin n, genTotalDeriv i (B.ξ k) * genProlongDerivLB A (genTotalDeriv k F) := by
  have h1 := genTotalDeriv_genProlongDerivLB A i (genProlongDerivLB B F)
  have h2 := genTotalDeriv_genProlongDerivLB B i F
  have hξ (k : Fin n) : genProlongDerivLB A (genTotalDeriv i (B.ξ k)) =
      genTotalDeriv i (genProlongDerivLB A (B.ξ k)) -
        ∑ m' : Fin n, genTotalDeriv i (A.ξ m') * genTotalDeriv m' (B.ξ k) :=
    eq_sub_of_add_eq (genTotalDeriv_genProlongDerivLB A i (B.ξ k)).symm
  rw [h1, h2, map_add, map_sum]; simp only [Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib]
  have hsum : (∑ k : Fin n, genTotalDeriv k F * genProlongDerivLB A (genTotalDeriv i (B.ξ k))) =
      ∑ k : Fin n, (genTotalDeriv i (genProlongDerivLB A (B.ξ k)) * genTotalDeriv k F -
        ∑ m' : Fin n, genTotalDeriv i (A.ξ m') * genTotalDeriv m' (B.ξ k) *
          genTotalDeriv k F) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [hξ k, mul_comm (genTotalDeriv k F), sub_mul, Finset.sum_mul]
  rw [hsum, Finset.sum_sub_distrib]; ring

private theorem genTotalDeriv_commutator_genProlongDerivLB {n m : ℕ}
    (X Y : GenLieBacklundOp n m) (i : Fin n) (F : GenJetPoly n m) :
    genTotalDeriv i (⁅genProlongDerivLB X, genProlongDerivLB Y⁆ F) =
      ⁅genProlongDerivLB X, genProlongDerivLB Y⁆ (genTotalDeriv i F) +
        ∑ k : Fin n, genTotalDeriv i (⁅X, Y⁆.ξ k) * genTotalDeriv k F := by
  have hswap (A B : GenLieBacklundOp n m) :
      (∑ k : Fin n, genTotalDeriv i (A.ξ k) * genTotalDeriv k (genProlongDerivLB B F) -
        ∑ k : Fin n, ∑ m' : Fin n, genTotalDeriv i (A.ξ m') * genTotalDeriv m' (B.ξ k) *
          genTotalDeriv k F) =
      ∑ k : Fin n, genTotalDeriv i (A.ξ k) * genProlongDerivLB B (genTotalDeriv k F) := by
    have hd : (∑ k : Fin n, genTotalDeriv i (A.ξ k) * genTotalDeriv k (genProlongDerivLB B F)) =
        ∑ k : Fin n, genTotalDeriv i (A.ξ k) * genProlongDerivLB B (genTotalDeriv k F) +
          ∑ k : Fin n, ∑ m' : Fin n, genTotalDeriv i (A.ξ k) *
            (genTotalDeriv k (B.ξ m') * genTotalDeriv m' F) := by
      simp_rw [genTotalDeriv_genProlongDerivLB B _ F, mul_add, Finset.mul_sum,
        Finset.sum_add_distrib]
    have hflip : (∑ k : Fin n, ∑ m' : Fin n, genTotalDeriv i (A.ξ k) *
          (genTotalDeriv k (B.ξ m') * genTotalDeriv m' F)) =
        ∑ k : Fin n, ∑ m' : Fin n, genTotalDeriv i (A.ξ m') * genTotalDeriv m' (B.ξ k) *
          genTotalDeriv k F := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun m' _ ↦ by ring
    rw [hd, hflip]; ring
  have hXY := genTotalDeriv_comp_genProlongDerivLB X Y i F
  have hYX := genTotalDeriv_comp_genProlongDerivLB Y X i F
  have h1 := hswap X Y; have h2 := hswap Y X
  simp only [Derivation.commutator_apply, map_sub, GenLieBacklundOp.bracket_ξ, sub_mul,
    Finset.sum_sub_distrib]
  linear_combination hXY - hYX + h1 - h2

private theorem fin_idx_zero {n : ℕ} {β : Fin n → ℕ} (h : (∑ k : Fin n, β k) = 0) : β = 0 :=
  funext fun k ↦ Nat.eq_zero_of_le_zero (h ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ k))

private theorem fin_idx_decomp {n : ℕ} {β : Fin n → ℕ} {d : ℕ} (h : (∑ k : Fin n, β k) = d + 1) :
    ∃ (i : Fin n) (γ : Fin n → ℕ), β = γ + Pi.single i 1 ∧ (∑ k : Fin n, γ k) = d := by
  have hne : ∃ i : Fin n, β i ≠ 0 := by
    by_contra hc; push Not at hc; simp [hc] at h
  rcases hne with ⟨i, hi⟩
  refine ⟨i, fun k ↦ if k = i then β k - 1 else β k, funext fun k ↦ ?_, ?_⟩
  · by_cases hk : k = i
    · subst hk; simp; omega
    · simp [hk]
  · have hsum : (∑ k : Fin n, if k = i then β k - 1 else β k) + 1 = ∑ k : Fin n, β k := by
      have hi1 : β i = (β i - 1) + 1 := by omega
      rw [← Finset.add_sum_erase Finset.univ
          (fun k ↦ if k = i then β k - 1 else β k) (Finset.mem_univ i),
        ← Finset.add_sum_erase Finset.univ β (Finset.mem_univ i)]
      have hite : (if i = i then β i - 1 else β i) = β i - 1 := by simp
      have hrest : (∑ x ∈ Finset.univ.erase i, if x = i then β x - 1 else β x) =
          ∑ x ∈ Finset.univ.erase i, β x :=
        Finset.sum_congr rfl fun x hx ↦ by simp [Finset.ne_of_mem_erase hx]
      rw [hite, hrest]; omega
    dsimp only
    omega

/-- `genProlongDerivLB` preserves the Lie bracket in arbitrary dimension and dependent variables. -/
theorem genProlongDerivLB_bracket {n m : ℕ} (X Y : GenLieBacklundOp n m) (F : GenJetPoly n m) :
    genProlongDerivLB ⁅X, Y⁆ F =
      genProlongDerivLB X (genProlongDerivLB Y F) -
        genProlongDerivLB Y (genProlongDerivLB X F) := by
  have hder : genProlongDerivLB ⁅X, Y⁆ = ⁅genProlongDerivLB X, genProlongDerivLB Y⁆ := by
    refine MvPolynomial.derivation_ext fun v ↦ ?_; cases v with
    | base i => simp [Derivation.commutator_apply]
    | uDeriv a α =>
      have hcomm (d : ℕ) : ∀ β : Fin n → ℕ, (∑ k : Fin n, β k) = d →
          genProlongDerivLB ⁅X, Y⁆ (MvPolynomial.X (GenJetVar.uDeriv a β)) =
            ⁅genProlongDerivLB X, genProlongDerivLB Y⁆
              (MvPolynomial.X (GenJetVar.uDeriv a β)) := by
        induction d with
        | zero => intro β hβ; rw [fin_idx_zero hβ]; simp [Derivation.commutator_apply]
        | succ d ih =>
          intro β hβ; rcases fin_idx_decomp hβ with ⟨i, γ, hβγ, hγ⟩
          let uγ : GenJetPoly n m := MvPolynomial.X (GenJetVar.uDeriv a γ)
          have hL := genTotalDeriv_genProlongDerivLB ⁅X, Y⁆ i uγ
          have hC := genTotalDeriv_commutator_genProlongDerivLB X Y i uγ
          have heq : genProlongDerivLB ⁅X, Y⁆ (genTotalDeriv i uγ) =
              ⁅genProlongDerivLB X, genProlongDerivLB Y⁆ (genTotalDeriv i uγ) := by
            linear_combination -hL + hC + congrArg (genTotalDeriv i) (ih γ hγ)
          simpa [uγ, hβγ, genTotalDeriv_uDeriv] using heq
      exact hcomm (∑ k : Fin n, α k) α rfl
  simpa [Derivation.commutator_apply] using
    congrArg (fun d : Derivation ℝ (GenJetPoly n m) _ ↦ d F) hder

theorem genProlongDerivLB_injective {n m : ℕ} :
    Function.Injective (genProlongDerivLB (n := n) (m := m)) := by
  intro X Y h; refine GenLieBacklundOp.ext (funext fun i ↦ ?_) (funext fun a ↦ ?_)
  · simpa using congrArg (fun d : Derivation ℝ (GenJetPoly n m) _ ↦
      d (MvPolynomial.X (GenJetVar.base i))) h
  · simpa using congrArg (fun d : Derivation ℝ (GenJetPoly n m) _ ↦ d (genJetU0 a)) h

instance {n m : ℕ} : LieRing (GenLieBacklundOp n m) where
  lie_add _ _ _ := genProlongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [genProlongDerivLB_add_op, genProlongDerivLB_bracket, map_add]; ring
  add_lie _ _ _ := genProlongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [genProlongDerivLB_add_op, genProlongDerivLB_bracket, map_add]; ring
  lie_self _ := genProlongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [genProlongDerivLB_zero_op, genProlongDerivLB_bracket]
  leibniz_lie _ _ _ := genProlongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    simp [genProlongDerivLB_add_op, genProlongDerivLB_bracket, map_sub]; ring

instance {n m : ℕ} : LieAlgebra ℝ (GenLieBacklundOp n m) where
  lie_smul c X Y := genProlongDerivLB_injective <| DFunLike.ext _ _ fun F ↦ by
    rw [genProlongDerivLB_bracket, genProlongDerivLB_smul_apply c ⁅X, Y⁆ F,
      genProlongDerivLB_bracket, genProlongDerivLB_smul_apply c Y F,
      genProlongDerivLB_smul_apply c Y (genProlongDerivLB X F),
      Derivation.map_smul, smul_sub]

/-- General Lie–Bäcklund symmetry condition for an arbitrary system `Δ = 0`:
`X(δ) ∈ genDiffIdeal Δ` for every `δ ∈ Δ` (`main.tex`, Theorem 1.2, line 203). -/
@[expose] def IsGenSymmetryLB {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (X : GenLieBacklundOp n m) : Prop :=
  ∀ δ ∈ Δ, genProlongDerivLB X δ ∈ genDiffIdeal Δ

theorem isGenSymmetryLB_iff {n m : ℕ} (Δ : Set (GenJetPoly n m)) (X : GenLieBacklundOp n m) :
    IsGenSymmetryLB Δ X ↔ ∀ δ ∈ Δ, genProlongDerivLB X δ ∈ genDiffIdeal Δ :=
  Iff.rfl

theorem genProlongDerivLB_mem_genDiffIdeal {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {X : GenLieBacklundOp n m} (hX : IsGenSymmetryLB Δ X) {P : GenJetPoly n m}
    (hP : P ∈ genDiffIdeal Δ) : genProlongDerivLB X P ∈ genDiffIdeal Δ := by
  refine genDiffIdeal_induction ?_ (by simp)
    (fun A B hA hB ↦ by rw [map_add]; exact Ideal.add_mem _ hA hB)
    (fun A B hBmem hB ↦ ?_) hP
  · intro δ hδ α
    have aux (d : ℕ) : ∀ β : Fin n → ℕ, (∑ k : Fin n, β k) = d →
        genProlongDerivLB X (genTotalIter β δ) ∈ genDiffIdeal Δ := by
      induction d with
      | zero =>
        intro β hβ
        rw [fin_idx_zero hβ, genTotalIter_zero]
        exact hX δ hδ
      | succ d ih =>
        intro β hβ
        rcases fin_idx_decomp hβ with ⟨i, γ, rfl, hγ⟩
        rw [← genTotalDeriv_genTotalIter]
        have hcom := genTotalDeriv_genProlongDerivLB X i (genTotalIter γ δ)
        have hmem : genProlongDerivLB X (genTotalDeriv i (genTotalIter γ δ)) =
            genTotalDeriv i (genProlongDerivLB X (genTotalIter γ δ)) -
              ∑ k : Fin n, genTotalDeriv i (X.ξ k) * genTotalDeriv k (genTotalIter γ δ) :=
          eq_sub_of_add_eq hcom.symm
        rw [hmem]
        exact Ideal.sub_mem _ (genTotalDeriv_mem_genDiffIdeal (ih γ hγ) i)
          (Submodule.sum_mem _ fun k _ ↦ Ideal.mul_mem_left _ _
            (genTotalDeriv_mem_genDiffIdeal
              (genTotalIter_mem_genDiffIdeal (subset_genDiffIdeal hδ) γ) k))
    exact aux (∑ k : Fin n, α k) α rfl
  · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hB) (Ideal.mul_mem_right _ _ hBmem)

/-- Evolutionary Lie–Bäcklund vector field `V_Q = ⟨0, Q⟩` (`ξ = 0`, `η = Q`) for an arbitrary
differential equation system `Δ(x, u_{(α)}) = 0` (`main.tex:157-159`). -/
@[expose] def evolLB {n m : ℕ} (Q : Fin m → GenJetPoly n m) : GenLieBacklundOp n m :=
  ⟨0, Q⟩

@[simp] theorem evolLB_ξ {n m : ℕ} (Q : Fin m → GenJetPoly n m) (i : Fin n) :
    (evolLB Q).ξ i = 0 := by rfl

@[simp] theorem evolLB_η {n m : ℕ} (Q : Fin m → GenJetPoly n m) (a : Fin m) :
    (evolLB Q).η a = Q a := by rfl

/-- **Definition 1.1** (`main.tex:157-159`, general nonlinear system): a linear operator `R` on
`m`-tuples of differential functions is a recursion operator for an arbitrary system
`Δ(x, u_{(α)}) = 0` (`Δ : Set (GenJetPoly n m)`) when whenever `V_Q` is an evolutionary symmetry
of `Δ`, so is `V_{R Q}`. -/
@[expose] def IsGenRecursionOp {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (R : (Fin m → GenJetPoly n m) →ₗ[ℝ] (Fin m → GenJetPoly n m)) : Prop :=
  ∀ Q : Fin m → GenJetPoly n m,
    IsGenSymmetryLB Δ (evolLB Q) → IsGenSymmetryLB Δ (evolLB (R Q))

theorem isGenRecursionOp_iff {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (R : (Fin m → GenJetPoly n m) →ₗ[ℝ] (Fin m → GenJetPoly n m)) :
    IsGenRecursionOp Δ R ↔
      ∀ Q : Fin m → GenJetPoly n m,
        IsGenSymmetryLB Δ (evolLB Q) → IsGenSymmetryLB Δ (evolLB (R Q)) :=
  Iff.rfl

private theorem genProlongDerivLB_evolLB_liftBase {n m : ℕ} (Q : Fin m → GenJetPoly n m)
    (p : MvPolynomial (Fin n) ℝ) :
    genProlongDerivLB (evolLB Q) (genLiftBase p) = 0 := by
  induction p using MvPolynomial.induction_on with
  | C r => rw [genLiftBase_def]; simp
  | add p q hp hq =>
    rw [genLiftBase_def, map_add, map_add, ← genLiftBase_def, ← genLiftBase_def,
      hp, hq, add_zero]
  | mul_X p i hp =>
    rw [genLiftBase_def, map_mul, MvPolynomial.rename_X, Derivation.leibniz,
      genProlongDerivLB_base, ← genLiftBase_def, hp, smul_zero, add_zero]
    have h0 : (evolLB Q).ξ i = 0 := rfl
    rw [h0, smul_zero]

private theorem genProlongDerivLB_evolLB_uDeriv {n m : ℕ} (Q : Fin m → GenJetPoly n m)
    (a : Fin m) (α : Fin n → ℕ) :
    genProlongDerivLB (evolLB Q) (MvPolynomial.X (GenJetVar.uDeriv a α)) =
      genTotalIter α (Q a) := by
  rw [genProlongDerivLB_uDeriv, genProlongCoeffLB, genProlongChar]
  simp

/-- Evolutionary prolongation of `V_Q` acts on a linear differential equation `ΔOp(u)` as
`ΔOp(Q)`. -/
theorem genProlongDerivLB_evolLB_apply_genJetU0 {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (Q : Fin m → GenJetPoly n m) (r : Fin p) :
    genProlongDerivLB (evolLB Q) (ΔOp.apply genJetU0 r) = ΔOp.apply Q r := by
  simp only [GenLinDiffOp.apply_eq, Finsupp.sum, map_sum, Derivation.leibniz, smul_eq_mul,
    genProlongDerivLB_evolLB_liftBase, mul_zero, zero_add, genTotalIter_uDeriv, genJetU0_def,
    genProlongDerivLB_evolLB_uDeriv, add_zero]

/-- For a linear differential system `ΔOp`, the formal evolutionary symmetry condition
`IsGenEvolSymm ΔOp Q` agrees with `IsGenSymmetryLB ΔOp.system (evolLB Q)`. -/
theorem isGenEvolSymm_iff_isGenSymmetryLB {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (Q : Fin m → GenJetPoly n m) :
    IsGenEvolSymm ΔOp Q ↔ IsGenSymmetryLB ΔOp.system (evolLB Q) := by
  rw [isGenEvolSymm_iff]
  constructor
  · intro hQ δ hδ
    rw [GenLinDiffOp.mem_system_iff] at hδ
    rcases hδ with ⟨r, rfl⟩
    rw [genProlongDerivLB_evolLB_apply_genJetU0]
    exact hQ r
  · intro hQ r
    rw [← genProlongDerivLB_evolLB_apply_genJetU0]
    exact hQ _ (ΔOp.apply_mem_system r)

/-- Bundle `R.apply` for `R : GenLinDiffOp n m m` as an `ℝ`-linear operator on
`Fin m → GenJetPoly n m`. -/
def GenLinDiffOp.applyLM {n m : ℕ} (R : GenLinDiffOp n m m) :
    (Fin m → GenJetPoly n m) →ₗ[ℝ] (Fin m → GenJetPoly n m) where
  toFun := R.apply
  map_add' Q₁ Q₂ := funext fun r ↦ by
    simp only [GenLinDiffOp.apply_eq, Finsupp.sum, Pi.add_apply, genTotalIter_add, mul_add,
      Finset.sum_add_distrib]
  map_smul' c Q := funext fun r ↦ by
    simp only [GenLinDiffOp.apply_eq, Finsupp.sum, Pi.smul_apply, genTotalIter_smul,
      mul_smul_comm, RingHom.id_apply, ← Finset.smul_sum]

@[simp] theorem GenLinDiffOp.applyLM_apply {n m : ℕ} (R : GenLinDiffOp n m m)
    (Q : Fin m → GenJetPoly n m) :
    R.applyLM Q = R.apply Q := by
  rfl

/-- For a linear differential system `ΔOp`, `IsGenLinearRecursionOp ΔOp R` agrees with the
general Definition 1.1 predicate `IsGenRecursionOp ΔOp.system R.applyLM`. -/
theorem isGenLinearRecursionOp_iff_isGenRecursionOp {n m p : ℕ} (ΔOp : GenLinDiffOp n m p)
    (R : GenLinDiffOp n m m) :
    IsGenLinearRecursionOp ΔOp R ↔ IsGenRecursionOp ΔOp.system R.applyLM := by
  rw [isGenLinearRecursionOp_iff]
  constructor
  · intro hR Q hQ
    rw [← isGenEvolSymm_iff_isGenSymmetryLB] at hQ ⊢
    exact hR Q hQ
  · intro hR Q hQ
    rw [isGenEvolSymm_iff_isGenSymmetryLB] at hQ ⊢
    exact hR Q hQ

/-- Infinitesimal conservation-law transformation `Tbar^i = -X(T^i) + (D_j ξ^i) T^j - (D_j ξ^j) T^i`
in arbitrary dimension (`main.tex`, Eq. `(1.3)`, line 190). -/
def genTransformFlux {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m) :
    GenJetFlux n m :=
  fun i ↦ -(genProlongDerivLB X (T i)) +
    ∑ j : Fin n, genTotalDeriv j (X.ξ i) * T j -
    (∑ j : Fin n, genTotalDeriv j (X.ξ j)) * T i

theorem genTransformFlux_apply {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m)
    (i : Fin n) :
    genTransformFlux X T i = -(genProlongDerivLB X (T i)) +
      ∑ j : Fin n, genTotalDeriv j (X.ξ i) * T j -
      (∑ j : Fin n, genTotalDeriv j (X.ξ j)) * T i := by
  rfl

/-- Association operator `genAssocAction X T = -genTransformFlux X T` (`main.tex`, Eq. `(1.4)`,
line 205). -/
def genAssocAction {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m) :
    GenJetFlux n m :=
  -genTransformFlux X T

theorem genAssocAction_apply {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m)
    (i : Fin n) :
    genAssocAction X T i = genProlongDerivLB X (T i) -
      ∑ j : Fin n, genTotalDeriv j (X.ξ i) * T j +
      (∑ j : Fin n, genTotalDeriv j (X.ξ j)) * T i := by
  simp [genAssocAction, genTransformFlux]; ring

@[simp] theorem genAssocAction_zero_left {n m : ℕ} (T : GenJetFlux n m) :
    genAssocAction (0 : GenLieBacklundOp n m) T = 0 :=
  funext fun i ↦ by simp [genAssocAction_apply, genProlongDerivLB_zero_op]

@[simp] theorem genAssocAction_add_left {n m : ℕ} (X Y : GenLieBacklundOp n m)
    (T : GenJetFlux n m) :
    genAssocAction (X + Y) T = genAssocAction X T + genAssocAction Y T :=
  funext fun i ↦ by
    simp only [genAssocAction_apply, Pi.add_apply, genProlongDerivLB_add_op, add_apply,
      GenLieBacklundOp.add_ξ, map_add, add_mul, Finset.sum_add_distrib]
    ring

@[simp] theorem genAssocAction_smul_left {n m : ℕ} (c : ℝ) (X : GenLieBacklundOp n m)
    (T : GenJetFlux n m) :
    genAssocAction (c • X) T = c • genAssocAction X T :=
  funext fun i ↦ by
    simp only [genAssocAction_apply, Pi.smul_apply, genProlongDerivLB_smul_apply,
      GenLieBacklundOp.smul_ξ, Derivation.map_smul, smul_mul_assoc, ← Finset.smul_sum, smul_sub,
      smul_add]

@[simp] theorem genAssocAction_zero_right {n m : ℕ} (X : GenLieBacklundOp n m) :
    genAssocAction X 0 = 0 :=
  funext fun i ↦ by simp [genAssocAction_apply]

@[simp] theorem genAssocAction_add_right {n m : ℕ} (X : GenLieBacklundOp n m)
    (T₁ T₂ : GenJetFlux n m) :
    genAssocAction X (T₁ + T₂) = genAssocAction X T₁ + genAssocAction X T₂ :=
  funext fun i ↦ by
    simp only [genAssocAction_apply, Pi.add_apply, map_add, mul_add, Finset.sum_add_distrib]; ring

@[simp] theorem genAssocAction_smul_right {n m : ℕ} (X : GenLieBacklundOp n m) (c : ℝ)
    (T : GenJetFlux n m) :
    genAssocAction X (c • T) = c • genAssocAction X T :=
  funext fun i ↦ by
    simp only [genAssocAction_apply, Pi.smul_apply, Derivation.map_smul, mul_smul_comm,
      ← Finset.smul_sum, smul_sub, smul_add]

theorem genTotalDiv_genTransformFlux {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m) :
    genTotalDiv (genTransformFlux X T) =
      -(genProlongDerivLB X (genTotalDiv T) +
        (∑ j : Fin n, genTotalDeriv j (X.ξ j)) * genTotalDiv T) := by
  simp only [genTotalDiv_def, genTransformFlux, map_sub, map_neg, map_add, map_sum,
    Derivation.leibniz, smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : ∀ i : Fin n, genTotalDeriv i (genProlongDerivLB X (T i)) =
      genProlongDerivLB X (genTotalDeriv i (T i)) +
        ∑ j : Fin n, genTotalDeriv i (X.ξ j) * genTotalDeriv j (T i) :=
    fun i ↦ genTotalDeriv_genProlongDerivLB X i (T i)
  have hcomm : (∑ i : Fin n, ∑ j : Fin n, genTotalDeriv i (X.ξ j) * genTotalDeriv j (T i)) =
      ∑ i : Fin n, ∑ j : Fin n, genTotalDeriv j (X.ξ i) * genTotalDeriv i (T j) :=
    Finset.sum_comm
  have hdiag : (∑ i : Fin n, ∑ j : Fin n, T j * genTotalDeriv i (genTotalDeriv j (X.ξ i))) =
      ∑ i : Fin n, T i * ∑ j : Fin n, genTotalDeriv i (genTotalDeriv j (X.ξ j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [genTotalDeriv_comm]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [hcomm, hdiag, Finset.mul_sum]
  ring

theorem isGenTrivialFlux_genTransformFlux {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {X : GenLieBacklundOp n m} (hX : IsGenSymmetryLB Δ X) {S : GenJetFlux n m}
    (hS : IsGenTrivialFlux Δ S) : IsGenTrivialFlux Δ (genTransformFlux X S) := by
  rcases (isGenTrivialFlux_iff Δ S).mp hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  rw [isGenNullDivFlux_iff] at hS₂
  rw [isGenDiffIdealFlux_iff] at hS₁
  have htr : genTransformFlux X (S₁ + S₂) =
      genTransformFlux X S₁ + genTransformFlux X S₂ := by
    funext i; simp only [Pi.add_apply, genTransformFlux, map_add, mul_add,
      Finset.sum_add_distrib]; ring
  rw [htr, isGenTrivialFlux_iff]
  refine ⟨genTransformFlux X S₁, genTransformFlux X S₂, rfl, ?_, ?_⟩
  · rw [isGenDiffIdealFlux_iff]
    intro i
    simp only [genTransformFlux]
    exact Ideal.sub_mem _ (Ideal.add_mem _
      (Submodule.neg_mem _ (genProlongDerivLB_mem_genDiffIdeal hX (hS₁ i)))
      (Submodule.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (hS₁ j)))
      (Ideal.mul_mem_left _ _ (hS₁ i))
  · rw [isGenNullDivFlux_iff, genTotalDiv_genTransformFlux, hS₂]
    simp

/-- **Theorem 1.2** (`main.tex:197-207`, general equivalence): for arbitrary `n + 1` independent
variables and `m` dependent variables, invariance of the conserved `n`-form `ω` under the
prolonged flow of a Lie–Bäcklund operator `X` at `(u, x)` holds if and only if
`genEvalJet u x (genAssocAction X T i) = 0` for all `i`, i.e.,
`X(T^i) - (D_j ξ^i) T^j + (D_j ξ^j) T^i = 0`. -/
theorem theorem_1_2_general_iff {n m : ℕ} {T : GenJetFlux (n + 1) m}
    {X : GenLieBacklundOp (n + 1) m} {u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)}
    {x : Fin (n + 1) → ℝ} {Tfam : ℝ → Fin (n + 1) → ℝ}
    (hT0 : Tfam 0 = fun i ↦ genEvalJet u x (T i))
    (hT : ∀ i, HasDerivAt (fun ε ↦ Tfam ε i)
      (genEvalJet u x (genProlongDerivLB X (T i))) 0)
    {J : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hJ0 : J 0 = 1)
    (hJ : ∀ i j, HasDerivAt (fun ε ↦ J ε i j)
      (genEvalJet u x (genTotalDeriv j (X.ξ i))) 0) :
    (∀ v : Fin n → Fin (n + 1) → ℝ,
      deriv (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v) 0 = 0) ↔
      ∀ i, genEvalJet u x (genAssocAction X T i) = 0 := by
  let XT : Fin (n + 1) → ℝ := fun i ↦ genEvalJet u x (genProlongDerivLB X (T i))
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
    Matrix.of fun i j ↦ genEvalJet u x (genTotalDeriv j (X.ξ i))
  have hderiv (v : Fin n → Fin (n + 1) → ℝ) :
      deriv (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v) 0 =
        conservedForm (XT - M.mulVec (fun i ↦ genEvalJet u x (T i)) +
          Matrix.trace M • (fun i ↦ genEvalJet u x (T i))) v :=
    (hasDerivAt_conservedForm_pullback hT0 hT hJ0 hJ v).deriv
  have hvec : (XT - M.mulVec (fun i ↦ genEvalJet u x (T i)) +
      Matrix.trace M • (fun i ↦ genEvalJet u x (T i))) =
      fun i ↦ genEvalJet u x (genAssocAction X T i) := funext fun i ↦ by
    simp [XT, M, genAssocAction_apply, Matrix.mulVec, dotProduct, Matrix.trace,
      Matrix.diag_apply]
  simp_rw [hderiv, hvec]
  constructor
  · intro h
    have h0 : conservedForm (fun i ↦ genEvalJet u x (genAssocAction X T i)) = 0 :=
      AlternatingMap.ext h
    rw [conservedForm_eq_zero_iff] at h0
    exact congrFun h0
  · intro h v
    rw [show (fun i ↦ genEvalJet u x (genAssocAction X T i)) = 0 from funext h,
      conservedForm_zero]
    rfl

/-- **Theorem 1.2** (`main.tex:197-207`) for an arbitrary system `Δ(x, u_{(α)}) = 0`: if `X` is a
Lie–Bäcklund symmetry of `Δ = 0` and the conserved `n`-form `ω` of a conserved vector `T` is
invariant under `X` along a solution `u` of `Δ = 0`, then
`X(T^i) - (D_j ξ^i) T^j + (D_j ξ^j) T^i = 0` at `(u, x)`. -/
theorem theorem_1_2_general {n m : ℕ} {Δ : Set (GenJetPoly (n + 1) m)}
    {T : GenJetFlux (n + 1) m} (_hT_cons : IsGenConservedVec Δ T)
    {X : GenLieBacklundOp (n + 1) m} (_hX : IsGenSymmetryLB Δ X)
    {u : (Fin (n + 1) → ℝ) → (Fin m → ℝ)} (_hu : IsGenSol Δ u) {x : Fin (n + 1) → ℝ}
    {Tfam : ℝ → Fin (n + 1) → ℝ} (hT0 : Tfam 0 = fun i ↦ genEvalJet u x (T i))
    (hT : ∀ i, HasDerivAt (fun ε ↦ Tfam ε i)
      (genEvalJet u x (genProlongDerivLB X (T i))) 0)
    {J : ℝ → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} (hJ0 : J 0 = 1)
    (hJ : ∀ i j, HasDerivAt (fun ε ↦ J ε i j)
      (genEvalJet u x (genTotalDeriv j (X.ξ i))) 0)
    (hinv : ∀ v : Fin n → Fin (n + 1) → ℝ,
      deriv (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v) 0 = 0) :
    ∀ i, genEvalJet u x (genAssocAction X T i) = 0 :=
  (theorem_1_2_general_iff hT0 hT hJ0 hJ).mp hinv

/-- `X` is strictly associated with `T` (`genAssocAction X T = 0`). -/
@[expose] def IsGenAssociatedOp {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m) : Prop :=
  genAssocAction X T = 0

theorem isGenAssociatedOp_iff {n m : ℕ} (X : GenLieBacklundOp n m) (T : GenJetFlux n m) :
    IsGenAssociatedOp X T ↔ genAssocAction X T = 0 :=
  Iff.rfl

/-- `X` is associated with `T` modulo trivial conserved vectors of `Δ = 0`. -/
@[expose] def IsGenAssociatedModTrivial {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (X : GenLieBacklundOp n m) (T : GenJetFlux n m) : Prop :=
  IsGenTrivialFlux Δ (genAssocAction X T)

theorem isGenAssociatedModTrivial_iff {n m : ℕ} (Δ : Set (GenJetPoly n m))
    (X : GenLieBacklundOp n m) (T : GenJetFlux n m) :
    IsGenAssociatedModTrivial Δ X T ↔ IsGenTrivialFlux Δ (genAssocAction X T) :=
  Iff.rfl

private def genAssocSym {n m : ℕ} (A B : GenLieBacklundOp n m) (T : GenJetFlux n m)
    (i : Fin n) : GenJetPoly n m :=
  let divZ (Z : GenLieBacklundOp n m) := ∑ j : Fin n, genTotalDeriv j (Z.ξ j);
  -(∑ j : Fin n, genTotalDeriv j (B.ξ i) * genProlongDerivLB A (T j) +
    ∑ j : Fin n, genTotalDeriv j (A.ξ i) * genProlongDerivLB B (T j)) +
  (divZ B * genProlongDerivLB A (T i) + divZ A * genProlongDerivLB B (T i)) +
  (∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (A.ξ k) * genTotalDeriv k (B.ξ i) * T j +
    ∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (A.ξ i) * genTotalDeriv k (B.ξ j) * T k) -
  (∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (A.ξ k) * genTotalDeriv k (B.ξ j)) * T i -
  (∑ j : Fin n, genTotalDeriv j (A.ξ i) * divZ B * T j +
    ∑ j : Fin n, genTotalDeriv j (B.ξ i) * divZ A * T j) +
  divZ A * divZ B * T i

private theorem genAssocSym_comm {n m : ℕ} (X Y : GenLieBacklundOp n m) (T : GenJetFlux n m)
    (i : Fin n) : genAssocSym X Y T i = genAssocSym Y X T i := by
  have h1 : (∑ j : Fin n, ∑ k : Fin n,
      genTotalDeriv j (X.ξ k) * genTotalDeriv k (Y.ξ i) * T j) =
      ∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (Y.ξ i) * genTotalDeriv k (X.ξ j) * T k :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h2 : (∑ j : Fin n, ∑ k : Fin n,
      genTotalDeriv j (Y.ξ k) * genTotalDeriv k (X.ξ i) * T j) =
      ∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (X.ξ i) * genTotalDeriv k (Y.ξ j) * T k :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  have h3 : (∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (X.ξ k) * genTotalDeriv k (Y.ξ j)) =
      ∑ j : Fin n, ∑ k : Fin n, genTotalDeriv j (Y.ξ k) * genTotalDeriv k (X.ξ j) :=
    Finset.sum_comm.trans (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring)
  simp only [genAssocSym]; rw [h1, h2, h3]; ring

private theorem genAssocAction_comp_eq {n m : ℕ} (A B : GenLieBacklundOp n m)
    (T : GenJetFlux n m) (i : Fin n) :
    genAssocAction A (genAssocAction B T) i =
      genProlongDerivLB A (genProlongDerivLB B (T i)) -
      ∑ j : Fin n, genTotalDeriv j (genProlongDerivLB A (B.ξ i)) * T j +
      (∑ j : Fin n, genTotalDeriv j (genProlongDerivLB A (B.ξ j))) * T i +
      genAssocSym A B T i := by
  have hpk (j : Fin n) := eq_sub_of_add_eq (genTotalDeriv_genProlongDerivLB A j (B.ξ i)).symm
  have hpd (j : Fin n) := eq_sub_of_add_eq (genTotalDeriv_genProlongDerivLB A j (B.ξ j)).symm
  simp only [genAssocAction_apply, genAssocSym, map_add, map_sub, map_sum, Derivation.leibniz,
    smul_eq_mul, Finset.sum_add_distrib]
  have hs1 : (∑ j : Fin n, T j * genProlongDerivLB A (genTotalDeriv j (B.ξ i))) =
      ∑ j : Fin n, (genTotalDeriv j (genProlongDerivLB A (B.ξ i)) * T j -
        ∑ k : Fin n, genTotalDeriv j (A.ξ k) * genTotalDeriv k (B.ξ i) * T j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hpk j, mul_comm (T j), sub_mul, Finset.sum_mul]
  have hs2 : (∑ j : Fin n, genProlongDerivLB A (genTotalDeriv j (B.ξ j))) =
      ∑ j : Fin n, (genTotalDeriv j (genProlongDerivLB A (B.ξ j)) -
        ∑ k : Fin n, genTotalDeriv j (A.ξ k) * genTotalDeriv k (B.ξ j)) :=
    Finset.sum_congr rfl fun j _ ↦ hpd j
  have hA3 : (∑ x : Fin n, ∑ k : Fin n,
      genTotalDeriv k (A.ξ k) * (genTotalDeriv x (B.ξ i) * T x)) =
      ∑ x : Fin n, ∑ k : Fin n, genTotalDeriv x (B.ξ i) * (genTotalDeriv k (A.ξ k) * T x) :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hB1 : (∑ x : Fin n, genTotalDeriv x (B.ξ x) * genProlongDerivLB A (T i)) =
      ∑ x : Fin n, genProlongDerivLB A (T i) * genTotalDeriv x (B.ξ x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hB2 : (∑ x : Fin n, genTotalDeriv x (A.ξ x) * genProlongDerivLB B (T i)) =
      ∑ x : Fin n, genProlongDerivLB B (T i) * genTotalDeriv x (A.ξ x) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hs1, hs2]; simp only [mul_add, mul_sub, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc]
  rw [hA3, hB1, hB2]; ring_nf

/-- General commutator identity `[A_X, A_Y] = A_{[X, Y]}` in arbitrary dimension and dependent
variables. -/
theorem genAssocAction_commutator {n m : ℕ} (X Y : GenLieBacklundOp n m) (T : GenJetFlux n m) :
    genAssocAction X (genAssocAction Y T) - genAssocAction Y (genAssocAction X T) =
      genAssocAction ⁅X, Y⁆ T := by
  funext i
  rw [Pi.sub_apply, genAssocAction_comp_eq X Y T i, genAssocAction_comp_eq Y X T i,
    genAssocSym_comm X Y T i, genAssocAction_apply, genProlongDerivLB_bracket]
  simp only [GenLieBacklundOp.bracket_ξ, map_sub, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
  ring

/-- Repaired **Theorem 1.1** (`main.tex:195`, strict general form): if `Y` is associated with
`T` and `⁅X, Y⁆ = b • Y`, then `Y` remains associated with `genTransformFlux X T`. -/
theorem theorem_1_1_repaired_general {n m : ℕ} {X Y : GenLieBacklundOp n m}
    {T : GenJetFlux n m} {b : ℝ} (hY : IsGenAssociatedOp Y T) (hLie : ⁅X, Y⁆ = b • Y) :
    IsGenAssociatedOp Y (genTransformFlux X T) := by
  have htr : genTransformFlux X T = -genAssocAction X T :=
    funext fun i ↦ by simp [genAssocAction, genTransformFlux]
  rw [IsGenAssociatedOp, htr,
    show genAssocAction Y (-genAssocAction X T) = -genAssocAction Y (genAssocAction X T) by
      simpa using genAssocAction_smul_right Y (-1 : ℝ) (genAssocAction X T), neg_eq_zero]
  have hcomm := genAssocAction_commutator X Y T
  rw [IsGenAssociatedOp] at hY
  rw [hY, genAssocAction_zero_right, zero_sub, hLie, genAssocAction_smul_left, hY,
    smul_zero] at hcomm
  exact neg_eq_zero.mp hcomm

/-- Repaired **Theorem 1.1** (`main.tex:195`, general modulo-trivial form): if `X` is a
Lie–Bäcklund symmetry of `Δ = 0`, `Y` is associated with `T` modulo trivial conserved vectors, and
`⁅X, Y⁆ = b • Y`, then `Y` remains associated with `genTransformFlux X T` modulo trivial
conserved vectors. -/
theorem theorem_1_1_repaired_mod_trivial_general {n m : ℕ} {Δ : Set (GenJetPoly n m)}
    {X Y : GenLieBacklundOp n m} {T : GenJetFlux n m} {b : ℝ} (hX : IsGenSymmetryLB Δ X)
    (hY : IsGenAssociatedModTrivial Δ Y T) (hLie : ⁅X, Y⁆ = b • Y) :
    IsGenAssociatedModTrivial Δ Y (genTransformFlux X T) := by
  rw [IsGenAssociatedModTrivial] at hY ⊢
  have hcomm := genAssocAction_commutator X Y T
  rw [hLie, genAssocAction_smul_left] at hcomm
  have htr (Z : GenLieBacklundOp n m) (S : GenJetFlux n m) :
      genTransformFlux Z S = -genAssocAction Z S :=
    funext fun i ↦ by simp [genAssocAction, genTransformFlux]
  have heq : genAssocAction Y (genTransformFlux X T) =
      genTransformFlux X (genAssocAction Y T) + b • genAssocAction Y T := by
    rw [htr X T, htr X (genAssocAction Y T),
      show genAssocAction Y (-genAssocAction X T) = -genAssocAction Y (genAssocAction X T) by
        simpa using genAssocAction_smul_right Y (-1 : ℝ) (genAssocAction X T), ← hcomm]; abel
  rw [heq]
  exact isGenTrivialFlux_add (isGenTrivialFlux_genTransformFlux hX hY)
    (isGenTrivialFlux_smul b hY)

/-! ### 5. Bridges to `(3+1)`-D Heat Equation Modules & Non-Vacuity Benchmarks -/

/-- Canonical equivalence between the `(3+1)`-D single-variable jet variables `FullJetVar` and
`GenJetVar 4 1`. -/
@[expose] def fullToGenEquiv : FullJetVar ≃ GenJetVar 4 1 where
  toFun
    | FullJetVar.base i => GenJetVar.base i
    | FullJetVar.uDeriv α => GenJetVar.uDeriv 0 α
  invFun
    | GenJetVar.base i => FullJetVar.base i
    | GenJetVar.uDeriv _ α => FullJetVar.uDeriv α
  left_inv v := by cases v <;> rfl
  right_inv v := by cases v with | base i => rfl | uDeriv a α => fin_cases a; rfl

/-- Canonical `ℝ`-algebra isomorphism `MvPolynomial FullJetVar ℝ ≃ₐ[ℝ] GenJetPoly 4 1`. -/
@[expose] def fullToGenPoly : MvPolynomial FullJetVar ℝ ≃ₐ[ℝ] GenJetPoly 4 1 :=
  MvPolynomial.renameEquiv ℝ fullToGenEquiv

theorem fullToGenPoly_fullTotalDeriv (i : Fin 4) (P : MvPolynomial FullJetVar ℝ) :
    fullToGenPoly (fullTotalDeriv i P) = genTotalDeriv i (fullToGenPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [fullToGenPoly]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P v hP =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hP]
    cases v with
    | base j =>
      simp only [fullToGenPoly, MvPolynomial.renameEquiv_apply, fullTotalDeriv_base,
        MvPolynomial.rename_X, fullToGenEquiv, Equiv.coe_fn_mk, genTotalDeriv_base]
      split_ifs <;> simp
    | uDeriv α =>
      simp only [fullToGenPoly, MvPolynomial.renameEquiv_apply, fullTotalDeriv_uDeriv,
        MvPolynomial.rename_X, fullToGenEquiv, Equiv.coe_fn_mk, genTotalDeriv_uDeriv]

private theorem toMultiIdx_apply_eq (α : Fin 4 → ℕ) (i : Fin 4) : toMultiIdx α i = α i := by rfl

private theorem prolongCoeffLB_def_eq (X : LieBacklundOp) (α : Fin 4 → ℕ) :
    prolongCoeffLB X α =
      fullTotalIter α (X.η -
        ∑ j : Fin 4, X.ξ j * MvPolynomial.X (FullJetVar.uDeriv (Pi.single j 1))) +
        ∑ j : Fin 4, X.ξ j * MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1)) := by
  rfl

private theorem fullEvalJet_def_eq (u : (Fin 4 → ℝ) → ℝ) (x : Fin 4 → ℝ)
    (P : MvPolynomial FullJetVar ℝ) :
    fullEvalJet u x P =
      MvPolynomial.eval
        (fun v ↦ match v with
          | FullJetVar.base i => x i
          | FullJetVar.uDeriv α => partialIter (toMultiIdx α) u x) P := by
  rfl

private theorem genPartialIter_eq_partialIter {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (α : Fin 4 → ℕ) :
    genPartialIter α u = partialIter (toMultiIdx α) u := by
  have aux (d : ℕ) : ∀ β : Fin 4 → ℕ, (∑ k : Fin 4, β k) = d →
      genPartialIter β u = partialIter (toMultiIdx β) u := by
    induction d with
    | zero =>
      intro β hβ
      rw [fin_idx_zero hβ]
      ext x
      have hz : toMultiIdx 0 = 0 := by
        ext i; rw [toMultiIdx_apply_eq]; rfl
      simp [hz, partialIter_zero]
    | succ d ih =>
      intro β hβ
      rcases fin_idx_decomp hβ with ⟨i, γ, rfl, hγ⟩
      have hto : toMultiIdx (γ + Pi.single i 1) = toMultiIdx γ + Finsupp.single i 1 := by
        ext j
        rw [toMultiIdx_apply_eq]
        change γ j + (Pi.single i 1 : Fin 4 → ℕ) j = (toMultiIdx γ) j + Finsupp.single i 1 j
        rw [toMultiIdx_apply_eq]
        by_cases hj : j = i <;> simp [hj]
      rw [← genPartialDir_genPartialIter i γ hu, hto, ← partialDir_partialIter hu i, ih γ hγ]
      ext x; rw [genPartialDir_def, partialDir_def]
  exact aux (∑ k : Fin 4, α k) α rfl

/-- Evaluating `fullToGenPoly P` along `u` agrees with `fullEvalJet u x P` for `C^∞` `u`. -/
theorem genEvalJet_fullToGenPoly {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u)
    (x : Fin 4 → ℝ) (P : MvPolynomial FullJetVar ℝ) :
    genEvalJet (fun y _ ↦ u y) x (fullToGenPoly P) = fullEvalJet u x P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [fullToGenPoly, fullEvalJet_def_eq]
  | add P Q hP hQ => simp [map_add, fullEvalJet_add, hP, hQ]
  | mul_X P v hP =>
    simp only [map_mul, fullEvalJet_mul]
    rw [hP]
    congr 1
    cases v with
    | base i => simp [fullToGenPoly, fullToGenEquiv, fullEvalJet_def_eq]
    | uDeriv α =>
      simp only [fullToGenPoly, MvPolynomial.renameEquiv_apply, MvPolynomial.rename_X,
        fullToGenEquiv, Equiv.coe_fn_mk, genEvalJet_uDeriv, fullEvalJet_def_eq, MvPolynomial.eval_X]
      exact congrFun (genPartialIter_eq_partialIter hu α) x

/-- Map a `(3+1)`-D `LieBacklundOp` to `GenLieBacklundOp 4 1`. -/
def lieBacklundToGen (X : LieBacklundOp) : GenLieBacklundOp 4 1 where
  ξ i := fullToGenPoly (X.ξ i)
  η _ := fullToGenPoly X.η

@[simp] theorem lieBacklundToGen_ξ (X : LieBacklundOp) (i : Fin 4) :
    (lieBacklundToGen X).ξ i = fullToGenPoly (X.ξ i) := by rfl

@[simp] theorem lieBacklundToGen_η (X : LieBacklundOp) (a : Fin 1) :
    (lieBacklundToGen X).η a = fullToGenPoly X.η := by rfl

/-- Map a `(3+1)`-D `JetFlux` to `GenJetFlux 4 1`. -/
def jetFluxToGen (T : JetFlux) : GenJetFlux 4 1 :=
  fun i ↦ fullToGenPoly (T i)

@[simp] theorem jetFluxToGen_apply (T : JetFlux) (i : Fin 4) :
    jetFluxToGen T i = fullToGenPoly (T i) := by rfl

private theorem fullToGenPoly_fullTotalIter (α : Fin 4 → ℕ) (P : MvPolynomial FullJetVar ℝ) :
    fullToGenPoly (fullTotalIter α P) = genTotalIter α (fullToGenPoly P) := by
  have aux (d : ℕ) : ∀ β : Fin 4 → ℕ, (∑ k : Fin 4, β k) = d →
      fullToGenPoly (fullTotalIter β P) = genTotalIter β (fullToGenPoly P) := by
    induction d with
    | zero =>
      intro β hβ
      rw [fin_idx_zero hβ, fullTotalIter_zero, genTotalIter_zero]
    | succ d ih =>
      intro β hβ
      rcases fin_idx_decomp hβ with ⟨i, γ, rfl, hγ⟩
      rw [← fullTotalDeriv_fullTotalIter, fullToGenPoly_fullTotalDeriv,
        ← genTotalDeriv_genTotalIter, ih γ hγ]
  exact aux (∑ k : Fin 4, α k) α rfl

theorem fullToGenPoly_prolongDerivLB (X : LieBacklundOp) (P : MvPolynomial FullJetVar ℝ) :
    fullToGenPoly (prolongDerivLB X P) =
      genProlongDerivLB (lieBacklundToGen X) (fullToGenPoly P) := by
  induction P using MvPolynomial.induction_on with
  | C r => simp [fullToGenPoly]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P v hP =>
    simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, hP]
    congr 1
    cases v with
    | base i =>
      simp [fullToGenPoly, fullToGenEquiv, lieBacklundToGen]
    | uDeriv α =>
      have hrhs : fullToGenPoly (MvPolynomial.X (FullJetVar.uDeriv α)) =
          MvPolynomial.X (GenJetVar.uDeriv 0 α) := by
        simp [fullToGenPoly, fullToGenEquiv]
      rw [prolongDerivLB_uDeriv, hrhs, genProlongDerivLB_uDeriv, prolongCoeffLB_def_eq,
        genProlongCoeffLB, genProlongChar]
      simp only [map_add, map_sum, map_mul, map_sub, fullToGenPoly_fullTotalIter]
      congr 1
      refine congrArg₂ (· + ·) (congrArg (genTotalIter α) ?_) (Finset.sum_congr rfl fun j _ ↦ ?_)
      · simp [lieBacklundToGen, genJetU1_def, fullToGenPoly, fullToGenEquiv]
      · simp [lieBacklundToGen, fullToGenPoly, fullToGenEquiv]

theorem fullToGenPoly_assocAction (X : LieBacklundOp) (T : JetFlux) (i : Fin 4) :
    fullToGenPoly (assocAction X T i) =
      genAssocAction (lieBacklundToGen X) (jetFluxToGen T) i := by
  simp only [assocAction_apply, genAssocAction_apply, map_add, map_sub, map_sum, map_mul,
    fullToGenPoly_prolongDerivLB, fullToGenPoly_fullTotalDeriv]
  rfl

/-- Bridge for **Theorem 1.2** (`main.tex:197-207`): the `(3+1)`-D statement
`theorem_1_2_invariance_iff_assocAction` in `ConservationLawsFoundations.lean` agrees with the
`(n = 3, m = 1)` specialization of `theorem_1_2_general_iff`. -/
theorem theorem_1_2_heat_bridge {T : JetFlux} {X : LieBacklundOp}
    {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) (x : Fin 4 → ℝ) :
    (∀ i : Fin 4, fullEvalJet u x (assocAction X T i) = 0) ↔
      ∀ i : Fin 4, genEvalJet (fun y _ ↦ u y) x
        (genAssocAction (lieBacklundToGen X) (jetFluxToGen T) i) = 0 := by
  refine forall_congr' fun i ↦ ?_
  rw [← fullToGenPoly_assocAction, genEvalJet_fullToGenPoly hu]

/-- The `(3+1)`-dimensional heat operator `∂_t - ∂_x² - ∂_y² - ∂_z²` packaged as a
`GenLinDiffOp 4 1 1`. -/
@[expose] def heatGenLinDiffOp : GenLinDiffOp 4 1 1 where
  coeff _ _ :=
    Finsupp.single (Finsupp.single 0 1) 1 -
      Finsupp.single (Finsupp.single 1 2) 1 -
      Finsupp.single (Finsupp.single 2 2) 1 -
      Finsupp.single (Finsupp.single 3 2) 1

theorem heatGenLinDiffOp_evalSmooth_eq_zero_iff (u : SmoothField 4 1) :
    heatGenLinDiffOp.toSmoothLinMap u = 0 ↔ IsHeatSolution (fun y ↦ u.toFun y 0) := by
  have hua : ContDiff ℝ ∞ (fun y ↦ u.toFun y 0) :=
    (contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp u.contDiff
  have heval (x : Fin 4 → ℝ) :
      (heatGenLinDiffOp.toSmoothLinMap u).toFun x 0 =
        partialDir 0 (fun y ↦ u.toFun y 0) x -
          (partialDir 1 (partialDir 1 (fun y ↦ u.toFun y 0)) x +
            partialDir 2 (partialDir 2 (fun y ↦ u.toFun y 0)) x +
            partialDir 3 (partialDir 3 (fun y ↦ u.toFun y 0)) x) := by
    rw [GenLinDiffOp.toSmoothLinMap_apply, GenLinDiffOp.evalSmooth_apply]
    simp only [heatGenLinDiffOp, Fin.sum_univ_one]
    have hsub (f g : (Fin 4 →₀ ℕ) →₀ MvPolynomial (Fin 4) ℝ) :
        (f - g).sum (fun α c ↦ MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y 0) x) =
          f.sum (fun α c ↦ MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y 0) x) -
            g.sum (fun α c ↦ MvPolynomial.eval x c * genPartialIter α (fun y ↦ u.toFun y 0) x) :=
      Finsupp.sum_sub_index fun α c₁ c₂ ↦ by simp only [map_sub, sub_mul]
    rw [hsub, hsub, hsub]
    simp only [Finsupp.sum_single_index, map_zero, zero_mul, map_one, one_mul]
    have ht : genPartialIter (Finsupp.single 0 1) (fun y ↦ u.toFun y 0) x =
        partialDir 0 (fun y ↦ u.toFun y 0) x := by
      rw [genPartialIter_eq_partialIter hua]
      have hti : toMultiIdx (Finsupp.single (0 : Fin 4) 1) = Finsupp.single 0 1 :=
        Finsupp.ext fun j ↦ toMultiIdx_apply_eq _ j
      rw [hti, ← zero_add (Finsupp.single 0 1), ← partialDir_partialIter hua 0 0, partialIter_zero]
    have hx : genPartialIter (Finsupp.single 1 2) (fun y ↦ u.toFun y 0) x =
        partialDir 1 (partialDir 1 (fun y ↦ u.toFun y 0)) x := by
      rw [genPartialIter_eq_partialIter hua]
      have hti : toMultiIdx (Finsupp.single (1 : Fin 4) 2) =
          Finsupp.single 1 1 + Finsupp.single 1 1 := by
        ext j; rw [toMultiIdx_apply_eq]; by_cases hj : j = 1 <;> simp [hj]
      rw [hti, ← partialDir_partialIter hua 1 (Finsupp.single 1 1),
        ← zero_add (Finsupp.single 1 1), ← partialDir_partialIter hua 1 0, partialIter_zero]
    have hy : genPartialIter (Finsupp.single 2 2) (fun y ↦ u.toFun y 0) x =
        partialDir 2 (partialDir 2 (fun y ↦ u.toFun y 0)) x := by
      rw [genPartialIter_eq_partialIter hua]
      have hti : toMultiIdx (Finsupp.single (2 : Fin 4) 2) =
          Finsupp.single 2 1 + Finsupp.single 2 1 := by
        ext j; rw [toMultiIdx_apply_eq]; by_cases hj : j = 2 <;> simp [hj]
      rw [hti, ← partialDir_partialIter hua 2 (Finsupp.single 2 1),
        ← zero_add (Finsupp.single 2 1), ← partialDir_partialIter hua 2 0, partialIter_zero]
    have hz : genPartialIter (Finsupp.single 3 2) (fun y ↦ u.toFun y 0) x =
        partialDir 3 (partialDir 3 (fun y ↦ u.toFun y 0)) x := by
      rw [genPartialIter_eq_partialIter hua]
      have hti : toMultiIdx (Finsupp.single (3 : Fin 4) 2) =
          Finsupp.single 3 1 + Finsupp.single 3 1 := by
        ext j; rw [toMultiIdx_apply_eq]; by_cases hj : j = 3 <;> simp [hj]
      rw [hti, ← partialDir_partialIter hua 3 (Finsupp.single 3 1),
        ← zero_add (Finsupp.single 3 1), ← partialDir_partialIter hua 3 0, partialIter_zero]
    rw [ht, hx, hy, hz]; ring
  rw [SmoothField.ext_iff, isHeatSolution_iff_isHeatSol]
  constructor
  · intro h
    refine ⟨hua, fun x ↦ ?_⟩
    have hx := congrFun (congrFun h x) 0
    change (heatGenLinDiffOp.toSmoothLinMap u).toFun x 0 = 0 at hx
    rw [heval x] at hx
    exact hx
  · rintro ⟨_, hsol⟩
    ext x r; fin_cases r
    change (heatGenLinDiffOp.toSmoothLinMap u).toFun x 0 = 0
    rw [heval x]
    exact hsol x

/-- Bridge for **Proposition 1.1** (`main.tex:164-165`): for any spatial operator `R : spatialOp`,
`R` preserves `IsHeatSolution` (equivalently commutes with `heatOp`) if and only if its
smooth operator action on `SmoothField 4 1` is a recursion operator for
`heatGenLinDiffOp.toSmoothLinMap`. -/
theorem proposition_1_1_heat_bridge (R : spatialOp)
    (Rsmooth : SmoothField 4 1 →ₗ[ℝ] SmoothField 4 1)
    (hR : ∀ u : SmoothField 4 1,
      (fun y ↦ (Rsmooth u).toFun y 0) = evalWeylOp (spatialToWeyl R) (fun y ↦ u.toFun y 0)) :
    IsSmoothRecursionOp heatGenLinDiffOp.toSmoothLinMap Rsmooth ↔
      heatOp * spatialToWeyl R = spatialToWeyl R * heatOp := by
  rw [proposition_1_1_smooth, isLinearSystemSymm_iff, ← proposition_1_1_preserves_iff_commute R]
  constructor
  · intro hsym u hu
    have hua : ContDiff ℝ ∞ u := (isHeatSolution_iff_isHeatSol u).mp hu |>.1
    let u' : SmoothField 4 1 := ⟨fun y _ ↦ u y, contDiff_pi.mpr fun _ ↦ hua⟩
    have hu' : heatGenLinDiffOp.toSmoothLinMap u' = 0 :=
      (heatGenLinDiffOp_evalSmooth_eq_zero_iff u').mpr hu
    have hRu' := (heatGenLinDiffOp_evalSmooth_eq_zero_iff (Rsmooth u')).mp (hsym u' hu')
    simpa [u', hR u'] using hRu'
  · intro hpres u hu
    have hu' : IsHeatSolution (fun y ↦ u.toFun y 0) :=
      (heatGenLinDiffOp_evalSmooth_eq_zero_iff u).mp hu
    exact (heatGenLinDiffOp_evalSmooth_eq_zero_iff (Rsmooth u)).mpr (by
      simpa [hR u] using hpres _ hu')

/-- Non-vacuity benchmark in `(1+1)`-D (`n = 2, m = 1`): for the 1D diffusion operator
`Δ(u) = u_t - u_{xx}`, the spatial derivative `R = D_x` satisfies both the formal recursion
property (`IsGenLinearRecursionOp`, Proposition 1.1) and linear symmetry preservation. -/
theorem proposition_1_1_general_nonvacuity_1d_heat :
    let Δ1d : GenLinDiffOp 2 1 1 :=
      ⟨fun _ _ ↦ Finsupp.single (Finsupp.single 0 1) 1 - Finsupp.single (Finsupp.single 1 2) 1⟩
    let Rx : GenLinDiffOp 2 1 1 :=
      ⟨fun _ _ ↦ Finsupp.single (Finsupp.single 1 1) 1⟩
    IsGenLinearRecursionOp Δ1d Rx ∧ IsGenEvolSymm Δ1d (Rx.apply genJetU0) := by
  intro Δ1d Rx
  have hsym : IsGenEvolSymm Δ1d (Rx.apply genJetU0) := by
    rw [isGenEvolSymm_iff]
    intro r; fin_cases r; dsimp only
    have hRx : Rx.apply genJetU0 0 =
        MvPolynomial.X (GenJetVar.uDeriv 0 (Pi.single 1 1)) := by
      simp only [GenLinDiffOp.apply_eq, Rx, Fin.sum_univ_one]
      rw [Finsupp.sum_single_index (by simp [genLiftBase_def]),
        genLiftBase_def, map_one, one_mul, genJetU0_def, genTotalIter_uDeriv, zero_add]
      congr 1; congr 1; ext j; fin_cases j <;> simp
    have hΔ : Δ1d.apply (Rx.apply genJetU0) 0 =
        genTotalDeriv 1 (Δ1d.apply genJetU0 0) := by
      have heq_supp (Q : Fin 1 → GenJetPoly 2 1) :
          Δ1d.apply Q 0 = genTotalIter (Finsupp.single 0 1) (Q 0) -
            genTotalIter (Finsupp.single 1 2) (Q 0) := by
        simp only [GenLinDiffOp.apply_eq, Δ1d, Fin.sum_univ_one]
        rw [Finsupp.sum_sub_index (fun α c₁ c₂ ↦ by simp only [genLiftBase_def, map_sub, sub_mul]),
          Finsupp.sum_single_index (by rw [genLiftBase_def, map_zero, zero_mul]),
          Finsupp.sum_single_index (by rw [genLiftBase_def, map_zero, zero_mul])]
        simp only [genLiftBase_def, map_one, one_mul]
      rw [heq_supp, heq_supp, hRx]
      have hs01 : (Finsupp.single (0 : Fin 2) 1 : Fin 2 → ℕ) = Pi.single 0 1 := by
        ext j; fin_cases j <;> simp
      have hs12 : (Finsupp.single (1 : Fin 2) 2 : Fin 2 → ℕ) = Pi.single 1 2 := by
        ext j; fin_cases j <;> simp
      have hs11 : (Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ) + Pi.single 0 1 =
          Pi.single 0 1 + Pi.single 1 1 := add_comm _ _
      have hs13 : (Pi.single (1 : Fin 2) 1 : Fin 2 → ℕ) + Pi.single 1 2 =
          Pi.single 1 2 + Pi.single 1 1 := add_comm _ _
      rw [genTotalIter_uDeriv, genTotalIter_uDeriv, genJetU0_def, genTotalIter_uDeriv,
        genTotalIter_uDeriv, map_sub, genTotalDeriv_uDeriv, genTotalDeriv_uDeriv]
      simp [hs01, hs12, hs11, hs13]
    change Δ1d.apply (Rx.apply genJetU0) 0 ∈ genDiffIdeal Δ1d.system
    rw [hΔ]
    exact genTotalDeriv_mem_genDiffIdeal (subset_genDiffIdeal (Δ1d.apply_mem_system 0)) 1
  exact ⟨(proposition_1_1_general Δ1d Rx).mpr hsym, hsym⟩

/-- Non-vacuity benchmark for **Theorem 1.2** (`main.tex:197-207`) in `(1+1)`-D (`n = 2, m = 1`):
for the 1D heat equation `Δ(u) = u_t - u_{xx} = 0`, the conserved vector `T = (-u, u_x)`, the
Lie–Bäcklund symmetry `X = ∂_x`, and the smooth solution `u(t, x) = x^2 + 2t`, all hypotheses of
`theorem_1_2_general` hold with nonzero `T(u) = (-x^2 - 2t, 2x)` and `genAssocAction X T = 0`. -/
theorem theorem_1_2_general_nonvacuity_1d_heat :
    let Δ1d : Set (GenJetPoly 2 1) :=
      {genJetU1 0 0 - genJetU2 0 1 1}
    let T1d : GenJetFlux 2 1 := ![-genJetU0 0, genJetU1 0 1]
    let X1d : GenLieBacklundOp 2 1 := ⟨![0, 1], 0⟩
    let u1d : (Fin 2 → ℝ) → (Fin 1 → ℝ) := fun x _ ↦ x 1 ^ 2 + 2 * x 0
    IsGenSol Δ1d u1d ∧ IsGenConservedVec Δ1d T1d ∧ IsGenSymmetryLB Δ1d X1d ∧
      (∀ x : Fin 2 → ℝ, ∀ i : Fin 2, genEvalJet u1d x (genAssocAction X1d T1d i) = 0) ∧
      genEvalJet u1d ![1, 3] (T1d 0) = -11 := by
  intro Δ1d T1d X1d u1d
  have hu_cd : ContDiff ℝ ∞ u1d := by
    refine contDiff_pi.mpr fun _ ↦ ?_
    exact ((contDiff_apply ℝ (fun _ ↦ ℝ) 1).pow 2).add
      (contDiff_const.mul (contDiff_apply ℝ (fun _ ↦ ℝ) 0))
  have hsol : IsGenSol Δ1d u1d := by
    rw [isGenSol_iff]
    refine ⟨hu_cd, ?_⟩
    rintro δ rfl x
    have hua : ContDiff ℝ ∞ (fun y : Fin 2 → ℝ ↦ u1d y 0) :=
      (contDiff_apply ℝ (fun _ ↦ ℝ) 0).comp hu_cd
    have hd0 : genPartialDir 0 (fun y : Fin 2 → ℝ ↦ u1d y 0) x = 2 := by
      have hfd : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2 + 2 * y 0)
          ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1 +
            (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x := by
        have hp1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1)
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) x :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
        have h1 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ y 1 ^ 2)
            ((2 * x 1) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) x := by
          simpa [sq, Pi.mul_def, two_mul, add_smul] using hp1.mul hp1
        have h2 : HasFDerivAt (fun y : Fin 2 → ℝ ↦ 2 * y 0)
            ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) x :=
          (ContinuousLinearMap.proj
            (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.const_mul 2
        exact h1.add h2
      rw [genPartialDir_def,
        show (fun y : Fin 2 → ℝ ↦ u1d y 0) = fun y ↦ y 1 ^ 2 + 2 * y 0 from rfl, hfd.fderiv]
      simp
    have hd1 : genPartialDir 1 (fun y : Fin 2 → ℝ ↦ u1d y 0) = fun y ↦ 2 * y 1 := by
      ext y
      have hfd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1 ^ 2 + 2 * z 0)
          ((2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1 +
            (2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) y := by
        have hp1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1)
            (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) y :=
          (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt
        have h1 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ z 1 ^ 2)
            ((2 * y 1) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) y := by
          simpa [sq, Pi.mul_def, two_mul, add_smul] using hp1.mul hp1
        have h2 : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 0)
            ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0) y :=
          (ContinuousLinearMap.proj
            (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 0).hasFDerivAt.const_mul 2
        exact h1.add h2
      rw [genPartialDir_def,
        show (fun y : Fin 2 → ℝ ↦ u1d y 0) = fun z ↦ z 1 ^ 2 + 2 * z 0 from rfl, hfd.fderiv]
      simp
    have hd11 : genPartialDir 1 (genPartialDir 1 (fun y : Fin 2 → ℝ ↦ u1d y 0)) x = 2 := by
      rw [hd1]
      have hfd : HasFDerivAt (fun z : Fin 2 → ℝ ↦ 2 * z 1)
          ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1) x :=
        (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 2) (φ := fun _ ↦ ℝ) 1).hasFDerivAt.const_mul 2
      rw [genPartialDir_def, hfd.fderiv]; simp
    have h0fun : genPartialIter 0 (fun y ↦ u1d y 0) = fun y ↦ u1d y 0 :=
      funext fun y ↦ genPartialIter_zero _ y
    have hp0 : genPartialIter (Pi.single 0 1) (fun y ↦ u1d y 0) x = 2 := by
      rw [← zero_add (Pi.single 0 1), ← genPartialDir_genPartialIter 0 0 hua, h0fun]
      exact hd0
    have hp11 : genPartialIter (Pi.single 1 1 + Pi.single 1 1) (fun y ↦ u1d y 0) x = 2 := by
      rw [← genPartialDir_genPartialIter 1 (Pi.single 1 1) hua,
        ← zero_add (Pi.single 1 1), ← genPartialDir_genPartialIter 1 0 hua, h0fun]
      exact hd11
    simp only [genJetU1_def, genJetU2_def, map_sub, genEvalJet_uDeriv, hp0, hp11, sub_self]
  have hcons : IsGenConservedVec Δ1d T1d := by
    refine isGenConservedVec_of_totalDiv_mem_genDiffIdeal ?_
    have hdiv : genTotalDiv T1d = -(genJetU1 0 0 - genJetU2 0 1 1) := by
      rw [genTotalDiv_def, Fin.sum_univ_two]
      simp only [T1d, Matrix.cons_val_zero, Matrix.cons_val_one,
        map_neg, genJetU0_def, genJetU1_def, genJetU2_def, genTotalDeriv_uDeriv, zero_add]
      ring
    rw [hdiv]
    exact Submodule.neg_mem _ (subset_genDiffIdeal rfl)
  have hcoeff (α : Fin 2 → ℕ) : genProlongCoeffLB X1d 0 α = 0 := by
    have hξ0 : X1d.ξ 0 = 0 := rfl
    have hξ1 : X1d.ξ 1 = 1 := rfl
    have hη0 : X1d.η 0 = 0 := rfl
    have hchar : genProlongChar X1d 0 = -genJetU1 0 1 := by
      simp [genProlongChar, hη0, Fin.sum_univ_two, hξ0, hξ1]
    rw [genProlongCoeffLB, hchar, Fin.sum_univ_two, hξ0, hξ1, zero_mul, zero_add, one_mul,
      ← neg_one_smul ℝ (genJetU1 0 1), genTotalIter_smul, genJetU1_def, genTotalIter_uDeriv,
      neg_one_smul, add_comm (Pi.single 1 1) α, neg_add_cancel]
  have hsym : IsGenSymmetryLB Δ1d X1d := by
    rintro δ rfl
    have heq : genProlongDerivLB X1d (genJetU1 0 0 - genJetU2 0 1 1) = 0 := by
      simp [genJetU1_def, genJetU2_def, hcoeff]
    rw [heq]
    exact Ideal.zero_mem _
  have hassoc : ∀ x : Fin 2 → ℝ, ∀ i : Fin 2,
      genEvalJet u1d x (genAssocAction X1d T1d i) = 0 := by
    have hx_const (j k : Fin 2) : genTotalDeriv j (X1d.ξ k) = 0 := by
      fin_cases k <;> simp [X1d]
    have hXT : ∀ i : Fin 2, genProlongDerivLB X1d (T1d i) = 0 := fun i ↦ by
      fin_cases i <;> simp [T1d, genJetU0_def, genJetU1_def, hcoeff]
    intro x
    let Tfam : ℝ → Fin 2 → ℝ := fun _ i ↦ genEvalJet u1d x (T1d i)
    let J : ℝ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ 1
    have hT0 : Tfam 0 = fun i ↦ genEvalJet u1d x (T1d i) := rfl
    have hT : ∀ i, HasDerivAt (fun ε ↦ Tfam ε i)
        (genEvalJet u1d x (genProlongDerivLB X1d (T1d i))) 0 := fun i ↦ by
      rw [hXT i, map_zero]
      exact hasDerivAt_const 0 _
    have hJ0 : J 0 = 1 := rfl
    have hJ : ∀ i j, HasDerivAt (fun ε ↦ J ε i j)
        (genEvalJet u1d x (genTotalDeriv j (X1d.ξ i))) 0 := fun i j ↦ by
      rw [hx_const j i, map_zero]
      exact hasDerivAt_const 0 _
    have hinv : ∀ v : Fin 1 → Fin 2 → ℝ,
        deriv (fun ε ↦ (conservedForm (Tfam ε)).compLinearMap (J ε).mulVecLin v) 0 = 0 :=
      fun v ↦ by simp [Tfam, J]
    exact theorem_1_2_general hcons hsym hsol hT0 hT hJ0 hJ hinv
  have heval : genEvalJet u1d ![1, 3] (T1d 0) = -11 := by
    have ht0 : T1d 0 = -genJetU0 0 := rfl
    rw [ht0, map_neg, genJetU0_def, genEvalJet_uDeriv, genPartialIter_zero]
    norm_num [u1d]
  exact ⟨hsol, hcons, hsym, hassoc, heval⟩

end

end Papers.arxiv_1712_02117
