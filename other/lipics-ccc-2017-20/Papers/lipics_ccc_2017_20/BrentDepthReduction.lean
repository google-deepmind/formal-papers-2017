module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Christian Ikenmeyer, Jeroen
   Zuiddam, "On Algebraic Branching Programs of Small Width", lipics-ccc-2017-20, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.20. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Computability.Circuit.AlgebraicFormula
public import Mathlib.Data.Nat.Log

import Mathlib.Tactic.Ring

/-!
# Brent's Depth-Reduction Theorem for `AlgebraicFormula`

This module provides a self-contained formalization of Brent's (1974) depth-reduction theorem
for `PaperLib.AlgebraicFormula` over arbitrary commutative semirings: every formula `φ` is
equivalent to a formula `ψ` with `ψ.depth ≤ 4 * Nat.log 2 φ.leafSize + 4`.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib MvPolynomial

/-- Depth of an `AlgebraicFormula`: `0` for leaves (`const`, `var`) and `max d₁ d₂ + 1` for
internal nodes (`add`, `mul`). -/
@[expose]
def formulaDepth {F σ : Type*} : AlgebraicFormula F σ → ℕ
  | .const _ => 0
  | .var _ => 0
  | .add φ₁ φ₂ => max (formulaDepth φ₁) (formulaDepth φ₂) + 1
  | .mul φ₁ φ₂ => max (formulaDepth φ₁) (formulaDepth φ₂) + 1

@[simp]
theorem formulaDepth_const {F σ : Type*} (c : F) :
    formulaDepth (AlgebraicFormula.const c : AlgebraicFormula F σ) = 0 := rfl

@[simp]
theorem formulaDepth_var {F σ : Type*} (x : σ) :
    formulaDepth (AlgebraicFormula.var x : AlgebraicFormula F σ) = 0 := rfl

@[simp]
theorem formulaDepth_add {F σ : Type*} (φ₁ φ₂ : AlgebraicFormula F σ) :
    formulaDepth (φ₁.add φ₂) = max (formulaDepth φ₁) (formulaDepth φ₂) + 1 := rfl

@[simp]
theorem formulaDepth_mul {F σ : Type*} (φ₁ φ₂ : AlgebraicFormula F σ) :
    formulaDepth (φ₁.mul φ₂) = max (formulaDepth φ₁) (formulaDepth φ₂) + 1 := rfl

private lemma one_le_leafSize {F σ : Type*} (φ : AlgebraicFormula F σ) : 1 ≤ φ.leafSize := by
  induction φ <;> simp <;> omega

private def optLeafSize {F σ : Type*} : Option (AlgebraicFormula F σ) → ℕ
  | none => 0
  | some φ => φ.leafSize

private noncomputable def optEval1 {F σ : Type*} [CommSemiring F] :
    Option (AlgebraicFormula F σ) → MvPolynomial σ F
  | none => 1
  | some φ => φ.toMvPolynomial

private noncomputable def optEval0 {F σ : Type*} [CommSemiring F] :
    Option (AlgebraicFormula F σ) → MvPolynomial σ F
  | none => 0
  | some φ => φ.toMvPolynomial

private def optAdd {F σ : Type*} :
    Option (AlgebraicFormula F σ) → AlgebraicFormula F σ → Option (AlgebraicFormula F σ)
  | none, ψ => some ψ
  | some φ, ψ => some (φ.add ψ)

private def optMul1 {F σ : Type*} :
    Option (AlgebraicFormula F σ) → AlgebraicFormula F σ → Option (AlgebraicFormula F σ)
  | none, ψ => some ψ
  | some φ, ψ => some (φ.mul ψ)

private def optMul0 {F σ : Type*} :
    Option (AlgebraicFormula F σ) → AlgebraicFormula F σ → Option (AlgebraicFormula F σ)
  | none, _ => none
  | some φ, ψ => some (φ.mul ψ)

private lemma optEval0_optAdd {F σ : Type*} [CommSemiring F]
    (a : Option (AlgebraicFormula F σ)) (b : AlgebraicFormula F σ) :
    optEval0 (optAdd a b) = optEval0 a + b.toMvPolynomial := by
  cases a <;> simp [optAdd, optEval0]

private lemma optLeafSize_optAdd {F σ : Type*}
    (a : Option (AlgebraicFormula F σ)) (b : AlgebraicFormula F σ) :
    optLeafSize (optAdd a b) = optLeafSize a + b.leafSize := by
  cases a <;> simp [optAdd, optLeafSize]

private lemma optEval1_optMul1 {F σ : Type*} [CommSemiring F]
    (a : Option (AlgebraicFormula F σ)) (b : AlgebraicFormula F σ) :
    optEval1 (optMul1 a b) = optEval1 a * b.toMvPolynomial := by
  cases a <;> simp [optMul1, optEval1]

private lemma optLeafSize_optMul1 {F σ : Type*}
    (a : Option (AlgebraicFormula F σ)) (b : AlgebraicFormula F σ) :
    optLeafSize (optMul1 a b) = optLeafSize a + b.leafSize := by
  cases a <;> simp [optMul1, optLeafSize]

private lemma optEval0_optMul0 {F σ : Type*} [CommSemiring F]
    (a : Option (AlgebraicFormula F σ)) (b : AlgebraicFormula F σ) :
    optEval0 (optMul0 a b) = optEval0 a * b.toMvPolynomial := by
  cases a <;> simp [optMul0, optEval0]

private lemma optLeafSize_optMul0_le {F σ : Type*}
    (a : Option (AlgebraicFormula F σ)) (b : AlgebraicFormula F σ) :
    optLeafSize (optMul0 a b) ≤ optLeafSize a + b.leafSize := by
  cases a <;> simp [optMul0, optLeafSize]

private lemma decompose_formula {F σ : Type*} [CommSemiring F] (m : ℕ) (hm : 1 ≤ m) :
    ∀ (φ : AlgebraicFormula F σ), m < φ.leafSize →
      ∃ (u a b : AlgebraicFormula F σ) (A B : Option (AlgebraicFormula F σ)),
        (u = a.add b ∨ u = a.mul b) ∧
        a.leafSize ≤ m ∧ b.leafSize ≤ m ∧
        m < u.leafSize ∧ u.leafSize ≤ φ.leafSize ∧
        φ.toMvPolynomial = optEval1 A * u.toMvPolynomial + optEval0 B ∧
        optLeafSize A ≤ φ.leafSize - u.leafSize ∧
        optLeafSize B ≤ φ.leafSize - u.leafSize
  | .const _, hlt => by simp at hlt; omega
  | .var _, hlt => by simp at hlt; omega
  | .add φ₁ φ₂, hlt => by
    have hsz : (φ₁.add φ₂).leafSize = φ₁.leafSize + φ₂.leafSize :=
      AlgebraicFormula.leafSize_add φ₁ φ₂
    simp only [AlgebraicFormula.leafSize_add] at hlt
    by_cases h1 : m < φ₁.leafSize
    · obtain ⟨u, a, b, A₁, B₁, hu, ha, hb, hmu, hu1, heval, hA1, hB1⟩ :=
        decompose_formula m hm φ₁ h1
      refine ⟨u, a, b, A₁, optAdd B₁ φ₂, hu, ha, hb, hmu, by omega, ?_, by omega, ?_⟩
      · rw [AlgebraicFormula.toMvPolynomial_add, heval, optEval0_optAdd]; ring
      · rw [optLeafSize_optAdd]; omega
    · by_cases h2 : m < φ₂.leafSize
      · obtain ⟨u, a, b, A₂, B₂, hu, ha, hb, hmu, hu2, heval, hA2, hB2⟩ :=
          decompose_formula m hm φ₂ h2
        refine ⟨u, a, b, A₂, optAdd B₂ φ₁, hu, ha, hb, hmu, by omega, ?_, by omega, ?_⟩
        · rw [AlgebraicFormula.toMvPolynomial_add, heval, optEval0_optAdd]; ring
        · rw [optLeafSize_optAdd]; omega
      · refine ⟨φ₁.add φ₂, φ₁, φ₂, none, none, Or.inl rfl, by omega, by omega,
          by simpa using hlt, le_rfl, ?_, by simp [optLeafSize], by simp [optLeafSize]⟩
        simp [optEval1, optEval0]
  | .mul φ₁ φ₂, hlt => by
    have hsz : (φ₁.mul φ₂).leafSize = φ₁.leafSize + φ₂.leafSize :=
      AlgebraicFormula.leafSize_mul φ₁ φ₂
    simp only [AlgebraicFormula.leafSize_mul] at hlt
    by_cases h1 : m < φ₁.leafSize
    · obtain ⟨u, a, b, A₁, B₁, hu, ha, hb, hmu, hu1, heval, hA1, hB1⟩ :=
        decompose_formula m hm φ₁ h1
      refine ⟨u, a, b, optMul1 A₁ φ₂, optMul0 B₁ φ₂, hu, ha, hb, hmu, by omega, ?_, ?_, ?_⟩
      · rw [AlgebraicFormula.toMvPolynomial_mul, heval, optEval1_optMul1, optEval0_optMul0]; ring
      · rw [optLeafSize_optMul1]; omega
      · exact (optLeafSize_optMul0_le B₁ φ₂).trans (by omega)
    · by_cases h2 : m < φ₂.leafSize
      · obtain ⟨u, a, b, A₂, B₂, hu, ha, hb, hmu, hu2, heval, hA2, hB2⟩ :=
          decompose_formula m hm φ₂ h2
        refine ⟨u, a, b, optMul1 A₂ φ₁, optMul0 B₂ φ₁, hu, ha, hb, hmu, by omega, ?_, ?_, ?_⟩
        · rw [AlgebraicFormula.toMvPolynomial_mul, heval, optEval1_optMul1, optEval0_optMul0]; ring
        · rw [optLeafSize_optMul1]; omega
        · exact (optLeafSize_optMul0_le B₂ φ₁).trans (by omega)
      · refine ⟨φ₁.mul φ₂, φ₁, φ₂, none, none, Or.inr rfl, by omega, by omega,
          by simpa using hlt, le_rfl, ?_, by simp [optLeafSize], by simp [optLeafSize]⟩
        simp [optEval1, optEval0]

/-- **Brent's depth-reduction theorem**: every `AlgebraicFormula` `φ` over a commutative semiring
is equivalent to a formula `ψ` with `formulaDepth ψ ≤ 4 * Nat.log 2 φ.leafSize + 4`. -/
theorem exists_depth_le_log {F σ : Type*} [CommSemiring F] (φ : AlgebraicFormula F σ) :
    ∃ ψ : AlgebraicFormula F σ,
      ψ.toMvPolynomial = φ.toMvPolynomial ∧ formulaDepth ψ ≤ 4 * Nat.log 2 φ.leafSize + 4 := by
  suffices h : ∀ n : ℕ, ∀ φ : AlgebraicFormula F σ, φ.leafSize ≤ n →
      ∃ ψ : AlgebraicFormula F σ,
        ψ.toMvPolynomial = φ.toMvPolynomial ∧ formulaDepth ψ ≤ 4 * Nat.log 2 φ.leafSize + 4 from
    h φ.leafSize φ le_rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro φ hn
    by_cases hL1 : φ.leafSize ≤ 1
    · refine ⟨φ, rfl, ?_⟩
      cases φ with
      | const c => simp
      | var x => simp
      | add a b =>
        have ha := one_le_leafSize a
        have hb := one_le_leafSize b
        simp only [AlgebraicFormula.leafSize_add] at hL1
        omega
      | mul a b =>
        have ha := one_le_leafSize a
        have hb := one_le_leafSize b
        simp only [AlgebraicFormula.leafSize_mul] at hL1
        omega
    · have hL2 : 2 ≤ φ.leafSize := by omega
      let m : ℕ := φ.leafSize / 2
      have hm1 : 1 ≤ m := by omega
      have hm_lt : m < φ.leafSize := by omega
      obtain ⟨u, a, b, A, B, hu, ha, hb, hmu, huφ, heval, hA, hB⟩ :=
        decompose_formula m hm1 φ hm_lt
      let fA : AlgebraicFormula F σ := A.getD (.const 1)
      let fB : AlgebraicFormula F σ := B.getD (.const 0)
      have hfA_poly : fA.toMvPolynomial = optEval1 A := by cases A <;> simp [fA, optEval1]
      have hfB_poly : fB.toMvPolynomial = optEval0 B := by cases B <;> simp [fB, optEval0]
      have hfA_le : fA.leafSize ≤ m := by
        cases A with
        | none => simpa [fA] using hm1
        | some A' =>
          have hA' : A'.leafSize ≤ φ.leafSize - u.leafSize := hA
          change A'.leafSize ≤ m
          omega
      have hfB_le : fB.leafSize ≤ m := by
        cases B with
        | none => simpa [fB] using hm1
        | some B' =>
          have hB' : B'.leafSize ≤ φ.leafSize - u.leafSize := hB
          change B'.leafSize ≤ m
          omega
      obtain ⟨ψa, hψa_p, hψa_d⟩ := ih m (by omega) a ha
      obtain ⟨ψb, hψb_p, hψb_d⟩ := ih m (by omega) b hb
      obtain ⟨ψA, hψA_p, hψA_d⟩ := ih m (by omega) fA hfA_le
      obtain ⟨ψB, hψB_p, hψB_d⟩ := ih m (by omega) fB hfB_le
      have hlog_a : Nat.log 2 a.leafSize ≤ Nat.log 2 m := Nat.log_mono_right ha
      have hlog_b : Nat.log 2 b.leafSize ≤ Nat.log 2 m := Nat.log_mono_right hb
      have hlog_A : Nat.log 2 fA.leafSize ≤ Nat.log 2 m := Nat.log_mono_right hfA_le
      have hlog_B : Nat.log 2 fB.leafSize ≤ Nat.log 2 m := Nat.log_mono_right hfB_le
      have hlog_step : Nat.log 2 m + 1 ≤ Nat.log 2 φ.leafSize := by
        refine Nat.le_log_of_pow_le (by decide) ?_
        have hpow := Nat.pow_log_le_self 2 (by omega : m ≠ 0)
        rw [pow_succ']
        omega
      have hu_exists : ∃ ψu : AlgebraicFormula F σ,
          ψu.toMvPolynomial = u.toMvPolynomial ∧ formulaDepth ψu ≤ 4 * Nat.log 2 m + 5 := by
        rcases hu with rfl | rfl
        · refine ⟨ψa.add ψb, ?_, ?_⟩
          · simp [hψa_p, hψb_p]
          · simp only [formulaDepth_add]; omega
        · refine ⟨ψa.mul ψb, ?_, ?_⟩
          · simp [hψa_p, hψb_p]
          · simp only [formulaDepth_mul]; omega
      obtain ⟨ψu, hψu_p, hψu_d⟩ := hu_exists
      refine ⟨(ψA.mul ψu).add ψB, ?_, ?_⟩
      · simp only [AlgebraicFormula.toMvPolynomial_add, AlgebraicFormula.toMvPolynomial_mul,
          hψA_p, hψu_p, hψB_p, hfA_poly, hfB_poly, ← heval]
      · simp only [formulaDepth_add, formulaDepth_mul]
        omega

end Papers.lipics_ccc_2017_20
