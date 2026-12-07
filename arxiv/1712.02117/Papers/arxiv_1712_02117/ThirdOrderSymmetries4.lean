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

public import Papers.arxiv_1712_02117.DimensionTheorem
public import Papers.arxiv_1712_02117.FirstSecondOrderSymmetries
public import Papers.arxiv_1712_02117.ThirdOrderSymmetries2
public import Papers.arxiv_1712_02117.ThirdOrderSymmetries3

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Unified 175-Element Third-Order Symmetry Basis and Hierarchy Span

This module unifies the three explicit batches of up-to-third-order generalized symmetries for the
`(3+1)`-dimensional linear diffusion equation into a single `175`-element family (`wformThirdSymm`,
`thirdSymmDenom`, `thirdSymmOp`, `thirdSymmChar` indexed by `Fin 175`), proves a general spatial
differential-order bound `symOrder_evalWFormDiv_le` via `wformMaxOrder`, establishes heat-operator
commutation, jet-polynomial invariance, preservation of smooth heat solutions, and membership in
`heatSymmSpace 1`, `heatSymmSpace 2`, and `heatSymmSpace 3`, verifies full `ℝ`-linear independence
of rank `175` via an explicit triangular pivot certificate, and proves that `firstSymmOp`,
`secondSymmOp`, and `thirdSymmOp` span `heatSymmSpace 1`, `heatSymmSpace 2`, and `heatSymmSpace 3`
respectively (and that every `thirdSymmOp k` lies in `recOpWordSpan 3`), in Lean with standard
axioms.

## Main declarations

- `thirdSymmDenom`, `thirdSymmDenom_ne_zero`, `wformThirdSymm`, `thirdSymmOp`, `thirdSymmOp_def`,
  `thirdSymmOp_of_lt_60`, `thirdSymmOp_of_ge_60_lt_120`, `thirdSymmOp_of_ge_120`,
  `thirdSymmOp_batch1`, `thirdSymmOp_batch2`, `thirdSymmOp_batch3`, `thirdSymmChar`,
  `thirdSymmChar_def`, `thirdSymmChar_eq_evalJetFormDiv`, `thirdSymmChar_of_lt_60`,
  `thirdSymmChar_of_ge_60_lt_120`, `thirdSymmChar_of_ge_120`, `thirdSymmChar_batch1`,
  `thirdSymmChar_batch2`, `thirdSymmChar_batch3`: unified `175`-element third-order symmetry table,
  spatial operators, jet characteristics, and batch alignment identities.
- `wformMaxOrder`, `wformMaxOrder_nil`, `wformMaxOrder_cons`, `symOrder_evalWTerm_le`,
  `symOrder_evalWForm_le`, `symOrder_evalWFormDiv_le`, `symOrder_thirdSymmOp_le_three`: computable
  normal-form derivative order bound and its transfer to `symOrder`.
- `wformHeatComm_wformThirdSymm`, `heatCommutator_thirdSymmOp`, `isInvariantJetPoly_thirdSymmChar`,
  `preserves_heatSolution_thirdSymmOp`, `firstSymmOp_mem_heatSymmSpace`,
  `secondSymmOp_mem_heatSymmSpace`, `thirdSymmOp_mem_heatSymmSpace`: heat commutation, jet
  invariance, solution preservation, and membership in `heatSymmSpace` for orders `1`, `2`, `3`.
- `linearIndependent_thirdSymmOp`, `linearIndependent_thirdSymmChar`, `finrank_span_thirdSymmOp`,
  `finrank_span_thirdSymmChar`, `span_firstSymmOp_eq_heatSymmSpace_one`,
  `span_secondSymmOp_eq_heatSymmSpace_two`, `span_thirdSymmOp_eq_heatSymmSpace_three`,
  `span_thirdSymmChar_eq_invariantJetPolySpace_three`, `thirdSymmOp_mem_recOpWordSpan_three`:
  `ℝ`-linear independence of rank `175`, exact spanning of the order-`1`, `-2`, and `-3` symmetry
  and invariant jet-characteristic spaces, and generation of all `175` operators by products of at
  most three recursion operators `recOp 0 .. recOp 8`.

## Source correspondence

- `main.tex` (`arXiv:1712.02117v1`), Section 1 (`Proposition 1.1`),
  Section 2.4–2.5 (basis dimensions `10`, `50`, `175` and recursion-operator generation),
  Section 3.1–3.3 (`Q^1_1`–`Q^1_{10}`, `Q^2_1`–`Q^2_{50}`, `Q^3_1`–`Q^3_{175}`, lines
  717–1815), and Section 5 (Conclusion, line 1861).

## Formalization notes

- The unified family `wformThirdSymm` inherits the invariance repairs applied in the first two
  batches (`Q^3_9`, `Q^3_{11}`, `Q^3_{25}`, `Q^3_{29}` in batch 1 and `Q^3_{92}` in batch 2);
  see the respective batch modules for the unrepaired counterexamples and sharp repair identities.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Unified `175`-Element Third-Order Symmetry Family -/

/-- Positive integer denominator clearing rational coefficients for each of the `175`
up-to-third-order generalized symmetries. -/
def thirdSymmDenom (k : Fin 175) : ℕ :=
  if hk1 : k.val < 60 then thirdSymm1Denom ⟨k.val, hk1⟩
  else if hk2 : k.val < 120 then thirdSymm2Denom ⟨k.val - 60, by omega⟩
  else thirdSymm3Denom ⟨k.val - 120, by omega⟩

/-- Every denominator in `thirdSymmDenom` is nonzero. -/
theorem thirdSymmDenom_ne_zero : ∀ k : Fin 175, thirdSymmDenom k ≠ 0 := by
  intro k
  by_cases hk1 : k.val < 60
  · simp only [thirdSymmDenom, hk1, ↓reduceDIte]
    exact thirdSymm1Denom_ne_zero ⟨k.val, hk1⟩
  · by_cases hk2 : k.val < 120
    · simp only [thirdSymmDenom, hk1, hk2, ↓reduceDIte]
      exact thirdSymm2Denom_ne_zero ⟨k.val - 60, by omega⟩
    · simp only [thirdSymmDenom, hk1, hk2, ↓reduceDIte]
      exact thirdSymm3Denom_ne_zero ⟨k.val - 120, by omega⟩

/-- Unified `175`-element `WForm` numerator table combining the three batches of up-to-third-order
generalized symmetry operators. -/
def wformThirdSymm (k : Fin 175) : WForm :=
  if hk1 : k.val < 60 then wformThirdSymm1 ⟨k.val, hk1⟩
  else if hk2 : k.val < 120 then wformThirdSymm2 ⟨k.val - 60, by omega⟩
  else wformThirdSymm3 ⟨k.val - 120, by omega⟩

/-- Unified `175`-element family of up-to-third-order spatial generalized symmetry operators in
`spatialOp`. -/
noncomputable def thirdSymmOp (k : Fin 175) : spatialOp :=
  evalWFormDiv (thirdSymmDenom k) (wformThirdSymm k)

/-- Definitional unfolding of `thirdSymmOp` via `evalWFormDiv` and `wformThirdSymm`. -/
theorem thirdSymmOp_def (k : Fin 175) :
    thirdSymmOp k = evalWFormDiv (thirdSymmDenom k) (wformThirdSymm k) := by rfl

/-- Alignment of `thirdSymmOp` with the first sixty-element batch when `k.val < 60`. -/
@[simp] theorem thirdSymmOp_of_lt_60 {k : Fin 175} (hk : k.val < 60) :
    thirdSymmOp k = thirdSymm1Op ⟨k.val, hk⟩ := by
  rw [thirdSymmOp_def, thirdSymm1Op_def]
  simp only [thirdSymmDenom, wformThirdSymm, hk, ↓reduceDIte]

/-- Alignment of `thirdSymmOp` with the second sixty-element batch when `60 ≤ k.val < 120`. -/
@[simp] theorem thirdSymmOp_of_ge_60_lt_120 {k : Fin 175} (hk1 : 60 ≤ k.val) (hk2 : k.val < 120) :
    thirdSymmOp k = thirdSymm2Op ⟨k.val - 60, by omega⟩ := by
  have hn1 : ¬ k.val < 60 := by omega
  rw [thirdSymmOp_def, thirdSymm2Op_def]
  simp only [thirdSymmDenom, wformThirdSymm, hn1, hk2, ↓reduceDIte]

/-- Alignment of `thirdSymmOp` with the final fifty-five-element batch when `120 ≤ k.val`. -/
@[simp] theorem thirdSymmOp_of_ge_120 {k : Fin 175} (hk : 120 ≤ k.val) :
    thirdSymmOp k = thirdSymm3Op ⟨k.val - 120, by omega⟩ := by
  have hn1 : ¬ k.val < 60 := by omega
  have hn2 : ¬ k.val < 120 := by omega
  rw [thirdSymmOp_def, thirdSymm3Op_def]
  simp only [thirdSymmDenom, wformThirdSymm, hn1, hn2, ↓reduceDIte]

/-- First-batch index alignment `thirdSymmOp ⟨k.val, _⟩ = thirdSymm1Op k`. -/
theorem thirdSymmOp_batch1 (k : Fin 60) :
    thirdSymmOp ⟨k.val, by omega⟩ = thirdSymm1Op k :=
  thirdSymmOp_of_lt_60 (k := ⟨k.val, by omega⟩) k.isLt

/-- Second-batch index alignment `thirdSymmOp ⟨k.val + 60, _⟩ = thirdSymm2Op k`. -/
theorem thirdSymmOp_batch2 (k : Fin 60) :
    thirdSymmOp ⟨k.val + 60, by omega⟩ = thirdSymm2Op k := by
  have hk1 : 60 ≤ (⟨k.val + 60, by omega⟩ : Fin 175).val := Nat.le_add_left 60 k.val
  have hk2 : (⟨k.val + 60, by omega⟩ : Fin 175).val < 120 := Nat.add_lt_add_right k.isLt 60
  rw [thirdSymmOp_of_ge_60_lt_120 hk1 hk2]
  exact congrArg thirdSymm2Op (Fin.ext (Nat.add_sub_cancel k.val 60))

/-- Third-batch index alignment `thirdSymmOp ⟨k.val + 120, _⟩ = thirdSymm3Op k`. -/
theorem thirdSymmOp_batch3 (k : Fin 55) :
    thirdSymmOp ⟨k.val + 120, by omega⟩ = thirdSymm3Op k := by
  have hk : 120 ≤ (⟨k.val + 120, by omega⟩ : Fin 175).val := Nat.le_add_left 120 k.val
  rw [thirdSymmOp_of_ge_120 hk]
  exact congrArg thirdSymm3Op (Fin.ext (Nat.add_sub_cancel k.val 120))

/-- Unified `175`-element family of spatial jet characteristics in `JetPoly`. -/
noncomputable def thirdSymmChar (k : Fin 175) : JetPoly := opToJetChar (thirdSymmOp k)

/-- Definitional unfolding of `thirdSymmChar` as `opToJetChar (thirdSymmOp k)`. -/
theorem thirdSymmChar_def (k : Fin 175) : thirdSymmChar k = opToJetChar (thirdSymmOp k) := by rfl

/-- Evaluation of `thirdSymmChar k` via `evalJetFormDiv`. -/
theorem thirdSymmChar_eq_evalJetFormDiv (k : Fin 175) :
    thirdSymmChar k = evalJetFormDiv (thirdSymmDenom k) (wformThirdSymm k) :=
  opToJetChar_evalWFormDiv (thirdSymmDenom k) (wformThirdSymm k)

/-- Alignment of `thirdSymmChar` with the first batch when `k.val < 60`. -/
@[simp] theorem thirdSymmChar_of_lt_60 {k : Fin 175} (hk : k.val < 60) :
    thirdSymmChar k = thirdSymm1Char ⟨k.val, hk⟩ :=
  congrArg opToJetChar (thirdSymmOp_of_lt_60 hk)

/-- Alignment of `thirdSymmChar` with the second batch when `60 ≤ k.val < 120`. -/
@[simp] theorem thirdSymmChar_of_ge_60_lt_120 {k : Fin 175} (hk1 : 60 ≤ k.val)
    (hk2 : k.val < 120) : thirdSymmChar k = thirdSymm2Char ⟨k.val - 60, by omega⟩ :=
  congrArg opToJetChar (thirdSymmOp_of_ge_60_lt_120 hk1 hk2)

/-- Alignment of `thirdSymmChar` with the third batch when `120 ≤ k.val`. -/
@[simp] theorem thirdSymmChar_of_ge_120 {k : Fin 175} (hk : 120 ≤ k.val) :
    thirdSymmChar k = thirdSymm3Char ⟨k.val - 120, by omega⟩ :=
  congrArg opToJetChar (thirdSymmOp_of_ge_120 hk)

/-- First-batch characteristic index alignment `thirdSymmChar ⟨k.val, _⟩ = thirdSymm1Char k`. -/
theorem thirdSymmChar_batch1 (k : Fin 60) :
    thirdSymmChar ⟨k.val, by omega⟩ = thirdSymm1Char k :=
  congrArg opToJetChar (thirdSymmOp_batch1 k)

/-- Second-batch characteristic alignment `thirdSymmChar ⟨k.val + 60, _⟩ = thirdSymm2Char k`. -/
theorem thirdSymmChar_batch2 (k : Fin 60) :
    thirdSymmChar ⟨k.val + 60, by omega⟩ = thirdSymm2Char k :=
  congrArg opToJetChar (thirdSymmOp_batch2 k)

/-- Third-batch characteristic alignment `thirdSymmChar ⟨k.val + 120, _⟩ = thirdSymm3Char k`. -/
theorem thirdSymmChar_batch3 (k : Fin 55) :
    thirdSymmChar ⟨k.val + 120, by omega⟩ = thirdSymm3Char k :=
  congrArg opToJetChar (thirdSymmOp_batch3 k)

/-! ### 2. Computable Spatial Derivative Order Bound and Heat Invariance -/

/-- Maximum total spatial derivative order `b₀ + b₁ + b₂` across all monomials of `f : WForm`. -/
def wformMaxOrder (f : WForm) : ℕ :=
  f.foldr (fun tc acc ↦ max (tc.1.b0 + tc.1.b1 + tc.1.b2) acc) 0

@[simp] theorem wformMaxOrder_nil : wformMaxOrder [] = 0 := by rfl

@[simp] theorem wformMaxOrder_cons (tc : WTerm × ℤ) (tl : WForm) :
    wformMaxOrder (tc :: tl) = max (tc.1.b0 + tc.1.b1 + tc.1.b2) (wformMaxOrder tl) := by rfl

private theorem symOrder_spatialXOp_pow (i : Fin 4) (k : ℕ) :
    symOrder (spatialXOp i ^ k) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ← Nat.le_zero]
    exact (symOrder_mul_le _ _).trans (by simp [ih])

private theorem symOrder_spatialDOp_pow_le (s : Fin 3) (k : ℕ) :
    symOrder (spatialDOp s ^ k) ≤ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    exact (symOrder_mul_le _ _).trans (by simp [symOrder_spatialDOp]; omega)

/-- Spatial differential order of a single normal-form monomial `evalWTerm t` is bounded by its
total derivative order `t.b0 + t.b1 + t.b2`. -/
theorem symOrder_evalWTerm_le (t : WTerm) :
    symOrder (evalWTerm t) ≤ t.b0 + t.b1 + t.b2 := by
  change symOrder (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 *
    spatialXOp 3 ^ t.a3 * spatialDOp 0 ^ t.b0 * spatialDOp 1 ^ t.b1 * spatialDOp 2 ^ t.b2) ≤
    t.b0 + t.b1 + t.b2
  have hx1 : symOrder (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1) = 0 :=
    Nat.le_zero.mp ((symOrder_mul_le _ _).trans (by
      rw [symOrder_spatialXOp_pow, symOrder_spatialXOp_pow]))
  have hx2 : symOrder (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2) = 0 :=
    Nat.le_zero.mp ((symOrder_mul_le _ _).trans (by rw [hx1, symOrder_spatialXOp_pow]))
  have hx3 : symOrder (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 *
      spatialXOp 3 ^ t.a3) = 0 :=
    Nat.le_zero.mp ((symOrder_mul_le _ _).trans (by rw [hx2, symOrder_spatialXOp_pow]))
  have hd0 : symOrder (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 *
      spatialXOp 3 ^ t.a3 * spatialDOp 0 ^ t.b0) ≤ t.b0 :=
    (symOrder_mul_le _ _).trans (by
      rw [hx3, zero_add]; exact symOrder_spatialDOp_pow_le 0 t.b0)
  have hd1 : symOrder (spatialXOp 0 ^ t.a0 * spatialXOp 1 ^ t.a1 * spatialXOp 2 ^ t.a2 *
      spatialXOp 3 ^ t.a3 * spatialDOp 0 ^ t.b0 * spatialDOp 1 ^ t.b1) ≤ t.b0 + t.b1 :=
    (symOrder_mul_le _ _).trans (Nat.add_le_add hd0 (symOrder_spatialDOp_pow_le 1 t.b1))
  exact (symOrder_mul_le _ _).trans (Nat.add_le_add hd1 (symOrder_spatialDOp_pow_le 2 t.b2))

/-- Spatial differential order of `evalWForm f` is bounded by any upper bound on
`wformMaxOrder f`. -/
theorem symOrder_evalWForm_le {f : WForm} {n : ℕ} (h : wformMaxOrder f ≤ n) :
    symOrder (evalWForm f) ≤ n := by
  induction f with
  | nil => rw [evalWForm_nil, symOrder_zero]; exact Nat.zero_le n
  | cons tc tl ih =>
    have hcons : evalWForm (tc :: tl) = (tc.2 : ℝ) • evalWTerm tc.1 + evalWForm tl := rfl
    rw [wformMaxOrder_cons, max_le_iff] at h
    rw [hcons]
    refine (symOrder_add_le _ _).trans (max_le ?_ (ih h.2))
    exact (symOrder_smul_le _ _).trans ((symOrder_evalWTerm_le tc.1).trans h.1)

/-- Spatial differential order of `evalWFormDiv d f` is bounded by any upper bound on
`wformMaxOrder f`. -/
theorem symOrder_evalWFormDiv_le {d : ℕ} {f : WForm} {n : ℕ} (h : wformMaxOrder f ≤ n) :
    symOrder (evalWFormDiv d f) ≤ n := by
  have hdiv : evalWFormDiv d f = (d : ℝ)⁻¹ • evalWForm f := rfl
  rw [hdiv]
  exact (symOrder_smul_le _ _).trans (symOrder_evalWForm_le h)

private theorem wformMaxOrder_wformFirstSymm :
    ∀ k : Fin 10, wformMaxOrder (wformFirstSymm k) ≤ 1 := by decide

private theorem wformMaxOrder_wformSecondSymm :
    ∀ k : Fin 50, wformMaxOrder (wformSecondSymm k) ≤ 2 := by decide

private theorem wformMaxOrder_wformThirdSymm1 :
    ∀ k : Fin 60, wformMaxOrder (wformThirdSymm1 k) ≤ 3 := by decide

private theorem wformMaxOrder_wformThirdSymm2 :
    ∀ k : Fin 60, wformMaxOrder (wformThirdSymm2 k) ≤ 3 := by decide

private theorem wformMaxOrder_wformThirdSymm3 :
    ∀ k : Fin 55, wformMaxOrder (wformThirdSymm3 k) ≤ 3 := by decide

private theorem wformThirdSymm_lift (P : WForm → Prop)
    (h1 : ∀ k : Fin 60, P (wformThirdSymm1 k))
    (h2 : ∀ k : Fin 60, P (wformThirdSymm2 k))
    (h3 : ∀ k : Fin 55, P (wformThirdSymm3 k)) (k : Fin 175) :
    P (wformThirdSymm k) := by
  by_cases hk1 : k.val < 60
  · simp only [wformThirdSymm, hk1, ↓reduceDIte]; exact h1 ⟨k.val, hk1⟩
  · by_cases hk2 : k.val < 120
    · simp only [wformThirdSymm, hk1, hk2, ↓reduceDIte]; exact h2 ⟨k.val - 60, by omega⟩
    · simp only [wformThirdSymm, hk1, hk2, ↓reduceDIte]; exact h3 ⟨k.val - 120, by omega⟩

private theorem wformMaxOrder_wformThirdSymm (k : Fin 175) :
    wformMaxOrder (wformThirdSymm k) ≤ 3 :=
  wformThirdSymm_lift (fun f ↦ wformMaxOrder f ≤ 3) wformMaxOrder_wformThirdSymm1
    wformMaxOrder_wformThirdSymm2 wformMaxOrder_wformThirdSymm3 k

/-- Every operator `thirdSymmOp k` (`k : Fin 175`) has spatial differential order at most `3`. -/
theorem symOrder_thirdSymmOp_le_three (k : Fin 175) : symOrder (thirdSymmOp k) ≤ 3 :=
  symOrder_evalWFormDiv_le (wformMaxOrder_wformThirdSymm k)

/-- Computable normal-form verification that `[heatOp, wformThirdSymm k] = 0` for all
`k : Fin 175`. -/
theorem wformHeatComm_wformThirdSymm (k : Fin 175) : wformHeatComm (wformThirdSymm k) = [] :=
  wformThirdSymm_lift (fun f ↦ wformHeatComm f = []) wformHeatComm_wformThirdSymm1
    wformHeatComm_wformThirdSymm2 wformHeatComm_wformThirdSymm3 k

/-- Every operator `thirdSymmOp k` (`k : Fin 175`) has vanishing heat commutator in `spatialOp`. -/
theorem heatCommutator_thirdSymmOp (k : Fin 175) : heatCommutator (thirdSymmOp k) = 0 :=
  heatCommutator_evalWFormDiv_eq_zero (wformHeatComm_wformThirdSymm k)

/-- Every characteristic `thirdSymmChar k` (`k : Fin 175`) satisfies the heat-invariance condition
`IsInvariantJetPoly`. -/
theorem isInvariantJetPoly_thirdSymmChar (k : Fin 175) :
    IsInvariantJetPoly (thirdSymmChar k) := by
  rw [thirdSymmChar_eq_evalJetFormDiv]
  exact isInvariantJetPoly_evalJetFormDiv_of_heatComm (wformHeatComm_wformThirdSymm k)

/-- Every operator `thirdSymmOp k` (`k : Fin 175`) maps smooth heat solutions to smooth heat
solutions. -/
theorem preserves_heatSolution_thirdSymmOp (k : Fin 175) {u : (Fin 4 → ℝ) → ℝ}
    (hu : IsHeatSolution u) :
    IsHeatSolution (evalWeylOp (spatialToWeyl (thirdSymmOp k)) u) :=
  preserves_heatSolution_evalWFormDiv (wformHeatComm_wformThirdSymm k) hu

/-- Every first-order symmetry operator `firstSymmOp k` (`k : Fin 10`) belongs to
`heatSymmSpace 1`. -/
theorem firstSymmOp_mem_heatSymmSpace (k : Fin 10) : firstSymmOp k ∈ heatSymmSpace 1 := by
  refine (mem_heatSymmSpace_iff 1 (firstSymmOp k)).mpr ⟨heatCommutator_firstSymmOp k, ?_⟩
  rw [← evalWForm_wformFirstSymm]
  exact symOrder_evalWForm_le (wformMaxOrder_wformFirstSymm k)

/-- Every second-order symmetry operator `secondSymmOp k` (`k : Fin 50`) belongs to
`heatSymmSpace 2`. -/
theorem secondSymmOp_mem_heatSymmSpace (k : Fin 50) : secondSymmOp k ∈ heatSymmSpace 2 := by
  refine (mem_heatSymmSpace_iff 2 (secondSymmOp k)).mpr ⟨heatCommutator_secondSymmOp k, ?_⟩
  rw [secondSymmOp_def]
  exact symOrder_evalWForm_le (wformMaxOrder_wformSecondSymm k)

/-- Every up-to-third-order symmetry operator `thirdSymmOp k` (`k : Fin 175`) belongs to
`heatSymmSpace 3`. -/
theorem thirdSymmOp_mem_heatSymmSpace (k : Fin 175) : thirdSymmOp k ∈ heatSymmSpace 3 :=
  (mem_heatSymmSpace_iff 3 (thirdSymmOp k)).mpr
    ⟨heatCommutator_thirdSymmOp k, symOrder_thirdSymmOp_le_three k⟩

/-! ### 3. Full `175`-Element Linear Independence and Exact Spanning of `heatSymmSpace` -/

private def thirdSymmPivotsA : List (Fin 175 × WTerm) :=
  [(19, ⟨0,0,0,0,0,0,0⟩), (64, ⟨0,0,0,0,0,0,1⟩), (124, ⟨0,0,0,0,0,0,2⟩), (174, ⟨0,0,0,0,0,0,3⟩),
   (54, ⟨0,0,0,0,0,1,0⟩), (120, ⟨0,0,0,0,0,1,1⟩), (173, ⟨0,0,0,0,0,1,2⟩), (113, ⟨0,0,0,0,0,2,0⟩),
   (171, ⟨0,0,0,0,0,2,1⟩), (168, ⟨0,0,0,0,0,3,0⟩), (38, ⟨0,0,0,0,1,0,0⟩), (103, ⟨0,0,0,0,1,0,1⟩),
   (164, ⟨0,0,0,0,1,0,2⟩), (94, ⟨0,0,0,0,1,1,0⟩), (161, ⟨0,0,0,0,1,1,1⟩), (156, ⟨0,0,0,0,1,2,0⟩),
   (80, ⟨0,0,0,0,2,0,0⟩), (149, ⟨0,0,0,0,2,0,1⟩), (143, ⟨0,0,0,0,2,1,0⟩), (134, ⟨0,0,0,0,3,0,0⟩),
   (17, ⟨0,0,0,1,0,0,0⟩), (59, ⟨0,0,0,1,0,0,1⟩), (121, ⟨0,0,0,1,0,0,2⟩), (52, ⟨0,0,0,1,0,1,0⟩),
   (118, ⟨0,0,0,1,0,1,1⟩), (172, ⟨0,0,0,1,0,1,2⟩), (112, ⟨0,0,0,1,0,2,0⟩), (170, ⟨0,0,0,1,0,2,1⟩),
   (167, ⟨0,0,0,1,0,3,0⟩), (36, ⟨0,0,0,1,1,0,0⟩), (101, ⟨0,0,0,1,1,0,1⟩), (162, ⟨0,0,0,1,1,0,2⟩),
   (92, ⟨0,0,0,1,1,1,0⟩), (160, ⟨0,0,0,1,1,1,1⟩), (155, ⟨0,0,0,1,1,2,0⟩), (78, ⟨0,0,0,1,2,0,0⟩),
   (147, ⟨0,0,0,1,2,0,1⟩), (141, ⟨0,0,0,1,2,1,0⟩), (132, ⟨0,0,0,1,3,0,0⟩), (15, ⟨0,0,0,2,0,0,0⟩),
   (56, ⟨0,0,0,2,0,0,1⟩), (50, ⟨0,0,0,2,0,1,0⟩), (34, ⟨0,0,0,2,1,0,0⟩), (99, ⟨0,0,0,2,1,0,1⟩),
   (90, ⟨0,0,0,2,1,1,0⟩), (76, ⟨0,0,0,2,2,0,0⟩), (145, ⟨0,0,0,2,2,0,1⟩), (139, ⟨0,0,0,2,2,1,0⟩),
   (130, ⟨0,0,0,2,3,0,0⟩), (13, ⟨0,0,0,3,0,0,0⟩), (49, ⟨0,0,0,3,0,1,0⟩), (33, ⟨0,0,0,3,1,0,0⟩),
   (89, ⟨0,0,0,3,1,1,0⟩), (74, ⟨0,0,0,3,2,0,0⟩), (138, ⟨0,0,0,3,2,1,0⟩), (128, ⟨0,0,0,3,3,0,0⟩),
   (12, ⟨0,0,1,0,0,0,0⟩), (62, ⟨0,0,1,0,0,0,1⟩), (123, ⟨0,0,1,0,0,0,2⟩), (48, ⟨0,0,1,0,0,1,0⟩)]

private def thirdSymmPivotsB : List (Fin 175 × WTerm) :=
  [(116, ⟨0,0,1,0,0,1,1⟩), (106, ⟨0,0,1,0,0,2,0⟩), (32, ⟨0,0,1,0,1,0,0⟩), (102, ⟨0,0,1,0,1,0,1⟩),
   (163, ⟨0,0,1,0,1,0,2⟩), (93, ⟨0,0,1,0,1,1,0⟩), (159, ⟨0,0,1,0,1,1,1⟩), (152, ⟨0,0,1,0,1,2,0⟩),
   (79, ⟨0,0,1,0,2,0,0⟩), (148, ⟨0,0,1,0,2,0,1⟩), (142, ⟨0,0,1,0,2,1,0⟩), (133, ⟨0,0,1,0,3,0,0⟩),
   (10, ⟨0,0,1,1,0,0,0⟩), (57, ⟨0,0,1,1,0,0,1⟩), (47, ⟨0,0,1,1,0,1,0⟩), (115, ⟨0,0,1,1,0,1,1⟩),
   (105, ⟨0,0,1,1,0,2,0⟩), (30, ⟨0,0,1,1,1,0,0⟩), (100, ⟨0,0,1,1,1,0,1⟩), (91, ⟨0,0,1,1,1,1,0⟩),
   (158, ⟨0,0,1,1,1,1,1⟩), (151, ⟨0,0,1,1,1,2,0⟩), (77, ⟨0,0,1,1,2,0,0⟩), (146, ⟨0,0,1,1,2,0,1⟩),
   (140, ⟨0,0,1,1,2,1,0⟩), (131, ⟨0,0,1,1,3,0,0⟩), (8, ⟨0,0,1,2,0,0,0⟩), (28, ⟨0,0,1,2,1,0,0⟩),
   (75, ⟨0,0,1,2,2,0,0⟩), (129, ⟨0,0,1,2,3,0,0⟩), (7, ⟨0,0,2,0,0,0,0⟩), (60, ⟨0,0,2,0,0,0,1⟩),
   (44, ⟨0,0,2,0,0,1,0⟩), (27, ⟨0,0,2,0,1,0,0⟩), (6, ⟨0,0,2,1,0,0,0⟩), (43, ⟨0,0,2,1,0,1,0⟩),
   (26, ⟨0,0,2,1,1,0,0⟩), (4, ⟨0,0,3,0,0,0,0⟩), (24, ⟨0,0,3,0,1,0,0⟩), (18, ⟨0,1,0,0,0,0,0⟩),
   (63, ⟨0,1,0,0,0,0,1⟩), (122, ⟨0,1,0,0,0,0,2⟩), (53, ⟨0,1,0,0,0,1,0⟩), (119, ⟨0,1,0,0,0,1,1⟩),
   (157, ⟨0,0,0,2,1,1,1⟩), (111, ⟨0,1,0,0,0,2,0⟩), (37, ⟨0,1,0,0,1,0,0⟩), (73, ⟨0,0,2,0,2,0,0⟩),
   (97, ⟨0,1,0,0,1,0,1⟩), (144, ⟨0,0,2,0,2,0,1⟩), (169, ⟨0,0,0,2,0,2,1⟩), (88, ⟨0,1,0,0,1,1,0⟩),
   (137, ⟨0,0,2,0,2,1,0⟩), (166, ⟨0,0,0,2,0,3,0⟩), (70, ⟨0,1,0,0,2,0,0⟩), (127, ⟨0,0,2,0,3,0,0⟩),
   (154, ⟨0,0,0,2,1,2,0⟩), (16, ⟨0,1,0,1,0,0,0⟩), (58, ⟨0,1,0,1,0,0,1⟩), (51, ⟨0,1,0,1,0,1,0⟩)]

private def thirdSymmPivotsC : List (Fin 175 × WTerm) :=
  [(117, ⟨0,1,0,1,0,1,1⟩), (110, ⟨0,1,0,1,0,2,0⟩), (35, ⟨0,1,0,1,1,0,0⟩), (72, ⟨0,0,2,1,2,0,0⟩),
   (95, ⟨0,1,0,1,1,0,1⟩), (87, ⟨0,1,0,1,1,1,0⟩), (136, ⟨0,0,2,1,2,1,0⟩), (165, ⟨0,0,0,3,0,3,0⟩),
   (68, ⟨0,1,0,1,2,0,0⟩), (98, ⟨0,0,2,0,1,0,1⟩), (125, ⟨0,0,2,1,3,0,0⟩), (153, ⟨0,0,0,3,1,2,0⟩),
   (14, ⟨0,1,0,2,0,0,0⟩), (66, ⟨0,1,0,2,2,0,0⟩), (11, ⟨0,1,1,0,0,0,0⟩), (61, ⟨0,1,1,0,0,0,1⟩),
   (46, ⟨0,1,1,0,0,1,0⟩), (31, ⟨0,1,1,0,1,0,0⟩), (71, ⟨0,0,3,0,2,0,0⟩), (104, ⟨0,0,1,2,0,2,0⟩),
   (96, ⟨0,1,1,0,1,0,1⟩), (114, ⟨0,0,0,2,0,1,1⟩), (86, ⟨0,1,1,0,1,1,0⟩), (109, ⟨0,0,0,2,0,2,0⟩),
   (135, ⟨0,0,1,2,2,1,0⟩), (69, ⟨0,1,1,0,2,0,0⟩), (84, ⟨0,0,2,0,1,1,0⟩), (126, ⟨0,0,3,0,3,0,0⟩),
   (150, ⟨0,0,1,2,1,2,0⟩), (9, ⟨0,1,1,1,0,0,0⟩), (45, ⟨0,1,1,1,0,1,0⟩), (29, ⟨0,1,1,1,1,0,0⟩),
   (85, ⟨0,1,1,1,1,1,0⟩), (108, ⟨0,0,0,3,0,2,0⟩), (67, ⟨0,1,1,1,2,0,0⟩), (83, ⟨0,0,2,1,1,1,0⟩),
   (5, ⟨0,1,2,0,0,0,0⟩), (25, ⟨0,1,2,0,1,0,0⟩), (39, ⟨0,0,1,2,0,1,0⟩), (3, ⟨0,2,0,0,0,0,0⟩),
   (22, ⟨0,1,0,2,1,0,0⟩), (55, ⟨0,2,0,0,0,0,1⟩), (42, ⟨0,2,0,0,0,1,0⟩), (82, ⟨0,1,0,2,1,1,0⟩),
   (23, ⟨0,2,0,0,1,0,0⟩), (65, ⟨0,1,2,0,2,0,0⟩), (81, ⟨0,0,1,2,1,1,0⟩), (107, ⟨0,1,0,2,0,2,0⟩),
   (2, ⟨0,2,0,1,0,0,0⟩), (40, ⟨0,2,0,1,0,1,0⟩), (21, ⟨0,2,0,1,1,0,0⟩), (1, ⟨0,2,1,0,0,0,0⟩),
   (20, ⟨0,2,1,0,1,0,0⟩), (41, ⟨0,1,0,2,0,1,0⟩), (0, ⟨0,3,0,0,0,0,0⟩)]

private def thirdSymmPivots : List (Fin 175 × WTerm) :=
  thirdSymmPivotsA ++ thirdSymmPivotsB ++ thirdSymmPivotsC

private theorem length_thirdSymmPivotsA : thirdSymmPivotsA.length = 60 := by decide
private theorem length_thirdSymmPivotsB : thirdSymmPivotsB.length = 60 := by decide
private theorem length_thirdSymmPivotsC : thirdSymmPivotsC.length = 55 := by decide

private theorem length_thirdSymmPivots : thirdSymmPivots.length = 175 := by
  change (thirdSymmPivotsA ++ thirdSymmPivotsB ++ thirdSymmPivotsC).length = 175
  rw [List.length_append, List.length_append, length_thirdSymmPivotsA, length_thirdSymmPivotsB,
    length_thirdSymmPivotsC]

private def checkCovSlice (lo hi : ℕ) : Bool :=
  (List.range' lo (hi - lo)).all fun n ↦
    if h : n < 175 then thirdSymmPivots.any (fun p ↦ p.1 == ⟨n, h⟩) else true

private theorem checkCov_0 : checkCovSlice 0 60 = true := by decide
private theorem checkCov_60 : checkCovSlice 60 120 = true := by decide
private theorem checkCov_120 : checkCovSlice 120 175 = true := by decide

private theorem cov_thirdSymmPivots (k : Fin 175) :
    thirdSymmPivots.any (fun p ↦ p.1 == k) = true := by
  have hmem (lo hi : ℕ) (h : checkCovSlice lo hi = true) (hlo : lo ≤ k.val) (hhi : k.val < hi) :
      thirdSymmPivots.any (fun p ↦ p.1 == k) = true := by
    have hk : k.val ∈ List.range' lo (hi - lo) :=
      List.mem_range'.mpr ⟨k.val - lo, by omega, by omega⟩
    have hall := (List.all_eq_true.mp h) k.val hk
    simpa [k.isLt] using hall
  rcases (by omega : k.val < 60 ∨ (60 ≤ k.val ∧ k.val < 120) ∨ 120 ≤ k.val) with h | ⟨h1, h2⟩ | h
  · exact hmem 0 60 checkCov_0 (Nat.zero_le _) h
  · exact hmem 60 120 checkCov_60 h1 h2
  · exact hmem 120 175 checkCov_120 h k.isLt

private def checkTriAt (ps : List (WForm × WTerm)) (i : ℕ) : Bool :=
  match ps.drop i with
  | [] => true
  | (wf, t) :: rest => (wformCoeff t wf != 0) && rest.all (fun gp ↦ wformCoeff t gp.1 == 0)

private def checkTriSlice (lo hi : ℕ) : Bool :=
  let ps := thirdSymmPivots.map fun p ↦ (wformThirdSymm p.1, p.2)
  (List.range' lo (hi - lo)).all (checkTriAt ps)

private theorem checkTri_0 : checkTriSlice 0 25 = true := by decide
private theorem checkTri_25 : checkTriSlice 25 50 = true := by decide
private theorem checkTri_50 : checkTriSlice 50 75 = true := by decide
private theorem checkTri_75 : checkTriSlice 75 100 = true := by decide
private theorem checkTri_100 : checkTriSlice 100 125 = true := by decide
private theorem checkTri_125 : checkTriSlice 125 150 = true := by decide
private theorem checkTri_150 : checkTriSlice 150 175 = true := by decide

private theorem checkTriangularForms_of_forall_drop :
    ∀ (ps : List (WForm × WTerm)),
      (∀ i < ps.length, checkTriAt ps i = true) → checkTriangularForms ps = true
  | [], _ => rfl
  | (wf, t) :: rest, hall => by
    have h0 : checkTriAt ((wf, t) :: rest) 0 = true := hall 0 (Nat.succ_pos _)
    have hrest : checkTriangularForms rest = true :=
      checkTriangularForms_of_forall_drop rest fun i hi ↦
        hall (i + 1) (Nat.succ_lt_succ hi)
    change ((wformCoeff t wf != 0) && rest.all (fun gp ↦ wformCoeff t gp.1 == 0) &&
      checkTriangularForms rest) = true
    change ((wformCoeff t wf != 0) && rest.all (fun gp ↦ wformCoeff t gp.1 == 0)) = true at h0
    rw [h0, hrest]; rfl

private theorem isValidTriangularPivots_thirdSymm :
    isValidTriangularPivots 175 wformThirdSymm thirdSymmPivots = true := by
  have hcov : (List.finRange 175).all (fun k ↦ thirdSymmPivots.any (fun p ↦ p.1 == k)) = true :=
    List.all_eq_true.mpr fun k _ ↦ cov_thirdSymmPivots k
  have hlen : (thirdSymmPivots.map fun p ↦ (wformThirdSymm p.1, p.2)).length = 175 := by
    rw [List.length_map, length_thirdSymmPivots]
  have htri : checkTriangularForms (thirdSymmPivots.map fun p ↦ (wformThirdSymm p.1, p.2)) =
      true := by
    refine checkTriangularForms_of_forall_drop _ fun i hi ↦ ?_
    rw [hlen] at hi
    have hstep (lo hi' : ℕ) (hs : checkTriSlice lo hi' = true) (hlo : lo ≤ i) (hhi : i < hi') :
        checkTriAt (thirdSymmPivots.map fun p ↦ (wformThirdSymm p.1, p.2)) i = true :=
      (List.all_eq_true.mp hs) i (List.mem_range'.mpr ⟨i - lo, by omega, by omega⟩)
    rcases (by omega : i < 25 ∨ (25 ≤ i ∧ i < 50) ∨ (50 ≤ i ∧ i < 75) ∨
        (75 ≤ i ∧ i < 100) ∨ (100 ≤ i ∧ i < 125) ∨ (125 ≤ i ∧ i < 150) ∨ 150 ≤ i) with
      h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | h
    · exact hstep 0 25 checkTri_0 (Nat.zero_le _) h
    · exact hstep 25 50 checkTri_25 h1 h2
    · exact hstep 50 75 checkTri_50 h1 h2
    · exact hstep 75 100 checkTri_75 h1 h2
    · exact hstep 100 125 checkTri_100 h1 h2
    · exact hstep 125 150 checkTri_125 h1 h2
    · exact hstep 150 175 checkTri_150 h hi
  change ((List.finRange 175).all (fun k ↦ thirdSymmPivots.any (fun p ↦ p.1 == k)) &&
    checkTriangularForms (thirdSymmPivots.map fun p ↦ (wformThirdSymm p.1, p.2))) = true
  rw [hcov, htri]; rfl

/-- All `175` up-to-third-order symmetry operators `thirdSymmOp : Fin 175 → spatialOp` are
`ℝ`-linearly independent. -/
theorem linearIndependent_thirdSymmOp : LinearIndependent ℝ thirdSymmOp :=
  linearIndependent_evalWFormDiv_of_pivots thirdSymmDenom wformThirdSymm thirdSymmPivots
    thirdSymmDenom_ne_zero isValidTriangularPivots_thirdSymm

/-- All `175` up-to-third-order jet characteristics `thirdSymmChar : Fin 175 → JetPoly` are
`ℝ`-linearly independent. -/
theorem linearIndependent_thirdSymmChar : LinearIndependent ℝ thirdSymmChar :=
  linearIndependent_thirdSymmOp.map' opToJetChar
    (LinearMap.ker_eq_bot.mpr opToJetChar_injective)

/-- The `ℝ`-span of the `175` operators `thirdSymmOp` in `spatialOp` has exact dimension `175`. -/
theorem finrank_span_thirdSymmOp :
    Module.finrank ℝ (Submodule.span ℝ (Set.range thirdSymmOp)) = 175 := by
  rw [finrank_span_eq_card linearIndependent_thirdSymmOp, Fintype.card_fin]

/-- The `ℝ`-span of the `175` jet characteristics `thirdSymmChar` in `JetPoly` has exact dimension
`175`. -/
theorem finrank_span_thirdSymmChar :
    Module.finrank ℝ (Submodule.span ℝ (Set.range thirdSymmChar)) = 175 := by
  rw [finrank_span_eq_card linearIndependent_thirdSymmChar, Fintype.card_fin]

/-- The ten explicit first-order symmetry operators `firstSymmOp` span `heatSymmSpace 1`. -/
theorem span_firstSymmOp_eq_heatSymmSpace_one :
    Submodule.span ℝ (Set.range firstSymmOp) = heatSymmSpace 1 :=
  span_firstSymmOp_eq_recOpWordSpan_one.trans (recOpWordSpan_eq_heatSymmSpace 1)

/-- The fifty explicit second-order symmetry operators `secondSymmOp` span `heatSymmSpace 2`. -/
theorem span_secondSymmOp_eq_heatSymmSpace_two :
    Submodule.span ℝ (Set.range secondSymmOp) = heatSymmSpace 2 :=
  span_secondSymmOp_eq_recOpWordSpan_two.trans (recOpWordSpan_eq_heatSymmSpace 2)

/-- The `175` explicit up-to-third-order symmetry operators `thirdSymmOp` span
`heatSymmSpace 3`. -/
theorem span_thirdSymmOp_eq_heatSymmSpace_three :
    Submodule.span ℝ (Set.range thirdSymmOp) = heatSymmSpace 3 := by
  have hfin : FiniteDimensional ℝ (heatSymmSpace 3) :=
    FiniteDimensional.of_finrank_pos (by rw [finrank_heatSymmSpace_small.2.2.2.1]; decide)
  refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨k, rfl⟩
    exact thirdSymmOp_mem_heatSymmSpace k
  · rw [finrank_span_thirdSymmOp, finrank_heatSymmSpace_small.2.2.2.1]

/-- The `175` explicit jet characteristics `thirdSymmChar` span `invariantJetPolySpace 3`. -/
theorem span_thirdSymmChar_eq_invariantJetPolySpace_three :
    Submodule.span ℝ (Set.range thirdSymmChar) = invariantJetPolySpace 3 := by
  have hcomp : thirdSymmChar = opToJetChar ∘ thirdSymmOp := rfl
  have hinv : invariantJetPolySpace 3 = (heatSymmSpace 3).map opToJetChar := rfl
  rw [hcomp, hinv, Set.range_comp, ← Submodule.map_span, span_thirdSymmOp_eq_heatSymmSpace_three]

/-- Every explicit third-order symmetry operator `thirdSymmOp k` (`k : Fin 175`) belongs to the
recursion-word span `recOpWordSpan 3` generated by products of at most three recursion operators. -/
theorem thirdSymmOp_mem_recOpWordSpan_three (k : Fin 175) :
    thirdSymmOp k ∈ recOpWordSpan 3 := by
  rw [recOpWordSpan_eq_heatSymmSpace 3]
  exact thirdSymmOp_mem_heatSymmSpace k

end Papers.arxiv_1712_02117
