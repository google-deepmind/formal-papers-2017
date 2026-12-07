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

public import Papers.arxiv_1712_02117.DimensionCombinatorics
public import Papers.arxiv_1712_02117.RecursionOperators

import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Spatial Differential Order, Plücker Operators, and Symbol Evaluation at Zero

This module formalizes the spatial differential order filtration and symmetry hierarchy submodules
`heatSymmSpace n`, the ten Plücker operators `pluckerOp` and non-commutative tableau products
`ssytOp` together with their five quadratic Plücker commutation and straightening relations, the
`t = 0` symbol map `evalAtZero : spatialOp →ₗ[ℝ] MvPolynomial (Fin 6) ℝ`, linear independence of
`ssytOp`, injectivity of `evalAtZero` on the heat commutator kernel, and the nilpotency PDE
`e21_pow_bihomog_top_eq_zero` on top bihomogeneous symbol components, under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `spatialOrderOf`, `symOrder`, `heatSymmSpace`: spatial derivative order on `spatialOp` and the
  `ℝ`-submodule of generalized symmetries of spatial order at most `n`.
- `pluckerOp`, `ssytOp`, `pluckerOp_crossing_comm_and_rel`, `pluckerOp_crossing_forall`: the ten
  Plücker recursion operators, ordered tableau operator products, and the five quadratic Plücker
  commutation and straightening relations.
- `evalAtZero`, `evalAtZero_pluckerOp`, `IsHomogLead`, `ssytDeg`, `isHomogLead_evalAtZero_ssytOp`,
  `linearIndependent_ssytOp`: specialization of spatial symbols at `t = 0`, principal-symbol
  correspondence with `ssytAffineProd`, and `ℝ`-linear independence of `ssytOp`.
- `sliceAtT`, `sliceAtT_heatCommutator`, `evalAtZero_injective_on_heatKernel`, `bihomogPart`,
  `e21Deriv`, `e21_pow_bihomog_top_eq_zero`: `t`-slice recurrence, injectivity of `evalAtZero` on
  `heatCommutator` kernel elements, and iterated nilpotency of `e21Deriv` on top bihomogeneous
  symbol components.

## Source correspondence

- `main.tex`, Section 1 (`Proposition 1.1`), Section 2.1
  (recursion operators), Section 2.2 (first- and second-order dependencies), and Section 2.5
  (`N(n)` hierarchy basis).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

/-! ### 1. Spatial differential order and symmetry hierarchy submodules -/

/-- Total spatial derivative order `α 1 + α 2 + α 3` of a spacetime multi-index `α : Fin 4 →₀ ℕ`. -/
@[expose]
def spatialOrderOf (α : Fin 4 →₀ ℕ) : ℕ := α 1 + α 2 + α 3

theorem spatialOrderOf_def (α : Fin 4 →₀ ℕ) : spatialOrderOf α = α 1 + α 2 + α 3 := by rfl
@[simp] theorem spatialOrderOf_zero : spatialOrderOf 0 = 0 := by rfl

private theorem spatialOrderOf_add (α β : Fin 4 →₀ ℕ) :
    spatialOrderOf (α + β) = spatialOrderOf α + spatialOrderOf β := by
  simp only [spatialOrderOf, Finsupp.add_apply]; omega

@[simp] theorem spatialOrderOf_single_succ (s : Fin 3) (d : ℕ) :
    spatialOrderOf (Finsupp.single s.succ d) = d := by fin_cases s <;> simp [spatialOrderOf]

private noncomputable def weylOrder (L : WeylOp) : ℕ := (weylSymbol L).support.sup spatialOrderOf

/-- Spatial differential order of `R : spatialOp`, defined via the supremum of `spatialOrderOf`
over the PBW symbol support of `spatialToWeyl R`. -/
@[expose]
noncomputable def symOrder (R : spatialOp) : ℕ :=
  (weylSymbol (spatialToWeyl R)).support.sup spatialOrderOf

theorem symOrder_def (R : spatialOp) :
    symOrder R = (weylSymbol (spatialToWeyl R)).support.sup spatialOrderOf := by rfl

theorem symOrder_le_iff (R : spatialOp) (n : ℕ) :
    symOrder R ≤ n ↔ ∀ α ∈ (weylSymbol (spatialToWeyl R)).support, spatialOrderOf α ≤ n :=
  Finset.sup_le_iff

@[simp] theorem symOrder_zero : symOrder 0 = 0 := by simp [symOrder, spatialToWeyl_zero]

@[simp] theorem symOrder_one : symOrder 1 = 0 := by
  rw [← Nat.le_zero, symOrder_le_iff]; intro α hα
  rw [spatialToWeyl_one, weylSymbol_one, ← MvPolynomial.C_1, MvPolynomial.C_apply] at hα
  simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]

private theorem weylOrder_add_le (L₁ L₂ : WeylOp) :
    weylOrder (L₁ + L₂) ≤ max (weylOrder L₁) (weylOrder L₂) := by
  refine Finset.sup_le fun α hα ↦ ?_; rw [weylSymbol_add] at hα
  exact (Finset.mem_union.mp (MvPolynomial.support_add hα)).elim
    (fun h ↦ le_max_of_le_left (Finset.le_sup h)) (fun h ↦ le_max_of_le_right (Finset.le_sup h))

/-- Subadditivity of `symOrder` under operator addition. -/
theorem symOrder_add_le (R₁ R₂ : spatialOp) :
    symOrder (R₁ + R₂) ≤ max (symOrder R₁) (symOrder R₂) :=
  weylOrder_add_le (spatialToWeyl R₁) (spatialToWeyl R₂)

/-- Scalar multiplication does not increase `symOrder`. -/
theorem symOrder_smul_le (r : ℝ) (R : spatialOp) : symOrder (r • R) ≤ symOrder R := by
  rw [symOrder_le_iff]; intro α hα; rw [spatialToWeyl_smul, weylSymbol_smul] at hα
  exact Finset.le_sup (MvPolynomial.support_smul hα)

@[simp] theorem symOrder_neg (R : spatialOp) : symOrder (-R) = symOrder R :=
  le_antisymm (by rw [← neg_one_smul ℝ R]; exact symOrder_smul_le (-1 : ℝ) R)
    (by have h := symOrder_smul_le (-1 : ℝ) (-R); rwa [neg_one_smul, neg_neg] at h)

/-- Coordinate multiplication operators in `spatialOp` have spatial differential order `0`. -/
@[simp] theorem symOrder_spatialXOp (i : Fin 4) : symOrder (spatialXOp i) = 0 := by
  rw [← Nat.le_zero, symOrder_le_iff]; intro α hα
  rw [spatialToWeyl_spatialXOp, weylSymbol_xOp, MvPolynomial.C_apply] at hα
  simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]

/-- First-order spatial derivative operators have spatial differential order `1`. -/
@[simp] theorem symOrder_spatialDOp (s : Fin 3) : symOrder (spatialDOp s) = 1 := by
  apply le_antisymm
  · rw [symOrder_le_iff]; intro α hα
    rw [spatialToWeyl_spatialDOp, weylSymbol_dOp, MvPolynomial.X] at hα
    simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hα)]
  · have hm : Finsupp.single s.succ 1 ∈ (weylSymbol (spatialToWeyl (spatialDOp s))).support := by
      rw [spatialToWeyl_spatialDOp, weylSymbol_dOp, MvPolynomial.X, MvPolynomial.mem_support_iff]
      simp
    have hle : spatialOrderOf (Finsupp.single s.succ 1) ≤ symOrder (spatialDOp s) :=
      Finset.le_sup (f := spatialOrderOf) hm
    rwa [spatialOrderOf_single_succ] at hle

/-- Submultiplicativity of `symOrder` under composition in `spatialOp`. -/
theorem symOrder_mul_le (R₁ R₂ : spatialOp) : symOrder (R₁ * R₂) ≤ symOrder R₁ + symOrder R₂ := by
  have hpd (s : Fin 3) (c : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ)) (α : Fin 4 →₀ ℕ) :
      (MvPolynomial.weylSymbolMapPDeriv ℝ s.succ c).coeff α =
        MvPolynomial.pderiv s.succ (c.coeff α) := by
    classical
    induction c using MvPolynomial.induction_on' with
    | monomial β p => simp [MvPolynomial.coeff_monomial, apply_ite (MvPolynomial.pderiv s.succ)]
    | add c₁ c₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  have hL (p : MvPolynomial (Fin 4) ℝ) (B : WeylOp) :
      weylOrder (mulLeftOp p * B) ≤ weylOrder B := by
    have hs : weylSymbol (mulLeftOp p * B) = MvPolynomial.C p * weylSymbol B := by
      apply MvPolynomial.weylDiffOp_injective ℝ (Fin 4)
      simp only [weylSymbol_def, MvPolynomial.weylDiffOp_weylDiffOpLinearEquiv_symm_apply,
        Subalgebra.coe_mul, coe_mulLeftOp, ← MvPolynomial.mulLeft_mul_weylDiffOp]
    refine Finset.sup_le fun α hα ↦ ?_; rw [hs] at hα
    exact Finset.le_sup (MvPolynomial.mem_support_iff.mpr fun h0 ↦
      MvPolynomial.mem_support_iff.mp hα (by rw [MvPolynomial.coeff_C_mul, h0, mul_zero]))
  have hD (s : Fin 3) (B : WeylOp) : weylOrder (dOp s.succ * B) ≤ 1 + weylOrder B := by
    refine Finset.sup_le fun α hα ↦ ?_; rw [weylSymbol_dOp_mul] at hα
    rcases Finset.mem_union.mp (MvPolynomial.support_add hα) with h1 | h2
    · rw [MvPolynomial.X, MvPolynomial.mem_support_iff] at h1; classical
      by_cases hle : Finsupp.single s.succ 1 ≤ α
      · have hsub : α = Finsupp.single s.succ 1 + (α - Finsupp.single s.succ 1) :=
          (add_tsub_cancel_of_le hle).symm
        have hb : α - Finsupp.single s.succ 1 ∈ (weylSymbol B).support :=
          MvPolynomial.mem_support_iff.mpr fun h0 ↦ h1 (by
            rw [hsub, MvPolynomial.coeff_monomial_mul, one_mul]
            simpa [add_tsub_cancel_of_le hle] using h0)
        rw [hsub, spatialOrderOf_add, spatialOrderOf_single_succ]
        exact Nat.add_le_add_left (Finset.le_sup hb) 1
      · exfalso; apply h1; rw [MvPolynomial.coeff_monomial_mul']
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hle
    · exact (Finset.le_sup (MvPolynomial.mem_support_iff.mpr fun h0 ↦
        MvPolynomial.mem_support_iff.mp h2 (by rw [hpd, h0, map_zero]))).trans (Nat.le_add_left _ 1)
  have hM (β : Fin 3 →₀ ℕ) (B : WeylOp) :
      weylOrder (dMonomialOp (embedSpatial β) * B) ≤ (β 0 + β 1 + β 2) + weylOrder B := by
    classical
    induction β using Finsupp.induction generalizing B with
    | zero =>
      rw [show dMonomialOp (embedSpatial 0) = 1 from Subtype.ext (by simp [dMonomialOp_def]),
        one_mul]; simp
    | single_add s d β _ _ ih =>
      have hpow : ∀ (k : ℕ) (C : WeylOp), weylOrder (dOp s.succ ^ k * C) ≤ k + weylOrder C := by
        intro k C; induction k generalizing C with
        | zero => simp
        | succ k ihk => rw [pow_succ', mul_assoc]; exact (hD s _).trans (by have := ihk C; omega)
      have hsp : dMonomialOp (embedSpatial (Finsupp.single s d + β)) =
          dOp s.succ ^ d * dMonomialOp (embedSpatial β) := Subtype.ext (by
        simp [dMonomialOp_def, embedSpatial_add, embedSpatial_single,
          MvPolynomial.weylPderivMonomial_add])
      rw [hsp, mul_assoc]; refine (hpow d _).trans ?_; have := ih B
      have hd : (Finsupp.single s d + β) 0 + (Finsupp.single s d + β) 1 +
          (Finsupp.single s d + β) 2 = d + (β 0 + β 1 + β 2) := by
        fin_cases s <;> simp [Finsupp.add_apply] <;> omega
      omega
  have hsum : ∀ (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → WeylOp) (m : ℕ),
      (∀ α ∈ s, weylOrder (f α) ≤ m) → weylOrder (∑ α ∈ s, f α) ≤ m := by
    intro s f m hm; classical
    induction s using Finset.induction with
    | empty => simp [weylOrder]
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (weylOrder_add_le _ _).trans (max_le (hm a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ hm b (Finset.mem_insert_of_mem hb)))
  change weylOrder (spatialToWeyl (R₁ * R₂)) ≤ _
  rw [spatialToWeyl_mul, spatialOp_eq_sum R₁, Finset.sum_mul]
  refine hsum _ _ _ fun α hα ↦ ?_; rw [mul_assoc]
  exact (hL _ _).trans ((hM _ _).trans
    (Nat.add_le_add_right (Finset.le_sup (f := spatialOrderOf) hα) (symOrder R₂)))

/-- Each of the nine recursion operators `recOp i` has spatial differential order at most `1`. -/
theorem symOrder_recOp_le_one (i : Fin 9) : symOrder (recOp i) ≤ 1 := by
  have hx1 (j : Fin 4) (s : Fin 3) : symOrder (spatialXOp j * spatialDOp s) ≤ 1 :=
    (symOrder_mul_le _ _).trans (by simp)
  fin_cases i <;> simp only [recOp_def]
  · exact (symOrder_add_le _ _).trans (max_le ((symOrder_smul_le _ _).trans (hx1 0 0)) (by simp))
  · exact (symOrder_add_le _ _).trans (max_le ((symOrder_smul_le _ _).trans (hx1 0 1)) (by simp))
  · exact (symOrder_add_le _ _).trans (max_le ((symOrder_smul_le _ _).trans (hx1 0 2)) (by simp))
  · exact (symOrder_add_le _ _).trans (max_le (by rw [symOrder_neg]; exact hx1 1 1) (hx1 2 0))
  · exact (symOrder_add_le _ _).trans (max_le (by rw [symOrder_neg]; exact hx1 1 2) (hx1 3 0))
  · simp
  · exact (symOrder_add_le _ _).trans (max_le (by rw [symOrder_neg]; exact hx1 2 2) (hx1 3 1))
  · simp
  · simp

/-- The `ℝ`-submodule of `spatialOp` consisting of spatial differential operators of order at most
`n` that commute with `heatOp`. -/
@[expose]
noncomputable def heatSymmSpace (n : ℕ) : Submodule ℝ spatialOp where
  carrier := { R : spatialOp | heatCommutator R = 0 ∧ symOrder R ≤ n }
  zero_mem' := ⟨heatCommutator_zero, by simp⟩
  add_mem' {R₁ R₂} h₁ h₂ := ⟨by rw [heatCommutator_add, h₁.1, h₂.1, add_zero],
    (symOrder_add_le R₁ R₂).trans (max_le h₁.2 h₂.2)⟩
  smul_mem' r {R} h := ⟨by rw [heatCommutator_smul, h.1, smul_zero],
    (symOrder_smul_le r R).trans h.2⟩

@[simp] theorem mem_heatSymmSpace_iff (n : ℕ) (R : spatialOp) :
    R ∈ heatSymmSpace n ↔ heatCommutator R = 0 ∧ symOrder R ≤ n := Iff.rfl

/-- Order monotonicity of the symmetry hierarchy filtration `heatSymmSpace`. -/
theorem heatSymmSpace_mono {m n : ℕ} (hmn : m ≤ n) : heatSymmSpace m ≤ heatSymmSpace n :=
  fun _ hR ↦ ⟨hR.1, hR.2.trans hmn⟩

/-- Characterization of `heatSymmSpace n` via jet-space invariance `IsInvariantJetPoly`. -/
theorem mem_heatSymmSpace_iff_invariant (n : ℕ) (R : spatialOp) :
    R ∈ heatSymmSpace n ↔ IsInvariantJetPoly (opToJetChar R) ∧ symOrder R ≤ n := by
  rw [mem_heatSymmSpace_iff, ← isRecursionOp_iff_heatCommutator, isInvariantJetPoly_opApplyJet_iff]

/-- Characterization of `heatSymmSpace n` via preservation of smooth solutions `IsHeatSolution`. -/
theorem mem_heatSymmSpace_iff_preserves (n : ℕ) (R : spatialOp) :
    R ∈ heatSymmSpace n ↔
      (∀ u, IsHeatSolution u → IsHeatSolution (evalWeylOp (spatialToWeyl R) u)) ∧ symOrder R ≤ n :=
  by rw [mem_heatSymmSpace_iff_invariant, proposition_1_1_preserves_iff_invariant]

/-! ### 2. Plücker operators, standard tableau operators, and quadratic relations -/

/-- Computable `WForm` representation of the ten Plücker operators indexed by `PluckerPair`. -/
@[expose]
def wformPlucker (p : PluckerPair) : WForm :=
  match p.1.1, p.1.2 with
  | 0, 1 => wformOne | 0, 2 => wformRec 5 | 0, 3 => wformRec 7 | 0, 4 => wformRec 8
  | 1, 2 => wformSmul (-1) (wformRec 0) | 1, 3 => wformSmul (-1) (wformRec 1)
  | 1, 4 => wformSmul (-1) (wformRec 2) | 2, 3 => wformSmul (-1) (wformRec 3)
  | 2, 4 => wformSmul (-1) (wformRec 4) | 3, 4 => wformSmul (-1) (wformRec 6)
  | _, _ => []

/-- The ten Plücker operators in `spatialOp` corresponding to the identity and the nine recursion
operators (with signs matching the affine `[I₂ | Q]` Grassmannian minors at `t = 0`). -/
@[expose]
noncomputable def pluckerOp (p : PluckerPair) : spatialOp :=
  match p.1.1, p.1.2 with
  | 0, 1 => 1 | 0, 2 => recOp 5 | 0, 3 => recOp 7 | 0, 4 => recOp 8
  | 1, 2 => -recOp 0 | 1, 3 => -recOp 1 | 1, 4 => -recOp 2
  | 2, 3 => -recOp 3 | 2, 4 => -recOp 4 | 3, 4 => -recOp 6
  | _, _ => 0

private lemma pluckerPair_cases (p : PluckerPair) :
    p = ⟨(0, 1), by decide⟩ ∨ p = ⟨(0, 2), by decide⟩ ∨ p = ⟨(0, 3), by decide⟩ ∨
      p = ⟨(0, 4), by decide⟩ ∨ p = ⟨(1, 2), by decide⟩ ∨ p = ⟨(1, 3), by decide⟩ ∨
      p = ⟨(1, 4), by decide⟩ ∨ p = ⟨(2, 3), by decide⟩ ∨ p = ⟨(2, 4), by decide⟩ ∨
      p = ⟨(3, 4), by decide⟩ := by
  rcases p with ⟨⟨a, b⟩, hab⟩
  fin_cases a <;> fin_cases b <;> first
    | exact absurd hab (by decide)
    | exact Or.inl (Subtype.ext rfl)
    | exact Or.inr (Or.inl (Subtype.ext rfl))
    | exact Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))
    | exact Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl)))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Subtype.ext rfl))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inl (Subtype.ext rfl)))))))))
    | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        (Or.inr (Subtype.ext rfl)))))))))

@[simp] theorem evalWForm_wformPlucker (p : PluckerPair) :
    evalWForm (wformPlucker p) = pluckerOp p := by
  rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [wformPlucker, pluckerOp]

/-- Every Plücker operator belongs to `recOpSubalgebra`. -/
theorem pluckerOp_mem_recOpSubalgebra (p : PluckerPair) : pluckerOp p ∈ recOpSubalgebra := by
  have hm (i : Fin 9) : recOp i ∈ recOpSubalgebra := Algebra.subset_adjoin ⟨i, rfl⟩
  have hn (i : Fin 9) : -recOp i ∈ recOpSubalgebra := by
    rw [← neg_one_smul ℝ (recOp i)]; exact recOpSubalgebra.smul_mem (hm i) (-1)
  rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pluckerOp] <;>
    first | exact recOpSubalgebra.one_mem | exact hm _ | exact hn _

/-- Every Plücker operator has spatial differential order at most `1`. -/
theorem symOrder_pluckerOp_le_one (p : PluckerPair) : symOrder (pluckerOp p) ≤ 1 := by
  rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pluckerOp, symOrder_neg] <;> first | simp | exact symOrder_recOp_le_one _

/-- Ordered non-commutative product of Plücker operators attached to a two-row semistandard Young
tableau `T : SSYT2 n`. -/
@[expose]
noncomputable def ssytOp {n : ℕ} (T : SSYT2 n) : spatialOp :=
  (List.ofFn fun i : Fin n ↦ pluckerOp (T.1 i)).prod

theorem ssytOp_def {n : ℕ} (T : SSYT2 n) :
    ssytOp T = (List.ofFn fun i : Fin n ↦ pluckerOp (T.1 i)).prod := by rfl

/-- Every tableau operator `ssytOp T` belongs to `recOpSubalgebra`. -/
theorem ssytOp_mem_recOpSubalgebra {n : ℕ} (T : SSYT2 n) : ssytOp T ∈ recOpSubalgebra := by
  have hl : ∀ l : List PluckerPair, (l.map pluckerOp).prod ∈ recOpSubalgebra := fun l ↦ by
    induction l with
    | nil => simp [recOpSubalgebra.one_mem]
    | cons p ps ih => exact recOpSubalgebra.mul_mem (pluckerOp_mem_recOpSubalgebra p) ih
  rw [ssytOp_def, show (List.ofFn fun i : Fin n ↦ pluckerOp (T.1 i)) = (List.ofFn T.1).map pluckerOp
    by rw [List.map_ofFn]; rfl]; exact hl _

/-- Every `n`-column tableau operator `ssytOp T` has spatial differential order at most `n`. -/
theorem symOrder_ssytOp_le {n : ℕ} (T : SSYT2 n) : symOrder (ssytOp T) ≤ n := by
  have hl : ∀ l : List PluckerPair, symOrder (l.map pluckerOp).prod ≤ l.length := fun l ↦ by
    induction l with
    | nil => simp
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons]
      have := symOrder_pluckerOp_le_one p; exact (symOrder_mul_le _ _).trans (by omega)
  rw [ssytOp_def, show (List.ofFn fun i : Fin n ↦ pluckerOp (T.1 i)) = (List.ofFn T.1).map pluckerOp
    by rw [List.map_ofFn]; rfl]; simpa using hl (List.ofFn T.1)

/-- Every `n`-column tableau operator `ssytOp T` belongs to `heatSymmSpace n`. -/
theorem ssytOp_mem_heatSymmSpace {n : ℕ} (T : SSYT2 n) : ssytOp T ∈ heatSymmSpace n :=
  ⟨heatCommutator_eq_zero_of_mem_recOpSubalgebra (ssytOp_mem_recOpSubalgebra T),
    symOrder_ssytOp_le T⟩

/-- The five crossing pairs `(p, q)` with `p < q` and `¬(p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2)`
commute in `spatialOp` and satisfy the five quadratic Plücker straightening relations
corresponding to the first- and second-order recursion dependencies. -/
theorem pluckerOp_crossing_comm_and_rel :
    let p01 : PluckerPair := ⟨(0, 1), by decide⟩; let p02 : PluckerPair := ⟨(0, 2), by decide⟩
    let p03 : PluckerPair := ⟨(0, 3), by decide⟩; let p04 : PluckerPair := ⟨(0, 4), by decide⟩
    let p12 : PluckerPair := ⟨(1, 2), by decide⟩; let p13 : PluckerPair := ⟨(1, 3), by decide⟩
    let p14 : PluckerPair := ⟨(1, 4), by decide⟩; let p23 : PluckerPair := ⟨(2, 3), by decide⟩
    let p24 : PluckerPair := ⟨(2, 4), by decide⟩; let p34 : PluckerPair := ⟨(3, 4), by decide⟩
    (pluckerOp p03 * pluckerOp p12 = pluckerOp p12 * pluckerOp p03 ∧
      pluckerOp p03 * pluckerOp p12 =
        pluckerOp p02 * pluckerOp p13 - pluckerOp p01 * pluckerOp p23) ∧
    (pluckerOp p04 * pluckerOp p12 = pluckerOp p12 * pluckerOp p04 ∧
      pluckerOp p04 * pluckerOp p12 =
        pluckerOp p02 * pluckerOp p14 - pluckerOp p01 * pluckerOp p24) ∧
    (pluckerOp p04 * pluckerOp p13 = pluckerOp p13 * pluckerOp p04 ∧
      pluckerOp p04 * pluckerOp p13 =
        pluckerOp p03 * pluckerOp p14 - pluckerOp p01 * pluckerOp p34) ∧
    (pluckerOp p04 * pluckerOp p23 = pluckerOp p23 * pluckerOp p04 ∧
      pluckerOp p04 * pluckerOp p23 =
        pluckerOp p03 * pluckerOp p24 - pluckerOp p02 * pluckerOp p34) ∧
    (pluckerOp p14 * pluckerOp p23 = pluckerOp p23 * pluckerOp p14 ∧
      pluckerOp p14 * pluckerOp p23 =
        pluckerOp p13 * pluckerOp p24 - pluckerOp p12 * pluckerOp p34) := by
  have chk (a b c d e f : PluckerPair)
      (hc : wformMul (wformPlucker a) (wformPlucker b) = wformMul (wformPlucker b) (wformPlucker a))
      (hr : wformMul (wformPlucker a) (wformPlucker b) =
        wformSub (wformMul (wformPlucker c) (wformPlucker d))
          (wformMul (wformPlucker e) (wformPlucker f))) :
      pluckerOp a * pluckerOp b = pluckerOp b * pluckerOp a ∧
        pluckerOp a * pluckerOp b = pluckerOp c * pluckerOp d - pluckerOp e * pluckerOp f :=
    ⟨by simpa using congrArg evalWForm hc, by simpa using congrArg evalWForm hr⟩
  exact ⟨chk ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩ ⟨(0, 2), by decide⟩ ⟨(1, 3), by decide⟩
      ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩ (by decide) (by decide),
    chk ⟨(0, 4), by decide⟩ ⟨(1, 2), by decide⟩ ⟨(0, 2), by decide⟩ ⟨(1, 4), by decide⟩
      ⟨(0, 1), by decide⟩ ⟨(2, 4), by decide⟩ (by decide) (by decide),
    chk ⟨(0, 4), by decide⟩ ⟨(1, 3), by decide⟩ ⟨(0, 3), by decide⟩ ⟨(1, 4), by decide⟩
      ⟨(0, 1), by decide⟩ ⟨(3, 4), by decide⟩ (by decide) (by decide),
    chk ⟨(0, 4), by decide⟩ ⟨(2, 3), by decide⟩ ⟨(0, 3), by decide⟩ ⟨(2, 4), by decide⟩
      ⟨(0, 2), by decide⟩ ⟨(3, 4), by decide⟩ (by decide) (by decide),
    chk ⟨(1, 4), by decide⟩ ⟨(2, 3), by decide⟩ ⟨(1, 3), by decide⟩ ⟨(2, 4), by decide⟩
      ⟨(1, 2), by decide⟩ ⟨(3, 4), by decide⟩ (by decide) (by decide)⟩

/-- Classification of all crossing pairs `(p, q)` with `p < q` in `PluckerPair`: each commutes and
satisfies a two-term quadratic Plücker straightening relation in `spatialOp`. -/
theorem pluckerOp_crossing_forall (p q : PluckerPair) (hpq : p < q)
    (hcross : ¬(p.1.1 ≤ q.1.1 ∧ p.1.2 ≤ q.1.2)) :
    pluckerOp p * pluckerOp q = pluckerOp q * pluckerOp p ∧
      ∃ r₁ s₁ r₂ s₂ : PluckerPair,
        r₁.1.1 ≤ s₁.1.1 ∧ r₁.1.2 ≤ s₁.1.2 ∧ r₂.1.1 ≤ s₂.1.1 ∧ r₂.1.2 ≤ s₂.1.2 ∧
          pluckerOp p * pluckerOp q =
            pluckerOp r₁ * pluckerOp s₁ - pluckerOp r₂ * pluckerOp s₂ := by
  have h5 := pluckerOp_crossing_comm_and_rel
  rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases pluckerPair_cases q with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first
    | exact absurd hpq (by decide) | exact absurd (by decide) hcross
    | exact ⟨h5.1.1, ⟨(0, 2), by decide⟩, ⟨(1, 3), by decide⟩, ⟨(0, 1), by decide⟩,
        ⟨(2, 3), by decide⟩, by decide, by decide, by decide, by decide, h5.1.2⟩
    | exact ⟨h5.2.1.1, ⟨(0, 2), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(0, 1), by decide⟩,
        ⟨(2, 4), by decide⟩, by decide, by decide, by decide, by decide, h5.2.1.2⟩
    | exact ⟨h5.2.2.1.1, ⟨(0, 3), by decide⟩, ⟨(1, 4), by decide⟩, ⟨(0, 1), by decide⟩,
        ⟨(3, 4), by decide⟩, by decide, by decide, by decide, by decide, h5.2.2.1.2⟩
    | exact ⟨h5.2.2.2.1.1, ⟨(0, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(0, 2), by decide⟩,
        ⟨(3, 4), by decide⟩, by decide, by decide, by decide, by decide, h5.2.2.2.1.2⟩
    | exact ⟨h5.2.2.2.2.1, ⟨(1, 3), by decide⟩, ⟨(2, 4), by decide⟩, ⟨(1, 2), by decide⟩,
        ⟨(3, 4), by decide⟩, by decide, by decide, by decide, by decide, h5.2.2.2.2.2⟩

/-! ### 3. Symbol specialization at `t = 0`, leading symbols, and linear independence of `ssytOp` -/

/-- Phase-space spatial coordinate index `q_s` (`0, 1, 2`) inside `Fin 6`. -/
@[expose]
def qIdx (s : Fin 3) : Fin 6 := ⟨s.val, by omega⟩

/-- Phase-space spatial momentum index `p_s` (`3, 4, 5`) inside `Fin 6`. -/
@[expose]
def pIdx (s : Fin 3) : Fin 6 := ⟨s.val + 3, by omega⟩

private lemma pIdx_ne_qIdx (r s : Fin 3) : pIdx r ≠ qIdx s := by
  intro h; have := congrArg Fin.val h; simp only [pIdx, qIdx] at this; omega

/-- Specialization of spacetime polynomial coefficients `(t, x, y, z) ↦ (0, q₀, q₁, q₂)` into
`MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def evalZeroCoord : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.aeval ![0, MvPolynomial.X 0, MvPolynomial.X 1, MvPolynomial.X 2]

/-- Action of spatial derivative `∂_{s+1}` on symbols `MvPolynomial (Fin 6) ℝ` (`p_s + ∂_{q_s}`). -/
@[expose]
noncomputable def weyl3MulD (s : Fin 3) : Module.End ℝ (MvPolynomial (Fin 6) ℝ) :=
  LinearMap.mulLeft ℝ (MvPolynomial.X (pIdx s)) + (MvPolynomial.pderiv (qIdx s)).toLinearMap

/-- Multi-index product `(p_0 + ∂_{q_0})^{α 1} (p_1 + ∂_{q_1})^{α 2} (p_2 + ∂_{q_2})^{α 3}`. -/
@[expose]
noncomputable def weyl3MulDMon (α : Fin 4 →₀ ℕ) : Module.End ℝ (MvPolynomial (Fin 6) ℝ) :=
  weyl3MulD 0 ^ α 1 * weyl3MulD 1 ^ α 2 * weyl3MulD 2 ^ α 3

/-- Momentum monomial `X 3 ^ α 1 * X 4 ^ α 2 * X 5 ^ α 3` in `MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def pMon6 (α : Fin 4 →₀ ℕ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 3 ^ α 1 * MvPolynomial.X 4 ^ α 2 * MvPolynomial.X 5 ^ α 3

private lemma pderiv_qIdx_X_pIdx_pow (s r : Fin 3) (n : ℕ) :
    MvPolynomial.pderiv (qIdx s) (MvPolynomial.X (pIdx r) ^ n : MvPolynomial (Fin 6) ℝ) = 0 := by
  rw [MvPolynomial.pderiv_pow, MvPolynomial.pderiv_X_of_ne (pIdx_ne_qIdx r s)]; simp

/-- Linear map turning a PBW symbol into its `t = 0` Weyl star-action endomorphism on
`MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def symbolAtZeroAct :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ) →ₗ[ℝ] Module.End ℝ (MvPolynomial (Fin 6) ℝ) :=
  (Finsupp.lsum ℝ fun α : Fin 4 →₀ ℕ ↦
    (LinearMap.mulRight ℝ (weyl3MulDMon α)).comp
      ((LinearMap.mul ℝ (MvPolynomial (Fin 6) ℝ)).comp evalZeroCoord.toLinearMap)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma symbolAtZeroAct_monomial (α : Fin 4 →₀ ℕ) (p : MvPolynomial (Fin 4) ℝ)
    (Q : MvPolynomial (Fin 6) ℝ) :
    symbolAtZeroAct (MvPolynomial.monomial α p) Q = evalZeroCoord p * weyl3MulDMon α Q := by
  have heq : symbolAtZeroAct (MvPolynomial.monomial α p) =
      (LinearMap.mulRight ℝ (weyl3MulDMon α)).comp
        ((LinearMap.mul ℝ (MvPolynomial (Fin 6) ℝ)).comp evalZeroCoord.toLinearMap) p := by
    rw [symbolAtZeroAct, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
    change (Finsupp.lsum ℝ fun β : Fin 4 →₀ ℕ ↦ _) (Finsupp.single α p) = _
    rw [Finsupp.lsum_single]
  rw [heq]; rfl

/-- `ℝ`-algebra homomorphism representing `spatialOp` modulo `t = 0` as differential operators on
symbols `MvPolynomial (Fin 6) ℝ` (`0..2` for `x, y, z` and `3..5` for `∂_x, ∂_y, ∂_z`). -/
@[expose]
noncomputable def evalAtZeroAlg : spatialOp →ₐ[ℝ] Module.End ℝ (MvPolynomial (Fin 6) ℝ) where
  toFun R := symbolAtZeroAct (weylSymbol (spatialToWeyl R))
  map_one' := LinearMap.ext fun Q ↦ by
    rw [spatialToWeyl_one, weylSymbol_one, ← MvPolynomial.C_1, MvPolynomial.C_apply,
      symbolAtZeroAct_monomial, map_one, one_mul]; simp [weyl3MulDMon]
  map_mul' R S := by
    have hcomm (r s : Fin 3) : weyl3MulD r * weyl3MulD s = weyl3MulD s * weyl3MulD r :=
      LinearMap.ext fun Q ↦ by
        change MvPolynomial.X (pIdx r) * _ + _ = MvPolynomial.X (pIdx s) * _ + _
        simp only [weyl3MulD, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
          map_add, Derivation.leibniz, smul_eq_mul, MvPolynomial.pderiv_X_of_ne (pIdx_ne_qIdx _ _),
          MvPolynomial.pderiv_comm]; ring
    have hadd (α β : Fin 4 →₀ ℕ) : weyl3MulDMon (α + β) = weyl3MulDMon α * weyl3MulDMon β := by
      have hc (a b : Fin 3) (m n : ℕ) :
          weyl3MulD a ^ m * weyl3MulD b ^ n = weyl3MulD b ^ n * weyl3MulD a ^ m :=
        (Commute.pow_pow (hcomm a b) m n).eq
      simp only [weyl3MulDMon, Finsupp.add_apply, pow_add]
      calc (weyl3MulD 0 ^ α 1 * weyl3MulD 0 ^ β 1) * (weyl3MulD 1 ^ α 2 * weyl3MulD 1 ^ β 2) *
            (weyl3MulD 2 ^ α 3 * weyl3MulD 2 ^ β 3)
        _ = weyl3MulD 0 ^ α 1 * ((weyl3MulD 0 ^ β 1 * weyl3MulD 1 ^ α 2) *
            (weyl3MulD 1 ^ β 2 * weyl3MulD 2 ^ α 3)) * weyl3MulD 2 ^ β 3 := by simp only [mul_assoc]
        _ = weyl3MulD 0 ^ α 1 * ((weyl3MulD 1 ^ α 2 * weyl3MulD 0 ^ β 1) *
            (weyl3MulD 2 ^ α 3 * weyl3MulD 1 ^ β 2)) * weyl3MulD 2 ^ β 3 := by rw [hc 0 1, hc 1 2]
        _ = weyl3MulD 0 ^ α 1 * (weyl3MulD 1 ^ α 2 * (weyl3MulD 0 ^ β 1 * weyl3MulD 2 ^ α 3) *
            weyl3MulD 1 ^ β 2) * weyl3MulD 2 ^ β 3 := by simp only [mul_assoc]
        _ = weyl3MulD 0 ^ α 1 * (weyl3MulD 1 ^ α 2 * (weyl3MulD 2 ^ α 3 * weyl3MulD 0 ^ β 1) *
            weyl3MulD 1 ^ β 2) * weyl3MulD 2 ^ β 3 := by rw [hc 0 2]
        _ = _ := by simp only [mul_assoc]
    have hpd (s : Fin 3) (p : MvPolynomial (Fin 4) ℝ) :
        MvPolynomial.pderiv (qIdx s) (evalZeroCoord p) =
          evalZeroCoord (MvPolynomial.pderiv s.succ p) := by
      induction p using MvPolynomial.induction_on with
      | C a => simp [evalZeroCoord]
      | add p q hp hq => simp [map_add, hp, hq]
      | mul_X p i hp =>
        rw [map_mul, Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          smul_eq_mul, map_add, map_mul, map_mul, hp]
        cases i using Fin.cases with
        | zero => simp [evalZeroCoord, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero s).symm]
        | succ r =>
          have hX : evalZeroCoord (MvPolynomial.X r.succ) = MvPolynomial.X (qIdx r) := by
            fin_cases r <;> simp [evalZeroCoord, qIdx]
          rw [hX, MvPolynomial.pderiv_X, MvPolynomial.pderiv_X]
          by_cases hsr : r = s
          · subst hsr; simp
          · have h1 : qIdx r ≠ qIdx s := fun h ↦ hsr (Fin.ext (by
              have := congrArg Fin.val h; simpa [qIdx] using this))
            have h2 : r.succ ≠ s.succ := fun h ↦ hsr (Fin.succ_inj.mp h)
            rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2]; simp
    have hCX (i : Fin 4) (c : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ)) (Q) :
        symbolAtZeroAct (MvPolynomial.C (MvPolynomial.X i) * c) Q =
          evalZeroCoord (MvPolynomial.X i) * symbolAtZeroAct c Q := by
      induction c using MvPolynomial.induction_on' with
      | monomial α p =>
        rw [MvPolynomial.C_mul_monomial, symbolAtZeroAct_monomial, symbolAtZeroAct_monomial,
          map_mul, mul_assoc]
      | add c₁ c₂ ih₁ ih₂ => simp only [mul_add, map_add, LinearMap.add_apply, ih₁, ih₂]
    have hXD (s : Fin 3) (c : MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ)) (Q) :
        symbolAtZeroAct (MvPolynomial.X s.succ * c + MvPolynomial.weylSymbolMapPDeriv ℝ s.succ c) Q
          = weyl3MulD s (symbolAtZeroAct c Q) := by
      induction c using MvPolynomial.induction_on' with
      | monomial α p =>
        have hs : weyl3MulDMon (Finsupp.single s.succ 1) = weyl3MulD s := by
          fin_cases s <;> simp [weyl3MulDMon]
        rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
          MvPolynomial.weylSymbolMapPDeriv_monomial, map_add, LinearMap.add_apply,
          symbolAtZeroAct_monomial, symbolAtZeroAct_monomial, symbolAtZeroAct_monomial, hadd,
          mul_apply_eq_comp, hs]
        simp only [weyl3MulD, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
          Derivation.leibniz, hpd, smul_eq_mul]; ring
      | add c₁ c₂ ih₁ ih₂ =>
        simp only [mul_add, map_add, LinearMap.add_apply] at ih₁ ih₂ ⊢; rw [← ih₁, ← ih₂]; abel
    rcases R with ⟨T, hT⟩; revert S
    induction hT using Algebra.adjoin_induction with
    | mem x hx =>
      intro S; rcases hx with ⟨i, rfl⟩ | ⟨s, rfl⟩
      · have hEq : (⟨MvPolynomial.weylMulX ℝ i, xOp_mem_spatialOp i⟩ : spatialOp) =
            spatialXOp i := by rfl
        refine LinearMap.ext fun Q ↦ ?_
        rw [hEq, spatialToWeyl_mul, spatialToWeyl_spatialXOp, weylSymbol_xOp_mul, mul_apply_eq_comp,
          hCX, weylSymbol_xOp, MvPolynomial.C_apply, symbolAtZeroAct_monomial]; simp [weyl3MulDMon]
      · have hEq : (⟨MvPolynomial.weylPderiv ℝ s.succ, dOp_succ_mem_spatialOp s⟩ : spatialOp) =
            spatialDOp s := by rfl
        refine LinearMap.ext fun Q ↦ ?_
        rw [hEq, spatialToWeyl_mul, spatialToWeyl_spatialDOp, weylSymbol_dOp_mul, mul_apply_eq_comp,
          hXD, weylSymbol_dOp, MvPolynomial.X, symbolAtZeroAct_monomial, map_one, one_mul,
          show weyl3MulDMon (Finsupp.single s.succ 1) = weyl3MulD s by
            fin_cases s <;> simp [weyl3MulDMon]]
    | algebraMap r =>
      intro S
      have hEq : (⟨algebraMap ℝ (Module.End ℝ (MvPolynomial (Fin 4) ℝ)) r,
          spatialOp.algebraMap_mem r⟩ : spatialOp) = r • 1 :=
        Subtype.ext (by change algebraMap ℝ _ r = r • (1 : Module.End ℝ _); rw [Algebra.smul_def,
          mul_one])
      refine LinearMap.ext fun Q ↦ ?_
      rw [hEq, smul_mul_assoc, one_mul, spatialToWeyl_smul, spatialToWeyl_smul, spatialToWeyl_one,
        weylSymbol_smul, weylSymbol_smul, map_smul, map_smul, mul_apply_eq_comp,
        LinearMap.smul_apply, LinearMap.smul_apply, weylSymbol_one, ← MvPolynomial.C_1,
        MvPolynomial.C_apply, symbolAtZeroAct_monomial, map_one, one_mul]; simp [weyl3MulDMon]
    | add x y hx hy ihx ihy =>
      intro S; let R₁ : spatialOp := ⟨x, hx⟩; let R₂ : spatialOp := ⟨y, hy⟩
      change symbolAtZeroAct (weylSymbol (spatialToWeyl ((R₁ + R₂) * S))) =
        symbolAtZeroAct (weylSymbol (spatialToWeyl (R₁ + R₂))) *
          symbolAtZeroAct (weylSymbol (spatialToWeyl S))
      rw [add_mul, spatialToWeyl_add, spatialToWeyl_add, weylSymbol_add, weylSymbol_add, map_add,
        map_add, add_mul, ihx S, ihy S]
    | mul x y hx hy ihx ihy =>
      intro S; let R₁ : spatialOp := ⟨x, hx⟩; let R₂ : spatialOp := ⟨y, hy⟩
      change symbolAtZeroAct (weylSymbol (spatialToWeyl ((R₁ * R₂) * S))) =
        symbolAtZeroAct (weylSymbol (spatialToWeyl (R₁ * R₂))) *
          symbolAtZeroAct (weylSymbol (spatialToWeyl S))
      rw [mul_assoc, ihx (R₂ * S), ihy S, ihx R₂, mul_assoc]
  map_zero' := LinearMap.ext fun Q ↦ by
    rw [spatialToWeyl_zero, weylSymbol_zero, map_zero, LinearMap.zero_apply]
  map_add' R₁ R₂ := LinearMap.ext fun Q ↦ by
    rw [spatialToWeyl_add, weylSymbol_add, map_add, LinearMap.add_apply]
  commutes' r := LinearMap.ext fun Q ↦ by
    rw [Algebra.algebraMap_eq_smul_one, spatialToWeyl_smul, spatialToWeyl_one, weylSymbol_smul,
      map_smul, LinearMap.smul_apply, weylSymbol_one, ← MvPolynomial.C_1, MvPolynomial.C_apply,
      symbolAtZeroAct_monomial, map_one, one_mul, show weyl3MulDMon 0 = 1 by simp [weyl3MulDMon],
      one_apply_eq_self]; rfl

/-- Multiplicative action of `evalAtZeroAlg` on `spatialOp`. -/
theorem evalAtZeroAlg_mul (R S : spatialOp) (Q : MvPolynomial (Fin 6) ℝ) :
    evalAtZeroAlg (R * S) Q = evalAtZeroAlg R (evalAtZeroAlg S Q) := by rw [map_mul]; rfl

@[simp] theorem evalAtZeroAlg_spatialXOp_zero (Q : MvPolynomial (Fin 6) ℝ) :
    evalAtZeroAlg (spatialXOp 0) Q = 0 := by
  change symbolAtZeroAct (weylSymbol (xOp 0)) Q = 0
  rw [weylSymbol_xOp, MvPolynomial.C_apply, symbolAtZeroAct_monomial]; simp [evalZeroCoord]

@[simp] theorem evalAtZeroAlg_spatialXOp_succ (s : Fin 3) (Q : MvPolynomial (Fin 6) ℝ) :
    evalAtZeroAlg (spatialXOp s.succ) Q = MvPolynomial.X (qIdx s) * Q := by
  change symbolAtZeroAct (weylSymbol (xOp s.succ)) Q = _
  rw [weylSymbol_xOp, MvPolynomial.C_apply, symbolAtZeroAct_monomial,
    show weyl3MulDMon 0 = 1 by simp [weyl3MulDMon], one_apply_eq_self]
  fin_cases s <;> simp [evalZeroCoord, qIdx]

@[simp] theorem evalAtZeroAlg_spatialDOp (s : Fin 3) (Q : MvPolynomial (Fin 6) ℝ) :
    evalAtZeroAlg (spatialDOp s) Q =
      MvPolynomial.X (pIdx s) * Q + MvPolynomial.pderiv (qIdx s) Q := by
  change symbolAtZeroAct (weylSymbol (dOp s.succ)) Q = _
  rw [weylSymbol_dOp, MvPolynomial.X, symbolAtZeroAct_monomial, map_one, one_mul,
    show weyl3MulDMon (Finsupp.single s.succ 1) = weyl3MulD s by
      fin_cases s <;> simp [weyl3MulDMon]]; rfl

/-- Evaluation of the PBW symbol of a spatial operator `R : spatialOp` at `t = 0`, producing a
polynomial in `MvPolynomial (Fin 6) ℝ` (`0..2` for `x, y, z` and `3..5` for `∂_x, ∂_y, ∂_z`). -/
@[expose]
noncomputable def evalAtZero : spatialOp →ₗ[ℝ] MvPolynomial (Fin 6) ℝ :=
  (LinearMap.applyₗ (R := ℝ) (1 : MvPolynomial (Fin 6) ℝ)).comp evalAtZeroAlg.toLinearMap

theorem evalAtZero_def (R : spatialOp) : evalAtZero R = evalAtZeroAlg R 1 := by rfl

/-- Explicit symbol expansion of `evalAtZero R` over the support of `weylSymbol`. -/
theorem evalAtZero_eq_sum (R : spatialOp) :
    evalAtZero R = ∑ α ∈ (weylSymbol (spatialToWeyl R)).support,
      evalZeroCoord ((weylSymbol (spatialToWeyl R)).coeff α) * pMon6 α := by
  have h1 (α : Fin 4 →₀ ℕ) : weyl3MulDMon α 1 = pMon6 α := by
    have hpow (s : Fin 3) (n : ℕ) (Q : MvPolynomial (Fin 6) ℝ)
        (hQ : MvPolynomial.pderiv (qIdx s) Q = 0) :
        (weyl3MulD s ^ n) Q = MvPolynomial.X (pIdx s) ^ n * Q := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', mul_apply_eq_comp, ih]
        simp only [weyl3MulD, LinearMap.add_apply, LinearMap.mulLeft_apply, Derivation.coeFn_coe,
          Derivation.leibniz, smul_eq_mul, hQ, pderiv_qIdx_X_pIdx_pow, mul_zero, add_zero,
          pow_succ', mul_assoc]
    have hp0 : MvPolynomial.pderiv (qIdx 0) ((MvPolynomial.X (pIdx 1) : MvPolynomial (Fin 6) ℝ) ^
        α 2 * (MvPolynomial.X (pIdx 2) : MvPolynomial (Fin 6) ℝ) ^ α 3) = 0 := by
      rw [Derivation.leibniz, pderiv_qIdx_X_pIdx_pow, pderiv_qIdx_X_pIdx_pow]; simp
    simp only [weyl3MulDMon, mul_apply_eq_comp]
    rw [hpow 2 (α 3) 1 (by simp), mul_one,
      hpow 1 (α 2) _ (pderiv_qIdx_X_pIdx_pow 1 2 (α 3)), hpow 0 (α 1) _ hp0,
      show pIdx 0 = 3 from rfl, show pIdx 1 = 4 from rfl, show pIdx 2 = 5 from rfl, pMon6]; ring
  rw [evalAtZero_def]; change symbolAtZeroAct (weylSymbol (spatialToWeyl R)) 1 = _
  conv_lhs => rw [← (weylSymbol (spatialToWeyl R)).support_sum_monomial_coeff, map_sum,
    LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [symbolAtZeroAct_monomial, h1]

@[simp] theorem evalAtZero_one : evalAtZero 1 = 1 := by
  rw [evalAtZero_def, map_one (f := evalAtZeroAlg)]; rfl

/-- Action of `evalAtZero` on products via `evalAtZeroAlg`. -/
theorem evalAtZero_mul (R S : spatialOp) : evalAtZero (R * S) = evalAtZeroAlg R (evalAtZero S) :=
  evalAtZeroAlg_mul R S 1

/-- Exact action of `evalAtZeroAlg (pluckerOp p)` on any symbol `Q : MvPolynomial (Fin 6) ℝ`. -/
theorem evalAtZeroAlg_pluckerOp_apply (p : PluckerPair) (Q : MvPolynomial (Fin 6) ℝ) :
    evalAtZeroAlg (pluckerOp p) Q =
      affineMinor p * Q +
        match p.1.1, p.1.2 with
        | 0, 2 => MvPolynomial.pderiv 0 Q | 0, 3 => MvPolynomial.pderiv 1 Q
        | 0, 4 => MvPolynomial.pderiv 2 Q
        | 2, 3 => MvPolynomial.X 0 * MvPolynomial.pderiv 1 Q -
            MvPolynomial.X 1 * MvPolynomial.pderiv 0 Q
        | 2, 4 => MvPolynomial.X 0 * MvPolynomial.pderiv 2 Q -
            MvPolynomial.X 2 * MvPolynomial.pderiv 0 Q
        | 3, 4 => MvPolynomial.X 1 * MvPolynomial.pderiv 2 Q -
            MvPolynomial.X 2 * MvPolynomial.pderiv 1 Q
        | _, _ => 0 := by
  have hx1 (P) : evalAtZeroAlg (spatialXOp 1) P = MvPolynomial.X 0 * P :=
    evalAtZeroAlg_spatialXOp_succ 0 P
  have hx2 (P) : evalAtZeroAlg (spatialXOp 2) P = MvPolynomial.X 1 * P :=
    evalAtZeroAlg_spatialXOp_succ 1 P
  have hx3 (P) : evalAtZeroAlg (spatialXOp 3) P = MvPolynomial.X 2 * P :=
    evalAtZeroAlg_spatialXOp_succ 2 P
  have hd0 (P) : evalAtZeroAlg (spatialDOp 0) P = MvPolynomial.X 3 * P + MvPolynomial.pderiv 0 P :=
    evalAtZeroAlg_spatialDOp 0 P
  have hd1 (P) : evalAtZeroAlg (spatialDOp 1) P = MvPolynomial.X 4 * P + MvPolynomial.pderiv 1 P :=
    evalAtZeroAlg_spatialDOp 1 P
  have hd2 (P) : evalAtZeroAlg (spatialDOp 2) P = MvPolynomial.X 5 * P + MvPolynomial.pderiv 2 P :=
    evalAtZeroAlg_spatialDOp 2 P
  have haff := affineMinor_apply (K := ℝ)
  rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [pluckerOp, recOp_def, two_smul, map_one, map_neg, map_add, one_apply_eq_self,
      LinearMap.neg_apply, LinearMap.add_apply, evalAtZeroAlg_mul, evalAtZeroAlg_spatialXOp_zero,
      hx1, hx2, hx3, hd0, hd1, hd2, haff] <;> ring

/-- At `t = 0`, the ten Plücker operators evaluate identically to the ten affine `[I₂ | Q]`
Grassmannian minors `affineMinor p`. -/
@[simp] theorem evalAtZero_pluckerOp (p : PluckerPair) :
    evalAtZero (pluckerOp p) = affineMinor p := by
  rw [evalAtZero_def, evalAtZeroAlg_pluckerOp_apply]
  rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp

/-- Degree of a monomial `m : Fin 6 →₀ ℕ` in all six phase-space variables `(q, p)`. -/
@[expose]
def monDeg6 (m : Fin 6 →₀ ℕ) : ℕ := m.sum fun _ k ↦ k

private lemma monDeg6_add (m₁ m₂ : Fin 6 →₀ ℕ) : monDeg6 (m₁ + m₂) = monDeg6 m₁ + monDeg6 m₂ := by
  classical
  exact Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)

/-- Predicate asserting that `P₀` is homogeneous of total degree `d` in `MvPolynomial (Fin 6) ℝ`
and every monomial in `P - P₀` has total degree strictly less than `d`. -/
@[expose]
def IsHomogLead (P P₀ : MvPolynomial (Fin 6) ℝ) (d : ℕ) : Prop :=
  (∀ m ∈ P₀.support, monDeg6 m = d) ∧ (∀ m ∈ (P - P₀).support, monDeg6 m < d)

theorem isHomogLead_def (P P₀ : MvPolynomial (Fin 6) ℝ) (d : ℕ) :
    IsHomogLead P P₀ d =
      ((∀ m ∈ P₀.support, monDeg6 m = d) ∧ (∀ m ∈ (P - P₀).support, monDeg6 m < d)) := by rfl

/-- Total `(q, p)`-degree of `affineMinor p` (`0` for `(0, 1)`, `1` for `(0, j)` and `(1, j)`,
and `2` for `(a, b)` with `2 ≤ a < b`). -/
@[expose]
def pluckerDeg (p : PluckerPair) : ℕ :=
  match p.1.1, p.1.2 with | 0, 1 => 0 | 2, 3 | 2, 4 | 3, 4 => 2 | _, _ => 1

/-- Principal `(q, p)`-degree of `ssytAffineProd T` for a tableau `T : SSYT2 n`. -/
@[expose]
def ssytDeg {n : ℕ} (T : SSYT2 n) : ℕ := ∑ i : Fin n, pluckerDeg (T.1 i)

private lemma support_sub_union {A B : MvPolynomial (Fin 6) ℝ} {m : Fin 6 →₀ ℕ}
    (hm : m ∈ (A - B).support) : m ∈ A.support ∨ m ∈ B.support := by
  rw [sub_eq_add_neg] at hm
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim Or.inl fun h2 ↦
    Or.inr (MvPolynomial.mem_support_iff.mpr (neg_ne_zero.mp (by
      simpa [MvPolynomial.coeff_neg] using MvPolynomial.mem_support_iff.mp h2)))

private lemma support_mul_deg {A B : MvPolynomial (Fin 6) ℝ} {dA : ℕ} {P : ℕ → Prop}
    (hA : ∀ m ∈ A.support, monDeg6 m = dA) (hB : ∀ m ∈ B.support, P (dA + monDeg6 m)) :
    ∀ m ∈ (A * B).support, P (monDeg6 m) := by
  intro m hm; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_mul] at hm
  obtain ⟨⟨a, b⟩, hab, hnz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  rw [Finset.mem_antidiagonal] at hab
  rw [← hab, monDeg6_add, hA a (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hnz))]
  exact hB b (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hnz))

private lemma support_pderiv_deg_lt {Q : MvPolynomial (Fin 6) ℝ} {d : ℕ} (k : Fin 6)
    (hQ : ∀ m ∈ Q.support, monDeg6 m ≤ d) :
    ∀ m ∈ (MvPolynomial.pderiv k Q).support, monDeg6 m < d := by
  intro m hm; rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
  have hm' := hQ _ (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm))
  rw [monDeg6_add, show monDeg6 (Finsupp.single k 1) = 1 by simp [monDeg6]] at hm'; omega

private lemma support_isHomogLead_le {Q Q₀ : MvPolynomial (Fin 6) ℝ} {d : ℕ}
    (h : IsHomogLead Q Q₀ d) : ∀ m ∈ Q.support, monDeg6 m ≤ d := fun m hm ↦ by
  rw [show Q = Q₀ + (Q - Q₀) by abel] at hm
  exact (Finset.mem_union.mp (MvPolynomial.support_add hm)).elim
    (fun h1 ↦ le_of_eq (h.1 m h1)) (fun h2 ↦ le_of_lt (h.2 m h2))

private lemma support_X6_eq (k : Fin 6) :
    ∀ m ∈ (MvPolynomial.X k : MvPolynomial (Fin 6) ℝ).support, monDeg6 m = 1 := fun m hm ↦ by
  simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm), monDeg6]

/-- At `t = 0`, the top `(q, p)`-homogeneous symbol of `ssytOp T` is `ssytAffineProd T` of degree
`ssytDeg T`. -/
theorem isHomogLead_evalAtZero_ssytOp {n : ℕ} (T : SSYT2 n) :
    IsHomogLead (evalAtZero (ssytOp T)) (ssytAffineProd T) (ssytDeg T) := by
  have haff_deg (p : PluckerPair) :
      ∀ m ∈ (affineMinor (K := ℝ) p).support, monDeg6 m = pluckerDeg p := by
    have haff := affineMinor_apply (K := ℝ)
    have hneg (k : Fin 6) : ∀ m ∈ (-MvPolynomial.X k : MvPolynomial (Fin 6) ℝ).support,
        monDeg6 m = 1 := fun m hm ↦ by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_neg, neg_ne_zero] at hm
      exact support_X6_eq k m (MvPolynomial.mem_support_iff.mpr hm)
    have h2 (a b c d : Fin 6) :
        ∀ m ∈ (MvPolynomial.X a * MvPolynomial.X b - MvPolynomial.X c * MvPolynomial.X d :
          MvPolynomial (Fin 6) ℝ).support, monDeg6 m = 2 := fun m hm ↦
      (support_sub_union hm).elim
        (support_mul_deg (P := (· = 2)) (support_X6_eq a)
          (fun n hn ↦ by rw [support_X6_eq b n hn]) m)
        (support_mul_deg (P := (· = 2)) (support_X6_eq c)
          (fun n hn ↦ by rw [support_X6_eq d n hn]) m)
    rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [haff, pluckerDeg]
    · intro m hm; simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm), monDeg6]
    · exact support_X6_eq 3
    · exact support_X6_eq 4
    · exact support_X6_eq 5
    · exact hneg 0
    · exact hneg 1
    · exact hneg 2
    · exact h2 0 4 1 3
    · exact h2 0 5 2 3
    · exact h2 1 5 2 4
  have hstep_p (p : PluckerPair) {Q Q₀ : MvPolynomial (Fin 6) ℝ} {d : ℕ}
      (hQ : IsHomogLead Q Q₀ d) :
      IsHomogLead (evalAtZeroAlg (pluckerOp p) Q) (affineMinor p * Q₀) (pluckerDeg p + d) := by
    have hleQ := support_isHomogLead_le hQ
    have hXpd (a b : Fin 6) :
        ∀ m ∈ (MvPolynomial.X a * MvPolynomial.pderiv b Q).support, monDeg6 m < 2 + d :=
      support_mul_deg (P := (· < 2 + d)) (support_X6_eq a) fun n hn ↦ by
        have := support_pderiv_deg_lt b hleQ n hn; omega
    have h2 (a b : Fin 6) :
        ∀ m ∈ (MvPolynomial.X a * MvPolynomial.pderiv b Q -
          MvPolynomial.X b * MvPolynomial.pderiv a Q).support, monDeg6 m < 2 + d := fun m hm ↦
      (support_sub_union hm).elim (hXpd a b m) (hXpd b a m)
    refine ⟨support_mul_deg (P := (· = pluckerDeg p + d)) (haff_deg p)
      (fun n hn ↦ by rw [hQ.1 n hn]), fun m hm ↦ ?_⟩
    rw [evalAtZeroAlg_pluckerOp_apply] at hm
    have hstep (E : MvPolynomial (Fin 6) ℝ) (hE : ∀ m ∈ E.support, monDeg6 m < pluckerDeg p + d)
        (hm' : m ∈ (affineMinor p * Q + E - affineMinor p * Q₀).support) :
        monDeg6 m < pluckerDeg p + d := by
      rw [show affineMinor p * Q + E - affineMinor p * Q₀ = affineMinor p * (Q - Q₀) + E by ring]
        at hm'
      exact (Finset.mem_union.mp (MvPolynomial.support_add hm')).elim
        (support_mul_deg (P := (· < pluckerDeg p + d)) (haff_deg p)
          (fun n hn ↦ Nat.add_lt_add_left (hQ.2 n hn) _) m) (hE m)
    rcases pluckerPair_cases p with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hstep 0 (by simp) hm
    · exact hstep _ (fun m' hm' ↦ (support_pderiv_deg_lt 0 hleQ m' hm').trans
        (by simp [pluckerDeg])) hm
    · exact hstep _ (fun m' hm' ↦ (support_pderiv_deg_lt 1 hleQ m' hm').trans
        (by simp [pluckerDeg])) hm
    · exact hstep _ (fun m' hm' ↦ (support_pderiv_deg_lt 2 hleQ m' hm').trans
        (by simp [pluckerDeg])) hm
    · exact hstep 0 (by simp) hm
    · exact hstep 0 (by simp) hm
    · exact hstep 0 (by simp) hm
    · exact hstep _ (h2 0 1) hm
    · exact hstep _ (h2 0 2) hm
    · exact hstep _ (h2 1 2) hm
  have hl : ∀ l : List PluckerPair, IsHomogLead (evalAtZero (l.map pluckerOp).prod)
      (l.map (affineMinor (K := ℝ))).prod (l.map pluckerDeg).sum := fun l ↦ by
    induction l with
    | nil =>
      simp only [List.map_nil, List.prod_nil, List.sum_nil, evalAtZero_one]
      exact ⟨fun m hm ↦ by
        simp [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm), monDeg6], by simp⟩
    | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, evalAtZero_mul]
      exact hstep_p p ih
  have h := hl (List.ofFn T.1)
  have h1 : (List.ofFn T.1).map pluckerOp = List.ofFn fun i : Fin n ↦ pluckerOp (T.1 i) := by
    rw [List.map_ofFn]; rfl
  have h2 : ((List.ofFn T.1).map (affineMinor (K := ℝ))).prod = ssytAffineProd T := by
    rw [List.map_ofFn, List.prod_ofFn, ssytAffineProd_def]; rfl
  have h3 : ((List.ofFn T.1).map pluckerDeg).sum = ssytDeg T := by
    rw [List.map_ofFn, List.sum_ofFn, ssytDeg]; rfl
  rwa [h1, h2, h3] at h

/-- The tableau operators `ssytOp T` (`T : SSYT2 n`) are `ℝ`-linearly independent in `spatialOp`. -/
theorem linearIndependent_ssytOp (n : ℕ) : LinearIndependent ℝ (ssytOp (n := n)) := by
  classical
  refine LinearIndependent.of_comp evalAtZero (Fintype.linearIndependent_iff.mpr fun f hfsum ↦ ?_)
  by_contra hne; push Not at hne
  let S : Finset (SSYT2 n) := Finset.univ.filter fun T ↦ f T ≠ 0
  have hS : S.Nonempty := let ⟨T, hT⟩ := hne; ⟨T, Finset.mem_filter.mpr ⟨Finset.mem_univ T, hT⟩⟩
  obtain ⟨T₀, hT₀, hmax⟩ := Finset.exists_max_image S ssytDeg hS
  set D := ssytDeg T₀
  let cTop : SSYT2 n → ℝ := fun T ↦ if ssytDeg T = D then f T else 0
  have htop : ∑ T : SSYT2 n, cTop T • ssytAffineProd (K := ℝ) T = 0 := by
    ext m
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, MvPolynomial.coeff_sum]
    by_cases hmD : monDeg6 m = D
    · have h0 := congrArg (fun P : MvPolynomial (Fin 6) ℝ ↦ P.coeff m) hfsum
      rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply,
        MvPolynomial.coeff_sum] at h0
      rw [← h0]; refine Finset.sum_congr rfl fun T _ ↦ ?_
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul]
      change cTop T * (ssytAffineProd (K := ℝ) T).coeff m = f T * (evalAtZero (ssytOp T)).coeff m
      by_cases hfT : f T = 0
      · simp [cTop, hfT]
      · have hle : ssytDeg T ≤ D := hmax T (Finset.mem_filter.mpr ⟨Finset.mem_univ T, hfT⟩)
        have hlead := isHomogLead_evalAtZero_ssytOp T
        by_cases hdeg : ssytDeg T = D
        · simp only [cTop, hdeg, ↓reduceIte]
          have hsub0 : (evalAtZero (ssytOp T) - ssytAffineProd T).coeff m = 0 := by
            by_contra hnz; have := hlead.2 m (MvPolynomial.mem_support_iff.mpr hnz); omega
          rw [MvPolynomial.coeff_sub, sub_eq_zero] at hsub0; rw [hsub0]
        · simp only [cTop, hdeg, ↓reduceIte, zero_mul]
          have hev_m : (evalAtZero (ssytOp T)).coeff m = 0 := by
            by_contra hnz
            have := support_isHomogLead_le hlead m (MvPolynomial.mem_support_iff.mpr hnz); omega
          rw [hev_m, mul_zero]
    · refine Finset.sum_eq_zero fun T _ ↦ ?_
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hdeg : ssytDeg T = D
      · have h0 : (ssytAffineProd (K := ℝ) T).coeff m = 0 := by
          by_contra hnz
          exact hmD (((isHomogLead_evalAtZero_ssytOp T).1 m
            (MvPolynomial.mem_support_iff.mpr hnz)).trans hdeg)
        rw [h0, mul_zero]
      · simp [cTop, hdeg]
  have hc0 := Fintype.linearIndependent_iff.mp (linearIndependent_ssytAffineProd (K := ℝ) n)
    cTop htop T₀
  exact (Finset.mem_filter.mp hT₀).2 (by simpa [cTop, D] using hc0)

/-! ### 4. Injectivity of `evalAtZero` on the heat commutator kernel and nilpotency PDE -/

/-- Spatial `q`-degree `m 0 + m 1 + m 2` of a phase-space monomial `m : Fin 6 →₀ ℕ`. -/
@[expose]
def qDeg6 (m : Fin 6 →₀ ℕ) : ℕ := m 0 + m 1 + m 2

/-- Spatial derivative `p`-degree `m 3 + m 4 + m 5` of a phase-space monomial `m : Fin 6 →₀ ℕ`. -/
@[expose]
def pDeg6 (m : Fin 6 →₀ ℕ) : ℕ := m 3 + m 4 + m 5

private lemma monDeg6_eq_qDeg6_add_pDeg6 (m : Fin 6 →₀ ℕ) : monDeg6 m = qDeg6 m + pDeg6 m := by
  rw [monDeg6, Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_six, qDeg6, pDeg6]; omega

/-- Spatial coordinate exponent `(γ 1, γ 2, γ 3, 0, 0, 0)` extracted from `γ : Fin 4 →₀ ℕ`. -/
@[expose]
noncomputable def qExpOf (γ : Fin 4 →₀ ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 0 (γ 1) + Finsupp.single 1 (γ 2) + Finsupp.single 2 (γ 3)

private noncomputable def pExpOf (α : Fin 4 →₀ ℕ) : Fin 6 →₀ ℕ :=
  Finsupp.single 3 (α 1) + Finsupp.single 4 (α 2) + Finsupp.single 5 (α 3)

private noncomputable def coeffExp4 (k : ℕ) (m : Fin 6 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 0 k + Finsupp.single 1 (m 0) + Finsupp.single 2 (m 1) + Finsupp.single 3 (m 2)

private noncomputable def derivExp4 (m : Fin 6 →₀ ℕ) : Fin 4 →₀ ℕ :=
  Finsupp.single 1 (m 3) + Finsupp.single 2 (m 4) + Finsupp.single 3 (m 5)

/-- Extract the `t^k`-coefficient of `p : MvPolynomial (Fin 4) ℝ`, mapped into `X 0, X 1, X 2` of
`MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def polySlice (k : ℕ) : MvPolynomial (Fin 4) ℝ →ₗ[ℝ] MvPolynomial (Fin 6) ℝ :=
  (Finsupp.lsum ℝ fun γ : Fin 4 →₀ ℕ ↦
    LinearMap.smulRight (LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (if γ 0 = k then MvPolynomial.monomial (qExpOf γ) (1 : ℝ) else 0)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma polySlice_monomial (k : ℕ) (γ : Fin 4 →₀ ℕ) (r : ℝ) :
    polySlice k (MvPolynomial.monomial γ r) =
      if γ 0 = k then MvPolynomial.monomial (qExpOf γ) r else 0 := by
  rw [polySlice, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum ℝ _) (Finsupp.single γ r) = _
  rw [Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_apply]
  split_ifs <;> simp [MvPolynomial.smul_monomial]

private lemma coeff_polySlice (k : ℕ) (p : MvPolynomial (Fin 4) ℝ) (m : Fin 6 →₀ ℕ) :
    (polySlice k p).coeff m = if pDeg6 m = 0 then p.coeff (coeffExp4 k m) else 0 := by
  induction p using MvPolynomial.induction_on' with
  | monomial γ r =>
    rw [polySlice_monomial]
    have hiff : (γ 0 = k ∧ qExpOf γ = m) ↔ (pDeg6 m = 0 ∧ γ = coeffExp4 k m) := by
      constructor
      · rintro ⟨h0, rfl⟩; refine ⟨by simp [pDeg6, qExpOf], ?_⟩
        ext i; fin_cases i <;> simp [coeffExp4, qExpOf, h0]
      · rintro ⟨hp, rfl⟩; refine ⟨by simp [coeffExp4], ?_⟩
        ext j; fin_cases j <;> simp [qExpOf, coeffExp4, pDeg6] at hp ⊢ <;> omega
    by_cases h1 : γ 0 = k <;> by_cases h2 : pDeg6 m = 0
    · rw [ite_eq_left h1, ite_eq_left h2, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
      by_cases h3 : qExpOf γ = m
      · rw [ite_eq_left h3, ite_eq_left (hiff.mp ⟨h1, h3⟩).2]
      · rw [ite_eq_right h3, ite_eq_right fun h4 ↦ h3 (hiff.mpr ⟨h2, h4⟩).2]
    · rw [ite_eq_left h1, ite_eq_right h2, MvPolynomial.coeff_monomial,
        ite_eq_right fun h3 ↦ h2 (hiff.mp ⟨h1, h3⟩).1]
    · rw [ite_eq_right h1, ite_eq_left h2, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, MvPolynomial.coeff_monomial,
        ite_eq_right fun h4 ↦ h1 (hiff.mpr ⟨h2, h4⟩).1]
    · rw [ite_eq_right h1, ite_eq_right h2, AddMonoidAlgebra.coeff_zero]; rfl
  | add p₁ p₂ ih₁ ih₂ =>
    rw [map_add, DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _),
      DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _)]
    change (polySlice k p₁).coeff m + (polySlice k p₂).coeff m =
      if pDeg6 m = 0 then p₁.coeff (coeffExp4 k m) + p₂.coeff (coeffExp4 k m) else 0
    rw [ih₁, ih₂]; split_ifs <;> simp

private lemma polySlice_pderiv_succ (k : ℕ) (s : Fin 3) (p : MvPolynomial (Fin 4) ℝ) :
    polySlice k (MvPolynomial.pderiv s.succ p) = MvPolynomial.pderiv (qIdx s) (polySlice k p) := by
  ext m; rw [coeff_polySlice, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv, coeff_polySlice]
  have hp_iff : pDeg6 (m + Finsupp.single (qIdx s) 1) = 0 ↔ pDeg6 m = 0 := by
    fin_cases s <;> simp [pDeg6, qIdx]
  by_cases hp : pDeg6 m = 0
  · rw [ite_eq_left hp, ite_eq_left (hp_iff.mpr hp),
      show coeffExp4 k m + Finsupp.single s.succ 1 = coeffExp4 k (m + Finsupp.single (qIdx s) 1)
        by ext i; fin_cases s <;> fin_cases i <;> simp [coeffExp4, qIdx],
      show coeffExp4 k m s.succ = m (qIdx s) by fin_cases s <;> simp [coeffExp4, qIdx]]
  · rw [ite_eq_right hp, ite_eq_right (mt hp_iff.mp hp), zero_mul]

/-- Symbol-level `t^k`-slice linear map `MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ) →ₗ[ℝ]
MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def sliceAtTSym (k : ℕ) :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ) →ₗ[ℝ] MvPolynomial (Fin 6) ℝ :=
  (Finsupp.lsum ℝ fun α : Fin 4 →₀ ℕ ↦
    (LinearMap.mulRight ℝ (pMon6 α)).comp (polySlice k)).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

private lemma sliceAtTSym_monomial (k : ℕ) (α : Fin 4 →₀ ℕ) (p : MvPolynomial (Fin 4) ℝ) :
    sliceAtTSym k (MvPolynomial.monomial α p) = polySlice k p * pMon6 α := by
  rw [sliceAtTSym, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum ℝ _) (Finsupp.single α p) = _
  rw [Finsupp.lsum_single]; rfl

/-- The `t^k`-slice of a spatial differential operator `R : spatialOp` as a linear map into
`MvPolynomial (Fin 6) ℝ`, extracting the `t^k`-coefficient of each PBW symbol coefficient. -/
@[expose]
noncomputable def sliceAtT (k : ℕ) : spatialOp →ₗ[ℝ] MvPolynomial (Fin 6) ℝ :=
  (sliceAtTSym k).comp (weylSymbolLinearEquiv.toLinearMap.comp spatialToWeyl.toLinearMap)

/-- The `t^0`-slice `sliceAtT 0 R` equals `evalAtZero R`. -/
theorem sliceAtT_zero (R : spatialOp) : sliceAtT 0 R = evalAtZero R := by
  have hz (p : MvPolynomial (Fin 4) ℝ) : polySlice 0 p = evalZeroCoord p := by
    induction p using MvPolynomial.induction_on' with
    | monomial γ r =>
      rw [polySlice_monomial, evalZeroCoord, MvPolynomial.aeval_monomial,
        MvPolynomial.algebraMap_eq]
      have hprod : (Finsupp.prod γ fun i e ↦ (![0, MvPolynomial.X 0, MvPolynomial.X 1,
          MvPolynomial.X 2] : Fin 4 → MvPolynomial (Fin 6) ℝ) i ^ e) =
          (0 : MvPolynomial (Fin 6) ℝ) ^ γ 0 * MvPolynomial.X 0 ^ γ 1 * MvPolynomial.X 1 ^ γ 2 *
            MvPolynomial.X 2 ^ γ 3 := by
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ ↦ pow_zero _),
          Fin.prod_univ_four]; simp [mul_assoc]
      rw [hprod]; by_cases h0 : γ 0 = 0
      · rw [ite_eq_left h0, h0, pow_zero, one_mul, qExpOf]
        simp only [MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
          MvPolynomial.monomial_mul_monomial, mul_one, add_assoc]
      · rw [ite_eq_right h0, zero_pow h0]; simp
    | add p₁ p₂ ih₁ ih₂ => simp [map_add, ih₁, ih₂]
  rw [evalAtZero_eq_sum]; change sliceAtTSym 0 (weylSymbol (spatialToWeyl R)) = _
  conv_lhs => rw [← (weylSymbol (spatialToWeyl R)).support_sum_monomial_coeff, map_sum]
  exact Finset.sum_congr rfl fun α _ ↦ by rw [sliceAtTSym_monomial, hz]

private lemma coeff_sliceAtT (k : ℕ) (R : spatialOp) (m : Fin 6 →₀ ℕ) :
    (sliceAtT k R).coeff m =
      ((weylSymbol (spatialToWeyl R)).coeff (derivExp4 m)).coeff (coeffExp4 k m) := by
  have h0 := (mem_spatialOp_iff (spatialToWeyl R)).mp R.2
  have hterm (α : Fin 4 →₀ ℕ) (hα0 : α 0 = 0) (p : MvPolynomial (Fin 4) ℝ) :
      (polySlice k p * pMon6 α).coeff m =
        if α = derivExp4 m then p.coeff (coeffExp4 k m) else 0 := by
    have hpm : pMon6 α = MvPolynomial.monomial (pExpOf α) 1 := by
      simp [pMon6, pExpOf, MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial,
        add_assoc]
    rw [hpm, mul_comm, MvPolynomial.coeff_monomial_mul', one_mul]
    have hiff : (pExpOf α ≤ m ∧ pDeg6 (m - pExpOf α) = 0) ↔ α = derivExp4 m := by
      constructor
      · rintro ⟨hle, hp0⟩; ext i
        have h3 := hle 3; have h4 := hle 4; have h5 := hle 5
        simp [pExpOf] at h3 h4 h5; simp [pDeg6, pExpOf] at hp0
        fin_cases i <;> simp [derivExp4, hα0] <;> omega
      · rintro rfl; refine ⟨fun j ↦ ?_, by simp [pDeg6, pExpOf, derivExp4]⟩
        fin_cases j <;> simp [pExpOf, derivExp4]
    by_cases hle : pExpOf α ≤ m <;> by_cases hEq : α = derivExp4 m
    · rw [ite_eq_left hle, ite_eq_left hEq, coeff_polySlice, ite_eq_left (hiff.mpr hEq).2,
        show coeffExp4 k (m - pExpOf α) = coeffExp4 k m by
          ext i; fin_cases i <;> simp [coeffExp4, pExpOf]]
    · rw [ite_eq_left hle, ite_eq_right hEq, coeff_polySlice,
        ite_eq_right fun hp0 ↦ hEq (hiff.mp ⟨hle, hp0⟩)]
    · exact absurd (hiff.mpr hEq).1 hle
    · rw [ite_eq_right hle, ite_eq_right hEq]
  change (sliceAtTSym k (weylSymbol (spatialToWeyl R))).coeff m = _
  conv_lhs => rw [← (weylSymbol (spatialToWeyl R)).support_sum_monomial_coeff, map_sum,
    MvPolynomial.coeff_sum]
  rw [Finset.sum_congr rfl fun α hα ↦ by rw [sliceAtTSym_monomial, hterm α (h0 α hα)]]
  by_cases hmem : derivExp4 m ∈ (weylSymbol (spatialToWeyl R)).support
  · rw [Finset.sum_eq_single (derivExp4 m)]
    · simp
    · intro α _ hne; simp [hne]
    · intro hnm; exact absurd hmem hnm
  · rw [MvPolynomial.notMem_support_iff.mp hmem, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
    exact Finset.sum_eq_zero fun α hα ↦ by simp [show α ≠ derivExp4 m from fun h ↦ hmem (h ▸ hα)]

/-- Spatial Laplacian `∂_{q_0}^2 + ∂_{q_1}^2 + ∂_{q_2}^2` on `MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def laplacianQ (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.pderiv 0 (MvPolynomial.pderiv 0 P) +
    MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 P) +
    MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 P)

/-- Poisson-type raising derivation `E_{21} = p_0 ∂_{q_0} + p_1 ∂_{q_1} + p_2 ∂_{q_2}` on
`MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def e21Deriv (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  MvPolynomial.X 3 * MvPolynomial.pderiv 0 P +
    MvPolynomial.X 4 * MvPolynomial.pderiv 1 P +
    MvPolynomial.X 5 * MvPolynomial.pderiv 2 P

theorem e21Deriv_def (P : MvPolynomial (Fin 6) ℝ) :
    e21Deriv P = MvPolynomial.X 3 * MvPolynomial.pderiv 0 P +
      MvPolynomial.X 4 * MvPolynomial.pderiv 1 P +
      MvPolynomial.X 5 * MvPolynomial.pderiv 2 P := by rfl

/-- Recurrence relating consecutive `t`-slices of `R` to `sliceAtT k (heatCommutator R)`:
`sliceAtT k (heatCommutator R) = (k + 1) • sliceAtT (k + 1) R - laplacianQ (sliceAtT k R) -
2 • e21Deriv (sliceAtT k R)`. -/
theorem sliceAtT_heatCommutator (k : ℕ) (R : spatialOp) :
    sliceAtT k (heatCommutator R) =
      ((k + 1 : ℕ) : ℝ) • sliceAtT (k + 1) R -
        laplacianQ (sliceAtT k R) - (2 : ℝ) • e21Deriv (sliceAtT k R) := by
  have hpd_zero (p : MvPolynomial (Fin 4) ℝ) :
      polySlice k (MvPolynomial.pderiv 0 p) = ((k + 1 : ℕ) : ℝ) • polySlice (k + 1) p := by
    ext m; rw [coeff_polySlice, MvPolynomial.coeff_smul, coeff_polySlice, smul_eq_mul]
    split_ifs with hp
    · rw [MvPolynomial.coeff_pderiv,
        show coeffExp4 k m + Finsupp.single 0 1 = coeffExp4 (k + 1) m by
          ext i; fin_cases i <;> simp [coeffExp4],
        show coeffExp4 k m 0 = k by simp [coeffExp4], mul_comm, Nat.cast_add, Nat.cast_one]
    · simp
  have hpd_pMon (s : Fin 3) (Q : MvPolynomial (Fin 6) ℝ) (α : Fin 4 →₀ ℕ) :
      MvPolynomial.pderiv (qIdx s) (Q * pMon6 α) = MvPolynomial.pderiv (qIdx s) Q * pMon6 α := by
    have hp0 : MvPolynomial.pderiv (qIdx s) (pMon6 α) = 0 := by
      rw [pMon6, show (3 : Fin 6) = pIdx 0 from rfl, show (4 : Fin 6) = pIdx 1 from rfl,
        show (5 : Fin 6) = pIdx 2 from rfl, Derivation.leibniz, Derivation.leibniz,
        pderiv_qIdx_X_pIdx_pow, pderiv_qIdx_X_pIdx_pow, pderiv_qIdx_X_pIdx_pow]; simp
    rw [Derivation.leibniz, hp0, smul_zero, zero_add, smul_eq_mul, mul_comm]
  let bOp (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) : spatialOp :=
    ⟨(mulLeftOp p * dMonomialOp (embedSpatial β) : WeylOp).1,
      spatialOp.mul_mem (mulLeftOp_mem_spatialOp p) (dMonomialOp_embedSpatial_mem_spatialOp β)⟩
  have hbW (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) :
      spatialToWeyl (bOp p β) = mulLeftOp p * dMonomialOp (embedSpatial β) := Subtype.ext rfl
  have hbase (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) :
      sliceAtT k (heatCommutator (bOp p β)) =
        ((k + 1 : ℕ) : ℝ) • sliceAtT (k + 1) (bOp p β) -
          laplacianQ (sliceAtT k (bOp p β)) - (2 : ℝ) • e21Deriv (sliceAtT k (bOp p β)) := by
    have hcommD : heatOp * dMonomialOp (embedSpatial β) =
        dMonomialOp (embedSpatial β) * heatOp := by
      rw [heatOp_def]; simp only [sub_mul, mul_sub, add_mul, mul_add]
      rw [commute_dOp_dMonomialOp 0,
        (Commute.pow_left (commute_dOp_dMonomialOp 1 (embedSpatial β)) 2).eq,
        (Commute.pow_left (commute_dOp_dMonomialOp 2 (embedSpatial β)) 2).eq,
        (Commute.pow_left (commute_dOp_dMonomialOp 3 (embedSpatial β)) 2).eq]
    have hhex : spatialToWeyl (heatCommutator (bOp p β)) =
        ((dOp 0 * mulLeftOp p - mulLeftOp p * dOp 0) -
          ((dOp 1 ^ 2 * mulLeftOp p - mulLeftOp p * dOp 1 ^ 2) +
            (dOp 2 ^ 2 * mulLeftOp p - mulLeftOp p * dOp 2 ^ 2) +
            (dOp 3 ^ 2 * mulLeftOp p - mulLeftOp p * dOp 3 ^ 2))) *
          dMonomialOp (embedSpatial β) := by
      rw [spatialToWeyl_heatCommutator, hbW, mul_assoc (mulLeftOp p), ← hcommD, heatOp_def]
      noncomm_ring
    have hsym : weylSymbol (spatialToWeyl (heatCommutator (bOp p β))) =
        MvPolynomial.monomial (embedSpatial β) (MvPolynomial.pderiv 0 p -
          (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p) +
            MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p) +
            MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 p))) -
        ((2 : ℝ) • MvPolynomial.monomial (embedSpatial β + Finsupp.single 1 1)
            (MvPolynomial.pderiv 1 p) +
          (2 : ℝ) • MvPolynomial.monomial (embedSpatial β + Finsupp.single 2 1)
            (MvPolynomial.pderiv 2 p) +
          (2 : ℝ) • MvPolynomial.monomial (embedSpatial β + Finsupp.single 3 1)
            (MvPolynomial.pderiv 3 p)) := by
      rw [hhex, dOp_mul_mulLeftOp_sub, dOp_sq_mul_mulLeftOp_sub 1, dOp_sq_mul_mulLeftOp_sub 2,
        dOp_sq_mul_mulLeftOp_sub 3]
      simp only [sub_mul, add_mul, mul_assoc, dOp_mul_dMonomialOp, weylSymbol_sub, weylSymbol_add,
        two_smul, weylSymbol_mulLeftOp_mul_dMonomialOp, map_sub, map_add]; abel
    have hpm (s : Fin 3) : pMon6 (embedSpatial β + Finsupp.single s.succ 1) =
        MvPolynomial.X (pIdx s) * pMon6 (embedSpatial β) := by
      fin_cases s <;> simp [pMon6, pIdx, pow_succ] <;> ring
    have hpd0 (q) : polySlice k (MvPolynomial.pderiv 1 q) = MvPolynomial.pderiv 0 (polySlice k q) :=
      polySlice_pderiv_succ k 0 q
    have hpd1 (q) : polySlice k (MvPolynomial.pderiv 2 q) = MvPolynomial.pderiv 1 (polySlice k q) :=
      polySlice_pderiv_succ k 1 q
    have hpd2 (q) : polySlice k (MvPolynomial.pderiv 3 q) = MvPolynomial.pderiv 2 (polySlice k q) :=
      polySlice_pderiv_succ k 2 q
    have hpm0 : pMon6 (embedSpatial β + Finsupp.single 1 1) =
        MvPolynomial.X 3 * pMon6 (embedSpatial β) := hpm 0
    have hpm1 : pMon6 (embedSpatial β + Finsupp.single 2 1) =
        MvPolynomial.X 4 * pMon6 (embedSpatial β) := hpm 1
    have hpm2 : pMon6 (embedSpatial β + Finsupp.single 3 1) =
        MvPolynomial.X 5 * pMon6 (embedSpatial β) := hpm 2
    have h0 (Q) : MvPolynomial.pderiv 0 (Q * pMon6 (embedSpatial β)) =
        MvPolynomial.pderiv 0 Q * pMon6 (embedSpatial β) := hpd_pMon 0 Q _
    have h1 (Q) : MvPolynomial.pderiv 1 (Q * pMon6 (embedSpatial β)) =
        MvPolynomial.pderiv 1 Q * pMon6 (embedSpatial β) := hpd_pMon 1 Q _
    have h2 (Q) : MvPolynomial.pderiv 2 (Q * pMon6 (embedSpatial β)) =
        MvPolynomial.pderiv 2 Q * pMon6 (embedSpatial β) := hpd_pMon 2 Q _
    change sliceAtTSym k (weylSymbol (spatialToWeyl (heatCommutator (bOp p β)))) =
      ((k + 1 : ℕ) : ℝ) • sliceAtTSym (k + 1) (weylSymbol (spatialToWeyl (bOp p β))) -
        laplacianQ (sliceAtTSym k (weylSymbol (spatialToWeyl (bOp p β)))) -
        (2 : ℝ) • e21Deriv (sliceAtTSym k (weylSymbol (spatialToWeyl (bOp p β))))
    rw [hsym, hbW, weylSymbol_mulLeftOp_mul_dMonomialOp]
    simp only [map_sub, map_add, map_smul, sliceAtTSym_monomial, hpd_zero, hpd0, hpd1, hpd2,
      hpm0, hpm1, hpm2, laplacianQ, e21Deriv, h0, h1, h2]
    simp only [Algebra.smul_def]; ring
  have hR : R = ∑ α ∈ (weylSymbol (spatialToWeyl R)).support,
      bOp ((weylSymbol (spatialToWeyl R)).coeff α) (restrictSpatial α) := by
    apply spatialToWeyl_injective; conv_lhs => rw [spatialOp_eq_sum R]
    rw [spatialToWeyl_sum]; exact Finset.sum_congr rfl fun α _ ↦ (hbW _ _).symm
  have hlap_sum (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 6) ℝ) :
      laplacianQ (∑ α ∈ s, f α) = ∑ α ∈ s, laplacianQ (f α) := by
    simp only [laplacianQ, map_sum, Finset.sum_add_distrib]
  have he21_sum (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → MvPolynomial (Fin 6) ℝ) :
      e21Deriv (∑ α ∈ s, f α) = ∑ α ∈ s, e21Deriv (f α) := by
    simp only [e21Deriv, map_sum, Finset.mul_sum, Finset.sum_add_distrib]
  conv_lhs => rw [hR]
  conv_rhs => rw [hR]
  rw [heatCommutator_sum, map_sum, map_sum, map_sum, hlap_sum, he21_sum, Finset.smul_sum,
    Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun α _ ↦ hbase _ _

/-- Every `t`-slice of `R` determines `R` uniquely: if `sliceAtT k R = 0` for all `k`, then
`R = 0`. -/
theorem eq_zero_of_forall_sliceAtT_eq_zero {R : spatialOp} (h : ∀ k, sliceAtT k R = 0) : R = 0 := by
  have h0 := (mem_spatialOp_iff (spatialToWeyl R)).mp R.2
  have hsym : weylSymbol (spatialToWeyl R) = 0 := by
    ext α γ
    by_cases hα0 : α 0 = 0
    · let m : Fin 6 →₀ ℕ := qExpOf γ + pExpOf α
      have hc := congrArg (fun P : MvPolynomial (Fin 6) ℝ ↦ P.coeff m) (h (γ 0))
      rw [coeff_sliceAtT, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply] at hc
      have hα : derivExp4 m = α := by
        ext i; fin_cases i <;> simp [derivExp4, m, qExpOf, pExpOf, hα0]
      have hγ : coeffExp4 (γ 0) m = γ := by
        ext i; fin_cases i <;> simp [coeffExp4, m, qExpOf, pExpOf]
      rw [hα, hγ] at hc; simpa using hc
    · simp [MvPolynomial.notMem_support_iff.mp (fun hm ↦ hα0 (h0 α hm))]
  exact spatialToWeyl_injective (weylSymbol_injective (by simpa using hsym))

/-- Injectivity of `evalAtZero` on operators in the kernel of `heatCommutator`: any symmetry
operator commuting with `heatOp` is uniquely determined by its symbol at `t = 0`. -/
theorem evalAtZero_injective_on_heatKernel {R : spatialOp}
    (hcomm : heatCommutator R = 0) (h0 : evalAtZero R = 0) : R = 0 := by
  have hslice : ∀ k, sliceAtT k R = 0 := by
    intro k; induction k with
    | zero => rwa [sliceAtT_zero]
    | succ k ih =>
      have hrec := sliceAtT_heatCommutator k R; rw [hcomm, map_zero, ih] at hrec
      rw [show laplacianQ 0 = 0 by simp [laplacianQ], show e21Deriv 0 = 0 by simp [e21Deriv],
        smul_zero, sub_zero, sub_zero] at hrec
      exact (smul_eq_zero.mp hrec.symm).resolve_left (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k))
  exact eq_zero_of_forall_sliceAtT_eq_zero hslice

private lemma coeff_sum_ite (P : (Fin 6 →₀ ℕ) → Prop) [DecidablePred P]
    (Q : MvPolynomial (Fin 6) ℝ) (μ : Fin 6 →₀ ℕ) :
    (∑ ν ∈ Q.support, if P ν then MvPolynomial.monomial ν (Q.coeff ν) else 0).coeff μ =
      if P μ then Q.coeff μ else 0 := by
  rw [MvPolynomial.coeff_sum]
  by_cases hmem : μ ∈ Q.support
  · rw [Finset.sum_eq_single μ]
    · split_ifs <;> simp
    · intro ν _ hne; split_ifs <;> simp [MvPolynomial.coeff_monomial, hne]
    · intro hnm; exact absurd hmem hnm
  · rw [MvPolynomial.notMem_support_iff.mp hmem, ite_self]
    exact Finset.sum_eq_zero fun ν hν ↦ by
      split_ifs <;> simp [MvPolynomial.coeff_monomial, show ν ≠ μ from fun h ↦ hmem (h ▸ hν)]

/-- Bihomogeneous `(d, m)`-component of `P : MvPolynomial (Fin 6) ℝ`, keeping monomials of
`q`-degree `d` and `p`-degree `m`. -/
@[expose]
noncomputable def bihomogPart (d m : ℕ) (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  ∑ μ ∈ P.support, if qDeg6 μ = d ∧ pDeg6 μ = m then MvPolynomial.monomial μ (P.coeff μ) else 0

/-- Coefficient extraction for the `(d, m)`-bihomogeneous component `bihomogPart d m P`. -/
theorem coeff_bihomogPart (d m : ℕ) (P : MvPolynomial (Fin 6) ℝ) (μ : Fin 6 →₀ ℕ) :
    (bihomogPart d m P).coeff μ = if qDeg6 μ = d ∧ pDeg6 μ = m then P.coeff μ else 0 :=
  coeff_sum_ite (fun ν ↦ qDeg6 ν = d ∧ pDeg6 ν = m) P μ

/-- Homogeneous total-degree `D` part of `P : MvPolynomial (Fin 6) ℝ`. -/
@[expose]
noncomputable def homogPart (D : ℕ) (P : MvPolynomial (Fin 6) ℝ) : MvPolynomial (Fin 6) ℝ :=
  ∑ μ ∈ P.support, if monDeg6 μ = D then MvPolynomial.monomial μ (P.coeff μ) else 0

private lemma coeff_homogPart (D : ℕ) (P : MvPolynomial (Fin 6) ℝ) (μ : Fin 6 →₀ ℕ) :
    (homogPart D P).coeff μ = if monDeg6 μ = D then P.coeff μ else 0 :=
  coeff_sum_ite (fun ν ↦ monDeg6 ν = D) P μ

private lemma coeff_e21Deriv (P : MvPolynomial (Fin 6) ℝ) (μ : Fin 6 →₀ ℕ) :
    (e21Deriv P).coeff μ = ∑ s : Fin 3,
      if Finsupp.single (pIdx s) 1 ≤ μ then
        P.coeff (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) *
          ((μ (qIdx s) + 1 : ℕ) : ℝ) else 0 := by
  have ht (s : Fin 3) : (MvPolynomial.X (pIdx s) * MvPolynomial.pderiv (qIdx s) P).coeff μ =
      if Finsupp.single (pIdx s) 1 ≤ μ then
        P.coeff (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) *
          ((μ (qIdx s) + 1 : ℕ) : ℝ) else 0 := by
    rw [MvPolynomial.X, MvPolynomial.coeff_monomial_mul', one_mul]
    split_ifs with h
    · rw [MvPolynomial.coeff_pderiv, Finsupp.tsub_apply,
        Finsupp.single_eq_of_ne (pIdx_ne_qIdx s s).symm, Nat.sub_zero, Nat.cast_add, Nat.cast_one]
    · rfl
  rw [Fin.sum_univ_three, ← ht 0, ← ht 1, ← ht 2]
  have hca (A B : MvPolynomial (Fin 6) ℝ) : (A + B).coeff μ = A.coeff μ + B.coeff μ :=
    DFunLike.congr_fun (AddMonoidAlgebra.coeff_add A B) μ
  change (MvPolynomial.X (pIdx 0) * MvPolynomial.pderiv (qIdx 0) P +
    MvPolynomial.X (pIdx 1) * MvPolynomial.pderiv (qIdx 1) P +
    MvPolynomial.X (pIdx 2) * MvPolynomial.pderiv (qIdx 2) P).coeff μ = _
  rw [hca, hca]

private lemma deg_shift_e21 {μ : Fin 6 →₀ ℕ} {s : Fin 3} (hle : Finsupp.single (pIdx s) 1 ≤ μ) :
    qDeg6 (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) = qDeg6 μ + 1 ∧
      pDeg6 (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) + 1 = pDeg6 μ ∧
      monDeg6 (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) = monDeg6 μ := by
  have hs : 1 ≤ μ (pIdx s) := by simpa using hle (pIdx s)
  have hq : qDeg6 (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) = qDeg6 μ + 1 := by
    fin_cases s <;> simp [qDeg6, pIdx, qIdx] <;> omega
  have hp : pDeg6 (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) + 1 = pDeg6 μ := by
    fin_cases s <;> simp [pDeg6, pIdx, qIdx] at hs ⊢ <;> omega
  refine ⟨hq, hp, ?_⟩
  rw [monDeg6_eq_qDeg6_add_pDeg6, monDeg6_eq_qDeg6_add_pDeg6]; omega

private lemma filter_e21Deriv {P₁ P₂ : (Fin 6 →₀ ℕ) → Prop} [DecidablePred P₁] [DecidablePred P₂]
    (h : ∀ μ (s : Fin 3), Finsupp.single (pIdx s) 1 ≤ μ →
      (P₁ (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) ↔ P₂ μ))
    (Q : MvPolynomial (Fin 6) ℝ) :
    e21Deriv (∑ μ ∈ Q.support, if P₁ μ then MvPolynomial.monomial μ (Q.coeff μ) else 0) =
      ∑ μ ∈ (e21Deriv Q).support,
        if P₂ μ then MvPolynomial.monomial μ ((e21Deriv Q).coeff μ) else 0 := by
  ext μ; rw [coeff_e21Deriv, coeff_sum_ite, coeff_e21Deriv]
  by_cases h2 : P₂ μ
  · rw [ite_eq_left h2]; refine Finset.sum_congr rfl fun s _ ↦ ?_
    split_ifs with hle
    · rw [coeff_sum_ite, ite_eq_left ((h μ s hle).mpr h2)]
    · rfl
  · rw [ite_eq_right h2]; refine Finset.sum_eq_zero fun s _ ↦ ?_
    split_ifs with hle
    · rw [coeff_sum_ite, ite_eq_right (fun h1 ↦ h2 ((h μ s hle).mp h1)), zero_mul]
    · rfl

/-- Nilpotency PDE on the top `(q, p)`-bihomogeneous components of `evalAtZero R` for any
`R ∈ heatSymmSpace n`: if every monomial in `evalAtZero R` has total `(q, p)`-degree at most `D`,
then for all `d, m : ℕ` with `d + m = D`, the bihomogeneous part `P_{d, m} = bihomogPart d m
(evalAtZero R)` satisfies `P_{d, m} = 0` when `n < m`, and `e21Deriv^[n - m + 1] P_{d, m} = 0`
when `m ≤ n`. -/
theorem e21_pow_bihomog_top_eq_zero {n D : ℕ} {R : spatialOp}
    (hR : R ∈ heatSymmSpace n)
    (hdeg : ∀ μ ∈ (evalAtZero R).support, monDeg6 μ ≤ D) (d m : ℕ) (hdm : d + m = D) :
    (n < m → bihomogPart d m (evalAtZero R) = 0) ∧
      (m ≤ n → e21Deriv^[n - m + 1] (bihomogPart d m (evalAtZero R)) = 0) := by
  have hpDeg_le (k : ℕ) : ∀ μ ∈ (sliceAtT k R).support, pDeg6 μ ≤ n := fun μ hμ ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_sliceAtT] at hμ
    have hmem : derivExp4 μ ∈ (weylSymbol (spatialToWeyl R)).support :=
      MvPolynomial.mem_support_iff.mpr fun h0 ↦ hμ (by rw [h0, AddMonoidAlgebra.coeff_zero]; rfl)
    simpa [spatialOrderOf, derivExp4, pDeg6] using (symOrder_le_iff R n).mp hR.2 (derivExp4 μ) hmem
  have hlap_lt {P : MvPolynomial (Fin 6) ℝ} (hP : ∀ μ ∈ P.support, monDeg6 μ ≤ D) :
      ∀ μ ∈ (laplacianQ P).support, monDeg6 μ < D := by
    have h2 (k : Fin 6) : ∀ μ ∈ (MvPolynomial.pderiv k (MvPolynomial.pderiv k P)).support,
        monDeg6 μ < D := fun μ hμ ↦
      support_pderiv_deg_lt k (fun ν hν ↦ le_of_lt (support_pderiv_deg_lt k hP ν hν)) μ hμ
    intro μ hμ; rw [laplacianQ] at hμ
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h12 | h3
    · exact (Finset.mem_union.mp (MvPolynomial.support_add h12)).elim (h2 0 μ) (h2 1 μ)
    · exact h2 2 μ h3
  have he21_le {P : MvPolynomial (Fin 6) ℝ} (hP : ∀ μ ∈ P.support, monDeg6 μ ≤ D) :
      ∀ μ ∈ (e21Deriv P).support, monDeg6 μ ≤ D := by
    intro μ hμ; rw [MvPolynomial.mem_support_iff, coeff_e21Deriv] at hμ
    by_contra hgt; push Not at hgt; refine hμ (Finset.sum_eq_zero fun s _ ↦ ?_)
    split_ifs with hle
    · have h0 : P.coeff (μ - Finsupp.single (pIdx s) 1 + Finsupp.single (qIdx s) 1) = 0 := by
        by_contra hnz; have := hP _ (MvPolynomial.mem_support_iff.mpr hnz)
        rw [(deg_shift_e21 hle).2.2] at this; omega
      rw [h0, zero_mul]
    · rfl
  have he21_iter (k d' m' : ℕ) (P : MvPolynomial (Fin 6) ℝ) :
      e21Deriv^[k] (bihomogPart d' m' P) =
        if k ≤ d' then bihomogPart (d' - k) (m' + k) (e21Deriv^[k] P) else 0 := by
    have h1 (a b : ℕ) (Q : MvPolynomial (Fin 6) ℝ) :
        e21Deriv (bihomogPart a b Q) =
          if 1 ≤ a then bihomogPart (a - 1) (b + 1) (e21Deriv Q) else 0 := by
      by_cases ha : 1 ≤ a
      · rw [ite_eq_left ha]
        exact filter_e21Deriv (fun μ s hle ↦ by
          have ⟨hq, hp, _⟩ := deg_shift_e21 hle
          constructor <;> rintro ⟨_, _⟩ <;> exact ⟨by omega, by omega⟩) Q
      · rw [ite_eq_right ha]; have ha0 : a = 0 := by omega
        rw [bihomogPart]
        simpa using filter_e21Deriv (P₂ := fun _ ↦ False) (fun μ s hle ↦ by
          have ⟨hq, _, _⟩ := deg_shift_e21 hle
          exact ⟨fun ⟨h1, _⟩ ↦ by omega, False.elim⟩) Q
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
      by_cases hkd : k + 1 ≤ d'
      · rw [ite_eq_left hkd, ite_eq_left (by omega : k ≤ d'), h1,
          ite_eq_left (by omega : 1 ≤ d' - k), show d' - k - 1 = d' - (k + 1) by omega,
          show m' + k + 1 = m' + (k + 1) by omega]
      · rw [ite_eq_right hkd]
        by_cases hk : k ≤ d'
        · rw [ite_eq_left hk, h1, ite_eq_right (by omega : ¬(1 ≤ d' - k))]
        · rw [ite_eq_right hk]; simp [e21Deriv]
  have hslice_top : ∀ k : ℕ,
      (∀ μ ∈ (sliceAtT k R).support, monDeg6 μ ≤ D) ∧
        ((Nat.factorial k : ℝ) • homogPart D (sliceAtT k R) =
          (2 : ℝ) ^ k • e21Deriv^[k] (homogPart D (evalAtZero R))) := by
    intro k; induction k with
    | zero => rw [sliceAtT_zero]; exact ⟨hdeg, by simp⟩
    | succ k ih =>
      have hrec := sliceAtT_heatCommutator k R; rw [hR.1, map_zero] at hrec
      have hnext : ((k + 1 : ℕ) : ℝ) • sliceAtT (k + 1) R =
          laplacianQ (sliceAtT k R) + (2 : ℝ) • e21Deriv (sliceAtT k R) := by
        rw [← sub_eq_zero, sub_add_eq_sub_sub]; exact hrec.symm
      have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
      have hdeg_next : ∀ μ ∈ (sliceAtT (k + 1) R).support, monDeg6 μ ≤ D := by
        intro μ hμ
        have hμ' : μ ∈ (((k + 1 : ℕ) : ℝ) • sliceAtT (k + 1) R).support := by
          rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_smul, smul_eq_mul]
          exact mul_ne_zero hk1 (MvPolynomial.mem_support_iff.mp hμ)
        rw [hnext] at hμ'
        exact (Finset.mem_union.mp (MvPolynomial.support_add hμ')).elim
          (fun h1 ↦ le_of_lt (hlap_lt ih.1 μ h1))
          (fun h2 ↦ he21_le ih.1 μ (MvPolynomial.support_smul h2))
      refine ⟨hdeg_next, ?_⟩
      have hhom_e21 : e21Deriv (homogPart D (sliceAtT k R)) =
          homogPart D (e21Deriv (sliceAtT k R)) :=
        filter_e21Deriv (fun μ s hle ↦ by rw [(deg_shift_e21 hle).2.2]) (sliceAtT k R)
      have hhom_step : ((k + 1 : ℕ) : ℝ) • homogPart D (sliceAtT (k + 1) R) =
          (2 : ℝ) • e21Deriv (homogPart D (sliceAtT k R)) := by
        rw [hhom_e21]; ext μ
        have hμ := congrArg (fun P : MvPolynomial (Fin 6) ℝ ↦ P.coeff μ) hnext
        rw [MvPolynomial.coeff_smul, DFunLike.congr_fun (AddMonoidAlgebra.coeff_add _ _)] at hμ
        change ((k + 1 : ℕ) : ℝ) • (sliceAtT (k + 1) R).coeff μ =
          (laplacianQ (sliceAtT k R)).coeff μ + ((2 : ℝ) • e21Deriv (sliceAtT k R)).coeff μ at hμ
        rw [MvPolynomial.coeff_smul, smul_eq_mul, smul_eq_mul] at hμ
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, coeff_homogPart]
        split_ifs with hμD
        · have hlap0 : (laplacianQ (sliceAtT k R)).coeff μ = 0 := by
            by_contra hnz; have := hlap_lt ih.1 μ (MvPolynomial.mem_support_iff.mpr hnz); omega
          rw [hμ, hlap0, zero_add]
        · simp
      have he21_smul (r : ℝ) (P : MvPolynomial (Fin 6) ℝ) : e21Deriv (r • P) = r • e21Deriv P := by
        simp only [e21Deriv, Derivation.map_smul, mul_smul_comm, smul_add]
      rw [Nat.factorial_succ, Nat.cast_mul, mul_comm ((k + 1 : ℕ) : ℝ), mul_smul, hhom_step,
        smul_comm (Nat.factorial k : ℝ) (2 : ℝ), ← he21_smul, ih.2, he21_smul, smul_smul,
        ← pow_succ', Function.iterate_succ_apply']
  constructor
  · intro hnm; ext μ
    rw [coeff_bihomogPart, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    split_ifs with hμ
    · by_contra hnz
      have := hpDeg_le 0 μ (by rw [sliceAtT_zero]; exact MvPolynomial.mem_support_iff.mpr hnz)
      omega
    · rfl
  · intro hmn; set k := n - m + 1
    have hbih : bihomogPart d m (homogPart D (evalAtZero R)) = bihomogPart d m (evalAtZero R) := by
      ext μ; rw [coeff_bihomogPart, coeff_bihomogPart, coeff_homogPart]
      split_ifs with h1 h2
      · rfl
      · exact absurd (by rw [monDeg6_eq_qDeg6_add_pDeg6, h1.1, h1.2, hdm]) h2
      · rfl
    rw [← hbih, he21_iter]
    split_ifs with hkd
    · ext μ; rw [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, coeff_bihomogPart]
      split_ifs with hμ
      · have hcf := congrArg (fun P : MvPolynomial (Fin 6) ℝ ↦ P.coeff μ) (hslice_top k).2
        simp only [MvPolynomial.coeff_smul, smul_eq_mul, coeff_homogPart] at hcf
        have hslice0 : (sliceAtT k R).coeff μ = 0 := by
          by_contra hnz; have := hpDeg_le k μ (MvPolynomial.mem_support_iff.mpr hnz); omega
        rw [hslice0, ite_self, mul_zero] at hcf
        exact (mul_eq_zero.mp hcf.symm).resolve_left (pow_ne_zero k two_ne_zero)
      · rfl
    · rfl

end Papers.arxiv_1712_02117
