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
public import Papers.arxiv_1712_02117.WeylCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Algebra.MvPolynomial.PDeriv

/-!
# Spatial Jet Calculus and Proposition 1.1 for the (3+1)-D Heat Equation

This module formalizes the spatial jet polynomial ring `JetPoly` (with $U_t$ eliminated via
$U_{t,\alpha} = U_{\alpha + 2e_x} + U_{\alpha + 2e_y} + U_{\alpha + 2e_z}$), the total
derivatives `totalDeriv`, the invariance defect `invarianceDefect` / `IsInvariantJetPoly`,
jet polynomial evaluation `evalJetPoly`, the faithful operator-to-jet map `opToJetChar`, and
the complete equivalence in Proposition 1.1 under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `JetPoly`, `totalDeriv`, `invarianceDefect`, `IsInvariantJetPoly`, `evalJetPoly`: spatial jet
  polynomial ring, total derivatives $D_t, D_x, D_y, D_z$, heat-equation invariance condition,
  and evaluation along smooth functions `(Fin 4 → ℝ) → ℝ`.
- `partialDir_evalJetPoly_of_isHeatSolution`, `evalWeylOp_heatOp_evalJetPoly`: agreement between
  formal total derivatives and actual partial derivatives on `IsHeatSolution` functions.
- `opToJetChar`, `opToJetChar_injective`, `evalJetPoly_opToJetChar`,
  `opToJetChar_commutator_heatOp`: embedding of `spatialOp` into `JetPoly` intertwining the
  heat commutator `[heatOp, R]` with `invarianceDefect`.
- `proposition_1_1_commute_iff_invariant`, `proposition_1_1_preserves_iff_invariant`:
  a spatial operator `R : spatialOp` commutes with `heatOp` (and preserves `IsHeatSolution`)
  if and only if `IsInvariantJetPoly (opToJetChar R)`.

## Source correspondence

- `main.tex`, Section 1 (heat equation, Proposition 1.1) and
  Section 3 (invariance condition): spatial jet space with $U_t$ eliminated and Proposition 1.1.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1712_02117

open scoped ContDiff

/-- Polynomial ring in spacetime coordinates `Fin 4` and spatial jet variables `Fin 3 →₀ ℕ`
(with $U_t$ eliminated via the heat equation). -/
abbrev JetPoly : Type := MvPolynomial (Fin 4 ⊕ (Fin 3 →₀ ℕ)) ℝ

/-- Generator values for `totalDeriv i` on `JetPoly`. -/
noncomputable def totalDerivGen : Fin 4 → (Fin 4 ⊕ (Fin 3 →₀ ℕ)) → JetPoly
  | 0, Sum.inl i => if i = 0 then 1 else 0
  | 0, Sum.inr α =>
      MvPolynomial.X (Sum.inr (α + Finsupp.single 0 2)) +
        MvPolynomial.X (Sum.inr (α + Finsupp.single 1 2)) +
        MvPolynomial.X (Sum.inr (α + Finsupp.single 2 2))
  | ⟨j + 1, hj⟩, Sum.inl i => if i = ⟨j + 1, hj⟩ then 1 else 0
  | ⟨j + 1, hj⟩, Sum.inr α =>
      MvPolynomial.X (Sum.inr (α + Finsupp.single ⟨j, Nat.lt_of_succ_lt_succ hj⟩ 1))

/-- Total derivative derivations $D_t, D_x, D_y, D_z$ on `JetPoly`, eliminating $U_t$ via
$U_{t,\alpha} = U_{\alpha + 2e_x} + U_{\alpha + 2e_y} + U_{\alpha + 2e_z}$. -/
noncomputable def totalDeriv (i : Fin 4) : Derivation ℝ JetPoly JetPoly :=
  MvPolynomial.mkDerivation ℝ (totalDerivGen i)

@[simp, grind =]
theorem totalDeriv_inl (i k : Fin 4) :
    totalDeriv i (MvPolynomial.X (Sum.inl k)) = if k = i then 1 else 0 := by
  fin_cases i <;> simp [totalDeriv, totalDerivGen]

@[simp, grind =]
theorem totalDeriv_zero_inr (α : Fin 3 →₀ ℕ) :
    totalDeriv 0 (MvPolynomial.X (Sum.inr α)) =
      MvPolynomial.X (Sum.inr (α + Finsupp.single 0 2)) +
        MvPolynomial.X (Sum.inr (α + Finsupp.single 1 2)) +
        MvPolynomial.X (Sum.inr (α + Finsupp.single 2 2)) := by
  simp [totalDeriv, totalDerivGen]

@[simp, grind =]
theorem totalDeriv_succ_inr (s : Fin 3) (α : Fin 3 →₀ ℕ) :
    totalDeriv s.succ (MvPolynomial.X (Sum.inr α)) =
      MvPolynomial.X (Sum.inr (α + Finsupp.single s 1)) := by
  fin_cases s <;> simp [totalDeriv, totalDerivGen]

/-- On lifted spacetime polynomials, `totalDeriv i` restricts to formal partial derivative
`MvPolynomial.pderiv i`. -/
theorem totalDeriv_rename_inl (i : Fin 4) (p : MvPolynomial (Fin 4) ℝ) :
    totalDeriv i (MvPolynomial.rename Sum.inl p) =
      MvPolynomial.rename Sum.inl (MvPolynomial.pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul, totalDeriv_inl,
      MvPolynomial.pderiv_X]
    rw [hp]; split_ifs with h <;> simp [h]

/-- The linear/polynomial heat-equation invariance defect
$D_t Q - (D_x^2 Q + D_y^2 Q + D_z^2 Q)$ on `JetPoly`. -/
noncomputable def invarianceDefect (Q : JetPoly) : JetPoly :=
  totalDeriv 0 Q -
    (totalDeriv 1 (totalDeriv 1 Q) + totalDeriv 2 (totalDeriv 2 Q) + totalDeriv 3 (totalDeriv 3 Q))

theorem invarianceDefect_def (Q : JetPoly) :
    invarianceDefect Q =
      totalDeriv 0 Q -
        (totalDeriv 1 (totalDeriv 1 Q) + totalDeriv 2 (totalDeriv 2 Q) +
          totalDeriv 3 (totalDeriv 3 Q)) := by rfl

/-- Additivity of the invariance defect operator `invarianceDefect`. -/
theorem invarianceDefect_add (Q₁ Q₂ : JetPoly) :
    invarianceDefect (Q₁ + Q₂) = invarianceDefect Q₁ + invarianceDefect Q₂ := by
  simp only [invarianceDefect, map_add]; abel

/-- Subtraction compatibility of `invarianceDefect`. -/
theorem invarianceDefect_sub (Q₁ Q₂ : JetPoly) :
    invarianceDefect (Q₁ - Q₂) = invarianceDefect Q₁ - invarianceDefect Q₂ := by
  simp only [invarianceDefect, map_sub]; abel

/-- Scalar homogeneity of `invarianceDefect`. -/
theorem invarianceDefect_smul (r : ℝ) (Q : JetPoly) :
    invarianceDefect (r • Q) = r • invarianceDefect Q := by
  simp only [invarianceDefect, Derivation.map_smul, smul_add, smul_sub]

/-- A jet polynomial `Q : JetPoly` satisfies the invariance condition when
`invarianceDefect Q = 0`. -/
def IsInvariantJetPoly (Q : JetPoly) : Prop := invarianceDefect Q = 0

theorem isInvariantJetPoly_def (Q : JetPoly) :
    IsInvariantJetPoly Q = (invarianceDefect Q = 0) := by rfl

/-- Evaluation of a jet polynomial `Q : JetPoly` along a function `u : (Fin 4 → ℝ) → ℝ`. -/
noncomputable def evalJetPoly (Q : JetPoly) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) : ℝ :=
  MvPolynomial.eval (Sum.elim v fun α ↦ partialIter (embedSpatial α) u v) Q

theorem evalJetPoly_def (Q : JetPoly) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly Q u v =
      MvPolynomial.eval (Sum.elim v fun α ↦ partialIter (embedSpatial α) u v) Q := by rfl

@[simp, grind =]
theorem evalJetPoly_zero (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly 0 u v = 0 := by simp [evalJetPoly]

@[simp, grind =]
theorem evalJetPoly_one (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly 1 u v = 1 := by simp [evalJetPoly]

@[simp, grind =]
theorem evalJetPoly_C (r : ℝ) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly (MvPolynomial.C r) u v = r := by simp [evalJetPoly]

@[simp, grind =]
theorem evalJetPoly_add (Q₁ Q₂ : JetPoly) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly (Q₁ + Q₂) u v = evalJetPoly Q₁ u v + evalJetPoly Q₂ u v := by simp [evalJetPoly]

@[simp, grind =]
theorem evalJetPoly_sub (Q₁ Q₂ : JetPoly) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly (Q₁ - Q₂) u v = evalJetPoly Q₁ u v - evalJetPoly Q₂ u v := by simp [evalJetPoly]

@[simp, grind =]
theorem evalJetPoly_mul (Q₁ Q₂ : JetPoly) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly (Q₁ * Q₂) u v = evalJetPoly Q₁ u v * evalJetPoly Q₂ u v := by simp [evalJetPoly]

@[simp, grind =]
theorem evalJetPoly_smul (r : ℝ) (Q : JetPoly) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly (r • Q) u v = r * evalJetPoly Q u v := by
  simp [evalJetPoly, MvPolynomial.smul_eval]

@[simp, grind =]
theorem evalJetPoly_rename_inl (p : MvPolynomial (Fin 4) ℝ) (u : (Fin 4 → ℝ) → ℝ)
    (v : Fin 4 → ℝ) :
    evalJetPoly (MvPolynomial.rename Sum.inl p) u v = MvPolynomial.eval v p := by
  simp [evalJetPoly, MvPolynomial.eval_rename]

@[simp, grind =]
theorem evalJetPoly_X_inr (α : Fin 3 →₀ ℕ) (u : (Fin 4 → ℝ) → ℝ) (v : Fin 4 → ℝ) :
    evalJetPoly (MvPolynomial.X (Sum.inr α)) u v = partialIter (embedSpatial α) u v := by
  simp [evalJetPoly]

/-- Evaluation of a jet polynomial `Q : JetPoly` along a `C^∞` function `u` is `C^∞`. -/
theorem evalJetPoly_contDiff (Q : JetPoly) {u : (Fin 4 → ℝ) → ℝ} (hu : ContDiff ℝ ∞ u) :
    ContDiff ℝ ∞ (evalJetPoly Q u) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have hfun : evalJetPoly (MvPolynomial.C a) u = fun _ ↦ a := by ext v; simp
    rw [hfun]; exact contDiff_const
  | add Q₁ Q₂ h₁ h₂ =>
    have hfun : evalJetPoly (Q₁ + Q₂) u = evalJetPoly Q₁ u + evalJetPoly Q₂ u := by ext v; simp
    rw [hfun]; exact h₁.add h₂
  | mul_X Q₁ k h₁ =>
    have hfun : evalJetPoly (Q₁ * MvPolynomial.X k) u =
        fun v ↦ evalJetPoly Q₁ u v * evalJetPoly (MvPolynomial.X k) u v := by ext v; simp
    rw [hfun]
    rcases k with i | α
    · refine h₁.mul ?_
      have hX : evalJetPoly (MvPolynomial.X (Sum.inl i)) u = fun v ↦ v i := by
        ext v; simp [evalJetPoly]
      rw [hX]; exact contDiff_apply ℝ (fun _ ↦ ℝ) i
    · refine h₁.mul ?_
      have hX : evalJetPoly (MvPolynomial.X (Sum.inr α)) u = partialIter (embedSpatial α) u := by
        ext v; simp
      rw [hX]; exact contDiff_partialIter (embedSpatial α) hu

/-- On any heat solution `u`, `partialDir i (evalJetPoly Q u) = evalJetPoly (totalDeriv i Q) u`. -/
theorem partialDir_evalJetPoly_of_isHeatSolution {u : (Fin 4 → ℝ) → ℝ} (hu : IsHeatSolution u)
    (i : Fin 4) (Q : JetPoly) :
    partialDir i (evalJetPoly Q u) = evalJetPoly (totalDeriv i Q) u := by
  ext v
  induction Q using MvPolynomial.induction_on with
  | C a =>
    have hfun : evalJetPoly (MvPolynomial.C a) u = fun _ ↦ a := by ext w; simp
    rw [hfun, ← MvPolynomial.algebraMap_eq, Derivation.map_algebraMap, evalJetPoly_zero,
      partialDir_const]
  | add Q₁ Q₂ h₁ h₂ =>
    have hd₁ := (evalJetPoly_contDiff Q₁ hu.1).differentiable (by simp) v
    have hd₂ := (evalJetPoly_contDiff Q₂ hu.1).differentiable (by simp) v
    have hfun : evalJetPoly (Q₁ + Q₂) u = evalJetPoly Q₁ u + evalJetPoly Q₂ u := by ext w; simp
    rw [hfun, partialDir_add hd₁ hd₂ i]
    change partialDir i (evalJetPoly Q₁ u) v + partialDir i (evalJetPoly Q₂ u) v = _
    rw [h₁, h₂, map_add, evalJetPoly_add]
  | mul_X Q₁ k h₁ =>
    have hd₁ := (evalJetPoly_contDiff Q₁ hu.1).differentiable (by simp) v
    have hmul : evalJetPoly (Q₁ * MvPolynomial.X k) u =
        fun w ↦ evalJetPoly Q₁ u w * evalJetPoly (MvPolynomial.X k) u w := by ext w; simp
    have hXk : partialDir i (evalJetPoly (MvPolynomial.X k) u) v =
        evalJetPoly (totalDeriv i (MvPolynomial.X k)) u v := by
      rcases k with m | α
      · have hX : evalJetPoly (MvPolynomial.X (Sum.inl m)) u = fun w ↦ w m := by
          ext w; simp [evalJetPoly]
        rw [hX, totalDeriv_inl]
        have hfd := (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 ↦ ℝ) m v).fderiv
        rw [partialDir_def, hfd, ContinuousLinearMap.proj_apply, Pi.single_apply, eq_comm]
        split_ifs <;> simp
      · have hX : evalJetPoly (MvPolynomial.X (Sum.inr α)) u =
            partialIter (embedSpatial α) u := by ext w; simp
        rw [hX]
        cases i using Fin.cases with
        | zero =>
          rw [totalDeriv_zero_inr, partialDir_partialIter hu.1 0, add_comm]
          have h0 : partialDir 0 u =
              partialDir 1 (partialDir 1 u) + partialDir 2 (partialDir 2 u) +
                partialDir 3 (partialDir 3 u) := by
            ext w; exact ((isHeatSolution_iff u).mp hu).2 w
          have h0_eq : partialIter (Finsupp.single 0 1 + embedSpatial α) u =
              partialIter (embedSpatial α) (partialDir 0 u) := by
            rw [add_comm, partialIter_add hu.1, partialIter_single, Function.iterate_one]
          rw [h0_eq, h0]
          have h11 : ContDiff ℝ ∞ (partialDir 1 (partialDir 1 u)) :=
            contDiff_partialDir 1 (contDiff_partialDir 1 hu.1)
          have h22 : ContDiff ℝ ∞ (partialDir 2 (partialDir 2 u)) :=
            contDiff_partialDir 2 (contDiff_partialDir 2 hu.1)
          have h33 : ContDiff ℝ ∞ (partialDir 3 (partialDir 3 u)) :=
            contDiff_partialDir 3 (contDiff_partialDir 3 hu.1)
          have h12 : ContDiff ℝ ∞
              (partialDir 1 (partialDir 1 u) + partialDir 2 (partialDir 2 u)) :=
            h11.add h22
          rw [partialIter_add_right h12 h33, partialIter_add_right h11 h22]
          have hterm (s : Fin 3) :
              partialIter (embedSpatial α) (partialDir s.succ (partialDir s.succ u)) =
                partialIter (embedSpatial (α + Finsupp.single s 2)) u := by
            have h2 : partialDir s.succ (partialDir s.succ u) = (partialDir s.succ)^[2] u := rfl
            rw [h2, ← partialIter_single s.succ 2, ← partialIter_add hu.1, embedSpatial_add,
              embedSpatial_single]
          simp only [evalJetPoly_add, evalJetPoly_X_inr, Pi.add_apply]
          rw [show (1 : Fin 4) = Fin.succ 0 from rfl,
            show (2 : Fin 4) = Fin.succ 1 from rfl,
            show (3 : Fin 4) = Fin.succ 2 from rfl, hterm 0, hterm 1, hterm 2]
        | succ s =>
          rw [totalDeriv_succ_inr, partialDir_partialIter hu.1, evalJetPoly_X_inr,
            embedSpatial_add, embedSpatial_single]
    have hd₂ := (evalJetPoly_contDiff (MvPolynomial.X k) hu.1).differentiable (by simp) v
    rw [hmul, partialDir_mul hd₁ hd₂ i, h₁, hXk, Derivation.leibniz, evalJetPoly_add]
    have hsmul1 : evalJetPoly (Q₁ • totalDeriv i (MvPolynomial.X k)) u v =
        evalJetPoly Q₁ u v * evalJetPoly (totalDeriv i (MvPolynomial.X k)) u v := by
      simp [smul_eq_mul]
    have hsmul2 : evalJetPoly ((MvPolynomial.X k : JetPoly) • totalDeriv i Q₁) u v =
        evalJetPoly (MvPolynomial.X k) u v * evalJetPoly (totalDeriv i Q₁) u v := by
      simp [smul_eq_mul]
    rw [hsmul1, hsmul2]; ring

/-- On any heat solution `u`, `evalWeylOp heatOp (evalJetPoly Q u)` equals
`evalJetPoly (invarianceDefect Q) u`. -/
theorem evalWeylOp_heatOp_evalJetPoly {u : (Fin 4 → ℝ) → ℝ} (hu : IsHeatSolution u)
    (Q : JetPoly) :
    evalWeylOp heatOp (evalJetPoly Q u) = evalJetPoly (invarianceDefect Q) u := by
  have hQ := evalJetPoly_contDiff Q hu.1
  rw [heatOp_def, evalWeylOp_sub_left, evalWeylOp_dOp, evalWeylOp_add_left, evalWeylOp_add_left]
  simp only [sq, evalWeylOp_mul _ _ hQ, evalWeylOp_dOp]
  simp only [partialDir_evalJetPoly_of_isHeatSolution hu]
  ext v; simp [invarianceDefect]

/-- Auxiliary `ℝ`-linear map turning a PBW symbol into a jet characteristic in `JetPoly`. -/
noncomputable def symbolToJet :
    MvPolynomial (Fin 4) (MvPolynomial (Fin 4) ℝ) →ₗ[ℝ] JetPoly :=
  (Finsupp.lsum ℝ fun α : Fin 4 →₀ ℕ ↦
    (LinearMap.mulRight ℝ (MvPolynomial.X (Sum.inr (restrictSpatial α)) : JetPoly)).comp
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] JetPoly).toLinearMap).comp
    (AddMonoidAlgebra.coeffLinearEquiv ℝ).toLinearMap

@[simp]
theorem symbolToJet_monomial (α : Fin 4 →₀ ℕ) (p : MvPolynomial (Fin 4) ℝ) :
    symbolToJet (MvPolynomial.monomial α p) =
      MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr (restrictSpatial α)) := by
  rw [symbolToJet, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  change (Finsupp.lsum ℝ fun β : Fin 4 →₀ ℕ ↦
    (LinearMap.mulRight ℝ (MvPolynomial.X (Sum.inr (restrictSpatial β)) : JetPoly)).comp
      (MvPolynomial.rename Sum.inl : MvPolynomial (Fin 4) ℝ →ₐ[ℝ] JetPoly).toLinearMap)
    (Finsupp.single α p) = _
  rw [Finsupp.lsum_single, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulRight_apply]

/-- Linear map sending a spatial differential operator `R : spatialOp` to its jet characteristic
`R[U] : JetPoly`. -/
noncomputable def opToJetChar : spatialOp →ₗ[ℝ] JetPoly :=
  symbolToJet.comp (weylSymbolLinearEquiv.toLinearMap.comp spatialToWeyl.toLinearMap)

theorem opToJetChar_def (R : spatialOp) :
    opToJetChar R = symbolToJet (weylSymbol (spatialToWeyl R)) := by rfl

/-- Expansion of `opToJetChar R` as a sum over the PBW support of `weylSymbol (spatialToWeyl R)`. -/
theorem opToJetChar_eq_sum (R : spatialOp) :
    opToJetChar R =
      ∑ α ∈ (weylSymbol (spatialToWeyl R)).support,
        MvPolynomial.rename Sum.inl ((weylSymbol (spatialToWeyl R)).coeff α) *
          MvPolynomial.X (Sum.inr (restrictSpatial α)) := by
  rw [opToJetChar_def]
  conv_lhs => rw [← (weylSymbol (spatialToWeyl R)).support_sum_monomial_coeff, map_sum]
  simp_rw [symbolToJet_monomial]

/-- Image of a normal-form spatial monomial `mulLeftOp p * dMonomialOp (embedSpatial β)`
under `opToJetChar`. -/
theorem opToJetChar_mulLeft_dMonomial (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) :
    opToJetChar ⟨(mulLeftOp p * dMonomialOp (embedSpatial β) : WeylOp).1,
        spatialOp.mul_mem (mulLeftOp_mem_spatialOp p) (dMonomialOp_embedSpatial_mem_spatialOp β)⟩ =
      MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr β) := by
  have hW : spatialToWeyl ⟨(mulLeftOp p * dMonomialOp (embedSpatial β) : WeylOp).1,
        spatialOp.mul_mem (mulLeftOp_mem_spatialOp p)
          (dMonomialOp_embedSpatial_mem_spatialOp β)⟩ =
      mulLeftOp p * dMonomialOp (embedSpatial β) := by exact Subtype.ext rfl
  rw [opToJetChar_def, hW, weylSymbol_mulLeftOp_mul_dMonomialOp, symbolToJet_monomial,
    restrictSpatial_embedSpatial]

/-- `opToJetChar` is injective on `spatialOp`. -/
theorem opToJetChar_injective : Function.Injective opToJetChar := by
  rw [injective_iff_map_eq_zero]
  intro R hR
  have h0 := (mem_spatialOp_iff (spatialToWeyl R)).mp R.2
  have hc0 : weylSymbol (spatialToWeyl R) = 0 := by
    ext α γ
    by_cases hα0 : α 0 = 0
    · let β := restrictSpatial α
      let μ : (Fin 4 ⊕ (Fin 3 →₀ ℕ)) →₀ ℕ :=
        Finsupp.mapDomain Sum.inl γ + Finsupp.single (Sum.inr β) 1
      have hcoeff := congrArg (fun Q : JetPoly ↦ Q.coeff μ) hR
      rw [opToJetChar_eq_sum, MvPolynomial.coeff_sum, AddMonoidAlgebra.coeff_zero] at hcoeff
      have hterm :
          (∑ α' ∈ (weylSymbol (spatialToWeyl R)).support,
            (MvPolynomial.rename Sum.inl ((weylSymbol (spatialToWeyl R)).coeff α') *
              MvPolynomial.X (Sum.inr (restrictSpatial α'))).coeff μ) =
            ((weylSymbol (spatialToWeyl R)).coeff α).coeff γ := by
        rw [Finset.sum_eq_single α]
        · have hle : Finsupp.single (Sum.inr β) 1 ≤ μ :=
            fun x ↦ Nat.le_add_left _ _
          rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial', mul_one,
            ite_eq_left_iff.mpr fun h ↦ absurd hle h,
            add_tsub_cancel_right, MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
        · intro α' hα' hne
          rw [MvPolynomial.X, MvPolynomial.coeff_mul_monomial', mul_one]
          by_cases hle : Finsupp.single (Sum.inr (restrictSpatial α')) 1 ≤ μ
          · exfalso
            have hle_apply := hle (Sum.inr (restrictSpatial α'))
            have hzero : (Finsupp.mapDomain Sum.inl γ) (Sum.inr (restrictSpatial α')) = 0 := by
              rw [Finsupp.mapDomain_of_notMem_range]
              rintro ⟨i, hi⟩; exact Sum.inl_ne_inr hi
            have hinr : restrictSpatial α' = β := by
              by_contra hne_b
              have hne_s : (Sum.inr (restrictSpatial α') : Fin 4 ⊕ (Fin 3 →₀ ℕ)) ≠ Sum.inr β :=
                fun h ↦ hne_b (Sum.inr.inj h)
              simp only [μ, Finsupp.add_apply, Finsupp.single_eq_same, hzero, zero_add,
                Finsupp.single_eq_of_ne hne_s] at hle_apply
              omega
            apply hne
            rw [← embedSpatial_restrictSpatial_of_zero (h0 α' hα'),
              ← embedSpatial_restrictSpatial_of_zero hα0, hinr]
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hle]
        · intro hnotin
          rw [MvPolynomial.notMem_support_iff.mp hnotin, map_zero, zero_mul,
            AddMonoidAlgebra.coeff_zero]; simp
      rw [hterm] at hcoeff
      simpa using hcoeff
    · have hnotin : α ∉ (weylSymbol (spatialToWeyl R)).support := fun hmem ↦ hα0 (h0 α hmem)
      rw [MvPolynomial.notMem_support_iff.mp hnotin]
      simp
  exact spatialToWeyl_injective (weylSymbol_injective (by simpa using hc0))

/-- Evaluating `opToJetChar R` on any function `u` agrees with `evalWeylOp (spatialToWeyl R) u`. -/
theorem evalJetPoly_opToJetChar (R : spatialOp) (u : (Fin 4 → ℝ) → ℝ) :
    evalJetPoly (opToJetChar R) u = evalWeylOp (spatialToWeyl R) u := by
  ext v
  have h0 := (mem_spatialOp_iff (spatialToWeyl R)).mp R.2
  rw [opToJetChar_eq_sum, evalWeylOp_def]
  simp only [evalJetPoly]
  rw [MvPolynomial.eval_sum]
  refine Finset.sum_congr rfl fun α hα ↦ ?_
  rw [MvPolynomial.eval_mul]
  change evalJetPoly (MvPolynomial.rename Sum.inl ((weylSymbol (spatialToWeyl R)).coeff α)) u v *
      evalJetPoly (MvPolynomial.X (Sum.inr (restrictSpatial α))) u v = _
  rw [evalJetPoly_rename_inl, evalJetPoly_X_inr, embedSpatial_restrictSpatial_of_zero (h0 α hα)]

/-- Exact correspondence between the Weyl commutator `[heatOp, R]` and `invarianceDefect` on
`opToJetChar R`. -/
theorem opToJetChar_commutator_heatOp (R : spatialOp) :
    opToJetChar (heatCommutator R) = invarianceDefect (opToJetChar R) := by
  let bOp (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) : spatialOp :=
    ⟨(mulLeftOp p * dMonomialOp (embedSpatial β) : WeylOp).1,
      spatialOp.mul_mem (mulLeftOp_mem_spatialOp p) (dMonomialOp_embedSpatial_mem_spatialOp β)⟩
  have hbW (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) :
      spatialToWeyl (bOp p β) = mulLeftOp p * dMonomialOp (embedSpatial β) := by
    exact Subtype.ext rfl
  have hR : R = ∑ α ∈ (weylSymbol (spatialToWeyl R)).support,
      bOp ((weylSymbol (spatialToWeyl R)).coeff α) (restrictSpatial α) := by
    apply spatialToWeyl_injective
    conv_lhs => rw [spatialOp_eq_sum R]
    conv_rhs => rw [spatialToWeyl_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    rw [hbW]
  have hbasis (p : MvPolynomial (Fin 4) ℝ) (β : Fin 3 →₀ ℕ) :
      opToJetChar (heatCommutator (bOp p β)) = invarianceDefect (opToJetChar (bOp p β)) := by
    have hcommD : heatOp * dMonomialOp (embedSpatial β) =
        dMonomialOp (embedSpatial β) * heatOp := by
      rw [heatOp_def]; simp only [sub_mul, mul_sub, add_mul, mul_add]
      rw [commute_dOp_dMonomialOp 0,
        (Commute.pow_left (commute_dOp_dMonomialOp 1 (embedSpatial β)) 2).eq,
        (Commute.pow_left (commute_dOp_dMonomialOp 2 (embedSpatial β)) 2).eq,
        (Commute.pow_left (commute_dOp_dMonomialOp 3 (embedSpatial β)) 2).eq]
    have hcommB : heatOp * spatialToWeyl (bOp p β) - spatialToWeyl (bOp p β) * heatOp =
        (heatOp * mulLeftOp p - mulLeftOp p * heatOp) * dMonomialOp (embedSpatial β) := by
      rw [hbW, mul_assoc (mulLeftOp p), ← hcommD]; noncomm_ring
    have hm1 (r : Fin 3) : mulLeftOp (MvPolynomial.pderiv r.succ p) * dOp r.succ *
        dMonomialOp (embedSpatial β) =
        spatialToWeyl (bOp (MvPolynomial.pderiv r.succ p) (β + Finsupp.single r 1)) := by
      rw [hbW, mul_assoc, dOp_mul_dMonomialOp, embedSpatial_add, embedSpatial_single]
    have hmulsq (r : Fin 3) :
        (mulLeftOp (MvPolynomial.pderiv r.succ (MvPolynomial.pderiv r.succ p)) +
          2 • (mulLeftOp (MvPolynomial.pderiv r.succ p) * dOp r.succ)) *
          dMonomialOp (embedSpatial β) =
        spatialToWeyl (bOp (MvPolynomial.pderiv r.succ (MvPolynomial.pderiv r.succ p)) β) +
          2 • spatialToWeyl (bOp (MvPolynomial.pderiv r.succ p) (β + Finsupp.single r 1)) := by
      rw [add_mul, smul_mul_assoc, hm1 r]; simp_rw [hbW]
    have hsub : heatCommutator (bOp p β) =
        bOp (MvPolynomial.pderiv 0 p) β -
          ((bOp (MvPolynomial.pderiv 1 (MvPolynomial.pderiv 1 p)) β +
              2 • bOp (MvPolynomial.pderiv 1 p) (β + Finsupp.single 0 1)) +
            (bOp (MvPolynomial.pderiv 2 (MvPolynomial.pderiv 2 p)) β +
              2 • bOp (MvPolynomial.pderiv 2 p) (β + Finsupp.single 1 1)) +
            (bOp (MvPolynomial.pderiv 3 (MvPolynomial.pderiv 3 p)) β +
              2 • bOp (MvPolynomial.pderiv 3 p) (β + Finsupp.single 2 1))) := by
      apply spatialToWeyl_injective
      rw [spatialToWeyl_heatCommutator, spatialToWeyl_sub, spatialToWeyl_add, spatialToWeyl_add,
        spatialToWeyl_add, spatialToWeyl_add, spatialToWeyl_add,
        spatialToWeyl_nsmul, spatialToWeyl_nsmul, spatialToWeyl_nsmul,
        hcommB, heatOp_def]
      have hhex : (dOp 0 - (dOp 1 ^ 2 + dOp 2 ^ 2 + dOp 3 ^ 2)) * mulLeftOp p -
          mulLeftOp p * (dOp 0 - (dOp 1 ^ 2 + dOp 2 ^ 2 + dOp 3 ^ 2)) =
          (dOp 0 * mulLeftOp p - mulLeftOp p * dOp 0) -
            ((dOp 1 ^ 2 * mulLeftOp p - mulLeftOp p * dOp 1 ^ 2) +
              (dOp 2 ^ 2 * mulLeftOp p - mulLeftOp p * dOp 2 ^ 2) +
              (dOp 3 ^ 2 * mulLeftOp p - mulLeftOp p * dOp 3 ^ 2)) := by noncomm_ring
      rw [hhex, dOp_mul_mulLeftOp_sub, dOp_sq_mul_mulLeftOp_sub 1, dOp_sq_mul_mulLeftOp_sub 2,
        dOp_sq_mul_mulLeftOp_sub 3, sub_mul, add_mul, add_mul]
      rw [show (1 : Fin 4) = Fin.succ 0 from rfl, show (2 : Fin 4) = Fin.succ 1 from rfl,
        show (3 : Fin 4) = Fin.succ 2 from rfl, hmulsq 0, hmulsq 1, hmulsq 2]
      simp_rw [hbW]
    rw [hsub, map_sub, map_add, map_add, map_add, map_add, map_add, map_nsmul, map_nsmul,
      map_nsmul]
    simp only [bOp, opToJetChar_mulLeft_dMonomial]
    have hd_succ (s : Fin 3) :
        totalDeriv s.succ (totalDeriv s.succ
            (MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr β))) =
          MvPolynomial.rename Sum.inl (MvPolynomial.pderiv s.succ (MvPolynomial.pderiv s.succ p)) *
              MvPolynomial.X (Sum.inr β) +
            2 • (MvPolynomial.rename Sum.inl (MvPolynomial.pderiv s.succ p) *
              MvPolynomial.X (Sum.inr (β + Finsupp.single s 1))) +
            MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr (β + Finsupp.single s 2)) := by
      simp only [Derivation.leibniz, totalDeriv_rename_inl, totalDeriv_succ_inr, map_add,
        smul_eq_mul, two_nsmul]
      have h11 : Finsupp.single s 1 + Finsupp.single s 1 = Finsupp.single s 2 := by
        rw [← Finsupp.single_add]
      rw [add_assoc β (Finsupp.single s 1) (Finsupp.single s 1), h11]; ring
    have hd_zero :
        totalDeriv 0 (MvPolynomial.rename Sum.inl p * MvPolynomial.X (Sum.inr β)) =
          MvPolynomial.rename Sum.inl (MvPolynomial.pderiv 0 p) * MvPolynomial.X (Sum.inr β) +
            MvPolynomial.rename Sum.inl p *
              (MvPolynomial.X (Sum.inr (β + Finsupp.single 0 2)) +
                MvPolynomial.X (Sum.inr (β + Finsupp.single 1 2)) +
                MvPolynomial.X (Sum.inr (β + Finsupp.single 2 2))) := by
      simp only [Derivation.leibniz, totalDeriv_rename_inl, totalDeriv_zero_inr, smul_eq_mul]; ring
    have hd1 := hd_succ 0
    have hd2 := hd_succ 1
    have hd3 := hd_succ 2
    rw [invarianceDefect_def, show (1 : Fin 4) = Fin.succ 0 from rfl,
      show (2 : Fin 4) = Fin.succ 1 from rfl, show (3 : Fin 4) = Fin.succ 2 from rfl,
      hd_zero, hd1, hd2, hd3]; ring
  conv_lhs => rw [hR, heatCommutator_sum, map_sum]
  conv_rhs => rw [hR, map_sum]
  have hinv_sum (s : Finset (Fin 4 →₀ ℕ)) (f : (Fin 4 →₀ ℕ) → JetPoly) :
      invarianceDefect (∑ α ∈ s, f α) = ∑ α ∈ s, invarianceDefect (f α) := by
    classical
    induction s using Finset.induction with
    | empty => simp [invarianceDefect]
    | insert a s ha ih => simp [Finset.sum_insert ha, invarianceDefect_add, ih]
  rw [hinv_sum]
  exact Finset.sum_congr rfl fun α _ ↦ hbasis _ _

/-- A spatial differential operator `R : spatialOp` commutes with `heatOp` if and only if its jet
characteristic `opToJetChar R` satisfies `IsInvariantJetPoly` (`(3+1)`-D heat-equation
specialization of Proposition 1.1, `main.tex:164-165`). -/
theorem proposition_1_1_commute_iff_invariant (R : spatialOp) :
    heatOp * spatialToWeyl R = spatialToWeyl R * heatOp ↔ IsInvariantJetPoly (opToJetChar R) := by
  rw [← sub_eq_zero, isInvariantJetPoly_def, ← spatialToWeyl_heatCommutator,
    ← opToJetChar_commutator_heatOp]
  constructor
  · intro h
    have h0 : heatCommutator R = 0 := spatialToWeyl_injective (h.trans spatialToWeyl_zero.symm)
    rw [h0]; exact LinearMap.map_zero opToJetChar
  · intro h
    have h0 := opToJetChar_injective (h.trans (LinearMap.map_zero opToJetChar).symm)
    rw [h0, spatialToWeyl_zero]

/-- A spatial differential operator `R : spatialOp` preserves `IsHeatSolution` if and only if its
jet characteristic `opToJetChar R` satisfies `IsInvariantJetPoly` (`(3+1)`-D heat-equation
specialization of Proposition 1.1, `main.tex:164-165`). -/
theorem proposition_1_1_preserves_iff_invariant (R : spatialOp) :
    (∀ u, IsHeatSolution u → IsHeatSolution (evalWeylOp (spatialToWeyl R) u)) ↔
      IsInvariantJetPoly (opToJetChar R) :=
  (proposition_1_1_preserves_iff_commute R).trans (proposition_1_1_commute_iff_invariant R)

end Papers.arxiv_1712_02117
