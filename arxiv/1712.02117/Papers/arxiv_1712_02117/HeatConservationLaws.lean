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

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Papers.arxiv_1712_02117.ConservationLawsFoundations
public import Papers.arxiv_1712_02117.RecursionOperators

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Basis of Conservation Laws and Generalized Symmetry Hierarchy Fluxes

Formalizes Section 4 ("Basis for conservation law", lines 1817–1862) of Bashingwa–Kara
(`arXiv:1712.02117v1`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
the formal charge-density obstruction `conservedChargeDensity` descending to `conservedChargeQuotLM`
on `JetFlux ⧸ trivialJetFluxSubmodule`; explicit point-symmetry association formulas
`ptGenAssocFlux`, exact stabilizer characterizations (`ptSubalgebra7` in `ptSubalgebra10`,
`ptMassStabilizer8` in `ptLieAlgebra`), and non-triviality of all 6 non-associated basis generators;
and the infinite generalized-symmetry hierarchy `symmConservedFlux (recOp 0 ^ m)` together with the
`U_{xx} ∂_U` example `uxxConservedFlux`.

## Main declarations

* `conservedChargeDensity`, `trivialJetFluxSubmodule`, `conservedChargeQuotLM`,
  `conservedChargeDensity_eq_zero_of_isTrivialJetFlux`, `not_isTrivialJetFlux_heatMassFlux`.
* `ptGenAssocFlux`, `assocAction_ptGen_heatMassFlux`, `isAssociatedOp_of_mem_ptSubalgebra7`,
  `complSub7Idx`, `not_isTrivialJetFlux_transformFlux_ptGen_compl`, `isAssociatedOp_ptGen_iff`,
  `isAssociatedModTrivial_ptGen_iff`, `isAssociatedModTrivial_mem_ptSubalgebra10_iff`,
  `ptMassStabilizer8`, `isAssociatedModTrivial_mem_ptLieAlgebra_iff`,
  `linearIndependent_ptGeneratedFlux_mod_trivial`.
* `spatialJetToFull`, `evolSymmetryLB`, `symmConservedFlux`, `isHeatConservedVec_symmConservedFlux`,
  `uxxConservedFlux`, `isHeatConservedVec_uxxConservedFlux`,
  `linearIndependent_symmConservedFlux_recOp_zero_pow_mod_trivial`.

## Source correspondence

* `main.tex`, Section 4 (conserved vector `(-u, u_x, u_y, u_z)`,
  lines 1817–1859).

## Formalization notes

* Line 1830 writes `X_5 = -x ∂_z + z ∂_y`; `ptGen 4` uses `-x ∂_z + z ∂_x`.
* Line 1848 states via Theorem 1.1 that none of `{X_1, X_2, X_3, X_{10}, X_{12}, X_{13}}`
  generates a non-trivial conserved vector from `(-u, u_x, u_y, u_z)`;
  `not_isTrivialJetFlux_transformFlux_ptGen_compl` shows each produces a non-trivial conserved
  vector, with five (`ptGeneratedFlux`) linearly independent modulo trivial fluxes.
-/

public section

namespace Papers.arxiv_1712_02117

noncomputable section

private theorem fullLiftBase_eq (p : MvPolynomial (Fin 4) ℝ) :
    fullLiftBase p = MvPolynomial.rename FullJetVar.base p := rfl
private theorem fullJetU0_eq : fullJetU0 = MvPolynomial.X (FullJetVar.uDeriv 0) := rfl
private theorem fullJetU1_eq (i : Fin 4) :
    fullJetU1 i = MvPolynomial.X (FullJetVar.uDeriv (Pi.single i 1)) := rfl
private theorem fullJetU2_eq (i₁ i₂ : Fin 4) :
    fullJetU2 i₁ i₂ = MvPolynomial.X (FullJetVar.uDeriv (Pi.single i₁ 1 + Pi.single i₂ 1)) := rfl
private theorem heatJetPoly_eq :
    heatJetPoly = fullJetU1 0 - (fullJetU2 1 1 + fullJetU2 2 2 + fullJetU2 3 3) := rfl
private theorem heatMassFlux_eq :
    heatMassFlux = ![-fullJetU0, fullJetU1 1, fullJetU1 2, fullJetU1 3] := rfl
private theorem heatMassFlux_zero : heatMassFlux 0 = -fullJetU0 := rfl
private theorem heatMassFlux_succ (s : Fin 3) : heatMassFlux s.succ = fullJetU1 s.succ := by
  fin_cases s <;> rfl
private theorem totalDiv_eq (T : JetFlux) : totalDiv T = ∑ i : Fin 4, fullTotalDeriv i (T i) := rfl
private theorem fullTotalIter_eq (α : Fin 4 → ℕ) (P : MvPolynomial FullJetVar ℝ) :
    fullTotalIter α P = (fullTotalDeriv 0)^[α 0] ((fullTotalDeriv 1)^[α 1]
      ((fullTotalDeriv 2)^[α 2] ((fullTotalDeriv 3)^[α 3] P))) := rfl
private theorem transformFlux_eq_neg_assocAction (X : LieBacklundOp) (T : JetFlux) :
    transformFlux X T = -assocAction X T := funext fun _ ↦ (neg_neg _).symm
private theorem prolongCoeffLB_eq (X : LieBacklundOp) (α : Fin 4 → ℕ) :
    prolongCoeffLB X α = fullTotalIter α (X.η - ∑ j : Fin 4, X.ξ j * fullJetU1 j) +
      ∑ j : Fin 4, X.ξ j * MvPolynomial.X (FullJetVar.uDeriv (α + Pi.single j 1)) := rfl
private theorem sub7Idx_eq (k : Fin 7) :
    sub7Idx k = match k with | 0 => 3 | 1 => 4 | 2 => 5 | 3 => 6 | 4 => 7 | 5 => 8 | 6 => 10 := rfl

private theorem fullTotalIter_uDeriv_eq (α β : Fin 4 → ℕ) :
    fullTotalIter α (MvPolynomial.X (FullJetVar.uDeriv β)) =
      MvPolynomial.X (FullJetVar.uDeriv (β + α)) := by
  have hit (i : Fin 4) (d : ℕ) (δ : Fin 4 → ℕ) :
      (fullTotalDeriv i)^[d] (MvPolynomial.X (FullJetVar.uDeriv δ)) =
        MvPolynomial.X (FullJetVar.uDeriv (δ + Pi.single i d)) := by
    induction d generalizing δ with
    | zero => simp
    | succ d ih =>
      rw [Function.iterate_succ_apply, fullTotalDeriv_uDeriv, ih]
      exact congrArg (MvPolynomial.X ∘ FullJetVar.uDeriv)
        (funext fun j ↦ by by_cases hj : j = i <;> simp [hj]; omega)
  rw [fullTotalIter_eq, hit, hit, hit, hit]
  exact congrArg (MvPolynomial.X ∘ FullJetVar.uDeriv) (funext fun j ↦ by fin_cases j <;> simp)

private theorem fullTotalIter_single (i : Fin 4) (P : MvPolynomial FullJetVar ℝ) :
    fullTotalIter (Pi.single i 1) P = fullTotalDeriv i P := by
  rw [show Pi.single i 1 = (0 : Fin 4 → ℕ) + Pi.single i 1 by simp,
    ← fullTotalDeriv_fullTotalIter, fullTotalIter_zero]

private theorem sum_fin13 {M : Type*} [AddCommMonoid M] (g : Fin 13 → M) :
    ∑ k : Fin 13, g k = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + (g 5 + (g 6 +
      (g 7 + (g 8 + (g 9 + (g 10 + (g 11 + (g 12 + 0)))))))))))) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]; rfl

private theorem exists_sum_of_mem_span {ι : Type*} [Fintype ι] {M : Type*} [AddCommGroup M]
    [Module ℝ M] {b : ι → M} {x : M} (hx : x ∈ Submodule.span ℝ (Set.range b)) :
    ∃ c : ι → ℝ, x = ∑ i, c i • b i := by
  classical
  refine Submodule.span_induction (fun _ ⟨i, h⟩ ↦ ⟨Pi.single i 1, ?_⟩) ⟨0, by simp⟩
    (fun _ _ _ _ ⟨c₁, h₁⟩ ⟨c₂, h₂⟩ ↦ ⟨c₁ + c₂, by
      simp [h₁, h₂, Pi.add_apply, add_smul, Finset.sum_add_distrib]⟩)
    (fun r _ _ ⟨c, hc⟩ ↦ ⟨r • c, by simp [hc, Pi.smul_apply, mul_smul, Finset.smul_sum]⟩) hx
  rw [← h, Finset.sum_eq_single i (fun _ _ hj ↦ by simp [hj])
    (fun hm ↦ absurd (Finset.mem_univ i) hm)]; simp

/-! ### 1. Charge-Density Functional and Triviality Obstruction -/

private def evalUZero : MvPolynomial FullJetVar ℝ →ₐ[ℝ] MvPolynomial (Fin 4) ℝ :=
  MvPolynomial.aeval fun v ↦
    match v with | FullJetVar.base i => MvPolynomial.X i | FullJetVar.uDeriv _ => 0

private theorem evalUZero_base (i : Fin 4) :
    evalUZero (MvPolynomial.X (FullJetVar.base i)) = MvPolynomial.X i := by simp [evalUZero]
private theorem evalUZero_uDeriv (α : Fin 4 → ℕ) :
    evalUZero (MvPolynomial.X (FullJetVar.uDeriv α)) = 0 := by simp [evalUZero]
private theorem evalUZero_liftBase (p : MvPolynomial (Fin 4) ℝ) :
    evalUZero (fullLiftBase p) = p := by
  rw [fullLiftBase_eq, evalUZero, MvPolynomial.aeval_rename]
  exact MvPolynomial.aeval_X_left_apply p

private theorem evalUZero_fullTotalDeriv (i : Fin 4) (P : MvPolynomial FullJetVar ℝ) :
    evalUZero (fullTotalDeriv i P) = MvPolynomial.pderiv i (evalUZero P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [evalUZero, ← MvPolynomial.algebraMap_eq]
  | add P Q hP hQ => simp [map_add, hP, hQ]
  | mul_X P v hP =>
    cases v with
    | base j =>
      simp only [Derivation.leibniz, fullTotalDeriv_base, smul_eq_mul, map_add, map_mul,
        evalUZero_base, hP, MvPolynomial.pderiv_X, Pi.single_apply, eq_comm]
      split_ifs <;> simp [mul_comm]
    | uDeriv α => simp [Derivation.leibniz, evalUZero_uDeriv]

private theorem evalUZero_eq_zero_of_mem_heatDiffIdeal {P : MvPolynomial FullJetVar ℝ}
    (hP : P ∈ heatDiffIdeal) : evalUZero P = 0 := by
  refine Submodule.span_induction (fun _ h ↦ ?_) (map_zero evalUZero)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun r a _ ha ↦ by change evalUZero (r * a) = 0; rw [map_mul, ha, mul_zero]) hP
  rcases h with ⟨α, rfl⟩; dsimp only
  rw [heatJetPoly_eq, fullTotalIter_sub, fullTotalIter_add, fullTotalIter_add]
  simp [fullJetU1_eq, fullJetU2_eq, fullTotalIter_uDeriv_eq, evalUZero_uDeriv]

private def linCoeff (β : Fin 4 → ℕ) : MvPolynomial FullJetVar ℝ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  evalUZero.toLinearMap.comp (MvPolynomial.pderiv (FullJetVar.uDeriv β)).toLinearMap

private theorem linCoeff_apply (β : Fin 4 → ℕ) (P : MvPolynomial FullJetVar ℝ) :
    linCoeff β P = evalUZero (MvPolynomial.pderiv (FullJetVar.uDeriv β) P) := rfl
private theorem linCoeff_eq_zero_of_notMem_vars {β : Fin 4 → ℕ} {P : MvPolynomial FullJetVar ℝ}
    (h : FullJetVar.uDeriv β ∉ P.vars) : linCoeff β P = 0 := by
  rw [linCoeff_apply, MvPolynomial.pderiv_eq_zero_of_notMem_vars h, map_zero]
private theorem linCoeff_mul (β : Fin 4 → ℕ) (P Q : MvPolynomial FullJetVar ℝ) :
    linCoeff β (P * Q) = evalUZero P * linCoeff β Q + linCoeff β P * evalUZero Q := by
  simp only [linCoeff_apply, MvPolynomial.pderiv_mul, map_add, map_mul]; ring

private theorem linCoeff_mul_uDeriv (β γ : Fin 4 → ℕ) (p : MvPolynomial (Fin 4) ℝ) :
    linCoeff β (fullLiftBase p * MvPolynomial.X (FullJetVar.uDeriv γ)) =
      if γ = β then p else 0 := by
  rcases eq_or_ne γ β with rfl | h
  · simp [linCoeff_apply, evalUZero_liftBase, evalUZero_uDeriv]
  · simp [linCoeff_apply, evalUZero_uDeriv, h]

private theorem linCoeff_fullTotalDeriv (β : Fin 4 → ℕ) (i : Fin 4)
    (P : MvPolynomial FullJetVar ℝ) :
    linCoeff β (fullTotalDeriv i P) = MvPolynomial.pderiv i (linCoeff β P) +
      if 0 < β i then linCoeff (Function.update β i (β i - 1)) P else 0 := by
  let Dβ : Derivation ℝ (MvPolynomial FullJetVar ℝ) (MvPolynomial FullJetVar ℝ) :=
    MvPolynomial.pderiv (FullJetVar.uDeriv β)
  have hcomm : ⁅Dβ, fullTotalDeriv i⁆ =
      if 0 < β i then MvPolynomial.pderiv (FullJetVar.uDeriv (Function.update β i (β i - 1)))
      else 0 := by
    refine MvPolynomial.derivation_ext fun v ↦ ?_; cases v with
    | base j =>
      simp only [Dβ, Derivation.commutator_apply, fullTotalDeriv_base, MvPolynomial.pderiv_X,
        Pi.single_apply, reduceCtorEq, ↓reduceIte, map_zero, sub_zero]; split_ifs <;> simp
    | uDeriv γ =>
      simp only [Dβ, Derivation.commutator_apply, fullTotalDeriv_uDeriv, MvPolynomial.pderiv_X,
        Pi.single_apply, FullJetVar.uDeriv.injEq]
      rw [show fullTotalDeriv i (if γ = β then (1 : MvPolynomial FullJetVar ℝ) else 0) = 0 by
        split_ifs <;> simp, sub_zero]
      by_cases hpos : 0 < β i
      · have heq : (γ + Pi.single i 1 = β) ↔ γ = Function.update β i (β i - 1) := by
          simp only [funext_iff, Pi.add_apply, Function.update_apply]
          exact forall_congr' fun m ↦ by by_cases hm : m = i <;> simp [hm]; omega
        simp [hpos, heq, MvPolynomial.pderiv_X, Pi.single_apply]
      · simp only [hpos, ↓reduceIte, zero_apply, ite_eq_right_iff, one_ne_zero, imp_false]
        intro hβ; have hi := congrFun hβ i; simp at hi; omega
  have h1 := congrArg (fun d : Derivation ℝ (MvPolynomial FullJetVar ℝ) _ ↦ evalUZero (d P)) hcomm
  simp only [Dβ, Derivation.commutator_apply, map_sub, evalUZero_fullTotalDeriv] at h1
  rw [linCoeff_apply, linCoeff_apply, sub_eq_iff_eq_add'.mp h1]; split_ifs <;> simp [linCoeff_apply]

private def negPDeriv (i : Fin 4) : Module.End ℝ (MvPolynomial (Fin 4) ℝ) :=
  -(MvPolynomial.pderiv i).toLinearMap
private def negSpatialOp (α : Fin 3 → ℕ) : Module.End ℝ (MvPolynomial (Fin 4) ℝ) :=
  negPDeriv 1 ^ α 0 * negPDeriv 2 ^ α 1 * negPDeriv 3 ^ α 2
private def spatialLaplacian : Module.End ℝ (MvPolynomial (Fin 4) ℝ) :=
  (MvPolynomial.pderiv 1).toLinearMap ^ 2 + (MvPolynomial.pderiv 2).toLinearMap ^ 2 +
    (MvPolynomial.pderiv 3).toLinearMap ^ 2

private theorem negPDeriv_comm (i j : Fin 4) : Commute (negPDeriv i) (negPDeriv j) :=
  (Commute.neg_left (LinearMap.ext (MvPolynomial.pderiv_comm i j))).neg_right
private theorem negPDeriv_comm_negSpatialOp (i : Fin 4) (α : Fin 3 → ℕ) :
    Commute (negPDeriv i) (negSpatialOp α) := by
  simpa only [negSpatialOp, mul_assoc] using ((negPDeriv_comm i 1).pow_right (α 0)).mul_right
    (((negPDeriv_comm i 2).pow_right (α 1)).mul_right ((negPDeriv_comm i 3).pow_right (α 2)))

private theorem pderiv_zero_negSpatialOp (α : Fin 3 → ℕ) (p : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.pderiv 0 (negSpatialOp α p) = negSpatialOp α (MvPolynomial.pderiv 0 p) := by
  have hc : Commute (MvPolynomial.pderiv (R := ℝ) 0).toLinearMap (negSpatialOp α) := by
    simpa [negPDeriv] using (negPDeriv_comm_negSpatialOp 0 α).neg_left
  exact LinearMap.congr_fun hc.eq p

private theorem negSpatialOp_add_single (α : Fin 3 → ℕ) (s : Fin 3) (p : MvPolynomial (Fin 4) ℝ) :
    negSpatialOp (α + Pi.single s 1) p = -MvPolynomial.pderiv s.succ (negSpatialOp α p) := by
  have hc12 := ((negPDeriv_comm 2 1).pow_right (α 0)).eq
  have hc23 := (((negPDeriv_comm 3 1).pow_right (α 0)).mul_right
    ((negPDeriv_comm 3 2).pow_right (α 1))).eq
  fin_cases s
  · change (negPDeriv 1 ^ (α 0 + 1) * _ * _) p = _; rw [pow_succ', mul_assoc, mul_assoc]; rfl
  · change (negPDeriv 1 ^ α 0 * negPDeriv 2 ^ (α 1 + 1) * _) p = _
    rw [pow_succ', ← mul_assoc (negPDeriv 1 ^ α 0), ← hc12, mul_assoc, mul_assoc]; rfl
  · change (negPDeriv 1 ^ α 0 * negPDeriv 2 ^ α 1 * negPDeriv 3 ^ (α 2 + 1)) p = _
    rw [pow_succ', ← mul_assoc (_ * _), ← hc23, mul_assoc]; rfl

private theorem negSpatialOp_mul_X_zero (α : Fin 3 → ℕ) (p : MvPolynomial (Fin 4) ℝ) :
    negSpatialOp α (MvPolynomial.X 0 * p) = MvPolynomial.X 0 * negSpatialOp α p := by
  let mx0 : Module.End ℝ (MvPolynomial (Fin 4) ℝ) := LinearMap.mulLeft ℝ (MvPolynomial.X 0)
  have hcs (s : Fin 3) : Commute mx0 (negPDeriv s.succ) := LinearMap.ext fun q ↦ by
    change MvPolynomial.X 0 * -MvPolynomial.pderiv s.succ q =
      -MvPolynomial.pderiv s.succ (MvPolynomial.X 0 * q)
    rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X_of_ne (Fin.succ_ne_zero s).symm]; ring
  have hc1 : Commute mx0 (negPDeriv 1) := hcs 0
  have hc2 : Commute mx0 (negPDeriv 2) := hcs 1
  have hc3 : Commute mx0 (negPDeriv 3) := hcs 2
  have hc : Commute mx0 (negSpatialOp α) := by
    simpa only [negSpatialOp, mul_assoc] using (hc1.pow_right (α 0)).mul_right
      ((hc2.pow_right (α 1)).mul_right (hc3.pow_right (α 2)))
  exact LinearMap.congr_fun hc.symm.eq p

private def uDerivVars (P : MvPolynomial FullJetVar ℝ) : Finset (Fin 4 → ℕ) :=
  P.vars.biUnion fun v ↦ match v with | FullJetVar.base _ => ∅ | FullJetVar.uDeriv β => {β}

private theorem linCoeff_eq_zero_of_notMem_uDerivVars {β : Fin 4 → ℕ}
    {P : MvPolynomial FullJetVar ℝ} (h : β ∉ uDerivVars P) : linCoeff β P = 0 :=
  linCoeff_eq_zero_of_notMem_vars fun hm ↦ h (Finset.mem_biUnion.mpr ⟨_, hm, by simp⟩)

private theorem uDerivVars_sum_subset (g : (Fin 4 → ℕ) → Module.End ℝ (MvPolynomial (Fin 4) ℝ))
    (P : MvPolynomial FullJetVar ℝ) {S : Finset (Fin 4 → ℕ)} (hS : uDerivVars P ⊆ S) :
    ∑ β ∈ uDerivVars P, g β (linCoeff β P) = ∑ β ∈ S, g β (linCoeff β P) :=
  Finset.sum_subset hS fun _ _ hn ↦ by rw [linCoeff_eq_zero_of_notMem_uDerivVars hn, map_zero]

private def jetLinFunctional (g : (Fin 4 → ℕ) → Module.End ℝ (MvPolynomial (Fin 4) ℝ)) :
    MvPolynomial FullJetVar ℝ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ where
  toFun P := ∑ β ∈ uDerivVars P, g β (linCoeff β P)
  map_add' P Q := by
    let S := uDerivVars (P + Q) ∪ (uDerivVars P ∪ uDerivVars Q)
    rw [uDerivVars_sum_subset g (P + Q) (S := S) Finset.subset_union_left,
      uDerivVars_sum_subset g P (S := S) (Finset.subset_union_left.trans Finset.subset_union_right),
      uDerivVars_sum_subset g Q (S := S)
        (Finset.subset_union_right.trans Finset.subset_union_right), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_add]
  map_smul' c P := by
    let S := uDerivVars (c • P) ∪ uDerivVars P
    rw [uDerivVars_sum_subset g (c • P) (S := S) Finset.subset_union_left,
      uDerivVars_sum_subset g P (S := S) Finset.subset_union_right, RingHom.id_apply,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp [map_smul]

private theorem jetLinFunctional_eq_sum (g : (Fin 4 → ℕ) → Module.End ℝ (MvPolynomial (Fin 4) ℝ))
    (P : MvPolynomial FullJetVar ℝ) {S : Finset (Fin 4 → ℕ)} (hS : uDerivVars P ⊆ S) :
    jetLinFunctional g P = ∑ β ∈ S, g β (linCoeff β P) := uDerivVars_sum_subset g P hS

private theorem jetLinFunctional_mul_uDeriv
    (g : (Fin 4 → ℕ) → Module.End ℝ (MvPolynomial (Fin 4) ℝ)) (p : MvPolynomial (Fin 4) ℝ)
    (γ : Fin 4 → ℕ) :
    jetLinFunctional g (fullLiftBase p * MvPolynomial.X (FullJetVar.uDeriv γ)) = g γ p := by
  let Q := fullLiftBase p * MvPolynomial.X (FullJetVar.uDeriv γ)
  rw [jetLinFunctional_eq_sum g Q (Finset.subset_union_left (s₂ := {γ})), Finset.sum_eq_single γ]
  · simp [Q, linCoeff_mul_uDeriv]
  · intro β _ hne; simp [Q, linCoeff_mul_uDeriv, Ne.symm hne]
  · intro hn; exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self γ)) hn

private theorem jetLinFunctional_fullTotalDeriv
    (g : (Fin 4 → ℕ) → Module.End ℝ (MvPolynomial (Fin 4) ℝ)) (i : Fin 4)
    (P : MvPolynomial FullJetVar ℝ) :
    jetLinFunctional g (fullTotalDeriv i P) = ∑ γ ∈ uDerivVars P,
      (g γ (MvPolynomial.pderiv i (linCoeff γ P)) + g (γ + Pi.single i 1) (linCoeff γ P)) := by
  let S₀ := uDerivVars P
  let sh : (Fin 4 → ℕ) → (Fin 4 → ℕ) := fun γ ↦ γ + Pi.single i 1
  let S := uDerivVars (fullTotalDeriv i P) ∪ (S₀ ∪ S₀.image sh)
  have hS₀ : S₀ ⊆ S := Finset.subset_union_left.trans Finset.subset_union_right
  have hSim : S₀.image sh ⊆ S := Finset.subset_union_right.trans Finset.subset_union_right
  have hinj : Function.Injective sh := fun a b h ↦
    funext fun j ↦ Nat.add_right_cancel (congrFun h j)
  rw [jetLinFunctional_eq_sum g _ (S := S) Finset.subset_union_left]
  simp_rw [linCoeff_fullTotalDeriv, map_add, Finset.sum_add_distrib]
  have hs1 : (∑ β ∈ S, g β (MvPolynomial.pderiv i (linCoeff β P))) =
      ∑ γ ∈ S₀, g γ (MvPolynomial.pderiv i (linCoeff γ P)) :=
    (Finset.sum_subset hS₀ fun _ _ hn ↦ by
      rw [linCoeff_eq_zero_of_notMem_uDerivVars hn, map_zero, map_zero]).symm
  have hs2 : (∑ β ∈ S, g β
        (if 0 < β i then linCoeff (Function.update β i (β i - 1)) P else 0)) =
      ∑ γ ∈ S₀, g (sh γ) (linCoeff γ P) := by
    rw [← Finset.sum_subset hSim fun β _ hn ↦ by
      by_cases hp : 0 < β i
      · have hn0 : Function.update β i (β i - 1) ∉ S₀ := fun hm ↦ hn <|
          Finset.mem_image.mpr ⟨_, hm, funext fun j ↦ by
            by_cases hji : j = i <;> simp [sh, hji, Pi.add_apply]; omega⟩
        simp [hp, linCoeff_eq_zero_of_notMem_uDerivVars hn0]
      · simp [hp], Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    refine Finset.sum_congr rfl fun γ _ ↦ ?_
    have hp : 0 < (sh γ) i := by simp [sh, Pi.add_apply]
    have hupd : Function.update (sh γ) i ((sh γ) i - 1) = γ :=
      funext fun j ↦ by by_cases hji : j = i <;> simp [sh, hji, Pi.add_apply]
    simp only [hp, ↓reduceIte, hupd]
  rw [hs1, hs2, ← Finset.sum_add_distrib]

private def sliceCharge (k : ℕ) : MvPolynomial FullJetVar ℝ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  jetLinFunctional fun β ↦ if β 0 = k then negSpatialOp (Fin.tail β) else 0

/-- Formal `ℝ`-linear charge-density functional extracting the spatial variational projection of
the `u`-linear part of a jet polynomial modulo `u_t = Δu`. -/
def conservedChargeDensity : MvPolynomial FullJetVar ℝ →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  jetLinFunctional fun β ↦ (spatialLaplacian ^ β 0) * negSpatialOp (Fin.tail β)

private def maxTimeOrder (P : MvPolynomial FullJetVar ℝ) : ℕ := (uDerivVars P).sup fun β ↦ β 0 + 1

private theorem sliceCharge_eq_zero_of_le {k : ℕ} {P : MvPolynomial FullJetVar ℝ}
    (hk : maxTimeOrder P ≤ k) : sliceCharge k P = 0 :=
  Finset.sum_eq_zero fun β hβ ↦ by
    simp [Nat.ne_of_lt (lt_of_lt_of_le (Finset.le_sup (f := fun γ : Fin 4 → ℕ ↦ γ 0 + 1) hβ) hk)]

private theorem conservedChargeDensity_eq_sum_sliceCharge (P : MvPolynomial FullJetVar ℝ) :
    conservedChargeDensity P =
      ∑ k ∈ Finset.range (maxTimeOrder P), (spatialLaplacian ^ k) (sliceCharge k P) := by
  simp only [conservedChargeDensity, sliceCharge, jetLinFunctional, LinearMap.coe_mk,
    AddHom.coe_mk, map_sum]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun β hβ ↦ ?_
  rw [Finset.sum_eq_single (β 0)]
  · simp [mul_apply_eq_comp]
  · intro _ _ hne; simp [Ne.symm hne]
  · intro hn; exact absurd (Finset.mem_range.mpr
      (Finset.le_sup (f := fun γ : Fin 4 → ℕ ↦ γ 0 + 1) hβ)) hn

private theorem sliceCharge_fullTotalDeriv_succ (k : ℕ) (s : Fin 3)
    (P : MvPolynomial FullJetVar ℝ) : sliceCharge k (fullTotalDeriv s.succ P) = 0 := by
  rw [sliceCharge, jetLinFunctional_fullTotalDeriv]
  refine Finset.sum_eq_zero fun γ _ ↦ ?_
  have h0 : (γ + Pi.single s.succ 1 : Fin 4 → ℕ) 0 = γ 0 := by simp [Pi.add_apply]
  have htail : Fin.tail (γ + Pi.single s.succ 1) = Fin.tail γ + Pi.single s 1 := by
    ext r; by_cases hrs : r = s <;> simp [Fin.tail, hrs]
  rw [h0, htail]; by_cases hk : γ 0 = k
  · simp only [hk, ↓reduceIte, negSpatialOp_add_single]
    have hc := LinearMap.congr_fun
      (negPDeriv_comm_negSpatialOp s.succ (Fin.tail γ)).neg_left.eq (linCoeff γ P)
    have hneg : -MvPolynomial.pderiv s.succ (negSpatialOp (Fin.tail γ) (linCoeff γ P)) =
        -negSpatialOp (Fin.tail γ) (MvPolynomial.pderiv s.succ (linCoeff γ P)) := by
      simpa [negPDeriv] using congrArg Neg.neg hc
    rw [hneg, add_neg_cancel]
  · simp [hk]

private theorem sliceCharge_fullTotalDeriv_zero_succ (k : ℕ) (P : MvPolynomial FullJetVar ℝ) :
    sliceCharge (k + 1) (fullTotalDeriv 0 P) =
      MvPolynomial.pderiv 0 (sliceCharge (k + 1) P) + sliceCharge k P := by
  simp only [sliceCharge, jetLinFunctional_fullTotalDeriv]
  simp only [jetLinFunctional, LinearMap.coe_mk, AddHom.coe_mk, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  have h0 : (γ + Pi.single 0 1 : Fin 4 → ℕ) 0 = γ 0 + 1 := by simp [Pi.add_apply]
  have htail : Fin.tail (γ + Pi.single 0 1) = Fin.tail γ := by ext r; simp [Fin.tail]
  rw [h0, htail]; simp only [Nat.add_right_cancel_iff]
  by_cases hk1 : γ 0 = k + 1 <;> by_cases hk : γ 0 = k <;> simp [hk1, hk, pderiv_zero_negSpatialOp]

@[simp] theorem conservedChargeDensity_mul_jetU0 (p : MvPolynomial (Fin 4) ℝ) :
    conservedChargeDensity (fullLiftBase p * fullJetU0) = p := by
  rw [fullJetU0_eq, conservedChargeDensity, jetLinFunctional_mul_uDeriv]
  simp [show Fin.tail (0 : Fin 4 → ℕ) = 0 from rfl, negSpatialOp]

@[simp] theorem conservedChargeDensity_jetU0 : conservedChargeDensity fullJetU0 = 1 := by
  simpa [fullLiftBase_eq] using conservedChargeDensity_mul_jetU0 1

/-- `conservedChargeDensity` vanishes on every element of `heatDiffIdeal`. -/
theorem conservedChargeDensity_eq_zero_of_mem_heatDiffIdeal {P : MvPolynomial FullJetVar ℝ}
    (hP : P ∈ heatDiffIdeal) : conservedChargeDensity P = 0 := by
  have hmul (R G : MvPolynomial FullJetVar ℝ) (hG : G ∈ heatDiffIdeal) :
      conservedChargeDensity (R * G) = conservedChargeDensity (fullLiftBase (evalUZero R) * G) := by
    let S := uDerivVars (R * G) ∪ uDerivVars (fullLiftBase (evalUZero R) * G)
    rw [conservedChargeDensity, jetLinFunctional_eq_sum _ _ (S := S) Finset.subset_union_left,
      jetLinFunctional_eq_sum _ _ (S := S) Finset.subset_union_right]
    exact Finset.sum_congr rfl fun β _ ↦ by
      rw [linCoeff_mul, linCoeff_mul, evalUZero_eq_zero_of_mem_heatDiffIdeal hG,
        evalUZero_liftBase, mul_zero, mul_zero]
  have hgen (p : MvPolynomial (Fin 4) ℝ) (α : Fin 4 → ℕ) :
      conservedChargeDensity (fullLiftBase p * fullTotalIter α heatJetPoly) = 0 := by
    rw [heatJetPoly_eq, fullTotalIter_sub, fullTotalIter_add, fullTotalIter_add]
    simp only [fullJetU1_eq, fullJetU2_eq, fullTotalIter_uDeriv_eq, mul_sub, mul_add, map_sub,
      map_add, conservedChargeDensity, jetLinFunctional_mul_uDeriv, mul_apply_eq_comp]
    have ht0 : (Pi.single 0 1 + α : Fin 4 → ℕ) 0 = α 0 + 1 := by simp [add_comm]
    have htt0 : Fin.tail (Pi.single 0 1 + α : Fin 4 → ℕ) = Fin.tail α := by ext s; simp [Fin.tail]
    have hts (s : Fin 3) : (Pi.single s.succ 1 + Pi.single s.succ 1 + α : Fin 4 → ℕ) 0 = α 0 := by
      simp
    have htts (s : Fin 3) : Fin.tail (Pi.single s.succ 1 + Pi.single s.succ 1 + α : Fin 4 → ℕ) =
        Fin.tail α + Pi.single s 1 + Pi.single s 1 := by
      ext r; by_cases hrs : r = s <;> simp [Fin.tail, hrs]; omega
    have h2 (s : Fin 3) (q : MvPolynomial (Fin 4) ℝ) :
        negSpatialOp (Fin.tail α + Pi.single s 1 + Pi.single s 1) q =
          ((MvPolynomial.pderiv s.succ).toLinearMap ^ 2) (negSpatialOp (Fin.tail α) q) := by
      rw [negSpatialOp_add_single, negSpatialOp_add_single, map_neg, neg_neg, sq, mul_apply_eq_comp]
      rfl
    have hlap (q : MvPolynomial (Fin 4) ℝ) :
        (spatialLaplacian ^ α 0) (((MvPolynomial.pderiv 1).toLinearMap ^ 2) q) +
          (spatialLaplacian ^ α 0) (((MvPolynomial.pderiv 2).toLinearMap ^ 2) q) +
          (spatialLaplacian ^ α 0) (((MvPolynomial.pderiv 3).toLinearMap ^ 2) q) =
          (spatialLaplacian ^ (α 0 + 1)) q := by
      rw [← map_add, ← map_add, pow_succ, mul_apply_eq_comp]; rfl
    rw [ht0, htt0, show (1 : Fin 4) = (0 : Fin 3).succ from rfl,
      show (2 : Fin 4) = (1 : Fin 3).succ from rfl, show (3 : Fin 4) = (2 : Fin 3).succ from rfl,
      hts 0, hts 1, hts 2, htts 0, htts 1, htts 2, h2 0, h2 1, h2 2, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl, hlap, sub_self]
  have hspan {Q : MvPolynomial FullJetVar ℝ} (hQ : Q ∈ heatDiffIdeal)
      (p : MvPolynomial (Fin 4) ℝ) : conservedChargeDensity (fullLiftBase p * Q) = 0 := by
    revert p
    refine Submodule.span_induction (fun _ ⟨α, hα⟩ p ↦ hα ▸ hgen p α) (fun _ ↦ by simp)
      (fun a b _ _ ha hb p ↦ by rw [mul_add, map_add, ha p, hb p, add_zero])
      (fun r a ha hia p ↦ ?_) hQ
    change conservedChargeDensity (fullLiftBase p * (r * a)) = 0
    rw [← mul_assoc, hmul _ a ha]; exact hia _
  simpa [fullLiftBase_eq] using hspan hP 1

/-- `conservedChargeDensity` vanishes on the `0`-th component of every null-divergence flux. -/
theorem conservedChargeDensity_eq_zero_of_isNullDivFlux {B : JetFlux} (hB : IsNullDivFlux B) :
    conservedChargeDensity (B 0) = 0 := by
  have hd0 (m : ℕ) : sliceCharge m (fullTotalDeriv 0 (B 0)) = 0 := by
    have hdiv := congrArg (sliceCharge m) hB
    rw [totalDiv_eq, Fin.sum_univ_four, map_zero, map_add, map_add, map_add,
      show (1 : Fin 4) = (0 : Fin 3).succ from rfl, show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
      show (3 : Fin 4) = (2 : Fin 3).succ from rfl, sliceCharge_fullTotalDeriv_succ,
      sliceCharge_fullTotalDeriv_succ, sliceCharge_fullTotalDeriv_succ] at hdiv
    simpa using hdiv
  have hdesc (d : ℕ) : sliceCharge (maxTimeOrder (B 0) - d) (B 0) = 0 := by
    induction d with
    | zero => simpa using sliceCharge_eq_zero_of_le (le_refl _)
    | succ d ih =>
      by_cases hle : maxTimeOrder (B 0) ≤ d
      · rwa [show maxTimeOrder (B 0) - (d + 1) = maxTimeOrder (B 0) - d by omega]
      · have hstep := sliceCharge_fullTotalDeriv_zero_succ (maxTimeOrder (B 0) - (d + 1)) (B 0)
        rw [hd0, show maxTimeOrder (B 0) - (d + 1) + 1 = maxTimeOrder (B 0) - d by omega, ih,
          map_zero, zero_add] at hstep
        exact hstep.symm
  rw [conservedChargeDensity_eq_sum_sliceCharge]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hle : k ≤ maxTimeOrder (B 0) := Nat.le_of_lt (Finset.mem_range.mp hk)
  rw [← show maxTimeOrder (B 0) - (maxTimeOrder (B 0) - k) = k by omega, hdesc, map_zero]

/-- `conservedChargeDensity` vanishes on the `0`-th component of every trivial conserved vector. -/
theorem conservedChargeDensity_eq_zero_of_isTrivialJetFlux {S : JetFlux}
    (hS : IsTrivialJetFlux S) : conservedChargeDensity (S 0) = 0 := by
  rcases hS with ⟨S₁, S₂, rfl, hS₁, hS₂⟩
  rw [Pi.add_apply, map_add, conservedChargeDensity_eq_zero_of_mem_heatDiffIdeal (hS₁ 0),
    conservedChargeDensity_eq_zero_of_isNullDivFlux hS₂, add_zero]

/-- The `ℝ`-submodule of trivial jet fluxes inside `JetFlux`. -/
def trivialJetFluxSubmodule : Submodule ℝ JetFlux where
  carrier := {S | IsTrivialJetFlux S}
  zero_mem' := isTrivialJetFlux_zero
  add_mem' ha hb := isTrivialJetFlux_add ha hb
  smul_mem' c _ ha := isTrivialJetFlux_smul c ha

@[simp] theorem mem_trivialJetFluxSubmodule_iff (S : JetFlux) :
    S ∈ trivialJetFluxSubmodule ↔ IsTrivialJetFlux S := Iff.rfl

/-- Quotient charge-density linear map descending `T ↦ conservedChargeDensity (T 0)` to
`JetFlux ⧸ trivialJetFluxSubmodule`. -/
def conservedChargeQuotLM : (JetFlux ⧸ trivialJetFluxSubmodule) →ₗ[ℝ] MvPolynomial (Fin 4) ℝ :=
  trivialJetFluxSubmodule.liftQ (conservedChargeDensity.comp (LinearMap.proj 0)) fun _ hS ↦
    conservedChargeDensity_eq_zero_of_isTrivialJetFlux hS

@[simp] theorem conservedChargeQuotLM_mk (T : JetFlux) :
    conservedChargeQuotLM (Submodule.Quotient.mk T) = conservedChargeDensity (T 0) :=
  Submodule.liftQ_apply _ _ T

/-- The canonical conserved vector `heatMassFlux = (-u, u_x, u_y, u_z)` is non-trivial. -/
theorem not_isTrivialJetFlux_heatMassFlux : ¬ IsTrivialJetFlux heatMassFlux := fun htriv ↦ by
  have h0 := conservedChargeDensity_eq_zero_of_isTrivialJetFlux htriv
  rw [heatMassFlux_zero, map_neg, conservedChargeDensity_jetU0] at h0
  have hev := congrArg (MvPolynomial.eval (0 : Fin 4 → ℝ)) h0; norm_num at hev

/-! ### 2. Explicit Association Classification of Point Symmetries -/

/-- Closed-form association flux `assocAction (ptGen k).toLieBacklund heatMassFlux` for each of
the 13 point symmetry generators `k : Fin 13`. -/
@[expose] def ptGenAssocFlux (k : Fin 13) : JetFlux :=
  let t : MvPolynomial FullJetVar ℝ := MvPolynomial.X (FullJetVar.base 0)
  let x : MvPolynomial FullJetVar ℝ := MvPolynomial.X (FullJetVar.base 1)
  let y : MvPolynomial FullJetVar ℝ := MvPolynomial.X (FullJetVar.base 2)
  let z : MvPolynomial FullJetVar ℝ := MvPolynomial.X (FullJetVar.base 3)
  let r2 : MvPolynomial FullJetVar ℝ := x ^ 2 + y ^ 2 + z ^ 2
  match k with
  | 0 => ![x * fullJetU0, fullJetU0 - x * fullJetU1 1, -x * fullJetU1 2, -x * fullJetU1 3]
  | 1 => ![y * fullJetU0, -y * fullJetU1 1, fullJetU0 - y * fullJetU1 2, -y * fullJetU1 3]
  | 2 => ![z * fullJetU0, -z * fullJetU1 1, -z * fullJetU1 2, fullJetU0 - z * fullJetU1 3]
  | 9 => heatMassFlux
  | 11 => (3 : ℝ) • heatMassFlux
  | 12 => ![(r2 - 6 * t) * fullJetU0, 2 * x * fullJetU0 + (6 * t - r2) * fullJetU1 1,
      2 * y * fullJetU0 + (6 * t - r2) * fullJetU1 2,
      2 * z * fullJetU0 + (6 * t - r2) * fullJetU1 3]
  | _ => 0

private theorem assocAction_affine_heatMassFlux_zero (X : AffinePointVF) :
    assocAction X.toLieBacklund heatMassFlux 0 =
      -fullLiftBase (X.f + MvPolynomial.pderiv 1 (X.ξ 1) +
        MvPolynomial.pderiv 2 (X.ξ 2) + MvPolynomial.pderiv 3 (X.ξ 3)) * fullJetU0 -
      (fullLiftBase (MvPolynomial.pderiv 1 (X.ξ 0)) * fullJetU1 1 +
        fullLiftBase (MvPolynomial.pderiv 2 (X.ξ 0)) * fullJetU1 2 +
        fullLiftBase (MvPolynomial.pderiv 3 (X.ξ 0)) * fullJetU1 3) := by
  rw [assocAction_apply, heatMassFlux_zero,
    Fin.sum_univ_succ (f := fun j ↦ fullTotalDeriv j ((X.toLieBacklund).ξ 0) * heatMassFlux j),
    Fin.sum_univ_succ (f := fun j ↦ fullTotalDeriv j ((X.toLieBacklund).ξ j))]
  simp_rw [heatMassFlux_zero, heatMassFlux_succ, AffinePointVF.toLieBacklund_ξ,
    fullTotalDeriv_liftBase, map_neg, prolongDerivLB_jetU0, AffinePointVF.toLieBacklund_η,
    Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (2 : Fin 3).succ = 3 from rfl, fullLiftBase_eq, map_add]; ring

private theorem assocAction_affine_heatMassFlux_succ (X : AffinePointVF) (s : Fin 3) :
    assocAction X.toLieBacklund heatMassFlux s.succ =
      fullLiftBase (MvPolynomial.pderiv s.succ X.f + MvPolynomial.pderiv 0 (X.ξ s.succ)) *
        fullJetU0 - fullLiftBase (MvPolynomial.pderiv s.succ (X.ξ 0)) * fullJetU1 0 -
      (∑ r : Fin 3, fullLiftBase (MvPolynomial.pderiv s.succ (X.ξ r.succ) +
        MvPolynomial.pderiv r.succ (X.ξ s.succ)) * fullJetU1 r.succ) +
      fullLiftBase (X.f + ∑ j : Fin 4, MvPolynomial.pderiv j (X.ξ j)) * fullJetU1 s.succ := by
  have hpr : prolongDerivLB X.toLieBacklund (fullJetU1 s.succ) = pr1PolyCoeff X s.succ := by
    rw [fullJetU1_eq, prolongDerivLB_uDeriv]; exact prolongCoeff_single_eq_pr1PolyCoeff X s.succ
  rw [assocAction_apply, heatMassFlux_succ, hpr, pr1PolyCoeff_eq,
    Fin.sum_univ_succ (f := fun j ↦ fullJetU1 j * fullLiftBase (MvPolynomial.pderiv s.succ _)),
    Fin.sum_univ_succ (f := fun j ↦ fullTotalDeriv j ((X.toLieBacklund).ξ s.succ) * heatMassFlux j)]
  simp_rw [heatMassFlux_zero, heatMassFlux_succ, AffinePointVF.toLieBacklund_ξ,
    fullTotalDeriv_liftBase, fullLiftBase_eq, map_add, map_sum, Fin.sum_univ_three,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]
  fin_cases s <;> simp [Fin.sum_univ_four] <;> ring

/-- Explicit formula for `assocAction (ptGen k).toLieBacklund heatMassFlux` across all 13 point
symmetry generators `k : Fin 13`. -/
theorem assocAction_ptGen_heatMassFlux (k : Fin 13) :
    assocAction (ptGen k).toLieBacklund heatMassFlux = ptGenAssocFlux k := by
  funext i; refine MvPolynomial.funext fun f ↦ ?_
  have hlb (p : MvPolynomial (Fin 4) ℝ) :
      MvPolynomial.eval f (fullLiftBase p) = MvPolynomial.eval (f ∘ FullJetVar.base) p := by
    rw [fullLiftBase_eq, MvPolynomial.eval_rename]
  rw [← sub_eq_zero, ← map_sub]
  cases i using Fin.cases with
  | zero =>
    rw [assocAction_affine_heatMassFlux_zero]
    fin_cases k <;> dsimp [ptGenAssocFlux] <;>
      simp [ptGen_def, heatMassFlux_zero, hlb, MvPolynomial.smul_eval] <;> ring
  | succ s =>
    rw [assocAction_affine_heatMassFlux_succ]
    fin_cases k <;> fin_cases s <;> dsimp [ptGenAssocFlux] <;>
      simp [ptGen_def, heatMassFlux_eq, hlb, Fin.sum_univ_four, Fin.sum_univ_three,
        MvPolynomial.smul_eval] <;> ring

/-- Explicit formula for `transformFlux (ptGen k).toLieBacklund heatMassFlux` across all 13 point
symmetry generators. -/
theorem transformFlux_ptGen_heatMassFlux (k : Fin 13) :
    transformFlux (ptGen k).toLieBacklund heatMassFlux = -ptGenAssocFlux k := by
  rw [transformFlux_eq_neg_assocAction, assocAction_ptGen_heatMassFlux]

/-- Each of the 7 generators in `sub7Idx` is strictly associated with `heatMassFlux`. -/
theorem isAssociatedOp_ptGen_sub7Idx (j : Fin 7) :
    IsAssociatedOp (ptGen (sub7Idx j)).toLieBacklund heatMassFlux := by
  change assocAction _ _ = 0; rw [assocAction_ptGen_heatMassFlux]; fin_cases j <;> rfl

/-- Every vector field in `ptSubalgebra7` is strictly associated with `heatMassFlux`. -/
theorem isAssociatedOp_of_mem_ptSubalgebra7 {X : AffinePointVF} (hX : X ∈ ptSubalgebra7) :
    IsAssociatedOp X.toLieBacklund heatMassFlux := by
  change assocAction _ _ = 0
  exact Submodule.span_induction (fun _ ⟨j, hj⟩ ↦ hj ▸ isAssociatedOp_ptGen_sub7Idx j) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, assocAction_add_left, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [map_smul, assocAction_smul_left, ha, smul_zero]) hX

/-- Indexing of the 6 basis generators `{X_1, X_2, X_3, X_{10}, X_{12}, X_{13}}` outside
`sub7Idx`. -/
@[expose] def complSub7Idx (m : Fin 6) : Fin 13 :=
  match m with | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 9 | 4 => 11 | 5 => 12

private def ptGenCharge (k : Fin 13) : MvPolynomial (Fin 4) ℝ :=
  if k = 0 then MvPolynomial.X 1 else if k = 1 then MvPolynomial.X 2
  else if k = 2 then MvPolynomial.X 3 else if k = 9 then -1 else if k = 11 then -3
  else if k = 12 then
    MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 6 * MvPolynomial.X 0
  else 0

private theorem conservedChargeDensity_ptGenAssocFlux (k : Fin 13) :
    conservedChargeDensity (ptGenAssocFlux k 0) = ptGenCharge k := by
  have hx (i : Fin 4) : MvPolynomial.X (FullJetVar.base i) = fullLiftBase (MvPolynomial.X i) := by
    rw [fullLiftBase_eq, MvPolynomial.rename_X]
  by_cases hk12 : k = 12
  · subst hk12
    let p12 : MvPolynomial (Fin 4) ℝ :=
      MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 + MvPolynomial.X 3 ^ 2 - 6 * MvPolynomial.X 0
    have hp : (MvPolynomial.X (FullJetVar.base 1) ^ 2 + MvPolynomial.X (FullJetVar.base 2) ^ 2 +
        MvPolynomial.X (FullJetVar.base 3) ^ 2 - 6 * MvPolynomial.X (FullJetVar.base 0)) =
        fullLiftBase p12 := by simp [p12, fullLiftBase_eq, map_ofNat]
    change conservedChargeDensity (_ * fullJetU0) = ptGenCharge 12
    rw [hp, conservedChargeDensity_mul_jetU0]; simp [p12, ptGenCharge]
  · by_cases hk11 : k = 11
    · subst hk11; simp only [ptGenAssocFlux, Pi.smul_apply, heatMassFlux_zero, map_smul, map_neg,
        conservedChargeDensity_jetU0, ptGenCharge]
      exact MvPolynomial.funext fun _ ↦ by simp [MvPolynomial.smul_eval]
    · fin_cases k <;> first | exact absurd rfl hk12 | exact absurd rfl hk11 |
        simp [ptGenAssocFlux, ptGenCharge, hx, heatMassFlux_zero]

/-- All six basis generators outside `sub7Idx` generate non-trivial conserved vectors from
`heatMassFlux`. -/
theorem not_isTrivialJetFlux_transformFlux_ptGen_compl (m : Fin 6) :
    ¬ IsTrivialJetFlux (transformFlux (ptGen (complSub7Idx m)).toLieBacklund heatMassFlux) := by
  intro htriv
  have h0 := conservedChargeDensity_eq_zero_of_isTrivialJetFlux (isTrivialJetFlux_neg htriv)
  rw [transformFlux_ptGen_heatMassFlux, neg_neg, conservedChargeDensity_ptGenAssocFlux] at h0
  let pt : Fin 6 → Fin 4 → ℝ := ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], 0, 0, ![1, 0, 0, 0]]
  have he := congrArg (MvPolynomial.eval (pt m)) h0
  fin_cases m <;> simp [complSub7Idx, ptGenCharge, pt, map_ofNat] at he

private theorem lie_ptGen_eq_zero (a b : Fin 13)
    (h1 : ptGenTerm a.val b.val = ((0, 0), (0, 0)) := by rfl)
    (h2 : ptGenTerm b.val a.val = ((0, 0), (0, 0)) := by rfl) : ⁅ptGen a, ptGen b⁆ = 0 := by
  rw [lie_ptGen_eq, ptGenBracket_def]; split_ifs <;> dsimp only <;> simp [h1, h2]

/-- Each of the 6 non-associated basis generators commutes with an associated generator of
`heatMassFlux` while still generating a non-trivial conserved vector. -/
theorem commuting_associated_nonTrivial_ptGen (m : Fin 6) :
    ∃ j : Fin 7, ⁅ptGen (complSub7Idx m), ptGen (sub7Idx j)⁆ = 0 ∧
      IsAssociatedOp (ptGen (sub7Idx j)).toLieBacklund heatMassFlux ∧
      IsHeatConservedVec (transformFlux (ptGen (complSub7Idx m)).toLieBacklund heatMassFlux) ∧
      ¬ IsTrivialJetFlux (transformFlux (ptGen (complSub7Idx m)).toLieBacklund heatMassFlux) := by
  have hcons (k : Fin 13) :
      IsHeatConservedVec (transformFlux (ptGen k).toLieBacklund heatMassFlux) :=
    isHeatConservedVec_transformFlux (isSymmetryLB_ptGen k) <| by
      rw [hasHeatMultiplier_heatMassFlux]
      exact Ideal.mul_mem_left _ _ heatJetPoly_mem_heatDiffIdeal
  let jPick : Fin 6 → Fin 7 := ![3, 1, 0, 0, 0, 0]
  refine ⟨jPick m, ?_, isAssociatedOp_ptGen_sub7Idx _, hcons _,
    not_isTrivialJetFlux_transformFlux_ptGen_compl m⟩
  fin_cases m <;> exact lie_ptGen_eq_zero _ _

/-- Generators of the 8-dimensional stabilizer subalgebra of `heatMassFlux` inside `ptLieAlgebra`,
adjoining `X_{12} - 3 X_{10}` to `sub7Idx`. -/
def sub8Gen (k : Fin 8) : AffinePointVF :=
  if hk : k.val < 7 then ptGen (sub7Idx ⟨k.val, hk⟩) else ptGen 11 - (3 : ℝ) • ptGen 9

private theorem bracket_sub8Gen_mem (a b : Fin 8) :
    ⁅sub8Gen a, sub8Gen b⁆ ∈ Submodule.span ℝ (Set.range sub8Gen) := by
  have hmem7 (j : Fin 7) : ptGen (sub7Idx j) ∈ Submodule.span ℝ (Set.range sub8Gen) := by
    have hj : ptGen (sub7Idx j) = sub8Gen ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
      simp [sub8Gen, j.isLt]
    rw [hj]; exact Submodule.subset_span ⟨_, rfl⟩
  have hsub7 : (ptSubalgebra7 : Submodule ℝ AffinePointVF) ≤ Submodule.span ℝ (Set.range sub8Gen) :=
    Submodule.span_le.mpr fun _ ⟨j, hj⟩ ↦ hj ▸ hmem7 j
  have h9 (k : Fin 13) : ⁅ptGen k, ptGen 9⁆ = 0 := by
    fin_cases k <;> exact lie_ptGen_eq_zero _ _
  have h11 (j : Fin 7) : ⁅ptGen (sub7Idx j), ptGen 11⁆ ∈ Submodule.span ℝ (Set.range sub8Gen) := by
    fin_cases j
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_eq_zero 3 11]; exact Submodule.zero_mem _
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_eq_zero 4 11]; exact Submodule.zero_mem _
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_6_12]; exact hmem7 2
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_eq_zero 6 11]; exact Submodule.zero_mem _
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_8_12]; exact hmem7 4
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_9_12]; exact hmem7 5
    · dsimp only [sub7Idx_eq]; rw [lie_ptGen_11_12]; exact Submodule.smul_mem _ _ (hmem7 6)
  by_cases ha : a.val < 7 <;> by_cases hb : b.val < 7
  · simp only [sub8Gen, ha, hb, ↓reduceDIte]
    exact hsub7 (ptSubalgebra7.lie_mem (Submodule.subset_span ⟨_, rfl⟩)
      (Submodule.subset_span ⟨_, rfl⟩))
  · simp only [sub8Gen, ha, hb, ↓reduceDIte, lie_sub, lie_smul, h9, smul_zero, sub_zero]
    exact h11 ⟨a.val, ha⟩
  · simp only [sub8Gen, ha, hb, ↓reduceDIte]
    rw [← lie_skew]; refine Submodule.neg_mem _ ?_
    simp only [lie_sub, lie_smul, h9, smul_zero, sub_zero]; exact h11 ⟨b.val, hb⟩
  · have hab : a = b := Fin.ext (by omega); subst hab; simp

/-- The 8-dimensional Lie subalgebra of `ptLieAlgebra` stabilizing `heatMassFlux`. -/
def ptMassStabilizer8 : LieSubalgebra ℝ AffinePointVF :=
  mkSubalgebraFromSpan sub8Gen bracket_sub8Gen_mem

/-- Inclusion `ptSubalgebra7 ≤ ptMassStabilizer8`. -/
theorem ptSubalgebra7_le_ptMassStabilizer8 : ptSubalgebra7 ≤ ptMassStabilizer8 := by
  change Submodule.span ℝ _ ≤ Submodule.span ℝ _
  refine Submodule.span_le.mpr ?_; rintro _ ⟨j, rfl⟩; dsimp only
  have hj : ptGen (sub7Idx j) = sub8Gen ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ := by
    simp [sub8Gen, j.isLt]
  rw [hj]; exact Submodule.subset_span ⟨_, rfl⟩

/-- Inclusion `ptMassStabilizer8 ≤ ptLieAlgebra`. -/
theorem ptMassStabilizer8_le : ptMassStabilizer8 ≤ ptLieAlgebra :=
  Submodule.span_le.mpr fun _ ⟨k, hk⟩ ↦ by
    rw [← hk]; simp only [sub8Gen]; split_ifs
    · exact ptGen_mem_ptLieAlgebra _
    · exact Submodule.sub_mem _ (ptGen_mem_ptLieAlgebra 11)
        (Submodule.smul_mem _ _ (ptGen_mem_ptLieAlgebra 9))

private def liftSub8 (d : Fin 8 → ℝ) (k : Fin 13) : ℝ :=
  if k = 3 then d 0 else if k = 4 then d 1 else if k = 5 then d 2 else if k = 6 then d 3
  else if k = 7 then d 4 else if k = 8 then d 5 else if k = 9 then -(d 7 * 3)
  else if k = 10 then d 6 else if k = 11 then d 7 else 0

private theorem sum_sub8Gen_eq (d : Fin 8 → ℝ) :
    ∑ j : Fin 8, d j • sub8Gen j = ∑ k : Fin 13, liftSub8 d k • ptGen k := by
  rw [Fin.sum_univ_eight, sum_fin13]
  dsimp [sub8Gen, sub7Idx_eq]; simp [liftSub8, smul_sub, mul_smul, neg_smul]; abel

/-- The dimension of `ptMassStabilizer8` over `ℝ` is `8`. -/
theorem finrank_ptMassStabilizer8 : Module.finrank ℝ ptMassStabilizer8 = 8 := by
  have hli : LinearIndependent ℝ sub8Gen := by
    rw [Fintype.linearIndependent_iff]; intro d hd
    have hc0 := Fintype.linearIndependent_iff.mp linearIndependent_ptGen (liftSub8 d)
      ((sum_sub8Gen_eq d).symm.trans hd)
    intro j; fin_cases j <;>
      first | simpa [liftSub8] using hc0 3 | simpa [liftSub8] using hc0 4 |
        simpa [liftSub8] using hc0 5 | simpa [liftSub8] using hc0 6 |
        simpa [liftSub8] using hc0 7 | simpa [liftSub8] using hc0 8 |
        simpa [liftSub8] using hc0 10 | simpa [liftSub8] using hc0 11
  change Module.finrank ℝ (Submodule.span ℝ (Set.range sub8Gen)) = 8
  rw [finrank_span_eq_card hli, Fintype.card_fin]

private theorem isAssociatedOp_of_mem_ptMassStabilizer8 {X : AffinePointVF}
    (hX : X ∈ ptMassStabilizer8) : IsAssociatedOp X.toLieBacklund heatMassFlux := by
  change assocAction _ _ = 0
  refine Submodule.span_induction (fun _ ⟨k, hk⟩ ↦ ?_) (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, assocAction_add_left, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [map_smul, assocAction_smul_left, ha, smul_zero]) hX
  rw [← hk]; simp only [sub8Gen]; split_ifs with hlt
  · exact isAssociatedOp_ptGen_sub7Idx ⟨k.val, hlt⟩
  · rw [map_sub, map_smul, sub_eq_add_neg, assocAction_add_left,
      show -((3 : ℝ) • (ptGen 9).toLieBacklund) = (-3 : ℝ) • (ptGen 9).toLieBacklund by simp,
      assocAction_smul_left, assocAction_ptGen_heatMassFlux 11, assocAction_ptGen_heatMassFlux 9]
    dsimp [ptGenAssocFlux]; simp

private theorem coords_of_isAssociatedModTrivial (c : Fin 13 → ℝ)
    (h : IsAssociatedModTrivial (∑ k : Fin 13, c k • ptGen k).toLieBacklund heatMassFlux) :
    c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 12 = 0 ∧ c 9 + 3 * c 11 = 0 := by
  have h0 := conservedChargeDensity_eq_zero_of_isTrivialJetFlux h
  have hact (s : Finset (Fin 13)) :
      assocAction (∑ k ∈ s, (c k • ptGen k).toLieBacklund) heatMassFlux =
        ∑ k ∈ s, c k • ptGenAssocFlux k := by
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, assocAction_add_left, ih, map_smul,
        assocAction_smul_left, assocAction_ptGen_heatMassFlux]
  rw [map_sum, hact, Finset.sum_apply, map_sum] at h0
  simp_rw [Pi.smul_apply, LinearMap.map_smul, conservedChargeDensity_ptGenAssocFlux] at h0
  have hev (x : Fin 4 → ℝ) :
      c 0 * x 1 + c 1 * x 2 + c 2 * x 3 - (c 9 + 3 * c 11) +
        c 12 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 - 6 * x 0) = 0 := by
    have hx := congrArg (MvPolynomial.eval x) h0
    rw [sum_fin13] at hx; simp [ptGenCharge, MvPolynomial.smul_eval] at hx; linarith
  have h911 : c 9 + 3 * c 11 = 0 := by have h1 := hev 0; norm_num at h1; linarith
  have h12 : c 12 = 0 := by have h1 := hev ![1, 0, 0, 0]; norm_num [h911] at h1; linarith
  exact ⟨by have h1 := hev ![0, 1, 0, 0]; norm_num [h911, h12] at h1; linarith,
    by have h1 := hev ![0, 0, 1, 0]; norm_num [h911, h12] at h1; linarith,
    by have h1 := hev ![0, 0, 0, 1]; norm_num [h911, h12] at h1; linarith, h12, h911⟩

/-- Exact stabilizer characterization inside `ptLieAlgebra`: an element `X ∈ ptLieAlgebra` is
associated with `heatMassFlux` modulo trivial fluxes iff `X ∈ ptMassStabilizer8`. -/
theorem isAssociatedModTrivial_mem_ptLieAlgebra_iff {X : AffinePointVF} (hX : X ∈ ptLieAlgebra) :
    IsAssociatedModTrivial X.toLieBacklund heatMassFlux ↔ X ∈ ptMassStabilizer8 := by
  refine ⟨fun hmod ↦ ?_, fun h8 ↦ ?_⟩
  · obtain ⟨c, rfl⟩ := exists_sum_of_mem_span hX
    obtain ⟨hc0, hc1, hc2, hc12, hc911⟩ := coords_of_isAssociatedModTrivial c hmod
    let d : Fin 8 → ℝ := ![c 3, c 4, c 5, c 6, c 7, c 8, c 10, c 11]
    have hc : c = liftSub8 d := funext fun k ↦ by fin_cases k <;> simp [liftSub8, d] <;> linarith
    rw [hc, ← sum_sub8Gen_eq]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · change IsTrivialJetFlux (assocAction _ _)
    rw [show assocAction X.toLieBacklund heatMassFlux = 0 from
      isAssociatedOp_of_mem_ptMassStabilizer8 h8]
    exact isTrivialJetFlux_zero

/-- Strict association and association modulo trivial fluxes coincide on `ptLieAlgebra` and equal
membership in `ptMassStabilizer8`. -/
theorem isAssociatedOp_mem_ptLieAlgebra_iff {X : AffinePointVF} (hX : X ∈ ptLieAlgebra) :
    IsAssociatedOp X.toLieBacklund heatMassFlux ↔ X ∈ ptMassStabilizer8 :=
  ⟨fun h ↦ (isAssociatedModTrivial_mem_ptLieAlgebra_iff hX).mp
      (by change IsTrivialJetFlux _; rw [show assocAction X.toLieBacklund heatMassFlux = 0 from h];
          exact isTrivialJetFlux_zero),
    isAssociatedOp_of_mem_ptMassStabilizer8⟩

/-- On the 10-dimensional subalgebra `ptSubalgebra10`, association modulo trivial fluxes is
equivalent to membership in `ptSubalgebra7`. -/
theorem isAssociatedModTrivial_mem_ptSubalgebra10_iff {X : AffinePointVF}
    (hX : X ∈ ptSubalgebra10) :
    IsAssociatedModTrivial X.toLieBacklund heatMassFlux ↔ X ∈ ptSubalgebra7 := by
  refine ⟨fun hmod ↦ ?_, fun h7 ↦
    (isAssociatedModTrivial_mem_ptLieAlgebra_iff (ptSubalgebra7_le h7)).mpr
      (ptSubalgebra7_le_ptMassStabilizer8 h7)⟩
  obtain ⟨d, rfl⟩ := exists_sum_of_mem_span hX
  let c : Fin 13 → ℝ := fun k ↦ if hk : k.val < 10 then d ⟨k.val, hk⟩ else 0
  have hsum : (∑ j : Fin 10, d j • ptGen (sub10Idx j)) = ∑ k : Fin 13, c k • ptGen k := by
    rw [sum_fin13]; simp [Fin.sum_univ_succ, c]; abel
  rw [hsum] at hmod ⊢
  obtain ⟨hc0, hc1, hc2, _, hc911⟩ := coords_of_isAssociatedModTrivial c hmod
  have hc9 : c 9 = 0 := by change c 9 + 3 * 0 = 0 at hc911; linarith
  let e : Fin 7 → ℝ := ![c 3, c 4, c 5, c 6, c 7, c 8, 0]
  have hexp : ∑ k : Fin 13, c k • ptGen k = ∑ j : Fin 7, e j • ptGen (sub7Idx j) := by
    rw [sum_fin13]; simp [Fin.sum_univ_succ, e, sub7Idx_eq, hc0, hc1, hc2, hc9, c]
  rw [hexp]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- On `ptSubalgebra10`, strict association is equivalent to membership in `ptSubalgebra7`. -/
theorem isAssociatedOp_mem_ptSubalgebra10_iff {X : AffinePointVF} (hX : X ∈ ptSubalgebra10) :
    IsAssociatedOp X.toLieBacklund heatMassFlux ↔ X ∈ ptSubalgebra7 := by
  rw [isAssociatedOp_mem_ptLieAlgebra_iff (ptSubalgebra10_le hX),
    ← isAssociatedModTrivial_mem_ptLieAlgebra_iff (ptSubalgebra10_le hX),
    isAssociatedModTrivial_mem_ptSubalgebra10_iff hX]

/-- Among the 13 basis generators `ptGen k`, association modulo trivial fluxes holds iff
`ptGen k ∈ ptSubalgebra7`. -/
theorem isAssociatedModTrivial_ptGen_iff (k : Fin 13) :
    IsAssociatedModTrivial (ptGen k).toLieBacklund heatMassFlux ↔ ptGen k ∈ ptSubalgebra7 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have htriv : IsTrivialJetFlux (transformFlux (ptGen k).toLieBacklund heatMassFlux) := by
      rw [transformFlux_eq_neg_assocAction]; exact isTrivialJetFlux_neg h
    have hm (m : Fin 6) : k ≠ complSub7Idx m := fun hk ↦
      not_isTrivialJetFlux_transformFlux_ptGen_compl m (hk ▸ htriv)
    fin_cases k <;>
      first | exact absurd rfl (hm 0) | exact absurd rfl (hm 1) | exact absurd rfl (hm 2) |
        exact absurd rfl (hm 3) | exact absurd rfl (hm 4) | exact absurd rfl (hm 5) |
        exact Submodule.subset_span ⟨0, rfl⟩ | exact Submodule.subset_span ⟨1, rfl⟩ |
        exact Submodule.subset_span ⟨2, rfl⟩ | exact Submodule.subset_span ⟨3, rfl⟩ |
        exact Submodule.subset_span ⟨4, rfl⟩ | exact Submodule.subset_span ⟨5, rfl⟩ |
        exact Submodule.subset_span ⟨6, rfl⟩
  · change IsTrivialJetFlux _
    rw [show assocAction (ptGen k).toLieBacklund heatMassFlux = 0 from
      isAssociatedOp_of_mem_ptSubalgebra7 h]
    exact isTrivialJetFlux_zero

/-- Among the 13 basis generators `ptGen k`, strict association holds iff
`ptGen k ∈ ptSubalgebra7`. -/
theorem isAssociatedOp_ptGen_iff (k : Fin 13) :
    IsAssociatedOp (ptGen k).toLieBacklund heatMassFlux ↔ ptGen k ∈ ptSubalgebra7 :=
  ⟨fun h ↦ (isAssociatedModTrivial_ptGen_iff k).mp <| by
      change IsTrivialJetFlux _
      rw [show assocAction (ptGen k).toLieBacklund heatMassFlux = 0 from h]
      exact isTrivialJetFlux_zero,
    isAssociatedOp_of_mem_ptSubalgebra7⟩

/-- Five conserved vectors generated from `heatMassFlux` by the identity and
`X_1, X_2, X_3, X_{13}`. -/
def ptGeneratedFlux : Fin 5 → JetFlux
  | 0 => heatMassFlux
  | 1 => transformFlux (ptGen 0).toLieBacklund heatMassFlux
  | 2 => transformFlux (ptGen 1).toLieBacklund heatMassFlux
  | 3 => transformFlux (ptGen 2).toLieBacklund heatMassFlux
  | 4 => transformFlux (ptGen 12).toLieBacklund heatMassFlux

/-- The five point-symmetry conserved vectors `ptGeneratedFlux` are `ℝ`-linearly independent in
`JetFlux ⧸ trivialJetFluxSubmodule`. -/
theorem linearIndependent_ptGeneratedFlux_mod_trivial :
    LinearIndependent ℝ (fun m : Fin 5 ↦
      Submodule.Quotient.mk (p := trivialJetFluxSubmodule) (ptGeneratedFlux m)) := by
  refine LinearIndependent.of_comp conservedChargeQuotLM ?_
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hev (x : Fin 4 → ℝ) : -c 0 - c 1 * x 1 - c 2 * x 2 - c 3 * x 3 +
      c 4 * (6 * x 0 - (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2)) = 0 := by
    have hx := congrArg (MvPolynomial.eval x) hc; rw [Fin.sum_univ_five] at hx
    simp [ptGeneratedFlux, transformFlux_ptGen_heatMassFlux, heatMassFlux_zero,
      conservedChargeDensity_ptGenAssocFlux, ptGenCharge, MvPolynomial.smul_eval] at hx; linarith
  have hc0 : c 0 = 0 := by have h := hev 0; norm_num at h; linarith
  have hc4 : c 4 = 0 := by have h := hev ![1, 0, 0, 0]; norm_num [hc0] at h; linarith
  have hc1 : c 1 = 0 := by have h := hev ![0, 1, 0, 0]; norm_num [hc0, hc4] at h; linarith
  have hc2 : c 2 = 0 := by have h := hev ![0, 0, 1, 0]; norm_num [hc0, hc4] at h; linarith
  have hc3 : c 3 = 0 := by have h := hev ![0, 0, 0, 1]; norm_num [hc0, hc4] at h; linarith
  intro m; fin_cases m <;> assumption

/-! ### 3. Generalized Symmetry Hierarchy Conservation Laws and Infinite-Dimensionality -/

/-- Canonical `ℝ`-algebra embedding of spatial jet polynomials `JetPoly` into the full jet
polynomial ring `MvPolynomial FullJetVar ℝ`. -/
def spatialJetToFull : JetPoly →ₐ[ℝ] MvPolynomial FullJetVar ℝ :=
  MvPolynomial.rename fun v ↦
    match v with | Sum.inl i => FullJetVar.base i | Sum.inr α => FullJetVar.uDeriv (embedSpatial α)

@[simp] theorem spatialJetToFull_inl (i : Fin 4) :
    spatialJetToFull (MvPolynomial.X (Sum.inl i)) = MvPolynomial.X (FullJetVar.base i) :=
  MvPolynomial.rename_X _ _
@[simp] theorem spatialJetToFull_inr (α : Fin 3 →₀ ℕ) :
    spatialJetToFull (MvPolynomial.X (Sum.inr α)) =
      MvPolynomial.X (FullJetVar.uDeriv (embedSpatial α)) := MvPolynomial.rename_X _ _

/-- `spatialJetToFull` intertwines spatial total derivatives `totalDeriv s.succ` with
`fullTotalDeriv s.succ`. -/
theorem spatialJetToFull_totalDeriv_succ (s : Fin 3) (Q : JetPoly) :
    spatialJetToFull (totalDeriv s.succ Q) = fullTotalDeriv s.succ (spatialJetToFull Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add P R hP hR => simp [map_add, hP, hR]
  | mul_X P v hP =>
    rcases v with i | α
    · simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, spatialJetToFull_inl,
        totalDeriv_inl, fullTotalDeriv_base, hP]; split_ifs <;> simp
    · have hemb : (embedSpatial (α + Finsupp.single s 1) : Fin 4 → ℕ) =
          (embedSpatial α : Fin 4 → ℕ) + Pi.single s.succ 1 := by
        ext j; rw [embedSpatial_add, embedSpatial_single]; by_cases hj : j = s.succ <;> simp [hj]
      simp only [Derivation.leibniz, smul_eq_mul, map_add, map_mul, totalDeriv_succ_inr,
        spatialJetToFull_inr, fullTotalDeriv_uDeriv, hemb, hP]

/-- On `JetPoly`, `fullTotalDeriv 0 ∘ spatialJetToFull` agrees with
`spatialJetToFull ∘ totalDeriv 0` modulo `heatDiffIdeal`. -/
theorem fullTotalDeriv_zero_spatialJetToFull_sub_mem (Q : JetPoly) :
    fullTotalDeriv 0 (spatialJetToFull Q) - spatialJetToFull (totalDeriv 0 Q) ∈ heatDiffIdeal := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp [← MvPolynomial.algebraMap_eq]
  | add P R hP hR =>
    rw [map_add, map_add, map_add, map_add, add_sub_add_comm]; exact Ideal.add_mem _ hP hR
  | mul_X P v hP =>
    have hgen : fullTotalDeriv 0 (spatialJetToFull (MvPolynomial.X v)) -
        spatialJetToFull (totalDeriv 0 (MvPolynomial.X v)) ∈ heatDiffIdeal := by
      rcases v with i | α
      · simp only [spatialJetToFull_inl, fullTotalDeriv_base, totalDeriv_inl]; split_ifs <;> simp
      · simp only [spatialJetToFull_inr, fullTotalDeriv_uDeriv, totalDeriv_zero_inr, map_add]
        let β : Fin 4 → ℕ := embedSpatial α
        have he2 (s : Fin 3) : (embedSpatial (α + Finsupp.single s 2) : Fin 4 → ℕ) =
            Pi.single s.succ 1 + Pi.single s.succ 1 + β := by
          ext j; rw [embedSpatial_add, embedSpatial_single]
          by_cases hj : j = s.succ <;> simp [β, hj, Pi.add_apply]; omega
        have hit : fullTotalIter β heatJetPoly =
            MvPolynomial.X (FullJetVar.uDeriv (Pi.single 0 1 + β)) -
              (MvPolynomial.X (FullJetVar.uDeriv (Pi.single 1 1 + Pi.single 1 1 + β)) +
                MvPolynomial.X (FullJetVar.uDeriv (Pi.single 2 1 + Pi.single 2 1 + β)) +
                MvPolynomial.X (FullJetVar.uDeriv (Pi.single 3 1 + Pi.single 3 1 + β))) := by
          rw [heatJetPoly_eq, fullTotalIter_sub, fullTotalIter_add, fullTotalIter_add]
          simp [fullJetU1_eq, fullJetU2_eq, fullTotalIter_uDeriv_eq]
        change MvPolynomial.X (FullJetVar.uDeriv (β + Pi.single 0 1)) - _ ∈ heatDiffIdeal
        rw [add_comm β, he2 0, he2 1, he2 2, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
          show (2 : Fin 3).succ = 3 from rfl, ← hit]
        exact Ideal.subset_span ⟨_, rfl⟩
    have hsplit : fullTotalDeriv 0 (spatialJetToFull (P * MvPolynomial.X v)) -
        spatialJetToFull (totalDeriv 0 (P * MvPolynomial.X v)) =
        spatialJetToFull P * (fullTotalDeriv 0 (spatialJetToFull (MvPolynomial.X v)) -
          spatialJetToFull (totalDeriv 0 (MvPolynomial.X v))) +
        spatialJetToFull (MvPolynomial.X v) *
          (fullTotalDeriv 0 (spatialJetToFull P) - spatialJetToFull (totalDeriv 0 P)) := by
      simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add]; ring
    rw [hsplit]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hgen) (Ideal.mul_mem_left _ _ hP)

/-- Evolutionary Lie–Bäcklund operator `P ∂_u` with vanishing base components `ξ = 0`. -/
@[expose] def evolSymmetryLB (P : MvPolynomial FullJetVar ℝ) : LieBacklundOp := ⟨0, P⟩

@[simp] theorem evolSymmetryLB_ξ (P : MvPolynomial FullJetVar ℝ) (i : Fin 4) :
    (evolSymmetryLB P).ξ i = 0 := rfl
@[simp] theorem evolSymmetryLB_η (P : MvPolynomial FullJetVar ℝ) : (evolSymmetryLB P).η = P := rfl
@[simp] private theorem prolongCoeffLB_evolSymmetryLB (P : MvPolynomial FullJetVar ℝ)
    (α : Fin 4 → ℕ) : prolongCoeffLB (evolSymmetryLB P) α = fullTotalIter α P := by
  rw [prolongCoeffLB_eq]; simp

/-- Action of an evolutionary Lie–Bäcklund operator `evolSymmetryLB P` on `heatJetPoly`. -/
theorem prolongDerivLB_evolSymmetryLB_heatJetPoly (P : MvPolynomial FullJetVar ℝ) :
    prolongDerivLB (evolSymmetryLB P) heatJetPoly =
      fullTotalDeriv 0 P - (fullTotalDeriv 1 (fullTotalDeriv 1 P) +
        fullTotalDeriv 2 (fullTotalDeriv 2 P) + fullTotalDeriv 3 (fullTotalDeriv 3 P)) := by
  have h2 (i : Fin 4) :
      fullTotalIter (Pi.single i 1 + Pi.single i 1) P = fullTotalDeriv i (fullTotalDeriv i P) := by
    rw [← fullTotalDeriv_fullTotalIter, fullTotalIter_single]
  rw [heatJetPoly_eq, map_sub, map_add, map_add]
  simp only [fullJetU1_eq, fullJetU2_eq, prolongDerivLB_uDeriv, prolongCoeffLB_evolSymmetryLB,
    fullTotalIter_single, h2]

/-- Every invariant spatial jet polynomial lifts via `evolSymmetryLB ∘ spatialJetToFull` to a
Lie–Bäcklund symmetry of `heatJetPoly`. -/
theorem isSymmetryLB_evolSymmetryLB_of_invariant {Q : JetPoly} (hQ : IsInvariantJetPoly Q) :
    IsSymmetryLB (evolSymmetryLB (spatialJetToFull Q)) := by
  change prolongDerivLB _ _ ∈ heatDiffIdeal; rw [prolongDerivLB_evolSymmetryLB_heatJetPoly]
  have hs (s : Fin 3) : fullTotalDeriv s.succ (fullTotalDeriv s.succ (spatialJetToFull Q)) =
      spatialJetToFull (totalDeriv s.succ (totalDeriv s.succ Q)) := by
    rw [← spatialJetToFull_totalDeriv_succ, ← spatialJetToFull_totalDeriv_succ]
  rw [show (1 : Fin 4) = (0 : Fin 3).succ from rfl, show (2 : Fin 4) = (1 : Fin 3).succ from rfl,
    show (3 : Fin 4) = (2 : Fin 3).succ from rfl, hs 0, hs 1, hs 2, Fin.succ_zero_eq_one,
    Fin.succ_one_eq_two, show (2 : Fin 3).succ = 3 from rfl]
  have hinv := congrArg spatialJetToFull (isInvariantJetPoly_def Q ▸ hQ)
  rw [invarianceDefect_def, map_sub, map_add, map_add, map_zero, sub_eq_zero] at hinv
  rw [← hinv]; exact fullTotalDeriv_zero_spatialJetToFull_sub_mem Q

/-- Action of `transformFlux (evolSymmetryLB P)` on `heatMassFlux`. -/
theorem transformFlux_evolSymmetryLB_heatMassFlux (P : MvPolynomial FullJetVar ℝ) :
    transformFlux (evolSymmetryLB P) heatMassFlux =
      ![P, -fullTotalDeriv 1 P, -fullTotalDeriv 2 P, -fullTotalDeriv 3 P] := by
  funext i; rw [transformFlux_eq_neg_assocAction, Pi.neg_apply, assocAction_apply, heatMassFlux_eq]
  fin_cases i <;> dsimp <;> simp [fullJetU1_eq, fullTotalIter_single]

/-- Conserved vector generated from `heatMassFlux` by the evolutionary symmetry characteristic of
`R : spatialOp`. -/
def symmConservedFlux (R : spatialOp) : JetFlux :=
  transformFlux (evolSymmetryLB (spatialJetToFull (opToJetChar R))) heatMassFlux

/-- Explicit components of `symmConservedFlux R`. -/
theorem symmConservedFlux_eq (R : spatialOp) :
    symmConservedFlux R = let P := spatialJetToFull (opToJetChar R)
      ![P, -fullTotalDeriv 1 P, -fullTotalDeriv 2 P, -fullTotalDeriv 3 P] :=
  transformFlux_evolSymmetryLB_heatMassFlux _

/-- Whenever `heatCommutator R = 0`, `symmConservedFlux R` is a conserved vector of the `(3+1)`-D
diffusion equation. -/
theorem isHeatConservedVec_symmConservedFlux {R : spatialOp} (hR : heatCommutator R = 0) :
    IsHeatConservedVec (symmConservedFlux R) := by
  have hinv : IsInvariantJetPoly (opToJetChar R) :=
    (isInvariantJetPoly_opApplyJet_iff R).mp ((isRecursionOp_iff_heatCommutator R).mpr hR)
  refine isHeatConservedVec_transformFlux (isSymmetryLB_evolSymmetryLB_of_invariant hinv) ?_
  rw [hasHeatMultiplier_heatMassFlux]; exact Ideal.mul_mem_left _ _ heatJetPoly_mem_heatDiffIdeal

/-- Every operator `R ∈ recOpSubalgebra` generates a conserved vector `symmConservedFlux R`. -/
theorem isHeatConservedVec_symmConservedFlux_of_mem_recOpSubalgebra {R : spatialOp}
    (hR : R ∈ recOpSubalgebra) : IsHeatConservedVec (symmConservedFlux R) :=
  isHeatConservedVec_symmConservedFlux (heatCommutator_eq_zero_of_mem_recOpSubalgebra hR)

/-- Explicit second-order conserved vector `(-u_{xx}, u_{xxx}, u_{xxy}, u_{xxz})` generated by
`U_{xx} ∂_U`. -/
@[expose] def uxxConservedFlux : JetFlux :=
  ![-fullJetU2 1 1, fullTotalDeriv 1 (fullJetU2 1 1),
    fullTotalDeriv 2 (fullJetU2 1 1), fullTotalDeriv 3 (fullJetU2 1 1)]

/-- `assocAction` of `U_{xx} ∂_U` on `heatMassFlux` yields `uxxConservedFlux`. -/
theorem assocAction_uxx_heatMassFlux :
    assocAction (evolSymmetryLB (fullJetU2 1 1)) heatMassFlux = uxxConservedFlux := by
  have h := transformFlux_evolSymmetryLB_heatMassFlux (fullJetU2 1 1)
  rw [transformFlux_eq_neg_assocAction] at h
  funext i; have hi := congrFun (congrArg Neg.neg h) i
  rw [neg_neg] at hi; rw [hi]; fin_cases i <;> dsimp [uxxConservedFlux] <;> simp

/-- `transformFlux` of `U_{xx} ∂_U` on `heatMassFlux` equals `-uxxConservedFlux`. -/
theorem transformFlux_uxx_heatMassFlux :
    transformFlux (evolSymmetryLB (fullJetU2 1 1)) heatMassFlux = -uxxConservedFlux := by
  rw [transformFlux_eq_neg_assocAction, assocAction_uxx_heatMassFlux]

/-- The total divergence of `uxxConservedFlux` equals `-D_x^2(heatJetPoly)`. -/
theorem totalDiv_uxxConservedFlux :
    totalDiv uxxConservedFlux = -fullTotalDeriv 1 (fullTotalDeriv 1 heatJetPoly) := by
  rw [totalDiv_eq, Fin.sum_univ_four, heatJetPoly_eq]; dsimp [uxxConservedFlux]
  simp only [map_neg, map_sub, map_add, fullJetU1_eq, fullJetU2_eq, fullTotalDeriv_uDeriv]
  have hd (i : Fin 4) : (Pi.single 1 1 : Fin 4 → ℕ) + Pi.single 1 1 + Pi.single i 1 +
      Pi.single i 1 = Pi.single i 1 + Pi.single i 1 + Pi.single 1 1 + Pi.single 1 1 := by abel
  have h0 : (Pi.single 1 1 : Fin 4 → ℕ) + Pi.single 1 1 + Pi.single 0 1 =
      Pi.single 0 1 + Pi.single 1 1 + Pi.single 1 1 := by abel
  rw [h0, hd 1, hd 2, hd 3]; ring

/-- `uxxConservedFlux` is a conserved vector of the `(3+1)`-D diffusion equation. -/
theorem isHeatConservedVec_uxxConservedFlux : IsHeatConservedVec uxxConservedFlux :=
  isHeatConservedVec_of_totalDiv_mem_heatDiffIdeal <| by
    rw [totalDiv_uxxConservedFlux]
    exact Submodule.neg_mem _ (fullTotalDeriv_mem_heatDiffIdeal
      (fullTotalDeriv_mem_heatDiffIdeal heatJetPoly_mem_heatDiffIdeal 1) 1)

private def noTimeLin (P : MvPolynomial FullJetVar ℝ) : Prop :=
  ∀ β : Fin 4 → ℕ, β 0 ≠ 0 → linCoeff β P = 0

private theorem recOp_zero_pow_decomp (m : ℕ) :
    ∃ R : MvPolynomial FullJetVar ℝ,
      spatialJetToFull (opToJetChar (recOp 0 ^ m)) =
        fullLiftBase (MvPolynomial.X 1 ^ m) * fullJetU0 +
          MvPolynomial.X (FullJetVar.base 0) * R ∧
      noTimeLin (spatialJetToFull (opToJetChar (recOp 0 ^ m))) ∧ noTimeLin R := by
  have hnt_q (Q : JetPoly) : noTimeLin (spatialJetToFull Q) := fun β hβ0 ↦
    linCoeff_eq_zero_of_notMem_vars fun hmem ↦ by
      rcases Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hmem) with ⟨i | α, _, hv⟩
      · exact nomatch hv
      · exact hβ0 (by simpa using (congrFun (FullJetVar.uDeriv.inj hv) 0).symm)
  induction m with
  | zero =>
    refine ⟨0, ?_, hnt_q _, fun _ _ ↦ map_zero _⟩
    rw [pow_zero, ← opApplyJet_one_char, map_one, one_apply_eq_self, spatialJetToFull_inr,
      pow_zero, fullLiftBase_eq, map_one, one_mul, mul_zero, add_zero, fullJetU0_eq]; simp
  | succ m ih =>
    rcases ih with ⟨R, hm, hQm, hRm⟩
    let Qm := spatialJetToFull (opToJetChar (recOp 0 ^ m))
    let R' := MvPolynomial.X (FullJetVar.base 1) * R + 2 • fullTotalDeriv 1 Qm
    refine ⟨R', ?_, hnt_q _, ?_⟩
    · have hstep : opToJetChar (recOp 0 ^ (m + 1)) =
          (2 : ℝ) • (MvPolynomial.X (Sum.inl 0) * totalDeriv 1 (opToJetChar (recOp 0 ^ m))) +
            MvPolynomial.X (Sum.inl 1) * opToJetChar (recOp 0 ^ m) := by
        rw [pow_succ', ← opApplyJet_one_char, opApplyJet_mul, opApplyJet_one_char, recOp_def]
        simp [Fin.succ_zero_eq_one]
      rw [hstep, map_add, map_smul, map_mul, map_mul, spatialJetToFull_inl, spatialJetToFull_inl,
        show (1 : Fin 4) = (0 : Fin 3).succ from rfl, spatialJetToFull_totalDeriv_succ,
        Fin.succ_zero_eq_one]
      change 2 • (MvPolynomial.X (FullJetVar.base 0) * fullTotalDeriv 1 Qm) +
        MvPolynomial.X (FullJetVar.base 1) * spatialJetToFull (opToJetChar (recOp 0 ^ m)) = _
      rw [hm, pow_succ']; dsimp only [R']
      simp only [fullLiftBase_eq, map_mul, MvPolynomial.rename_X, two_smul]; ring
    · intro β hβ0; dsimp only [R']
      rw [map_add, map_nsmul, linCoeff_mul, evalUZero_base, hRm β hβ0, linCoeff_apply,
        MvPolynomial.pderiv_X_of_ne (by simp), map_zero, mul_zero, zero_mul, add_zero, zero_add,
        linCoeff_fullTotalDeriv, hQm β hβ0, map_zero, zero_add]
      split_ifs with hpos
      · have h0' : Function.update β 1 (β 1 - 1) 0 ≠ 0 := by simpa using hβ0
        rw [hQm _ h0', smul_zero]
      · simp

/-- Evaluating `conservedChargeDensity` of `symmConservedFlux (recOp 0 ^ m) 0` along the spatial
axis `(0, s, 0, 0)` yields `s ^ m`. -/
theorem eval_conservedChargeDensity_recOp_zero_pow (m : ℕ) (s : ℝ) :
    MvPolynomial.eval ![0, s, 0, 0]
      (conservedChargeDensity (symmConservedFlux (recOp 0 ^ m) 0)) = s ^ m := by
  obtain ⟨R, hdecomp, _, hntR⟩ := recOp_zero_pow_decomp m
  rw [symmConservedFlux_eq, Matrix.cons_val_zero, hdecomp, map_add,
    conservedChargeDensity_mul_jetU0]
  have htR : conservedChargeDensity (MvPolynomial.X (FullJetVar.base 0) * R) =
      MvPolynomial.X 0 * sliceCharge 0 R := by
    let Q := MvPolynomial.X (FullJetVar.base 0) * R
    let S := uDerivVars Q ∪ uDerivVars R
    rw [conservedChargeDensity, sliceCharge,
      jetLinFunctional_eq_sum _ _ (S := S) Finset.subset_union_left,
      jetLinFunctional_eq_sum _ _ (S := S) Finset.subset_union_right, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    have hlin : linCoeff β Q = MvPolynomial.X 0 * linCoeff β R := by
      dsimp only [Q]
      rw [linCoeff_mul, evalUZero_base, linCoeff_apply _ (MvPolynomial.X _),
        MvPolynomial.pderiv_X_of_ne (by simp), map_zero, zero_mul, add_zero]
    by_cases hβ0 : β 0 = 0
    · simp only [hβ0, pow_zero, one_mul, ↓reduceIte, hlin, negSpatialOp_mul_X_zero]
    · simp only [hβ0, ↓reduceIte, hlin, hntR β hβ0, mul_zero, map_zero]
  rw [htR, map_add, map_pow, map_mul]; simp

/-- Every power `recOp 0 ^ m` (`m : ℕ`) generates a non-trivial conserved vector. -/
theorem not_isTrivialJetFlux_symmConservedFlux_recOp_zero_pow (m : ℕ) :
    ¬ IsTrivialJetFlux (symmConservedFlux (recOp 0 ^ m)) := fun htriv ↦ by
  have hev := eval_conservedChargeDensity_recOp_zero_pow m 1
  rw [conservedChargeDensity_eq_zero_of_isTrivialJetFlux htriv, map_zero, one_pow] at hev
  exact zero_ne_one hev

/-- The infinite hierarchy of conserved vectors `fun m : ℕ ↦ symmConservedFlux (recOp 0 ^ m)` is
`ℝ`-linearly independent in `JetFlux ⧸ trivialJetFluxSubmodule`. -/
theorem linearIndependent_symmConservedFlux_recOp_zero_pow_mod_trivial :
    LinearIndependent ℝ (fun m : ℕ ↦
      Submodule.Quotient.mk (p := trivialJetFluxSubmodule) (symmConservedFlux (recOp 0 ^ m))) := by
  refine LinearIndependent.of_comp conservedChargeQuotLM ?_
  rw [linearIndependent_iff']; intro s c hc m₀ hm₀
  let p : MvPolynomial (Fin 1) ℝ := ∑ m ∈ s, MvPolynomial.C (c m) * MvPolynomial.X 0 ^ m
  have hp0 : p = 0 := MvPolynomial.funext fun y ↦ by
    have hev := congrArg (MvPolynomial.eval ![0, y 0, 0, 0]) hc
    simp only [map_sum, Function.comp_apply, conservedChargeQuotLM_mk, MvPolynomial.smul_eval,
      eval_conservedChargeDensity_recOp_zero_pow, map_zero] at hev
    simpa [p] using hev
  have hcoeff := congrArg (fun q : MvPolynomial (Fin 1) ℝ ↦ q.coeff (Finsupp.single 0 m₀)) hp0
  rw [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, MvPolynomial.coeff_sum] at hcoeff
  have hterm (m : ℕ) : (MvPolynomial.C (c m) * MvPolynomial.X (0 : Fin 1) ^ m).coeff
      (Finsupp.single (0 : Fin 1) m₀) = if m = m₀ then c m else 0 := by
    rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
    have hinj : Finsupp.single (0 : Fin 1) m = Finsupp.single (0 : Fin 1) m₀ ↔ m = m₀ :=
      ⟨fun h ↦ by simpa using congrArg (fun f : Fin 1 →₀ ℕ ↦ f 0) h, fun h ↦ by rw [h]⟩
    simp only [hinj]; split_ifs <;> simp
  simp_rw [hterm] at hcoeff; simpa [hm₀] using hcoeff

end

end Papers.arxiv_1712_02117
