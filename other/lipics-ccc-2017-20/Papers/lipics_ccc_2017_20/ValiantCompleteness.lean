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

public import Papers.lipics_ccc_2017_20.ValiantTreeBijection

import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Sum
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reverse Inclusion of Valiant's Characterization (`VNP ⊆ VNP_e`)

This module completes Theorem 4.1 (`VNPe F = VNP F` over every field `F`, including
characteristic `2`) from Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017,
doi:10.4230/LIPIcs.CCC.2017.20) on standard Lean axioms, by expressing any polynomial computed by
a polynomial-size, polynomially degree-bounded arithmetic circuit as a polynomial-size Boolean sum
of a polynomial-size arithmetic formula using the pre-order binary parse-tree bijection from
`ValiantTreeBijection`.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

section ParseTreeFormula

private def iffFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) : AlgebraicFormula F σ :=
  (impFormula a b).mul (impFormula b a)

private lemma leafSize_iffFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) :
    (iffFormula a b).leafSize = (2 + (a.leafSize + (2 + b.leafSize))) +
      (2 + (b.leafSize + (2 + a.leafSize))) := by
  change ((subOneFormula (a.mul (subOneFormula b))).mul
    (subOneFormula (b.mul (subOneFormula a)))).leafSize = _
  rw [AlgebraicFormula.leafSize_mul, leafSize_subOneFormula, AlgebraicFormula.leafSize_mul,
    leafSize_subOneFormula, leafSize_subOneFormula, AlgebraicFormula.leafSize_mul,
    leafSize_subOneFormula]

private lemma aeval_subOneFormula {F : Type*} [CommRing F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) (a : AlgebraicFormula F (Fin n ⊕ TreeBit M W D S))
    (P : Prop) [Decidable P]
    (ha : MvPolynomial.aeval (evalBoolTreeBit (F := F) b) a.toMvPolynomial =
      if P then 1 else 0) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b) (subOneFormula a).toMvPolynomial =
      if ¬ P then 1 else 0 := by
  rw [toMvPolynomial_subOneFormula, map_sub, map_one, ha]
  by_cases hP : P <;> simp [hP]

private lemma aeval_impFormula {F : Type*} [CommRing F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) (a c : AlgebraicFormula F (Fin n ⊕ TreeBit M W D S))
    (P Q : Prop) [Decidable P] [Decidable Q]
    (ha : MvPolynomial.aeval (evalBoolTreeBit (F := F) b) a.toMvPolynomial =
      if P then 1 else 0)
    (hc : P → MvPolynomial.aeval (evalBoolTreeBit (F := F) b) c.toMvPolynomial =
      if Q then 1 else 0) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b) (impFormula a c).toMvPolynomial =
      if (P → Q) then 1 else 0 := by
  rw [toMvPolynomial_impFormula, map_sub, map_one, map_mul, map_sub, map_one, ha]
  by_cases hP : P
  · simp only [hP, ↓reduceIte, one_mul, hc hP]
    by_cases hQ : Q <;> simp [hQ]
  · simp [hP]

private lemma aeval_impNotFormula {F : Type*} [CommRing F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) (a c : AlgebraicFormula F (Fin n ⊕ TreeBit M W D S))
    (P Q : Prop) [Decidable P] [Decidable Q]
    (ha : MvPolynomial.aeval (evalBoolTreeBit (F := F) b) a.toMvPolynomial =
      if P then 1 else 0)
    (hc : MvPolynomial.aeval (evalBoolTreeBit (F := F) b) c.toMvPolynomial =
      if Q then 1 else 0) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b) (impNotFormula a c).toMvPolynomial =
      if (P → ¬ Q) then 1 else 0 := by
  rw [toMvPolynomial_impNotFormula, map_sub, map_one, map_mul, ha, hc]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma aeval_iffFormula {F : Type*} [CommRing F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) (a c : AlgebraicFormula F (Fin n ⊕ TreeBit M W D S))
    (P Q : Prop) [Decidable P] [Decidable Q]
    (ha : MvPolynomial.aeval (evalBoolTreeBit (F := F) b) a.toMvPolynomial =
      if P then 1 else 0)
    (hc : MvPolynomial.aeval (evalBoolTreeBit (F := F) b) c.toMvPolynomial =
      if Q then 1 else 0) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b) (iffFormula a c).toMvPolynomial =
      if (P ↔ Q) then 1 else 0 := by
  rw [iffFormula, AlgebraicFormula.toMvPolynomial_mul, map_mul,
    aeval_impFormula b a c P Q ha (fun _ ↦ hc),
    aeval_impFormula b c a Q P hc (fun _ ↦ ha)]
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma ite_mul_ite_one_zero {R : Type*} [MulZeroOneClass R]
    (P Q : Prop) [Decidable P] [Decidable Q] :
    (if P then (1 : R) else 0) * (if Q then (1 : R) else 0) = if P ∧ Q then 1 else 0 := by
  by_cases hP : P <;> by_cases hQ : Q
  · rw [ite_eq_left hP, ite_eq_left hQ, ite_eq_left ⟨hP, hQ⟩, one_mul]
  · rw [ite_eq_left hP, ite_eq_right hQ, ite_eq_right fun h ↦ hQ h.2, mul_zero]
  · rw [ite_eq_right hP, ite_eq_left hQ, ite_eq_right fun h ↦ hP h.1, zero_mul]
  · rw [ite_eq_right hP, ite_eq_right hQ, ite_eq_right fun h ↦ hP h.1, zero_mul]

private noncomputable def validTreePosFormula {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W)
    (hD : 1 < D) (hM : 2 * D ≤ M) (p : Fin M) :
    AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
  let v : TreeBit M W D s → AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) := fun t ↦ .var (.inr t)
  let p0 : Fin M := ⟨0, by omega⟩
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, hD⟩
  let uHat := sumFintypeFormula fun d₀ : Fin D ↦
    if p.val < 2 * d₀.val - 1 then v (.deg p0 d₀) else .const 0
  let cUsedIff := iffFormula (v (.used p)) uHat
  let cUnusedW := prodFintypeFormula fun w : Fin W ↦ impFormula (v (.wire p w)) (v (.used p))
  let cUnusedD := prodFintypeFormula fun d : Fin D ↦ impFormula (v (.deg p d)) (v (.used p))
  let cUnusedM := prodFintypeFormula fun gd : Fin s × Fin D ↦
    impFormula (v (.mul p gd.1 gd.2)) (v (.used p))
  let cWireUniq := impFormula (v (.used p)) (exactOneFormula fun w : Fin W ↦ v (.wire p w))
  let cDegUniq := impFormula (v (.used p)) (exactOneFormula fun d : Fin D ↦ v (.deg p d))
  let cDegPos := subOneFormula (v (.deg p d0))
  let cLeafNoMul := prodFintypeFormula fun gd : Fin s × Fin D ↦
    impNotFormula (v (.deg p d1)) (v (.mul p gd.1 gd.2))
  let cNodeMul := prodFintypeFormula fun d : Fin D ↦
    if 2 ≤ d.val then
      impFormula (v (.deg p d))
        (exactOneFormula (fun idx : Fin (s * D) ↦
          let gd := finProdFinEquiv.symm idx
          v (.mul p gd.1 gd.2)))
    else .const 1
  let cChildren := prodFintypeFormula fun d : Fin D ↦
    if _hd : 2 ≤ d.val then
      prodFintypeFormula fun gd : Fin s × Fin D ↦
        if _hsub : 1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M then
          let pL : Fin M := ⟨p.val + 1, by omega⟩
          let pR : Fin M := ⟨p.val + 2 * gd.2.val, by omega⟩
          let d2 : Fin D := ⟨d.val - gd.2.val, by omega⟩
          let cond := (v (.deg p d)).mul (v (.mul p gd.1 gd.2))
          prodFinFormula ![
            impFormula cond (v (.used pL)),
            impFormula cond (v (.wire pL (mulWire gd.1).1)),
            impFormula cond (v (.deg pL gd.2)),
            impFormula cond (v (.used pR)),
            impFormula cond (v (.wire pR (mulWire gd.1).2)),
            impFormula cond (v (.deg pR d2))
          ]
        else
          impNotFormula (v (.deg p d)) (v (.mul p gd.1 gd.2))
    else .const 1
  prodFinFormula ![cUsedIff, cUnusedW, cUnusedD, cUnusedM, cWireUniq, cDegUniq, cDegPos,
    cLeafNoMul, cNodeMul, cChildren]

private noncomputable def validTreeFormula {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W) (rootWire : Fin W)
    (hD : 1 < D) (hM : 2 * D ≤ M) :
    AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
  let v : TreeBit M W D s → AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) := fun t ↦ .var (.inr t)
  let p0 : Fin M := ⟨0, by omega⟩
  let d0 : Fin D := ⟨0, by omega⟩
  let degUniq0 := exactOneFormula (fun d : Fin D ↦ v (.deg p0 d))
  let base := prodFinFormula ![v (.used p0), v (.wire p0 rootWire), subOneFormula (v (.deg p0 d0)),
    degUniq0]
  let perPos := prodFintypeFormula (validTreePosFormula M W D s mulWire hD hM)
  base.mul perPos

private abbrev validTreePosProp (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W)
    (hD : 1 < D) (hM : 2 * D ≤ M) (b : TreeBit M W D s → Bool) (p : Fin M) : Prop :=
  let p0 : Fin M := ⟨0, by omega⟩
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, hD⟩
  (b (.used p) = true ↔ ∃ d₀ : Fin D, b (.deg p0 d₀) = true ∧ p.val < 2 * d₀.val - 1) ∧
  (∀ w, b (.wire p w) = true → b (.used p) = true) ∧
  (∀ d, b (.deg p d) = true → b (.used p) = true) ∧
  (∀ g d₁, b (.mul p g d₁) = true → b (.used p) = true) ∧
  (b (.used p) = true → ∃! w, b (.wire p w) = true) ∧
  (b (.used p) = true → ∃! d, b (.deg p d) = true) ∧
  (b (.deg p d0) = false) ∧
  (b (.deg p d1) = true → ∀ g d₁, b (.mul p g d₁) = false) ∧
  (∀ d : Fin D, 2 ≤ d.val → b (.deg p d) = true →
    ∃! gd : Fin s × Fin D, b (.mul p gd.1 gd.2) = true) ∧
  (∀ d : Fin D, 2 ≤ d.val → ∀ g : Fin s, ∀ d₁ : Fin D,
    b (.deg p d) = true → b (.mul p g d₁) = true →
    1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
      ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M) (hd2 : d.val - d₁.val < D),
        b (.used ⟨p.val + 1, hL⟩) = true ∧
        b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
        b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
        b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
        b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
        b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2⟩) = true)

private lemma aeval_validTreePosFormula {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W)
    (hD : 1 < D) (hM : 2 * D ≤ M) (b : TreeBit M W D s → Bool)
    (hd0_uniq : ∃! d : Fin D, b (.deg ⟨0, by omega⟩ d) = true) (p : Fin M)
    [Decidable (validTreePosProp M W D s mulWire hD hM b p)] :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b)
        (validTreePosFormula (F := F) (n := n) M W D s mulWire hD hM p).toMvPolynomial =
      if validTreePosProp M W D s mulWire hD hM b p then 1 else 0 := by
  classical
  let p0 : Fin M := ⟨0, by omega⟩
  let d0 : Fin D := ⟨0, by omega⟩
  let d1 : Fin D := ⟨1, hD⟩
  let ev : MvPolynomial (Fin n ⊕ TreeBit M W D s) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
  have hev_var : ∀ t : TreeBit M W D s,
      ev (AlgebraicFormula.var (Sum.inr t) : AlgebraicFormula F _).toMvPolynomial =
        if b t = true then 1 else 0 := fun t ↦ by
    simpa [ev] using evalBoolTreeBit_var (F := F) b t
  change ev (validTreePosFormula (F := F) (n := n) M W D s mulWire hD hM p).toMvPolynomial = _
  rw [validTreePosFormula, toMvPolynomial_prodFinFormula, map_prod]
  have huHat : ev (sumFintypeFormula fun d₀ : Fin D ↦
        if p.val < 2 * d₀.val - 1 then .var (.inr (.deg p0 d₀)) else .const 0).toMvPolynomial =
      if (∃ d₀ : Fin D, b (.deg p0 d₀) = true ∧ p.val < 2 * d₀.val - 1) then 1 else 0 := by
    rw [toMvPolynomial_sumFintypeFormula, map_sum]
    obtain ⟨d₀_u, hd₀_u, hd₀_uniq⟩ := hd0_uniq
    have hsum : (∑ x : Fin D, ev (if p.val < 2 * x.val - 1 then
          (AlgebraicFormula.var (Sum.inr (.deg p0 x)) : AlgebraicFormula F _).toMvPolynomial
        else (AlgebraicFormula.const 0).toMvPolynomial)) =
        if p.val < 2 * d₀_u.val - 1 then 1 else 0 := by
      rw [Finset.sum_eq_single d₀_u]
      · split_ifs with hlt
        · have hd₀_u' : b (.deg p0 d₀_u) = true := hd₀_u
          rw [hev_var (.deg p0 d₀_u)]; simp [hd₀_u']
        · simp
      · intro x _ hx
        split_ifs with hlt
        · have hxf : b (.deg p0 x) = false :=
            Bool.eq_false_iff.mpr fun h ↦ hx (hd₀_uniq x h)
          rw [hev_var (.deg p0 x)]; simp [hxf]
        · simp
      · intro h; exact absurd (Finset.mem_univ d₀_u) h
    have hsum' : (∑ x : Fin D, ev (if p.val < 2 * x.val - 1 then
          (AlgebraicFormula.var (Sum.inr (.deg p0 x)) : AlgebraicFormula F _)
        else .const 0).toMvPolynomial) = if p.val < 2 * d₀_u.val - 1 then 1 else 0 := by
      convert hsum using 2 with x
      split_ifs <;> rfl
    rw [hsum']
    by_cases hlt : p.val < 2 * d₀_u.val - 1
    · have hex : ∃ d₀ : Fin D, b (.deg p0 d₀) = true ∧ p.val < 2 * d₀.val - 1 :=
        ⟨d₀_u, hd₀_u, hlt⟩
      simp [hlt, hex]
    · have hex : ¬ ∃ d₀ : Fin D, b (.deg p0 d₀) = true ∧ p.val < 2 * d₀.val - 1 := by
        rintro ⟨x, hx, hxt⟩; have := hd₀_uniq x hx; subst this; exact hlt hxt
      simp [hlt, hex]
  have hc1 : ev (iffFormula (.var (.inr (.used p))) (sumFintypeFormula fun d₀ : Fin D ↦
        if p.val < 2 * d₀.val - 1 then .var (.inr (.deg p0 d₀)) else .const 0)).toMvPolynomial =
      if (b (.used p) = true ↔ ∃ d₀ : Fin D, b (.deg p0 d₀) = true ∧ p.val < 2 * d₀.val - 1)
      then 1 else 0 :=
    aeval_iffFormula b _ _ _ _ (hev_var (.used p)) huHat
  have hc2 : ev (prodFintypeFormula fun w : Fin W ↦
        impFormula (.var (.inr (.wire p w))) (.var (.inr (.used p)))).toMvPolynomial =
      if (∀ w, b (.wire p w) = true → b (.used p) = true) then 1 else 0 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hterm : ∀ w : Fin W,
        ev (impFormula (.var (.inr (.wire p w))) (.var (.inr (.used p)))).toMvPolynomial =
          if (b (.wire p w) = true → b (.used p) = true) then 1 else 0 := fun w ↦
      aeval_impFormula b _ _ _ _ (hev_var (.wire p w)) (fun _ ↦ hev_var (.used p))
    simp_rw [hterm]
    by_cases h : ∀ w, b (.wire p w) = true → b (.used p) = true
    · rw [ite_eq_left h]; exact Finset.prod_eq_one fun w _ ↦ ite_eq_left (h w)
    · rw [ite_eq_right h]; push Not at h; obtain ⟨w, hw1, hw2⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ w) (ite_eq_right fun f ↦ hw2 (f hw1))
  have hc3 : ev (prodFintypeFormula fun d : Fin D ↦
        impFormula (.var (.inr (.deg p d))) (.var (.inr (.used p)))).toMvPolynomial =
      if (∀ d, b (.deg p d) = true → b (.used p) = true) then 1 else 0 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hterm : ∀ d : Fin D,
        ev (impFormula (.var (.inr (.deg p d))) (.var (.inr (.used p)))).toMvPolynomial =
          if (b (.deg p d) = true → b (.used p) = true) then 1 else 0 := fun d ↦
      aeval_impFormula b _ _ _ _ (hev_var (.deg p d)) (fun _ ↦ hev_var (.used p))
    simp_rw [hterm]
    by_cases h : ∀ d, b (.deg p d) = true → b (.used p) = true
    · rw [ite_eq_left h]; exact Finset.prod_eq_one fun d _ ↦ ite_eq_left (h d)
    · rw [ite_eq_right h]; push Not at h; obtain ⟨d, hd1, hd2⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ d) (ite_eq_right fun f ↦ hd2 (f hd1))
  have hc4 : ev (prodFintypeFormula fun gd : Fin s × Fin D ↦
        impFormula (.var (.inr (.mul p gd.1 gd.2))) (.var (.inr (.used p)))).toMvPolynomial =
      if (∀ g d₁, b (.mul p g d₁) = true → b (.used p) = true) then 1 else 0 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hterm : ∀ gd : Fin s × Fin D,
        ev (impFormula (.var (.inr (.mul p gd.1 gd.2))) (.var (.inr (.used p)))).toMvPolynomial =
          if (b (.mul p gd.1 gd.2) = true → b (.used p) = true) then 1 else 0 := fun gd ↦
      aeval_impFormula b _ _ _ _ (hev_var (.mul p gd.1 gd.2)) (fun _ ↦ hev_var (.used p))
    simp_rw [hterm]
    by_cases h : ∀ g d₁, b (.mul p g d₁) = true → b (.used p) = true
    · rw [ite_eq_left h]; exact Finset.prod_eq_one fun gd _ ↦ ite_eq_left (h gd.1 gd.2)
    · rw [ite_eq_right h]; push Not at h; obtain ⟨g, d₁, hm1, hm2⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ (g, d₁)) (ite_eq_right fun f ↦ hm2 (f hm1))
  have hc5 : ev (impFormula (.var (.inr (.used p)))
        (exactOneFormula fun w : Fin W ↦ .var (.inr (.wire p w)))).toMvPolynomial =
      if (b (.used p) = true → ∃! w, b (.wire p w) = true) then 1 else 0 :=
    aeval_impFormula b _ _ _ _ (hev_var (.used p)) fun _ ↦
      aeval_exactOneFormula b _ (fun w ↦ b (.wire p w)) (fun w ↦ hev_var _)
  have hc6 : ev (impFormula (.var (.inr (.used p)))
        (exactOneFormula fun d : Fin D ↦ .var (.inr (.deg p d)))).toMvPolynomial =
      if (b (.used p) = true → ∃! d, b (.deg p d) = true) then 1 else 0 :=
    aeval_impFormula b _ _ _ _ (hev_var (.used p)) fun _ ↦
      aeval_exactOneFormula b _ (fun d ↦ b (.deg p d)) (fun d ↦ hev_var _)
  have hc7 : ev (subOneFormula (.var (.inr (.deg p d0)))).toMvPolynomial =
      if b (.deg p d0) = false then 1 else 0 := by
    rw [aeval_subOneFormula b _ (b (.deg p d0) = true) (hev_var _)]
    cases b (.deg p d0) <;> simp
  have hc8 : ev (prodFintypeFormula fun gd : Fin s × Fin D ↦
        impNotFormula (.var (.inr (.deg p d1)))
          (.var (.inr (.mul p gd.1 gd.2)))).toMvPolynomial =
      if (b (.deg p d1) = true → ∀ g d₁, b (.mul p g d₁) = false) then 1 else 0 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hterm : ∀ gd : Fin s × Fin D,
        ev (impNotFormula (.var (.inr (.deg p d1)))
            (.var (.inr (.mul p gd.1 gd.2)))).toMvPolynomial =
          if (b (.deg p d1) = true → ¬ b (.mul p gd.1 gd.2) = true) then 1 else 0 := fun gd ↦
      aeval_impNotFormula b _ _ _ _ (hev_var (.deg p d1)) (hev_var (.mul p gd.1 gd.2))
    simp_rw [hterm]
    by_cases h : b (.deg p d1) = true → ∀ g d₁, b (.mul p g d₁) = false
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun gd _ ↦
        ite_eq_left fun hd1 hmt ↦ by simp [h hd1 gd.1 gd.2] at hmt
    · rw [ite_eq_right h]; push Not at h; obtain ⟨hd1, g, d₁, hmul⟩ := h
      have hmt : b (.mul p g d₁) = true := Bool.eq_true_of_not_eq_false hmul
      exact Finset.prod_eq_zero (Finset.mem_univ (g, d₁)) (ite_eq_right fun f ↦ f hd1 hmt)
  have hc9 : ev (prodFintypeFormula fun d : Fin D ↦
        if 2 ≤ d.val then
          impFormula (.var (.inr (.deg p d)))
            (exactOneFormula (fun idx : Fin (s * D) ↦
              let gd := finProdFinEquiv.symm idx
              .var (.inr (.mul p gd.1 gd.2))))
        else .const 1).toMvPolynomial =
      if (∀ d : Fin D, 2 ≤ d.val → b (.deg p d) = true →
        ∃! gd : Fin s × Fin D, b (.mul p gd.1 gd.2) = true) then 1 else 0 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hterm : ∀ d : Fin D,
        ev (if 2 ≤ d.val then
            impFormula (.var (.inr (.deg p d)))
              (exactOneFormula (fun idx : Fin (s * D) ↦
                let gd := finProdFinEquiv.symm idx
                .var (.inr (.mul p gd.1 gd.2))))
          else .const 1).toMvPolynomial =
        if (2 ≤ d.val → b (.deg p d) = true →
          ∃! gd : Fin s × Fin D, b (.mul p gd.1 gd.2) = true) then 1 else 0 := by
      intro d
      by_cases hd2 : 2 ≤ d.val
      · simp only [hd2, ↓reduceIte]
        have hex_iff : (∃! idx : Fin (s * D), b (.mul p (finProdFinEquiv.symm idx).1
            (finProdFinEquiv.symm idx).2) = true) ↔
            (∃! gd : Fin s × Fin D, b (.mul p gd.1 gd.2) = true) := by
          constructor
          · rintro ⟨idx, hidx, huniq⟩
            refine ⟨finProdFinEquiv.symm idx, hidx, fun gd hgd ↦ ?_⟩
            have := huniq (finProdFinEquiv gd) (by simpa only [Equiv.symm_apply_apply] using hgd)
            simpa only [Equiv.symm_apply_apply] using congrArg finProdFinEquiv.symm this
          · rintro ⟨gd, hgd, huniq⟩
            refine ⟨finProdFinEquiv gd, by simpa only [Equiv.symm_apply_apply] using hgd,
              fun idx hidx ↦ ?_⟩
            have := huniq (finProdFinEquiv.symm idx) hidx
            simpa only [Equiv.apply_symm_apply] using congrArg finProdFinEquiv this
        have hex1 := aeval_exactOneFormula b
          (fun idx : Fin (s * D) ↦ (AlgebraicFormula.var
            (Sum.inr (.mul p (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)) :
            AlgebraicFormula F _))
          (fun idx ↦ b (.mul p (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2))
          (fun idx ↦ hev_var _)
        rw [aeval_impFormula b _ _ (b (.deg p d) = true) _ (hev_var _) (fun _ ↦ hex1)]
        by_cases hdg : b (.deg p d) = true
        · simp only [hdg, true_imp_iff]; rw [hex_iff]
        · simp [hdg]
      · simp [hd2]
    simp_rw [hterm]
    by_cases h : ∀ d : Fin D, 2 ≤ d.val → b (.deg p d) = true →
        ∃! gd : Fin s × Fin D, b (.mul p gd.1 gd.2) = true
    · rw [ite_eq_left h]; exact Finset.prod_eq_one fun d _ ↦ ite_eq_left (h d)
    · rw [ite_eq_right h]; push Not at h; obtain ⟨d, hd2, hdg, hno⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ d) (ite_eq_right fun f ↦ hno (f hd2 hdg))
  have hc10 : ev (prodFintypeFormula fun d : Fin D ↦
        if _hd : 2 ≤ d.val then
          prodFintypeFormula fun gd : Fin s × Fin D ↦
            if _hsub : 1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M then
              let pL : Fin M := ⟨p.val + 1, by omega⟩
              let pR : Fin M := ⟨p.val + 2 * gd.2.val, by omega⟩
              let d2 : Fin D := ⟨d.val - gd.2.val, by omega⟩
              let cond := (AlgebraicFormula.var (Sum.inr (.deg p d)) : AlgebraicFormula F _).mul
                (.var (.inr (.mul p gd.1 gd.2)))
              prodFinFormula ![
                impFormula cond (.var (.inr (.used pL))),
                impFormula cond (.var (.inr (.wire pL (mulWire gd.1).1))),
                impFormula cond (.var (.inr (.deg pL gd.2))),
                impFormula cond (.var (.inr (.used pR))),
                impFormula cond (.var (.inr (.wire pR (mulWire gd.1).2))),
                impFormula cond (.var (.inr (.deg pR d2)))
              ]
            else impNotFormula (.var (.inr (.deg p d))) (.var (.inr (.mul p gd.1 gd.2)))
        else .const 1).toMvPolynomial =
      if (∀ d : Fin D, 2 ≤ d.val → ∀ g : Fin s, ∀ d₁ : Fin D,
          b (.deg p d) = true → b (.mul p g d₁) = true →
          1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
            ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M) (hd2 : d.val - d₁.val < D),
              b (.used ⟨p.val + 1, hL⟩) = true ∧
              b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
              b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
              b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
              b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
              b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2⟩) =
                true) then 1 else 0 := by
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hd_term : ∀ d : Fin D,
        ev (if _hd : 2 ≤ d.val then
            prodFintypeFormula fun gd : Fin s × Fin D ↦
              if _hsub : 1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M then
                let pL : Fin M := ⟨p.val + 1, by omega⟩
                let pR : Fin M := ⟨p.val + 2 * gd.2.val, by omega⟩
                let d2 : Fin D := ⟨d.val - gd.2.val, by omega⟩
                let cond :=
                  (AlgebraicFormula.var (Sum.inr (.deg p d)) : AlgebraicFormula F _).mul
                    (.var (.inr (.mul p gd.1 gd.2)))
                prodFinFormula ![
                  impFormula cond (.var (.inr (.used pL))),
                  impFormula cond (.var (.inr (.wire pL (mulWire gd.1).1))),
                  impFormula cond (.var (.inr (.deg pL gd.2))),
                  impFormula cond (.var (.inr (.used pR))),
                  impFormula cond (.var (.inr (.wire pR (mulWire gd.1).2))),
                  impFormula cond (.var (.inr (.deg pR d2)))
                ]
              else impNotFormula (.var (.inr (.deg p d))) (.var (.inr (.mul p gd.1 gd.2)))
          else .const 1).toMvPolynomial =
        if (2 ≤ d.val → ∀ g : Fin s, ∀ d₁ : Fin D,
            b (.deg p d) = true → b (.mul p g d₁) = true →
            1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
              ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M) (hd2 : d.val - d₁.val < D),
                b (.used ⟨p.val + 1, hL⟩) = true ∧
                b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
                b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
                b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
                b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
                b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2⟩) =
                  true) then 1 else 0 := by
      intro d
      by_cases hd2 : 2 ≤ d.val
      · rw [dite_eq_left hd2]
        rw [toMvPolynomial_prodFintypeFormula, map_prod]
        have hgd_term : ∀ gd : Fin s × Fin D,
            ev (if _hsub : 1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M then
                let pL : Fin M := ⟨p.val + 1, by omega⟩
                let pR : Fin M := ⟨p.val + 2 * gd.2.val, by omega⟩
                let d2 : Fin D := ⟨d.val - gd.2.val, by omega⟩
                let cond :=
                  (AlgebraicFormula.var (Sum.inr (.deg p d)) : AlgebraicFormula F _).mul
                    (.var (.inr (.mul p gd.1 gd.2)))
                prodFinFormula ![
                  impFormula cond (.var (.inr (.used pL))),
                  impFormula cond (.var (.inr (.wire pL (mulWire gd.1).1))),
                  impFormula cond (.var (.inr (.deg pL gd.2))),
                  impFormula cond (.var (.inr (.used pR))),
                  impFormula cond (.var (.inr (.wire pR (mulWire gd.1).2))),
                  impFormula cond (.var (.inr (.deg pR d2)))
                ]
              else impNotFormula (.var (.inr (.deg p d)))
                (.var (.inr (.mul p gd.1 gd.2)))).toMvPolynomial =
            if (b (.deg p d) = true → b (.mul p gd.1 gd.2) = true →
              1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
                ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * gd.2.val < M)
                  (hd2' : d.val - gd.2.val < D),
                  b (.used ⟨p.val + 1, hL⟩) = true ∧
                  b (.wire ⟨p.val + 1, hL⟩ (mulWire gd.1).1) = true ∧
                  b (.deg ⟨p.val + 1, hL⟩ gd.2) = true ∧
                  b (.used ⟨p.val + 2 * gd.2.val, hR⟩) = true ∧
                  b (.wire ⟨p.val + 2 * gd.2.val, hR⟩ (mulWire gd.1).2) = true ∧
                  b (.deg ⟨p.val + 2 * gd.2.val, hR⟩ ⟨d.val - gd.2.val, hd2'⟩) =
                    true) then 1 else 0 := by
          intro gd
          by_cases hsub : 1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M
          · rw [dite_eq_left hsub]
            rw [toMvPolynomial_prodFinFormula, map_prod]
            have hcond : ev
                ((AlgebraicFormula.var (Sum.inr (.deg p d)) : AlgebraicFormula F _).mul
                  (.var (.inr (.mul p gd.1 gd.2)))).toMvPolynomial =
                if (b (.deg p d) = true ∧ b (.mul p gd.1 gd.2) = true) then 1 else 0 := by
              rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var, hev_var]
              by_cases h1 : b (.deg p d) = true <;> by_cases h2 : b (.mul p gd.1 gd.2) = true <;>
                simp [h1, h2]
            have hL : p.val + 1 < M := by omega
            have hR : p.val + 2 * gd.2.val < M := by omega
            have hd2' : d.val - gd.2.val < D := by omega
            simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
              Matrix.cons_val_succ, mul_one]
            rw [aeval_impFormula b _ _ _ _ hcond (fun _ ↦ hev_var _),
              aeval_impFormula b _ _ _ _ hcond (fun _ ↦ hev_var _),
              aeval_impFormula b _ _ _ _ hcond (fun _ ↦ hev_var _),
              aeval_impFormula b _ _ _ _ hcond (fun _ ↦ hev_var _),
              aeval_impFormula b _ _ _ _ hcond (fun _ ↦ hev_var _),
              aeval_impFormula b _ _ _ _ hcond (fun _ ↦ hev_var _)]
            by_cases hdeg : b (.deg p d) = true
            · by_cases hmul : b (.mul p gd.1 gd.2) = true
              · simp only [hdeg, hmul, true_and, true_imp_iff, ite_mul_ite_one_zero]
                refine ite_congr (propext ⟨fun h ↦ ⟨hsub.1, hsub.2.1, hsub.2.2, fun _ _ _ ↦ h⟩,
                  fun h ↦ h.2.2.2 hL hR hd2'⟩) (fun _ ↦ rfl) (fun _ ↦ rfl)
              · simp [hdeg, hmul]
            · simp [hdeg]
          · rw [dite_eq_right hsub]
            rw [aeval_impNotFormula b _ _ (b (.deg p d) = true) (b (.mul p gd.1 gd.2) = true)
              (hev_var _) (hev_var _)]
            by_cases hdeg : b (.deg p d) = true
            · by_cases hmul : b (.mul p gd.1 gd.2) = true
              · rw [ite_eq_right (fun f ↦ f hdeg hmul)]
                exact (ite_eq_right fun f ↦ hsub ⟨(f hdeg hmul).1, (f hdeg hmul).2.1,
                  (f hdeg hmul).2.2.1⟩).symm
              · simp [hdeg, hmul]
            · simp [hdeg]
        simp_rw [hgd_term]
        by_cases h : ∀ g : Fin s, ∀ d₁ : Fin D,
            b (.deg p d) = true → b (.mul p g d₁) = true →
            1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
              ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M) (hd2' : d.val - d₁.val < D),
                b (.used ⟨p.val + 1, hL⟩) = true ∧
                b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
                b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
                b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
                b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
                b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2'⟩) = true
        · rw [ite_eq_left (fun _ ↦ h)]
          exact Finset.prod_eq_one fun gd _ ↦ ite_eq_left (h gd.1 gd.2)
        · have hf : ¬ (2 ≤ d.val → ∀ g : Fin s, ∀ d₁ : Fin D,
              b (.deg p d) = true → b (.mul p g d₁) = true →
              1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
                ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M)
                  (hd2' : d.val - d₁.val < D),
                  b (.used ⟨p.val + 1, hL⟩) = true ∧
                  b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
                  b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
                  b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
                  b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
                  b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2'⟩) = true) :=
            fun f ↦ h (f hd2)
          rw [ite_eq_right hf]
          rw [not_forall] at h; obtain ⟨g, hg⟩ := h
          rw [not_forall] at hg; obtain ⟨d₁, hd₁⟩ := hg
          rw [not_imp] at hd₁; obtain ⟨hdeg, hd₁⟩ := hd₁
          rw [not_imp] at hd₁; obtain ⟨hmul, hnot⟩ := hd₁
          exact Finset.prod_eq_zero (Finset.mem_univ (g, d₁))
            (ite_eq_right fun f ↦ hnot (f hdeg hmul))
      · simp [hd2]
    simp_rw [hd_term]
    by_cases h : ∀ d : Fin D, 2 ≤ d.val → ∀ g : Fin s, ∀ d₁ : Fin D,
        b (.deg p d) = true → b (.mul p g d₁) = true →
        1 ≤ d₁.val ∧ d₁.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M ∧
          ∀ (hL : p.val + 1 < M) (hR : p.val + 2 * d₁.val < M) (hd2 : d.val - d₁.val < D),
            b (.used ⟨p.val + 1, hL⟩) = true ∧
            b (.wire ⟨p.val + 1, hL⟩ (mulWire g).1) = true ∧
            b (.deg ⟨p.val + 1, hL⟩ d₁) = true ∧
            b (.used ⟨p.val + 2 * d₁.val, hR⟩) = true ∧
            b (.wire ⟨p.val + 2 * d₁.val, hR⟩ (mulWire g).2) = true ∧
            b (.deg ⟨p.val + 2 * d₁.val, hR⟩ ⟨d.val - d₁.val, hd2⟩) = true
    · rw [ite_eq_left h]
      exact Finset.prod_eq_one fun d _ ↦ ite_eq_left (h d)
    · rw [ite_eq_right h]
      rw [not_forall] at h; obtain ⟨d, hd⟩ := h
      rw [not_imp] at hd; obtain ⟨hd2, hd⟩ := hd
      rw [not_forall] at hd; obtain ⟨g, hg⟩ := hd
      rw [not_forall] at hg; obtain ⟨d₁, hd₁⟩ := hg
      rw [not_imp] at hd₁; obtain ⟨hdeg, hd₁⟩ := hd₁
      rw [not_imp] at hd₁; obtain ⟨hmul, hnot⟩ := hd₁
      exact Finset.prod_eq_zero (Finset.mem_univ d)
        (ite_eq_right fun f ↦ hnot (f hd2 g d₁ hdeg hmul))
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
    Matrix.cons_val_succ, mul_one]
  rw [hc1, hc2, hc3, hc4, hc5, hc6, hc7, hc8, hc9, hc10]
  simp only [ite_mul_ite_one_zero]
  exact ite_congr rfl (fun _ ↦ rfl) (fun _ ↦ rfl)

private lemma aeval_validTreeFormula {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W) (rootWire : Fin W)
    (hD : 1 < D) (hM : 2 * D ≤ M) (b : TreeBit M W D s → Bool)
    [Decidable (ValidTree M W D s mulWire rootWire hD hM b)] :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b)
        (validTreeFormula (F := F) (n := n) M W D s mulWire rootWire hD hM).toMvPolynomial =
      if ValidTree M W D s mulWire rootWire hD hM b then 1 else 0 := by
  classical
  let ev : MvPolynomial (Fin n ⊕ TreeBit M W D s) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
  let p0 : Fin M := ⟨0, by omega⟩
  let d0 : Fin D := ⟨0, by omega⟩
  have hev_var : ∀ t : TreeBit M W D s,
      ev (AlgebraicFormula.var (Sum.inr t) : AlgebraicFormula F _).toMvPolynomial =
        if b t = true then 1 else 0 := fun t ↦ by
    simpa [ev] using evalBoolTreeBit_var (F := F) b t
  have hdeg0 : ev (exactOneFormula (fun d : Fin D ↦
        (AlgebraicFormula.var (Sum.inr (.deg p0 d)) : AlgebraicFormula F _))).toMvPolynomial =
      if (∃! d : Fin D, b (.deg p0 d) = true) then 1 else 0 :=
    aeval_exactOneFormula b _ (fun d ↦ b (.deg p0 d)) (fun d ↦ hev_var (.deg p0 d))
  have hbase_eq :
      ev (prodFinFormula ![(AlgebraicFormula.var (Sum.inr (.used p0)) : AlgebraicFormula F _),
          .var (.inr (.wire p0 rootWire)), subOneFormula (.var (.inr (.deg p0 d0))),
          exactOneFormula (fun d : Fin D ↦ .var (.inr (.deg p0 d)))]).toMvPolynomial =
        if (b (.used p0) = true ∧ b (.wire p0 rootWire) = true ∧ b (.deg p0 d0) = false ∧
          (∃! d : Fin D, b (.deg p0 d) = true)) then 1 else 0 := by
    rw [toMvPolynomial_prodFinFormula, map_prod]
    simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, Matrix.cons_val_zero,
      Matrix.cons_val_succ, mul_one]
    rw [hev_var (.used p0), hev_var (.wire p0 rootWire),
      aeval_subOneFormula b _ (b (.deg p0 d0) = true) (hev_var (.deg p0 d0)), hdeg0]
    by_cases h1 : b (.used p0) = true <;> by_cases h2 : b (.wire p0 rootWire) = true <;>
      by_cases h3 : b (.deg p0 d0) = true <;> by_cases h4 : ∃! d : Fin D, b (.deg p0 d) = true <;>
      simp [h1, h2, h3, h4]
  rw [validTreeFormula, AlgebraicFormula.toMvPolynomial_mul, map_mul]
  change ev _ * ev _ = _
  rw [hbase_eq]
  by_cases hbase : b (.used p0) = true ∧ b (.wire p0 rootWire) = true ∧
      b (.deg p0 d0) = false ∧ (∃! d : Fin D, b (.deg p0 d) = true)
  · rw [ite_eq_left hbase, one_mul]
    rcases hbase with ⟨hused0, hwire0, hdeg00, hd0_uniq⟩
    rw [toMvPolynomial_prodFintypeFormula, map_prod]
    have hpos : ∀ p : Fin M,
        ev (validTreePosFormula M W D s mulWire hD hM p).toMvPolynomial =
          if validTreePosProp M W D s mulWire hD hM b p then 1 else 0 := fun p ↦
      aeval_validTreePosFormula (F := F) (n := n) M W D s mulWire hD hM b hd0_uniq p
    change (∏ p : Fin M, ev (validTreePosFormula M W D s mulWire hD hM p).toMvPolynomial) = _
    simp_rw [hpos]
    by_cases hvalid : ValidTree M W D s mulWire rootWire hD hM b
    · rw [ite_eq_left hvalid]
      refine Finset.prod_eq_one fun p _ ↦ ite_eq_left ?_
      exact ⟨hvalid.used_iff p,
        fun w hw ↦ Bool.eq_true_of_not_eq_false fun hf ↦ by
          have := (hvalid.unused_false p hf).1 w; simp [hw] at this,
        fun d hd ↦ Bool.eq_true_of_not_eq_false fun hf ↦ by
          have := (hvalid.unused_false p hf).2.1 d; simp [hd] at this,
        fun g d₁ hm ↦ Bool.eq_true_of_not_eq_false fun hf ↦ by
          have := (hvalid.unused_false p hf).2.2 g d₁; simp [hm] at this,
        hvalid.wire_uniq p, hvalid.deg_uniq p, hvalid.deg_pos p,
        hvalid.leaf_no_mul p, hvalid.node_mul_uniq p, hvalid.node_children p⟩
    · rw [ite_eq_right hvalid]
      have hnot_all : ¬ ∀ p : Fin M, validTreePosProp M W D s mulWire hD hM b p := by
        intro hall
        apply hvalid
        exact ⟨hused0, hwire0, hdeg00, fun p ↦ (hall p).1,
          fun p hp ↦ ⟨fun w ↦ Bool.eq_false_iff.mpr fun h ↦ by simp [(hall p).2.1 w h] at hp,
            fun d ↦ Bool.eq_false_iff.mpr fun h ↦ by simp [(hall p).2.2.1 d h] at hp,
            fun g d₁ ↦ Bool.eq_false_iff.mpr fun h ↦ by simp [(hall p).2.2.2.1 g d₁ h] at hp⟩,
          fun p ↦ (hall p).2.2.2.2.1, fun p ↦ (hall p).2.2.2.2.2.1,
          fun p ↦ (hall p).2.2.2.2.2.2.1, fun p ↦ (hall p).2.2.2.2.2.2.2.1,
          fun p ↦ (hall p).2.2.2.2.2.2.2.2.1, fun p ↦ (hall p).2.2.2.2.2.2.2.2.2⟩
      rw [not_forall] at hnot_all
      obtain ⟨p, hp⟩ := hnot_all
      exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_right hp)
  · have hnv : ¬ ValidTree M W D s mulWire rootWire hD hM b := fun hv ↦
      hbase ⟨hv.used_zero, hv.wire_zero, hv.deg_zero_zero, hv.deg_uniq p0 hv.used_zero⟩
    simp [hbase, hnv]

private noncomputable def linFormFormula {F : Type*} [CommSemiring F] {n s M W D : ℕ}
    (p : Program (arithSignature F) n s) (eW : Wire n s ≃ Fin W) (w : Fin W) :
    AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
  sumFintypeFormula fun i : Fin n ↦
    .mul (.const ((wirePoly p (eW.symm w)).coeff (Finsupp.single i 1))) (.var (.inl i))

private lemma aeval_linFormFormula {F : Type*} [CommSemiring F] {n s M W D : ℕ}
    (p : Program (arithSignature F) n s) (eW : Wire n s ≃ Fin W)
    (b : TreeBit M W D s → Bool) (w : Fin W) :
    MvPolynomial.aeval (evalBoolTreeBit (F := F) b)
        (linFormFormula (M := M) (W := W) (D := D) p eW w).toMvPolynomial =
      HComp p 1 (eW.symm w) := by
  rw [linFormFormula, toMvPolynomial_sumFintypeFormula, map_sum, HComp_one]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [AlgebraicFormula.toMvPolynomial_mul, AlgebraicFormula.toMvPolynomial_const,
    AlgebraicFormula.toMvPolynomial_var, map_mul, aeval_C, aeval_X, algebraMap_eq]
  rfl

private noncomputable def treeValuePosFormula {F : Type*} [CommRing F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (M W D : ℕ) (eW : Wire n s ≃ Fin W)
    (hD : 1 < D) (q : Fin M) : AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
  (subOneFormula (AlgebraicFormula.var (Sum.inr (.used q)))).add
    ((AlgebraicFormula.var (Sum.inr (.used q))).mul
      (((AlgebraicFormula.var (Sum.inr (.deg q ⟨1, hD⟩))).mul (sumFintypeFormula fun w : Fin W ↦
          (AlgebraicFormula.var (Sum.inr (.wire q w))).mul (linFormFormula p eW w))).add
        (sumFintypeFormula fun d : Fin D ↦
          if 2 ≤ d.val then
            (AlgebraicFormula.var (Sum.inr (.deg q d))).mul (sumFintypeFormula fun w : Fin W ↦
              (AlgebraicFormula.var (Sum.inr (.wire q w))).mul (sumFintypeFormula fun g : Fin s ↦
                sumFintypeFormula fun d₁ : Fin D ↦
                  (AlgebraicFormula.var (Sum.inr (.mul q g d₁))).mul
                    (.const (mulCoeff p (eW.symm w) d.val g d₁.val))))
          else .const 0)))

private noncomputable def treeValueFormula {F : Type*} [CommRing F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (M W D : ℕ) (eW : Wire n s ≃ Fin W)
    (hD : 1 < D) : AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
  prodFintypeFormula (treeValuePosFormula p M W D eW hD)

private lemma encodeTree_wire_eq {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} (d₀ : ℕ) (t : ParseNode W s mulWire rootWire d₀)
    (p : Fin M) (w : Fin W) :
    encodeTree M W D s d₀ t (.wire p w) =
      match nodeAt t 0 p.val with | some ⟨w', _, _⟩ => decide (w = w') | none => false := by
  rfl

private lemma encodeTree_deg_eq {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} (d₀ : ℕ) (t : ParseNode W s mulWire rootWire d₀)
    (p : Fin M) (d : Fin D) :
    encodeTree M W D s d₀ t (.deg p d) =
      match nodeAt t 0 p.val with | some ⟨_, d', _⟩ => decide (d.val = d') | none => false := by
  rfl

private lemma encodeTree_mul_eq {M W D s : ℕ} {mulWire : Fin s → Fin W × Fin W}
    {rootWire : Fin W} (d₀ : ℕ) (t : ParseNode W s mulWire rootWire d₀)
    (p : Fin M) (g : Fin s) (d₁ : Fin D) :
    encodeTree M W D s d₀ t (.mul p g d₁) =
      match nodeAt t 0 p.val with
      | some ⟨_, _, some (g', d₁')⟩ => decide (g = g' ∧ d₁.val = d₁') | _ => false := by
  rfl

private lemma aeval_treeValueFormula_encodeTree {F : Type*} [CommRing F] {n s : ℕ}
    (prog : Program (arithSignature F) n s) (M W D : ℕ) (_hW : W = n + s)
    (eW : Wire n s ≃ Fin W) (mulWire : Fin s → Fin W × Fin W)
    (rootWire : Fin W) (hD : 1 < D) (_hM : 2 * D ≤ M)
    (d₀ : {x : ℕ // 1 ≤ x ∧ x < D}) (t : ParseNode W s mulWire rootWire d₀.1) :
    let mulCoeffFn : Fin W → ℕ → Fin s → ℕ → F := fun w d g d₁ ↦
      mulCoeff prog (eW.symm w) d g d₁
    let linForm : Fin W → MvPolynomial (Fin n) F := fun w ↦ HComp prog 1 (eW.symm w)
    MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) (encodeTree M W D s d₀.1 t))
        (treeValueFormula prog M W D eW hD).toMvPolynomial =
      evalParseNode mulWire mulCoeffFn linForm t := by
  intro mulCoeffFn linForm
  let b := encodeTree M W D s d₀.1 t
  let ev : MvPolynomial (Fin n ⊕ TreeBit M W D s) F →ₐ[F] MvPolynomial (Fin n) F :=
    MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
  have hev_var : ∀ bit : TreeBit M W D s,
      ev (AlgebraicFormula.var (Sum.inr bit) : AlgebraicFormula F _).toMvPolynomial =
        if b bit then 1 else 0 := fun bit ↦ by simpa [ev] using evalBoolTreeBit_var b bit
  rw [treeValueFormula, toMvPolynomial_prodFintypeFormula, map_prod]
  change (∏ q : Fin M, ev (treeValuePosFormula prog M W D eW hD q).toMvPolynomial) = _
  have hvalid : ValidTree M W D s mulWire rootWire hD _hM b :=
    encodeTree_valid hD _hM d₀.2 t
  have hroot0 : b (.deg ⟨0, by omega⟩ ⟨d₀.1, d₀.2.2⟩) = true := by
    obtain ⟨m₀, hm₀⟩ := nodeAt_root t 0
    change encodeTree M W D s d₀.1 t (.deg ⟨0, by omega⟩ ⟨d₀.1, d₀.2.2⟩) = true
    rw [encodeTree_deg_eq, hm₀]
    simp
  have hused_iff : ∀ q : Fin M, b (.used q) = true ↔ q.val < 2 * d₀.1 - 1 := fun q ↦ by
    rw [hvalid.used_iff q]
    constructor
    · rintro ⟨d₁, hd₁, hq⟩
      have heq := (hvalid.deg_uniq ⟨0, by omega⟩ hvalid.used_zero).unique hd₁ hroot0
      subst heq; exact hq
    · intro hq
      exact ⟨⟨d₀.1, d₀.2.2⟩, hroot0, hq⟩
  have hpos : ∀ q : Fin M,
      ev (treeValuePosFormula prog M W D eW hD q).toMvPolynomial =
        match nodeAt t 0 q.val with
        | some ⟨w', _, none⟩ => linForm w'
        | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
        | none => 1 := by
    intro q
    rw [treeValuePosFormula]
    simp only [AlgebraicFormula.toMvPolynomial_add, AlgebraicFormula.toMvPolynomial_mul,
      map_add, map_mul, toMvPolynomial_subOneFormula, map_sub, map_one]
    rw [hev_var (.used q)]
    by_cases hlt : q.val < 2 * d₀.1 - 1
    · have hbu : b (.used q) = true := (hused_iff q).mpr hlt
      simp only [hbu, ↓reduceIte, sub_self, zero_add, one_mul]
      have hsome := (nodeAt_isSome_iff t 0 q.val).mpr ⟨Nat.zero_le _, by simpa using hlt⟩
      obtain ⟨⟨w', d', m'⟩, hna⟩ := Option.isSome_iff_exists.mp hsome
      obtain ⟨hd'_pos, hd'_le, hm'_iff⟩ := nodeAt_deg_pos t 0 q.val hna
      rw [hna]
      have hbw' : b (.wire q w') = true := by
        change encodeTree M W D s d₀.1 t (.wire q w') = true
        rw [encodeTree_wire_eq, hna]
        simp
      have hbd' : b (.deg q ⟨d', by have := d₀.2.2; omega⟩) = true := by
        change encodeTree M W D s d₀.1 t (.deg q ⟨d', by have := d₀.2.2; omega⟩) = true
        rw [encodeTree_deg_eq, hna]
        simp
      have hdeg1_val : ev (AlgebraicFormula.var (Sum.inr (.deg q ⟨1, hD⟩)) :
          AlgebraicFormula F _).toMvPolynomial = if d' = 1 then 1 else 0 := by
        rw [hev_var (.deg q ⟨1, hD⟩)]
        by_cases hd1 : d' = 1
        · have hb1 : b (.deg q ⟨1, hD⟩) = true := by
            have heq : (⟨1, hD⟩ : Fin D) = ⟨d', by have := d₀.2.2; omega⟩ := Fin.ext hd1.symm
            rw [heq]; exact hbd'
          simp [hd1, hb1]
        · have hb1 : b (.deg q ⟨1, hD⟩) = false := Bool.eq_false_iff.mpr fun h ↦ by
            have := (hvalid.deg_uniq q hbu).unique h hbd'
            exact hd1 (congrArg Fin.val this).symm
          simp [hd1, hb1]
      have hlin_sum : ev (sumFintypeFormula fun w : Fin W ↦
            (AlgebraicFormula.var (Sum.inr (.wire q w)) :
              AlgebraicFormula F _).mul (linFormFormula prog eW w)).toMvPolynomial =
          linForm w' := by
        rw [toMvPolynomial_sumFintypeFormula, map_sum, Finset.sum_eq_single w']
        · rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.wire q w'),
            ite_eq_left hbw', one_mul]
          exact aeval_linFormFormula prog eW b w'
        · intro w _ hw
          rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.wire q w)]
          have hwf : b (.wire q w) = false := Bool.eq_false_iff.mpr fun h ↦
            hw ((hvalid.wire_uniq q hbu).unique h hbw')
          simp [hwf]
        · intro h; exact absurd (Finset.mem_univ w') h
      have hmul_sum : ev (sumFintypeFormula fun d : Fin D ↦
            if 2 ≤ d.val then
              (AlgebraicFormula.var (Sum.inr (.deg q d)) :
                AlgebraicFormula F _).mul (sumFintypeFormula fun w : Fin W ↦
                (AlgebraicFormula.var (Sum.inr (.wire q w)) : AlgebraicFormula F _).mul
                  (sumFintypeFormula fun g : Fin s ↦ sumFintypeFormula fun d₁ : Fin D ↦
                    (AlgebraicFormula.var (Sum.inr (.mul q g d₁)) : AlgebraicFormula F _).mul
                      (.const (mulCoeff prog (eW.symm w) d.val g d₁.val))))
            else .const 0).toMvPolynomial =
          match m' with
          | none => 0
          | some (g, d₁) => C (mulCoeffFn w' d' g d₁) := by
        rw [toMvPolynomial_sumFintypeFormula, map_sum]
        cases m' with
        | none =>
          have hd1 : d' = 1 := hm'_iff.mp rfl
          refine Finset.sum_eq_zero fun d _ ↦ ?_
          split_ifs with hd2
          · rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.deg q d)]
            have hne : b (.deg q d) = false := Bool.eq_false_iff.mpr fun h ↦ by
              have := (hvalid.deg_uniq q hbu).unique h hbd'
              have : d.val = d' := congrArg Fin.val this
              omega
            simp [hne]
          · simp
        | some gd =>
          rcases gd with ⟨g₀, d₁₀⟩
          have hd2 : 2 ≤ d' := by
            by_contra hlt2; have : d' = 1 := by omega
            simp [this] at hm'_iff
          have hch := nodeAt_child_spec t 0 q.val hna
          let dF : Fin D := ⟨d', by have := d₀.2.2; omega⟩
          let gd₀ : Fin s × Fin D := (g₀, ⟨d₁₀, by have := d₀.2.2; omega⟩)
          have hdFt : b (.deg q dF) = true := hbd'
          have hmt : b (.mul q gd₀.1 gd₀.2) = true := by
            change encodeTree M W D s d₀.1 t (.mul q gd₀.1 gd₀.2) = true
            rw [encodeTree_mul_eq, hna]
            simp [gd₀]
          rw [Finset.sum_eq_single dF]
          · have hdF2 : 2 ≤ (dF : ℕ) := hd2
            rw [ite_eq_left hdF2, AlgebraicFormula.toMvPolynomial_mul, map_mul,
              hev_var (.deg q dF), ite_eq_left hdFt, one_mul,
              toMvPolynomial_sumFintypeFormula, map_sum]
            rw [Finset.sum_eq_single w']
            · rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.wire q w'),
                ite_eq_left hbw', one_mul, toMvPolynomial_sumFintypeFormula, map_sum]
              rw [Finset.sum_eq_single g₀]
              · rw [toMvPolynomial_sumFintypeFormula, map_sum,
                  Finset.sum_eq_single ⟨d₁₀, by have := d₀.2.2; omega⟩]
                · rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.mul q g₀ _),
                    ite_eq_left hmt, one_mul, AlgebraicFormula.toMvPolynomial_const, aeval_C,
                    algebraMap_eq]
                · intro d₁ _ hd₁
                  rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.mul q g₀ d₁)]
                  have hmf : b (.mul q g₀ d₁) = false := Bool.eq_false_iff.mpr fun h ↦ by
                    have h' : b (.mul q (g₀, d₁).1 (g₀, d₁).2) = true := h
                    have heq := (hvalid.node_mul_uniq q dF hdF2 hdFt).unique h' hmt
                    exact hd₁ (congrArg Prod.snd heq)
                  simp [hmf]
                · intro h; exact absurd (Finset.mem_univ _) h
              · intro g _ hg
                rw [toMvPolynomial_sumFintypeFormula, map_sum]
                refine Finset.sum_eq_zero fun d₁ _ ↦ ?_
                rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.mul q g d₁)]
                have hmf : b (.mul q g d₁) = false := Bool.eq_false_iff.mpr fun h ↦ by
                  have h' : b (.mul q (g, d₁).1 (g, d₁).2) = true := h
                  have heq := (hvalid.node_mul_uniq q dF hdF2 hdFt).unique h' hmt
                  exact hg (congrArg Prod.fst heq)
                simp [hmf]
              · intro h; exact absurd (Finset.mem_univ g₀) h
            · intro w _ hw
              rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.wire q w)]
              have hwf : b (.wire q w) = false := Bool.eq_false_iff.mpr fun h ↦
                hw ((hvalid.wire_uniq q hbu).unique h hbw')
              simp [hwf]
            · intro h; exact absurd (Finset.mem_univ w') h
          · intro d _ hd
            split_ifs with hd_ge
            · rw [AlgebraicFormula.toMvPolynomial_mul, map_mul, hev_var (.deg q d)]
              have hdf : b (.deg q d) = false := Bool.eq_false_iff.mpr fun h ↦
                hd ((hvalid.deg_uniq q hbu).unique h hdFt)
              simp [hdf]
            · simp
          · intro h; exact absurd (Finset.mem_univ dF) h
      rw [hdeg1_val, hlin_sum, hmul_sum]
      cases m' with
      | none =>
        have hd1 : d' = 1 := hm'_iff.mp rfl
        simp [hd1]
      | some gd =>
        have hd2 : d' ≠ 1 := fun h ↦ by simp [h] at hm'_iff
        simp [hd2]
    · have hbu : b (.used q) = false := Bool.eq_false_iff.mpr fun h ↦ hlt ((hused_iff q).mp h)
      have hnone : nodeAt t 0 q.val = none := by
        cases h : nodeAt t 0 q.val with
        | none => rfl
        | some _ => exfalso; have := ((nodeAt_isSome_iff t 0 q.val).mp (by simp [h])).2; omega
      simp [hbu, hnone]
  simp_rw [hpos]
  rw [evalParseNode_eq_prod_Ico mulCoeffFn linForm t 0]
  have hsub_prod :
      (∏ q : Fin M,
          match nodeAt t 0 q.val with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1) =
        ∏ q ∈ Finset.univ.filter (fun q : Fin M ↦ q.val < 2 * d₀.1 - 1),
          match nodeAt t 0 q.val with
          | some ⟨w', _, none⟩ => linForm w'
          | some ⟨w', d', some (g, d₁)⟩ => C (mulCoeffFn w' d' g d₁)
          | none => 1 := by
    symm
    refine Finset.prod_subset (Finset.filter_subset _ _) fun q _ hnot ↦ ?_
    have hge : ¬ q.val < 2 * d₀.1 - 1 := fun hlt ↦
      hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hnone : nodeAt t 0 q.val = none := by
      cases h : nodeAt t 0 q.val with
      | none => rfl
      | some _ => exfalso; have := ((nodeAt_isSome_iff t 0 q.val).mp (by simp [h])).2; omega
    simp [hnone]
  rw [hsub_prod]
  refine Finset.prod_bij (fun q _ ↦ q.val)
    (fun q hq ↦ Finset.mem_Ico.mpr ⟨Nat.zero_le _, by simpa using (Finset.mem_filter.mp hq).2⟩)
    (fun _ _ _ _ h ↦ Fin.ext h)
    (fun i hi ↦ ⟨⟨i, by have := (Finset.mem_Ico.mp hi).2; have := d₀.2.2; omega⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using (Finset.mem_Ico.mp hi).2⟩, rfl⟩)
    (fun q _ ↦ by
      cases h : nodeAt t 0 q.val with
      | none => rfl
      | some v => rcases v with ⟨w', d', m'⟩; cases m' <;> rfl)

private lemma leafSize_sumFintypeFormula_le_add {F σ α : Type*} [Zero F] [Fintype α] {s : ℕ}
    (Q : α → AlgebraicFormula F σ) (hQ : ∀ a, (Q a).leafSize ≤ s) :
    (sumFintypeFormula Q).leafSize ≤ Fintype.card α * max 1 s + 1 := by
  have h1 := leafSize_sumFintypeFormula_le (s := max 1 s) (le_max_left 1 s) Q
    (fun a ↦ (hQ a).trans (le_max_right 1 s))
  omega

private lemma leafSize_prodFintypeFormula_le_add {F σ α : Type*} [One F] [Fintype α] {s : ℕ}
    (Q : α → AlgebraicFormula F σ) (hQ : ∀ a, (Q a).leafSize ≤ s) :
    (prodFintypeFormula Q).leafSize ≤ Fintype.card α * s + 1 := by
  have h1 := leafSize_prodFintypeFormula_le Q hQ
  omega

private lemma leafSize_prodFinFormula_le_add {F σ : Type*} [One F] {k s : ℕ}
    (Q : Fin k → AlgebraicFormula F σ) (hQ : ∀ i, (Q i).leafSize ≤ s) :
    (prodFinFormula Q).leafSize ≤ k * s + 1 := by
  have h1 := leafSize_prodFinFormula_le Q hQ
  omega

private lemma leafSize_impFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) :
    (impFormula a b).leafSize = 4 + a.leafSize + b.leafSize := by
  change (subOneFormula (a.mul (subOneFormula b))).leafSize = _
  rw [leafSize_subOneFormula, AlgebraicFormula.leafSize_mul, leafSize_subOneFormula]
  omega

private lemma leafSize_impNotFormula {F σ : Type*} [CommRing F]
    (a b : AlgebraicFormula F σ) :
    (impNotFormula a b).leafSize = 2 + a.leafSize + b.leafSize := by
  change (subOneFormula (a.mul b)).leafSize = _
  rw [leafSize_subOneFormula, AlgebraicFormula.leafSize_mul]
  omega

private lemma leafSize_linFormFormula_le {F : Type*} [CommSemiring F] {n s M W D : ℕ}
    (p : Program (arithSignature F) n s) (eW : Wire n s ≃ Fin W) (w : Fin W) :
    (linFormFormula (M := M) (W := W) (D := D) p eW w).leafSize ≤ n * 2 + 1 := by
  rw [linFormFormula]
  refine (leafSize_sumFintypeFormula_le_add (s := 2) _ fun i ↦ by simp).trans ?_
  simp

private lemma leafSize_treeValueFormula_le {F : Type*} [CommRing F] {n s : ℕ}
    (p : Program (arithSignature F) n s) (M W D : ℕ) (eW : Wire n s ≃ Fin W)
    (hD : 1 < D) :
    (treeValueFormula p M W D eW hD).leafSize ≤
      M * (3 + (1 + ((1 + (W * (1 + (n * 2 + 1)) + 1)) +
        (D * (1 + (W * (1 + (s * (D * 2 + 1) + 1)) + 1)) + 1)))) + 1 := by
  rw [treeValueFormula]
  refine (leafSize_prodFintypeFormula_le_add
    (s := 3 + (1 + ((1 + (W * (1 + (n * 2 + 1)) + 1)) +
      (D * (1 + (W * (1 + (s * (D * 2 + 1) + 1)) + 1)) + 1)))) _ fun q ↦ ?_).trans (by simp)
  rw [treeValuePosFormula]
  rw [AlgebraicFormula.leafSize_add, leafSize_subOneFormula, AlgebraicFormula.leafSize_var,
    AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_var, AlgebraicFormula.leafSize_add,
    AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_var]
  have hlin : (sumFintypeFormula fun w : Fin W ↦
      (AlgebraicFormula.var (Sum.inr (.wire q w))
        : AlgebraicFormula F (Fin n ⊕ TreeBit M W D s)).mul
        (linFormFormula p eW w)).leafSize ≤ W * (1 + (n * 2 + 1)) + 1 := by
    refine (leafSize_sumFintypeFormula_le_add (s := 1 + (n * 2 + 1)) _ fun w ↦ ?_).trans ?_
    · rw [AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_var]
      exact Nat.add_le_add_left (leafSize_linFormFormula_le p eW w) 1
    · simp only [Fintype.card_fin]; rw [max_eq_right (by omega)]
  have hmul : (sumFintypeFormula fun d : Fin D ↦
      if 2 ≤ d.val then
        (AlgebraicFormula.var (Sum.inr (.deg q d))
          : AlgebraicFormula F (Fin n ⊕ TreeBit M W D s)).mul
          (sumFintypeFormula fun w : Fin W ↦
            (AlgebraicFormula.var (Sum.inr (.wire q w)) :
              AlgebraicFormula F (Fin n ⊕ TreeBit M W D s)).mul (sumFintypeFormula fun g : Fin s ↦
              sumFintypeFormula fun d₁ : Fin D ↦
                (AlgebraicFormula.var (Sum.inr (.mul q g d₁)) :
                  AlgebraicFormula F (Fin n ⊕ TreeBit M W D s)).mul
                  (.const (mulCoeff p (eW.symm w) d.val g d₁.val))))
      else .const 0).leafSize ≤ D * (1 + (W * (1 + (s * (D * 2 + 1) + 1)) + 1)) + 1 := by
    refine (leafSize_sumFintypeFormula_le_add
        (s := 1 + (W * (1 + (s * (D * 2 + 1) + 1)) + 1)) _ fun d ↦ ?_).trans ?_
    · split_ifs
      · rw [AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_var]
        refine Nat.add_le_add_left ?_ 1
        refine (leafSize_sumFintypeFormula_le_add
            (s := 1 + (s * (D * 2 + 1) + 1)) _ fun w ↦ ?_).trans ?_
        · rw [AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_var]
          refine Nat.add_le_add_left ?_ 1
          refine (leafSize_sumFintypeFormula_le_add
              (s := D * 2 + 1) _ fun g ↦ ?_).trans ?_
          · refine (leafSize_sumFintypeFormula_le_add (s := 2) _ fun d₁ ↦ by simp).trans ?_
            simp
          · simp only [Fintype.card_fin]; rw [max_eq_right (by omega)]
        · simp only [Fintype.card_fin]; rw [max_eq_right (by omega)]
      · simp
    · simp only [Fintype.card_fin]; rw [max_eq_right (by omega)]
  omega

private lemma leafSize_validTreeFormula_le {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) (mulWire : Fin s → Fin W × Fin W) (rootWire : Fin W)
    (hD : 1 < D) (hM : 2 * D ≤ M) :
    (validTreeFormula (F := F) (n := n) M W D s mulWire rootWire hD hM).leafSize ≤
      (4 * (7 + D + D * D * 5) + 1) +
        (M * (10 * ((10 + 2 * (D * 1 + 1)) + (W * 6 + 1) + (D * 6 + 1) + (s * D * 6 + 1) +
          (4 + 1 + (1 + W + (1 + W * W * 5))) + (4 + 1 + (1 + D + (1 + D * D * 5))) + 3 +
          (s * D * 4 + 1) + (D * (4 + 1 + (1 + (s * D) + (1 + (s * D) * (s * D) * 5))) + 1) +
          (D * (s * D * (6 * 8 + 1) + 1) + 1)) + 1) + 1) := by
  rw [validTreeFormula, AlgebraicFormula.leafSize_mul]
  refine Nat.add_le_add ?_ ?_
  · have hdeg : (exactOneFormula fun d : Fin D ↦
        (AlgebraicFormula.var (Sum.inr (.deg ⟨0, by omega⟩ d)) :
          AlgebraicFormula F (Fin n ⊕ TreeBit M W D s))).leafSize ≤ D + D * D * 5 + 2 := by
      have h1 := leafSize_exactOneFormula_le (F := F) (σ := Fin n ⊕ TreeBit M W D s)
        (fun d : Fin D ↦ .var (.inr (.deg ⟨0, by omega⟩ d))) (fun _ ↦ rfl)
      omega
    refine (leafSize_prodFinFormula_le_add (s := 7 + D + D * D * 5) _ fun i ↦ ?_).trans (by simp)
    fin_cases i
    · simp; omega
    · simp; omega
    · simp [leafSize_subOneFormula]; omega
    · exact le_trans hdeg (by omega)
  · let rowB := (10 + 2 * (D * 1 + 1)) + (W * 6 + 1) + (D * 6 + 1) + (s * D * 6 + 1) +
      (4 + 1 + (1 + W + (1 + W * W * 5))) + (4 + 1 + (1 + D + (1 + D * D * 5))) + 3 +
      (s * D * 4 + 1) + (D * (4 + 1 + (1 + (s * D) + (1 + (s * D) * (s * D) * 5))) + 1) +
      (D * (s * D * (6 * 8 + 1) + 1) + 1)
    refine (leafSize_prodFintypeFormula_le_add (s := 10 * rowB + 1) _ fun p ↦ ?_).trans
      (by simp [rowB])
    rw [validTreePosFormula]
    refine (leafSize_prodFinFormula_le_add (s := rowB) _ fun i ↦ ?_).trans (by simp)
    have h_uHat : (sumFintypeFormula fun d₀ : Fin D ↦
        if p.val < 2 * d₀.val - 1 then
          (AlgebraicFormula.var (Sum.inr (.deg ⟨0, by omega⟩ d₀)) :
            AlgebraicFormula F (Fin n ⊕ TreeBit M W D s))
        else .const 0).leafSize ≤ D * 1 + 1 := by
      refine (leafSize_sumFintypeFormula_le_add (s := 1) _ fun d₀ ↦ ?_).trans (by simp)
      split_ifs <;> simp
    have h_cUsedIff : (iffFormula (AlgebraicFormula.var (Sum.inr (.used p)) :
        AlgebraicFormula F (Fin n ⊕ TreeBit M W D s))
        (sumFintypeFormula fun d₀ : Fin D ↦
          if p.val < 2 * d₀.val - 1 then
            (AlgebraicFormula.var (Sum.inr (.deg ⟨0, by omega⟩ d₀)) :
              AlgebraicFormula F (Fin n ⊕ TreeBit M W D s))
          else .const 0)).leafSize ≤
        10 + 2 * (D * 1 + 1) := by
      rw [leafSize_iffFormula, AlgebraicFormula.leafSize_var]
      omega
    have h_cUnusedW : (prodFintypeFormula fun w : Fin W ↦
        impFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s)
          (.var (.inr (.wire p w))) (.var (.inr (.used p)))).leafSize ≤ W * 6 + 1 := by
      refine (leafSize_prodFintypeFormula_le_add (s := 6) _ fun _ ↦ ?_).trans (by simp)
      simp [leafSize_impFormula]
    have h_cUnusedD : (prodFintypeFormula fun d : Fin D ↦
        impFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s)
          (.var (.inr (.deg p d))) (.var (.inr (.used p)))).leafSize ≤ D * 6 + 1 := by
      refine (leafSize_prodFintypeFormula_le_add (s := 6) _ fun _ ↦ ?_).trans (by simp)
      simp [leafSize_impFormula]
    have h_cUnusedM : (prodFintypeFormula fun gd : Fin s × Fin D ↦
        impFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s)
          (.var (.inr (.mul p gd.1 gd.2))) (.var (.inr (.used p)))).leafSize ≤
        s * D * 6 + 1 := by
      refine (leafSize_prodFintypeFormula_le_add (s := 6) _ fun _ ↦ ?_).trans ?_
      · simp [leafSize_impFormula]
      · simp [Fintype.card_prod, Nat.mul_assoc]
    have h_cWireUniq : (impFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s)
        (.var (.inr (.used p)))
        (exactOneFormula fun w : Fin W ↦ .var (.inr (.wire p w)))).leafSize ≤
        4 + 1 + (1 + W + (1 + W * W * 5)) := by
      rw [leafSize_impFormula, AlgebraicFormula.leafSize_var]
      have h1 := leafSize_exactOneFormula_le (F := F) (σ := Fin n ⊕ TreeBit M W D s)
        (fun w : Fin W ↦ .var (.inr (.wire p w))) (fun _ ↦ rfl)
      omega
    have h_cDegUniq : (impFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s)
        (.var (.inr (.used p)))
        (exactOneFormula fun d : Fin D ↦ .var (.inr (.deg p d)))).leafSize ≤
        4 + 1 + (1 + D + (1 + D * D * 5)) := by
      rw [leafSize_impFormula, AlgebraicFormula.leafSize_var]
      have h1 := leafSize_exactOneFormula_le (F := F) (σ := Fin n ⊕ TreeBit M W D s)
        (fun d : Fin D ↦ .var (.inr (.deg p d))) (fun _ ↦ rfl)
      omega
    have h_cLeafNoMul : (prodFintypeFormula fun gd : Fin s × Fin D ↦
        impNotFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s)
          (.var (.inr (.deg p ⟨1, hD⟩))) (.var (.inr (.mul p gd.1 gd.2)))).leafSize ≤
        s * D * 4 + 1 := by
      refine (leafSize_prodFintypeFormula_le_add (s := 4) _ fun _ ↦ ?_).trans ?_
      · simp [leafSize_impNotFormula]
      · simp [Fintype.card_prod, Nat.mul_assoc]
    have h_cNodeMul : (prodFintypeFormula fun d : Fin D ↦
        if 2 ≤ d.val then
          impFormula (F := F) (σ := Fin n ⊕ TreeBit M W D s) (.var (.inr (.deg p d)))
            (exactOneFormula (fun idx : Fin (s * D) ↦
              let gd := finProdFinEquiv.symm idx
              .var (.inr (.mul p gd.1 gd.2))))
        else .const 1).leafSize ≤
        D * (4 + 1 + (1 + (s * D) + (1 + (s * D) * (s * D) * 5))) + 1 := by
      refine (leafSize_prodFintypeFormula_le_add
        (s := 4 + 1 + (1 + (s * D) + (1 + (s * D) * (s * D) * 5))) _ fun d ↦ ?_).trans (by simp)
      split_ifs
      · rw [leafSize_impFormula, AlgebraicFormula.leafSize_var]
        have h1 := leafSize_exactOneFormula_le (F := F) (σ := Fin n ⊕ TreeBit M W D s)
          (fun idx : Fin (s * D) ↦
            let gd := finProdFinEquiv.symm idx
            .var (.inr (.mul p gd.1 gd.2))) (fun _ ↦ rfl)
        omega
      · simp; omega
    have h_cChildren : (prodFintypeFormula fun d : Fin D ↦
        if hd : 2 ≤ d.val then
          prodFintypeFormula fun gd : Fin s × Fin D ↦
            if hsub : 1 ≤ gd.2.val ∧ gd.2.val < d.val ∧ p.val + 2 * d.val - 1 ≤ M then
              let pL : Fin M := ⟨p.val + 1, by omega⟩
              let pR : Fin M := ⟨p.val + 2 * gd.2.val, by omega⟩
              let d2 : Fin D := ⟨d.val - gd.2.val, by omega⟩
              let cond := ((AlgebraicFormula.var (Sum.inr (.deg p d)) :
                AlgebraicFormula F (Fin n ⊕ TreeBit M W D s))).mul
                  (.var (.inr (.mul p gd.1 gd.2)))
              prodFinFormula ![
                impFormula cond (.var (.inr (.used pL))),
                impFormula cond (.var (.inr (.wire pL (mulWire gd.1).1))),
                impFormula cond (.var (.inr (.deg pL gd.2))),
                impFormula cond (.var (.inr (.used pR))),
                impFormula cond (.var (.inr (.wire pR (mulWire gd.1).2))),
                impFormula cond (.var (.inr (.deg pR d2)))
              ]
            else
              impNotFormula (.var (.inr (.deg p d))) (.var (.inr (.mul p gd.1 gd.2)))
        else .const 1).leafSize ≤ D * (s * D * (6 * 8 + 1) + 1) + 1 := by
      refine (leafSize_prodFintypeFormula_le_add (s := s * D * (6 * 8 + 1) + 1) _ fun d ↦
        ?_).trans (by simp)
      split_ifs with hd
      · refine (leafSize_prodFintypeFormula_le_add (s := 6 * 8 + 1) _ fun gd ↦ ?_).trans ?_
        · split_ifs with hsub
          · refine (leafSize_prodFinFormula_le_add (s := 8) _ fun k ↦ ?_).trans (by simp)
            fin_cases k <;> simp [leafSize_impFormula]
          · simp [leafSize_impNotFormula]
        · simp [Fintype.card_prod, Nat.mul_assoc]
      · simp
    fin_cases i
    · exact le_trans h_cUsedIff (by omega)
    · exact le_trans h_cUnusedW (by omega)
    · exact le_trans h_cUnusedD (by omega)
    · exact le_trans h_cUnusedM (by omega)
    · exact le_trans h_cWireUniq (by omega)
    · exact le_trans h_cDegUniq (by omega)
    · simp [leafSize_subOneFormula]; omega
    · exact le_trans h_cLeafNoMul (by omega)
    · exact le_trans h_cNodeMul (by omega)
    · exact le_trans h_cChildren (by omega)

private noncomputable def evalBoolSum {F : Type*} [CommSemiring F] {n : ℕ} {β : Type*}
    (b : β → Bool) (x : Fin n ⊕ β) : MvPolynomial (Fin n) F :=
  match x with
  | .inl i => X i
  | .inr t => if b t then 1 else 0

private lemma evalBoolSum_treeBit {F : Type*} [CommSemiring F] {n M W D S : ℕ}
    (b : TreeBit M W D S → Bool) :
    evalBoolSum (F := F) (n := n) b = evalBoolTreeBit (F := F) (n := n) b := by
  funext x; cases x <;> rfl

private lemma booleanSum_rename_sumEquiv {F : Type*} [CommRing F] {n : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β] (φ : AlgebraicFormula F (Fin n ⊕ β)) :
    let k := Fintype.card β
    let eBit : Fin n ⊕ β ≃ Fin (n + k) :=
      (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin β)).trans finSumFinEquiv
    booleanSum k (φ.rename eBit).toMvPolynomial =
      ∑ b : β → Bool, MvPolynomial.aeval (evalBoolSum (F := F) b) φ.toMvPolynomial := by
  intro k eBit
  let eFn : (β → Bool) ≃ (Fin k → Bool) :=
    Equiv.arrowCongr (Fintype.equivFin β) (Equiv.refl Bool)
  rw [booleanSum, ← Equiv.sum_comp eFn]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [AlgebraicFormula.toMvPolynomial_rename]
  change ((projection (booleanAssignment (eFn b))).comp
    (MvPolynomial.rename eBit)) φ.toMvPolynomial = _
  congr 1
  refine MvPolynomial.algHom_ext fun x ↦ ?_
  simp only [AlgHom.comp_apply, rename_X, projection_X]
  cases x with
  | inl i =>
    dsimp only [k]
    have he : eBit (.inl i) = Fin.castAdd (Fintype.card β) i := by
      simp [eBit, finSumFinEquiv]
    rw [he]
    simp [booleanAssignment, Fin.append_left, evalBoolSum]
  | inr t =>
    have he : eBit (.inr t) = Fin.natAdd n (Fintype.equivFin β t) := by
      simp [eBit, finSumFinEquiv]
    rw [he]
    simp only [booleanAssignment, Fin.append_right, Sum.elim_inr, eFn, Equiv.arrowCongr_apply]
    cases b t <;> simp [evalBoolSum]

private noncomputable def allZeroFormula {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) : AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
  prodFintypeFormula fun t : TreeBit M W D s ↦ subOneFormula (.var (.inr t))

private lemma leafSize_allZeroFormula_le {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) :
    (allZeroFormula (F := F) (n := n) M W D s).leafSize ≤
      (M + M * W + M * D + M * s * D) * 3 + 1 := by
  rw [allZeroFormula]
  refine (leafSize_prodFintypeFormula_le_add (s := 3) _ fun t ↦ ?_).trans ?_
  · simp [leafSize_subOneFormula]
  · rw [card_treeBit_le]

private lemma sum_aeval_allZeroFormula {F : Type*} [CommRing F] {n : ℕ}
    (M W D s : ℕ) (c₀ : F) :
    ∑ b : TreeBit M W D s → Bool,
      MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
        ((AlgebraicFormula.const c₀).mul (allZeroFormula M W D s)).toMvPolynomial = C c₀ := by
  classical
  let b0 : TreeBit M W D s → Bool := fun _ ↦ false
  rw [Finset.sum_eq_single b0]
  · rw [AlgebraicFormula.toMvPolynomial_mul, AlgebraicFormula.toMvPolynomial_const, map_mul,
      aeval_C, algebraMap_eq]
    have h1 : MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b0)
        (allZeroFormula (F := F) (n := n) M W D s).toMvPolynomial = 1 := by
      rw [allZeroFormula, toMvPolynomial_prodFintypeFormula, map_prod]
      refine Finset.prod_eq_one fun t _ ↦ ?_
      rw [toMvPolynomial_subOneFormula, map_sub, map_one, evalBoolTreeBit_var]
      simp [b0]
    rw [h1, mul_one]
  · intro b _ hb
    have hex : ∃ t : TreeBit M W D s, b t = true := by
      by_contra hall
      push Not at hall
      apply hb
      funext t
      exact Bool.eq_false_iff.mpr (hall t)
    obtain ⟨t, ht⟩ := hex
    rw [AlgebraicFormula.toMvPolynomial_mul, map_mul]
    have h0 : MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
        (allZeroFormula (F := F) (n := n) M W D s).toMvPolynomial = 0 := by
      rw [allZeroFormula, toMvPolynomial_prodFintypeFormula, map_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ t) ?_
      rw [toMvPolynomial_subOneFormula, map_sub, map_one, evalBoolTreeBit_var, ht]
      simp
    rw [h0, mul_zero]
  · intro h; exact absurd (Finset.mem_univ b0) h

private lemma valid_sum_eq_circuit_higher {F : Type u} [Field F] {n : ℕ}
    (c : Circuit (arithSignature F) n 1) (D : ℕ) (hD : 1 < D)
    (hdeg : (c.polynomial 0).totalDegree < D) :
    let s := c.size
    let W := n + s
    let M := 2 * D
    let hM : 2 * D ≤ M := le_rfl
    let eW : Wire n s ≃ Fin W := (Wire.equiv n s).trans finSumFinEquiv
    let mulWire : Fin s → Fin W × Fin W := fun g ↦
      let uv := mulWirePair c.program g
      (eW uv.1, eW uv.2)
    let rootWire : Fin W := eW (c.outputs 0)
    let φ : AlgebraicFormula F (Fin n ⊕ TreeBit M W D s) :=
      ((AlgebraicFormula.const ((c.polynomial 0).coeff 0)).mul (allZeroFormula M W D s)).add
        ((validTreeFormula M W D s mulWire rootWire hD hM).mul
          (treeValueFormula c.program M W D eW hD))
    let eBit : Fin n ⊕ TreeBit M W D s ≃ Fin (n + Fintype.card (TreeBit M W D s)) :=
      (Equiv.sumCongr (Equiv.refl (Fin n)) (Fintype.equivFin (TreeBit M W D s))).trans
        finSumFinEquiv
    booleanSum (Fintype.card (TreeBit M W D s)) (φ.rename eBit).toMvPolynomial =
      c.polynomial 0 := by
  classical
  intro s W M hM eW mulWire rootWire φ eBit
  rw [booleanSum_rename_sumEquiv]
  simp_rw [evalBoolSum_treeBit]
  simp only [φ, AlgebraicFormula.toMvPolynomial_add, map_add, Finset.sum_add_distrib]
  rw [sum_aeval_allZeroFormula]
  have htree_sum :
      (∑ b : TreeBit M W D s → Bool,
        MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
          ((validTreeFormula M W D s mulWire rootWire hD hM).mul
            (treeValueFormula c.program M W D eW hD)).toMvPolynomial) =
      ∑ d₀ : {x : Fin D // 1 ≤ x.val},
        HComp c.program d₀.1.val (eW.symm rootWire) := by
    let α := (d₀ : {x : Fin D // 1 ≤ x.val}) × ParseNode W s mulWire rootWire d₀.1.val
    have hf_inj : ∀ a₁ a₂ : α,
        encodeTree M W D s a₁.1.1.val a₁.2 = encodeTree M W D s a₂.1.1.val a₂.2 → a₁ = a₂ := by
      rintro ⟨d₁, t₁⟩ ⟨d₂, t₂⟩ h
      let d₁' : {x : ℕ // 1 ≤ x ∧ x < D} := ⟨d₁.1.val, d₁.2, d₁.1.isLt⟩
      let d₂' : {x : ℕ // 1 ≤ x ∧ x < D} := ⟨d₂.1.val, d₂.2, d₂.1.isLt⟩
      obtain ⟨hd, ht⟩ := encodeTree_injective hD hM (d₁ := d₁') (d₂ := d₂') t₁ t₂ h
      have hd' : d₁ = d₂ := Subtype.ext (Fin.ext (congrArg Subtype.val hd))
      subst hd'
      obtain rfl := eq_of_heq ht
      rfl
    have hsub : (∑ b : TreeBit M W D s → Bool,
          MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
            ((validTreeFormula M W D s mulWire rootWire hD hM).mul
              (treeValueFormula c.program M W D eW hD)).toMvPolynomial) =
        ∑ a : α,
          evalParseNode mulWire (fun w d g d₁ ↦ mulCoeff c.program (eW.symm w) d g d₁)
            (fun w ↦ HComp c.program 1 (eW.symm w)) a.2 := by
      have hite : (∑ b : TreeBit M W D s → Bool,
            MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
              ((validTreeFormula M W D s mulWire rootWire hD hM).mul
                (treeValueFormula c.program M W D eW hD)).toMvPolynomial) =
          ∑ b ∈ Finset.univ.filter (fun b ↦ ValidTree M W D s mulWire rootWire hD hM b),
            MvPolynomial.aeval (evalBoolTreeBit (F := F) (n := n) b)
              (treeValueFormula c.program M W D eW hD).toMvPolynomial := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [AlgebraicFormula.toMvPolynomial_mul, map_mul,
          aeval_validTreeFormula M W D s mulWire rootWire hD hM b]
        split_ifs <;> simp
      rw [hite]
      symm
      refine Finset.sum_bij (fun a _ ↦ encodeTree M W D s a.1.1.val a.2)
        (fun a _ ↦ Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, encodeTree_valid hD hM ⟨a.1.2, a.1.1.isLt⟩ a.2⟩)
        (fun a₁ _ a₂ _ h ↦ hf_inj a₁ a₂ h)
        (fun b hb ↦ by
          obtain ⟨d₀, t, rfl⟩ := encodeTree_surjective hD hM (Finset.mem_filter.mp hb).2
          exact ⟨⟨⟨⟨d₀.1, d₀.2.2⟩, d₀.2.1⟩, t⟩, Finset.mem_univ _, rfl⟩)
        (fun a _ ↦ ?_)
      exact (aeval_treeValueFormula_encodeTree c.program M W D rfl eW mulWire rootWire
        hD hM ⟨a.1.1.val, a.1.2, a.1.1.isLt⟩ a.2).symm
    rw [hsub, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun d₀ _ ↦ ?_
    exact HComp_eq_sum_parseNode c.program d₀.1.val d₀.2 rootWire
  rw [htree_sum]
  have hico : (∑ d₀ : {x : Fin D // 1 ≤ x.val},
        HComp c.program d₀.1.val (eW.symm rootWire)) =
      ∑ d ∈ Finset.Ico 1 D, (c.polynomial 0).homogeneousComponent d := by
    have hroot : eW.symm rootWire = c.outputs 0 := eW.symm_apply_apply _
    have hwp : wirePoly c.program (c.outputs 0) = c.polynomial 0 := rfl
    refine Finset.sum_bij (fun d₀ _ ↦ d₀.1.val)
      (fun d₀ _ ↦ Finset.mem_Ico.mpr ⟨d₀.2, d₀.1.isLt⟩)
      (fun a _ b _ h ↦ Subtype.ext (Fin.ext h))
      (fun d hd ↦ ⟨⟨⟨d, (Finset.mem_Ico.mp hd).2⟩, (Finset.mem_Ico.mp hd).1⟩,
        Finset.mem_univ _, rfl⟩)
      (fun d₀ _ ↦ by
        rw [hroot]
        change MvPolynomial.homogeneousComponent d₀.1.val (wirePoly c.program (c.outputs 0)) = _
        rw [hwp])
  rw [hico]
  have hzero : C ((c.polynomial 0).coeff 0) = (c.polynomial 0).homogeneousComponent 0 := by
    have := HComp_zero c.program (c.outputs 0)
    exact this.symm
  rw [hzero]
  have hsplit : insert 0 (Finset.Ico 1 D) = Finset.range D := by
    ext d; simp only [Finset.mem_insert, Finset.mem_Ico, Finset.mem_range]; omega
  rw [← Finset.sum_insert (s := Finset.Ico 1 D) (a := 0)
    (f := fun d ↦ (c.polynomial 0).homogeneousComponent d) (by simp), hsplit]
  conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent (c.polynomial 0)]
  symm
  refine Finset.sum_subset (Finset.range_mono (by omega)) fun d hd hnot ↦ ?_
  rw [Finset.mem_range] at hd hnot
  exact MvPolynomial.homogeneousComponent_eq_zero d _ (by omega)

/-- Every polynomial family in `VP` lies in `VNPe`. -/
theorem VP_subset_VNPe (F : Type u) [Field F] :
    Cslib.Circuits.Arithmetic.VP F ⊆ VNPe F := by
  rintro f ⟨⟨hfv, hfd⟩, c, hc, hcp⟩
  let D : ℕ → ℕ := fun n ↦ (f.poly n).totalDegree + 2
  let M : ℕ → ℕ := fun n ↦ 2 * D n
  let W : ℕ → ℕ := fun n ↦ f.vars n + (c n).size
  let p : ℕ → ℕ := fun n ↦ Fintype.card (TreeBit (M n) (W n) (D n) (c n).size)
  let eBit (n : ℕ) : Fin (f.vars n) ⊕ TreeBit (M n) (W n) (D n) (c n).size ≃
      Fin (f.vars n + p n) :=
    (Equiv.sumCongr (Equiv.refl (Fin (f.vars n)))
      (Fintype.equivFin (TreeBit (M n) (W n) (D n) (c n).size))).trans finSumFinEquiv
  let φ : ∀ n, AlgebraicFormula F (Fin (f.vars n + p n)) := fun n ↦
    let eW := (Wire.equiv (f.vars n) (c n).size).trans finSumFinEquiv
    let mulWire : Fin (c n).size → Fin (W n) × Fin (W n) := fun g ↦
      let uv := mulWirePair (c n).program g
      (eW uv.1, eW uv.2)
    let rootWire : Fin (W n) := eW ((c n).outputs 0)
    let hD : 1 < D n := by dsimp [D]; omega
    let hM : 2 * D n ≤ M n := le_rfl
    (((AlgebraicFormula.const (((c n).polynomial 0).coeff 0)).mul
        (allZeroFormula (M n) (W n) (D n) (c n).size)).add
      ((validTreeFormula (M n) (W n) (D n) (c n).size mulWire rootWire hD hM).mul
        (treeValueFormula (c n).program (M n) (W n) (D n) eW hD))).rename (eBit n)
  let g : PolynomialFamily F :=
    { vars := fun n ↦ f.vars n + p n
      poly := fun n ↦ (φ n).toMvPolynomial }
  have hD_bd : PolynomiallyBounded D := by dsimp [D]; fun_prop
  have hM_bd : PolynomiallyBounded M := by dsimp [M]; fun_prop
  have hW_bd : PolynomiallyBounded W := by dsimp [W]; fun_prop
  have hS_bd : PolynomiallyBounded (fun n ↦ (c n).size) := hc
  have hp_bd : PolynomiallyBounded p := by
    have hpeq : p = fun n ↦ M n + M n * W n + M n * D n + M n * (c n).size * D n :=
      funext fun n ↦ card_treeBit_le (M n) (W n) (D n) (c n).size
    rw [hpeq]
    fun_prop
  have hg_VPe : g ∈ VPe F := by
    refine ⟨by dsimp [g]; fun_prop, ?_⟩
    let s1 : ℕ → ℕ := fun n ↦
      1 + ((M n + M n * W n + M n * D n + M n * (c n).size * D n) * 3 + 1)
    let s2a : ℕ → ℕ := fun n ↦ 4 * (7 + D n + D n * D n * 5) + 1
    let s2_row : ℕ → ℕ := fun n ↦
      (10 + 2 * (D n * 1 + 1)) + (W n * 6 + 1) + (D n * 6 + 1) + ((c n).size * D n * 6 + 1) +
      (4 + 1 + (1 + W n + (1 + W n * W n * 5))) +
      (4 + 1 + (1 + D n + (1 + D n * D n * 5))) + 3 +
      ((c n).size * D n * 4 + 1) +
      (D n * (4 + 1 + (1 + ((c n).size * D n) +
        (1 + ((c n).size * D n) * ((c n).size * D n) * 5))) + 1) +
      (D n * ((c n).size * D n * (6 * 8 + 1) + 1) + 1)
    let s2 : ℕ → ℕ := fun n ↦ s2a n + (M n * (10 * s2_row n + 1) + 1)
    let s3 : ℕ → ℕ := fun n ↦
      M n * (3 + (1 + ((1 + (W n * (1 + (f.vars n * 2 + 1)) + 1)) +
        (D n * (1 + (W n * (1 + ((c n).size * (D n * 2 + 1) + 1)) + 1)) + 1)))) + 1
    have hs1 : PolynomiallyBounded s1 := by dsimp [s1]; fun_prop
    have hs2a : PolynomiallyBounded s2a := by dsimp [s2a]; fun_prop
    have hs2_row : PolynomiallyBounded s2_row := by dsimp [s2_row]; fun_prop
    have hs2 : PolynomiallyBounded s2 := by dsimp [s2]; fun_prop
    have hs3 : PolynomiallyBounded s3 := by dsimp [s3]; fun_prop
    refine ⟨fun n ↦ s1 n + (s2 n + s3 n), by fun_prop, fun n ↦ ⟨φ n, ?_, rfl⟩⟩
    dsimp [φ]
    rw [AlgebraicFormula.leafSize_rename, AlgebraicFormula.leafSize_add,
      AlgebraicFormula.leafSize_mul, AlgebraicFormula.leafSize_const,
      AlgebraicFormula.leafSize_mul]
    let eW := (Wire.equiv (f.vars n) (c n).size).trans finSumFinEquiv
    let mulWire : Fin (c n).size → Fin (W n) × Fin (W n) := fun g ↦
      let uv := mulWirePair (c n).program g
      (eW uv.1, eW uv.2)
    let rootWire : Fin (W n) := eW ((c n).outputs 0)
    let hD : 1 < D n := by dsimp [D]; omega
    let hM : 2 * D n ≤ M n := le_rfl
    have h1 : (allZeroFormula (F := F) (n := f.vars n)
        (M n) (W n) (D n) (c n).size).leafSize ≤
        (M n + M n * W n + M n * D n + M n * (c n).size * D n) * 3 + 1 :=
      leafSize_allZeroFormula_le (M n) (W n) (D n) (c n).size
    have h2 : (validTreeFormula (F := F) (n := f.vars n)
        (M n) (W n) (D n) (c n).size mulWire rootWire hD hM).leafSize ≤ s2 n :=
      leafSize_validTreeFormula_le (M n) (W n) (D n) (c n).size mulWire rootWire hD hM
    have h3 : (treeValueFormula (c n).program (M n) (W n) (D n) eW hD).leafSize ≤ s3 n :=
      leafSize_treeValueFormula_le (c n).program (M n) (W n) (D n) eW hD
    exact Nat.add_le_add (Nat.add_le_add_left h1 1) (Nat.add_le_add h2 h3)
  refine ⟨g, p, id, hg_VPe, hp_bd, PolynomiallyBounded.id, fun _ ↦ rfl, fun n ↦ ?_⟩
  simp only [id_eq, Fin.cast_refl, rename_id, g]
  rw [← hcp n]
  exact (valid_sum_eq_circuit_higher (c n) (D n) (by dsimp [D]; omega)
    (by rw [hcp n]; dsimp [D]; omega)).symm

/-- Reverse inclusion of Theorem 4.1: `VNP F ⊆ VNPe F`. -/
theorem VNP_subset_VNPe (F : Type u) [Field F] :
    Cslib.Circuits.Arithmetic.VNP F ⊆ VNPe F := by
  rw [← nondetClosure_VP_eq_VNP]
  exact (nondetClosure_mono (VP_subset_VNPe F)).trans_eq (nondetClosure_idempotent (VPe F))

/-- **Theorem 4.1 (Valiant's Characterization)**: over every field `F` (including characteristic
`2`), `VNP_e = VNP`. -/
theorem theorem_4_1 (F : Type u) [Field F] :
    VNPe F = Cslib.Circuits.Arithmetic.VNP F :=
  Set.Subset.antisymm (VNPe_subset_VNP F) (VNP_subset_VNPe F)

end ParseTreeFormula

end Papers.lipics_ccc_2017_20

