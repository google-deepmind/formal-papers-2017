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

public import Papers.lipics_ccc_2017_20.Defs
public import CslibFrontier.Computability.Circuit.Arithmetic.Permanent

import CslibFrontier.Foundations.Data.Matrix.Ryser
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring

/-!
# Valiant's Characterization of VNP and the Permanent in Width-1 VNP

This module formalizes Section 4 of Bringmann, Ikenmeyer, and Zuiddam (LIPIcs CCC 2017,
`doi:10.4230/LIPIcs.CCC.2017.20`) on standard Lean axioms:

- **Theorem 4.1 (`VPe_subset_VP`, `VP_subset_VNPe`, `theorem_4_1`)**: Valiant's characterization
  `VNPe F = VNP F` over every field `F` (including characteristic `2`), proved via homogenization
  up to the polynomial degree bound and a pre-order binary parse-tree Boolean-sum encoding.
- **Lemma 4.3 (`lemma_4_3`)**: the characteristic-`≠ 2` linearization identity
  `(2 : F)⁻¹ * ∑ b : Bool, (x + 1 - 2 * b) * (y + 1 - 2 * b) = 1 + x * y`.
- **Section 4 Permanent in `VNP_1^g` (`permFamily_mem_VNPk_one_g`)**: the permanent family belongs
  to `VNPk 1 .g F` whenever `ringChar F ≠ 2`, via Ryser's formula, unary index encoding, and
  Lemma 4.3.
-/

public section

namespace Papers.lipics_ccc_2017_20

open PaperLib Cslib Cslib.Circuits Cslib.Circuits.Arithmetic MvPolynomial

universe u

/-! ### Lemma 4.3: Linearizing `1 + x * y` as a Boolean Sum -/

/-- **Lemma 4.3**: over any field `F` with `ringChar F ≠ 2`,
`2⁻¹ * ∑ b ∈ {0, 1}, (x + 1 - 2 * b) * (y + 1 - 2 * b) = 1 + x * y`. -/
theorem lemma_4_3 {F : Type u} [Field F] (hchar : ringChar F ≠ 2) (x y : F) :
    (2 : F)⁻¹ * ∑ b : Bool,
      (x + 1 - 2 * (bif b then (1 : F) else 0)) *
      (y + 1 - 2 * (bif b then (1 : F) else 0)) = 1 + x * y := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, mul_one, mul_zero, sub_zero]
  field_simp [h2]
  ring

private theorem lemma_4_3_mvPoly {F : Type u} [Field F] {σ : Type*}
    (hchar : ringChar F ≠ 2) (p q : MvPolynomial σ F) :
    C (2 : F)⁻¹ * ∑ b : Bool,
      (p + 1 - 2 * (bif b then (1 : MvPolynomial σ F) else 0)) *
      (q + 1 - 2 * (bif b then (1 : MvPolynomial σ F) else 0)) = 1 + p * q := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  rw [Fintype.sum_bool]
  simp only [Bool.cond_true, Bool.cond_false, mul_one, mul_zero, sub_zero]
  have hsum : (p + 1 - 2) * (q + 1 - 2) + (p + 1) * (q + 1) = C (2 : F) * (1 + p * q) := by
    rw [map_ofNat]
    ring
  rw [hsum, ← mul_assoc, ← C_mul, inv_mul_cancel₀ h2, C_1, one_mul]

/-! ### Section 4: The Permanent Family Belongs to `VNP_1` -/

section PermanentVNP1

variable {F : Type u} [Field F]

/-- Auxiliary `0`/`1` value of a Boolean in `MvPolynomial σ F`. -/
private noncomputable def boolPoly {σ : Type*} (b : Bool) : MvPolynomial σ F :=
  bif b then 1 else 0

/-- For `a : Fin (n - 1) → Bool`, extend `a` by `true` at index `0` and `false` at index `n`
to obtain a sequence of length `n + 1` in `Bool`. -/
private def unarySeq {n : ℕ} (a : Fin (n - 1) → Bool) (k : Fin (n + 1)) : Bool :=
  if h0 : k.val = 0 then true
  else if h : k.val < n then a ⟨k.val - 1, by omega⟩
  else false

private theorem unarySeq_zero {n : ℕ} (a : Fin (n - 1) → Bool) :
    unarySeq a 0 = true := by
  simp [unarySeq]

private theorem unarySeq_last {n : ℕ} (hn : 0 < n) (a : Fin (n - 1) → Bool) :
    unarySeq a (Fin.last n) = false := by
  simp [unarySeq, Nat.ne_of_gt hn]

/-- Unary threshold sequence: `true` on `0, ..., z` and `false` on `z + 1, ..., n`. -/
private def thresholdBits {n : ℕ} (z : Fin n) : Fin (n - 1) → Bool :=
  fun k ↦ decide (k.val + 1 ≤ z.val)

private theorem unarySeq_thresholdBits {n : ℕ} (z : Fin n) (k : Fin (n + 1)) :
    unarySeq (thresholdBits z) k = decide (k.val ≤ z.val) := by
  unfold unarySeq thresholdBits
  have hklt := k.isLt
  have hzlt := z.isLt
  split_ifs with h0 hlt
  · simp [h0]
  · simp [show k.val - 1 + 1 ≤ z.val ↔ k.val ≤ z.val by omega]
  · have hnot : ¬ k.val ≤ z.val := by omega
    simp [hnot]

/-- Single-row unary encoding identity (Section 4, equation (3)): for `n > 0`, summing the unary
transition product over all `a : Fin (n - 1) → Bool` reproduces `∑ j : Fin n, b j * x j`. -/
private theorem sum_unary_row_eq {σ : Type*} {n : ℕ} (hn : 0 < n)
    (b : Fin n → Bool) (x : Fin n → MvPolynomial σ F) :
    (∑ a : Fin (n - 1) → Bool,
      ∏ j : Fin n,
        (1 + (x j - 1) * (boolPoly (F := F) (unarySeq a j.castSucc) -
          boolPoly (F := F) (unarySeq a j.succ))) *
        (1 + (boolPoly (F := F) (b j) - 1) * (boolPoly (F := F) (unarySeq a j.castSucc) -
          boolPoly (F := F) (unarySeq a j.succ))) *
        (1 + (boolPoly (F := F) (unarySeq a j.castSucc) - 1) *
          boolPoly (F := F) (unarySeq a j.succ))) =
      ∑ j : Fin n, if b j then x j else 0 := by
  let emb : Fin n ↪ (Fin (n - 1) → Bool) :=
    ⟨thresholdBits, fun z₁ z₂ h ↦ by
      apply Fin.ext
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : thresholdBits z₁ ⟨z₁.val, by omega⟩ = false := by
          simp [thresholdBits]
        have h2 : thresholdBits z₂ ⟨z₁.val, by omega⟩ = true := by
          simp [thresholdBits]; omega
        rw [h] at h1
        exact Bool.false_ne_true (h1.symm.trans h2)
      · have h1 : thresholdBits z₂ ⟨z₂.val, by omega⟩ = false := by
          simp [thresholdBits]
        have h2 : thresholdBits z₁ ⟨z₂.val, by omega⟩ = true := by
          simp [thresholdBits]; omega
        rw [h] at h2
        exact Bool.false_ne_true (h1.symm.trans h2)⟩
  rw [← Finset.sum_subset (s₁ := Finset.univ.map emb) (Finset.subset_univ _)]
  · rw [Finset.sum_map]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.prod_eq_single z]
    · have h1 : unarySeq (emb z) z.castSucc = true := by
        change unarySeq (thresholdBits z) z.castSucc = true
        rw [unarySeq_thresholdBits]; simp
      have h2 : unarySeq (emb z) z.succ = false := by
        change unarySeq (thresholdBits z) z.succ = false
        rw [unarySeq_thresholdBits]; simp
      rw [h1, h2]
      simp only [boolPoly, Bool.cond_true, Bool.cond_false]
      cases b z <;> simp
    · intro j _ hj
      have hne : j.val ≠ z.val := fun hv ↦ hj (Fin.ext hv)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 : unarySeq (emb z) j.castSucc = true := by
          change unarySeq (thresholdBits z) j.castSucc = true
          rw [unarySeq_thresholdBits]; simp [Nat.le_of_lt hlt]
        have h2 : unarySeq (emb z) j.succ = true := by
          change unarySeq (thresholdBits z) j.succ = true
          rw [unarySeq_thresholdBits]; simp [Nat.succ_le_of_lt hlt]
        rw [h1, h2]
        simp [boolPoly]
      · have h1 : unarySeq (emb z) j.castSucc = false := by
          change unarySeq (thresholdBits z) j.castSucc = false
          rw [unarySeq_thresholdBits]; simp [Nat.not_le_of_gt hgt]
        have h2 : unarySeq (emb z) j.succ = false := by
          change unarySeq (thresholdBits z) j.succ = false
          rw [unarySeq_thresholdBits]; simp [show ¬ (j.val + 1 ≤ z.val) by omega]
        rw [h1, h2]
        simp [boolPoly]
    · intro hz; exact absurd (Finset.mem_univ z) hz
  · intro a _ ha
    have hbad : ∃ j : Fin n, unarySeq a j.castSucc = false ∧ unarySeq a j.succ = true := by
      by_contra hmono
      push Not at hmono
      have hanti : ∀ k₁ k₂ : Fin (n + 1), k₁.val ≤ k₂.val →
          unarySeq a k₁ = false → unarySeq a k₂ = false := by
        intro k₁ k₂ hle
        induction hdiff : k₂.val - k₁.val generalizing k₁ k₂ with
        | zero =>
          have heq : k₁ = k₂ := Fin.ext (by omega)
          subst heq; exact id
        | succ d ih =>
          intro hk₁
          let j : Fin n := ⟨k₁.val, by omega⟩
          have hj1 : unarySeq a j.castSucc = false := by
            have : j.castSucc = k₁ := Fin.ext rfl
            rw [this]; exact hk₁
          have hj2 : unarySeq a j.succ = false := by
            cases hjs : unarySeq a j.succ
            · rfl
            · exact absurd hjs (hmono j hj1)
          exact ih j.succ k₂ (by simp [j]; omega) (by simp [j]; omega) hj2
      have hex : ∃ k : ℕ, ∃ hk : k < n + 1, unarySeq a ⟨k, hk⟩ = false :=
        ⟨n, Nat.lt_succ_self n, unarySeq_last hn a⟩
      let m := Nat.find hex
      obtain ⟨hm_lt, hm_false⟩ := Nat.find_spec hex
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        have : unarySeq a ⟨m, hm_lt⟩ = true := by
          convert unarySeq_zero a using 2; ext; exact hm0
        exact Bool.false_ne_true (hm_false.symm.trans this)
      let z : Fin n := ⟨m - 1, by omega⟩
      apply ha
      rw [Finset.mem_map]
      refine ⟨z, Finset.mem_univ _, ?_⟩
      funext k
      change thresholdBits z k = a k
      have hk1 : k.val + 1 < n := by omega
      have hseq : unarySeq a ⟨k.val + 1, by omega⟩ = a k := by
        simp [unarySeq, hk1]
      rw [← hseq]
      unfold thresholdBits
      by_cases hkz : k.val + 1 ≤ z.val
      · simp only [hkz, decide_true]
        have hltm : k.val + 1 < m := by simp [z] at hkz; omega
        have hnf := Nat.find_min hex hltm
        cases hval : unarySeq a ⟨k.val + 1, by omega⟩
        · exact absurd ⟨by omega, hval⟩ hnf
        · rfl
      · simp only [hkz, decide_false]
        symm
        exact hanti ⟨m, hm_lt⟩ ⟨k.val + 1, by omega⟩ (by simp [z] at hkz; omega) hm_false
    obtain ⟨j, hj1, hj2⟩ := hbad
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [hj1, hj2, boolPoly]

/-- Variable index layout for the width-1 `g`-ABP witness of `permFamily F`:
for `n`, we allocate `n + n * (n - 1) + 3 * (n * n)` Boolean variables representing
`b : Fin n`, `a : Fin n × Fin (n - 1)`, and `c₁, c₂, c₃ : Fin n × Fin n`. -/
private def permBoolCount (n : ℕ) : ℕ :=
  n + (n * (n - 1) + (n * n + (n * n + n * n)))

private def permBoolEquiv (n : ℕ) :
    Fin (permBoolCount n) ≃
      Fin n ⊕ (Fin n × Fin (n - 1)) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) ⊕ (Fin n × Fin n) :=
  finSumFinEquiv.symm.trans <| Equiv.sumCongr (Equiv.refl _) <|
    finSumFinEquiv.symm.trans <| Equiv.sumCongr finProdFinEquiv.symm <|
      finSumFinEquiv.symm.trans <| Equiv.sumCongr finProdFinEquiv.symm <|
        finSumFinEquiv.symm.trans <| Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm

private def permPackEquiv (n : ℕ) :
    ((Fin n → Bool) × (Fin n → Fin (n - 1) → Bool) ×
      (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool) × (Fin n → Fin n → Bool)) ≃
    (Fin (permBoolCount n) → Bool) where
  toFun := fun ⟨b, a, c1, c2, c3⟩ idx ↦
    match permBoolEquiv n idx with
    | Sum.inl j => b j
    | Sum.inr (Sum.inl (i, k)) => a i k
    | Sum.inr (Sum.inr (Sum.inl (i, j))) => c1 i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))) => c2 i j
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))) => c3 i j
  invFun := fun e ↦
    (fun j ↦ e ((permBoolEquiv n).symm (Sum.inl j)),
     fun i k ↦ e ((permBoolEquiv n).symm (Sum.inr (Sum.inl (i, k)))),
     fun i j ↦ e ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inl (i, j))))),
     fun i j ↦ e ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))),
     fun i j ↦ e ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))))
  left_inv := fun ⟨_, _, _, _, _⟩ ↦ by ext <;> simp
  right_inv := fun e ↦ by
    funext idx
    rcases h : permBoolEquiv n idx with j | (ik | (ij | (ij | ij))) <;>
      simp [show idx = (permBoolEquiv n).symm _ from (Equiv.eq_symm_apply _).mpr h]

/-- Helper: affine form for `a[i, k]` where `k = 0` is constant `1`, `k = n` is constant `0`,
and `1 ≤ k < n` is the Boolean variable `a(i, k - 1)`. -/
private noncomputable def permAAffine (n : ℕ) (i : Fin n) (k : Fin (n + 1)) :
    AffineForm F (Fin (n * n + permBoolCount n)) :=
  if h0 : k.val = 0 then affineConst 1
  else if h : k.val < n then
    affineVar (Fin.natAdd (n * n)
      ((permBoolEquiv n).symm (Sum.inr (Sum.inl (i, ⟨k.val - 1, by omega⟩)))))
  else affineConst 0

/-- Helper: affine form for the `6` linear factors associated to entry `(i, j)` in Section 4. -/
private noncomputable def permEntryAffine (n : ℕ) (i j : Fin n) (r : Fin 6) :
    AffineForm F (Fin (n * n + permBoolCount n)) :=
  let xVar : AffineForm F (Fin (n * n + permBoolCount n)) :=
    affineVar (Fin.castAdd (permBoolCount n) (finProdFinEquiv (i, j)))
  let bVar : AffineForm F (Fin (n * n + permBoolCount n)) :=
    affineVar (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j)))
  let c1Var : AffineForm F (Fin (n * n + permBoolCount n)) :=
    affineVar (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inl (i, j))))))
  let c2Var : AffineForm F (Fin (n * n + permBoolCount n)) :=
    affineVar (Fin.natAdd (n * n)
      ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))))
  let c3Var : AffineForm F (Fin (n * n + permBoolCount n)) :=
    affineVar (Fin.natAdd (n * n)
      ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))))
  let aL := permAAffine (F := F) n i j.castSucc
  let aR := permAAffine (F := F) n i j.succ
  match r.val with
  | 0 => xVar + ((-2 : F) • c1Var)
  | 1 => aL + ((-1 : F) • aR) + affineConst 1 + ((-2 : F) • c1Var)
  | 2 => bVar + ((-2 : F) • c2Var)
  | 3 => aL + ((-1 : F) • aR) + affineConst 1 + ((-2 : F) • c2Var)
  | 4 => aL + ((-2 : F) • c3Var)
  | _ => aR + affineConst 1 + ((-2 : F) • c3Var)

/-- Width-1 `g`-ABP computing the inner polynomial of Section 4 for `permFamily F` at size `n`. -/
private noncomputable def permWidthOneABP (n : ℕ) :
    LayeredABP F (Fin (n * n + permBoolCount n)) 1 where
  length := n + (n * n) * 6
  src _ := affineConst (((2 : F)⁻¹) ^ (3 * (n * n)))
  layers l _ _ :=
    match finSumFinEquiv.symm l with
    | Sum.inl j =>
        ((2 : F) • affineVar (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j)))) +
          affineConst (-1 : F)
    | Sum.inr idx =>
        let p := finProdFinEquiv.symm idx
        let ij := finProdFinEquiv.symm p.1
        permEntryAffine (F := F) n ij.1 ij.2 p.2
  snk _ := affineConst 1

private theorem permWidthOneABP_evalPoly (n : ℕ) :
    (permWidthOneABP (F := F) n).evalPoly =
      C (((2 : F)⁻¹) ^ (3 * (n * n))) *
        (∏ j : Fin n,
          (2 * X (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j))) - 1)) *
        ∏ i : Fin n, ∏ j : Fin n, ∏ r : Fin 6,
          (permEntryAffine (F := F) n i j r).toMvPolynomial := by
  rw [LayeredABP.evalPoly_width_one]
  change (affineConst (((2 : F)⁻¹) ^ (3 * (n * n)))).toMvPolynomial *
      (∏ l : Fin (n + (n * n) * 6), ((permWidthOneABP (F := F) n).layers l 0 0).toMvPolynomial) *
      (affineConst (1 : F)).toMvPolynomial = _
  rw [toMvPolynomial_affineConst, toMvPolynomial_affineConst, C_1, mul_one,
    ← Equiv.prod_comp finSumFinEquiv, Fintype.prod_sum_type]
  simp only [permWidthOneABP, Equiv.symm_apply_apply]
  rw [← mul_assoc]
  congr 1
  · congr 1
    refine Finset.prod_congr rfl fun j _ ↦ by simp [sub_eq_add_neg, map_ofNat]
  · rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]
    rw [← Equiv.prod_comp finProdFinEquiv, Fintype.prod_prod_type]
    simp only [Equiv.symm_apply_apply]

private theorem proj_permAAffine (n : ℕ)
    (b : Fin n → Bool) (a : Fin n → Fin (n - 1) → Bool)
    (c1 c2 c3 : Fin n → Fin n → Bool) (i : Fin n) (k : Fin (n + 1)) :
    projection (booleanAssignment (permPackEquiv n (b, a, c1, c2, c3)))
      (permAAffine (F := F) n i k).toMvPolynomial =
      boolPoly (F := F) (unarySeq (a i) k) := by
  unfold permAAffine unarySeq boolPoly
  split_ifs with h0 hlt <;> simp [booleanAssignment, permPackEquiv]

private theorem proj_permEntryAffine_prod (n : ℕ)
    (b : Fin n → Bool) (a : Fin n → Fin (n - 1) → Bool)
    (c1 c2 c3 : Fin n → Fin n → Bool) (i j : Fin n) :
    projection (booleanAssignment (permPackEquiv n (b, a, c1, c2, c3)))
      (∏ r : Fin 6, (permEntryAffine (F := F) n i j r).toMvPolynomial) =
      ((X (finProdFinEquiv (i, j)) - 2 * boolPoly (F := F) (c1 i j)) *
        (boolPoly (F := F) (unarySeq (a i) j.castSucc) -
          boolPoly (F := F) (unarySeq (a i) j.succ) + 1 - 2 * boolPoly (F := F) (c1 i j))) *
      ((boolPoly (F := F) (b j) - 2 * boolPoly (F := F) (c2 i j)) *
        (boolPoly (F := F) (unarySeq (a i) j.castSucc) -
          boolPoly (F := F) (unarySeq (a i) j.succ) + 1 - 2 * boolPoly (F := F) (c2 i j))) *
      ((boolPoly (F := F) (unarySeq (a i) j.castSucc) - 2 * boolPoly (F := F) (c3 i j)) *
        (boolPoly (F := F) (unarySeq (a i) j.succ) + 1 - 2 * boolPoly (F := F) (c3 i j))) := by
  let ρ := booleanAssignment (K := F) (n := n * n) (permPackEquiv n (b, a, c1, c2, c3))
  have haL : projection ρ (permAAffine (F := F) n i j.castSucc).toMvPolynomial =
      boolPoly (F := F) (unarySeq (a i) j.castSucc) :=
    proj_permAAffine (F := F) n b a c1 c2 c3 i j.castSucc
  have haR : projection ρ (permAAffine (F := F) n i j.succ).toMvPolynomial =
      boolPoly (F := F) (unarySeq (a i) j.succ) :=
    proj_permAAffine (F := F) n b a c1 c2 c3 i j.succ
  have hx : projection ρ (X (Fin.castAdd (permBoolCount n) (finProdFinEquiv (i, j))) :
      MvPolynomial (Fin (n * n + permBoolCount n)) F) = X (finProdFinEquiv (i, j)) := by
    simp [ρ, booleanAssignment]
  have hb : projection ρ (X (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j))) :
      MvPolynomial (Fin (n * n + permBoolCount n)) F) = boolPoly (F := F) (b j) := by
    simp [ρ, booleanAssignment, permPackEquiv, boolPoly]
  have hc1 : projection ρ (X (Fin.natAdd (n * n)
      ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inl (i, j)))))) :
      MvPolynomial (Fin (n * n + permBoolCount n)) F) = boolPoly (F := F) (c1 i j) := by
    simp [ρ, booleanAssignment, permPackEquiv, boolPoly]
  have hc2 : projection ρ (X (Fin.natAdd (n * n)
      ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j))))))) :
      MvPolynomial (Fin (n * n + permBoolCount n)) F) = boolPoly (F := F) (c2 i j) := by
    simp [ρ, booleanAssignment, permPackEquiv, boolPoly]
  have hc3 : projection ρ (X (Fin.natAdd (n * n)
      ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j))))))) :
      MvPolynomial (Fin (n * n + permBoolCount n)) F) = boolPoly (F := F) (c3 i j) := by
    simp [ρ, booleanAssignment, permPackEquiv, boolPoly]
  have hC2 : (C (-2 : F) : MvPolynomial (Fin (n * n)) F) = -2 := by rw [map_neg, map_ofNat]
  have hC1 : (C (-1 : F) : MvPolynomial (Fin (n * n)) F) = -1 := by rw [map_neg, map_one]
  have hAffAdd : ∀ L₁ L₂ : AffineForm F (Fin (n * n + permBoolCount n)),
      projection ρ (L₁ + L₂).toMvPolynomial =
        projection ρ L₁.toMvPolynomial + projection ρ L₂.toMvPolynomial := fun _ _ ↦ by
    rw [AffineForm.toMvPolynomial_add, map_add]
  have hAffSmul : ∀ (c : F) (L : AffineForm F (Fin (n * n + permBoolCount n))),
      projection ρ (c • L).toMvPolynomial = C c * projection ρ L.toMvPolynomial := fun _ _ ↦ by
    rw [AffineForm.toMvPolynomial_smul, map_mul, projection_C]
  have hAff1 : projection ρ (affineConst (1 : F) :
      AffineForm F (Fin (n * n + permBoolCount n))).toMvPolynomial = 1 := by
    rw [toMvPolynomial_affineConst, projection_C, C_1]
  have h0 : permEntryAffine (F := F) n i j 0 =
      affineVar (Fin.castAdd (permBoolCount n) (finProdFinEquiv (i, j))) +
      ((-2 : F) • affineVar (Fin.natAdd (n * n)
        ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inl (i, j))))))) := rfl
  have h1 : permEntryAffine (F := F) n i j 1 =
      permAAffine (F := F) n i j.castSucc + ((-1 : F) • permAAffine (F := F) n i j.succ) +
      affineConst 1 + ((-2 : F) • affineVar (Fin.natAdd (n * n)
        ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inl (i, j))))))) := rfl
  have h2 : permEntryAffine (F := F) n i j 2 =
      affineVar (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j))) +
      ((-2 : F) • affineVar (Fin.natAdd (n * n)
        ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))))) := rfl
  have h3 : permEntryAffine (F := F) n i j 3 =
      permAAffine (F := F) n i j.castSucc + ((-1 : F) • permAAffine (F := F) n i j.succ) +
      affineConst 1 + ((-2 : F) • affineVar (Fin.natAdd (n * n)
        ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))))) := rfl
  have h4 : permEntryAffine (F := F) n i j 4 =
      permAAffine (F := F) n i j.castSucc + ((-2 : F) • affineVar (Fin.natAdd (n * n)
        ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))))) := rfl
  have h5 : permEntryAffine (F := F) n i j 5 =
      permAAffine (F := F) n i j.succ + affineConst 1 + ((-2 : F) • affineVar (Fin.natAdd (n * n)
        ((permBoolEquiv n).symm (Sum.inr (Sum.inr (Sum.inr (Sum.inr (i, j)))))))) := rfl
  change projection ρ (∏ r : Fin 6, (permEntryAffine (F := F) n i j r).toMvPolynomial) = _
  rw [Fin.prod_univ_six, map_mul, map_mul, map_mul, map_mul, map_mul,
    h0, h1, h2, h3, h4, h5]
  simp_rw [hAffAdd, hAffSmul, hAff1, toMvPolynomial_affineVar, haL, haR, hx, hb, hc1, hc2, hc3,
    hC2, hC1]
  ring

private theorem sum_prod_bool_grid {σ : Type*} {n : ℕ}
    (f : Fin n → Fin n → Bool → MvPolynomial σ F) :
    (∑ c : Fin n → Fin n → Bool, ∏ i : Fin n, ∏ j : Fin n, f i j (c i j)) =
      ∏ i : Fin n, ∏ j : Fin n, ∑ b : Bool, f i j b := by
  symm
  simp_rw [Fintype.prod_sum (fun j b ↦ f _ j b)]
  rw [Fintype.prod_sum]

private theorem perm_inner_sum_eq (hchar : ringChar F ≠ 2) (n : ℕ)
    (b : Fin n → Bool) (a : Fin n → Fin (n - 1) → Bool) :
    C (((2 : F)⁻¹) ^ (3 * (n * n))) *
      ∑ c1 : Fin n → Fin n → Bool, ∑ c2 : Fin n → Fin n → Bool, ∑ c3 : Fin n → Fin n → Bool,
        ∏ i : Fin n, ∏ j : Fin n,
          projection (booleanAssignment (permPackEquiv n (b, a, c1, c2, c3)))
            (∏ r : Fin 6, (permEntryAffine (F := F) n i j r).toMvPolynomial) =
    ∏ i : Fin n, ∏ j : Fin n,
      (1 + (X (finProdFinEquiv (i, j)) - 1) *
        (boolPoly (F := F) (unarySeq (a i) j.castSucc) -
          boolPoly (F := F) (unarySeq (a i) j.succ))) *
      (1 + (boolPoly (F := F) (b j) - 1) *
        (boolPoly (F := F) (unarySeq (a i) j.castSucc) -
          boolPoly (F := F) (unarySeq (a i) j.succ))) *
      (1 + (boolPoly (F := F) (unarySeq (a i) j.castSucc) - 1) *
        boolPoly (F := F) (unarySeq (a i) j.succ)) := by
  simp_rw [proj_permEntryAffine_prod]
  let f1 (i j : Fin n) (c : Bool) : MvPolynomial (Fin (n * n)) F :=
    (X (finProdFinEquiv (i, j)) - 2 * boolPoly (F := F) c) *
      (boolPoly (F := F) (unarySeq (a i) j.castSucc) -
        boolPoly (F := F) (unarySeq (a i) j.succ) + 1 - 2 * boolPoly (F := F) c)
  let f2 (i j : Fin n) (c : Bool) : MvPolynomial (Fin (n * n)) F :=
    (boolPoly (F := F) (b j) - 2 * boolPoly (F := F) c) *
      (boolPoly (F := F) (unarySeq (a i) j.castSucc) -
        boolPoly (F := F) (unarySeq (a i) j.succ) + 1 - 2 * boolPoly (F := F) c)
  let f3 (i j : Fin n) (c : Bool) : MvPolynomial (Fin (n * n)) F :=
    (boolPoly (F := F) (unarySeq (a i) j.castSucc) - 2 * boolPoly (F := F) c) *
      (boolPoly (F := F) (unarySeq (a i) j.succ) + 1 - 2 * boolPoly (F := F) c)
  have hsplit :
      (∑ c1 : Fin n → Fin n → Bool, ∑ c2 : Fin n → Fin n → Bool, ∑ c3 : Fin n → Fin n → Bool,
        ∏ i : Fin n, ∏ j : Fin n, f1 i j (c1 i j) * f2 i j (c2 i j) * f3 i j (c3 i j)) =
      (∏ i : Fin n, ∏ j : Fin n, ∑ c : Bool, f1 i j c) *
      (∏ i : Fin n, ∏ j : Fin n, ∑ c : Bool, f2 i j c) *
      (∏ i : Fin n, ∏ j : Fin n, ∑ c : Bool, f3 i j c) := by
    simp_rw [Finset.prod_mul_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
    rw [← Finset.sum_mul_sum, sum_prod_bool_grid f1, sum_prod_bool_grid f2, sum_prod_bool_grid f3]
  have hpow : (C (((2 : F)⁻¹) ^ (3 * (n * n))) : MvPolynomial (Fin (n * n)) F) =
      (∏ _i : Fin n, ∏ _j : Fin n, C (2 : F)⁻¹) *
      (∏ _i : Fin n, ∏ _j : Fin n, C (2 : F)⁻¹) *
      (∏ _i : Fin n, ∏ _j : Fin n, C (2 : F)⁻¹) := by
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← map_pow, ← pow_mul]
    rw [← C_mul, ← C_mul, ← pow_add, ← pow_add]; congr 2; ring
  change C (((2 : F)⁻¹) ^ (3 * (n * n))) * _ = _
  rw [hsplit, hpow]
  have hcomb :
      ((∏ _i : Fin n, ∏ _j : Fin n, C (2 : F)⁻¹) *
        (∏ _i : Fin n, ∏ _j : Fin n, C (2 : F)⁻¹) *
        (∏ _i : Fin n, ∏ _j : Fin n, C (2 : F)⁻¹)) *
      ((∏ i : Fin n, ∏ j : Fin n, ∑ c : Bool, f1 i j c) *
        (∏ i : Fin n, ∏ j : Fin n, ∑ c : Bool, f2 i j c) *
        (∏ i : Fin n, ∏ j : Fin n, ∑ c : Bool, f3 i j c)) =
      ∏ i : Fin n, ∏ j : Fin n,
        (C (2 : F)⁻¹ * ∑ c : Bool, f1 i j c) *
        (C (2 : F)⁻¹ * ∑ c : Bool, f2 i j c) *
        (C (2 : F)⁻¹ * ∑ c : Bool, f3 i j c) := by
    simp_rw [Finset.prod_mul_distrib]; ring
  rw [hcomb]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  have h1 := lemma_4_3_mvPoly (F := F) (σ := Fin (n * n)) hchar
    (X (finProdFinEquiv (i, j)) - 1)
    (boolPoly (F := F) (unarySeq (a i) j.castSucc) - boolPoly (F := F) (unarySeq (a i) j.succ))
  have h2 := lemma_4_3_mvPoly (F := F) (σ := Fin (n * n)) hchar
    (boolPoly (F := F) (b j) - 1)
    (boolPoly (F := F) (unarySeq (a i) j.castSucc) - boolPoly (F := F) (unarySeq (a i) j.succ))
  have h3 := lemma_4_3_mvPoly (F := F) (σ := Fin (n * n)) hchar
    (boolPoly (F := F) (unarySeq (a i) j.castSucc) - 1)
    (boolPoly (F := F) (unarySeq (a i) j.succ))
  rw [sub_add_cancel] at h1 h2 h3
  exact congrArg₂ (· * ·) (congrArg₂ (· * ·) h1 h2) h3

/-- **Section 4 (`per ∈ VNP_1`)**: when `ringChar F ≠ 2`, the permanent family
`Cslib.Circuits.Arithmetic.permFamily F` belongs to `VNPk 1 .g F` (`VNP_1`). -/
theorem permFamily_mem_VNPk_one (hchar : ringChar F ≠ 2) :
    Cslib.Circuits.Arithmetic.permFamily F ∈ VNPk 1 .g F := by
  let g : PolynomialFamily F :=
    { vars := fun n ↦ n * n + permBoolCount n
      poly := fun n ↦ (permWidthOneABP (F := F) n).evalPoly }
  have hg : g ∈ VPk 1 .g F := by
    refine ⟨?_, fun n ↦ n + (n * n) * 6, by fun_prop, fun n ↦
      ⟨permWidthOneABP (F := F) n, ⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial, fun _ ↦ trivial⟩,
        le_rfl, rfl⟩⟩
    change PolynomiallyBounded (fun n ↦ n * n + (n + (n * (n - 1) + (n * n + (n * n + n * n)))))
    fun_prop
  refine ⟨g, permBoolCount, id, hg, by unfold permBoolCount; fun_prop,
    PolynomiallyBounded.id, fun _ ↦ rfl, fun n ↦ ?_⟩
  simp only [id_eq, Fin.cast_refl, rename_id, permFamily, g]
  change (genericMatrix F n).permanent =
    booleanSum (permBoolCount n) (permWidthOneABP (F := F) n).evalPoly
  rw [permWidthOneABP_evalPoly, booleanSum, ← Equiv.sum_comp (permPackEquiv n)]
  simp only [Fintype.sum_prod_type]
  rw [Matrix.permanent_eq_ryser_bool]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  have hsign : ∀ (a : Fin n → Fin (n - 1) → Bool) (c1 c2 c3 : Fin n → Fin n → Bool),
      projection (booleanAssignment (permPackEquiv n (b, a, c1, c2, c3)))
        (∏ j : Fin n, (2 * X (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j))) - 1)) =
      ∏ j : Fin n, if b j then (1 : MvPolynomial (Fin (n * n)) F) else -1 := by
    intro a c1 c2 c3
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [map_sub, map_mul, map_ofNat, map_one, projection_X]
    simp only [booleanAssignment, Fin.append_right, Sum.elim_inr, permPackEquiv, Equiv.coe_fn_mk,
      Equiv.apply_symm_apply]
    cases b j <;> norm_num
  have hstep :
      (∑ a : Fin n → Fin (n - 1) → Bool,
        ∑ c1 : Fin n → Fin n → Bool, ∑ c2 : Fin n → Fin n → Bool, ∑ c3 : Fin n → Fin n → Bool,
          projection (booleanAssignment (permPackEquiv n (b, a, c1, c2, c3)))
            (C (((2 : F)⁻¹) ^ (3 * (n * n))) *
              (∏ j : Fin n,
                (2 * X (Fin.natAdd (n * n) ((permBoolEquiv n).symm (Sum.inl j))) - 1)) *
              ∏ i : Fin n, ∏ j : Fin n, ∏ r : Fin 6,
                (permEntryAffine (F := F) n i j r).toMvPolynomial)) =
      (∏ j : Fin n, if b j then (1 : MvPolynomial (Fin (n * n)) F) else -1) *
        ∑ a : Fin n → Fin (n - 1) → Bool,
          C (((2 : F)⁻¹) ^ (3 * (n * n))) *
            ∑ c1 : Fin n → Fin n → Bool, ∑ c2 : Fin n → Fin n → Bool,
              ∑ c3 : Fin n → Fin n → Bool,
                ∏ i : Fin n, ∏ j : Fin n,
                  projection (booleanAssignment (permPackEquiv n (b, a, c1, c2, c3)))
                    (∏ r : Fin 6, (permEntryAffine (F := F) n i j r).toMvPolynomial) := by
    simp_rw [map_mul, projection_C, hsign, map_prod, Finset.mul_sum]
    refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hstep]
  congr 1
  simp_rw [perm_inner_sum_eq hchar n b]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hrow : ∀ i : Fin n,
        (∑ j : Fin n, if b j then genericMatrix F n i j else 0) =
          ∑ a : Fin (n - 1) → Bool, ∏ j : Fin n,
            (1 + (X (finProdFinEquiv (i, j)) - 1) *
              (boolPoly (F := F) (unarySeq a j.castSucc) -
                boolPoly (F := F) (unarySeq a j.succ))) *
            (1 + (boolPoly (F := F) (b j) - 1) *
              (boolPoly (F := F) (unarySeq a j.castSucc) -
                boolPoly (F := F) (unarySeq a j.succ))) *
            (1 + (boolPoly (F := F) (unarySeq a j.castSucc) - 1) *
              boolPoly (F := F) (unarySeq a j.succ)) := fun i ↦ by
      simpa [genericMatrix] using
        (sum_unary_row_eq (F := F) (σ := Fin (n * n)) hn b
          (fun j ↦ X (finProdFinEquiv (i, j)))).symm
    simp_rw [hrow]
    exact Fintype.prod_sum _

/-- **Section 4 (`per ∈ VNP_1^g`)**: when `ringChar F ≠ 2`, the permanent family
`Cslib.Circuits.Arithmetic.permFamily F` belongs to `VNPk 1 .g F` (`VNP_1^g`). -/
theorem permFamily_mem_VNPk_one_g (hchar : ringChar F ≠ 2) :
    Cslib.Circuits.Arithmetic.permFamily F ∈ VNPk 1 .g F :=
  permFamily_mem_VNPk_one hchar

end PermanentVNP1

/-! ### Theorem 4.1 (Valiant): `VPe ⊆ VP` and `VNPe ⊆ VNP` -/

section ValiantForward

variable {F : Type u} [Field F]

private theorem synthesis_of_algebraicFormula {m : ℕ} (φ : AlgebraicFormula F (Fin m)) :
    Synthesis (arithInterpretationWith F (C : F → MvPolynomial (Fin m) F)) (inputs m)
      {fun x ↦ aeval x φ.toMvPolynomial} (2 * φ.leafSize - 1) := by
  induction φ with
  | const c =>
    have hfun : (fun x : Fin m → MvPolynomial (Fin m) F ↦
        aeval x (AlgebraicFormula.const c).toMvPolynomial) = fun _ ↦ C c := by
      funext x; simp
    rw [hfun, AlgebraicFormula.leafSize_const]
    exact Synthesis.arith_const c
  | var i =>
    have hfun : (fun x : Fin m → MvPolynomial (Fin m) F ↦
        aeval x (AlgebraicFormula.var i : AlgebraicFormula F (Fin m)).toMvPolynomial) =
        fun x ↦ x i := by
      funext x; simp
    rw [hfun, AlgebraicFormula.leafSize_var]
    have hmem : (fun x : Fin m → MvPolynomial (Fin m) F ↦ x i) ∈ inputs m := ⟨i, rfl⟩
    exact (Synthesis.of_mem (I := arithInterpretationWith F (C : F → MvPolynomial (Fin m) F))
      hmem).mono Set.Subset.rfl Set.Subset.rfl (by omega)
  | add φ₁ φ₂ ih₁ ih₂ =>
    have h1 : 1 ≤ φ₁.leafSize := φ₁.one_le_leafSize
    have h2 : 1 ≤ φ₂.leafSize := φ₂.one_le_leafSize
    have hfun : (fun x : Fin m → MvPolynomial (Fin m) F ↦
        aeval x (φ₁.add φ₂).toMvPolynomial) =
        fun x ↦ aeval x φ₁.toMvPolynomial + aeval x φ₂.toMvPolynomial := by
      funext x; simp
    rw [hfun, AlgebraicFormula.leafSize_add]
    refine (ih₁.combine ih₂ (Synthesis.arith_add (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ rfl))).mono Set.Subset.rfl Set.Subset.rfl ?_
    omega
  | mul φ₁ φ₂ ih₁ ih₂ =>
    have h1 : 1 ≤ φ₁.leafSize := φ₁.one_le_leafSize
    have h2 : 1 ≤ φ₂.leafSize := φ₂.one_le_leafSize
    have hfun : (fun x : Fin m → MvPolynomial (Fin m) F ↦
        aeval x (φ₁.mul φ₂).toMvPolynomial) =
        fun x ↦ aeval x φ₁.toMvPolynomial * aeval x φ₂.toMvPolynomial := by
      funext x; simp
    rw [hfun, AlgebraicFormula.leafSize_mul]
    refine (ih₁.combine ih₂ (Synthesis.arith_mul (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ rfl))).mono Set.Subset.rfl Set.Subset.rfl ?_
    omega

end ValiantForward

/-- Every polynomial family computed by polynomial-size arithmetic formulas lies in `VP`. -/
theorem VPe_subset_VP (F : Type u) [Field F] :
    VPe F ⊆ Cslib.Circuits.Arithmetic.VP F := by
  rintro f ⟨hvars, s, hs, hφ⟩
  choose φ hφs hφp using hφ
  have hdeg : PolynomiallyBounded (fun n ↦ (f.poly n).totalDegree) :=
    hs.mono_of_le fun n ↦ by
      rw [← hφp n]
      exact (φ n).totalDegree_toMvPolynomial_le_leafSize.trans (hφs n)
  refine VP.of_synthesis ⟨hvars, hdeg⟩ (cost := fun n ↦ 2 * s n) (by fun_prop)
    (fun n x ↦ aeval x (φ n).toMvPolynomial)
    (fun n ↦ by simp [aeval_X_left, hφp n])
    (fun n ↦ (synthesis_of_algebraicFormula (φ n)).mono Set.Subset.rfl Set.Subset.rfl ?_)
  have := hφs n
  omega

/-- Forward inclusion of Theorem 4.1: `VNPe F ⊆ VNP F`. -/
theorem VNPe_subset_VNP (F : Type u) [Field F] :
    VNPe F ⊆ Cslib.Circuits.Arithmetic.VNP F := by
  rw [← nondetClosure_VP_eq_VNP]
  exact nondetClosure_mono (VPe_subset_VP F)

end Papers.lipics_ccc_2017_20
