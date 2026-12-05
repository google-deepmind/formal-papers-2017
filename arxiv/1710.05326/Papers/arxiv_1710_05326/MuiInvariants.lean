/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Thai Hoa, Pham Thi Kim Minh, Nguyen
   Sum, "On the action of the Steenrod-Milnor operations on the invariants of the general linear
   groups", arXiv:1710.05326v1, https://arxiv.org/abs/1710.05326v1. Original paper copyright (c)
   2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SteenrodAlgebra.MilnorEquivariance
public import PaperLib.RingTheory.Invariant.Dickson

import Mathlib.Data.Finsupp.Antidiagonal
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import TauCeti.FieldTheory.Finite.Frobenius

/-!
# Mùi Brackets, Dickson Invariants over $\mathbb{F}_p$, and the Section 1 Cartan Formula

This module formalizes Definition 2.1 of Hoa--Minh--Sum (`arXiv:1710.05326v1`), constructing:
* the Frobenius polynomial determinant `[e_1, ..., e_n]` (`polyDet`) and its identification with
  `MvPolynomial.mooreDetPoly` at `(0, 1, ..., n - 1)`;
* the Mùi bracket `[k; e_{k+1}, ..., e_n]` (`muiBracket`) on
  `AlgebraicTopology.PolynomialExteriorAlgebra p (Fin n)` via the signed $k$-subset shuffle sum
  without dividing by $k!$ modulo $p$, together with the identity
  `k! • muiBracket = muiLeibnizDet` against the full Leibniz determinant;
* $\mathrm{GL}_n(\mathbb{F}_p)$-semi-invariance and $\mathrm{SL}_n(\mathbb{F}_p)$-invariance of
  `muiBracket` for all $0 \le k \le n$ (including $k \ge p$) via universal $\mathbb{Z}$-lift and
  cancellation of $k!$;
* the upper Dickson determinants $L_{n, s} = [0, 1, \dots, \hat{s}, \dots, n]$ (`dicksonUpperL`),
  divisibility $L_n \mid [e_1, \dots, e_n]$, the relation $L_{n, s} = Q_{n, s} L_n$, and $L_0 = 1$;
* the Section 1 Cartan-formula disproof (`cartan_sign_free_disproof`) for $S \ne \emptyset$.

## Main declarations

* `Papers.arxiv_1710_05326.polyDet`: the Frobenius polynomial determinant $[e_1, \dots, e_n]$.
* `Papers.arxiv_1710_05326.muiBracket`, `Papers.arxiv_1710_05326.muiLeibnizDet`: Mùi's divided
  determinant $[k; e_{k+1}, \dots, e_n]$ and the unnormalized Leibniz determinant.
* `Papers.arxiv_1710_05326.muiBracket_factorial_smul_eq_leibniz`,
  `Papers.arxiv_1710_05326.generalLinearExtPolyAlgHom_muiBracket`,
  `Papers.arxiv_1710_05326.specialLinearExtPolyAlgHom_muiBracket`: factorial relation and full
  $\mathrm{GL}_n(\mathbb{F}_p)$ / $\mathrm{SL}_n(\mathbb{F}_p)$ equivariance for all $k \le n$.
* `Papers.arxiv_1710_05326.dicksonUpperL`,
  `Papers.arxiv_1710_05326.mooreDetPoly_dvd_polyDet`,
  `Papers.arxiv_1710_05326.dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly`: $L_{n, s}$,
  Moore divisibility of arbitrary $[e_1, \dots, e_n]$, and $L_{n, s} = Q_{n, s} L_n$.
* `Papers.arxiv_1710_05326.cartan_sign_free_disproof`: refutation of the sign-free Section 1
  Cartan formula on $P_n$ when $p \ne 2$, $n \ge 2$, and $S \ne \emptyset$.

## Source correspondence

* `main.tex` (Section 1 Cartan formula, lines 59--61):
  * `Papers.arxiv_1710_05326.cartan_sign_free_disproof` (paired with
    `AlgebraicTopology.milnorOp_mul_of_mem_exteriorPower` and
    `AlgebraicTopology.milnorOp_empty_mul`).
* `main.tex` (`Definition 2.1`, lines 90--110):
  * `Papers.arxiv_1710_05326.polyDet`, `polyDet_zero`, `polyDet_eq_mooreDetPoly`;
  * `Papers.arxiv_1710_05326.muiBracket`, `muiLeibnizDet`, `muiBracket_zero`,
    `muiBracket_factorial_smul_eq_leibniz`, `generalLinearExtPolyAlgHom_muiBracket`,
    `specialLinearExtPolyAlgHom_muiBracket`;
  * `Papers.arxiv_1710_05326.dicksonUpperL`, `dicksonUpperL_zero`, `dicksonUpperL_self`,
    `mooreDetPoly_dvd_polyDet`, `dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly`,
    `dicksonInvariant_eq_exactQuot`.

## Formalization notes

* In Section 1 (`main.tex:59-61`), the printed Cartan formula omits the exterior Koszul and shuffle
  signs for $S \ne \emptyset$. Disproved in `cartan_sign_free_disproof` (via
  `AlgebraicTopology.milnorOp_singleton_extGen_mul_witness`) and repaired by
  `AlgebraicTopology.milnorOp_mul_of_mem_exteriorPower` and `AlgebraicTopology.milnorOp_empty_mul`.
* None for Definition 2.1 (ignoring the harmless subscript print typo $y_m$ in the last column of
  the determinant display in `main.tex:96,98`).
-/

public section

namespace Papers.arxiv_1710_05326

open scoped TensorProduct
open AlgebraicTopology

/-! ### 1. Polynomial Determinants $[e_1, \dots, e_n]$ and Shuffle Combinatorics -/

section PolyDet

/-- The Frobenius polynomial determinant $[e_1, \dots, e_n] = \det(y_j^{p^{e_i}})$ in
$(\mathbb{Z}/p\mathbb{Z})[y_0, \dots, y_{n-1}]$. -/
noncomputable def polyDet (p : ℕ) {n : ℕ} (e : Fin n → ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  (Matrix.of fun (i j : Fin n) ↦
    (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e i)).det

/-- Explicit unfolding of `polyDet`. -/
theorem polyDet_def (p : ℕ) {n : ℕ} (e : Fin n → ℕ) :
    polyDet p e =
      (Matrix.of fun (i j : Fin n) ↦
        (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e i)).det := by
  rw [polyDet]

/-- Convention for $n = 0$: the empty determinant `[∅]` equals `1`. -/
@[simp] theorem polyDet_zero (p : ℕ) (e : Fin 0 → ℕ) : polyDet p e = 1 := by
  rw [polyDet_def, Matrix.det_isEmpty]

/-- At the standard exponent sequence `(0, 1, ..., n - 1)`, `polyDet` equals
`MvPolynomial.mooreDetPoly (ZMod p) n`. -/
theorem polyDet_eq_mooreDetPoly (p : ℕ) [Fact p.Prime] (n : ℕ) :
    polyDet p (fun i : Fin n ↦ (i : ℕ)) = MvPolynomial.mooreDetPoly (ZMod p) n := by
  rw [polyDet_def, MvPolynomial.mooreDetPoly_def, Matrix.frobeniusMooreDet_def]
  congr 1; ext i j; simp [ZMod.card]

end PolyDet

section ShufflePerm

private def splitIndexEquiv {n k : ℕ} (hk : k ≤ n) : Fin k ⊕ Fin (n - k) ≃ Fin n :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))

private noncomputable def subsetSplitEquiv {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    Fin k ⊕ Fin (n - k) ≃ Fin n :=
  let s : Set.powersetCard (Fin n) k := ⟨S, Set.powersetCard.mem_iff.mpr hS⟩
  let hT : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let t : Set.powersetCard (Fin n) (n - k) := ⟨Finset.univ \ S, Set.powersetCard.mem_iff.mpr hT⟩
  let os := Set.powersetCard.orderIsoOfFin s
  let ot := Set.powersetCard.orderIsoOfFin t
  { toFun := Sum.elim (fun i ↦ (os i : Fin n)) (fun r ↦ (ot r : Fin n))
    invFun := fun x ↦
      if hx : x ∈ S then Sum.inl (os.symm ⟨x, hx⟩)
      else Sum.inr (ot.symm ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hx⟩⟩)
    left_inv := by
      rintro (i | r)
      · simp
      · have hnot : (ot r : Fin n) ∉ S := (Finset.mem_sdiff.mp (Finset.coe_mem (ot r))).2
        simp [hnot]
    right_inv := fun x ↦ by
      by_cases hx : x ∈ S <;> simp [hx] }

private lemma subsetSplitEquiv_inl {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) (i : Fin k) :
    subsetSplitEquiv S hS (Sum.inl i) =
      (Set.powersetCard.orderIsoOfFin (⟨S, Set.powersetCard.mem_iff.mpr hS⟩ :
        Set.powersetCard (Fin n) k) i : Fin n) := by
  rw [subsetSplitEquiv]; rfl

private lemma subsetSplitEquiv_inr {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (r : Fin (n - k)) :
    subsetSplitEquiv S hS (Sum.inr r) =
      (Set.powersetCard.orderIsoOfFin (⟨Finset.univ \ S, Set.powersetCard.mem_iff.mpr (by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hS])⟩ : Set.powersetCard (Fin n) (n - k)) r : Fin n) := by
  rw [subsetSplitEquiv]; rfl

private noncomputable def muiShufflePerm {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) : Equiv.Perm (Fin n) :=
  (splitIndexEquiv hk).symm.trans (subsetSplitEquiv S hS)

private lemma muiShufflePerm_inl {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (i : Fin k) :
    muiShufflePerm hk S hS (splitIndexEquiv hk (Sum.inl i)) =
      subsetSplitEquiv S hS (Sum.inl i) := by
  simp [muiShufflePerm]

private lemma muiShufflePerm_inr {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n)) (hS : S.card = k)
    (r : Fin (n - k)) :
    muiShufflePerm hk S hS (splitIndexEquiv hk (Sum.inr r)) =
      subsetSplitEquiv S hS (Sum.inr r) := by
  simp [muiShufflePerm]

private lemma strictMono_equiv_fin_eq_id {n : ℕ} (e : Equiv.Perm (Fin n)) (he : StrictMono e) :
    (e : Fin n → Fin n) = id := by
  have hle : ∀ (f : Equiv.Perm (Fin n)), StrictMono f →
      ∀ (m : ℕ) (i : Fin n), (i : ℕ) = m → (i : ℕ) ≤ (f i : ℕ) := by
    intro f hf m
    induction m with
    | zero => intro i hi; rw [hi]; exact Nat.zero_le _
    | succ m ih =>
      intro i hi
      let i' : Fin n := ⟨m, by omega⟩
      have hlt : i' < i := Fin.mk_lt_mk.mpr (by omega)
      have hi' : (i' : ℕ) = m := rfl
      have hlt2 := Nat.lt_of_le_of_lt (ih i' rfl) (hf hlt)
      omega
  have he_symm : StrictMono e.symm := fun a b hab ↦ by
    by_contra hnot
    rcases le_or_gt (e.symm b) (e.symm a) with hle' | hlt'
    · have := he.monotone hle'
      simp only [Equiv.apply_symm_apply] at this
      exact absurd hab (not_lt_of_ge this)
    · exact hnot hlt'
  funext i
  refine Fin.ext (le_antisymm ?_ (hle e he (i : ℕ) i rfl))
  have h1 := hle e.symm he_symm ((e i : Fin n) : ℕ) (e i) rfl
  simpa using h1

private lemma orderIsoOfFin_univ_eq {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k)
    (huniv : s = Finset.univ) (i : Fin k) :
    (s.orderIsoOfFin hs i : Fin n) =
      Fin.cast (by rw [← hs, huniv, Finset.card_univ, Fintype.card_fin]) i := by
  subst huniv
  have hkn : k = n := by rw [← hs, Finset.card_univ, Fintype.card_fin]
  subst hkn
  let e : Equiv.Perm (Fin k) :=
    Equiv.ofBijective (fun j ↦ (Finset.univ.orderIsoOfFin hs j : Fin k))
      (Finite.injective_iff_bijective.mp fun a b hab ↦
        (Finset.univ.orderIsoOfFin hs).injective (Subtype.ext hab))
  have he_mono : StrictMono e := fun a b hab ↦ (Finset.univ.orderIsoOfFin hs).strictMono hab
  exact congrFun (strictMono_equiv_fin_eq_id e he_mono) i

private lemma subsetSplitEquiv_empty_inr {n : ℕ} (r : Fin n) :
    subsetSplitEquiv (∅ : Finset (Fin n)) Finset.card_empty (Sum.inr r) = r := by
  rw [subsetSplitEquiv_inr]
  have huniv : Finset.univ \ (∅ : Finset (Fin n)) = Finset.univ := by simp
  exact orderIsoOfFin_univ_eq (Finset.univ \ ∅) _ huniv r

private lemma muiShufflePerm_empty {n : ℕ} :
    muiShufflePerm (Nat.zero_le n) ∅ Finset.card_empty = 1 := by
  apply Equiv.ext; intro x
  rcases (splitIndexEquiv (Nat.zero_le n)).surjective x with ⟨i | r, rfl⟩
  · exact Fin.elim0 i
  · rw [muiShufflePerm_inr, subsetSplitEquiv_empty_inr]
    simp [splitIndexEquiv, Fin.natAdd]

private lemma subsetSplitEquiv_inl_mem {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (i : Fin k) : subsetSplitEquiv S hS (Sum.inl i) ∈ S := by
  rw [subsetSplitEquiv_inl]; exact Finset.coe_mem _

private lemma subsetSplitEquiv_inr_mem {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k)
    (r : Fin (n - k)) : subsetSplitEquiv S hS (Sum.inr r) ∈ Finset.univ \ S := by
  rw [subsetSplitEquiv_inr]; exact Finset.coe_mem _

private noncomputable def permSplitMap {n k : ℕ} (hk : k ≤ n) :
    (_S : (Finset.univ : Finset (Fin n)).powersetCard k) ×
      Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)) → Equiv.Perm (Fin n) :=
  fun p ↦
    let hS : p.1.1.card = k := (Finset.mem_powersetCard.mp p.1.2).2
    ((splitIndexEquiv hk).permCongr (p.2.1.sumCongr p.2.2)).trans (muiShufflePerm hk p.1.1 hS)

private lemma permSplitMap_bijective {n k : ℕ} (hk : k ≤ n) :
    Function.Bijective (permSplitMap hk (n := n) (k := k)) := by
  constructor
  · intro ⟨⟨S₁, hS₁m⟩, τ₁, ρ₁⟩ ⟨⟨S₂, hS₂m⟩, τ₂, ρ₂⟩ heq
    have hS₁ : S₁.card = k := (Finset.mem_powersetCard.mp hS₁m).2
    have hS₂ : S₂.card = k := (Finset.mem_powersetCard.mp hS₂m).2
    have hS_eq : S₁ = S₂ := by
      have himg : ∀ (S : Finset (Fin n)) (hS : S.card = k) (τ : Equiv.Perm (Fin k))
          (ρ : Equiv.Perm (Fin (n - k))),
          Finset.univ.image (fun i : Fin k ↦
            (((splitIndexEquiv hk).permCongr (τ.sumCongr ρ)).trans (muiShufflePerm hk S hS))
              (splitIndexEquiv hk (Sum.inl i))) = S := fun S hS τ ρ ↦ by
        ext y
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Equiv.trans_apply,
          Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.Perm.sumCongr_apply, Sum.map_inl,
          muiShufflePerm_inl]
        constructor
        · rintro ⟨i, rfl⟩; exact subsetSplitEquiv_inl_mem S hS (τ i)
        · intro hy
          let o := Set.powersetCard.orderIsoOfFin
            (⟨S, Set.powersetCard.mem_iff.mpr hS⟩ : Set.powersetCard (Fin n) k)
          refine ⟨τ.symm (o.symm ⟨y, hy⟩), ?_⟩
          rw [subsetSplitEquiv_inl]; simp [o]
      rw [← himg S₁ hS₁ τ₁ ρ₁, ← himg S₂ hS₂ τ₂ ρ₂]
      exact congrArg (fun σ ↦ Finset.univ.image fun i : Fin k ↦ σ (splitIndexEquiv hk (Sum.inl i)))
        heq
    subst hS_eq
    dsimp only [permSplitMap] at heq
    have hperm : (splitIndexEquiv hk).permCongr (τ₁.sumCongr ρ₁) =
        (splitIndexEquiv hk).permCongr (τ₂.sumCongr ρ₂) := by
      apply Equiv.ext; intro x
      exact (muiShufflePerm hk S₁ hS₁).injective (DFunLike.congr_fun heq x)
    have hsum : τ₁.sumCongr ρ₁ = τ₂.sumCongr ρ₂ := (splitIndexEquiv hk).permCongr.injective hperm
    have hτ : τ₁ = τ₂ := by
      apply Equiv.ext; intro i
      have h1 := DFunLike.congr_fun hsum (Sum.inl i)
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inl] at h1
      exact Sum.inl.inj h1
    have hρ : ρ₁ = ρ₂ := by
      apply Equiv.ext; intro r
      have h1 := DFunLike.congr_fun hsum (Sum.inr r)
      simp only [Equiv.Perm.sumCongr_apply, Sum.map_inr] at h1
      exact Sum.inr.inj h1
    subst hτ; subst hρ; rfl
  · intro σ
    let S : Finset (Fin n) := Finset.univ.image fun i : Fin k ↦ σ (splitIndexEquiv hk (Sum.inl i))
    have hinj : Function.Injective fun i : Fin k ↦ σ (splitIndexEquiv hk (Sum.inl i)) :=
      σ.injective.comp ((splitIndexEquiv hk).injective.comp Sum.inl_injective)
    have hS : S.card = k := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    let π : Equiv.Perm (Fin k ⊕ Fin (n - k)) :=
      (splitIndexEquiv hk).trans (σ.trans (subsetSplitEquiv S hS).symm)
    have hπ_inl : ∀ i : Fin k, ∃ i' : Fin k, π (Sum.inl i) = Sum.inl i' := fun i ↦ by
      have hmem : σ (splitIndexEquiv hk (Sum.inl i)) ∈ S :=
        Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
      rcases hx : π (Sum.inl i) with i' | r'
      · exact ⟨i', rfl⟩
      · exfalso
        have heq := congrArg (subsetSplitEquiv S hS) hx
        simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply] at heq
        have hmemT := subsetSplitEquiv_inr_mem S hS r'
        rw [← heq] at hmemT
        exact (Finset.mem_sdiff.mp hmemT).2 hmem
    have hπ_inr : ∀ r : Fin (n - k), ∃ r' : Fin (n - k), π (Sum.inr r) = Sum.inr r' := fun r ↦ by
      have hnot : σ (splitIndexEquiv hk (Sum.inr r)) ∉ S := fun hmem ↦ by
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        exact Sum.inl_ne_inr ((splitIndexEquiv hk).injective (σ.injective hi))
      rcases hx : π (Sum.inr r) with i' | r'
      · exfalso
        have heq := congrArg (subsetSplitEquiv S hS) hx
        simp only [π, Equiv.trans_apply, Equiv.apply_symm_apply] at heq
        have hmemS := subsetSplitEquiv_inl_mem S hS i'
        rw [← heq] at hmemS
        exact hnot hmemS
      · exact ⟨r', rfl⟩
    let τFun : Fin k → Fin k := fun i ↦ Classical.choose (hπ_inl i)
    have hτ_inj : Function.Injective τFun := fun i₁ i₂ h ↦ by
      have h1 : π (Sum.inl i₁) = Sum.inl (τFun i₁) := Classical.choose_spec (hπ_inl i₁)
      have h2 : π (Sum.inl i₂) = Sum.inl (τFun i₂) := Classical.choose_spec (hπ_inl i₂)
      exact Sum.inl.inj (π.injective (h1.trans (by rw [h, ← h2])))
    let τ : Equiv.Perm (Fin k) := Equiv.ofBijective τFun (Finite.injective_iff_bijective.mp hτ_inj)
    let ρFun : Fin (n - k) → Fin (n - k) := fun r ↦ Classical.choose (hπ_inr r)
    have hρ_inj : Function.Injective ρFun := fun r₁ r₂ h ↦ by
      have h1 : π (Sum.inr r₁) = Sum.inr (ρFun r₁) := Classical.choose_spec (hπ_inr r₁)
      have h2 : π (Sum.inr r₂) = Sum.inr (ρFun r₂) := Classical.choose_spec (hπ_inr r₂)
      exact Sum.inr.inj (π.injective (h1.trans (by rw [h, ← h2])))
    let ρ : Equiv.Perm (Fin (n - k)) :=
      Equiv.ofBijective ρFun (Finite.injective_iff_bijective.mp hρ_inj)
    refine ⟨⟨⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hS⟩⟩, τ, ρ⟩, ?_⟩
    ext x
    rcases (splitIndexEquiv hk).surjective x with ⟨i | r, rfl⟩
    · simp only [permSplitMap, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inl, muiShufflePerm_inl]
      have hτi : τ i = τFun i := rfl
      rw [hτi]
      have hspec : Sum.inl (τFun i) = π (Sum.inl i) := (Classical.choose_spec (hπ_inl i)).symm
      rw [hspec]
      simp [π]
    · simp only [permSplitMap, Equiv.trans_apply, Equiv.permCongr_apply, Equiv.symm_apply_apply,
        Equiv.Perm.sumCongr_apply, Sum.map_inr, muiShufflePerm_inr]
      have hρr : ρ r = ρFun r := rfl
      rw [hρr]
      have hspec : Sum.inr (ρFun r) = π (Sum.inr r) := (Classical.choose_spec (hπ_inr r)).symm
      rw [hspec]
      simp [π]

end ShufflePerm

/-! ### 2. Universal $\mathbb{Z}$-Lift and Cancellation of $k!$ -/

section UniversalLift

private noncomputable def univSubdet {n k : ℕ} (S : Finset (Fin n)) (hS : S.card = k) :
    MvPolynomial (Fin (n - k) × Fin n) ℤ :=
  (Matrix.of fun (r c : Fin (n - k)) ↦
    MvPolynomial.X (r, subsetSplitEquiv S hS (Sum.inr c))).det

private noncomputable def univMuiBracket {n k : ℕ} (hk : k ≤ n) :
    ExteriorAlgebra ℤ (Fin n →₀ ℤ) ⊗[ℤ] MvPolynomial (Fin (n - k) × Fin n) ℤ :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    if hS : S.card = k then
      ((muiShufflePerm hk S hS).sign : ℤ) •
        (ExteriorAlgebra.ιMulti ℤ k
            (fun i ↦ Finsupp.single (subsetSplitEquiv S hS (Sum.inl i)) (1 : ℤ)) ⊗ₜ[ℤ]
          univSubdet S hS)
    else 0

private noncomputable def univMuiLeibniz {n k : ℕ} (hk : k ≤ n) :
    ExteriorAlgebra ℤ (Fin n →₀ ℤ) ⊗[ℤ] MvPolynomial (Fin (n - k) × Fin n) ℤ :=
  ∑ σ : Equiv.Perm (Fin n),
    (σ.sign : ℤ) •
      (ExteriorAlgebra.ιMulti ℤ k
          (fun i ↦ Finsupp.single (σ (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
        ∏ r : Fin (n - k), MvPolynomial.X (r, σ (splitIndexEquiv hk (Sum.inr r))))

private lemma univMuiBracket_factorial_smul_eq_leibniz {n k : ℕ} (hk : k ≤ n) :
    k.factorial • univMuiBracket hk = univMuiLeibniz hk := by
  classical
  rw [univMuiLeibniz,
    ← Fintype.sum_bijective (permSplitMap hk) (permSplitMap_bijective hk) _ _ (fun _ ↦ rfl),
    Fintype.sum_sigma]
  have hterm : ∀ (p : (Finset.univ : Finset (Fin n)).powersetCard k)
      (x : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k))),
      let hS : p.1.card = k := (Finset.mem_powersetCard.mp p.2).2
      ((permSplitMap hk ⟨p, x⟩).sign : ℤ) •
        (ExteriorAlgebra.ιMulti ℤ k
            (fun i ↦ Finsupp.single (permSplitMap hk ⟨p, x⟩ (splitIndexEquiv hk (Sum.inl i)))
              (1 : ℤ)) ⊗ₜ[ℤ]
          ∏ r : Fin (n - k),
            (MvPolynomial.X (r, permSplitMap hk ⟨p, x⟩ (splitIndexEquiv hk (Sum.inr r))) :
              MvPolynomial (Fin (n - k) × Fin n) ℤ)) =
        ((muiShufflePerm hk p.1 hS).sign : ℤ) •
          ((ExteriorAlgebra.ιMulti ℤ k
              (fun i ↦ Finsupp.single (subsetSplitEquiv p.1 hS (Sum.inl i)) (1 : ℤ))) ⊗ₜ[ℤ]
            ((x.2.sign : ℤ) •
              ∏ r : Fin (n - k),
                (MvPolynomial.X (r, subsetSplitEquiv p.1 hS (Sum.inr (x.2 r))) :
                  MvPolynomial (Fin (n - k) × Fin n) ℤ))) := by
    intro ⟨S, hSm⟩ ⟨τ, ρ⟩
    have hS : S.card = k := (Finset.mem_powersetCard.mp hSm).2
    dsimp only [permSplitMap]
    have hperm_eq :
        ((splitIndexEquiv hk).permCongr (τ.sumCongr ρ)).trans (muiShufflePerm hk S hS) =
          muiShufflePerm hk S hS * ((splitIndexEquiv hk).permCongr (τ.sumCongr ρ)) := rfl
    have hsgn :
        (Equiv.Perm.sign (((splitIndexEquiv hk).permCongr (τ.sumCongr ρ)).trans
            (muiShufflePerm hk S hS) : Equiv.Perm (Fin n)) : ℤ) =
          ((muiShufflePerm hk S hS).sign : ℤ) * ((τ.sign : ℤ) * (ρ.sign : ℤ)) := by
      rw [hperm_eq, Equiv.Perm.sign_mul, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
        Units.val_mul, Units.val_mul]
    have harg1 : (fun i : Fin k ↦ Finsupp.single
          ((((splitIndexEquiv hk).permCongr (τ.sumCongr ρ)).trans (muiShufflePerm hk S hS))
            (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) =
        (fun i ↦ Finsupp.single (subsetSplitEquiv S hS (Sum.inl i)) (1 : ℤ)) ∘ τ := by
      ext i; simp [Equiv.permCongr_apply, muiShufflePerm_inl]
    have harg2 : (fun r : Fin (n - k) ↦ MvPolynomial.X (r,
          (((splitIndexEquiv hk).permCongr (τ.sumCongr ρ)).trans (muiShufflePerm hk S hS))
            (splitIndexEquiv hk (Sum.inr r)))) =
        (fun r : Fin (n - k) ↦
          (MvPolynomial.X (r, subsetSplitEquiv S hS (Sum.inr (ρ r))) :
            MvPolynomial (Fin (n - k) × Fin n) ℤ)) := by
      ext r; simp [Equiv.permCongr_apply, muiShufflePerm_inr]
    rw [hsgn, harg1, harg2, AlternatingMap.map_perm]
    simp only [Units.smul_def]
    rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
    simp only [smul_smul, ← mul_assoc]
    have hτ2 : (τ.sign : ℤ) * (τ.sign : ℤ) = 1 := by
      rw [← Units.val_mul, Int.units_mul_self]; rfl
    congr 1
    calc _
        = ((muiShufflePerm hk S hS).sign : ℤ) * (ρ.sign : ℤ) * ((τ.sign : ℤ) * (τ.sign : ℤ)) := by
          ring
      _ = ((muiShufflePerm hk S hS).sign : ℤ) * (ρ.sign : ℤ) := by rw [hτ2, mul_one]
  have hsum1 :
      (∑ p : (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ x : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)),
          ((permSplitMap hk ⟨p, x⟩).sign : ℤ) •
            (ExteriorAlgebra.ιMulti ℤ k
                (fun i ↦ Finsupp.single (permSplitMap hk ⟨p, x⟩ (splitIndexEquiv hk (Sum.inl i)))
                  (1 : ℤ)) ⊗ₜ[ℤ]
              ∏ r : Fin (n - k),
                (MvPolynomial.X (r, permSplitMap hk ⟨p, x⟩ (splitIndexEquiv hk (Sum.inr r))) :
                  MvPolynomial (Fin (n - k) × Fin n) ℤ))) =
      (∑ p : (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ x : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)),
          let hS : p.1.card = k := (Finset.mem_powersetCard.mp p.2).2
          ((muiShufflePerm hk p.1 hS).sign : ℤ) •
            ((ExteriorAlgebra.ιMulti ℤ k
                (fun i ↦ Finsupp.single (subsetSplitEquiv p.1 hS (Sum.inl i)) (1 : ℤ))) ⊗ₜ[ℤ]
              ((x.2.sign : ℤ) •
                ∏ r : Fin (n - k),
                  (MvPolynomial.X (r, subsetSplitEquiv p.1 hS (Sum.inr (x.2 r))) :
                    MvPolynomial (Fin (n - k) × Fin n) ℤ)))) :=
    Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun x _ ↦ hterm p x
  rw [hsum1]
  have hsplit :
      (∑ p : (Finset.univ : Finset (Fin n)).powersetCard k,
        ∑ x : Equiv.Perm (Fin k) × Equiv.Perm (Fin (n - k)),
          let hS : p.1.card = k := (Finset.mem_powersetCard.mp p.2).2
          ((muiShufflePerm hk p.1 hS).sign : ℤ) •
            ((ExteriorAlgebra.ιMulti ℤ k
                (fun i ↦ Finsupp.single (subsetSplitEquiv p.1 hS (Sum.inl i)) (1 : ℤ))) ⊗ₜ[ℤ]
              ((x.2.sign : ℤ) •
                ∏ r : Fin (n - k),
                  (MvPolynomial.X (r, subsetSplitEquiv p.1 hS (Sum.inr (x.2 r))) :
                    MvPolynomial (Fin (n - k) × Fin n) ℤ)))) =
      ∑ p : (Finset.univ : Finset (Fin n)).powersetCard k,
        k.factorial •
          (let hS : p.1.card = k := (Finset.mem_powersetCard.mp p.2).2
          ((muiShufflePerm hk p.1 hS).sign : ℤ) •
            ((ExteriorAlgebra.ιMulti ℤ k
                (fun i ↦ Finsupp.single (subsetSplitEquiv p.1 hS (Sum.inl i)) (1 : ℤ))) ⊗ₜ[ℤ]
              univSubdet p.1 hS)) := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hS : p.1.card = k := (Finset.mem_powersetCard.mp p.2).2
    rw [Fintype.sum_prod_type]
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    congr 1
    rw [← Finset.smul_sum, ← TensorProduct.tmul_sum]
    congr 2
    rw [univSubdet, ← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun ρ _ ↦ ?_
    rw [Units.smul_def]
    rfl
  rw [hsplit, ← Finset.smul_sum, univMuiBracket,
    ← Finset.sum_coe_sort ((Finset.univ : Finset (Fin n)).powersetCard k)]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  have hS : p.1.card = k := (Finset.mem_powersetCard.mp p.2).2
  rw [dite_eq_left hS]

private noncomputable def univMatAct {n k : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) :
    (ExteriorAlgebra ℤ (Fin n →₀ ℤ) ⊗[ℤ] MvPolynomial (Fin (n - k) × Fin n) ℤ) →ₐ[ℤ]
      (ExteriorAlgebra ℤ (Fin n →₀ ℤ) ⊗[ℤ] MvPolynomial (Fin (n - k) × Fin n) ℤ) :=
  Algebra.TensorProduct.map
    (ExteriorAlgebra.map (Finsupp.linearCombination ℤ fun j : Fin n ↦
      ∑ l : Fin n, A l j • Finsupp.single l 1))
    (MvPolynomial.aeval (R := ℤ) fun (rj : Fin (n - k) × Fin n) ↦
      ∑ l : Fin n, A l rj.2 •
        (MvPolynomial.X (rj.1, l) : MvPolynomial (Fin (n - k) × Fin n) ℤ))

private lemma univMatAct_univMuiLeibniz {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    univMatAct A (univMuiLeibniz hk) = A.det • univMuiLeibniz hk := by
  classical
  let L : (Fin n →₀ ℤ) →ₗ[ℤ] (Fin n →₀ ℤ) :=
    Finsupp.linearCombination ℤ fun j : Fin n ↦ ∑ l : Fin n, A l j • Finsupp.single l 1
  have hL : ∀ j : Fin n, L (Finsupp.single j 1) = ∑ l : Fin n, A l j • Finsupp.single l 1 := by
    intro j; simp [L]
  have hmap_ext : ∀ (f : Fin k → Fin n),
      ExteriorAlgebra.map L (ExteriorAlgebra.ιMulti ℤ k (fun i ↦ Finsupp.single (f i) 1)) =
        ∑ g : Fin k → Fin n, (∏ i : Fin k, A (g i) (f i)) •
          ExteriorAlgebra.ιMulti ℤ k (fun i ↦ Finsupp.single (g i) 1) := fun f ↦ by
    rw [ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    have hfun : ((ExteriorAlgebra.map L) ∘
          fun i ↦ ExteriorAlgebra.ι ℤ (Finsupp.single (f i) 1)) =
        (fun i ↦ ExteriorAlgebra.ι ℤ (∑ l : Fin n, A l (f i) • Finsupp.single l 1)) := by
      ext i; simp only [Function.comp_apply, ExteriorAlgebra.map_apply_ι, hL]
    rw [hfun, ← ExteriorAlgebra.ιMulti_apply]
    change (ExteriorAlgebra.ιMulti ℤ k).toMultilinearMap
        (fun i ↦ ∑ l : Fin n, A l (f i) • Finsupp.single l 1) = _
    rw [MultilinearMap.map_sum]
    refine Finset.sum_congr rfl fun g _ ↦ ?_
    exact (ExteriorAlgebra.ιMulti ℤ k).toMultilinearMap.map_smul_univ
      (fun i ↦ A (g i) (f i)) (fun i ↦ Finsupp.single (g i) 1)
  have hmap_poly : ∀ (f' : Fin (n - k) → Fin n),
      (MvPolynomial.aeval (R := ℤ) fun (rj : Fin (n - k) × Fin n) ↦
          ∑ l : Fin n, A l rj.2 •
            (MvPolynomial.X (rj.1, l) : MvPolynomial (Fin (n - k) × Fin n) ℤ))
        (∏ r : Fin (n - k), MvPolynomial.X (r, f' r)) =
        ∑ h : Fin (n - k) → Fin n, (∏ r : Fin (n - k), A (h r) (f' r)) •
          ∏ r : Fin (n - k),
            (MvPolynomial.X (r, h r) : MvPolynomial (Fin (n - k) × Fin n) ℤ) := fun f' ↦ by
    rw [map_prod]
    simp only [MvPolynomial.aeval_X]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    simp only [Algebra.smul_def, Finset.prod_mul_distrib, ← map_prod]
  let splitFn : (Fin n → Fin n) ≃ (Fin k → Fin n) × (Fin (n - k) → Fin n) :=
    { toFun := fun l ↦
        (fun i ↦ l (splitIndexEquiv hk (Sum.inl i)),
         fun r ↦ l (splitIndexEquiv hk (Sum.inr r)))
      invFun := fun gh x ↦
        Sum.elim gh.1 gh.2 ((splitIndexEquiv hk).symm x)
      left_inv := fun l ↦ funext fun x ↦ by
        rcases (splitIndexEquiv hk).surjective x with ⟨i | r, rfl⟩ <;> simp
      right_inv := fun ⟨g, h⟩ ↦ Prod.ext (funext fun i ↦ by simp) (funext fun r ↦ by simp) }
  rw [univMuiLeibniz, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      univMatAct A ((σ.sign : ℤ) •
        (ExteriorAlgebra.ιMulti ℤ k
            (fun i ↦ Finsupp.single (σ (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
          ∏ r : Fin (n - k), MvPolynomial.X (r, σ (splitIndexEquiv hk (Sum.inr r))))) =
        ∑ l : Fin n → Fin n, ((σ.sign : ℤ) * ∏ m : Fin n, A (l m) (σ m)) •
          (ExteriorAlgebra.ιMulti ℤ k
              (fun i ↦ Finsupp.single (l (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
            ∏ r : Fin (n - k),
              (MvPolynomial.X (r, l (splitIndexEquiv hk (Sum.inr r))) :
                MvPolynomial (Fin (n - k) × Fin n) ℤ)) := fun σ ↦ by
    rw [map_smul]
    change (σ.sign : ℤ) • (Algebra.TensorProduct.map (ExteriorAlgebra.map L) _ _) = _
    rw [Algebra.TensorProduct.map_tmul, hmap_ext, hmap_poly]
    simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine (Fintype.sum_prod_type fun gh : (Fin k → Fin n) × (Fin (n - k) → Fin n) ↦
      ((σ.sign : ℤ) * ((∏ r : Fin (n - k), A (gh.2 r) (σ (splitIndexEquiv hk (Sum.inr r)))) *
        ∏ i : Fin k, A (gh.1 i) (σ (splitIndexEquiv hk (Sum.inl i))))) •
      (ExteriorAlgebra.ιMulti ℤ k (fun i ↦ Finsupp.single (gh.1 i) (1 : ℤ)) ⊗ₜ[ℤ]
        ∏ r : Fin (n - k),
          (MvPolynomial.X (r, gh.2 r) : MvPolynomial (Fin (n - k) × Fin n) ℤ))).symm.trans ?_
    refine Fintype.sum_equiv splitFn.symm _ (fun l : Fin n → Fin n ↦
      ((σ.sign : ℤ) * ∏ m : Fin n, A (l m) (σ m)) •
        (ExteriorAlgebra.ιMulti ℤ k
            (fun i ↦ Finsupp.single (l (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
          ∏ r : Fin (n - k),
            (MvPolynomial.X (r, l (splitIndexEquiv hk (Sum.inr r))) :
              MvPolynomial (Fin (n - k) × Fin n) ℤ))) fun gh ↦ ?_
    have hsplit_symm : ∀ m : Fin n, splitFn.symm gh m =
        Sum.elim gh.1 gh.2 ((splitIndexEquiv hk).symm m) := fun _ ↦ rfl
    simp_rw [hsplit_symm, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
    congr 1
    have hprod : (∏ i : Fin k, A (gh.1 i) (σ (splitIndexEquiv hk (Sum.inl i)))) *
        (∏ r : Fin (n - k), A (gh.2 r) (σ (splitIndexEquiv hk (Sum.inr r)))) =
        ∏ m : Fin n, A (Sum.elim gh.1 gh.2 ((splitIndexEquiv hk).symm m)) (σ m) := by
      calc (∏ i : Fin k, A (gh.1 i) (σ (splitIndexEquiv hk (Sum.inl i)))) *
            (∏ r : Fin (n - k), A (gh.2 r) (σ (splitIndexEquiv hk (Sum.inr r))))
          = ∏ s : Fin k ⊕ Fin (n - k),
              A (Sum.elim gh.1 gh.2 s) (σ (splitIndexEquiv hk s)) :=
            (Fintype.prod_sum_type fun s : Fin k ⊕ Fin (n - k) ↦
              A (Sum.elim gh.1 gh.2 s) (σ (splitIndexEquiv hk s))).symm
        _ = ∏ m : Fin n, A (Sum.elim gh.1 gh.2 ((splitIndexEquiv hk).symm m)) (σ m) :=
            Fintype.prod_equiv (splitIndexEquiv hk) _ _ fun s ↦ by simp
    rw [← hprod]; ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hcol : ∀ l : Fin n → Fin n,
      (∑ σ : Equiv.Perm (Fin n), ((σ.sign : ℤ) * ∏ m : Fin n, A (l m) (σ m)) •
        (ExteriorAlgebra.ιMulti ℤ k
            (fun i ↦ Finsupp.single (l (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
          ∏ r : Fin (n - k),
            (MvPolynomial.X (r, l (splitIndexEquiv hk (Sum.inr r))) :
              MvPolynomial (Fin (n - k) × Fin n) ℤ))) =
        (A.submatrix l id).det •
          (ExteriorAlgebra.ιMulti ℤ k
              (fun i ↦ Finsupp.single (l (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
            ∏ r : Fin (n - k),
              (MvPolynomial.X (r, l (splitIndexEquiv hk (Sum.inr r))) :
                MvPolynomial (Fin (n - k) × Fin n) ℤ)) := fun l ↦ by
    rw [← Finset.sum_smul]
    congr 1
    rw [← Matrix.det_transpose, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp [Units.smul_def]
  simp_rw [hcol]
  rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := Function.Injective)]
  have hnoninj :
      (∑ l ∈ Finset.univ.filter (fun l : Fin n → Fin n ↦ ¬ Function.Injective l),
        (A.submatrix l id).det •
          (ExteriorAlgebra.ιMulti ℤ k
              (fun i ↦ Finsupp.single (l (splitIndexEquiv hk (Sum.inl i))) (1 : ℤ)) ⊗ₜ[ℤ]
            ∏ r : Fin (n - k),
              (MvPolynomial.X (r, l (splitIndexEquiv hk (Sum.inr r))) :
                MvPolynomial (Fin (n - k) × Fin n) ℤ))) = 0 := by
    refine Finset.sum_eq_zero fun l hl ↦ ?_
    have hnot : ¬ Function.Injective l := (Finset.mem_filter.mp hl).2
    rw [Function.Injective] at hnot
    push Not at hnot
    rcases hnot with ⟨i, j, hij, hne⟩
    have hrow : (A.submatrix l id) i = (A.submatrix l id) j := funext fun c ↦ by simp [hij]
    rw [Matrix.det_zero_of_row_eq hne hrow, zero_smul]
  rw [hnoninj, add_zero, Finset.smul_sum]
  symm
  refine Finset.sum_bij (fun π _ ↦ (π : Fin n → Fin n))
    (fun π _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, π.injective⟩)
    (fun π₁ _ π₂ _ h ↦ Equiv.ext (congrFun h))
    (fun l hl ↦ by
      have hinj : Function.Injective l := (Finset.mem_filter.mp hl).2
      exact ⟨Equiv.ofBijective l (Finite.injective_iff_bijective.mp hinj),
        Finset.mem_univ _, rfl⟩)
    (fun π _ ↦ ?_)
  have hdet : (A.submatrix π id).det = (π.sign : ℤ) * A.det := by
    simp [Matrix.det_permute]
  rw [hdet, smul_smul, mul_comm (π.sign : ℤ) A.det, ← smul_smul]

private lemma univMatAct_univMuiBracket {n k : ℕ} (hk : k ≤ n) (A : Matrix (Fin n) (Fin n) ℤ) :
    univMatAct A (univMuiBracket hk) = A.det • univMuiBracket hk := by
  let C := MvPolynomial (Fin (n - k) × Fin n) ℤ
  let bas := (Finsupp.basisSingleOne : Module.Basis (Fin n) ℤ (Fin n →₀ ℤ)).ExteriorAlgebra
  let iso : ExteriorAlgebra ℤ (Fin n →₀ ℤ) ⊗[ℤ] C ≃ₗ[ℤ] Finset (Fin n) →₀ C :=
    (bas.repr.rTensor C).trans
      ((TensorProduct.finsuppLeft ℤ ℤ ℤ C (Finset (Fin n))).trans
        (Finsupp.mapRange.linearEquiv (TensorProduct.lid ℤ C)))
  have hfac : k.factorial • univMatAct A (univMuiBracket hk) =
      k.factorial • (A.det • univMuiBracket hk) := by
    calc k.factorial • univMatAct A (univMuiBracket hk)
        = univMatAct A (k.factorial • univMuiBracket hk) := (map_nsmul _ _ _).symm
      _ = univMatAct A (univMuiLeibniz hk) := by rw [univMuiBracket_factorial_smul_eq_leibniz hk]
      _ = A.det • univMuiLeibniz hk := univMatAct_univMuiLeibniz hk A
      _ = A.det • (k.factorial • univMuiBracket hk) := by
            rw [univMuiBracket_factorial_smul_eq_leibniz hk]
      _ = k.factorial • (A.det • univMuiBracket hk) := smul_comm _ _ _
  have hiso := congrArg iso hfac
  rw [map_nsmul, map_nsmul, nsmul_right_inj (Nat.factorial_ne_zero k)] at hiso
  exact iso.injective hiso

end UniversalLift

/-! ### 3. Mùi Brackets on $P_n$ and Full $\mathrm{GL}_n / \mathrm{SL}_n$ Equivariance -/

section MuiBracketDefs

private lemma permOfDisjoint_sign_eq_muiShufflePerm {n k : ℕ} (hk : k ≤ n) (S : Finset (Fin n))
    (hS : S.card = k) :
    (Set.powersetCard.permOfDisjoint
        (s := (⟨S, Set.powersetCard.mem_iff.mpr hS⟩ : Set.powersetCard (Fin n) k))
        (t := (⟨Finset.univ \ S, Set.powersetCard.mem_iff.mpr (by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
            Fintype.card_fin, hS])⟩ : Set.powersetCard (Fin n) (n - k)))
        disjoint_sdiff_self_right).sign =
      (muiShufflePerm hk S hS).sign := by
  let hT : (Finset.univ \ S).card = n - k := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin, hS]
  let s : Set.powersetCard (Fin n) k := ⟨S, Set.powersetCard.mem_iff.mpr hS⟩
  let t : Set.powersetCard (Fin n) (n - k) := ⟨Finset.univ \ S, Set.powersetCard.mem_iff.mpr hT⟩
  let u : Set.powersetCard (Fin n) (k + (n - k)) :=
    Set.powersetCard.disjUnion (s := s) (t := t) disjoint_sdiff_self_right
  have hu_univ : (u : Finset (Fin n)) = Finset.univ := by
    ext x; simp [u, Set.powersetCard.disjUnion, s, t]
  let ou := Set.powersetCard.orderIsoOfFin u
  have hou_eq : ∀ j : Fin (k + (n - k)), (ou j : Fin n) = finCongr (Nat.add_sub_of_le hk) j :=
    fun j ↦ orderIsoOfFin_univ_eq (u : Finset (Fin n)) _ hu_univ j
  have hperm_eq :
      (finCongr (Nat.add_sub_of_le hk)).permCongr
        (Set.powersetCard.permOfDisjoint (s := s) (t := t) disjoint_sdiff_self_right) =
        muiShufflePerm hk S hS := by
    apply Equiv.ext; intro x
    rcases (splitIndexEquiv hk).surjective x with ⟨i | r, rfl⟩
    · have hcast : splitIndexEquiv hk (Sum.inl i) =
          finCongr (Nat.add_sub_of_le hk) (finSumFinEquiv (Sum.inl i)) := rfl
      rw [muiShufflePerm_inl, subsetSplitEquiv_inl, hcast, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
      let q : ↥(u : Finset (Fin n)) :=
        Equiv.Finset.disjUnionEquiv (s : Finset (Fin n)) (t : Finset (Fin n))
          disjoint_sdiff_self_right
          (((Set.powersetCard.orderIsoOfFin s).sumCongr (Set.powersetCard.orderIsoOfFin t))
            (Sum.inl i))
      have harg : (Set.powersetCard.permOfDisjoint (s := s) (t := t) disjoint_sdiff_self_right)
          (finSumFinEquiv (Sum.inl i)) = ou.symm q := by
        change ou.symm
          (Equiv.Finset.disjUnionEquiv (s : Finset (Fin n)) (t : Finset (Fin n))
            disjoint_sdiff_self_right
            (((Set.powersetCard.orderIsoOfFin s).sumCongr (Set.powersetCard.orderIsoOfFin t))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl i))))) = ou.symm q
        rw [Equiv.symm_apply_apply]
      rw [harg, ← hou_eq]
      exact congrArg Subtype.val (ou.apply_symm_apply q)
    · have hcast : splitIndexEquiv hk (Sum.inr r) =
          finCongr (Nat.add_sub_of_le hk) (finSumFinEquiv (Sum.inr r)) := rfl
      rw [muiShufflePerm_inr, subsetSplitEquiv_inr, hcast, Equiv.permCongr_apply,
        Equiv.symm_apply_apply]
      let q : ↥(u : Finset (Fin n)) :=
        Equiv.Finset.disjUnionEquiv (s : Finset (Fin n)) (t : Finset (Fin n))
          disjoint_sdiff_self_right
          (((Set.powersetCard.orderIsoOfFin s).sumCongr (Set.powersetCard.orderIsoOfFin t))
            (Sum.inr r))
      have harg : (Set.powersetCard.permOfDisjoint (s := s) (t := t) disjoint_sdiff_self_right)
          (finSumFinEquiv (Sum.inr r)) = ou.symm q := by
        change ou.symm
          (Equiv.Finset.disjUnionEquiv (s : Finset (Fin n)) (t : Finset (Fin n))
            disjoint_sdiff_self_right
            (((Set.powersetCard.orderIsoOfFin s).sumCongr (Set.powersetCard.orderIsoOfFin t))
              (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr r))))) = ou.symm q
        rw [Equiv.symm_apply_apply]
      rw [harg, ← hou_eq]
      exact congrArg Subtype.val (ou.apply_symm_apply q)
  rw [← hperm_eq, Equiv.Perm.sign_permCongr]

/-- Mùi's divided determinant $[k; e_{k+1}, \dots, e_n]$ in
`AlgebraicTopology.PolynomialExteriorAlgebra p (Fin n)`, defined directly as the signed
$k$-subset shuffle sum without dividing by $k!$ modulo $p$. -/
noncomputable def muiBracket (p : ℕ) {n : ℕ} (k : ℕ) (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    PolynomialExteriorAlgebra p (Fin n) :=
  ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    if hS : S.card = k then
      let hT : (Finset.univ \ S).card = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
          Fintype.card_fin, hS]
      let s : Set.powersetCard (Fin n) k := ⟨S, Set.powersetCard.mem_iff.mpr hS⟩
      let t : Set.powersetCard (Fin n) (n - k) :=
        ⟨Finset.univ \ S, Set.powersetCard.mem_iff.mpr hT⟩
      (((finCongr (Nat.add_sub_of_le hk)).permCongr
          (Set.powersetCard.permOfDisjoint (s := s) (t := t)
            disjoint_sdiff_self_right)).sign : ℤ) •
        (ExteriorAlgebra.ιMulti (ZMod p) k
            (fun i ↦ Finsupp.single (S.orderIsoOfFin hS i : Fin n) 1) ⊗ₜ[ZMod p]
          (Matrix.of fun (r c : Fin (n - k)) ↦
            (MvPolynomial.X ((Finset.univ \ S).orderIsoOfFin hT c : Fin n) :
              MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e r)).det)
    else 0

/-- Explicit unfolding of `muiBracket`. -/
theorem muiBracket_def (p : ℕ) {n : ℕ} (k : ℕ) (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    muiBracket p k hk e =
      ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        if hS : S.card = k then
          let hT : (Finset.univ \ S).card = n - k := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ,
              Fintype.card_fin, hS]
          let s : Set.powersetCard (Fin n) k := ⟨S, Set.powersetCard.mem_iff.mpr hS⟩
          let t : Set.powersetCard (Fin n) (n - k) :=
            ⟨Finset.univ \ S, Set.powersetCard.mem_iff.mpr hT⟩
          (((finCongr (Nat.add_sub_of_le hk)).permCongr
              (Set.powersetCard.permOfDisjoint (s := s) (t := t)
                disjoint_sdiff_self_right)).sign : ℤ) •
            (ExteriorAlgebra.ιMulti (ZMod p) k
                (fun i ↦ Finsupp.single (S.orderIsoOfFin hS i : Fin n) 1) ⊗ₜ[ZMod p]
              (Matrix.of fun (r c : Fin (n - k)) ↦
                (MvPolynomial.X ((Finset.univ \ S).orderIsoOfFin hT c : Fin n) :
                  MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e r)).det)
        else 0 := by
  rw [muiBracket]

/-- The unnormalized $n \times n$ Leibniz determinant in `PolynomialExteriorAlgebra p (Fin n)` with
$k$ repeated exterior rows $(x_0, \dots, x_{n-1})$ followed by polynomial Frobenius rows
$(y_0^{p^{e_r}}, \dots, y_{n-1}^{p^{e_r}})$. -/
noncomputable def muiLeibnizDet (p : ℕ) {n : ℕ} (k : ℕ) (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    PolynomialExteriorAlgebra p (Fin n) :=
  ∑ σ : Equiv.Perm (Fin n),
    (σ.sign : ℤ) •
      (ExteriorAlgebra.ιMulti (ZMod p) k
          (fun i ↦ Finsupp.single (σ (Fin.cast (Nat.add_sub_of_le hk)
            (finSumFinEquiv (Sum.inl i)))) 1) ⊗ₜ[ZMod p]
        ∏ r : Fin (n - k),
          (MvPolynomial.X (σ (Fin.cast (Nat.add_sub_of_le hk)
            (finSumFinEquiv (Sum.inr r)))) :
            MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e r))

/-- Explicit unfolding of `muiLeibnizDet`. -/
theorem muiLeibnizDet_def (p : ℕ) {n : ℕ} (k : ℕ) (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    muiLeibnizDet p k hk e =
      ∑ σ : Equiv.Perm (Fin n),
        (σ.sign : ℤ) •
          (ExteriorAlgebra.ιMulti (ZMod p) k
              (fun i ↦ Finsupp.single (σ (Fin.cast (Nat.add_sub_of_le hk)
                (finSumFinEquiv (Sum.inl i)))) 1) ⊗ₜ[ZMod p]
            ∏ r : Fin (n - k),
              (MvPolynomial.X (σ (Fin.cast (Nat.add_sub_of_le hk)
                (finSumFinEquiv (Sum.inr r)))) :
                MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e r)) := by
  rw [muiLeibnizDet]

/-- For $k = 0$, the Mùi bracket `[0; e_1, ..., e_n]` agrees with the polynomial determinant
`polyDet p e` embedded via `Algebra.TensorProduct.includeRight`. -/
theorem muiBracket_zero (p : ℕ) {n : ℕ} (e : Fin (n - 0) → ℕ) :
    muiBracket p 0 (Nat.zero_le n) e =
      Algebra.TensorProduct.includeRight
        (polyDet p (fun i ↦ e (Fin.cast (Nat.sub_zero n).symm i))) := by
  rw [muiBracket_def, Finset.powersetCard_zero, Finset.sum_singleton,
    dite_eq_left Finset.card_empty]
  dsimp only
  rw [Equiv.Perm.sign_permCongr,
    permOfDisjoint_sign_eq_muiShufflePerm (Nat.zero_le n) ∅ Finset.card_empty,
    muiShufflePerm_empty, Equiv.Perm.sign_one, Units.val_one, one_zsmul]
  have h1 : ExteriorAlgebra.ιMulti (ZMod p) 0
      (fun i ↦ Finsupp.single ((∅ : Finset (Fin n)).orderIsoOfFin Finset.card_empty i : Fin n)
        (1 : ZMod p)) = 1 := by
    rw [ExteriorAlgebra.ιMulti_apply]; simp
  rw [h1, ← Algebra.TensorProduct.includeRight_apply, polyDet_def]
  congr 1
  have heq : (Matrix.of fun (r c : Fin (n - 0)) ↦
      (MvPolynomial.X ((Finset.univ \ (∅ : Finset (Fin n))).orderIsoOfFin
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_empty]) c : Fin n) :
        MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e r)).det =
      (Matrix.of fun (i j : Fin n) ↦
        (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^
          (p ^ e (Fin.cast (Nat.sub_zero n).symm i))).det := by
    rw [← Matrix.det_reindex_self (finCongr (Nat.sub_zero n))]
    congr 1; apply Matrix.ext; intro i j
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
    have huniv : Finset.univ \ (∅ : Finset (Fin n)) = Finset.univ := by simp
    have hc : ((Finset.univ \ (∅ : Finset (Fin n))).orderIsoOfFin
        (by rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin, Finset.card_empty]) ((finCongr (Nat.sub_zero n)).symm j) : Fin n) =
        j := by
      rw [orderIsoOfFin_univ_eq (Finset.univ \ ∅) _ huniv]
      rfl
    rw [hc]
    rfl
  exact heq

private noncomputable def zmodCastLinearMap (p n : ℕ) : (Fin n →₀ ℤ) →ₗ[ℤ] (Fin n →₀ ZMod p) :=
  Finsupp.linearCombination ℤ fun j : Fin n ↦ Finsupp.single j (1 : ZMod p)

private lemma zmodCastLinearMap_single (p n : ℕ) (j : Fin n) :
    zmodCastLinearMap p n (Finsupp.single j 1) = Finsupp.single j (1 : ZMod p) := by
  simp [zmodCastLinearMap]

private noncomputable def zmodExtLift (p n : ℕ) :
    ExteriorAlgebra ℤ (Fin n →₀ ℤ) →ₐ[ℤ] ExteriorAlgebra (ZMod p) (Fin n →₀ ZMod p) :=
  ExteriorAlgebra.lift ℤ
    ⟨(ExteriorAlgebra.ι (ZMod p)).restrictScalars ℤ ∘ₗ zmodCastLinearMap p n,
      fun v ↦ by simp⟩

private lemma zmodExtLift_ι (p n : ℕ) (j : Fin n) :
    zmodExtLift p n (ExteriorAlgebra.ι ℤ (Finsupp.single j 1)) =
      ExteriorAlgebra.ι (ZMod p) (Finsupp.single j 1) := by
  rw [zmodExtLift, ExteriorAlgebra.lift_ι_apply]
  change (ExteriorAlgebra.ι (ZMod p)) (zmodCastLinearMap p n (Finsupp.single j 1)) = _
  rw [zmodCastLinearMap_single]

private noncomputable def specMuiHom (p : ℕ) {n k : ℕ} (e : Fin (n - k) → ℕ) :
    (ExteriorAlgebra ℤ (Fin n →₀ ℤ) ⊗[ℤ] MvPolynomial (Fin (n - k) × Fin n) ℤ) →ₐ[ℤ]
      PolynomialExteriorAlgebra p (Fin n) :=
  let leftHom : ExteriorAlgebra ℤ (Fin n →₀ ℤ) →ₐ[ℤ] PolynomialExteriorAlgebra p (Fin n) :=
    ((Algebra.TensorProduct.includeLeft :
      ExteriorAlgebra (ZMod p) (Fin n →₀ ZMod p) →ₐ[ZMod p]
        PolynomialExteriorAlgebra p (Fin n)).restrictScalars ℤ).comp (zmodExtLift p n)
  let rightHom : MvPolynomial (Fin (n - k) × Fin n) ℤ →ₐ[ℤ]
      PolynomialExteriorAlgebra p (Fin n) :=
    ((Algebra.TensorProduct.includeRight :
      MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p]
        PolynomialExteriorAlgebra p (Fin n)).restrictScalars ℤ).comp
      (MvPolynomial.aeval (R := ℤ) fun (rj : Fin (n - k) × Fin n) ↦
        (MvPolynomial.X rj.2 : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e rj.1))
  Algebra.TensorProduct.lift leftHom rightHom fun a g ↦ by
    have hR : ∃ f : MvPolynomial (Fin n) (ZMod p),
        rightHom g = Algebra.TensorProduct.includeRight f := ⟨_, rfl⟩
    rcases hR with ⟨f, hf⟩
    have hL : ∃ c : ExteriorAlgebra (ZMod p) (Fin n →₀ ZMod p),
        leftHom a = c ⊗ₜ[ZMod p] (1 : MvPolynomial (Fin n) (ZMod p)) := ⟨_, rfl⟩
    rcases hL with ⟨c, hc⟩
    rw [hf, hc, Algebra.TensorProduct.includeRight_apply]
    simp [Commute, SemiconjBy, Algebra.TensorProduct.tmul_mul_tmul]

private lemma specMuiHom_extProd (p : ℕ) {n k : ℕ} (e : Fin (n - k) → ℕ) (f : Fin k → Fin n)
    (g : MvPolynomial (Fin (n - k) × Fin n) ℤ) :
    specMuiHom p e
        (ExteriorAlgebra.ιMulti ℤ k (fun i ↦ Finsupp.single (f i) 1) ⊗ₜ[ℤ] g) =
      ExteriorAlgebra.ιMulti (ZMod p) k (fun i ↦ Finsupp.single (f i) 1) ⊗ₜ[ZMod p]
        (MvPolynomial.aeval (R := ℤ) (fun (rj : Fin (n - k) × Fin n) ↦
          (MvPolynomial.X rj.2 : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e rj.1)) g) := by
  rw [specMuiHom, Algebra.TensorProduct.lift_tmul]
  dsimp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
  have hL : zmodExtLift p n (ExteriorAlgebra.ιMulti ℤ k fun i ↦ Finsupp.single (f i) 1) =
      ExteriorAlgebra.ιMulti (ZMod p) k (fun i ↦ Finsupp.single (f i) 1) := by
    rw [ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, map_list_prod, List.map_ofFn]
    exact congrArg List.prod (congrArg List.ofFn (funext fun i ↦ zmodExtLift_ι p n (f i)))
  rw [hL, Algebra.TensorProduct.includeLeft_apply, Algebra.TensorProduct.includeRight_apply,
    Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

private lemma specMuiHom_univMuiBracket (p : ℕ) {n k : ℕ} (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    specMuiHom p e (univMuiBracket hk) = muiBracket p k hk e := by
  rw [univMuiBracket, muiBracket_def, map_sum]
  apply Finset.sum_congr rfl; intro S _
  by_cases hS : S.card = k
  · rw [dite_eq_left hS, dite_eq_left hS]
    dsimp only
    rw [map_zsmul, Equiv.Perm.sign_permCongr, permOfDisjoint_sign_eq_muiShufflePerm hk S hS]
    congr 1
    rw [specMuiHom_extProd]
    have hL : (fun i : Fin k ↦ Finsupp.single (subsetSplitEquiv S hS (Sum.inl i)) (1 : ZMod p)) =
        (fun i : Fin k ↦ Finsupp.single (S.orderIsoOfFin hS i : Fin n) (1 : ZMod p)) := by
      ext i; rw [subsetSplitEquiv_inl]; rfl
    rw [hL]
    congr 1
    rw [univSubdet, AlgHom.map_det]
    congr 1; apply Matrix.ext; intro r c
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, MvPolynomial.aeval_X,
      subsetSplitEquiv_inr]
    rfl
  · rw [dite_eq_right hS, dite_eq_right hS, map_zero]

private lemma specMuiHom_univMuiLeibniz (p : ℕ) {n k : ℕ} (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    specMuiHom p e (univMuiLeibniz hk) = muiLeibnizDet p k hk e := by
  rw [univMuiLeibniz, muiLeibnizDet_def, map_sum]
  apply Finset.sum_congr rfl; intro σ _
  rw [map_zsmul]
  congr 1
  rw [specMuiHom_extProd, map_prod]
  congr 1
  apply Finset.prod_congr rfl; intro r _
  simp [splitIndexEquiv]

/-- Factorial bridge relating `muiBracket` and the unnormalized Leibniz determinant:
`k! • muiBracket p k hk e = muiLeibnizDet p k hk e`. -/
theorem muiBracket_factorial_smul_eq_leibniz (p : ℕ) {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (e : Fin (n - k) → ℕ) :
    k.factorial • muiBracket p k hk e = muiLeibnizDet p k hk e := by
  rw [← specMuiHom_univMuiBracket p hk e, ← map_nsmul,
    univMuiBracket_factorial_smul_eq_leibniz hk, specMuiHom_univMuiLeibniz p hk e]

private lemma frobenius_pow_zmod_mv (p : ℕ) [Fact p.Prime] {n : ℕ} (e : ℕ)
    (f : MvPolynomial (Fin n) (ZMod p)) :
    (FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p)) ^ e) f = f ^ (p ^ e) := by
  rw [TauCeti.FiniteField.frobeniusAlgHom_pow_apply, Nat.card_zmod]

/-- Full $\mathrm{GL}_n(\mathbb{F}_p)$-semi-invariance of the Mùi bracket `[k; e_{k+1}, ..., e_n]`
for every $0 \le k \le n$ (including $k \ge p$):
$\sigma \cdot [k; e_{k+1}, \dots, e_n] = \det(\sigma) \cdot [k; e_{k+1}, \dots, e_n]$. -/
theorem generalLinearExtPolyAlgHom_muiBracket (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.GeneralLinearGroup (Fin n) (ZMod p)) (k : ℕ) (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    generalLinearExtPolyAlgHom p σ (muiBracket p k hk e) =
      (Matrix.GeneralLinearGroup.det σ : ZMod p) • muiBracket p k hk e := by
  let A : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j ↦ ((σ : Matrix (Fin n) (Fin n) (ZMod p)) i j).val
  have hA_cast : ∀ i j : Fin n, (A i j : ZMod p) = (σ : Matrix (Fin n) (Fin n) (ZMod p)) i j :=
    fun i j ↦ by simp [A]
  have hcomm :
      ((generalLinearExtPolyAlgHom p σ).restrictScalars ℤ).comp (specMuiHom p e) =
        (specMuiHom p e).comp (univMatAct A) := by
    apply Algebra.TensorProduct.ext
    · apply ExteriorAlgebra.hom_ext
      apply Finsupp.lhom_ext; intro j c
      have hsingle : Finsupp.single j c = c • Finsupp.single j (1 : ℤ) := by simp
      rw [hsingle, map_smul, map_smul]
      congr 1
      simp only [AlgHom.comp_toLinearMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
        AlgHom.restrictScalars_apply, univMatAct, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.map_tmul, ExteriorAlgebra.map_apply_ι, map_one,
        Finsupp.linearCombination_single, one_smul]
      have h1 : specMuiHom p e (ExteriorAlgebra.ι ℤ (Finsupp.single j 1) ⊗ₜ[ℤ] 1) =
          extGen p j := by
        rw [specMuiHom, Algebra.TensorProduct.lift_tmul]
        dsimp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
        rw [zmodExtLift_ι, map_one, Algebra.TensorProduct.includeLeft_apply,
          Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, mul_one, ← extGen_def]
      rw [h1, generalLinearExtPolyAlgHom_extGen, map_sum, TensorProduct.sum_tmul, map_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [map_smul, ← TensorProduct.smul_tmul', map_smul, specMuiHom,
        Algebra.TensorProduct.lift_tmul]
      dsimp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      rw [zmodExtLift_ι, map_one, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, mul_one, ← extGen_def, ← Int.cast_smul_eq_zsmul (ZMod p), hA_cast]
    · apply MvPolynomial.algHom_ext; rintro ⟨r, j⟩
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply,
        Algebra.TensorProduct.includeRight_apply, univMatAct, Algebra.TensorProduct.map_tmul,
        map_one, MvPolynomial.aeval_X]
      have h1 : specMuiHom p e
          ((1 : ExteriorAlgebra ℤ (Fin n →₀ ℤ)) ⊗ₜ[ℤ] MvPolynomial.X (r, j)) =
          polyGen p j ^ (p ^ e r) := by
        rw [specMuiHom, Algebra.TensorProduct.lift_tmul]
        simp [Algebra.TensorProduct.includeRight_apply, polyGen_def, map_pow]
      rw [h1, map_pow, generalLinearExtPolyAlgHom_polyGen]
      have hfrob : (∑ l : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) l j • polyGen p l) ^
          (p ^ e r) =
          ∑ l : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) l j • polyGen p l ^ (p ^ e r) := by
        have hpoly : (∑ l : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) l j •
            (MvPolynomial.X l : MvPolynomial (Fin n) (ZMod p))) ^ (p ^ e r) =
            ∑ l : Fin n, (σ : Matrix (Fin n) (Fin n) (ZMod p)) l j •
              (MvPolynomial.X l : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e r) := by
          rw [← frobenius_pow_zmod_mv p (e r), map_sum]
          apply Finset.sum_congr rfl; intro l _
          rw [map_smul, frobenius_pow_zmod_mv]
        have hincl := congrArg (Algebra.TensorProduct.includeRight :
          MvPolynomial (Fin n) (ZMod p) →ₐ[ZMod p] PolynomialExteriorAlgebra p (Fin n)) hpoly
        simpa only [map_pow, map_sum, map_smul, includeRight_X_eq_polyGen] using hincl
      rw [hfrob, TensorProduct.tmul_sum, map_sum]
      apply Finset.sum_congr rfl; intro l _
      rw [TensorProduct.tmul_smul, map_smul, specMuiHom, Algebra.TensorProduct.lift_tmul]
      dsimp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply]
      rw [map_one, Algebra.TensorProduct.includeLeft_apply,
        Algebra.TensorProduct.includeRight_apply,
        Algebra.TensorProduct.tmul_mul_tmul, one_mul, one_mul, MvPolynomial.aeval_X]
      dsimp only
      rw [← Algebra.TensorProduct.includeRight_apply, map_pow, includeRight_X_eq_polyGen,
        ← Int.cast_smul_eq_zsmul (ZMod p), hA_cast]
  have happ := DFunLike.congr_fun hcomm (univMuiBracket hk)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.restrictScalars_apply,
    specMuiHom_univMuiBracket, univMatAct_univMuiBracket hk A, map_zsmul,
    specMuiHom_univMuiBracket, ← Int.cast_smul_eq_zsmul (ZMod p)] at happ
  rw [happ]
  congr 1
  rw [Matrix.GeneralLinearGroup.val_det_apply, Int.cast_det]
  congr 1; ext i j; exact hA_cast i j

/-- Full $\mathrm{SL}_n(\mathbb{F}_p)$-invariance of the Mùi bracket `[k; e_{k+1}, ..., e_n]`
for every $0 \le k \le n$. -/
theorem specialLinearExtPolyAlgHom_muiBracket (p : ℕ) [Fact p.Prime] {n : ℕ}
    (σ : Matrix.SpecialLinearGroup (Fin n) (ZMod p)) (k : ℕ) (hk : k ≤ n) (e : Fin (n - k) → ℕ) :
    specialLinearExtPolyAlgHom p σ (muiBracket p k hk e) = muiBracket p k hk e := by
  rw [specialLinearExtPolyAlgHom_def, generalLinearExtPolyAlgHom_muiBracket,
    Matrix.SpecialLinearGroup.coeToGL_det, Units.val_one, one_smul]

end MuiBracketDefs

/-! ### 4. Upper Dickson Determinants $L_{n, s}$, Divisibility, and $L_{n, s} = Q_{n, s} L_n$ -/

section DicksonUpperL

/-- The upper Dickson determinant $L_{n, s} = [0, 1, \dots, \hat{s}, \dots, n]$ in
$(\mathbb{Z}/p\mathbb{Z})[y_0, \dots, y_{n-1}]$ for $0 \le s \le n$. -/
noncomputable def dicksonUpperL (p n s : ℕ) : MvPolynomial (Fin n) (ZMod p) :=
  polyDet p (fun i : Fin n ↦ if (i : ℕ) < s then (i : ℕ) else (i : ℕ) + 1)

/-- Explicit unfolding of `dicksonUpperL`. -/
theorem dicksonUpperL_def (p n s : ℕ) :
    dicksonUpperL p n s =
      polyDet p (fun i : Fin n ↦ if (i : ℕ) < s then (i : ℕ) else (i : ℕ) + 1) := by
  rw [dicksonUpperL]

/-- Convention $L_0 = [\emptyset] = 1$. -/
@[simp] theorem dicksonUpperL_zero (p s : ℕ) : dicksonUpperL p 0 s = 1 := by
  rw [dicksonUpperL_def, polyDet_zero]

/-- At $s = n$, $L_{n, n}$ equals the universal Moore determinant $L_n$. -/
theorem dicksonUpperL_self (p : ℕ) [Fact p.Prime] (n : ℕ) :
    dicksonUpperL p n n = MvPolynomial.mooreDetPoly (ZMod p) n := by
  rw [dicksonUpperL_def, ← polyDet_eq_mooreDetPoly]
  congr 1; ext i
  rw [ite_eq_left i.is_lt]

private lemma X_pow_prime_pow_n_eq (p : ℕ) [Fact p.Prime] (n : ℕ) (j : Fin n) :
    (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ n) =
      ∑ i : Fin n,
        ((-1) ^ (n - (i : ℕ) + 1) * MvPolynomial.dicksonInvariant (ZMod p) n i) *
          (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (i : ℕ)) := by
  have hev : (MvPolynomial.dicksonSubspacePoly (ZMod p) n).eval
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) = 0 := by
    rw [MvPolynomial.dicksonSubspacePoly_def, Polynomial.eval_prod]
    apply Finset.prod_eq_zero (Finset.mem_univ (Pi.single j (1 : ZMod p)))
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.sum_eq_single j]
    · simp
    · intro l _ hne; simp [Pi.single_eq_of_ne hne]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [MvPolynomial.dicksonSubspacePoly_eq_X_pow_add_sum, ZMod.card,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_finsetSum] at hev
  have hsum : (∑ i : Fin n,
      (Polynomial.C ((-1) ^ (n - (i : ℕ)) * MvPolynomial.dicksonInvariant (ZMod p) n i) *
        Polynomial.X ^ (p ^ (i : ℕ))).eval (MvPolynomial.X j)) =
      ∑ i : Fin n,
        ((-1) ^ (n - (i : ℕ)) * MvPolynomial.dicksonInvariant (ZMod p) n i) *
          (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (i : ℕ)) := by
    apply Finset.sum_congr rfl; intro i _
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  rw [hsum, add_eq_zero_iff_eq_neg, ← Finset.sum_neg_distrib] at hev
  refine hev.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [pow_succ, mul_neg, mul_one]; ring

private lemma exists_row_coeffs_X_pow_prime_pow (p : ℕ) [Fact p.Prime] (n : ℕ) (m : ℕ) :
    ∃ a : Fin n → MvPolynomial (Fin n) (ZMod p), ∀ j : Fin n,
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ m) =
        ∑ i : Fin n, a i * (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (i : ℕ)) := by
  induction m with
  | zero =>
    by_cases hn : 0 < n
    · refine ⟨Pi.single ⟨0, hn⟩ 1, fun j ↦ ?_⟩
      rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp
      · intro i _ hne; simp [Pi.single_eq_of_ne hne]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · refine ⟨fun _ ↦ 0, fun j ↦ Fin.elim0 (Fin.cast (by omega) j)⟩
  | succ m ih =>
    by_cases hn : 0 < n
    · rcases ih with ⟨a, ha⟩
      let iLast : Fin n := ⟨n - 1, Nat.sub_lt hn one_pos⟩
      let iZero : Fin n := ⟨0, hn⟩
      let top : MvPolynomial (Fin n) (ZMod p) := a iLast ^ p
      refine ⟨fun i ↦
        (if h0 : (i : ℕ) = 0 then 0 else a ⟨(i : ℕ) - 1, by omega⟩ ^ p) +
          top * ((-1) ^ (n - (i : ℕ) + 1) * MvPolynomial.dicksonInvariant (ZMod p) n i),
        fun j ↦ ?_⟩
      have hpow : (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (m + 1)) =
          ((MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ m)) ^ p := by
        rw [pow_succ, pow_mul]
      have hfrob1 : ∀ f : MvPolynomial (Fin n) (ZMod p),
          FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p)) f = f ^ p :=
        fun f ↦ by rw [← pow_one (FiniteField.frobeniusAlgHom _ _), frobenius_pow_zmod_mv, pow_one]
      rw [hpow, ha j, ← hfrob1, map_sum]
      have hterm : ∀ i : Fin n,
          FiniteField.frobeniusAlgHom (ZMod p) (MvPolynomial (Fin n) (ZMod p))
            (a i * MvPolynomial.X j ^ (p ^ (i : ℕ))) =
            a i ^ p * MvPolynomial.X j ^ (p ^ ((i : ℕ) + 1)) := fun i ↦ by
        rw [map_mul, hfrob1, hfrob1, ← pow_mul, ← pow_succ]
      simp_rw [hterm]
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iLast)]
      have hlast : a iLast ^ p *
          (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ ((iLast : ℕ) + 1)) =
          ∑ i : Fin n,
            (top * ((-1) ^ (n - (i : ℕ) + 1) * MvPolynomial.dicksonInvariant (ZMod p) n i)) *
              (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (i : ℕ)) := by
        have hidx : (iLast : ℕ) + 1 = n := Nat.sub_add_cancel hn
        rw [hidx, X_pow_prime_pow_n_eq p n j, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        change top * _ = _; ring
      have hshift :
          (∑ i ∈ Finset.univ.erase iLast,
            a i ^ p * (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ ((i : ℕ) + 1))) =
          ∑ i : Fin n,
            (if h0 : (i : ℕ) = 0 then 0 else a ⟨(i : ℕ) - 1, by omega⟩ ^ p) *
              (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (i : ℕ)) := by
        symm
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ iZero)]
        have h0val : (if h0 : (iZero : ℕ) = 0 then (0 : MvPolynomial (Fin n) (ZMod p))
            else a ⟨(iZero : ℕ) - 1, by omega⟩ ^ p) *
            (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ (iZero : ℕ)) = 0 := by
          simp [iZero]
        rw [h0val, zero_add]
        refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ) - 1, by omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hne0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw [Finset.mem_erase]
          refine ⟨fun heq ↦ ?_, Finset.mem_univ _⟩
          have hval := congrArg Fin.val heq
          have hi_lt : (i : ℕ) < n := i.is_lt
          change (i : ℕ) - 1 = n - 1 at hval
          omega
        · intro i₁ hi₁ i₂ hi₂ heq
          have hne₁ : (i₁ : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₁).1 (Fin.ext h)
          have hne₂ : (i₂ : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi₂).1 (Fin.ext h)
          have hpos₁ : 0 < (i₁ : ℕ) := Nat.pos_of_ne_zero hne₁
          have hpos₂ : 0 < (i₂ : ℕ) := Nat.pos_of_ne_zero hne₂
          have hval := congrArg Fin.val heq
          change (i₁ : ℕ) - 1 = (i₂ : ℕ) - 1 at hval
          exact Fin.ext (by omega)
        · intro i hi
          have hne_last : (i : ℕ) ≠ n - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          have hi_lt : (i : ℕ) < n := i.is_lt
          refine ⟨⟨(i : ℕ) + 1, by omega⟩, Finset.mem_erase.mpr ⟨fun h ↦ ?_, Finset.mem_univ _⟩,
            Fin.ext (by simp)⟩
          have hv := congrArg Fin.val h
          simp [iZero] at hv
        · intro i hi
          have hne0 : (i : ℕ) ≠ 0 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
          rw [dite_eq_right hne0]
          have hadd : (i : ℕ) - 1 + 1 = (i : ℕ) := Nat.sub_add_cancel (Nat.pos_of_ne_zero hne0)
          simp [hadd]
      rw [hlast, hshift, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i _
      rw [add_mul, add_comm]
    · refine ⟨fun _ ↦ 0, fun j ↦ Fin.elim0 (Fin.cast (by omega) j)⟩

/-- For any exponent tuple `e : Fin n → ℕ` and prime `p`, the Moore determinant
`MvPolynomial.mooreDetPoly (ZMod p) n` divides `polyDet p e` in
`MvPolynomial (Fin n) (ZMod p)`. -/
theorem mooreDetPoly_dvd_polyDet (p : ℕ) [Fact p.Prime] {n : ℕ} (e : Fin n → ℕ) :
    MvPolynomial.mooreDetPoly (ZMod p) n ∣ polyDet p e := by
  classical
  choose A hA using fun i : Fin n ↦ exists_row_coeffs_X_pow_prime_pow p n (e i)
  have hmat : (Matrix.of fun (i j : Fin n) ↦
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^ (p ^ e i)) =
      Matrix.of A * Matrix.frobeniusMooreMatrix p MvPolynomial.X := by
    apply Matrix.ext; intro i j
    rw [Matrix.of_apply, Matrix.mul_apply, hA i j]
    apply Finset.sum_congr rfl; intro k _
    simp [Matrix.frobeniusMooreMatrix_apply]
  refine ⟨(Matrix.of A).det, ?_⟩
  rw [polyDet_def, hmat, Matrix.det_mul, MvPolynomial.mooreDetPoly_def,
    Matrix.frobeniusMooreDet_def, ZMod.card, mul_comm]

/-- For $0 \le s < n$, the upper Dickson determinant satisfies
$L_{n, s} = Q_{n, s} L_n$ with exact $+1$ sign. -/
theorem dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly (p : ℕ) [Fact p.Prime] {n s : ℕ}
    (hs : s < n) :
    dicksonUpperL p n s =
      MvPolynomial.dicksonInvariant (ZMod p) n ⟨s, hs⟩ * MvPolynomial.mooreDetPoly (ZMod p) n := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le s) hs
  let A : Matrix (Fin n) (Fin n) (MvPolynomial (Fin n) (ZMod p)) :=
    Matrix.of fun (r k : Fin n) ↦
      if (r : ℕ) < n - 1 then
        if (k : ℕ) = (if (r : ℕ) < s then (r : ℕ) else (r : ℕ) + 1) then 1 else 0
      else
        (-1) ^ (n - (k : ℕ) + 1) * MvPolynomial.dicksonInvariant (ZMod p) n k
  have hmat : (Matrix.of fun (r j : Fin n) ↦
      (MvPolynomial.X j : MvPolynomial (Fin n) (ZMod p)) ^
        (p ^ (if (r : ℕ) < s then (r : ℕ) else (r : ℕ) + 1))) =
      A * Matrix.frobeniusMooreMatrix p MvPolynomial.X := by
    apply Matrix.ext; intro r j
    rw [Matrix.of_apply, Matrix.mul_apply]
    by_cases hr : (r : ℕ) < n - 1
    · have htarget_lt : (if (r : ℕ) < s then (r : ℕ) else (r : ℕ) + 1) < n := by
        split_ifs <;> omega
      let idx : Fin n := ⟨if (r : ℕ) < s then (r : ℕ) else (r : ℕ) + 1, htarget_lt⟩
      rw [Finset.sum_eq_single idx]
      · simp [A, hr, idx, Matrix.frobeniusMooreMatrix_apply]
      · intro k _ hne
        have hne' : (k : ℕ) ≠ (if (r : ℕ) < s then (r : ℕ) else (r : ℕ) + 1) :=
          fun h ↦ hne (Fin.ext h)
        simp [A, hr, hne']
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
    · have hr_eq : (r : ℕ) = n - 1 := by omega
      have hrs : ¬ (r : ℕ) < s := by omega
      have hpow_eq : (if (r : ℕ) < s then (r : ℕ) else (r : ℕ) + 1) = n := by
        rw [ite_eq_right hrs, hr_eq, Nat.sub_add_cancel hn]
      rw [hpow_eq, X_pow_prime_pow_n_eq p n j]
      apply Finset.sum_congr rfl; intro k _
      simp [A, hr, Matrix.frobeniusMooreMatrix_apply]
  have hdetA : A.det = MvPolynomial.dicksonInvariant (ZMod p) n ⟨s, hs⟩ := by
    let m := n - 1
    have hm : n = m + 1 := (Nat.sub_add_cancel hn).symm
    let A' : Matrix (Fin (m + 1)) (Fin (m + 1)) (MvPolynomial (Fin n) (ZMod p)) :=
      Matrix.reindex (finCongr hm) (finCongr hm) A
    have hdet_eq : A.det = A'.det := (Matrix.det_reindex_self (finCongr hm) A).symm
    rw [hdet_eq, Matrix.det_succ_row A' (Fin.last m)]
    let ks : Fin (m + 1) := ⟨s, by omega⟩
    rw [Finset.sum_eq_single ks]
    · have hsgn : (-1 : MvPolynomial (Fin n) (ZMod p)) ^ ((Fin.last m : ℕ) + (ks : ℕ)) *
          A' (Fin.last m) ks = MvPolynomial.dicksonInvariant (ZMod p) n ⟨s, hs⟩ := by
        have hval : A' (Fin.last m) ks =
            (-1) ^ (n - s + 1) * MvPolynomial.dicksonInvariant (ZMod p) n ⟨s, hs⟩ := by
          simp [A', A, ks, m]
        rw [hval, Fin.val_last]
        have hks : (ks : ℕ) = s := rfl
        rw [hks, ← mul_assoc, ← pow_add]
        have heven : Even ((m + s) + (n - s + 1)) := by
          use n; omega
        rw [heven.neg_one_pow, one_mul]
      have hminor : (A'.submatrix (Fin.last m).succAbove ks.succAbove).det = 1 := by
        have hsub : A'.submatrix (Fin.last m).succAbove ks.succAbove = 1 := by
          apply Matrix.ext; intro i j
          rw [Matrix.submatrix_apply, Fin.succAbove_last]
          have hi_lt : (i : ℕ) < n - 1 := i.is_lt
          have hks_val : (ks : ℕ) = s := rfl
          have hjs : (ks.succAbove j : ℕ) = if (j : ℕ) < s then (j : ℕ) else (j : ℕ) + 1 := by
            rcases lt_or_ge j.castSucc ks with h | h
            · rw [Fin.succAbove_of_castSucc_lt _ _ h]
              have hj_lt : (j : ℕ) < s := h
              simp [hj_lt]
            · rw [Fin.succAbove_of_le_castSucc _ _ h]
              have hj_val : (j.castSucc : ℕ) = (j : ℕ) := rfl
              have hj_ge : ¬ (j : ℕ) < s := by
                have h' : (ks : ℕ) ≤ (j.castSucc : ℕ) := h
                omega
              simp [hj_ge]
          simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
            finCongr_apply]
          dsimp only [A]
          rw [Matrix.of_apply]
          have hrow : ((Fin.cast hm.symm i.castSucc : Fin n) : ℕ) = (i : ℕ) := rfl
          have hcol : ((Fin.cast hm.symm (ks.succAbove j) : Fin n) : ℕ) =
              (ks.succAbove j : ℕ) := rfl
          change (if ((Fin.cast hm.symm i.castSucc : Fin n) : ℕ) < n - 1 then
              if ((Fin.cast hm.symm (ks.succAbove j) : Fin n) : ℕ) =
                if ((Fin.cast hm.symm i.castSucc : Fin n) : ℕ) < s then
                  ((Fin.cast hm.symm i.castSucc : Fin n) : ℕ)
                else ((Fin.cast hm.symm i.castSucc : Fin n) : ℕ) + 1
              then (1 : MvPolynomial (Fin n) (ZMod p)) else 0
            else _) = (1 : Matrix (Fin m) (Fin m) _) i j
          rw [hrow, hcol, ite_eq_left hi_lt, hjs]
          by_cases his : (i : ℕ) < s
          · rw [ite_eq_left his]
            by_cases hij : i = j
            · subst hij; rw [ite_eq_left his, ite_eq_left rfl, Matrix.one_apply_eq]
            · rw [Matrix.one_apply_ne hij, ite_eq_right]
              intro h; apply hij; exact Fin.ext (by split_ifs at h <;> omega)
          · rw [ite_eq_right his]
            by_cases hij : i = j
            · subst hij; rw [ite_eq_right his, ite_eq_left rfl, Matrix.one_apply_eq]
            · rw [Matrix.one_apply_ne hij, ite_eq_right]
              intro h; apply hij; exact Fin.ext (by split_ifs at h <;> omega)
        rw [hsub, Matrix.det_one]
      rw [hminor, mul_one, hsgn]
    · intro k _ hne
      have hks_val : (ks : ℕ) = s := rfl
      have hk_ne : (k : ℕ) ≠ s := fun h ↦ hne (Fin.ext (by omega))
      have hk_lt : (k : ℕ) < m + 1 := k.is_lt
      have hs_le : s ≤ m := by omega
      have hminor0 : (A'.submatrix (Fin.last m).succAbove k.succAbove).det = 0 := by
        let badRow : Fin m :=
          if hks' : (k : ℕ) < s then ⟨k, by omega⟩ else ⟨(k : ℕ) - 1, by omega⟩
        refine Matrix.det_eq_zero_of_row_eq_zero badRow fun j ↦ ?_
        rw [Matrix.submatrix_apply, Fin.succAbove_last]
        have hi_lt : (badRow : ℕ) < n - 1 := badRow.is_lt
        simp only [A', Matrix.reindex_apply, Matrix.submatrix_apply, finCongr_symm,
          finCongr_apply]
        dsimp only [A]
        rw [Matrix.of_apply]
        change (if ((badRow : ℕ)) < n - 1 then _ else _) = 0
        rw [ite_eq_left hi_lt, ite_eq_right]
        intro heq
        have hj_ne : (k.succAbove j : ℕ) ≠ (k : ℕ) := Fin.succAbove_ne k j ∘ Fin.ext
        change (k.succAbove j : ℕ) =
          if (badRow : ℕ) < s then (badRow : ℕ) else (badRow : ℕ) + 1 at heq
        by_cases hks : (k : ℕ) < s
        · have hbad : (badRow : ℕ) = (k : ℕ) := by simp [badRow, hks]
          rw [hbad, ite_eq_left hks] at heq
          exact hj_ne heq
        · have hbad : (badRow : ℕ) = (k : ℕ) - 1 := by simp [badRow, hks]
          have hnot : ¬ (badRow : ℕ) < s := by omega
          rw [ite_eq_right hnot, hbad] at heq
          have hkpos : 0 < (k : ℕ) := by omega
          rw [Nat.sub_add_cancel hkpos] at heq
          exact hj_ne heq
      rw [hminor0, mul_zero]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ _))
  rw [dicksonUpperL_def, polyDet_def, hmat, Matrix.det_mul, hdetA,
    MvPolynomial.mooreDetPoly_def, Matrix.frobeniusMooreDet_def, ZMod.card]

/-- Uniqueness of the Dickson invariant as the exact quotient $Q_{n, s} = L_{n, s} / L_n$ in the
integral domain $(\mathbb{Z}/p\mathbb{Z})[y_0, \dots, y_{n-1}]$. -/
theorem dicksonInvariant_eq_exactQuot (p : ℕ) [Fact p.Prime] {n s : ℕ} (hs : s < n)
    {q : MvPolynomial (Fin n) (ZMod p)}
    (hq : q * MvPolynomial.mooreDetPoly (ZMod p) n = dicksonUpperL p n s) :
    q = MvPolynomial.dicksonInvariant (ZMod p) n ⟨s, hs⟩ := by
  rw [dicksonUpperL_eq_dicksonInvariant_mul_mooreDetPoly p hs] at hq
  exact mul_right_cancel₀ (MvPolynomial.mooreDetPoly_ne_zero (ZMod p) n) hq

end DicksonUpperL

/-! ### 5. Section 1 Cartan-Formula Sign Discrepancy (`main.tex:59-61`) -/

section CartanFormula

/-- Formalization note for Section 1 (`main.tex:59-61`, citing Mùi [3]): the literal sign-free
Cartan formula $\mathrm{St}^{S, R}(u v) = \sum_{S_1 \sqcup S_2 = S,\, R_1 + R_2 = R}
\mathrm{St}^{S_1, R_1}(u)\,\mathrm{St}^{S_2, R_2}(v)$ fails on $P_n$ whenever $p \ne 2$,
$n \ge 2$, and $S \ne \emptyset$: at $S = \{0\}$, $R = 0$, $u = x_0$, $v = x_1$, the
exterior Koszul sign gives $\mathrm{St}^{\{0\}, 0}(x_0 x_1) = y_0 x_1 - x_0 y_1 \ne
y_0 x_1 + x_0 y_1$. Sharp repairs are proved in
`AlgebraicTopology.milnorOp_mul_of_mem_exteriorPower` (full Koszul/shuffle-signed Cartan
formula) and `AlgebraicTopology.milnorOp_empty_mul` ($S = \emptyset$ sign-free case). -/
theorem cartan_sign_free_disproof (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) {n : ℕ} (hn : 2 ≤ n) :
    ¬ (∀ (S : Finset ℕ) (R : ℕ+ →₀ ℕ) (u v : PolynomialExteriorAlgebra p (Fin n)),
      milnorOp p S R (u * v) =
        ∑ S₁ ∈ S.powerset, ∑ x ∈ Finset.antidiagonal R,
          milnorOp p S₁ x.1 u * milnorOp p (S \ S₁) x.2 v) := by
  intro h
  let j : Fin n := ⟨0, by omega⟩
  let k : Fin n := ⟨1, by omega⟩
  have hjk : j ≠ k := fun heq ↦ Nat.zero_ne_one (congrArg Fin.val heq)
  have hspec := h {0} 0 (extGen p j) (extGen p k)
  have hwit := (milnorOp_singleton_extGen_mul_witness p hp hjk).2.2
  have hpow : ({0} : Finset ℕ).powerset = {∅, {0}} := by decide
  have hne : (∅ : Finset ℕ) ≠ {0} := Finset.empty_ne_singleton 0
  rw [hpow, Finset.sum_insert (Finset.notMem_singleton.mpr hne), Finset.sum_singleton,
    Finsupp.antidiagonal_zero, Finset.sum_singleton, Finset.sum_singleton] at hspec
  simp only [Finset.sdiff_empty, Finset.sdiff_self] at hspec
  rw [add_comm] at hspec
  exact hwit hspec

end CartanFormula

end Papers.arxiv_1710_05326
end
