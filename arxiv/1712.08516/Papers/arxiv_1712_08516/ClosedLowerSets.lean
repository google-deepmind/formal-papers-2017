module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hans-Jürgen Bandelt and Maurice Pouzet,
"A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free monoid over an
ordered alphabet $\Lambda$", arXiv:1712.08516 (v1), https://arxiv.org/abs/1712.08516.
Original paper copyright (c) 2017 Hans-Jürgen Bandelt and Maurice Pouzet, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Order.UpperLower.NoetherianPoset
public import Papers.arxiv_1712_08516.Defs

import Mathlib.Data.Multiset.DershowitzManna

/-!
# Closed Lower Sets of the Free Ordered Monoid $\Lambda^{\ast}$

Complete formalization of Section 3 (*Closed lower sets*, lines 501–709) of Hans-Jürgen Bandelt and
Maurice Pouzet, *A syntactic approach to the MacNeille completion of $\Lambda^{\ast}$, the free
monoid over an ordered alphabet $\Lambda$* (`arXiv:1712.08516v1`), establishing:

1. **Higman's theorem on $\Lambda^{\ast}$ and its lattice consequences**: well-quasi-ordering of
   `FreeOrderedMonoid Λ`, descending chain condition on `LowerSet (FreeOrderedMonoid Λ)`, finite
   generation of all upper sets in `FreeOrderedMonoid Λ`, descending chain condition on the
   MacNeille completion `DedekindCut (FreeOrderedMonoid Λ)`, and separation from well-quasi-ordering
   on the infinite discrete antichain `Order.DiscreteAntichain ℕ`.
2. **Birkhoff's finitely-generated lower-set theorem**: on any well-founded partially ordered set
   `P`, the subtype `{S : Set P // IsFGLowerSet S}` ordered by inclusion satisfies the
   descending chain condition (`wellFoundedLT_subtype_isFGLowerSet`), proved via maximal
   antichain finsets and the Dershowitz–Manna multiset ordering.
3. **Finitely generated proper closed lower sets and well-foundedness**: elementwise
   well-foundedness of `FreeOrderedMonoid Λ`, unconditional sufficiency and well-foundedness when
   principal lower sets in `Λ` have finitely generated intersections, unconditional necessity of
   finitely generated principal-lower-set intersections, the sharp equivalence incorporating
   well-foundedness of `DedekindCut (FreeOrderedMonoid Λ)`, finite polar representation
   $Z = Y^{\nabla\Delta}$ of closed upper sets, and specializations to conditional
   meet-semilattices, conditional lattices, and dual forests.
4. **MacNeille closedness of nonempty finitely generated lower sets**: characterization via
   compatibility implying boundedness above in `Λ` by greedy rightmost suffix decomposition, the
   negative witness on `ThreeLetterVPoset`, and Jullien's unordered-alphabet specialization.
5. **Characterization of alphabets whose closed lower sets are $\Lambda^{\ast}$ and all nonempty
   finitely generated lower sets**: full equivalence together with specializations to well-founded
   dual forests and disjoint unions of well-founded lattices with minimal elements removed.

## Main declarations

- `FreeOrderedMonoid.instWellQuasiOrderedLE`,
  `FreeOrderedMonoid.wellFoundedLT_lowerSet_of_wellQuasiOrderedLE`,
  `FreeOrderedMonoid.isFGUpperSet_of_isUpperSet`,
  `FreeOrderedMonoid.wellFoundedLT_dedekindCut_of_wellQuasiOrderedLE`,
  `FreeOrderedMonoid.not_wellQuasiOrderedLE_discreteAntichain_nat`,
  `FreeOrderedMonoid.wellFoundedLT_dedekindCut_discreteAntichain_nat`.
- `wellFoundedLT_subtype_isFGLowerSet`.
- `FreeOrderedMonoid.wellFoundedLT_freeOrderedMonoid`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal`,
  `FreeOrderedMonoid.inter_principal_isFGLowerSet_of_closedLower`,
  `FreeOrderedMonoid.wellFoundedLT_of_wellFoundedLT_dedekindCut`,
  `FreeOrderedMonoid.wellFoundedLT_and_closedLower_isFGLowerSet_iff`.
- `FreeOrderedMonoid.closedLower_isFGLowerSet_orderDual_nat`,
  `FreeOrderedMonoid.not_wellFoundedLT_orderDual_nat`,
  `FreeOrderedMonoid.not_wellFoundedLT_dedekindCut_orderDual_nat`,
  `FreeOrderedMonoid.lemma_3_2_necessity_counterexample`.
- `FreeOrderedMonoid.exists_finset_macNeilleUpperClosure_eq_of_wellFoundedLT`,
  `isConditionalMeetSemilattice_of_isDualForestPoset`,
  `isConditionalLattice_of_isDualForestPoset_wellFoundedLT`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalMeetSemilattice`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalLattice`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_isDualForestPoset`.
- `FreeOrderedMonoid.forall_isNonemptyFGLowerSet_isNormalCut_iff`,
  `FreeOrderedMonoid.not_isNormalCut_lowerClosure_lam_mu`,
  `FreeOrderedMonoid.isNormalCut_of_isAntichain_univ`.
- `FreeOrderedMonoid.closedLower_characterization_iff`,
  `FreeOrderedMonoid.closedLower_characterization_of_isDualForestPoset`,
  `FreeOrderedMonoid.closedLower_characterization_sigma_lattice_subtype_not_isMin`.

## Source correspondence

- `arXiv:1712.08516v1`, Theorem 3.1 (lines 516–520):
  `FreeOrderedMonoid.instWellQuasiOrderedLE`,
  `FreeOrderedMonoid.wellFoundedLT_lowerSet_of_wellQuasiOrderedLE`,
  `FreeOrderedMonoid.isFGUpperSet_of_isUpperSet`,
  `FreeOrderedMonoid.wellFoundedLT_dedekindCut_of_wellQuasiOrderedLE`.
- `arXiv:1712.08516v1`, Section 3 remark on infinite antichains (lines 525–526):
  `FreeOrderedMonoid.not_wellQuasiOrderedLE_discreteAntichain_nat`,
  `FreeOrderedMonoid.wellFoundedLT_dedekindCut_discreteAntichain_nat`.
- `arXiv:1712.08516v1`, Birkhoff's theorem on finitely generated lower sets (lines 586–588):
  `wellFoundedLT_subtype_isFGLowerSet`.
- `arXiv:1712.08516v1`, Lemma 3.2 (lines 563–622):
  `FreeOrderedMonoid.wellFoundedLT_freeOrderedMonoid`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal`,
  `FreeOrderedMonoid.inter_principal_isFGLowerSet_of_closedLower`,
  `FreeOrderedMonoid.wellFoundedLT_of_wellFoundedLT_dedekindCut`,
  `FreeOrderedMonoid.wellFoundedLT_and_closedLower_isFGLowerSet_iff`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_orderDual_nat`,
  `FreeOrderedMonoid.not_wellFoundedLT_orderDual_nat`,
  `FreeOrderedMonoid.not_wellFoundedLT_dedekindCut_orderDual_nat`,
  `FreeOrderedMonoid.lemma_3_2_necessity_counterexample`.
- `arXiv:1712.08516v1`, Section 3 remarks after Lemma 3.2 (lines 623–629):
  `FreeOrderedMonoid.exists_finset_macNeilleUpperClosure_eq_of_wellFoundedLT`,
  `isConditionalMeetSemilattice_of_isDualForestPoset`,
  `isConditionalLattice_of_isDualForestPoset_wellFoundedLT`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalMeetSemilattice`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalLattice`,
  `FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_isDualForestPoset`.
- `arXiv:1712.08516v1`, Lemma 3.3 (lines 636–697):
  `FreeOrderedMonoid.forall_isNonemptyFGLowerSet_isNormalCut_iff`,
  `FreeOrderedMonoid.not_isNormalCut_lowerClosure_lam_mu`,
  `FreeOrderedMonoid.isNormalCut_of_isAntichain_univ`.
- `arXiv:1712.08516v1`, Theorem 3.4 (lines 557–559 & 700–708):
  `FreeOrderedMonoid.closedLower_characterization_iff`,
  `FreeOrderedMonoid.closedLower_characterization_of_isDualForestPoset`,
  `FreeOrderedMonoid.closedLower_characterization_sigma_lattice_subtype_not_isMin`.

## Formalization Notes

- **Statement discrepancy in Lemma 3.2 (`arXiv:1712.08516v1`, lines 563–570)**:
  The necessity proof of Lemma 3.2 (lines 568–569) deduces that $\Lambda$ is well-founded from the
  assumption that $\Lambda^{\ast}$ (or its MacNeille completion) is well-founded, whereas the
  left-hand side of Lemma 3.2 states only that all MacNeille closed lower sets of $\Lambda^{\ast}$
  distinct from $\Lambda^{\ast}$ are finitely generated. On $\Lambda = \mathbb{N}^{\mathrm{op}}$
  (`ℕᵒᵈ`), every proper MacNeille closed lower set of $\Lambda^{\ast}$ has bounded word length and
  is finitely generated (`FreeOrderedMonoid.closedLower_isFGLowerSet_orderDual_nat`), while neither
  `ℕᵒᵈ` nor `DedekindCut (FreeOrderedMonoid ℕᵒᵈ)` is well-founded
  (`FreeOrderedMonoid.lemma_3_2_necessity_counterexample`). The sufficiency and well-foundedness
  implication (`FreeOrderedMonoid.closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal`),
  the necessity of finitely generated principal-lower-set intersections
  (`FreeOrderedMonoid.inter_principal_isFGLowerSet_of_closedLower`), and the sharp equivalence
  including well-foundedness of `DedekindCut (FreeOrderedMonoid Λ)` on the left-hand side
  (`FreeOrderedMonoid.wellFoundedLT_and_closedLower_isFGLowerSet_iff`) hold unconditionally; Theorem
  3.4 explicitly includes well-foundedness on both sides and requires no
  modification (`FreeOrderedMonoid.closedLower_characterization_iff`).
-/

@[expose] public section

namespace Papers.arxiv_1712_08516

/-! ### 1. Higman's theorem on $\Lambda^{\ast}$ and lattice consequences -/

namespace FreeOrderedMonoid

section HigmanPreorder
variable {Λ : Type*} [Preorder Λ] [WellQuasiOrderedLE Λ]

/-- **Higman's theorem on the free ordered monoid**: if the alphabet `Λ` is well-quasi-ordered,
then `FreeOrderedMonoid Λ` equipped with the Higman scattered subword order is
well-quasi-ordered. -/
instance instWellQuasiOrderedLE : WellQuasiOrderedLE (FreeOrderedMonoid Λ) := by
  rw [wellQuasiOrderedLE_def]
  intro f
  obtain ⟨m, n, hmn, hdom⟩ :=
    Order.wellQuasiOrdered_dominatedSubword_le (α := Λ) (fun k ↦ (f k).toList)
  exact ⟨m, n, hmn, le_iff_dominatedSubword.mpr hdom⟩

/-- Over a well-quasi-ordered alphabet `Λ`, the complete lattice `LowerSet (FreeOrderedMonoid Λ)`
satisfies the descending chain condition (`WellFoundedLT`). -/
theorem wellFoundedLT_lowerSet_of_wellQuasiOrderedLE :
    WellFoundedLT (LowerSet (FreeOrderedMonoid Λ)) :=
  Order.wellQuasiOrderedLE_iff_wellFoundedLT_lowerSet.mp inferInstance

/-- Over a well-quasi-ordered alphabet `Λ`, every upper set `U` in `FreeOrderedMonoid Λ` is finitely
generated (`IsFGUpperSet U`). -/
theorem isFGUpperSet_of_isUpperSet {U : Set (FreeOrderedMonoid Λ)} (hU : IsUpperSet U) :
    IsFGUpperSet U := by
  have hnoeth : Order.IsNoetherianPoset (FreeOrderedMonoid Λ)ᵒᵈ :=
    Order.isNoetherianPoset_dual_iff_wellFoundedLT_lowerSet.mpr
      wellFoundedLT_lowerSet_of_wellQuasiOrderedLE
  let L : LowerSet (FreeOrderedMonoid Λ)ᵒᵈ :=
    ⟨OrderDual.ofDual ⁻¹' U, isLowerSet_preimage_ofDual_iff.mpr hU⟩
  obtain ⟨s, hs⟩ := Order.isNoetherianPoset_iff_forall_lowerSet_fg.mp hnoeth L
  refine isFGUpperSet_iff.mpr ⟨s.map OrderDual.ofDual.toEmbedding, ?_⟩
  ext w
  have hw : OrderDual.toDual w ∈ (lowerClosure (s : Set (FreeOrderedMonoid Λ)ᵒᵈ) : Set _) ↔
      w ∈ U := Set.ext_iff.mp (congrArg SetLike.coe hs) (OrderDual.toDual w)
  rw [SetLike.mem_coe, mem_upperClosure, ← hw, SetLike.mem_coe, mem_lowerClosure]
  constructor
  · rintro ⟨a, ha, haw⟩
    rw [Finset.mem_coe, Finset.mem_map] at ha
    obtain ⟨b, hb, rfl⟩ := ha
    exact ⟨b, Finset.mem_coe.mpr hb, haw⟩
  · rintro ⟨b, hb, hbw⟩
    exact ⟨OrderDual.ofDual b,
      Finset.mem_coe.mpr (Finset.mem_map.mpr ⟨b, Finset.mem_coe.mp hb, rfl⟩), hbw⟩

end HigmanPreorder

section HigmanPartialOrder
variable {Λ : Type*} [PartialOrder Λ] [WellQuasiOrderedLE Λ]

private lemma isLowerSet_of_isNormalCut {P : Type*} [PartialOrder P] {S : Set P}
    (hS : Order.IsNormalCut S) : IsLowerSet S := by
  rw [← Order.isNormalCut_iff.mp hS]
  exact fun _ _ hab ha _ hu ↦ hab.trans (ha hu)

/-- Over a well-quasi-ordered partially ordered alphabet `Λ`, the MacNeille completion
`DedekindCut (FreeOrderedMonoid Λ)` satisfies the descending chain condition (`WellFoundedLT`). -/
theorem wellFoundedLT_dedekindCut_of_wellQuasiOrderedLE :
    WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) := by
  have hwf := wellFoundedLT_lowerSet_of_wellQuasiOrderedLE (Λ := Λ)
  let emb : {S : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut S} ↪o
      LowerSet (FreeOrderedMonoid Λ) :=
    { toFun := fun S ↦ ⟨S.1, isLowerSet_of_isNormalCut S.2⟩
      inj' := fun _ _ h ↦ Subtype.ext (congrArg SetLike.coe h)
      map_rel_iff' := Iff.rfl }
  have hwf_norm : WellFoundedLT {S : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut S} :=
    emb.wellFoundedLT
  exact (DedekindCut.normalCutOrderIso (FreeOrderedMonoid Λ)).toOrderEmbedding.wellFoundedLT

end HigmanPartialOrder

end FreeOrderedMonoid

/-! ### 2. Birkhoff's theorem on finitely generated lower sets -/

section BirkhoffFGLowerSet

open Order (maximalElements mem_maximalElements_iff exists_le_mem_maximalElements_of_finite
  isAntichain_maximalElements)
variable {P : Type*} [PartialOrder P]

private lemma maximalElements_eq_of_lowerClosure_eq {S : Set P} {F : Finset P}
    (hSF : (lowerClosure (F : Set P) : Set P) = S) :
    maximalElements S = maximalElements (F : Set P) := by
  ext m
  simp only [mem_maximalElements_iff, ← hSF, SetLike.mem_coe, mem_lowerClosure]
  constructor
  · rintro ⟨⟨y, hyF, hmy⟩, hmax⟩
    have hyeq : y = m := hmax y ⟨y, hyF, le_rfl⟩ hmy
    subst hyeq
    exact ⟨hyF, fun q hqF hmq ↦ hmax q ⟨q, hqF, le_rfl⟩ hmq⟩
  · rintro ⟨hmF, hmax⟩
    refine ⟨⟨m, hmF, le_rfl⟩, fun q ⟨y, hyF, hqy⟩ hmq ↦ ?_⟩
    have hyeq : y = m := hmax y hyF (hmq.trans hqy)
    subst hyeq
    exact le_antisymm hqy hmq

private lemma finite_and_lowerClosure_maximalElements {S : Set P} (hS : IsFGLowerSet S) :
    (maximalElements S).Finite ∧ (lowerClosure (maximalElements S) : Set P) = S := by
  obtain ⟨F, hSF⟩ := isFGLowerSet_iff.mp hS
  have hmeq : maximalElements S = maximalElements (F : Set P) :=
    maximalElements_eq_of_lowerClosure_eq hSF
  have hfin : (maximalElements S).Finite :=
    hmeq ▸ F.finite_toSet.subset fun _ hx ↦ (mem_maximalElements_iff.mp hx).1
  refine ⟨hfin, Set.Subset.antisymm ?_ fun x hxS ↦ ?_⟩
  · intro x hx
    obtain ⟨m, hm, hxm⟩ := mem_lowerClosure.mp hx
    exact hS.isLowerSet hxm (mem_maximalElements_iff.mp hm).1
  · rw [← hSF] at hxS
    obtain ⟨y, hyF, hxy⟩ := mem_lowerClosure.mp hxS
    obtain ⟨m, hm, hym⟩ := exists_le_mem_maximalElements_of_finite F.finite_toSet hyF
    exact mem_lowerClosure.mpr ⟨m, hmeq.symm ▸ hm, hxy.trans hym⟩

/-- **Birkhoff's theorem on finitely generated lower sets**: for any well-founded partially ordered
set `P` (`WellFoundedLT P`), the collection `{S : Set P // IsFGLowerSet S}` of finitely
generated lower sets ordered by inclusion satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_subtype_isFGLowerSet [WellFoundedLT P] :
    WellFoundedLT {S : Set P // IsFGLowerSet S} := by
  classical
  let maxFinset (S : {S : Set P // IsFGLowerSet S}) : Finset P :=
    (finite_and_lowerClosure_maximalElements S.2).1.toFinset
  have hcoe (S : {S : Set P // IsFGLowerSet S}) :
      (maxFinset S : Set P) = maximalElements S.1 :=
    Set.Finite.coe_toFinset _
  have hlc (S : {S : Set P // IsFGLowerSet S}) :
      (lowerClosure (maxFinset S : Set P) : Set P) = S.1 := by
    rw [hcoe]; exact (finite_and_lowerClosure_maximalElements S.2).2
  have hanti (S : {S : Set P // IsFGLowerSet S}) :
      IsAntichain (· ≤ ·) (maxFinset S : Set P) := by
    rw [hcoe]; exact isAntichain_maximalElements S.1
  have hsub : Subrelation ((· < ·) : {S : Set P // IsFGLowerSet S} → _ → Prop)
      (InvImage Multiset.IsDershowitzMannaLT fun S ↦ (maxFinset S).val) := by
    intro S₁ S₂ hlt
    have hsub₁₂ : S₁.1 ⊆ S₂.1 := hlt.le
    have hnot₂₁ : ¬ S₂.1 ⊆ S₁.1 := hlt.not_ge
    let A₁ := maxFinset S₁
    let A₂ := maxFinset S₂
    refine ⟨(A₁ ∩ A₂).val, (A₁ \ A₂).val, (A₂ \ A₁).val, ?_, ?_, ?_, ?_⟩
    · intro hZ
      have hZ' : A₂ \ A₁ = ∅ := Finset.val_eq_zero.mp hZ
      have hA₂₁ : (A₂ : Set P) ⊆ (A₁ : Set P) :=
        Finset.coe_subset.mpr (Finset.sdiff_eq_empty_iff_subset.mp hZ')
      have hS₂₁ : S₂.1 ⊆ S₁.1 := by
        rw [← hlc S₂, ← hlc S₁]
        exact lowerClosure_mono hA₂₁
      exact hnot₂₁ hS₂₁
    · refine Multiset.ext.mpr fun x ↦ ?_
      change Multiset.count x A₁.val = Multiset.count x ((A₁ ∩ A₂).val + (A₁ \ A₂).val)
      simp only [Multiset.count_add, Finset.inter_val, Finset.sdiff_val, Multiset.count_inter,
        Multiset.count_sub]
      omega
    · refine Multiset.ext.mpr fun x ↦ ?_
      change Multiset.count x A₂.val = Multiset.count x ((A₁ ∩ A₂).val + (A₂ \ A₁).val)
      simp only [Multiset.count_add, Finset.inter_val, Finset.sdiff_val, Multiset.count_inter,
        Multiset.count_sub]
      omega
    · intro y hy
      rw [Finset.mem_val, Finset.mem_sdiff] at hy
      have hyS₁ : y ∈ S₁.1 := by
        rw [← hlc S₁]
        exact subset_lowerClosure (Finset.mem_coe.mpr hy.1)
      have hyS₂ : y ∈ S₂.1 := hsub₁₂ hyS₁
      rw [← hlc S₂] at hyS₂
      obtain ⟨z, hzA₂, hyz⟩ := mem_lowerClosure.mp hyS₂
      have hyz_ne : y ≠ z := fun h ↦ hy.2 (h ▸ Finset.mem_coe.mp hzA₂)
      have hyz_lt : y < z := lt_of_le_of_ne hyz hyz_ne
      have hz_not_A₁ : z ∉ A₁ := fun hzA₁ ↦
        hanti S₁ (Finset.mem_coe.mpr hy.1) (Finset.mem_coe.mpr hzA₁) hyz_ne hyz
      exact ⟨z, Finset.mem_val.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp hzA₂, hz_not_A₁⟩),
        hyz_lt⟩
  exact hsub.wf (InvImage.wf _ Multiset.wellFounded_isDershowitzMannaLT)

end BirkhoffFGLowerSet

/-! ### 3. Finitely generated proper closed lower sets and well-foundedness -/

namespace FreeOrderedMonoid

section WellFoundedWords
variable {Λ : Type*} [PartialOrder Λ]

private lemma acc_lt_same_len [WellFoundedLT Λ] :
    ∀ (n : ℕ) (v : FreeOrderedMonoid Λ), v.length = n →
      Acc (fun x y : FreeOrderedMonoid Λ ↦ x < y ∧ x.length = y.length) v
  | 0, v, hv => by
    rw [length_eq_zero_iff.mp hv]
    exact Acc.intro 1 fun x ⟨hx, _⟩ ↦ (not_lt_of_ge (one_le x) hx).elim
  | n + 1, v, hv => by
    induction v using FreeOrderedMonoid.inductionOn with
    | one => simp at hv
    | of_mul b v' ih_unused =>
      have hv' : v'.length = n := by
        simp only [length_mul, length_of] at hv
        omega
      have hacc_v' := acc_lt_same_len n v' hv'
      clear hv ih_unused
      revert v'
      refine WellFoundedLT.induction
        (motive := fun b ↦ ∀ v' : FreeOrderedMonoid Λ, v'.length = n →
          Acc (fun x y : FreeOrderedMonoid Λ ↦ x < y ∧ x.length = y.length) v' →
          Acc (fun x y : FreeOrderedMonoid Λ ↦ x < y ∧ x.length = y.length) (of b * v'))
        b fun b ihb v' hv' hacc_v' ↦ ?_
      induction hacc_v' with
      | intro v' _ ihv' =>
        refine Acc.intro (of b * v') fun x ⟨hx_lt, hx_len⟩ ↦ ?_
        induction x using FreeOrderedMonoid.inductionOn with
        | one => exact acc_lt_same_len 0 1 rfl
        | of_mul a u _ =>
          have hu_len : u.length = n := by
            simp only [length_mul, length_of, hv'] at hx_len
            omega
          have hf2 := forall₂_of_le_of_length_le hx_lt.le hx_len.symm.le
          rw [toList_of_mul, toList_of_mul, List.forall₂_cons] at hf2
          obtain ⟨hab, huv⟩ := hf2
          have hu_le : u ≤ v' := le_iff_dominatedSubword.mpr huv.dominatedSubword
          rcases eq_or_lt_of_le hab with rfl | hab_lt
          · have hu_ne : u ≠ v' := fun h ↦ hx_lt.ne (h ▸ rfl)
            exact ihv' u ⟨lt_of_le_of_ne hu_le hu_ne, hu_len.trans hv'.symm⟩ hu_len
          · exact ihb a hab_lt u hu_len (acc_lt_same_len n u hu_len)

private lemma acc_lt_of_length [WellFoundedLT Λ] (n : ℕ) :
    ∀ v : FreeOrderedMonoid Λ, v.length = n → Acc (· < ·) v := by
  refine WellFoundedLT.induction
    (motive := fun n ↦ ∀ v : FreeOrderedMonoid Λ, v.length = n → Acc (· < ·) v)
    n fun n ihn v hv ↦ ?_
  have hsame := acc_lt_same_len n v hv
  induction hsame with
  | intro v _ ihsame =>
    refine Acc.intro v fun x hx ↦ ?_
    have hlen : x.length ≤ n := hv ▸ length_le_of_le hx.le
    rcases eq_or_lt_of_le hlen with hx_eq | hx_lt
    · exact ihsame x ⟨hx, hx_eq.trans hv.symm⟩ hx_eq
    · exact ihn x.length hx_lt x rfl

/-- If the alphabet `Λ` satisfies `WellFoundedLT`, then `FreeOrderedMonoid Λ` equipped with the
Higman scattered subword order satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_freeOrderedMonoid [WellFoundedLT Λ] :
    WellFoundedLT (FreeOrderedMonoid Λ) :=
  ⟨fun v ↦ acc_lt_of_length v.length v rfl⟩

end WellFoundedWords

section Lemma32
variable {Λ : Type*} [PartialOrder Λ]

private lemma isFGLowerSet_inter_Iic_words
    (hInter : ∀ α β : Λ, IsFGLowerSet (Set.Iic α ∩ Set.Iic β)) :
    ∀ w x : FreeOrderedMonoid Λ, IsFGLowerSet (Set.Iic w ∩ Set.Iic x) := by
  classical
  intro w
  induction w using FreeOrderedMonoid.inductionOn with
  | one =>
    intro x
    refine isFGLowerSet_iff.mpr ⟨{1}, ?_⟩
    ext u
    simp only [SetLike.mem_coe, mem_lowerClosure, Finset.mem_singleton,
      exists_eq_left, Set.mem_inter_iff, Set.mem_Iic, le_one_iff]
    exact ⟨fun hu ↦ ⟨hu, hu ▸ one_le x⟩, fun h ↦ h.1⟩
  | of_mul a w ihw =>
    intro x
    induction x using FreeOrderedMonoid.inductionOn with
    | one =>
      refine isFGLowerSet_iff.mpr ⟨{1}, ?_⟩
      ext u
      simp only [SetLike.mem_coe, mem_lowerClosure, Finset.mem_singleton,
        exists_eq_left, Set.mem_inter_iff, Set.mem_Iic, le_one_iff]
      exact ⟨fun hu ↦ ⟨hu ▸ one_le _, hu⟩, fun h ↦ h.2⟩
    | of_mul b x ihx =>
      obtain ⟨G₁, hG₁⟩ := isFGLowerSet_iff.mp (ihw (of b * x))
      obtain ⟨G₂, hG₂⟩ := isFGLowerSet_iff.mp ihx
      obtain ⟨G₃, hG₃⟩ := isFGLowerSet_iff.mp (ihw x)
      obtain ⟨H, hH⟩ := isFGLowerSet_iff.mp (hInter a b)
      let P : Finset (FreeOrderedMonoid Λ) := (H ×ˢ G₃).image fun p ↦ of p.1 * p.2
      let F : Finset (FreeOrderedMonoid Λ) := {1} ∪ G₁ ∪ G₂ ∪ P
      refine isFGLowerSet_iff.mpr ⟨F, Set.Subset.antisymm ?_ ?_⟩
      · have hlow : IsLowerSet (Set.Iic (of a * w) ∩ Set.Iic (of b * x)) :=
          (IsLowerSet.Iic _).inter (IsLowerSet.Iic _)
        intro u hu
        obtain ⟨g, hgF, hug⟩ := mem_lowerClosure.mp hu
        refine hlow hug ?_
        simp only [F, P, Finset.mem_coe, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image, Finset.mem_product] at hgF
        rcases hgF with ((rfl | hg₁) | hg₂) | ⟨⟨d, v⟩, ⟨hd, hv⟩, rfl⟩
        · exact ⟨one_le _, one_le _⟩
        · have hg₁' : g ∈ Set.Iic w ∩ Set.Iic (of b * x) :=
            hG₁ ▸ subset_lowerClosure (Finset.mem_coe.mpr hg₁)
          exact ⟨hg₁'.1.trans (le_mul_left w (of a)), hg₁'.2⟩
        · have hg₂' : g ∈ Set.Iic (of a * w) ∩ Set.Iic x :=
            hG₂ ▸ subset_lowerClosure (Finset.mem_coe.mpr hg₂)
          exact ⟨hg₂'.1, hg₂'.2.trans (le_mul_left x (of b))⟩
        · have hd' : d ∈ Set.Iic a ∩ Set.Iic b :=
            hH ▸ subset_lowerClosure (Finset.mem_coe.mpr hd)
          have hv' : v ∈ Set.Iic w ∩ Set.Iic x :=
            hG₃ ▸ subset_lowerClosure (Finset.mem_coe.mpr hv)
          exact ⟨FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hd'.1) hv'.1,
            FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hd'.2) hv'.2⟩
      · rintro u ⟨huw, hux⟩
        induction u using FreeOrderedMonoid.inductionOn with
        | one =>
          exact subset_lowerClosure (by simp [F])
        | of_mul c u' _ =>
          rw [Set.mem_Iic, of_mul_le_of_mul_iff] at huw hux
          rcases huw with ⟨hca, hu'w⟩ | huw'
          · rcases hux with ⟨hcb, hu'x⟩ | hux'
            · have hcH : c ∈ (lowerClosure (H : Set Λ) : Set Λ) := by
                rw [hH]; exact ⟨hca, hcb⟩
              obtain ⟨d, hd, hcd⟩ := mem_lowerClosure.mp hcH
              have huG₃ :
                  u' ∈ (lowerClosure (G₃ : Set (FreeOrderedMonoid Λ)) :
                    Set (FreeOrderedMonoid Λ)) := by
                rw [hG₃]; exact ⟨hu'w, hu'x⟩
              obtain ⟨v, hv, huv⟩ := mem_lowerClosure.mp huG₃
              refine mem_lowerClosure.mpr ⟨of d * v, ?_,
                FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr hcd) huv⟩
              simp only [F, P, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
                Finset.mem_product]
              exact Or.inr ⟨⟨d, v⟩, ⟨Finset.mem_coe.mp hd, Finset.mem_coe.mp hv⟩, rfl⟩
            · have huG₂ :
                  of c * u' ∈ (lowerClosure (G₂ : Set (FreeOrderedMonoid Λ)) :
                    Set (FreeOrderedMonoid Λ)) := by
                rw [hG₂]
                exact ⟨of_mul_le_of_mul_iff.mpr (Or.inl ⟨hca, hu'w⟩), hux'⟩
              exact lowerClosure_mono
                (fun z hz ↦ by simp [F, Finset.mem_coe.mp hz]) huG₂
          · have huG₁ :
                of c * u' ∈ (lowerClosure (G₁ : Set (FreeOrderedMonoid Λ)) :
                  Set (FreeOrderedMonoid Λ)) := by
              rw [hG₁]
              exact ⟨huw', of_mul_le_of_mul_iff.mpr hux⟩
            exact lowerClosure_mono
              (fun z hz ↦ by simp [F, Finset.mem_coe.mp hz]) huG₁

private lemma isFGLowerSet_lowerBounds_finset
    (hInter : ∀ α β : Λ, IsFGLowerSet (Set.Iic α ∩ Set.Iic β))
    {Z : Finset (FreeOrderedMonoid Λ)} (hZ : Z.Nonempty) :
    IsFGLowerSet (lowerBounds (Z : Set (FreeOrderedMonoid Λ))) := by
  classical
  induction hZ using Finset.Nonempty.cons_induction with
  | singleton w =>
    refine isFGLowerSet_iff.mpr ⟨{w}, ?_⟩
    rw [Finset.coe_singleton, lowerBounds_singleton]
    ext u
    simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_Iic]
  | cons y Z hy _ ih =>
    obtain ⟨X, hX⟩ := isFGLowerSet_iff.mp ih
    have hpair := isFGLowerSet_inter_Iic_words hInter
    choose G hG using fun x : FreeOrderedMonoid Λ ↦ isFGLowerSet_iff.mp (hpair y x)
    refine isFGLowerSet_iff.mpr ⟨X.biUnion G, ?_⟩
    rw [Finset.coe_cons, lowerBounds_insert, ← hX]
    ext u
    simp only [SetLike.mem_coe, mem_lowerClosure, Finset.mem_biUnion,
      Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨g, ⟨x, hxX, hgG⟩, hug⟩
      have hu_mem : u ∈ Set.Iic y ∩ Set.Iic x :=
        hG x ▸ mem_lowerClosure.mpr ⟨g, Finset.mem_coe.mpr hgG, hug⟩
      exact ⟨hu_mem.1, x, Finset.mem_coe.mpr hxX, hu_mem.2⟩
    · rintro ⟨huy, x, hxX, hux⟩
      have huG :
          u ∈ (lowerClosure (G x : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ)) := by
        rw [hG x]
        exact ⟨huy, hux⟩
      obtain ⟨g, hg, hug⟩ := mem_lowerClosure.mp huG
      exact ⟨g, ⟨x, Finset.mem_coe.mp hxX, Finset.mem_coe.mp hg⟩, hug⟩

private lemma wellFoundedLT_dedekindCut_of_closedLower_isFGLowerSet [WellFoundedLT Λ]
    (hClosed : ∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) :
    WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) := by
  classical
  have hwfM : WellFoundedLT (FreeOrderedMonoid Λ) := wellFoundedLT_freeOrderedMonoid
  have hwfFG : WellFoundedLT {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S} :=
    wellFoundedLT_subtype_isFGLowerSet
  let f (W : {W : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut W}) :
      WithTop {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S} :=
    if h : W.1 = Set.univ then ⊤ else
      ↑(⟨W.1, hClosed W.1 W.2 h⟩ : {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S})
  have hf_le : ∀ {W₁ W₂ : {W : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut W}},
      f W₁ ≤ f W₂ ↔ W₁ ≤ W₂ := by
    intro W₁ W₂
    simp only [f]
    split_ifs with h₁ h₂ h₂
    · simp only [le_refl, true_iff]
      change W₁.1 ⊆ W₂.1
      simp [h₂]
    · simp only [top_le_iff, WithTop.coe_ne_top, false_iff]
      intro hsub
      exact h₂ (Set.eq_univ_of_univ_subset (h₁ ▸ hsub))
    · simp only [le_top, true_iff]
      change W₁.1 ⊆ W₂.1
      simp [h₂]
    · exact WithTop.coe_le_coe
  let emb : {W : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut W} ↪o
      WithTop {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S} :=
    { toFun := f
      inj' := fun W₁ W₂ h ↦ le_antisymm (hf_le.mp h.le) (hf_le.mp h.ge)
      map_rel_iff' := hf_le }
  have hwf_norm : WellFoundedLT {W : Set (FreeOrderedMonoid Λ) // Order.IsNormalCut W} :=
    emb.wellFoundedLT
  exact (DedekindCut.normalCutOrderIso (FreeOrderedMonoid Λ)).toOrderEmbedding.wellFoundedLT

/-- If `Λ` satisfies `WellFoundedLT` and every pair of principal lower sets in `Λ` intersects in a
finitely generated lower set, then every proper MacNeille closed lower set of
`FreeOrderedMonoid Λ` is finitely generated and `DedekindCut (FreeOrderedMonoid Λ)` satisfies
`WellFoundedLT`. -/
theorem closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal [WellFoundedLT Λ]
    (hInter : ∀ α β : Λ, IsFGLowerSet (Set.Iic α ∩ Set.Iic β)) :
    (∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) ∧
      WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) := by
  classical
  have hClosed : ∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W := by
    intro W hW hne
    have hW_eq : lowerBounds (upperBounds W) = W := Order.isNormalCut_iff.mp hW
    have hub_ne : (upperBounds W).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro hemp
      apply hne
      rw [← hW_eq, hemp, lowerBounds_empty]
    obtain ⟨z₀, hz₀⟩ := hub_ne
    have hwfM : WellFoundedLT (FreeOrderedMonoid Λ) := wellFoundedLT_freeOrderedMonoid
    have hwfFG : WellFoundedLT {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S} :=
      wellFoundedLT_subtype_isFGLowerSet
    let P_cone : {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S} → Prop :=
      fun S ↦ ∃ Y : Finset (FreeOrderedMonoid Λ),
        Y.Nonempty ∧ (Y : Set (FreeOrderedMonoid Λ)) ⊆ upperBounds W ∧
          S.1 = lowerBounds (Y : Set (FreeOrderedMonoid Λ))
    have hP_ne : ∃ S, P_cone S :=
      ⟨⟨lowerBounds (({z₀} : Finset (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ)),
        isFGLowerSet_lowerBounds_finset hInter (Finset.singleton_nonempty z₀)⟩,
        {z₀}, Finset.singleton_nonempty z₀, by simp [hz₀], rfl⟩
    obtain ⟨S_min, ⟨⟨Y, hYne, hYsub, hSY⟩, hmin⟩⟩ := exists_minimal_of_wellFoundedLT P_cone hP_ne
    have hW_eq_Y : W = lowerBounds (Y : Set (FreeOrderedMonoid Λ)) := by
      refine Set.Subset.antisymm (hW_eq ▸ lowerBounds_mono_set hYsub) fun w hw ↦ ?_
      by_contra hwW
      rw [← hW_eq] at hwW
      obtain ⟨z, hzW, hnwz⟩ : ∃ z ∈ upperBounds W, ¬ w ≤ z := by
        by_contra! hall
        exact hwW hall
      let Y' : Finset (FreeOrderedMonoid Λ) := insert z Y
      have hY'ne : Y'.Nonempty := Finset.insert_nonempty z Y
      have hY'sub : (Y' : Set (FreeOrderedMonoid Λ)) ⊆ upperBounds W := by
        rw [Finset.coe_insert, Set.insert_subset_iff]
        exact ⟨hzW, hYsub⟩
      let S' : {S : Set (FreeOrderedMonoid Λ) // IsFGLowerSet S} :=
        ⟨lowerBounds (Y' : Set (FreeOrderedMonoid Λ)),
          isFGLowerSet_lowerBounds_finset hInter hY'ne⟩
      have hS'_le : S' ≤ S_min := by
        change lowerBounds (Y' : Set _) ⊆ S_min.1
        rw [hSY]
        exact lowerBounds_mono_set (Finset.subset_insert z Y)
      have hmin_le : S_min ≤ S' := hmin ⟨Y', hY'ne, hY'sub, rfl⟩ hS'_le
      have hwS' : w ∈ lowerBounds (Y' : Set (FreeOrderedMonoid Λ)) := hmin_le (hSY ▸ hw)
      exact hnwz (hwS' (Finset.mem_coe.mpr (Finset.mem_insert_self z Y)))
    exact hW_eq_Y ▸ hSY ▸ S_min.2
  exact ⟨hClosed, wellFoundedLT_dedekindCut_of_closedLower_isFGLowerSet hClosed⟩

/-- If every proper MacNeille closed lower set of `FreeOrderedMonoid Λ` is finitely generated,
then the intersection `Set.Iic α ∩ Set.Iic β` of any two principal lower sets in `Λ` is finitely
generated. -/
theorem inter_principal_isFGLowerSet_of_closedLower
    (hClosed : ∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W)
    (α β : Λ) :
    IsFGLowerSet (Set.Iic α ∩ Set.Iic β) := by
  classical
  let W : Set (FreeOrderedMonoid Λ) := Set.Iic (of α) ∩ Set.Iic (of β)
  have hW_norm : Order.IsNormalCut W :=
    (Order.isNormalCut_Iic (of α)).inter (Order.isNormalCut_Iic (of β))
  have hW_ne : W ≠ Set.univ := by
    intro huniv
    have hmem : of α * of α ∈ W := huniv ▸ trivial
    have hlen := length_le_of_le hmem.1
    simp only [length_mul, length_of] at hlen
    omega
  obtain ⟨F, hF⟩ := isFGLowerSet_iff.mp (hClosed W hW_norm hW_ne)
  refine isFGLowerSet_iff.mpr ⟨F.biUnion fun w ↦ w.toList.toFinset, ?_⟩
  ext x
  simp only [SetLike.mem_coe, mem_lowerClosure, Finset.mem_biUnion,
    List.mem_toFinset, Set.mem_inter_iff, Set.mem_Iic]
  constructor
  · rintro ⟨c, ⟨w, hwF, hcw⟩, hxc⟩
    have hwW : w ∈ W := hF ▸ subset_lowerClosure (Finset.mem_coe.mpr hwF)
    have hcw_le : of c ≤ w := of_le_iff.mpr ⟨c, hcw, le_rfl⟩
    exact ⟨hxc.trans (of_le_of_iff.mp (hcw_le.trans hwW.1)),
      hxc.trans (of_le_of_iff.mp (hcw_le.trans hwW.2))⟩
  · rintro ⟨hxα, hxβ⟩
    have hxW :
        of x ∈ (lowerClosure (F : Set (FreeOrderedMonoid Λ)) : Set (FreeOrderedMonoid Λ)) := by
      rw [hF]
      exact ⟨of_le_of_iff.mpr hxα, of_le_of_iff.mpr hxβ⟩
    obtain ⟨w, hwF, hxw⟩ := mem_lowerClosure.mp hxW
    obtain ⟨c, hcw, hxc⟩ := of_le_iff.mp hxw
    exact ⟨c, ⟨w, Finset.mem_coe.mp hwF, hcw⟩, hxc⟩

/-- If `DedekindCut (FreeOrderedMonoid Λ)` satisfies `WellFoundedLT`, then the alphabet `Λ`
satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_of_wellFoundedLT_dedekindCut
    [WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ))] :
    WellFoundedLT Λ := by
  have : WellFoundedLT (FreeOrderedMonoid Λ) := DedekindCut.principalEmbedding.wellFoundedLT
  exact ofOrderEmbedding.wellFoundedLT

/-- **Sharp characterization of well-foundedness and finite generation of proper closed lower
sets**: `DedekindCut (FreeOrderedMonoid Λ)` satisfies `WellFoundedLT` and every proper MacNeille
closed lower set of `FreeOrderedMonoid Λ` is finitely generated if and only if `Λ` satisfies
`WellFoundedLT` and the intersection of any two principal lower sets of `Λ` is finitely
generated. -/
theorem wellFoundedLT_and_closedLower_isFGLowerSet_iff :
    (WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) ∧
      ∀ W : Set (FreeOrderedMonoid Λ),
        Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) ↔
      (WellFoundedLT Λ ∧ ∀ α β : Λ, IsFGLowerSet (Set.Iic α ∩ Set.Iic β)) := by
  constructor
  · rintro ⟨hwf, hClosed⟩
    exact ⟨@wellFoundedLT_of_wellFoundedLT_dedekindCut Λ _ hwf,
      inter_principal_isFGLowerSet_of_closedLower hClosed⟩
  · rintro ⟨hwf, hInter⟩
    exact (closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal hInter).symm

end Lemma32

/-! ### 4. Counterexample on $\mathbb{N}^{\mathrm{op}}$ (`ℕᵒᵈ`) and infinite-antichain benchmark -/

section CounterexamplesAndRemarks

private lemma monotone_ofList_ofFn {P : Type*} [Preorder P] (k : ℕ) :
    Monotone (fun v : Fin k → P ↦ ofList (List.ofFn v)) := by
  intro v₁ v₂ hv
  rw [ofList_le_ofList]
  refine (List.forall₂_iff_get.mpr ⟨by simp, fun i h₁ h₂ ↦ ?_⟩).dominatedSubword
  simp only [List.get_ofFn]
  exact hv (Fin.cast List.length_ofFn ⟨i, h₁⟩)

/-- Over the dual natural numbers `ℕᵒᵈ`, every proper MacNeille closed lower set of
`FreeOrderedMonoid ℕᵒᵈ` is finitely generated. -/
theorem closedLower_isFGLowerSet_orderDual_nat :
    ∀ W : Set (FreeOrderedMonoid ℕᵒᵈ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W := by
  classical
  intro W hW hne
  have hW_eq : lowerBounds (upperBounds W) = W := Order.isNormalCut_iff.mp hW
  have hub_ne : (upperBounds W).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hne (by rw [← hW_eq, hemp, lowerBounds_empty])
  obtain ⟨u, hu⟩ := hub_ne
  have hW_low : IsLowerSet W := isLowerSet_of_isNormalCut hW
  have hnoeth (k : ℕ) : Order.IsNoetherianPoset (Fin k → ℕᵒᵈ) := inferInstance
  let sliceLower (k : ℕ) : LowerSet (Fin k → ℕᵒᵈ) :=
    ⟨(fun v : Fin k → ℕᵒᵈ ↦ ofList (List.ofFn v)) ⁻¹' W,
      hW_low.preimage (monotone_ofList_ofFn k)⟩
  choose F_slice hF_slice using fun k : ℕ ↦
    Order.isNoetherianPoset_iff_forall_lowerSet_fg.mp (hnoeth k) (sliceLower k)
  let F : Finset (FreeOrderedMonoid ℕᵒᵈ) :=
    (Finset.range (u.length + 1)).biUnion fun k ↦
      (F_slice k).image fun v ↦ ofList (List.ofFn v)
  refine isFGLowerSet_iff.mpr ⟨F, Set.Subset.antisymm ?_ ?_⟩
  · intro w hw
    obtain ⟨g, hgF, hwg⟩ := mem_lowerClosure.mp hw
    refine hW_low hwg ?_
    simp only [F, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image] at hgF
    obtain ⟨k, _, v, hv, rfl⟩ := hgF
    have hv_mem : v ∈ sliceLower k :=
      hF_slice k ▸ subset_lowerClosure (Finset.mem_coe.mpr hv)
    exact hv_mem
  · intro w hwW
    have hw_len : w.toList.length ≤ u.length := by
      rw [← length_def]
      exact length_le_of_le (hu hwW)
    let v : Fin w.toList.length → ℕᵒᵈ := w.toList.get
    have hv_mem :
        v ∈ (lowerClosure (F_slice w.toList.length : Set (Fin w.toList.length → ℕᵒᵈ)) :
          Set (Fin w.toList.length → ℕᵒᵈ)) := by
      rw [congrArg SetLike.coe (hF_slice w.toList.length)]
      simpa only [sliceLower, LowerSet.coe_mk, Set.mem_preimage, v, List.ofFn_get,
        ofList_toList] using hwW
    obtain ⟨v', hv'F, hvv'⟩ := mem_lowerClosure.mp hv_mem
    refine mem_lowerClosure.mpr ⟨ofList (List.ofFn v'), ?_, ?_⟩
    · simp only [F, Finset.mem_coe, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      exact ⟨w.toList.length, Nat.lt_succ_of_le hw_len, v', Finset.mem_coe.mp hv'F, rfl⟩
    · have hle : ofList (List.ofFn v) ≤ ofList (List.ofFn v') :=
        monotone_ofList_ofFn w.toList.length hvv'
      simpa only [v, List.ofFn_get, ofList_toList] using hle

/-- The dual natural numbers `ℕᵒᵈ` do not satisfy `WellFoundedLT`. -/
theorem not_wellFoundedLT_orderDual_nat : ¬ WellFoundedLT ℕᵒᵈ := by
  rw [wellFoundedLT_dual_iff]
  exact fun hwf ↦ not_strictMono_of_wellFoundedGT (id : ℕ → ℕ) strictMono_id

/-- The MacNeille completion `DedekindCut (FreeOrderedMonoid ℕᵒᵈ)` does not satisfy
`WellFoundedLT`. -/
theorem not_wellFoundedLT_dedekindCut_orderDual_nat :
    ¬ WellFoundedLT (DedekindCut (FreeOrderedMonoid ℕᵒᵈ)) :=
  fun hwf ↦ not_wellFoundedLT_orderDual_nat
    (@wellFoundedLT_of_wellFoundedLT_dedekindCut ℕᵒᵈ _ hwf)

/-- Counterexample on `ℕᵒᵈ` showing that finite generation of all proper MacNeille closed lower
sets of `FreeOrderedMonoid Λ` alone does not imply `WellFoundedLT Λ` or
`WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ))`. -/
theorem lemma_3_2_necessity_counterexample :
    (∀ W : Set (FreeOrderedMonoid ℕᵒᵈ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) ∧
      ¬ WellFoundedLT ℕᵒᵈ ∧
      ¬ WellFoundedLT (DedekindCut (FreeOrderedMonoid ℕᵒᵈ)) :=
  ⟨closedLower_isFGLowerSet_orderDual_nat,
    not_wellFoundedLT_orderDual_nat,
    not_wellFoundedLT_dedekindCut_orderDual_nat⟩

/-- The infinite discrete antichain `Order.DiscreteAntichain ℕ` is not well-quasi-ordered. -/
theorem not_wellQuasiOrderedLE_discreteAntichain_nat :
    ¬ WellQuasiOrderedLE (Order.DiscreteAntichain ℕ) := by
  rw [wellQuasiOrderedLE_iff]
  rintro ⟨_, hanti⟩
  exact Set.infinite_univ (hanti Set.univ (Order.DiscreteAntichain.isAntichain_subset Set.univ))

/-- Although `Order.DiscreteAntichain ℕ` contains an infinite antichain, the MacNeille completion
`DedekindCut (FreeOrderedMonoid (Order.DiscreteAntichain ℕ))` satisfies `WellFoundedLT`. -/
theorem wellFoundedLT_dedekindCut_discreteAntichain_nat :
    WellFoundedLT (DedekindCut (FreeOrderedMonoid (Order.DiscreteAntichain ℕ))) := by
  refine (closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal fun α β ↦ ?_).2
  by_cases h : α = β
  · subst h
    refine isFGLowerSet_iff.mpr ⟨{α}, ?_⟩
    ext x
    simp
  · refine isFGLowerSet_iff.mpr ⟨∅, ?_⟩
    ext x
    simp only [Finset.coe_empty, lowerClosure_empty, LowerSet.coe_bot, Set.mem_empty_iff_false,
      Set.mem_inter_iff, Set.mem_Iic, Order.DiscreteAntichain.le_iff_eq, false_iff, not_and]
    rintro rfl
    exact h

/-- **Finite polar representation of closed upper sets**: when
`DedekindCut (FreeOrderedMonoid Λ)` satisfies `WellFoundedLT`, every MacNeille closed upper set `Z`
of `FreeOrderedMonoid Λ` has the form `macNeilleUpperClosure (Y : Set (FreeOrderedMonoid Λ))` for
some finite subset `Y : Finset (FreeOrderedMonoid Λ)`. -/
theorem exists_finset_macNeilleUpperClosure_eq_of_wellFoundedLT {Λ : Type*} [PartialOrder Λ]
    [WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ))] {Z : Set (FreeOrderedMonoid Λ)}
    (hZ : IsMacNeilleClosedUpper Z) :
    ∃ Y : Finset (FreeOrderedMonoid Λ),
      Z = macNeilleUpperClosure (Y : Set (FreeOrderedMonoid Λ)) := by
  classical
  have hwf_dual : WellFoundedLT ({U : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper U})ᵒᵈ :=
    dedekindCutOrderIsoClosedUpper.symm.toOrderEmbedding.wellFoundedLT
  rw [wellFoundedLT_dual_iff] at hwf_dual
  let P_up : {U : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper U} → Prop :=
    fun U ↦ ∃ Y : Finset (FreeOrderedMonoid Λ),
      (Y : Set (FreeOrderedMonoid Λ)) ⊆ Z ∧ U.1 = macNeilleUpperClosure (Y : Set _)
  have hP_ne : ∃ U, P_up U :=
    ⟨⟨macNeilleUpperClosure (∅ : Set (FreeOrderedMonoid Λ)),
      isMacNeilleClosedUpper_macNeilleUpperClosure ∅⟩,
      ∅, by simp, by simp⟩
  obtain ⟨U_max, ⟨⟨Y, hYZ, hUY⟩, hmax⟩⟩ := exists_maximal_of_wellFoundedGT P_up hP_ne
  refine ⟨Y, Set.Subset.antisymm (fun z hz ↦ ?_) ?_⟩
  · let Y' : Finset (FreeOrderedMonoid Λ) := insert z Y
    have hY'Z : (Y' : Set (FreeOrderedMonoid Λ)) ⊆ Z := by
      rw [Finset.coe_insert, Set.insert_subset_iff]
      exact ⟨hz, hYZ⟩
    let U' : {U : Set (FreeOrderedMonoid Λ) // IsMacNeilleClosedUpper U} :=
      ⟨macNeilleUpperClosure (Y' : Set _), isMacNeilleClosedUpper_macNeilleUpperClosure _⟩
    have hle : U_max ≤ U' := by
      change U_max.1 ⊆ U'.1
      rw [hUY]
      exact macNeilleUpperClosure_mono (Finset.subset_insert z Y)
    have hge : macNeilleUpperClosure (Y' : Set (FreeOrderedMonoid Λ)) ⊆ U_max.1 :=
      hmax ⟨Y', hY'Z, rfl⟩ hle
    exact hUY ▸ hge (subset_macNeilleUpperClosure (Y' : Set (FreeOrderedMonoid Λ))
      (Finset.mem_coe.mpr (Finset.mem_insert_self z Y)))
  · calc
      macNeilleUpperClosure (Y : Set (FreeOrderedMonoid Λ)) ⊆ macNeilleUpperClosure Z :=
        macNeilleUpperClosure_mono hYZ
      _ = Z := isMacNeilleClosedUpper_iff_macNeilleUpperClosure_eq.mp hZ

end CounterexamplesAndRemarks

end FreeOrderedMonoid

/-! ### 5. Conditional semilattice, conditional lattice, and dual forest specializations -/

/-- Every dual forest partial order is a conditional meet-semilattice: any pair bounded below is
comparable and therefore admits a greatest lower bound. -/
theorem isConditionalMeetSemilattice_of_isDualForestPoset {P : Type*} [PartialOrder P]
    (h : Order.IsDualForestPoset P) :
    IsConditionalMeetSemilattice P := by
  rw [isConditionalMeetSemilattice_iff]
  intro a b ⟨c, hc⟩
  have hca : c ≤ a := hc (Set.mem_insert a {b})
  have hcb : c ≤ b := hc (Set.mem_insert_of_mem a rfl)
  rcases Order.isDualForestPoset_iff.mp h hca hcb with hab | hba
  · refine ⟨a, isGLB_iff_le_iff.mpr fun x ↦ ⟨fun hxa y hy ↦ ?_, fun hx ↦ hx (Set.mem_insert a {b})⟩⟩
    exact hy.elim (fun h ↦ h ▸ hxa) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hxa.trans hab)
  · refine ⟨b, isGLB_iff_le_iff.mpr fun x ↦
      ⟨fun hxb y hy ↦ ?_, fun hx ↦ hx (Set.mem_insert_of_mem a rfl)⟩⟩
    exact hy.elim (fun h ↦ h ▸ hxb.trans hba) (fun h ↦ Set.mem_singleton_iff.mp h ▸ hxb)

/-- Every well-founded dual forest partial order is a conditional lattice. -/
theorem isConditionalLattice_of_isDualForestPoset_wellFoundedLT {P : Type*} [PartialOrder P]
    [WellFoundedLT P] (h : Order.IsDualForestPoset P) :
    IsConditionalLattice P := by
  rw [isConditionalLattice_iff]
  refine ⟨isConditionalMeetSemilattice_of_isDualForestPoset h, fun a b hub ↦ ?_⟩
  obtain ⟨j, hj_ub, hj_min⟩ :=
    exists_minimal_of_wellFoundedLT (· ∈ upperBounds ({a, b} : Set P)) hub
  refine ⟨j, hj_ub, fun u hu ↦ ?_⟩
  have haj : a ≤ j := hj_ub (Set.mem_insert a {b})
  have hau : a ≤ u := hu (Set.mem_insert a {b})
  rcases Order.isDualForestPoset_iff.mp h haj hau with hju | huj
  · exact hju
  · exact hj_min hu huj

namespace FreeOrderedMonoid

section ConditionalLatticeSpecializations
variable {Λ : Type*} [PartialOrder Λ]

private lemma isFGLowerSet_inter_Iic_of_isConditionalMeetSemilattice
    (h : IsConditionalMeetSemilattice Λ) (α β : Λ) :
    IsFGLowerSet (Set.Iic α ∩ Set.Iic β) := by
  rcases (Set.Iic α ∩ Set.Iic β).eq_empty_or_nonempty with hemp | ⟨c, hcα, hcβ⟩
  · exact isFGLowerSet_iff.mpr ⟨∅, by simp [hemp]⟩
  · have hbdd : BddBelow ({α, β} : Set Λ) := ⟨c, fun x hx ↦ by
      rcases hx with rfl | rfl <;> assumption⟩
    obtain ⟨m, hm⟩ := isConditionalMeetSemilattice_iff.mp h hbdd
    refine isFGLowerSet_iff.mpr ⟨{m}, ?_⟩
    ext x
    simp only [Finset.coe_singleton, SetLike.mem_coe, mem_lowerClosure, Set.mem_singleton_iff,
      exists_eq_left, Set.mem_inter_iff, Set.mem_Iic]
    rw [isGLB_iff_le_iff.mp hm x]
    exact ⟨fun hx ↦ ⟨hx (Set.mem_insert α {β}), hx (Set.mem_insert_of_mem α rfl)⟩,
      fun ⟨hxα, hxβ⟩ y hy ↦ hy.elim (fun h ↦ h ▸ hxα) (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hxβ)⟩

variable [WellFoundedLT Λ]

/-- Over a well-founded conditional meet-semilattice `Λ`, every proper MacNeille closed lower set
of `FreeOrderedMonoid Λ` is finitely generated and `DedekindCut (FreeOrderedMonoid Λ)` satisfies
`WellFoundedLT`. -/
theorem closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalMeetSemilattice
    (h : IsConditionalMeetSemilattice Λ) :
    (∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) ∧
      WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) :=
  closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal
    (isFGLowerSet_inter_Iic_of_isConditionalMeetSemilattice h)

/-- Over a well-founded conditional lattice `Λ`, every proper MacNeille closed lower set of
`FreeOrderedMonoid Λ` is finitely generated and `DedekindCut (FreeOrderedMonoid Λ)` satisfies
`WellFoundedLT`. -/
theorem closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalLattice
    (h : IsConditionalLattice Λ) :
    (∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) ∧
      WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) :=
  closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalMeetSemilattice
    h.isConditionalMeetSemilattice

/-- Over a well-founded dual forest `Λ`, every proper MacNeille closed lower set of
`FreeOrderedMonoid Λ` is finitely generated and `DedekindCut (FreeOrderedMonoid Λ)` satisfies
`WellFoundedLT`. -/
theorem closedLower_isFGLowerSet_and_wellFoundedLT_of_isDualForestPoset
    (h : Order.IsDualForestPoset Λ) :
    (∀ W : Set (FreeOrderedMonoid Λ),
      Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W) ∧
      WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) :=
  closedLower_isFGLowerSet_and_wellFoundedLT_of_isConditionalMeetSemilattice
    (isConditionalMeetSemilattice_of_isDualForestPoset h)

end ConditionalLatticeSpecializations

/-! ### 6. MacNeille closedness of nonempty finitely generated lower sets -/

section Lemma33
variable {Λ : Type*} [PartialOrder Λ]

private lemma of_mul_of_le_of_not_bddAbove {α β lam : Λ} (hα : lam ≤ α) (hβ : lam ≤ β)
    (hnbdd : ¬ BddAbove ({α, β} : Set Λ)) :
    ∀ z : FreeOrderedMonoid Λ, of α ≤ z → of β ≤ z → of lam * of lam ≤ z := by
  intro z
  induction z using FreeOrderedMonoid.inductionOn with
  | one =>
    intro hzα _
    exact (of_ne_one α (le_one_iff.mp hzα)).elim
  | of_mul c z ih =>
    intro hzα hzβ
    have hzα' : α ≤ c ∨ of α ≤ z := by
      have h := of_mul_le_of_mul_iff.mp (by simpa only [mul_one] using hzα : of α * 1 ≤ of c * z)
      exact h.imp And.left fun h' ↦ by simpa only [mul_one] using h'
    have hzβ' : β ≤ c ∨ of β ≤ z := by
      have h := of_mul_le_of_mul_iff.mp (by simpa only [mul_one] using hzβ : of β * 1 ≤ of c * z)
      exact h.imp And.left fun h' ↦ by simpa only [mul_one] using h'
    rcases hzα' with hαc | hzα_tail
    · rcases hzβ' with hβc | hzβ_tail
      · exact (hnbdd ⟨c, fun x hx ↦ by rcases hx with rfl | rfl <;> assumption⟩).elim
      · exact FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr (hα.trans hαc))
          ((of_le_of_iff.mpr hβ).trans hzβ_tail)
    · rcases hzβ' with hβc | hzβ_tail
      · exact FreeOrderedMonoid.mul_le_mul' (of_le_of_iff.mpr (hβ.trans hβc))
          ((of_le_of_iff.mpr hα).trans hzα_tail)
      · exact (ih hzα_tail hzβ_tail).trans (le_mul_left z (of c))

private lemma split_rightmost_ge (α : Λ) (x : FreeOrderedMonoid Λ) :
    ¬ of α ≤ x ∨
      ∃ (u s : FreeOrderedMonoid Λ) (β : Λ), x = u * of β * s ∧ α ≤ β ∧ ¬ of α ≤ s := by
  induction x using FreeOrderedMonoid.inductionOnRight with
  | one =>
    exact Or.inl fun h ↦ of_ne_one α (le_one_iff.mp h)
  | mul_of x₀ c ih =>
    by_cases hαc : α ≤ c
    · exact Or.inr ⟨x₀, 1, c, (mul_one _).symm, hαc, fun h ↦ of_ne_one α (le_one_iff.mp h)⟩
    · rcases ih with hnot | ⟨u, s₀, β, rfl, hαβ, hs₀⟩
      · refine Or.inl fun h ↦ ?_
        rcases of_le_iff.mp h with ⟨d, hd, hαd⟩
        rw [toList_mul_of, List.mem_append, List.mem_singleton] at hd
        rcases hd with hdx₀ | rfl
        · exact hnot (of_le_iff.mpr ⟨d, hdx₀, hαd⟩)
        · exact hαc hαd
      · refine Or.inr ⟨u, s₀ * of c, β, by simp only [mul_assoc], hαβ, fun h ↦ ?_⟩
        rcases of_le_iff.mp h with ⟨d, hd, hαd⟩
        rw [toList_mul_of, List.mem_append, List.mem_singleton] at hd
        rcases hd with hds₀ | rfl
        · exact hs₀ (of_le_iff.mpr ⟨d, hds₀, hαd⟩)
        · exact hαc hαd

private lemma not_of_le_mul {α : Λ} {s₁ s₂ : FreeOrderedMonoid Λ}
    (h₁ : ¬ of α ≤ s₁) (h₂ : ¬ of α ≤ s₂) :
    ¬ of α ≤ s₁ * s₂ := by
  intro h
  obtain ⟨d, hd, hαd⟩ := of_le_iff.mp h
  rw [toList_mul, List.mem_append] at hd
  rcases hd with hd₁ | hd₂
  · exact h₁ (of_le_iff.mpr ⟨d, hd₁, hαd⟩)
  · exact h₂ (of_le_iff.mpr ⟨d, hd₂, hαd⟩)

private lemma not_mul_of_le_mul_of_not_of_le {w' p s : FreeOrderedMonoid Λ} {α : Λ}
    (hwp : ¬ w' * of α ≤ p) (hs : ¬ of α ≤ s) :
    ¬ w' * of α ≤ p * s := by
  intro h
  obtain ⟨u₁, u₂, heq, hu₁, hu₂⟩ := le_mul_iff.mp h
  induction u₂ using FreeOrderedMonoid.inductionOnRight with
  | one =>
    rw [mul_one] at heq
    exact hwp (heq ▸ hu₁)
  | mul_of u₂' d _ =>
    have hlist : (w' * of α).toList = (u₁ * u₂' * of d).toList := by
      simpa only [mul_assoc] using congrArg toList heq
    rw [toList_mul_of, toList_mul_of] at hlist
    have hdα : [α] = [d] := (List.append_inj' hlist rfl).2
    have rfl_d : d = α := List.singleton_injective hdα.symm
    subst rfl_d
    exact hs ((le_mul_left (of d) u₂').trans hu₂)

private lemma not_mul_of_le_mul_of_of_not_le {w' z' : FreeOrderedMonoid Λ} {α lam : Λ}
    (hwz' : ¬ w' ≤ z') :
    ¬ w' * of α ≤ z' * of lam := by
  rw [mul_of_le_mul_of_iff]
  rintro (⟨hle, _⟩ | hle)
  · exact hwz' hle
  · exact hwz' ((le_mul_right w' (of α)).trans hle)

private lemma exists_upper_not_ge_pair
    (hCompat : ∀ ⦃α β : Λ⦄, AreCompatible α β → BddAbove ({α, β} : Set Λ))
    (w x y : FreeOrderedMonoid Λ) (hwx : ¬ w ≤ x) (hwy : ¬ w ≤ y) :
    ∃ z : FreeOrderedMonoid Λ, x ≤ z ∧ y ≤ z ∧ ¬ w ≤ z := by
  induction w using FreeOrderedMonoid.inductionOnRight generalizing x y with
  | one => exact (hwx (one_le x)).elim
  | mul_of w' α ih =>
    rcases split_rightmost_ge α x with hnx | ⟨u, sx, β, rfl, hαβ, hsx⟩
    · exact ⟨y * x, le_mul_left x y, le_mul_right y x,
        not_mul_of_le_mul_of_not_of_le hwy hnx⟩
    · rcases split_rightmost_ge α y with hny | ⟨v, sy, γ, rfl, hαγ, hsy⟩
      · exact ⟨(u * of β * sx) * y, le_mul_right _ y, le_mul_left y _,
          not_mul_of_le_mul_of_not_of_le hwx hny⟩
      · have hwu : ¬ w' ≤ u := fun hle ↦
          hwx ((FreeOrderedMonoid.mul_le_mul' hle (of_le_of_iff.mpr hαβ)).trans
            (le_mul_right (u * of β) sx))
        have hwv : ¬ w' ≤ v := fun hle ↦
          hwy ((FreeOrderedMonoid.mul_le_mul' hle (of_le_of_iff.mpr hαγ)).trans
            (le_mul_right (v * of γ) sy))
        obtain ⟨z', huz', hvz', hwz'⟩ := ih u v hwu hwv
        have hcomp : AreCompatible β γ :=
          areCompatible_iff.mpr ⟨α, fun d hd ↦ by rcases hd with rfl | rfl <;> assumption⟩
        obtain ⟨lam, hlam⟩ := hCompat hcomp
        have hβlam : β ≤ lam := hlam (Set.mem_insert β {γ})
        have hγlam : γ ≤ lam := hlam (Set.mem_insert_of_mem β rfl)
        refine ⟨z' * of lam * (sx * sy), ?_, ?_, ?_⟩
        · exact FreeOrderedMonoid.mul_le_mul'
            (FreeOrderedMonoid.mul_le_mul' huz' (of_le_of_iff.mpr hβlam)) (le_mul_right sx sy)
        · exact FreeOrderedMonoid.mul_le_mul'
            (FreeOrderedMonoid.mul_le_mul' hvz' (of_le_of_iff.mpr hγlam)) (le_mul_left sy sx)
        · exact not_mul_of_le_mul_of_not_of_le
            (not_mul_of_le_mul_of_of_not_le hwz') (not_of_le_mul hsx hsy)

private lemma exists_upper_not_ge_finset
    (hCompat : ∀ ⦃α β : Λ⦄, AreCompatible α β → BddAbove ({α, β} : Set Λ))
    (w : FreeOrderedMonoid Λ) {F : Finset (FreeOrderedMonoid Λ)} (hF : F.Nonempty)
    (hwF : ∀ x ∈ F, ¬ w ≤ x) :
    ∃ z : FreeOrderedMonoid Λ, (∀ x ∈ F, x ≤ z) ∧ ¬ w ≤ z := by
  classical
  induction hF using Finset.Nonempty.cons_induction with
  | singleton x =>
    exact ⟨x, fun y hy ↦ (Finset.mem_singleton.mp hy).le, hwF x (Finset.mem_singleton_self x)⟩
  | cons y F hy _ ih =>
    obtain ⟨z₁, hz₁, hwz₁⟩ := ih fun x hx ↦ hwF x (Finset.mem_cons_of_mem hx)
    have hwy : ¬ w ≤ y := hwF y (Finset.mem_cons_self y F)
    obtain ⟨z, hyz, hz₁z, hwz⟩ := exists_upper_not_ge_pair hCompat w y z₁ hwy hwz₁
    refine ⟨z, fun x hx ↦ ?_, hwz⟩
    rcases Finset.mem_cons.mp hx with rfl | hxF
    · exact hyz
    · exact (hz₁ x hxF).trans hz₁z

/-- **Characterization of alphabets where all nonempty finitely generated lower sets of words are
MacNeille closed**: every nonempty finitely generated lower set `W` in `FreeOrderedMonoid Λ`
satisfies `Order.IsNormalCut W` if and only if every compatible pair of letters in `Λ` is bounded
above in `Λ`. -/
theorem forall_isNonemptyFGLowerSet_isNormalCut_iff :
    (∀ W : Set (FreeOrderedMonoid Λ), IsNonemptyFGLowerSet W → Order.IsNormalCut W) ↔
      ∀ ⦃α β : Λ⦄, AreCompatible α β → BddAbove ({α, β} : Set Λ) := by
  classical
  constructor
  · intro hFG α β hcomp
    by_contra hnbdd
    obtain ⟨lam, hlam⟩ := areCompatible_iff.mp hcomp
    have hlamα : lam ≤ α := hlam (Set.mem_insert α {β})
    have hlamβ : lam ≤ β := hlam (Set.mem_insert_of_mem α rfl)
    let F : Finset (FreeOrderedMonoid Λ) := {of α, of β}
    let W : Set (FreeOrderedMonoid Λ) := lowerClosure (F : Set (FreeOrderedMonoid Λ))
    have hW_fg : IsNonemptyFGLowerSet W :=
      isNonemptyFGLowerSet_iff.mpr ⟨F, Finset.insert_nonempty _ _, rfl⟩
    have hW_norm : lowerBounds (upperBounds W) = W := Order.isNormalCut_iff.mp (hFG W hW_fg)
    have hmem : of lam * of lam ∈ lowerBounds (upperBounds W) := by
      intro z hz
      have hzα : of α ≤ z := hz (subset_lowerClosure (by simp [F]))
      have hzβ : of β ≤ z := hz (subset_lowerClosure (by simp [F]))
      exact of_mul_of_le_of_not_bddAbove hlamα hlamβ hnbdd z hzα hzβ
    rw [hW_norm] at hmem
    obtain ⟨u, huF, hle⟩ := mem_lowerClosure.mp hmem
    have hlen := length_le_of_le hle
    simp only [F, Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at huF
    rcases huF with rfl | rfl <;>
      · simp only [length_mul, length_of] at hlen; omega
  · intro hCompat W hW
    obtain ⟨F, hFne, rfl⟩ := isNonemptyFGLowerSet_iff.mp hW
    rw [Order.isNormalCut_iff]
    refine Set.Subset.antisymm (fun w hw ↦ ?_) (subset_lowerBounds_upperBounds _)
    by_contra hwF
    have hnot : ∀ x ∈ F, ¬ w ≤ x := fun x hx hwx ↦
      hwF (mem_lowerClosure.mpr ⟨x, Finset.mem_coe.mpr hx, hwx⟩)
    obtain ⟨z, hzF, hwz⟩ := exists_upper_not_ge_finset hCompat w hFne hnot
    have hz_ub : z ∈ upperBounds (lowerClosure (F : Set (FreeOrderedMonoid Λ)) : Set _) := by
      intro u hu
      obtain ⟨x, hx, hux⟩ := mem_lowerClosure.mp hu
      exact hux.trans (hzF x (Finset.mem_coe.mp hx))
    exact hwz (hw hz_ub)

/-- Concrete negative benchmark on `ThreeLetterVPoset`: the finitely generated lower set
`lowerClosure {of lam, of mu}` is not MacNeille closed (`¬ Order.IsNormalCut`), because `lam` and
`mu` share the lower bound `nu` without having an upper bound. -/
theorem not_isNormalCut_lowerClosure_lam_mu :
    ¬ Order.IsNormalCut
      (lowerClosure
        ({of ThreeLetterVPoset.lam, of ThreeLetterVPoset.mu} :
          Set (FreeOrderedMonoid ThreeLetterVPoset)) :
        Set (FreeOrderedMonoid ThreeLetterVPoset)) := by
  intro hnorm
  have hW_eq : lowerBounds (upperBounds _) = _ := Order.isNormalCut_iff.mp hnorm
  have hmem : of ThreeLetterVPoset.nu * of ThreeLetterVPoset.nu ∈
      lowerBounds (upperBounds
        (lowerClosure ({of ThreeLetterVPoset.lam, of ThreeLetterVPoset.mu} : Set _) : Set _)) := by
    intro z hz
    have hz₁ : of ThreeLetterVPoset.lam ≤ z := hz (subset_lowerClosure (Set.mem_insert _ _))
    have hz₂ : of ThreeLetterVPoset.mu ≤ z :=
      hz (subset_lowerClosure (Set.mem_insert_of_mem _ rfl))
    exact of_mul_of_le_of_not_bddAbove ThreeLetterVPoset.nu_lt_lam.le ThreeLetterVPoset.nu_lt_mu.le
      ThreeLetterVPoset.not_bddAbove_lam_mu z hz₁ hz₂
  rw [hW_eq] at hmem
  obtain ⟨u, hu, hle⟩ := mem_lowerClosure.mp hmem
  have hlen := length_le_of_le hle
  rcases hu with rfl | rfl <;>
    · simp only [length_mul, length_of] at hlen; omega

/-- **Jullien's specialization for unordered alphabets**: if `Λ` is an antichain
(`IsAntichain (· ≤ ·) Set.univ`), then every nonempty finitely generated lower set `W` in
`FreeOrderedMonoid Λ` is MacNeille closed (`Order.IsNormalCut W`). -/
theorem isNormalCut_of_isAntichain_univ (hA : IsAntichain (· ≤ ·) (Set.univ : Set Λ))
    {W : Set (FreeOrderedMonoid Λ)} (hW : IsNonemptyFGLowerSet W) :
    Order.IsNormalCut W := by
  refine forall_isNonemptyFGLowerSet_isNormalCut_iff.mpr (fun α β hcomp ↦ ?_) W hW
  obtain ⟨c, hc⟩ := areCompatible_iff.mp hcomp
  have hcα : c = α := hA.eq trivial trivial (hc (Set.mem_insert α {β}))
  have hcβ : c = β := hA.eq trivial trivial (hc (Set.mem_insert_of_mem α rfl))
  subst hcα hcβ
  exact ⟨c, fun x hx ↦ by rcases hx with rfl | rfl <;> exact le_rfl⟩

end Lemma33

/-! ### 7. Characterization of closed lower sets and specializations -/

section Theorem34
variable {Λ : Type*} [PartialOrder Λ]

private lemma isNonemptyFGLowerSet_of_isNormalCut_of_isFGLowerSet
    {W : Set (FreeOrderedMonoid Λ)} (hnorm : Order.IsNormalCut W) (hfg : IsFGLowerSet W) :
    IsNonemptyFGLowerSet W := by
  obtain ⟨F, hF⟩ := isFGLowerSet_iff.mp hfg
  refine isNonemptyFGLowerSet_iff.mpr ⟨F, Finset.nonempty_iff_ne_empty.mpr ?_, hF⟩
  rintro rfl
  have h1 : (1 : FreeOrderedMonoid Λ) ∈ W := by
    rw [← Order.isNormalCut_iff.mp hnorm]
    exact fun u _ ↦ one_le u
  rw [← hF, Finset.coe_empty, lowerClosure_empty, LowerSet.coe_bot] at h1
  exact h1

/-- **Characterization of alphabets whose MacNeille closed lower sets are well-founded and consist
of $\Lambda^{\ast}$ and all nonempty finitely generated lower sets**: `DedekindCut
(FreeOrderedMonoid Λ)` satisfies `WellFoundedLT` and the MacNeille closed lower sets of
`FreeOrderedMonoid Λ` are precisely `Set.univ` and all `IsNonemptyFGLowerSet` subsets if and
only if `Λ` satisfies `WellFoundedLT` and every incomparable compatible pair `{α, β}` in `Λ` is
bounded above and has a finitely generated principal-lower-set intersection `Set.Iic α ∩ Set.Iic β`.
-/
theorem closedLower_characterization_iff :
    (WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) ∧
      ∀ W : Set (FreeOrderedMonoid Λ),
        Order.IsNormalCut W ↔ W = Set.univ ∨ IsNonemptyFGLowerSet W) ↔
      (WellFoundedLT Λ ∧
        ∀ ⦃α β : Λ⦄, AreIncomparable α β → AreCompatible α β →
          BddAbove ({α, β} : Set Λ) ∧ IsFGLowerSet (Set.Iic α ∩ Set.Iic β)) := by
  constructor
  · rintro ⟨hwf, hchar⟩
    have hClosed : ∀ W : Set (FreeOrderedMonoid Λ),
        Order.IsNormalCut W → W ≠ Set.univ → IsFGLowerSet W := fun W hW hne ↦
      ((hchar W).mp hW).resolve_left hne |>.isFGLowerSet
    have hFG_closed : ∀ W : Set (FreeOrderedMonoid Λ),
        IsNonemptyFGLowerSet W → Order.IsNormalCut W := fun W hW ↦
      (hchar W).mpr (Or.inr hW)
    obtain ⟨hwfΛ, hInter⟩ := wellFoundedLT_and_closedLower_isFGLowerSet_iff.mp ⟨hwf, hClosed⟩
    have hCompat := forall_isNonemptyFGLowerSet_isNormalCut_iff.mp hFG_closed
    exact ⟨hwfΛ, fun α β _ hcomp ↦ ⟨hCompat hcomp, hInter α β⟩⟩
  · rintro ⟨hwfΛ, hInc⟩
    have hInter : ∀ α β : Λ, IsFGLowerSet (Set.Iic α ∩ Set.Iic β) := by
      intro α β
      by_cases hab : α ≤ β
      · refine isFGLowerSet_iff.mpr ⟨{α}, ?_⟩
        ext x
        simp only [Finset.coe_singleton, SetLike.mem_coe, mem_lowerClosure,
          Set.mem_singleton_iff, exists_eq_left, Set.mem_inter_iff, Set.mem_Iic]
        exact ⟨fun hx ↦ ⟨hx, hx.trans hab⟩, fun h ↦ h.1⟩
      · by_cases hba : β ≤ α
        · refine isFGLowerSet_iff.mpr ⟨{β}, ?_⟩
          ext x
          simp only [Finset.coe_singleton, SetLike.mem_coe, mem_lowerClosure,
            Set.mem_singleton_iff, exists_eq_left, Set.mem_inter_iff, Set.mem_Iic]
          exact ⟨fun hx ↦ ⟨hx.trans hba, hx⟩, fun h ↦ h.2⟩
        · rcases (Set.Iic α ∩ Set.Iic β).eq_empty_or_nonempty with hemp | ⟨c, hcα, hcβ⟩
          · exact isFGLowerSet_iff.mpr ⟨∅, by simp [hemp]⟩
          · exact (hInc (areIncomparable_iff.mpr ⟨hab, hba⟩)
              (areCompatible_iff.mpr ⟨c, fun x hx ↦ by
                rcases hx with rfl | rfl <;> assumption⟩)).2
    have hCompat : ∀ ⦃α β : Λ⦄, AreCompatible α β → BddAbove ({α, β} : Set Λ) := by
      intro α β hcomp
      by_cases hab : α ≤ β
      · refine ⟨β, fun x hx ↦ ?_⟩
        rcases hx with rfl | rfl
        · exact hab
        · exact le_rfl
      · by_cases hba : β ≤ α
        · refine ⟨α, fun x hx ↦ ?_⟩
          rcases hx with rfl | rfl
          · exact le_rfl
          · exact hba
        · exact (hInc (areIncomparable_iff.mpr ⟨hab, hba⟩) hcomp).1
    obtain ⟨hClosed, hwfD⟩ := closedLower_isFGLowerSet_and_wellFoundedLT_of_inter_principal hInter
    have hFG_closed := forall_isNonemptyFGLowerSet_isNormalCut_iff.mpr hCompat
    refine ⟨hwfD, fun W ↦ ⟨fun hW ↦ ?_, ?_⟩⟩
    · by_cases hne : W = Set.univ
      · exact Or.inl hne
      · exact Or.inr (isNonemptyFGLowerSet_of_isNormalCut_of_isFGLowerSet hW (hClosed W hW hne))
    · rintro (rfl | hW)
      · exact Order.isNormalCut_univ
      · exact hFG_closed W hW

/-- **Dual forest specialization of the closed-lower-set characterization**: for any well-founded
dual forest `Λ`, `DedekindCut (FreeOrderedMonoid Λ)` satisfies `WellFoundedLT` and the MacNeille
closed lower sets of `FreeOrderedMonoid Λ` are precisely `Set.univ` and all nonempty finitely
generated lower sets. -/
theorem closedLower_characterization_of_isDualForestPoset [WellFoundedLT Λ]
    (h : Order.IsDualForestPoset Λ) :
    WellFoundedLT (DedekindCut (FreeOrderedMonoid Λ)) ∧
      ∀ W : Set (FreeOrderedMonoid Λ),
        Order.IsNormalCut W ↔ W = Set.univ ∨ IsNonemptyFGLowerSet W := by
  refine closedLower_characterization_iff.mpr ⟨‹_›, fun α β hinc hcomp ↦ ?_⟩
  exact (areIncompatible_iff.mp
    (isDualForestPoset_iff_incompatible_of_incomparable.mp h hinc)
    (areCompatible_iff.mp hcomp)).elim

end Theorem34

section DisjointUnionOfLattices

private lemma sigma_fst_eq_of_le {ι : Type*} {P : ι → Type*} [∀ i, LE (P i)]
    {x y : Σ i, P i} (h : x ≤ y) : x.1 = y.1 := by
  cases h; rfl

private lemma wellFoundedLT_sigma {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)]
    [∀ i, WellFoundedLT (P i)] :
    WellFoundedLT (Σ i, P i) :=
  WellFounded.intro fun (x : Σ i, P i) ↦ by
    rcases x with ⟨i, a⟩
    refine WellFoundedLT.induction
      (motive := fun a ↦ Acc (· < ·) (⟨i, a⟩ : Σ k, P k))
      a fun a ih ↦ Acc.intro (⟨i, a⟩ : Σ k, P k) fun y hlt ↦ ?_
    rcases y with ⟨j, b⟩
    have hji : j = i := sigma_fst_eq_of_le hlt.le
    subst hji
    have hba : b ≤ a := Sigma.mk_le_mk_iff.mp hlt.le
    have hba_lt : b < a := lt_of_le_of_ne hba fun h ↦ hlt.ne (h ▸ rfl)
    exact ih b hba_lt

private lemma not_isMin_of_le_of_not_isMin {P : Type*} [Preorder P] {x y : P}
    (hxy : x ≤ y) (hx : ¬ IsMin x) :
    ¬ IsMin y := by
  intro hy
  apply hx
  intro z hzx
  exact hxy.trans (hy (hzx.trans hxy))

/-- **Specialization to disjoint unions of well-founded lattices with minimal elements removed**:
for any indexed family of well-founded lattices `L : ι → Type*`, the subtype
`{x : Σ i, L i // ¬ IsMin x}` obtained by removing the antichain of minimal elements has a
well-founded MacNeille completion `DedekindCut (FreeOrderedMonoid _)` whose closed lower sets are
precisely `Set.univ` and all nonempty finitely generated lower sets. -/
theorem closedLower_characterization_sigma_lattice_subtype_not_isMin {ι : Type*}
    (L : ι → Type*) [∀ i, Lattice (L i)] [∀ i, WellFoundedLT (L i)] :
    WellFoundedLT (DedekindCut (FreeOrderedMonoid {x : Σ i, L i // ¬ IsMin x})) ∧
      ∀ W : Set (FreeOrderedMonoid {x : Σ i, L i // ¬ IsMin x}),
        Order.IsNormalCut W ↔ W = Set.univ ∨ IsNonemptyFGLowerSet W := by
  have hwfSigma : WellFoundedLT (Σ i, L i) := wellFoundedLT_sigma
  have hwfSub : WellFoundedLT {x : Σ i, L i // ¬ IsMin x} :=
    (OrderEmbedding.subtype fun x : Σ i, L i ↦ ¬ IsMin x).wellFoundedLT
  refine closedLower_characterization_iff.mpr ⟨hwfSub, ?_⟩
  rintro ⟨⟨i, a⟩, ha_nmin⟩ ⟨⟨j, b⟩, _⟩ _ hcomp
  obtain ⟨⟨⟨k, c⟩, hc_nmin⟩, hc⟩ := areCompatible_iff.mp hcomp
  have hca : (⟨k, c⟩ : Σ r, L r) ≤ ⟨i, a⟩ := hc (Set.mem_insert _ _)
  have hcb : (⟨k, c⟩ : Σ r, L r) ≤ ⟨j, b⟩ := hc (Set.mem_insert_of_mem _ rfl)
  have hki : k = i := sigma_fst_eq_of_le hca
  have hkj : k = j := sigma_fst_eq_of_le hcb
  subst hki hkj
  have hca' : c ≤ a := Sigma.mk_le_mk_iff.mp hca
  have hcb' : c ≤ b := Sigma.mk_le_mk_iff.mp hcb
  have hsup_nmin : ¬ IsMin (⟨k, a ⊔ b⟩ : Σ r, L r) :=
    not_isMin_of_le_of_not_isMin (Sigma.mk_le_mk_iff.mpr le_sup_left) ha_nmin
  have hinf_nmin : ¬ IsMin (⟨k, a ⊓ b⟩ : Σ r, L r) :=
    not_isMin_of_le_of_not_isMin (Sigma.mk_le_mk_iff.mpr (le_inf hca' hcb')) hc_nmin
  refine ⟨⟨⟨⟨k, a ⊔ b⟩, hsup_nmin⟩, fun x hx ↦ ?_⟩, ?_⟩
  · rcases hx with rfl | rfl
    · exact Sigma.mk_le_mk_iff.mpr le_sup_left
    · exact Sigma.mk_le_mk_iff.mpr le_sup_right
  · let m : {x : Σ r, L r // ¬ IsMin x} := ⟨⟨k, a ⊓ b⟩, hinf_nmin⟩
    refine isFGLowerSet_iff.mpr ⟨{m}, ?_⟩
    ext ⟨⟨r, d⟩, hd_nmin⟩
    simp only [Finset.coe_singleton, SetLike.mem_coe, mem_lowerClosure, Set.mem_singleton_iff,
      exists_eq_left, Set.mem_inter_iff, Set.mem_Iic, Subtype.mk_le_mk, m]
    constructor
    · intro hd
      have hrk : r = k := sigma_fst_eq_of_le hd
      subst hrk
      have hdm : d ≤ a ⊓ b := Sigma.mk_le_mk_iff.mp hd
      exact ⟨Sigma.mk_le_mk_iff.mpr (hdm.trans inf_le_left),
        Sigma.mk_le_mk_iff.mpr (hdm.trans inf_le_right)⟩
    · rintro ⟨hda, hdb⟩
      have hrk : r = k := sigma_fst_eq_of_le hda
      subst hrk
      have hda' : d ≤ a := Sigma.mk_le_mk_iff.mp hda
      have hdb' : d ≤ b := Sigma.mk_le_mk_iff.mp hdb
      exact Sigma.mk_le_mk_iff.mpr (le_inf hda' hdb')

end DisjointUnionOfLattices

end FreeOrderedMonoid

end Papers.arxiv_1712_08516
