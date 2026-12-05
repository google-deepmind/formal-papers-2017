module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08830.SubmodelDeletion
public import Papers.arxiv_1704_08830.WalkReflection

import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.ZFC.Cardinal
import Mathlib.SetTheory.ZFC.Ordinal

/-!
# Transfinite Chains of Elementary Submodels and the Main Submodel Lemma

This module constructs transfinite chains of `paperSigma`-elementary submodels and proves Lemma 7
of Attila Joó's paper (`arXiv:1704.08830v5`, *Advances in Combinatorics*, 2021, No. 2,
`doi:10.19086/aic.18702`) together with its undirected Nash-Williams counterpart under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_1704_08830.exists_elementarySubmodel_hasDicyclePartition`: Lemma 7 — for every
  infinite set `B : ZFSet.{u}`, there exists a `paperSigma`-elementary submodel `M ⊇ B` of
  cardinality `M.card = B.card` such that for every small cut-balanced digraph `(G, o)` encoded in
  `M`, the induced submodel digraph `D(M)` admits a directed cycle partition.
* `Papers.arxiv_1704_08830.exists_elementarySubmodel_hasCyclePartition`: undirected counterpart of
  Lemma 7 producing a `paperSigma`-elementary submodel `M ⊇ B` with `M.card = B.card` such that
  `G(M)` admits a cycle partition for every small multigraph `G` encoded in `M` satisfying
  `IsCutEvenOrInfinite G`.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 4, Lemma 7 (lines 335--434):
  `exists_elementarySubmodel_hasDicyclePartition`.
* Section 1, Theorem 1 transfinite submodel step (lines 117--119, 335--434):
  `exists_elementarySubmodel_hasCyclePartition`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal Function Set
open scoped Graph ZFSet

universe u

/-! ### Section 1: Ordinal, Cardinal, and `ZFSet` Chain Helpers -/

section ChainHelpers

private lemma lt_add_one_ord (a : Ordinal.{u}) : a < a + 1 := by
  rw [← Order.succ_eq_add_one]
  exact Order.lt_succ a

private lemma add_one_le_of_lt_ord {a b : Ordinal.{u}} (h : a < b) : a + 1 ≤ b := by
  rw [← Order.succ_eq_add_one]
  exact Order.succ_le_of_lt h

private lemma lt_add_one_iff_le_ord {a b : Ordinal.{u}} : a < b + 1 ↔ a ≤ b := by
  rw [← Order.succ_eq_add_one, Order.lt_succ_iff]

private lemma add_one_lt_of_isSuccLimit {a b : Ordinal.{u}} (hb : Order.IsSuccLimit b)
    (h : a < b) : a + 1 < b := by
  rw [← Order.succ_eq_add_one]
  exact hb.succ_lt_iff.mpr h

private lemma not_isSuccLimit_add_one (a : Ordinal.{u}) : ¬ Order.IsSuccLimit (a + 1) :=
  fun hlim ↦ (lt_irrefl (a + 1)) (add_one_lt_of_isSuccLimit hlim (lt_add_one_ord a))

private lemma eq_add_one_of_pos_of_not_isSuccLimit {α : Ordinal.{u}} (hpos : 0 < α)
    (hlim : ¬ Order.IsSuccLimit α) : α.pred + 1 = α ∧ α.pred < α := by
  have hnot_min : ¬ IsMin α := fun h ↦ hpos.ne' (isMin_iff_eq_bot.mp h)
  have hnot_pre : ¬ Order.IsSuccPrelimit α := fun hpre ↦
    hlim ((Order.isSuccLimit_iff α).mpr ⟨hnot_min, hpre⟩)
  have hsucc : Order.succ α.pred = α := Ordinal.succ_pred_eq_iff_not_isSuccPrelimit.mpr hnot_pre
  rw [Order.succ_eq_add_one] at hsucc
  exact ⟨hsucc, Ordinal.pred_lt_iff_not_isSuccPrelimit.mpr hnot_pre⟩

private lemma zfset_subset_union_left (x y : ZFSet.{u}) : x ⊆ x ∪ y :=
  fun _ hz ↦ ZFSet.mem_union.mpr (Or.inl hz)

private lemma zfset_subset_union_right (x y : ZFSet.{u}) : y ⊆ x ∪ y :=
  fun _ hz ↦ ZFSet.mem_union.mpr (Or.inr hz)

private lemma mk_coe_zfset (x : ZFSet.{u}) :
    #(x : Set ZFSet.{u}) = Cardinal.lift.{u + 1, u} x.card := by
  rw [← ZFSet.cardinalMk_coe_sort]
  exact Cardinal.mk_congr (Equiv.refl _)

private lemma zfset_card_range_Iio_le (α : Ordinal.{u}) (f : Set.Iio α → ZFSet.{u}) :
    (ZFSet.range f).card ≤ α.card := by
  apply Cardinal.lift_le.{u + 1}.mp
  rw [← mk_coe_zfset, ← Ordinal.cardinalMk_Iio]
  have hcoe : ((ZFSet.range f : ZFSet.{u}) : Set ZFSet.{u}) = Set.range f := by
    ext x
    simp
  rw [hcoe]
  exact Cardinal.mk_range_le

private lemma zfset_card_iUnion_Iio_le {α : Ordinal.{u}} {μ : Cardinal.{u}}
    (f : Set.Iio α → ZFSet.{u}) (hf : ∀ i : Set.Iio α, (f i).card ≤ μ) :
    (ZFSet.iUnion f).card ≤ α.card * μ := by
  apply Cardinal.lift_le.{u + 1}.mp
  rw [← mk_coe_zfset, Cardinal.lift_mul, ← Ordinal.cardinalMk_Iio]
  have hcoe : ((ZFSet.iUnion f : ZFSet.{u}) : Set ZFSet.{u}) =
      ⋃ i : Set.Iio α, (f i : Set ZFSet.{u}) := by
    ext x
    simp
  rw [hcoe]
  refine (Cardinal.mk_iUnion_le _).trans (mul_le_mul' le_rfl (ciSup_le' fun i ↦ ?_))
  rw [mk_coe_zfset, Cardinal.lift_le]
  exact hf i

private lemma isSigmaElementary_iUnion_Iio {α : Ordinal.{u}} (hpos : 0 < α)
    (M : Ordinal.{u} → ZFSet.{u})
    (hmono : ∀ ⦃γ₁ γ₂⦄, γ₁ ≤ γ₂ → γ₂ < α → M γ₁ ⊆ M γ₂)
    (helem : ∀ γ < α, IsSigmaElementary paperSigma (M γ)) :
    IsSigmaElementary paperSigma (ZFSet.iUnion fun γ : Set.Iio α ↦ M γ.1) := by
  have : Nonempty (Set.Iio α) := ⟨⟨0, hpos⟩⟩
  refine isSigmaElementary_iUnion_of_directed paperSigma (M := fun γ : Set.Iio α ↦ M γ.1)
    (fun i j ↦ ⟨⟨max i.1 j.1, mem_Iio.mpr (max_lt i.2 j.2)⟩,
      hmono (le_max_left _ _) (max_lt i.2 j.2),
      hmono (le_max_right _ _) (max_lt i.2 j.2)⟩)
    (fun i ↦ helem i.1 i.2)
    (fun i x hx ↦ ZFSet.mem_iUnion.mpr ⟨i, hx⟩)
    (fun x hx ↦ ZFSet.mem_iUnion.mp hx)

/-! ### Section 2: General Transfinite Submodel Construction -/

private theorem exists_elementarySubmodel_of_countable_and_chain (P : ZFSet.{u} → Prop)
    (hbase : ∀ M : ZFSet.{u}, IsSigmaElementary paperSigma M → M.card = ℵ₀ → P M)
    (hchain : ∀ (κ : Cardinal.{u}), ℵ₀ < κ → ∀ (M_chain : Ordinal.{u} → ZFSet.{u}),
      (∀ α, Ordinal.omega0 ≤ α → α < κ.ord →
        α.toZFSet ⊆ M_chain α ∧ (M_chain α).card = α.card ∧
          IsSigmaElementary paperSigma (M_chain α)) →
      (∀ γ α, γ < α → α < κ.ord → M_chain γ ⊆ M_chain α) →
      (∀ γ α, Ordinal.omega0 ≤ γ → γ < α → α < κ.ord → M_chain γ ∈ M_chain α) →
      (∀ α, Ordinal.omega0 < α → α < κ.ord → Order.IsSuccLimit α →
        M_chain α = ZFSet.iUnion fun γ : Set.Iio α ↦ M_chain γ.1) →
      (∀ α, Ordinal.omega0 ≤ α → α + 1 < κ.ord → P (M_chain (α + 1))) →
      IsSigmaElementary paperSigma (ZFSet.iUnion fun α : Set.Iio κ.ord ↦ M_chain α.1) →
      P (ZFSet.iUnion fun α : Set.Iio κ.ord ↦ M_chain α.1))
    (B : ZFSet.{u}) (hB : ℵ₀ ≤ B.card) :
    ∃ M : ZFSet.{u}, B ⊆ M ∧ M.card = B.card ∧ IsSigmaElementary paperSigma M ∧ P M := by
  classical
  suffices hmain : ∀ κ : Cardinal.{u}, ∀ B : ZFSet.{u}, ℵ₀ ≤ B.card → B.card = κ →
      ∃ M : ZFSet.{u}, B ⊆ M ∧ M.card = B.card ∧ IsSigmaElementary paperSigma M ∧ P M from
    hmain B.card B hB rfl
  intro κ
  induction κ using WellFoundedLT.induction with
  | ind κ ih =>
    intro B hB hκ
    have ih' : ∀ B' : ZFSet.{u}, ℵ₀ ≤ B'.card → B'.card < κ →
        ∃ M' : ZFSet.{u}, B' ⊆ M' ∧ M'.card = B'.card ∧
          IsSigmaElementary paperSigma M' ∧ P M' :=
      fun B' hB' hlt ↦ ih B'.card hlt B' hB' rfl
    rcases eq_or_lt_of_le (hκ ▸ hB : ℵ₀ ≤ κ) with rfl | hκ_gt
    · obtain ⟨M, hBM, hMcard, hMelem⟩ := exists_sigmaElementary_card_eq paperSigma hB
      exact ⟨M, hBM, hMcard, hMelem, hbase M hMelem (hMcard.trans hκ)⟩
    · let lam : Ordinal.{u} := κ.ord
      have hlam_card : lam.card = κ := Cardinal.card_ord κ
      have hω_lt_lam : Ordinal.omega0 < lam := Cardinal.omega0_lt_ord.mpr hκ_gt
      have hlam_lim : Order.IsSuccLimit lam := Cardinal.isSuccLimit_ord hκ_gt.le
      have hmk_B : #(Set.Iio lam) = #(B : Set ZFSet.{u}) := by
        rw [Ordinal.cardinalMk_Iio, hlam_card, mk_coe_zfset, hκ]
      obtain ⟨fB⟩ := Cardinal.eq.mp hmk_B
      let B_seg : Ordinal.{u} → ZFSet.{u} := fun α ↦
        ZFSet.range fun γ : Set.Iio α ↦
          if hγ : γ.1 ∈ Set.Iio lam then (fB ⟨γ.1, hγ⟩).1 else ∅
      have hB_seg_mono : ∀ {γ α : Ordinal.{u}}, γ ≤ α → B_seg γ ⊆ B_seg α := by
        intro γ α hle x hx
        obtain ⟨⟨η, hηγ⟩, rfl⟩ := ZFSet.mem_range.mp hx
        exact ZFSet.mem_range.mpr ⟨⟨η, hηγ.trans_le hle⟩, rfl⟩
      have hB_seg_card : ∀ α : Ordinal.{u}, (B_seg α).card ≤ α.card :=
        fun α ↦ zfset_card_range_Iio_le α _
      have hB_sub_seg : ∀ b ∈ B, ∃ γ < lam, b ∈ B_seg (γ + 1) := by
        intro b hb
        let idx := fB.symm ⟨b, hb⟩
        refine ⟨idx.1, idx.2,
          ZFSet.mem_range.mpr ⟨⟨idx.1, mem_Iio.mpr (lt_add_one_ord idx.1)⟩, ?_⟩⟩
        dsimp only
        simp only [idx.2, ↓reduceDIte, Subtype.coe_eta]
        exact congrArg Subtype.val (fB.apply_symm_apply ⟨b, hb⟩)
      let Sω : ZFSet.{u} := Ordinal.omega0.toZFSet ∪ B_seg Ordinal.omega0
      have hSω_card : Sω.card = ℵ₀ := by
        refine le_antisymm ?_ ?_
        · refine (ZFSet.card_union_le).trans ?_
          rw [Ordinal.card_toZFSet, Ordinal.card_omega0]
          exact (add_le_add_right (hB_seg_card Ordinal.omega0) ℵ₀).trans_eq
            (by rw [Ordinal.card_omega0, Cardinal.add_eq_self le_rfl])
        · rw [← Ordinal.card_omega0, ← Ordinal.card_toZFSet]
          exact ZFSet.card_mono (zfset_subset_union_left _ _)
      obtain ⟨Mω, hSMω, hMω_card, hMω_elem⟩ :=
        exists_sigmaElementary_card_eq paperSigma (B := Sω) (hSω_card.symm ▸ le_rfl)
      have hMω_card' : Mω.card = ℵ₀ := hMω_card.trans hSω_card
      let step : ∀ α : Ordinal.{u}, (∀ β < α, ZFSet.{u}) → ZFSet.{u} := fun α rec ↦
        if hα_le : α ≤ Ordinal.omega0 then Mω
        else if _ : α < lam then
          if hlim : Order.IsSuccLimit α then
            ZFSet.iUnion fun γ : Set.Iio α ↦ rec γ.1 γ.2
          else
            have hpos : 0 < α := Ordinal.omega0_pos.trans (not_le.mp hα_le)
            have hδα : α.pred < α := (eq_add_one_of_pos_of_not_isSuccLimit hpos hlim).2
            let prev := rec α.pred hδα
            let Sα : ZFSet.{u} := α.toZFSet ∪ B_seg α ∪ prev ∪ {prev}
            if hSα : ℵ₀ ≤ Sα.card ∧ Sα.card < κ then
              (ih' Sα hSα.1 hSα.2).choose
            else Mω
        else ∅
      let M_chain : Ordinal.{u} → ZFSet.{u} := WellFounded.fix wellFounded_lt step
      have hM_eq : ∀ α, M_chain α = step α (fun β _ ↦ M_chain β) :=
        fun α ↦ WellFounded.fix_eq wellFounded_lt step α
      have hM_le_ω : ∀ {α}, α ≤ Ordinal.omega0 → M_chain α = Mω := by
        intro α hα
        rw [hM_eq]
        simp only [step, hα, ↓reduceDIte]
      have hM_lim : ∀ {α}, Ordinal.omega0 < α → α < lam → Order.IsSuccLimit α →
          M_chain α = ZFSet.iUnion fun γ : Set.Iio α ↦ M_chain γ.1 := by
        intro α hωα hα_lam hlim
        have hnot : ¬ α ≤ Ordinal.omega0 := not_le.mpr hωα
        rw [hM_eq]
        simp only [step, hnot, hα_lam, hlim, ↓reduceDIte]
      have hchain_all : ∀ α < lam,
          α.toZFSet ⊆ M_chain α ∧
          B_seg α ⊆ M_chain α ∧
          (M_chain α).card = max ℵ₀ α.card ∧
          IsSigmaElementary paperSigma (M_chain α) ∧
          (∀ γ < α, M_chain γ ⊆ M_chain α) ∧
          (∀ γ < α, Ordinal.omega0 ≤ γ → M_chain γ ∈ M_chain α) ∧
          (Ordinal.omega0 < α ∧ ¬ Order.IsSuccLimit α → P (M_chain α)) := by
        intro α
        induction α using WellFoundedLT.induction with
        | ind α ih_ord =>
          intro hα_lam
          by_cases hα_le : α ≤ Ordinal.omega0
          · rw [hM_le_ω hα_le]
            refine ⟨(Ordinal.toZFSet_subset_toZFSet_iff.mpr hα_le).trans
                ((zfset_subset_union_left _ _).trans hSMω),
              (hB_seg_mono hα_le).trans ((zfset_subset_union_right _ _).trans hSMω),
              hMω_card'.trans (max_eq_left
                (Ordinal.card_omega0 ▸ Ordinal.card_le_card hα_le)).symm,
              hMω_elem,
              fun γ hγα ↦ by rw [hM_le_ω (hγα.le.trans hα_le)],
              fun γ hγα hωγ ↦ absurd (hωγ.trans_lt (hγα.trans_le hα_le)) (lt_irrefl _),
              fun ⟨hgt, _⟩ ↦ absurd (hgt.trans_le hα_le) (lt_irrefl _)⟩
          · have hωα : Ordinal.omega0 < α := not_le.mp hα_le
            have hα_inf : ℵ₀ ≤ α.card := Ordinal.card_omega0 ▸ Ordinal.card_le_card hωα.le
            by_cases hlim : Order.IsSuccLimit α
            · have hlim_eq := hM_lim hωα hα_lam hlim
              have hsub_all : ∀ γ < α, M_chain γ ⊆ M_chain α := fun γ hγα x hx ↦ by
                rw [hlim_eq]
                exact ZFSet.mem_iUnion.mpr ⟨⟨γ, hγα⟩, hx⟩
              have hord_sub : α.toZFSet ⊆ M_chain α := by
                intro z hz
                obtain ⟨γ, hγα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
                have hγ1 : γ + 1 < α := add_one_lt_of_isSuccLimit hlim hγα
                have hmem : γ.toZFSet ∈ M_chain (γ + 1) :=
                  (ih_ord (γ + 1) hγ1 (hγ1.trans hα_lam)).1
                    (Ordinal.toZFSet_mem_toZFSet_iff.mpr (lt_add_one_ord γ))
                exact hsub_all (γ + 1) hγ1 hmem
              have hB_sub : B_seg α ⊆ M_chain α := by
                intro b hb
                obtain ⟨⟨γ, hγα⟩, rfl⟩ := ZFSet.mem_range.mp hb
                have hγ1 : γ + 1 < α := add_one_lt_of_isSuccLimit hlim hγα
                have hb1 : (if hγ : γ ∈ Set.Iio lam then (fB ⟨γ, hγ⟩).1 else ∅) ∈
                    B_seg (γ + 1) :=
                  ZFSet.mem_range.mpr ⟨⟨γ, mem_Iio.mpr (lt_add_one_ord γ)⟩, rfl⟩
                exact hsub_all (γ + 1) hγ1
                  ((ih_ord (γ + 1) hγ1 (hγ1.trans hα_lam)).2.1 hb1)
              have hcard_eq : (M_chain α).card = max ℵ₀ α.card := by
                rw [max_eq_right hα_inf]
                refine le_antisymm ?_ (Ordinal.card_toZFSet α ▸ ZFSet.card_mono hord_sub)
                rw [hlim_eq]
                refine (zfset_card_iUnion_Iio_le (μ := α.card) _ fun i ↦ ?_).trans_eq
                  (Cardinal.mul_eq_self hα_inf)
                rw [(ih_ord i.1 i.2 (i.2.trans hα_lam)).2.2.1]
                exact max_le hα_inf (Ordinal.card_le_card i.2.le)
              have helem_α : IsSigmaElementary paperSigma (M_chain α) := by
                rw [hlim_eq]
                exact isSigmaElementary_iUnion_Iio (Ordinal.omega0_pos.trans hωα) M_chain
                  (fun γ₁ γ₂ hle hγ₂ ↦ by
                    rcases eq_or_lt_of_le hle with rfl | hlt
                    · exact Subset.rfl
                    · exact (ih_ord γ₂ hγ₂ (hγ₂.trans hα_lam)).2.2.2.2.1 γ₁ hlt)
                  (fun γ hγ ↦ (ih_ord γ hγ (hγ.trans hα_lam)).2.2.2.1)
              refine ⟨hord_sub, hB_sub, hcard_eq, helem_α, hsub_all,
                fun γ hγα hωγ ↦ ?_, fun ⟨_, hnot⟩ ↦ absurd hlim hnot⟩
              have hγ1 : γ + 1 < α := add_one_lt_of_isSuccLimit hlim hγα
              exact hsub_all (γ + 1) hγ1
                ((ih_ord (γ + 1) hγ1 (hγ1.trans hα_lam)).2.2.2.2.2.1 γ
                  (lt_add_one_ord γ) hωγ)
            · have hpos : 0 < α := Ordinal.omega0_pos.trans hωα
              obtain ⟨hδ_eq, hδα⟩ := eq_add_one_of_pos_of_not_isSuccLimit hpos hlim
              let δ := α.pred
              have hδ_lam : δ < lam := hδα.trans hα_lam
              have ih_δ := ih_ord δ hδα hδ_lam
              have hprev_le : (M_chain δ).card ≤ α.card := by
                rw [ih_δ.2.2.1]
                exact max_le hα_inf (Ordinal.card_le_card hδα.le)
              let Sα : ZFSet.{u} := α.toZFSet ∪ B_seg α ∪ M_chain δ ∪ {M_chain δ}
              have hα_sub_Sα : α.toZFSet ⊆ Sα :=
                (zfset_subset_union_left _ _).trans
                  ((zfset_subset_union_left _ _).trans (zfset_subset_union_left _ _))
              have hSα_card : Sα.card = α.card := by
                refine le_antisymm ?_ (Ordinal.card_toZFSet α ▸ ZFSet.card_mono hα_sub_Sα)
                have h1 : (α.toZFSet ∪ B_seg α).card ≤ α.card := by
                  refine (ZFSet.card_union_le).trans ?_
                  rw [Ordinal.card_toZFSet]
                  exact (add_le_add_right (hB_seg_card α) α.card).trans_eq
                    (Cardinal.add_eq_self hα_inf)
                have h2 : (α.toZFSet ∪ B_seg α ∪ M_chain δ).card ≤ α.card :=
                  (ZFSet.card_union_le).trans
                    ((add_le_add h1 hprev_le).trans_eq (Cardinal.add_eq_self hα_inf))
                refine (ZFSet.card_union_le).trans ?_
                rw [ZFSet.card_singleton]
                exact (add_le_add_left h2 1).trans_eq (Cardinal.add_one_eq hα_inf)
              have hSα_cond : ℵ₀ ≤ Sα.card ∧ Sα.card < κ :=
                ⟨hSα_card ▸ hα_inf, hSα_card ▸ Cardinal.lt_ord.mp hα_lam⟩
              have hM_succ : M_chain α = (ih' Sα hSα_cond.1 hSα_cond.2).choose := by
                rw [hM_eq]
                simp only [step, hα_le, hα_lam, hlim, ↓reduceDIte]
                split_ifs with h
                · rfl
                · exact absurd hSα_cond h
              obtain ⟨hS_sub, hMα_card, hMα_elem, hMα_P⟩ :=
                (ih' Sα hSα_cond.1 hSα_cond.2).choose_spec
              rw [← hM_succ] at hS_sub hMα_card hMα_elem hMα_P
              have hδ_sub : M_chain δ ⊆ M_chain α :=
                (zfset_subset_union_right _ _).trans
                  ((zfset_subset_union_left _ _).trans hS_sub)
              have hδ_mem : M_chain δ ∈ M_chain α :=
                ((zfset_subset_union_right _ _).trans hS_sub) (ZFSet.mem_singleton.mpr rfl)
              refine ⟨hα_sub_Sα.trans hS_sub,
                ((zfset_subset_union_right _ _).trans
                  ((zfset_subset_union_left _ _).trans
                    ((zfset_subset_union_left _ _).trans hS_sub))),
                hMα_card.trans (hSα_card.trans (max_eq_right hα_inf).symm),
                hMα_elem,
                fun γ hγα ↦ ?_,
                fun γ hγα hωγ ↦ ?_,
                fun _ ↦ hMα_P⟩
              · have hγ_le_δ : γ ≤ δ := lt_add_one_iff_le_ord.mp (hδ_eq ▸ hγα)
                rcases eq_or_lt_of_le hγ_le_δ with rfl | hγδ
                · exact hδ_sub
                · exact (ih_δ.2.2.2.2.1 γ hγδ).trans hδ_sub
              · have hγ_le_δ : γ ≤ δ := lt_add_one_iff_le_ord.mp (hδ_eq ▸ hγα)
                rcases eq_or_lt_of_le hγ_le_δ with rfl | hγδ
                · exact hδ_mem
                · exact hδ_sub (ih_δ.2.2.2.2.2.1 γ hγδ hωγ)
      let M : ZFSet.{u} := ZFSet.iUnion fun α : Set.Iio lam ↦ M_chain α.1
      have hBM : B ⊆ M := by
        intro b hb
        obtain ⟨γ, hγ_lam, hb_seg⟩ := hB_sub_seg b hb
        have hγ1 : γ + 1 < lam := add_one_lt_of_isSuccLimit hlam_lim hγ_lam
        exact ZFSet.mem_iUnion.mpr ⟨⟨γ + 1, hγ1⟩, (hchain_all (γ + 1) hγ1).2.1 hb_seg⟩
      have hM_card : M.card = B.card := by
        rw [hκ]
        refine le_antisymm ?_ (hκ ▸ ZFSet.card_mono hBM)
        refine (zfset_card_iUnion_Iio_le (μ := κ) _ fun i ↦ ?_).trans_eq
          (by rw [hlam_card, Cardinal.mul_eq_self hκ_gt.le])
        rw [(hchain_all i.1 i.2).2.2.1]
        exact max_le hκ_gt.le ((Ordinal.card_le_card i.2.le).trans_eq hlam_card)
      have hM_elem : IsSigmaElementary paperSigma M :=
        isSigmaElementary_iUnion_Iio (Ordinal.omega0_pos.trans hω_lt_lam) M_chain
          (fun γ₁ γ₂ hle hγ₂ ↦ by
            rcases eq_or_lt_of_le hle with rfl | hlt
            · exact Subset.rfl
            · exact (hchain_all γ₂ hγ₂).2.2.2.2.1 γ₁ hlt)
          (fun γ hγ ↦ (hchain_all γ hγ).2.2.2.1)
      have hM_P : P M :=
        hchain κ hκ_gt M_chain
          (fun α hωα hα_lam ↦ by
            have ha := hchain_all α hα_lam
            have hinf : ℵ₀ ≤ α.card := Ordinal.card_omega0 ▸ Ordinal.card_le_card hωα
            exact ⟨ha.1, ha.2.2.1.trans (max_eq_right hinf), ha.2.2.2.1⟩)
          (fun γ α hγα hα_lam ↦ (hchain_all α hα_lam).2.2.2.2.1 γ hγα)
          (fun γ α hωγ hγα hα_lam ↦ (hchain_all α hα_lam).2.2.2.2.2.1 γ hγα hωγ)
          (fun α hωα hα_lam hlim ↦ hM_lim hωα hα_lam hlim)
          (fun α hωα hα1_lam ↦ (hchain_all (α + 1) hα1_lam).2.2.2.2.2.2
            ⟨lt_of_le_of_lt hωα (lt_add_one_ord α), not_isSuccLimit_add_one α⟩)
          hM_elem
      exact ⟨M, hBM, hM_card, hM_elem, hM_P⟩

end ChainHelpers

/-! ### Section 3: Edge-Set Decomposition Along the Chain and Cycle Partition Gluing -/

section PartitionGluing

private lemma submodelGraph_mono {G₁ G₂ : Graph ZFSet.{u} ZFSet.{u}} (hle : G₁ ≤ G₂)
    {S₁ S₂ T₁ T₂ : Set ZFSet.{u}} (hS : S₁ ⊆ S₂) (hT : T₁ ⊆ T₂) :
    submodelGraph G₁ S₁ T₁ ≤ submodelGraph G₂ S₂ T₂ := by
  refine ⟨?_, fun e x y hl ↦ ?_⟩
  · rw [vertexSet_submodelGraph, vertexSet_submodelGraph]
    exact inter_subset_inter hle.vertexSet_mono hS
  · rw [submodelGraph_isLink] at hl ⊢
    exact ⟨hT hl.1, hS hl.2.1, hS hl.2.2.1, hle.isLink_mono hl.2.2.2⟩

private lemma chain_edge_partition {κ : Cardinal.{u}} (hκ_gt : ℵ₀ < κ)
    {M_chain : Ordinal.{u} → ZFSet.{u}}
    (h_sub : ∀ γ α, γ < α → α < κ.ord → M_chain γ ⊆ M_chain α)
    (h_lim : ∀ α, Ordinal.omega0 < α → α < κ.ord → Order.IsSuccLimit α →
      M_chain α = ZFSet.iUnion fun γ : Set.Iio α ↦ M_chain γ.1)
    (E₀ : Set ZFSet.{u}) {β : Ordinal.{u}} (hωβ : Ordinal.omega0 ≤ β)
    (hβ1_lam : β + 1 < κ.ord) :
    let Idx := {α : Ordinal.{u} // β + 1 ≤ α ∧ α < κ.ord}
    let A₀ : Set ZFSet.{u} := E₀ ∩ (M_chain (β + 1) : Set ZFSet.{u})
    let A : Idx → Set ZFSet.{u} := fun α ↦
      (E₀ \ (M_chain α.1 : Set ZFSet.{u})) ∩ (M_chain (α.1 + 1) : Set ZFSet.{u})
    (∀ i : Idx, Disjoint A₀ (A i)) ∧
    Pairwise (Disjoint on A) ∧
    A₀ ∪ (⋃ i : Idx, A i) =
      E₀ ∩ ((ZFSet.iUnion fun α : Set.Iio κ.ord ↦ M_chain α.1 : ZFSet.{u}) :
        Set ZFSet.{u}) := by
  classical
  let lam := κ.ord
  have hlam_lim : Order.IsSuccLimit lam := Cardinal.isSuccLimit_ord hκ_gt.le
  have h_mono : ∀ {γ α}, γ ≤ α → α < lam → M_chain γ ⊆ M_chain α := by
    intro γ α hle hα
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact Subset.rfl
    · exact h_sub γ α hlt hα
  intro Idx A₀ A
  refine ⟨fun i ↦ disjoint_left.mpr fun e ⟨_, heβ⟩ ⟨⟨_, he_not⟩, _⟩ ↦
      he_not (h_mono i.2.1 i.2.2 heβ),
    fun i j hij ↦ ?_,
    Subset.antisymm ?_ ?_⟩
  · have hlt_disj : ∀ {x y : Idx}, x.1 < y.1 → Disjoint (A x) (A y) := fun {x y} hlt ↦
      disjoint_left.mpr fun e ⟨_, he_x1⟩ ⟨⟨_, he_not_y⟩, _⟩ ↦
        he_not_y (h_mono (add_one_le_of_lt_ord hlt) y.2.2 he_x1)
    rcases lt_trichotomy i.1 j.1 with hlt | heq | hgt
    · exact hlt_disj hlt
    · exact absurd (Subtype.ext heq) hij
    · exact (hlt_disj hgt).symm
  · refine union_subset ?_ (iUnion_subset fun i ↦ ?_)
    · rintro e ⟨heE, heβ⟩
      exact ⟨heE, ZFSet.mem_iUnion.mpr ⟨⟨β + 1, hβ1_lam⟩, heβ⟩⟩
    · rintro e ⟨⟨heE, _⟩, heα1⟩
      exact ⟨heE, ZFSet.mem_iUnion.mpr
        ⟨⟨i.1 + 1, add_one_lt_of_isSuccLimit hlam_lim i.2.2⟩, heα1⟩⟩
  · rintro e ⟨heE, heM⟩
    by_cases heβ : e ∈ M_chain (β + 1)
    · exact Or.inl ⟨heE, heβ⟩
    · obtain ⟨⟨η₀, hη₀_lam⟩, he_η₀⟩ := ZFSet.mem_iUnion.mp heM
      let S : Set Ordinal.{u} := {η | e ∈ M_chain η ∧ η < lam}
      have hS_ne : S.Nonempty := ⟨η₀, he_η₀, hη₀_lam⟩
      let wf := (wellFounded_lt : WellFounded ((· < ·) : Ordinal.{u} → Ordinal.{u} → Prop))
      let μ := wf.min S hS_ne
      obtain ⟨he_μ, hμ_lam⟩ := wf.min_mem S hS_ne
      have he_not_lt : ∀ γ < μ, e ∉ M_chain γ := fun γ hγμ he_γ ↦
        wf.not_lt_min S ⟨he_γ, hγμ.trans hμ_lam⟩ hγμ
      have hβ1_lt_μ : β + 1 < μ := by
        by_contra! hμ_le
        exact heβ (h_mono hμ_le hβ1_lam he_μ)
      have hω_lt_μ : Ordinal.omega0 < μ :=
        lt_of_le_of_lt hωβ ((lt_add_one_ord β).trans hβ1_lt_μ)
      have hμ_not_lim : ¬ Order.IsSuccLimit μ := by
        intro hlim
        rw [h_lim μ hω_lt_μ hμ_lam hlim] at he_μ
        obtain ⟨⟨γ, hγμ⟩, he_γ⟩ := ZFSet.mem_iUnion.mp he_μ
        exact he_not_lt γ hγμ he_γ
      obtain ⟨hα_eq, hα_lt_μ⟩ :=
        eq_add_one_of_pos_of_not_isSuccLimit (Ordinal.omega0_pos.trans hω_lt_μ) hμ_not_lim
      let α := μ.pred
      have hβ1_le_α : β + 1 ≤ α := lt_add_one_iff_le_ord.mp (hα_eq ▸ hβ1_lt_μ)
      have hα_lam : α < lam := hα_lt_μ.trans hμ_lam
      exact Or.inr (mem_iUnion.mpr ⟨⟨α, hβ1_le_α, hα_lam⟩,
        ⟨heE, he_not_lt α hα_lt_μ⟩, hα_eq.symm ▸ he_μ⟩)

private lemma glue_partitions {ι : Type*} {Cyc : Set ZFSet.{u} → Prop}
    {E_tot A₀ : Set ZFSet.{u}} {A : ι → Set ZFSet.{u}}
    (hdisj₀ : ∀ i, Disjoint A₀ (A i)) (hdisjA : Pairwise (Disjoint on A))
    (hcov_tot : A₀ ∪ (⋃ i, A i) = E_tot)
    {𝒞₀ : Set (Set ZFSet.{u})} (hp₀ : 𝒞₀.PairwiseDisjoint id) (hu₀ : ⋃₀ 𝒞₀ = A₀)
    (hc₀ : ∀ C ∈ 𝒞₀, Cyc C)
    {𝒞 : ι → Set (Set ZFSet.{u})} (hp : ∀ i, (𝒞 i).PairwiseDisjoint id)
    (hu : ∀ i, ⋃₀ (𝒞 i) = A i) (hc : ∀ i, ∀ C ∈ 𝒞 i, Cyc C) :
    ∃ 𝒟 : Set (Set ZFSet.{u}), 𝒟.PairwiseDisjoint id ∧ ⋃₀ 𝒟 = E_tot ∧ ∀ C ∈ 𝒟, Cyc C := by
  have hsub₀ : ∀ {C}, C ∈ 𝒞₀ → C ⊆ A₀ := fun hC ↦ hu₀ ▸ subset_sUnion_of_mem hC
  have hsubA : ∀ {i C}, C ∈ 𝒞 i → C ⊆ A i := fun {i _} hC ↦ hu i ▸ subset_sUnion_of_mem hC
  refine ⟨𝒞₀ ∪ ⋃ i, 𝒞 i, ?_, ?_, ?_⟩
  · rintro C₁ h₁ C₂ h₂ hne
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · exact hp₀ h₁ h₂ hne
    · obtain ⟨j, h₂⟩ := mem_iUnion.mp h₂
      exact (hdisj₀ j).mono (hsub₀ h₁) (hsubA h₂)
    · obtain ⟨i, h₁⟩ := mem_iUnion.mp h₁
      exact ((hdisj₀ i).mono (hsub₀ h₂) (hsubA h₁)).symm
    · obtain ⟨i, h₁⟩ := mem_iUnion.mp h₁
      obtain ⟨j, h₂⟩ := mem_iUnion.mp h₂
      by_cases hij : i = j
      · subst hij
        exact hp i h₁ h₂ hne
      · exact (hdisjA hij).mono (hsubA h₁) (hsubA h₂)
  · rw [sUnion_union, sUnion_iUnion, hu₀]
    simpa only [hu] using hcov_tot
  · rintro C (hC | hC)
    · exact hc₀ C hC
    · obtain ⟨i, hC⟩ := mem_iUnion.mp hC
      exact hc i C hC

end PartitionGluing

/-! ### Section 4: Main Elementary Submodel Cycle-Partition Theorems -/

section MainSubmodelTheorems

/-- **Lemma 7**: for every infinite set `B : ZFSet.{u}`, there exists a
`paperSigma`-elementary submodel `M : ZFSet.{u}` with `B ⊆ M` and `M.card = B.card` such that for
every small cut-balanced digraph `(G, o)` whose encoding belongs to `M`, the induced submodel
digraph `D(M)` admits a partition of its edges into directed cycles. -/
theorem exists_elementarySubmodel_hasDicyclePartition (B : ZFSet.{u}) (hB : ℵ₀ ≤ B.card) :
    ∃ M : ZFSet.{u}, B ⊆ M ∧ M.card = B.card ∧ IsSigmaElementary paperSigma M ∧
      ∀ (G : Graph ZFSet.{u} ZFSet.{u}) (o : G.Orientation) (hG : IsSmallGraph G),
        encodeDigraph o hG ∈ M → IsCutBalanced o →
          HasDicyclePartition
            (o.restrict (submodelGraph_le G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}))) := by
  classical
  refine exists_elementarySubmodel_of_countable_and_chain
    (fun M ↦ ∀ (G : Graph ZFSet.{u} ZFSet.{u}) (o : G.Orientation) (hG : IsSmallGraph G),
      encodeDigraph o hG ∈ M → IsCutBalanced o →
        HasDicyclePartition
          (o.restrict (submodelGraph_le G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}))))
    (fun M hM hcnt _ _ _ hzD ho ↦ countable_base_case_dicycle hM hcnt hzD ho)
    (fun κ hκ_gt M_chain h_stage h_sub h_mem h_lim h_succ hM_elem G o hG hzD ho ↦ ?_)
    B hB
  let lam := κ.ord
  have hlam_lim : Order.IsSuccLimit lam := Cardinal.isSuccLimit_ord hκ_gt.le
  let M : ZFSet.{u} := ZFSet.iUnion fun α : Set.Iio lam ↦ M_chain α.1
  let o_M := o.restrict (submodelGraph_le G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}))
  obtain ⟨⟨γ₀, hγ₀⟩, hzD_γ₀⟩ := ZFSet.mem_iUnion.mp hzD
  let β := max Ordinal.omega0 γ₀
  have hωβ : Ordinal.omega0 ≤ β := le_max_left _ _
  have hβ_lam : β < lam := max_lt (Cardinal.omega0_lt_ord.mpr hκ_gt) hγ₀
  have hβ1_lam : β + 1 < lam := add_one_lt_of_isSuccLimit hlam_lim hβ_lam
  have hzD_β1 : encodeDigraph o hG ∈ M_chain (β + 1) :=
    h_sub γ₀ (β + 1) (lt_of_le_of_lt (le_max_right _ _) (lt_add_one_ord β)) hβ1_lam hzD_γ₀
  have hMβ1_elem : IsSigmaElementary paperSigma (M_chain (β + 1)) :=
    (h_stage (β + 1) (hωβ.trans (lt_add_one_ord β).le) hβ1_lam).2.2
  have hzG_β1 : encodeGraph G hG ∈ M_chain (β + 1) :=
    (hMβ1_elem.mem_of_pair_mem (encodeDigraph_def o hG ▸ hzD_β1)).1
  have hzG_M : encodeGraph G hG ∈ M := ZFSet.mem_iUnion.mpr ⟨⟨β + 1, hβ1_lam⟩, hzG_β1⟩
  have hE_M : E(submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})) =
      E(G) ∩ (M : Set ZFSet.{u}) :=
    edgeSet_submodelGraph_eq_of_encodeGraph_mem hM_elem hzG_M
  obtain ⟨𝒞₀, hp₀, hu₀, hc₀⟩ :=
    hasDicyclePartition_iff.mp (h_succ β hωβ hβ1_lam G o hG hzD_β1 ho)
  have hu₀' : ⋃₀ 𝒞₀ = E(G) ∩ (M_chain (β + 1) : Set ZFSet.{u}) :=
    hu₀.trans (edgeSet_submodelGraph_eq_of_encodeGraph_mem hMβ1_elem hzG_β1)
  have hsub_β1_M : (M_chain (β + 1) : Set ZFSet.{u}) ⊆ (M : Set ZFSet.{u}) :=
    fun x hx ↦ ZFSet.mem_iUnion.mpr ⟨⟨β + 1, hβ1_lam⟩, hx⟩
  have hle_base : submodelGraph G (M_chain (β + 1) : Set ZFSet.{u})
      (M_chain (β + 1) : Set ZFSet.{u}) ≤
      submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}) :=
    submodelGraph_mono le_rfl hsub_β1_M hsub_β1_M
  have hc₀_M : ∀ C ∈ 𝒞₀, IsDicycleEdgeSet o_M C := by
    intro C hC
    have hC' := hc₀ C hC
    have heq_o : o.restrict (submodelGraph_le G (M_chain (β + 1) : Set ZFSet.{u})
        (M_chain (β + 1) : Set ZFSet.{u})) = o_M.restrict hle_base := by
      simp only [o_M, Graph.Orientation.restrict_restrict]
    rw [heq_o] at hC'
    exact hC'.of_restrict
  let Idx := {α : Ordinal.{u} // β + 1 ≤ α ∧ α < lam}
  have hstep_part : ∀ i : Idx, ∃ 𝒞i : Set (Set ZFSet.{u}),
      𝒞i.PairwiseDisjoint id ∧
      ⋃₀ 𝒞i = (E(G) \ (M_chain i.1 : Set ZFSet.{u})) ∩
        (M_chain (i.1 + 1) : Set ZFSet.{u}) ∧
      ∀ C ∈ 𝒞i, IsDicycleEdgeSet o_M C := by
    intro i
    have hωi : Ordinal.omega0 ≤ i.1 :=
      hωβ.trans ((lt_add_one_ord β).le.trans i.2.1)
    have hi1_lam : i.1 + 1 < lam := add_one_lt_of_isSuccLimit hlam_lim i.2.2
    obtain ⟨hi_ord_sub, hi_card, hi_elem⟩ := h_stage i.1 hωi i.2.2
    have hMi_ord : ((M_chain i.1).card.ord).toZFSet ⊆ M_chain i.1 :=
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr
        (hi_card ▸ Cardinal.ord_card_le i.1)).trans hi_ord_sub
    have hzD_i : encodeDigraph o hG ∈ M_chain i.1 := by
      rcases eq_or_lt_of_le i.2.1 with h_eq | h_lt
      · exact h_eq ▸ hzD_β1
      · exact h_sub (β + 1) i.1 h_lt i.2.2 hzD_β1
    let o_del := o.restrict (Graph.deleteEdges_le (F := (M_chain i.1 : Set ZFSet.{u})))
    have ho_del : IsCutBalanced o_del :=
      isCutBalanced_deleteEdges_of_mem hi_elem hMi_ord hzD_i ho
    have hMi1_elem : IsSigmaElementary paperSigma (M_chain (i.1 + 1)) :=
      (h_stage (i.1 + 1) (hωi.trans (lt_add_one_ord i.1).le) hi1_lam).2.2
    have hzD_i1 : encodeDigraph o hG ∈ M_chain (i.1 + 1) :=
      h_sub i.1 (i.1 + 1) (lt_add_one_ord i.1) hi1_lam hzD_i
    have hMi_mem_i1 : M_chain i.1 ∈ M_chain (i.1 + 1) :=
      h_mem i.1 (i.1 + 1) hωi (lt_add_one_ord i.1) hi1_lam
    have hzD_del_i1 :
        encodeDigraph o_del (hG.deleteEdges (M_chain i.1 : Set ZFSet.{u})) ∈
          M_chain (i.1 + 1) :=
      hMi1_elem.encodeDigraph_deleteEdges_mem hzD_i1 hMi_mem_i1
    have hzG_del_i1 :
        encodeGraph (G.deleteEdges (M_chain i.1 : Set ZFSet.{u}))
          (hG.deleteEdges (M_chain i.1 : Set ZFSet.{u})) ∈ M_chain (i.1 + 1) :=
      (hMi1_elem.mem_of_pair_mem (encodeDigraph_def _ _ ▸ hzD_del_i1)).1
    obtain ⟨𝒞i, hpi, hui, hci⟩ := hasDicyclePartition_iff.mp
      (h_succ i.1 hωi hi1_lam (G.deleteEdges (M_chain i.1 : Set ZFSet.{u})) o_del
        (hG.deleteEdges (M_chain i.1 : Set ZFSet.{u})) hzD_del_i1 ho_del)
    have hui' : ⋃₀ 𝒞i = (E(G) \ (M_chain i.1 : Set ZFSet.{u})) ∩
        (M_chain (i.1 + 1) : Set ZFSet.{u}) := by
      rw [hui, edgeSet_submodelGraph_eq_of_encodeGraph_mem hMi1_elem hzG_del_i1,
        Graph.edgeSet_deleteEdges]
    have hsub_i1_M : (M_chain (i.1 + 1) : Set ZFSet.{u}) ⊆ (M : Set ZFSet.{u}) :=
      fun x hx ↦ ZFSet.mem_iUnion.mpr ⟨⟨i.1 + 1, hi1_lam⟩, hx⟩
    have hle_step : submodelGraph (G.deleteEdges (M_chain i.1 : Set ZFSet.{u}))
        (M_chain (i.1 + 1) : Set ZFSet.{u}) (M_chain (i.1 + 1) : Set ZFSet.{u}) ≤
        submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u}) :=
      submodelGraph_mono Graph.deleteEdges_le hsub_i1_M hsub_i1_M
    refine ⟨𝒞i, hpi, hui', fun C hC ↦ ?_⟩
    have hC' := hci C hC
    have heq_o : o_del.restrict (submodelGraph_le
        (G.deleteEdges (M_chain i.1 : Set ZFSet.{u}))
        (M_chain (i.1 + 1) : Set ZFSet.{u}) (M_chain (i.1 + 1) : Set ZFSet.{u})) =
        o_M.restrict hle_step := by
      simp only [o_del, o_M, Graph.Orientation.restrict_restrict]
    rw [heq_o] at hC'
    exact hC'.of_restrict
  obtain ⟨hdisj₀, hdisjA, hcov_tot⟩ :=
    chain_edge_partition hκ_gt h_sub h_lim E(G) hωβ hβ1_lam
  rw [hasDicyclePartition_iff]
  exact glue_partitions hdisj₀ hdisjA (hcov_tot.trans hE_M.symm) hp₀ hu₀' hc₀_M
    (fun i ↦ (hstep_part i).choose_spec.1)
    (fun i ↦ (hstep_part i).choose_spec.2.1)
    (fun i ↦ (hstep_part i).choose_spec.2.2)

/-- Undirected counterpart of **Lemma 7** (for **Theorem 1**, Nash-Williams 1960):
for every infinite set `B : ZFSet.{u}`, there exists a `paperSigma`-elementary submodel
`M : ZFSet.{u}` with `B ⊆ M` and `M.card = B.card` such that for every small multigraph `G`
encoded in `M` whose cuts are all even or infinite, `G(M)` admits a cycle partition. -/
theorem exists_elementarySubmodel_hasCyclePartition (B : ZFSet.{u}) (hB : ℵ₀ ≤ B.card) :
    ∃ M : ZFSet.{u}, B ⊆ M ∧ M.card = B.card ∧ IsSigmaElementary paperSigma M ∧
      ∀ (G : Graph ZFSet.{u} ZFSet.{u}) (hG : IsSmallGraph G),
        encodeGraph G hG ∈ M → IsCutEvenOrInfinite G →
          HasCyclePartition (submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})) := by
  classical
  refine exists_elementarySubmodel_of_countable_and_chain
    (fun M ↦ ∀ (G : Graph ZFSet.{u} ZFSet.{u}) (hG : IsSmallGraph G),
      encodeGraph G hG ∈ M → IsCutEvenOrInfinite G →
        HasCyclePartition (submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})))
    (fun M hM hcnt _ _ hzG hGeven ↦ countable_base_case_cycle hM hcnt hzG hGeven)
    (fun κ hκ_gt M_chain h_stage h_sub h_mem h_lim h_succ hM_elem G hG hzG hGeven ↦ ?_)
    B hB
  let lam := κ.ord
  have hlam_lim : Order.IsSuccLimit lam := Cardinal.isSuccLimit_ord hκ_gt.le
  let M : ZFSet.{u} := ZFSet.iUnion fun α : Set.Iio lam ↦ M_chain α.1
  let G_M := submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})
  obtain ⟨⟨γ₀, hγ₀⟩, hzG_γ₀⟩ := ZFSet.mem_iUnion.mp hzG
  let β := max Ordinal.omega0 γ₀
  have hωβ : Ordinal.omega0 ≤ β := le_max_left _ _
  have hβ_lam : β < lam := max_lt (Cardinal.omega0_lt_ord.mpr hκ_gt) hγ₀
  have hβ1_lam : β + 1 < lam := add_one_lt_of_isSuccLimit hlam_lim hβ_lam
  have hzG_β1 : encodeGraph G hG ∈ M_chain (β + 1) :=
    h_sub γ₀ (β + 1) (lt_of_le_of_lt (le_max_right _ _) (lt_add_one_ord β)) hβ1_lam hzG_γ₀
  have hMβ1_elem : IsSigmaElementary paperSigma (M_chain (β + 1)) :=
    (h_stage (β + 1) (hωβ.trans (lt_add_one_ord β).le) hβ1_lam).2.2
  have hE_M : E(G_M) = E(G) ∩ (M : Set ZFSet.{u}) :=
    edgeSet_submodelGraph_eq_of_encodeGraph_mem hM_elem hzG
  obtain ⟨𝒞₀, hp₀, hu₀, hc₀⟩ :=
    hasCyclePartition_iff.mp (h_succ β hωβ hβ1_lam G hG hzG_β1 hGeven)
  have hu₀' : ⋃₀ 𝒞₀ = E(G) ∩ (M_chain (β + 1) : Set ZFSet.{u}) :=
    hu₀.trans (edgeSet_submodelGraph_eq_of_encodeGraph_mem hMβ1_elem hzG_β1)
  have hsub_β1_M : (M_chain (β + 1) : Set ZFSet.{u}) ⊆ (M : Set ZFSet.{u}) :=
    fun x hx ↦ ZFSet.mem_iUnion.mpr ⟨⟨β + 1, hβ1_lam⟩, hx⟩
  have hle_base : submodelGraph G (M_chain (β + 1) : Set ZFSet.{u})
      (M_chain (β + 1) : Set ZFSet.{u}) ≤ G_M :=
    submodelGraph_mono le_rfl hsub_β1_M hsub_β1_M
  have hc₀_M : ∀ C ∈ 𝒞₀, IsCycleEdgeSet G_M C :=
    fun C hC ↦ (hc₀ C hC).of_le hle_base
  let Idx := {α : Ordinal.{u} // β + 1 ≤ α ∧ α < lam}
  have hstep_part : ∀ i : Idx, ∃ 𝒞i : Set (Set ZFSet.{u}),
      𝒞i.PairwiseDisjoint id ∧
      ⋃₀ 𝒞i = (E(G) \ (M_chain i.1 : Set ZFSet.{u})) ∩
        (M_chain (i.1 + 1) : Set ZFSet.{u}) ∧
      ∀ C ∈ 𝒞i, IsCycleEdgeSet G_M C := by
    intro i
    have hωi : Ordinal.omega0 ≤ i.1 :=
      hωβ.trans ((lt_add_one_ord β).le.trans i.2.1)
    have hi1_lam : i.1 + 1 < lam := add_one_lt_of_isSuccLimit hlam_lim i.2.2
    obtain ⟨hi_ord_sub, hi_card, hi_elem⟩ := h_stage i.1 hωi i.2.2
    have hMi_ord : ((M_chain i.1).card.ord).toZFSet ⊆ M_chain i.1 :=
      (Ordinal.toZFSet_subset_toZFSet_iff.mpr
        (hi_card ▸ Cardinal.ord_card_le i.1)).trans hi_ord_sub
    have hzG_i : encodeGraph G hG ∈ M_chain i.1 := by
      rcases eq_or_lt_of_le i.2.1 with h_eq | h_lt
      · exact h_eq ▸ hzG_β1
      · exact h_sub (β + 1) i.1 h_lt i.2.2 hzG_β1
    have hG_del_even : IsCutEvenOrInfinite (G.deleteEdges (M_chain i.1 : Set ZFSet.{u})) :=
      isCutEvenOrInfinite_deleteEdges_of_mem hi_elem hMi_ord hzG_i hGeven
    have hMi1_elem : IsSigmaElementary paperSigma (M_chain (i.1 + 1)) :=
      (h_stage (i.1 + 1) (hωi.trans (lt_add_one_ord i.1).le) hi1_lam).2.2
    have hzG_i1 : encodeGraph G hG ∈ M_chain (i.1 + 1) :=
      h_sub i.1 (i.1 + 1) (lt_add_one_ord i.1) hi1_lam hzG_i
    have hMi_mem_i1 : M_chain i.1 ∈ M_chain (i.1 + 1) :=
      h_mem i.1 (i.1 + 1) hωi (lt_add_one_ord i.1) hi1_lam
    have hzG_del_i1 :
        encodeGraph (G.deleteEdges (M_chain i.1 : Set ZFSet.{u}))
          (hG.deleteEdges (M_chain i.1 : Set ZFSet.{u})) ∈ M_chain (i.1 + 1) :=
      hMi1_elem.encodeGraph_deleteEdges_mem hzG_i1 hMi_mem_i1
    obtain ⟨𝒞i, hpi, hui, hci⟩ := hasCyclePartition_iff.mp
      (h_succ i.1 hωi hi1_lam (G.deleteEdges (M_chain i.1 : Set ZFSet.{u}))
        (hG.deleteEdges (M_chain i.1 : Set ZFSet.{u})) hzG_del_i1 hG_del_even)
    have hui' : ⋃₀ 𝒞i = (E(G) \ (M_chain i.1 : Set ZFSet.{u})) ∩
        (M_chain (i.1 + 1) : Set ZFSet.{u}) := by
      rw [hui, edgeSet_submodelGraph_eq_of_encodeGraph_mem hMi1_elem hzG_del_i1,
        Graph.edgeSet_deleteEdges]
    have hsub_i1_M : (M_chain (i.1 + 1) : Set ZFSet.{u}) ⊆ (M : Set ZFSet.{u}) :=
      fun x hx ↦ ZFSet.mem_iUnion.mpr ⟨⟨i.1 + 1, hi1_lam⟩, hx⟩
    have hle_step : submodelGraph (G.deleteEdges (M_chain i.1 : Set ZFSet.{u}))
        (M_chain (i.1 + 1) : Set ZFSet.{u}) (M_chain (i.1 + 1) : Set ZFSet.{u}) ≤ G_M :=
      submodelGraph_mono Graph.deleteEdges_le hsub_i1_M hsub_i1_M
    exact ⟨𝒞i, hpi, hui', fun C hC ↦ (hci C hC).of_le hle_step⟩
  obtain ⟨hdisj₀, hdisjA, hcov_tot⟩ :=
    chain_edge_partition hκ_gt h_sub h_lim E(G) hωβ hβ1_lam
  rw [hasCyclePartition_iff]
  exact glue_partitions hdisj₀ hdisjA (hcov_tot.trans hE_M.symm) hp₀ hu₀' hc₀_M
    (fun i ↦ (hstep_part i).choose_spec.1)
    (fun i ↦ (hstep_part i).choose_spec.2.1)
    (fun i ↦ (hstep_part i).choose_spec.2.2)

end MainSubmodelTheorems

end Papers.arxiv_1704_08830
