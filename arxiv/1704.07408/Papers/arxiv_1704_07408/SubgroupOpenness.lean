module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Group.GroupTopology
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_1704_07408.Examples
public import Papers.arxiv_1704_07408.GeneralizedCoverings
public import Papers.arxiv_1704_07408.TopologyComparison

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Topology.Homotopy.TubeNeighborhood

/-!
# Openness of Subgroups, Hausdorff Fibers of `lpc₀`-Coverings, and the `τ`-Topology

For a pointed space `(X, x₀)` and a subgroup `H ≤ FundamentalGroup X x₀`, this module proves
equivalence of openness of `H` (and overgroups `K ≥ H`) in `π₁^wh(X, x₀)` and `π₁^qtop(X, x₀)` under
`IsHSLTAt x₀ H` (Proposition 3.5, Remark 3.6), characterizes `IsHomotopicallyHausdorffRel x₀ H` by
Hausdorffness of whisker fibers and deduces Hausdorffness of `lpc₀`-covering fibers (Lemma 3.7,
Corollary 3.8), proves the repaired finite-fiber semicovering criterion with a planar comb space
counterexample without `LocallyPathConnectedSpace X` (Corollary 3.9), and formalizes Brazas's
`π₁^τ(X, x₀)`, coincidence of open subgroups of `π₁^τ` and `π₁^qtop` (Brazas Proposition 3.16), and
the Section 3 `τ`-topology counterparts (Remark 3.11) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_07408.isOpen_whisker_iff_isOpen_qtop_of_isHSLTAt` and
  `Papers.arxiv_1704_07408.isOpen_overgroup_whisker_iff_isOpen_overgroup_qtop`
* `Papers.arxiv_1704_07408.isHomotopicallyHausdorffRel_iff_t2Space_whiskerFiber` and
  `Papers.arxiv_1704_07408.IsLPC0CoveringMap.t2Space_fiber`
* `Papers.arxiv_1704_07408.planarCombSet`, `Papers.arxiv_1704_07408.PlanarCombSpace`,
  `Papers.arxiv_1704_07408.isSemicoveringMap_of_isLPC0CoveringMap_of_finite_fiber`, and
  `Papers.arxiv_1704_07408.planarCombSpace_counterexample_cor39`
* `Papers.arxiv_1704_07408.tauGroupTopology`, `Papers.arxiv_1704_07408.tauTopology`,
  `Papers.arxiv_1704_07408.TauFundamentalGroup`, and
  `Papers.arxiv_1704_07408.isOpen_tauTopology_iff_isOpen_qtopTopology_of_subgroup`
* `Papers.arxiv_1704_07408.isHSLTAt_iff_isHomeomorph_tauQuotientEquivWhiskerQuotient`,
  `Papers.arxiv_1704_07408.isOpen_whisker_iff_isOpen_tau_of_mul_subset`,
  `Papers.arxiv_1704_07408.isHSLTSpace_of_isOpen_tau`, and
  `Papers.arxiv_1704_07408.isOpen_whisker_iff_isOpen_tau_of_isHSLTAt`

## Source correspondence

* Section 3 (`main.tex`, lines 623–679): Proposition 3.5, Remark 3.6, Lemma 3.7, Corollary 3.8,
  and Corollary 3.9.
* Section 1 (line 269) and Section 3 (`main.tex`, lines 689–691): Brazas Proposition 3.16 and
  Remark 3.11.

## Formalization notes

* Corollary 3.9 (`main.tex`, lines 673–675) omits path-connectedness and local path-connectedness
  of `X`; without `LocallyPathConnectedSpace X`, the claim fails on `PlanarCombSpace`
  (`planarCombSpace_counterexample_cor39`).
-/

public section
noncomputable section

open scoped unitInterval
open Set Filter Topology CategoryTheory

namespace Papers.arxiv_1704_07408

/-! ### Openness of subgroups in `π₁^wh` and `π₁^qtop` under `IsHSLTAt` -/

section SubgroupOpenness
variable {X : Type*} [TopologicalSpace X]

private lemma quotient_symm_trans_eq {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm :=
  Quotient.inductionOn₂ p q fun p q ↦ by
    change ((Path.Homotopic.Quotient.mk p).trans (Path.Homotopic.Quotient.mk q)).symm =
      (Path.Homotopic.Quotient.mk q).symm.trans (Path.Homotopic.Quotient.mk p).symm
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm,
      Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
      Path.Homotopic.Quotient.mk_symm]

/-- In a locally path-connected space `X` that is `H`-small loop transfer at `x₀` for a (not
necessarily normal) subgroup `H ≤ FundamentalGroup X x₀`, `H` is open in `whiskerGroupTopology X x₀`
if and only if `H` is open in `qtopTopology X x₀`. -/
theorem isOpen_whisker_iff_isOpen_qtop_of_isHSLTAt [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hSLT : IsHSLTAt x₀ H) :
    IsOpen[whiskerGroupTopology X x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsOpen[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀)) := by
  refine ⟨fun hwh ↦ ?_, fun hqt ↦ whiskerGroupTopology_le_qtopTopology X x₀ _ hqt⟩
  have hone : (1 : WhiskerFundamentalGroup X x₀) ∈ ofWhiskerGroup ⁻¹' (H : Set _) := by
    rw [mem_preimage, map_one]; exact H.one_mem
  obtain ⟨U₀, ⟨hU₀_open, hx₀U₀⟩, hU₀_sub⟩ := (hasBasis_nhds_whiskerGroup_open 1).mem_iff.mp
    ((isOpen_whiskerGroupTopology_iff.mp hwh).mem_nhds hone)
  have hU₀_H : ∀ δ : Path x₀ x₀, range δ ⊆ U₀ → loopToFundamentalGroup δ ∈ H := fun δ hδ ↦ by
    have hpre := hU₀_sub (mem_whiskerGroupBasisSet_iff.mpr
      ⟨δ, hδ, by rw [ofWhiskerGroup_toWhiskerGroup, map_one, mul_one]⟩)
    rwa [mem_preimage, ofWhiskerGroup_toWhiskerGroup] at hpre
  rw [isOpen_qtopTopology_iff, isOpen_iff_forall_mem_open]; intro γ₀ hγ₀
  let α_pref : ∀ t : I, Path x₀ (γ₀ t) := fun t ↦ (γ₀.subpath 0 t).cast γ₀.source.symm rfl
  have hO_ex : ∀ t : I, ∃ O : Set X, IsOpen O ∧ γ₀ t ∈ O ∧ ∀ η : Path (γ₀ t) (γ₀ t),
      range η ⊆ O → loopToFundamentalGroup (((α_pref t).trans η).trans (α_pref t).symm) ∈ H :=
    fun t ↦ by
      obtain ⟨O, hO_open, hγtO, htr⟩ := (isHSLTAt_def H).mp hSLT (α_pref t) hU₀_open hx₀U₀
      refine ⟨O, hO_open, hγtO, fun η hη ↦ ?_⟩
      obtain ⟨δ, hδU₀, hδ_eq⟩ := htr η hη
      have hp := mkWhiskerPath_eq_iff.mp hδ_eq; rw [loopOfPair_loops] at hp
      simpa [← mul_assoc] using H.mul_mem (hU₀_H δ hδU₀) hp
  choose O hO_open hγ₀O hO_H using hO_ex
  obtain ⟨n, part, s, V, hn_pos, hV, hpart⟩ := exists_tagged_tube γ₀ fun t ↦ ⟨hO_open t, hγ₀O t⟩
  let Ω : Set (Path x₀ x₀) :=
    {γ | (∀ i : Fin n, MapsTo γ (Icc (part.t i.castSucc) (part.t i.succ)) (O (s i))) ∧
      ∀ j : Fin (n + 1), γ (part.t j) ∈ V j}
  have hΩ_open : IsOpen Ω := by
    simpa only [Ω, preimage_ofPred_eq, Path.coe_toContinuousMap] using
      (part.isOpen_setOf_mapsTo_Icc_and_mem (fun i ↦ hO_open (s i)) (fun j ↦ (hV j).1)).preimage
        (continuous_induced_dom : Continuous (Path.toContinuousMap : Path x₀ x₀ → C(I, X)))
  refine ⟨Ω, fun γ ⟨hγ_mapsTo, hγV⟩ ↦ ?_, hΩ_open, fun i ↦ (hpart i).2.1, fun j ↦ (hV j).2.2⟩
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn_pos.ne'; classical
  let ρ : ∀ j : Fin (m + 2), Path (γ₀ (part.t j)) (γ (part.t j)) := fun j ↦
    if h0 : j = 0 then
      (Path.refl x₀).cast (by rw [h0, part.t_zero, γ₀.source]) (by rw [h0, part.t_zero, γ.source])
    else if h1 : j = Fin.last (m + 1) then
      (Path.refl x₀).cast (by rw [h1, part.t_last, γ₀.target]) (by rw [h1, part.t_last, γ.target])
    else ((hV j).2.1.joinedIn _ (hV j).2.2 _ (hγV j)).somePath
  have hρV : ∀ j : Fin (m + 2), range (ρ j) ⊆ V j := fun j ↦ by
    dsimp only [ρ]; split_ifs with h0 h1
    · rintro _ ⟨_, rfl⟩; simpa [h0, part.t_zero] using (hV 0).2.2
    · rintro _ ⟨_, rfl⟩; simpa [h1, part.t_last] using (hV (Fin.last (m + 1))).2.2
    · exact range_subset_iff.mpr ((hV j).2.1.joinedIn _ (hV j).2.2 _ (hγV j)).somePath_mem
  let γ_aux : Fin (m + 2) → Path x₀ x₀ := fun j ↦
    (((γ₀.subpath (part.t 0) (part.t j)).trans (ρ j)).trans
      (γ.subpath (part.t j) (part.t (Fin.last (m + 1))))).cast (by simp) (by simp)
  have h_zero : loopToFundamentalGroup (γ_aux 0) = loopToFundamentalGroup γ := by
    have hρ0 : ρ 0 = (Path.refl x₀).cast (by simp [part.t_zero]) (by simp [part.t_zero]) := by
      ext u; simp [ρ]
    have hs0 : γ₀.subpath (part.t 0) (part.t 0) = (Path.refl x₀).cast (by simp) (by simp) := by
      ext u; simp
    have hs1 : γ.subpath (part.t 0) (part.t (Fin.last (m + 1))) = γ.cast (by simp) (by simp) := by
      ext u; simp [part.t_zero, part.t_last]
    refine loopToFundamentalGroup_eq_of_homotopic (Path.Homotopic.Quotient.exact ?_)
    dsimp only [γ_aux]; rw [hρ0, hs0, hs1]; simp
  have h_last : loopToFundamentalGroup (γ_aux (Fin.last (m + 1))) = loopToFundamentalGroup γ₀ := by
    have hne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := Fin.last_pos.ne'
    have hρ1 : ρ (Fin.last (m + 1)) = (Path.refl x₀).cast (by simp) (by simp) := by
      ext u; simp [ρ, hne]
    have hs0 : γ₀.subpath (part.t 0) (part.t (Fin.last (m + 1))) = γ₀.cast (by simp) (by simp) := by
      ext u; simp [part.t_zero, part.t_last]
    have hs1 : γ.subpath (part.t (Fin.last (m + 1))) (part.t (Fin.last (m + 1))) =
        (Path.refl x₀).cast (by simp) (by simp) := by ext u; simp
    refine loopToFundamentalGroup_eq_of_homotopic (Path.Homotopic.Quotient.exact ?_)
    dsimp only [γ_aux]; rw [hρ1, hs0, hs1]; simp
  have h_step : ∀ i : Fin (m + 1), loopToFundamentalGroup (γ_aux i.succ) ∈ H →
      loopToFundamentalGroup (γ_aux i.castSucc) ∈ H := fun i hsucc ↦ by
    let α_i : Path x₀ (γ₀ (part.t i.castSucc)) :=
      (γ₀.subpath (part.t 0) (part.t i.castSucc)).cast (by simp) rfl
    have hα_i_pref : α_i = α_pref (part.t i.castSucc) := by ext u; simp [α_i, α_pref, part.t_zero]
    let s₀ := γ₀.subpath (part.t i.castSucc) (part.t i.succ)
    let s₁ := γ.subpath (part.t i.castSucc) (part.t i.succ)
    let rect_i := (s₀.trans (ρ i.succ)).trans (s₁.symm.trans (ρ i.castSucc).symm)
    have hs₀O : range s₀ ⊆ O (s i) := fun _ ⟨u, hu⟩ ↦ hu ▸ (hpart i).2.1
      ⟨Icc.le_convexComb (part.mono i.castSucc_le_succ) u,
        Icc.convexComb_le (part.mono i.castSucc_le_succ) u⟩
    have hs₁O : range s₁ ⊆ O (s i) := fun _ ⟨u, hu⟩ ↦ hu ▸ hγ_mapsTo i
      ⟨Icc.le_convexComb (part.mono i.castSucc_le_succ) u,
        Icc.convexComb_le (part.mono i.castSucc_le_succ) u⟩
    have hρ_succ_O : range (ρ i.succ) ⊆ O (s i) := (hρV i.succ).trans (hpart i).2.2.2
    have hρ_cs_O : range (ρ i.castSucc) ⊆ O (s i) := (hρV i.castSucc).trans (hpart i).2.2.1
    have hrect_mem : loopToFundamentalGroup ((α_i.trans rect_i).trans α_i.symm) ∈ H := by
      rw [hα_i_pref]; rcases (hpart i).1 with hsi | hsi
      · refine hO_H (part.t i.castSucc) rect_i (Subset.trans ?_ (congrArg O hsi).subset)
        simp only [rect_i, Path.trans_range, Path.symm_range]
        exact union_subset (union_subset hs₀O hρ_succ_O) (union_subset hs₁O hρ_cs_O)
      · let rect_i' := (ρ i.succ).trans ((s₁.symm.trans (ρ i.castSucc).symm).trans s₀)
        have hmem' : loopToFundamentalGroup
            (((α_pref (part.t i.succ)).trans rect_i').trans (α_pref (part.t i.succ)).symm) ∈ H := by
          refine hO_H (part.t i.succ) rect_i' (Subset.trans ?_ (congrArg O hsi).subset)
          simp only [rect_i', Path.trans_range, Path.symm_range]
          exact union_subset hρ_succ_O (union_subset (union_subset hs₁O hρ_cs_O) hs₀O)
        have hhom : (((α_pref (part.t i.succ)).trans rect_i').trans
            (α_pref (part.t i.succ)).symm).Homotopic
            (((α_pref (part.t i.castSucc)).trans rect_i).trans
              (α_pref (part.t i.castSucc)).symm) := by
          apply Path.Homotopic.Quotient.exact
          have hsplit : Path.Homotopic.Quotient.mk (α_pref (part.t i.succ)) =
              (Path.Homotopic.Quotient.mk (α_pref (part.t i.castSucc))).trans
                (Path.Homotopic.Quotient.mk s₀) :=
            (Path.Homotopic.Quotient.subpath_cast_trans γ₀ 0 (part.t i.castSucc) (part.t i.succ)
              γ₀.source.symm rfl rfl).symm
          dsimp only [rect_i, rect_i']
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
          rw [hsplit, quotient_symm_trans_eq]; simp only [Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk s₀)
              (Path.Homotopic.Quotient.mk s₀).symm,
            Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
        rwa [loopToFundamentalGroup_eq_of_homotopic hhom] at hmem'
    have hpair : loopOfPair (γ_aux i.succ) (γ_aux i.castSucc) =
        loopToFundamentalGroup ((α_i.trans rect_i).trans α_i.symm) := by
      let tail_i : Path (γ (part.t i.succ)) x₀ :=
        (γ.subpath (part.t i.succ) (part.t (Fin.last (m + 1)))).cast rfl (by simp)
      have h_succ_hom : (γ_aux i.succ).Homotopic
          (((α_i.trans s₀).trans (ρ i.succ)).trans tail_i) := by
        apply Path.Homotopic.Quotient.exact; simp only [γ_aux, α_i, s₀, tail_i,
          Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.mk_subpath_trans_mk_subpath γ₀ (part.t 0) (part.t i.castSucc)
            (part.t i.succ), Path.Homotopic.Quotient.trans_assoc]; rfl
      have h_cast_hom : (γ_aux i.castSucc).Homotopic
          ((α_i.trans ((ρ i.castSucc).trans s₁)).trans tail_i) := by
        apply Path.Homotopic.Quotient.exact; simp only [γ_aux, α_i, s₁, tail_i,
          Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans,
          ← Path.Homotopic.mk_subpath_trans_mk_subpath γ (part.t i.castSucc) (part.t i.succ)
            (part.t (Fin.last (m + 1))), Path.Homotopic.Quotient.trans_assoc]; rfl
      rw [loopOfPair_eq_of_homotopic h_succ_hom h_cast_hom, loopOfPair_append_right,
        loopOfPair_def, loopToFundamentalGroup_def]
      congr 1; simp [rect_i, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
    rw [loopOfPair_loops] at hpair
    have hinv := H.inv_mem (hpair.symm ▸ hrect_mem); rw [mul_inv_rev, inv_inv] at hinv
    simpa [mul_assoc] using H.mul_mem hsucc hinv
  change loopToFundamentalGroup γ ∈ H; rw [← h_zero]
  exact Fin.reverseInduction (h_last.symm ▸ hγ₀) (fun i ih ↦ h_step i ih) 0

/-- If `H ≤ K ≤ FundamentalGroup X x₀` and the locally path-connected space `X` is `H`-SLT at
`x₀`, then `K` is open in `whiskerGroupTopology X x₀` if and only if `K` is open in
`qtopTopology X x₀`. -/
theorem isOpen_overgroup_whisker_iff_isOpen_overgroup_qtop [LocallyPathConnectedSpace X] {x₀ : X}
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (hSLT : IsHSLTAt x₀ H) :
    IsOpen[whiskerGroupTopology X x₀] (K : Set (FundamentalGroup X x₀)) ↔
      IsOpen[qtopTopology X x₀] (K : Set (FundamentalGroup X x₀)) :=
  isOpen_whisker_iff_isOpen_qtop_of_isHSLTAt (hSLT.mono hHK)

end SubgroupOpenness

/-! ### Hausdorffness of whisker fibers and `lpc₀`-covering fibers -/

section HausdorffFibers
universe u v

/-- A pointed space `(X, x₀)` is homotopically Hausdorff relative to `H ≤ FundamentalGroup X x₀` if
and only if every whisker fiber `WhiskerFiber x₀ H x` is Hausdorff (`T2Space`). -/
theorem isHomotopicallyHausdorffRel_iff_t2Space_whiskerFiber {X : Type*} [TopologicalSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyHausdorffRel x₀ H ↔ ∀ x : X, T2Space (WhiskerFiber x₀ H x) := by
  rw [isHomotopicallyHausdorffRel_def]
  refine ⟨fun hHH x ↦ ⟨fun q₁ q₂ hne ↦ ?_⟩, fun hT2 x α g hg ↦ ?_⟩
  · obtain ⟨α, rfl⟩ := exists_mkWhiskerFiber_eq H q₁
    obtain ⟨β, rfl⟩ := exists_mkWhiskerFiber_eq H q₂
    have hg : loopToFundamentalGroup (α.trans β.symm) ∉ H := fun hmem ↦ hne <| by
      rw [mkWhiskerFiber_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def]; exact hmem
    obtain ⟨U, hU_open, hxU, hno⟩ := hHH x β (loopToFundamentalGroup (α.trans β.symm)) hg
    refine ⟨whiskerFiberSet H α U, whiskerFiberSet H β U, isOpen_whiskerFiberSet α hU_open hxU,
      isOpen_whiskerFiberSet β hU_open hxU,
      mem_whiskerFiberSet_iff.mpr ⟨Path.refl x, by rintro _ ⟨_, rfl⟩; exact hxU,
        (mkWhiskerFiber_eq_of_homotopic H (Path.Homotopic.trans_refl α)).symm⟩,
      mem_whiskerFiberSet_iff.mpr ⟨Path.refl x, by rintro _ ⟨_, rfl⟩; exact hxU,
        (mkWhiskerFiber_eq_of_homotopic H (Path.Homotopic.trans_refl β)).symm⟩,
      disjoint_left.mpr fun r hr₁ hr₂ ↦ ?_⟩
    obtain ⟨ξ, hξU, rfl⟩ := mem_whiskerFiberSet_iff.mp hr₁
    obtain ⟨δ, hδU, hr_eq⟩ := mem_whiskerFiberSet_iff.mp hr₂
    have hpair : loopOfPair (β.trans δ) (α.trans ξ) ∈ H := mkWhiskerFiber_eq_iff.mp hr_eq.symm
    refine hno (δ.trans ξ.symm)
      (by rw [Path.trans_range, Path.symm_range]; exact union_subset hδU hξU) ?_
    rw [inRightCoset_loopToFundamentalGroup_iff, loopOfPair_append_right]
    have h1 := (Path.Homotopic.trans_assoc β δ ξ.symm).symm
    have h2 := ((Path.Homotopic.trans_assoc α ξ ξ.symm).trans
      (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.trans_symm ξ))).symm
    rwa [loopOfPair_eq_of_homotopic h1 h2, loopOfPair_append_right]
  · obtain ⟨δ, rfl⟩ := surjective_loopToFundamentalGroup x₀ g
    have hne : mkWhiskerFiber H (δ.trans α) ≠ mkWhiskerFiber H α := fun heq ↦ hg <| by
      have hmem := mkWhiskerFiber_eq_iff.mp heq
      have h1 := loopOfPair_append_right δ (Path.refl x₀) α
      have h2 := loopOfPair_eq_of_homotopic (.refl (δ.trans α)) (Path.Homotopic.refl_trans α)
      rwa [← h2, h1, loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul] at hmem
    have _ : T2Space (WhiskerFiber x₀ H x) := hT2 x
    obtain ⟨O₁, O₂, hO₁, _, hq₁, hq₂, hdisj⟩ := t2_separation hne
    obtain ⟨U₁, ⟨hU₁, hxU₁⟩, hU₁_sub⟩ :=
      (hasBasis_nhds_mkWhiskerFiber_open H (δ.trans α)).mem_iff.mp (hO₁.mem_nhds hq₁)
    refine ⟨U₁, hU₁, hxU₁, fun γ hγU hcoset ↦ ?_⟩
    rw [inRightCoset_loopToFundamentalGroup_iff] at hcoset
    have hq_eq : mkWhiskerFiber H α = mkWhiskerFiber H ((δ.trans α).trans γ.symm) := by
      rw [mkWhiskerFiber_eq_iff]
      have h2 := (Path.Homotopic.trans_assoc (δ.trans α) γ.symm γ).trans
        (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.symm_trans γ))
      have h4 := (Path.Homotopic.trans_assoc δ α α.symm).trans
        (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.trans_symm α))
      rwa [← loopOfPair_append_right α ((δ.trans α).trans γ.symm) γ,
        loopOfPair_eq_of_homotopic (.refl _) h2,
        ← loopOfPair_append_right (α.trans γ) (δ.trans α) α.symm,
        loopOfPair_eq_of_homotopic (.refl _) h4]
    refine disjoint_left.mp hdisj ?_ hq₂
    rw [hq_eq]; exact hU₁_sub (mem_whiskerFiberSet_iff.mpr ⟨γ.symm, by rwa [Path.symm_range], rfl⟩)

/-- Every fiber `p ⁻¹' {x}` of an `lpc₀`-covering map `p : E → X` is Hausdorff (`T2Space`). -/
theorem IsLPC0CoveringMap.t2Space_fiber {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsLPC0CoveringMap p) (x : X) : T2Space (p ⁻¹' {x}) := by
  have _ : PathConnectedSpace E := hp.pathConnectedSpace
  obtain ⟨e₀⟩ := PathConnectedSpace.nonempty (X := E); let x₀ : X := p e₀
  let H := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e₀ = x₀)).range
  let Φ : E ≃ₜ WhiskerEndpointSpace x₀ H := lpc0CoveringHomeomorphEndpointWh hp e₀ rfl
  have hUPL_wh : HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H)) := by
    rw [hasUniquePathLifting_iff]; intro α β h0 hproj
    let φSymm : C(WhiskerEndpointSpace x₀ H, E) := ⟨Φ.symm, Φ.continuous_symm⟩
    have hEq := (hasUniquePathLifting_iff p).mp hp.hasUniquePathLifting
      (φSymm.comp α) (φSymm.comp β) (congrArg Φ.symm h0) (funext fun t ↦ by
        have hα := endpointProjWh_lpc0CoveringHomeomorphEndpointWh hp e₀ rfl (Φ.symm (α t))
        have hβ := endpointProjWh_lpc0CoveringHomeomorphEndpointWh hp e₀ rfl (Φ.symm (β t))
        rw [Homeomorph.apply_symm_apply] at hα hβ
        exact hα.symm.trans ((congrFun hproj t).trans hβ))
    apply ContinuousMap.ext; intro t; simpa [φSymm] using congrArg Φ (DFunLike.congr_fun hEq t)
  have _ : T2Space (WhiskerFiber x₀ H x) := isHomotopicallyHausdorffRel_iff_t2Space_whiskerFiber.mp
    (isHomotopicallyHausdorffRel_of_hasUniquePathLifting hUPL_wh) x
  exact (lpc0CoveringFiberHomeomorph hp e₀ rfl x).isEmbedding.t2Space
/-- Every fiber `p ⁻¹' {x}` of an `lpc₀`-covering map `p : E → X` is Hausdorff (`T2Space`). -/
theorem t2Space_fiber_of_isLPC0CoveringMap {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : IsLPC0CoveringMap p) (x : X) : T2Space (p ⁻¹' {x}) := hp.t2Space_fiber x

end HausdorffFibers

/-! ### Finite-fiber semicovering criterion and the planar comb space counterexample -/

section FiniteFiberSemicovering
universe u v

/-- Precomposing a semicovering map `p₂ : E₂ → X` with a homeomorphism `e : E₁ ≃ₜ E₂` yields a
semicovering map `p₂ ∘ e : E₁ → X`. -/
theorem IsSemicoveringMap.comp_homeomorph {E₁ E₂ X : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace X]
    {p₂ : E₂ → X} (hs : IsSemicoveringMap p₂) (e : E₁ ≃ₜ E₂) :
    IsSemicoveringMap (p₂ ∘ e) := by
  rw [isSemicoveringMap_def]
  have hloc : IsLocalHomeomorph (p₂ ∘ e) := hs.isLocalHomeomorph.comp e.isLocalHomeomorph
  refine ⟨hloc, hs.surjective.comp e.surjective, fun z ↦ ?_⟩
  let eInv : C(E₂, E₁) := ⟨e.symm, e.continuous_symm⟩
  let bpInv : BasedPath (e z) → BasedPath z := fun γ ↦ ⟨eInv.comp γ.1, by simp [eInv, γ.2]⟩
  let bpHomeo : BasedPath z ≃ₜ BasedPath (e z) :=
    ⟨⟨basedPathMap e.continuous z, bpInv,
      fun γ ↦ by ext t; change e.symm (basedPathMap e.continuous z γ t) = γ t; simp,
      fun γ ↦ by ext t; rw [basedPathMap_apply_coe]; exact e.apply_symm_apply (γ t)⟩,
      continuous_basedPathMap e.continuous z, Continuous.subtype_mk
        ((ContinuousMap.continuous_postcomp eInv).comp continuous_subtype_val) _⟩
  let sqInv : PathHomotopySquare (e z) → PathHomotopySquare z :=
    fun Φ ↦ ⟨eInv.comp Φ.1, ⟨fun s ↦ by simp [eInv, Φ.2.1 s], fun s ↦ by simp [eInv, Φ.2.2 s]⟩⟩
  let sqHomeo : PathHomotopySquare z ≃ₜ PathHomotopySquare (e z) :=
    ⟨⟨pathHomotopySquareMap e.continuous z, sqInv,
      fun Φ ↦ Subtype.ext <| ContinuousMap.ext fun st ↦ by
        change e.symm ((pathHomotopySquareMap e.continuous z Φ).1 st) = Φ.1 st; simp,
      fun Φ ↦ Subtype.ext <| ContinuousMap.ext fun st ↦ by
        rw [pathHomotopySquareMap_apply_coe]; exact e.apply_symm_apply (Φ.1 st)⟩,
      continuous_pathHomotopySquareMap e.continuous z, Continuous.subtype_mk
        ((ContinuousMap.continuous_postcomp eInv).comp continuous_subtype_val) _⟩
  have hbp : basedPathMap hloc.continuous z = basedPathMap hs.continuous (e z) ∘ bpHomeo := by
    funext γ; ext t; change basedPathMap hloc.continuous z γ t =
      basedPathMap hs.continuous (e z) (basedPathMap e.continuous z γ) t; simp
  have hsq : pathHomotopySquareMap hloc.continuous z =
      pathHomotopySquareMap hs.continuous (e z) ∘ sqHomeo := by
    funext Φ; apply Subtype.ext; apply ContinuousMap.ext; intro st
    change (pathHomotopySquareMap hloc.continuous z Φ).1 st =
      (pathHomotopySquareMap hs.continuous (e z) (pathHomotopySquareMap e.continuous z Φ)).1 st
    simp
  rw [hbp, hsq]; exact ⟨(hs.isHomeomorph_basedPathMap (e z)).comp bpHomeo.isHomeomorph,
    (hs.isHomeomorph_pathHomotopySquareMap (e z)).comp sqHomeo.isHomeomorph⟩
/-- Semicovering maps are invariant under homeomorphisms of total spaces over `X`. -/
theorem IsSemicoveringMap.of_comp_homeomorph_eq {E₁ E₂ X : Type*}
    [TopologicalSpace E₁] [TopologicalSpace E₂] [TopologicalSpace X]
    {p₁ : E₁ → X} {p₂ : E₂ → X} (hs : IsSemicoveringMap p₂) (e : E₁ ≃ₜ E₂)
    (hp : p₂ ∘ e = p₁) : IsSemicoveringMap p₁ := hp ▸ hs.comp_homeomorph e

/-- Let `X` be a path-connected, locally path-connected space and `p : E → X` an `lpc₀`-covering
map with `p e₀ = x₀` and `p_* π₁(E, e₀) = H ≤ FundamentalGroup X x₀`. If `X` is `H`-SLT at `x₀`
and `p ⁻¹' {x₀}` is finite, then `p` is a semicovering map. -/
theorem isSemicoveringMap_of_isLPC0CoveringMap_of_finite_fiber {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace X] [LocallyPathConnectedSpace X]
    {p : E → X} (hp : IsLPC0CoveringMap p) {e₀ : E} {x₀ : X} (he₀ : p e₀ = x₀)
    {H : Subgroup (FundamentalGroup X x₀)}
    (hH : (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range = H)
    (hSLT : IsHSLTAt x₀ H) (hfin : (p ⁻¹' {x₀}).Finite) : IsSemicoveringMap p := by
  subst hH; let H₀ := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range
  have _ : T2Space (p ⁻¹' {x₀}) := hp.t2Space_fiber x₀
  have _ : Finite (p ⁻¹' {x₀}) := hfin
  have _ : DiscreteTopology (p ⁻¹' {x₀}) := ⟨eq_bot_iff.mpr fun S _ ↦ by
    rw [← biUnion_of_singleton S]; exact isOpen_biUnion fun q _ ↦
      compl_compl ({q} : Set (p ⁻¹' {x₀})) ▸ (Set.toFinite ({q}ᶜ)).isClosed.isOpen_compl⟩
  have _ : DiscreteTopology (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H₀) :=
    ((whiskerQuotientHomeomorphFiber x₀ H₀).trans
      (lpc0CoveringFiberHomeomorph hp e₀ he₀ x₀).symm).isLocalHomeomorph.comap_discreteTopology
  let qOne : WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H₀ := QuotientGroup.mk 1
  have hPre_eq : (QuotientGroup.mk : WhiskerFundamentalGroup X x₀ → _) ⁻¹' {qOne} =
      ofWhiskerGroup ⁻¹' (H₀ : Set (FundamentalGroup X x₀)) := by
    ext g; simp only [mem_preimage, mem_singleton_iff, qOne]
    rw [QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff, mem_toWhiskerSubgroup_iff]; rfl
  have hOpen_wh : IsOpen[whiskerGroupTopology X x₀] (H₀ : Set (FundamentalGroup X x₀)) := by
    rw [isOpen_whiskerGroupTopology_iff, ← hPre_eq]
    exact (isOpen_discrete ({qOne} : Set _)).preimage QuotientGroup.continuous_mk
  exact (isSemicoveringMap_endpointProjWh_of_isOpen_qtop
    ((isOpen_whisker_iff_isOpen_qtop_of_isHSLTAt hSLT).mp hOpen_wh)).of_comp_homeomorph_eq
    (lpc0CoveringHomeomorphEndpointWh hp e₀ he₀)
    (funext (endpointProjWh_lpc0CoveringHomeomorphEndpointWh hp e₀ he₀))

/-- The planar comb set
`([0, 1] × {0}) ∪ ({0} × [0, 1]) ∪ ⋃ n : ℕ, ({1 / (n + 1)} × [0, 1])` in `ℝ × ℝ`. -/
@[expose] def planarCombSet : Set (ℝ × ℝ) :=
  (Set.Icc 0 1 ×ˢ {0}) ∪ ({0} ×ˢ Set.Icc 0 1) ∪ ⋃ n : ℕ, ({1 / ((n : ℝ) + 1)} ×ˢ Set.Icc 0 1)

private lemma mem_planarCombSet_iff {p : ℝ × ℝ} :
    p ∈ planarCombSet ↔
      ((0 ≤ p.1 ∧ p.1 ≤ 1) ∧ p.2 = 0) ∨
        (p.1 = 0 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1) ∨
        ∃ n : ℕ, p.1 = 1 / ((n : ℝ) + 1) ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 := by
  simp [planarCombSet, Set.mem_prod, Set.mem_Icc, or_assoc]

/-- The planar comb space `planarCombSet ⊆ ℝ × ℝ` with the subspace topology. -/
abbrev PlanarCombSpace : Type := ↥planarCombSet

namespace PlanarCombSpace

/-- The basepoint `(0, 0)` of `PlanarCombSpace`. -/
@[expose] def zeroZero : PlanarCombSpace :=
  ⟨(0, 0), .inl (.inl ⟨⟨le_rfl, zero_le_one⟩, rfl⟩)⟩

private def zeroOne : PlanarCombSpace :=
  ⟨(0, 1), mem_planarCombSet_iff.mpr (.inr (.inl ⟨rfl, zero_le_one, le_rfl⟩))⟩

private def toothTop (n : ℕ) : PlanarCombSpace :=
  ⟨(1 / ((n : ℝ) + 1), 1), mem_planarCombSet_iff.mpr (.inr (.inr ⟨n, rfl, zero_le_one, le_rfl⟩))⟩

private def baseProjection : C(PlanarCombSpace, PlanarCombSpace) where
  toFun p := ⟨(p.1.1, 0), by
    rcases mem_planarCombSet_iff.mp p.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨n, hx, _⟩
    · exact mem_planarCombSet_iff.mpr (.inl ⟨hx, rfl⟩)
    · exact mem_planarCombSet_iff.mpr (.inl ⟨⟨hx.ge, hx.trans_le zero_le_one⟩, rfl⟩)
    · refine mem_planarCombSet_iff.mpr (.inl ⟨⟨by rw [hx]; positivity, ?_⟩, rfl⟩)
      rw [hx]
      exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)⟩
  continuous_toFun := by fun_prop

private def homotopyToBase : (ContinuousMap.id PlanarCombSpace).Homotopy baseProjection where
  toFun tp := ⟨(tp.2.1.1, (1 - (tp.1 : ℝ)) * tp.2.1.2), by
    have ht0 : 0 ≤ 1 - (tp.1 : ℝ) := unitInterval.one_sub_nonneg tp.1
    have ht1 : 1 - (tp.1 : ℝ) ≤ 1 := sub_le_self 1 tp.1.2.1
    rcases mem_planarCombSet_iff.mp tp.2.2 with ⟨hx, hy⟩ | ⟨hx, hy0, hy1⟩ | ⟨n, hx, hy0, hy1⟩
    · exact mem_planarCombSet_iff.mpr (.inl ⟨hx, by simp [hy]⟩)
    · exact mem_planarCombSet_iff.mpr (.inr (.inl ⟨hx, mul_nonneg ht0 hy0, by nlinarith⟩))
    · exact mem_planarCombSet_iff.mpr (.inr (.inr ⟨n, hx, mul_nonneg ht0 hy0, by nlinarith⟩))⟩
  continuous_toFun := by fun_prop
  map_zero_left p := by ext <;> simp
  map_one_left p := by ext <;> simp [baseProjection]

private def homotopyBaseToZeroZero :
    baseProjection.Homotopy (ContinuousMap.const PlanarCombSpace zeroZero) where
  toFun tp := ⟨((1 - (tp.1 : ℝ)) * tp.2.1.1, 0), by
    have ht0 : 0 ≤ 1 - (tp.1 : ℝ) := unitInterval.one_sub_nonneg tp.1
    have ht1 : 1 - (tp.1 : ℝ) ≤ 1 := sub_le_self 1 tp.1.2.1
    have hx : 0 ≤ tp.2.1.1 ∧ tp.2.1.1 ≤ 1 := by
      rcases mem_planarCombSet_iff.mp tp.2.2 with ⟨hx, _⟩ | ⟨hx, _⟩ | ⟨n, hx, _⟩
      · exact hx
      · exact ⟨hx.ge, hx.trans_le zero_le_one⟩
      · refine ⟨by rw [hx]; positivity, ?_⟩
        rw [hx]
        exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)
    exact mem_planarCombSet_iff.mpr (.inl ⟨⟨mul_nonneg ht0 hx.1, by nlinarith⟩, rfl⟩)⟩
  continuous_toFun := by fun_prop
  map_zero_left p := by ext <;> simp [baseProjection]
  map_one_left p := by ext <;> simp [zeroZero]

/-- `PlanarCombSpace` is contractible (hence path-connected, simply connected, and semilocally
simply connected). -/
instance instContractibleSpace : ContractibleSpace PlanarCombSpace :=
  (contractible_iff_id_nullhomotopic PlanarCombSpace).mpr
    ⟨zeroZero, ⟨homotopyToBase.trans homotopyBaseToZeroZero⟩⟩

private lemma tendsto_toothTop_zeroOne : Tendsto toothTop atTop (𝓝 zeroOne) := by
  rw [tendsto_subtype_rng, Prod.tendsto_iff]
  exact ⟨tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds⟩

private lemma fst_eq_zero_or_exists_of_snd_pos (p : PlanarCombSpace) (hp : 0 < p.1.2) :
    p.1.1 = 0 ∨ ∃ n : ℕ, p.1.1 = 1 / ((n : ℝ) + 1) := by
  rcases mem_planarCombSet_iff.mp p.2 with ⟨_, hy⟩ | ⟨hx, _⟩ | ⟨n, hx, _⟩
  · linarith
  · exact .inl hx
  · exact .inr ⟨n, hx⟩

private lemma upperHalf_mem_nhds_zeroOne :
    {p : PlanarCombSpace | (1 / 2 : ℝ) < p.1.2} ∈ 𝓝 zeroOne := by
  refine IsOpen.mem_nhds ?_ ?_
  · exact isOpen_lt continuous_const (continuous_snd.comp continuous_subtype_val)
  · simp [zeroOne]
    norm_num

/-- `PlanarCombSpace` is not locally path-connected (failing at `(0, 1)`). -/
theorem not_locallyPathConnectedSpace : ¬ LocallyPathConnectedSpace PlanarCombSpace := by
  intro hlpc
  obtain ⟨U, ⟨hU, hpc⟩, hsub⟩ :=
    (path_connected_basis zeroOne).mem_iff.mp upperHalf_mem_nhds_zeroOne
  obtain ⟨n, hn⟩ := (tendsto_toothTop_zeroOne.eventually hU).exists
  obtain ⟨γ, hγ⟩ := hpc.joinedIn _ (mem_of_mem_nhds hU) _ hn
  let f : ℝ → ℝ := fun t ↦ (γ (Set.projIcc 0 1 zero_le_one t)).1.1
  have hf : Continuous f := by fun_prop
  have hf0 : f 0 = 0 := by
    have hproj0 : Set.projIcc (0 : ℝ) 1 zero_le_one 0 = 0 := Set.projIcc_left zero_le_one
    dsimp [f]
    rw [hproj0, γ.source]
    rfl
  have hf1 : f 1 = 1 / ((n : ℝ) + 1) := by
    have hproj1 : Set.projIcc (0 : ℝ) 1 zero_le_one 1 = 1 := Set.projIcc_right zero_le_one
    dsimp [f]
    rw [hproj1, γ.target]
    rfl
  have hmid : 2 / (2 * (n : ℝ) + 3) ∈ Set.Icc (f 0) (f 1) := by
    rw [hf0, hf1, Set.mem_Icc]
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨by positivity, ?_⟩
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  obtain ⟨t₀, ht₀, hft₀⟩ := intermediate_value_Icc zero_le_one hf.continuousOn hmid
  let s₀ : I := ⟨t₀, ht₀⟩
  have hs₀ : (γ s₀).1.1 = 2 / (2 * (n : ℝ) + 3) := by
    simpa [f, s₀, Set.projIcc_of_mem zero_le_one ht₀] using hft₀
  have hypos : 0 < (γ s₀).1.2 := by
    have := hsub (hγ s₀)
    rw [Set.mem_ofPred_eq] at this
    linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases fst_eq_zero_or_exists_of_snd_pos (γ s₀) hypos with hx0 | ⟨k, hxk⟩
  · have : (0 : ℝ) < 2 / (2 * (n : ℝ) + 3) := by positivity
    linarith
  · rw [hs₀] at hxk
    have h1 : 2 * ((k : ℝ) + 1) = 2 * (n : ℝ) + 3 := by
      have hkpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hnpos : (0 : ℝ) < 2 * (n : ℝ) + 3 := by positivity
      have := (div_eq_div_iff hnpos.ne' hkpos.ne').mp hxk
      linarith
    have h2 : (2 : ℤ) * ((k : ℤ) + 1) = 2 * (n : ℤ) + 3 := by exact_mod_cast h1
    omega

end PlanarCombSpace

/-- Without `LocallyPathConnectedSpace X`, the finite-fiber `lpc₀`-covering criterion fails on the
planar comb space `X = PlanarCombSpace` at `x₀ = PlanarCombSpace.zeroZero` with `H = ⊥`: `X` is
path-connected, `endpointProjWh` is an `lpc₀`-covering map with singleton fiber over `x₀` and
fundamental-group image `⊥`, and `X` is `⊥`-SLT at `x₀`, yet `endpointProjWh` is not a semicovering
map. -/
theorem planarCombSpace_counterexample_cor39 :
    let X := PlanarCombSpace; let x₀ : X := PlanarCombSpace.zeroZero
    let H : Subgroup (FundamentalGroup X x₀) := ⊥
    let p : WhiskerEndpointSpace x₀ H → X := endpointProjWh (x₀ := x₀) (H := H)
    let e₀ : WhiskerEndpointSpace x₀ H := mkWhiskerPath H (Path.refl x₀)
    PathConnectedSpace X ∧ IsLPC0CoveringMap p ∧ p e₀ = x₀ ∧
      (FundamentalGroup.mapOfEq ⟨p, continuous_endpointProjWh H⟩
        (endpointProjWh_mkWhiskerPath H (Path.refl x₀))).range = H ∧
      IsHSLTAt x₀ H ∧ (p ⁻¹' {x₀}).Finite ∧ ¬ IsSemicoveringMap p := by
  intro X x₀ H p e₀
  have hp_inj : Function.Injective p := fun q₁ q₂ hproj ↦ by
    obtain ⟨x₁, α₁, rfl⟩ := exists_mkWhiskerPath_eq H q₁
    obtain ⟨x₂, α₂, rfl⟩ := exists_mkWhiskerPath_eq H q₂
    change endpointProjWh (mkWhiskerPath H α₁) = endpointProjWh (mkWhiskerPath H α₂) at hproj
    rw [endpointProjWh_mkWhiskerPath, endpointProjWh_mkWhiskerPath] at hproj; subst hproj
    exact mkWhiskerPath_eq_of_homotopic H (SimplyConnectedSpace.paths_homotopic α₁ α₂)
  have hp_surj : Function.Surjective p := fun x ↦
    ⟨mkWhiskerPath H (PathConnectedSpace.somePath x₀ x), endpointProjWh_mkWhiskerPath H _⟩
  have hUPL : HasUniquePathLifting p :=
    (hasUniquePathLifting_iff p).mpr fun α β _ h ↦ ContinuousMap.ext fun t ↦ hp_inj (congrFun h t)
  refine ⟨inferInstance, isLPC0CoveringMap_endpointProjWh_iff_hasUniquePathLifting.mpr hUPL,
    endpointProjWh_mkWhiskerPath H (Path.refl x₀), range_fundamentalGroupMap_endpointProjWh hUPL,
    isSLTAt_iff_isHSLTAt_bot.mp (isSLTAt_of_semilocallySimplyConnectedSpace x₀),
    (Set.Subsingleton.preimage subsingleton_singleton hp_inj).finite, fun hs ↦ ?_⟩
  exact PlanarCombSpace.not_locallyPathConnectedSpace
    ((Equiv.ofBijective p ⟨hp_inj, hp_surj⟩).toHomeomorphOfContinuousOpen
      hs.continuous hs.isLocalHomeomorph.isOpenMap).locallyPathConnectedSpace

end FiniteFiberSemicovering

/-! ### Brazas's `τ`-topologized fundamental group `π₁^τ(X, x₀)` and open subgroups -/

section TauFundamentalGroup
variable {X : Type*} [TopologicalSpace X]

private lemma continuous_of_coinduced {α β γ : Type*} [tα : TopologicalSpace α] [Group β] [Group γ]
    (f : α → β) (tγ : GroupTopology γ) (φ : β →* γ)
    (hcont : Continuous[tα, tγ.toTopologicalSpace] (φ ∘ f)) :
    Continuous[(GroupTopology.coinduced f).toTopologicalSpace, tγ.toTopologicalSpace] φ := by
  let t_γ : TopologicalSpace γ := tγ.toTopologicalSpace
  have _ : IsTopologicalGroup γ := tγ.toIsTopologicalGroup
  let t_ind : TopologicalSpace β := TopologicalSpace.induced φ t_γ
  let b₀ : GroupTopology β := ⟨t_ind, (@IsInducing.mk β γ t_ind t_γ φ rfl).isTopologicalGroup φ⟩
  have hf_b₀ : Continuous[tα, b₀.toTopologicalSpace] f := continuous_induced_rng.mpr hcont
  have hle : GroupTopology.coinduced f ≤ b₀ := sInf_le (continuous_iff_coinduced_le.mp hf_b₀)
  exact continuous_iff_le_induced.mpr hle

variable (X) in
/-- Brazas's `τ`-group-topology on `FundamentalGroup X x₀`, defined as the finest group topology on
`FundamentalGroup X x₀` making the identity map from `QTopFundamentalGroup X x₀` continuous. -/
def tauGroupTopology (x₀ : X) : GroupTopology (FundamentalGroup X x₀) :=
  GroupTopology.coinduced (ofQTop : QTopFundamentalGroup X x₀ → FundamentalGroup X x₀)
/-- Defining equation of `tauGroupTopology X x₀`. -/
theorem tauGroupTopology_def (x₀ : X) : tauGroupTopology X x₀ =
    GroupTopology.coinduced (ofQTop : QTopFundamentalGroup X x₀ → FundamentalGroup X x₀) := by rfl
variable (X) in
/-- Brazas's `τ`-topology on `FundamentalGroup X x₀` (`π₁^τ(X, x₀)`). -/
@[expose, instance_reducible]
def tauTopology (x₀ : X) : TopologicalSpace (FundamentalGroup X x₀) :=
  (tauGroupTopology X x₀).toTopologicalSpace
/-- Defining equation of `tauTopology X x₀`. -/
theorem tauTopology_def (x₀ : X) :
    tauTopology X x₀ = (tauGroupTopology X x₀).toTopologicalSpace := by rfl

variable (X) in
/-- Fundamental group equipped with Brazas's `τ`-topology (`π₁^τ(X, x₀)`). -/
@[ext] structure TauFundamentalGroup (x₀ : X) where
  /-- Wrap an element of `FundamentalGroup X x₀` in `TauFundamentalGroup X x₀`. -/
  mk ::
  /-- Underlying element of `FundamentalGroup X x₀`. -/
  val : FundamentalGroup X x₀
/-- Group structure on `TauFundamentalGroup X x₀` transported from `FundamentalGroup X x₀`. -/
instance instGroupTauFundamentalGroup (x₀ : X) : Group (TauFundamentalGroup X x₀) where
  mul a b := ⟨a.val * b.val⟩; one := ⟨1⟩; inv a := ⟨a.val⁻¹⟩
  mul_assoc a b c := TauFundamentalGroup.ext (mul_assoc a.val b.val c.val)
  one_mul a := TauFundamentalGroup.ext (one_mul a.val)
  mul_one a := TauFundamentalGroup.ext (mul_one a.val)
  inv_mul_cancel a := TauFundamentalGroup.ext (inv_mul_cancel a.val)
/-- Canonical group isomorphism `FundamentalGroup X x₀ ≃* TauFundamentalGroup X x₀`. -/
@[expose] def toTau {x₀ : X} : FundamentalGroup X x₀ ≃* TauFundamentalGroup X x₀ :=
  ⟨⟨TauFundamentalGroup.mk, TauFundamentalGroup.val, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
/-- Canonical group isomorphism `TauFundamentalGroup X x₀ ≃* FundamentalGroup X x₀`. -/
@[expose] def ofTau {x₀ : X} : TauFundamentalGroup X x₀ ≃* FundamentalGroup X x₀ := toTau.symm
@[simp] theorem ofTau_toTau {x₀ : X} (g : FundamentalGroup X x₀) : ofTau (toTau g) = g := by rfl
@[simp] theorem toTau_ofTau {x₀ : X} (g : TauFundamentalGroup X x₀) : toTau (ofTau g) = g := by rfl
/-- Topological space structure on `TauFundamentalGroup X x₀` induced from `tauTopology X x₀`. -/
instance instTopologicalSpaceTauFundamentalGroup (x₀ : X) :
    TopologicalSpace (TauFundamentalGroup X x₀) :=
  TopologicalSpace.induced ofTau (tauTopology X x₀)
/-- `TauFundamentalGroup X x₀` is unconditionally a topological group. -/
instance instIsTopologicalGroupTauFundamentalGroup (x₀ : X) :
    IsTopologicalGroup (TauFundamentalGroup X x₀) := by
  let _ : TopologicalSpace (FundamentalGroup X x₀) := tauTopology X x₀
  have _ : IsTopologicalGroup (FundamentalGroup X x₀) :=
    (tauGroupTopology X x₀).toIsTopologicalGroup
  exact Topology.IsInducing.isTopologicalGroup ofTau.toMonoidHom ⟨rfl⟩
/-- Characterization of open sets in `tauTopology X x₀` via `TauFundamentalGroup X x₀`. -/
theorem isOpen_tauTopology_iff {x₀ : X} {S : Set (FundamentalGroup X x₀)} :
    IsOpen[tauTopology X x₀] S ↔ IsOpen (ofTau ⁻¹' S) := by
  let _ : TopologicalSpace (FundamentalGroup X x₀) := tauTopology X x₀
  rw [isOpen_induced_iff]; refine ⟨fun hS ↦ ⟨S, hS, rfl⟩, fun ⟨T, hT, hEq⟩ ↦ ?_⟩
  exact (Set.ext fun g ↦ by simpa using Set.ext_iff.mp hEq (toTau g)) ▸ hT
/-- Transport a subgroup `H ≤ FundamentalGroup X x₀` to `TauFundamentalGroup X x₀`. -/
@[expose] def toTauSubgroup {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    Subgroup (TauFundamentalGroup X x₀) := H.map toTau.toMonoidHom
@[simp] theorem mem_toTauSubgroup_iff {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (g : TauFundamentalGroup X x₀) : g ∈ toTauSubgroup H ↔ ofTau g ∈ H := by
  change g ∈ H.map toTau.toMonoidHom ↔ ofTau g ∈ H; rw [Subgroup.mem_map_equiv]; rfl
/-- Normality of `toTauSubgroup H` for a normal subgroup `H ≤ FundamentalGroup X x₀`. -/
instance instNormalToTauSubgroup {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    (toTauSubgroup H).Normal :=
  ⟨fun _ hx g ↦ by
    rw [mem_toTauSubgroup_iff] at hx ⊢; rw [map_mul, map_mul, map_inv]
    exact ‹H.Normal›.conj_mem _ hx (ofTau g)⟩

/-- Every open subset of `tauTopology X x₀` is open in `qtopTopology X x₀`. -/
theorem isOpen_qtop_of_isOpen_tau {x₀ : X} {U : Set (FundamentalGroup X x₀)}
    (hU : IsOpen[tauTopology X x₀] U) : IsOpen[qtopTopology X x₀] U := by
  have hcont : Continuous[instTopologicalSpaceQTopFundamentalGroup x₀, tauTopology X x₀]
      (ofQTop : QTopFundamentalGroup X x₀ → FundamentalGroup X x₀) :=
    GroupTopology.coinduced_continuous _
  have hopen_loop := (@Continuous.isOpen_preimage _ _
    (instTopologicalSpaceQTopFundamentalGroup x₀) (tauTopology X x₀) ofQTop hcont U hU).preimage
    (isQuotientMap_toQTop_comp_loop x₀).continuous
  rw [isOpen_qtopTopology_iff]; convert hopen_loop using 1; ext γ; simp
variable (X) in
/-- `qtopTopology X x₀` is finer (`≤`) than `tauTopology X x₀` (`tauTopology X x₀` is coarser than
`qtopTopology X x₀`). -/
theorem qtopTopology_le_tauTopology (x₀ : X) : qtopTopology X x₀ ≤ tauTopology X x₀ :=
  fun _ hU ↦ isOpen_qtop_of_isOpen_tau hU
variable (X) in
/-- `whiskerGroupTopology X x₀` is finer (`≤`) than `tauTopology X x₀`. -/
theorem whiskerGroupTopology_le_tauTopology (x₀ : X) :
    whiskerGroupTopology X x₀ ≤ tauTopology X x₀ :=
  (whiskerGroupTopology_le_qtopTopology X x₀).trans (qtopTopology_le_tauTopology X x₀)

private def permEmbed {D : Type*} (w : Equiv.Perm D) : (D → D) × (D → D) := (⇑w, ⇑w⁻¹)
private lemma continuous_compDiscrete {D : Type*} [TopologicalSpace D] [DiscreteTopology D] :
    Continuous (fun fg : (D → D) × (D → D) ↦ fun d : D ↦ fg.1 (fg.2 d)) := by
  refine continuous_pi fun d ↦ continuous_iff_continuousAt.mpr fun ⟨f₀, g₀⟩ ↦ ?_
  have h₁ : IsOpen ((fun f : D → D ↦ f (g₀ d)) ⁻¹' {f₀ (g₀ d)}) :=
    (isOpen_discrete _).preimage (continuous_apply _)
  have h₂ : IsOpen ((fun g : D → D ↦ g d) ⁻¹' {g₀ d}) :=
    (isOpen_discrete _).preimage (continuous_apply _)
  exact (continuousAt_const (y := f₀ (g₀ d))).congr <| Filter.eventuallyEq_of_mem
    ((h₁.prod h₂).mem_nhds ⟨rfl, rfl⟩) fun ⟨_, g⟩ ⟨hf, hg⟩ ↦ by
      dsimp only; have hg' : g d = g₀ d := hg; rw [hg']; exact hf.symm
private abbrev permTopSpace (D : Type*) [TopologicalSpace D] : TopologicalSpace (Equiv.Perm D) :=
  TopologicalSpace.induced permEmbed inferInstance
private def permGroupTopology (D : Type*) [TopologicalSpace D] [DiscreteTopology D] :
    GroupTopology (Equiv.Perm D) where
  toTopologicalSpace := permTopSpace D
  continuous_mul := by
    let _ : TopologicalSpace (Equiv.Perm D) := permTopSpace D; rw [continuous_induced_rng]
    have hp₁ := (continuous_induced_dom (f := permEmbed (D := D))).comp
      (continuous_fst (Y := Equiv.Perm D))
    have hp₂ := (continuous_induced_dom (f := permEmbed (D := D))).comp
      (continuous_snd (X := Equiv.Perm D))
    have hc : (permEmbed ∘ fun p : Equiv.Perm D × Equiv.Perm D ↦ p.1 * p.2) = fun p ↦
        ((fun d ↦ (permEmbed p.1).1 ((permEmbed p.2).1 d)),
          (fun d ↦ (permEmbed p.2).2 ((permEmbed p.1).2 d))) := by
      funext ⟨_, _⟩; ext d <;> simp only [Function.comp_apply, permEmbed, mul_inv_rev] <;> rfl
    rw [hc]; exact Continuous.prodMk
      (continuous_compDiscrete.comp ((continuous_fst.comp hp₁).prodMk (continuous_fst.comp hp₂)))
      (continuous_compDiscrete.comp ((continuous_snd.comp hp₂).prodMk (continuous_snd.comp hp₁)))
  continuous_inv := by
    let _ : TopologicalSpace (Equiv.Perm D) := permTopSpace D; rw [continuous_induced_rng]
    have hs : (permEmbed ∘ (Inv.inv : Equiv.Perm D → _)) = Prod.swap ∘ permEmbed := by
      funext w; ext d <;> simp [permEmbed]
    rw [hs]; exact continuous_swap.comp (continuous_induced_dom (f := permEmbed))

/-- Brazas's open-subgroup theorem: a (not necessarily normal) subgroup `H ≤ FundamentalGroup X x₀`
is open in `tauTopology X x₀` if and only if `H` is open in `qtopTopology X x₀`. -/
theorem isOpen_tauTopology_iff_isOpen_qtopTopology_of_subgroup {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} :
    IsOpen[tauTopology X x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsOpen[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀)) := by
  refine ⟨fun htau ↦ qtopTopology_le_tauTopology X x₀ _ htau, fun hqtop ↦ ?_⟩
  let G := FundamentalGroup X x₀; let D := G ⧸ H
  let _ : TopologicalSpace D := ⊥; have _ : DiscreteTopology D := ⟨rfl⟩
  let φ : G →* Equiv.Perm D := MulAction.toPermHom G D
  have hLoopOpen := isOpen_qtopTopology_iff.mp hqtop
  have hact_cont : ∀ d : D, Continuous (fun γ : LoopSpace x₀ ↦ φ (loopToFundamentalGroup γ) d) := by
    intro d; obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective d
    obtain ⟨κ, rfl⟩ := surjective_loopToFundamentalGroup x₀ k
    rw [continuous_def]; intro S _; rw [isOpen_iff_forall_mem_open]; intro γ₀ hγ₀
    obtain ⟨l, hl⟩ := QuotientGroup.mk_surjective
      (φ (loopToFundamentalGroup γ₀) (QuotientGroup.mk (loopToFundamentalGroup κ)))
    obtain ⟨μ, rfl⟩ := surjective_loopToFundamentalGroup x₀ l
    have hm_S : QuotientGroup.mk (loopToFundamentalGroup μ) ∈ S := by
      change φ (loopToFundamentalGroup γ₀) _ ∈ S at hγ₀; rwa [← hl] at hγ₀
    let W := (fun γ : LoopSpace x₀ ↦ (κ.trans γ).trans μ.symm) ⁻¹' (loopToFundamentalGroup ⁻¹' ↑H)
    have hmem_iff : ∀ γ : LoopSpace x₀, γ ∈ W ↔
        φ (loopToFundamentalGroup γ) (QuotientGroup.mk (loopToFundamentalGroup κ)) =
          QuotientGroup.mk (loopToFundamentalGroup μ) := fun γ ↦ by
      change loopToFundamentalGroup ((κ.trans γ).trans μ.symm) ∈ H ↔
        QuotientGroup.mk (loopToFundamentalGroup γ * loopToFundamentalGroup κ) =
          QuotientGroup.mk (loopToFundamentalGroup μ)
      rw [QuotientGroup.eq, loopToFundamentalGroup_trans, loopToFundamentalGroup_trans,
        loopToFundamentalGroup_symm, ← H.inv_mem_iff]; simp [mul_inv_rev, mul_assoc]
    refine ⟨W, fun γ hγW ↦ ?_, hLoopOpen.preimage (continuous_trans_loop_trans κ μ.symm),
      (hmem_iff γ₀).mpr hl.symm⟩
    change φ (loopToFundamentalGroup γ) _ ∈ S; rw [(hmem_iff γ).mp hγW]; exact hm_S
  have hsymm_cont : Continuous (fun γ : LoopSpace x₀ ↦ γ.symm) := continuous_induced_rng.mpr <| by
    have hp : ((ContinuousMap.ofClass : LoopSpace x₀ → C(I, X)) ∘ fun γ : LoopSpace x₀ ↦ γ.symm) =
        (fun f : C(I, X) ↦ f.comp ⟨σ, unitInterval.continuous_symm⟩) ∘ ContinuousMap.ofClass := by
      funext _; ext _; rfl
    rw [hp]; exact (ContinuousMap.continuous_precomp _).comp continuous_induced_dom
  have hqtop_perm : Continuous[instTopologicalSpaceQTopFundamentalGroup x₀,
      (permGroupTopology D).toTopologicalSpace] (φ ∘ ofQTop) := by
    let _ : TopologicalSpace (Equiv.Perm D) := permTopSpace D
    rw [(isQuotientMap_toQTop_comp_loop x₀).continuous_iff]
    change Continuous (φ ∘ loopToFundamentalGroup); rw [continuous_induced_rng]
    refine Continuous.prodMk (continuous_pi hact_cont) (continuous_pi fun d ↦ ?_)
    have heq : (fun a : LoopSpace x₀ ↦ ((φ ∘ loopToFundamentalGroup) a)⁻¹ d) =
        (fun γ : LoopSpace x₀ ↦ φ (loopToFundamentalGroup γ) d) ∘ (fun γ : LoopSpace x₀ ↦ γ.symm) :=
      by funext γ; simp [Function.comp_apply, ← map_inv]
    rw [heq]; exact (hact_cont d).comp hsymm_cont
  have htau_perm := continuous_of_coinduced ofQTop (permGroupTopology D) φ hqtop_perm
  let e₀ : D := QuotientGroup.mk (1 : G)
  let S₀ : Set (Equiv.Perm D) := ((fun p : D → D ↦ p e₀) ∘ Prod.fst ∘ permEmbed) ⁻¹' {e₀}
  have hS₀_open : IsOpen[(permGroupTopology D).toTopologicalSpace] S₀ := by
    let _ : TopologicalSpace (Equiv.Perm D) := permTopSpace D
    exact (isOpen_discrete _).preimage
      ((continuous_apply e₀).comp (continuous_fst.comp continuous_induced_dom))
  have hpre_eq : φ ⁻¹' S₀ = (H : Set G) := by
    ext g; change QuotientGroup.mk (g * 1) = QuotientGroup.mk 1 ↔ g ∈ H
    rw [mul_one, QuotientGroup.eq, mul_one, Subgroup.inv_mem_iff]
  exact hpre_eq ▸ @Continuous.isOpen_preimage _ _ (tauTopology X x₀)
    (permGroupTopology D).toTopologicalSpace φ htau_perm S₀ hS₀_open

end TauFundamentalGroup

/-! ### Section 3 counterparts for `π₁^τ(X, x₀)` -/

section TauCounterparts
variable {X : Type*} [TopologicalSpace X]

/-- Canonical group isomorphism `(TauFundamentalGroup X x₀ ⧸ toTauSubgroup H) ≃*
(WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H)` for a normal subgroup `H`. -/
@[expose] def tauQuotientMulEquivWhiskerQuotient (x₀ : X)
    (H : Subgroup (FundamentalGroup X x₀)) [H.Normal] :
    (TauFundamentalGroup X x₀ ⧸ toTauSubgroup H) ≃*
      (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
  QuotientGroup.congr (toTauSubgroup H) (toWhiskerSubgroup H) (ofTau.trans toWhiskerGroup) (by
    ext g; simp only [Subgroup.mem_map, mem_toTauSubgroup_iff, mem_toWhiskerSubgroup_iff]
    exact ⟨fun ⟨a, ha, hag⟩ ↦ by
      have hag' : toWhiskerGroup (ofTau a) = g := hag; simpa [← hag'] using ha,
      fun hg ↦ ⟨toTau (ofWhiskerGroup g), by simpa using hg, by simp⟩⟩)
/-- Canonical equivalence `(TauFundamentalGroup X x₀ ⧸ toTauSubgroup H) ≃
(WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H)` for any subgroup `H`. -/
@[expose] def tauQuotientEquivWhiskerQuotient (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) :
    (TauFundamentalGroup X x₀ ⧸ toTauSubgroup H) ≃
      (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
  Quotient.congr (ofTau.toEquiv.trans toWhiskerGroup.toEquiv) fun a b ↦ by
    rw [QuotientGroup.leftRel_apply, QuotientGroup.leftRel_apply, mem_toTauSubgroup_iff,
      mem_toWhiskerSubgroup_iff, map_mul, map_inv]; rfl

/-- In a locally path-connected space `X` with a normal subgroup `H ≤ FundamentalGroup X x₀`, `X` is
`H`-SLT at `x₀` if and only if the canonical map
`TauFundamentalGroup X x₀ ⧸ toTauSubgroup H ≃ WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H`
is a homeomorphism. -/
theorem isHSLTAt_iff_isHomeomorph_tauQuotientEquivWhiskerQuotient
    [LocallyPathConnectedSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] :
    IsHSLTAt x₀ H ↔ IsHomeomorph (tauQuotientEquivWhiskerQuotient x₀ H) := by
  refine ⟨fun hSLT ↦ ?_, fun hhom ↦ ?_⟩
  · have hsymm : Continuous (tauQuotientEquivWhiskerQuotient x₀ H).symm := by
      rw [(QuotientGroup.isQuotientMap_mk (toWhiskerSubgroup H)).continuous_iff]
      have hb : Continuous (fun g : WhiskerFundamentalGroup X x₀ ↦ toTau (ofWhiskerGroup g)) := by
        let _ := tauTopology X x₀; refine continuous_def.mpr fun s hs ↦ ?_
        rcases isOpen_induced_iff.mp hs with ⟨t, ht, rfl⟩
        simpa [preimage_preimage, ← isOpen_whiskerGroupTopology_iff] using
          whiskerGroupTopology_le_tauTopology X x₀ t ht
      exact QuotientGroup.continuous_mk.comp hb
    refine ⟨?_, IsOpenMap.of_inverse hsymm (tauQuotientEquivWhiskerQuotient x₀ H).right_inv
      (tauQuotientEquivWhiskerQuotient x₀ H).left_inv,
      (tauQuotientEquivWhiskerQuotient x₀ H).bijective⟩
    let tQ : GroupTopology (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) :=
      ⟨inferInstance, isTopologicalGroup_whiskerQuotient_of_isHSLTAt hSLT⟩
    let ψ := (QuotientGroup.mk' (toWhiskerSubgroup H)).comp (toWhiskerGroup (x₀ := x₀)).toMonoidHom
    have hψ_tau := continuous_of_coinduced ofQTop tQ ψ
      ((isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient.mp hSLT).continuous.comp
        QuotientGroup.continuous_mk)
    have _ : Continuous (ψ ∘ ofTau) := continuous_def.mpr fun s hs ↦
      ⟨ψ ⁻¹' s, @Continuous.isOpen_preimage _ _ (tauTopology X x₀) _ ψ hψ_tau s hs, rfl⟩
    rwa [(QuotientGroup.isQuotientMap_mk (toTauSubgroup H)).continuous_iff]
  · refine isHSLTAt_iff_isHomeomorph_qtopQuotientEquivWhiskerQuotient.mpr ?_
    let qMap : QTopFundamentalGroup X x₀ ⧸ toQTopSubgroup H →
        TauFundamentalGroup X x₀ ⧸ toTauSubgroup H :=
      Quotient.map' (fun g ↦ toTau (ofQTop g)) fun a b hab ↦ by
        rw [QuotientGroup.leftRel_apply] at hab ⊢
        rw [mem_toTauSubgroup_iff, map_mul, map_inv]; simpa [mem_toQTopSubgroup_iff] using hab
    have hqt_base : Continuous (fun g : QTopFundamentalGroup X x₀ ↦ toTau (ofQTop g)) := by
      let _ := tauTopology X x₀; rw [(isQuotientMap_toQTop_comp_loop x₀).continuous_iff]
      refine continuous_def.mpr fun s hs ↦ ?_; rcases isOpen_induced_iff.mp hs with ⟨t, ht, rfl⟩
      simpa [preimage_preimage, Function.comp_def, ← isOpen_qtopTopology_iff] using
        qtopTopology_le_tauTopology X x₀ t ht
    have hcont : Continuous (qtopQuotientEquivWhiskerQuotient x₀ H) := by
      have hcomp : (qtopQuotientEquivWhiskerQuotient x₀ H : _ → _) =
          (tauQuotientEquivWhiskerQuotient x₀ H) ∘ qMap := by
        funext q; induction q using Quotient.inductionOn'
        change QuotientGroup.mk (toWhiskerGroup (ofQTop _)) =
          QuotientGroup.mk (toWhiskerGroup (ofTau (toTau (ofQTop _)))); rw [ofTau_toTau]
      rw [hcomp]; exact hhom.continuous.comp
        ((QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr
          (QuotientGroup.continuous_mk.comp hqt_base))
    have hsymm : Continuous (qtopQuotientEquivWhiskerQuotient x₀ H).symm := by
      rw [(QuotientGroup.isQuotientMap_mk (toWhiskerSubgroup H)).continuous_iff]
      have hb : Continuous (fun g : WhiskerFundamentalGroup X x₀ ↦ toQTop (ofWhiskerGroup g)) := by
        let _ := qtopTopology X x₀; refine continuous_def.mpr fun s hs ↦ ?_
        rcases isOpen_induced_iff.mp hs with ⟨t, ht, rfl⟩
        simpa [preimage_preimage, ← isOpen_whiskerGroupTopology_iff] using
          whiskerGroupTopology_le_qtopTopology X x₀ t ht
      exact QuotientGroup.continuous_mk.comp hb
    exact ⟨hcont, IsOpenMap.of_inverse hsymm (qtopQuotientEquivWhiskerQuotient x₀ H).right_inv
      (qtopQuotientEquivWhiskerQuotient x₀ H).left_inv,
      (qtopQuotientEquivWhiskerQuotient x₀ H).bijective⟩

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is locally path-connected and
`H`-SLT at `x₀`, then any right `H`-saturated subset `U ⊆ FundamentalGroup X x₀` is open in
`whiskerGroupTopology X x₀` if and only if it is open in `tauTopology X x₀`. -/
theorem isOpen_whisker_iff_isOpen_tau_of_mul_subset [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H)
    {U : Set (FundamentalGroup X x₀)} (hU_sat : ∀ h ∈ H, ∀ u ∈ U, u * h ∈ U) :
    IsOpen[whiskerGroupTopology X x₀] U ↔ IsOpen[tauTopology X x₀] U := by
  refine ⟨fun hU_wh ↦ ?_, fun hU_tau ↦ whiskerGroupTopology_le_tauTopology X x₀ U hU_tau⟩
  let π_wh : WhiskerFundamentalGroup X x₀ → (_ ⧸ toWhiskerSubgroup H) := QuotientGroup.mk
  let π_tau : TauFundamentalGroup X x₀ → (_ ⧸ toTauSubgroup H) := QuotientGroup.mk
  let V := π_wh '' (ofWhiskerGroup ⁻¹' U)
  have hpre_wh : π_wh ⁻¹' V = ofWhiskerGroup ⁻¹' U := by
    ext g; simp only [mem_preimage, mem_image, V]
    refine ⟨fun ⟨k, hkU, hmk⟩ ↦ ?_, fun hgU ↦ ⟨g, hgU, rfl⟩⟩
    have hrel := QuotientGroup.leftRel_apply.mp (Quotient.exact' hmk)
    rw [mem_toWhiskerSubgroup_iff, map_mul, map_inv] at hrel
    simpa [mul_assoc] using hU_sat _ hrel _ hkU
  have hV_open : IsOpen V := by
    let _ := isTopologicalGroup_whiskerQuotient_of_isHSLTAt hSLT
    rw [← (QuotientGroup.isQuotientMap_mk (toWhiskerSubgroup H)).isOpen_preimage, hpre_wh]
    exact isOpen_whiskerGroupTopology_iff.mp hU_wh
  rw [isOpen_tauTopology_iff]
  have h_eq : ofTau ⁻¹' U = (tauQuotientEquivWhiskerQuotient x₀ H ∘ π_tau) ⁻¹' V := by
    ext g; change ofTau g ∈ U ↔ toWhiskerGroup (ofTau g) ∈ π_wh ⁻¹' V
    rw [hpre_wh, mem_preimage, ofWhiskerGroup_toWhiskerGroup]
  rw [h_eq]; exact ((isHSLTAt_iff_isHomeomorph_tauQuotientEquivWhiskerQuotient.mp
    hSLT).continuous.isOpen_preimage V hV_open).preimage QuotientGroup.continuous_mk
/-- In a locally path-connected space `X` that is SLT at `x₀`, `whiskerGroupTopology X x₀` and
`tauTopology X x₀` coincide on `FundamentalGroup X x₀`. -/
theorem whiskerGroupTopology_eq_tauTopology_of_isSLTAt [LocallyPathConnectedSpace X] {x₀ : X}
    (hSLT : IsSLTAt x₀) : whiskerGroupTopology X x₀ = tauTopology X x₀ :=
  TopologicalSpace.ext_iff.mpr fun _ ↦
    isOpen_whisker_iff_isOpen_tau_of_mul_subset (isSLTAt_iff_isHSLTAt_bot.mp hSLT)
      fun _ hh _ hu ↦ by rwa [Subgroup.mem_bot.mp hh, mul_one]
/-- In a locally path-connected, semilocally simply connected space `X`, `whiskerGroupTopology X x₀`
and `tauTopology X x₀` coincide. -/
theorem whiskerGroupTopology_eq_tauTopology_of_semilocallySimplyConnectedSpace
    [LocallyPathConnectedSpace X] [TauCeti.SemilocallySimplyConnectedSpace X] (x₀ : X) :
    whiskerGroupTopology X x₀ = tauTopology X x₀ :=
  whiskerGroupTopology_eq_tauTopology_of_isSLTAt (isSLTAt_of_semilocallySimplyConnectedSpace x₀)
/-- If `H` is an open subgroup of `π₁^τ(X, x₀)`, then `X` is an `H`-SLT space. -/
theorem isHSLTSpace_of_isOpen_tau {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hH : IsOpen[tauTopology X x₀] (H : Set (FundamentalGroup X x₀))) : IsHSLTSpace x₀ H :=
  isHSLTSpace_of_isOpen_qtop (qtopTopology_le_tauTopology X x₀ _ hH)
/-- In a locally path-connected space `X` that is `H`-SLT at `x₀` for a (not necessarily normal)
subgroup `H ≤ FundamentalGroup X x₀`, `H` is open in `whiskerGroupTopology X x₀` if and only if
`H` is open in `tauTopology X x₀`. -/
theorem isOpen_whisker_iff_isOpen_tau_of_isHSLTAt [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hSLT : IsHSLTAt x₀ H) :
    IsOpen[whiskerGroupTopology X x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsOpen[tauTopology X x₀] (H : Set (FundamentalGroup X x₀)) :=
  (isOpen_whisker_iff_isOpen_qtop_of_isHSLTAt hSLT).trans
    isOpen_tauTopology_iff_isOpen_qtopTopology_of_subgroup.symm
/-- If `H ≤ K ≤ FundamentalGroup X x₀` and the locally path-connected space `X` is `H`-SLT at
`x₀`, then `K` is open in `whiskerGroupTopology X x₀` if and only if `K` is open in
`tauTopology X x₀`. -/
theorem isOpen_overgroup_whisker_iff_isOpen_overgroup_tau [LocallyPathConnectedSpace X] {x₀ : X}
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) (hSLT : IsHSLTAt x₀ H) :
    IsOpen[whiskerGroupTopology X x₀] (K : Set (FundamentalGroup X x₀)) ↔
      IsOpen[tauTopology X x₀] (K : Set (FundamentalGroup X x₀)) :=
  isOpen_whisker_iff_isOpen_tau_of_isHSLTAt (hSLT.mono hHK)
/-- In a locally path-connected semilocally small-generated space `X`, Virk's small-generated
subgroup `smallGeneratedSubgroup X x₀` is an open subgroup in `tauTopology X x₀`. -/
theorem isOpen_tau_smallGeneratedSubgroup [LocallyPathConnectedSpace X]
    (hX : IsSemilocallySmallGenerated X) (x₀ : X) :
    IsOpen[tauTopology X x₀] (smallGeneratedSubgroup X x₀ : Set (FundamentalGroup X x₀)) :=
  isOpen_tauTopology_iff_isOpen_qtopTopology_of_subgroup.mpr
    (isOpen_qtop_smallGeneratedSubgroup hX x₀)

end TauCounterparts

end Papers.arxiv_1704_07408
