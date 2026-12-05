module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_1704_07408.PathLifting
public import TauCeti.AlgebraicTopology.UniversalCover.Circle.FundamentalGroup
public import TauCeti.Topology.WedgeSum
import TauCeti.Analysis.Convex.SimplyConnected
import TauCeti.Topology.Circle.Punctured

/-!
# Small-Generated Subgroups and the Harmonic Archipelago

This module establishes the small-loop-transfer hierarchy for semilocally simply connected spaces,
top subgroups, and open subgroups of `π₁^qtop(X, x₀)` (Proposition 3.4), formalizes Virk's small
loop subgroup (`smallLoopSubgroup`) and small-generated subgroup (`smallGeneratedSubgroup`)
together with openness of `smallGeneratedSubgroup` in `qtopTopology` for locally path-connected
semilocally small-generated spaces, and constructs the three-dimensional Harmonic Archipelago
(`HarmonicArchipelago ⊆ EuclideanSpace ℝ (Fin 3)`) as a path-connected, locally path-connected
space that is semilocally simply connected away from `haBasepoint`, under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_07408.isSLTAt_of_semilocallySimplyConnectedSpace`,
  `Papers.arxiv_1704_07408.isSLTSpace_of_semilocallySimplyConnectedSpace`,
  `Papers.arxiv_1704_07408.isHSLTSpace_top`, and
  `Papers.arxiv_1704_07408.isHSLTSpace_of_isOpen_qtop`.
* `Papers.arxiv_1704_07408.smallLoopSubgroup`,
  `Papers.arxiv_1704_07408.smallGeneratedSubgroup`,
  `Papers.arxiv_1704_07408.instNormalSmallGeneratedSubgroup`,
  `Papers.arxiv_1704_07408.IsSemilocallySmallGenerated`, and
  `Papers.arxiv_1704_07408.isOpen_qtop_smallGeneratedSubgroup`.
* `Papers.arxiv_1704_07408.HarmonicArchipelago`, `Papers.arxiv_1704_07408.haBasepoint`,
  `Papers.arxiv_1704_07408.semilocallySimplyConnectedAt_of_ne_haBasepoint`,
  `Papers.arxiv_1704_07408.instLocallyPathConnectedSpaceHarmonicArchipelago`, and
  `Papers.arxiv_1704_07408.instPathConnectedSpaceHarmonicArchipelago`.

## Source correspondence

* Section 3 (`main.tex`, lines 608–610): Proposition 3.4 (`isHSLTSpace_of_isOpen_qtop`).
* Section 3 (`main.tex`, line 682): hierarchy from semilocally simply connected spaces to SLT and
  `H`-SLT spaces, and `π₁(X, x₀)`-SLT spaces.
* Section 2 (line 384) and Section 3 (lines 684–686): Virk's small-generated subgroup
  `π₁^sg(X, x₀)` and construction of the Harmonic Archipelago (`HarmonicArchipelago`).
-/

public section
noncomputable section

open scoped unitInterval BigOperators
open Set Filter Topology

namespace Papers.arxiv_1704_07408

/-! ### Hierarchy of semilocally simply connected, SLT, and `H`-SLT spaces -/

section Hierarchy
variable {X : Type*} [TopologicalSpace X]

private lemma conj_nullhomotopic {x₀ x : X} (α : Path x₀ x) {β : Path x x}
    (hβ : β.Homotopic (Path.refl x)) :
    ((α.trans β).trans α.symm).Homotopic (Path.refl x₀) :=
  ((Path.Homotopic.trans_right_of_nullhomotopic hβ).hcomp (.refl α.symm)).trans
    (Path.Homotopic.trans_symm α)

/-- Every semilocally simply connected space satisfies the small loop transfer property at each
basepoint `x₀`. -/
theorem isSLTAt_of_semilocallySimplyConnectedSpace [TauCeti.SemilocallySimplyConnectedSpace X]
    (x₀ : X) : IsSLTAt x₀ := by
  rw [isSLTAt_def]
  intro x α U hU
  obtain ⟨V, hV, hloops⟩ := semilocallySimplyConnectedAt_def.mp
    (TauCeti.SemilocallySimplyConnectedSpace.semilocallySimplyConnectedAt x)
  exact ⟨V, hV, fun β hβV ↦ ⟨Path.refl x₀,
    by rintro _ ⟨_, rfl⟩; exact mem_of_mem_nhds hU, conj_nullhomotopic α (hloops β hβV)⟩⟩

/-- Every semilocally simply connected space is a small loop transfer (SLT) space. -/
theorem isSLTSpace_of_semilocallySimplyConnectedSpace
    [TauCeti.SemilocallySimplyConnectedSpace X] : IsSLTSpace X := by
  rw [isSLTSpace_def]
  exact fun x₀ ↦ isSLTAt_of_semilocallySimplyConnectedSpace x₀

/-- Every topological space is a `⊤`-SLT space with respect to the full fundamental group at
`x₀`. -/
theorem isHSLTSpace_top (x₀ : X) :
    IsHSLTSpace x₀ (⊤ : Subgroup (FundamentalGroup X x₀)) := by
  rw [isHSLTSpace_def]
  intro x μ; rw [conjSubgroup_top]; exact isHSLTAt_top x

private lemma continuous_conjLoop {x₀ y : X} (η : Path x₀ y) :
    Continuous (fun β : Path y y ↦ (η.trans β).trans η.symm) := by
  fun_prop

/-- If `H` is an open subgroup of `π₁^qtop(X, x₀)`, then `X` is an `H`-SLT space. -/
theorem isHSLTSpace_of_isOpen_qtop {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hH : IsOpen[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀))) :
    IsHSLTSpace x₀ H := by
  rw [isHSLTSpace_def]
  intro x μ
  rw [isHSLTAt_def]
  intro y α U _ hxU
  let η : Path x₀ y := μ.trans α
  have hopen_loops : IsOpen (loopToFundamentalGroup ⁻¹' (H : Set (FundamentalGroup X x₀))) :=
    isOpen_qtopTopology_iff.mp hH
  have hpre : IsOpen ((fun β : Path y y ↦ (η.trans β).trans η.symm) ⁻¹'
      (loopToFundamentalGroup ⁻¹' (H : Set (FundamentalGroup X x₀)))) :=
    hopen_loops.preimage (continuous_conjLoop η)
  have hrefl_mem : Path.refl y ∈ (fun β : Path y y ↦ (η.trans β).trans η.symm) ⁻¹'
      (loopToFundamentalGroup ⁻¹' (H : Set (FundamentalGroup X x₀))) := by
    change loopToFundamentalGroup ((η.trans (Path.refl y)).trans η.symm) ∈ H
    rw [loopToFundamentalGroup_eq_of_homotopic (conj_nullhomotopic η (.refl _)),
      loopToFundamentalGroup_refl]
    exact H.one_mem
  obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hpre
  have hconst_mem : (Path.refl y).toContinuousMap ∈ W := by
    have : Path.refl y ∈ ContinuousMap.ofClass ⁻¹' W := by rwa [hW_eq]
    exact this
  obtain ⟨S, hS_fin, hS, hSW⟩ := ContinuousMap.mem_nhds_iff.mp (hW_open.mem_nhds hconst_mem)
  let V : Set X := ⋂ KU ∈ S, ⋂ (_ : KU.1.Nonempty), KU.2
  have hV_open : IsOpen V :=
    hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦ (hS KU.1 KU.2 hKU).2.1
  have hyV : y ∈ V := by
    simp only [V, mem_iInter]; intro KU hKU ⟨t, ht⟩
    exact (hS KU.1 KU.2 hKU).2.2 ht
  refine ⟨V, hV_open, hyV, fun β hβV ↦ ⟨Path.refl x, by rintro _ ⟨_, rfl⟩; exact hxU, ?_⟩⟩
  have hβW : β.toContinuousMap ∈ W := hSW fun K O hKO t ht ↦ by
    have hV_sub : V ⊆ O := (biInter_subset_of_mem hKO).trans (iInter_subset _ ⟨t, ht⟩)
    exact hV_sub (hβV (mem_range_self t))
  have hβ_mem : loopToFundamentalGroup ((η.trans β).trans η.symm) ∈ H := by
    have : β ∈ ContinuousMap.ofClass ⁻¹' W := hβW
    rwa [hW_eq] at this
  rw [mkWhiskerPath_eq_iff, loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul,
    loopToFundamentalGroup_mem_conjSubgroup_iff]
  have h_assoc : loopToFundamentalGroup ((μ.trans ((α.trans β).trans α.symm)).trans μ.symm) =
      loopToFundamentalGroup ((η.trans β).trans η.symm) := by
    ext; simp [η, loopToFundamentalGroup_def, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
  rwa [h_assoc]

end Hierarchy

/-! ### Virk's small loop subgroup and small-generated subgroup -/

section SmallGenerated
variable {X : Type*} [TopologicalSpace X]

variable (X) in
/-- Virk's subgroup of small loops at `y : X`: fundamental-group classes representable inside every
neighborhood `V ∈ 𝓝 y`. -/
def smallLoopSubgroup (y : X) : Subgroup (FundamentalGroup X y) where
  carrier := {g | ∀ V ∈ 𝓝 y, ∃ γ : Path y y, range γ ⊆ V ∧ loopToFundamentalGroup γ = g}
  one_mem' _ hV := ⟨Path.refl y, by rintro _ ⟨_, rfl⟩; exact mem_of_mem_nhds hV,
    loopToFundamentalGroup_refl y⟩
  mul_mem' {a b} ha hb V hV := by
    obtain ⟨γ₂, hγ₂V, rfl⟩ := ha V hV
    obtain ⟨γ₁, hγ₁V, rfl⟩ := hb V hV
    exact ⟨γ₁.trans γ₂, (Path.trans_range _ _).subset.trans (union_subset hγ₁V hγ₂V),
      loopToFundamentalGroup_trans γ₁ γ₂⟩
  inv_mem' {a} ha V hV := by
    obtain ⟨γ, hγV, rfl⟩ := ha V hV
    exact ⟨γ.symm, by rw [Path.symm_range]; exact hγV, loopToFundamentalGroup_symm γ⟩

/-- Unfolded membership characterization of `smallLoopSubgroup X y`. -/
theorem smallLoopSubgroup_def (y : X) (g : FundamentalGroup X y) :
    g ∈ smallLoopSubgroup X y ↔
      ∀ V ∈ 𝓝 y, ∃ γ : Path y y, range γ ⊆ V ∧ loopToFundamentalGroup γ = g := by rfl

@[simp, grind =]
theorem mem_smallLoopSubgroup_iff {y : X} {g : FundamentalGroup X y} :
    g ∈ smallLoopSubgroup X y ↔
      ∀ V ∈ 𝓝 y, ∃ γ : Path y y, range γ ⊆ V ∧ loopToFundamentalGroup γ = g := by rfl

variable (X) in
/-- Virk's small-generated subgroup `π₁^sg(X, x₀) ≤ π₁(X, x₀)`, generated by all conjugates of
small loop subgroups `smallLoopSubgroup X y` along paths `α : Path x₀ y`. -/
def smallGeneratedSubgroup (x₀ : X) : Subgroup (FundamentalGroup X x₀) :=
  Subgroup.closure
    {g : FundamentalGroup X x₀ | ∃ (y : X) (α : Path x₀ y) (h : FundamentalGroup X y),
      h ∈ smallLoopSubgroup X y ∧ g = (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm h}

/-- Defining closure presentation of `smallGeneratedSubgroup X x₀`. -/
theorem smallGeneratedSubgroup_def (x₀ : X) :
    smallGeneratedSubgroup X x₀ =
      Subgroup.closure
        {g : FundamentalGroup X x₀ | ∃ (y : X) (α : Path x₀ y) (h : FundamentalGroup X y),
          h ∈ smallLoopSubgroup X y ∧
            g = (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm h} := by rfl

/-- Every element of `smallLoopSubgroup X x₀` lies in `smallGeneratedSubgroup X x₀`. -/
theorem smallLoopSubgroup_le_smallGeneratedSubgroup (x₀ : X) :
    smallLoopSubgroup X x₀ ≤ smallGeneratedSubgroup X x₀ := by
  intro g hg
  refine Subgroup.subset_closure ⟨x₀, Path.refl x₀, g, hg, ?_⟩
  obtain ⟨γ, rfl⟩ := surjective_loopToFundamentalGroup x₀ g
  rw [fundamentalGroupMulEquivOfPath_symm_loop]
  ext; simp [loopToFundamentalGroup_def]

/-- `smallGeneratedSubgroup X x₀` is a normal subgroup of `FundamentalGroup X x₀`. -/
instance instNormalSmallGeneratedSubgroup (x₀ : X) : (smallGeneratedSubgroup X x₀).Normal := by
  refine ⟨fun n hn g ↦ ?_⟩
  have hle : smallGeneratedSubgroup X x₀ ≤
      (smallGeneratedSubgroup X x₀).comap (MulAut.conj g).toMonoidHom := by
    rw [smallGeneratedSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨y, α, h, hh, rfl⟩
    obtain ⟨μ, rfl⟩ := surjective_loopToFundamentalGroup x₀ g
    obtain ⟨ω, rfl⟩ := surjective_loopToFundamentalGroup y h
    change loopToFundamentalGroup μ *
        (FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (loopToFundamentalGroup ω) *
        (loopToFundamentalGroup μ)⁻¹ ∈ smallGeneratedSubgroup X x₀
    refine Subgroup.subset_closure ⟨y, μ.symm.trans α, loopToFundamentalGroup ω, hh, ?_⟩
    rw [fundamentalGroupMulEquivOfPath_symm_loop, fundamentalGroupMulEquivOfPath_symm_loop]
    have hmul : loopToFundamentalGroup μ * loopToFundamentalGroup ((α.trans ω).trans α.symm) *
        (loopToFundamentalGroup μ)⁻¹ =
        loopToFundamentalGroup ((μ.symm.trans ((α.trans ω).trans α.symm)).trans μ) := by
      rw [loopToFundamentalGroup_trans, loopToFundamentalGroup_trans, loopToFundamentalGroup_symm,
        mul_assoc]
    rw [hmul]; ext
    simp [loopToFundamentalGroup_def, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
  exact hle hn

/-- Basepoint-change transport preserves `smallGeneratedSubgroup`. -/
theorem fundamentalGroupMulEquivOfPath_symm_mem_smallGeneratedSubgroup {x₀ x : X}
    (μ : Path x₀ x) {g : FundamentalGroup X x} (hg : g ∈ smallGeneratedSubgroup X x) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).symm g ∈ smallGeneratedSubgroup X x₀ := by
  have hle : smallGeneratedSubgroup X x ≤ (smallGeneratedSubgroup X x₀).comap
      (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).symm.toMonoidHom := by
    rw [smallGeneratedSubgroup_def, Subgroup.closure_le]
    rintro _ ⟨y, α, h, hh, rfl⟩
    obtain ⟨ω, rfl⟩ := surjective_loopToFundamentalGroup y h
    refine Subgroup.subset_closure ⟨y, μ.trans α, loopToFundamentalGroup ω, hh, ?_⟩
    change (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).symm
        ((FundamentalGroup.fundamentalGroupMulEquivOfPath α).symm (loopToFundamentalGroup ω)) = _
    rw [fundamentalGroupMulEquivOfPath_symm_loop, fundamentalGroupMulEquivOfPath_symm_loop,
      fundamentalGroupMulEquivOfPath_symm_loop]
    ext; simp [loopToFundamentalGroup_def, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
  exact hle hg

/-- Any continuous map into a semilocally simply connected space kills `smallGeneratedSubgroup`. -/
theorem smallGeneratedSubgroup_le_ker_mapOfEq {Y : Type*} [TopologicalSpace Y]
    (hY : ∀ y : Y, SemilocallySimplyConnectedAt y) {x₀ : X} {y₀ : Y} (f : C(X, Y))
    (hf : f x₀ = y₀) :
    smallGeneratedSubgroup X x₀ ≤ (FundamentalGroup.mapOfEq f hf).ker := by
  rw [smallGeneratedSubgroup_def, Subgroup.closure_le]
  rintro _ ⟨y, α, h, hh, rfl⟩
  obtain ⟨V, hV, hV_null⟩ := semilocallySimplyConnectedAt_def.mp (hY (f y))
  obtain ⟨ω, hωV, rfl⟩ := mem_smallLoopSubgroup_iff.mp hh (f ⁻¹' V)
    (f.continuous.continuousAt.preimage_mem_nhds hV)
  rw [fundamentalGroupMulEquivOfPath_symm_loop]
  change FundamentalGroup.mapOfEq f hf (loopToFundamentalGroup ((α.trans ω).trans α.symm)) = 1
  rw [loopToFundamentalGroup_def, FundamentalGroup.mapOfEq_fromPath_eq_one_iff]
  have hmap : (((α.trans ω).trans α.symm).map f.continuous) =
      ((α.map f.continuous).trans (ω.map f.continuous)).trans (α.map f.continuous).symm := by
    ext t; simp [Path.trans_apply]
  rw [hmap]
  exact conj_nullhomotopic (α.map f.continuous) (hV_null (ω.map f.continuous)
    (by rintro _ ⟨t, rfl⟩; exact hωV (mem_range_self t)))

/-- Pushforward of `smallLoopSubgroup` along a continuous map `f : C(X, Y)`. -/
theorem mapOfEq_mem_smallLoopSubgroup {Y : Type*} [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    (f : C(X, Y)) (hf : f x₀ = y₀) {g : FundamentalGroup X x₀} (hg : g ∈ smallLoopSubgroup X x₀) :
    FundamentalGroup.mapOfEq f hf g ∈ smallLoopSubgroup Y y₀ := by
  subst hf; rw [FundamentalGroup.mapOfEq_rfl, mem_smallLoopSubgroup_iff]
  intro V hV
  obtain ⟨γ, hγV, rfl⟩ := mem_smallLoopSubgroup_iff.mp hg (f ⁻¹' V)
    (f.continuous.continuousAt.preimage_mem_nhds hV)
  refine ⟨γ.map f.continuous, ?_, ?_⟩
  · rintro _ ⟨t, rfl⟩; exact hγV (mem_range_self t)
  · rw [loopToFundamentalGroup_def, ← TauCeti.FundamentalGroup.map_fromPath f x₀ γ,
      loopToFundamentalGroup_def]

variable (X) in
/-- A topological space `X` is semilocally small-generated (Torabi–Pakdaman–Mashayekhy 2015) if
every point `x : X` has an open neighborhood `U` whose based loops at `x` represent elements of
`smallGeneratedSubgroup X x`. -/
def IsSemilocallySmallGenerated : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∀ β : Path x x, range β ⊆ U → loopToFundamentalGroup β ∈ smallGeneratedSubgroup X x

/-- Unfolded definition of `IsSemilocallySmallGenerated`. -/
theorem isSemilocallySmallGenerated_def :
    IsSemilocallySmallGenerated X ↔
      ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
        ∀ β : Path x x, range β ⊆ U → loopToFundamentalGroup β ∈ smallGeneratedSubgroup X x := by
  rfl

/-- In a locally path-connected semilocally small-generated space, `smallGeneratedSubgroup X x₀` is
an open subgroup of `qtopTopology X x₀`. -/
theorem isOpen_qtop_smallGeneratedSubgroup [LocallyPathConnectedSpace X]
    (hX : IsSemilocallySmallGenerated X) (x₀ : X) :
    IsOpen[qtopTopology X x₀] (smallGeneratedSubgroup X x₀ : Set (FundamentalGroup X x₀)) := by
  rw [isOpen_qtopTopology_iff, isOpen_iff_forall_mem_open]
  intro γ₀ hγ₀
  let P : Set X → Prop := fun W ↦ ∀ ⦃z : X⦄ (α : Path x₀ z) (β : Path z z),
    z ∈ W → range β ⊆ W →
      loopToFundamentalGroup ((α.trans β).trans α.symm) ∈ smallGeneratedSubgroup X x₀
  have hcover : ∀ z ∈ range γ₀, ∃ W : Set X, IsOpen W ∧ z ∈ W ∧ P W := by
    intro x _
    obtain ⟨U, hU_open, hxU, hU_sg⟩ := hX x
    refine ⟨pathComponentIn U x, hU_open.pathComponentIn x, mem_pathComponentIn_self hxU, ?_⟩
    intro z α β hzW hβW
    obtain ⟨c, hc⟩ : JoinedIn U x z := hzW
    have hcU : range c ⊆ U := range_subset_iff.mpr hc
    have hδ : loopToFundamentalGroup ((c.trans β).trans c.symm) ∈ smallGeneratedSubgroup X x := by
      refine hU_sg _ ?_
      simp only [Path.trans_range, Path.symm_range]
      exact union_subset (union_subset hcU (hβW.trans pathComponentIn_subset)) hcU
    have htr := fundamentalGroupMulEquivOfPath_symm_mem_smallGeneratedSubgroup (α.trans c.symm) hδ
    rw [fundamentalGroupMulEquivOfPath_symm_loop] at htr
    have hhom : (((α.trans c.symm).trans ((c.trans β).trans c.symm)).trans
        (α.trans c.symm).symm).Homotopic ((α.trans β).trans α.symm) := by
      apply Path.Homotopic.Quotient.exact
      simp only [Path.trans_symm, Path.symm_symm, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_symm]
      calc (((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk c).symm).trans
                (((Path.Homotopic.Quotient.mk c).trans (Path.Homotopic.Quotient.mk β)).trans
                  (Path.Homotopic.Quotient.mk c).symm)).trans
              ((Path.Homotopic.Quotient.mk c).trans (Path.Homotopic.Quotient.mk α).symm)
          = ((((Path.Homotopic.Quotient.mk α).trans
                ((Path.Homotopic.Quotient.mk c).symm.trans (Path.Homotopic.Quotient.mk c))).trans
                ((Path.Homotopic.Quotient.mk β).trans
                  ((Path.Homotopic.Quotient.mk c).symm.trans (Path.Homotopic.Quotient.mk c)))).trans
              (Path.Homotopic.Quotient.mk α).symm) := by
            simp only [Path.Homotopic.Quotient.trans_assoc]
        _ = ((Path.Homotopic.Quotient.mk α).trans (Path.Homotopic.Quotient.mk β)).trans
              (Path.Homotopic.Quotient.mk α).symm := by
            simp only [Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.trans_refl]
    rwa [loopToFundamentalGroup_eq_of_homotopic hhom] at htr
  obtain ⟨n, part, h_seg⟩ := γ₀.exists_partition_with_property P hcover
  choose U hU_open hU_P hU_mapsTo using h_seg
  obtain ⟨V, hV_open, hV_conn, hγ₀V, hV_castSucc, hV_succ⟩ :=
    unitInterval.exists_vertex_family part.mono hU_open hU_mapsTo
  let Ω : Set (Path x₀ x₀) := {γ | (∀ i : Fin n,
    MapsTo γ (Icc (part.t i.castSucc) (part.t i.succ)) (U i)) ∧ ∀ j, γ (part.t j) ∈ V j}
  have hΩ_open : IsOpen Ω := by
    have h := (part.isOpen_setOf_mapsTo_Icc_and_mem hU_open hV_open).preimage
      (continuous_induced_dom : Continuous (Path.toContinuousMap : Path x₀ x₀ → C(I, X)))
    simpa only [Ω, preimage_ofPred_eq, Path.coe_toContinuousMap] using h
  refine ⟨Ω, fun γ ⟨hγ_mapsTo, hγV⟩ ↦ ?_, hΩ_open, hU_mapsTo, hγ₀V⟩
  cases n with
  | zero => exact isEmptyElim part
  | succ m =>
    classical
    let ρ : ∀ j : Fin (m + 2), Path (γ₀ (part.t j)) (γ (part.t j)) := fun j ↦
      if h0 : j = 0 then
        (Path.refl x₀).cast (by rw [h0, part.t_zero, γ₀.source])
          (by rw [h0, part.t_zero, γ.source])
      else if h1 : j = Fin.last (m + 1) then
        (Path.refl x₀).cast (by rw [h1, part.t_last, γ₀.target])
          (by rw [h1, part.t_last, γ.target])
      else ((hV_conn j).joinedIn _ (hγ₀V j) _ (hγV j)).somePath
    have hρV : ∀ j : Fin (m + 2), range (ρ j) ⊆ V j := by
      intro j; dsimp only [ρ]; split_ifs with h0 h1
      · rintro _ ⟨_, rfl⟩; simpa [h0, part.t_zero] using hγ₀V 0
      · rintro _ ⟨_, rfl⟩; simpa [h1, part.t_last] using hγ₀V (Fin.last (m + 1))
      · exact range_subset_iff.mpr ((hV_conn j).joinedIn _ (hγ₀V j) _ (hγV j)).somePath_mem
    let γ_aux : Fin (m + 2) → Path x₀ x₀ := fun j ↦
      (((γ₀.subpath (part.t 0) (part.t j)).trans (ρ j)).trans
        (γ.subpath (part.t j) (part.t (Fin.last (m + 1))))).cast (by simp) (by simp)
    have h_zero : loopToFundamentalGroup (γ_aux 0) = loopToFundamentalGroup γ := by
      have hρ0 : ρ 0 = (Path.refl x₀).cast (by simp [part.t_zero]) (by simp [part.t_zero]) := by
        ext s; simp [ρ]
      have hsub0 : γ₀.subpath (part.t 0) (part.t 0) =
          (Path.refl x₀).cast (by simp [part.t_zero]) (by simp [part.t_zero]) := by
        ext s; simp [part.t_zero]
      have hsub1 : γ.subpath (part.t 0) (part.t (Fin.last (m + 1))) =
          γ.cast (by simp [part.t_zero]) (by simp [part.t_last]) := by
        ext s; simp [part.t_zero, part.t_last]
      rw [loopToFundamentalGroup_eq_of_homotopic]
      apply Path.Homotopic.Quotient.exact
      dsimp only [γ_aux]
      rw [hρ0, hsub0, hsub1]
      simp [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_refl]
    have h_last : loopToFundamentalGroup (γ_aux (Fin.last (m + 1))) =
        loopToFundamentalGroup γ₀ := by
      have hne : Fin.last (m + 1) ≠ (0 : Fin (m + 2)) := Fin.last_pos.ne'
      have hρlast : ρ (Fin.last (m + 1)) =
          (Path.refl x₀).cast (by simp [part.t_last]) (by simp [part.t_last]) := by
        ext s; simp [ρ, hne]
      have hsub0 : γ₀.subpath (part.t 0) (part.t (Fin.last (m + 1))) =
          γ₀.cast (by simp [part.t_zero]) (by simp [part.t_last]) := by
        ext s; simp [part.t_zero, part.t_last]
      have hsub1 : γ.subpath (part.t (Fin.last (m + 1))) (part.t (Fin.last (m + 1))) =
          (Path.refl x₀).cast (by simp [part.t_last]) (by simp [part.t_last]) := by
        ext s; simp [part.t_last]
      rw [loopToFundamentalGroup_eq_of_homotopic]
      apply Path.Homotopic.Quotient.exact
      dsimp only [γ_aux]
      rw [hρlast, hsub0, hsub1]
      simp [Path.Homotopic.Quotient.mk_cast, Path.Homotopic.Quotient.mk_trans,
        Path.Homotopic.Quotient.mk_refl]
    have h_step : ∀ i : Fin (m + 1),
        loopToFundamentalGroup (γ_aux i.succ) ∈ smallGeneratedSubgroup X x₀ →
        loopToFundamentalGroup (γ_aux i.castSucc) ∈ smallGeneratedSubgroup X x₀ := by
      intro i hsucc
      let α_i : Path x₀ (γ₀ (part.t i.castSucc)) :=
        (γ₀.subpath (part.t 0) (part.t i.castSucc)).cast (by simp) rfl
      let s₀ := γ₀.subpath (part.t i.castSucc) (part.t i.succ)
      let s₁ := γ.subpath (part.t i.castSucc) (part.t i.succ)
      let rect_i : Path (γ₀ (part.t i.castSucc)) (γ₀ (part.t i.castSucc)) :=
        (s₀.trans (ρ i.succ)).trans (s₁.symm.trans (ρ i.castSucc).symm)
      have hs₀U : range s₀ ⊆ U i := by
        rintro _ ⟨t, rfl⟩
        exact hU_mapsTo i ⟨Icc.le_convexComb (part.mono i.castSucc_le_succ) t,
          Icc.convexComb_le (part.mono i.castSucc_le_succ) t⟩
      have hs₁U : range s₁ ⊆ U i := by
        rintro _ ⟨t, rfl⟩
        exact hγ_mapsTo i ⟨Icc.le_convexComb (part.mono i.castSucc_le_succ) t,
          Icc.convexComb_le (part.mono i.castSucc_le_succ) t⟩
      have hrectU : range rect_i ⊆ U i := by
        simp only [rect_i, Path.trans_range, Path.symm_range]
        exact union_subset (union_subset hs₀U ((hρV i.succ).trans (hV_succ i)))
          (union_subset hs₁U ((hρV i.castSucc).trans (hV_castSucc i)))
      have hrect_mem : loopToFundamentalGroup ((α_i.trans rect_i).trans α_i.symm) ∈
          smallGeneratedSubgroup X x₀ :=
        hU_P i α_i rect_i (hV_castSucc i (hγ₀V i.castSucc)) hrectU
      have hpair : loopOfPair (γ_aux i.succ) (γ_aux i.castSucc) =
          loopToFundamentalGroup ((α_i.trans rect_i).trans α_i.symm) := by
        let tail_i : Path (γ (part.t i.succ)) x₀ :=
          (γ.subpath (part.t i.succ) (part.t (Fin.last (m + 1)))).cast rfl (by simp)
        have h_succ_hom : (γ_aux i.succ).Homotopic
            (((α_i.trans s₀).trans (ρ i.succ)).trans tail_i) := by
          apply Path.Homotopic.Quotient.exact
          simp only [γ_aux, α_i, s₀, tail_i, Path.Homotopic.Quotient.mk_cast,
            Path.Homotopic.Quotient.mk_trans,
            ← Path.Homotopic.mk_subpath_trans_mk_subpath γ₀ (part.t 0) (part.t i.castSucc)
              (part.t i.succ),
            Path.Homotopic.Quotient.trans_assoc]
          rfl
        have h_cast_hom : (γ_aux i.castSucc).Homotopic
            ((α_i.trans ((ρ i.castSucc).trans s₁)).trans tail_i) := by
          apply Path.Homotopic.Quotient.exact
          simp only [γ_aux, α_i, s₁, tail_i, Path.Homotopic.Quotient.mk_cast,
            Path.Homotopic.Quotient.mk_trans,
            ← Path.Homotopic.mk_subpath_trans_mk_subpath γ (part.t i.castSucc) (part.t i.succ)
              (part.t (Fin.last (m + 1))),
            Path.Homotopic.Quotient.trans_assoc]
          rfl
        rw [loopOfPair_eq_of_homotopic h_succ_hom h_cast_hom, loopOfPair_append_right,
          loopOfPair_def, loopToFundamentalGroup_def]
        congr 1; simp [rect_i, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]
      rw [loopOfPair_loops] at hpair
      have hmem : (loopToFundamentalGroup (γ_aux i.castSucc))⁻¹ *
          loopToFundamentalGroup (γ_aux i.succ) ∈ smallGeneratedSubgroup X x₀ :=
        hpair.symm ▸ hrect_mem
      have hinv := (smallGeneratedSubgroup X x₀).inv_mem hmem
      rw [mul_inv_rev, inv_inv] at hinv
      simpa [mul_assoc] using (smallGeneratedSubgroup X x₀).mul_mem hsucc hinv
    have hall : ∀ j : Fin (m + 2),
        loopToFundamentalGroup (γ_aux j) ∈ smallGeneratedSubgroup X x₀ :=
      Fin.reverseInduction (h_last.symm ▸ hγ₀) (fun i ih ↦ h_step i ih)
    change loopToFundamentalGroup γ ∈ smallGeneratedSubgroup X x₀
    rw [← h_zero]; exact hall 0

end SmallGenerated

/-! ### Three-dimensional Euclidean construction of the Harmonic Archipelago -/

section HarmonicArchipelago

/-- Construct a vector `(x, y, z)` in `EuclideanSpace ℝ (Fin 3)`. -/
def haVec (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, z]

@[simp] theorem haVec_zero_coord (x y z : ℝ) : haVec x y z 0 = x := by rfl
@[simp] theorem haVec_one_coord (x y z : ℝ) : haVec x y z 1 = y := by rfl
@[simp] theorem haVec_two_coord (x y z : ℝ) : haVec x y z 2 = z := by rfl

@[simp] theorem haVec_zero : haVec 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[fun_prop]
theorem continuous_haVec :
    Continuous (fun p : ℝ × ℝ × ℝ ↦ haVec p.1 p.2.1 p.2.2) := by
  change Continuous ((WithLp.toLp 2 : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) ∘
    fun p : ℝ × ℝ × ℝ ↦ ![p.1, p.2.1, p.2.2])
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact continuous_fst
  · exact continuous_fst.comp continuous_snd
  · exact continuous_snd.comp continuous_snd

theorem norm_sq_haVec (x y z : ℝ) : ‖haVec x y z‖ ^ 2 = x ^ 2 + y ^ 2 + z ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp

/-- Closed unit disk `(x - 1)² + y² ≤ 1` in `ℝ × ℝ` forming the base of the Harmonic Archipelago. -/
def haBaseDisk : Set (ℝ × ℝ) :=
  {p | (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1}

@[simp] theorem mem_haBaseDisk_iff {p : ℝ × ℝ} :
    p ∈ haBaseDisk ↔ (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 := by rfl

/-- Radius `1 / (n + 1)` of the `n`-th nested Hawaiian-earring circle in `haBaseDisk`. -/
def haRadius (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem haRadius_def (n : ℕ) : haRadius n = 1 / ((n : ℝ) + 1) := by rfl

/-- Center `(haRadius n + haRadius (n + 1), 0)` of the `n`-th archipelago bump in `haBaseDisk`. -/
def haBumpCenter (n : ℕ) : ℝ × ℝ := (haRadius n + haRadius (n + 1), 0)

theorem haBumpCenter_def (n : ℕ) : haBumpCenter n = (haRadius n + haRadius (n + 1), 0) := by rfl

@[simp] theorem haBumpCenter_fst (n : ℕ) : (haBumpCenter n).1 = haRadius n + haRadius (n + 1) := by
  rfl

@[simp] theorem haBumpCenter_snd (n : ℕ) : (haBumpCenter n).2 = 0 := by rfl

/-- Support half-width `1 / (16 * (n + 2)³)` of the `n`-th archipelago tent bump. -/
def haBumpRho (n : ℕ) : ℝ := 1 / (16 * ((n : ℝ) + 2) ^ 3)

theorem haBumpRho_def (n : ℕ) : haBumpRho n = 1 / (16 * ((n : ℝ) + 2) ^ 3) := by rfl

/-- Gap radius `(haBumpCenter N).1 - haBumpRho N` separating bumps `≤ N` from bumps `> N`. -/
def haGap (N : ℕ) : ℝ := (haBumpCenter N).1 - haBumpRho N

theorem haGap_def (N : ℕ) : haGap N = (haBumpCenter N).1 - haBumpRho N := by rfl

theorem haRadius_pos (n : ℕ) : 0 < haRadius n := by
  unfold haRadius; positivity

theorem haRadius_le_one (n : ℕ) : haRadius n ≤ 1 := by
  unfold haRadius; exact div_le_one_of_le₀ (by linarith) (by positivity)

theorem haRadius_antitone {m n : ℕ} (h : m ≤ n) : haRadius n ≤ haRadius m := by
  unfold haRadius
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  exact_mod_cast Nat.add_le_add_right h 1

theorem haBumpRho_pos (n : ℕ) : 0 < haBumpRho n := by
  unfold haBumpRho; positivity

theorem haBumpRho_antitone {m n : ℕ} (h : m ≤ n) : haBumpRho n ≤ haBumpRho m := by
  unfold haBumpRho
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  have h1 : ((m : ℝ) + 2) ≤ (n : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right h 2
  have hm : 0 ≤ (m : ℝ) + 2 := by positivity
  have hsq : ((m : ℝ) + 2) ^ 2 ≤ ((n : ℝ) + 2) ^ 2 := by nlinarith
  nlinarith

theorem four_mul_haBumpRho_lt (n : ℕ) :
    4 * haBumpRho n < haRadius n - haRadius (n + 1) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hdiff : haRadius n - haRadius (n + 1) = 1 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    unfold haRadius; push_cast; field_simp; ring
  rw [hdiff, haBumpRho]
  have hmul : 4 * (1 / (16 * ((n : ℝ) + 2) ^ 3)) = 1 / (4 * ((n : ℝ) + 2) ^ 3) := by
    field_simp; ring
  rw [hmul]
  refine one_div_lt_one_div_of_lt (by positivity) ?_
  have hsq : ((n : ℝ) + 1) * ((n : ℝ) + 2) < 4 * ((n : ℝ) + 2) ^ 3 := by
    have : 0 ≤ ((n : ℝ) + 2) ^ 2 := sq_nonneg _
    nlinarith
  exact hsq

theorem haGap_pos (N : ℕ) : 0 < haGap N := by
  unfold haGap haBumpCenter
  linarith [haRadius_pos N, haRadius_pos (N + 1), four_mul_haBumpRho_lt N, haBumpRho_pos N]

theorem haBump_step_lt_haGap (N : ℕ) :
    (haBumpCenter (N + 1)).1 + 2 * haBumpRho (N + 1) < haGap N := by
  unfold haGap haBumpCenter
  have h1 := four_mul_haBumpRho_lt N
  have h2 := haBumpRho_antitone (Nat.le_succ N)
  have h3 := haRadius_antitone (Nat.le_succ (N + 1))
  linarith [haBumpRho_pos N]

theorem haGap_antitone : Antitone haGap := by
  refine antitone_nat_of_succ_le fun n ↦ ?_
  have h := haBump_step_lt_haGap n
  unfold haGap at h ⊢
  linarith [haBumpRho_pos (n + 1)]

theorem haBump_coords_of_dist_le {n : ℕ} {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter n) ≤ haBumpRho n) :
    |p.1 - (haBumpCenter n).1| ≤ haBumpRho n ∧ |p.2| ≤ haBumpRho n := by
  rw [Prod.dist_eq, max_le_iff] at hp
  simpa [haBumpCenter, Real.dist_eq] using hp

theorem haBump_inside_disk {n : ℕ} {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter n) ≤ haBumpRho n) :
    (p.1 - haRadius n) ^ 2 + p.2 ^ 2 < (haRadius n) ^ 2 := by
  obtain ⟨hx, hy⟩ := haBump_coords_of_dist_le hp
  rw [abs_le] at hx hy
  have h4 := four_mul_haBumpRho_lt n
  have hρ := haBumpRho_pos n
  have hr1 := haRadius_pos (n + 1)
  have hc : (haBumpCenter n).1 = haRadius n + haRadius (n + 1) := rfl
  have hsub_lo : -(haRadius (n + 1) + haBumpRho n) ≤ p.1 - haRadius n := by linarith
  have hsub_hi : p.1 - haRadius n ≤ haRadius (n + 1) + haBumpRho n := by linarith
  have hsq1 : (p.1 - haRadius n) ^ 2 ≤ (haRadius (n + 1) + haBumpRho n) ^ 2 := by nlinarith
  have hsq2 : p.2 ^ 2 ≤ (haBumpRho n) ^ 2 := by nlinarith
  have hlt : haRadius (n + 1) + 2 * haBumpRho n < haRadius n := by linarith
  nlinarith

theorem haBump_outside_next_disk {n : ℕ} {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter n) ≤ haBumpRho n) :
    (haRadius (n + 1)) ^ 2 < (p.1 - haRadius (n + 1)) ^ 2 + p.2 ^ 2 := by
  obtain ⟨hx, _⟩ := haBump_coords_of_dist_le hp
  rw [abs_le] at hx
  have h4 := four_mul_haBumpRho_lt n
  have hρ := haBumpRho_pos n
  have hr1 := haRadius_pos (n + 1)
  have hc : (haBumpCenter n).1 = haRadius n + haRadius (n + 1) := rfl
  have hlo : haRadius (n + 1) + 3 * haBumpRho n < p.1 - haRadius (n + 1) := by linarith
  nlinarith [sq_nonneg p.2]

theorem haBump_pos_and_parabola {n : ℕ} {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter n) ≤ haBumpRho n) :
    0 < p.1 ∧ |p.2| < p.1 ^ 2 / 4 ∧ p ∈ haBaseDisk := by
  obtain ⟨hx, hy⟩ := haBump_coords_of_dist_le hp
  have hx' := abs_le.mp hx
  have h4 := four_mul_haBumpRho_lt n
  have hρ := haBumpRho_pos n
  have hr1 := haRadius_pos (n + 1)
  have hc : (haBumpCenter n).1 = haRadius n + haRadius (n + 1) := rfl
  have hp1_gt : haRadius (n + 1) < p.1 := by linarith
  refine ⟨lt_trans hr1 hp1_gt, ?_, ?_⟩
  · have hρ_lt : haBumpRho n < (haRadius (n + 1)) ^ 2 / 4 := by
      unfold haBumpRho haRadius
      have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have hrhs : (1 / (((n + 1 : ℕ) : ℝ) + 1)) ^ 2 / 4 = 1 / (4 * ((n : ℝ) + 2) ^ 2) := by
        push_cast; field_simp; ring
      rw [hrhs]
      refine one_div_lt_one_div_of_lt (by positivity) ?_
      have hsq : 4 * ((n : ℝ) + 2) ^ 2 < 16 * ((n : ℝ) + 2) ^ 3 := by
        have : 0 ≤ ((n : ℝ) + 2) ^ 2 := sq_nonneg _; nlinarith
      exact hsq
    have hsq : (haRadius (n + 1)) ^ 2 / 4 < p.1 ^ 2 / 4 := by nlinarith
    linarith
  · have hin := haBump_inside_disk hp
    have hr_le := haRadius_le_one n
    change (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1
    nlinarith

theorem haBump_disjoint {m n : ℕ} (hmn : m ≠ n) {p : ℝ × ℝ}
    (hm : dist p (haBumpCenter m) ≤ haBumpRho m)
    (hn : dist p (haBumpCenter n) ≤ haBumpRho n) : False := by
  wlog hlt : m < n generalizing m n
  · exact this hmn.symm hn hm (Nat.lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)
  have hin := haBump_inside_disk hn
  have hout := haBump_outside_next_disk hm
  have hp1 : 0 < p.1 := (haBump_pos_and_parabola hn).1
  have hr_le : haRadius n ≤ haRadius (m + 1) := haRadius_antitone hlt
  nlinarith

theorem haBump_norm_sq_ge_haGap_of_le {N k : ℕ} (hk : k ≤ N) {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter k) ≤ haBumpRho k) :
    (haGap N) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 := by
  obtain ⟨hx, _⟩ := haBump_coords_of_dist_le hp
  have hx_lo : haGap k ≤ p.1 := by unfold haGap; linarith [(abs_le.mp hx).1]
  have hg_le : haGap N ≤ haGap k := haGap_antitone hk
  have hg_pos := haGap_pos N
  nlinarith [sq_nonneg p.2]

theorem haBump_norm_sq_lt_haGap_of_gt {N k : ℕ} (hk : N < k) {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter k) ≤ haBumpRho k) :
    p.1 ^ 2 + p.2 ^ 2 < (haGap N) ^ 2 ∧ p.1 < haGap N ∧ |p.2| < haGap N := by
  obtain ⟨hx, hy⟩ := haBump_coords_of_dist_le hp
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hp1_pos := (haBump_pos_and_parabola hp).1
  have hc_le : (haBumpCenter k).1 + 2 * haBumpRho k ≤
      (haBumpCenter (N + 1)).1 + 2 * haBumpRho (N + 1) := by
    unfold haBumpCenter
    linarith [haRadius_antitone hk, haRadius_antitone (Nat.add_le_add_right hk 1),
      haBumpRho_antitone hk]
  have hstep := haBump_step_lt_haGap N
  have hρ := haBumpRho_pos k
  have hsum_lt : (haBumpCenter k).1 + 2 * haBumpRho k < haGap N := lt_of_le_of_lt hc_le hstep
  have hp1_hi : p.1 ≤ (haBumpCenter k).1 + haBumpRho k := by linarith
  refine ⟨?_, by linarith, by linarith [haRadius_pos k, haRadius_pos (k + 1)]⟩
  have hsq1 : p.1 ^ 2 ≤ ((haBumpCenter k).1 + haBumpRho k) ^ 2 := by nlinarith
  have hsq2 : p.2 ^ 2 ≤ (haBumpRho k) ^ 2 := by nlinarith
  have hc_pos : 0 < (haBumpCenter k).1 := by
    unfold haBumpCenter; linarith [haRadius_pos k, haRadius_pos (k + 1)]
  nlinarith

/-- Individual tent bump function for the `n`-th archipelago peak. -/
def haTent (n : ℕ) (p : ℝ × ℝ) : ℝ :=
  max 0 (1 - dist p (haBumpCenter n) / haBumpRho n)

theorem haTent_def (n : ℕ) (p : ℝ × ℝ) :
    haTent n p = max 0 (1 - dist p (haBumpCenter n) / haBumpRho n) := by rfl

@[fun_prop] theorem continuous_haTent (n : ℕ) : Continuous (haTent n) := by
  unfold haTent; fun_prop

theorem haTent_eq_zero_of_ge {n : ℕ} {p : ℝ × ℝ}
    (hp : haBumpRho n ≤ dist p (haBumpCenter n)) : haTent n p = 0 := by
  unfold haTent; rw [max_eq_left_iff]
  have hρ := haBumpRho_pos n
  have : 1 ≤ dist p (haBumpCenter n) / haBumpRho n := (one_le_div hρ).mpr hp
  linarith

/-- Tent height function `ℝ × ℝ → ℝ` summing the disjoint archipelago bumps. -/
def haHeight (p : ℝ × ℝ) : ℝ :=
  ∑' n : ℕ, haTent n p

theorem haHeight_def (p : ℝ × ℝ) : haHeight p = ∑' n : ℕ, haTent n p := by rfl

theorem haHeight_eq_of_lt {n : ℕ} {p : ℝ × ℝ}
    (hp : dist p (haBumpCenter n) < haBumpRho n) :
    haHeight p = 1 - dist p (haBumpCenter n) / haBumpRho n := by
  rw [haHeight, tsum_eq_single n]
  · unfold haTent; refine max_eq_right ?_
    have : dist p (haBumpCenter n) / haBumpRho n < 1 := (div_lt_one (haBumpRho_pos n)).mpr hp
    linarith
  · intro m hmn; refine haTent_eq_zero_of_ge ?_
    by_contra hlt; exact haBump_disjoint hmn (not_le.mp hlt).le hp.le

theorem haHeight_eq_zero_of_forall_ge {p : ℝ × ℝ}
    (hp : ∀ n : ℕ, haBumpRho n ≤ dist p (haBumpCenter n)) : haHeight p = 0 := by
  rw [haHeight]; exact tsum_congr (fun n ↦ haTent_eq_zero_of_ge (hp n)) |>.trans tsum_zero

theorem haHeight_nonneg (p : ℝ × ℝ) : 0 ≤ haHeight p :=
  tsum_nonneg fun _ ↦ le_max_left 0 _

theorem haHeight_le_one (p : ℝ × ℝ) : haHeight p ≤ 1 := by
  by_cases h : ∃ n : ℕ, dist p (haBumpCenter n) < haBumpRho n
  · obtain ⟨n, hn⟩ := h
    rw [haHeight_eq_of_lt hn]
    have : 0 ≤ dist p (haBumpCenter n) / haBumpRho n :=
      div_nonneg dist_nonneg (haBumpRho_pos n).le
    linarith
  · push Not at h; rw [haHeight_eq_zero_of_forall_ge h]; exact zero_le_one

@[simp] theorem haHeight_origin : haHeight (0, 0) = 0 := by
  refine haHeight_eq_zero_of_forall_ge fun n ↦ ?_
  by_contra hlt
  exact (haBump_pos_and_parabola (not_le.mp hlt).le).1.ne' rfl

@[simp] theorem haHeight_bumpCenter (n : ℕ) : haHeight (haBumpCenter n) = 1 := by
  have hdist : dist (haBumpCenter n) (haBumpCenter n) < haBumpRho n := by
    rw [dist_self]; exact haBumpRho_pos n
  rw [haHeight_eq_of_lt hdist, dist_self, zero_div, sub_zero]

theorem exists_haGap_lt {ε : ℝ} (hε : 0 < ε) : ∃ N : ℕ, haGap N < ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ε)
  refine ⟨N, ?_⟩
  have h1 : haGap N < 2 * haRadius N := by
    unfold haGap haBumpCenter
    linarith [haRadius_antitone (Nat.le_succ N), haBumpRho_pos N]
  have h2 : 2 * haRadius N < ε := by
    unfold haRadius
    rw [show 2 * (1 / ((N : ℝ) + 1)) = 2 / ((N : ℝ) + 1) by ring, div_lt_iff₀ (by positivity)]
    have hN' : 2 < (N : ℝ) * ε := (div_lt_iff₀ hε).mp hN
    nlinarith
  exact lt_trans h1 h2

theorem continuousAt_haHeight {p₀ : ℝ × ℝ} (hp₀ : p₀ ≠ (0, 0)) :
    ContinuousAt haHeight p₀ := by
  have hr_pos : 0 < p₀.1 ^ 2 + p₀.2 ^ 2 := by
    by_contra hle
    have h1 : p₀.1 = 0 := by nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2]
    have h2 : p₀.2 = 0 := by nlinarith [sq_nonneg p₀.1, sq_nonneg p₀.2]
    exact hp₀ (Prod.ext h1 h2)
  obtain ⟨N, hN⟩ := exists_haGap_lt
    (Real.sqrt_pos.mpr (by positivity : 0 < (p₀.1 ^ 2 + p₀.2 ^ 2) / 2))
  have hN_sq : (haGap N) ^ 2 < (p₀.1 ^ 2 + p₀.2 ^ 2) / 2 := by
    have h := pow_lt_pow_left₀ hN (haGap_pos N).le two_ne_zero
    rwa [Real.sq_sqrt (by positivity)] at h
  let U : Set (ℝ × ℝ) := {q | (haGap N) ^ 2 < q.1 ^ 2 + q.2 ^ 2}
  have hU_open : IsOpen U := isOpen_lt continuous_const (by fun_prop)
  have hp₀U : p₀ ∈ U := by change (haGap N) ^ 2 < _; linarith
  have heq : ∀ q ∈ U, ∑ k ∈ Finset.range (N + 1), haTent k q = haHeight q := by
    intro q hq
    symm
    rw [haHeight, tsum_eq_sum]
    intro k hk
    have hk' : N < k := by simp only [Finset.mem_range, not_lt] at hk; omega
    refine haTent_eq_zero_of_ge ?_
    by_contra hlt
    exact (not_lt_of_ge (haBump_norm_sq_lt_haGap_of_gt hk' (not_le.mp hlt).le).1.le hq).elim
  have hcont_sum : Continuous (fun q : ℝ × ℝ ↦ ∑ k ∈ Finset.range (N + 1), haTent k q) := by
    fun_prop
  exact hcont_sum.continuousAt.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hp₀U) (fun q hq ↦ (heq q hq).symm))

/-- Underlying subset of `EuclideanSpace ℝ (Fin 3)` realizing the Harmonic Archipelago. -/
def harmonicArchipelagoSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {v | (v 0, v 1) ∈ haBaseDisk ∧ v 2 = haHeight (v 0, v 1)}

/-- The Harmonic Archipelago as a subspace of `EuclideanSpace ℝ (Fin 3)`. -/
abbrev HarmonicArchipelago : Type := harmonicArchipelagoSet

@[simp] theorem mem_harmonicArchipelagoSet_iff {v : EuclideanSpace ℝ (Fin 3)} :
    v ∈ harmonicArchipelagoSet ↔ (v 0, v 1) ∈ haBaseDisk ∧ v 2 = haHeight (v 0, v 1) := by rfl

/-- Coordinate and height invariant satisfied by every point `v : HarmonicArchipelago`. -/
theorem harmonicArchipelago_spec (v : HarmonicArchipelago) :
    (v.1 0, v.1 1) ∈ haBaseDisk ∧ v.1 2 = haHeight (v.1 0, v.1 1) :=
  v.2

/-- Common boundary-circle wedge point `(0, 0, 0)` of `HarmonicArchipelago`. -/
def haBasepoint : HarmonicArchipelago :=
  ⟨0, by simp⟩

@[simp] theorem coe_haBasepoint : (haBasepoint : EuclideanSpace ℝ (Fin 3)) = 0 := by rfl

theorem haBaseDisk_fst_nonneg {p : ℝ × ℝ} (hp : p ∈ haBaseDisk) : 0 ≤ p.1 := by
  change (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 at hp; nlinarith [sq_nonneg p.1, sq_nonneg p.2]

theorem haBaseDisk_fst_pos_iff {p : ℝ × ℝ} (hp : p ∈ haBaseDisk) :
    0 < p.1 ↔ p ≠ (0, 0) := by
  refine ⟨fun h heq ↦ by simp [heq] at h, fun hne ↦ ?_⟩
  rcases (haBaseDisk_fst_nonneg hp).eq_or_lt with h0 | hpos
  · exfalso; apply hne; ext
    · exact h0.symm
    · change (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 at hp; nlinarith [sq_nonneg p.2]
  · exact hpos

theorem convex_haBaseDisk : Convex ℝ haBaseDisk := by
  intro p hp q hq a b ha hb hab
  change (a * p.1 + b * q.1 - 1) ^ 2 + (a * p.2 + b * q.2) ^ 2 ≤ 1
  change (p.1 - 1) ^ 2 + p.2 ^ 2 ≤ 1 at hp
  change (q.1 - 1) ^ 2 + q.2 ^ 2 ≤ 1 at hq
  have h1 : a * p.1 + b * q.1 - 1 = a * (p.1 - 1) + b * (q.1 - 1) := by
    calc a * p.1 + b * q.1 - 1 = a * p.1 + b * q.1 - (a + b) := by rw [hab]
      _ = a * (p.1 - 1) + b * (q.1 - 1) := by ring
  rw [h1]
  have hdiff : 0 ≤ a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by positivity
  have hid : (a * (p.1 - 1) + b * (q.1 - 1)) ^ 2 + (a * p.2 + b * q.2) ^ 2 =
      (a + b) * (a * ((p.1 - 1) ^ 2 + p.2 ^ 2) + b * ((q.1 - 1) ^ 2 + q.2 ^ 2)) -
      a * b * ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) := by ring
  rw [hid, hab, one_mul]
  nlinarith

theorem eq_haBasepoint_iff {v : HarmonicArchipelago} :
    v = haBasepoint ↔ (v.1 0, v.1 1) = (0, 0) := by
  refine ⟨fun h ↦ by subst h; simp, fun h ↦ Subtype.ext ?_⟩
  have h0 : v.1 0 = 0 := congrArg Prod.fst h
  have h1 : v.1 1 = 0 := congrArg Prod.snd h
  have h2 : v.1 2 = 0 := by rw [v.2.2, h, haHeight_origin]
  ext i; fin_cases i <;> simp [h0, h1, h2]

/-- Lift a point `p ∈ haBaseDisk` to the graph `HarmonicArchipelago`. -/
def haGraphLift {p : ℝ × ℝ} (hp : p ∈ haBaseDisk) : HarmonicArchipelago :=
  ⟨haVec p.1 p.2 (haHeight p), hp, rfl⟩

@[simp] theorem coe_haGraphLift_zero {p : ℝ × ℝ} (hp : p ∈ haBaseDisk) :
    (haGraphLift hp).1 0 = p.1 := by rfl

@[simp] theorem coe_haGraphLift_one {p : ℝ × ℝ} (hp : p ∈ haBaseDisk) :
    (haGraphLift hp).1 1 = p.2 := by rfl

@[simp] theorem coe_haGraphLift_two {p : ℝ × ℝ} (hp : p ∈ haBaseDisk) :
    (haGraphLift hp).1 2 = haHeight p := by rfl

@[fun_prop]
theorem continuous_haCoord (i : Fin 3) :
    Continuous (fun v : HarmonicArchipelago ↦ v.1 i) :=
  (PiLp.continuous_apply 2 _ i).comp continuous_subtype_val

private lemma exists_open_simplyConnected_nhds_of_ne_haBasepoint {v₀ : HarmonicArchipelago}
    (hv₀ : v₀ ≠ haBasepoint) {W : Set HarmonicArchipelago} (hW : W ∈ 𝓝 v₀) :
    ∃ O : Set HarmonicArchipelago, IsOpen O ∧ v₀ ∈ O ∧ O ⊆ W ∧ IsSimplyConnected O := by
  let p₀ : ℝ × ℝ := (v₀.1 0, v₀.1 1)
  have hp₀_ne : p₀ ≠ (0, 0) := mt eq_haBasepoint_iff.mpr hv₀
  have hr₀ : 0 < dist p₀ (0, 0) := dist_pos.mpr hp₀_ne
  let S : Set (ℝ × ℝ) := haBaseDisk \ {(0, 0)}
  let g : S → HarmonicArchipelago := fun q ↦ haGraphLift q.2.1
  have hg_cont : Continuous g := by
    have hc1 : Continuous (fun q : S ↦ (q.1 : ℝ × ℝ).1) :=
      continuous_fst.comp (continuous_subtype_val : Continuous fun q : S ↦ q.1)
    have hc2 : Continuous (fun q : S ↦ (q.1 : ℝ × ℝ).2) :=
      continuous_snd.comp (continuous_subtype_val : Continuous fun q : S ↦ q.1)
    have hc3 : Continuous (fun q : S ↦ haHeight q.1) := by
      rw [continuous_iff_continuousAt]
      exact fun q ↦ (continuousAt_haHeight q.2.2).comp
        (continuous_subtype_val : Continuous fun q : S ↦ q.1).continuousAt
    exact Continuous.subtype_mk
      (continuous_haVec.comp (hc1.prodMk (hc2.prodMk hc3))) _
  have hv₀_eq : g ⟨p₀, v₀.2.1, hp₀_ne⟩ = v₀ := by
    apply Subtype.ext; ext i; fin_cases i <;> simp [g, haGraphLift, p₀, v₀.2.2]
  have hpre : g ⁻¹' W ∈ 𝓝 ⟨p₀, v₀.2.1, hp₀_ne⟩ :=
    hg_cont.continuousAt.preimage_mem_nhds (hv₀_eq.symm ▸ hW)
  obtain ⟨δ, hδ_pos, hball_sub⟩ := Metric.mem_nhds_iff.mp hpre
  let ε : ℝ := min δ (dist p₀ (0, 0))
  have hε_pos : 0 < ε := lt_min hδ_pos hr₀
  let B : Set (ℝ × ℝ) := Metric.ball p₀ ε ∩ haBaseDisk
  let O : Set HarmonicArchipelago := {v | (v.1 0, v.1 1) ∈ Metric.ball p₀ ε}
  have hB_no_origin : ∀ q ∈ B, q ≠ (0, 0) := by
    rintro q ⟨hq_ball, -⟩ rfl
    have : dist (0, 0) p₀ < dist p₀ (0, 0) := lt_of_lt_of_le hq_ball (min_le_right _ _)
    rw [dist_comm] at this; exact lt_irrefl _ this
  have hO_open : IsOpen O :=
    Metric.isOpen_ball.preimage ((continuous_haCoord 0).prodMk (continuous_haCoord 1))
  have hv₀O : v₀ ∈ O := Metric.mem_ball_self hε_pos
  have hOW : O ⊆ W := by
    intro v hv
    have hv_ne : (v.1 0, v.1 1) ≠ (0, 0) := hB_no_origin _ ⟨hv, v.2.1⟩
    have hv_eq : g ⟨(v.1 0, v.1 1), v.2.1, hv_ne⟩ = v := by
      apply Subtype.ext; ext i; fin_cases i <;> simp [g, haGraphLift, v.2.2]
    rw [← hv_eq]
    refine hball_sub ?_
    change dist (v.1 0, v.1 1) p₀ < δ
    exact lt_of_lt_of_le hv (min_le_left _ _)
  let e : B ≃ₜ O :=
    { toFun := fun q ↦ ⟨g ⟨q.1, q.2.2, hB_no_origin q.1 q.2⟩, q.2.1⟩
      invFun := fun v ↦ ⟨(v.1.1 0, v.1.1 1), v.2, v.1.2.1⟩
      left_inv := fun q ↦ by ext <;> rfl
      right_inv := fun v ↦ by
        apply Subtype.ext; apply Subtype.ext; ext i; fin_cases i <;> simp [g, haGraphLift, v.1.2.2]
      continuous_toFun := Continuous.subtype_mk
        (hg_cont.comp (Continuous.subtype_mk continuous_subtype_val _)) _
      continuous_invFun := Continuous.subtype_mk
        (((continuous_haCoord 0).comp continuous_subtype_val).prodMk
          ((continuous_haCoord 1).comp continuous_subtype_val)) _ }
  have hB_conv : Convex ℝ B := (convex_ball p₀ ε).inter convex_haBaseDisk
  have hB_sc : IsSimplyConnected B :=
    hB_conv.isSimplyConnected ⟨p₀, Metric.mem_ball_self hε_pos, v₀.2.1⟩
  have hO_sc : SimplyConnectedSpace O := by
    have := hB_sc.simplyConnectedSpace
    exact e.toHomotopyEquiv.symm.simplyConnectedSpace
  exact ⟨O, hO_open, hv₀O, hOW, hO_sc⟩

/-- `HarmonicArchipelago` is semilocally simply connected at every point distinct from
`haBasepoint`. -/
theorem semilocallySimplyConnectedAt_of_ne_haBasepoint {v : HarmonicArchipelago}
    (hv : v ≠ haBasepoint) : SemilocallySimplyConnectedAt v := by
  obtain ⟨O, hO_open, hvO, -, hO_sc⟩ :=
    exists_open_simplyConnected_nhds_of_ne_haBasepoint hv univ_mem
  exact semilocallySimplyConnectedAt_iff.mpr
    ⟨O, hO_open, hvO, fun γ hγ ↦ hO_sc.isPathHomotopyTrivial.nullhomotopic γ hγ⟩

private def haBoxNhds (N : ℕ) (η : ℝ) : Set HarmonicArchipelago :=
  {v | v.1 0 < haGap N ∧ |v.1 1| < haGap N ∧ v.1 2 < η}

private lemma isOpen_haBoxNhds (N : ℕ) (η : ℝ) : IsOpen (haBoxNhds N η) :=
  (isOpen_lt (continuous_haCoord 0) continuous_const).inter
    ((isOpen_lt ((continuous_haCoord 1).abs) continuous_const).inter
      (isOpen_lt (continuous_haCoord 2) continuous_const))

private lemma haBasepoint_mem_haBoxNhds (N : ℕ) {η : ℝ} (hη : 0 < η) :
    haBasepoint ∈ haBoxNhds N η :=
  ⟨by simp [haGap_pos], by simp [haGap_pos], by simpa using hη⟩

private lemma haGap_lt_half_of_three_le {N : ℕ} (hN : 3 ≤ N) : haGap N < 1 / 2 := by
  have h3 : haGap N ≤ haGap 3 := haGap_antitone hN
  have hval : haGap 3 < 1 / 2 := by
    unfold haGap haBumpCenter haRadius haBumpRho; norm_num
  exact lt_of_le_of_lt h3 hval

private lemma joinedIn_haBoxNhds_basepoint {N : ℕ} (hN : 3 ≤ N) {η : ℝ} (hη0 : 0 < η)
    (hη1 : η < 1) {v : HarmonicArchipelago} (hv : v ∈ haBoxNhds N η) :
    JoinedIn (haBoxNhds N η) v haBasepoint := by
  by_cases hv_base : v = haBasepoint
  · subst hv_base; exact JoinedIn.refl hv
  have hgap_half : haGap N < 1 / 2 := haGap_lt_half_of_three_le hN
  suffices hflat : ∀ w : HarmonicArchipelago, w ∈ haBoxNhds N η → w ≠ haBasepoint →
      w.1 2 = 0 → JoinedIn (haBoxNhds N η) w haBasepoint by
    by_cases hz : v.1 2 = 0
    · exact hflat v hv hv_base hz
    · let p : ℝ × ℝ := (v.1 0, v.1 1)
      have hp_height_pos : 0 < haHeight p :=
        lt_of_le_of_ne (haHeight_nonneg p) (fun h ↦ hz (v.2.2.trans h.symm))
      have hex : ∃ k : ℕ, dist p (haBumpCenter k) < haBumpRho k := by
        by_contra hall; push Not at hall
        exact hp_height_pos.ne' (haHeight_eq_zero_of_forall_ge hall)
      obtain ⟨k, hk_lt⟩ := hex
      have hk_gt : N < k := by
        by_contra hle; push Not at hle
        obtain ⟨hx, _⟩ := haBump_coords_of_dist_le hk_lt.le
        have : haGap N ≤ p.1 := by
          have hg := haGap_antitone hle
          unfold haGap at hg ⊢; linarith [(abs_le.mp hx).1]
        exact (not_lt_of_ge this hv.1).elim
      have hd_pos : 0 < dist p (haBumpCenter k) := by
        refine dist_pos.mpr fun heq ↦ ?_
        have : v.1 2 = 1 := by
          rw [v.2.2, show (v.1 0, v.1 1) = haBumpCenter k from heq, haHeight_bumpCenter]
        linarith [hv.2.2]
      let d := dist p (haBumpCenter k)
      let γ_xy : I → ℝ × ℝ := fun t ↦
        haBumpCenter k + ((1 - (t : ℝ)) + (t : ℝ) * (haBumpRho k / d)) • (p - haBumpCenter k)
      have hdist_γ : ∀ t : I, dist (γ_xy t) (haBumpCenter k) =
          (1 - (t : ℝ)) * d + (t : ℝ) * haBumpRho k := by
        intro t
        have hpos_coef : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) * (haBumpRho k / d) :=
          add_nonneg (sub_nonneg.mpr t.2.2)
            (mul_nonneg t.2.1 (div_nonneg (haBumpRho_pos k).le hd_pos.le))
        rw [dist_eq_norm, show γ_xy t - haBumpCenter k =
          ((1 - (t : ℝ)) + (t : ℝ) * (haBumpRho k / d)) • (p - haBumpCenter k) by simp [γ_xy],
          norm_smul, Real.norm_of_nonneg hpos_coef, ← dist_eq_norm]
        change ((1 - (t : ℝ)) + (t : ℝ) * (haBumpRho k / d)) * d = _
        have hd_ne : d ≠ 0 := hd_pos.ne'
        calc ((1 - (t : ℝ)) + (t : ℝ) * (haBumpRho k / d)) * d
            = (1 - (t : ℝ)) * d + (t : ℝ) * ((haBumpRho k / d) * d) := by ring
          _ = (1 - (t : ℝ)) * d + (t : ℝ) * haBumpRho k := by rw [div_mul_cancel₀ _ hd_ne]
      have hγ_closed : ∀ t : I, dist (γ_xy t) (haBumpCenter k) ≤ haBumpRho k := by
        intro t; rw [hdist_γ t]; nlinarith [t.2.1, t.2.2, hk_lt]
      have hγ_disk : ∀ t : I, γ_xy t ∈ haBaseDisk :=
        fun t ↦ (haBump_pos_and_parabola (hγ_closed t)).2.2
      have hγ_ne : ∀ t : I, γ_xy t ≠ (0, 0) :=
        fun t h0 ↦ (haBump_pos_and_parabola (hγ_closed t)).1.ne' (congrArg Prod.fst h0)
      have hcont_xy : Continuous γ_xy := by fun_prop
      have hcont_h : Continuous (fun t : I ↦ haHeight (γ_xy t)) := by
        rw [continuous_iff_continuousAt]
        exact fun t ↦ (continuousAt_haHeight (hγ_ne t)).comp hcont_xy.continuousAt
      let γ_A : Path v (haGraphLift (hγ_disk 1)) :=
        { toFun := fun t ↦ haGraphLift (hγ_disk t)
          continuous_toFun := Continuous.subtype_mk (continuous_haVec.comp
            ((continuous_fst.comp hcont_xy).prodMk
              ((continuous_snd.comp hcont_xy).prodMk hcont_h))) _
          source' := by
            apply Subtype.ext; ext i
            have h0 : γ_xy 0 = p := by simp [γ_xy]
            fin_cases i <;> simp [haGraphLift, h0, p, v.2.2]
          target' := rfl }
      have hA_mem : ∀ t : I, γ_A t ∈ haBoxNhds N η := by
        intro t
        obtain ⟨_, hx_lt, hy_lt⟩ := haBump_norm_sq_lt_haGap_of_gt hk_gt (hγ_closed t)
        refine ⟨hx_lt, hy_lt, ?_⟩
        change haHeight (γ_xy t) < η
        rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
        · have hd1 : dist (γ_xy t) (haBumpCenter k) = haBumpRho k := by
            rw [hdist_γ t, ht1]; ring
          have h0 : haHeight (γ_xy t) = 0 := haHeight_eq_zero_of_forall_ge fun m ↦ by
            by_cases hmk : m = k
            · subst hmk; exact hd1.ge
            · by_contra hlt; exact haBump_disjoint hmk (not_le.mp hlt).le hd1.le
          rw [h0]; exact hη0
        · have hd_lt : dist (γ_xy t) (haBumpCenter k) < haBumpRho k := by
            rw [hdist_γ t]; nlinarith [t.2.1, hk_lt]
          rw [haHeight_eq_of_lt hd_lt, hdist_γ t]
          have hvp : haHeight p < η := v.2.2 ▸ hv.2.2
          rw [haHeight_eq_of_lt hk_lt] at hvp
          have hle_d : d ≤ (1 - (t : ℝ)) * d + (t : ℝ) * haBumpRho k := by nlinarith [t.2.1, hk_lt]
          have hdiv : d / haBumpRho k ≤
              ((1 - (t : ℝ)) * d + (t : ℝ) * haBumpRho k) / haBumpRho k :=
            div_le_div_of_nonneg_right hle_d (haBumpRho_pos k).le
          linarith
      have hw_ne : haGraphLift (hγ_disk 1) ≠ haBasepoint :=
        mt eq_haBasepoint_iff.mp (hγ_ne 1)
      have hw_z : (haGraphLift (hγ_disk 1)).1 2 = 0 := by
        change haHeight (γ_xy 1) = 0
        have hd1 : dist (γ_xy 1) (haBumpCenter k) = haBumpRho k := by rw [hdist_γ 1]; simp
        exact haHeight_eq_zero_of_forall_ge fun m ↦ by
          by_cases hmk : m = k
          · subst hmk; exact hd1.ge
          · by_contra hlt; exact haBump_disjoint hmk (not_le.mp hlt).le hd1.le
      exact JoinedIn.trans ⟨γ_A, hA_mem⟩ (hflat _ (hA_mem 1) hw_ne hw_z)
  intro w hw hw_ne hw_z
  let x₁ := w.1 0
  let y₁ := w.1 1
  have hx₁_pos : 0 < x₁ := (haBaseDisk_fst_pos_iff w.2.1).mpr (mt eq_haBasepoint_iff.mpr hw_ne)
  have hx₁_half : x₁ < 1 / 2 := lt_trans hw.1 hgap_half
  let y₂ : ℝ := if 0 ≤ y₁ then max y₁ (x₁ / 2) else min y₁ (-(x₁ / 2))
  have hy₂_abs_ge : x₁ / 2 ≤ |y₂| := by
    dsimp only [y₂]; split_ifs with hy
    · rw [abs_of_nonneg (le_trans hy (le_max_left _ _))]; exact le_max_right _ _
    · have hlt : min y₁ (-(x₁ / 2)) < 0 := lt_of_le_of_lt (min_le_left _ _) (not_le.mp hy)
      rw [abs_of_neg hlt]; linarith [min_le_right y₁ (-(x₁ / 2))]
  have hy₂_abs_lt : |y₂| < haGap N := by
    dsimp only [y₂]; split_ifs with hy
    · rw [abs_of_nonneg (le_trans hy (le_max_left _ _))]
      exact max_lt (lt_of_le_of_lt (le_abs_self y₁) hw.2.1) (by linarith [hw.1])
    · have hlt : min y₁ (-(x₁ / 2)) < 0 := lt_of_le_of_lt (min_le_left _ _) (not_le.mp hy)
      rw [abs_of_neg hlt]
      have hy1_lt : -y₁ < haGap N := by
        have := hw.2.1; rwa [abs_of_neg (not_le.mp hy)] at this
      rcases min_cases y₁ (-(x₁ / 2)) with ⟨hmin, _⟩ | ⟨hmin, _⟩
      · rw [hmin]; exact hy1_lt
      · rw [hmin]; linarith [hw.1]
  let y_seg : I → ℝ := fun t ↦ (1 - (t : ℝ)) * y₁ + (t : ℝ) * y₂
  have hy_abs_mono : ∀ t : I, |y₁| ≤ |y_seg t| ∧ |y_seg t| ≤ max |y₁| (x₁ / 2) := by
    intro t; dsimp only [y_seg, y₂]; split_ifs with hy
    · have hge : y₁ ≤ (1 - (t : ℝ)) * y₁ + (t : ℝ) * max y₁ (x₁ / 2) := by
        nlinarith [t.2.1, le_max_left y₁ (x₁ / 2)]
      have hle : (1 - (t : ℝ)) * y₁ + (t : ℝ) * max y₁ (x₁ / 2) ≤ max y₁ (x₁ / 2) := by
        nlinarith [t.2.2, le_max_left y₁ (x₁ / 2)]
      rw [abs_of_nonneg hy, abs_of_nonneg (le_trans hy hge)]
      refine ⟨hge, ?_⟩
      simpa only [abs_of_nonneg hy] using hle
    · have hy_neg := not_le.mp hy
      have hmin_ge : -(max (-y₁) (x₁ / 2)) ≤ min y₁ (-(x₁ / 2)) :=
        le_min (by linarith [le_max_left (-y₁) (x₁ / 2)])
          (by linarith [le_max_right (-y₁) (x₁ / 2)])
      have hle : (1 - (t : ℝ)) * y₁ + (t : ℝ) * min y₁ (-(x₁ / 2)) ≤ y₁ := by
        nlinarith [t.2.1, min_le_left y₁ (-(x₁ / 2))]
      have hge : -(max (-y₁) (x₁ / 2)) ≤ (1 - (t : ℝ)) * y₁ + (t : ℝ) * min y₁ (-(x₁ / 2)) := by
        have h1 : -(max (-y₁) (x₁ / 2)) ≤ y₁ := by linarith [le_max_left (-y₁) (x₁ / 2)]
        nlinarith [t.2.1, t.2.2]
      rw [abs_of_neg hy_neg, abs_of_neg (lt_of_le_of_lt hle hy_neg)]
      exact ⟨by linarith, by linarith⟩
  have hB_disk : ∀ t : I, (x₁, y_seg t) ∈ haBaseDisk := by
    intro t; change (x₁ - 1) ^ 2 + (y_seg t) ^ 2 ≤ 1
    have hw_disk : (x₁ - 1) ^ 2 + y₁ ^ 2 ≤ 1 := w.2.1
    have hbd := (hy_abs_mono t).2
    rcases max_cases |y₁| (x₁ / 2) with ⟨hmax, _⟩ | ⟨hmax, _⟩
    · rw [hmax] at hbd
      have hsq : (y_seg t) ^ 2 ≤ y₁ ^ 2 := by
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hbd 2
      linarith
    · rw [hmax] at hbd
      have hsq : (y_seg t) ^ 2 ≤ (x₁ / 2) ^ 2 := by
        have := pow_le_pow_left₀ (abs_nonneg _) hbd 2; rwa [sq_abs] at this
      nlinarith
  have hB_height : ∀ t : I, haHeight (x₁, y_seg t) = 0 := by
    intro t
    have hw0 : haHeight (x₁, y₁) = 0 := w.2.2 ▸ hw_z
    refine haHeight_eq_zero_of_forall_ge fun m ↦ ?_
    have hm0 : haBumpRho m ≤ dist (x₁, y₁) (haBumpCenter m) := by
      by_contra hlt
      have hpos : 0 < haHeight (x₁, y₁) := by
        rw [haHeight_eq_of_lt (not_le.mp hlt)]
        have : dist (x₁, y₁) (haBumpCenter m) / haBumpRho m < 1 :=
          (div_lt_one (haBumpRho_pos m)).mpr (not_le.mp hlt)
        linarith
      exact hpos.ne' hw0
    refine le_trans hm0 ?_
    simp only [Prod.dist_eq, haBumpCenter, Real.dist_eq, sub_zero]
    exact max_le_max le_rfl (hy_abs_mono t).1
  have hw₂_disk : (x₁, y₂) ∈ haBaseDisk := by
    have := hB_disk 1
    simpa [y_seg] using this
  have hw₂_z : (0 : ℝ) = haHeight (x₁, y₂) := by
    have := hB_height 1
    simpa [y_seg] using this.symm
  let w₂ : HarmonicArchipelago := ⟨haVec x₁ y₂ 0, hw₂_disk, hw₂_z⟩
  let γ_B : Path w w₂ :=
    { toFun := fun t ↦ ⟨haVec x₁ (y_seg t) 0, hB_disk t, (hB_height t).symm⟩
      continuous_toFun := Continuous.subtype_mk (continuous_haVec.comp
        (continuous_const.prodMk ((by fun_prop : Continuous y_seg).prodMk continuous_const))) _
      source' := by apply Subtype.ext; ext i; fin_cases i <;> simp [y_seg, x₁, y₁, hw_z]
      target' := by apply Subtype.ext; ext i; fin_cases i <;> simp [w₂, y_seg] }
  have hB_mem : ∀ t : I, γ_B t ∈ haBoxNhds N η := fun t ↦
    ⟨hw.1, lt_of_le_of_lt (hy_abs_mono t).2 (max_lt hw.2.1 (by linarith [hw.1])), hη0⟩
  have hC_disk : ∀ t : I, ((1 - (t : ℝ)) * x₁, (1 - (t : ℝ)) * y₂) ∈ haBaseDisk := by
    intro t
    have hw₂_disk : (x₁, y₂) ∈ haBaseDisk := by
      have := w₂.2.1; simpa [w₂] using this
    have hconv := convex_haBaseDisk hw₂_disk
      (by simp [haBaseDisk] : ((0 : ℝ), (0 : ℝ)) ∈ haBaseDisk)
      (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
    simpa using hconv
  have hC_height : ∀ t : I, haHeight ((1 - (t : ℝ)) * x₁, (1 - (t : ℝ)) * y₂) = 0 := by
    intro t
    rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
    · simp [ht1]
    · refine haHeight_eq_zero_of_forall_ge fun m ↦ ?_
      by_contra hlt
      have hpara := (haBump_pos_and_parabola (not_le.mp hlt).le).2.1
      change |((1 - (t : ℝ)) * y₂)| < ((1 - (t : ℝ)) * x₁) ^ 2 / 4 at hpara
      have hpos_s : 0 < 1 - (t : ℝ) := sub_pos.mpr ht_lt
      have habs_y : |(1 - (t : ℝ)) * y₂| = (1 - (t : ℝ)) * |y₂| := by
        rw [abs_mul, abs_of_pos hpos_s]
      rw [habs_y] at hpara
      have hge_half : (1 - (t : ℝ)) * (x₁ / 2) ≤ (1 - (t : ℝ)) * |y₂| :=
        mul_le_mul_of_nonneg_left hy₂_abs_ge hpos_s.le
      have hs_le : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
      have h1 : (1 - (t : ℝ)) * (x₁ / 2) < ((1 - (t : ℝ)) * x₁) ^ 2 / 4 :=
        lt_of_le_of_lt hge_half hpara
      have h2 : ((1 - (t : ℝ)) * x₁) ^ 2 / 4 ≤ (1 - (t : ℝ)) * (x₁ ^ 2 / 4) := by
        nlinarith [sq_nonneg x₁]
      nlinarith
  let γ_C : Path w₂ haBasepoint :=
    { toFun := fun t ↦ ⟨haVec ((1 - (t : ℝ)) * x₁) ((1 - (t : ℝ)) * y₂) 0,
        hC_disk t, (hC_height t).symm⟩
      continuous_toFun := Continuous.subtype_mk (continuous_haVec.comp
        (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
          (((continuous_const.sub continuous_subtype_val).mul continuous_const).prodMk
            continuous_const))) _
      source' := by apply Subtype.ext; ext i; fin_cases i <;> simp [w₂]
      target' := by apply Subtype.ext; ext i; fin_cases i <;> simp }
  have hC_mem : ∀ t : I, γ_C t ∈ haBoxNhds N η := by
    intro t
    have hs0 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
    have hs1 : 1 - (t : ℝ) ≤ 1 := by linarith [t.2.1]
    refine ⟨?_, ?_, hη0⟩
    · change (1 - (t : ℝ)) * x₁ < haGap N; nlinarith [hw.1]
    · change |(1 - (t : ℝ)) * y₂| < haGap N
      rw [abs_mul, abs_of_nonneg hs0]; nlinarith [abs_nonneg y₂]
  exact JoinedIn.trans ⟨γ_B, hB_mem⟩ ⟨γ_C, hC_mem⟩

instance instLocallyPathConnectedSpaceHarmonicArchipelago :
    LocallyPathConnectedSpace HarmonicArchipelago := by
  refine LocallyPathConnectedSpace.of_bases
    (p := fun v O ↦ v ∈ O ∧ IsOpen O ∧ IsPathConnected O) (s := fun _ O ↦ O)
    (fun v ↦ ?_) (fun _ _ hO ↦ hO.2.2)
  rw [Filter.hasBasis_iff]
  intro W; refine ⟨fun hW ↦ ?_,
    fun ⟨O, ⟨hvO, hO_open, _⟩, hOW⟩ ↦ Filter.mem_of_superset (hO_open.mem_nhds hvO) hOW⟩
  by_cases hv : v = haBasepoint
  · subst hv
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
    obtain ⟨N₀, hN₀⟩ := exists_haGap_lt (by positivity : 0 < ε / 4)
    let N := max N₀ 3
    have hgap_ε : haGap N < ε / 4 := lt_of_le_of_lt (haGap_antitone (le_max_left _ _)) hN₀
    let η := min (ε / 2) (1 / 2)
    have hη0 : 0 < η := lt_min (by positivity) (by norm_num)
    have hη1 : η < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    refine ⟨haBoxNhds N η, ⟨haBasepoint_mem_haBoxNhds N hη0, isOpen_haBoxNhds N η, ?_⟩, ?_⟩
    · refine ⟨haBasepoint, haBasepoint_mem_haBoxNhds N hη0, fun u hu ↦ ?_⟩
      exact (joinedIn_haBoxNhds_basepoint (le_max_right _ _) hη0 hη1 hu).symm
    · intro u hu; refine hball ?_
      rw [Metric.mem_ball, Subtype.dist_eq, coe_haBasepoint, dist_zero_right]
      have hx0 : 0 ≤ u.1 0 := haBaseDisk_fst_nonneg u.2.1
      have hz0 : 0 ≤ u.1 2 := u.2.2 ▸ haHeight_nonneg _
      have hu_eq : u.1 = haVec (u.1 0) (u.1 1) (u.1 2) := by ext i; fin_cases i <;> rfl
      have hnorm_sq : ‖u.1‖ ^ 2 < ε ^ 2 := by
        rw [hu_eq, norm_sq_haVec]
        have hx_lt : u.1 0 < ε / 4 := lt_trans hu.1 hgap_ε
        have hy_lt : |u.1 1| < ε / 4 := lt_trans hu.2.1 hgap_ε
        have hz_lt : u.1 2 < ε / 2 := lt_of_lt_of_le hu.2.2 (min_le_left _ _)
        have hy_sq : (u.1 1) ^ 2 < (ε / 4) ^ 2 := by
          have := pow_lt_pow_left₀ hy_lt (abs_nonneg _) two_ne_zero; rwa [sq_abs] at this
        nlinarith
      nlinarith [norm_nonneg u.1]
  · obtain ⟨O, hO_open, hvO, hOW, hO_sc⟩ := exists_open_simplyConnected_nhds_of_ne_haBasepoint hv hW
    exact ⟨O, ⟨hvO, hO_open, hO_sc.isPathConnected⟩, hOW⟩

instance instPathConnectedSpaceHarmonicArchipelago : PathConnectedSpace HarmonicArchipelago := by
  suffices h : ∀ v : HarmonicArchipelago, Joined haBasepoint v from
    ⟨⟨haBasepoint⟩, fun u v ↦ (h u).symm.trans (h v)⟩
  intro v
  by_cases hv : v = haBasepoint
  · subst hv; exact Joined.refl _
  let p_anchor : ℝ × ℝ := (haGap 3 / 2, haGap 3 / 2)
  have hgap3_pos := haGap_pos 3
  have hgap3_half := haGap_lt_half_of_three_le le_rfl
  have hanchor_disk : p_anchor ∈ haBaseDisk := by
    change (haGap 3 / 2 - 1) ^ 2 + (haGap 3 / 2) ^ 2 ≤ 1; nlinarith
  have hanchor_h : haHeight p_anchor = 0 := by
    refine haHeight_eq_zero_of_forall_ge fun k ↦ ?_
    by_contra hlt
    have hpara := (haBump_pos_and_parabola (not_le.mp hlt).le).2.1
    change |haGap 3 / 2| < (haGap 3 / 2) ^ 2 / 4 at hpara
    rw [abs_of_pos (by positivity)] at hpara; nlinarith
  let v_anchor : HarmonicArchipelago := haGraphLift hanchor_disk
  have hv_anchor_box : v_anchor ∈ haBoxNhds 3 (1 / 2) := by
    refine ⟨by change haGap 3 / 2 < haGap 3; linarith,
      by change |haGap 3 / 2| < haGap 3; rw [abs_of_pos (by positivity)]; linarith, ?_⟩
    change haHeight p_anchor < 1 / 2; rw [hanchor_h]; norm_num
  have hj1 : Joined haBasepoint v_anchor :=
    (joinedIn_haBoxNhds_basepoint le_rfl (by norm_num) (by norm_num) hv_anchor_box).joined.symm
  let p_v : ℝ × ℝ := (v.1 0, v.1 1)
  have hpv_pos : 0 < p_v.1 := (haBaseDisk_fst_pos_iff v.2.1).mpr (mt eq_haBasepoint_iff.mpr hv)
  let seg : I → ℝ × ℝ := fun t ↦ (1 - (t : ℝ)) • p_anchor + (t : ℝ) • p_v
  have hseg_disk : ∀ t : I, seg t ∈ haBaseDisk :=
    fun t ↦ convex_haBaseDisk hanchor_disk v.2.1 (sub_nonneg.mpr t.2.2) t.2.1 (by ring)
  have hseg_ne : ∀ t : I, seg t ≠ (0, 0) := by
    intro t h0
    have hpos : 0 < (seg t).1 := by
      change 0 < (1 - (t : ℝ)) * (haGap 3 / 2) + (t : ℝ) * p_v.1
      rcases eq_or_lt_of_le t.2.2 with ht1 | ht_lt
      · rw [ht1]; linarith
      · have : 0 < (1 - (t : ℝ)) * (haGap 3 / 2) := mul_pos (sub_pos.mpr ht_lt) (by positivity)
        nlinarith [t.2.1]
    exact hpos.ne' (congrArg Prod.fst h0)
  have hseg_cont : Continuous seg := by fun_prop
  have hseg_h_cont : Continuous (fun t : I ↦ haHeight (seg t)) := by
    rw [continuous_iff_continuousAt]
    exact fun t ↦ (continuousAt_haHeight (hseg_ne t)).comp hseg_cont.continuousAt
  let γ_seg : Path v_anchor v :=
    { toFun := fun t ↦ haGraphLift (hseg_disk t)
      continuous_toFun := Continuous.subtype_mk (continuous_haVec.comp
        ((continuous_fst.comp hseg_cont).prodMk
          ((continuous_snd.comp hseg_cont).prodMk hseg_h_cont))) _
      source' := by apply Subtype.ext; ext i; fin_cases i <;> simp [v_anchor, haGraphLift, seg]
      target' := by
        apply Subtype.ext; ext i
        have h1 : seg 1 = p_v := by simp [seg]
        fin_cases i <;> simp [haGraphLift, h1, p_v, v.2.2] }
  exact hj1.trans ⟨γ_seg⟩

end HarmonicArchipelago

end Papers.arxiv_1704_07408
