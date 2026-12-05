module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Homotopy.Lifting
public import Papers.arxiv_1704_07408.SmallLoopTransfer
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Convex.PathConnected

/-!
# Generalized Coverings, Semicoverings, and Small Loop Transfer Lifting

For a pointed space `(X, x₀)` and a subgroup `H ≤ FundamentalGroup X x₀`, this module establishes
the fundamental lifting and classification theorems for Brazas's `lpc₀`-covering maps
(`IsLPC0CoveringMap`) and semicovering maps (`IsSemicoveringMap`), Fischer–Zastrow's open-subgroup
semicovering criterion for `endpointProjWh`, fiber homeomorphisms of `lpc₀`-covering maps over
path-connected small loop transfer spaces, and lifting of relative small loop transfer paths and
small loop transfer spaces along semicovering maps under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_07408.IsLPC0CoveringMap.existsUnique_path_lift`,
  `Papers.arxiv_1704_07408.IsLPC0CoveringMap.hasUniquePathLifting`,
  `Papers.arxiv_1704_07408.IsLPC0CoveringMap.surjective`, and
  `Papers.arxiv_1704_07408.IsLPC0CoveringMap.existsUnique_square_lift`.
* `Papers.arxiv_1704_07408.range_fundamentalGroupMap_endpointProjWh`,
  `Papers.arxiv_1704_07408.isLPC0CoveringMap_endpointProjWh_iff_hasUniquePathLifting`,
  `Papers.arxiv_1704_07408.lpc0CoveringHomeomorphEndpointWh`, and
  `Papers.arxiv_1704_07408.lpc0CoveringFiberHomeomorph`.
* `Papers.arxiv_1704_07408.IsSemicoveringMap.hasUniquePathLifting`,
  `Papers.arxiv_1704_07408.IsSemicoveringMap.existsUnique_path_lift`,
  `Papers.arxiv_1704_07408.IsSemicoveringMap.injective_fundamentalGroupMap`,
  `Papers.arxiv_1704_07408.IsSemicoveringMap.discreteTopology_fiber`,
  `Papers.arxiv_1704_07408.isSemicoveringMap_of_isLocalHomeomorph_isSeparatedMap`, and
  `Papers.arxiv_1704_07408.isSemicoveringMap_endpointProjWh_of_isOpen_qtop`.
* `Papers.arxiv_1704_07408.nonempty_fiberHomeomorph_of_isLPC0CoveringMap`.
* `Papers.arxiv_1704_07408.isHSLTPath_lift_of_isSemicoveringMap`,
  `Papers.arxiv_1704_07408.isHSLTPath_lift_of_isSemicoveringMap_basepoint`, and
  `Papers.arxiv_1704_07408.isSLTSpace_of_isSemicoveringMap`.

## Source correspondence

* Section 1 (`main.tex`, lines 240–241, 263) and Section 2 (line 478): Brazas Lemmas 5.9–5.10
  (`isLPC0CoveringMap_endpointProjWh_iff_hasUniquePathLifting`, `lpc0CoveringHomeomorphEndpointWh`,
  `lpc0CoveringFiberHomeomorph`) and basic properties of `IsLPC0CoveringMap` and `IsSemicoveringMap`
  (`discreteTopology_fiber`).
* Section 2 (`main.tex`, lines 416, 678): Fischer–Zastrow's open-subgroup semicovering criterion
  (`isSemicoveringMap_endpointProjWh_of_isOpen_qtop`).
* Section 2 (`main.tex`, lines 482–484): Corollary 2.14
  (`nonempty_fiberHomeomorph_of_isLPC0CoveringMap`).
* Section 2 (`main.tex`, lines 488–505): Proposition 2.15 (`isHSLTPath_lift_of_isSemicoveringMap`,
  `isHSLTPath_lift_of_isSemicoveringMap_basepoint`) and Corollary 2.16
  (`isSLTSpace_of_isSemicoveringMap`).
-/

public section
noncomputable section

open scoped unitInterval
open Set Filter Topology CategoryTheory

namespace Papers.arxiv_1704_07408

/-! ### Path and fundamental-group helpers -/

section Helpers

private lemma contractibleSpace_unitInterval : ContractibleSpace I :=
  Convex.contractibleSpace (convex_Icc (0 : ℝ) 1) ⟨0, unitInterval.zero_mem⟩

private lemma locallyPathConnectedSpace_unitInterval : LocallyPathConnectedSpace I where
  path_connected_basis t₀ := hasBasis_self.mpr fun U hU ↦ by
    obtain ⟨a, b, ht₀ab, hab_nhds, habU⟩ := exists_Icc_mem_subset_of_mem_nhds hU
    refine ⟨Icc a b, hab_nhds, ⟨t₀, ht₀ab, fun s hs ↦ ?_⟩, habU⟩
    have hmem_Icc : ∀ r : I, (1 - (r : ℝ)) * (t₀ : ℝ) + (r : ℝ) * (s : ℝ) ∈
        Icc (a : ℝ) (b : ℝ) := fun r ↦
      convex_Icc (a : ℝ) (b : ℝ) ht₀ab hs (sub_nonneg.mpr r.2.2) r.2.1 (sub_add_cancel 1 _)
    have hmem_I : ∀ r : I, (1 - (r : ℝ)) * (t₀ : ℝ) + (r : ℝ) * (s : ℝ) ∈ I := fun r ↦
      ⟨a.2.1.trans (hmem_Icc r).1, (hmem_Icc r).2.trans b.2.2⟩
    refine ⟨⟨⟨fun r ↦ ⟨_, hmem_I r⟩, Continuous.subtype_mk (by fun_prop) _⟩,
      by ext; simp, by ext; simp⟩, fun r ↦ hmem_Icc r⟩

private lemma continuous_mul_unitInterval : Continuous (fun p : I × I ↦ p.1 * p.2) :=
  Continuous.subtype_mk
    ((continuous_subtype_val.comp continuous_fst).mul
      (continuous_subtype_val.comp continuous_snd)) _

private lemma mapOfEq_loopToFundamentalGroup {Y X : Type*} [TopologicalSpace Y]
    [TopologicalSpace X] (f : C(Y, X)) {y₀ : Y} {x₀ : X} (hf : f y₀ = x₀) (γ : Path y₀ y₀) :
    FundamentalGroup.mapOfEq f hf (loopToFundamentalGroup γ) =
      loopToFundamentalGroup ((γ.map f.continuous).cast hf.symm hf.symm) := by
  rw [loopToFundamentalGroup_def, FundamentalGroup.mapOfEq_apply, loopToFundamentalGroup_def]; ext
  change (Path.Homotopic.Quotient.map (Path.Homotopic.Quotient.mk γ) f).cast hf.symm hf.symm =
    Path.Homotopic.Quotient.mk ((γ.map f.continuous).cast hf.symm hf.symm)
  rw [← Path.Homotopic.Quotient.mk_map, ← Path.Homotopic.Quotient.mk_cast]

private lemma map_loopToFundamentalGroup {Y X : Type*} [TopologicalSpace Y] [TopologicalSpace X]
    (f : C(Y, X)) (y₀ : Y) (γ : Path y₀ y₀) :
    FundamentalGroup.map f y₀ (loopToFundamentalGroup γ) =
      loopToFundamentalGroup (γ.map f.continuous) := by
  simpa [FundamentalGroup.mapOfEq] using
    mapOfEq_loopToFundamentalGroup f (rfl : f y₀ = f y₀) γ

private lemma loopOfPair_trans_left {X : Type*} [TopologicalSpace X] {x₀ x y : X}
    (α : Path x₀ x) (β₁ β₂ : Path x y) :
    loopOfPair (α.trans β₁) (α.trans β₂) =
      loopToFundamentalGroup ((α.trans (β₁.trans β₂.symm)).trans α.symm) := by
  rw [loopOfPair_def, ← loopToFundamentalGroup_def]
  refine loopToFundamentalGroup_eq_of_homotopic ?_; rw [Path.trans_symm]
  exact ((Path.Homotopic.trans_assoc α β₁ (β₂.symm.trans α.symm)).trans
    ((Path.Homotopic.refl α).hcomp (Path.Homotopic.trans_assoc β₁ β₂.symm α.symm).symm)).trans
    (Path.Homotopic.trans_assoc α (β₁.trans β₂.symm) α.symm).symm

private lemma exists_mkWhiskerPath_over {X : Type*} [TopologicalSpace X] {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) (q : WhiskerEndpointSpace x₀ H) :
    ∃ α : Path x₀ (endpointProjWh q), q = mkWhiskerPath H α := by
  obtain ⟨z, αz, hq⟩ := exists_mkWhiskerPath_eq H q
  have hz : endpointProjWh q = z := by rw [hq, endpointProjWh_mkWhiskerPath]
  exact ⟨αz.cast rfl hz, by rw [mkWhiskerPath_cast, ← hq]⟩

end Helpers

/-! ### Lifting properties of `IsLPC0CoveringMap` and Brazas Lemmas 5.9–5.10 -/

section LPC0Coverings
universe u v

private lemma existsUnique_lift_of_simplyConnected_ulift {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p)
    {A : Type*} [TopologicalSpace A] [SimplyConnectedSpace A] [LocallyPathConnectedSpace A]
    {Y : Type (max u v)} [TopologicalSpace Y] (ev : Y ≃ₜ A)
    (a₀ : A) (e₀ : E) (f : C(A, X)) (hf : f a₀ = p e₀) :
    ∃! F : C(A, E), F a₀ = e₀ ∧ p ∘ F = f := by
  have _ : SimplyConnectedSpace Y := ev.toHomotopyEquiv.simplyConnectedSpace
  have _ : PathConnectedSpace Y := inferInstance
  have _ : LocallyPathConnectedSpace Y := ev.symm.locallyPathConnectedSpace
  let y₀ : Y := ev.symm a₀
  let evMap : C(Y, A) := ⟨ev, ev.continuous⟩
  let evSymmMap : C(A, Y) := ⟨ev.symm, ev.symm.continuous⟩
  let fY : C(Y, X) := f.comp evMap
  have hfY : fY y₀ = p e₀ := by simp [fY, evMap, y₀, hf]
  have hrange : (FundamentalGroup.mapOfEq fY hfY).range ≤
      (FundamentalGroup.map ⟨p, hp.continuous⟩ e₀).range := by
    rintro _ ⟨g, rfl⟩; rw [Subsingleton.elim g 1, map_one]; exact Subgroup.one_mem _
  obtain ⟨FY, ⟨hFY0, hFYp⟩, hFY_uniq⟩ := hp.existsUnique_lift Y y₀ e₀ fY hfY hrange
  refine ⟨FY.comp evSymmMap, ⟨hFY0, ?_⟩, fun F' ⟨hF'0, hF'p⟩ ↦ ?_⟩
  · ext a; simpa [fY, evMap, evSymmMap] using congrFun hFYp (ev.symm a)
  · have hEq := hFY_uniq (F'.comp evMap) ⟨by simp [evMap, y₀, hF'0],
      by ext y; exact congrFun hF'p (ev y)⟩
    ext a; simpa [evMap, evSymmMap] using DFunLike.congr_fun hEq (ev.symm a)

/-- Every path `γ : C(I, X)` starting at `p e₀` lifts uniquely along an `lpc₀`-covering map `p` to
a path starting at `e₀`. -/
theorem IsLPC0CoveringMap.existsUnique_path_lift {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p)
    (e₀ : E) (γ : C(I, X)) (hγ : γ 0 = p e₀) :
    ∃! Γ : C(I, E), Γ 0 = e₀ ∧ p ∘ Γ = γ := by
  have _ : ContractibleSpace I := contractibleSpace_unitInterval
  have _ : LocallyPathConnectedSpace I := locallyPathConnectedSpace_unitInterval
  exact existsUnique_lift_of_simplyConnected_ulift hp
    (Homeomorph.ulift : ULift.{max u v} I ≃ₜ I) 0 e₀ γ hγ

/-- Every `lpc₀`-covering map satisfies the unique path lifting property. -/
theorem IsLPC0CoveringMap.hasUniquePathLifting {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p) :
    HasUniquePathLifting p := by
  rw [hasUniquePathLifting_def]; intro e α β hα hβ hp_eq
  obtain ⟨_, _, h_uniq⟩ := hp.existsUnique_path_lift e
    (ContinuousMap.comp ⟨p, hp.continuous⟩ α) (congrArg p hα)
  exact (h_uniq α ⟨hα, rfl⟩).trans (h_uniq β ⟨hβ, hp_eq.symm⟩).symm

/-- Every `lpc₀`-covering map into a path-connected space is surjective. -/
theorem IsLPC0CoveringMap.surjective {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace X] {p : E → X}
    (hp : IsLPC0CoveringMap p) : Function.Surjective p := by
  have _ : PathConnectedSpace E := hp.pathConnectedSpace
  obtain ⟨e₀⟩ := PathConnectedSpace.nonempty (X := E); intro x
  let γ := (PathConnectedSpace.somePath (p e₀) x).toContinuousMap
  obtain ⟨Γ, ⟨_, hΓp⟩, _⟩ := hp.existsUnique_path_lift e₀ γ (PathConnectedSpace.somePath _ _).source
  exact ⟨Γ 1, (congrFun hΓp 1).trans (PathConnectedSpace.somePath (p e₀) x).target⟩

/-- Every continuous square `H_sq : C(I × I, X)` sending `(0, 0)` to `p e₀` lifts uniquely along an
`lpc₀`-covering map `p` to `C(I × I, E)` sending `(0, 0)` to `e₀`. -/
theorem IsLPC0CoveringMap.existsUnique_square_lift {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p)
    (e₀ : E) (H_sq : C(I × I, X)) (h0 : H_sq (0, 0) = p e₀) :
    ∃! K : C(I × I, E), K (0, 0) = e₀ ∧ p ∘ K = H_sq := by
  have _ : ContractibleSpace I := contractibleSpace_unitInterval
  have _ : LocallyPathConnectedSpace I := locallyPathConnectedSpace_unitInterval
  exact existsUnique_lift_of_simplyConnected_ulift hp
    (Homeomorph.ulift : ULift.{max u v} (I × I) ≃ₜ I × I) (0, 0) e₀ H_sq h0

private lemma IsLPC0CoveringMap.endpoint_eq_of_homotopic_map {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p)
    {e₀ e₁ e₂ : E} (Γ₀ : Path e₀ e₁) (Γ₁ : Path e₀ e₂) (hpe : p e₁ = p e₂)
    (hHom : ((Γ₀.map hp.continuous).cast rfl hpe.symm).Homotopic (Γ₁.map hp.continuous)) :
    e₁ = e₂ := by
  obtain ⟨F⟩ := hHom
  obtain ⟨K, ⟨hK00, hKp⟩, _⟩ := hp.existsUnique_square_lift e₀ F.toContinuousMap (F.source 0)
  have hUPL := (hasUniquePathLifting_iff p).mp hp.hasUniquePathLifting
  let leftEdge : C(I, E) := K.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I 0))
  have hLeft : leftEdge = ContinuousMap.const I e₀ := hUPL leftEdge (ContinuousMap.const I e₀) hK00
    (funext fun s ↦ (congrFun hKp (s, 0)).trans (F.source s))
  have hK10 : K (1, 0) = e₀ := DFunLike.congr_fun hLeft 1
  let botEdge : C(I, E) := K.comp ((ContinuousMap.const I 0).prodMk (ContinuousMap.id I))
  have hBot : botEdge = Γ₀.toContinuousMap := hUPL botEdge Γ₀.toContinuousMap
    (hK00.trans Γ₀.source.symm) (funext fun t ↦ (congrFun hKp (0, t)).trans (F.apply_zero t))
  have hK01 : K (0, 1) = e₁ := (DFunLike.congr_fun hBot 1).trans Γ₀.target
  let topEdge : C(I, E) := K.comp ((ContinuousMap.const I 1).prodMk (ContinuousMap.id I))
  have hTop : topEdge = Γ₁.toContinuousMap := hUPL topEdge Γ₁.toContinuousMap
    (hK10.trans Γ₁.source.symm) (funext fun t ↦ (congrFun hKp (1, t)).trans (F.apply_one t))
  have hK11 : K (1, 1) = e₂ := (DFunLike.congr_fun hTop 1).trans Γ₁.target
  let rightEdge : C(I, E) := K.comp ((ContinuousMap.id I).prodMk (ContinuousMap.const I 1))
  have hRight : rightEdge = ContinuousMap.const I e₁ := hUPL rightEdge (ContinuousMap.const I e₁)
    hK01 (funext fun s ↦ (congrFun hKp (s, 1)).trans ((F.target s).trans hpe.symm))
  exact (DFunLike.congr_fun hRight 1).symm.trans hK11

private lemma endpoint_eq_mkWhiskerPath_of_hasUniquePathLifting {X : Type*} [TopologicalSpace X]
    {x₀ z₀ z₁ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (hUPL : HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H)))
    (α₀ : Path x₀ z₀) (ω : Path z₀ z₁) (L : C(I, WhiskerEndpointSpace x₀ H))
    (hL0 : L 0 = mkWhiskerPath H α₀) (hLproj : ∀ t, endpointProjWh (L t) = ω t) :
    L 1 = mkWhiskerPath H (α₀.trans ω) := by
  have hEq : L = (whiskerLiftPath H α₀ ω).toContinuousMap :=
    (hasUniquePathLifting_iff _).mp hUPL L (whiskerLiftPath H α₀ ω).toContinuousMap
      (hL0.trans (whiskerLiftPath H α₀ ω).source.symm)
      (funext fun t ↦ (hLproj t).trans (endpointProjWh_whiskerLiftPath H α₀ ω t).symm)
  exact (DFunLike.congr_fun hEq 1).trans (whiskerLiftPath H α₀ ω).target

private lemma range_map_endpointProjWh_eq_conjSubgroup {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hUPL : HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H)))
    (e₀ : WhiskerEndpointSpace x₀ H) (α₀ : Path x₀ (endpointProjWh e₀))
    (he₀ : e₀ = mkWhiskerPath H α₀) :
    (FundamentalGroup.map ⟨endpointProjWh, continuous_endpointProjWh H⟩ e₀).range =
      conjSubgroup H α₀ := by
  ext g; obtain ⟨ω, rfl⟩ := surjective_loopToFundamentalGroup (endpointProjWh e₀) g
  rw [loopToFundamentalGroup_mem_conjSubgroup_iff]; constructor
  · rintro ⟨gE, hgE⟩; obtain ⟨Ω, rfl⟩ := surjective_loopToFundamentalGroup e₀ gE
    rw [map_loopToFundamentalGroup] at hgE
    have hEnd := endpoint_eq_mkWhiskerPath_of_hasUniquePathLifting hUPL α₀
      (Ω.map (continuous_endpointProjWh H)) Ω.toContinuousMap (Ω.source.trans he₀) (fun _ ↦ rfl)
    have hmem := mkWhiskerPath_eq_iff.mp (hEnd.symm.trans (Ω.target.trans he₀))
    rw [loopOfPair_def, ← loopToFundamentalGroup_def] at hmem
    rwa [loopToFundamentalGroup_eq_of_homotopic (((Path.Homotopic.refl α₀).hcomp
      (loopToFundamentalGroup_eq_iff.mp hgE)).hcomp (Path.Homotopic.refl α₀.symm))] at hmem
  · intro hmem
    have hEq' : mkWhiskerPath H α₀ = mkWhiskerPath H (α₀.trans ω) := by
      rw [eq_comm, mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def]; exact hmem
    let Ω : Path e₀ e₀ := (whiskerLiftPath H α₀ ω).cast he₀ (he₀.trans hEq')
    refine ⟨loopToFundamentalGroup Ω, ?_⟩; rw [map_loopToFundamentalGroup]
    exact congrArg loopToFundamentalGroup
      (Path.ext (funext fun t ↦ endpointProjWh_whiskerLiftPath H α₀ ω t))

/-- When `endpointProjWh` has unique path lifting, its induced fundamental-group homomorphism at the
canonical basepoint `[refl x₀]_H` has image equal to `H`. -/
theorem range_fundamentalGroupMap_endpointProjWh {X : Type*} [TopologicalSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hUPL : HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H))) :
    (FundamentalGroup.mapOfEq ⟨endpointProjWh, continuous_endpointProjWh H⟩
      (endpointProjWh_mkWhiskerPath H (Path.refl x₀))).range = H := by
  let e₀ := mkWhiskerPath H (Path.refl x₀)
  have he₀ : endpointProjWh e₀ = x₀ := endpointProjWh_mkWhiskerPath H (Path.refl x₀)
  ext g; obtain ⟨ω, rfl⟩ := surjective_loopToFundamentalGroup x₀ g; constructor
  · rintro ⟨gE, hgE⟩; obtain ⟨Ω, rfl⟩ := surjective_loopToFundamentalGroup e₀ gE
    rw [mapOfEq_loopToFundamentalGroup] at hgE
    have hEnd := endpoint_eq_mkWhiskerPath_of_hasUniquePathLifting hUPL (Path.refl x₀)
      ((Ω.map (continuous_endpointProjWh H)).cast he₀.symm he₀.symm) Ω.toContinuousMap Ω.source
      (fun _ ↦ rfl)
    have hEq' : mkWhiskerPath H ω = mkWhiskerPath H (Path.refl x₀) :=
      (mkWhiskerPath_eq_of_homotopic H ((Path.Homotopic.refl_trans ω).symm.trans
        ((Path.Homotopic.refl (Path.refl x₀)).hcomp
          (loopToFundamentalGroup_eq_iff.mp hgE).symm))).trans (hEnd.symm.trans Ω.target)
    have hmem := mkWhiskerPath_eq_iff.mp hEq'
    rwa [loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul] at hmem
  · intro hmem
    have hEq : mkWhiskerPath H ((Path.refl x₀).trans ω) = e₀ :=
      (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.refl_trans ω)).trans (by
        rw [mkWhiskerPath_eq_iff, loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul]
        exact hmem)
    let Ω : Path e₀ e₀ := (whiskerLiftPath H (Path.refl x₀) ω).cast rfl hEq.symm
    refine ⟨loopToFundamentalGroup Ω, ?_⟩; rw [mapOfEq_loopToFundamentalGroup]
    exact congrArg loopToFundamentalGroup
      (Path.ext (funext fun t ↦ endpointProjWh_whiskerLiftPath H (Path.refl x₀) ω t))

/-- The endpoint projection `endpointProjWh : WhiskerEndpointSpace x₀ H → X` is an `lpc₀`-covering
map if and only if it has the unique path lifting property. -/
theorem isLPC0CoveringMap_endpointProjWh_iff_hasUniquePathLifting {X : Type u}
    [TopologicalSpace X] {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} :
    IsLPC0CoveringMap (endpointProjWh (x₀ := x₀) (H := H)) ↔
      HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H)) := by
  refine ⟨IsLPC0CoveringMap.hasUniquePathLifting, fun hUPL ↦ ?_⟩; rw [isLPC0CoveringMap_def]
  refine ⟨continuous_endpointProjWh H, inferInstance, inferInstance,
    fun Y _ _ _ y₀ e₀ f hf hrange ↦ ?_⟩
  obtain ⟨α₀, he₀⟩ := exists_mkWhiskerPath_over H e₀
  rw [range_map_endpointProjWh_eq_conjSubgroup hUPL e₀ α₀ he₀] at hrange
  let fPath : ∀ {y : Y}, Path y₀ y → Path x₀ (f y) := fun γ ↦
    α₀.trans ((γ.map f.continuous).cast hf.symm rfl)
  have hfPath_indep : ∀ {y : Y} (γ₁ γ₂ : Path y₀ y),
      mkWhiskerPath H (fPath γ₁) = mkWhiskerPath H (fPath γ₂) := fun γ₁ γ₂ ↦ by
    rw [mkWhiskerPath_eq_iff, loopOfPair_trans_left]
    have hcast : ((γ₁.map f.continuous).cast hf.symm rfl).trans
        ((γ₂.map f.continuous).cast hf.symm rfl).symm =
        (((γ₁.trans γ₂.symm).map f.continuous).cast hf.symm hf.symm) := by
      ext t; simp [Path.trans_apply]
    rw [hcast, ← loopToFundamentalGroup_mem_conjSubgroup_iff,
      ← mapOfEq_loopToFundamentalGroup f hf (γ₁.trans γ₂.symm)]
    exact hrange ⟨loopToFundamentalGroup (γ₁.trans γ₂.symm), rfl⟩
  let F_fun : Y → WhiskerEndpointSpace x₀ H := fun y ↦
    mkWhiskerPath H (fPath (PathConnectedSpace.somePath y₀ y))
  have hF_any : ∀ {y : Y} (γ : Path y₀ y), F_fun y = mkWhiskerPath H (fPath γ) := fun γ ↦
    hfPath_indep (PathConnectedSpace.somePath y₀ _) γ
  have hF_cont : Continuous F_fun := by
    rw [continuous_iff_continuousAt]; intro y
    let γ := PathConnectedSpace.somePath y₀ y
    rw [ContinuousAt, hF_any γ, (hasBasis_nhds_mkWhiskerPath_open H (fPath γ)).tendsto_right_iff]
    rintro U ⟨hU, hfyU⟩
    have hW_nhds : pathComponentIn (f ⁻¹' U) y ∈ 𝓝 y :=
      ((hU.preimage f.continuous).pathComponentIn y).mem_nhds (mem_pathComponentIn_self hfyU)
    refine Filter.mem_of_superset hW_nhds fun y' ⟨ξ, hξ⟩ ↦ ?_
    change F_fun y' ∈ whiskerSetWh H (fPath γ) U
    rw [hF_any (γ.trans ξ), mem_whiskerSetWh_iff]
    refine ⟨f y', ξ.map f.continuous, fun _ ⟨t, ht⟩ ↦ ht ▸ hξ t, ?_⟩
    have htr : fPath (γ.trans ξ) =
        α₀.trans (((γ.map f.continuous).cast hf.symm rfl).trans (ξ.map f.continuous)) := by
      ext t; simp [fPath, Path.trans_apply]
    exact htr ▸ mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_assoc _ _ _).symm
  let F : C(Y, WhiskerEndpointSpace x₀ H) := ⟨F_fun, hF_cont⟩
  have hF0 : F y₀ = e₀ := by
    change F_fun y₀ = e₀
    rw [hF_any (Path.refl y₀), he₀, ← mkWhiskerPath_cast H (fPath (Path.refl y₀)) hf.symm]
    have heq : (fPath (Path.refl y₀)).cast rfl hf.symm =
        α₀.trans (Path.refl (endpointProjWh e₀)) := by ext t; simp [fPath, Path.trans_apply, hf]
    exact heq ▸ mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl α₀)
  refine ⟨F, ⟨hF0, funext fun _ ↦ endpointProjWh_mkWhiskerPath H _⟩, fun F' ⟨hF'0, hF'p⟩ ↦ ?_⟩
  apply ContinuousMap.ext; intro y
  let γ := PathConnectedSpace.somePath y₀ y
  have hEnd := endpoint_eq_mkWhiskerPath_of_hasUniquePathLifting hUPL α₀
    ((γ.map f.continuous).cast hf.symm rfl) (F'.comp γ.toContinuousMap)
    ((congrArg F' γ.source).trans (hF'0.trans he₀)) (fun t ↦ congrFun hF'p (γ t))
  exact ((congrArg F' γ.target).symm.trans hEnd).trans (hF_any γ).symm

/-! #### Converging fan space for Brazas's open-map argument -/

private abbrev Ipos : Type := {t : I // (0 : I) < t}

private lemma locallyPathConnectedSpace_ipos : LocallyPathConnectedSpace Ipos := by
  have _ : LocallyPathConnectedSpace I := locallyPathConnectedSpace_unitInterval
  exact (isOpen_Ioi (a := (0 : I))).locallyPathConnectedSpace

private abbrev OpenNhds {X : Type v} [TopologicalSpace X] (x₁ : X) : Type v :=
  {U : Set X // IsOpen U ∧ x₁ ∈ U}

private inductive FanSpace {X : Type v} [TopologicalSpace X] (x₁ : X) : Type v
  | apex : FanSpace x₁
  | pt (U : OpenNhds x₁) (t : Ipos) : FanSpace x₁

private def isOpenFan {X : Type v} [TopologicalSpace X] {x₁ : X}
    (S : Set (FanSpace x₁)) : Prop :=
  (∀ U : OpenNhds x₁, IsOpen {t : Ipos | FanSpace.pt U t ∈ S}) ∧
    (FanSpace.apex ∈ S →
      (∀ U : OpenNhds x₁, ∃ δ : ℝ, 0 < δ ∧ ∀ t : Ipos, (t.1 : ℝ) < δ → FanSpace.pt U t ∈ S) ∧
      ∃ U₀ : OpenNhds x₁, ∀ U : OpenNhds x₁, U.1 ⊆ U₀.1 → ∀ t : Ipos, FanSpace.pt U t ∈ S)

private instance instTopologicalSpaceFanSpace {X : Type v} [TopologicalSpace X] (x₁ : X) :
    TopologicalSpace (FanSpace x₁) where
  IsOpen := isOpenFan
  isOpen_univ := ⟨fun _ ↦ isOpen_univ, fun _ ↦
    ⟨fun _ ↦ ⟨1, zero_lt_one, fun _ _ ↦ trivial⟩,
      ⟨⟨univ, isOpen_univ, mem_univ x₁⟩, fun _ _ _ ↦ trivial⟩⟩⟩
  isOpen_inter S₁ S₂ h₁ h₂ := by
    refine ⟨fun U ↦ (h₁.1 U).inter (h₂.1 U), fun ⟨hn₁, hn₂⟩ ↦ ?_⟩
    obtain ⟨hδ₁, U₁, hU₁⟩ := h₁.2 hn₁
    obtain ⟨hδ₂, U₂, hU₂⟩ := h₂.2 hn₂
    refine ⟨fun U ↦ ?_, ⟨⟨U₁.1 ∩ U₂.1, U₁.2.1.inter U₂.2.1, ⟨U₁.2.2, U₂.2.2⟩⟩,
      fun U hU t ↦ ⟨hU₁ U (hU.trans inter_subset_left) t,
        hU₂ U (hU.trans inter_subset_right) t⟩⟩⟩
    obtain ⟨δ₁, hδ₁_pos, hS₁⟩ := hδ₁ U
    obtain ⟨δ₂, hδ₂_pos, hS₂⟩ := hδ₂ U
    exact ⟨min δ₁ δ₂, lt_min hδ₁_pos hδ₂_pos, fun t ht ↦
      ⟨hS₁ t (ht.trans_le (min_le_left _ _)), hS₂ t (ht.trans_le (min_le_right _ _))⟩⟩
  isOpen_sUnion 𝒮 h𝒮 := by
    refine ⟨fun U ↦ ?_, fun ⟨S₀, hS₀, hn₀⟩ ↦ ?_⟩
    · have heq : {t : Ipos | FanSpace.pt U t ∈ ⋃₀ 𝒮} =
          ⋃ S ∈ 𝒮, {t : Ipos | FanSpace.pt U t ∈ S} := by
        ext t; simp only [mem_ofPred_eq, mem_sUnion, mem_iUnion, exists_prop]
      rw [heq]; exact isOpen_biUnion fun S hS ↦ (h𝒮 S hS).1 U
    · obtain ⟨hδ, U₀, hU₀⟩ := (h𝒮 S₀ hS₀).2 hn₀
      refine ⟨fun U ↦ ?_, ⟨U₀, fun U hU t ↦ ⟨S₀, hS₀, hU₀ U hU t⟩⟩⟩
      obtain ⟨δ, hδ_pos, hS⟩ := hδ U
      exact ⟨δ, hδ_pos, fun t ht ↦ ⟨S₀, hS₀, hS t ht⟩⟩

private def fanEmb {X : Type v} [TopologicalSpace X] {x₁ : X} (U : OpenNhds x₁) (t : Ipos) :
    FanSpace x₁ := FanSpace.pt U t

private lemma isOpenEmbedding_fanEmb {X : Type v} [TopologicalSpace X] {x₁ : X}
    (U : OpenNhds x₁) : IsOpenEmbedding (fanEmb U) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap ?_ ?_ ?_
  · rw [continuous_def]; intro S hS; exact hS.1 U
  · intro t₁ t₂ h; exact (FanSpace.pt.inj h).2
  · intro V hV
    refine ⟨fun U' ↦ ?_, fun ⟨_, _, h⟩ ↦ by cases h⟩
    by_cases hUU' : U = U'
    · subst hUU'
      have heq : {t : Ipos | FanSpace.pt U t ∈ fanEmb U '' V} = V := by
        ext t; simp [fanEmb]
      rwa [heq]
    · have heq : {t : Ipos | FanSpace.pt U' t ∈ fanEmb U '' V} = ∅ := by
        ext t; simp [fanEmb, hUU']
      rw [heq]; exact isOpen_empty

private def fanArmFun {X : Type v} [TopologicalSpace X] {x₁ : X} (U : OpenNhds x₁) (s : I) :
    FanSpace x₁ :=
  if hs : (0 : I) < s then FanSpace.pt U ⟨s, hs⟩ else FanSpace.apex

private lemma continuous_fanArmFun {X : Type v} [TopologicalSpace X] {x₁ : X}
    (U : OpenNhds x₁) : Continuous (fanArmFun U) := by
  rw [continuous_def]; intro S hS; rw [isOpen_iff_mem_nhds]; intro s hsS
  change fanArmFun U s ∈ S at hsS
  by_cases hs : (0 : I) < s
  · have hmem : (⟨s, hs⟩ : Ipos) ∈ {t : Ipos | FanSpace.pt U t ∈ S} := by
      simpa [fanArmFun, hs] using hsS
    have hOpenSub : IsOpen (Subtype.val '' {t : Ipos | FanSpace.pt U t ∈ S}) :=
      (isOpen_Ioi (a := (0 : I))).isOpenMap_subtype_val _ (hS.1 U)
    refine Filter.mem_of_superset (hOpenSub.mem_nhds ⟨⟨s, hs⟩, hmem, rfl⟩) ?_
    rintro _ ⟨⟨r, hr⟩, hrS, rfl⟩; change fanArmFun U r ∈ S; simpa [fanArmFun, hr] using hrS
  · obtain rfl : s = 0 := le_antisymm (not_lt.mp hs) s.2.1
    have hapex : (FanSpace.apex : FanSpace x₁) ∈ S := by simpa [fanArmFun] using hsS
    obtain ⟨δ, hδ_pos, hδS⟩ := (hS.2 hapex).1 U
    have hOpenIio : IsOpen {r : I | (r : ℝ) < δ} := isOpen_Iio.preimage continuous_subtype_val
    refine Filter.mem_of_superset (hOpenIio.mem_nhds (by simpa using hδ_pos)) fun r hr ↦ ?_
    change fanArmFun U r ∈ S
    by_cases hr_pos : (0 : I) < r
    · simpa [fanArmFun, hr_pos] using hδS ⟨r, hr_pos⟩ hr
    · obtain rfl : r = 0 := le_antisymm (not_lt.mp hr_pos) r.2.1
      simpa [fanArmFun] using hapex

private def fanRadialPath {X : Type v} [TopologicalSpace X] {x₁ : X} (U : OpenNhds x₁)
    (t : Ipos) : Path (FanSpace.apex : FanSpace x₁) (FanSpace.pt U t) where
  toFun s := fanArmFun U (s * t.1)
  continuous_toFun := (continuous_fanArmFun U).comp
    (continuous_mul_unitInterval.comp (continuous_id.prodMk continuous_const))
  source' := by simp [fanArmFun]
  target' := by simp [fanArmFun, t.2]

private def fanApexBasicOpen {X : Type v} [TopologicalSpace X] {x₁ : X}
    (U₀ : OpenNhds x₁) (δ : OpenNhds x₁ → ℝ) : Set (FanSpace x₁) :=
  {z | match z with | .apex => True | .pt U t => U.1 ⊆ U₀.1 ∨ (t.1 : ℝ) < δ U}

private lemma isOpen_fanApexBasicOpen {X : Type v} [TopologicalSpace X] {x₁ : X}
    (U₀ : OpenNhds x₁) {δ : OpenNhds x₁ → ℝ} (hδ : ∀ U, 0 < δ U) :
    IsOpen (fanApexBasicOpen U₀ δ) := by
  refine ⟨fun U ↦ ?_, fun _ ↦ ⟨fun U ↦ ⟨δ U, hδ U, fun _ ht ↦ Or.inr ht⟩,
    ⟨U₀, fun _ hU _ ↦ Or.inl hU⟩⟩⟩
  by_cases hU : U.1 ⊆ U₀.1
  · convert isOpen_univ using 1; ext t; exact ⟨fun _ ↦ trivial, fun _ ↦ Or.inl hU⟩
  · have heq : {t : Ipos | FanSpace.pt U t ∈ fanApexBasicOpen U₀ δ} =
        {t : Ipos | (t.1 : ℝ) < δ U} := by ext t; exact ⟨fun h ↦ h.resolve_left hU, Or.inr⟩
    rw [heq]; exact isOpen_Iio.preimage (continuous_subtype_val.comp continuous_subtype_val)

private instance instLocallyPathConnectedSpaceFanSpace {X : Type v} [TopologicalSpace X]
    (x₁ : X) : LocallyPathConnectedSpace (FanSpace x₁) where
  path_connected_basis z := hasBasis_self.mpr fun M hM ↦ by
    cases z with
    | pt U t =>
      have _ : LocallyPathConnectedSpace Ipos := locallyPathConnectedSpace_ipos
      have hEmb := isOpenEmbedding_fanEmb U
      obtain ⟨N, ⟨hN_open, htN, hN_pc⟩, hNM⟩ :=
        (isOpen_isPathConnected_basis t).mem_iff.mp
          (hEmb.continuous.continuousAt.preimage_mem_nhds hM)
      exact ⟨fanEmb U '' N, (hEmb.isOpenMap N hN_open).mem_nhds ⟨t, htN, rfl⟩,
        hN_pc.image hEmb.continuous, image_subset_iff.mpr hNM⟩
    | apex =>
      obtain ⟨S, hSM, hS_open, hapex⟩ := mem_nhds_iff.mp hM
      obtain ⟨hδ_ex, U₀, hU₀⟩ := hS_open.2 hapex
      choose δ hδ_pos hδS using hδ_ex
      let B := fanApexBasicOpen U₀ δ
      have hBS : B ⊆ S := by
        rintro (_ | ⟨U, t⟩) hz; · exact hapex
        · exact hz.elim (fun hU ↦ hU₀ U hU t) (hδS U t)
      refine ⟨B, (isOpen_fanApexBasicOpen U₀ hδ_pos).mem_nhds trivial,
        ⟨.apex, trivial, ?_⟩, hBS.trans hSM⟩
      rintro (_ | ⟨U, t⟩) hz; · exact JoinedIn.refl trivial
      refine ⟨fanRadialPath U t, fun s ↦ ?_⟩; change fanArmFun U (s * t.1) ∈ B
      by_cases hs : (0 : I) < s * t.1
      · simp only [fanArmFun, hs, ↓reduceDIte]
        exact hz.imp id ((mul_le_of_le_one_left t.1.2.1 s.2.2).trans_lt ·)
      · simp [fanArmFun, hs, B, fanApexBasicOpen]

private instance instContractibleSpaceFanSpace {X : Type v} [TopologicalSpace X] (x₁ : X) :
    ContractibleSpace (FanSpace x₁) := by
  let R : I × FanSpace x₁ → FanSpace x₁ := fun rz ↦
    match rz.2 with | .apex => .apex | .pt U t => fanArmFun U (rz.1 * t.1)
  have hR_cont : Continuous R := by
    rw [continuous_def]; intro S hS; rw [isOpen_iff_mem_nhds]; rintro ⟨r₀, z₀⟩ hrzS
    cases z₀ with
    | pt U t₀ =>
      let prodEmb : I × Ipos → I × FanSpace x₁ := Prod.map id (fanEmb U)
      have hOpenEmb : IsOpenEmbedding prodEmb :=
        (IsOpenEmbedding.id (X := I)).prodMap (isOpenEmbedding_fanEmb U)
      let g : I × Ipos → FanSpace x₁ := fun rt ↦ fanArmFun U (rt.1 * rt.2.1)
      have hg_cont : Continuous g := (continuous_fanArmFun U).comp
        (continuous_mul_unitInterval.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)))
      refine Filter.mem_of_superset
        ((hOpenEmb.isOpenMap _ (hS.preimage hg_cont)).mem_nhds ⟨(r₀, t₀), hrzS, rfl⟩) ?_
      rintro _ ⟨⟨_, _⟩, hrt, rfl⟩; exact hrt
    | apex =>
      have hapex : (FanSpace.apex : FanSpace x₁) ∈ S := hrzS
      obtain ⟨hδ_ex, U₀, hU₀⟩ := hS.2 hapex
      choose δ hδ_pos hδS using hδ_ex
      have hB_open : IsOpen ((univ : Set I) ×ˢ fanApexBasicOpen U₀ δ) :=
        isOpen_univ.prod (isOpen_fanApexBasicOpen U₀ hδ_pos)
      refine Filter.mem_of_superset (hB_open.mem_nhds ⟨trivial, trivial⟩) ?_
      rintro ⟨r, _ | ⟨U, t⟩⟩ ⟨_, hzB⟩; · exact hapex
      change fanArmFun U (r * t.1) ∈ S
      by_cases hr : (0 : I) < r * t.1
      · simp only [fanArmFun, hr, ↓reduceDIte]
        have hle : ((r * t.1 : I) : ℝ) ≤ (t.1 : ℝ) := mul_le_of_le_one_left t.1.2.1 r.2.2
        exact hzB.elim (fun hU ↦ hU₀ U hU ⟨r * t.1, hr⟩)
          (fun ht ↦ hδS U ⟨r * t.1, hr⟩ (hle.trans_lt ht))
      · simp [fanArmFun, hr, hapex]
  refine (contractible_iff_id_nullhomotopic (FanSpace x₁)).mpr ⟨.apex, ⟨{
    toFun := fun rz ↦ R (unitInterval.symm rz.1, rz.2)
    continuous_toFun := hR_cont.comp
      ((unitInterval.continuous_symm.comp continuous_fst).prodMk continuous_snd)
    map_zero_left := fun z ↦ by
      cases z with
      | apex => rfl
      | pt _ t => dsimp only [R]; rw [unitInterval.symm_zero, one_mul]; simp [fanArmFun, t.2]
    map_one_left := fun z ↦ by
      cases z with
      | apex => rfl
      | pt _ _ => dsimp only [R]; rw [unitInterval.symm_one, zero_mul]; simp [fanArmFun] }⟩⟩

/-- Every `lpc₀`-covering map `p : E → X` with `p e₀ = x₀` is homeomorphic over `X` to
`WhiskerEndpointSpace x₀ H`, where `H = p_* π₁(E, e₀)`. -/
def lpc0CoveringHomeomorphEndpointWh {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p) (e₀ : E) {x₀ : X}
    (he₀ : p e₀ = x₀) :
    E ≃ₜ WhiskerEndpointSpace x₀ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range := by
  have _ : PathConnectedSpace E := hp.pathConnectedSpace
  have _ : LocallyPathConnectedSpace E := hp.locallyPathConnectedSpace
  let H : Subgroup (FundamentalGroup X x₀) :=
    (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range
  let projPath : ∀ {e : E}, Path e₀ e → Path x₀ (p e) := fun γ ↦
    (γ.map hp.continuous).cast he₀.symm rfl
  have h_indep : ∀ {e : E} (γ₁ γ₂ : Path e₀ e),
      mkWhiskerPath H (projPath γ₁) = mkWhiskerPath H (projPath γ₂) := fun γ₁ γ₂ ↦ by
    rw [mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def]
    have hcast : (projPath γ₁).trans (projPath γ₂).symm =
        (((γ₁.trans γ₂.symm).map hp.continuous).cast he₀.symm he₀.symm) := by
      ext t; simp [projPath, Path.trans_apply]
    rw [hcast, ← mapOfEq_loopToFundamentalGroup ⟨p, hp.continuous⟩ he₀ (γ₁.trans γ₂.symm)]
    exact ⟨loopToFundamentalGroup (γ₁.trans γ₂.symm), rfl⟩
  let Φ : E → WhiskerEndpointSpace x₀ H := fun e ↦
    mkWhiskerPath H (projPath (PathConnectedSpace.somePath e₀ e))
  have hΦ_any : ∀ {e : E} (γ : Path e₀ e), Φ e = mkWhiskerPath H (projPath γ) := fun γ ↦
    h_indep (PathConnectedSpace.somePath e₀ _) γ
  have hΦ_lift : ∀ {e₁ : E} (γ₁ : Path e₀ e₁) {y : X} (β : Path (p e₁) y) (Γ : C(I, E)),
      Γ 0 = e₁ → p ∘ Γ = β.toContinuousMap →
      Φ (Γ 1) = mkWhiskerPath H ((projPath γ₁).trans β) := by
    intro e₁ γ₁ y β Γ hΓ0 hΓp
    let γ_lift : Path e₁ (Γ 1) := (⟨Γ, rfl, rfl⟩ : Path (Γ 0) (Γ 1)).cast hΓ0.symm rfl
    rw [hΦ_any (γ₁.trans γ_lift)]
    have hy : p (Γ 1) = y := (congrFun hΓp 1).trans β.target
    have hcast : projPath (γ₁.trans γ_lift) = ((projPath γ₁).trans β).cast rfl hy := by
      ext t; simp only [projPath, γ_lift, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.trans_apply]
      split_ifs with ht <;> [rfl; exact congrFun hΓp _]
    rw [hcast, mkWhiskerPath_cast]
  have hΦ_cont : Continuous Φ := by
    rw [continuous_iff_continuousAt]; intro e
    let γ := PathConnectedSpace.somePath e₀ e
    rw [ContinuousAt, hΦ_any γ, (hasBasis_nhds_mkWhiskerPath_open H (projPath γ)).tendsto_right_iff]
    rintro U ⟨hU, hpeU⟩
    have hW_nhds : pathComponentIn (p ⁻¹' U) e ∈ 𝓝 e :=
      ((hU.preimage hp.continuous).pathComponentIn e).mem_nhds (mem_pathComponentIn_self hpeU)
    refine Filter.mem_of_superset hW_nhds fun e' ⟨ξ, hξ⟩ ↦ ?_
    change Φ e' ∈ whiskerSetWh H (projPath γ) U
    rw [hΦ_any (γ.trans ξ), mem_whiskerSetWh_iff]
    refine ⟨p e', ξ.map hp.continuous, fun _ ⟨t, ht⟩ ↦ ht ▸ hξ t, ?_⟩
    congr 1; ext t; simp [projPath, Path.trans_apply]
  have hΦ_inj : Function.Injective Φ := by
    intro e₁ e₂ hEq
    let γ₁ := PathConnectedSpace.somePath e₀ e₁; let γ₂ := PathConnectedSpace.somePath e₀ e₂
    have hpe : p e₁ = p e₂ := by
      have h := congrArg endpointProjWh hEq
      rwa [hΦ_any γ₁, hΦ_any γ₂, endpointProjWh_mkWhiskerPath, endpointProjWh_mkWhiskerPath] at h
    rw [hΦ_any γ₁, hΦ_any γ₂, ← mkWhiskerPath_cast H (projPath γ₂) hpe, mkWhiskerPath_eq_iff] at hEq
    obtain ⟨gE, hgE⟩ := hEq; obtain ⟨δ, rfl⟩ := surjective_loopToFundamentalGroup e₀ gE
    rw [mapOfEq_loopToFundamentalGroup, loopOfPair_def, ← loopToFundamentalGroup_def,
      loopToFundamentalGroup_eq_iff] at hgE
    have hHom₁ : (((δ.map hp.continuous).cast he₀.symm he₀.symm).trans
        ((projPath γ₂).cast rfl hpe)).Homotopic (projPath γ₁) :=
      (hgE.hcomp (Path.Homotopic.refl ((projPath γ₂).cast rfl hpe))).trans
        ((Path.Homotopic.trans_assoc _ _ _).trans
          (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.symm_trans _)))
    have hHom₂ : ((γ₁.map hp.continuous).cast rfl hpe.symm).Homotopic
        ((δ.trans γ₂).map hp.continuous) := by
      have hHom₃ := hHom₁.symm.pathCast he₀ hpe.symm
      have hcL : (projPath γ₁).cast he₀ hpe.symm =
          (γ₁.map hp.continuous).cast rfl hpe.symm := by ext t; rfl
      have hcR : ((((δ.map hp.continuous).cast he₀.symm he₀.symm).trans
          ((projPath γ₂).cast rfl hpe)).cast he₀ hpe.symm) =
          (δ.trans γ₂).map hp.continuous := by ext t; simp [projPath, Path.trans_apply]
      rwa [hcL, hcR] at hHom₃
    exact hp.endpoint_eq_of_homotopic_map γ₁ (δ.trans γ₂) hpe hHom₂
  have hΦ_surj : Function.Surjective Φ := fun q ↦ by
    obtain ⟨x, α, rfl⟩ := exists_mkWhiskerPath_eq H q
    let α_cast : Path (p e₀) x := α.cast he₀ rfl
    obtain ⟨Γ, ⟨hΓ0, hΓp⟩, _⟩ := hp.existsUnique_path_lift e₀ α_cast.toContinuousMap α_cast.source
    have h1 := hΦ_lift (Path.refl e₀) α_cast Γ hΓ0 hΓp
    have htr : (projPath (Path.refl e₀)).trans α_cast = (Path.refl x₀).trans α := by
      ext t; simp only [projPath, α_cast, Path.cast_coe, Path.map_coe, Function.comp_apply,
        Path.trans_apply, Path.refl_apply]; split_ifs <;> [exact he₀; rfl]
    exact ⟨Γ 1, (htr ▸ h1).trans (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.refl_trans α))⟩
  have hΦ_open : IsOpenMap Φ := by
    intro O hO; rw [isOpen_iff_mem_nhds]; rintro _ ⟨e₁, he₁O, rfl⟩
    let x₁ := p e₁; let γ₁ := PathConnectedSpace.somePath e₀ e₁; let α := projPath γ₁
    by_contra h_not_nhds
    have h_no_whisker : ∀ U : OpenNhds x₁, ¬ (whiskerSetWh H α U.1 ⊆ Φ '' O) := fun U hsub ↦
      h_not_nhds (Filter.mem_of_superset
        ((isOpen_whiskerSetWh α U.2.1 U.2.2).mem_nhds
          ((hΦ_any γ₁) ▸ mem_whiskerSetWh_self H α U.2.2)) hsub)
    have h_bad : ∀ U : OpenNhds x₁, ∃ (y : X) (β : Path x₁ y) (β_tilde : C(I, E)),
        range β ⊆ U.1 ∧ β_tilde 0 = e₁ ∧ p ∘ β_tilde = β.toContinuousMap ∧ β_tilde 1 ∉ O := by
      intro U
      obtain ⟨q, hqW, hqO⟩ := not_subset.mp (h_no_whisker U)
      obtain ⟨y, β, hβU, rfl⟩ := mem_whiskerSetWh_iff.mp hqW
      obtain ⟨β_tilde, ⟨hβ0, hβp⟩, _⟩ := hp.existsUnique_path_lift e₁ β.toContinuousMap β.source
      exact ⟨y, β, β_tilde, hβU, hβ0, hβp,
        fun h1O ↦ hqO ⟨β_tilde 1, h1O, hΦ_lift γ₁ β β_tilde hβ0 hβp⟩⟩
    choose y β β_tilde hβU hβ0 hβp hβ1_notO using h_bad
    let fanFun : FanSpace x₁ → X := fun | .apex => x₁ | .pt U t => β U t.1
    have hfan_cont : Continuous fanFun := by
      rw [continuous_def]; intro W hW
      refine ⟨fun U ↦ hW.preimage ((β U).continuous.comp continuous_subtype_val),
        fun hx₁W ↦ ⟨fun U ↦ ?_,
          ⟨⟨W, hW, hx₁W⟩, fun U hUW t ↦ hUW (hβU U (mem_range_self t.1))⟩⟩⟩
      have h0_mem : (0 : I) ∈ (β U) ⁻¹' W := by change β U 0 ∈ W; rw [(β U).source]; exact hx₁W
      obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp (hW.preimage (β U).continuous) 0 h0_mem
      refine ⟨δ, hδ_pos, fun t ht ↦ hball ?_⟩
      rwa [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero,
        abs_of_nonneg t.1.2.1]
    obtain ⟨F, ⟨hF0, hFp⟩, _⟩ := existsUnique_lift_of_simplyConnected_ulift hp
      (Homeomorph.ulift : ULift.{max u v} (FanSpace x₁) ≃ₜ FanSpace x₁)
      .apex e₁ ⟨fanFun, hfan_cont⟩ rfl
    have hapex_FO : (FanSpace.apex : FanSpace x₁) ∈ F ⁻¹' O := by change F .apex ∈ O; rwa [hF0]
    obtain ⟨_, U₀, hU₀⟩ := (hO.preimage F.continuous).2 hapex_FO
    let t₁ : Ipos := ⟨1, zero_lt_one⟩
    have hArm_eq : F.comp (fanRadialPath U₀ t₁).toContinuousMap = β_tilde U₀ := by
      refine (hasUniquePathLifting_iff p).mp hp.hasUniquePathLifting _ (β_tilde U₀) ?_ ?_
      · change F (fanRadialPath U₀ t₁ 0) = β_tilde U₀ 0
        rw [(fanRadialPath U₀ t₁).source, hF0, hβ0 U₀]
      · ext s; rw [Function.comp_apply, congrFun (hβp U₀) s]
        change p (F (fanArmFun U₀ (s * 1))) = β U₀ s; rw [mul_one]
        have hpF := congrFun hFp (fanArmFun U₀ s)
        change p (F (fanArmFun U₀ s)) = fanFun (fanArmFun U₀ s) at hpF; rw [hpF]
        by_cases hs : (0 : I) < s
        · simp [fanArmFun, hs, fanFun]
        · obtain rfl : s = 0 := le_antisymm (not_lt.mp hs) s.2.1
          simp [fanArmFun, fanFun, (β U₀).source]
    have h1_eq : F (.pt U₀ t₁) = β_tilde U₀ 1 := by
      have h := DFunLike.congr_fun hArm_eq 1
      change F (fanRadialPath U₀ t₁ 1) = β_tilde U₀ 1 at h
      rwa [(fanRadialPath U₀ t₁).target] at h
    exact hβ1_notO U₀ (h1_eq ▸ hU₀ U₀ Subset.rfl t₁)
  exact (Equiv.ofBijective Φ ⟨hΦ_inj, hΦ_surj⟩).toHomeomorphOfContinuousOpen hΦ_cont hΦ_open

@[simp, grind =] theorem lpc0CoveringHomeomorphEndpointWh_basepoint {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p) (e₀ : E)
    {x₀ : X} (he₀ : p e₀ = x₀) :
    lpc0CoveringHomeomorphEndpointWh hp e₀ he₀ e₀ =
      mkWhiskerPath (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range (Path.refl x₀) := by
  have _ : PathConnectedSpace E := hp.pathConnectedSpace
  change mkWhiskerPath _ (((PathConnectedSpace.somePath e₀ e₀).map hp.continuous).cast
      he₀.symm rfl) = _
  rw [← mkWhiskerPath_cast _
    (((PathConnectedSpace.somePath e₀ e₀).map hp.continuous).cast he₀.symm rfl) he₀.symm]
  have hcast : (((PathConnectedSpace.somePath e₀ e₀).map hp.continuous).cast he₀.symm rfl).cast
      rfl he₀.symm =
      ((PathConnectedSpace.somePath e₀ e₀).map hp.continuous).cast he₀.symm he₀.symm := by
    ext t; rfl
  rw [hcast, mkWhiskerPath_eq_iff, loopOfPair_loops, loopToFundamentalGroup_refl, inv_one,
    one_mul, ← mapOfEq_loopToFundamentalGroup ⟨p, hp.continuous⟩ he₀
      (PathConnectedSpace.somePath e₀ e₀)]
  exact ⟨loopToFundamentalGroup (PathConnectedSpace.somePath e₀ e₀), rfl⟩

@[simp, grind =] theorem endpointProjWh_lpc0CoveringHomeomorphEndpointWh {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p) (e₀ : E)
    {x₀ : X} (he₀ : p e₀ = x₀) (e : E) :
    endpointProjWh (lpc0CoveringHomeomorphEndpointWh hp e₀ he₀ e) = p e := by
  exact endpointProjWh_mkWhiskerPath _ _

/-- Induced fiber homeomorphism `(p ⁻¹' {x}) ≃ₜ WhiskerFiber x₀ H x` for an `lpc₀`-covering map
`p : E → X` with `p e₀ = x₀` and `H = p_* π₁(E, e₀)`. -/
def lpc0CoveringFiberHomeomorph {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p) (e₀ : E) {x₀ : X}
    (he₀ : p e₀ = x₀) (x : X) :
    (p ⁻¹' {x}) ≃ₜ WhiskerFiber x₀ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range x where
  toFun e := ⟨lpc0CoveringHomeomorphEndpointWh hp e₀ he₀ e.1, by
    simpa only [mem_preimage, mem_singleton_iff,
      endpointProjWh_lpc0CoveringHomeomorphEndpointWh] using e.2⟩
  invFun q := ⟨(lpc0CoveringHomeomorphEndpointWh hp e₀ he₀).symm q.1, by
    have h := endpointProjWh_lpc0CoveringHomeomorphEndpointWh hp e₀ he₀
      ((lpc0CoveringHomeomorphEndpointWh hp e₀ he₀).symm q.1)
    rw [Homeomorph.apply_symm_apply] at h; exact h.symm.trans q.2⟩
  left_inv e := Subtype.ext (Homeomorph.symm_apply_apply _ _)
  right_inv q := Subtype.ext (Homeomorph.apply_symm_apply _ _)
  continuous_toFun := Continuous.subtype_mk
    ((lpc0CoveringHomeomorphEndpointWh hp e₀ he₀).continuous.comp continuous_subtype_val) _
  continuous_invFun := Continuous.subtype_mk
    ((lpc0CoveringHomeomorphEndpointWh hp e₀ he₀).continuous_symm.comp continuous_subtype_val) _

@[simp, grind =] theorem coe_lpc0CoveringFiberHomeomorph {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X} (hp : IsLPC0CoveringMap p) (e₀ : E)
    {x₀ : X} (he₀ : p e₀ = x₀) (x : X) (e : p ⁻¹' {x}) :
    (lpc0CoveringFiberHomeomorph hp e₀ he₀ x e :
      WhiskerEndpointSpace x₀ (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀).range) =
      lpc0CoveringHomeomorphEndpointWh hp e₀ he₀ e.1 := by rfl

end LPC0Coverings

/-! ### Semicovering maps and Fischer–Zastrow's open-subgroup criterion -/

section Semicoverings

/-- Every semicovering map has the unique path lifting property. -/
theorem IsSemicoveringMap.hasUniquePathLifting {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hs : IsSemicoveringMap p) : HasUniquePathLifting p := by
  rw [hasUniquePathLifting_def]; intro e α β hα hβ hp_eq
  let γα : BasedPath e := ⟨α, hα⟩; let γβ : BasedPath e := ⟨β, hβ⟩
  have hbp : basedPathMap hs.continuous e γα = basedPathMap hs.continuous e γβ := by
    ext t; rw [basedPathMap_apply_coe, basedPathMap_apply_coe]; exact congrFun hp_eq t
  exact congrArg Subtype.val ((hs.isHomeomorph_basedPathMap e).injective hbp)

/-- Every path `γ : Path (p e) y` lifts uniquely along a semicovering map `p` to a based path
starting at `e`. -/
theorem IsSemicoveringMap.existsUnique_path_lift {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hs : IsSemicoveringMap p) (e : E) {y : X}
    (γ : Path (p e) y) : ∃! γ_tilde : BasedPath e, ∀ t, p (γ_tilde t) = γ t := by
  obtain ⟨γ_tilde, hγ, h_uniq⟩ :=
    (hs.isHomeomorph_basedPathMap e).bijective.existsUnique (BasedPath.ofPath γ)
  refine ⟨γ_tilde, fun t ↦ ?_, fun η hη ↦ h_uniq η ?_⟩
  · simpa only [basedPathMap_apply_coe, BasedPath.ofPath_apply] using DFunLike.congr_fun hγ t
  · ext t; simp only [basedPathMap_apply_coe, BasedPath.ofPath_apply]; exact hη t

/-- Every semicovering map induces an injective homomorphism on fundamental groups. -/
theorem IsSemicoveringMap.injective_fundamentalGroupMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hs : IsSemicoveringMap p) (e₀ : E) {x₀ : X}
    (hp : p e₀ = x₀) : Function.Injective (FundamentalGroup.mapOfEq ⟨p, hs.continuous⟩ hp) := by
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]; intro g hg
  obtain ⟨ω_tilde, rfl⟩ := surjective_loopToFundamentalGroup e₀ g
  rw [MonoidHom.mem_ker, mapOfEq_loopToFundamentalGroup, ← loopToFundamentalGroup_refl x₀,
    loopToFundamentalGroup_eq_iff] at hg
  have hHom : (ω_tilde.map hs.continuous).Homotopic (Path.refl (p e₀)) := by
    have h1 := hg.pathCast hp hp
    have hc1 : (((ω_tilde.map hs.continuous).cast hp.symm hp.symm).cast hp hp) =
        ω_tilde.map hs.continuous := rfl
    have hc2 : (Path.refl x₀).cast hp hp = Path.refl (p e₀) := by ext t; exact hp.symm
    rwa [hc1, hc2] at h1
  obtain ⟨F⟩ := hHom
  let Φ_base : PathHomotopySquare (p e₀) :=
    ⟨F.toContinuousMap, ⟨fun s ↦ F.source s, fun s ↦ (F.target s).trans (F.target 0).symm⟩⟩
  obtain ⟨Φ_lift, hΦ⟩ := (hs.isHomeomorph_pathHomotopySquareMap e₀).surjective Φ_base
  let K := Φ_lift.1
  have hUPL := (hasUniquePathLifting_iff p).mp hs.hasUniquePathLifting
  have hKp : ∀ st : I × I, p (K st) = F st := fun st ↦ by
    have h := DFunLike.congr_fun (congrArg Subtype.val hΦ) st
    rwa [pathHomotopySquareMap_apply_coe] at h
  let botEdge : C(I, E) := K.comp ((ContinuousMap.const I 0).prodMk (ContinuousMap.id I))
  have hBot : botEdge = ω_tilde.toContinuousMap := hUPL botEdge ω_tilde.toContinuousMap
    ((Φ_lift.2.1 0).trans ω_tilde.source.symm)
    (funext fun t ↦ (hKp (0, t)).trans (F.apply_zero t))
  have hK01 : K (0, 1) = e₀ := (DFunLike.congr_fun hBot 1).trans ω_tilde.target
  let topEdge : C(I, E) := K.comp ((ContinuousMap.const I 1).prodMk (ContinuousMap.id I))
  have hTop : topEdge = (Path.refl e₀).toContinuousMap :=
    hUPL topEdge (Path.refl e₀).toContinuousMap (Φ_lift.2.1 1)
      (funext fun t ↦ (hKp (1, t)).trans (F.apply_one t))
  have hHom_lift : ω_tilde.Homotopic (Path.refl e₀) :=
    Path.homotopic_of_continuous_square K K.continuous
      (fun t ↦ DFunLike.congr_fun hBot t)
      (fun t ↦ DFunLike.congr_fun hTop t)
      (fun s ↦ Φ_lift.2.1 s)
      (fun s ↦ (Φ_lift.2.2 s).trans hK01)
  rw [← loopToFundamentalGroup_refl e₀]
  exact loopToFundamentalGroup_eq_of_homotopic hHom_lift

/-- Every fiber of a semicovering map carries the discrete subspace topology. -/
theorem IsSemicoveringMap.discreteTopology_fiber {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hs : IsSemicoveringMap p) (x : X) :
    DiscreteTopology (p ⁻¹' {x}) := by
  rw [discreteTopology_iff_locallyInjective x]
  have heq : (fun _ : p ⁻¹' {x} ↦ x) = p ∘ Subtype.val := funext fun q ↦ q.2.symm
  rw [heq]
  exact hs.isLocalHomeomorph.isLocallyInjective.comp_right
    continuous_subtype_val Subtype.val_injective

/-- A surjective separated local homeomorphism that lifts every based path is a semicovering map. -/
theorem isSemicoveringMap_of_isLocalHomeomorph_isSeparatedMap {E X : Type*}
    [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (homeo : IsLocalHomeomorph p) (hsurj : Function.Surjective p) (sep : IsSeparatedMap p)
    (hlift : ∀ (e : E) (γ : BasedPath (p e)),
      ∃ γ_tilde : BasedPath e, basedPathMap homeo.continuous e γ_tilde = γ) :
    IsSemicoveringMap p := by
  rw [isSemicoveringMap_def]
  refine ⟨homeo, hsurj, fun e ↦ ?_⟩
  have hbp_inj : Function.Injective (basedPathMap homeo.continuous e) := by
    intro γ₁ γ₂ hEq
    have hcomp : p ∘ γ₁.1 = p ∘ γ₂.1 := funext fun t ↦ by
      simpa only [Function.comp_apply, basedPathMap_apply_coe, BasedPath.val_apply] using
        DFunLike.congr_fun hEq t
    have hfun := sep.eq_of_comp_eq homeo.isLocallyInjective γ₁.1.continuous γ₂.1.continuous
      hcomp 0 (γ₁.2.trans γ₂.2.symm)
    ext t; exact congrFun hfun t
  let bpEquiv : BasedPath e ≃ BasedPath (p e) :=
    Equiv.ofBijective (basedPathMap homeo.continuous e) ⟨hbp_inj, hlift e⟩
  have hbp_symm_lifts : ∀ (γ : BasedPath (p e)) (t : I), p (bpEquiv.symm γ t) = γ t :=
    fun γ t ↦ by
      have h := DFunLike.congr_fun (bpEquiv.apply_symm_apply γ) t
      change basedPathMap homeo.continuous e (bpEquiv.symm γ) t = γ t at h
      rwa [basedPathMap_apply_coe] at h
  have hbp_symm_cont : Continuous bpEquiv.symm := by
    rw [BasedPath.continuous_iff]
    let f : C(I × BasedPath (p e), X) := ⟨fun q ↦ q.2 q.1, continuous_eval.comp continuous_swap⟩
    have hg : Continuous (fun q : I × BasedPath (p e) ↦ bpEquiv.symm q.2 q.1) :=
      homeo.continuous_lift sep f (funext fun q ↦ hbp_symm_lifts q.2 q.1)
        (by convert continuous_const (y := e) with γ; exact (bpEquiv.symm γ).2)
        (fun γ ↦ (bpEquiv.symm γ).1.continuous)
    exact hg.comp continuous_swap
  have hbp_homeo : IsHomeomorph (basedPathMap homeo.continuous e) :=
    (Homeomorph.mk bpEquiv (continuous_basedPathMap homeo.continuous e)
      hbp_symm_cont).isHomeomorph
  have hsq_inj : Function.Injective (pathHomotopySquareMap homeo.continuous e) := by
    intro Φ₁ Φ₂ hEq
    have hcomp : p ∘ Φ₁.1 = p ∘ Φ₂.1 := funext fun st ↦ by
      simpa only [Function.comp_apply, pathHomotopySquareMap_apply_coe] using
        DFunLike.congr_fun (congrArg Subtype.val hEq) st
    have hfun := sep.eq_of_comp_eq homeo.isLocallyInjective Φ₁.1.continuous Φ₂.1.continuous
      hcomp (0, 0) ((Φ₁.2.1 0).trans (Φ₂.2.1 0).symm)
    exact Subtype.ext (ContinuousMap.ext fun st ↦ congrFun hfun st)
  let slice : PathHomotopySquare (p e) × I → BasedPath (p e) :=
    fun qs ↦ ⟨qs.1.1.comp ((ContinuousMap.const I qs.2).prodMk (ContinuousMap.id I)),
      qs.1.2.1 qs.2⟩
  have hslice_cont : Continuous slice := by
    rw [BasedPath.continuous_iff]
    exact continuous_eval.comp ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)
      ).prodMk ((continuous_snd.comp continuous_fst).prodMk continuous_snd))
  have huncurry_cont : Continuous (fun qst : PathHomotopySquare (p e) × (I × I) ↦
      bpEquiv.symm (slice (qst.1, qst.2.1)) qst.2.2) :=
    continuous_eval.comp
      ((hbp_symm_cont.comp (hslice_cont.comp
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).prodMk
        (continuous_snd.comp continuous_snd))
  let invSqMap : PathHomotopySquare (p e) → C(I × I, E) := fun Φ ↦
    ⟨fun st ↦ bpEquiv.symm (slice (Φ, st.1)) st.2,
      huncurry_cont.comp (Continuous.prodMk_right Φ)⟩
  have hinvSqMap_cont : Continuous invSqMap :=
    ContinuousMap.continuous_of_continuous_uncurry invSqMap huncurry_cont
  let invSq : PathHomotopySquare (p e) → PathHomotopySquare e := fun Φ ↦
    ⟨invSqMap Φ, ⟨fun s ↦ (bpEquiv.symm (slice (Φ, s))).2, fun s ↦ by
      have h_edge : Continuous (fun r : I ↦ invSqMap Φ (r, 1)) :=
        (invSqMap Φ).continuous.comp (continuous_id.prodMk continuous_const)
      exact sep.const_of_comp homeo.isLocallyInjective h_edge
        (fun r₁ r₂ ↦ by
          change p (bpEquiv.symm (slice (Φ, r₁)) 1) = p (bpEquiv.symm (slice (Φ, r₂)) 1)
          rw [hbp_symm_lifts, hbp_symm_lifts]
          exact (Φ.2.2 r₁).trans (Φ.2.2 r₂).symm) s 0⟩⟩
  have hinvSq_cont : Continuous invSq := Continuous.subtype_mk hinvSqMap_cont _
  have hright : Function.RightInverse invSq (pathHomotopySquareMap homeo.continuous e) :=
    fun Φ ↦ Subtype.ext (ContinuousMap.ext fun st ↦ by
      rw [pathHomotopySquareMap_apply_coe]
      exact hbp_symm_lifts (slice (Φ, st.1)) st.2)
  have hleft : Function.LeftInverse invSq (pathHomotopySquareMap homeo.continuous e) :=
    fun Φ ↦ hsq_inj (hright _)
  exact ⟨hbp_homeo, (Homeomorph.mk ⟨pathHomotopySquareMap homeo.continuous e, invSq, hleft, hright⟩
    (continuous_pathHomotopySquareMap homeo.continuous e) hinvSq_cont).isHomeomorph⟩

/-- If `X` is path-connected and locally path-connected and `H ≤ FundamentalGroup X x₀` is open in
`qtopTopology X x₀`, then `endpointProjWh : WhiskerEndpointSpace x₀ H → X` is a semicovering map. -/
theorem isSemicoveringMap_endpointProjWh_of_isOpen_qtop {X : Type*} [TopologicalSpace X]
    [PathConnectedSpace X] [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hOpen : IsOpen[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀))) :
    IsSemicoveringMap (endpointProjWh (x₀ := x₀) (H := H)) := by
  have hLoopOpen : IsOpen (loopToFundamentalGroup ⁻¹' (H : Set (FundamentalGroup X x₀))) :=
    isOpen_qtopTopology_iff.mp hOpen
  have hSmall : ∀ (x : X) (α : Path x₀ x), ∃ V₀ : Set X, IsOpen V₀ ∧ x ∈ V₀ ∧
      ∀ β : Path x x, range β ⊆ V₀ →
        loopToFundamentalGroup ((α.trans β).trans α.symm) ∈ H := by
    intro x α
    let conjLoop : Path x x → Path x₀ x₀ := fun β ↦ (α.trans β).trans α.symm
    have hConjCont : Continuous conjLoop := by fun_prop
    have hPreOpen : IsOpen (conjLoop ⁻¹'
        (loopToFundamentalGroup ⁻¹' (H : Set (FundamentalGroup X x₀)))) :=
      hLoopOpen.preimage hConjCont
    have hrefl_mem : Path.refl x ∈ conjLoop ⁻¹'
        (loopToFundamentalGroup ⁻¹' (H : Set (FundamentalGroup X x₀))) := by
      change loopToFundamentalGroup ((α.trans (Path.refl x)).trans α.symm) ∈ H
      have hHom : ((α.trans (Path.refl x)).trans α.symm).Homotopic (Path.refl x₀) :=
        ((Path.Homotopic.trans_refl α).hcomp (Path.Homotopic.refl α.symm)).trans
          (Path.Homotopic.trans_symm α)
      rw [loopToFundamentalGroup_eq_of_homotopic hHom, loopToFundamentalGroup_refl]
      exact H.one_mem
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hPreOpen
    have hW_mem : (Path.refl x).toContinuousMap ∈ W := by
      have hmem : Path.refl x ∈ ContinuousMap.ofClass ⁻¹' W := by rwa [hW_eq]
      exact hmem
    obtain ⟨S, hS_fin, hS, hSW⟩ := ContinuousMap.mem_nhds_iff.mp (hW_open.mem_nhds hW_mem)
    let V₀ : Set X := ⋂ KU ∈ S, ⋂ (_ : KU.1.Nonempty), KU.2
    have hV₀_open : IsOpen V₀ :=
      hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦ (hS KU.1 KU.2 hKU).2.1
    have hxV₀ : x ∈ V₀ := by
      simp only [V₀, mem_iInter]
      intro KU hKU ⟨t, ht⟩
      exact (hS KU.1 KU.2 hKU).2.2 ht
    refine ⟨V₀, hV₀_open, hxV₀, fun β hβ ↦ ?_⟩
    have hβW : β.toContinuousMap ∈ W := hSW fun K U hKU t ht ↦ by
      have hβt : β t ∈ V₀ := hβ (mem_range_self t)
      exact mem_iInter.mp (mem_iInter₂.mp hβt (K, U) hKU) ⟨t, ht⟩
    have hβPre : β ∈ ContinuousMap.ofClass ⁻¹' W := hβW
    rwa [hW_eq] at hβPre
  have hLocalHomeo : IsLocalHomeomorph (endpointProjWh (x₀ := x₀) (H := H)) := by
    rw [isLocalHomeomorph_iff_isOpenEmbedding_restrict]; intro q
    obtain ⟨x, α, rfl⟩ := exists_mkWhiskerPath_eq H q
    obtain ⟨V₀, hV₀_open, hxV₀, hV₀⟩ := hSmall x α
    let B := whiskerSetWh H α V₀
    have hB_open : IsOpen B := isOpen_whiskerSetWh α hV₀_open hxV₀
    refine ⟨B, hB_open.mem_nhds (mem_whiskerSetWh_self H α hxV₀),
      IsOpenEmbedding.of_continuous_injective_isOpenMap
        ((continuous_endpointProjWh H).comp continuous_subtype_val) ?_
        ((isOpenMap_endpointProjWh H).comp hB_open.isOpenMap_subtype_val)⟩
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hproj
    obtain ⟨y₁, β₁, hβ₁, rfl⟩ := mem_whiskerSetWh_iff.mp hq₁
    obtain ⟨y₂, β₂, hβ₂, rfl⟩ := mem_whiskerSetWh_iff.mp hq₂
    simp only [Set.domRestrict_apply, endpointProjWh_mkWhiskerPath] at hproj; subst hproj
    refine Subtype.ext (mkWhiskerPath_eq_iff.mpr ?_)
    rw [loopOfPair_trans_left]; refine hV₀ (β₁.trans β₂.symm) ?_
    rw [Path.trans_range, Path.symm_range]; exact union_subset hβ₁ hβ₂
  have hSurj : Function.Surjective (endpointProjWh (x₀ := x₀) (H := H)) := fun x ↦
    ⟨mkWhiskerPath H (PathConnectedSpace.somePath x₀ x), endpointProjWh_mkWhiskerPath H _⟩
  have hSep : IsSeparatedMap (endpointProjWh (x₀ := x₀) (H := H)) := by
    intro q₁ q₂ hproj hne
    obtain ⟨x₁, α₁, rfl⟩ := exists_mkWhiskerPath_eq H q₁
    obtain ⟨x₂, α₂, rfl⟩ := exists_mkWhiskerPath_eq H q₂
    rw [endpointProjWh_mkWhiskerPath, endpointProjWh_mkWhiskerPath] at hproj; subst hproj
    obtain ⟨V₁, hV₁_open, hx₁V₁, hV₁⟩ := hSmall x₁ α₁
    refine ⟨whiskerSetWh H α₁ V₁, whiskerSetWh H α₂ V₁,
      isOpen_whiskerSetWh α₁ hV₁_open hx₁V₁, isOpen_whiskerSetWh α₂ hV₁_open hx₁V₁,
      mem_whiskerSetWh_self H α₁ hx₁V₁, mem_whiskerSetWh_self H α₂ hx₁V₁,
      disjoint_left.mpr fun r hr₁ hr₂ ↦ hne ?_⟩
    obtain ⟨y₁, β₁, hβ₁, rfl⟩ := mem_whiskerSetWh_iff.mp hr₁
    obtain ⟨y₂, β₂, hβ₂, hr_eq⟩ := mem_whiskerSetWh_iff.mp hr₂
    obtain rfl : y₁ = y₂ := by
      simpa only [endpointProjWh_mkWhiskerPath] using congrArg endpointProjWh hr_eq
    have h₁ : loopOfPair (α₁.trans β₁) (α₂.trans β₂) ∈ H := mkWhiskerPath_eq_iff.mp hr_eq
    have h₂ : loopOfPair (α₁.trans β₁) (α₁.trans β₂) ∈ H := by
      rw [loopOfPair_trans_left]; refine hV₁ (β₁.trans β₂.symm) ?_
      rw [Path.trans_range, Path.symm_range]; exact union_subset hβ₁ hβ₂
    rw [mkWhiskerPath_eq_iff, ← loopOfPair_append_right α₁ α₂ β₂,
      loopOfPair_trans (α₁.trans β₂) (α₁.trans β₁) (α₂.trans β₂),
      loopOfPair_symm (α₁.trans β₁) (α₁.trans β₂)]
    exact H.mul_mem h₁ (H.inv_mem h₂)
  refine isSemicoveringMap_of_isLocalHomeomorph_isSeparatedMap hLocalHomeo hSurj hSep fun q γ ↦ ?_
  obtain ⟨α₀, hq⟩ := exists_mkWhiskerPath_over H q
  let L := whiskerLiftPath H α₀ γ.toPath
  let γ_lift : BasedPath q := ⟨L.toContinuousMap, L.source.trans hq.symm⟩
  refine ⟨γ_lift, ?_⟩; ext t; rw [basedPathMap_apply_coe]
  exact endpointProjWh_whiskerLiftPath H α₀ γ.toPath t

end Semicoverings

/-! ### Fiber homeomorphisms of `lpc₀`-coverings and lifting SLT along semicoverings -/

section SLTCoverings
universe u v

/-- Over a path-connected small loop transfer space `X`, all fibers of any `lpc₀`-covering map
`p : E → X` are homeomorphic. -/
theorem nonempty_fiberHomeomorph_of_isLPC0CoveringMap {E : Type u} {X : Type v}
    [TopologicalSpace E] [TopologicalSpace X] [PathConnectedSpace X] {p : E → X}
    (hSLT : IsSLTSpace X) (hp : IsLPC0CoveringMap p) (x y : X) :
    Nonempty ((p ⁻¹' {x}) ≃ₜ (p ⁻¹' {y})) := by
  have _ : PathConnectedSpace E := hp.pathConnectedSpace
  obtain ⟨e₀⟩ := PathConnectedSpace.nonempty (X := E)
  let H := (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ (rfl : p e₀ = p e₀)).range
  have hHSLT : IsHSLTSpace (p e₀) H := isHSLTSpace_of_isSLTSpace H hSLT
  exact ⟨(lpc0CoveringFiberHomeomorph hp e₀ rfl x).trans
    ((hHSLT.fiberTransportWhHomeomorph (PathConnectedSpace.somePath y x)).trans
      (lpc0CoveringFiberHomeomorph hp e₀ rfl y).symm)⟩

/-- Any lift `α_tilde : Path e₁ e₂` along a semicovering map `p : E → X` of an `H`-SLT path
`α : Path x y` is an `(H.comap p_*)`-SLT path in `E`. -/
theorem isHSLTPath_lift_of_isSemicoveringMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsSemicoveringMap p) {e₀ e₁ e₂ : E}
    {x₀ x y : X} (he₀ : p e₀ = x₀) {H : Subgroup (FundamentalGroup X x₀)}
    {α : Path x y} (hα : IsHSLTPath H α) {α_tilde : Path e₁ e₂}
    (hlift : ∀ t, p (α_tilde t) = α t) :
    IsHSLTPath (H.comap (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀)) α_tilde := by
  have he₁ : p e₁ = x := (congrArg p α_tilde.source).symm.trans ((hlift 0).trans α.source)
  have he₂ : p e₂ = y := (congrArg p α_tilde.target).symm.trans ((hlift 1).trans α.target)
  rw [isHSLTPath_iff_conjSubgroup]; intro μ_tilde U_tilde hU_tilde he₁_U
  obtain ⟨q₁, he₁_src, hpq₁⟩ := hp.isLocalHomeomorph e₁
  let U₁ : Set E := U_tilde ∩ q₁.source
  let U₀ : Set X := q₁ '' U₁
  have hU₀_open : IsOpen U₀ :=
    q₁.isOpen_image_of_subset_source (hU_tilde.inter q₁.open_source) inter_subset_right
  have hx_U₀ : x ∈ U₀ := ⟨e₁, ⟨he₁_U, he₁_src⟩, (congrFun hpq₁ e₁).symm.trans he₁⟩
  have hU₀_tgt : U₀ ⊆ q₁.target := fun _ ⟨w, hw, hw_eq⟩ ↦ hw_eq ▸ q₁.map_source hw.2
  let μ : Path x₀ x := (μ_tilde.map hp.continuous).cast he₀.symm he₁.symm
  obtain ⟨V, hV_open, hyV, hV_slt⟩ :=
    (isHSLTPath_iff_conjSubgroup H α).mp hα μ hU₀_open hx_U₀
  refine ⟨p ⁻¹' V, hV_open.preimage hp.continuous, by simpa [he₂] using hyV,
    fun β_tilde hβ_tilde ↦ ?_⟩
  let β : Path y y := (β_tilde.map hp.continuous).cast he₂.symm he₂.symm
  obtain ⟨δ, hδ_U₀, hδ_eq⟩ := hV_slt β (fun _ ⟨t, ht⟩ ↦ ht ▸ hβ_tilde (mem_range_self t))
  have hq₁_symm_x : e₁ = q₁.symm x := by
    have hqx : q₁ e₁ = x := (congrFun hpq₁ e₁).symm.trans he₁
    rw [← hqx, q₁.left_inv he₁_src]
  let δ_tilde : Path e₁ e₁ :=
    (δ.map' (q₁.continuousOn_invFun.mono (hδ_U₀.trans hU₀_tgt))).cast hq₁_symm_x hq₁_symm_x
  have hδ_tilde_U : range δ_tilde ⊆ U_tilde := by
    rintro _ ⟨t, rfl⟩; obtain ⟨w, hw, hw_eq⟩ := hδ_U₀ (mem_range_self t)
    change q₁.symm (δ t) ∈ U_tilde; rw [← hw_eq, q₁.left_inv hw.2]; exact hw.1
  have hδ_tilde_p : ∀ t, p (δ_tilde t) = δ t := fun t ↦ by
    change p (q₁.symm (δ t)) = δ t; rw [hpq₁]
    exact q₁.right_inv (hU₀_tgt (hδ_U₀ (mem_range_self t)))
  refine ⟨δ_tilde, hδ_tilde_U, ?_⟩
  rw [mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def,
    loopToFundamentalGroup_mem_conjSubgroup_iff, Subgroup.mem_comap,
    mapOfEq_loopToFundamentalGroup]
  rw [mkWhiskerPath_eq_iff, loopOfPair_def, ← loopToFundamentalGroup_def,
    loopToFundamentalGroup_mem_conjSubgroup_iff] at hδ_eq
  have hcast : ((((μ_tilde.trans (((α_tilde.trans β_tilde).trans α_tilde.symm).trans
      δ_tilde.symm)).trans μ_tilde.symm).map hp.continuous).cast he₀.symm he₀.symm) =
      (μ.trans (((α.trans β).trans α.symm).trans δ.symm)).trans μ.symm := by
    ext t; simp only [μ, β, Path.cast_coe, Path.map_coe, Function.comp_apply, Path.trans_apply,
      Path.symm_apply]; split_ifs <;> simp [hlift, hδ_tilde_p]
  rwa [hcast]

/-- If `p : E → X` is a semicovering map with `p e₀ = x₀`, `H_tilde ≤ FundamentalGroup E e₀`
satisfies `p_* H_tilde = H`, and `α_tilde : Path e₀ e₁` lifts an `H`-SLT path `α : Path x₀ x`,
then `α_tilde` is an `H_tilde`-SLT path in `E`. -/
theorem isHSLTPath_lift_of_isSemicoveringMap_basepoint {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : IsSemicoveringMap p) {e₀ e₁ : E}
    {x₀ x : X} (he₀ : p e₀ = x₀) {H : Subgroup (FundamentalGroup X x₀)}
    {H_tilde : Subgroup (FundamentalGroup E e₀)}
    (hH : H_tilde.map (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀) = H)
    {α : Path x₀ x} (hα : IsHSLTPath H α) {α_tilde : Path e₀ e₁}
    (hlift : ∀ t, p (α_tilde t) = α t) : IsHSLTPath H_tilde α_tilde := by
  have hinj := hp.injective_fundamentalGroupMap e₀ he₀
  have hcomap : H_tilde = H.comap (FundamentalGroup.mapOfEq ⟨p, hp.continuous⟩ he₀) := by
    ext g; rw [Subgroup.mem_comap, ← hH, Subgroup.mem_map]
    exact ⟨fun hg ↦ ⟨g, hg, rfl⟩, fun ⟨k, hk, hkg⟩ ↦ hinj hkg ▸ hk⟩
  exact hcomap ▸ isHSLTPath_lift_of_isSemicoveringMap hp he₀ hα hlift

/-- If `p : E → X` is a semicovering map and `X` is a small loop transfer space, then `E` is also a
small loop transfer space. -/
theorem isSLTSpace_of_isSemicoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsSemicoveringMap p) (hSLT : IsSLTSpace X) : IsSLTSpace E := by
  rw [isSLTSpace_def]; intro e₀; rw [isSLTAt_iff_isHSLTAt_bot, isHSLTAt_def]
  intro e₁ α_tilde U_tilde hU_tilde he₀_U
  have hHSLT_X : IsHSLTSpace (p e₀) (⊥ : Subgroup (FundamentalGroup X (p e₀))) :=
    isHSLTSpace_of_isSLTSpace ⊥ hSLT
  have hα_slt : IsHSLTPath (⊥ : Subgroup (FundamentalGroup X (p e₀))) (α_tilde.map hp.continuous) :=
    (isHSLTPath_iff_conjSubgroup _ _).mpr fun μ ↦
      (isHSLTAt_def _).mp ((isHSLTSpace_def _).mp hHSLT_X (p e₀) μ) _
  have hα_tilde_slt : IsHSLTPath (⊥ : Subgroup (FundamentalGroup E e₀)) α_tilde :=
    isHSLTPath_lift_of_isSemicoveringMap_basepoint hp (rfl : p e₀ = p e₀) (Subgroup.map_bot _)
      hα_slt (fun _ ↦ rfl)
  have hConj := (isHSLTPath_iff_conjSubgroup _ α_tilde).mp hα_tilde_slt (Path.refl e₀)
    hU_tilde he₀_U
  rwa [conjSubgroup_refl] at hConj

end SLTCoverings

end Papers.arxiv_1704_07408
