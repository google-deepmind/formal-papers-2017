module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1704_07408.PathLifting
import Mathlib.Data.Finset.Sort
import Mathlib.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Homotopy.TubeNeighborhood

/-!
# Relative Small Loop Transfer, Topological Fundamental Groups, and Endpoint Projection

For a pointed topological space `(X, x₀)` and a subgroup `H ≤ FundamentalGroup X x₀`, this module
establishes the topological-group structure on whisker fibers and fundamental-group quotients under
relative small loop transfer, the equivalence between homotopical path Hausdorffness and closedness
in `π₁^qtop(X, x₀)`, the equivalence between homotopical Hausdorffness and homotopical path
Hausdorffness relative to normal `H` under `IsHSLTAt x₀ H`, closedness criteria in `π₁^wh(X, x₀)`
and `π₁^qtop(X, x₀)`, unique path lifting characterizations for `endpointProjWh`, and the
fiber-transport characterization of `H`-SLT paths and `H`-SLT spaces under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_07408.continuous_fiberConcat_of_continuous_inv` and
  `Papers.arxiv_1704_07408.isTopologicalGroup_whiskerFiber_of_continuous_inv`.
* `Papers.arxiv_1704_07408.continuous_inv_whiskerFiber_of_isHSLTAt`,
  `Papers.arxiv_1704_07408.isTopologicalGroup_whiskerFiber_of_isHSLTAt`,
  `Papers.arxiv_1704_07408.isTopologicalGroup_whiskerQuotient_of_isHSLTAt`, and
  `Papers.arxiv_1704_07408.isTopologicalGroup_whiskerFundamentalGroup_of_isSLTAt`.
* `Papers.arxiv_1704_07408.isHomotopicallyPathHausdorffRelSet_of_isClosed_qtop`,
  `Papers.arxiv_1704_07408.isHomotopicallyPathHausdorffRelSet_iff_isClosed_qtop`, and
  `Papers.arxiv_1704_07408.isHomotopicallyPathHausdorffRel_iff_isClosed_qtop`.
* `Papers.arxiv_1704_07408.isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel`.
* `Papers.arxiv_1704_07408.isClosed_whisker_of_isHomotopicallyHausdorffRel`,
  `Papers.arxiv_1704_07408.isHomotopicallyHausdorffRel_iff_isClosed_whisker`,
  `Papers.arxiv_1704_07408.isHomotopicallyHausdorff_iff_t0Space_whisker`, and
  `Papers.arxiv_1704_07408.isClosed_qtop_iff_isClosed_whisker`.
* `Papers.arxiv_1704_07408.hasUniquePathLifting_endpointProjWh_iff_isClosed_qtop` and
  `Papers.arxiv_1704_07408.hasUniquePathLifting_endpointProjWh_of_le_normal`.
* `Papers.arxiv_1704_07408.isHSLTPath_iff_conjSubgroup`,
  `Papers.arxiv_1704_07408.isHSLTSpace_iff_forall_isHSLTPath`,
  `Papers.arxiv_1704_07408.isHSLTSpace_iff_continuous_fiberTransportWh`,
  `Papers.arxiv_1704_07408.fiberTransportWhHomeomorph`, and
  `Papers.arxiv_1704_07408.IsHSLTSpace.fiberTransportWhHomeomorph`.

## Source correspondence

* Section 2 (`main.tex`, lines 292–343): Proposition 2.1, Corollary 2.3, and the quotient and
  whisker fundamental group consequences on lines 342–343.
* Section 2 (`main.tex`, lines 346–436): Theorem 2.4, Theorem 2.5, Corollary 2.6, Corollary 2.7,
  Brazas–Fabel Lemma 9 (line 417), Corollary 2.8, and Corollary 2.9.
* Section 2 (`main.tex`, lines 455–474): Proposition 2.12 and Definition 2.13 equivalences.
-/

public section
noncomputable section

open scoped unitInterval
open Set Filter Topology CategoryTheory

namespace Papers.arxiv_1704_07408

/-! ### Topological group structure on whisker fibers and fundamental-group quotients -/

section WhiskerFiberTopologicalGroup
variable {X : Type*} [TopologicalSpace X]

private lemma fiberConcat_assoc {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (q₁ q₂ q₃ : WhiskerFiber x₀ H x₀) :
    fiberConcat (fiberConcat q₁ q₂) q₃ = fiberConcat q₁ (fiberConcat q₂ q₃) := by
  rw [fiberConcat_def, fiberConcat_def, fiberConcat_def, fiberConcat_def, mul_assoc]

/-- If inversion is continuous on the whisker basepoint fiber `(p_H⁻¹(x₀))^wh` for a normal
subgroup `H`, then path concatenation on `(p_H⁻¹(x₀))^wh` is continuous. -/
theorem continuous_fiberConcat_of_continuous_inv {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (hinv : Continuous (Inv.inv : WhiskerFiber x₀ H x₀ → WhiskerFiber x₀ H x₀)) :
    Continuous (fun p : WhiskerFiber x₀ H x₀ × WhiskerFiber x₀ H x₀ ↦ fiberConcat p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨q₁, q₂⟩
  obtain ⟨α, rfl⟩ := exists_mkWhiskerFiber_eq H q₁
  obtain ⟨β, rfl⟩ := exists_mkWhiskerFiber_eq H q₂
  rw [ContinuousAt, nhds_prod_eq, fiberConcat_mkWhiskerFiber]
  refine (((hasBasis_nhds_mkWhiskerFiber_open H α).prod
    (hasBasis_nhds_mkWhiskerFiber_open H β)).tendsto_iff
      (hasBasis_nhds_mkWhiskerFiber_open H (α.trans β))).mpr ?_
  rintro U ⟨hU, hx₀U⟩
  have hinv_at : Tendsto (Inv.inv : WhiskerFiber x₀ H x₀ → WhiskerFiber x₀ H x₀)
      (𝓝 (mkWhiskerFiber H β.symm)) (𝓝 (mkWhiskerFiber H β)) := by
    have heq : (mkWhiskerFiber H β.symm)⁻¹ = mkWhiskerFiber H β := by
      rw [inv_mkWhiskerFiber, Path.symm_symm]
    simpa only [ContinuousAt, heq] using hinv.continuousAt (x := mkWhiskerFiber H β.symm)
  obtain ⟨V, ⟨hV, hx₀V⟩, hVU⟩ :=
    ((hasBasis_nhds_mkWhiskerFiber_open H β.symm).tendsto_iff
      (hasBasis_nhds_mkWhiskerFiber_open H β)).mp hinv_at U ⟨hU, hx₀U⟩
  refine ⟨(V, U), ⟨⟨hV, hx₀V⟩, ⟨hU, hx₀U⟩⟩, ?_⟩
  rintro ⟨r₁, r₂⟩ ⟨hr₁, hr₂⟩
  obtain ⟨γ, hγV, rfl⟩ := mem_whiskerFiberSet_iff.mp hr₁
  obtain ⟨δ, hδU, rfl⟩ := mem_whiskerFiberSet_iff.mp hr₂
  have hγ_symm : mkWhiskerFiber H (β.symm.trans γ.symm) ∈ whiskerFiberSet H β.symm V :=
    mem_whiskerFiberSet_iff.mpr ⟨γ.symm, fun _ ⟨s, hs⟩ ↦ hs ▸ hγV (mem_range_self _), rfl⟩
  have hinv_mem := hVU _ hγ_symm
  rw [inv_mkWhiskerFiber, Path.trans_symm, Path.symm_symm, Path.symm_symm] at hinv_mem
  obtain ⟨μ, hμU, hγβ⟩ := mem_whiskerFiberSet_iff.mp hinv_mem
  refine mem_whiskerFiberSet_iff.mpr ⟨μ.trans δ, ?_, ?_⟩
  · rw [Path.trans_range]
    exact union_subset hμU hδU
  · rw [← fiberConcat_mkWhiskerFiber α γ, ← fiberConcat_mkWhiskerFiber β δ,
      fiberConcat_assoc, ← fiberConcat_assoc (mkWhiskerFiber H γ),
      fiberConcat_mkWhiskerFiber γ β, hγβ, ← fiberConcat_mkWhiskerFiber β μ,
      fiberConcat_assoc (mkWhiskerFiber H β), ← fiberConcat_assoc (mkWhiskerFiber H α),
      fiberConcat_mkWhiskerFiber α β, fiberConcat_mkWhiskerFiber μ δ,
      fiberConcat_mkWhiskerFiber]

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and inversion is continuous on
`(p_H⁻¹(x₀))^wh`, then `(p_H⁻¹(x₀))^wh` is a topological group. -/
theorem isTopologicalGroup_whiskerFiber_of_continuous_inv {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal]
    (hinv : Continuous (Inv.inv : WhiskerFiber x₀ H x₀ → WhiskerFiber x₀ H x₀)) :
    IsTopologicalGroup (WhiskerFiber x₀ H x₀) := by
  refine { toContinuousMul := ⟨?_⟩, toContinuousInv := ⟨hinv⟩ }
  have hmul : (fun p : WhiskerFiber x₀ H x₀ × WhiskerFiber x₀ H x₀ ↦ p.1 * p.2) =
      (fun p : WhiskerFiber x₀ H x₀ × WhiskerFiber x₀ H x₀ ↦ fiberConcat p.1 p.2) ∘ Prod.swap :=
    funext fun ⟨q₁, q₂⟩ ↦ mul_whiskerFiber_eq_fiberConcat q₁ q₂
  rw [hmul]
  exact (continuous_fiberConcat_of_continuous_inv hinv).comp continuous_swap

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is `H`-SLT at `x₀`, then
inversion on `(p_H⁻¹(x₀))^wh` is continuous. -/
theorem continuous_inv_whiskerFiber_of_isHSLTAt {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    Continuous (Inv.inv : WhiskerFiber x₀ H x₀ → WhiskerFiber x₀ H x₀) := by
  rw [continuous_iff_continuousAt]
  intro q
  obtain ⟨α, rfl⟩ := exists_mkWhiskerFiber_eq H q
  rw [ContinuousAt, inv_mkWhiskerFiber]
  refine ((hasBasis_nhds_mkWhiskerFiber_open H α).tendsto_iff
    (hasBasis_nhds_mkWhiskerFiber_open H α.symm)).mpr ?_
  rintro U ⟨hU, hx₀U⟩
  obtain ⟨V, hV, hx₀V, htransfer⟩ := (isHSLTAt_def H).mp hSLT α hU hx₀U
  refine ⟨V, ⟨hV, hx₀V⟩, ?_⟩
  rintro r hr
  obtain ⟨β, hβV, rfl⟩ := mem_whiskerFiberSet_iff.mp hr
  have hβ_symm : range β.symm ⊆ V := fun _ ⟨s, hs⟩ ↦ hs ▸ hβV (mem_range_self _)
  obtain ⟨δ, hδU, hδ_eq⟩ := htransfer β.symm hβ_symm
  have hconj : mkWhiskerFiber H ((α.trans β.symm).trans α.symm) = mkWhiskerFiber H δ :=
    Subtype.ext hδ_eq
  refine mem_whiskerFiberSet_iff.mpr ⟨δ, hδU, ?_⟩
  let a := mkWhiskerFiber H α
  let b := mkWhiskerFiber H β
  let d := mkWhiskerFiber H δ
  have hconj_mul : a⁻¹ * (b⁻¹ * a) = d := by
    have h1 : mkWhiskerFiber H ((α.trans β.symm).trans α.symm) = a⁻¹ * (b⁻¹ * a) := by
      rw [← fiberConcat_mkWhiskerFiber, ← fiberConcat_mkWhiskerFiber, ← inv_mkWhiskerFiber α,
        ← inv_mkWhiskerFiber β, fiberConcat_def, fiberConcat_def]
    exact h1.symm.trans hconj
  calc (mkWhiskerFiber H (α.trans β))⁻¹
      = (b * a)⁻¹ := by rw [← fiberConcat_mkWhiskerFiber, fiberConcat_def]
    _ = a⁻¹ * b⁻¹ := mul_inv_rev b a
    _ = a⁻¹ * (b⁻¹ * a) * a⁻¹ := by rw [← mul_assoc, mul_inv_cancel_right]
    _ = d * a⁻¹ := by rw [hconj_mul]
    _ = mkWhiskerFiber H (α.symm.trans δ) := by
      rw [mul_whiskerFiber_eq_fiberConcat, inv_mkWhiskerFiber, fiberConcat_mkWhiskerFiber]

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is `H`-SLT at `x₀`, then the
whisker basepoint fiber `(p_H⁻¹(x₀))^wh` is a topological group. -/
theorem isTopologicalGroup_whiskerFiber_of_isHSLTAt {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    IsTopologicalGroup (WhiskerFiber x₀ H x₀) :=
  isTopologicalGroup_whiskerFiber_of_continuous_inv (continuous_inv_whiskerFiber_of_isHSLTAt hSLT)

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is `H`-SLT at `x₀`, then the
quotient `WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H` is a topological group. -/
theorem isTopologicalGroup_whiskerQuotient_of_isHSLTAt {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    IsTopologicalGroup (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) := by
  have _ : IsTopologicalGroup (WhiskerFiber x₀ H x₀) :=
    isTopologicalGroup_whiskerFiber_of_isHSLTAt hSLT
  let φ : (WhiskerFundamentalGroup X x₀ ⧸ toWhiskerSubgroup H) →* WhiskerFiber x₀ H x₀ :=
    { toFun := whiskerQuotientHomeomorphFiber x₀ H
      map_one' := whiskerQuotientHomeomorphFiber_one x₀ H
      map_mul' := whiskerQuotientHomeomorphFiber_mul H }
  exact Topology.IsInducing.isTopologicalGroup φ (whiskerQuotientHomeomorphFiber x₀ H).isInducing

/-- If `X` is small loop transfer at `x₀`, then `WhiskerFundamentalGroup X x₀` is a topological
group. -/
theorem isTopologicalGroup_whiskerFundamentalGroup_of_isSLTAt {x₀ : X} (hSLT : IsSLTAt x₀) :
    IsTopologicalGroup (WhiskerFundamentalGroup X x₀) := by
  have _ : IsTopologicalGroup
      (WhiskerFiber x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) x₀) :=
    isTopologicalGroup_whiskerFiber_of_isHSLTAt (isSLTAt_iff_isHSLTAt_bot.mp hSLT)
  let φ : WhiskerFundamentalGroup X x₀ →*
      WhiskerFiber x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) x₀ :=
    { toFun := whiskerFundamentalGroupHomeomorphFiberBot x₀
      map_one' := whiskerFundamentalGroupHomeomorphFiberBot_one x₀
      map_mul' := whiskerFundamentalGroupHomeomorphFiberBot_mul }
  exact Topology.IsInducing.isTopologicalGroup φ
    (whiskerFundamentalGroupHomeomorphFiberBot x₀).isInducing

end WhiskerFiberTopologicalGroup

/-! ### Homotopical path Hausdorffness and closedness in `π₁^qtop(X, x₀)` -/

section BrazasFabelPathHausdorff
variable {X : Type*} [TopologicalSpace X]

private lemma exists_mem_Icc_strictPartition {n : ℕ} (part : StrictPartition n) (t : I) :
    ∃ i : Fin n, t ∈ Icc (part.t i.castSucc) (part.t i.succ) := by
  classical
  let ks : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ part.t j ≤ t
  have h0 : (0 : Fin (n + 1)) ∈ ks := by simp [ks, part.t_zero]
  let j := ks.max' ⟨0, h0⟩
  have hj_le : part.t j ≤ t := (Finset.mem_filter.mp (Finset.max'_mem ks ⟨0, h0⟩)).2
  by_cases hlast : j = Fin.last n
  · obtain rfl : t = 1 := le_antisymm (unitInterval.le_one t) (by simpa [hlast] using hj_le)
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero part.pos.ne'
    exact ⟨Fin.last m, ⟨(part.t_castSucc_le_succ (Fin.last m)).trans
      (by simp [Fin.succ_last]), by simp [Fin.succ_last]⟩⟩
  · obtain ⟨i, hi⟩ := Fin.exists_castSucc_eq.mpr hlast
    rw [← hi] at hj_le
    refine ⟨i, hj_le, ?_⟩
    by_contra hlt
    rw [not_le] at hlt
    have hsucc_mem : i.succ ∈ ks := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt.le⟩
    have hle_max : i.succ ≤ j := Finset.le_max' ks i.succ hsucc_mem
    rw [← hi] at hle_max
    exact absurd hle_max (not_le_of_gt i.castSucc_lt_succ)

private lemma exists_strictPartition_sub_monotone (u : ℕ → I) (hu0 : u 0 = 0)
    {N : ℕ} (huN : u N = 1) :
    ∃ (n : ℕ) (part : StrictPartition n),
      ∀ i : Fin n, ∃ k : ℕ, Icc (part.t i.castSucc) (part.t i.succ) ⊆ Icc (u k) (u (k + 1)) := by
  classical
  let pts : Finset I := insert 0 (insert 1 ((Finset.range (N + 1)).image u))
  have h0_mem : (0 : I) ∈ pts := Finset.mem_insert_self 0 _
  have h1_mem : (1 : I) ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_self 1 _)
  have hcard : 2 ≤ pts.card := Finset.one_lt_card.mpr ⟨0, h0_mem, 1, h1_mem, zero_ne_one⟩
  let n := pts.card - 1
  have hn_card : pts.card = n + 1 := by omega
  let e : Fin (n + 1) ≃o pts := pts.orderIsoOfFin hn_card
  have he0 : (e 0 : I) = 0 := by
    obtain ⟨j, hj⟩ := e.surjective ⟨0, h0_mem⟩
    have hle : (e 0 : I) ≤ (e j : I) := e.monotone (Fin.zero_le j)
    rw [hj] at hle
    exact le_antisymm hle (unitInterval.nonneg _)
  have he_last : (e (Fin.last n) : I) = 1 := by
    obtain ⟨j, hj⟩ := e.surjective ⟨1, h1_mem⟩
    have hle : (e j : I) ≤ (e (Fin.last n) : I) := e.monotone (Fin.le_last j)
    rw [hj] at hle
    exact le_antisymm (unitInterval.le_one _) hle
  let part : StrictPartition n :=
    { t := fun j ↦ (e j : I)
      strict_mono := fun a b hab ↦ e.strictMono hab
      t_zero := he0
      t_last := he_last }
  refine ⟨n, part, fun i ↦ ?_⟩
  let ks : Finset ℕ := (Finset.range (N + 1)).filter fun k ↦ u k ≤ part.t i.castSucc
  have h0_ks : 0 ∈ ks := by
    simp [ks, hu0]
  let k := ks.max' ⟨0, h0_ks⟩
  have hk_mem := Finset.mem_filter.mp (Finset.max'_mem ks ⟨0, h0_ks⟩)
  have hk_lt_N : k < N := by
    have hk_le : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem.1)
    rcases eq_or_lt_of_le hk_le with hk_eq | hlt
    · exfalso
      have hlt1 : part.t i.castSucc < 1 :=
        (part.t_castSucc_lt_succ i).trans_le (unitInterval.le_one _)
      have h_le1 : u k ≤ part.t i.castSucc := hk_mem.2
      rw [hk_eq, huN] at h_le1
      exact absurd h_le1 (not_le_of_gt hlt1)
    · exact hlt
  have h_gt : part.t i.castSucc < u (k + 1) := by
    by_contra hle
    rw [not_lt] at hle
    have hk1_mem : k + 1 ∈ ks := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt_N), hle⟩
    have := Finset.le_max' ks (k + 1) hk1_mem
    omega
  have huk1_pts : u (k + 1) ∈ pts := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
    (Finset.mem_image_of_mem u (Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt_N))))
  obtain ⟨j, hj⟩ := e.surjective ⟨u (k + 1), huk1_pts⟩
  have hij : i.castSucc < j := e.lt_iff_lt.mp (show (e i.castSucc : I) < (e j : I) by
    simpa [part, hj] using h_gt)
  have hsucc_le : part.t i.succ ≤ u (k + 1) := by
    have hle : (e i.succ : I) ≤ (e j : I) :=
      e.monotone (Fin.le_iff_val_le_val.mpr (Nat.succ_le_of_lt hij))
    simpa [part, hj] using hle
  exact ⟨k, fun s hs ↦ ⟨hk_mem.2.trans hs.1, hs.2.trans hsucc_le⟩⟩

/-- If `C ⊆ FundamentalGroup X x₀` is closed in `qtopTopology X x₀`, then `X` is homotopically
path Hausdorff relative to `C` (unconditionally for every topological space `X`). -/
theorem isHomotopicallyPathHausdorffRelSet_of_isClosed_qtop {x₀ : X}
    {C : Set (FundamentalGroup X x₀)} (hC : IsClosed[qtopTopology X x₀] C) :
    IsHomotopicallyPathHausdorffRelSet x₀ C := by
  rw [isHomotopicallyPathHausdorffRelSet_def]
  intro x α β hαβ
  have hOpenLoop : IsOpen (loopToFundamentalGroup (x₀ := x₀) ⁻¹' C)ᶜ :=
    ((isClosed_qtopTopology_iff.mp hC).isOpen_compl)
  let appendSymm : Path x₀ x → LoopSpace x₀ := fun γ ↦ γ.trans β.symm
  have hcont_append : Continuous appendSymm := by
    dsimp [appendSymm]
    fun_prop
  let O_path : Set (Path x₀ x) := appendSymm ⁻¹' (loopToFundamentalGroup (x₀ := x₀) ⁻¹' C)ᶜ
  have hO_open : IsOpen O_path := hOpenLoop.preimage hcont_append
  have hαO : α ∈ O_path := by
    change loopToFundamentalGroup (α.trans β.symm) ∉ C
    rwa [loopToFundamentalGroup_def, ← loopOfPair_def]
  obtain ⟨W_map, hW_open, hW_eq⟩ := isOpen_induced_iff.mp hO_open
  have hαW : (α : C(I, X)) ∈ W_map := by
    have : α ∈ (Path.toContinuousMap : Path x₀ x → C(I, X)) ⁻¹' W_map := hW_eq ▸ hαO
    exact this
  obtain ⟨S, hS_fin, hS, hSW⟩ := ContinuousMap.mem_nhds_iff.mp (hW_open.mem_nhds hαW)
  let U_pt : I → Set X := fun s ↦ ⋂ KU ∈ S, ⋂ (_ : s ∈ KU.1), KU.2
  have hU_pt_open : ∀ s : I, IsOpen (U_pt s) := fun s ↦
    hS_fin.isOpen_biInter fun KU hKU ↦ isOpen_iInter_of_finite fun _ ↦ (hS KU.1 KU.2 hKU).2.1
  have hα_pt : ∀ s : I, α s ∈ U_pt s := fun s ↦ by
    simp only [U_pt, mem_iInter]
    exact fun KU hKU hs ↦ (hS KU.1 KU.2 hKU).2.2 hs
  let I_pt : I → Set I := fun s ↦ α ⁻¹' U_pt s ∩ ⋂ KU ∈ S, ⋂ (_ : s ∉ KU.1), KU.1ᶜ
  have hI_pt_open : ∀ s : I, IsOpen (I_pt s) := fun s ↦
    ((hU_pt_open s).preimage α.continuous).inter
      (hS_fin.isOpen_biInter fun KU hKU ↦
        isOpen_iInter_of_finite fun _ ↦ (hS KU.1 KU.2 hKU).1.isClosed.isOpen_compl)
  have hs_mem : ∀ s : I, s ∈ I_pt s := fun s ↦ by
    refine ⟨hα_pt s, ?_⟩
    simp only [mem_iInter, mem_compl_iff]
    exact fun _ _ hnot hsK ↦ hnot hsK
  obtain ⟨u, hu0, _, ⟨N, huN⟩, hcover⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval
      (c := I_pt) hI_pt_open (fun s _ ↦ mem_iUnion.mpr ⟨s, hs_mem s⟩)
  obtain ⟨n, part, hsub⟩ := exists_strictPartition_sub_monotone u hu0 (huN N le_rfl)
  have hseg : ∀ i : Fin n, ∃ s : I, Icc (part.t i.castSucc) (part.t i.succ) ⊆ I_pt s := fun i ↦ by
    obtain ⟨k, hk⟩ := hsub i
    obtain ⟨s, hs⟩ := hcover k
    exact ⟨s, hk.trans hs⟩
  choose s_fn hs_fn using hseg
  refine ⟨n, part, fun i ↦ U_pt (s_fn i), fun i ↦ hU_pt_open (s_fn i),
    fun i t ht ↦ (hs_fn i ht).1, fun γ hγU _ ↦ ?_⟩
  have hγW : (γ : C(I, X)) ∈ W_map := by
    refine hSW fun K W hKW t htK ↦ ?_
    obtain ⟨i, hti⟩ := exists_mem_Icc_strictPartition part t
    have ht_Ipt := hs_fn i hti
    have hsi_K : s_fn i ∈ K := by
      by_contra hnot
      exact mem_iInter.mp (mem_iInter₂.mp ht_Ipt.2 (K, W) hKW) hnot htK
    have hU_sub : U_pt (s_fn i) ⊆ W :=
      (biInter_subset_of_mem hKW).trans (iInter_subset _ hsi_K)
    exact hU_sub (hγU i hti)
  have hγO : γ ∈ O_path := by
    rw [← hW_eq]
    exact hγW
  change loopToFundamentalGroup (γ.trans β.symm) ∉ C at hγO
  rwa [loopToFundamentalGroup_def, ← loopOfPair_def] at hγO

/-- In a locally path-connected space `X`, `X` is homotopically path Hausdorff relative to
`C ⊆ FundamentalGroup X x₀` if and only if `C` is closed in `qtopTopology X x₀`. -/
theorem isHomotopicallyPathHausdorffRelSet_iff_isClosed_qtop [LocallyPathConnectedSpace X]
    {x₀ : X} {C : Set (FundamentalGroup X x₀)} :
    IsHomotopicallyPathHausdorffRelSet x₀ C ↔ IsClosed[qtopTopology X x₀] C := by
  refine ⟨fun hPH ↦ ?_, isHomotopicallyPathHausdorffRelSet_of_isClosed_qtop⟩
  rw [isClosed_qtopTopology_iff, ← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro α hα
  have hα_pair : loopOfPair α (Path.refl x₀) ∉ C := by
    rwa [loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul]
  obtain ⟨n, part, U, hU_open, hαU, hsep⟩ :=
    (isHomotopicallyPathHausdorffRelSet_def C).mp hPH x₀ α (Path.refl x₀) hα_pair
  let part' : unitInterval.Partition n :=
    ⟨part.t, part.strict_mono.monotone, part.t_zero, part.t_last⟩
  obtain ⟨V, hV_open, hV_pc, hαV, hV_cs, hV_sc⟩ :=
    unitInterval.exists_vertex_family part'.mono hU_open hαU
  let T_map : Set C(I, X) :=
    {f : C(I, X) | (∀ i : Fin n, MapsTo f (Icc (part'.t i.castSucc) (part'.t i.succ)) (U i)) ∧
      ∀ j : Fin (n + 1), f (part'.t j) ∈ V j}
  have hT_open : IsOpen ((Path.toContinuousMap : LoopSpace x₀ → C(I, X)) ⁻¹' T_map) :=
    (part'.isOpen_setOf_mapsTo_Icc_and_mem hU_open hV_open).preimage continuous_induced_dom
  have hαT : α ∈ (Path.toContinuousMap : LoopSpace x₀ → C(I, X)) ⁻¹' T_map := ⟨hαU, hαV⟩
  refine Filter.mem_of_superset (hT_open.mem_nhds hαT) ?_
  rintro δ ⟨hδU, hδV⟩
  classical
  have h0_ne_last : (0 : Fin (n + 1)) ≠ Fin.last n :=
    Fin.ne_of_lt (by simp [Fin.lt_def, part.pos])
  let r : ∀ j : Fin (n + 1), Path (α (part.t j)) (δ (part.t j)) := fun j ↦
    if h0 : j = 0 then
      (Path.refl x₀).cast (by simp [h0]) (by simp [h0])
    else if hlast : j = Fin.last n then
      (Path.refl x₀).cast (by simp [hlast]) (by simp [hlast])
    else
      ((hV_pc j).joinedIn _ (hαV j) _ (hδV j)).somePath
  have hrV : ∀ j : Fin (n + 1), range (r j) ⊆ V j := fun j ↦ by
    dsimp only [r]
    split_ifs with h0 hlast
    · subst h0
      rintro _ ⟨_, rfl⟩
      simpa using hαV 0
    · subst hlast
      rintro _ ⟨_, rfl⟩
      simpa using hαV (Fin.last n)
    · exact range_subset_iff.mpr ((hV_pc j).joinedIn _ (hαV j) _ (hδV j)).somePath_mem
  let seg : ∀ i : Fin n, Path (α (part.t i.castSucc)) (α (part.t i.succ)) := fun i ↦
    ((r i.castSucc).trans (δ.subpath (part.t i.castSucc) (part.t i.succ))).trans (r i.succ).symm
  have hsegU : ∀ i : Fin n, range (seg i) ⊆ U i := fun i ↦ by
    dsimp only [seg]
    rw [Path.trans_range, Path.trans_range]
    refine union_subset (union_subset ((hrV _).trans (hV_cs i)) ?_) ?_
    · rintro _ ⟨s, rfl⟩
      exact hδU i ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) s,
        Icc.convexComb_le (part.t_castSucc_le_succ i) s⟩
    · rintro _ ⟨s, rfl⟩
      exact hV_sc i (hrV _ (mem_range_self _))
  have h0_eq : (α ∘ part.t) 0 = x₀ := by simp
  have h1_eq : (α ∘ part.t) (Fin.last n) = x₀ := by simp
  let γ_raw := gluedPathOnPartition part (α ∘ part.t) seg
  let γ : LoopSpace x₀ := γ_raw.cast h0_eq.symm h1_eq.symm
  have hγ_vert : ∀ j : Fin (n + 1), γ (part.t j) = α (part.t j) :=
    fun j ↦ gluedPathOnPartition_apply_vertex part (α ∘ part.t) seg j
  have hγ_not_C : loopToFundamentalGroup γ ∉ C := by
    have hnot := hsep γ (fun i ↦ mapsTo_gluedPathOnPartition part (α ∘ part.t) seg (hsegU i))
      hγ_vert
    rwa [loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul] at hnot
  let r' : ∀ j : Fin (n + 1), Path (γ (part'.t j)) (δ (part'.t j)) := fun j ↦
    (r j).cast (hγ_vert j) rfl
  have hrect : ∀ i : Fin n,
      ((γ.subpath (part'.t i.castSucc) (part'.t i.succ)).trans (r' i.succ)).Homotopic
        ((r' i.castSucc).trans (δ.subpath (part'.t i.castSucc) (part'.t i.succ))) := fun i ↦ by
    have h_uncurried : ((seg i).trans (r i.succ)).Homotopic
        ((r i.castSucc).trans (δ.subpath (part.t i.castSucc) (part.t i.succ))) := by
      apply Path.Homotopic.Quotient.exact
      dsimp only [seg]
      simp [Path.Homotopic.Quotient.trans_assoc]
    have hlhs : (γ.subpath (part'.t i.castSucc) (part'.t i.succ)).trans (r' i.succ) =
        ((seg i).trans (r i.succ)).cast (hγ_vert i.castSucc) rfl := by
      ext t
      simp only [Path.trans_apply, Path.cast_coe, r']
      split_ifs with ht
      · have hseg_pt :=
          congrArg (fun p : Path _ _ ↦ p ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩)
            (subpath_gluedPathOnPartition part (α ∘ part.t) seg i)
        change γ_raw (Icc.convexComb (part.t i.castSucc) (part.t i.succ)
          ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩) =
          (seg i) ⟨2 * (t : ℝ), ⟨by linarith [t.2.1], by linarith⟩⟩
        simpa [γ_raw, Path.coe_subpath] using hseg_pt
      · rfl
    have hrhs : (r' i.castSucc).trans (δ.subpath (part'.t i.castSucc) (part'.t i.succ)) =
        ((r i.castSucc).trans (δ.subpath (part.t i.castSucc) (part.t i.succ))).cast
          (hγ_vert i.castSucc) rfl := by
      ext t
      simp [Path.trans_apply, r', part']
    rw [hlhs, hrhs]
    exact h_uncurried.pathCast (hγ_vert i.castSucc) rfl
  have hpasted := Path.Homotopic.trans_of_subpath_trans γ δ part' r' hrect
  have hr0 : (r' 0).cast (by simp [part']) (by simp [part']) = Path.refl x₀ := by
    ext s; simp [r', r]
  have hrlast : (r' (Fin.last n)).cast (by simp [part']) (by simp [part']) = Path.refl x₀ := by
    ext s; simp [r', r, h0_ne_last.symm]
  rw [hr0, hrlast] at hpasted
  have hγδ : γ.Homotopic δ :=
    (Path.Homotopic.trans_refl γ).symm.trans (hpasted.trans (Path.Homotopic.refl_trans δ))
  change loopToFundamentalGroup δ ∉ C
  rwa [← loopToFundamentalGroup_eq_of_homotopic hγδ]

/-- In a locally path-connected space `X`, `X` is homotopically path Hausdorff relative to a
subgroup `H ≤ FundamentalGroup X x₀` if and only if `H` is closed in `qtopTopology X x₀`. -/
theorem isHomotopicallyPathHausdorffRel_iff_isClosed_qtop [LocallyPathConnectedSpace X]
    {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} :
    IsHomotopicallyPathHausdorffRel x₀ H ↔
      IsClosed[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀)) := by
  rw [isHomotopicallyPathHausdorffRel_iff, isHomotopicallyPathHausdorffRelSet_iff_isClosed_qtop]

end BrazasFabelPathHausdorff

/-! ### Equivalence of homotopical Hausdorffness and path Hausdorffness under `IsHSLTAt` -/

section HomotopicallyPathHausdorffEquiv
variable {X : Type*} [TopologicalSpace X]

private lemma quotient_trans_symm {a b c : X}
    (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c) :
    (p.trans q).symm = q.symm.trans p.symm :=
  Quotient.inductionOn₂ p q fun p q ↦ by
    simp [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm, Path.trans_symm]

private def EndpointTaggedPrefix (δ : I → ℝ) (b : I) : Prop :=
  b = 0 ∨ ∃ (m : ℕ) (t : Fin (m + 1) → I) (tag : Fin m → I),
    StrictMono t ∧ t 0 = 0 ∧ t (Fin.last m) = b ∧
    (∀ i : Fin m, tag i = t i.castSucc ∨ tag i = t i.succ) ∧
    ∀ i : Fin m, (t i.succ : ℝ) - (t i.castSucc : ℝ) ≤ δ (tag i)

private lemma endpointTaggedPrefix_step {δ : I → ℝ} {a b s : I}
    (ha : EndpointTaggedPrefix δ a) (hab : a < b) (hs : s = a ∨ s = b)
    (hstep : (b : ℝ) - (a : ℝ) ≤ δ s) : EndpointTaggedPrefix δ b := by
  rcases ha with rfl | ⟨m, t, tag, ht_mono, ht0, ht_last, htag, hbound⟩
  · refine Or.inr ⟨1, ![0, b], fun _ ↦ s, Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_,
      rfl, rfl, fun i ↦ ?_, fun i ↦ ?_⟩
    · fin_cases i; exact hab
    · fin_cases i; simpa using hs
    · fin_cases i; simpa using hstep
  · let t' : Fin (m + 2) → I := @Fin.snoc _ (fun _ ↦ I) t b
    let tag' : Fin (m + 1) → I := @Fin.snoc _ (fun _ ↦ I) tag s
    refine Or.inr ⟨m + 1, t', tag',
      Fin.strictMono_iff_lt_succ.mpr fun i ↦ ?_, ?_, by simp [t'], fun i ↦ ?_, fun i ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [t', ht_last, hab]
      · dsimp only [t']
        rw [Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact ht_mono j.castSucc_lt_succ
    · change t' (0 : Fin (m + 1)).castSucc = 0
      simp [t', ht0]
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [t', tag', ht_last, hs]
      · dsimp only [t', tag']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact htag j
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp [t', tag', ht_last, hstep]
      · dsimp only [t', tag']
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc, ← Fin.castSucc_succ, Fin.snoc_castSucc]
        exact hbound j

private lemma exists_strictPartition_tagged_endpoint (δ : I → ℝ) (hδ : ∀ s : I, 0 < δ s) :
    ∃ (n : ℕ) (part : StrictPartition n) (tag : Fin n → I),
      (∀ i : Fin n, tag i = part.t i.castSucc ∨ tag i = part.t i.succ) ∧
      ∀ i : Fin n, (part.t i.succ : ℝ) - (part.t i.castSucc : ℝ) ≤ δ (tag i) := by
  let S : Set ℝ := Subtype.val '' {b : I | EndpointTaggedPrefix δ b}
  have h0S : (0 : ℝ) ∈ S := ⟨0, Or.inl rfl, rfl⟩
  have hS_ne : S.Nonempty := ⟨0, h0S⟩
  have hS_bdd : BddAbove S := ⟨1, by rintro _ ⟨b, _, rfl⟩; exact b.2.2⟩
  let c : ℝ := sSup S
  have hc0 : 0 ≤ c := le_csSup hS_bdd h0S
  have hc1 : c ≤ 1 := csSup_le hS_ne (by rintro _ ⟨b, _, rfl⟩; exact b.2.2)
  let b_star : I := ⟨c, ⟨hc0, hc1⟩⟩
  have hb_reach : EndpointTaggedPrefix δ b_star := by
    rcases eq_or_lt_of_le hc0 with hc_zero | hc_pos
    · exact Or.inl (Subtype.ext hc_zero.symm)
    · obtain ⟨x, ⟨a, ha, rfl⟩, hx_lt⟩ :=
        exists_lt_of_lt_csSup hS_ne (show c - δ b_star < sSup S by linarith [hδ b_star])
      have ha_le : a ≤ b_star := le_csSup hS_bdd ⟨a, ha, rfl⟩
      rcases eq_or_lt_of_le ha_le with rfl | ha_lt
      · exact ha
      · exact endpointTaggedPrefix_step ha ha_lt (Or.inr rfl) (by change c - (a : ℝ) ≤ _; linarith)
  have hb_one : b_star = 1 := by
    by_contra hne1
    have hlt1 : c < 1 := lt_of_le_of_ne hc1 fun h ↦ hne1 (Subtype.ext h)
    let y : ℝ := min 1 (c + δ b_star / 2)
    have hy0 : 0 ≤ y := le_min zero_le_one (by linarith [hδ b_star])
    have hy1 : y ≤ 1 := min_le_left _ _
    have hcy : c < y := lt_min hlt1 (by linarith [hδ b_star])
    let b_next : I := ⟨y, ⟨hy0, hy1⟩⟩
    have hnext : EndpointTaggedPrefix δ b_next :=
      endpointTaggedPrefix_step hb_reach hcy (Or.inl rfl)
        (by change y - c ≤ δ b_star; linarith [min_le_right 1 (c + δ b_star / 2), hδ b_star])
    exact absurd (le_csSup hS_bdd ⟨b_next, hnext, rfl⟩) (not_le_of_gt hcy)
  rw [hb_one] at hb_reach
  rcases hb_reach with h10 | ⟨n, t, tag, ht_mono, ht0, ht_last, htag, hbound⟩
  · exact absurd h10 one_ne_zero
  · exact ⟨n, ⟨t, ht_mono, ht0, ht_last⟩, tag, htag, hbound⟩

/-- If `H` is a normal subgroup of `FundamentalGroup X x₀` and `X` is `H`-SLT at `x₀`, then `X`
is homotopically path Hausdorff relative to `H` if and only if `X` is homotopically Hausdorff
relative to `H`. -/
theorem isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    IsHomotopicallyPathHausdorffRel x₀ H ↔ IsHomotopicallyHausdorffRel x₀ H := by
  refine ⟨isHomotopicallyHausdorffRel_of_isHomotopicallyPathHausdorffRel, fun hHH ↦ ?_⟩
  rw [isHomotopicallyPathHausdorffRel_iff, isHomotopicallyPathHausdorffRelSet_def]
  intro x α β hαβ
  have hβα : loopOfPair β α ∉ H := by
    rw [loopOfPair_symm]
    exact fun h ↦ hαβ (H.inv_mem_iff.mp h)
  obtain ⟨W, hW, hx₀W, hW_sep⟩ :=
    (isHomotopicallyHausdorffRel_def H).mp hHH x₀ (Path.refl x₀) (loopOfPair β α) hβα
  let α_sub : ∀ s : I, Path x₀ (α s) := fun s ↦ (α.subpath 0 s).cast α.source.symm rfl
  have hV_ex : ∀ s : I, ∃ V : Set X, IsOpen V ∧ α s ∈ V ∧
      ∀ η : Path (α s) (α s), range η ⊆ V →
        ∃ μ : Path x₀ x₀, range μ ⊆ W ∧
          mkWhiskerPath H (((α_sub s).trans η).trans (α_sub s).symm) = mkWhiskerPath H μ :=
    fun s ↦ (isHSLTAt_def H).mp hSLT (α_sub s) hW hx₀W
  choose V_pt hV_open hαV hV_tr using hV_ex
  have hball_ex : ∀ s : I, ∃ d : ℝ, 0 < d ∧ Metric.ball s d ⊆ α ⁻¹' V_pt s := fun s ↦
    Metric.mem_nhds_iff.mp (((hV_open s).preimage α.continuous).mem_nhds (hαV s))
  choose δ hδ_pos hδ_sub using hball_ex
  obtain ⟨n, part, tag, htag, hstep⟩ :=
    exists_strictPartition_tagged_endpoint (fun s ↦ δ s / 2) (fun s ↦ half_pos (hδ_pos s))
  have hαU : ∀ i : Fin n, MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (V_pt (tag i)) := by
    intro i u hu
    apply hδ_sub (tag i)
    rw [Metric.mem_ball, Subtype.dist_eq, Real.dist_eq]
    have hdiff := hstep i
    have hpos := hδ_pos (tag i)
    have hu1 : (part.t i.castSucc : ℝ) ≤ (u : ℝ) := hu.1
    have hu2 : (u : ℝ) ≤ (part.t i.succ : ℝ) := hu.2
    rcases htag i with h_eq | h_eq
    · rw [h_eq] at hdiff hpos ⊢
      rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [h_eq] at hdiff hpos ⊢
      rw [abs_of_nonpos (by linarith)]
      linarith
  refine ⟨n, part, fun i ↦ V_pt (tag i), fun i ↦ hV_open (tag i), hαU, ?_⟩
  intro γ hγU hγ_vert
  have hseg_loop : ∀ i : Fin n,
      let γ_i : Path (α (part.t i.castSucc)) (α (part.t i.succ)) :=
        (γ.subpath (part.t i.castSucc) (part.t i.succ)).cast
          (hγ_vert i.castSucc).symm (hγ_vert i.succ).symm
      let δ_i : Path (α (part.t i.castSucc)) (α (part.t i.succ)) :=
        α.subpath (part.t i.castSucc) (part.t i.succ)
      ∃ μ : Path x₀ x₀, range μ ⊆ W ∧
        mkWhiskerFiber H (((α_sub (part.t i.castSucc)).trans (γ_i.trans δ_i.symm)).trans
          (α_sub (part.t i.castSucc)).symm) = mkWhiskerFiber H μ := by
    intro i γ_i δ_i
    have hγi_sub : range γ_i ⊆ V_pt (tag i) := by
      rintro _ ⟨s, rfl⟩
      exact hγU i ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) s,
        Icc.convexComb_le (part.t_castSucc_le_succ i) s⟩
    have hδi_sub : range δ_i ⊆ V_pt (tag i) := by
      rintro _ ⟨s, rfl⟩
      exact hαU i ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) s,
        Icc.convexComb_le (part.t_castSucc_le_succ i) s⟩
    rcases htag i with h_eq | h_eq
    · rw [h_eq] at hγi_sub hδi_sub
      have hη_sub : range (γ_i.trans δ_i.symm) ⊆ V_pt (part.t i.castSucc) := by
        rw [Path.trans_range]
        exact union_subset hγi_sub (fun _ ⟨s, hs⟩ ↦ hs ▸ hδi_sub (mem_range_self _))
      obtain ⟨μ, hμW, hμ_eq⟩ := hV_tr (part.t i.castSucc) (γ_i.trans δ_i.symm) hη_sub
      exact ⟨μ, hμW, Subtype.ext hμ_eq⟩
    · rw [h_eq] at hγi_sub hδi_sub
      have hη_sub : range (δ_i.symm.trans γ_i) ⊆ V_pt (part.t i.succ) := by
        rw [Path.trans_range]
        exact union_subset (fun _ ⟨s, hs⟩ ↦ hs ▸ hδi_sub (mem_range_self _)) hγi_sub
      obtain ⟨μ, hμW, hμ_eq⟩ := hV_tr (part.t i.succ) (δ_i.symm.trans γ_i) hη_sub
      refine ⟨μ, hμW, (mkWhiskerFiber_eq_of_homotopic H ?_).trans (Subtype.ext hμ_eq)⟩
      apply Path.Homotopic.Quotient.exact
      have hα_split : Path.Homotopic.Quotient.mk (α_sub (part.t i.succ)) =
          (Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc))).trans
            (Path.Homotopic.Quotient.mk δ_i) := by
        dsimp [α_sub, δ_i]
        exact (Path.Homotopic.Quotient.subpath_cast_trans α 0 (part.t i.castSucc) (part.t i.succ)
          α.source.symm rfl rfl).symm
      simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm, hα_split,
        quotient_trans_symm, Path.Homotopic.Quotient.trans_assoc]
      rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk δ_i),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  choose μ_fn hμW hμ_eq using hseg_loop
  let P : Fin (n + 1) → Path x₀ x₀ := fun j ↦
    ((γ.subpath 0 (part.t j)).cast γ.source.symm (hγ_vert j).symm).trans (α_sub (part.t j)).symm
  let Λ : Fin (n + 1) → Path x₀ x₀ := fun j ↦
    Fin.induction (Path.refl x₀) (fun i acc ↦ acc.trans (μ_fn i)) j
  have hchain : ∀ j : Fin (n + 1), range (Λ j) ⊆ W ∧
      mkWhiskerFiber H (P j) = mkWhiskerFiber H (Λ j) := by
    intro j
    induction j using Fin.induction with
    | zero =>
      refine ⟨by rintro _ ⟨_, rfl⟩; exact hx₀W, ?_⟩
      have hP0 : P 0 = (Path.refl x₀).trans (Path.refl x₀) := by
        ext s
        simp only [P, α_sub, Path.trans_apply]
        split_ifs <;> simp [part.t_zero]
      rw [hP0]
      exact mkWhiskerFiber_eq_of_homotopic H (Path.Homotopic.refl_trans (Path.refl x₀))
    | succ i ih =>
      refine ⟨?_, ?_⟩
      · change range ((Λ i.castSucc).trans (μ_fn i)) ⊆ W
        rw [Path.trans_range]
        exact union_subset ih.1 (hμW i)
      · have hP_step : (P i.succ).Homotopic ((P i.castSucc).trans
            (((α_sub (part.t i.castSucc)).trans
              (((γ.subpath (part.t i.castSucc) (part.t i.succ)).cast
                (hγ_vert i.castSucc).symm (hγ_vert i.succ).symm).trans
                (α.subpath (part.t i.castSucc) (part.t i.succ)).symm)).trans
              (α_sub (part.t i.castSucc)).symm)) := by
          apply Path.Homotopic.Quotient.exact
          have hγ_split : Path.Homotopic.Quotient.mk
              ((γ.subpath 0 (part.t i.succ)).cast γ.source.symm (hγ_vert i.succ).symm) =
              (Path.Homotopic.Quotient.mk
                ((γ.subpath 0 (part.t i.castSucc)).cast γ.source.symm
                  (hγ_vert i.castSucc).symm)).trans
              (Path.Homotopic.Quotient.mk
                ((γ.subpath (part.t i.castSucc) (part.t i.succ)).cast
                  (hγ_vert i.castSucc).symm (hγ_vert i.succ).symm)) :=
            (Path.Homotopic.Quotient.subpath_cast_trans γ 0 (part.t i.castSucc) (part.t i.succ)
              γ.source.symm (hγ_vert i.castSucc).symm (hγ_vert i.succ).symm).symm
          have hα_split : Path.Homotopic.Quotient.mk (α_sub (part.t i.succ)) =
              (Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc))).trans
                (Path.Homotopic.Quotient.mk (α.subpath (part.t i.castSucc) (part.t i.succ))) :=
            (Path.Homotopic.Quotient.subpath_cast_trans α 0 (part.t i.castSucc) (part.t i.succ)
              α.source.symm rfl rfl).symm
          change Path.Homotopic.Quotient.mk (((γ.subpath 0 (part.t i.succ)).cast _ _).trans _) =
            Path.Homotopic.Quotient.mk ((((γ.subpath 0 (part.t i.castSucc)).cast _ _).trans _).trans
              _)
          rw [Path.Homotopic.Quotient.mk_trans, hγ_split, Path.Homotopic.Quotient.mk_symm,
            hα_split, quotient_trans_symm]
          simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm,
            Path.Homotopic.Quotient.trans_assoc]
          rw [← Path.Homotopic.Quotient.trans_assoc
            (Path.Homotopic.Quotient.mk (α_sub (part.t i.castSucc))).symm,
            Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
        calc mkWhiskerFiber H (P i.succ)
            = fiberConcat (mkWhiskerFiber H (P i.castSucc)) (mkWhiskerFiber H _) :=
              (mkWhiskerFiber_eq_of_homotopic H hP_step).trans
                (fiberConcat_mkWhiskerFiber (P i.castSucc) _).symm
          _ = fiberConcat (mkWhiskerFiber H (Λ i.castSucc)) (mkWhiskerFiber H (μ_fn i)) := by
              rw [ih.2, hμ_eq i]
          _ = mkWhiskerFiber H (Λ i.succ) := by
              change _ = mkWhiskerFiber H ((Λ i.castSucc).trans (μ_fn i))
              rw [fiberConcat_mkWhiskerFiber]
  obtain ⟨hωW, hP_last⟩ := hchain (Fin.last n)
  let ω := Λ (Fin.last n)
  have hPlast_eq : P (Fin.last n) = γ.trans α.symm := by
    ext s
    simp only [P, α_sub, Path.trans_apply]
    split_ifs
    · simp [part.t_last]
    · simp only [Path.symm_apply, Path.cast_coe, Path.coe_subpath, part.t_last,
        Function.comp_apply, Icc.convexComb_symm]
      refine congrArg α (Subtype.ext ?_)
      simp [Icc.coe_convexComb]
  have hγα_eq : mkWhiskerFiber H (γ.trans α.symm) = mkWhiskerFiber H ω := by
    rwa [← hPlast_eq]
  have hq_eq : (loopOfPair γ α : FundamentalGroup X x₀ ⧸ H) =
      (loopToFundamentalGroup ω : FundamentalGroup X x₀ ⧸ H) := by
    rw [← inRightCoset_iff_quotientGroup_eq, loopOfPair_def, ← loopToFundamentalGroup_def,
      inRightCoset_loopToFundamentalGroup_iff, ← mkWhiskerFiber_eq_iff]
    exact hγα_eq
  intro hγβ
  have hγβ_one : (loopOfPair γ β : FundamentalGroup X x₀ ⧸ H) = 1 :=
    (QuotientGroup.eq_one_iff _).mpr hγβ
  have hprod : (loopOfPair α β : FundamentalGroup X x₀ ⧸ H) *
      (loopToFundamentalGroup ω : FundamentalGroup X x₀ ⧸ H) = 1 := by
    rw [← hq_eq, ← QuotientGroup.mk_mul, ← loopOfPair_trans γ α β, hγβ_one]
  have hcoset : inRightCoset H (loopToFundamentalGroup ω) (loopOfPair β α) := by
    rw [inRightCoset_iff_quotientGroup_eq, loopOfPair_symm, QuotientGroup.mk_inv]
    exact mul_eq_one_iff_inv_eq.mp hprod |>.symm
  have hrefl_ω : (((Path.refl x₀).trans ω).trans (Path.refl x₀).symm).Homotopic ω := by
    apply Path.Homotopic.Quotient.exact
    simp
  exact hW_sep ω hωW (by rwa [loopToFundamentalGroup_eq_of_homotopic hrefl_ω])

end HomotopicallyPathHausdorffEquiv

/-! ### Closedness in `π₁^wh` and `π₁^qtop`, `T₀` separation, and unique path lifting -/

section ClosednessAndUniquePathLifting
variable {X : Type*} [TopologicalSpace X]

private lemma isClosed_whiskerGroupTopology_iff_toWhiskerSubgroup {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsClosed[whiskerGroupTopology X x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsClosed (toWhiskerSubgroup H : Set (WhiskerFundamentalGroup X x₀)) := by
  rw [isClosed_whiskerGroupTopology_iff]
  have heq : ofWhiskerGroup ⁻¹' (H : Set (FundamentalGroup X x₀)) =
      (toWhiskerSubgroup H : Set (WhiskerFundamentalGroup X x₀)) := by
    ext g
    exact (mem_toWhiskerSubgroup_iff H g).symm
  rw [heq]

/-- If `X` is homotopically Hausdorff relative to `H`, then `toWhiskerSubgroup H` is closed in
`WhiskerFundamentalGroup X x₀` (unconditionally for every space `X` and subgroup `H`). -/
theorem isClosed_toWhiskerSubgroup_of_isHomotopicallyHausdorffRel {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hHH : IsHomotopicallyHausdorffRel x₀ H) :
    IsClosed (toWhiskerSubgroup H : Set (WhiskerFundamentalGroup X x₀)) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  have hgH : ofWhiskerGroup g ∉ H := fun h ↦ hg ((mem_toWhiskerSubgroup_iff H g).mpr h)
  obtain ⟨U, hU, hx₀U, hU_sep⟩ :=
    (isHomotopicallyHausdorffRel_def H).mp hHH x₀ (Path.refl x₀) (ofWhiskerGroup g) hgH
  refine (hasBasis_nhds_whiskerGroup_open g).mem_iff.mpr ⟨U, ⟨hU, hx₀U⟩, ?_⟩
  intro k hk hk_in
  obtain ⟨β, hβU, hk_eq⟩ := mem_whiskerGroupBasisSet_iff.mp hk
  have hmem : ofWhiskerGroup k ∈ H := (mem_toWhiskerSubgroup_iff H k).mp hk_in
  rw [hk_eq] at hmem
  have hinv : (ofWhiskerGroup g)⁻¹ * (loopToFundamentalGroup β)⁻¹ ∈ H := by
    simpa [mul_inv_rev] using H.inv_mem hmem
  have hβ_symm : range β.symm ⊆ U := fun _ ⟨s, hs⟩ ↦ hs ▸ hβU (mem_range_self _)
  have hrefl_β : (((Path.refl x₀).trans β.symm).trans (Path.refl x₀).symm).Homotopic β.symm := by
    apply Path.Homotopic.Quotient.exact
    simp
  apply hU_sep β.symm hβ_symm
  rw [loopToFundamentalGroup_eq_of_homotopic hrefl_β, inRightCoset_iff, loopToFundamentalGroup_symm]
  exact hinv

/-- If `X` is homotopically Hausdorff relative to `H`, then `H` is closed in
`whiskerGroupTopology X x₀` (unconditionally for every space `X` and subgroup `H`). -/
theorem isClosed_whisker_of_isHomotopicallyHausdorffRel {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hHH : IsHomotopicallyHausdorffRel x₀ H) :
    IsClosed[whiskerGroupTopology X x₀] (H : Set (FundamentalGroup X x₀)) :=
  (isClosed_whiskerGroupTopology_iff_toWhiskerSubgroup H).mpr
    (isClosed_toWhiskerSubgroup_of_isHomotopicallyHausdorffRel hHH)

/-- If `X` is `H`-SLT at `x₀`, then `X` is homotopically Hausdorff relative to `H` if and only if
`toWhiskerSubgroup H` is closed in `WhiskerFundamentalGroup X x₀`. -/
theorem isHomotopicallyHausdorffRel_iff_isClosed_toWhiskerSubgroup {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hSLT : IsHSLTAt x₀ H) :
    IsHomotopicallyHausdorffRel x₀ H ↔
      IsClosed (toWhiskerSubgroup H : Set (WhiskerFundamentalGroup X x₀)) := by
  refine ⟨isClosed_toWhiskerSubgroup_of_isHomotopicallyHausdorffRel, fun hClosed ↦ ?_⟩
  rw [isHomotopicallyHausdorffRel_def]
  intro x α g hg
  have hg_compl : toWhiskerGroup g ∈
      (toWhiskerSubgroup H : Set (WhiskerFundamentalGroup X x₀))ᶜ := by
    change ¬ (toWhiskerGroup g ∈ toWhiskerSubgroup H)
    rw [mem_toWhiskerSubgroup_iff, ofWhiskerGroup_toWhiskerGroup]
    exact hg
  obtain ⟨U, ⟨hU, hx₀U⟩, hU_sub⟩ :=
    (hasBasis_nhds_whiskerGroup_open (toWhiskerGroup g)).mem_iff.mp
      (hClosed.isOpen_compl.mem_nhds hg_compl)
  obtain ⟨V, hV, hxV, htransfer⟩ := (isHSLTAt_def H).mp hSLT α hU hx₀U
  refine ⟨V, hV, hxV, fun γ hγV hcoset ↦ ?_⟩
  obtain ⟨β, hβU, hβ_eq⟩ := htransfer γ hγV
  have hpair : (loopToFundamentalGroup β)⁻¹ *
      loopToFundamentalGroup ((α.trans γ).trans α.symm) ∈ H := by
    rw [← loopOfPair_loops]
    exact mkWhiskerPath_eq_iff.mp hβ_eq
  rw [inRightCoset_iff] at hcoset
  have hprod : g⁻¹ * loopToFundamentalGroup β ∈ H := by
    have hinv := H.inv_mem hpair
    rw [mul_inv_rev, inv_inv] at hinv
    simpa [mul_assoc] using H.mul_mem hcoset hinv
  have hsymm_mem : loopToFundamentalGroup β.symm * g ∈ H := by
    simpa [mul_inv_rev, loopToFundamentalGroup_symm] using H.inv_mem hprod
  have hk_basis : toWhiskerGroup (loopToFundamentalGroup β.symm * g) ∈
      whiskerGroupBasisSet (toWhiskerGroup g) U :=
    mem_whiskerGroupBasisSet_iff.mpr ⟨β.symm, fun _ ⟨s, hs⟩ ↦ hs ▸ hβU (mem_range_self _),
      by simp⟩
  have hk_not := hU_sub hk_basis
  exact hk_not ((mem_toWhiskerSubgroup_iff H _).mpr (by simpa using hsymm_mem))

/-- If `X` is `H`-SLT at `x₀`, then `X` is homotopically Hausdorff relative to `H` if and only if
`H` is closed in `whiskerGroupTopology X x₀`. -/
theorem isHomotopicallyHausdorffRel_iff_isClosed_whisker {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hSLT : IsHSLTAt x₀ H) :
    IsHomotopicallyHausdorffRel x₀ H ↔
      IsClosed[whiskerGroupTopology X x₀] (H : Set (FundamentalGroup X x₀)) := by
  rw [isClosed_whiskerGroupTopology_iff_toWhiskerSubgroup,
    isHomotopicallyHausdorffRel_iff_isClosed_toWhiskerSubgroup hSLT]

/-- If `X` is small loop transfer at `x₀`, then `X` is homotopically Hausdorff at `x₀` if and only
if `WhiskerFundamentalGroup X x₀` is a `T₀` space. -/
theorem isHomotopicallyHausdorff_iff_t0Space_whisker_of_isSLTAt {x₀ : X} (hSLT : IsSLTAt x₀) :
    IsHomotopicallyHausdorff x₀ ↔ T0Space (WhiskerFundamentalGroup X x₀) := by
  have _ : IsTopologicalGroup (WhiskerFundamentalGroup X x₀) :=
    isTopologicalGroup_whiskerFundamentalGroup_of_isSLTAt hSLT
  rw [isHomotopicallyHausdorff_iff,
    isHomotopicallyHausdorffRel_iff_isClosed_toWhiskerSubgroup
      (isSLTAt_iff_isHSLTAt_bot.mp hSLT)]
  have hbot_eq : (toWhiskerSubgroup (⊥ : Subgroup (FundamentalGroup X x₀)) :
      Set (WhiskerFundamentalGroup X x₀)) = {1} := by
    ext g
    change g ∈ toWhiskerSubgroup ⊥ ↔ g = 1
    rw [mem_toWhiskerSubgroup_iff, Subgroup.mem_bot, MulEquiv.map_eq_one_iff]
  rw [hbot_eq]
  refine ⟨fun h1 ↦ ?_, fun _ ↦ isClosed_singleton⟩
  have _ : T1Space (WhiskerFundamentalGroup X x₀) :=
    IsTopologicalGroup.t1Space (WhiskerFundamentalGroup X x₀) h1
  infer_instance

/-- If `X` is an SLT space, then `X` is homotopically Hausdorff at `x₀` if and only if
`WhiskerFundamentalGroup X x₀` is a `T₀` space. -/
theorem isHomotopicallyHausdorff_iff_t0Space_whisker {x₀ : X} (hSLT : IsSLTSpace X) :
    IsHomotopicallyHausdorff x₀ ↔ T0Space (WhiskerFundamentalGroup X x₀) :=
  isHomotopicallyHausdorff_iff_t0Space_whisker_of_isSLTAt (isSLTSpace_iff.mp hSLT x₀)

/-- In a locally path-connected space `X` that is `H`-SLT at `x₀` for a normal subgroup `H`, `H`
is closed in `qtopTopology X x₀` if and only if `H` is closed in `whiskerGroupTopology X x₀`. -/
theorem isClosed_qtop_iff_isClosed_whisker [LocallyPathConnectedSpace X] {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] (hSLT : IsHSLTAt x₀ H) :
    IsClosed[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀)) ↔
      IsClosed[whiskerGroupTopology X x₀] (H : Set (FundamentalGroup X x₀)) := by
  refine ⟨fun h ↦ h.mono (whiskerGroupTopology_le_qtopTopology X x₀), fun h ↦ ?_⟩
  rw [← isHomotopicallyPathHausdorffRel_iff_isClosed_qtop,
    isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel hSLT,
    isHomotopicallyHausdorffRel_iff_isClosed_whisker hSLT]
  exact h

/-- In a locally path-connected space `X` that is small loop transfer at `x₀`, for any normal
subgroup `H ≤ FundamentalGroup X x₀`, the endpoint projection `p_H` has the unique path lifting
property if and only if `H` is closed in `qtopTopology X x₀`. -/
theorem hasUniquePathLifting_endpointProjWh_iff_isClosed_qtop [LocallyPathConnectedSpace X]
    {x₀ : X} (hSLT : IsSLTAt x₀) {H : Subgroup (FundamentalGroup X x₀)} [H.Normal] :
    HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H)) ↔
      IsClosed[qtopTopology X x₀] (H : Set (FundamentalGroup X x₀)) := by
  have hHSLT : IsHSLTAt x₀ H := (isSLTAt_iff_isHSLTAt_bot.mp hSLT).mono bot_le
  refine ⟨fun hUPL ↦ ?_, fun hClosed ↦
    hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel
      ((isHomotopicallyPathHausdorffRel_iff H).mpr
        (isHomotopicallyPathHausdorffRelSet_of_isClosed_qtop hClosed))⟩
  rw [isClosed_qtop_iff_isClosed_whisker hHSLT,
    ← isHomotopicallyHausdorffRel_iff_isClosed_whisker hHSLT]
  exact isHomotopicallyHausdorffRel_of_hasUniquePathLifting hUPL

/-- If `X` is locally path-connected, `H`-SLT at `x₀`, and homotopically Hausdorff relative to a
normal subgroup `K` containing `H`, then the endpoint projection `p_K` has the unique path lifting
property. -/
theorem hasUniquePathLifting_endpointProjWh_of_le_normal [LocallyPathConnectedSpace X] {x₀ : X}
    {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K) [K.Normal]
    (hSLT : IsHSLTAt x₀ H) (hHH : IsHomotopicallyHausdorffRel x₀ K) :
    HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := K)) := by
  have hKSLT : IsHSLTAt x₀ K := hSLT.mono hHK
  have hPH : IsHomotopicallyPathHausdorffRel x₀ K :=
    (isHomotopicallyPathHausdorffRel_iff_isHomotopicallyHausdorffRel hKSLT).mpr hHH
  have hClosed : IsClosed[qtopTopology X x₀] (K : Set (FundamentalGroup X x₀)) :=
    isHomotopicallyPathHausdorffRel_iff_isClosed_qtop.mp hPH
  exact hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel
    ((isHomotopicallyPathHausdorffRel_iff K).mpr
      (isHomotopicallyPathHausdorffRelSet_of_isClosed_qtop hClosed))

end ClosednessAndUniquePathLifting

/-! ### Characterizations of `H`-SLT paths and `H`-SLT spaces via whisker fiber transport -/

section FiberTransportCharacterizations
variable {X : Type*} [TopologicalSpace X]

private lemma mkWhiskerPath_conjSubgroup_eq_iff {x₀ x y : X}
    (H : Subgroup (FundamentalGroup X x₀)) (μ : Path x₀ x) (α : Path x y)
    (β : Path y y) (γ : Path x x) :
    mkWhiskerPath (conjSubgroup H μ) ((α.trans β).trans α.symm) =
        mkWhiskerPath (conjSubgroup H μ) γ ↔
      mkWhiskerFiber H (((μ.trans α).trans β).trans α.symm) = mkWhiskerFiber H (μ.trans γ) := by
  rw [mkWhiskerPath_eq_iff, mkWhiskerFiber_eq_iff, loopOfPair_def, loopOfPair_def,
    ← loopToFundamentalGroup_def, ← loopToFundamentalGroup_def,
    loopToFundamentalGroup_mem_conjSubgroup_iff]
  suffices (((μ.trans ((((α.trans β).trans α.symm)).trans γ.symm)).trans μ.symm)).Homotopic
      ((((μ.trans α).trans β).trans α.symm).trans (μ.trans γ).symm) by
    rw [loopToFundamentalGroup_eq_of_homotopic this]
  apply Path.Homotopic.Quotient.exact
  simp [Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]

/-- A path `α : Path x y` is an `H`-SLT path if and only if for every path `μ : Path x₀ x` and
every open neighborhood `U` of `x`, there is an open neighborhood `V` of `y` transferring every
loop in `V` at `y` under conjugation by `α` to a loop in `U` at `x` modulo `conjSubgroup H μ`. -/
theorem isHSLTPath_iff_conjSubgroup {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x y) :
    IsHSLTPath H α ↔
      ∀ (μ : Path x₀ x) ⦃U : Set X⦄, IsOpen U → x ∈ U →
        ∃ V : Set X, IsOpen V ∧ y ∈ V ∧
          ∀ β : Path y y, range β ⊆ V →
            ∃ γ : Path x x, range γ ⊆ U ∧
              mkWhiskerPath (conjSubgroup H μ) ((α.trans β).trans α.symm) =
                mkWhiskerPath (conjSubgroup H μ) γ := by
  rw [isHSLTPath_def]
  refine ⟨fun hcont μ U hU hxU ↦ ?_, fun hconj ↦ ?_⟩
  · have h_at : Tendsto (fiberTransportWh H α)
        (𝓝 (mkWhiskerFiber H (μ.trans α))) (𝓝 (mkWhiskerFiber H μ)) := by
      have heq : fiberTransportWh H α (mkWhiskerFiber H (μ.trans α)) = mkWhiskerFiber H μ := by
        rw [fiberTransportWh_mkWhiskerFiber]
        refine mkWhiskerFiber_eq_of_homotopic H ?_
        apply Path.Homotopic.Quotient.exact
        simp [Path.Homotopic.Quotient.trans_assoc]
      simpa only [ContinuousAt, heq] using
        hcont.continuousAt (x := mkWhiskerFiber H (μ.trans α))
    obtain ⟨V, ⟨hV, hyV⟩, hVU⟩ :=
      ((hasBasis_nhds_mkWhiskerFiber_open H (μ.trans α)).tendsto_iff
        (hasBasis_nhds_mkWhiskerFiber_open H μ)).mp h_at U ⟨hU, hxU⟩
    refine ⟨V, hV, hyV, fun β hβV ↦ ?_⟩
    have hmem : mkWhiskerFiber H ((μ.trans α).trans β) ∈ whiskerFiberSet H (μ.trans α) V :=
      mem_whiskerFiberSet_iff.mpr ⟨β, hβV, rfl⟩
    have himg := hVU _ hmem
    rw [fiberTransportWh_mkWhiskerFiber] at himg
    obtain ⟨γ, hγU, hγ_eq⟩ := mem_whiskerFiberSet_iff.mp himg
    exact ⟨γ, hγU, (mkWhiskerPath_conjSubgroup_eq_iff H μ α β γ).mpr hγ_eq⟩
  · rw [continuous_iff_continuousAt]
    intro q
    obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
    let μ : Path x₀ x := δ.trans α.symm
    rw [ContinuousAt, fiberTransportWh_mkWhiskerFiber]
    refine ((hasBasis_nhds_mkWhiskerFiber_open H δ).tendsto_iff
      (hasBasis_nhds_mkWhiskerFiber_open H μ)).mpr ?_
    rintro U ⟨hU, hxU⟩
    obtain ⟨V, hV, hyV, hV_tr⟩ := hconj μ hU hxU
    refine ⟨V, ⟨hV, hyV⟩, ?_⟩
    rintro r hr
    obtain ⟨β, hβV, rfl⟩ := mem_whiskerFiberSet_iff.mp hr
    obtain ⟨γ, hγU, hγ_eq⟩ := hV_tr β hβV
    have hfib := (mkWhiskerPath_conjSubgroup_eq_iff H μ α β γ).mp hγ_eq
    have hhom : (((δ.trans β).trans α.symm)).Homotopic (((μ.trans α).trans β).trans α.symm) := by
      apply Path.Homotopic.Quotient.exact
      dsimp [μ]
      simp [Path.Homotopic.Quotient.trans_assoc]
    rw [fiberTransportWh_mkWhiskerFiber]
    exact mem_whiskerFiberSet_iff.mpr
      ⟨γ, hγU, (mkWhiskerFiber_eq_of_homotopic H hhom).trans hfib⟩

/-- Pointed `(X, x₀)` is an `H`-SLT space if and only if every path in `X` is an `H`-SLT path. -/
theorem isHSLTSpace_iff_forall_isHSLTPath {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsHSLTSpace x₀ H ↔ ∀ ⦃x y : X⦄ (α : Path x y), IsHSLTPath H α := by
  simp only [isHSLTSpace_def, isHSLTAt_def, isHSLTPath_iff_conjSubgroup]
  exact ⟨fun h _ _ α μ _ hU hxU ↦ h _ μ α hU hxU, fun h _ μ _ α _ hU hxU ↦ h α μ hU hxU⟩

/-- Pointed `(X, x₀)` is an `H`-SLT space if and only if the whisker fiber transport
`fiberTransportWh H α` is continuous for every path `α : Path x y` in `X`. -/
theorem isHSLTSpace_iff_continuous_fiberTransportWh {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsHSLTSpace x₀ H ↔ ∀ ⦃x y : X⦄ (α : Path x y), Continuous (fiberTransportWh H α) := by
  simp only [isHSLTSpace_iff_forall_isHSLTPath, isHSLTPath_def]

/-- Homeomorphism `(p_H⁻¹(y))^wh ≃ₜ (p_H⁻¹(x))^wh` induced by `α : Path x y` when both `α` and
`α.symm` are `H`-SLT paths. -/
def fiberTransportWhHomeomorph {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x y) (hα : IsHSLTPath H α) (hα_symm : IsHSLTPath H α.symm) :
    WhiskerFiber x₀ H y ≃ₜ WhiskerFiber x₀ H x where
  toFun := fiberTransportWh H α
  invFun := fiberTransportWh H α.symm
  left_inv q := by
    obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
    rw [fiberTransportWh_mkWhiskerFiber, fiberTransportWh_mkWhiskerFiber, Path.symm_symm]
    refine mkWhiskerFiber_eq_of_homotopic H ?_
    apply Path.Homotopic.Quotient.exact
    simp [Path.Homotopic.Quotient.trans_assoc]
  right_inv q := by
    obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
    rw [fiberTransportWh_mkWhiskerFiber, fiberTransportWh_mkWhiskerFiber, Path.symm_symm]
    refine mkWhiskerFiber_eq_of_homotopic H ?_
    apply Path.Homotopic.Quotient.exact
    simp [Path.Homotopic.Quotient.trans_assoc]
  continuous_toFun := (isHSLTPath_def H α).mp hα
  continuous_invFun := (isHSLTPath_def H α.symm).mp hα_symm

@[simp] theorem fiberTransportWhHomeomorph_apply {x₀ x y : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y) (hα : IsHSLTPath H α)
    (hα_symm : IsHSLTPath H α.symm) (q : WhiskerFiber x₀ H y) :
    fiberTransportWhHomeomorph H α hα hα_symm q = fiberTransportWh H α q := by rfl

@[simp] theorem fiberTransportWhHomeomorph_symm_apply {x₀ x y : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y) (hα : IsHSLTPath H α)
    (hα_symm : IsHSLTPath H α.symm) (q : WhiskerFiber x₀ H x) :
    (fiberTransportWhHomeomorph H α hα hα_symm).symm q = fiberTransportWh H α.symm q := by rfl

/-- In an `H`-SLT space, every path `α : Path x y` induces a homeomorphism
`(p_H⁻¹(y))^wh ≃ₜ (p_H⁻¹(x))^wh` via `fiberTransportWh H α`. -/
def IsHSLTSpace.fiberTransportWhHomeomorph {x₀ x y : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsHSLTSpace x₀ H) (α : Path x y) :
    WhiskerFiber x₀ H y ≃ₜ WhiskerFiber x₀ H x :=
  Papers.arxiv_1704_07408.fiberTransportWhHomeomorph H α
    ((isHSLTSpace_iff_forall_isHSLTPath H).mp h α)
    ((isHSLTSpace_iff_forall_isHSLTPath H).mp h α.symm)

@[simp] theorem IsHSLTSpace.fiberTransportWhHomeomorph_apply {x₀ x y : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsHSLTSpace x₀ H) (α : Path x y)
    (q : WhiskerFiber x₀ H y) :
    h.fiberTransportWhHomeomorph α q = fiberTransportWh H α q := by rfl

@[simp] theorem IsHSLTSpace.fiberTransportWhHomeomorph_symm_apply {x₀ x y : X}
    {H : Subgroup (FundamentalGroup X x₀)} (h : IsHSLTSpace x₀ H) (α : Path x y)
    (q : WhiskerFiber x₀ H x) :
    (h.fiberTransportWhHomeomorph α).symm q = fiberTransportWh H α.symm q := by rfl

end FiberTransportCharacterizations

end Papers.arxiv_1704_07408
