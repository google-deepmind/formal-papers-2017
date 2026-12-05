module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Z. Pashaei, B. Mashayekhy, H. Torabi, M.
   Abdullahi Rashid, "Small Loop Transfer Spaces with Respect to Subgroups of Fundamental
   Groups", arXiv:1704.07408, https://arxiv.org/abs/1704.07408. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.IsLocalHomeomorph
public import Papers.arxiv_1704_07408.EndpointSpace

/-!
# Path Lifting, Relative Small Loop Transfer, and Generalized Coverings

For a pointed space `(X, x₀)` and a subgroup `H ≤ FundamentalGroup X x₀`, this module formalizes
small loop transfer (`IsSLTAt`, `IsSLTSpace`), relative small loop transfer (`IsHSLTAt`,
`conjSubgroup`, `IsHSLTSpace`, `fiberTransportWh`, `IsHSLTPath`), relative homotopical
Hausdorffness and path Hausdorffness (`IsHomotopicallyHausdorffRel`,
`IsHomotopicallyPathHausdorffRel`), unique path lifting for `endpointProjWh`
(`HasUniquePathLifting`), and canonical definitions of `lpc₀`-covering maps (`IsLPC0CoveringMap`)
and Brazas semicovering maps (`IsSemicoveringMap`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_07408.IsSLTAt`, `Papers.arxiv_1704_07408.IsSLTSpace`,
  `Papers.arxiv_1704_07408.IsHomotopicallyHausdorffRel`, and
  `Papers.arxiv_1704_07408.IsHomotopicallyPathHausdorffRel`.
* `Papers.arxiv_1704_07408.HasUniquePathLifting`,
  `Papers.arxiv_1704_07408.exists_path_in_open_of_whiskerLift`,
  `Papers.arxiv_1704_07408.isHomotopicallyHausdorffRel_of_hasUniquePathLifting`, and
  `Papers.arxiv_1704_07408.hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel`
  (with `isHomotopicallyHausdorffRel_of_isHomotopicallyPathHausdorffRel`).
* `Papers.arxiv_1704_07408.IsHSLTAt`, `Papers.arxiv_1704_07408.conjSubgroup`,
  `Papers.arxiv_1704_07408.IsHSLTSpace`, `Papers.arxiv_1704_07408.fiberTransportWh`, and
  `Papers.arxiv_1704_07408.IsHSLTPath`.
* `Papers.arxiv_1704_07408.IsLPC0CoveringMap`,
  `Papers.arxiv_1704_07408.PathHomotopySquare`, and
  `Papers.arxiv_1704_07408.IsSemicoveringMap`.

## Source correspondence

* Section 1 (`main.tex`, lines 231–257): `IsSLTAt`, `IsSLTSpace`,
  `IsHomotopicallyHausdorffRel`, `IsHomotopicallyPathHausdorffRel`, `HasUniquePathLifting`,
  `isHomotopicallyHausdorffRel_of_hasUniquePathLifting`, and
  `hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel`.
* Section 2 (`main.tex`, lines 319–348 and 446–473): `IsHSLTAt`,
  `isHomotopicallyHausdorffRel_of_isHomotopicallyPathHausdorffRel`, `conjSubgroup`, `IsHSLTSpace`,
  `fiberTransportWh`, `IsHSLTPath`, `IsLPC0CoveringMap`, and `IsSemicoveringMap`.
-/

public section
noncomputable section

open scoped unitInterval
open Set Filter Topology CategoryTheory

namespace Papers.arxiv_1704_07408

/-! ### Small loop transfer, homotopical Hausdorffness, and unique path lifting -/

section CorePredicatesAndProp13
variable {X : Type*} [TopologicalSpace X]

/-- `X` is a small loop transfer (SLT) space at `x₀` if for every path `α : Path x₀ x` and every
neighborhood `U ∈ 𝓝 x₀`, there exists `V ∈ 𝓝 x` such that every loop `β : Path x x` in `V` makes
`α * β * α⁻¹` endpoint-homotopic in `X` to some loop `γ : Path x₀ x₀` in `U`. -/
def IsSLTAt (x₀ : X) : Prop :=
  ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, U ∈ 𝓝 x₀ →
    ∃ V ∈ 𝓝 x, ∀ β : Path x x, range β ⊆ V →
      ∃ γ : Path x₀ x₀, range γ ⊆ U ∧ ((α.trans β).trans α.symm).Homotopic γ

theorem isSLTAt_def {x₀ : X} :
    IsSLTAt x₀ ↔ ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, U ∈ 𝓝 x₀ →
      ∃ V ∈ 𝓝 x, ∀ β : Path x x, range β ⊆ V →
        ∃ γ : Path x₀ x₀, range γ ⊆ U ∧ ((α.trans β).trans α.symm).Homotopic γ := by rfl

theorem isSLTAt_iff_open {x₀ : X} :
    IsSLTAt x₀ ↔ ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → x₀ ∈ U →
      ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∀ β : Path x x, range β ⊆ V →
        ∃ γ : Path x₀ x₀, range γ ⊆ U ∧ ((α.trans β).trans α.symm).Homotopic γ := by
  refine ⟨fun h x α U hU hx₀ ↦ ?_, fun h x α U hU ↦ ?_⟩
  · obtain ⟨V, hV, hβ⟩ := h α (hU.mem_nhds hx₀)
    obtain ⟨W, hWV, hW_open, hxW⟩ := mem_nhds_iff.mp hV
    exact ⟨W, hW_open, hxW, fun β hβW ↦ hβ β (hβW.trans hWV)⟩
  · obtain ⟨U₀, hU₀U, hU₀_open, hx₀U₀⟩ := mem_nhds_iff.mp hU
    obtain ⟨V, hV_open, hxV, hβ⟩ := h α hU₀_open hx₀U₀
    exact ⟨V, hV_open.mem_nhds hxV, fun β hβV ↦
      let ⟨γ, hγU₀, hhom⟩ := hβ β hβV; ⟨γ, hγU₀.trans hU₀U, hhom⟩⟩

variable (X) in
/-- `X` is a small loop transfer (SLT) space if `IsSLTAt x₀` holds at every `x₀ : X`. -/
def IsSLTSpace : Prop := ∀ x₀ : X, IsSLTAt x₀

theorem isSLTSpace_def : IsSLTSpace X ↔ ∀ x₀ : X, IsSLTAt x₀ := by rfl

@[simp] theorem isSLTSpace_iff : IsSLTSpace X ↔ ∀ x₀ : X, IsSLTAt x₀ := by rfl

/-- `X` is homotopically Hausdorff relative to `H ≤ π₁(X, x₀)`. -/
def IsHomotopicallyHausdorffRel (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ (x : X) (α : Path x₀ x) (g : FundamentalGroup X x₀), g ∉ H →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
      ∀ γ : Path x x, range γ ⊆ U →
        ¬ inRightCoset H (loopToFundamentalGroup ((α.trans γ).trans α.symm)) g

theorem isHomotopicallyHausdorffRel_def {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsHomotopicallyHausdorffRel x₀ H ↔
      ∀ (x : X) (α : Path x₀ x) (g : FundamentalGroup X x₀), g ∉ H →
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
          ∀ γ : Path x x, range γ ⊆ U →
            ¬ inRightCoset H (loopToFundamentalGroup ((α.trans γ).trans α.symm)) g := by rfl

/-- `X` is homotopically Hausdorff at `x₀` if it is homotopically Hausdorff relative to `⊥`. -/
def IsHomotopicallyHausdorff (x₀ : X) : Prop :=
  IsHomotopicallyHausdorffRel x₀ (⊥ : Subgroup (FundamentalGroup X x₀))

theorem isHomotopicallyHausdorff_def {x₀ : X} :
    IsHomotopicallyHausdorff x₀ ↔
      IsHomotopicallyHausdorffRel x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) := by rfl

@[simp] theorem isHomotopicallyHausdorff_iff {x₀ : X} :
    IsHomotopicallyHausdorff x₀ ↔
      IsHomotopicallyHausdorffRel x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) := by rfl

/-- `X` is homotopically path Hausdorff relative to a subset `C ⊆ FundamentalGroup X x₀`. -/
def IsHomotopicallyPathHausdorffRelSet (x₀ : X) (C : Set (FundamentalGroup X x₀)) : Prop :=
  ∀ (x : X) (α β : Path x₀ x), loopOfPair α β ∉ C →
    ∃ (n : ℕ) (part : StrictPartition n) (U : Fin n → Set X),
      (∀ i : Fin n, IsOpen (U i)) ∧
      (∀ i : Fin n, MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (U i)) ∧
      ∀ γ : Path x₀ x,
        (∀ i : Fin n, MapsTo γ (Icc (part.t i.castSucc) (part.t i.succ)) (U i)) →
        (∀ j : Fin (n + 1), γ (part.t j) = α (part.t j)) → loopOfPair γ β ∉ C

theorem isHomotopicallyPathHausdorffRelSet_def {x₀ : X} (C : Set (FundamentalGroup X x₀)) :
    IsHomotopicallyPathHausdorffRelSet x₀ C ↔
      ∀ (x : X) (α β : Path x₀ x), loopOfPair α β ∉ C →
        ∃ (n : ℕ) (part : StrictPartition n) (U : Fin n → Set X),
          (∀ i : Fin n, IsOpen (U i)) ∧
          (∀ i : Fin n, MapsTo α (Icc (part.t i.castSucc) (part.t i.succ)) (U i)) ∧
          ∀ γ : Path x₀ x,
            (∀ i : Fin n, MapsTo γ (Icc (part.t i.castSucc) (part.t i.succ)) (U i)) →
            (∀ j : Fin (n + 1), γ (part.t j) = α (part.t j)) → loopOfPair γ β ∉ C := by rfl

/-- `X` is homotopically path Hausdorff relative to `H ≤ π₁(X, x₀)`. -/
def IsHomotopicallyPathHausdorffRel (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  IsHomotopicallyPathHausdorffRelSet x₀ (H : Set (FundamentalGroup X x₀))

theorem isHomotopicallyPathHausdorffRel_def {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsHomotopicallyPathHausdorffRel x₀ H ↔
      IsHomotopicallyPathHausdorffRelSet x₀ (H : Set (FundamentalGroup X x₀)) := by rfl

@[simp] theorem isHomotopicallyPathHausdorffRel_iff {x₀ : X}
    (H : Subgroup (FundamentalGroup X x₀)) :
    IsHomotopicallyPathHausdorffRel x₀ H ↔
      IsHomotopicallyPathHausdorffRelSet x₀ (H : Set (FundamentalGroup X x₀)) := by rfl

/-- Unique path lifting property for a map `p : E → Y` out of a topological space `E`. -/
def HasUniquePathLifting {E Y : Type*} [TopologicalSpace E] (p : E → Y) : Prop :=
  ∀ ⦃e : E⦄ (α β : C(I, E)), α 0 = e → β 0 = e → p ∘ α = p ∘ β → α = β

theorem hasUniquePathLifting_def {E Y : Type*} [TopologicalSpace E] (p : E → Y) :
    HasUniquePathLifting p ↔
      ∀ ⦃e : E⦄ (α β : C(I, E)), α 0 = e → β 0 = e → p ∘ α = p ∘ β → α = β := by rfl

@[simp] theorem hasUniquePathLifting_iff {E Y : Type*} [TopologicalSpace E] (p : E → Y) :
    HasUniquePathLifting p ↔ ∀ (α β : C(I, E)), α 0 = β 0 → p ∘ α = p ∘ β → α = β :=
  ⟨fun h α β h0 hp ↦ h α β rfl h0.symm hp, fun h _ α β hα hβ hp ↦ h α β (hα.trans hβ.symm) hp⟩

/-- If `p_H : WhiskerEndpointSpace x₀ H → X` has the unique path lifting property, then `X` is
homotopically Hausdorff relative to `H`. -/
theorem isHomotopicallyHausdorffRel_of_hasUniquePathLifting {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)}
    (hUPL : HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H))) :
    IsHomotopicallyHausdorffRel x₀ H := by
  intro x α g hg; obtain ⟨δ, rfl⟩ := surjective_loopToFundamentalGroup x₀ g
  let p₁ : WhiskerEndpointSpace x₀ H := mkWhiskerPath H α
  let p₂ : WhiskerEndpointSpace x₀ H := mkWhiskerPath H (δ.trans α)
  have hp_ne : p₁ ≠ p₂ := fun heq ↦ hg <| by
    have hmem : loopOfPair (δ.trans α) α ∈ H := mkWhiskerPath_eq_iff.mp heq.symm
    have h1 := loopOfPair_append_right δ (Path.refl x₀) α
    have h2 := loopOfPair_eq_of_homotopic (.refl (δ.trans α)) (Path.Homotopic.refl_trans α)
    rwa [← h2, h1, loopOfPair_loops, loopToFundamentalGroup_refl, inv_one, one_mul] at hmem
  by_contra h_contra; push Not at h_contra
  have hp_nhds : ∀ O : Set (WhiskerEndpointSpace x₀ H), IsOpen O → p₂ ∈ O → p₁ ∈ O := by
    intro O hO hp₂O
    obtain ⟨U, ⟨hU, hxU⟩, hUO⟩ :=
      (hasBasis_nhds_mkWhiskerPath_open H (δ.trans α)).mem_iff.mp (hO.mem_nhds hp₂O)
    obtain ⟨γ, hγU, hcoset⟩ := h_contra U hU hxU
    rw [inRightCoset_loopToFundamentalGroup_iff] at hcoset
    have hp₁_eq : p₁ = mkWhiskerPath H ((δ.trans α).trans γ.symm) := by
      rw [mkWhiskerPath_eq_iff]
      have h2 : (((δ.trans α).trans γ.symm).trans γ).Homotopic (δ.trans α) :=
        (Path.Homotopic.trans_assoc _ _ _).trans
          (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.symm_trans γ))
      have h4 : ((δ.trans α).trans α.symm).Homotopic δ := (Path.Homotopic.trans_assoc _ _ _).trans
          (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.trans_symm α))
      rwa [← loopOfPair_append_right α ((δ.trans α).trans γ.symm) γ,
        loopOfPair_eq_of_homotopic (.refl _) h2,
        ← loopOfPair_append_right (α.trans γ) (δ.trans α) α.symm,
        loopOfPair_eq_of_homotopic (.refl _) h4]
    rw [hp₁_eq]; exact hUO (mem_whiskerSetWh_iff.mpr
      ⟨x, γ.symm, fun _ ⟨s, hs⟩ ↦ hs ▸ hγU (mem_range_self _), rfl⟩)
  classical
  let L : C(I, WhiskerEndpointSpace x₀ H) := ⟨fun t ↦ if t = 1 then p₂ else p₁, by
    rw [continuous_def]; intro O hO; by_cases hp₂ : p₂ ∈ O
    · have hp₁ := hp_nhds O hO hp₂; convert isOpen_univ using 1
      ext t; simp only [mem_preimage, mem_univ, iff_true]; split_ifs <;> assumption
    · by_cases hp₁ : p₁ ∈ O
      · convert (isClosed_singleton (x := (1 : I))).isOpen_compl using 1
        ext t; simp only [mem_preimage, mem_compl_iff, mem_singleton_iff]
        split_ifs with ht <;> simp [ht, hp₁, hp₂]
      · convert isOpen_empty using 1; ext t
        simp only [mem_preimage, mem_empty_iff_false, iff_false]; split_ifs <;> assumption⟩
  have hL0 : L 0 = ContinuousMap.const I p₁ 0 := by
    change (if (0 : I) = 1 then p₂ else p₁) = p₁
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h zero_ne_one]
  have hproj : endpointProjWh ∘ L = endpointProjWh ∘ ContinuousMap.const I p₁ := by
    ext t; change endpointProjWh (if t = 1 then p₂ else p₁) = endpointProjWh p₁
    split_ifs <;> simp [p₁, p₂]
  have hEq := (hasUniquePathLifting_iff _).mp hUPL L (ContinuousMap.const I p₁) hL0 hproj
  exact hp_ne (by simpa [L] using (DFunLike.congr_fun hEq 1).symm)

private lemma range_concat_subset :
    ∀ {n : ℕ} {p : Fin (n + 1) → X} {F : ∀ k : Fin n, Path (p k.castSucc) (p k.succ)} {W : Set X},
      p 0 ∈ W → (∀ k : Fin n, range (F k) ⊆ W) → range (Path.concat p F) ⊆ W
  | 0, _, _, _, hp0, _ => by rw [Path.concat_zero]; rintro _ ⟨_, rfl⟩; exact hp0
  | m + 1, p, F, _, hp0, hF => by
    rw [Path.concat_succ]
    exact (Path.trans_range _ _).subset.trans
      (union_subset (range_concat_subset hp0 fun k ↦ hF k.castSucc) (hF (Fin.last m)))

private lemma concat_whisker_step {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)} :
    ∀ {M : ℕ} (e : Fin (M + 1) → WhiskerEndpointSpace x₀ H) (p : Fin (M + 1) → X)
      (F : ∀ k : Fin M, Path (p k.castSucc) (p k.succ))
      (_ : ∀ (k : Fin M) (ζ : Path x₀ (p k.castSucc)),
        e k.castSucc = mkWhiskerPath H ζ → e k.succ = mkWhiskerPath H (ζ.trans (F k)))
      (ζ₀ : Path x₀ (p 0)), e 0 = mkWhiskerPath H ζ₀ →
      e (Fin.last M) = mkWhiskerPath H (ζ₀.trans (Path.concat p F))
  | 0, e, _, _, _, ζ₀, he0 => by
    rw [Path.concat_zero]
    exact he0.trans (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl ζ₀)).symm
  | M + 1, e, p, F, hstep, ζ₀, he0 => by
    have hprev := concat_whisker_step (e ∘ Fin.castSucc) (p ∘ Fin.castSucc)
      (fun k ↦ F k.castSucc) (fun k ζ hk ↦ hstep k.castSucc ζ hk) ζ₀ he0
    have hlast : e (Fin.last (M + 1)) = _ := hstep (Fin.last M) _ hprev; rw [Path.concat_succ]
    exact hlast.trans (mkWhiskerPath_eq_of_homotopic H
      (Path.Homotopic.trans_assoc ζ₀ _ (F (Fin.last M))))

/-- Any continuous path `L : C(I, WhiskerEndpointSpace x₀ H)` whose endpoint projection stays in an
open set `W ⊆ X` transports its initial class `mkWhiskerPath H ζ` to `mkWhiskerPath H (ζ.trans μ)`
along some path `μ` in `W`. -/
theorem exists_path_in_open_of_whiskerLift {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (L : C(I, WhiskerEndpointSpace x₀ H)) {W : Set X} (hW : IsOpen W)
    (hLW : ∀ t : I, endpointProjWh (L t) ∈ W) :
    ∃ μ : Path (endpointProjWh (L 0)) (endpointProjWh (L 1)), range μ ⊆ W ∧
      ∀ ζ : Path x₀ (endpointProjWh (L 0)),
        L 0 = mkWhiskerPath H ζ → L 1 = mkWhiskerPath H (ζ.trans μ) := by
  have hrep : ∀ s : I, ∃ η : Path x₀ (endpointProjWh (L s)), L s = mkWhiskerPath H η := fun s ↦ by
    obtain ⟨y, η, hη⟩ := exists_mkWhiskerPath_eq H (L s)
    obtain rfl : y = endpointProjWh (L s) := by rw [hη, endpointProjWh_mkWhiskerPath]
    exact ⟨η, hη⟩
  choose η hη using hrep
  obtain ⟨u, hu0, hu_mono, ⟨N, huN⟩, hcover⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
      (c := fun s : I ↦ L ⁻¹' whiskerSetWh H (η s) W)
      (fun s ↦ (isOpen_whiskerSetWh (η s) hW (hLW s)).preimage L.continuous)
      (fun s _ ↦ mem_iUnion.mpr ⟨s, mem_whiskerSetWh_iff.mpr
        ⟨endpointProjWh (L s), Path.refl _, by rintro _ ⟨_, rfl⟩; exact hLW s,
          (hη s).trans (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.trans_refl _)).symm⟩⟩)
  have huN1 : u N = 1 := huN N le_rfl
  have hstep : ∀ k : Fin N,
      ∃ μk : Path (endpointProjWh (L (u k.castSucc))) (endpointProjWh (L (u k.succ))),
        range μk ⊆ W ∧ ∀ ζ : Path x₀ (endpointProjWh (L (u k.castSucc))),
          L (u k.castSucc) = mkWhiskerPath H ζ → L (u k.succ) = mkWhiskerPath H (ζ.trans μk) :=
    fun k ↦ by
      obtain ⟨s, hs⟩ := hcover k.val
      obtain ⟨y₁, ξ₁, hξ₁W, hξ₁⟩ := mem_whiskerSetWh_iff.mp (hs ⟨le_rfl, hu_mono k.val.le_succ⟩)
      have hξ₁' : L (u k.castSucc) = mkWhiskerPath H ((η s).trans ξ₁) := hξ₁
      obtain rfl : y₁ = endpointProjWh (L (u k.castSucc)) := by
        rw [hξ₁', endpointProjWh_mkWhiskerPath]
      obtain ⟨y₂, ξ₂, hξ₂W, hξ₂⟩ := mem_whiskerSetWh_iff.mp (hs ⟨hu_mono k.val.le_succ, le_rfl⟩)
      have hξ₂' : L (u k.succ) = mkWhiskerPath H ((η s).trans ξ₂) := hξ₂
      obtain rfl : y₂ = endpointProjWh (L (u k.succ)) := by
        rw [hξ₂', endpointProjWh_mkWhiskerPath]
      refine ⟨ξ₁.symm.trans ξ₂, ?_, fun ζ hζ ↦ ?_⟩
      · rw [Path.trans_range]
        exact union_subset (fun _ ⟨t, ht⟩ ↦ ht ▸ hξ₁W (mem_range_self _)) hξ₂W
      · have hhom : (((η s).trans ξ₁).trans (ξ₁.symm.trans ξ₂)).Homotopic ((η s).trans ξ₂) :=
          ((Path.Homotopic.trans_assoc _ _ _).trans
            ((Path.Homotopic.refl _).hcomp (Path.Homotopic.trans_assoc _ _ _).symm)).trans
            ((Path.Homotopic.refl _).hcomp
              (Path.Homotopic.trans_left_of_nullhomotopic (Path.Homotopic.trans_symm ξ₁)))
        exact hξ₂'.trans ((mkWhiskerPath_eq_of_homotopic H hhom).symm.trans
          (mkWhiskerPath_trans_congr (hζ.symm.trans hξ₁') (ξ₁.symm.trans ξ₂)).symm)
  choose μk hμkW hμk_step using hstep; let p : Fin (N + 1) → X := fun j ↦ endpointProjWh (L (u j))
  let μ_raw : Path (p 0) (p (Fin.last N)) := Path.concat p μk
  have hp0 : p 0 = endpointProjWh (L 0) := by dsimp [p]; rw [hu0]
  have hpN : p (Fin.last N) = endpointProjWh (L 1) := by dsimp [p]; rw [huN1]
  refine ⟨μ_raw.cast hp0.symm hpN.symm, fun _ ⟨t, ht⟩ ↦
    ht ▸ range_concat_subset (hp0.symm ▸ hLW 0) hμkW (mem_range_self t), fun ζ hζ ↦ ?_⟩
  have hlast := concat_whisker_step (fun j : Fin (N + 1) ↦ L (u j)) p μk hμk_step
    (ζ.cast rfl hp0) (by dsimp; rw [hu0, mkWhiskerPath_cast]; exact hζ)
  dsimp at hlast; rw [huN1] at hlast
  have hcast_trans : (ζ.cast rfl hp0).trans μ_raw =
      (ζ.trans (μ_raw.cast hp0.symm hpN.symm)).cast rfl hpN := by ext t; simp [Path.trans_apply]
  exact hlast.trans (by
    change mkWhiskerPath H ((ζ.cast rfl hp0).trans μ_raw) = _; rw [hcast_trans, mkWhiskerPath_cast])

/-- If `X` is homotopically path Hausdorff relative to `H`, then
`p_H : WhiskerEndpointSpace x₀ H → X` has the unique path lifting property. -/
theorem hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hPH : IsHomotopicallyPathHausdorffRel x₀ H) :
    HasUniquePathLifting (endpointProjWh (x₀ := x₀) (H := H)) := by
  suffices h_one : ∀ (y₀ y₁ : X) (L : C(I, WhiskerEndpointSpace x₀ H)) (ω : Path y₀ y₁)
      (α₀ : Path x₀ y₀), (∀ t, endpointProjWh (L t) = ω t) → L 0 = mkWhiskerPath H α₀ →
      L 1 = mkWhiskerPath H (α₀.trans ω) by
    rw [hasUniquePathLifting_iff]; intro L₁ L₂ h0 hproj; apply ContinuousMap.ext; intro s₀
    let reparam : C(I, I) := ⟨Icc.convexComb 0 s₀, Icc.continuous_convexComb 0 s₀⟩
    let M₁ := L₁.comp reparam; let M₂ := L₂.comp reparam
    let ω : Path (endpointProjWh (M₁ 0)) (endpointProjWh (M₁ 1)) :=
      ⟨⟨endpointProjWh ∘ M₁, (continuous_endpointProjWh H).comp M₁.continuous⟩, rfl, rfl⟩
    obtain ⟨y₀, α₀, hα₀⟩ := exists_mkWhiskerPath_eq H (M₁ 0)
    obtain rfl : y₀ = endpointProjWh (M₁ 0) := by rw [hα₀, endpointProjWh_mkWhiskerPath]
    have h1 := h_one _ _ M₁ ω α₀ (fun _ ↦ rfl) hα₀
    have hM0 : M₂ 0 = M₁ 0 := by simpa [M₁, M₂, reparam] using h0.symm
    have h2 := h_one _ _ M₂ ω α₀ (fun t ↦ (congrFun hproj (reparam t)).symm) (hM0.trans hα₀)
    simpa [M₁, M₂, reparam] using h1.trans h2.symm
  intro y₀ y₁ L ω α₀ hω hL0; let α : Path x₀ y₁ := α₀.trans ω
  obtain ⟨z₁, β, hL1⟩ := exists_mkWhiskerPath_eq H (L 1)
  obtain rfl : y₁ = z₁ := by
    have := congrArg endpointProjWh hL1; rw [endpointProjWh_mkWhiskerPath, hω 1, ω.target] at this
    exact this
  rw [hL1, mkWhiskerPath_eq_iff]; by_contra h_not_in
  have hrefl_α₀ : mkWhiskerPath H ((Path.refl x₀).trans α₀) = L 0 :=
    (mkWhiskerPath_eq_of_homotopic H (Path.Homotopic.refl_trans α₀)).trans hL0.symm
  let L_hat : Path (mkWhiskerPath H (Path.refl x₀)) (L 1) :=
    ((whiskerLiftPath H (Path.refl x₀) α₀).cast rfl hrefl_α₀.symm).trans ⟨L, rfl, rfl⟩
  have hproj_hat : ∀ t : I, endpointProjWh (L_hat t) = α t := fun t ↦ by
    simp only [L_hat, α, Path.trans_apply]; split_ifs <;> simp [hω]
  obtain ⟨n, part, U, hU_open, hαU, hsep⟩ := hPH _ α β (by
    rw [loopOfPair_symm]; exact fun h ↦ h_not_in (by simpa using H.inv_mem h))
  have hseg : ∀ i : Fin n, ∃ seg : Path (α (part.t i.castSucc)) (α (part.t i.succ)),
      range seg ⊆ U i ∧ ∀ ζ : Path x₀ (α (part.t i.castSucc)),
        L_hat (part.t i.castSucc) = mkWhiskerPath H ζ →
        L_hat (part.t i.succ) = mkWhiskerPath H (ζ.trans seg) := fun i ↦ by
    let subL := (L_hat.subpath (part.t i.castSucc) (part.t i.succ)).toContinuousMap
    obtain ⟨μ, hμU, hμ_step⟩ := exists_path_in_open_of_whiskerLift subL (hU_open i) fun t ↦ by
      change endpointProjWh (L_hat (Icc.convexComb _ _ t)) ∈ U i; rw [hproj_hat]
      exact hαU i ⟨Icc.le_convexComb (part.t_castSucc_le_succ i) t,
        Icc.convexComb_le (part.t_castSucc_le_succ i) t⟩
    have h0_eq : subL 0 = L_hat (part.t i.castSucc) := (L_hat.subpath _ _).source
    have h1_eq : subL 1 = L_hat (part.t i.succ) := (L_hat.subpath _ _).target
    have hp0_eq := (congrArg endpointProjWh h0_eq).trans (hproj_hat _)
    have hp1_eq := (congrArg endpointProjWh h1_eq).trans (hproj_hat _)
    let seg := μ.cast hp0_eq.symm hp1_eq.symm
    refine ⟨seg, fun _ ⟨t, ht⟩ ↦ ht ▸ hμU (mem_range_self t), fun ζ hζ ↦ ?_⟩
    have hstep := hμ_step (ζ.cast rfl hp0_eq)
      (h0_eq.trans (hζ.trans (mkWhiskerPath_cast H ζ hp0_eq).symm))
    have hcast_eq : (ζ.cast rfl hp0_eq).trans μ = (ζ.trans seg).cast rfl hp1_eq := by
      ext s; simp [seg, Path.trans_apply]
    exact h1_eq.symm.trans (hstep.trans (by rw [hcast_eq, mkWhiskerPath_cast]))
  choose seg hsegU hseg_step using hseg; have hα0 : (α ∘ part.t) 0 = x₀ := by simp [α]
  have hα1 : y₁ = (α ∘ part.t) (Fin.last n) := by simp [α]
  let γ : Path x₀ y₁ := (gluedPathOnPartition part (α ∘ part.t) seg).cast hα0.symm hα1
  have hnot := hsep γ (fun i ↦ mapsTo_gluedPathOnPartition part (α ∘ part.t) seg (hsegU i))
    (fun j ↦ gluedPathOnPartition_apply_vertex part (α ∘ part.t) seg j)
  have h0_init : L_hat (part.t 0) = mkWhiskerPath H ((Path.refl x₀).cast rfl hα0) :=
    (congrArg L_hat part.t_zero).trans (L_hat.source.trans (mkWhiskerPath_cast H _ hα0).symm)
  have hlast := concat_whisker_step (L_hat ∘ part.t) (α ∘ part.t) seg hseg_step _ h0_init
  have hL1' := hL1.symm.trans
    (L_hat.target.symm.trans ((congrArg L_hat part.t_last.symm).trans hlast))
  have hrefl_tr : (((Path.refl x₀).cast rfl hα0).trans (Path.concat (α ∘ part.t) seg)).Homotopic
      ((Path.concat (α ∘ part.t) seg).cast hα0.symm rfl) := by
    have h_eq_tr : ((Path.refl x₀).cast rfl hα0).trans (Path.concat (α ∘ part.t) seg) =
        ((Path.refl ((α ∘ part.t) 0)).trans (Path.concat (α ∘ part.t) seg)).cast hα0.symm rfl := by
      ext s; simp [Path.trans_apply]
    rw [h_eq_tr]; exact (Path.Homotopic.refl_trans _).pathCast hα0.symm rfl
  have hγ_eq := (mkWhiskerPath_eq_of_homotopic H
    ((homotopic_gluedPathOnPartition_concat part (α ∘ part.t) seg).pathCast hα0.symm hα1)).trans
    ((mkWhiskerPath_cast H ((Path.concat (α ∘ part.t) seg).cast hα0.symm rfl) hα1).trans
      (mkWhiskerPath_eq_of_homotopic H hrefl_tr.symm))
  exact hnot (mkWhiskerPath_eq_iff.mp (hγ_eq.trans hL1'.symm))

/-- Homotopical path Hausdorffness relative to `H` implies homotopical Hausdorffness relative to
`H`, unconditionally for every topological space `X`. -/
theorem isHomotopicallyHausdorffRel_of_isHomotopicallyPathHausdorffRel {x₀ : X}
    {H : Subgroup (FundamentalGroup X x₀)} (hPH : IsHomotopicallyPathHausdorffRel x₀ H) :
    IsHomotopicallyHausdorffRel x₀ H :=
  isHomotopicallyHausdorffRel_of_hasUniquePathLifting
    (hasUniquePathLifting_endpointProjWh_of_isHomotopicallyPathHausdorffRel hPH)

end CorePredicatesAndProp13

/-! ### Relative small loop transfer (`IsHSLTAt`, `conjSubgroup`, `IsHSLTSpace`, `IsHSLTPath`) -/

section RelativeSLT
variable {X : Type*} [TopologicalSpace X]

/-- Pointed `(X, x₀)` is `H`-small loop transfer (`H`-SLT) at `x₀` if for every path `α : Path x₀ x`
and every open neighborhood `U` of `x₀`, there exists an open neighborhood `V` of `x` such that for
every loop `β : Path x x` in `V`, there is a loop `γ : Path x₀ x₀` in `U` with
`mkWhiskerPath H ((α.trans β).trans α.symm) = mkWhiskerPath H γ`. -/
def IsHSLTAt (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → x₀ ∈ U →
    ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ β : Path x x, range β ⊆ V →
        ∃ γ : Path x₀ x₀, range γ ⊆ U ∧
          mkWhiskerPath H ((α.trans β).trans α.symm) = mkWhiskerPath H γ

theorem isHSLTAt_def {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsHSLTAt x₀ H ↔
      ∀ ⦃x : X⦄ (α : Path x₀ x) ⦃U : Set X⦄, IsOpen U → x₀ ∈ U →
        ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
          ∀ β : Path x x, range β ⊆ V →
            ∃ γ : Path x₀ x₀, range γ ⊆ U ∧
              mkWhiskerPath H ((α.trans β).trans α.symm) = mkWhiskerPath H γ := by rfl

theorem isSLTAt_iff_isHSLTAt_bot {x₀ : X} :
    IsSLTAt x₀ ↔ IsHSLTAt x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) := by
  rw [isSLTAt_iff_open, isHSLTAt_def]
  refine forall_congr' fun x ↦ forall_congr' fun α ↦ forall_congr' fun U ↦
    imp_congr_right fun _ ↦ imp_congr_right fun _ ↦ exists_congr fun V ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ forall_congr' fun β ↦
    imp_congr_right fun _ ↦ exists_congr fun γ ↦ and_congr_right fun _ ↦ ?_
  rw [mkWhiskerPath_eq_iff, Subgroup.mem_bot, loopOfPair_eq_one_iff]

theorem IsHSLTAt.mono {x₀ : X} {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K)
    (h : IsHSLTAt x₀ H) : IsHSLTAt x₀ K := fun _ α _ hU hx₀ ↦
  let ⟨V, hV, hxV, hβ⟩ := h α hU hx₀
  ⟨V, hV, hxV, fun β hβV ↦
    let ⟨γ, hγU, h_eq⟩ := hβ β hβV
    ⟨γ, hγU, mkWhiskerPath_eq_iff.mpr (hHK (mkWhiskerPath_eq_iff.mp h_eq))⟩⟩

theorem isHSLTAt_top (x₀ : X) : IsHSLTAt x₀ (⊤ : Subgroup (FundamentalGroup X x₀)) :=
  fun x _ _ _ hx₀ ↦ ⟨univ, isOpen_univ, mem_univ x, fun _ _ ↦
    ⟨Path.refl x₀, by rintro _ ⟨_, rfl⟩; exact hx₀,
      mkWhiskerPath_eq_iff.mpr (Subgroup.mem_top _)⟩⟩

theorem fundamentalGroupMulEquivOfPath_loop {x₀ x : X} (μ : Path x₀ x) (η : Path x₀ x₀) :
    FundamentalGroup.fundamentalGroupMulEquivOfPath μ (loopToFundamentalGroup η) =
      loopToFundamentalGroup ((μ.symm.trans η).trans μ) := by
  let f : FundamentalGroupoid.mk x₀ ⟶ FundamentalGroupoid.mk x := Path.Homotopic.Quotient.mk μ
  have hinv : inv f = (Path.Homotopic.Quotient.mk μ).symm :=
    CategoryTheory.IsIso.inv_eq_of_hom_inv_id (by
      change Path.Homotopic.Quotient.trans _ _ = _; rw [Path.Homotopic.Quotient.trans_symm]; rfl)
  ext
  suffices (Path.Homotopic.Quotient.trans (inv f) (Path.Homotopic.Quotient.mk η)).trans
      (Path.Homotopic.Quotient.mk μ) =
      ((Path.Homotopic.Quotient.mk μ).symm.trans (Path.Homotopic.Quotient.mk η)).trans
        (Path.Homotopic.Quotient.mk μ) by
    simpa [FundamentalGroup.fundamentalGroupMulEquivOfPath, loopToFundamentalGroup_def,
      FundamentalGroupoid.comp_eq, f, ← Path.Homotopic.Quotient.trans_assoc] using this
  rw [hinv]

theorem fundamentalGroupMulEquivOfPath_symm_loop {x₀ x : X} (μ : Path x₀ x) (ω : Path x x) :
    (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).symm (loopToFundamentalGroup ω) =
      loopToFundamentalGroup ((μ.trans ω).trans μ.symm) := by
  apply (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).injective
  rw [MulEquiv.apply_symm_apply, fundamentalGroupMulEquivOfPath_loop]
  ext
  simp only [loopToFundamentalGroup_def, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_symm, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]
  rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.symm_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- Conjugate subgroup `[μ⁻¹ H μ] ≤ FundamentalGroup X x` transported along `μ : Path x₀ x`. -/
def conjSubgroup {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) (μ : Path x₀ x) :
    Subgroup (FundamentalGroup X x) :=
  H.map (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).toMonoidHom

theorem conjSubgroup_def {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) (μ : Path x₀ x) :
    conjSubgroup H μ = H.map (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).toMonoidHom := by
  rfl

@[simp] theorem loopToFundamentalGroup_mem_conjSubgroup_iff {x₀ x : X}
    (H : Subgroup (FundamentalGroup X x₀)) (μ : Path x₀ x) (ω : Path x x) :
    loopToFundamentalGroup ω ∈ conjSubgroup H μ ↔
      loopToFundamentalGroup ((μ.trans ω).trans μ.symm) ∈ H := by
  rw [conjSubgroup, Subgroup.mem_map_equiv, fundamentalGroupMulEquivOfPath_symm_loop]

@[simp] theorem conjSubgroup_refl {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    conjSubgroup H (Path.refl x₀) = H := by
  ext g; obtain ⟨ω, rfl⟩ := surjective_loopToFundamentalGroup x₀ g
  rw [loopToFundamentalGroup_mem_conjSubgroup_iff]
  suffices loopToFundamentalGroup (((Path.refl x₀).trans ω).trans (Path.refl x₀).symm) =
      loopToFundamentalGroup ω by rw [this]
  ext; simp [loopToFundamentalGroup_def]

theorem conjSubgroup_trans {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀))
    (μ₁ : Path x₀ x) (μ₂ : Path x y) :
    conjSubgroup (conjSubgroup H μ₁) μ₂ = conjSubgroup H (μ₁.trans μ₂) := by
  ext g; obtain ⟨ω, rfl⟩ := surjective_loopToFundamentalGroup y g
  simp only [loopToFundamentalGroup_mem_conjSubgroup_iff]
  suffices loopToFundamentalGroup ((μ₁.trans ((μ₂.trans ω).trans μ₂.symm)).trans μ₁.symm) =
      loopToFundamentalGroup (((μ₁.trans μ₂).trans ω).trans (μ₁.trans μ₂).symm) by rw [this]
  ext; simp [loopToFundamentalGroup_def, Path.trans_symm, Path.Homotopic.Quotient.trans_assoc]

@[simp] theorem conjSubgroup_bot {x₀ x : X} (μ : Path x₀ x) :
    conjSubgroup (⊥ : Subgroup (FundamentalGroup X x₀)) μ = ⊥ := Subgroup.map_bot _

@[simp] theorem conjSubgroup_top {x₀ x : X} (μ : Path x₀ x) :
    conjSubgroup (⊤ : Subgroup (FundamentalGroup X x₀)) μ = ⊤ :=
  Subgroup.map_top_of_surjective _ (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).surjective

instance instNormalConjSubgroup {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀)) [H.Normal]
    (μ : Path x₀ x) : (conjSubgroup H μ).Normal :=
  ⟨fun _ hx g ↦ by
    obtain ⟨n, hn, rfl⟩ := hx
    obtain ⟨g₀, rfl⟩ := (FundamentalGroup.fundamentalGroupMulEquivOfPath μ).surjective g
    exact ⟨g₀ * n * g₀⁻¹, ‹H.Normal›.conj_mem n hn g₀, by simp⟩⟩

/-- `X` is an `H`-SLT space if `(X, x)` is `[μ⁻¹ H μ]`-SLT at `x` for every `x : X` and every path
`μ : Path x₀ x`. -/
def IsHSLTSpace (x₀ : X) (H : Subgroup (FundamentalGroup X x₀)) : Prop :=
  ∀ (x : X) (μ : Path x₀ x), IsHSLTAt x (conjSubgroup H μ)

theorem isHSLTSpace_def {x₀ : X} (H : Subgroup (FundamentalGroup X x₀)) :
    IsHSLTSpace x₀ H ↔ ∀ (x : X) (μ : Path x₀ x), IsHSLTAt x (conjSubgroup H μ) := by rfl

theorem IsHSLTSpace.isHSLTAt_basepoint {x₀ : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsHSLTSpace x₀ H) : IsHSLTAt x₀ H := by
  simpa [conjSubgroup_refl] using h x₀ (Path.refl x₀)

theorem IsHSLTSpace.conj {x₀ x : X} {H : Subgroup (FundamentalGroup X x₀)}
    (h : IsHSLTSpace x₀ H) (μ : Path x₀ x) : IsHSLTSpace x (conjSubgroup H μ) :=
  fun y ν ↦ by simpa [conjSubgroup_trans] using h y (μ.trans ν)

theorem IsHSLTSpace.mono {x₀ : X} {H K : Subgroup (FundamentalGroup X x₀)} (hHK : H ≤ K)
    (h : IsHSLTSpace x₀ H) : IsHSLTSpace x₀ K :=
  fun x μ ↦ (h x μ).mono (Subgroup.map_mono hHK)

theorem isHSLTSpace_of_isSLTSpace {x₀ : X} (H : Subgroup (FundamentalGroup X x₀))
    (h : IsSLTSpace X) : IsHSLTSpace x₀ H :=
  fun x _ ↦ (isSLTAt_iff_isHSLTAt_bot.mp (h x)).mono bot_le

theorem isSLTSpace_iff_isHSLTSpace_bot [PathConnectedSpace X] (x₀ : X) :
    IsSLTSpace X ↔ IsHSLTSpace x₀ (⊥ : Subgroup (FundamentalGroup X x₀)) :=
  ⟨isHSLTSpace_of_isSLTSpace ⊥, fun h x ↦ isSLTAt_iff_isHSLTAt_bot.mpr <| by
    simpa using h x (PathConnectedSpace.somePath x₀ x)⟩

private def fiberTransportAux {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y)
    (p : EndpointQuotient x₀ H) (hp : endpointProj p = y) : WhiskerFiber x₀ H x :=
  endpointQuotientRec
    (motive := fun p : EndpointQuotient x₀ H ↦ endpointProj p = y → WhiskerFiber x₀ H x)
    (fun (γ : BasedPath x₀) (hγ : endpointProj (mkH H γ) = y) ↦
      mkWhiskerFiber H ((γ.toPath.cast rfl ((endpointProj_mkH H γ).symm.trans hγ).symm).trans
        α.symm))
    (fun γ₁ γ₂ hrel ↦ by
      obtain ⟨hend, hmem⟩ := (simH_def H γ₁ γ₂).mp hrel
      refine Function.hfunext
        (congrArg (· = y) ((endpointProj_mkH H γ₁).trans (hend.trans (endpointProj_mkH H γ₂).symm)))
        fun h₁ h₂ _ ↦ heq_of_eq ?_
      rw [mkWhiskerFiber_eq_iff, loopOfPair_append_right]
      have hcast : γ₁.toPath.cast rfl ((endpointProj_mkH H γ₁).symm.trans h₁).symm =
          (γ₁.toPath.cast rfl hend.symm).cast rfl
            ((endpointProj_mkH H γ₂).symm.trans h₂).symm := by ext t; rfl
      rwa [hcast, loopOfPair_cast])
    p hp

/-- Canonical fiber transport `(p_H⁻¹(y))^wh → (p_H⁻¹(x))^wh` along `α : Path x y` sending
`[δ]_H ↦ [δ * α⁻¹]_H` via `endpointQuotientRec` without arbitrary representative choices. -/
def fiberTransportWh {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y)
    (q : WhiskerFiber x₀ H y) : WhiskerFiber x₀ H x :=
  fiberTransportAux H α (ofWhisker q.1) ((endpointProj_ofWhisker q.1).trans q.2)

@[simp] theorem fiberTransportWh_mkWhiskerFiber {x₀ x y : X}
    (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y) (δ : Path x₀ y) :
    fiberTransportWh H α (mkWhiskerFiber H δ) = mkWhiskerFiber H (δ.trans α.symm) := by
  suffices ∀ (p : EndpointQuotient x₀ H) (hp : endpointProj p = y),
      p = mkH H (BasedPath.ofPath δ) →
      fiberTransportAux H α p hp = mkWhiskerFiber H (δ.trans α.symm) from
    this _ _ (by simp)
  rintro _ hp rfl
  dsimp [fiberTransportAux]; rw [endpointQuotientRec_mkH]
  refine congrArg (mkWhiskerFiber H) (Path.ext (funext fun t ↦ ?_))
  simp only [Path.trans_apply]; split_ifs <;> rfl

@[simp] theorem fiberTransportWh_refl {x₀ x : X} (H : Subgroup (FundamentalGroup X x₀))
    (q : WhiskerFiber x₀ H x) : fiberTransportWh H (Path.refl x) q = q := by
  obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
  rw [fiberTransportWh_mkWhiskerFiber, Path.refl_symm]
  exact mkWhiskerFiber_eq_of_homotopic H (Path.Homotopic.trans_refl δ)

theorem fiberTransportWh_trans {x₀ x y z : X} (H : Subgroup (FundamentalGroup X x₀))
    (α : Path x y) (β : Path y z) (q : WhiskerFiber x₀ H z) :
    fiberTransportWh H (α.trans β) q = fiberTransportWh H α (fiberTransportWh H β q) := by
  obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
  rw [fiberTransportWh_mkWhiskerFiber, fiberTransportWh_mkWhiskerFiber,
    fiberTransportWh_mkWhiskerFiber, Path.trans_symm]
  exact mkWhiskerFiber_eq_of_homotopic H (Path.Homotopic.trans_assoc δ β.symm α.symm).symm

/-- Bijection `WhiskerFiber x₀ H y ≃ WhiskerFiber x₀ H x` induced by `α : Path x y`. -/
def fiberTransportWhEquiv {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y) :
    WhiskerFiber x₀ H y ≃ WhiskerFiber x₀ H x where
  toFun := fiberTransportWh H α
  invFun := fiberTransportWh H α.symm
  left_inv q := by
    obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
    rw [fiberTransportWh_mkWhiskerFiber, fiberTransportWh_mkWhiskerFiber, Path.symm_symm]
    exact mkWhiskerFiber_eq_of_homotopic H
      ((Path.Homotopic.trans_assoc δ α.symm α).trans
        (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.symm_trans α)))
  right_inv q := by
    obtain ⟨δ, rfl⟩ := exists_mkWhiskerFiber_eq H q
    rw [fiberTransportWh_mkWhiskerFiber, fiberTransportWh_mkWhiskerFiber, Path.symm_symm]
    exact mkWhiskerFiber_eq_of_homotopic H
      ((Path.Homotopic.trans_assoc δ α α.symm).trans
        (Path.Homotopic.trans_right_of_nullhomotopic (Path.Homotopic.trans_symm α)))

/-- A path `α : Path x y` is an `H`-SLT path if `fiberTransportWh H α` is continuous on whisker
fibers. -/
def IsHSLTPath {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y) : Prop :=
  Continuous (fiberTransportWh H α)

theorem isHSLTPath_def {x₀ x y : X} (H : Subgroup (FundamentalGroup X x₀)) (α : Path x y) :
    IsHSLTPath H α ↔ Continuous (fiberTransportWh H α) := by rfl

end RelativeSLT

/-! ### Generalized covering notions (`IsLPC0CoveringMap` and `IsSemicoveringMap`) -/

section GeneralizedCoverings
universe u v

/-- A map `p : E → X` is an `lpc₀`-covering map (Brazas 2015) if `p` is continuous, `E` is
nonempty, path-connected, and locally path-connected, and `p` satisfies the universal lifting
property with respect to all path-connected, locally path-connected spaces `Y`. -/
def IsLPC0CoveringMap {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) : Prop :=
  ∃ hp : Continuous p, PathConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
    ∀ (Y : Type (max u v)) [TopologicalSpace Y] [PathConnectedSpace Y]
      [LocallyPathConnectedSpace Y] (y₀ : Y) (e₀ : E) (f : C(Y, X)) (hf : f y₀ = p e₀),
      (FundamentalGroup.mapOfEq f hf).range ≤ (FundamentalGroup.map ⟨p, hp⟩ e₀).range →
      ∃! F : C(Y, E), F y₀ = e₀ ∧ p ∘ F = f

theorem isLPC0CoveringMap_def {E : Type u} {X : Type v} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) :
    IsLPC0CoveringMap p ↔
      ∃ hp : Continuous p, PathConnectedSpace E ∧ LocallyPathConnectedSpace E ∧
        ∀ (Y : Type (max u v)) [TopologicalSpace Y] [PathConnectedSpace Y]
          [LocallyPathConnectedSpace Y] (y₀ : Y) (e₀ : E) (f : C(Y, X)) (hf : f y₀ = p e₀),
          (FundamentalGroup.mapOfEq f hf).range ≤ (FundamentalGroup.map ⟨p, hp⟩ e₀).range →
          ∃! F : C(Y, E), F y₀ = e₀ ∧ p ∘ F = f := by rfl

theorem IsLPC0CoveringMap.continuous {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (h : IsLPC0CoveringMap p) : Continuous p := h.1

theorem IsLPC0CoveringMap.pathConnectedSpace {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (h : IsLPC0CoveringMap p) : PathConnectedSpace E := h.2.1

theorem IsLPC0CoveringMap.locallyPathConnectedSpace {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (h : IsLPC0CoveringMap p) : LocallyPathConnectedSpace E :=
  h.2.2.1

theorem IsLPC0CoveringMap.existsUnique_lift {E : Type u} {X : Type v} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (h : IsLPC0CoveringMap p)
    (Y : Type (max u v)) [TopologicalSpace Y] [PathConnectedSpace Y] [LocallyPathConnectedSpace Y]
    (y₀ : Y) (e₀ : E) (f : C(Y, X)) (hf : f y₀ = p e₀)
    (hrange : (FundamentalGroup.mapOfEq f hf).range ≤
      (FundamentalGroup.map ⟨p, h.continuous⟩ e₀).range) :
    ∃! F : C(Y, E), F y₀ = e₀ ∧ p ∘ F = f :=
  h.2.2.2 Y y₀ e₀ f hf hrange

/-- Space of endpoint-fixed path homotopies in `E` starting at `e`, equipped with the compact-open
subspace topology from `C(I × I, E)`. -/
abbrev PathHomotopySquare {E : Type*} [TopologicalSpace E] (e : E) : Type _ :=
  {Φ : C(I × I, E) // (∀ s : I, Φ (s, 0) = e) ∧ ∀ s : I, Φ (s, 1) = Φ (0, 1)}

/-- Continuous postcomposition map `BasedPath e → BasedPath (p e)` for `hp : Continuous p`. -/
def basedPathMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : Continuous p) (e : E) (γ : BasedPath e) : BasedPath (p e) :=
  ⟨ContinuousMap.comp ⟨p, hp⟩ γ.1, by simp [γ.2]⟩

@[simp] theorem basedPathMap_apply_coe {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : Continuous p) (e : E) (γ : BasedPath e) (t : I) :
    basedPathMap hp e γ t = p (γ t) := by rfl

@[fun_prop] theorem continuous_basedPathMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : Continuous p) (e : E) : Continuous (basedPathMap hp e) :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp ⟨p, hp⟩).comp continuous_subtype_val) _

/-- Continuous postcomposition map `PathHomotopySquare e → PathHomotopySquare (p e)` induced by
`hp : Continuous p`. -/
def pathHomotopySquareMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}
    (hp : Continuous p) (e : E) (Φ : PathHomotopySquare e) : PathHomotopySquare (p e) :=
  ⟨ContinuousMap.comp ⟨p, hp⟩ Φ.1, ⟨fun s ↦ by simp [Φ.2.1 s], fun s ↦ by simp [Φ.2.2 s]⟩⟩

@[simp] theorem pathHomotopySquareMap_apply_coe {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : Continuous p) (e : E) (Φ : PathHomotopySquare e)
    (st : I × I) : (pathHomotopySquareMap hp e Φ).1 st = p (Φ.1 st) := by rfl

@[fun_prop] theorem continuous_pathHomotopySquareMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (hp : Continuous p) (e : E) :
    Continuous (pathHomotopySquareMap hp e) :=
  Continuous.subtype_mk ((ContinuousMap.continuous_postcomp ⟨p, hp⟩).comp continuous_subtype_val) _

/-- A map `p : E → X` is a semicovering map (Brazas 2012) if `p` is a surjective local
homeomorphism whose induced based-path and endpoint-fixed path-homotopy postcomposition maps are
homeomorphisms at every `e : E`. -/
def IsSemicoveringMap {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] (p : E → X) : Prop :=
  ∃ hp : IsLocalHomeomorph p, Function.Surjective p ∧
    ∀ e : E, IsHomeomorph (basedPathMap hp.continuous e) ∧
      IsHomeomorph (pathHomotopySquareMap hp.continuous e)

theorem isSemicoveringMap_def {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    (p : E → X) :
    IsSemicoveringMap p ↔
      ∃ hp : IsLocalHomeomorph p, Function.Surjective p ∧
        ∀ e : E, IsHomeomorph (basedPathMap hp.continuous e) ∧
          IsHomeomorph (pathHomotopySquareMap hp.continuous e) := by rfl

theorem IsSemicoveringMap.isLocalHomeomorph {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (h : IsSemicoveringMap p) : IsLocalHomeomorph p := h.1

theorem IsSemicoveringMap.continuous {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (h : IsSemicoveringMap p) : Continuous p := h.1.continuous

theorem IsSemicoveringMap.surjective {E X : Type*} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (h : IsSemicoveringMap p) : Function.Surjective p := h.2.1

theorem IsSemicoveringMap.isHomeomorph_basedPathMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (h : IsSemicoveringMap p) (e : E) :
    IsHomeomorph (basedPathMap h.continuous e) := (h.2.2 e).1

theorem IsSemicoveringMap.isHomeomorph_pathHomotopySquareMap {E X : Type*} [TopologicalSpace E]
    [TopologicalSpace X] {p : E → X} (h : IsSemicoveringMap p) (e : E) :
    IsHomeomorph (pathHomotopySquareMap h.continuous e) := (h.2.2 e).2

end GeneralizedCoverings

end Papers.arxiv_1704_07408
