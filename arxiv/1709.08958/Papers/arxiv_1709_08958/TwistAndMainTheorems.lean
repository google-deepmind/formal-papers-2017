module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Greg McShane, "Geodesic intersections and
   isoxial Fuchsian groups", arXiv:1709.08958, https://arxiv.org/abs/1709.08958. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.SurfaceMappingClass.TwistDeformation
public import Papers.arxiv_1709_08958.AxesAndArithmetic
public import Papers.arxiv_1709_08958.LengthAndAngles

import PaperLib.Topology.SurfaceMappingClass.BoundaryHalfPlanes
import PaperLib.Topology.SurfaceMappingClass.ComplementaryRegions
import PaperLib.Topology.SurfaceMappingClass.FenchelNielsenTwist
import PaperLib.Topology.SurfaceMappingClass.HyperbolicAxes
import PaperLib.Topology.SurfaceMappingClass.RegionBoundaryLimit
import PaperLib.Topology.SurfaceMappingClass.TeichmullerInvariants
import PaperLib.Topology.SurfaceMappingClass.TeichmullerSpace
import TauCeti.Analysis.Complex.Fuchsian.Covolume
import TauCeti.Analysis.Complex.Fuchsian.DirichletDomain.Basic
import TauCeti.Analysis.Complex.UpperHalfPlane.Geodesic.Endpoint
import TauCeti.GroupTheory.ProperPower

/-!
# Sections 4, 6 & Main Theorems 1.2.2 and 1.1.1

This module completes the Lean 4 formalization of Greg McShane, *Geodesic intersections and
isoxial Fuchsian groups* (`arXiv:1709.08958v1`), covering:

1. **Section 4 (Fenchel–Nielsen twist deformation)**:
   * `lemma_4_2_1_converge_to_limitSet` (Lemma 4.2.1, Section 4.2): continuous boundary extension
     of lifted Fenchel–Nielsen twist deformations, pointwise fixation of the complementary region
     limit set `limitSet (regionStabilizer r P)`, and convergence of all points outside
     `limitSet (regionStabilizer r P)` to boundary-edge endpoints as `t → ±∞`.
   * `lemma_4_3_1_separated_geodesics_diverge` and `lemma_4_3_1_separated_geodesics_diverge_general`
     (Lemma 4.3.1, Section 4.3): uniform hyperbolic distance divergence to `+∞` as `t → ±∞` for
     both lifts of closed geodesics and arbitrary geodesics in `ℍ` separated by a lift of a simple
     closed geodesic `a`.
2. **Section 6 (Angles defined by closed geodesics)**:
   * `fact_6_1_1_full_range_simple` (Fact 6.1.1) and `lemma_6_1_2_full_range_fnTwist`
     (Lemma 6.1.2): full `(0, π)` range and `{0, π}` endpoint limits along a Fenchel–Nielsen twist
     around a simple closed geodesic, together with non-simple hypothesis sharpness
     `sharpness_lemma_full_range_not_isSimpleElt`.
   * `thm_6_1_3_generic_intersection` (Theorem 6.1.3): uniform oscillation bound away from `π`
     (up to curve orientation/ordering) along a Fenchel–Nielsen twist around an unrelated simple
     closed geodesic.
   * `cor_6_1_4_constant_angle_diff` (Corollary 6.1.4): constant angle difference with a
     single-intersection simple pair implies equality of angles (`C = 0`) and simultaneous
     conjugacy up to orientation.
3. **Main Theorems 1.2.2 & 1.1.1 and Non-Vacuity Witnesses**:
   * `thm_1_2_2_generic_angleMultiplicity_eq_one` (Theorem 1.2.2): on `TeichmullerSpace hg` for any
     genus `g ≥ 2`, `teichmullerMeasure hg`-almost everywhere and on a Baire-dense subset, every
     marked cocompact surface group `r.1.range` admits an angle `θ ∈ angleSpectrumSet r.1.range` of
     multiplicity `1`.
   * `main_theorem_generic_determinedByAxes` (Theorem 1.1.1): on a full-measure
     (`teichmullerMeasure hg`-almost everywhere) and Baire-dense subset of `TeichmullerSpace hg` for
     every genus `g ≥ 2`, `autAxes r.1.range` is discrete, `[autAxes r.1.range : r.1.range] < ∞`,
     and `r.1.range` is determined up to commensurability by its axes (`IsDeterminedByAxes`).
   * `exists_cocompact_surface_group_determinedByAxes`: unconditional concrete existence witness for
     every genus `g ≥ 2`.
-/

public section

noncomputable section

open Filter Fuchsian Fuchsian.TeichmullerSpace MeasureTheory Metric MulAction OnePoint
  PaperLib.Fuchsian PaperLib.Fuchsian.TeichmullerSpace Real Set Subgroup TauCeti
  TauCeti.SurfaceGroup TauCeti.UpperHalfPlane Topology UpperHalfPlane
open scoped MatrixGroups Pointwise Real Topology

namespace Papers.arxiv_1709_08958

/-! ### 1. Section 4: Fenchel–Nielsen Twists, Limit Sets, and Separated Geodesics -/

/-- **Lemma 4.2.1 (Section 4.2)**: for every genus `g ≥ 2`, marked cocompact Fuchsian surface
representation `r`, simple closed geodesic element `a`, and basepoint `x₀ ∉ liftAxesSet r a`,
setting `P := complementaryRegion r a x₀`, the Fenchel–Nielsen twist family
`t ↦ fnTwist (mk r) a t` lifts to representations `r_t` and orientation-preserving equivariant
homeomorphisms `F t : OnePoint ℝ ≃ₜ OnePoint ℝ` of `∂ℍ` such that:
1. `F t` fixes `limitSet (regionStabilizer r P)` pointwise for all `t : ℝ`;
2. every `w ∉ limitSet (regionStabilizer r P)` converges under `F t` as `t → +∞` and as `t → -∞`
   to the ideal endpoints `h_e • ∞` and `h_e • 0` (both in `limitSet (regionStabilizer r P)`) of a
   boundary edge `h_e` of `P`. -/
theorem lemma_4_2_1_converge_to_limitSet {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {x₀ : ℍ} (hx₀ : x₀ ∉ liftAxesSet r a) :
    let P := complementaryRegion r a x₀
    ∃ (r_t : ℝ → { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
      (F : ℝ → (OnePoint ℝ ≃ₜ OnePoint ℝ)),
      (∀ t : ℝ, mk (r_t t) = fnTwist (mk r) a t) ∧
      (∀ t : ℝ, IsOrientationPreservingBoundary (F t) ∧
        ∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F t (r.1 b • ξ) = (r_t t).1 b • F t ξ) ∧
      (∀ (t : ℝ) (ξ : OnePoint ℝ), ξ ∈ limitSet (regionStabilizer r P) → F t ξ = ξ) ∧
      (∀ w : OnePoint ℝ, w ∉ limitSet (regionStabilizer r P) →
        ∃ h_e : PSL(2, ℝ), IsBoundaryEdge r a P h_e ∧
          h_e • ((0 : ℝ) : OnePoint ℝ) ∈ limitSet (regionStabilizer r P) ∧
          h_e • (∞ : OnePoint ℝ) ∈ limitSet (regionStabilizer r P) ∧
          (∀ t : ℝ, F t w ∈ boundaryRightHalfPlane h_e) ∧
          Tendsto (fun t : ℝ ↦ F t w) atTop (𝓝 (h_e • (∞ : OnePoint ℝ))) ∧
          Tendsto (fun t : ℝ ↦ F t w) atBot (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ)))) :=
  fnTwist_boundaryMap_eq_and_tendsto_limitSet r ha hx₀

/-- **Lemma 4.3.1 (Section 4.3 — Separated geodesics diverge under twisting)**: if the axes of
`r.1 b₁` and `r.1 b₂` (`b₁, b₂ ≠ 1`) are separated (`AreSeparatedGeodesics`) by some `r.1`-lift
`h_sep` of a simple closed geodesic element `a`, then along lifted Fenchel–Nielsen twist
representations `r_t` (`mk (r_t t) = fnTwist (mk r) a t`), the hyperbolic distance between the axes
of `(r_t t).1 b₁` and `(r_t t).1 b₂` tends uniformly to `+∞` as `t → +∞` and as `t → -∞`. -/
theorem lemma_4_3_1_separated_geodesics_diverge {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a b₁ b₂ : Orientable g 0} (ha : IsSimpleElt hg a) (hb₁ : b₁ ≠ 1) (hb₂ : b₂ ≠ 1)
    {h_sep : PSL(2, ℝ)}
    (h_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_sep) =
      (r.1 c) • Set.range (geodesicLine (hyperbolicAxis (r.2.isHyperbolic_of_ne_one ha.ne_one))))
    (hsep : AreSeparatedGeodesics
      (hyperbolicAxis (r.2.isHyperbolic_of_ne_one hb₁))
      (hyperbolicAxis (r.2.isHyperbolic_of_ne_one hb₂)) h_sep) :
    ∃ r_t : ℝ → { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
      (∀ t : ℝ, mk (r_t t) = fnTwist (mk r) a t) ∧
      (∀ R : ℝ, ∀ᶠ t in atTop,
        ∀ p₁ ∈ Set.range (geodesicLine (hyperbolicAxis ((r_t t).2.isHyperbolic_of_ne_one hb₁))),
        ∀ p₂ ∈ Set.range (geodesicLine (hyperbolicAxis ((r_t t).2.isHyperbolic_of_ne_one hb₂))),
          R ≤ dist p₁ p₂) ∧
      (∀ R : ℝ, ∀ᶠ t in atBot,
        ∀ p₁ ∈ Set.range (geodesicLine (hyperbolicAxis ((r_t t).2.isHyperbolic_of_ne_one hb₁))),
        ∀ p₂ ∈ Set.range (geodesicLine (hyperbolicAxis ((r_t t).2.isHyperbolic_of_ne_one hb₂))),
          R ≤ dist p₁ p₂) :=
  fnTwist_tendsto_dist_of_areSeparatedGeodesics r ha hb₁ hb₂ h_lift hsep

/-- **Lemma 4.3.1 (Section 4.3 — General arbitrary geodesics)**: for *any* two hyperbolic geodesics
`geodesicLine h₁` and `geodesicLine h₂` in `ℍ` (not necessarily lifts of closed geodesics) that
are separated (`AreSeparatedGeodesics h₁ h₂ h_sep`) by some `r.1`-lift `h_sep` of a simple closed
geodesic element `a`, there exist lifted Fenchel–Nielsen twist representations `r_t`, equivariant
orientation-preserving boundary homeomorphisms `F t : OnePoint ℝ ≃ₜ OnePoint ℝ`, and image
geodesics `geodesicLine (h₁_t t)` and `geodesicLine (h₂_t t)` with ideal endpoints
`F t (h₁ • {0, ∞})` and `F t (h₂ • {0, ∞})` whose hyperbolic distance tends uniformly to `+∞` as
`t → +∞` and as `t → -∞`. -/
theorem lemma_4_3_1_separated_geodesics_diverge_general {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {a : Orientable g 0} (ha : IsSimpleElt hg a) {h₁ h₂ h_sep : PSL(2, ℝ)}
    (h_lift : ∃ c : Orientable g 0, Set.range (geodesicLine h_sep) =
      (r.1 c) • Set.range (geodesicLine (hyperbolicAxis (r.2.isHyperbolic_of_ne_one ha.ne_one))))
    (hsep : AreSeparatedGeodesics h₁ h₂ h_sep) :
    ∃ (r_t : ℝ → { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
      (F : ℝ → (OnePoint ℝ ≃ₜ OnePoint ℝ))
      (h₁_t h₂_t : ℝ → PSL(2, ℝ)),
      (∀ t : ℝ, mk (r_t t) = fnTwist (mk r) a t) ∧
      (∀ t : ℝ, IsOrientationPreservingBoundary (F t) ∧
        ∀ (b : Orientable g 0) (ξ : OnePoint ℝ), F t (r.1 b • ξ) = (r_t t).1 b • F t ξ) ∧
      (∀ t : ℝ, h₁_t t • ((0 : ℝ) : OnePoint ℝ) = F t (h₁ • ((0 : ℝ) : OnePoint ℝ)) ∧
        h₁_t t • (∞ : OnePoint ℝ) = F t (h₁ • (∞ : OnePoint ℝ))) ∧
      (∀ t : ℝ, h₂_t t • ((0 : ℝ) : OnePoint ℝ) = F t (h₂ • ((0 : ℝ) : OnePoint ℝ)) ∧
        h₂_t t • (∞ : OnePoint ℝ) = F t (h₂ • (∞ : OnePoint ℝ))) ∧
      (∀ R : ℝ, ∀ᶠ t in atTop,
        ∀ p₁ ∈ Set.range (geodesicLine (h₁_t t)),
        ∀ p₂ ∈ Set.range (geodesicLine (h₂_t t)),
          R ≤ dist p₁ p₂) ∧
      (∀ R : ℝ, ∀ᶠ t in atBot,
        ∀ p₁ ∈ Set.range (geodesicLine (h₁_t t)),
        ∀ p₂ ∈ Set.range (geodesicLine (h₂_t t)),
          R ≤ dist p₁ p₂) := by
  obtain ⟨c, hc⟩ := h_lift
  obtain ⟨x₀, hx₀, h_e, he, h_e_range⟩ := exists_complementaryRegion_isBoundaryEdge_of_lift r ha c
  have hrange_eq : Set.range (geodesicLine h_sep) = Set.range (geodesicLine h_e) :=
    hc.trans h_e_range.symm
  have hsep_e : AreSeparatedGeodesics h₁ h₂ h_e := by
    rw [areSeparatedGeodesics_def] at hsep ⊢
    rcases TopologicalSpace.eq_mul_dilation_or_pslS_of_range_geodesicLine_eq hrange_eq with
      ⟨s, hs⟩ | ⟨s, hs⟩
    · rw [hs]
      simpa [boundaryLeftHalfPlane_mul_dilation, boundaryRightHalfPlane_mul_dilation] using hsep
    · rw [hs, boundaryLeftHalfPlane_mul_dilation, boundaryRightHalfPlane_mul_dilation,
        boundaryLeftHalfPlane_mul_pslS, boundaryRightHalfPlane_mul_pslS]
      rcases hsep with ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
      · exact Or.inr ⟨h20, h2i, h10, h1i⟩
      · exact Or.inl ⟨h10, h1i, h20, h2i⟩
  obtain ⟨_, h0_lim, hi_lim⟩ := he.edgeStabilizer_mem_regionStabilizer ha h_e_range
  obtain ⟨r_t, F, hmk, hFeq, hstab, hshear⟩ := exists_lift_fnTwist r ha hx₀
  have hfix : ∀ (t : ℝ) (ξ : OnePoint ℝ),
      ξ ∈ limitSet (regionStabilizer r (complementaryRegion r a x₀)) → F t ξ = ξ :=
    fun t ↦ boundaryMap_eq_self_on_limitSet_of_eq_on_regionStabilizer ha hx₀ (hFeq t).2 (hstab t)
  have hR_lim : ∀ {ξ : OnePoint ℝ}, ξ ∈ boundaryRightHalfPlane h_e →
      Tendsto (fun t : ℝ ↦ F t ξ) atTop (𝓝 (h_e • (∞ : OnePoint ℝ))) ∧
        Tendsto (fun t : ℝ ↦ F t ξ) atBot (𝓝 (h_e • ((0 : ℝ) : OnePoint ℝ))) := fun hξ ↦ by
    have h := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
      (fun t ↦ hfix t _ h0_lim) (fun t ↦ hfix t _ hi_lim) (hshear h_e he) hξ
    exact ⟨h.2.1, h.2.2⟩
  have hL_lim : ∀ {ξ : OnePoint ℝ}, ξ ∈ boundaryLeftHalfPlane h_e →
      ∃ η_top η_bot : OnePoint ℝ,
        η_top ≠ h_e • (∞ : OnePoint ℝ) ∧ η_bot ≠ h_e • ((0 : ℝ) : OnePoint ℝ) ∧
        Tendsto (fun t : ℝ ↦ F t ξ) atTop (𝓝 η_top) ∧
        Tendsto (fun t : ℝ ↦ F t ξ) atBot (𝓝 η_bot) := by
    intro ξ hξL
    rcases mem_limitSet_regionStabilizer_or_exists_isBoundaryEdge r ha hx₀ ξ with
      hlim | ⟨h₂', he₂, hξR₂⟩
    · refine ⟨ξ, ξ, ?_, ?_, ?_, ?_⟩
      · intro heq; rw [heq] at hξL; exact smul_infty_notMem_boundaryLeftHalfPlane h_e hξL
      · intro heq; rw [heq] at hξL; exact smul_zero_notMem_boundaryLeftHalfPlane h_e hξL
      · exact tendsto_const_nhds.congr fun t ↦ (hfix t ξ hlim).symm
      · exact tendsto_const_nhds.congr fun t ↦ (hfix t ξ hlim).symm
    · have hne₂ : Set.range (geodesicLine h_e) ≠ Set.range (geodesicLine h₂') := fun heq ↦ by
        rw [← IsBoundaryEdge.boundaryRightHalfPlane_eq_of_range_eq
          ⟨x₀, mem_complementaryRegion_self hx₀⟩ he he₂ heq] at hξR₂
        exact Set.disjoint_left.mp (disjoint_boundaryLeftHalfPlane_boundaryRightHalfPlane h_e)
          hξL hξR₂
      have hdisj := (he.disjoint_closure_boundaryRightHalfPlane_of_ne ha he₂ hne₂).2
      obtain ⟨c₂, hc₂⟩ := ((isBoundaryEdge_def r a _ _).mp he₂).2.1
      obtain ⟨_, h0₂, hi₂⟩ := he₂.edgeStabilizer_mem_regionStabilizer ha hc₂
      have hconv₂ := boundaryRightHalfPlane_tendsto_of_shear (fun t ↦ (hFeq t).1)
        (fun t ↦ hfix t _ h0₂) (fun t ↦ hfix t _ hi₂) (hshear h₂' he₂) hξR₂
      have h_cl_sub₂ := closure_boundaryRightHalfPlane_eq_union h₂'
      have h_cl_sub₁ := closure_boundaryRightHalfPlane_eq_union h_e
      refine ⟨h₂' • ∞, h₂' • ((0 : ℝ) : OnePoint ℝ), ?_, ?_, hconv₂.2.1, hconv₂.2.2⟩
      · intro heq
        have hm₂ : h₂' • (∞ : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h₂') := by
          rw [h_cl_sub₂]; exact Or.inr (Or.inr rfl)
        have hm₁ : h₂' • (∞ : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h_e) := by
          rw [heq, h_cl_sub₁]; exact Or.inr (Or.inr rfl)
        exact Set.disjoint_left.mp hdisj hm₂ hm₁
      · intro heq
        have hm₂ : h₂' • ((0 : ℝ) : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h₂') := by
          rw [h_cl_sub₂]; exact Or.inr (Or.inl rfl)
        have hm₁ : h₂' • ((0 : ℝ) : OnePoint ℝ) ∈ closure (boundaryRightHalfPlane h_e) := by
          rw [heq, h_cl_sub₁]; exact Or.inr (Or.inl rfl)
        exact Set.disjoint_left.mp hdisj hm₂ hm₁
  have h_ex_geod : ∀ (h : PSL(2, ℝ)) (t : ℝ),
      ∃ g : PSL(2, ℝ), g • ((0 : ℝ) : OnePoint ℝ) = F t (h • ((0 : ℝ) : OnePoint ℝ)) ∧
        g • (∞ : OnePoint ℝ) = F t (h • (∞ : OnePoint ℝ)) := fun h t ↦
    TauCeti.UpperHalfPlane.exists_smul_zero_eq_and_smul_infty_eq fun heq ↦
      OnePoint.coe_ne_infty (0 : ℝ) (MulAction.injective h ((F t).injective heq))
  let h₁_t : ℝ → PSL(2, ℝ) := fun t ↦ (h_ex_geod h₁ t).choose
  let h₂_t : ℝ → PSL(2, ℝ) := fun t ↦ (h_ex_geod h₂ t).choose
  have hh₁_t : ∀ t : ℝ, h₁_t t • ((0 : ℝ) : OnePoint ℝ) = F t (h₁ • ((0 : ℝ) : OnePoint ℝ)) ∧
      h₁_t t • (∞ : OnePoint ℝ) = F t (h₁ • (∞ : OnePoint ℝ)) :=
    fun t ↦ (h_ex_geod h₁ t).choose_spec
  have hh₂_t : ∀ t : ℝ, h₂_t t • ((0 : ℝ) : OnePoint ℝ) = F t (h₂ • ((0 : ℝ) : OnePoint ℝ)) ∧
      h₂_t t • (∞ : OnePoint ℝ) = F t (h₂ • (∞ : OnePoint ℝ)) :=
    fun t ↦ (h_ex_geod h₂ t).choose_spec
  refine ⟨r_t, F, h₁_t, h₂_t, hmk, hFeq, hh₁_t, hh₂_t, ?_, ?_⟩
  · rcases (areSeparatedGeodesics_def _ _ _).mp hsep_e with
      ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
    · obtain ⟨η₁0, _, h10_ne, _, h10_top, _⟩ := hL_lim h10
      obtain ⟨η₁i, _, h1i_ne, _, h1i_top, _⟩ := hL_lim h1i
      exact tendsto_dist_geodesicLine_of_endpoints_tendsto h10_ne h1i_ne
        (h10_top.congr fun t ↦ (hh₁_t t).1.symm)
        (h1i_top.congr fun t ↦ (hh₁_t t).2.symm)
        ((hR_lim h20).1.congr fun t ↦ (hh₂_t t).1.symm)
        ((hR_lim h2i).1.congr fun t ↦ (hh₂_t t).2.symm)
    · obtain ⟨η₂0, _, h20_ne, _, h20_top, _⟩ := hL_lim h20
      obtain ⟨η₂i, _, h2i_ne, _, h2i_top, _⟩ := hL_lim h2i
      intro R
      filter_upwards [tendsto_dist_geodesicLine_of_endpoints_tendsto h20_ne h2i_ne
        (h20_top.congr fun t ↦ (hh₂_t t).1.symm)
        (h2i_top.congr fun t ↦ (hh₂_t t).2.symm)
        ((hR_lim h10).1.congr fun t ↦ (hh₁_t t).1.symm)
        ((hR_lim h1i).1.congr fun t ↦ (hh₁_t t).2.symm) R]
        with t ht p₁ hp₁ p₂ hp₂
      rw [dist_comm]
      exact ht p₂ hp₂ p₁ hp₁
  · rcases (areSeparatedGeodesics_def _ _ _).mp hsep_e with
      ⟨h10, h1i, h20, h2i⟩ | ⟨h20, h2i, h10, h1i⟩
    · obtain ⟨_, η₁0, _, h10_ne, _, h10_bot⟩ := hL_lim h10
      obtain ⟨_, η₁i, _, h1i_ne, _, h1i_bot⟩ := hL_lim h1i
      exact tendsto_dist_geodesicLine_of_endpoints_tendsto h10_ne h1i_ne
        (h10_bot.congr fun t ↦ (hh₁_t t).1.symm)
        (h1i_bot.congr fun t ↦ (hh₁_t t).2.symm)
        ((hR_lim h20).2.congr fun t ↦ (hh₂_t t).1.symm)
        ((hR_lim h2i).2.congr fun t ↦ (hh₂_t t).2.symm)
    · obtain ⟨_, η₂0, _, h20_ne, _, h20_bot⟩ := hL_lim h20
      obtain ⟨_, η₂i, _, h2i_ne, _, h2i_bot⟩ := hL_lim h2i
      intro R
      filter_upwards [tendsto_dist_geodesicLine_of_endpoints_tendsto h20_ne h2i_ne
        (h20_bot.congr fun t ↦ (hh₂_t t).1.symm)
        (h2i_bot.congr fun t ↦ (hh₂_t t).2.symm)
        ((hR_lim h10).2.congr fun t ↦ (hh₁_t t).1.symm)
        ((hR_lim h1i).2.congr fun t ↦ (hh₁_t t).2.symm) R]
        with t ht p₁ hp₁ p₂ hp₂
      rw [dist_comm]
      exact ht p₂ hp₂ p₁ hp₁

/-! ### 2. Section 6: Symmetries, Full Range, Oscillation Bounds & Constant-Angle Rigidity -/

private lemma range_hyperbolicAxis_congr {x y : PSL(2, ℝ)}
    (hx : TauCeti.UpperHalfPlane.IsHyperbolic x)
    (hy : TauCeti.UpperHalfPlane.IsHyperbolic y) (heq : x = y) :
    Set.range (geodesicLine (hyperbolicAxis hx)) =
      Set.range (geodesicLine (hyperbolicAxis hy)) := by
  subst heq; rfl

/-- Inverting the second argument leaves `ccwAngleFn` unchanged (orientation-independence of each
closed geodesic). -/
@[simp]
theorem ccwAngleFn_inv_right {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    ccwAngleFn X a₁ a₂⁻¹ = ccwAngleFn X a₁ a₂ := by
  obtain ⟨r, rfl⟩ := exists_rep X
  by_cases ha₁ : a₁ = 1
  · subst ha₁
    have hn₁ : ¬ axesIntersect (mk r) 1 a₂⁻¹ := fun h ↦ axesIntersect_ne_one_left h rfl
    have hn₂ : ¬ axesIntersect (mk r) 1 a₂ := fun h ↦ axesIntersect_ne_one_left h rfl
    rw [ccwAngleFn_def, ccwAngleFn_def, angleFn_eq_zero_of_not hn₁, angleFn_eq_zero_of_not hn₂]
  · by_cases ha₂ : a₂ = 1
    · subst ha₂; simp only [inv_one]
    · have ha₂i : a₂⁻¹ ≠ 1 := inv_ne_one.mpr ha₂
      rw [ccwAngleFn_mk_eq_ccwLineAngle r ha₁ ha₂i, ccwAngleFn_mk_eq_ccwLineAngle r ha₁ ha₂]
      congr 1
      exact (range_hyperbolicAxis_congr (r.2.isHyperbolic_of_ne_one ha₂i)
        (isHyperbolic_inv_iff.mpr (r.2.isHyperbolic_of_ne_one ha₂)) (map_inv r.1 a₂)).trans
        (range_geodesicLine_hyperbolicAxis_inv (r.2.isHyperbolic_of_ne_one ha₂))

/-- Inverting the first argument leaves `ccwAngleFn` unchanged. -/
@[simp]
theorem ccwAngleFn_inv_left {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (a₁ a₂ : Orientable g 0) :
    ccwAngleFn X a₁⁻¹ a₂ = ccwAngleFn X a₁ a₂ := by
  obtain ⟨r, rfl⟩ := exists_rep X
  by_cases ha₁ : a₁ = 1
  · subst ha₁; simp only [inv_one]
  · by_cases ha₂ : a₂ = 1
    · subst ha₂
      have hn₁ : ¬ axesIntersect (mk r) a₁⁻¹ 1 := fun h ↦ axesIntersect_ne_one_right h rfl
      have hn₂ : ¬ axesIntersect (mk r) a₁ 1 := fun h ↦ axesIntersect_ne_one_right h rfl
      rw [ccwAngleFn_def, ccwAngleFn_def, angleFn_eq_zero_of_not hn₁, angleFn_eq_zero_of_not hn₂]
    · have ha₁i : a₁⁻¹ ≠ 1 := inv_ne_one.mpr ha₁
      rw [ccwAngleFn_mk_eq_ccwLineAngle r ha₁i ha₂, ccwAngleFn_mk_eq_ccwLineAngle r ha₁ ha₂]
      congr 1
      exact (range_hyperbolicAxis_congr (r.2.isHyperbolic_of_ne_one ha₁i)
        (isHyperbolic_inv_iff.mpr (r.2.isHyperbolic_of_ne_one ha₁)) (map_inv r.1 a₁)).trans
        (range_geodesicLine_hyperbolicAxis_inv (r.2.isHyperbolic_of_ne_one ha₁))

/-- Simultaneous conjugation in `Orientable g 0` preserves `ccwAngleFn`. -/
@[simp]
theorem ccwAngleFn_conj {g : ℕ} {hg : 2 ≤ g} (X : TeichmullerSpace hg)
    (c a₁ a₂ : Orientable g 0) :
    ccwAngleFn X (c * a₁ * c⁻¹) (c * a₂ * c⁻¹) = ccwAngleFn X a₁ a₂ := by
  rw [ccwAngleFn_def, ccwAngleFn_def]
  congr 1
  obtain ⟨r, rfl⟩ := exists_rep X
  simp only [angleFn_mk, map_mul, map_inv, geodesicAxisIntersectionAngle_conj]

/-- Swapping intersecting arguments `a₁, a₂` sends `ccwAngleFn X a₁ a₂` to
`π - ccwAngleFn X a₁ a₂`. -/
theorem ccwAngleFn_swap {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a₁ a₂ : Orientable g 0} (h : axesIntersect X a₁ a₂) :
    ccwAngleFn X a₂ a₁ = Real.pi - ccwAngleFn X a₁ a₂ := by
  obtain ⟨r, rfl⟩ := exists_rep X
  have ha₁ : a₁ ≠ 1 := axesIntersect_ne_one_left h
  have ha₂ : a₂ ≠ 1 := axesIntersect_ne_one_right h
  have hha₁ := r.2.isHyperbolic_of_ne_one ha₁
  have hha₂ := r.2.isHyperbolic_of_ne_one ha₂
  obtain ⟨hne, z, hz₁, hz₂⟩ := (Fuchsian.axesIntersect_iff hha₁ hha₂).mp
    ((axesIntersect_mk r a₁ a₂).mp h)
  rw [ccwAngleFn_mk_eq_ccwLineAngle r ha₂ ha₁, ccwAngleFn_mk_eq_ccwLineAngle r ha₁ ha₂]
  exact ccwLineAngle_swap (isIntersectingGeodesicLines_of_mem_axisSet (Γ := r.1.range)
    (mem_axisSet_iff.mpr ⟨r.1 a₁, hha₁, ⟨a₁, rfl⟩, rfl⟩)
    (mem_axisSet_iff.mpr ⟨r.1 a₂, hha₂, ⟨a₂, rfl⟩, rfl⟩)
    hne ⟨z, hz₁, hz₂⟩)

/-- **Fact 6.1.1 (Section 6.1)**: for any intersecting simple elements
`a, b` on a surface of genus `g ≥ 2`, both `ccwAngleFn · a b` and `unorientedAngleFn · a b` have
full range `(0, π)` over `TeichmullerSpace hg` (and along twisting around either `a` or `b`). -/
theorem fact_6_1_1_full_range_simple {g : ℕ} {hg : 2 ≤ g} {a b : Orientable g 0}
    (ha : IsSimpleElt hg a) (hb : IsSimpleElt hg b)
    (hinter : axesIntersect (basepoint hg) a b) :
    Set.range (fun X : TeichmullerSpace hg ↦ ccwAngleFn X a b) = Set.Ioo 0 Real.pi ∧
      Set.range (fun X : TeichmullerSpace hg ↦ unorientedAngleFn X a b) = Set.Ioo 0 Real.pi ∧
      Set.range (fun X : TeichmullerSpace hg ↦ unorientedAngleFn X b a) = Set.Ioo 0 Real.pi := by
  refine ⟨?_, range_unorientedAngleFn_eq_Ioo_of_isSimpleElt ha hinter,
    range_unorientedAngleFn_eq_Ioo_of_isSimpleElt hb (axesIntersect_symm hinter)⟩
  rcases ccwAngleFn_eq_unorientedAngleFn_or_inv hinter with heq | heq
  · simpa only [funext heq] using range_unorientedAngleFn_eq_Ioo_of_isSimpleElt ha hinter
  · have hinter_i : axesIntersect (basepoint hg) a b⁻¹ :=
      (axesIntersect_inv_right (basepoint hg) a b).mpr hinter
    simpa only [funext heq] using range_unorientedAngleFn_eq_Ioo_of_isSimpleElt ha hinter_i

/-- **Lemma 6.1.2 (Section 6.1)**: if `a` is simple (`IsSimpleElt hg a`) and
`axesIntersect X a b` (for arbitrary `b`), then along the Fenchel–Nielsen twist `t ↦ fnTwist X a t`
around `a`, both `ccwAngleFn` and `unorientedAngleFn` attain every angle in `(0, π)`, and
`ccwAngleFn (fnTwist X a t) a b` converges to `0` at one end of `ℝ` (`atTop` or `atBot`) and to `π`
at the opposite end. -/
theorem lemma_6_1_2_full_range_fnTwist {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a b : Orientable g 0} (ha : IsSimpleElt hg a) (hinter : axesIntersect X a b) :
    Set.range (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) = Set.Ioo 0 Real.pi ∧
      Set.range (fun t : ℝ ↦ unorientedAngleFn (fnTwist X a t) a b) = Set.Ioo 0 Real.pi ∧
      ((Tendsto (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) atTop (𝓝 0) ∧
          Tendsto (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) atBot (𝓝 Real.pi)) ∨
        (Tendsto (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) atTop (𝓝 Real.pi) ∧
          Tendsto (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) atBot (𝓝 0))) := by
  have hbase : axesIntersect (basepoint hg) a b :=
    (axesIntersect_iff_const (basepoint hg) X a b).mpr hinter
  refine ⟨?_, range_unorientedAngleFn_fnTwist_eq_Ioo ha hinter, ?_⟩
  · rcases ccwAngleFn_eq_unorientedAngleFn_or_inv hbase with heq | heq
    · have hfun : (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) =
          fun t ↦ unorientedAngleFn (fnTwist X a t) a b := funext fun t ↦ heq _
      rw [hfun]; exact range_unorientedAngleFn_fnTwist_eq_Ioo ha hinter
    · have hfun : (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) =
          fun t ↦ unorientedAngleFn (fnTwist X a t) a b⁻¹ := funext fun t ↦ heq _
      rw [hfun]
      exact range_unorientedAngleFn_fnTwist_eq_Ioo ha ((axesIntersect_inv_right X a b).mpr hinter)
  · rcases ccwAngleFn_eq_unorientedAngleFn_or_inv hbase with heq | heq
    · have hfun : (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) =
          fun t ↦ unorientedAngleFn (fnTwist X a t) a b := funext fun t ↦ heq _
      rw [hfun]; exact tendsto_unorientedAngleFn_fnTwist_zero_and_pi ha hinter
    · have hfun : (fun t : ℝ ↦ ccwAngleFn (fnTwist X a t) a b) =
          fun t ↦ unorientedAngleFn (fnTwist X a t) a b⁻¹ := funext fun t ↦ heq _
      rw [hfun]
      exact tendsto_unorientedAngleFn_fnTwist_zero_and_pi ha
        ((axesIntersect_inv_right X a b).mpr hinter)

/-- **Sharpness of simplicity in Lemma 6.1.2**: if `a ≠ 1` is *not* simple (`¬ IsSimpleElt hg a`),
then `a` intersects a conjugate `c * a * c⁻¹` and no curve `γ : ℝ → TeichmullerSpace hg` preserving
`lengthFn · a` can send `unorientedAngleFn (γ t) a (c * a * c⁻¹)` to `0` as `t → +∞`. -/
theorem sharpness_lemma_full_range_not_isSimpleElt {g : ℕ} {hg : 2 ≤ g}
    (X : TeichmullerSpace hg) {a : Orientable g 0} (ha1 : a ≠ 1) (hns : ¬ IsSimpleElt hg a) :
    ∃ c : Orientable g 0, axesIntersect X a (c * a * c⁻¹) ∧
      ¬ ∃ γ : ℝ → TeichmullerSpace hg,
        (∀ t : ℝ, lengthFn (γ t) a = lengthFn X a) ∧
        Tendsto (fun t : ℝ ↦ unorientedAngleFn (γ t) a (c * a * c⁻¹)) atTop (𝓝 0) :=
  not_exists_lengthPreserving_angle_tendsto_of_not_isSimpleElt X ha1 hns

/-- **Theorem 6.1.3 (Section 6.1)**: for any simple closed geodesic
element `a` and any intersecting closed geodesic elements `b₁, b₂` (`axesIntersect X b₁ b₂`)
neither of which commutes with any conjugate of `a`, along the Fenchel–Nielsen twist orbit
`t ↦ fnTwist X a t`:
1. up to orientation `b₂' ∈ {b₂, b₂⁻¹}`, `unorientedAngleFn (fnTwist X a t) b₁ b₂'` is uniformly
   bounded away from `π`;
2. up to ordering `(b₁, b₂)` versus `(b₂, b₁)`, `ccwAngleFn` is uniformly bounded away from `π`
   along `t ↦ fnTwist X a t`. -/
theorem thm_6_1_3_generic_intersection {g : ℕ} {hg : 2 ≤ g} {X : TeichmullerSpace hg}
    {a b₁ b₂ : Orientable g 0} (ha : IsSimpleElt hg a) (hinter : axesIntersect X b₁ b₂)
    (hb₁ : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b₁)
    (hb₂ : ∀ c : Orientable g 0, ¬ Commute (c * a * c⁻¹) b₂) :
    (∃ b₂' : Orientable g 0, (b₂' = b₂ ∨ b₂' = b₂⁻¹) ∧
        ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, unorientedAngleFn (fnTwist X a t) b₁ b₂' ≤ Real.pi - ε) ∧
      ((∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ccwAngleFn (fnTwist X a t) b₁ b₂ ≤ Real.pi - ε) ∨
        (∃ ε : ℝ, 0 < ε ∧ ∀ t : ℝ, ccwAngleFn (fnTwist X a t) b₂ b₁ ≤ Real.pi - ε)) := by
  refine ⟨fnTwist_unorientedAngleFn_bounded_away_pi_up_to_inv ha hinter hb₁ hb₂, ?_⟩
  have hbase : axesIntersect (basepoint hg) b₁ b₂ :=
    (axesIntersect_iff_const (basepoint hg) X b₁ b₂).mpr hinter
  obtain ⟨b₂', hb₂'_choice, ε, hε, hub⟩ :=
    fnTwist_unorientedAngleFn_bounded_away_pi_up_to_inv ha hinter hb₁ hb₂
  rcases ccwAngleFn_eq_unorientedAngleFn_or_inv hbase with heq | heq
  · rcases hb₂'_choice with hb₂'_eq | hb₂'_eq
    · left; refine ⟨ε, hε, fun t ↦ ?_⟩; rw [heq, ← hb₂'_eq]; exact hub t
    · right; refine ⟨ε, hε, fun t ↦ ?_⟩
      have hint_t : axesIntersect (fnTwist X a t) b₁ b₂ :=
        (axesIntersect_iff_const (fnTwist X a t) X b₁ b₂).mpr hinter
      rw [ccwAngleFn_swap hint_t, heq]
      have hub_t := hub t
      rw [hb₂'_eq, unorientedAngleFn_inv_right hint_t] at hub_t
      linarith
  · rcases hb₂'_choice with hb₂'_eq | hb₂'_eq
    · right; refine ⟨ε, hε, fun t ↦ ?_⟩
      have hint_t : axesIntersect (fnTwist X a t) b₁ b₂ :=
        (axesIntersect_iff_const (fnTwist X a t) X b₁ b₂).mpr hinter
      have hub_t := hub t
      rw [hb₂'_eq] at hub_t
      rw [ccwAngleFn_swap hint_t, heq, unorientedAngleFn_inv_right hint_t]
      linarith [hub_t]
    · left; refine ⟨ε, hε, fun t ↦ ?_⟩; rw [heq, ← hb₂'_eq]; exact hub t

private lemma singleIntersectionPair_inv_right {g : ℕ} {hg : 2 ≤ g} {a₁ a₂ : Orientable g 0}
    (h : SingleIntersectionPair hg a₁ a₂) :
    SingleIntersectionPair hg a₁ a₂⁻¹ := by
  obtain ⟨hs₁, hs₂, hp₁, hp₂, hinter, hconj⟩ := (singleIntersectionPair_def hg a₁ a₂).mp h
  refine (singleIntersectionPair_def hg a₁ a₂⁻¹).mpr
    ⟨hs₁, (isSimpleElt_inv hg a₂).mpr hs₂, hp₁, Group.isProperPower_inv.not.mpr hp₂,
      (axesIntersect_inv_right (basepoint hg) a₁ a₂).mpr hinter, fun c₁ c₂ hi ↦ ?_⟩
  have hi' : axesIntersect (basepoint hg) (c₁ * a₁ * c₁⁻¹) (c₂ * a₂ * c₂⁻¹) := by
    have hrew : c₂ * a₂⁻¹ * c₂⁻¹ = (c₂ * a₂ * c₂⁻¹)⁻¹ := by group
    rw [hrew] at hi
    exact (axesIntersect_inv_right (basepoint hg) _ _).mp hi
  obtain ⟨c, hc₁, hc₂⟩ := hconj c₁ c₂ hi'
  refine ⟨c, hc₁, ?_⟩
  have hinv := congrArg Inv.inv hc₂
  calc c₂ * a₂⁻¹ * c₂⁻¹ = (c₂ * a₂ * c₂⁻¹)⁻¹ := by group
    _ = (c * a₂ * c⁻¹)⁻¹ := hinv
    _ = c * a₂⁻¹ * c⁻¹ := by group

/-- **Corollary 6.1.4 (Section 6.1 — Rigidity of constant angle differences)**: let `(a₁, a₂)` be a
single-intersection pair of primitive simple closed geodesics (`SingleIntersectionPair hg a₁ a₂`),
and let `b₁, b₂` be primitive elements with `axesIntersect (basepoint hg) b₁ b₂`. If
`ccwAngleFn X a₁ a₂ - ccwAngleFn X b₁ b₂ = C` for all `X ∈ TeichmullerSpace hg`, then `C = 0` and
`(b₁, b₂)` is simultaneously conjugate in `Orientable g 0` to `(a₁^{±1}, a₂^{±1})`. -/
theorem cor_6_1_4_constant_angle_diff {g : ℕ} {hg : 2 ≤ g}
    {a₁ a₂ b₁ b₂ : Orientable g 0} (hpair : SingleIntersectionPair hg a₁ a₂)
    (hb₁_prim : ¬ Group.IsProperPower b₁) (hb₂_prim : ¬ Group.IsProperPower b₂)
    (hb_inter : axesIntersect (basepoint hg) b₁ b₂) {C : ℝ}
    (hconst : ∀ X : TeichmullerSpace hg, ccwAngleFn X a₁ a₂ - ccwAngleFn X b₁ b₂ = C) :
    C = 0 ∧ ∃ c : Orientable g 0,
      (b₁ = c * a₁ * c⁻¹ ∨ b₁ = c * a₁⁻¹ * c⁻¹) ∧
      (b₂ = c * a₂ * c⁻¹ ∨ b₂ = c * a₂⁻¹ * c⁻¹) := by
  obtain ⟨hs₁, hs₂, _, _, ha_inter, _⟩ := (singleIntersectionPair_def hg a₁ a₂).mp hpair
  obtain ⟨a₂', ha₂'_choice, hpair', ha_eq⟩ :
      ∃ a₂' : Orientable g 0, (a₂' = a₂ ∨ a₂' = a₂⁻¹) ∧
        SingleIntersectionPair hg a₁ a₂' ∧
        ∀ X : TeichmullerSpace hg, ccwAngleFn X a₁ a₂ = unorientedAngleFn X a₁ a₂' := by
    rcases ccwAngleFn_eq_unorientedAngleFn_or_inv ha_inter with heq | heq
    · exact ⟨a₂, Or.inl rfl, hpair, heq⟩
    · exact ⟨a₂⁻¹, Or.inr rfl, singleIntersectionPair_inv_right hpair, heq⟩
  obtain ⟨b₂', hb₂'_choice, hb₂'_prim, hb_inter', hb_eq⟩ :
      ∃ b₂' : Orientable g 0, (b₂' = b₂ ∨ b₂' = b₂⁻¹) ∧
        ¬ Group.IsProperPower b₂' ∧
        axesIntersect (basepoint hg) b₁ b₂' ∧
        ∀ X : TeichmullerSpace hg, ccwAngleFn X b₁ b₂ = unorientedAngleFn X b₁ b₂' := by
    rcases ccwAngleFn_eq_unorientedAngleFn_or_inv hb_inter with heq | heq
    · exact ⟨b₂, Or.inl rfl, hb₂_prim, hb_inter, heq⟩
    · exact ⟨b₂⁻¹, Or.inr rfl, Group.isProperPower_inv.not.mpr hb₂_prim,
        (axesIntersect_inv_right (basepoint hg) b₁ b₂).mpr hb_inter, heq⟩
  have hconst_u : ∀ X : TeichmullerSpace hg,
      unorientedAngleFn X a₁ a₂' - unorientedAngleFn X b₁ b₂' = C := fun X ↦ by
    rw [← ha_eq X, ← hb_eq X]; exact hconst X
  obtain ⟨hC0, c, hcases⟩ :=
    eq_zero_and_simultaneous_conj_of_unorientedAngleFn_sub_const hpair' hb₁_prim hb₂'_prim
      hb_inter' hconst_u
  have h_not_swap : ¬ ((b₁ = c * a₂ * c⁻¹ ∨ b₁ = c * a₂⁻¹ * c⁻¹) ∧
      (b₂ = c * a₁ * c⁻¹ ∨ b₂ = c * a₁⁻¹ * c⁻¹)) := by
    rintro ⟨hb₁_c, hb₂_c⟩
    have hpi_sub : ∀ X : TeichmullerSpace hg, ccwAngleFn X b₁ b₂ =
        Real.pi - ccwAngleFn X a₁ a₂ := by
      intro X
      have hb₁_ca₂ : ∀ d : Orientable g 0, ccwAngleFn X b₁ d = ccwAngleFn X (c * a₂ * c⁻¹) d := by
        intro d
        rcases hb₁_c with rfl | rfl
        · rfl
        · rw [show c * a₂⁻¹ * c⁻¹ = (c * a₂ * c⁻¹)⁻¹ by group, ccwAngleFn_inv_left]
      have hb₂_ca₁ : ccwAngleFn X (c * a₂ * c⁻¹) b₂ =
          ccwAngleFn X (c * a₂ * c⁻¹) (c * a₁ * c⁻¹) := by
        rcases hb₂_c with rfl | rfl
        · rfl
        · rw [show c * a₁⁻¹ * c⁻¹ = (c * a₁ * c⁻¹)⁻¹ by group, ccwAngleFn_inv_right]
      have hint_X : axesIntersect X a₁ a₂ :=
        (axesIntersect_iff_const X (basepoint hg) a₁ a₂).mpr ha_inter
      rw [hb₁_ca₂ b₂, hb₂_ca₁, ccwAngleFn_conj, ccwAngleFn_swap hint_X]
    have hrange := (fact_6_1_1_full_range_simple hs₁ hs₂ ha_inter).1
    have hmem : (Real.pi / 4 : ℝ) ∈ Set.Ioo 0 Real.pi :=
      ⟨by positivity, by linarith [Real.pi_pos]⟩
    rw [← hrange] at hmem
    obtain ⟨X₀, hX₀⟩ := hmem
    have h0 := hconst X₀
    rw [hC0, hpi_sub X₀] at h0
    dsimp only at hX₀
    linarith [Real.pi_pos]
  have hb₂_from_b₂' : ∀ {x : Orientable g 0},
      (b₂' = c * x * c⁻¹ ∨ b₂' = c * x⁻¹ * c⁻¹) →
      (b₂ = c * x * c⁻¹ ∨ b₂ = c * x⁻¹ * c⁻¹) := by
    intro x hx
    rcases hb₂'_choice with rfl | rfl
    · exact hx
    · rcases hx with h | h
      · right
        calc b₂ = (b₂⁻¹)⁻¹ := (inv_inv b₂).symm
          _ = (c * x * c⁻¹)⁻¹ := congrArg Inv.inv h
          _ = c * x⁻¹ * c⁻¹ := by group
      · left
        calc b₂ = (b₂⁻¹)⁻¹ := (inv_inv b₂).symm
          _ = (c * x⁻¹ * c⁻¹)⁻¹ := congrArg Inv.inv h
          _ = c * x * c⁻¹ := by group
  have ha₂_from_a₂' :
      (b₂' = c * a₂' * c⁻¹ ∨ b₂' = c * a₂'⁻¹ * c⁻¹) →
      (b₂ = c * a₂ * c⁻¹ ∨ b₂ = c * a₂⁻¹ * c⁻¹) := by
    intro h
    apply hb₂_from_b₂'
    rcases ha₂'_choice with rfl | rfl
    · exact h
    · simpa only [inv_inv, or_comm] using h
  refine ⟨hC0, c, ?_⟩
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, ha₂_from_a₂' (Or.inl h2)⟩
  · exact ⟨Or.inr h1, ha₂_from_a₂' (Or.inr h2)⟩
  · exfalso
    apply h_not_swap
    refine ⟨?_, hb₂_from_b₂' (Or.inl h2)⟩
    rcases ha₂'_choice with rfl | rfl
    · exact Or.inl h1
    · exact Or.inr h1
  · exfalso
    apply h_not_swap
    refine ⟨?_, hb₂_from_b₂' (Or.inr h2)⟩
    rcases ha₂'_choice with rfl | rfl
    · exact Or.inr h1
    · simpa only [inv_inv] using Or.inl h1

/-! ### 3. Theorem 1.2.2, Main Theorem 1.1.1, and Non-Vacuity -/

private lemma countable_orientable (g : ℕ) : Countable (Orientable g 0) := by
  let eqv : OrientableGenerator g 0 ≃ Fin g ⊕ Fin g :=
    { toFun := fun x ↦ match x with
        | .a i => Sum.inl i
        | .b i => Sum.inr i
        | .peripheral j => j.elim0
      invFun := Sum.elim .a .b
      left_inv := fun x ↦ by
        cases x with
        | a _ => rfl
        | b _ => rfl
        | peripheral j => exact j.elim0
      right_inv := fun x ↦ by cases x <;> rfl }
  have : Countable (OrientableGenerator g 0) := Countable.of_equiv _ eqv.symm
  have hfg : Function.Surjective
      (Quot.mk _ : List (OrientableGenerator g 0 × Bool) → FreeGroup (OrientableGenerator g 0)) :=
    Quot.exists_rep
  have : Countable (FreeGroup (OrientableGenerator g 0)) := hfg.countable
  exact (QuotientGroup.mk_surjective
    (s := Subgroup.normalClosure {orientableRelator g 0})).countable

private lemma zpow_smul_range_geodesicLine_hyperbolicAxis {u : PSL(2, ℝ)}
    (hu : TauCeti.UpperHalfPlane.IsHyperbolic u) (m : ℤ) :
    (u ^ m) • Set.range (geodesicLine (hyperbolicAxis hu)) =
      Set.range (geodesicLine (hyperbolicAxis hu)) := by
  have hnat : ∀ n : ℕ, (u ^ n) • Set.range (geodesicLine (hyperbolicAxis hu)) =
      Set.range (geodesicLine (hyperbolicAxis hu)) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_smul, ih, smul_range_geodesicLine_hyperbolicAxis]
  cases m with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact hnat n
  | negSucc n =>
    rw [zpow_negSucc]
    have hn := congrArg ((u ^ (n + 1))⁻¹ • ·) (hnat (n + 1))
    rw [inv_smul_smul] at hn
    exact hn.symm

/-- Every geodesic `L ∈ axisSet r.1.range` is the unoriented axis of `r.1 b` for some primitive
element `b : Orientable g 0` (`¬ Group.IsProperPower b`). -/
private lemma exists_primitive_same_axis {g : ℕ} {hg : 2 ≤ g}
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ })
    {L : Set ℍ} (hL : L ∈ axisSet r.1.range) :
    ∃ (b : Orientable g 0) (hb : ¬ Group.IsProperPower b),
      L = Set.range (geodesicLine (hyperbolicAxis
        (r.2.isHyperbolic_of_ne_one (Group.ne_one_of_not_isProperPower hb)))) := by
  obtain ⟨x_psl, hhx, ⟨x, rfl⟩, rfl⟩ := mem_axisSet_iff.mp hL
  have hinj : Function.Injective r.1 := ((isFuchsianSurfaceRep_def hg r.1).mp r.2).2.1
  have hx1 : x ≠ 1 := fun h0 ↦ by
    subst h0
    have h4 := (four_lt_pslTraceSq_iff_isHyperbolic 1).mpr (by simpa using hhx)
    rw [pslTraceSq_one] at h4
    exact lt_irrefl 4 h4
  let ξ₀ : OnePoint ℝ := attractingFixedPoint hhx
  let H : Subgroup PSL(2, ℝ) :=
    { carrier := {y ∈ r.1.range | y • ξ₀ = ξ₀}
      mul_mem' := fun ⟨hm1, hs1⟩ ⟨hm2, hs2⟩ ↦
        ⟨r.1.range.mul_mem hm1 hm2, by rw [mul_smul, hs2, hs1]⟩
      one_mem' := ⟨r.1.range.one_mem, one_smul _ _⟩
      inv_mem' := fun ⟨hm, hs⟩ ↦ ⟨r.1.range.inv_mem hm, by rw [inv_smul_eq_iff, hs]⟩ }
  have hH_disc : DiscreteTopology H := by
    have : DiscreteTopology r.1.range := ((isFuchsianSurfaceRep_def hg r.1).mp r.2).1
    exact DiscreteTopology.of_subset (inferInstance : DiscreteTopology r.1.range)
      (show (H : Set PSL(2, ℝ)) ⊆ (r.1.range : Set PSL(2, ℝ)) from fun _ h ↦ h.1)
  have hcyc : IsCyclic H :=
    isCyclic_of_discrete_smul_onePoint_eq_self H fun y hy ↦ hy.2
  obtain ⟨u, hu⟩ := hcyc.exists_generator
  obtain ⟨⟨b, hb_eq⟩, hu_fix⟩ := u.2
  obtain ⟨mx, hmx⟩ := hu ⟨r.1 x, ⟨x, rfl⟩, smul_attractingFixedPoint hhx⟩
  have hbx : b ^ mx = x := hinj (by
    have h1 := congrArg Subtype.val hmx
    simpa [hb_eq, Subgroup.coe_zpow] using h1)
  have hb1 : b ≠ 1 := fun h0 ↦ hx1 (by rw [← hbx, h0, one_zpow])
  have hhb : TauCeti.UpperHalfPlane.IsHyperbolic (r.1 b) := r.2.isHyperbolic_of_ne_one hb1
  have hb_prim : ¬ Group.IsProperPower b := by
    intro hb_pp
    obtain ⟨d, n, hn2, rfl⟩ := Group.isProperPower_iff.mp hb_pp
    have hd1 : d ≠ 1 := fun h0 ↦ hb1 (by rw [h0, one_pow])
    have hhd : TauCeti.UpperHalfPlane.IsHyperbolic (r.1 d) := r.2.isHyperbolic_of_ne_one hd1
    have hd_pow_fix : ((r.1 d) ^ n) • ξ₀ = ξ₀ := by
      rw [← map_pow, hb_eq]; exact hu_fix
    have hd_fix : r.1 d • ξ₀ = ξ₀ := by
      have : DiscreteTopology r.1.range := ((isFuchsianSurfaceRep_def hg r.1).mp r.2).1
      have : IsCancelSMul r.1.range ℍ := r.2.isCancelSMul
      have : CompactSpace (MulAction.orbitRel.Quotient r.1.range ℍ) :=
        ((isFuchsianSurfaceRep_def hg r.1).mp r.2).2.2.1
      let γ_d : r.1.range := ⟨r.1 d, ⟨d, rfl⟩⟩
      let γ_b : r.1.range := ⟨r.1 (d ^ n), ⟨d ^ n, rfl⟩⟩
      have hγ_d1 : γ_d ≠ 1 := fun h ↦ hd1 (hinj (by simpa [γ_d] using congrArg Subtype.val h))
      have hγ_b1 : γ_b ≠ 1 := fun h ↦ hb1 (hinj (by simpa [γ_b] using congrArg Subtype.val h))
      have hd_share : (γ_d : PSL(2, ℝ)) • attractingFixedPoint hhd = attractingFixedPoint hhd :=
        smul_attractingFixedPoint hhd
      have hb_share : (γ_b : PSL(2, ℝ)) • attractingFixedPoint hhd = attractingFixedPoint hhd := by
        change r.1 (d ^ n) • attractingFixedPoint hhd = attractingFixedPoint hhd
        rw [map_pow]
        have hstep : ∀ k : ℕ, ((r.1 d) ^ k) • attractingFixedPoint hhd =
            attractingFixedPoint hhd := fun k ↦ by
          induction k with
          | zero => simp
          | succ k ih => rw [pow_succ', mul_smul, ih, smul_attractingFixedPoint hhd]
        exact hstep n
      have hfp_eq := (commute_and_eq_fixedPoints_of_shared_fixedPoint r.1.range hγ_d1 hγ_b1
        hd_share hb_share).2.1
      have hξ_mem : ξ₀ ∈ ({repellingFixedPoint (isHyperbolic_of_cocompact_free r.1.range hγ_b1),
          attractingFixedPoint (isHyperbolic_of_cocompact_free r.1.range hγ_b1)} :
          Set (OnePoint ℝ)) := by
        have hiff := (smul_eq_self_iff_of_isHyperbolic
          (isHyperbolic_of_cocompact_free r.1.range hγ_b1) ξ₀).mp
          (by simpa [γ_b, map_pow] using hd_pow_fix)
        simpa using hiff
      rw [← hfp_eq] at hξ_mem
      exact (smul_eq_self_iff_of_isHyperbolic
        (isHyperbolic_of_cocompact_free r.1.range hγ_d1) ξ₀).mpr (by simpa using hξ_mem)
    obtain ⟨k, hk⟩ := hu ⟨r.1 d, ⟨d, rfl⟩, hd_fix⟩
    have hdk : (d ^ n) ^ k = d := hinj (by
      have h1 := congrArg Subtype.val hk
      simpa [hb_eq, Subgroup.coe_zpow] using h1)
    have hpow1 : (d ^ n) ^ (k * (n : ℤ) - 1) = 1 := by
      rw [sub_eq_add_neg, zpow_add, zpow_neg, zpow_one, zpow_mul, hdk, zpow_natCast,
        mul_inv_cancel]
    have hne_fin : ¬ IsOfFinOrder (r.1 (d ^ n)) :=
      not_isOfFinOrder_of_isHyperbolic hhb
    have hkn1 : k * (n : ℤ) - 1 = 0 := by
      by_contra hnz
      have habs_pos : 0 < (k * (n : ℤ) - 1).natAbs := Int.natAbs_pos.mpr hnz
      apply hne_fin
      rw [isOfFinOrder_iff_pow_eq_one]
      refine ⟨(k * (n : ℤ) - 1).natAbs, habs_pos, ?_⟩
      rw [← map_pow]
      rcases Int.natAbs_eq (k * (n : ℤ) - 1) with he | he
      · have hp : (d ^ n) ^ (k * (n : ℤ) - 1).natAbs = 1 := by
          rw [← zpow_natCast, ← he, hpow1]
        rw [hp, map_one]
      · have hp : (d ^ n) ^ (k * (n : ℤ) - 1).natAbs = 1 := by
          have := congrArg Inv.inv hpow1
          rw [he, zpow_neg, zpow_natCast, inv_inv, inv_one] at this
          exact this
        rw [hp, map_one]
    have hdiv : (n : ℤ) ∣ 1 := ⟨k, by linarith⟩
    have hle : n ≤ 1 := Nat.le_of_dvd (by omega) (Int.natCast_dvd_natCast.mp hdiv)
    omega
  refine ⟨b, hb_prim, ?_⟩
  have hinv_ax : r.1 x • Set.range (geodesicLine (hyperbolicAxis hhb)) =
      Set.range (geodesicLine (hyperbolicAxis hhb)) := by
    rw [← hbx, map_zpow]
    exact zpow_smul_range_geodesicLine_hyperbolicAxis hhb mx
  exact (range_geodesicLine_eq_hyperbolicAxis_of_smul_range_eq hhx hinv_ax).symm

/-- If `(a₁, a₂)` is a `SingleIntersectionPair` on `Orientable g 0` and `X` avoids the zero locus of
`ccwAngleFn · a₁ a₂ - ccwAngleFn · b₁ b₂` for every non-simultaneously-conjugate primitive
intersecting pair `(b₁, b₂)`, then on every representation `r` with `mk r = X`, the angle
`θ := ccwAngleFn (mk r) a₁ a₂` belongs to `angleSpectrumSet r.1.range` with multiplicity `1`. -/
private lemma angleMultiplicity_eq_one_of_avoid_zeroLoci {g : ℕ} {hg : 2 ≤ g}
    {a₁ a₂ : Orientable g 0} (hpair : SingleIntersectionPair hg a₁ a₂)
    {X : TeichmullerSpace hg}
    (havoid : ∀ (b₁ b₂ : Orientable g 0),
      ¬ Group.IsProperPower b₁ → ¬ Group.IsProperPower b₂ →
      axesIntersect (basepoint hg) b₁ b₂ →
      (¬ ∃ c : Orientable g 0,
        (b₁ = c * a₁ * c⁻¹ ∨ b₁ = c * a₁⁻¹ * c⁻¹) ∧
        (b₂ = c * a₂ * c⁻¹ ∨ b₂ = c * a₂⁻¹ * c⁻¹)) →
      ccwAngleFn X a₁ a₂ - ccwAngleFn X b₁ b₂ ≠ 0)
    (r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ }) (hr : mk r = X) :
    ccwAngleFn (mk r) a₁ a₂ ∈ angleSpectrumSet r.1.range ∧
      angleMultiplicity r.1.range (ccwAngleFn (mk r) a₁ a₂) = 1 := by
  obtain ⟨hs₁, hs₂, _, _, ha_inter, _⟩ := (singleIntersectionPair_def hg a₁ a₂).mp hpair
  have ha₁1 : a₁ ≠ 1 := hs₁.ne_one
  have ha₂1 : a₂ ≠ 1 := hs₂.ne_one
  have hinter_r : AxesIntersect (r.1 a₁) (r.1 a₂) :=
    (axesIntersect_mk r a₁ a₂).mp
      ((axesIntersect_iff_const (mk r) (basepoint hg) a₁ a₂).mpr ha_inter)
  obtain ⟨hha₁, hha₂, hne_a, z₀, hz₀₁, hz₀₂⟩ := (Fuchsian.axesIntersect_def _ _).mp hinter_r
  let L₁₀ := Set.range (geodesicLine (hyperbolicAxis hha₁))
  let L₂₀ := Set.range (geodesicLine (hyperbolicAxis hha₂))
  have hL₁₀ : L₁₀ ∈ axisSet r.1.range := mem_axisSet_iff.mpr ⟨r.1 a₁, hha₁, ⟨a₁, rfl⟩, rfl⟩
  have hL₂₀ : L₂₀ ∈ axisSet r.1.range := mem_axisSet_iff.mpr ⟨r.1 a₂, hha₂, ⟨a₂, rfl⟩, rfl⟩
  have hinter₀ : (L₁₀ ∩ L₂₀).Nonempty := ⟨z₀, hz₀₁, hz₀₂⟩
  let p₀ : IntersectingAxisPair r.1.range :=
    IntersectingAxisPair.mk L₁₀ L₂₀ hL₁₀ hL₂₀ hne_a hinter₀
  let q₀ : AxisIntersectionQuot r.1.range := Quotient.mk'' p₀
  let θ := ccwAngleFn (mk r) a₁ a₂
  have hq₀_ang : quotAngle q₀ = θ := by
    rw [quotAngle_mk]
    simp only [p₀, IntersectingAxisPair.fst_mk, IntersectingAxisPair.snd_mk, L₁₀, L₂₀, θ]
    rw [ccwAngleFn_mk_eq_ccwLineAngle r ha₁1 ha₂1]
  have hθ_mem : θ ∈ angleSpectrumSet r.1.range := by
    rw [angleSpectrumSet_def]
    exact ⟨q₀, hq₀_ang⟩
  refine ⟨hθ_mem, ?_⟩
  rw [angleMultiplicity_def]
  have hsing : { q : AxisIntersectionQuot r.1.range | quotAngle q = θ } = {q₀} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun hq ↦ ?_, fun hq ↦ hq ▸ hq₀_ang⟩
    induction q using Quotient.inductionOn' with | _ p =>
    obtain ⟨b₁, hb₁_prim, hL₁_eq⟩ := exists_primitive_same_axis r p.fst_mem
    obtain ⟨b₂, hb₂_prim, hL₂_eq⟩ := exists_primitive_same_axis r p.snd_mem
    have hb₁1 := Group.ne_one_of_not_isProperPower hb₁_prim
    have hb₂1 := Group.ne_one_of_not_isProperPower hb₂_prim
    have hb_inter_r : axesIntersect (mk r) b₁ b₂ := by
      rw [axesIntersect_mk, Fuchsian.axesIntersect_iff (r.2.isHyperbolic_of_ne_one hb₁1)
        (r.2.isHyperbolic_of_ne_one hb₂1), ← hL₁_eq, ← hL₂_eq]
      exact ⟨p.ne, p.inter_nonempty⟩
    have hb_inter : axesIntersect (basepoint hg) b₁ b₂ :=
      (axesIntersect_iff_const (basepoint hg) (mk r) b₁ b₂).mpr hb_inter_r
    have hang_eq : ccwAngleFn X a₁ a₂ - ccwAngleFn X b₁ b₂ = 0 := by
      rw [← hr]
      change θ - ccwAngleFn (mk r) b₁ b₂ = 0
      rw [ccwAngleFn_mk_eq_ccwLineAngle r hb₁1 hb₂1, ← hL₁_eq, ← hL₂_eq, ← quotAngle_mk p, hq,
        sub_self]
    have hconj_ex : ∃ c : Orientable g 0,
        (b₁ = c * a₁ * c⁻¹ ∨ b₁ = c * a₁⁻¹ * c⁻¹) ∧
        (b₂ = c * a₂ * c⁻¹ ∨ b₂ = c * a₂⁻¹ * c⁻¹) := by
      by_contra hnot
      exact havoid b₁ b₂ hb₁_prim hb₂_prim hb_inter hnot hang_eq
    obtain ⟨c, hb₁_c, hb₂_c⟩ := hconj_ex
    have hax_conj : ∀ {u b : Orientable g 0} (hu : u ≠ 1) (hb : b ≠ 1)
        (hha_u : TauCeti.UpperHalfPlane.IsHyperbolic (r.1 u)),
        (b = c * u * c⁻¹ ∨ b = c * u⁻¹ * c⁻¹) →
        Set.range (geodesicLine (hyperbolicAxis (r.2.isHyperbolic_of_ne_one hb))) =
          r.1 c • Set.range (geodesicLine (hyperbolicAxis hha_u)) := by
      intro u b hu hb hha_u hchoice
      rcases hchoice with rfl | rfl
      · exact (range_hyperbolicAxis_congr _ (isHyperbolic_conj (r.1 c) hha_u)
          (by simp [map_mul, map_inv])).trans (range_geodesicLine_hyperbolicAxis_conj (r.1 c) hha_u)
      · have hinv : TauCeti.UpperHalfPlane.IsHyperbolic ((r.1 u)⁻¹) :=
          isHyperbolic_inv_iff.mpr hha_u
        exact ((range_hyperbolicAxis_congr _ (isHyperbolic_conj (r.1 c) hinv)
          (by simp [map_mul, map_inv])).trans
          (range_geodesicLine_hyperbolicAxis_conj (r.1 c) hinv)).trans
          (congrArg (r.1 c • ·) (range_geodesicLine_hyperbolicAxis_inv hha_u))
    have hp₁ : p.fst = r.1 c • L₁₀ := hL₁_eq.trans (hax_conj ha₁1 hb₁1 hha₁ hb₁_c)
    have hp₂ : p.snd = r.1 c • L₂₀ := hL₂_eq.trans (hax_conj ha₂1 hb₂1 hha₂ hb₂_c)
    exact Quotient.sound' ⟨⟨r.1 c, ⟨c, rfl⟩⟩,
      IntersectingAxisPair.ext
        (by simpa [p₀] using hp₁.symm)
        (by simpa [p₀] using hp₂.symm)⟩
  rw [hsing, Set.encard_singleton]

/-- **Theorem 1.2.2 (Section 1.2 — Generic multiplicity `1` in the angle spectrum)**: for every
closed orientable surface of genus `g ≥ 2`, on `TeichmullerSpace hg` both `teichmullerMeasure hg`-
almost everywhere and on a Baire-dense subset, every marked cocompact Fuchsian surface group
`r.1.range` (`mk r = X`) has at least one angle `θ ∈ angleSpectrumSet r.1.range` of multiplicity
`angleMultiplicity r.1.range θ = 1`. -/
theorem thm_1_2_2_generic_angleMultiplicity_eq_one {g : ℕ} (hg : 2 ≤ g) :
    (∀ᵐ X ∂teichmullerMeasure hg,
      ∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X → ∃ θ ∈ angleSpectrumSet r.1.range, angleMultiplicity r.1.range θ = 1) ∧
    Dense { X : TeichmullerSpace hg |
      ∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X → ∃ θ ∈ angleSpectrumSet r.1.range, angleMultiplicity r.1.range θ = 1 } := by
  obtain ⟨a₁, a₂, hpair⟩ := exists_singleIntersection_simple_pair hg
  obtain ⟨_, _, _, _, ha_inter, _⟩ := (singleIntersectionPair_def hg a₁ a₂).mp hpair
  have : Countable (Orientable g 0) := countable_orientable g
  let BadPair : Type :=
    { p : Orientable g 0 × Orientable g 0 //
      ¬ Group.IsProperPower p.1 ∧ ¬ Group.IsProperPower p.2 ∧
      axesIntersect (basepoint hg) p.1 p.2 ∧
      ¬ ∃ c : Orientable g 0,
        (p.1 = c * a₁ * c⁻¹ ∨ p.1 = c * a₁⁻¹ * c⁻¹) ∧
        (p.2 = c * a₂ * c⁻¹ ∨ p.2 = c * a₂⁻¹ * c⁻¹) }
  obtain ⟨idx, hidx⟩ := Countable.exists_injective_nat BadPair
  let f : ℕ → TeichmullerSpace hg → ℝ := fun k X ↦ by
    classical exact
      if hk : ∃ s : BadPair, idx s = k then
        ccwAngleFn X a₁ a₂ - ccwAngleFn X hk.choose.1.1 hk.choose.1.2
      else 1
  have hf_an : ∀ k : ℕ, AnalyticOnNhd ℝ
      (fun x : EuclideanSpace ℝ (Fin (6 * g - 6)) ↦
        (by classical exact if hx : x ∈ fnDomain g then f k ((fnChart hg).symm ⟨x, hx⟩) else 0 :
          ℝ))
      (fnDomain g) := by
    intro k
    classical
    by_cases hk : ∃ s : BadPair, idx s = k
    · let s₀ := hk.choose
      have han₁ := (prop_analyticOnNhd_angles_fnChart hg ha_inter).1
      have han₂ := (prop_analyticOnNhd_angles_fnChart hg s₀.2.2.2.1).1
      refine (han₁.sub han₂).congr (isOpen_fnDomain g) fun x hx ↦ ?_
      simp only [f, dite_eq_left hk, dite_eq_left hx, Pi.sub_apply, s₀]
    · refine (analyticOnNhd_const (v := (1 : ℝ))).congr (isOpen_fnDomain g) fun x hx ↦ ?_
      simp only [f, dite_eq_right hk, dite_eq_left hx]
  have hf_ne : ∀ k : ℕ, ∃ X₀ : TeichmullerSpace hg, f k X₀ ≠ 0 := by
    intro k
    classical
    by_cases hk : ∃ s : BadPair, idx s = k
    · let s₀ := hk.choose
      by_contra hall
      push Not at hall
      have hconst : ∀ X : TeichmullerSpace hg,
          ccwAngleFn X a₁ a₂ - ccwAngleFn X s₀.1.1 s₀.1.2 = 0 := fun X ↦ by
        have h0 := hall X
        dsimp only [f] at h0
        rw [dite_eq_left hk] at h0
        exact h0
      have ⟨_, hconj⟩ :=
        cor_6_1_4_constant_angle_diff hpair s₀.2.1 s₀.2.2.1 s₀.2.2.2.1 hconst
      exact s₀.2.2.2.2 hconj
    · refine ⟨basepoint hg, ?_⟩
      dsimp only [f]
      rw [dite_eq_right hk]
      exact one_ne_zero
  have h_imp : ∀ {X : TeichmullerSpace hg}, (∀ k : ℕ, f k X ≠ 0) →
      ∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X → ∃ θ ∈ angleSpectrumSet r.1.range, angleMultiplicity r.1.range θ = 1 := by
    intro X hfk r hr
    have havoid : ∀ (b₁ b₂ : Orientable g 0),
        ¬ Group.IsProperPower b₁ → ¬ Group.IsProperPower b₂ →
        axesIntersect (basepoint hg) b₁ b₂ →
        (¬ ∃ c : Orientable g 0,
          (b₁ = c * a₁ * c⁻¹ ∨ b₁ = c * a₁⁻¹ * c⁻¹) ∧
          (b₂ = c * a₂ * c⁻¹ ∨ b₂ = c * a₂⁻¹ * c⁻¹)) →
        ccwAngleFn X a₁ a₂ - ccwAngleFn X b₁ b₂ ≠ 0 := by
      intro b₁ b₂ hb₁ hb₂ hbi hnc
      let s : BadPair := ⟨(b₁, b₂), hb₁, hb₂, hbi, hnc⟩
      have hex : ∃ s' : BadPair, idx s' = idx s := ⟨s, rfl⟩
      have hchoose : hex.choose = s := hidx hex.choose_spec
      have hne := hfk (idx s)
      dsimp only [f] at hne
      rw [dite_eq_left hex, hchoose] at hne
      exact hne
    obtain ⟨hmem, hmult⟩ := angleMultiplicity_eq_one_of_avoid_zeroLoci hpair havoid r hr
    exact ⟨ccwAngleFn (mk r) a₁ a₂, hmem, hmult⟩
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_forall_ne_zero_of_analyticOnNhd_fnChart hg hf_an hf_ne] with X hX
    exact h_imp hX
  · refine (dense_sdiff_iUnion_eq_zero_of_analyticOnNhd_fnChart hg hf_an hf_ne).mono ?_
    rintro X ⟨_, hnot⟩
    exact h_imp fun k hk0 ↦ hnot (Set.mem_iUnion.mpr ⟨k, hk0⟩)

/-- **Main Theorem 1.1.1 (Section 1.1 — Generic cocompact Fuchsian surface
groups are determined up to commensurability by their axes)**: for every genus `g ≥ 2`, on a subset
of `TeichmullerSpace hg` that has full `teichmullerMeasure hg` complement `0` (`∀ᵐ X`) and is
Baire-dense in `TeichmullerSpace hg`, every marked cocompact Fuchsian surface group `r.1.range`
(`mk r = X`) has discrete axis automorphism group `autAxes r.1.range`, finite index
`[autAxes r.1.range : r.1.range] < ∞`, and is determined up to commensurability among discrete
cofinite Fuchsian groups by its set of axes (`IsDeterminedByAxes r.1.range`). -/
theorem main_theorem_generic_determinedByAxes {g : ℕ} (hg : 2 ≤ g) :
    (∀ᵐ X ∂teichmullerMeasure hg,
      ∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X →
          DiscreteTopology (autAxes r.1.range) ∧
          (r.1.range.subgroupOf (autAxes r.1.range)).FiniteIndex ∧
          IsDeterminedByAxes r.1.range) ∧
    Dense { X : TeichmullerSpace hg |
      ∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X →
          DiscreteTopology (autAxes r.1.range) ∧
          (r.1.range.subgroupOf (autAxes r.1.range)).FiniteIndex ∧
          IsDeterminedByAxes r.1.range } := by
  obtain ⟨hae, hdense⟩ := thm_1_2_2_generic_angleMultiplicity_eq_one hg
  have hstep : ∀ {X : TeichmullerSpace hg},
      (∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X → ∃ θ ∈ angleSpectrumSet r.1.range, angleMultiplicity r.1.range θ = 1) →
      ∀ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        mk r = X →
          DiscreteTopology (autAxes r.1.range) ∧
          (r.1.range.subgroupOf (autAxes r.1.range)).FiniteIndex ∧
          IsDeterminedByAxes r.1.range := by
    intro X hX r hr
    obtain ⟨θ, hθ_mem, hθ_mult⟩ := hX r hr
    have : DiscreteTopology r.1.range := ((isFuchsianSurfaceRep_def hg r.1).mp r.2).1
    have : CompactSpace (MulAction.orbitRel.Quotient r.1.range ℍ) :=
      ((isFuchsianSurfaceRep_def hg r.1).mp r.2).2.2.1
    have hcof : r.1.range.IsCofinite := Subgroup.isCofinite_of_compactSpace
    have hlt_top : angleMultiplicity r.1.range θ < ⊤ := by
      simp [hθ_mult]
    exact lemma_1_2_1_autAxes_finiteIndex r.1.range hcof ⟨θ, hθ_mem, hlt_top⟩
  refine ⟨?_, hdense.mono fun X hX ↦ hstep hX⟩
  filter_upwards [hae] with X hX
  exact hstep hX

/-- **Non-vacuity existence witness for Theorem 1.1.1 & Theorem 1.2.2**: for every genus `g ≥ 2`,
`teichmullerMeasure hg` is nonzero and there exists a marked cocompact Fuchsian surface
representation `r` of `Orientable g 0` whose image `r.1.range` has an angle of multiplicity `1`,
has discrete `autAxes r.1.range` containing `r.1.range` with finite index, and satisfies
`IsDeterminedByAxes r.1.range`. -/
theorem exists_cocompact_surface_group_determinedByAxes {g : ℕ} (hg : 2 ≤ g) :
    teichmullerMeasure hg ≠ 0 ∧
      ∃ r : { ρ : Orientable g 0 →* PSL(2, ℝ) // IsFuchsianSurfaceRep hg ρ },
        (∃ θ ∈ angleSpectrumSet r.1.range, angleMultiplicity r.1.range θ = 1) ∧
        DiscreteTopology (autAxes r.1.range) ∧
        (r.1.range.subgroupOf (autAxes r.1.range)).FiniteIndex ∧
        IsDeterminedByAxes r.1.range := by
  have hmeas_ne : teichmullerMeasure hg ≠ 0 := teichmullerMeasure_ne_zero hg
  obtain ⟨_, hdense₁⟩ := thm_1_2_2_generic_angleMultiplicity_eq_one hg
  obtain ⟨X, hX⟩ := hdense₁.nonempty
  obtain ⟨r, rfl⟩ := exists_rep X
  obtain ⟨θ, hθ_mem, hθ_mult⟩ := hX r rfl
  have : DiscreteTopology r.1.range := ((isFuchsianSurfaceRep_def hg r.1).mp r.2).1
  have : CompactSpace (MulAction.orbitRel.Quotient r.1.range ℍ) :=
    ((isFuchsianSurfaceRep_def hg r.1).mp r.2).2.2.1
  have hcof : r.1.range.IsCofinite := Subgroup.isCofinite_of_compactSpace
  have hlt_top : angleMultiplicity r.1.range θ < ⊤ := by
    simp [hθ_mult]
  obtain ⟨hdisc, hfi, hdet⟩ :=
    lemma_1_2_1_autAxes_finiteIndex r.1.range hcof ⟨θ, hθ_mem, hlt_top⟩
  exact ⟨hmeas_ne, r, ⟨θ, hθ_mem, hθ_mult⟩, hdisc, hfi, hdet⟩

end Papers.arxiv_1709_08958
