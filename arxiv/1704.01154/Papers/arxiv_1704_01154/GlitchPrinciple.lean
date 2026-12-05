module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leslie Lamport, Richard Palais, "On the
   Glitch Phenomenon", arXiv:1704.01154 (v1), https://arxiv.org/abs/1704.01154v1. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Connected.Clopen

/-!
# The Principle of the Glitch

This module formalizes the topological formulation and proof of the Principle of the Glitch
from Lamport and Palais (`arXiv:1704.01154v1`, lines 248–257, 278–288, 388–400, and 421–435):

- Preservation of path-connectedness under continuous mappings (`IsPathConnected U` implies
  `IsPathConnected (Set.range F)` for continuous `F : U → Y` and `IsPathConnected (G '' U)` for
  `ContinuousOn G U`).
- The abstract **Principle of the Glitch**: for input value space `I`, output value space `O`,
  input trajectory space `ℐ : Set C(ℝ, I)` and output trajectory space `𝒪 : Set C(ℝ, O)`
  equipped with the compact-open subspace topologies, if a device map `Δ : ℐ → 𝒪` is continuous,
  `ℐ` is path-connected, and for every finite time `r > 0` the set of outputs in the image of `Δ`
  that have reached a decision by time `r` is not path-connected, then for every `r > 0` there
  exists an input `i : ℐ` whose output `(Δ i : C(ℝ, O))` has not reached a decision by time `r`.
- The unbundled version `principle_of_the_glitch_on` for `Δ : C(ℝ, I) → C(ℝ, O)` with
  `ContinuousOn Δ ℐ`.
- The non-triviality specialization `principle_of_the_glitch_of_separated_outcomes`: when the
  decided outputs at sufficiently large times `r ≥ r₀ > 0` are covered by two disjoint open sets
  `U₀, U₁` representing distinct discrete decision outcomes and `Δ '' ℐ` intersects both
  `U₀ ∩ decidedBy r` and `U₁ ∩ decidedBy r` for all `r ≥ r₀`, the decided image
  `(Δ '' ℐ) ∩ decidedBy r` is disconnected (hence not path-connected) for `r ≥ r₀`, which under
  monotonicity of `decidedBy` yields undecided inputs for all `r > 0`.

## Main declarations

- `Papers.arxiv_1704_01154.isPathConnected_image_of_continuous`: path-connectedness of the image
  of a path-connected subset `U` under a continuous map `F : U → Y`.
- `Papers.arxiv_1704_01154.isPathConnected_image_of_continuousOn`: path-connectedness of `G '' U`
  when `IsPathConnected U` and `ContinuousOn G U`.
- `Papers.arxiv_1704_01154.principle_of_the_glitch`: the Principle of the Glitch for a
  continuous device map `Δ : ℐ → 𝒪` between subspaces of `C(ℝ, I)` and `C(ℝ, O)` in the
  compact-open topology.
- `Papers.arxiv_1704_01154.principle_of_the_glitch_on`: the Principle of the Glitch for a map
  `Δ : C(ℝ, I) → C(ℝ, O)` continuous on `ℐ`.
- `Papers.arxiv_1704_01154.not_isPathConnected_inter_decidedBy_of_separated`: failure of
  path-connectedness of `(Δ '' ℐ) ∩ decidedBy r` when `decidedBy r` splits across two disjoint
  open sets each visited by `Δ '' ℐ`.
- `Papers.arxiv_1704_01154.principle_of_the_glitch_of_separated_outcomes`: non-triviality
  specialization deriving the Principle of the Glitch from two separated decision outcomes.

## Source correspondence

- `main.tex` (`arXiv:1704.01154v1`), lines 248–257, 278–288,
  388–400, and 421–435.

## Formalization Notes

- Typographical notes (lines 396–398): line 396 writes `\U` for `U`, and line 398 writes "$U$ is a
  pathwise connected subset of $T$" with `$T$` for the domain ambient space `$S$` (formalized in
  general topological spaces `X` and `Y`). No substantive mathematical discrepancy.
-/

public section

namespace Papers.arxiv_1704_01154

open Set Topology

section PathConnectedImage

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- If `U : Set X` is path-connected and `F : U → Y` is continuous, then `Set.range F` is
path-connected. -/
theorem isPathConnected_image_of_continuous {U : Set X} (hU : IsPathConnected U)
    {F : U → Y} (hF : Continuous F) : IsPathConnected (Set.range F) := by
  have : PathConnectedSpace U := isPathConnected_iff_pathConnectedSpace.mp hU
  exact isPathConnected_range hF

/-- If `U : Set X` is path-connected and `G : X → Y` is continuous on `U`, then `G '' U` is
path-connected. -/
theorem isPathConnected_image_of_continuousOn {U : Set X} (hU : IsPathConnected U)
    {G : X → Y} (hG : ContinuousOn G U) : IsPathConnected (G '' U) :=
  hU.image' hG

end PathConnectedImage

section GlitchPrinciple

variable {I O : Type*} [TopologicalSpace I] [TopologicalSpace O]

/-- **Principle of the Glitch** (`arXiv:1704.01154v1`, lines 421–435): if the input trajectory
space `ℐ : Set C(ℝ, I)` is path-connected, the device mapping `Δ : ℐ → 𝒪` is continuous in the
compact-open subspace topologies, and for every finite time `r > 0` the set of outputs in the
image of `Δ` that reach a decision by time `r` is not path-connected, then for every `r > 0`
there exists an input `i : ℐ` whose output `(Δ i : C(ℝ, O))` does not reach a decision by
time `r`. -/
theorem principle_of_the_glitch (ℐ : Set C(ℝ, I)) (𝒪 : Set C(ℝ, O)) (Δ : ℐ → 𝒪)
    (decidedBy : ℝ → Set C(ℝ, O)) (h_cont : Continuous Δ) (h_conn : IsPathConnected ℐ)
    (h_not_conn : ∀ r : ℝ, 0 < r → ¬ IsPathConnected ((Subtype.val '' Set.range Δ) ∩ decidedBy r)) :
    ∀ r : ℝ, 0 < r → ∃ i : ℐ, (Δ i : C(ℝ, O)) ∉ decidedBy r := by
  intro r hr
  by_contra h_all
  push Not at h_all
  have h_img_conn : IsPathConnected (Subtype.val '' Set.range Δ) := by
    rw [← Set.range_comp]
    exact isPathConnected_image_of_continuous h_conn (continuous_subtype_val.comp h_cont)
  have h_sub : Subtype.val '' Set.range Δ ⊆ decidedBy r := by
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    exact h_all i
  have h_inter : (Subtype.val '' Set.range Δ) ∩ decidedBy r = Subtype.val '' Set.range Δ :=
    inter_eq_left.mpr h_sub
  exact h_not_conn r hr (by rwa [h_inter])

/-- Unbundled **Principle of the Glitch** for a device mapping `Δ : C(ℝ, I) → C(ℝ, O)` that is
continuous on the path-connected input space `ℐ : Set C(ℝ, I)`: if `(Δ '' ℐ) ∩ decidedBy r` is
not path-connected for any `r > 0`, then for every `r > 0` there is `i ∈ ℐ` with
`Δ i ∉ decidedBy r`. -/
theorem principle_of_the_glitch_on (ℐ : Set C(ℝ, I)) (Δ : C(ℝ, I) → C(ℝ, O))
    (decidedBy : ℝ → Set C(ℝ, O)) (h_cont : ContinuousOn Δ ℐ) (h_conn : IsPathConnected ℐ)
    (h_not_conn : ∀ r : ℝ, 0 < r → ¬ IsPathConnected ((Δ '' ℐ) ∩ decidedBy r)) :
    ∀ r : ℝ, 0 < r → ∃ i ∈ ℐ, Δ i ∉ decidedBy r := by
  intro r hr
  by_contra h_all
  push Not at h_all
  have h_img_conn : IsPathConnected (Δ '' ℐ) :=
    isPathConnected_image_of_continuousOn h_conn h_cont
  have h_sub : Δ '' ℐ ⊆ decidedBy r := by
    rintro _ ⟨i, hi, rfl⟩
    exact h_all i hi
  have h_inter : (Δ '' ℐ) ∩ decidedBy r = Δ '' ℐ := inter_eq_left.mpr h_sub
  exact h_not_conn r hr (by rwa [h_inter])

/-- Non-triviality separation lemma: if `decidedBy r` is covered by two disjoint open sets
`U₀, U₁ : Set C(ℝ, O)` and `Δ '' ℐ` intersects both `U₀ ∩ decidedBy r` and `U₁ ∩ decidedBy r`,
then `(Δ '' ℐ) ∩ decidedBy r` is not path-connected. -/
theorem not_isPathConnected_inter_decidedBy_of_separated (ℐ : Set C(ℝ, I))
    (Δ : C(ℝ, I) → C(ℝ, O)) (decidedBy : ℝ → Set C(ℝ, O)) {r : ℝ}
    {U₀ U₁ : Set C(ℝ, O)} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hdisj : Disjoint U₀ U₁)
    (hcov : decidedBy r ⊆ U₀ ∪ U₁)
    (h_nonempty₀ : ((Δ '' ℐ) ∩ (U₀ ∩ decidedBy r)).Nonempty)
    (h_nonempty₁ : ((Δ '' ℐ) ∩ (U₁ ∩ decidedBy r)).Nonempty) :
    ¬ IsPathConnected ((Δ '' ℐ) ∩ decidedBy r) := by
  intro hpc
  have hpre : IsPreconnected ((Δ '' ℐ) ∩ decidedBy r) := hpc.isConnected.isPreconnected
  have hsub : (Δ '' ℐ) ∩ decidedBy r ⊆ U₀ ∪ U₁ := inter_subset_right.trans hcov
  have hinter : ((Δ '' ℐ) ∩ decidedBy r) ∩ (U₀ ∩ U₁) = ∅ := by
    rw [hdisj.inter_eq, inter_empty]
  rcases isPreconnected_iff_subset_of_disjoint.mp hpre U₀ U₁ hU₀ hU₁ hsub hinter with h0 | h1
  · obtain ⟨y, hy_img, hy_u1, hy_dec⟩ := h_nonempty₁
    have hy_u0 : y ∈ U₀ := h0 ⟨hy_img, hy_dec⟩
    exact Set.disjoint_left.mp hdisj hy_u0 hy_u1
  · obtain ⟨y, hy_img, hy_u0, hy_dec⟩ := h_nonempty₀
    have hy_u1 : y ∈ U₁ := h1 ⟨hy_img, hy_dec⟩
    exact Set.disjoint_left.mp hdisj hy_u0 hy_u1

/-- **Principle of the Glitch for non-trivial separated outcomes** (`arXiv:1704.01154v1`, lines
249–255): if `ℐ` is path-connected, `Δ : C(ℝ, I) → C(ℝ, O)` is continuous on `ℐ`, `decidedBy`
is monotone in time `r`, and for all `r ≥ r₀ > 0` the decided set `decidedBy r` is covered by
two disjoint open sets `U₀, U₁` each intersecting `(Δ '' ℐ) ∩ decidedBy r`, then for every
`r > 0` there exists an input `i ∈ ℐ` whose output `Δ i` is not decided by time `r`. -/
theorem principle_of_the_glitch_of_separated_outcomes (ℐ : Set C(ℝ, I))
    (Δ : C(ℝ, I) → C(ℝ, O)) (decidedBy : ℝ → Set C(ℝ, O)) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (h_cont : ContinuousOn Δ ℐ) (h_conn : IsPathConnected ℐ) (hmono : Monotone decidedBy)
    {U₀ U₁ : Set C(ℝ, O)} (hU₀ : IsOpen U₀) (hU₁ : IsOpen U₁) (hdisj : Disjoint U₀ U₁)
    (hcov : ∀ r : ℝ, r₀ ≤ r → decidedBy r ⊆ U₀ ∪ U₁)
    (h_nonempty₀ : ∀ r : ℝ, r₀ ≤ r → ((Δ '' ℐ) ∩ (U₀ ∩ decidedBy r)).Nonempty)
    (h_nonempty₁ : ∀ r : ℝ, r₀ ≤ r → ((Δ '' ℐ) ∩ (U₁ ∩ decidedBy r)).Nonempty) :
    ∀ r : ℝ, 0 < r → ∃ i ∈ ℐ, Δ i ∉ decidedBy r := by
  intro r _
  set r' := max r r₀
  have hr' : r₀ ≤ r' := le_max_right r r₀
  have h_not_conn' : ¬ IsPathConnected ((Δ '' ℐ) ∩ decidedBy r') :=
    not_isPathConnected_inter_decidedBy_of_separated ℐ Δ decidedBy hU₀ hU₁ hdisj
      (hcov r' hr') (h_nonempty₀ r' hr') (h_nonempty₁ r' hr')
  obtain ⟨i, hi, hnot⟩ :=
    principle_of_the_glitch_on ℐ Δ (fun _ ↦ decidedBy r') h_cont h_conn
      (fun _ _ ↦ h_not_conn') r' (lt_of_lt_of_le hr₀ hr')
  exact ⟨i, hi, fun hmem ↦ hnot (hmono (le_max_left r r₀) hmem)⟩

end GlitchPrinciple

end Papers.arxiv_1704_01154
