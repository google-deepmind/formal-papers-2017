module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Issa Mohamadi, "The first common fixed
   point theorem for commutative set-valued mappings", arXiv:1707.06098v2 (submitted 2017-07-18,
   revised 2018-01-03), https://arxiv.org/abs/1707.06098v2. Dedicated to the public domain
   (2017–2018) under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4
   (licensed under Apache-2.0); no endorsement by the original authors is implied.
   See README.md.
-/

public import Papers.arxiv_1707_06098.Defs

/-!
# Common Fixed-Point Theorems for Commutative Set-Valued Mappings on LCTVS

This module proves the fixed-point locus structure, the expanding convex-map fixed-point lemma,
the right-commuting common fixed-point theorem, and the commuting common fixed-point theorem for
upper hemicontinuous convex set-valued mappings on nonempty compact convex subsets of Hausdorff
locally convex real topological vector spaces, together with non-vacuity witnesses (including an
infinite-dimensional product space) and hypothesis-sharpness counterexamples.

## Main declarations

- `Papers.arxiv_1707_06098.IsConvexSetValuedOn.mono`: domain restriction for convex set-valued
  mappings.
- `Papers.arxiv_1707_06098.nonempty_multivaluedFixedPtsOn`: nonemptiness of the fixed-point locus
  on a nonempty compact convex subset via the Fan–Glicksberg fixed-point theorem.
- `Papers.arxiv_1707_06098.exists_fixedPt_of_subset_image_of_isConvexSetValuedOn`: fixed-point
  theorem for expanding convex set-valued mappings on a nonempty compact convex subset of a
  Hausdorff locally convex space.
- `Papers.arxiv_1707_06098.upperHemicontinuousOn_inter_closed`: upper hemicontinuity of the
  intersection with a fixed closed subset restricted to a closed subset.
- `Papers.arxiv_1707_06098.exists_mem_inter_multivaluedFixedPtsOn_of_commutesRightOn`:
  nonemptiness of $T_2(x) \cap \mathrm{Fix}_C(T_1)$ at $x \in \mathrm{Fix}_C(T_1)$ under
  right-commutativity.
- `Papers.arxiv_1707_06098.exists_common_fixedPt_of_commutesRightOn`: common fixed-point theorem
  for right-commuting upper hemicontinuous convex set-valued mappings.
- `Papers.arxiv_1707_06098.exists_common_fixedPt_of_isCommutativeOn`: common fixed-point theorem
  for commuting upper hemicontinuous convex set-valued mappings.
- `Papers.arxiv_1707_06098.witness_commutesRightOn_Icc_third_const`,
  `Papers.arxiv_1707_06098.exists_common_fixedPt_Icc_third_const`: non-commuting right-commuting
  witness on $[0, 1] \subseteq \mathbb{R}$.
- `Papers.arxiv_1707_06098.isCommutativeOn_pi_half_third`,
  `Papers.arxiv_1707_06098.witness_isCommutativeOn_pi_half_third`,
  `Papers.arxiv_1707_06098.exists_common_fixedPt_pi_half_third`: infinite-dimensional commuting
  witness on the Tychonoff cube in $\mathbb{N} \to \mathbb{R}$.
- `Papers.arxiv_1707_06098.not_common_fixedPt_without_commutesRightOn`,
  `Papers.arxiv_1707_06098.not_common_fixedPt_without_isConvexSetValuedOn`: sharpness
  counterexamples for right-commutativity/commutativity and `IsConvexSetValuedOn`.

## Source correspondence

- Source preprint: `arXiv:1707.06098v2` (`main.tex`, Section 2, lines 89–100: Theorem 2.1, its
  proof via the fixed-point locus and expanding convex-map lemma, and the right-commuting Remark).

## Implementation notes

- In the proof of Theorem 2.1 (`main.tex`, line 94), the expanding convex-map lemma is applied to
  the nonempty compact convex set $T_2(x)$ (written $T_1(x)$ in that sentence of the preprint).
-/

public section

namespace Papers.arxiv_1707_06098

section FixedPointLocusAndExpandingMap

/-- Restriction of a convex set-valued mapping `IsConvexSetValuedOn C T` to a subset $D \subseteq C$
remains convex on $D$. -/
lemma IsConvexSetValuedOn.mono {E : Type*} [AddCommGroup E] [Module ℝ E] {C D : Set E}
    {T : E → Set E} (hT : IsConvexSetValuedOn C T) (hDC : D ⊆ C) :
    IsConvexSetValuedOn D T :=
  fun _ hx _ hy _ ht _ hz _ hr0 hr1 ↦ hT (hDC hx) (hDC hy) ht hz hr0 hr1

/-- In a Hausdorff locally convex real topological vector space $E$, if $C \subseteq E$ is
nonempty, compact, and convex, and $T : E \to \mathcal{P}(E)$ maps $C$ into subsets of $C$, is
upper hemicontinuous on $C$, is convex set-valued on $C$, and has nonempty closed values on $C$,
then the fixed-point locus `multivaluedFixedPtsOn C T` is nonempty. -/
theorem nonempty_multivaluedFixedPtsOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {C : Set E} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T : E → Set E}
    (hT_sub : ∀ x ∈ C, T x ⊆ C) (hT_uhc : UpperHemicontinuousOn T C)
    (hT_conv : IsConvexSetValuedOn C T) (hT_ne : ∀ x ∈ C, (T x).Nonempty)
    (hT_closed : ∀ x ∈ C, IsClosed (T x)) :
    (multivaluedFixedPtsOn C T).Nonempty := by
  obtain ⟨x, hx⟩ := exists_isKakutaniFixedPtOn_of_upperHemicontinuousOn hC_ne hC_cpt hC_conv
    hT_uhc hT_closed hT_ne (fun _ hxC ↦ hT_conv.convex_apply hxC) hT_sub
  exact ⟨x, mem_multivaluedFixedPtsOn_iff_isKakutaniFixedPtOn.mpr hx⟩

/-- Fixed-point theorem for expanding convex set-valued mappings in a Hausdorff locally convex real
topological vector space $E$: if $K \subseteq E$ is nonempty, compact, and convex, and
$T : E \to \mathcal{P}(E)$ is upper hemicontinuous on $K$, convex set-valued on $K$, compact-valued
on $K$, and satisfies $K \subseteq \bigcup_{x \in K} T(x)$, then there exists $y \in K$ with
$y \in T(y)$. -/
theorem exists_fixedPt_of_subset_image_of_isConvexSetValuedOn {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {K : Set E} (hK_ne : K.Nonempty)
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) {T : E → Set E}
    (hT_uhc : UpperHemicontinuousOn T K) (hT_conv : IsConvexSetValuedOn K T)
    (hT_cpt : ∀ x ∈ K, IsCompact (T x)) (hcov : K ⊆ ⋃ x ∈ K, T x) :
    ∃ y ∈ K, y ∈ T y := by
  let S : E → Set E := fun y ↦ {z ∈ K | y ∈ T z}
  have hS_sub : ∀ y ∈ K, S y ⊆ K := fun _ _ _ hz ↦ hz.1
  have hS_ne : ∀ y ∈ K, (S y).Nonempty := by
    intro y hy
    rcases Set.mem_iUnion₂.mp (hcov hy) with ⟨z, hzK, hyTz⟩
    exact ⟨z, hzK, hyTz⟩
  have hS_conv : ∀ y ∈ K, Convex ℝ (S y) := by
    intro y _ z₁ hz₁ z₂ hz₂ a b ha hb hab
    refine ⟨hK_conv hz₁.1 hz₂.1 ha hb hab, ?_⟩
    have hmem := hT_conv.mem_combo_of_nonneg hz₁.1 hz₂.1 hz₁.2 hz₂.2 ha hb hab
    rwa [← add_smul, hab, one_smul] at hmem
  have hT_graph : HasClosedGraphOn K T := hT_uhc.hasClosedGraphOn_of_isCompact hT_cpt
  have hS_graph : HasClosedGraphOn K S := by
    rw [hasClosedGraphOn_iff]
    have heq : correspondenceSubspaceGraph K S =
        Prod.swap ⁻¹' correspondenceSubspaceGraph K T := by
      ext ⟨y, z⟩
      simp only [mem_correspondenceSubspaceGraph_iff, Set.mem_preimage, Prod.swap_prod_mk, S,
        Set.mem_ofPred_eq]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨z.2, h⟩⟩
    rw [heq]
    exact hT_graph.isClosed_correspondenceSubspaceGraph.preimage continuous_swap
  obtain ⟨y, hy⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace hK_ne hK_cpt hK_conv
    hS_graph hS_ne hS_conv hS_sub
  exact ⟨y, hy.mem, hy.mem_apply.2⟩

end FixedPointLocusAndExpandingMap

section CommutativeCommonFixedPoint

/-- If $T : E \to \mathcal{P}(E)$ is upper hemicontinuous on $C$ and $K \subseteq C$ is closed,
then the restricted intersection correspondence $x \mapsto T(x) \cap K$ is upper hemicontinuous on
$K$. -/
theorem upperHemicontinuousOn_inter_closed {E : Type*} [TopologicalSpace E] {C K : Set E}
    {T : E → Set E} (hT : UpperHemicontinuousOn T C) (hK : IsClosed K) (hKC : K ⊆ C) :
    UpperHemicontinuousOn (fun x ↦ T x ∩ K) K :=
  (hT.mono hKC).inter hK

/-- If $T_1$ commutes with $T_2$ on the right on a compact subset $C$ of a Hausdorff locally convex
space $E$, and $x \in \mathrm{Fix}_C(T_1)$, then $T_2(x) \cap \mathrm{Fix}_C(T_1)$ is nonempty. -/
theorem exists_mem_inter_multivaluedFixedPtsOn_of_commutesRightOn {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {C : Set E} (hC_cpt : IsCompact C)
    {T₁ T₂ : E → Set E} (hT₁_sub : ∀ y ∈ C, T₁ y ⊆ C) (hT₂_sub : ∀ y ∈ C, T₂ y ⊆ C)
    (hT₁_uhc : UpperHemicontinuousOn T₁ C) (hT₁_conv : IsConvexSetValuedOn C T₁)
    (hT₂_conv : IsConvexSetValuedOn C T₂) (hT₂_ne : ∀ y ∈ C, (T₂ y).Nonempty)
    (hT₁_closed : ∀ y ∈ C, IsClosed (T₁ y)) (hT₂_closed : ∀ y ∈ C, IsClosed (T₂ y))
    (hcomm : CommutesRightOn C T₁ T₂) {x : E} (hx : x ∈ multivaluedFixedPtsOn C T₁) :
    (T₂ x ∩ multivaluedFixedPtsOn C T₁).Nonempty := by
  obtain ⟨hxC, hxT₁⟩ := mem_multivaluedFixedPtsOn_iff.mp hx
  have hK_sub : T₂ x ⊆ C := hT₂_sub x hxC
  have hK_ne : (T₂ x).Nonempty := hT₂_ne x hxC
  have hK_cpt : IsCompact (T₂ x) := hC_cpt.of_isClosed_subset (hT₂_closed x hxC) hK_sub
  have hK_conv : Convex ℝ (T₂ x) := hT₂_conv.convex_apply hxC
  have hT₁_uhc_K : UpperHemicontinuousOn T₁ (T₂ x) := hT₁_uhc.mono hK_sub
  have hT₁_conv_K : IsConvexSetValuedOn (T₂ x) T₁ := hT₁_conv.mono hK_sub
  have hT₁_cpt_K : ∀ y ∈ T₂ x, IsCompact (T₁ y) := fun y hy ↦
    hC_cpt.of_isClosed_subset (hT₁_closed y (hK_sub hy)) (hT₁_sub y (hK_sub hy))
  have hcov : T₂ x ⊆ ⋃ y ∈ T₂ x, T₁ y := by
    intro z hz
    have hz_comp : z ∈ setComp T₂ T₁ x := mem_setComp_iff.mpr ⟨x, hxT₁, hz⟩
    rcases mem_setComp_iff.mp (hcomm.subset_of_mem hxC hz_comp) with ⟨y, hyT₂, hzT₁⟩
    exact Set.mem_iUnion₂.mpr ⟨y, hyT₂, hzT₁⟩
  obtain ⟨y, hyT₂, hyT₁⟩ := exists_fixedPt_of_subset_image_of_isConvexSetValuedOn
    hK_ne hK_cpt hK_conv hT₁_uhc_K hT₁_conv_K hT₁_cpt_K hcov
  exact ⟨y, hyT₂, mem_multivaluedFixedPtsOn_iff.mpr ⟨hK_sub hyT₂, hyT₁⟩⟩

/-- Common fixed-point theorem for right-commuting set-valued mappings: in a Hausdorff locally
convex real topological vector space $E$, let $C \subseteq E$ be nonempty, compact, and convex,
and let $T_1, T_2 : E \to \mathcal{P}(E)$ be upper hemicontinuous convex set-valued mappings
from $C$ into subsets of $C$ with nonempty closed values on $C$. If $T_1$ commutes with $T_2$ on
the right on $C$, then there exists $x \in C$ with $x \in T_1(x)$ and $x \in T_2(x)$. -/
theorem exists_common_fixedPt_of_commutesRightOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {C : Set E} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T₁ T₂ : E → Set E}
    (hT₁_sub : ∀ x ∈ C, T₁ x ⊆ C) (hT₂_sub : ∀ x ∈ C, T₂ x ⊆ C)
    (hT₁_uhc : UpperHemicontinuousOn T₁ C) (hT₂_uhc : UpperHemicontinuousOn T₂ C)
    (hT₁_conv : IsConvexSetValuedOn C T₁) (hT₂_conv : IsConvexSetValuedOn C T₂)
    (hT₁_ne : ∀ x ∈ C, (T₁ x).Nonempty) (hT₂_ne : ∀ x ∈ C, (T₂ x).Nonempty)
    (hT₁_closed : ∀ x ∈ C, IsClosed (T₁ x)) (hT₂_closed : ∀ x ∈ C, IsClosed (T₂ x))
    (hcomm : CommutesRightOn C T₁ T₂) :
    ∃ x ∈ C, x ∈ T₁ x ∧ x ∈ T₂ x := by
  let F₁ : Set E := multivaluedFixedPtsOn C T₁
  let G : E → Set E := fun x ↦ T₂ x ∩ F₁
  have hF₁_ne : F₁.Nonempty :=
    nonempty_multivaluedFixedPtsOn hC_ne hC_cpt hC_conv hT₁_sub hT₁_uhc hT₁_conv hT₁_ne hT₁_closed
  have hF₁_closed : IsClosed F₁ :=
    isClosed_multivaluedFixedPtsOn_of_upperHemicontinuousOn hC_cpt hT₁_uhc hT₁_closed hT₁_sub
  have hF₁_cpt : IsCompact F₁ :=
    isCompact_multivaluedFixedPtsOn_of_upperHemicontinuousOn hC_cpt hT₁_uhc hT₁_closed hT₁_sub
  have hF₁_conv : Convex ℝ F₁ := hT₁_conv.convex_multivaluedFixedPtsOn hC_conv
  have hF₁_sub : F₁ ⊆ C := multivaluedFixedPtsOn_subset C T₁
  have hG_sub : ∀ x ∈ F₁, G x ⊆ F₁ := fun _ _ _ hy ↦ hy.2
  have hG_uhc : UpperHemicontinuousOn G F₁ :=
    upperHemicontinuousOn_inter_closed hT₂_uhc hF₁_closed hF₁_sub
  have hG_conv : IsConvexSetValuedOn F₁ G := by
    intro x hx y hy t ht z hz r hr0 hr1
    exact ⟨hT₂_conv (hF₁_sub hx) (hF₁_sub hy) ht.1 hz.1 hr0 hr1,
      hF₁_conv ht.2 hz.2 hr0.le (sub_nonneg.mpr hr1.le) (add_sub_cancel r 1)⟩
  have hG_ne : ∀ x ∈ F₁, (G x).Nonempty := fun x hx ↦
    exists_mem_inter_multivaluedFixedPtsOn_of_commutesRightOn hC_cpt hT₁_sub hT₂_sub hT₁_uhc
      hT₁_conv hT₂_conv hT₂_ne hT₁_closed hT₂_closed hcomm hx
  have hG_closed : ∀ x ∈ F₁, IsClosed (G x) :=
    fun x hx ↦ (hT₂_closed x (hF₁_sub hx)).inter hF₁_closed
  obtain ⟨x, hx⟩ := nonempty_multivaluedFixedPtsOn hF₁_ne hF₁_cpt hF₁_conv hG_sub hG_uhc hG_conv
    hG_ne hG_closed
  obtain ⟨hxF₁, hxT₂, -⟩ := mem_multivaluedFixedPtsOn_iff.mp hx
  obtain ⟨hxC, hxT₁⟩ := mem_multivaluedFixedPtsOn_iff.mp hxF₁
  exact ⟨x, hxC, hxT₁, hxT₂⟩

/-- Common fixed-point theorem for commuting set-valued mappings: in a Hausdorff locally convex
real topological vector space $E$, let $C \subseteq E$ be nonempty, compact, and convex, and let
$T_1, T_2 : E \to \mathcal{P}(E)$ be commuting upper hemicontinuous convex set-valued mappings
from $C$ into subsets of $C$ with nonempty closed values on $C$. Then there exists $x \in C$ with
$x \in T_1(x)$ and $x \in T_2(x)$. -/
theorem exists_common_fixedPt_of_isCommutativeOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    [LocallyConvexSpace ℝ E] [T2Space E] {C : Set E} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T₁ T₂ : E → Set E}
    (hT₁_sub : ∀ x ∈ C, T₁ x ⊆ C) (hT₂_sub : ∀ x ∈ C, T₂ x ⊆ C)
    (hT₁_uhc : UpperHemicontinuousOn T₁ C) (hT₂_uhc : UpperHemicontinuousOn T₂ C)
    (hT₁_conv : IsConvexSetValuedOn C T₁) (hT₂_conv : IsConvexSetValuedOn C T₂)
    (hT₁_ne : ∀ x ∈ C, (T₁ x).Nonempty) (hT₂_ne : ∀ x ∈ C, (T₂ x).Nonempty)
    (hT₁_closed : ∀ x ∈ C, IsClosed (T₁ x)) (hT₂_closed : ∀ x ∈ C, IsClosed (T₂ x))
    (hcomm : IsCommutativeOn C T₁ T₂) :
    ∃ x ∈ C, x ∈ T₁ x ∧ x ∈ T₂ x :=
  exists_common_fixedPt_of_commutesRightOn hC_ne hC_cpt hC_conv hT₁_sub hT₂_sub hT₁_uhc hT₂_uhc
    hT₁_conv hT₂_conv hT₁_ne hT₂_ne hT₁_closed hT₂_closed hcomm.commutesRightOn

end CommutativeCommonFixedPoint

section Witnesses

/-- All hypotheses of `exists_common_fixedPt_of_commutesRightOn` hold jointly on $[0, 1] \subseteq
\mathbb{R}$ for $T_1(x) = [x / 3, (x + 2) / 3]$ and $T_2(x) = [1 / 4, 3 / 4]$, while commutativity
fails and $1 / 2$ is an explicit common fixed point. -/
theorem witness_commutesRightOn_Icc_third_const :
    let C : Set ℝ := Set.Icc 0 1
    let T₁ : ℝ → Set ℝ := fun x ↦ Set.Icc (x / 3) ((x + 2) / 3)
    let T₂ : ℝ → Set ℝ := fun _ ↦ Set.Icc (1 / 4) (3 / 4)
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ x ∈ C, T₁ x ⊆ C) ∧ (∀ x ∈ C, T₂ x ⊆ C) ∧
      UpperHemicontinuousOn T₁ C ∧ UpperHemicontinuousOn T₂ C ∧
      IsConvexSetValuedOn C T₁ ∧ IsConvexSetValuedOn C T₂ ∧
      (∀ x ∈ C, (T₁ x).Nonempty) ∧ (∀ x ∈ C, (T₂ x).Nonempty) ∧
      (∀ x ∈ C, IsClosed (T₁ x)) ∧ (∀ x ∈ C, IsClosed (T₂ x)) ∧
      CommutesRightOn C T₁ T₂ ∧ ¬ IsCommutativeOn C T₁ T₂ ∧
      ((1 / 2 : ℝ) ∈ C ∧ (1 / 2 : ℝ) ∈ T₁ (1 / 2) ∧ (1 / 2 : ℝ) ∈ T₂ (1 / 2)) := by
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    commutesRightOn_Icc_third_const, not_isCommutativeOn_Icc_third_const, ?_⟩
  · intro x hx y hy
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  · intro _ _ y hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  · refine isSetValuedNonexpansiveOn_Icc_third.upperHemicontinuousOn_of_mapsTo_isCompact
      isCompact_Icc ?_
    intro x hx y hy
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  · exact UpperHemicontinuousOn.const
  · exact isConvexSetValuedOn_Icc_third
  · intro _ _ _ _ t ht z hz r hr0 hr1
    exact convex_Icc (1 / 4 : ℝ) (3 / 4) ht hz hr0.le (sub_nonneg.mpr hr1.le) (add_sub_cancel r 1)
  · intro x hx
    exact ⟨x / 3, le_rfl, by linarith [hx.2]⟩
  · intro _ _
    exact ⟨1 / 4, le_rfl, by norm_num⟩
  · intro _ _
    exact isClosed_Icc
  · intro _ _
    exact isClosed_Icc
  · norm_num

/-- Non-vacuity witness applying `exists_common_fixedPt_of_commutesRightOn` to the non-commuting
right-commuting pair $T_1(x) = [x / 3, (x + 2) / 3]$ and $T_2(x) = [1 / 4, 3 / 4]$ on $[0, 1]$. -/
theorem exists_common_fixedPt_Icc_third_const :
    ∃ x ∈ Set.Icc (0 : ℝ) 1,
      x ∈ Set.Icc (x / 3) ((x + 2) / 3) ∧ x ∈ Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  rcases witness_commutesRightOn_Icc_third_const with
    ⟨hne, hcpt, hconv, hsub₁, hsub₂, huhc₁, huhc₂, hconv₁, hconv₂, hne₁, hne₂, hcl₁, hcl₂,
      hcomm, -, -⟩
  exact exists_common_fixedPt_of_commutesRightOn hne hcpt hconv hsub₁ hsub₂ huhc₁ huhc₂ hconv₁
    hconv₂ hne₁ hne₂ hcl₁ hcl₂ hcomm

private lemma hasClosedGraphOn_pi_Icc {C : Set (ℕ → ℝ)} {lo hi : ℝ → ℝ}
    (hlo : Continuous lo) (hhi : Continuous hi) :
    HasClosedGraphOn C (fun f ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (lo (f n)) (hi (f n))}) := by
  rw [hasClosedGraphOn_iff]
  have heq : correspondenceSubspaceGraph C
      (fun f ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (lo (f n)) (hi (f n))}) =
      ⋂ n : ℕ, {p : C × C | lo ((p.1 : ℕ → ℝ) n) ≤ (p.2 : ℕ → ℝ) n ∧
        (p.2 : ℕ → ℝ) n ≤ hi ((p.1 : ℕ → ℝ) n)} := by
    ext p
    simp [mem_correspondenceSubspaceGraph_iff, Set.mem_Icc]
  rw [heq]
  refine isClosed_iInter fun n ↦ ?_
  have h1 : Continuous fun p : C × C ↦ (p.1 : ℕ → ℝ) n :=
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)
  have h2 : Continuous fun p : C × C ↦ (p.2 : ℕ → ℝ) n :=
    (continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)
  exact (isClosed_le (hlo.comp h1) h2).inter (isClosed_le h2 (hhi.comp h1))

private lemma isConvexSetValuedOn_pi_Icc {C : Set (ℕ → ℝ)} (lo hi : ℝ → ℝ)
    (hlo : ∀ x y r : ℝ, 0 < r → r < 1 → lo (r * x + (1 - r) * y) = r * lo x + (1 - r) * lo y)
    (hhi : ∀ x y r : ℝ, 0 < r → r < 1 → hi (r * x + (1 - r) * y) = r * hi x + (1 - r) * hi y) :
    IsConvexSetValuedOn C (fun f ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (lo (f n)) (hi (f n))}) := by
  intro f₁ _ f₂ _ g₁ hg₁ g₂ hg₂ r hr0 hr1 n
  have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  obtain ⟨hg₁l, hg₁u⟩ := hg₁ n
  obtain ⟨hg₂l, hg₂u⟩ := hg₂ n
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Set.mem_Icc]
  rw [hlo (f₁ n) (f₂ n) r hr0 hr1, hhi (f₁ n) (f₂ n) r hr0 hr1]
  exact ⟨by nlinarith, by nlinarith⟩

/-- On the Tychonoff cube $C = [0, 1]^{\mathbb{N}} \subseteq \mathbb{N} \to \mathbb{R}$, the
coordinatewise interval mappings $T_1(f) = \prod_n [f_n / 2, (f_n + 1) / 2]$ and
$T_2(f) = \prod_n [f_n / 3, (f_n + 2) / 3]$ commute. -/
theorem isCommutativeOn_pi_half_third :
    IsCommutativeOn (Set.univ.pi fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1)
      (fun f : ℕ → ℝ ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (f n / 2) ((f n + 1) / 2)})
      (fun f : ℕ → ℝ ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (f n / 3) ((f n + 2) / 3)}) := by
  intro f _
  ext h
  simp only [mem_setComp_iff, Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨g, hg, hh⟩
    refine ⟨fun n ↦ max (f n / 2) (3 * h n - 2), ?_, ?_⟩
    · intro n
      obtain ⟨_, hgu⟩ := hg n
      obtain ⟨_, hhu⟩ := hh n
      exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    · intro n
      obtain ⟨hgl, _⟩ := hg n
      obtain ⟨hhl, _⟩ := hh n
      have hmax_le : max (f n / 2) (3 * h n - 2) ≤ 3 * h n :=
        max_le (by linarith) (by linarith)
      have hle_max : 3 * h n - 2 ≤ max (f n / 2) (3 * h n - 2) := le_max_right _ _
      exact ⟨by linarith, by linarith⟩
  · rintro ⟨g, hg, hh⟩
    refine ⟨fun n ↦ max (f n / 3) (2 * h n - 1), ?_, ?_⟩
    · intro n
      obtain ⟨_, hgu⟩ := hg n
      obtain ⟨_, hhu⟩ := hh n
      exact ⟨le_max_left _ _, max_le (by linarith) (by linarith)⟩
    · intro n
      obtain ⟨hgl, _⟩ := hg n
      obtain ⟨hhl, _⟩ := hh n
      have hmax_le : max (f n / 3) (2 * h n - 1) ≤ 2 * h n :=
        max_le (by linarith) (by linarith)
      have hle_max : 2 * h n - 1 ≤ max (f n / 3) (2 * h n - 1) := le_max_right _ _
      exact ⟨by linarith, by linarith⟩

/-- Infinite-dimensional non-vacuity witness on the Hausdorff locally convex product space
$E = \mathbb{N} \to \mathbb{R}$: all hypotheses of `exists_common_fixedPt_of_isCommutativeOn`
hold jointly on the Tychonoff cube $C = [0, 1]^{\mathbb{N}}$ for
$T_1(f) = \{g \mid \forall n, g(n) \in [f(n)/2, (f(n)+1)/2]\}$ and
$T_2(f) = \{g \mid \forall n, g(n) \in [f(n)/3, (f(n)+2)/3]\}$, with explicit instances of
`LocallyConvexSpace ℝ (ℕ → ℝ)` and `T2Space (ℕ → ℝ)`. -/
theorem witness_isCommutativeOn_pi_half_third :
    let C : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ Set.Icc 0 1
    let T₁ : (ℕ → ℝ) → Set (ℕ → ℝ) :=
      fun f ↦ {g | ∀ n, g n ∈ Set.Icc (f n / 2) ((f n + 1) / 2)}
    let T₂ : (ℕ → ℝ) → Set (ℕ → ℝ) :=
      fun f ↦ {g | ∀ n, g n ∈ Set.Icc (f n / 3) ((f n + 2) / 3)}
    Nonempty (LocallyConvexSpace ℝ (ℕ → ℝ)) ∧ Nonempty (T2Space (ℕ → ℝ)) ∧
      C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ f ∈ C, T₁ f ⊆ C) ∧ (∀ f ∈ C, T₂ f ⊆ C) ∧
      UpperHemicontinuousOn T₁ C ∧ UpperHemicontinuousOn T₂ C ∧
      IsConvexSetValuedOn C T₁ ∧ IsConvexSetValuedOn C T₂ ∧
      (∀ f ∈ C, (T₁ f).Nonempty) ∧ (∀ f ∈ C, (T₂ f).Nonempty) ∧
      (∀ f ∈ C, IsClosed (T₁ f)) ∧ (∀ f ∈ C, IsClosed (T₂ f)) ∧
      IsCommutativeOn C T₁ T₂ := by
  let C : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ Set.Icc 0 1
  have hC_cpt : IsCompact C := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hT₁_sub : ∀ f ∈ C, {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (f n / 2) ((f n + 1) / 2)} ⊆ C := by
    intro f hf g hg n _
    obtain ⟨hfl, hfu⟩ := hf n (Set.mem_univ n)
    obtain ⟨hgl, hgu⟩ := hg n
    exact ⟨by linarith, by linarith⟩
  have hT₂_sub : ∀ f ∈ C, {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (f n / 3) ((f n + 2) / 3)} ⊆ C := by
    intro f hf g hg n _
    obtain ⟨hfl, hfu⟩ := hf n (Set.mem_univ n)
    obtain ⟨hgl, hgu⟩ := hg n
    exact ⟨by linarith, by linarith⟩
  have hT₁_eq : HasClosedGraphOn C
      (fun f : ℕ → ℝ ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (f n / 2) ((f n + 1) / 2)}) :=
    hasClosedGraphOn_pi_Icc (continuous_id.div_const 2)
      ((continuous_id.add continuous_const).div_const 2)
  have hT₂_eq : HasClosedGraphOn C
      (fun f : ℕ → ℝ ↦ {g : ℕ → ℝ | ∀ n, g n ∈ Set.Icc (f n / 3) ((f n + 2) / 3)}) :=
    hasClosedGraphOn_pi_Icc (continuous_id.div_const 3)
      ((continuous_id.add continuous_const).div_const 3)
  obtain ⟨hT₁_uhc, hT₁_closed⟩ := (hasClosedGraphOn_iff_upperHemicontinuousOn hC_cpt hT₁_sub).mp
    hT₁_eq
  obtain ⟨hT₂_uhc, hT₂_closed⟩ := (hasClosedGraphOn_iff_upperHemicontinuousOn hC_cpt hT₂_sub).mp
    hT₂_eq
  refine ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩, hC_cpt,
    convex_pi fun _ _ ↦ convex_Icc 0 1, hT₁_sub, hT₂_sub, hT₁_uhc, hT₂_uhc, ?_, ?_, ?_, ?_,
    hT₁_closed, hT₂_closed, isCommutativeOn_pi_half_third⟩
  · exact isConvexSetValuedOn_pi_Icc (fun t ↦ t / 2) (fun t ↦ (t + 1) / 2)
      (fun x y r _ _ ↦ by ring) (fun x y r _ _ ↦ by ring)
  · exact isConvexSetValuedOn_pi_Icc (fun t ↦ t / 3) (fun t ↦ (t + 2) / 3)
      (fun x y r _ _ ↦ by ring) (fun x y r _ _ ↦ by ring)
  · intro f hf
    refine ⟨f, fun n ↦ ?_⟩
    obtain ⟨hfl, hfu⟩ := hf n (Set.mem_univ n)
    exact ⟨by linarith, by linarith⟩
  · intro f hf
    refine ⟨f, fun n ↦ ?_⟩
    obtain ⟨hfl, hfu⟩ := hf n (Set.mem_univ n)
    exact ⟨by linarith, by linarith⟩

/-- Infinite-dimensional application of `exists_common_fixedPt_of_isCommutativeOn` to the
commuting affine coordinatewise interval correspondences on the Tychonoff cube
$C = [0, 1]^{\mathbb{N}} \subseteq \mathbb{N} \to \mathbb{R}$. -/
theorem exists_common_fixedPt_pi_half_third :
    ∃ f ∈ Set.univ.pi (fun _ : ℕ ↦ Set.Icc (0 : ℝ) 1),
      (∀ n, f n ∈ Set.Icc (f n / 2) ((f n + 1) / 2)) ∧
      (∀ n, f n ∈ Set.Icc (f n / 3) ((f n + 2) / 3)) := by
  rcases witness_isCommutativeOn_pi_half_third with
    ⟨-, -, hne, hcpt, hconv, hsub₁, hsub₂, huhc₁, huhc₂, hconv₁, hconv₂, hne₁, hne₂, hcl₁, hcl₂,
      hcomm⟩
  exact exists_common_fixedPt_of_isCommutativeOn hne hcpt hconv hsub₁ hsub₂ huhc₁ huhc₂ hconv₁
    hconv₂ hne₁ hne₂ hcl₁ hcl₂ hcomm

/-- Sharpness counterexample showing right-commutativity / commutativity cannot be dropped: on
$[0, 1] \subseteq \mathbb{R}$, $T_1(x) = \{0\}$ and $T_2(x) = \{1\}$ satisfy all other hypotheses
of the common fixed-point theorem, fail `CommutesRightOn` and `IsCommutativeOn`, and admit no
common fixed point. -/
theorem not_common_fixedPt_without_commutesRightOn :
    let C : Set ℝ := Set.Icc 0 1
    let T₁ : ℝ → Set ℝ := fun _ ↦ {0}
    let T₂ : ℝ → Set ℝ := fun _ ↦ {1}
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ x ∈ C, T₁ x ⊆ C) ∧ (∀ x ∈ C, T₂ x ⊆ C) ∧
      UpperHemicontinuousOn T₁ C ∧ UpperHemicontinuousOn T₂ C ∧
      IsConvexSetValuedOn C T₁ ∧ IsConvexSetValuedOn C T₂ ∧
      (∀ x ∈ C, (T₁ x).Nonempty) ∧ (∀ x ∈ C, (T₂ x).Nonempty) ∧
      (∀ x ∈ C, IsClosed (T₁ x)) ∧ (∀ x ∈ C, IsClosed (T₂ x)) ∧
      ¬ CommutesRightOn C T₁ T₂ ∧ ¬ IsCommutativeOn C T₁ T₂ ∧
      ¬ ∃ x ∈ C, x ∈ T₁ x ∧ x ∈ T₂ x := by
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1, ?_, ?_, UpperHemicontinuousOn.const,
    UpperHemicontinuousOn.const, ?_, ?_, fun _ _ ↦ Set.singleton_nonempty 0,
    fun _ _ ↦ Set.singleton_nonempty 1, fun _ _ ↦ isClosed_singleton, fun _ _ ↦ isClosed_singleton,
    ?_, ?_, ?_⟩
  · intro _ _ y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨le_rfl, zero_le_one⟩
  · intro _ _ y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨zero_le_one, le_rfl⟩
  · intro _ _ _ _ t ht z hz r _ _
    simp only [Set.mem_singleton_iff] at ht hz ⊢
    simp [ht, hz]
  · intro _ _ _ _ t ht z hz r _ _
    simp only [Set.mem_singleton_iff] at ht hz ⊢
    simp [ht, hz]
  · intro hcomm
    have h1 : (1 : ℝ) ∈ setComp (fun _ : ℝ ↦ {1}) (fun _ : ℝ ↦ {0}) 0 :=
      mem_setComp_iff.mpr ⟨0, rfl, rfl⟩
    have h0 := hcomm (0 : ℝ) ⟨le_rfl, zero_le_one⟩ h1
    rcases mem_setComp_iff.mp h0 with ⟨_, _, h10⟩
    norm_num at h10
  · intro hcomm
    have h1 : (1 : ℝ) ∈ setComp (fun _ : ℝ ↦ {1}) (fun _ : ℝ ↦ {0}) 0 :=
      mem_setComp_iff.mpr ⟨0, rfl, rfl⟩
    have h0 : (1 : ℝ) ∈ setComp (fun _ : ℝ ↦ {0}) (fun _ : ℝ ↦ {1}) 0 := by
      rw [hcomm (0 : ℝ) ⟨le_rfl, zero_le_one⟩]
      exact h1
    rcases mem_setComp_iff.mp h0 with ⟨_, _, h10⟩
    norm_num at h10
  · rintro ⟨x, _, hx0, hx1⟩
    simp only [Set.mem_singleton_iff] at hx0 hx1
    linarith

/-- Sharpness counterexample showing `IsConvexSetValuedOn` cannot be dropped: on
$[0, 1] \subseteq \mathbb{R}$, $T_1(x) = \{(1 - x) / 2, 1 - x / 2\}$ and $T_2(x) = \{1 - x\}$
commute on $[0, 1]$, are upper hemicontinuous with nonempty closed values contained in $[0, 1]$
(with $T_2$ convex set-valued), fail `IsConvexSetValuedOn` for $T_1$, and admit no common fixed
point. -/
theorem not_common_fixedPt_without_isConvexSetValuedOn :
    let C : Set ℝ := Set.Icc 0 1
    let T₁ : ℝ → Set ℝ := fun x ↦ {(1 - x) / 2, 1 - x / 2}
    let T₂ : ℝ → Set ℝ := fun x ↦ {1 - x}
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ x ∈ C, T₁ x ⊆ C) ∧ (∀ x ∈ C, T₂ x ⊆ C) ∧
      UpperHemicontinuousOn T₁ C ∧ UpperHemicontinuousOn T₂ C ∧
      IsConvexSetValuedOn C T₂ ∧
      (∀ x ∈ C, (T₁ x).Nonempty) ∧ (∀ x ∈ C, (T₂ x).Nonempty) ∧
      (∀ x ∈ C, IsClosed (T₁ x)) ∧ (∀ x ∈ C, IsClosed (T₂ x)) ∧
      IsCommutativeOn C T₁ T₂ ∧
      ¬ IsConvexSetValuedOn C T₁ ∧
      ¬ ∃ x ∈ C, x ∈ T₁ x ∧ x ∈ T₂ x := by
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_,
    fun x _ ↦ ⟨(1 - x) / 2, Set.mem_insert _ _⟩, fun x _ ↦ Set.singleton_nonempty (1 - x),
    fun x _ ↦ (Set.finite_singleton _ |>.insert _).isClosed, fun _ _ ↦ isClosed_singleton,
    ?_, ?_, ?_⟩
  · intro x hx y hy
    rcases hy with rfl | hy
    · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rw [Set.mem_singleton_iff.mp hy]
      exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · intro x hx y hy
    rw [Set.mem_singleton_iff.mp hy]
    exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · have h1 : UpperHemicontinuousOn (fun x : ℝ ↦ ({(1 - x) / 2} : Set ℝ)) (Set.Icc 0 1) :=
      ((continuous_const.sub continuous_id).div_const 2).continuousOn.upperHemicontinuousOn
    have h2 : UpperHemicontinuousOn (fun x : ℝ ↦ ({1 - x / 2} : Set ℝ)) (Set.Icc 0 1) :=
      (continuous_const.sub (continuous_id.div_const 2)).continuousOn.upperHemicontinuousOn
    have hEq : (fun x : ℝ ↦ ({(1 - x) / 2} : Set ℝ) ∪ {1 - x / 2}) =
        (fun x : ℝ ↦ {(1 - x) / 2, 1 - x / 2}) := by
      funext x
      rw [← Set.insert_eq]
    simpa only [hEq] using h1.union h2
  · exact (continuous_const.sub continuous_id).continuousOn.upperHemicontinuousOn
  · intro x _ y _ t ht z hz r _ _
    simp only [Set.mem_singleton_iff, smul_eq_mul] at ht hz ⊢
    rw [ht, hz]
    ring
  · intro x _
    ext z
    simp only [mem_setComp_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, rfl, rfl | rfl⟩
      · exact ⟨1 - x / 2, Or.inr rfl, by ring⟩
      · exact ⟨(1 - x) / 2, Or.inl rfl, by ring⟩
    · rintro ⟨y, rfl | rfl, rfl⟩
      · exact ⟨1 - x, rfl, Or.inr (by ring)⟩
      · exact ⟨1 - x, rfl, Or.inl (by ring)⟩
  · intro hconv
    have hmem := hconv (x := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (y := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩
      (t := (1 / 2 : ℝ)) (Or.inl (by norm_num)) (z := (1 : ℝ)) (Or.inr (by norm_num))
      (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    norm_num at hmem
  · rintro ⟨x, _, hx1, hx2⟩
    rw [Set.mem_singleton_iff] at hx2
    have hx_half : x = 1 / 2 := by linarith
    subst hx_half
    rcases hx1 with h1 | h1 <;> norm_num at h1

end Witnesses

end Papers.arxiv_1707_06098
