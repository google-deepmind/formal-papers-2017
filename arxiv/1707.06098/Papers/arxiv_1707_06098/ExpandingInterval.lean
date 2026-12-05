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
# Fixed-Point Theorems for Expanding Set-Valued Mappings on Real Intervals

This module formalizes the one-dimensional expanding-interval fixed-point theory for upper
hemicontinuous set-valued mappings with nonempty compact convex values, together with its
endpoint-intersection corollary, the two-dimensional counterexample showing failure in higher
ambient dimension, and sharpness witnesses demonstrating the necessity of value convexity, upper
hemicontinuity, value nonemptiness, and domain convexity.

## Main declarations

- `Papers.arxiv_1707_06098.exists_forall_subset_Iio_or_Ioi_of_no_fixedPt`: connectedness dichotomy
  showing that a fixed-point-free upper hemicontinuous correspondence with nonempty compact convex
  values on a nonempty compact convex subset of $\mathbb{R}$ maps either strictly left of every
  point or strictly right of every point.
- `Papers.arxiv_1707_06098.exists_fixedPt_of_subset_image_real`,
  `Papers.arxiv_1707_06098.exists_fixedPt_Icc_of_subset_image`: existence of a fixed point in a
  nonempty compact convex subset $C \subseteq \mathbb{R}$ whenever $C \subseteq \bigcup_{x \in C}
  T(x)$, plus the closed-interval specialization.
- `Papers.arxiv_1707_06098.exists_fixedPt_Icc_of_endpoint_inter`,
  `Papers.arxiv_1707_06098.exists_fixedPt_Icc_of_endpoint_inter'`: fixed-point existence on
  $[a, b]$ when $T(a) \cap [a, b] \neq \emptyset$ and $T(b) \cap [a, b] \neq \emptyset$.
- `Papers.arxiv_1707_06098.exampleInterval2D`, `Papers.arxiv_1707_06098.exampleExpandingMap`,
  `Papers.arxiv_1707_06098.upperHemicontinuousOn_exampleExpandingMap`,
  `Papers.arxiv_1707_06098.exampleInterval2D_subset_image`,
  `Papers.arxiv_1707_06098.not_exists_fixedPt_exampleExpandingMap`: two-dimensional counterexample
  on $[0, 2] \times \{0\} \subseteq \mathbb{R}^2$ demonstrating that the expanding-set fixed-point
  theorem fails in higher ambient dimension when values leave the affine hull of the domain.
- `Papers.arxiv_1707_06098.exampleExpand1D`,
  `Papers.arxiv_1707_06098.exists_fixedPt_exampleExpand1D`: one-dimensional expanding non-self-map
  witness on $[0, 1]$.
- `Papers.arxiv_1707_06098.nonconvexShiftMap`,
  `Papers.arxiv_1707_06098.upperHemicontinuousOn_nonconvexShiftMap`,
  `Papers.arxiv_1707_06098.nonconvexShiftMap_counterexample`,
  `Papers.arxiv_1707_06098.nonUhcSwapMap`,
  `Papers.arxiv_1707_06098.nonUhcSwapMap_counterexample`,
  `Papers.arxiv_1707_06098.gapEmptyMap`, `Papers.arxiv_1707_06098.gapEmptyMap_counterexample`,
  `Papers.arxiv_1707_06098.discreteSwapMap`,
  `Papers.arxiv_1707_06098.discreteSwapMap_pair_counterexample`: sharpness witnesses showing
  necessity of value convexity, upper hemicontinuity, value nonemptiness, and domain convexity.

## Source correspondence

- Source preprint: `arXiv:1707.06098v2` (`main.tex`, Section 2, lines 101–133: Theorem 2.2,
  Corollary 2.3, and the 2D counterexample).

## Implementation notes

- In the 2D counterexample (`main.tex`, lines 127–129), the interval $C = [0, 2]$ is embedded as
  `exampleInterval2D = [0, 2] × {0} ⊆ ℝ²` so that $C \subseteq T(C)$ and $p \in T(p)$ live in the
  same ambient space $\mathbb{R}^2$.
-/

public section

namespace Papers.arxiv_1707_06098

section ConnectednessDichotomy

private lemma subset_Iio_or_Ioi_of_convex_not_mem {s : Set ℝ} {x : ℝ}
    (hs_ne : s.Nonempty) (hs_conv : Convex ℝ s) (hx : x ∉ s) :
    s ⊆ Set.Iio x ∨ s ⊆ Set.Ioi x := by
  obtain ⟨y₀, hy₀⟩ := hs_ne
  rcases lt_trichotomy y₀ x with hy₀_lt | rfl | hy₀_gt
  · left
    intro y hy
    by_contra hxy
    rw [Set.mem_Iio, not_lt] at hxy
    exact hx (hs_conv.ordConnected.out hy₀ hy ⟨hy₀_lt.le, hxy⟩)
  · exact absurd hy₀ hx
  · right
    intro y hy
    by_contra hyx
    rw [Set.mem_Ioi, not_lt] at hyx
    exact hx (hs_conv.ordConnected.out hy hy₀ ⟨hyx, hy₀_gt.le⟩)

/-- Connectedness dichotomy for fixed-point-free correspondences on compact real intervals: if
$C \subseteq \mathbb{R}$ is nonempty, compact, and convex, and $T : \mathbb{R} \to
\mathcal{P}(\mathbb{R})$ is upper hemicontinuous on $C$ with nonempty, compact, and convex values
and no fixed point in $C$, then either $T(x) \subseteq (-\infty, x)$ for all $x \in C$, or
$T(x) \subseteq (x, \infty)$ for all $x \in C$. -/
lemma exists_forall_subset_Iio_or_Ioi_of_no_fixedPt {C : Set ℝ} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T : ℝ → Set ℝ}
    (hT_uhc : UpperHemicontinuousOn T C) (hT_ne : ∀ x ∈ C, (T x).Nonempty)
    (hT_cpt : ∀ x ∈ C, IsCompact (T x)) (hT_conv : ∀ x ∈ C, Convex ℝ (T x))
    (hno : ∀ x ∈ C, x ∉ T x) :
    (∀ x ∈ C, T x ⊆ Set.Iio x) ∨ (∀ x ∈ C, T x ⊆ Set.Ioi x) := by
  have hpoint : ∀ x ∈ C, T x ⊆ Set.Iio x ∨ T x ⊆ Set.Ioi x := fun x hx ↦
    subset_Iio_or_Ioi_of_convex_not_mem (hT_ne x hx) (hT_conv x hx) (hno x hx)
  have hleft_open : ∀ x ∈ C, T x ⊆ Set.Iio x →
      ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ C ∩ U, T y ⊆ Set.Iio y := by
    intro x hx hTx
    obtain ⟨m, hmT, hm_max⟩ := (hT_cpt x hx).exists_isMaxOn (hT_ne x hx) continuousOn_id
    have hmx : m < x := hTx hmT
    have hmc : m < (m + x) / 2 := by linarith
    have hcx : (m + x) / 2 < x := by linarith
    let c : ℝ := (m + x) / 2
    have hTc : T x ⊆ Set.Iio c := fun z hz ↦ lt_of_le_of_lt (hm_max hz) hmc
    obtain ⟨W, hWo, hxW, hW_sub⟩ :=
      (upperHemicontinuousOn_iff_exists_open.mp hT_uhc) x hx (Set.Iio c) isOpen_Iio hTc
    refine ⟨W ∩ Set.Ioi c, hWo.inter isOpen_Ioi, ⟨hxW, hcx⟩, fun y ⟨hyC, hyW, hyc⟩ z hz ↦ ?_⟩
    exact lt_trans (hW_sub y hyC hyW hz) hyc
  have hright_open : ∀ x ∈ C, T x ⊆ Set.Ioi x →
      ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∀ y ∈ C ∩ V, T y ⊆ Set.Ioi y := by
    intro x hx hTx
    obtain ⟨m, hmT, hm_min⟩ := (hT_cpt x hx).exists_isMinOn (hT_ne x hx) continuousOn_id
    have hxm : x < m := hTx hmT
    have hxc : x < (x + m) / 2 := by linarith
    have hcm : (x + m) / 2 < m := by linarith
    let c : ℝ := (x + m) / 2
    have hTc : T x ⊆ Set.Ioi c := fun z hz ↦ lt_of_lt_of_le hcm (hm_min hz)
    obtain ⟨W, hWo, hxW, hW_sub⟩ :=
      (upperHemicontinuousOn_iff_exists_open.mp hT_uhc) x hx (Set.Ioi c) isOpen_Ioi hTc
    refine ⟨W ∩ Set.Iio c, hWo.inter isOpen_Iio, ⟨hxW, hxc⟩, fun y ⟨hyC, hyW, hyc⟩ z hz ↦ ?_⟩
    exact lt_trans hyc (hW_sub y hyC hyW hz)
  let U : Set ℝ := ⋃ (U₀ : Set ℝ) (_ : IsOpen U₀ ∧ ∀ y ∈ C ∩ U₀, T y ⊆ Set.Iio y), U₀
  let V : Set ℝ := ⋃ (V₀ : Set ℝ) (_ : IsOpen V₀ ∧ ∀ y ∈ C ∩ V₀, T y ⊆ Set.Ioi y), V₀
  have hU_open : IsOpen U := isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1
  have hV_open : IsOpen V := isOpen_iUnion fun _ ↦ isOpen_iUnion fun h ↦ h.1
  have hU_sub : ∀ y ∈ C ∩ U, T y ⊆ Set.Iio y := by
    rintro y ⟨hyC, hyU⟩
    rcases Set.mem_iUnion₂.mp hyU with ⟨U₀, hU₀, hyU₀⟩
    exact hU₀.2 y ⟨hyC, hyU₀⟩
  have hV_sub : ∀ y ∈ C ∩ V, T y ⊆ Set.Ioi y := by
    rintro y ⟨hyC, hyV⟩
    rcases Set.mem_iUnion₂.mp hyV with ⟨V₀, hV₀, hyV₀⟩
    exact hV₀.2 y ⟨hyC, hyV₀⟩
  have hC_cov : C ⊆ U ∪ V := by
    intro x hx
    rcases hpoint x hx with hL | hR
    · obtain ⟨U₀, hU₀o, hxU₀, hU₀sub⟩ := hleft_open x hx hL
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨U₀, ⟨hU₀o, hU₀sub⟩, hxU₀⟩)
    · obtain ⟨V₀, hV₀o, hxV₀, hV₀sub⟩ := hright_open x hx hR
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨V₀, ⟨hV₀o, hV₀sub⟩, hxV₀⟩)
  have hC_disj : C ∩ (U ∩ V) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro y ⟨hyC, hyU, hyV⟩
    obtain ⟨z, hz⟩ := hT_ne y hyC
    exact lt_asymm (hU_sub y ⟨hyC, hyU⟩ hz) (hV_sub y ⟨hyC, hyV⟩ hz)
  have hC_conn : IsConnected C := hC_conv.isConnected hC_ne
  let F₁ : Set ℝ := C ∩ Vᶜ
  let F₂ : Set ℝ := C ∩ Uᶜ
  have hF₁_closed : IsClosed F₁ := hC_cpt.isClosed.inter hV_open.isClosed_compl
  have hF₂_closed : IsClosed F₂ := hC_cpt.isClosed.inter hU_open.isClosed_compl
  have hC_cov_closed : C ⊆ F₁ ∪ F₂ := by
    intro x hx
    rcases hC_cov hx with hxU | hxV
    · refine Or.inl ⟨hx, fun hxV ↦ ?_⟩
      have hmem : x ∈ C ∩ (U ∩ V) := ⟨hx, hxU, hxV⟩
      rw [hC_disj] at hmem
      exact hmem
    · refine Or.inr ⟨hx, fun hxU ↦ ?_⟩
      have hmem : x ∈ C ∩ (U ∩ V) := ⟨hx, hxU, hxV⟩
      rw [hC_disj] at hmem
      exact hmem
  have hC_disj_closed : C ∩ (F₁ ∩ F₂) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro x ⟨hxC, ⟨_, hxV⟩, ⟨_, hxU⟩⟩
    rcases hC_cov hxC with h1 | h2
    · exact hxU h1
    · exact hxV h2
  rcases isPreconnected_iff_subset_of_disjoint_closed.mp hC_conn.isPreconnected F₁ F₂
      hF₁_closed hF₂_closed hC_cov_closed hC_disj_closed with hCF₁ | hCF₂
  · left
    intro x hx
    rcases hC_cov hx with hxU | hxV
    · exact hU_sub x ⟨hx, hxU⟩
    · exact absurd hxV (hCF₁ hx).2
  · right
    intro x hx
    rcases hC_cov hx with hxU | hxV
    · exact absurd hxU (hCF₂ hx).2
    · exact hV_sub x ⟨hx, hxV⟩

end ConnectednessDichotomy

section ExpandingIntervalFixedPoint

/-- Expanding-interval fixed-point theorem on $\mathbb{R}$: if $C \subseteq \mathbb{R}$ is
nonempty, compact, and convex, and $T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is upper
hemicontinuous on $C$ with nonempty, compact, and convex values satisfying
$C \subseteq \bigcup_{x \in C} T(x)$, then there exists $x \in C$ with $x \in T(x)$. -/
theorem exists_fixedPt_of_subset_image_real {C : Set ℝ} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T : ℝ → Set ℝ}
    (hT_uhc : UpperHemicontinuousOn T C) (hT_ne : ∀ x ∈ C, (T x).Nonempty)
    (hT_cpt : ∀ x ∈ C, IsCompact (T x)) (hT_conv : ∀ x ∈ C, Convex ℝ (T x))
    (hsub : C ⊆ ⋃ x ∈ C, T x) :
    ∃ x ∈ C, x ∈ T x := by
  by_contra! hno
  rcases exists_forall_subset_Iio_or_Ioi_of_no_fixedPt hC_ne hC_cpt hC_conv hT_uhc hT_ne hT_cpt
    hT_conv hno with hleft | hright
  · obtain ⟨m, hmC, hm_max⟩ := hC_cpt.exists_isMaxOn hC_ne continuousOn_id
    rcases Set.mem_iUnion₂.mp (hsub hmC) with ⟨x, hxC, hmTx⟩
    exact absurd (hm_max hxC) (not_le.mpr (hleft x hxC hmTx))
  · obtain ⟨m, hmC, hm_min⟩ := hC_cpt.exists_isMinOn hC_ne continuousOn_id
    rcases Set.mem_iUnion₂.mp (hsub hmC) with ⟨x, hxC, hmTx⟩
    exact absurd (hm_min hxC) (not_le.mpr (hright x hxC hmTx))

/-- Closed-interval specialization of the expanding-interval fixed-point theorem: if $a \le b$ and
$T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is upper hemicontinuous on $[a, b]$ with nonempty,
compact, and convex values satisfying $[a, b] \subseteq \bigcup_{x \in [a, b]} T(x)$, then $T$ has
a fixed point in $[a, b]$. -/
theorem exists_fixedPt_Icc_of_subset_image {a b : ℝ} (hab : a ≤ b) {T : ℝ → Set ℝ}
    (hT_uhc : UpperHemicontinuousOn T (Set.Icc a b))
    (hT_ne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hT_cpt : ∀ x ∈ Set.Icc a b, IsCompact (T x))
    (hT_conv : ∀ x ∈ Set.Icc a b, Convex ℝ (T x))
    (hsub : Set.Icc a b ⊆ ⋃ x ∈ Set.Icc a b, T x) :
    ∃ x ∈ Set.Icc a b, x ∈ T x :=
  exists_fixedPt_of_subset_image_real (Set.nonempty_Icc.mpr hab) isCompact_Icc (convex_Icc a b)
    hT_uhc hT_ne hT_cpt hT_conv hsub

/-- Endpoint-intersection fixed-point theorem on a closed real interval: if $a \le b$ and
$T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is upper hemicontinuous on $[a, b]$ with nonempty,
compact, and convex values satisfying $T(a) \cap [a, b] \neq \emptyset$ and
$T(b) \cap [a, b] \neq \emptyset$, then $T$ has a fixed point in $[a, b]$. -/
theorem exists_fixedPt_Icc_of_endpoint_inter {a b : ℝ} (hab : a ≤ b) {T : ℝ → Set ℝ}
    (hT_uhc : UpperHemicontinuousOn T (Set.Icc a b))
    (hT_ne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hT_cpt : ∀ x ∈ Set.Icc a b, IsCompact (T x))
    (hT_conv : ∀ x ∈ Set.Icc a b, Convex ℝ (T x))
    (ha : (T a ∩ Set.Icc a b).Nonempty)
    (hb : (T b ∩ Set.Icc a b).Nonempty) :
    ∃ x ∈ Set.Icc a b, x ∈ T x := by
  by_contra! hno
  have haC : a ∈ Set.Icc a b := Set.left_mem_Icc.mpr hab
  have hbC : b ∈ Set.Icc a b := Set.right_mem_Icc.mpr hab
  rcases exists_forall_subset_Iio_or_Ioi_of_no_fixedPt (Set.nonempty_Icc.mpr hab) isCompact_Icc
    (convex_Icc a b) hT_uhc hT_ne hT_cpt hT_conv hno with hleft | hright
  · obtain ⟨y, hyT, hyC⟩ := ha
    exact absurd hyC.1 (not_le.mpr (hleft a haC hyT))
  · obtain ⟨y, hyT, hyC⟩ := hb
    exact absurd hyC.2 (not_le.mpr (hright b hbC hyT))

/-- Endpoint-intersection fixed-point theorem on $[a, b]$ without an explicit $a \le b$ binder,
deducing $a \le b$ from $(T(a) \cap [a, b]).\mathrm{Nonempty}$. -/
theorem exists_fixedPt_Icc_of_endpoint_inter' {a b : ℝ} {T : ℝ → Set ℝ}
    (hT_uhc : UpperHemicontinuousOn T (Set.Icc a b))
    (hT_ne : ∀ x ∈ Set.Icc a b, (T x).Nonempty)
    (hT_cpt : ∀ x ∈ Set.Icc a b, IsCompact (T x))
    (hT_conv : ∀ x ∈ Set.Icc a b, Convex ℝ (T x))
    (ha : (T a ∩ Set.Icc a b).Nonempty)
    (hb : (T b ∩ Set.Icc a b).Nonempty) :
    ∃ x ∈ Set.Icc a b, x ∈ T x := by
  have hab : a ≤ b := by
    obtain ⟨_, -, hyC⟩ := ha
    exact hyC.1.trans hyC.2
  exact exists_fixedPt_Icc_of_endpoint_inter hab hT_uhc hT_ne hT_cpt hT_conv ha hb

/-- Concrete expanding interval-valued correspondence $x \mapsto [2x - 1/2, 2x + 1/2]$ on
$[0, 1] \subseteq \mathbb{R}$, serving as a non-vacuity witness for
`exists_fixedPt_Icc_of_subset_image` where $T([0, 1]) = [-1/2, 5/2] \not\subseteq [0, 1]$. -/
@[expose]
noncomputable def exampleExpand1D (x : ℝ) : Set ℝ :=
  Set.Icc (2 * x - 1 / 2) (2 * x + 1 / 2)

/-- Definitional unfolding of `exampleExpand1D`. -/
lemma exampleExpand1D_def (x : ℝ) :
    exampleExpand1D x = Set.Icc (2 * x - 1 / 2) (2 * x + 1 / 2) := rfl

/-- Membership characterization for `exampleExpand1D`. -/
@[simp, grind =]
lemma mem_exampleExpand1D_iff {x y : ℝ} :
    y ∈ exampleExpand1D x ↔ 2 * x - 1 / 2 ≤ y ∧ y ≤ 2 * x + 1 / 2 := Iff.rfl

/-- `exampleExpand1D` is upper hemicontinuous on $[0, 1]$. -/
theorem upperHemicontinuousOn_exampleExpand1D :
    UpperHemicontinuousOn exampleExpand1D (Set.Icc (0 : ℝ) 1) := by
  let L : Set ℝ := Set.Icc (-1 / 2 : ℝ) (5 / 2)
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (L := L) isCompact_Icc ?_ ?_
  · intro x hx y hy
    rw [mem_exampleExpand1D_iff] at hy
    exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
  · have hclosed1 : IsClosed {p : Set.Icc (0 : ℝ) 1 × L |
        2 * (p.1 : ℝ) - 1 / 2 ≤ (p.2 : ℝ)} :=
      isClosed_le (((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).sub
        continuous_const)) (continuous_subtype_val.comp continuous_snd)
    have hclosed2 : IsClosed {p : Set.Icc (0 : ℝ) 1 × L |
        (p.2 : ℝ) ≤ 2 * (p.1 : ℝ) + 1 / 2} :=
      isClosed_le (continuous_subtype_val.comp continuous_snd)
        ((continuous_const.mul (continuous_subtype_val.comp continuous_fst)).add continuous_const)
    have heq : {p : Set.Icc (0 : ℝ) 1 × L | (p.2 : ℝ) ∈ exampleExpand1D (p.1 : ℝ)} =
        {p : Set.Icc (0 : ℝ) 1 × L | 2 * (p.1 : ℝ) - 1 / 2 ≤ (p.2 : ℝ)} ∩
          {p : Set.Icc (0 : ℝ) 1 × L | (p.2 : ℝ) ≤ 2 * (p.1 : ℝ) + 1 / 2} := by
      ext p
      exact mem_exampleExpand1D_iff
    rw [heq]
    exact hclosed1.inter hclosed2

/-- The expanding correspondence `exampleExpand1D` covers $[0, 1]$, does not map $[0, 1]$ into
$[0, 1]$, and satisfies all hypotheses of `exists_fixedPt_Icc_of_subset_image`, yielding a fixed
point in $[0, 1]$. -/
theorem exists_fixedPt_exampleExpand1D :
    (Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ Set.Icc (0 : ℝ) 1, exampleExpand1D x) ∧
      (¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, exampleExpand1D x ⊆ Set.Icc 0 1) ∧
      (∃ x ∈ Set.Icc (0 : ℝ) 1, x ∈ exampleExpand1D x) := by
  have hcov : Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ Set.Icc (0 : ℝ) 1, exampleExpand1D x := by
    intro y hy
    refine Set.mem_iUnion₂.mpr ⟨y / 2, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [mem_exampleExpand1D_iff]
    constructor <;> linarith
  have hnot_self : ¬ ∀ x ∈ Set.Icc (0 : ℝ) 1, exampleExpand1D x ⊆ Set.Icc 0 1 := by
    intro hself
    have hmem : (3 / 2 : ℝ) ∈ Set.Icc 0 1 :=
      hself 1 ⟨zero_le_one, le_rfl⟩ (mem_exampleExpand1D_iff.mpr ⟨by norm_num, by norm_num⟩)
    norm_num at hmem
  have hfix := exists_fixedPt_Icc_of_subset_image (zero_le_one' ℝ)
    upperHemicontinuousOn_exampleExpand1D
    (fun x _ ↦ ⟨2 * x, mem_exampleExpand1D_iff.mpr (by constructor <;> linarith)⟩)
    (fun x _ ↦ by rw [exampleExpand1D_def]; exact isCompact_Icc)
    (fun x _ ↦ by rw [exampleExpand1D_def]; exact convex_Icc _ _)
    hcov
  exact ⟨hcov, hnot_self, hfix⟩

end ExpandingIntervalFixedPoint

section Counterexample2D

/-- Planar line segment $C = [0, 2] \times \{0\} \subseteq \mathbb{R}^2$. -/
@[expose]
def exampleInterval2D : Set (ℝ × ℝ) :=
  Set.Icc (0 : ℝ) 2 ×ˢ {(0 : ℝ)}

/-- Definitional unfolding of `exampleInterval2D`. -/
lemma exampleInterval2D_def :
    exampleInterval2D = Set.Icc (0 : ℝ) 2 ×ˢ {(0 : ℝ)} := rfl

/-- Membership characterization for `exampleInterval2D`. -/
@[simp, grind =]
lemma mem_exampleInterval2D_iff {p : ℝ × ℝ} :
    p ∈ exampleInterval2D ↔ 0 ≤ p.1 ∧ p.1 ≤ 2 ∧ p.2 = 0 := by
  simp only [exampleInterval2D, Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
  tauto

/-- Two-dimensional counterexample correspondence $T : \mathbb{R}^2 \to \mathcal{P}(\mathbb{R}^2)$
given on $[0, 2] \times \{0\}$ by $[1, 2 - x] \times \{x\}$ for $x \le 1$ and
$[2 - x, 1] \times \{2 - x\}$ for $x > 1$. -/
@[expose]
noncomputable def exampleExpandingMap (p : ℝ × ℝ) : Set (ℝ × ℝ) :=
  if p.1 ≤ 1 then Set.Icc 1 (2 - p.1) ×ˢ {p.1} else Set.Icc (2 - p.1) 1 ×ˢ {2 - p.1}

/-- Definitional unfolding of `exampleExpandingMap`. -/
lemma exampleExpandingMap_def (p : ℝ × ℝ) :
    exampleExpandingMap p =
      if p.1 ≤ 1 then Set.Icc 1 (2 - p.1) ×ˢ {p.1} else Set.Icc (2 - p.1) 1 ×ˢ {2 - p.1} := rfl

/-- Membership characterization for `exampleExpandingMap`. -/
@[simp, grind =]
lemma mem_exampleExpandingMap_iff {p q : ℝ × ℝ} :
    q ∈ exampleExpandingMap p ↔
      (p.1 ≤ 1 ∧ 1 ≤ q.1 ∧ q.1 ≤ 2 - p.1 ∧ q.2 = p.1) ∨
        (1 < p.1 ∧ 2 - p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ q.2 = 2 - p.1) := by
  rw [exampleExpandingMap_def]
  split_ifs with hp
  · simp only [Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact Or.inl ⟨hp, h1, h2, h3⟩
    · rintro (⟨_, h1, h2, h3⟩ | ⟨hgt, -⟩)
      · exact ⟨⟨h1, h2⟩, h3⟩
      · exact absurd hgt (not_lt.mpr hp)
  · simp only [Set.mem_prod, Set.mem_Icc, Set.mem_singleton_iff]
    have hgt : 1 < p.1 := lt_of_not_ge hp
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact Or.inr ⟨hgt, h1, h2, h3⟩
    · rintro (⟨hle, -⟩ | ⟨_, h1, h2, h3⟩)
      · exact absurd hle hp
      · exact ⟨⟨h1, h2⟩, h3⟩

private lemma mem_exampleExpandingMap_iff_closed {p q : ℝ × ℝ} :
    q ∈ exampleExpandingMap p ↔
      (p.1 ≤ 1 ∧ 1 ≤ q.1 ∧ q.1 ≤ 2 - p.1 ∧ q.2 = p.1) ∨
        (1 ≤ p.1 ∧ 2 - p.1 ≤ q.1 ∧ q.1 ≤ 1 ∧ q.2 = 2 - p.1) := by
  rw [mem_exampleExpandingMap_iff]
  constructor
  · rintro (h | ⟨hgt, h1, h2, h3⟩)
    · exact Or.inl h
    · exact Or.inr ⟨hgt.le, h1, h2, h3⟩
  · rintro (h | ⟨hle, h1, h2, h3⟩)
    · exact Or.inl h
    · rcases eq_or_lt_of_le hle with heq | hgt
      · exact Or.inl ⟨heq.symm.le, by linarith, by linarith, by linarith⟩
      · exact Or.inr ⟨hgt, h1, h2, h3⟩

/-- `exampleInterval2D` is nonempty. -/
lemma exampleInterval2D_nonempty : exampleInterval2D.Nonempty :=
  ⟨(0, 0), mem_exampleInterval2D_iff.mpr ⟨le_rfl, by norm_num, rfl⟩⟩

/-- `exampleInterval2D` is compact. -/
lemma isCompact_exampleInterval2D : IsCompact exampleInterval2D := by
  rw [exampleInterval2D_def]
  exact isCompact_Icc.prod isCompact_singleton

/-- `exampleInterval2D` is convex. -/
lemma convex_exampleInterval2D : Convex ℝ exampleInterval2D := by
  rw [exampleInterval2D_def]
  exact (convex_Icc 0 2).prod (convex_singleton 0)

/-- `exampleExpandingMap p` is nonempty for every $p \in \mathrm{exampleInterval2D}$. -/
lemma exampleExpandingMap_nonempty :
    ∀ p ∈ exampleInterval2D, (exampleExpandingMap p).Nonempty := by
  intro p hp
  rcases mem_exampleInterval2D_iff.mp hp with ⟨_, hp2, _⟩
  by_cases hp1 : p.1 ≤ 1
  · refine ⟨(1, p.1), mem_exampleExpandingMap_iff.mpr (Or.inl ⟨hp1, le_rfl, by linarith, rfl⟩)⟩
  · have hgt : 1 < p.1 := lt_of_not_ge hp1
    refine ⟨(1, 2 - p.1),
      mem_exampleExpandingMap_iff.mpr (Or.inr ⟨hgt, by linarith, le_rfl, rfl⟩)⟩

/-- `exampleExpandingMap p` is compact for every $p \in \mathrm{exampleInterval2D}$. -/
lemma isCompact_exampleExpandingMap :
    ∀ p ∈ exampleInterval2D, IsCompact (exampleExpandingMap p) := by
  intro p _
  rw [exampleExpandingMap_def]
  split_ifs <;> exact isCompact_Icc.prod isCompact_singleton

/-- `exampleExpandingMap p` is convex for every $p \in \mathrm{exampleInterval2D}$. -/
lemma convex_exampleExpandingMap :
    ∀ p ∈ exampleInterval2D, Convex ℝ (exampleExpandingMap p) := by
  intro p _
  rw [exampleExpandingMap_def]
  split_ifs <;> exact (convex_Icc _ _).prod (convex_singleton _)

/-- `exampleExpandingMap` is upper hemicontinuous on `exampleInterval2D`. -/
theorem upperHemicontinuousOn_exampleExpandingMap :
    UpperHemicontinuousOn exampleExpandingMap exampleInterval2D := by
  let L : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 2 ×ˢ Set.Icc (0 : ℝ) 1
  have hL : IsCompact L := isCompact_Icc.prod isCompact_Icc
  refine upperHemicontinuousOn_of_isClosed_subspace_graph hL ?_ ?_
  · intro p hp q hq
    rcases mem_exampleInterval2D_iff.mp hp with ⟨hp0, hp2, _⟩
    rcases mem_exampleExpandingMap_iff.mp hq with
      ⟨hp1, hq1, hq2, hqy⟩ | ⟨hp1, hq1, hq2, hqy⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · let p1 : exampleInterval2D × L → ℝ := fun r ↦ (r.1 : ℝ × ℝ).1
    let q1 : exampleInterval2D × L → ℝ := fun r ↦ (r.2 : ℝ × ℝ).1
    let q2 : exampleInterval2D × L → ℝ := fun r ↦ (r.2 : ℝ × ℝ).2
    have hp1 : Continuous p1 := continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
    have hq1 : Continuous q1 := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
    have hq2 : Continuous q2 := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
    have hB1 : IsClosed {r : exampleInterval2D × L |
        p1 r ≤ 1 ∧ 1 ≤ q1 r ∧ q1 r ≤ 2 - p1 r ∧ q2 r = p1 r} :=
      (isClosed_le hp1 continuous_const).inter ((isClosed_le continuous_const hq1).inter
        ((isClosed_le hq1 (continuous_const.sub hp1)).inter (isClosed_eq hq2 hp1)))
    have hB2 : IsClosed {r : exampleInterval2D × L |
        1 ≤ p1 r ∧ 2 - p1 r ≤ q1 r ∧ q1 r ≤ 1 ∧ q2 r = 2 - p1 r} :=
      (isClosed_le continuous_const hp1).inter ((isClosed_le (continuous_const.sub hp1) hq1).inter
        ((isClosed_le hq1 continuous_const).inter (isClosed_eq hq2 (continuous_const.sub hp1))))
    have heq : {r : exampleInterval2D × L | (r.2 : ℝ × ℝ) ∈ exampleExpandingMap (r.1 : ℝ × ℝ)} =
        {r : exampleInterval2D × L | p1 r ≤ 1 ∧ 1 ≤ q1 r ∧ q1 r ≤ 2 - p1 r ∧ q2 r = p1 r} ∪
          {r : exampleInterval2D × L |
            1 ≤ p1 r ∧ 2 - p1 r ≤ q1 r ∧ q1 r ≤ 1 ∧ q2 r = 2 - p1 r} := by
      ext r
      exact mem_exampleExpandingMap_iff_closed
    rw [heq]
    exact hB1.union hB2

/-- `exampleInterval2D` is covered by the union of images of `exampleExpandingMap` over
`exampleInterval2D`. -/
theorem exampleInterval2D_subset_image :
    exampleInterval2D ⊆ ⋃ p ∈ exampleInterval2D, exampleExpandingMap p := by
  intro q hq
  rcases mem_exampleInterval2D_iff.mp hq with ⟨hq0, hq2, hqy⟩
  rcases le_or_gt q.1 1 with hq1 | hq1
  · refine Set.mem_iUnion₂.mpr ⟨(2, 0),
      mem_exampleInterval2D_iff.mpr ⟨by norm_num, le_rfl, rfl⟩, ?_⟩
    rw [mem_exampleExpandingMap_iff]
    exact Or.inr ⟨by norm_num, by linarith, hq1, by linarith⟩
  · refine Set.mem_iUnion₂.mpr ⟨(0, 0),
      mem_exampleInterval2D_iff.mpr ⟨le_rfl, by norm_num, rfl⟩, ?_⟩
    rw [mem_exampleExpandingMap_iff]
    exact Or.inl ⟨by norm_num, hq1.le, by linarith, hqy⟩

/-- `exampleExpandingMap` has no fixed point in `exampleInterval2D`, showing that the
expanding-interval fixed-point theorem fails in $\mathbb{R}^2$ without codimension-zero
assumptions. -/
theorem not_exists_fixedPt_exampleExpandingMap :
    ¬ ∃ p ∈ exampleInterval2D, p ∈ exampleExpandingMap p := by
  rintro ⟨p, hpC, hpT⟩
  rcases mem_exampleInterval2D_iff.mp hpC with ⟨_, _, hpy⟩
  rcases mem_exampleExpandingMap_iff.mp hpT with
    ⟨_, hp1, _, hqp⟩ | ⟨hp1, _, hp2, _⟩
  · linarith
  · linarith

end Counterexample2D

section SharpnessCounterexamples

/-- Piecewise non-convex-valued upper hemicontinuous shift on $[0, 1]$ mapping $x < 1/2$ to
$\{x + 1/2\}$, $1/2$ to $\{0, 1\}$, and $x > 1/2$ to $\{x - 1/2\}$. -/
@[expose]
noncomputable def nonconvexShiftMap (x : ℝ) : Set ℝ :=
  if x < 1 / 2 then {x + 1 / 2} else if x = 1 / 2 then {0, 1} else {x - 1 / 2}

/-- Definitional unfolding of `nonconvexShiftMap`. -/
lemma nonconvexShiftMap_def (x : ℝ) :
    nonconvexShiftMap x =
      if x < 1 / 2 then {x + 1 / 2} else if x = 1 / 2 then {0, 1} else {x - 1 / 2} := rfl

/-- Membership characterization for `nonconvexShiftMap`. -/
@[simp, grind =]
lemma mem_nonconvexShiftMap_iff {x y : ℝ} :
    y ∈ nonconvexShiftMap x ↔
      (x ≤ 1 / 2 ∧ y = x + 1 / 2) ∨ (1 / 2 ≤ x ∧ y = x - 1 / 2) := by
  rw [nonconvexShiftMap_def]
  split_ifs with hlt heq
  · simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      exact Or.inl ⟨hlt.le, hy⟩
    · rintro (⟨_, hy⟩ | ⟨hge, _⟩)
      · exact hy
      · exact absurd hlt (not_lt.mpr hge)
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    subst heq
    constructor
    · rintro (rfl | rfl)
      · exact Or.inr ⟨le_rfl, by norm_num⟩
      · exact Or.inl ⟨le_rfl, by norm_num⟩
    · rintro (⟨_, rfl⟩ | ⟨_, rfl⟩) <;> [right; left] <;> norm_num
  · have hgt : 1 / 2 < x := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
    simp only [Set.mem_singleton_iff]
    constructor
    · intro hy
      exact Or.inr ⟨hgt.le, hy⟩
    · rintro (⟨hle, _⟩ | ⟨_, hy⟩)
      · exact absurd hle (not_le.mpr hgt)
      · exact hy

/-- `nonconvexShiftMap` is upper hemicontinuous on $[0, 1]$. -/
theorem upperHemicontinuousOn_nonconvexShiftMap :
    UpperHemicontinuousOn nonconvexShiftMap (Set.Icc (0 : ℝ) 1) := by
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (L := Set.Icc (0 : ℝ) 1)
    isCompact_Icc ?_ ?_
  · intro x hx y hy
    rcases mem_nonconvexShiftMap_iff.mp hy with ⟨hx1, rfl⟩ | ⟨hx1, rfl⟩
    · exact ⟨by linarith [hx.1], by linarith⟩
    · exact ⟨by linarith, by linarith [hx.2]⟩
  · let p1 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun r ↦ (r.1 : ℝ)
    let p2 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun r ↦ (r.2 : ℝ)
    have hp1 : Continuous p1 := continuous_subtype_val.comp continuous_fst
    have hp2 : Continuous p2 := continuous_subtype_val.comp continuous_snd
    have hB1 : IsClosed {r : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        p1 r ≤ 1 / 2 ∧ p2 r = p1 r + 1 / 2} :=
      (isClosed_le hp1 continuous_const).inter
        (isClosed_eq hp2 (hp1.add continuous_const))
    have hB2 : IsClosed {r : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        1 / 2 ≤ p1 r ∧ p2 r = p1 r - 1 / 2} :=
      (isClosed_le continuous_const hp1).inter
        (isClosed_eq hp2 (hp1.sub continuous_const))
    have heq : {r : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
          (r.2 : ℝ) ∈ nonconvexShiftMap (r.1 : ℝ)} =
        {r | p1 r ≤ 1 / 2 ∧ p2 r = p1 r + 1 / 2} ∪
          {r | 1 / 2 ≤ p1 r ∧ p2 r = p1 r - 1 / 2} := by
      ext r
      exact mem_nonconvexShiftMap_iff
    rw [heq]
    exact hB1.union hB2

/-- Sharpness witness for dropping convexity of values: `nonconvexShiftMap` is upper
hemicontinuous with nonempty compact values, covers $[0, 1]$, meets $[0, 1]$ at both endpoints
$0$ and $1$, fails convexity at $1/2$, and has no fixed point in $[0, 1]$. -/
theorem nonconvexShiftMap_counterexample :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, (nonconvexShiftMap x).Nonempty) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, IsCompact (nonconvexShiftMap x)) ∧
      (Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ Set.Icc (0 : ℝ) 1, nonconvexShiftMap x) ∧
      ((nonconvexShiftMap 0 ∩ Set.Icc (0 : ℝ) 1).Nonempty ∧
        (nonconvexShiftMap 1 ∩ Set.Icc (0 : ℝ) 1).Nonempty) ∧
      (¬ Convex ℝ (nonconvexShiftMap (1 / 2))) ∧
      (¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, x ∈ nonconvexShiftMap x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    rcases le_total x (1 / 2) with hx | hx
    · exact ⟨x + 1 / 2, mem_nonconvexShiftMap_iff.mpr (Or.inl ⟨hx, rfl⟩)⟩
    · exact ⟨x - 1 / 2, mem_nonconvexShiftMap_iff.mpr (Or.inr ⟨hx, rfl⟩)⟩
  · intro x _
    rw [nonconvexShiftMap_def]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_singleton.insert 0
    · exact isCompact_singleton
  · intro y hy
    rcases le_total y (1 / 2) with hy1 | hy1
    · refine Set.mem_iUnion₂.mpr ⟨y + 1 / 2, ⟨by linarith [hy.1], by linarith⟩, ?_⟩
      exact mem_nonconvexShiftMap_iff.mpr (Or.inr ⟨by linarith [hy.1], by ring⟩)
    · refine Set.mem_iUnion₂.mpr ⟨y - 1 / 2, ⟨by linarith, by linarith [hy.2]⟩, ?_⟩
      exact mem_nonconvexShiftMap_iff.mpr (Or.inl ⟨by linarith [hy.2], by ring⟩)
  · refine ⟨⟨1 / 2, mem_nonconvexShiftMap_iff.mpr (Or.inl ⟨by norm_num, by norm_num⟩),
        by norm_num, by norm_num⟩,
      ⟨1 / 2, mem_nonconvexShiftMap_iff.mpr (Or.inr ⟨by norm_num, by norm_num⟩),
        by norm_num, by norm_num⟩⟩
  · intro hconv
    have h0 : (0 : ℝ) ∈ nonconvexShiftMap (1 / 2) :=
      mem_nonconvexShiftMap_iff.mpr (Or.inr ⟨le_rfl, by norm_num⟩)
    have h1 : (1 : ℝ) ∈ nonconvexShiftMap (1 / 2) :=
      mem_nonconvexShiftMap_iff.mpr (Or.inl ⟨le_rfl, by norm_num⟩)
    have hmid := hconv h0 h1 (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)
    rw [smul_eq_mul, smul_eq_mul] at hmid
    rcases mem_nonconvexShiftMap_iff.mp hmid with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith
  · rintro ⟨x, -, hxT⟩
    rcases mem_nonconvexShiftMap_iff.mp hxT with ⟨_, heq⟩ | ⟨_, heq⟩ <;> linarith

/-- Discontinuous convex-interval swap correspondence on $[0, 1]$ mapping $x \le 1/2$ to
$[x + 1/2, 1]$ and $x > 1/2$ to $[0, x - 1/2]$. -/
@[expose]
noncomputable def nonUhcSwapMap (x : ℝ) : Set ℝ :=
  if x ≤ 1 / 2 then Set.Icc (x + 1 / 2) 1 else Set.Icc 0 (x - 1 / 2)

/-- Definitional unfolding of `nonUhcSwapMap`. -/
lemma nonUhcSwapMap_def (x : ℝ) :
    nonUhcSwapMap x = if x ≤ 1 / 2 then Set.Icc (x + 1 / 2) 1 else Set.Icc 0 (x - 1 / 2) := rfl

/-- Membership characterization for `nonUhcSwapMap`. -/
@[simp, grind =]
lemma mem_nonUhcSwapMap_iff {x y : ℝ} :
    y ∈ nonUhcSwapMap x ↔
      (x ≤ 1 / 2 ∧ x + 1 / 2 ≤ y ∧ y ≤ 1) ∨ (1 / 2 < x ∧ 0 ≤ y ∧ y ≤ x - 1 / 2) := by
  rw [nonUhcSwapMap_def]
  split_ifs with hx
  · simp only [Set.mem_Icc]
    constructor
    · intro hy
      exact Or.inl ⟨hx, hy.1, hy.2⟩
    · rintro (⟨_, hy1, hy2⟩ | ⟨hgt, _⟩)
      · exact ⟨hy1, hy2⟩
      · exact absurd hx (not_le.mpr hgt)
  · have hgt : 1 / 2 < x := lt_of_not_ge hx
    simp only [Set.mem_Icc]
    constructor
    · intro hy
      exact Or.inr ⟨hgt, hy.1, hy.2⟩
    · rintro (⟨hle, _⟩ | ⟨_, hy1, hy2⟩)
      · exact absurd hle hx
      · exact ⟨hy1, hy2⟩

/-- Sharpness witness for dropping upper hemicontinuity: `nonUhcSwapMap` has nonempty compact
convex values on $[0, 1]$, covers $[0, 1]$, meets $[0, 1]$ at both endpoints $0$ and $1$, fails
`UpperHemicontinuousOn` on $[0, 1]$, and has no fixed point in $[0, 1]$. -/
theorem nonUhcSwapMap_counterexample :
    (∀ x ∈ Set.Icc (0 : ℝ) 1, (nonUhcSwapMap x).Nonempty) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, IsCompact (nonUhcSwapMap x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (nonUhcSwapMap x)) ∧
      (Set.Icc (0 : ℝ) 1 ⊆ ⋃ x ∈ Set.Icc (0 : ℝ) 1, nonUhcSwapMap x) ∧
      ((nonUhcSwapMap 0 ∩ Set.Icc (0 : ℝ) 1).Nonempty ∧
        (nonUhcSwapMap 1 ∩ Set.Icc (0 : ℝ) 1).Nonempty) ∧
      (¬ UpperHemicontinuousOn nonUhcSwapMap (Set.Icc (0 : ℝ) 1)) ∧
      (¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, x ∈ nonUhcSwapMap x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x _
    by_cases hx : x ≤ 1 / 2
    · exact ⟨1, mem_nonUhcSwapMap_iff.mpr (Or.inl ⟨hx, by linarith, le_rfl⟩)⟩
    · exact ⟨0, mem_nonUhcSwapMap_iff.mpr (Or.inr ⟨lt_of_not_ge hx, le_rfl, by linarith⟩)⟩
  · intro x _
    rw [nonUhcSwapMap_def]
    split_ifs <;> exact isCompact_Icc
  · intro x _
    rw [nonUhcSwapMap_def]
    split_ifs <;> exact convex_Icc _ _
  · intro y hy
    rcases le_or_gt y (1 / 2) with hy1 | hy1
    · refine Set.mem_iUnion₂.mpr ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
      exact mem_nonUhcSwapMap_iff.mpr (Or.inr ⟨by norm_num, hy.1, by linarith⟩)
    · refine Set.mem_iUnion₂.mpr ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      exact mem_nonUhcSwapMap_iff.mpr (Or.inl ⟨by norm_num, by linarith, hy.2⟩)
  · refine ⟨⟨1, mem_nonUhcSwapMap_iff.mpr (Or.inl ⟨by norm_num, by norm_num, le_rfl⟩),
        zero_le_one, le_rfl⟩,
      ⟨0, mem_nonUhcSwapMap_iff.mpr (Or.inr ⟨by norm_num, le_rfl, by norm_num⟩),
        le_rfl, zero_le_one⟩⟩
  · intro huhc
    have hhalf_sub : nonUhcSwapMap (1 / 2) ⊆ Set.Ioi (3 / 4 : ℝ) := by
      intro y hy
      rcases mem_nonUhcSwapMap_iff.mp hy with ⟨_, hy1, _⟩ | ⟨hgt, _⟩
      · exact Set.mem_Ioi.mpr (by linarith)
      · exact absurd hgt (lt_irrefl _)
    obtain ⟨U, hUo, hhalfU, hsub⟩ := (upperHemicontinuousOn_iff_exists_open.mp huhc) (1 / 2)
      ⟨by norm_num, by norm_num⟩ (Set.Ioi (3 / 4 : ℝ)) isOpen_Ioi hhalf_sub
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hUo (1 / 2) hhalfU
    let y : ℝ := min 1 (1 / 2 + δ / 2)
    have hy_gt : 1 / 2 < y := lt_min (by norm_num) (by linarith)
    have hyC : y ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, min_le_left 1 _⟩
    have hyU : y ∈ U := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hy_gt)]
      linarith [min_le_right (1 : ℝ) (1 / 2 + δ / 2)]
    have h0T : (0 : ℝ) ∈ nonUhcSwapMap y :=
      mem_nonUhcSwapMap_iff.mpr (Or.inr ⟨hy_gt, le_rfl, by linarith⟩)
    have h0_gt := Set.mem_Ioi.mp (hsub y hyC hyU h0T)
    linarith
  · rintro ⟨x, -, hxT⟩
    rcases mem_nonUhcSwapMap_iff.mp hxT with ⟨_, h1, _⟩ | ⟨_, _, h2⟩ <;> linarith

/-- Correspondence on $[0, 1]$ with empty interior values: $\{1\}$ on $[0, 1/4]$, $\emptyset$
on $(1/4, 3/4)$, and $\{0\}$ on $[3/4, 1]$. -/
@[expose]
noncomputable def gapEmptyMap (x : ℝ) : Set ℝ :=
  if x ≤ 1 / 4 then {1} else if x < 3 / 4 then ∅ else {0}

/-- Definitional unfolding of `gapEmptyMap`. -/
lemma gapEmptyMap_def (x : ℝ) :
    gapEmptyMap x = if x ≤ 1 / 4 then {1} else if x < 3 / 4 then ∅ else {0} := rfl

/-- Membership characterization for `gapEmptyMap`. -/
@[simp, grind =]
lemma mem_gapEmptyMap_iff {x y : ℝ} :
    y ∈ gapEmptyMap x ↔ (x ≤ 1 / 4 ∧ y = 1) ∨ (3 / 4 ≤ x ∧ y = 0) := by
  rw [gapEmptyMap_def]
  split_ifs with h1 h2
  · simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ Or.inl ⟨h1, hy⟩, ?_⟩
    rintro (⟨_, hy⟩ | ⟨h34, _⟩)
    · exact hy
    · linarith
  · simp only [Set.mem_empty_iff_false, false_iff]
    rintro (⟨hx, _⟩ | ⟨hx, _⟩)
    · exact h1 hx
    · exact not_le.mpr h2 hx
  · have h34 : 3 / 4 ≤ x := not_lt.mp h2
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ Or.inr ⟨h34, hy⟩, ?_⟩
    rintro (⟨h14, _⟩ | ⟨_, hy⟩)
    · linarith
    · exact hy

/-- Sharpness witness for dropping value nonemptiness in the endpoint-intersection theorem:
`gapEmptyMap` is upper hemicontinuous on $[0, 1]$ with compact convex values, meets $[0, 1]$ at
both endpoints $0$ and $1$, yet has no fixed point in $[0, 1]$. -/
theorem gapEmptyMap_counterexample :
    UpperHemicontinuousOn gapEmptyMap (Set.Icc (0 : ℝ) 1) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, IsCompact (gapEmptyMap x)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Convex ℝ (gapEmptyMap x)) ∧
      ((gapEmptyMap 0 ∩ Set.Icc (0 : ℝ) 1).Nonempty ∧
        (gapEmptyMap 1 ∩ Set.Icc (0 : ℝ) 1).Nonempty) ∧
      (¬ ∃ x ∈ Set.Icc (0 : ℝ) 1, x ∈ gapEmptyMap x) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine upperHemicontinuousOn_of_isClosed_subspace_graph (L := Set.Icc (0 : ℝ) 1)
      isCompact_Icc ?_ ?_
    · intro x _ y hy
      rcases mem_gapEmptyMap_iff.mp hy with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact ⟨zero_le_one, le_rfl⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · let p1 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun r ↦ (r.1 : ℝ)
      let p2 : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 → ℝ := fun r ↦ (r.2 : ℝ)
      have hp1 : Continuous p1 := continuous_subtype_val.comp continuous_fst
      have hp2 : Continuous p2 := continuous_subtype_val.comp continuous_snd
      have hB1 : IsClosed {r : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | p1 r ≤ 1 / 4 ∧ p2 r = 1} :=
        (isClosed_le hp1 continuous_const).inter (isClosed_eq hp2 continuous_const)
      have hB2 : IsClosed {r : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | 3 / 4 ≤ p1 r ∧ p2 r = 0} :=
        (isClosed_le continuous_const hp1).inter (isClosed_eq hp2 continuous_const)
      have heq : {r : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (r.2 : ℝ) ∈ gapEmptyMap (r.1 : ℝ)} =
          {r | p1 r ≤ 1 / 4 ∧ p2 r = 1} ∪ {r | 3 / 4 ≤ p1 r ∧ p2 r = 0} := by
        ext r
        exact mem_gapEmptyMap_iff
      rw [heq]
      exact hB1.union hB2
  · intro x _
    rw [gapEmptyMap_def]
    split_ifs
    · exact isCompact_singleton
    · exact isCompact_empty
    · exact isCompact_singleton
  · intro x _
    rw [gapEmptyMap_def]
    split_ifs
    · exact convex_singleton 1
    · exact convex_empty
    · exact convex_singleton 0
  · refine ⟨⟨1, mem_gapEmptyMap_iff.mpr (Or.inl ⟨by norm_num, rfl⟩), zero_le_one, le_rfl⟩,
      ⟨0, mem_gapEmptyMap_iff.mpr (Or.inr ⟨by norm_num, rfl⟩), le_rfl, zero_le_one⟩⟩
  · rintro ⟨x, -, hxT⟩
    rcases mem_gapEmptyMap_iff.mp hxT with ⟨hx1, rfl⟩ | ⟨hx2, rfl⟩ <;> linarith

/-- Two-point swap correspondence on $\mathbb{R}$ mapping $x \le 1/2$ to $\{1\}$ and $x > 1/2$ to
$\{0\}$. -/
@[expose]
noncomputable def discreteSwapMap (x : ℝ) : Set ℝ :=
  if x ≤ 1 / 2 then {1} else {0}

/-- Definitional unfolding of `discreteSwapMap`. -/
lemma discreteSwapMap_def (x : ℝ) :
    discreteSwapMap x = if x ≤ 1 / 2 then {1} else {0} := rfl

/-- Membership characterization for `discreteSwapMap`. -/
@[simp, grind =]
lemma mem_discreteSwapMap_iff {x y : ℝ} :
    y ∈ discreteSwapMap x ↔ (x ≤ 1 / 2 ∧ y = 1) ∨ (1 / 2 < x ∧ y = 0) := by
  rw [discreteSwapMap_def]
  split_ifs with hx
  · simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ Or.inl ⟨hx, hy⟩, ?_⟩
    rintro (⟨_, hy⟩ | ⟨hgt, _⟩)
    · exact hy
    · linarith
  · have hgt : 1 / 2 < x := lt_of_not_ge hx
    simp only [Set.mem_singleton_iff]
    refine ⟨fun hy ↦ Or.inr ⟨hgt, hy⟩, ?_⟩
    rintro (⟨hle, _⟩ | ⟨_, hy⟩)
    · linarith
    · exact hy

/-- Sharpness witness for dropping domain convexity: on the nonempty compact non-convex set
$\{0, 1\}$, `discreteSwapMap` is upper hemicontinuous with nonempty compact convex values and
covers $\{0, 1\}$, yet has no fixed point in $\{0, 1\}$. -/
theorem discreteSwapMap_pair_counterexample :
    ¬ Convex ℝ ({(0 : ℝ), 1} : Set ℝ) ∧
      UpperHemicontinuousOn discreteSwapMap ({(0 : ℝ), 1} : Set ℝ) ∧
      (∀ x ∈ ({(0 : ℝ), 1} : Set ℝ), (discreteSwapMap x).Nonempty) ∧
      (∀ x ∈ ({(0 : ℝ), 1} : Set ℝ), IsCompact (discreteSwapMap x)) ∧
      (∀ x ∈ ({(0 : ℝ), 1} : Set ℝ), Convex ℝ (discreteSwapMap x)) ∧
      (({(0 : ℝ), 1} : Set ℝ) ⊆ ⋃ x ∈ ({(0 : ℝ), 1} : Set ℝ), discreteSwapMap x) ∧
      ¬ ∃ x ∈ ({(0 : ℝ), 1} : Set ℝ), x ∈ discreteSwapMap x := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hconv
    have hmid := hconv (Set.mem_insert 0 {1}) (Set.mem_insert_of_mem 0 rfl)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hmid
    rcases hmid with h | h <;> norm_num at h
  · rw [upperHemicontinuousOn_iff_exists_open]
    rintro x (rfl | rfl) V _ hTV
    · refine ⟨Set.Iio (1 / 2 : ℝ), isOpen_Iio, by norm_num, ?_⟩
      rintro y (rfl | rfl) hy y' hy'
      · exact hTV hy'
      · norm_num at hy
    · refine ⟨Set.Ioi (1 / 2 : ℝ), isOpen_Ioi, by norm_num, ?_⟩
      rintro y (rfl | rfl) hy y' hy'
      · norm_num at hy
      · exact hTV hy'
  · intro x _
    rw [discreteSwapMap_def]
    split_ifs <;> simp
  · intro x _
    rw [discreteSwapMap_def]
    split_ifs <;> exact isCompact_singleton
  · intro x _
    rw [discreteSwapMap_def]
    split_ifs
    · exact convex_singleton 1
    · exact convex_singleton 0
  · rintro y (rfl | rfl)
    · exact Set.mem_iUnion₂.mpr ⟨1, Set.mem_insert_of_mem 0 rfl,
        mem_discreteSwapMap_iff.mpr (Or.inr ⟨by norm_num, rfl⟩)⟩
    · exact Set.mem_iUnion₂.mpr ⟨0, Set.mem_insert 0 {1},
        mem_discreteSwapMap_iff.mpr (Or.inl ⟨by norm_num, rfl⟩)⟩
  · rintro ⟨x, (rfl | rfl), hxT⟩ <;>
      rcases mem_discreteSwapMap_iff.mp hxT with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith

end SharpnessCounterexamples

end Papers.arxiv_1707_06098
