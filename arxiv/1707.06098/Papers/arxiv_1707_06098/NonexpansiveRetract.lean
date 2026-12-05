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

public import Papers.arxiv_1707_06098.ExpandingInterval

/-!
# Common Fixed-Point Theorem for Commutative Nonexpansive Set-Valued Mappings on $\mathbb{R}$

This module proves the common fixed-point and nonexpansive-retract theorem for arbitrary
families of pairwise commutative nonexpansive set-valued mappings on nonempty compact convex
subsets of $\mathbb{R}$ in which at most two mappings fail to be single-valued, together with an
infinite-family non-vacuity witness and hypothesis-sharpness counterexamples.

## Main declarations

- `Papers.arxiv_1707_06098.commonFixedPtsOn`, `Papers.arxiv_1707_06098.commonFixedPtsOn_def`,
  `Papers.arxiv_1707_06098.mem_commonFixedPtsOn_iff`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_subset`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_eq_inter_iInter`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_eq_iInter`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_eq_biInter`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_eq_biInter_finset`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_empty`,
  `Papers.arxiv_1707_06098.commonFixedPtsOn_of_isEmpty`: common fixed-point locus of an indexed
  set-valued family on a subset $C$.
- `Papers.arxiv_1707_06098.isCompact_convex_eq_Icc_real`,
  `Papers.arxiv_1707_06098.abs_sub_le_hausdorffDist_Icc`,
  `Papers.arxiv_1707_06098.abs_clampIcc_sub_clampIcc_le`,
  `Papers.arxiv_1707_06098.hausdorffDist_Icc_eq`: interval representation of nonempty compact
  convex subsets of $\mathbb{R}$, Hausdorff endpoint bounds, and 1-Lipschitz clamping estimates.
- `Papers.arxiv_1707_06098.metricProjSet`, `Papers.arxiv_1707_06098.metricProjSet_def`,
  `Papers.arxiv_1707_06098.metricProjSet_mem`,
  `Papers.arxiv_1707_06098.mem_iff_metricProjSet_eq`,
  `Papers.arxiv_1707_06098.multivaluedFixedPtsOn_eq_fixedPointsOn_metricProjSet`,
  `Papers.arxiv_1707_06098.isNonexpansiveOn_metricProjSet`,
  `Papers.arxiv_1707_06098.nonempty_compact_convex_multivaluedFixedPtsOn`: nearest-point metric
  projection onto closed convex values in $\mathbb{R}$, its nonexpansiveness, and structure of the
  single-map fixed-point locus.
- `Papers.arxiv_1707_06098.two_commuting_nonexpansive_fixedPtsOn`: common fixed-point locus of two
  commuting nonexpansive set-valued mappings on a nonempty compact convex subset of $\mathbb{R}$.
- `Papers.arxiv_1707_06098.fixedPointsOn_comp_clampIcc_eq`,
  `Papers.arxiv_1707_06098.isNonexpansiveOn_comp_clampIcc`,
  `Papers.arxiv_1707_06098.nonempty_compact_convex_inter_fixedPointsOn`,
  `Papers.arxiv_1707_06098.mapsTo_multivaluedFixedPtsOn_metricProjSet`: inductive single-valued
  retraction step and commutation invariance.
- `Papers.arxiv_1707_06098.exists_common_fixedPt_nonexpansiveRetract`,
  `Papers.arxiv_1707_06098.exists_common_fixedPt_nonexpansiveRetract_of_isClosed_nonempty`: common
  fixed-point and nonexpansive-retract theorem for commuting nonexpansive set-valued families on
  $\mathbb{R}$ with at most two multivalued members.
- `Papers.arxiv_1707_06098.witness_infinite_common_fixedPt_nonexpansiveRetract`,
  `Papers.arxiv_1707_06098.not_commonFixedPt_without_nonexpansive`,
  `Papers.arxiv_1707_06098.not_commonFixedPt_without_convex_values`,
  `Papers.arxiv_1707_06098.not_commonFixedPt_without_commutativity`: infinite-family
  intended-domain witness and hypothesis-sharpness counterexamples.

## Source correspondence

- Source preprint: `arXiv:1707.06098v2` (`main.tex`, Section 2, lines 135–173: Theorem 2.4 and
  the Remark on nonexpansiveness).
-/

public section

namespace Papers.arxiv_1707_06098

section CommonFixedPoints

variable {X ι : Type*}

/-- The common fixed-point locus of an indexed family of set-valued mappings
$\Psi : \iota \to X \to \mathcal{P}(X)$ on a subset $C \subseteq X$, defined as
$\{x \in C \mid \forall i,\, x \in \Psi_i(x)\}$. -/
@[expose]
def commonFixedPtsOn (C : Set X) (Ψ : ι → X → Set X) : Set X := {x ∈ C | ∀ i, x ∈ Ψ i x}

/-- Definitional unfolding of `commonFixedPtsOn`. -/
lemma commonFixedPtsOn_def (C : Set X) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C Ψ = {x ∈ C | ∀ i, x ∈ Ψ i x} := rfl

/-- Membership characterization of `commonFixedPtsOn`. -/
@[simp, grind =]
lemma mem_commonFixedPtsOn_iff {C : Set X} {Ψ : ι → X → Set X} {x : X} :
    x ∈ commonFixedPtsOn C Ψ ↔ x ∈ C ∧ ∀ i, x ∈ Ψ i x := Iff.rfl

/-- The common fixed-point locus `commonFixedPtsOn C Ψ` is a subset of $C$. -/
lemma commonFixedPtsOn_subset (C : Set X) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C Ψ ⊆ C := fun _ hx ↦ hx.1

/-- Representation of `commonFixedPtsOn C Ψ` as the intersection of $C$ with the individual
fixed-point loci `multivaluedFixedPtsOn C (Ψ i)`. -/
lemma commonFixedPtsOn_eq_inter_iInter (C : Set X) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C Ψ = C ∩ ⋂ i, multivaluedFixedPtsOn C (Ψ i) := by
  ext x; simp only [mem_commonFixedPtsOn_iff, Set.mem_inter_iff, Set.mem_iInter,
    mem_multivaluedFixedPtsOn_iff]
  exact ⟨fun ⟨hxC, hx⟩ ↦ ⟨hxC, fun i ↦ ⟨hxC, hx i⟩⟩, fun ⟨hxC, hx⟩ ↦ ⟨hxC, fun i ↦ (hx i).2⟩⟩

/-- When the index type $\iota$ is nonempty, `commonFixedPtsOn C Ψ` equals the intersection of all
`multivaluedFixedPtsOn C (Ψ i)`. -/
lemma commonFixedPtsOn_eq_iInter [Nonempty ι] (C : Set X) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C Ψ = ⋂ i, multivaluedFixedPtsOn C (Ψ i) := by
  rw [commonFixedPtsOn_eq_inter_iInter, Set.inter_eq_right]
  exact fun _ hx ↦ (mem_multivaluedFixedPtsOn_iff.mp (Set.mem_iInter.mp hx
    (Classical.arbitrary ι))).1

/-- Representation of the common fixed-point locus on a subset of indices $S \subseteq \iota$ as
$C \cap \bigcap_{i \in S} \mathrm{Fix}_C(\Psi_i)$. -/
lemma commonFixedPtsOn_eq_biInter (C : Set X) (S : Set ι) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C (fun i : S ↦ Ψ i) = C ∩ ⋂ i ∈ S, multivaluedFixedPtsOn C (Ψ i) := by
  ext x; simp only [mem_commonFixedPtsOn_iff, Subtype.forall, Set.mem_inter_iff, Set.mem_iInter,
    mem_multivaluedFixedPtsOn_iff]
  exact ⟨fun ⟨hxC, hx⟩ ↦ ⟨hxC, fun i hi ↦ ⟨hxC, hx i hi⟩⟩,
    fun ⟨hxC, hx⟩ ↦ ⟨hxC, fun i hi ↦ (hx i hi).2⟩⟩

/-- Representation of the common fixed-point locus on a finite subset of indices
$s : \mathrm{Finset}\;\iota$ as $C \cap \bigcap_{i \in s} \mathrm{Fix}_C(\Psi_i)$. -/
lemma commonFixedPtsOn_eq_biInter_finset (C : Set X) (s : Finset ι) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C (fun i : s ↦ Ψ i) = C ∩ ⋂ i ∈ s, multivaluedFixedPtsOn C (Ψ i) := by
  ext x; simp only [mem_commonFixedPtsOn_iff, Subtype.forall, Set.mem_inter_iff, Set.mem_iInter,
    mem_multivaluedFixedPtsOn_iff]
  exact ⟨fun ⟨hxC, hx⟩ ↦ ⟨hxC, fun i hi ↦ ⟨hxC, hx i hi⟩⟩,
    fun ⟨hxC, hx⟩ ↦ ⟨hxC, fun i hi ↦ (hx i hi).2⟩⟩

/-- On the empty domain, `commonFixedPtsOn` is empty. -/
@[simp]
lemma commonFixedPtsOn_empty (Ψ : ι → X → Set X) : commonFixedPtsOn (∅ : Set X) Ψ = ∅ := by
  ext x; simp

/-- Over an empty index type, every point of $C$ is a common fixed point. -/
@[simp]
lemma commonFixedPtsOn_of_isEmpty [IsEmpty ι] (C : Set X) (Ψ : ι → X → Set X) :
    commonFixedPtsOn C Ψ = C := by ext x; simp

end CommonFixedPoints

section RealIntervalGeometry

/-- Every nonempty compact convex subset $K \subseteq \mathbb{R}$ coincides with the closed
interval $[\inf K, \sup K]$ with $\inf K \le \sup K$. -/
theorem isCompact_convex_eq_Icc_real {K : Set ℝ} (hK_ne : K.Nonempty)
    (hK_cpt : IsCompact K) (hK_conv : Convex ℝ K) :
    K = Set.Icc (sInf K) (sSup K) ∧ sInf K ≤ sSup K := by
  refine ⟨eq_Icc_csInf_csSup_of_connected_bdd_closed (hK_conv.isConnected hK_ne)
    hK_cpt.bddBelow hK_cpt.bddAbove hK_cpt.isClosed, ?_⟩
  obtain ⟨x, hx⟩ := hK_ne
  exact (csInf_le hK_cpt.bddBelow hx).trans (le_csSup hK_cpt.bddAbove hx)

/-- Lower bound on the Hausdorff distance between two nonempty closed real intervals $[a, b]$ and
$[c, d]$ by the maximum endpoint discrepancy $\max(|a - c|, |b - d|)$. -/
theorem abs_sub_le_hausdorffDist_Icc {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    max |a - c| |b - d| ≤ Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) := by
  have hleft {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) :
      x₂ - x₁ ≤ Metric.hausdorffDist (Set.Icc x₁ y₁) (Set.Icc x₂ y₂) :=
    ((Metric.le_infDist (Set.nonempty_Icc.mpr h2)).mpr fun y hy ↦ by
      rw [Real.dist_eq, abs_sub_comm]; exact (sub_le_sub_right hy.1 x₁).trans (le_abs_self _)
    ).trans ((Metric.isClosedBounded_Icc_real h1).infDist_le_hausdorffDist_of_mem
      (Metric.isClosedBounded_Icc_real h2) (Set.left_mem_Icc.mpr h1))
  have hright {x₁ y₁ x₂ y₂ : ℝ} (h1 : x₁ ≤ y₁) (h2 : x₂ ≤ y₂) :
      y₁ - y₂ ≤ Metric.hausdorffDist (Set.Icc x₁ y₁) (Set.Icc x₂ y₂) :=
    ((Metric.le_infDist (Set.nonempty_Icc.mpr h2)).mpr fun y hy ↦ by
      rw [Real.dist_eq]; exact (sub_le_sub_left hy.2 y₁).trans (le_abs_self _)
    ).trans ((Metric.isClosedBounded_Icc_real h1).infDist_le_hausdorffDist_of_mem
      (Metric.isClosedBounded_Icc_real h2) (Set.right_mem_Icc.mpr h1))
  exact max_le
    (abs_sub_le_iff.mpr ⟨by rw [Metric.hausdorffDist_comm]; exact hleft hcd hab, hleft hab hcd⟩)
    (abs_sub_le_iff.mpr ⟨hright hab hcd, by rw [Metric.hausdorffDist_comm]; exact hright hcd hab⟩)

private lemma abs_max_sub_max_le (p₁ q₁ p₂ q₂ : ℝ) :
    |max p₁ q₁ - max p₂ q₂| ≤ max |p₁ - p₂| |q₁ - q₂| := by
  have hle (u₁ v₁ u₂ v₂ : ℝ) : max u₁ v₁ - max u₂ v₂ ≤ max |u₁ - u₂| |v₁ - v₂| :=
    sub_le_iff_le_add.mpr (max_le
      (by linarith [le_abs_self (u₁ - u₂), le_max_left u₂ v₂, le_max_left |u₁ - u₂| |v₁ - v₂|])
      (by linarith [le_abs_self (v₁ - v₂), le_max_right u₂ v₂, le_max_right |u₁ - u₂| |v₁ - v₂|]))
  exact abs_sub_le_iff.mpr ⟨hle p₁ q₁ p₂ q₂,
    by rw [abs_sub_comm p₁ p₂, abs_sub_comm q₁ q₂]; exact hle p₂ q₂ p₁ q₁⟩

private lemma abs_min_sub_min_le (p₁ q₁ p₂ q₂ : ℝ) :
    |min p₁ q₁ - min p₂ q₂| ≤ max |p₁ - p₂| |q₁ - q₂| := by
  have hle (u₁ v₁ u₂ v₂ : ℝ) : min u₁ v₁ - min u₂ v₂ ≤ max |u₁ - u₂| |v₁ - v₂| :=
    sub_le_comm.mp (le_min
      (by linarith [le_abs_self (u₁ - u₂), min_le_left u₁ v₁, le_max_left |u₁ - u₂| |v₁ - v₂|])
      (by linarith [le_abs_self (v₁ - v₂), min_le_right u₁ v₁, le_max_right |u₁ - u₂| |v₁ - v₂|]))
  exact abs_sub_le_iff.mpr ⟨hle p₁ q₁ p₂ q₂,
    by rw [abs_sub_comm p₁ p₂, abs_sub_comm q₁ q₂]; exact hle p₂ q₂ p₁ q₁⟩

/-- Uniform $1$-Lipschitz estimate for the interval clamping map `clampIcc` with respect to both
the argument and the interval endpoints:
$|\mathrm{clampIcc}(a_1, b_1, x) - \mathrm{clampIcc}(a_2, b_2, y)| \le
\max(|x - y|, \max(|a_1 - a_2|, |b_1 - b_2|))$. -/
theorem abs_clampIcc_sub_clampIcc_le (a₁ b₁ a₂ b₂ x y : ℝ) :
    |clampIcc a₁ b₁ x - clampIcc a₂ b₂ y| ≤ max |x - y| (max |a₁ - a₂| |b₁ - b₂|) := by
  rw [clampIcc_def, clampIcc_def]
  have h1 := abs_max_sub_max_le a₁ (min x b₁) a₂ (min y b₂)
  have h2 := abs_min_sub_min_le x b₁ y b₂
  exact (h1.trans (max_le (le_max_left _ _) (h2.trans (le_max_right _ _)))).trans_eq
    (max_left_comm _ _ _)

/-- Exact formula for the Hausdorff distance between two nonempty closed intervals in $\mathbb{R}$:
$H([a, b], [c, d]) = \max(|a - c|, |b - d|)$ for $a \le b$ and $c \le d$. -/
theorem hausdorffDist_Icc_eq {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d) :
    Metric.hausdorffDist (Set.Icc a b) (Set.Icc c d) = max |a - c| |b - d| := by
  refine le_antisymm ?_ (abs_sub_le_hausdorffDist_Icc hab hcd)
  refine Metric.hausdorffDist_le_of_mem_dist (le_max_of_le_left (abs_nonneg _)) ?_ ?_
  · intro x hx; refine ⟨clampIcc c d x, clampIcc_mem_Icc hcd x, ?_⟩
    have hclamp := abs_clampIcc_sub_clampIcc_le a b c d x x
    rw [clampIcc_eq_self hx, sub_self, abs_zero,
      max_eq_right (le_max_of_le_left (abs_nonneg _))] at hclamp
    rwa [Real.dist_eq]
  · intro y hy; refine ⟨clampIcc a b y, clampIcc_mem_Icc hab y, ?_⟩
    have hclamp := abs_clampIcc_sub_clampIcc_le c d a b y y
    rw [clampIcc_eq_self hy, sub_self, abs_zero,
      max_eq_right (le_max_of_le_left (abs_nonneg _)), abs_sub_comm c a, abs_sub_comm d b] at hclamp
    rwa [Real.dist_eq]

end RealIntervalGeometry

section MetricProjectionAndFixedPointLocus

private lemma isCompact_of_isClosedBounded_real {s : Set ℝ} (hs : Metric.IsClosedBounded s) :
    IsCompact s :=
  Metric.isCompact_iff_isClosed_bounded.mpr ⟨hs.isClosed, hs.isBounded⟩

/-- Nearest-point metric projection $x \mapsto P_{T(x)}(x)$ for a set-valued mapping
$T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ with closed convex values, given via interval clamping
onto $[\inf T(x), \sup T(x)]$. -/
@[expose]
noncomputable def metricProjSet (T : ℝ → Set ℝ) (x : ℝ) : ℝ :=
  clampIcc (sInf (T x)) (sSup (T x)) x

/-- Definitional unfolding of `metricProjSet`. -/
lemma metricProjSet_def (T : ℝ → Set ℝ) (x : ℝ) :
    metricProjSet T x = clampIcc (sInf (T x)) (sSup (T x)) x := rfl

/-- When $T(x) \subseteq \mathbb{R}$ is nonempty, compact, and convex, `metricProjSet T x` belongs
to $T(x)$. -/
lemma metricProjSet_mem {T : ℝ → Set ℝ} {x : ℝ} (hne : (T x).Nonempty)
    (hcpt : IsCompact (T x)) (hconv : Convex ℝ (T x)) :
    metricProjSet T x ∈ T x := by
  obtain ⟨heq, hle⟩ := isCompact_convex_eq_Icc_real hne hcpt hconv
  rw [heq, metricProjSet_def]
  exact clampIcc_mem_Icc hle x

private lemma metricProjSet_mem_of_isClosedBounded {T : ℝ → Set ℝ} {x : ℝ}
    (hcb : Metric.IsClosedBounded (T x)) (hconv : Convex ℝ (T x)) :
    metricProjSet T x ∈ T x :=
  metricProjSet_mem hcb.nonempty (isCompact_of_isClosedBounded_real hcb) hconv

/-- When $T(x) \subseteq \mathbb{R}$ is nonempty, compact, and convex, $x \in T(x)$ if and only if
`metricProjSet T x = x`. -/
lemma mem_iff_metricProjSet_eq {T : ℝ → Set ℝ} {x : ℝ} (hne : (T x).Nonempty)
    (hcpt : IsCompact (T x)) (hconv : Convex ℝ (T x)) :
    x ∈ T x ↔ metricProjSet T x = x := by
  refine ⟨fun hx ↦ ?_, fun heq ↦ ?_⟩
  · obtain ⟨heq, _⟩ := isCompact_convex_eq_Icc_real hne hcpt hconv
    rw [heq] at hx; rw [metricProjSet_def]; exact clampIcc_eq_self hx
  · have hmem := metricProjSet_mem hne hcpt hconv; rwa [heq] at hmem

private lemma mem_iff_metricProjSet_eq_of_isClosedBounded {T : ℝ → Set ℝ} {x : ℝ}
    (hcb : Metric.IsClosedBounded (T x)) (hconv : Convex ℝ (T x)) :
    x ∈ T x ↔ metricProjSet T x = x :=
  mem_iff_metricProjSet_eq hcb.nonempty (isCompact_of_isClosedBounded_real hcb) hconv

/-- On a subset $C \subseteq \mathbb{R}$, if $T(x)$ is closed-bounded and convex for all $x \in C$,
then `multivaluedFixedPtsOn C T` coincides with `fixedPointsOn C (metricProjSet T)`. -/
lemma multivaluedFixedPtsOn_eq_fixedPointsOn_metricProjSet {C : Set ℝ} {T : ℝ → Set ℝ}
    (hT_cb : ∀ x ∈ C, Metric.IsClosedBounded (T x)) (hT_conv : ∀ x ∈ C, Convex ℝ (T x)) :
    multivaluedFixedPtsOn C T = fixedPointsOn C (metricProjSet T) := by
  ext x; rw [mem_multivaluedFixedPtsOn_iff, mem_fixedPointsOn_iff, Function.IsFixedPt]
  exact ⟨fun ⟨hxC, hxT⟩ ↦ ⟨hxC, (mem_iff_metricProjSet_eq_of_isClosedBounded (hT_cb x hxC)
      (hT_conv x hxC)).mp hxT⟩,
    fun ⟨hxC, hxeq⟩ ↦ ⟨hxC, (mem_iff_metricProjSet_eq_of_isClosedBounded (hT_cb x hxC)
      (hT_conv x hxC)).mpr hxeq⟩⟩

/-- If $T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is Hausdorff nonexpansive on $C$ with convex
values on $C$, then its nearest-point selection `metricProjSet T` is single-valued nonexpansive on
$C$. -/
theorem isNonexpansiveOn_metricProjSet {C : Set ℝ} {T : ℝ → Set ℝ}
    (hT : IsSetValuedNonexpansiveOn C T) (hT_conv : ∀ x ∈ C, Convex ℝ (T x)) :
    IsNonexpansiveOn C (metricProjSet T) := by
  rw [isNonexpansiveOn_iff]
  intro x hx y hy
  obtain ⟨hx_eq, hx_le⟩ := isCompact_convex_eq_Icc_real (hT.nonempty hx)
    (isCompact_of_isClosedBounded_real (hT.isClosedBounded hx)) (hT_conv x hx)
  obtain ⟨hy_eq, hy_le⟩ := isCompact_convex_eq_Icc_real (hT.nonempty hy)
    (isCompact_of_isClosedBounded_real (hT.isClosedBounded hy)) (hT_conv y hy)
  have hH : max |sInf (T x) - sInf (T y)| |sSup (T x) - sSup (T y)| ≤ |x - y| := by
    have hle := abs_sub_le_hausdorffDist_Icc hx_le hy_le
    rw [← hx_eq, ← hy_eq] at hle
    exact hle.trans ((hT.hausdorffDist_le hx hy).trans_eq (Real.dist_eq x y))
  rw [Real.norm_eq_abs, Real.norm_eq_abs, metricProjSet_def, metricProjSet_def]
  exact (abs_clampIcc_sub_clampIcc_le _ _ _ _ x y).trans (max_le le_rfl hH)

/-- For a nonexpansive set-valued mapping $T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ mapping a
nonempty compact convex set $C \subseteq \mathbb{R}$ into $2^C$ with convex values, the fixed-point
locus `multivaluedFixedPtsOn C T` is nonempty, compact, and convex. -/
theorem nonempty_compact_convex_multivaluedFixedPtsOn {C : Set ℝ} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T : ℝ → Set ℝ}
    (hT_sub : ∀ x ∈ C, T x ⊆ C) (hT_nonexp : IsSetValuedNonexpansiveOn C T)
    (hT_conv : ∀ x ∈ C, Convex ℝ (T x)) :
    (multivaluedFixedPtsOn C T).Nonempty ∧
      IsCompact (multivaluedFixedPtsOn C T) ∧
      Convex ℝ (multivaluedFixedPtsOn C T) := by
  have hT_uhc : UpperHemicontinuousOn T C :=
    hT_nonexp.upperHemicontinuousOn_of_mapsTo_isCompact hC_cpt hT_sub
  obtain ⟨hC_eq, hab⟩ := isCompact_convex_eq_Icc_real hC_ne hC_cpt hC_conv
  have hne_pt : (multivaluedFixedPtsOn C T).Nonempty := by
    have haC : sInf C ∈ C := hC_eq.ge (Set.left_mem_Icc.mpr hab)
    have hbC : sSup C ∈ C := hC_eq.ge (Set.right_mem_Icc.mpr hab)
    obtain ⟨ya, hya⟩ := hT_nonexp.nonempty haC
    obtain ⟨yb, hyb⟩ := hT_nonexp.nonempty hbC
    obtain ⟨x, hxab, hxT⟩ := exists_fixedPt_Icc_of_endpoint_inter hab (hC_eq ▸ hT_uhc)
      (fun x hx ↦ hT_nonexp.nonempty (hC_eq.ge hx))
      (fun x hx ↦ isCompact_of_isClosedBounded_real (hT_nonexp.isClosedBounded (hC_eq.ge hx)))
      (fun x hx ↦ hT_conv x (hC_eq.ge hx))
      ⟨ya, hya, hC_eq ▸ hT_sub _ haC hya⟩ ⟨yb, hyb, hC_eq ▸ hT_sub _ hbC hyb⟩
    exact ⟨x, mem_multivaluedFixedPtsOn_iff.mpr ⟨hC_eq.ge hxab, hxT⟩⟩
  have hfix_eq : multivaluedFixedPtsOn C T = fixedPointsOn C (metricProjSet T) :=
    multivaluedFixedPtsOn_eq_fixedPointsOn_metricProjSet
      (fun x hx ↦ hT_nonexp.isClosedBounded hx) hT_conv
  have hf_nonexp : IsNonexpansiveOn C (metricProjSet T) :=
    isNonexpansiveOn_metricProjSet hT_nonexp hT_conv
  have hclosed : IsClosed (multivaluedFixedPtsOn C T) := by
    rw [hfix_eq]; exact hf_nonexp.isClosed_fixedPointsOn hC_cpt.isClosed
  refine ⟨hne_pt, hC_cpt.of_isClosed_subset hclosed (multivaluedFixedPtsOn_subset C T), ?_⟩
  rw [hfix_eq]; exact hf_nonexp.convex_fixedPointsOn hC_conv

end MetricProjectionAndFixedPointLocus

section TwoCommutingNonexpansive

private lemma exists_mem_inter_multivaluedFixedPtsOn_of_nonexpansive {C : Set ℝ}
    (hC_cpt : IsCompact C) {T₁ T₂ : ℝ → Set ℝ}
    (hT₁_sub : ∀ x ∈ C, T₁ x ⊆ C) (hT₂_sub : ∀ x ∈ C, T₂ x ⊆ C)
    (hT₁_nonexp : IsSetValuedNonexpansiveOn C T₁) (hT₂_nonexp : IsSetValuedNonexpansiveOn C T₂)
    (hT₁_conv : ∀ x ∈ C, Convex ℝ (T₁ x)) (hT₂_conv : ∀ x ∈ C, Convex ℝ (T₂ x))
    (hcomm : IsCommutativeOn C T₁ T₂) {x : ℝ} (hx : x ∈ multivaluedFixedPtsOn C T₁) :
    (T₂ x ∩ multivaluedFixedPtsOn C T₁).Nonempty := by
  obtain ⟨hxC, hxT₁⟩ := mem_multivaluedFixedPtsOn_iff.mp hx
  have hT₁_uhc : UpperHemicontinuousOn T₁ C :=
    hT₁_nonexp.upperHemicontinuousOn_of_mapsTo_isCompact hC_cpt hT₁_sub
  have hK_sub : T₂ x ⊆ C := hT₂_sub x hxC
  have hcov : T₂ x ⊆ ⋃ y ∈ T₂ x, T₁ y := by
    intro z hz
    have hz_comp : z ∈ setComp T₂ T₁ x := mem_setComp_iff.mpr ⟨x, hxT₁, hz⟩
    rw [← hcomm.eq_of_mem hxC] at hz_comp
    rcases mem_setComp_iff.mp hz_comp with ⟨y, hyT₂, hzT₁⟩
    exact Set.mem_iUnion₂.mpr ⟨y, hyT₂, hzT₁⟩
  obtain ⟨y, hyT₂, hyT₁⟩ := exists_fixedPt_of_subset_image_real (hT₂_nonexp.nonempty hxC)
    (isCompact_of_isClosedBounded_real (hT₂_nonexp.isClosedBounded hxC)) (hT₂_conv x hxC)
    (hT₁_uhc.mono hK_sub) (fun y hy ↦ hT₁_nonexp.nonempty (hK_sub hy))
    (fun y hy ↦ isCompact_of_isClosedBounded_real (hT₁_nonexp.isClosedBounded (hK_sub hy)))
    (fun y hy ↦ hT₁_conv y (hK_sub hy)) hcov
  exact ⟨y, hyT₂, mem_multivaluedFixedPtsOn_iff.mpr ⟨hK_sub hyT₂, hyT₁⟩⟩

/-- For two commuting nonexpansive set-valued mappings $T_1, T_2 : \mathbb{R} \to
\mathcal{P}(\mathbb{R})$ mapping a nonempty compact convex set $C \subseteq \mathbb{R}$ into $2^C$
with convex values, the common fixed-point locus `multivaluedFixedPtsOn C T₁ ∩
multivaluedFixedPtsOn C T₂` is nonempty, compact, and convex. -/
theorem two_commuting_nonexpansive_fixedPtsOn {C : Set ℝ} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {T₁ T₂ : ℝ → Set ℝ}
    (hT₁_sub : ∀ x ∈ C, T₁ x ⊆ C) (hT₂_sub : ∀ x ∈ C, T₂ x ⊆ C)
    (hT₁_nonexp : IsSetValuedNonexpansiveOn C T₁) (hT₂_nonexp : IsSetValuedNonexpansiveOn C T₂)
    (hT₁_conv : ∀ x ∈ C, Convex ℝ (T₁ x)) (hT₂_conv : ∀ x ∈ C, Convex ℝ (T₂ x))
    (hcomm : IsCommutativeOn C T₁ T₂) :
    (multivaluedFixedPtsOn C T₁ ∩ multivaluedFixedPtsOn C T₂).Nonempty ∧
      IsCompact (multivaluedFixedPtsOn C T₁ ∩ multivaluedFixedPtsOn C T₂) ∧
      Convex ℝ (multivaluedFixedPtsOn C T₁ ∩ multivaluedFixedPtsOn C T₂) := by
  obtain ⟨hF₁_ne, hF₁_cpt, hF₁_conv⟩ := nonempty_compact_convex_multivaluedFixedPtsOn hC_ne
    hC_cpt hC_conv hT₁_sub hT₁_nonexp hT₁_conv
  obtain ⟨_, hF₂_cpt, hF₂_conv⟩ := nonempty_compact_convex_multivaluedFixedPtsOn hC_ne
    hC_cpt hC_conv hT₂_sub hT₂_nonexp hT₂_conv
  let F₁ : Set ℝ := multivaluedFixedPtsOn C T₁
  let G : ℝ → Set ℝ := fun x ↦ T₂ x ∩ F₁
  have hF₁_sub : F₁ ⊆ C := multivaluedFixedPtsOn_subset C T₁
  have hG_uhc : UpperHemicontinuousOn G F₁ :=
    ((hT₂_nonexp.upperHemicontinuousOn_of_mapsTo_isCompact hC_cpt hT₂_sub).mono hF₁_sub).inter
      hF₁_cpt.isClosed
  have hG_ne : ∀ x ∈ F₁, (G x).Nonempty := fun x hx ↦
    exists_mem_inter_multivaluedFixedPtsOn_of_nonexpansive hC_cpt hT₁_sub hT₂_sub
      hT₁_nonexp hT₂_nonexp hT₁_conv hT₂_conv hcomm hx
  obtain ⟨hF₁_eq, hab⟩ := isCompact_convex_eq_Icc_real hF₁_ne hF₁_cpt hF₁_conv
  obtain ⟨ya, hya⟩ := hG_ne (sInf F₁) (hF₁_eq.ge (Set.left_mem_Icc.mpr hab))
  obtain ⟨yb, hyb⟩ := hG_ne (sSup F₁) (hF₁_eq.ge (Set.right_mem_Icc.mpr hab))
  obtain ⟨x, hxab, hxG⟩ := exists_fixedPt_Icc_of_endpoint_inter hab (hF₁_eq ▸ hG_uhc)
    (fun x hx ↦ hG_ne x (hF₁_eq.ge hx))
    (fun x hx ↦ (isCompact_of_isClosedBounded_real
      (hT₂_nonexp.isClosedBounded (hF₁_sub (hF₁_eq.ge hx)))).inter_right hF₁_cpt.isClosed)
    (fun x hx ↦ (hT₂_conv x (hF₁_sub (hF₁_eq.ge hx))).inter hF₁_conv)
    ⟨ya, hya, hF₁_eq ▸ hya.2⟩ ⟨yb, hyb, hF₁_eq ▸ hyb.2⟩
  have hxF₁ : x ∈ F₁ := hF₁_eq.ge hxab
  exact ⟨⟨x, hxF₁, mem_multivaluedFixedPtsOn_iff.mpr ⟨hF₁_sub hxF₁, hxG.1⟩⟩,
    hF₁_cpt.inter hF₂_cpt, hF₁_conv.inter hF₂_conv⟩

end TwoCommutingNonexpansive

section BruckRetractionAndInfiniteFamily

/-- Single-valued Bruck retraction identity on $\mathbb{R}$: if $F \subseteq C$ is nonempty,
compact, and convex, $r = \mathrm{clampIcc}(\inf F, \sup F)$ is the canonical nonexpansive
retraction onto $F$, and $g : \mathbb{R} \to \mathbb{R}$ maps $F$ into $F$, then
`fixedPointsOn C (g ∘ r) = F ∩ fixedPointsOn C g`. -/
theorem fixedPointsOn_comp_clampIcc_eq {C F : Set ℝ} (hFC : F ⊆ C) (hF_ne : F.Nonempty)
    (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F) {g : ℝ → ℝ} (hg_maps : Set.MapsTo g F F) :
    fixedPointsOn C (g ∘ clampIcc (sInf F) (sSup F)) = F ∩ fixedPointsOn C g := by
  obtain ⟨hF_eq, hle⟩ := isCompact_convex_eq_Icc_real hF_ne hF_cpt hF_conv
  ext x
  simp only [mem_fixedPointsOn_iff, Function.IsFixedPt, Function.comp_apply, Set.mem_inter_iff]
  constructor
  · rintro ⟨_, hfix⟩
    have hr_mem : clampIcc (sInf F) (sSup F) x ∈ F := hF_eq.ge (clampIcc_mem_Icc hle x)
    have hxF : x ∈ F := hfix ▸ hg_maps hr_mem
    have hr_eq : clampIcc (sInf F) (sSup F) x = x := clampIcc_eq_self (hF_eq.le hxF)
    rw [hr_eq] at hfix
    exact ⟨hxF, hFC hxF, hfix⟩
  · rintro ⟨hxF, hxC, hfix⟩
    exact ⟨hxC, by rw [clampIcc_eq_self (hF_eq.le hxF), hfix]⟩

/-- Composing a map $g$ nonexpansive on $C \subseteq \mathbb{R}$ with the canonical retraction
`clampIcc (sInf F) (sSup F)` onto a nonempty compact convex subset $F \subseteq C$ yields a
nonexpansive map on $C$. -/
theorem isNonexpansiveOn_comp_clampIcc {C F : Set ℝ} (hFC : F ⊆ C) (hF_ne : F.Nonempty)
    (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F) {g : ℝ → ℝ}
    (hg_nonexp : IsNonexpansiveOn C g) :
    IsNonexpansiveOn C (g ∘ clampIcc (sInf F) (sSup F)) := by
  obtain ⟨hF_eq, hle⟩ := isCompact_convex_eq_Icc_real hF_ne hF_cpt hF_conv
  rw [isNonexpansiveOn_iff]
  intro x _ y _
  refine (hg_nonexp (hFC (hF_eq.ge (clampIcc_mem_Icc hle x)))
    (hFC (hF_eq.ge (clampIcc_mem_Icc hle y)))).trans ?_
  simpa only [Real.norm_eq_abs, ← Real.dist_eq] using
    dist_clampIcc_le (sInf F) (sSup F) x y

/-- Inductive single-valued retraction step on $\mathbb{R}$: if $C \subseteq \mathbb{R}$ is
compact and convex, $F \subseteq C$ is nonempty, compact, and convex, and
$g : \mathbb{R} \to \mathbb{R}$ is nonexpansive on $C$ with $g(F) \subseteq F$, then
$F \cap \mathrm{Fix}_C(g)$ is nonempty, compact, and convex. -/
theorem nonempty_compact_convex_inter_fixedPointsOn {C F : Set ℝ}
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) (hFC : F ⊆ C)
    (hF_ne : F.Nonempty) (hF_cpt : IsCompact F) (hF_conv : Convex ℝ F)
    {g : ℝ → ℝ} (hg_nonexp : IsNonexpansiveOn C g) (hg_maps : Set.MapsTo g F F) :
    (F ∩ fixedPointsOn C g).Nonempty ∧
      IsCompact (F ∩ fixedPointsOn C g) ∧
      Convex ℝ (F ∩ fixedPointsOn C g) := by
  obtain ⟨hF_eq, hle⟩ := isCompact_convex_eq_Icc_real hF_ne hF_cpt hF_conv
  let r : ℝ → ℝ := clampIcc (sInf F) (sSup F)
  have hgr_sub : ∀ x ∈ C, ({(g ∘ r) x} : Set ℝ) ⊆ C := fun x _ y hy ↦ by
    rw [Set.mem_singleton_iff.mp hy, Function.comp_apply]
    exact hFC (hg_maps (hF_eq.ge (clampIcc_mem_Icc hle x)))
  have hres := nonempty_compact_convex_multivaluedFixedPtsOn (hF_ne.mono hFC) hC_cpt hC_conv
    hgr_sub (isSetValuedNonexpansiveOn_singleton_normed_iff.mpr
      (isNonexpansiveOn_comp_clampIcc hFC hF_ne hF_cpt hF_conv hg_nonexp))
    (fun _ _ ↦ convex_singleton _)
  rwa [multivaluedFixedPtsOn_singleton_eq, fixedPointsOn_comp_clampIcc_eq hFC hF_ne hF_cpt hF_conv
    hg_maps] at hres

/-- If $T_1 : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ is single-valued on $C$, nonexpansive on $C$
with convex values into $2^C$, and commutes with $T_2$ on $C$, then `metricProjSet T₁` maps
`multivaluedFixedPtsOn C T₂` into itself. -/
theorem mapsTo_multivaluedFixedPtsOn_metricProjSet {C : Set ℝ} {T₁ T₂ : ℝ → Set ℝ}
    (hT₁_sub : ∀ x ∈ C, T₁ x ⊆ C) (hT₁_nonexp : IsSetValuedNonexpansiveOn C T₁)
    (hT₁_conv : ∀ x ∈ C, Convex ℝ (T₁ x)) (hT₁_single : ∀ x ∈ C, (T₁ x).Subsingleton)
    (hcomm : IsCommutativeOn C T₁ T₂) :
    Set.MapsTo (metricProjSet T₁) (multivaluedFixedPtsOn C T₂) (multivaluedFixedPtsOn C T₂) := by
  intro x hx
  obtain ⟨hxC, hxT₂⟩ := mem_multivaluedFixedPtsOn_iff.mp hx
  have hyT₁ : metricProjSet T₁ x ∈ T₁ x :=
    metricProjSet_mem_of_isClosedBounded (hT₁_nonexp.isClosedBounded hxC) (hT₁_conv x hxC)
  have hy_comp : metricProjSet T₁ x ∈ setComp T₁ T₂ x := mem_setComp_iff.mpr ⟨x, hxT₂, hyT₁⟩
  rw [hcomm.eq_of_mem hxC] at hy_comp
  rcases mem_setComp_iff.mp hy_comp with ⟨z, hzT₁, hyT₂⟩
  rw [hT₁_single x hxC hzT₁ hyT₁] at hyT₂
  exact mem_multivaluedFixedPtsOn_iff.mpr ⟨hT₁_sub x hxC hyT₁, hyT₂⟩

private lemma exists_finset_inter_nonempty_of_two_multi {C : Set ℝ} (hC_ne : C.Nonempty)
    (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C) {ι : Type*} {Ψ : ι → ℝ → Set ℝ}
    (hΨ_sub : ∀ i, ∀ x ∈ C, Ψ i x ⊆ C)
    (hΨ_nonexp : ∀ i, IsSetValuedNonexpansiveOn C (Ψ i))
    (hΨ_conv : ∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x))
    (hΨ_comm : ∀ i j, IsCommutativeOn C (Ψ i) (Ψ j))
    (hΨ_two : ∃ T₁ T₂ : ℝ → Set ℝ, ∀ i : ι,
      (∀ x ∈ C, (Ψ i x).Subsingleton) ∨ (∀ x ∈ C, Ψ i x = T₁ x) ∨ (∀ x ∈ C, Ψ i x = T₂ x))
    (s : Finset ι) :
    (C ∩ ⋂ i ∈ s, multivaluedFixedPtsOn C (Ψ i)).Nonempty := by
  classical
  rcases hΨ_two with ⟨T₁, T₂, hsplit⟩
  let K : ι → Set ℝ := fun i ↦ multivaluedFixedPtsOn C (Ψ i)
  have hK_all : ∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i) := fun i ↦
    nonempty_compact_convex_multivaluedFixedPtsOn hC_ne hC_cpt hC_conv (hΨ_sub i)
      (hΨ_nonexp i) (hΨ_conv i)
  have hK_eq_of : ∀ {i j : ι}, (∀ x ∈ C, Ψ i x = Ψ j x) → K i = K j := by
    intro i j hij; ext x; simp only [K, mem_multivaluedFixedPtsOn_iff]
    exact ⟨fun ⟨hxC, hx⟩ ↦ ⟨hxC, hij x hxC ▸ hx⟩, fun ⟨hxC, hx⟩ ↦ ⟨hxC, (hij x hxC).symm ▸ hx⟩⟩
  let P₁ : Prop := ∃ i₁ : ι, ∀ x ∈ C, Ψ i₁ x = T₁ x
  let P₂ : Prop := ∃ i₂ : ι, ∀ x ∈ C, Ψ i₂ x = T₂ x
  let F₀ : Set ℝ :=
    if h₁ : P₁ then (if h₂ : P₂ then K h₁.choose ∩ K h₂.choose else K h₁.choose)
    else (if h₂ : P₂ then K h₂.choose else C)
  have hF₀_prop : F₀.Nonempty ∧ IsCompact F₀ ∧ Convex ℝ F₀ := by
    dsimp only [F₀]; split_ifs with h₁ h₂ h₂
    · exact two_commuting_nonexpansive_fixedPtsOn hC_ne hC_cpt hC_conv
        (hΨ_sub h₁.choose) (hΨ_sub h₂.choose) (hΨ_nonexp h₁.choose) (hΨ_nonexp h₂.choose)
        (hΨ_conv h₁.choose) (hΨ_conv h₂.choose) (hΨ_comm h₁.choose h₂.choose)
    · exact hK_all h₁.choose
    · exact hK_all h₂.choose
    · exact ⟨hC_ne, hC_cpt, hC_conv⟩
  have hF₀_sub : F₀ ⊆ C := by
    dsimp only [F₀]; split_ifs
    exacts [Set.inter_subset_left.trans (multivaluedFixedPtsOn_subset C _),
      multivaluedFixedPtsOn_subset C _, multivaluedFixedPtsOn_subset C _, Set.Subset.rfl]
  have hF₀_maps : ∀ i : ι, (∀ x ∈ C, (Ψ i x).Subsingleton) →
      Set.MapsTo (metricProjSet (Ψ i)) F₀ F₀ := by
    intro i hi_sv
    have hmap (j : ι) := mapsTo_multivaluedFixedPtsOn_metricProjSet (hΨ_sub i) (hΨ_nonexp i)
      (hΨ_conv i) hi_sv (hΨ_comm i j)
    dsimp only [F₀]; split_ifs with h₁ h₂ h₂
    · exact fun x ⟨hx1, hx2⟩ ↦ ⟨hmap h₁.choose hx1, hmap h₂.choose hx2⟩
    · exact hmap h₁.choose
    · exact hmap h₂.choose
    · exact fun x hx ↦ hΨ_sub i x hx (metricProjSet_mem_of_isClosedBounded
        ((hΨ_nonexp i).isClosedBounded hx) (hΨ_conv i x hx))
  have hF₀_cov : ∀ i : ι, ¬ (∀ x ∈ C, (Ψ i x).Subsingleton) → F₀ ⊆ K i := by
    intro i hi_nsv; rcases hsplit i with hi_sv | hT₁ | hT₂
    · exact absurd hi_sv hi_nsv
    · have h₁ : P₁ := ⟨i, hT₁⟩
      rw [hK_eq_of fun x hx ↦ (hT₁ x hx).trans (h₁.choose_spec x hx).symm]
      by_cases h₂ : P₂ <;> simp only [F₀, h₁, h₂, ↓reduceDIte]
      exacts [Set.inter_subset_left, Set.Subset.rfl]
    · have h₂ : P₂ := ⟨i, hT₂⟩
      rw [hK_eq_of fun x hx ↦ (hT₂ x hx).trans (h₂.choose_spec x hx).symm]
      by_cases h₁ : P₁ <;> simp only [F₀, h₁, h₂, ↓reduceDIte]
      exacts [Set.inter_subset_right, Set.Subset.rfl]
  have hind : ∀ t : Finset ι, (∀ i ∈ t, ∀ x ∈ C, (Ψ i x).Subsingleton) →
      (F₀ ∩ ⋂ i ∈ t, K i).Nonempty ∧ IsCompact (F₀ ∩ ⋂ i ∈ t, K i) ∧
        Convex ℝ (F₀ ∩ ⋂ i ∈ t, K i) := by
    intro t; induction t using Finset.induction_on with
    | empty => intro _; simpa using hF₀_prop
    | @insert i t hi ih =>
      intro hsv
      have hsv_i : ∀ x ∈ C, (Ψ i x).Subsingleton := hsv i (Finset.mem_insert_self i t)
      obtain ⟨hFt_ne, hFt_cpt, hFt_conv⟩ := ih fun j hj ↦ hsv j (Finset.mem_insert_of_mem hj)
      let Ft : Set ℝ := F₀ ∩ ⋂ j ∈ t, K j
      let g : ℝ → ℝ := metricProjSet (Ψ i)
      have hg_maps : Set.MapsTo g Ft Ft := fun x hx ↦
        ⟨hF₀_maps i hsv_i hx.1, Set.mem_iInter₂.mpr fun j hj ↦
          mapsTo_multivaluedFixedPtsOn_metricProjSet (hΨ_sub i) (hΨ_nonexp i) (hΨ_conv i)
            hsv_i (hΨ_comm i j) (Set.mem_iInter₂.mp hx.2 j hj)⟩
      have hstep := nonempty_compact_convex_inter_fixedPointsOn hC_cpt hC_conv
        (Set.inter_subset_left.trans hF₀_sub) hFt_ne hFt_cpt hFt_conv
        (isNonexpansiveOn_metricProjSet (hΨ_nonexp i) (hΨ_conv i)) hg_maps
      have hKi_eq : K i = fixedPointsOn C g :=
        multivaluedFixedPtsOn_eq_fixedPointsOn_metricProjSet
          (fun x hx ↦ (hΨ_nonexp i).isClosedBounded hx) (hΨ_conv i)
      have hinter_eq : F₀ ∩ ⋂ j ∈ insert i t, K j = Ft ∩ fixedPointsOn C g := by
        ext x; simp only [Ft, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_insert, ← hKi_eq]
        exact ⟨fun ⟨hxF₀, hxall⟩ ↦ ⟨⟨hxF₀, fun j hj ↦ hxall j (Or.inr hj)⟩, hxall i (Or.inl rfl)⟩,
          fun ⟨⟨hxF₀, hxt⟩, hxi⟩ ↦ ⟨hxF₀, fun j hj ↦ hj.elim (fun h ↦ h ▸ hxi) (hxt j)⟩⟩
      rwa [hinter_eq]
  let t : Finset ι := s.filter fun i ↦ ∀ x ∈ C, (Ψ i x).Subsingleton
  obtain ⟨⟨x, hxF₀, hxt⟩, -, -⟩ := hind t fun i hi ↦ (Finset.mem_filter.mp hi).2
  refine ⟨x, hF₀_sub hxF₀, Set.mem_iInter₂.mpr fun i his ↦ ?_⟩
  by_cases hi_sv : ∀ y ∈ C, (Ψ i y).Subsingleton
  · exact Set.mem_iInter₂.mp hxt i (Finset.mem_filter.mpr ⟨his, hi_sv⟩)
  · exact hF₀_cov i hi_sv hxF₀

/-- Main common fixed-point and nonexpansive-retract theorem on $\mathbb{R}$: if
$C \subseteq \mathbb{R}$ is nonempty, compact, and convex, and $\Psi$ is a family of pairwise
commutative nonexpansive set-valued mappings from $C$ into $2^C$ with convex values in which at
most two mappings fail to be single-valued on $C$, then the common fixed-point locus
`commonFixedPtsOn C Ψ` is a nonempty, convex, nonexpansive retract of $C$. -/
theorem exists_common_fixedPt_nonexpansiveRetract
    {C : Set ℝ} (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    {ι : Type*} {Ψ : ι → ℝ → Set ℝ}
    (hΨ_sub : ∀ i, ∀ x ∈ C, Ψ i x ⊆ C)
    (hΨ_nonexp : ∀ i, IsSetValuedNonexpansiveOn C (Ψ i))
    (hΨ_conv : ∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x))
    (hΨ_comm : ∀ i j, IsCommutativeOn C (Ψ i) (Ψ j))
    (hΨ_two : ∃ T₁ T₂ : ℝ → Set ℝ, ∀ i : ι,
      (∀ x ∈ C, (Ψ i x).Subsingleton) ∨ (∀ x ∈ C, Ψ i x = T₁ x) ∨ (∀ x ∈ C, Ψ i x = T₂ x)) :
    (commonFixedPtsOn C Ψ).Nonempty ∧
      Convex ℝ (commonFixedPtsOn C Ψ) ∧
      IsNonexpansiveRetractOf (commonFixedPtsOn C Ψ) C := by
  let K : ι → Set ℝ := fun i ↦ multivaluedFixedPtsOn C (Ψ i)
  have hK_prop : ∀ i, (K i).Nonempty ∧ IsCompact (K i) ∧ Convex ℝ (K i) := fun i ↦
    nonempty_compact_convex_multivaluedFixedPtsOn hC_ne hC_cpt hC_conv (hΨ_sub i)
      (hΨ_nonexp i) (hΨ_conv i)
  have hK_closed : ∀ i, IsClosed (K i) := fun i ↦ (hK_prop i).2.1.isClosed
  have hne : (commonFixedPtsOn C Ψ).Nonempty := by
    rw [commonFixedPtsOn_eq_inter_iInter]; by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    obtain ⟨s, hs_disj⟩ := hC_cpt.elim_finite_subfamily_closed K hK_closed
      (Set.disjoint_iff_inter_eq_empty.mpr h_empty)
    obtain ⟨x, hx⟩ := exists_finset_inter_nonempty_of_two_multi hC_ne hC_cpt hC_conv hΨ_sub
      hΨ_nonexp hΨ_conv hΨ_comm hΨ_two s
    exact Set.disjoint_left.mp hs_disj hx.1 hx.2
  have hcpt : IsCompact (commonFixedPtsOn C Ψ) := hC_cpt.of_isClosed_subset
    (by rw [commonFixedPtsOn_eq_inter_iInter]
        exact hC_cpt.isClosed.inter (isClosed_iInter hK_closed))
    (commonFixedPtsOn_subset C Ψ)
  have hconv : Convex ℝ (commonFixedPtsOn C Ψ) := by
    rw [commonFixedPtsOn_eq_inter_iInter]
    exact hC_conv.inter (convex_iInter fun i ↦ (hK_prop i).2.2)
  obtain ⟨h_eq, hle⟩ := isCompact_convex_eq_Icc_real hne hcpt hconv
  refine ⟨hne, hconv, ?_⟩
  rw [h_eq]; exact isNonexpansiveRetractOf_Icc hle (h_eq ▸ commonFixedPtsOn_subset C Ψ)

/-- Corollary of `exists_common_fixedPt_nonexpansiveRetract` taking explicit nonemptiness,
closedness, and Hausdorff nonexpansivity hypotheses without pre-packaging
`IsSetValuedNonexpansiveOn`. -/
theorem exists_common_fixedPt_nonexpansiveRetract_of_isClosed_nonempty
    {C : Set ℝ} (hC_ne : C.Nonempty) (hC_cpt : IsCompact C) (hC_conv : Convex ℝ C)
    {ι : Type*} {Ψ : ι → ℝ → Set ℝ}
    (hΨ_sub : ∀ i, ∀ x ∈ C, Ψ i x ⊆ C)
    (hΨ_ne : ∀ i, ∀ x ∈ C, (Ψ i x).Nonempty)
    (hΨ_closed : ∀ i, ∀ x ∈ C, IsClosed (Ψ i x))
    (hΨ_conv : ∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x))
    (hΨ_dist : ∀ i, ∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffDist (Ψ i x) (Ψ i y) ≤ dist x y)
    (hΨ_comm : ∀ i j, IsCommutativeOn C (Ψ i) (Ψ j))
    (hΨ_two : ∃ T₁ T₂ : ℝ → Set ℝ, ∀ i : ι,
      (∀ x ∈ C, (Ψ i x).Subsingleton) ∨ (∀ x ∈ C, Ψ i x = T₁ x) ∨ (∀ x ∈ C, Ψ i x = T₂ x)) :
    (commonFixedPtsOn C Ψ).Nonempty ∧
      Convex ℝ (commonFixedPtsOn C Ψ) ∧
      IsNonexpansiveRetractOf (commonFixedPtsOn C Ψ) C :=
  exists_common_fixedPt_nonexpansiveRetract hC_ne hC_cpt hC_conv hΨ_sub
    (fun i ↦ isSetValuedNonexpansiveOn_iff.mpr
      ⟨fun x hx ↦ Metric.isClosedBounded_iff.mpr
        ⟨hΨ_ne i x hx, hΨ_closed i x hx, hC_cpt.isBounded.subset (hΨ_sub i x hx)⟩,
        hΨ_dist i⟩)
    hΨ_conv hΨ_comm hΨ_two

end BruckRetractionAndInfiniteFamily

section WitnessesAndSharpness

private lemma clampIcc_zero_one_comp_clampIcc {a b : ℝ} (ha : a ≤ 0) (hb : 1 ≤ b) (x : ℝ) :
    clampIcc 0 1 (clampIcc a b x) = clampIcc 0 1 x := by
  rw [clampIcc_def, clampIcc_def, clampIcc_def]
  rcases le_total x 0 with hx0 | hx0
  · have h1 : min x b = x := min_eq_left (hx0.trans (zero_le_one.trans hb))
    have h2 : max a x ≤ 0 := max_le ha hx0
    rw [h1, min_eq_left (h2.trans zero_le_one), max_eq_left h2,
      min_eq_left (hx0.trans zero_le_one), max_eq_left hx0]
  · rcases le_total x 1 with hx1 | hx1
    · rw [min_eq_left (hx1.trans hb), max_eq_right (ha.trans hx0)]
    · have h1 : 1 ≤ max a (min x b) := le_max_of_le_right (le_min hx1 hb)
      rw [min_eq_right h1, max_eq_right zero_le_one, min_eq_right hx1, max_eq_right zero_le_one]

private lemma clampIcc_comm_of_nested {a₁ b₁ a₂ b₂ : ℝ} (ha : a₁ ≤ a₂) (hab : a₂ ≤ b₂)
    (hb : b₂ ≤ b₁) (x : ℝ) :
    clampIcc a₁ b₁ (clampIcc a₂ b₂ x) = clampIcc a₂ b₂ (clampIcc a₁ b₁ x) := by
  have hlhs : clampIcc a₁ b₁ (clampIcc a₂ b₂ x) = clampIcc a₂ b₂ x :=
    clampIcc_eq_self ⟨ha.trans (clampIcc_mem_Icc hab x).1, (clampIcc_mem_Icc hab x).2.trans hb⟩
  rw [hlhs, clampIcc_def, clampIcc_def, clampIcc_def]
  rcases le_total x a₂ with hxa | hxa
  · have h2 : max a₁ x ≤ a₂ := max_le ha hxa
    rw [min_eq_left (hxa.trans (hab.trans hb)), min_eq_left (h2.trans hab), max_eq_left h2,
      min_eq_left (hxa.trans hab), max_eq_left hxa]
  · rcases le_total x b₂ with hxb | hxb
    · rw [min_eq_left (hxb.trans hb), max_eq_right (ha.trans hxa)]
    · have h1 : b₂ ≤ max a₁ (min x b₁) := le_max_of_le_right (le_min hxb hb)
      rw [min_eq_right h1, max_eq_right hab, min_eq_right hxb, max_eq_right hab]

private lemma setComp_witness_Icc_eq {k₁ c₁ d₁ k₂ c₂ d₂ : ℝ}
    (hk₁ : 0 < k₁) (hc₁ : c₁ ≤ d₁) (hc₂ : c₂ ≤ d₂)
    (hsub : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      Set.Icc (k₂ * u + c₂) (k₂ * u + d₂) ⊆ Set.Icc 0 1)
    (hlo : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      k₁ * (k₂ * u + c₂) + c₁ = k₁ * k₂ * u + 5 / 24)
    (hhi : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      k₁ * (k₂ * u + d₂) + d₁ = k₁ * k₂ * u + 5 / 8)
    (x : ℝ) :
    setComp (fun y ↦ Set.Icc (k₁ * clampIcc 0 1 y + c₁) (k₁ * clampIcc 0 1 y + d₁))
      (fun y ↦ Set.Icc (k₂ * clampIcc 0 1 y + c₂) (k₂ * clampIcc 0 1 y + d₂)) x =
      Set.Icc (k₁ * k₂ * clampIcc 0 1 x + 5 / 24) (k₁ * k₂ * clampIcc 0 1 x + 5 / 8) := by
  let u : ℝ := clampIcc 0 1 x
  have hu : u ∈ Set.Icc 0 1 := clampIcc_mem_Icc zero_le_one x
  have hlo' := hlo u hu
  have hhi' := hhi u hu
  ext z; simp only [mem_setComp_iff, Set.mem_Icc]; constructor
  · rintro ⟨y, hy, hz1, hz2⟩
    rw [clampIcc_eq_self (hsub u hu hy)] at hz1 hz2
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  · rintro ⟨hz1, hz2⟩
    let y : ℝ := max (k₂ * u + c₂) ((z - d₁) / k₁)
    have hmul_hi : k₁ * (k₂ * u + d₂) = k₁ * k₂ * u + 5 / 8 - d₁ := by linarith
    have hy_lo : k₂ * u + c₂ ≤ y := le_max_left _ _
    have hy_hi : y ≤ k₂ * u + d₂ :=
      max_le (by linarith) ((div_le_iff₀ hk₁).mpr (by linarith))
    refine ⟨y, ⟨hy_lo, hy_hi⟩, ?_⟩
    rw [clampIcc_eq_self (hsub u hu ⟨hy_lo, hy_hi⟩)]
    have hy_ge : z - d₁ ≤ k₁ * y := by
      have := (div_le_iff₀ hk₁).mp (le_max_right (k₂ * u + c₂) ((z - d₁) / k₁))
      linarith
    refine ⟨?_, by linarith⟩
    rcases le_total ((z - d₁) / k₁) (k₂ * u + c₂) with hle | hle
    · rw [show y = k₂ * u + c₂ from max_eq_left hle]; linarith
    · rw [show y = (z - d₁) / k₁ from max_eq_right hle, mul_div_cancel₀ _ hk₁.ne']; linarith

private lemma witness_interval_nonexp (C : Set ℝ) (c₁ c₂ k : ℝ) (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hc : c₁ ≤ c₂) :
    IsSetValuedNonexpansiveOn C
      (fun x ↦ Set.Icc (k * clampIcc 0 1 x + c₁) (k * clampIcc 0 1 x + c₂)) := by
  refine isSetValuedNonexpansiveOn_iff.mpr
    ⟨fun x _ ↦ Metric.isClosedBounded_Icc_real (by linarith), fun x _ y _ ↦ ?_⟩
  rw [hausdorffDist_Icc_eq (by linarith) (by linarith)]
  have hdiff (c : ℝ) : |k * clampIcc 0 1 x + c - (k * clampIcc 0 1 y + c)| =
      k * |clampIcc 0 1 x - clampIcc 0 1 y| := by
    rw [show k * clampIcc 0 1 x + c - (k * clampIcc 0 1 y + c) =
      k * (clampIcc 0 1 x - clampIcc 0 1 y) by ring, abs_mul, abs_of_nonneg hk0]
  rw [hdiff c₁, hdiff c₂, max_self]
  exact (mul_le_of_le_one_left (abs_nonneg _) hk1).trans
    (by simpa only [Real.dist_eq] using dist_clampIcc_le 0 1 x y)

private lemma isCommutativeOn_clamp01_fn {C : Set ℝ} {T : ℝ → Set ℝ} {f : ℝ → ℝ}
    (hT_01 : ∀ x : ℝ, T x ⊆ Set.Icc 0 1) (hf_01 : ∀ y ∈ Set.Icc (0 : ℝ) 1, f y = y)
    (hT_comp : ∀ x : ℝ, T (f x) = T x) :
    IsCommutativeOn C T (fun x ↦ {f x}) := by
  intro x _
  rw [setComp_singleton_right, setComp_singleton_left, hT_comp x]
  ext y; simp only [Set.mem_image]
  exact ⟨fun hy ↦ ⟨y, hy, hf_01 y (hT_01 x hy)⟩,
    by rintro ⟨z, hz, rfl⟩; rwa [hf_01 z (hT_01 x hz)]⟩

private lemma witness_fn_bounds (n : ℕ) :
    (-1 : ℝ) ≤ -1 / ((n : ℝ) + 1) ∧ -1 / ((n : ℝ) + 1) ≤ 0 ∧
      (1 : ℝ) ≤ 1 + 1 / ((n : ℝ) + 1) ∧ 1 + 1 / ((n : ℝ) + 1) ≤ 2 := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hle1 : 1 / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ hn1 (by positivity)
  have hge0 : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have hneg : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := by ring
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- Intended-domain infinite-family witness for `exists_common_fixedPt_nonexpansiveRetract`: on
$C = [-1, 2]$ indexed by $\mathrm{Bool} \oplus \mathbb{N}$, two genuinely multivalued interval
mappings and infinitely many single-valued clamping mappings satisfy all hypotheses jointly, with
common fixed-point locus $[1 / 4, 3 / 4]$. -/
theorem witness_infinite_common_fixedPt_nonexpansiveRetract :
    let C : Set ℝ := Set.Icc (-1 : ℝ) 2
    let Ψ : Bool ⊕ ℕ → ℝ → Set ℝ := fun i ↦ match i with
      | Sum.inl false => fun x ↦ Set.Icc (clampIcc 0 1 x / 2 + 1 / 8) (clampIcc 0 1 x / 2 + 3 / 8)
      | Sum.inl true => fun x ↦ Set.Icc (clampIcc 0 1 x / 3 + 1 / 6) (clampIcc 0 1 x / 3 + 1 / 2)
      | Sum.inr n => fun x ↦ {clampIcc (-1 / ((n : ℝ) + 1)) (1 + 1 / ((n : ℝ) + 1)) x}
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ i, ∀ x ∈ C, Ψ i x ⊆ C) ∧ (∀ i, IsSetValuedNonexpansiveOn C (Ψ i)) ∧
      (∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x)) ∧ (∀ i j, IsCommutativeOn C (Ψ i) (Ψ j)) ∧
      (∃ T₁ T₂ : ℝ → Set ℝ, ∀ i, (∀ x ∈ C, (Ψ i x).Subsingleton) ∨
        (∀ x ∈ C, Ψ i x = T₁ x) ∨ (∀ x ∈ C, Ψ i x = T₂ x)) ∧
      (¬ (Ψ (Sum.inl false) 0).Subsingleton ∧ ¬ (Ψ (Sum.inl true) 0).Subsingleton) ∧
      commonFixedPtsOn C Ψ = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
  let C : Set ℝ := Set.Icc (-1 : ℝ) 2
  let T₁ : ℝ → Set ℝ := fun x ↦ Set.Icc (clampIcc 0 1 x / 2 + 1 / 8) (clampIcc 0 1 x / 2 + 3 / 8)
  let T₂ : ℝ → Set ℝ := fun x ↦ Set.Icc (clampIcc 0 1 x / 3 + 1 / 6) (clampIcc 0 1 x / 3 + 1 / 2)
  let fn : ℕ → ℝ → ℝ := fun n x ↦ clampIcc (-1 / ((n : ℝ) + 1)) (1 + 1 / ((n : ℝ) + 1)) x
  let Ψ : Bool ⊕ ℕ → ℝ → Set ℝ := fun i ↦ match i with
    | Sum.inl false => T₁
    | Sum.inl true => T₂
    | Sum.inr n => fun x ↦ {fn n x}
  have hT₁_01 : ∀ x : ℝ, T₁ x ⊆ Set.Icc (0 : ℝ) 1 := fun x _ hy ↦
    ⟨by linarith [hy.1, (clampIcc_mem_Icc zero_le_one x).1],
      by linarith [hy.2, (clampIcc_mem_Icc zero_le_one x).2]⟩
  have hT₂_01 : ∀ x : ℝ, T₂ x ⊆ Set.Icc (0 : ℝ) 1 := fun x _ hy ↦
    ⟨by linarith [hy.1, (clampIcc_mem_Icc zero_le_one x).1],
      by linarith [hy.2, (clampIcc_mem_Icc zero_le_one x).2]⟩
  have h01_C : Set.Icc (0 : ℝ) 1 ⊆ C := fun _ hy ↦ ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hfn_01 : ∀ n : ℕ, ∀ y ∈ Set.Icc (0 : ℝ) 1, fn n y = y := fun n y hy ↦ by
    obtain ⟨_, h0, h1, _⟩ := witness_fn_bounds n
    exact clampIcc_eq_self ⟨h0.trans hy.1, hy.2.trans h1⟩
  have hfn_01_comp : ∀ n : ℕ, ∀ x : ℝ, clampIcc 0 1 (fn n x) = clampIcc 0 1 x := fun n x ↦ by
    obtain ⟨_, h0, h1, _⟩ := witness_fn_bounds n
    exact clampIcc_zero_one_comp_clampIcc h0 h1 x
  have hsub : ∀ i, ∀ x ∈ C, Ψ i x ⊆ C := by
    rintro ((_ | _) | n) x _
    · exact (hT₁_01 x).trans h01_C
    · exact (hT₂_01 x).trans h01_C
    · intro y hy; rw [Set.mem_singleton_iff.mp hy]
      obtain ⟨hm1, h0, h1, h2⟩ := witness_fn_bounds n
      have hmem := clampIcc_mem_Icc (h0.trans (zero_le_one.trans h1)) x
      exact ⟨hm1.trans hmem.1, hmem.2.trans h2⟩
  have hT₁_mul : T₁ = fun x ↦ Set.Icc ((1 / 2 : ℝ) * clampIcc 0 1 x + 1 / 8)
      ((1 / 2 : ℝ) * clampIcc 0 1 x + 3 / 8) := by funext x; simp only [T₁]; ring_nf
  have hT₂_mul : T₂ = fun x ↦ Set.Icc ((1 / 3 : ℝ) * clampIcc 0 1 x + 1 / 6)
      ((1 / 3 : ℝ) * clampIcc 0 1 x + 1 / 2) := by funext x; simp only [T₂]; ring_nf
  have hnonexp : ∀ i, IsSetValuedNonexpansiveOn C (Ψ i) := by
    rintro ((_ | _) | n)
    · change IsSetValuedNonexpansiveOn C T₁; rw [hT₁_mul]
      exact witness_interval_nonexp C (1 / 8) (3 / 8) (1 / 2) (by norm_num) (by norm_num)
        (by norm_num)
    · change IsSetValuedNonexpansiveOn C T₂; rw [hT₂_mul]
      exact witness_interval_nonexp C (1 / 6) (1 / 2) (1 / 3) (by norm_num) (by norm_num)
        (by norm_num)
    · exact isSetValuedNonexpansiveOn_singleton_iff.mpr fun x _ y _ ↦ dist_clampIcc_le _ _ x y
  have hconv : ∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x) := by
    rintro ((_ | _) | n) x _; exacts [convex_Icc _ _, convex_Icc _ _, convex_singleton _]
  have hcomm_T₁_T₂ : ∀ x : ℝ, setComp T₁ T₂ x = setComp T₂ T₁ x := fun x ↦ by
    rw [hT₁_mul, hT₂_mul,
      setComp_witness_Icc_eq (by norm_num) (by norm_num) (by norm_num)
        (fun u hu z hz ↦ ⟨by linarith [hu.1, hz.1], by linarith [hu.2, hz.2]⟩)
        (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) x,
      setComp_witness_Icc_eq (by norm_num) (by norm_num) (by norm_num)
        (fun u hu z hz ↦ ⟨by linarith [hu.1, hz.1], by linarith [hu.2, hz.2]⟩)
        (fun _ _ ↦ by ring) (fun _ _ ↦ by ring) x]; ring_nf
  have hcomm_T₁_fn : ∀ n : ℕ, IsCommutativeOn C T₁ (fun x ↦ {fn n x}) := fun n ↦
    isCommutativeOn_clamp01_fn hT₁_01 (hfn_01 n) fun x ↦ by simp only [T₁, hfn_01_comp n x]
  have hcomm_T₂_fn : ∀ n : ℕ, IsCommutativeOn C T₂ (fun x ↦ {fn n x}) := fun n ↦
    isCommutativeOn_clamp01_fn hT₂_01 (hfn_01 n) fun x ↦ by simp only [T₂, hfn_01_comp n x]
  have hcomm_fn : ∀ n m : ℕ, n ≤ m → ∀ x : ℝ, fn n (fn m x) = fn m (fn n x) := fun n m hnm x ↦ by
    have hdiv : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    have hneg_n : -1 / ((n : ℝ) + 1) = -(1 / ((n : ℝ) + 1)) := by ring
    have hneg_m : -1 / ((m : ℝ) + 1) = -(1 / ((m : ℝ) + 1)) := by ring
    obtain ⟨_, hm0, hm1, _⟩ := witness_fn_bounds m
    exact clampIcc_comm_of_nested (by linarith) (hm0.trans (zero_le_one.trans hm1)) (by linarith) x
  have hcomm : ∀ i j, IsCommutativeOn C (Ψ i) (Ψ j) := by
    rintro ((_ | _) | n) ((_ | _) | m)
    exacts [fun _ _ ↦ rfl, fun x _ ↦ hcomm_T₁_T₂ x, hcomm_T₁_fn m,
      fun x _ ↦ (hcomm_T₁_T₂ x).symm, fun _ _ ↦ rfl, hcomm_T₂_fn m,
      (hcomm_T₁_fn n).symm, (hcomm_T₂_fn n).symm,
      isCommutativeOn_singleton_iff.mpr fun x _ ↦
        (le_total n m).elim (fun h ↦ hcomm_fn n m h x) (fun h ↦ (hcomm_fn m n h x).symm)]
  have htwo : ∃ A B : ℝ → Set ℝ, ∀ i, (∀ x ∈ C, (Ψ i x).Subsingleton) ∨
      (∀ x ∈ C, Ψ i x = A x) ∨ (∀ x ∈ C, Ψ i x = B x) := by
    refine ⟨T₁, T₂, ?_⟩; rintro ((_ | _) | n)
    exacts [Or.inr (Or.inl fun _ _ ↦ rfl), Or.inr (Or.inr fun _ _ ↦ rfl),
      Or.inl fun _ _ ↦ Set.subsingleton_singleton]
  have h0c : clampIcc (0 : ℝ) 1 0 = 0 := clampIcc_eq_self ⟨le_rfl, zero_le_one⟩
  have hnsv : ¬ (Ψ (Sum.inl false) 0).Subsingleton ∧ ¬ (Ψ (Sum.inl true) 0).Subsingleton := by
    refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
    · have heq := hs (show (1 / 8 : ℝ) ∈ T₁ 0 by simp [T₁, h0c]; norm_num)
        (show (3 / 8 : ℝ) ∈ T₁ 0 by simp [T₁, h0c]; norm_num); norm_num at heq
    · have heq := hs (show (1 / 6 : ℝ) ∈ T₂ 0 by simp [T₂, h0c]; norm_num)
        (show (1 / 2 : ℝ) ∈ T₂ 0 by simp [T₂, h0c]; norm_num); norm_num at heq
  have hfix : commonFixedPtsOn C Ψ = Set.Icc (1 / 4 : ℝ) (3 / 4) := by
    ext x; rw [mem_commonFixedPtsOn_iff]; constructor
    · rintro ⟨_, hx⟩; have hxT₁ : x ∈ T₁ x := hx (Sum.inl false)
      rw [Set.mem_Icc, clampIcc_eq_self (hT₁_01 x hxT₁)] at hxT₁
      exact ⟨by linarith [hxT₁.1], by linarith [hxT₁.2]⟩
    · intro hx; have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
      refine ⟨h01_C hx01, ?_⟩; rintro ((_ | _) | n)
      · change x ∈ T₁ x; rw [Set.mem_Icc, clampIcc_eq_self hx01]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · change x ∈ T₂ x; rw [Set.mem_Icc, clampIcc_eq_self hx01]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      · change x ∈ ({fn n x} : Set ℝ); rw [Set.mem_singleton_iff, hfn_01 n x hx01]
  exact ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc (-1) 2, hsub, hnonexp, hconv, hcomm, htwo,
    hnsv, hfix⟩

/-- Sharpness counterexample for nonexpansiveness: on $[0, 1] \subseteq \mathbb{R}$, the step
mapping $T(x) = \{1\}$ for $x \le 1 / 2$ and $T(x) = \{0\}$ for $x > 1 / 2$ maps $[0, 1]$ into
$2^{[0, 1]}$ with nonempty closed convex values and commutes with itself, yet is not set-valued
nonexpansive and has no fixed point in $[0, 1]$. -/
theorem not_commonFixedPt_without_nonexpansive :
    let C : Set ℝ := Set.Icc (0 : ℝ) 1
    let T : ℝ → Set ℝ := fun x ↦ if x ≤ 1 / 2 then {1} else {0}
    let Ψ : Unit → ℝ → Set ℝ := fun _ ↦ T
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ i, ∀ x ∈ C, Ψ i x ⊆ C) ∧ (∀ i, ∀ x ∈ C, (Ψ i x).Nonempty) ∧
      (∀ i, ∀ x ∈ C, IsClosed (Ψ i x)) ∧ (∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x)) ∧
      (∀ i j, IsCommutativeOn C (Ψ i) (Ψ j)) ∧
      (∃ T₁ T₂ : ℝ → Set ℝ, ∀ i, (∀ x ∈ C, (Ψ i x).Subsingleton) ∨
        (∀ x ∈ C, Ψ i x = T₁ x) ∨ (∀ x ∈ C, Ψ i x = T₂ x)) ∧
      ¬ IsSetValuedNonexpansiveOn C T ∧ commonFixedPtsOn C Ψ = ∅ := by
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  let T : ℝ → Set ℝ := fun x ↦ if x ≤ 1 / 2 then {1} else {0}
  let Ψ : Unit → ℝ → Set ℝ := fun _ ↦ T
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, fun _ _ _ _ ↦ rfl, ?_,
    ?_, ?_⟩
  · intro _ x _ y hy; dsimp only [Ψ, T] at hy
    split_ifs at hy <;> rw [Set.mem_singleton_iff.mp hy] <;> norm_num
  · intro _ x _; dsimp only [Ψ, T]; split_ifs <;> exact Set.singleton_nonempty _
  · intro _ x _; dsimp only [Ψ, T]; split_ifs <;> exact isClosed_singleton
  · intro _ x _; dsimp only [Ψ, T]; split_ifs <;> exact convex_singleton _
  · refine ⟨T, T, fun _ ↦ Or.inl fun x _ ↦ ?_⟩
    dsimp only [Ψ, T]; split_ifs <;> exact Set.subsingleton_singleton
  · intro hnonexp
    have hH := hnonexp.hausdorffDist_le (x := (1 / 2 : ℝ)) (by norm_num)
      (y := (3 / 4 : ℝ)) (by norm_num)
    simp only [show (1 / 2 : ℝ) ≤ 1 / 2 by norm_num, ↓reduceIte,
      show ¬ ((3 / 4 : ℝ) ≤ 1 / 2) by norm_num, Metric.hausdorffDist_singleton] at hH
    norm_num [Real.dist_eq] at hH
  · ext x; simp only [mem_commonFixedPtsOn_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ hx; have hxT : x ∈ T x := hx (); dsimp only [T] at hxT
    split_ifs at hxT <;> [rw [Set.mem_singleton_iff] at hxT; rw [Set.mem_singleton_iff] at hxT] <;>
      linarith

/-- Sharpness counterexample for convex values: on $[0, 1] \subseteq \mathbb{R}$,
$T_1(x) = \{(1 - x) / 2, 1 - x / 2\}$ and $T_2(x) = \{1 - x\}$ commute on $[0, 1]$ and are
set-valued nonexpansive maps into $2^{[0, 1]}$ with nonempty compact values, yet $T_1(0)$ fails
convexity and their common fixed-point locus is empty. -/
theorem not_commonFixedPt_without_convex_values :
    let C : Set ℝ := Set.Icc (0 : ℝ) 1
    let T₁ : ℝ → Set ℝ := fun x ↦ {(1 - x) / 2, 1 - x / 2}
    let T₂ : ℝ → Set ℝ := fun x ↦ {1 - x}
    let Ψ : Bool → ℝ → Set ℝ := fun b ↦ if b then T₂ else T₁
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ i, ∀ x ∈ C, Ψ i x ⊆ C) ∧ (∀ i, IsSetValuedNonexpansiveOn C (Ψ i)) ∧
      (∀ i, ∀ x ∈ C, IsCompact (Ψ i x)) ∧ (∀ i j, IsCommutativeOn C (Ψ i) (Ψ j)) ∧
      (∃ A B : ℝ → Set ℝ, ∀ i, (∀ x ∈ C, (Ψ i x).Subsingleton) ∨
        (∀ x ∈ C, Ψ i x = A x) ∨ (∀ x ∈ C, Ψ i x = B x)) ∧
      ¬ Convex ℝ (T₁ 0) ∧ commonFixedPtsOn C Ψ = ∅ := by
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  let T₁ : ℝ → Set ℝ := fun x ↦ {(1 - x) / 2, 1 - x / 2}
  let T₂ : ℝ → Set ℝ := fun x ↦ {1 - x}
  let Ψ : Bool → ℝ → Set ℝ := fun b ↦ if b then T₂ else T₁
  have hT₁_cpt : ∀ x : ℝ, IsCompact (T₁ x) := fun x ↦ (Set.finite_singleton _ |>.insert _).isCompact
  have hhalf (a b : ℝ) : dist ((1 - a) / 2) ((1 - b) / 2) ≤ dist a b := by
    rw [Real.dist_eq, Real.dist_eq, show (1 - a) / 2 - (1 - b) / 2 = -(a - b) / 2 by ring,
      abs_div, abs_neg, abs_two]; linarith [abs_nonneg (a - b)]
  have hhalf2 (a b : ℝ) : dist (1 - a / 2) (1 - b / 2) ≤ dist a b := by
    rw [Real.dist_eq, Real.dist_eq, show (1 - a / 2) - (1 - b / 2) = -(a - b) / 2 by ring,
      abs_div, abs_neg, abs_two]; linarith [abs_nonneg (a - b)]
  have hT₁_nonexp : IsSetValuedNonexpansiveOn C T₁ := by
    refine isSetValuedNonexpansiveOn_iff.mpr
      ⟨fun x _ ↦ (hT₁_cpt x).isClosedBounded ⟨(1 - x) / 2, Set.mem_insert _ _⟩,
        fun x _ y _ ↦ Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_⟩
    · rintro u (rfl | hu)
      · exact ⟨(1 - y) / 2, Set.mem_insert _ _, hhalf x y⟩
      · rw [Set.mem_singleton_iff.mp hu]; exact ⟨1 - y / 2, Set.mem_insert_of_mem _ rfl, hhalf2 x y⟩
    · rintro v (rfl | hv)
      · exact ⟨(1 - x) / 2, Set.mem_insert _ _, (hhalf y x).trans_eq (dist_comm y x)⟩
      · rw [Set.mem_singleton_iff.mp hv]
        exact ⟨1 - x / 2, Set.mem_insert_of_mem _ rfl, (hhalf2 y x).trans_eq (dist_comm y x)⟩
  have hcomm_12 : IsCommutativeOn C T₁ T₂ := by
    intro x _; ext z
    simp only [mem_setComp_iff, Set.mem_insert_iff, Set.mem_singleton_iff, T₁, T₂]
    exact ⟨by rintro ⟨y, rfl, rfl | rfl⟩; exacts [⟨1 - x / 2, Or.inr rfl, by ring⟩,
        ⟨(1 - x) / 2, Or.inl rfl, by ring⟩],
      by rintro ⟨y, rfl | rfl, rfl⟩; exacts [⟨1 - x, rfl, Or.inr (by ring)⟩,
        ⟨1 - x, rfl, Or.inl (by ring)⟩]⟩
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) x hx y hy
    · rcases hy with rfl | hy
      · exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
      · rw [Set.mem_singleton_iff.mp hy]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
    · rw [Set.mem_singleton_iff.mp hy]; exact ⟨by linarith [hx.2], by linarith [hx.1]⟩
  · rintro (_ | _)
    · exact hT₁_nonexp
    · exact isSetValuedNonexpansiveOn_singleton_iff.mpr fun x _ y _ ↦ by
        rw [Real.dist_eq, Real.dist_eq, show (1 - x) - (1 - y) = -(x - y) by ring, abs_neg]
  · rintro (_ | _) x _; exacts [hT₁_cpt x, isCompact_singleton]
  · rintro (_ | _) (_ | _)
    exacts [fun _ _ ↦ rfl, hcomm_12, hcomm_12.symm, fun _ _ ↦ rfl]
  · refine ⟨T₁, T₂, ?_⟩; rintro (_ | _)
    exacts [Or.inr (Or.inl fun _ _ ↦ rfl), Or.inl fun _ _ ↦ Set.subsingleton_singleton]
  · intro hconv0
    have hmid := hconv0 (Or.inl (by norm_num) : (1 / 2 : ℝ) ∈ T₁ 0)
      (Or.inr (by norm_num) : (1 : ℝ) ∈ T₁ 0) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    norm_num [T₁, smul_eq_mul] at hmid
  · ext x; simp only [mem_commonFixedPtsOn_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ hx; have hx1 : x ∈ T₁ x := hx false; have hx2 : x ∈ T₂ x := hx true
    rw [Set.mem_singleton_iff] at hx2
    have hx_half : x = 1 / 2 := by linarith
    subst hx_half; rcases hx1 with h1 | h1 <;> norm_num at h1

/-- Sharpness counterexample for commutativity: on $[0, 1] \subseteq \mathbb{R}$, the constant
singletons $T_1(x) = \{0\}$ and $T_2(x) = \{1\}$ satisfy all other hypotheses of
`exists_common_fixedPt_nonexpansiveRetract`, fail commutativity, and have empty common fixed-point
locus. -/
theorem not_commonFixedPt_without_commutativity :
    let C : Set ℝ := Set.Icc (0 : ℝ) 1
    let T₁ : ℝ → Set ℝ := fun _ ↦ {0}
    let T₂ : ℝ → Set ℝ := fun _ ↦ {1}
    let Ψ : Bool → ℝ → Set ℝ := fun b ↦ if b then T₂ else T₁
    C.Nonempty ∧ IsCompact C ∧ Convex ℝ C ∧
      (∀ i, ∀ x ∈ C, Ψ i x ⊆ C) ∧ (∀ i, IsSetValuedNonexpansiveOn C (Ψ i)) ∧
      (∀ i, ∀ x ∈ C, Convex ℝ (Ψ i x)) ∧
      (∃ A B : ℝ → Set ℝ, ∀ i, (∀ x ∈ C, (Ψ i x).Subsingleton) ∨
        (∀ x ∈ C, Ψ i x = A x) ∨ (∀ x ∈ C, Ψ i x = B x)) ∧
      ¬ IsCommutativeOn C T₁ T₂ ∧ commonFixedPtsOn C Ψ = ∅ := by
  let C : Set ℝ := Set.Icc (0 : ℝ) 1
  let T₁ : ℝ → Set ℝ := fun _ ↦ {0}
  let T₂ : ℝ → Set ℝ := fun _ ↦ {1}
  let Ψ : Bool → ℝ → Set ℝ := fun b ↦ if b then T₂ else T₁
  refine ⟨⟨0, by norm_num⟩, isCompact_Icc, convex_Icc 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro (_ | _) _ _ y hy <;>
      [rw [Set.mem_singleton_iff.mp hy]; rw [Set.mem_singleton_iff.mp hy]] <;> norm_num
  · rintro (_ | _) <;> exact isSetValuedNonexpansiveOn_singleton_iff.mpr fun _ _ _ _ ↦ by simp
  · rintro (_ | _) _ _ <;> exact convex_singleton _
  · refine ⟨T₁, T₂, ?_⟩; rintro (_ | _) <;> exact Or.inl fun _ _ ↦ Set.subsingleton_singleton
  · intro hcomm
    have h1 : (1 : ℝ) ∈ setComp T₂ T₁ 0 := mem_setComp_iff.mpr ⟨0, rfl, rfl⟩
    rw [← hcomm (0 : ℝ) (by norm_num)] at h1
    rcases mem_setComp_iff.mp h1 with ⟨_, _, h10⟩; norm_num at h10
  · ext x; simp only [mem_commonFixedPtsOn_iff, Set.mem_empty_iff_false, iff_false, not_and]
    rintro _ hx; have hx1 := hx false; have hx2 := hx true
    simp only [Bool.false_eq_true, ↓reduceIte, Set.mem_singleton_iff] at hx1 hx2; linarith

end WitnessesAndSharpness

end Papers.arxiv_1707_06098
