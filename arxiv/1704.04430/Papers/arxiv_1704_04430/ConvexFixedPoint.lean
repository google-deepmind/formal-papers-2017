module

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Convex Multivalued Mappings and Outward Fixed-Point Existence

This module formalizes multivalued images, fixed-point sets, convex multivalued mappings, downward
intersection preservation for upper hemicontinuous correspondences on compact sets, effective
domains, and the fixed-point theorem for outward-covering convex multivalued mappings on nonempty
compact convex subsets of Hausdorff locally convex real topological vector spaces, together with
sharpness counterexamples and finite- and infinite-dimensional intended-domain benchmarks.

## Main declarations

- `Papers.«arxiv_1704_04430».multivaluedImage`,
  `Papers.«arxiv_1704_04430».upperHemicontinuousOn_iff_subspace_open_nhds`,
  `Papers.«arxiv_1704_04430».isCompact_multivaluedImage`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».isClosed_multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».isCompact_multivaluedFixedPoints`:
  set-valued images, subspace open-neighborhood upper hemicontinuity, and fixed-point sets.
- `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn`,
  `Papers.«arxiv_1704_04430».IsConvexMultivalued`,
  `Papers.«arxiv_1704_04430».isConvexMultivaluedOn_iff_convex_combo`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn.convex_apply`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn.convex_multivaluedImage`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn.convex_multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».isConvexMultivalued_singleton_of_affineMap`: convex multivalued
  correspondences and
  preservation of convexity across fibers, images, and fixed-point sets.
- `Papers.«arxiv_1704_04430».multivaluedImage_iInter_eq_of_directed`,
  `Papers.«arxiv_1704_04430».multivaluedImage_iInter_eq_of_isChain`,
  `Papers.«arxiv_1704_04430».iInter_expandingChain_mem`:
  commutation of multivalued images with intersections of downward-directed families and descending
  chains of closed subsets of compact sets.
- `Papers.«arxiv_1704_04430».tailIntervalMap`, `Papers.«arxiv_1704_04430».halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».multivaluedImage_iInter_ne_halfOpenHarmonicSet`: non-compact
  descending chain example
  witnessing strict failure of intersection commutation without compactness.
- `Papers.«arxiv_1704_04430».effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».convex_effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».isClosed_effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».isCompact_effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».effectiveDomainOn_subset_multivaluedImage`: effective domain of a
  partial-domain
  multivalued mapping.
- `Papers.«arxiv_1704_04430».exists_fixedPt_of_subset_multivaluedImage`,
  `Papers.«arxiv_1704_04430».exists_isKakutaniFixedPtOn_of_subset_multivaluedImage`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints_nonempty_of_subset_multivaluedImage`:
  fixed-point theorem for
  outward-covering (`C ⊆ T(C)`) convex upper hemicontinuous correspondences with compact values in
  Hausdorff locally convex real topological vector spaces.
- `Papers.«arxiv_1704_04430».partialIntervalMap`, `Papers.«arxiv_1704_04430».hilbertCube`,
  `Papers.«arxiv_1704_04430».hilbertCubeOutwardMap`,
  `Papers.«arxiv_1704_04430».euclideanUnitCube`,
  `Papers.«arxiv_1704_04430».elasticCubeDiagonalMap`: intended-domain benchmarks for
  partial effective domains, infinite-dimensional non-normable locally convex spaces, and symmetric
  diagonal stretching of the three-dimensional unit cube.

## Source correspondence

- Paper: Issa Mohamadi, "A mathematical proof for the existence of a possible source for dark
  energy", `arXiv:1704.04430`, `dark_energy_2.tex`.
- Section 1 (lines 70–71, multivalued images, upper semicontinuity, convexity, and fixed points):
  `Papers.«arxiv_1704_04430».multivaluedImage`,
  `Papers.«arxiv_1704_04430».upperHemicontinuousOn_iff_subspace_open_nhds`,
  `Papers.«arxiv_1704_04430».isCompact_multivaluedImage`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».isClosed_multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».isCompact_multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn`,
  `Papers.«arxiv_1704_04430».IsConvexMultivalued`,
  `Papers.«arxiv_1704_04430».isConvexMultivaluedOn_iff_convex_combo`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn.convex_apply`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn.convex_multivaluedImage`,
  `Papers.«arxiv_1704_04430».IsConvexMultivaluedOn.convex_multivaluedFixedPoints`,
  `Papers.«arxiv_1704_04430».isConvexMultivalued_singleton_of_affineMap`,
  `Papers.«arxiv_1704_04430».isConvexMultivalued_Icc_scale`,
  `Papers.«arxiv_1704_04430».not_isConvexMultivaluedOn_parabola_singleton`.
- Section 2, Lemma 2.1 (lines 77–79) and descending-chain step in Theorem 2.2 (lines 90–91):
  `Papers.«arxiv_1704_04430».multivaluedImage_iInter_eq_of_directed`,
  `Papers.«arxiv_1704_04430».multivaluedImage_iInter_eq_of_isChain`,
  `Papers.«arxiv_1704_04430».iInter_expandingChain_mem`.
- Section 2, Example following Lemma 2.1 (lines 81–83):
  `Papers.«arxiv_1704_04430».tailIntervalMap`, `Papers.«arxiv_1704_04430».halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».upperHemicontinuousOn_tailIntervalMap`,
  `Papers.«arxiv_1704_04430».antitone_halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».halfOpenHarmonicSet_nonempty`,
  `Papers.«arxiv_1704_04430».not_isCompact_halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».iInter_halfOpenHarmonicSet_eq_empty`,
  `Papers.«arxiv_1704_04430».multivaluedImage_iInter_halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».multivaluedImage_halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».iInter_multivaluedImage_halfOpenHarmonicSet`,
  `Papers.«arxiv_1704_04430».multivaluedImage_iInter_ne_halfOpenHarmonicSet`.
- Section 2, Theorem 2.2 (lines 87–92):
  `Papers.«arxiv_1704_04430».exists_fixedPt_of_subset_multivaluedImage`,
  `Papers.«arxiv_1704_04430».exists_isKakutaniFixedPtOn_of_subset_multivaluedImage`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints_nonempty_of_subset_multivaluedImage`.
- Section 2, Example following Theorem 2.2 (line 94):
  `Papers.«arxiv_1704_04430».euclideanUnitCube`, `Papers.«arxiv_1704_04430».elasticCubeDiagonalMap`,
  `Papers.«arxiv_1704_04430».zero_mem_multivaluedFixedPoints_elasticCubeDiagonalMap`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints_elasticCubeDiagonalMap_eq_singleton_zero`,
  `Papers.«arxiv_1704_04430».exists_fixedPt_elasticCubeDiagonalMap`, and infinite-dimensional
  companion benchmark
  `Papers.«arxiv_1704_04430».hilbertCube`, `Papers.«arxiv_1704_04430».hilbertCubeOutwardMap`,
  `Papers.«arxiv_1704_04430».not_finiteDimensional_pi_nat_real`,
  `Papers.«arxiv_1704_04430».exists_fixedPt_hilbertCubeOutwardMap`.
- Section 2, Remark following Theorem 2.2 (line 97):
  `Papers.«arxiv_1704_04430».effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».effectiveDomainOn_nonempty`,
  `Papers.«arxiv_1704_04430».convex_effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».isClosed_effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».isCompact_effectiveDomainOn`,
  `Papers.«arxiv_1704_04430».effectiveDomainOn_subset_multivaluedImage`,
  `Papers.«arxiv_1704_04430».partialIntervalMap`,
  `Papers.«arxiv_1704_04430».partialIntervalMap_one_eq_empty`,
  `Papers.«arxiv_1704_04430».exists_fixedPt_partialIntervalMap`.
-/

@[expose] public section

namespace Papers.«arxiv_1704_04430»

section MultivaluedImagesAndFixedPoints

open Filter Topology

/-- The set-valued image $T(A) := \bigcup_{x \in A} T(x)$ of a subset $A \subseteq X$ under a
multivalued mapping $T : X \to \mathcal{P}(Y)$. -/
def multivaluedImage {X Y : Type*} (T : X → Set Y) (A : Set X) : Set Y :=
  ⋃ x ∈ A, T x

/-- Definitional unfolding of `multivaluedImage`. -/
lemma multivaluedImage_def {X Y : Type*} (T : X → Set Y) (A : Set X) :
    multivaluedImage T A = ⋃ x ∈ A, T x :=
  rfl

@[simp, grind =]
lemma mem_multivaluedImage_iff {X Y : Type*} {T : X → Set Y} {A : Set X} {y : Y} :
    y ∈ multivaluedImage T A ↔ ∃ x ∈ A, y ∈ T x := by
  simp [multivaluedImage]

@[simp]
lemma multivaluedImage_empty {X Y : Type*} (T : X → Set Y) :
    multivaluedImage T ∅ = ∅ := by
  simp [multivaluedImage]

@[simp]
lemma multivaluedImage_singleton {X Y : Type*} (T : X → Set Y) (x : X) :
    multivaluedImage T {x} = T x := by
  simp [multivaluedImage]

/-- Monotonicity of `multivaluedImage` in the subset argument. -/
lemma multivaluedImage_mono {X Y : Type*} {T : X → Set Y} {A B : Set X} (hAB : A ⊆ B) :
    multivaluedImage T A ⊆ multivaluedImage T B :=
  Set.biUnion_subset_biUnion_left hAB

/-- Compatibility of `multivaluedImage` with binary unions. -/
lemma multivaluedImage_union {X Y : Type*} (T : X → Set Y) (A B : Set X) :
    multivaluedImage T (A ∪ B) = multivaluedImage T A ∪ multivaluedImage T B :=
  Set.biUnion_union A B T

/-- Let $X$ and $Y$ be topological spaces, $C \subseteq X$, and $T : X \to \mathcal{P}(Y)$. Then
$T$ satisfies `UpperHemicontinuousOn` on $C$ if and only if for every $x \in C$ and open set
$V \subseteq Y$ with $T(x) \subseteq V$, there exists an open neighborhood $U \subseteq C$ of $x$
in the subspace topology on $C$ such that $T(y) \subseteq V$ for all $y \in U$. -/
theorem upperHemicontinuousOn_iff_subspace_open_nhds {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {C : Set X} {T : X → Set Y} :
    UpperHemicontinuousOn T C ↔
      ∀ x : C, ∀ V : Set Y, IsOpen V → T x.1 ⊆ V →
        ∃ U : Set C, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, T y.1 ⊆ V := by
  rw [upperHemicontinuousOn_iff_exists_open]
  refine ⟨fun h x V hVo hTV ↦ ?_, fun h x hxC V hVo hTV ↦ ?_⟩
  · rcases h x.1 x.2 V hVo hTV with ⟨W, hWo, hxW, hsub⟩
    exact ⟨Subtype.val ⁻¹' W, hWo.preimage continuous_subtype_val, hxW,
      fun y hyW ↦ hsub y.1 y.2 hyW⟩
  · rcases h ⟨x, hxC⟩ V hVo hTV with ⟨U, hUo, hxU, hsub⟩
    rcases isOpen_induced_iff.mp hUo with ⟨W, hWo, rfl⟩
    exact ⟨W, hWo, hxU, fun x' hx'C hx'W ↦ hsub ⟨x', hx'C⟩ hx'W⟩

/-- If $K \subseteq X$ is compact, $T : X \to \mathcal{P}(Y)$ is upper hemicontinuous on $K$, and
$T(x)$ is compact for every $x \in K$, then the multivalued image $T(K)$ is compact. -/
theorem isCompact_multivaluedImage {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {K : Set X} {T : X → Set Y} (hK : IsCompact K) (hT_uhc : UpperHemicontinuousOn T K)
    (hT_cpt : ∀ x ∈ K, IsCompact (T x)) :
    IsCompact (multivaluedImage T K) := by
  classical
  rw [isCompact_iff_finite_subcover]
  intro ι U hUo hcov
  have hpoint : ∀ z : K, ∃ s : Finset ι, ∃ W : Set X,
      IsOpen W ∧ z.1 ∈ W ∧ ∀ x' ∈ K, x' ∈ W → T x' ⊆ ⋃ i ∈ s, U i := by
    intro z
    have hTz_cov : T z.1 ⊆ ⋃ i, U i :=
      fun y hy ↦ hcov (mem_multivaluedImage_iff.mpr ⟨z.1, z.2, hy⟩)
    obtain ⟨s, hs⟩ := (hT_cpt z.1 z.2).elim_finite_subcover U hUo hTz_cov
    have hVs_open : IsOpen (⋃ i ∈ s, U i) := isOpen_biUnion fun i _ ↦ hUo i
    obtain ⟨W, hWo, hzW, hWsub⟩ :=
      (upperHemicontinuousOn_iff_exists_open.mp hT_uhc) z.1 z.2 (⋃ i ∈ s, U i) hVs_open hs
    exact ⟨s, W, hWo, hzW, hWsub⟩
  choose s W hWo hzW hWsub using hpoint
  have hK_cov : K ⊆ ⋃ z : K, W z := fun x hx ↦ Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hzW ⟨x, hx⟩⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover W hWo hK_cov
  refine ⟨F.biUnion s, fun y hy ↦ ?_⟩
  rcases mem_multivaluedImage_iff.mp hy with ⟨x, hxK, hyTx⟩
  rcases Set.mem_iUnion₂.mp (hF hxK) with ⟨z, hzF, hxWz⟩
  rcases Set.mem_iUnion₂.mp (hWsub z x hxK hxWz hyTx) with ⟨i, his, hyUi⟩
  exact Set.mem_iUnion₂.mpr ⟨i, Finset.mem_biUnion.mpr ⟨z, hzF, his⟩, hyUi⟩

/-- The fixed-point set $\{x \in C \mid x \in T(x)\}$ of a multivalued mapping
$T : X \to \mathcal{P}(X)$ on $C \subseteq X$. -/
def multivaluedFixedPoints {X : Type*} (C : Set X) (T : X → Set X) : Set X :=
  {x ∈ C | x ∈ T x}

/-- Definitional unfolding of `multivaluedFixedPoints`. -/
lemma multivaluedFixedPoints_def {X : Type*} (C : Set X) (T : X → Set X) :
    multivaluedFixedPoints C T = {x ∈ C | x ∈ T x} :=
  rfl

@[simp, grind =]
lemma mem_multivaluedFixedPoints_iff {X : Type*} {C : Set X} {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPoints C T ↔ x ∈ C ∧ x ∈ T x :=
  Iff.rfl

/-- Membership in `multivaluedFixedPoints C T` is equivalent to `IsKakutaniFixedPtOn C T`. -/
lemma mem_multivaluedFixedPoints_iff_isKakutaniFixedPtOn {X : Type*} {C : Set X}
    {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPoints C T ↔ IsKakutaniFixedPtOn C T x := by
  rw [mem_multivaluedFixedPoints_iff, isKakutaniFixedPtOn_iff]

/-- Every fixed point of $T$ on $C$ belongs to $C$. -/
lemma multivaluedFixedPoints_subset {X : Type*} (C : Set X) (T : X → Set X) :
    multivaluedFixedPoints C T ⊆ C :=
  fun _ hx ↦ hx.1

/-- In a Hausdorff topological space $X$, if $C \subseteq X$ is closed and
$T : X \to \mathcal{P}(X)$ is upper hemicontinuous on $C$ with compact values on $C$, then the
fixed-point set `multivaluedFixedPoints C T` is closed in $X$. -/
theorem isClosed_multivaluedFixedPoints {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} {T : X → Set X} (hC_closed : IsClosed C)
    (hT_uhc : UpperHemicontinuousOn T C) (hT_cpt : ∀ x ∈ C, IsCompact (T x)) :
    IsClosed (multivaluedFixedPoints C T) := by
  have hgraph : IsClosed {p : C × C | (p.2 : X) ∈ T (p.1 : X)} :=
    isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact hT_uhc hT_cpt
  have hdiag : IsClosed {z : C | z.1 ∈ T z.1} :=
    hgraph.preimage (continuous_id.prodMk continuous_id)
  have himg : Subtype.val '' {z : C | z.1 ∈ T z.1} = multivaluedFixedPoints C T := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right, exists_eq_right,
      mem_multivaluedFixedPoints_iff]
    exact ⟨fun ⟨hxC, hxT⟩ ↦ ⟨hxC, hxT⟩, fun ⟨hxC, hxT⟩ ↦ ⟨hxC, hxT⟩⟩
  rw [← himg]
  exact hC_closed.isClosedEmbedding_subtypeVal.isClosedMap _ hdiag

/-- In a Hausdorff topological space $X$, if $C \subseteq X$ is compact and
$T : X \to \mathcal{P}(X)$ is upper hemicontinuous on $C$ with compact values on $C$, then the
fixed-point set `multivaluedFixedPoints C T` is compact. -/
theorem isCompact_multivaluedFixedPoints {X : Type*} [TopologicalSpace X] [T2Space X]
    {C : Set X} {T : X → Set X} (hC_cpt : IsCompact C)
    (hT_uhc : UpperHemicontinuousOn T C) (hT_cpt : ∀ x ∈ C, IsCompact (T x)) :
    IsCompact (multivaluedFixedPoints C T) :=
  hC_cpt.of_isClosed_subset
    (isClosed_multivaluedFixedPoints hC_cpt.isClosed hT_uhc hT_cpt)
    (multivaluedFixedPoints_subset C T)

end MultivaluedImagesAndFixedPoints

section ConvexMultivaluedMappings

/-- A multivalued mapping $T : X \to \mathcal{P}(Y)$ between real modules is convex on
$C \subseteq X$ if $\lambda t + (1 - \lambda) z \in T(\lambda x + (1 - \lambda) y)$ for all
$x, y \in C$, $t \in T(x)$, $z \in T(y)$, and $\lambda \in (0, 1)$. -/
def IsConvexMultivaluedOn {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] (C : Set X) (T : X → Set Y) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ T x, ∀ z ∈ T y, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
    a • t + (1 - a) • z ∈ T (a • x + (1 - a) • y)

/-- Definitional unfolding of `IsConvexMultivaluedOn`. -/
lemma isConvexMultivaluedOn_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] (C : Set X) (T : X → Set Y) :
    IsConvexMultivaluedOn C T ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ T x, ∀ z ∈ T y, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        a • t + (1 - a) • z ∈ T (a • x + (1 - a) • y) :=
  Iff.rfl

/-- A multivalued mapping $T : X \to \mathcal{P}(Y)$ between real modules is globally convex if
$\lambda t + (1 - \lambda) z \in T(\lambda x + (1 - \lambda) y)$ for all $x, y \in X$,
$t \in T(x)$, $z \in T(y)$, and $\lambda \in (0, 1)$. -/
def IsConvexMultivalued {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] (T : X → Set Y) : Prop :=
  ∀ x y : X, ∀ t ∈ T x, ∀ z ∈ T y, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
    a • t + (1 - a) • z ∈ T (a • x + (1 - a) • y)

/-- Definitional unfolding of `IsConvexMultivalued`. -/
lemma isConvexMultivalued_def {X Y : Type*} [AddCommMonoid X] [Module ℝ X] [AddCommMonoid Y]
    [Module ℝ Y] (T : X → Set Y) :
    IsConvexMultivalued T ↔
      ∀ x y : X, ∀ t ∈ T x, ∀ z ∈ T y, ∀ a ∈ Set.Ioo (0 : ℝ) 1,
        a • t + (1 - a) • z ∈ T (a • x + (1 - a) • y) :=
  Iff.rfl

@[simp, grind =]
lemma isConvexMultivaluedOn_univ_iff {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {T : X → Set Y} :
    IsConvexMultivaluedOn Set.univ T ↔ IsConvexMultivalued T := by
  simp [IsConvexMultivaluedOn, IsConvexMultivalued]

/-- Any globally convex multivalued mapping is convex on every subset $C \subseteq X$. -/
lemma IsConvexMultivalued.isConvexMultivaluedOn {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {T : X → Set Y} (hT : IsConvexMultivalued T) (C : Set X) :
    IsConvexMultivaluedOn C T :=
  fun x _ y _ t ht z hz a ha ↦ hT x y t ht z hz a ha

/-- Monotonicity of `IsConvexMultivaluedOn` under domain restriction $C_1 \subseteq C_2$. -/
lemma IsConvexMultivaluedOn.mono {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {C₁ C₂ : Set X} {T : X → Set Y} (hsub : C₁ ⊆ C₂)
    (hT : IsConvexMultivaluedOn C₂ T) :
    IsConvexMultivaluedOn C₁ T :=
  fun x hx y hy ↦ hT x (hsub hx) y (hsub hy)

/-- Intersecting every fiber of a convex multivalued mapping on $C$ with a fixed convex set
$S \subseteq Y$ preserves `IsConvexMultivaluedOn`. -/
lemma IsConvexMultivaluedOn.inter_const {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {C : Set X} {T : X → Set Y} {S : Set Y}
    (hT : IsConvexMultivaluedOn C T) (hS : Convex ℝ S) :
    IsConvexMultivaluedOn C (fun x ↦ T x ∩ S) :=
  fun x hx y hy t ht z hz a ha ↦
    ⟨hT x hx y hy t ht.1 z hz.1 a ha,
      hS ht.2 hz.2 ha.1.le (sub_nonneg.mpr ha.2.le) (add_sub_cancel a 1)⟩

/-- Equivalence of `IsConvexMultivaluedOn` (defined with strict weights $\lambda \in (0, 1)$) and
closure under all nonnegative convex combinations $a + b = 1$ with $a, b \ge 0$. -/
theorem isConvexMultivaluedOn_iff_convex_combo {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {C : Set X} {T : X → Set Y} :
    IsConvexMultivaluedOn C T ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t ∈ T x, ∀ z ∈ T y, ∀ a b : ℝ,
        0 ≤ a → 0 ≤ b → a + b = 1 → a • t + b • z ∈ T (a • x + b • y) := by
  refine ⟨fun hT x hx y hy t ht z hz a b ha hb hab ↦ ?_,
    fun h x hx y hy t ht z hz a ha ↦
      h x hx y hy t ht z hz a (1 - a) ha.1.le (sub_nonneg.mpr ha.2.le) (add_sub_cancel a 1)⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1
    simpa using hz
  · rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1
      simpa using ht
    · have hb_eq : b = 1 - a := by linarith
      subst hb_eq
      exact hT x hx y hy t ht z hz a ⟨ha_pos, by linarith⟩

/-- Every fiber $T(x)$ of a convex multivalued mapping on $C$ at a point $x \in C$ is convex. -/
lemma IsConvexMultivaluedOn.convex_apply {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {C : Set X} {T : X → Set Y}
    (hT : IsConvexMultivaluedOn C T) {x : X} (hx : x ∈ C) :
    Convex ℝ (T x) := by
  intro t ht z hz a b ha hb hab
  have hmem := isConvexMultivaluedOn_iff_convex_combo.mp hT x hx x hx t ht z hz a b ha hb hab
  rwa [← add_smul, hab, one_smul] at hmem

/-- A convex multivalued mapping on $C$ sends every convex subset $U \subseteq C$ to a convex
multivalued image $T(U)$. -/
theorem IsConvexMultivaluedOn.convex_multivaluedImage {X Y : Type*} [AddCommMonoid X]
    [Module ℝ X] [AddCommMonoid Y] [Module ℝ Y] {C U : Set X} {T : X → Set Y}
    (hT : IsConvexMultivaluedOn C T) (hUC : U ⊆ C) (hU : Convex ℝ U) :
    Convex ℝ (multivaluedImage T U) := by
  intro t ht z hz a b ha hb hab
  rcases mem_multivaluedImage_iff.mp ht with ⟨x, hxU, htTx⟩
  rcases mem_multivaluedImage_iff.mp hz with ⟨y, hyU, hzTy⟩
  exact mem_multivaluedImage_iff.mpr ⟨a • x + b • y, hU hxU hyU ha hb hab,
    isConvexMultivaluedOn_iff_convex_combo.mp hT x (hUC hxU) y (hUC hyU) t htTx z hzTy
      a b ha hb hab⟩

/-- If $C \subseteq X$ is convex and $T : X \to \mathcal{P}(X)$ is convex on $C$, then the
fixed-point set `multivaluedFixedPoints C T` is convex. -/
theorem IsConvexMultivaluedOn.convex_multivaluedFixedPoints {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {C : Set X} {T : X → Set X} (hT : IsConvexMultivaluedOn C T)
    (hC : Convex ℝ C) :
    Convex ℝ (multivaluedFixedPoints C T) := by
  intro x hx y hy a b ha hb hab
  exact ⟨hC hx.1 hy.1 ha hb hab,
    isConvexMultivaluedOn_iff_convex_combo.mp hT x hx.1 y hy.1 x hx.2 y hy.2 a b ha hb hab⟩

/-- Every real affine map $f : X \toᵃ[\mathbb{R}] Y$ induces a globally convex singleton-valued
mapping $x \mapsto \{f(x)\}$. -/
lemma isConvexMultivalued_singleton_of_affineMap {X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (f : X →ᵃ[ℝ] Y) :
    IsConvexMultivalued (fun x ↦ {f x}) := by
  intro x y t ht z hz a _
  rw [Set.mem_singleton_iff] at ht hz ⊢
  subst ht hz
  have hline_dom : a • x + (1 - a) • y = AffineMap.lineMap y x a := by
    rw [AffineMap.lineMap_apply_module, add_comm]
  have hline_cod : a • f x + (1 - a) • f y = AffineMap.lineMap (f y) (f x) a := by
    rw [AffineMap.lineMap_apply_module, add_comm]
  rw [hline_dom, hline_cod, f.apply_lineMap]

/-- For any real constants $c, r \in \mathbb{R}$, the interval-valued correspondence
$x \mapsto [c x - r, c x + r]$ on $\mathbb{R}$ is globally convex. -/
lemma isConvexMultivalued_Icc_scale (c r : ℝ) :
    IsConvexMultivalued (fun x : ℝ ↦ Set.Icc (c * x - r) (c * x + r)) := by
  intro x y t ht z hz a ha
  have ha0 : 0 ≤ a := ha.1.le
  have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
  simp only [smul_eq_mul, Set.mem_Icc] at ht hz ⊢
  exact ⟨by nlinarith [ht.1, hz.1], by nlinarith [ht.2, hz.2]⟩

/-- The nonlinear singleton correspondence $x \mapsto \{x^2\}$ fails `IsConvexMultivaluedOn` on
$[-1, 1] \subseteq \mathbb{R}$. -/
lemma not_isConvexMultivaluedOn_parabola_singleton :
    ¬ IsConvexMultivaluedOn (Set.Icc (-1 : ℝ) 1) (fun x : ℝ ↦ {x ^ 2}) := by
  intro h
  have hmem := h (-1) ⟨by norm_num, by norm_num⟩ 1 ⟨by norm_num, by norm_num⟩
    1 (by norm_num) 1 (by norm_num) (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at hmem

end ConvexMultivaluedMappings

section DownwardChainIntersections

open Filter Topology

private lemma exists_le_finset_of_directed_superset {X I : Type*} [Nonempty I] {U : I → Set X}
    (hU_dir : Directed (· ⊇ ·) U) (s : Finset I) :
    ∃ k : I, ∀ i ∈ s, U k ⊆ U i := by
  classical
  refine Finset.induction_on s ?_ ?_
  · let ⟨i₀⟩ := ‹Nonempty I›
    exact ⟨i₀, by simp⟩
  · intro a s' _ ih
    rcases ih with ⟨b, hb⟩
    rcases hU_dir a b with ⟨k, hka, hkb⟩
    refine ⟨k, fun i hi ↦ ?_⟩
    rcases Finset.mem_insert.mp hi with rfl | hi'
    · exact hka
    · exact hkb.trans (hb i hi')

private lemma directed_superset_of_isChain {X I : Type*} {U : I → Set X}
    (hU_chain : IsChain (· ⊆ ·) (Set.range U)) :
    Directed (· ⊇ ·) U := by
  intro i j
  by_cases heq : U i = U j
  · exact ⟨i, Set.Subset.rfl, heq.subset⟩
  · rcases hU_chain ⟨i, rfl⟩ ⟨j, rfl⟩ heq with hij | hji
    · exact ⟨i, Set.Subset.rfl, hij⟩
    · exact ⟨j, hji, Set.Subset.rfl⟩

/-- Let $X$ be a topological space, $Y$ be a $T_1$ topological space, $C \subseteq X$ be compact,
and $\{U_i\}_{i \in I}$ be a nonempty downward-directed family of closed subsets of $X$ contained
in $C$. If $T : X \to \mathcal{P}(Y)$ is upper hemicontinuous on $C$, then
$T(\bigcap_{i \in I} U_i) = \bigcap_{i \in I} T(U_i)$. -/
theorem multivaluedImage_iInter_eq_of_directed {X Y I : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] [Nonempty I] {C : Set X} {U : I → Set X}
    {T : X → Set Y} (hC_cpt : IsCompact C) (hU_dir : Directed (· ⊇ ·) U)
    (hU_closed : ∀ i, IsClosed (U i)) (hU_sub : ∀ i, U i ⊆ C)
    (hT_uhc : UpperHemicontinuousOn T C) :
    multivaluedImage T (⋂ i, U i) = ⋂ i, multivaluedImage T (U i) := by
  refine Set.Subset.antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
  · rcases mem_multivaluedImage_iff.mp hw with ⟨x, hx, hwT⟩
    exact Set.mem_iInter.mpr fun i ↦ mem_multivaluedImage_iff.mpr ⟨x, Set.mem_iInter.mp hx i, hwT⟩
  · have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
    let G : Set C := {z : C | w ∈ T z.1}
    have hG_closed : IsClosed G := by
      rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro z hz
      have hsub_compl : T z.1 ⊆ ({w} : Set Y)ᶜ := by
        intro y hy heq
        rw [Set.mem_singleton_iff] at heq
        subst heq
        exact hz hy
      obtain ⟨O, hOo, hzO, hOsub⟩ :=
        (upperHemicontinuousOn_iff_subspace_open_nhds.mp hT_uhc) z ({w}ᶜ) isOpen_compl_singleton
          hsub_compl
      exact ⟨O, fun y hyO hyG ↦ hOsub y hyO hyG (Set.mem_singleton w), hOo, hzO⟩
    let H : I → Set C := fun i ↦ (Subtype.val ⁻¹' U i) ∩ G
    have hH_closed : ∀ i, IsClosed (H i) :=
      fun i ↦ ((hU_closed i).preimage continuous_subtype_val).inter hG_closed
    have hH_fip : ∀ s : Finset I, (⋂ i ∈ s, H i).Nonempty := by
      intro s
      obtain ⟨k, hk⟩ := exists_le_finset_of_directed_superset hU_dir s
      rcases mem_multivaluedImage_iff.mp (Set.mem_iInter.mp hw k) with ⟨x, hxUk, hwTx⟩
      exact ⟨⟨x, hU_sub k hxUk⟩, Set.mem_iInter₂.mpr fun i his ↦ ⟨hk i his hxUk, hwTx⟩⟩
    obtain ⟨z, hz⟩ := CompactSpace.iInter_nonempty hH_closed hH_fip
    let ⟨i₀⟩ := ‹Nonempty I›
    exact mem_multivaluedImage_iff.mpr
      ⟨z.1, Set.mem_iInter.mpr fun i ↦ (Set.mem_iInter.mp hz i).1,
        (Set.mem_iInter.mp hz i₀).2⟩

/-- Let $X$ be a topological space, $Y$ be a $T_1$ topological space, $C \subseteq X$ be compact,
and $\{U_i\}_{i \in I}$ be a nonempty chain (under $\subseteq$) of closed subsets of $X$ contained
in $C$. If $T : X \to \mathcal{P}(Y)$ is upper hemicontinuous on $C$, then
$T(\bigcap_{i \in I} U_i) = \bigcap_{i \in I} T(U_i)$. -/
theorem multivaluedImage_iInter_eq_of_isChain {X Y I : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [T1Space Y] [Nonempty I] {C : Set X} {U : I → Set X}
    {T : X → Set Y} (hC_cpt : IsCompact C) (hU_chain : IsChain (· ⊆ ·) (Set.range U))
    (hU_closed : ∀ i, IsClosed (U i)) (hU_sub : ∀ i, U i ⊆ C)
    (hT_uhc : UpperHemicontinuousOn T C) :
    multivaluedImage T (⋂ i, U i) = ⋂ i, multivaluedImage T (U i) :=
  multivaluedImage_iInter_eq_of_directed hC_cpt (directed_superset_of_isChain hU_chain)
    hU_closed hU_sub hT_uhc

/-- Chain lower-bound lemma for outward-invariant closed convex subsets: in a $T_1$ topological
real module $X$, if $C \subseteq X$ is compact, $T : X \to \mathcal{P}(X)$ is upper hemicontinuous
on $C$, and $\{U_i\}_{i \in I}$ is a nonempty chain of nonempty closed convex subsets of $C$
satisfying $U_i \subseteq T(U_i)$ for all $i \in I$, then $\bigcap_{i \in I} U_i$ is also a
nonempty closed convex subset of $C$ satisfying
$\bigcap_{i \in I} U_i \subseteq T(\bigcap_{i \in I} U_i)$. -/
theorem iInter_expandingChain_mem {X I : Type*} [TopologicalSpace X] [T1Space X]
    [AddCommMonoid X] [Module ℝ X] [Nonempty I] {C : Set X} {U : I → Set X} {T : X → Set X}
    (hC_cpt : IsCompact C) (hU_chain : IsChain (· ⊆ ·) (Set.range U))
    (hU_ne : ∀ i, (U i).Nonempty) (hU_closed : ∀ i, IsClosed (U i))
    (hU_conv : ∀ i, Convex ℝ (U i)) (hU_sub : ∀ i, U i ⊆ C)
    (hU_exp : ∀ i, U i ⊆ multivaluedImage T (U i)) (hT_uhc : UpperHemicontinuousOn T C) :
    (⋂ i, U i).Nonempty ∧ IsClosed (⋂ i, U i) ∧ Convex ℝ (⋂ i, U i) ∧
      (⋂ i, U i) ⊆ C ∧ (⋂ i, U i) ⊆ multivaluedImage T (⋂ i, U i) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
  have hdir : Directed (· ⊇ ·) U := directed_superset_of_isChain hU_chain
  have hne : (⋂ i, U i).Nonempty := by
    have hsub_closed : ∀ i, IsClosed (Subtype.val ⁻¹' U i : Set C) :=
      fun i ↦ (hU_closed i).preimage continuous_subtype_val
    have hfip : ∀ s : Finset I, (⋂ i ∈ s, (Subtype.val ⁻¹' U i : Set C)).Nonempty := by
      intro s
      obtain ⟨k, hk⟩ := exists_le_finset_of_directed_superset hdir s
      rcases hU_ne k with ⟨x, hxUk⟩
      exact ⟨⟨x, hU_sub k hxUk⟩, Set.mem_iInter₂.mpr fun i his ↦ hk i his hxUk⟩
    obtain ⟨z, hz⟩ := CompactSpace.iInter_nonempty hsub_closed hfip
    exact ⟨z.1, Set.mem_iInter.mpr fun i ↦ Set.mem_iInter.mp hz i⟩
  let ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨hne, isClosed_iInter hU_closed, convex_iInter hU_conv,
    (Set.iInter_subset U i₀).trans (hU_sub i₀), ?_⟩
  rw [multivaluedImage_iInter_eq_of_isChain hC_cpt hU_chain hU_closed hU_sub hT_uhc]
  exact Set.iInter_mono hU_exp

/-- Tail-interval multivalued mapping $T : \mathbb{R} \to \mathcal{P}(\mathbb{R})$ defined by
$T(x) = [x, 1]$ for $x \in [0, 1]$ and $T(x) = \{x\}$ for $x \notin [0, 1]$. -/
noncomputable def tailIntervalMap (x : ℝ) : Set ℝ :=
  if x ∈ Set.Icc 0 1 then Set.Icc x 1 else {x}

/-- Definitional unfolding of `tailIntervalMap`. -/
lemma tailIntervalMap_def (x : ℝ) :
    tailIntervalMap x = if x ∈ Set.Icc 0 1 then Set.Icc x 1 else {x} :=
  rfl

@[simp]
lemma tailIntervalMap_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    tailIntervalMap x = Set.Icc x 1 := by
  simp [tailIntervalMap, hx]

@[simp]
lemma tailIntervalMap_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    tailIntervalMap x = {x} := by
  simp [tailIntervalMap, hx]

/-- Descending sequence of half-open intervals $U_n := (0, \frac{1}{n + 1}] \subseteq [0, 1]$. -/
noncomputable def halfOpenHarmonicSet (n : ℕ) : Set ℝ :=
  Set.Ioc 0 (1 / ((n : ℝ) + 1))

/-- Definitional unfolding of `halfOpenHarmonicSet`. -/
lemma halfOpenHarmonicSet_def (n : ℕ) :
    halfOpenHarmonicSet n = Set.Ioc 0 (1 / ((n : ℝ) + 1)) :=
  rfl

@[simp, grind =]
lemma mem_halfOpenHarmonicSet_iff {n : ℕ} {x : ℝ} :
    x ∈ halfOpenHarmonicSet n ↔ 0 < x ∧ x ≤ 1 / ((n : ℝ) + 1) :=
  Iff.rfl

/-- The correspondence `tailIntervalMap` is upper hemicontinuous on $[0, 1]$. -/
theorem upperHemicontinuousOn_tailIntervalMap :
    UpperHemicontinuousOn tailIntervalMap (Set.Icc (0 : ℝ) 1) := by
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (L := Set.Icc (0 : ℝ) 1) isCompact_Icc
    (fun x hx y hy ↦ ?_) ?_
  · rw [tailIntervalMap_of_mem hx] at hy
    exact ⟨hx.1.trans hy.1, hy.2⟩
  · have heq : {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 |
        (p.2 : ℝ) ∈ tailIntervalMap (p.1 : ℝ)} =
        {p : Set.Icc (0 : ℝ) 1 × Set.Icc (0 : ℝ) 1 | (p.1 : ℝ) ≤ (p.2 : ℝ)} := by
      ext p
      simp [p.2.2.2]
    rw [heq]
    exact isClosed_le (continuous_subtype_val.comp continuous_fst)
      (continuous_subtype_val.comp continuous_snd)

/-- The sequence `halfOpenHarmonicSet` is antitone (descending under $\subseteq$). -/
lemma antitone_halfOpenHarmonicSet : Antitone halfOpenHarmonicSet := by
  intro m n hmn
  refine Set.Ioc_subset_Ioc_right (one_div_le_one_div_of_le (by positivity) ?_)
  exact add_le_add_left (Nat.cast_le.mpr hmn) 1

/-- Every interval `halfOpenHarmonicSet n` is nonempty. -/
lemma halfOpenHarmonicSet_nonempty (n : ℕ) : (halfOpenHarmonicSet n).Nonempty :=
  ⟨1 / ((n : ℝ) + 1), by positivity, le_rfl⟩

/-- No interval `halfOpenHarmonicSet n` is compact in $\mathbb{R}$. -/
lemma not_isCompact_halfOpenHarmonicSet (n : ℕ) : ¬ IsCompact (halfOpenHarmonicSet n) := by
  intro hcpt
  have hcl : closure (Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1))) =
      Set.Ioc (0 : ℝ) (1 / ((n : ℝ) + 1)) := hcpt.isClosed.closure_eq
  have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [closure_Ioc hpos.ne] at hcl
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) (1 / ((n : ℝ) + 1)) := ⟨le_rfl, hpos.le⟩
  rw [hcl] at h0
  exact lt_irrefl 0 h0.1

/-- The intersection $\bigcap_{n \in \mathbb{N}} (0, \frac{1}{n + 1}]$ is empty. -/
theorem iInter_halfOpenHarmonicSet_eq_empty :
    (⋂ n : ℕ, halfOpenHarmonicSet n) = ∅ := by
  ext x
  simp only [Set.mem_iInter, mem_halfOpenHarmonicSet_iff, Set.mem_empty_iff_false, iff_false,
    not_forall]
  by_cases hx : 0 < x
  · obtain ⟨n, hn⟩ := exists_nat_gt (1 / x)
    refine ⟨n, fun h ↦ ?_⟩
    have hlt : 1 / ((n : ℝ) + 1) < x := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (n : ℝ) * x := (div_lt_iff₀ hx).mp hn
      nlinarith
    exact not_lt_of_ge h.2 hlt
  · exact ⟨0, fun h ↦ hx h.1⟩

/-- The multivalued image of $\bigcap_{n \in \mathbb{N}} (0, \frac{1}{n + 1}]$ under
`tailIntervalMap` is empty. -/
lemma multivaluedImage_iInter_halfOpenHarmonicSet :
    multivaluedImage tailIntervalMap (⋂ n : ℕ, halfOpenHarmonicSet n) = ∅ := by
  rw [iInter_halfOpenHarmonicSet_eq_empty, multivaluedImage_empty]

/-- For every $n \in \mathbb{N}$, the multivalued image of $(0, \frac{1}{n + 1}]$ under
`tailIntervalMap` equals $(0, 1]$. -/
theorem multivaluedImage_halfOpenHarmonicSet (n : ℕ) :
    multivaluedImage tailIntervalMap (halfOpenHarmonicSet n) = Set.Ioc 0 1 := by
  ext y
  rw [mem_multivaluedImage_iff]
  constructor
  · rintro ⟨x, ⟨hx0, hxn⟩, hy⟩
    have hx1 : x ≤ 1 := hxn.trans (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (by positivity))
    rw [tailIntervalMap_of_mem ⟨hx0.le, hx1⟩] at hy
    exact ⟨hx0.trans_le hy.1, hy.2⟩
  · rintro ⟨hy0, hy1⟩
    let x : ℝ := min y (1 / ((n : ℝ) + 1))
    have hx0 : 0 < x := lt_min hy0 (by positivity)
    have hxy : x ≤ y := min_le_left y _
    refine ⟨x, ⟨hx0, min_le_right y _⟩, ?_⟩
    rw [tailIntervalMap_of_mem ⟨hx0.le, hxy.trans hy1⟩]
    exact ⟨hxy, hy1⟩

/-- The intersection $\bigcap_{n \in \mathbb{N}} T(U_n)$ for `tailIntervalMap` and
`halfOpenHarmonicSet` equals $(0, 1]$. -/
lemma iInter_multivaluedImage_halfOpenHarmonicSet :
    (⋂ n : ℕ, multivaluedImage tailIntervalMap (halfOpenHarmonicSet n)) = Set.Ioc 0 1 := by
  rw [funext multivaluedImage_halfOpenHarmonicSet, Set.iInter_const]

/-- Sharpness of compactness in downward chain intersection commutation: for the non-compact
descending chain `halfOpenHarmonicSet`,
$T(\bigcap_n U_n) = \emptyset \neq (0, 1] = \bigcap_n T(U_n)$. -/
theorem multivaluedImage_iInter_ne_halfOpenHarmonicSet :
    multivaluedImage tailIntervalMap (⋂ n : ℕ, halfOpenHarmonicSet n) ≠
      ⋂ n : ℕ, multivaluedImage tailIntervalMap (halfOpenHarmonicSet n) := by
  rw [multivaluedImage_iInter_halfOpenHarmonicSet, iInter_multivaluedImage_halfOpenHarmonicSet]
  intro heq
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rw [← heq] at h1
  exact h1

end DownwardChainIntersections

section EffectiveDomainAndFixedPointTheorem

open Filter Topology

/-- Effective domain $\{x \in C \mid T(x) \neq \emptyset\}$ of a multivalued mapping
$T : X \to \mathcal{P}(Y)$ restricted to $C \subseteq X$. -/
def effectiveDomainOn {X Y : Type*} (C : Set X) (T : X → Set Y) : Set X :=
  {x ∈ C | (T x).Nonempty}

/-- Definitional unfolding of `effectiveDomainOn`. -/
lemma effectiveDomainOn_def {X Y : Type*} (C : Set X) (T : X → Set Y) :
    effectiveDomainOn C T = {x ∈ C | (T x).Nonempty} :=
  rfl

@[simp, grind =]
lemma mem_effectiveDomainOn_iff {X Y : Type*} {C : Set X} {T : X → Set Y} {x : X} :
    x ∈ effectiveDomainOn C T ↔ x ∈ C ∧ (T x).Nonempty :=
  Iff.rfl

/-- The effective domain `effectiveDomainOn C T` is contained in $C$. -/
lemma effectiveDomainOn_subset {X Y : Type*} (C : Set X) (T : X → Set Y) :
    effectiveDomainOn C T ⊆ C :=
  fun _ hx ↦ hx.1

/-- Restricting a subset $C$ to `effectiveDomainOn C T` leaves the multivalued image $T(C)$
unchanged. -/
@[simp]
lemma multivaluedImage_effectiveDomainOn {X Y : Type*} (C : Set X) (T : X → Set Y) :
    multivaluedImage T (effectiveDomainOn C T) = multivaluedImage T C := by
  ext y
  simp only [mem_multivaluedImage_iff, mem_effectiveDomainOn_iff]
  exact ⟨fun ⟨x, ⟨hxC, _⟩, hy⟩ ↦ ⟨x, hxC, hy⟩, fun ⟨x, hxC, hy⟩ ↦ ⟨x, ⟨hxC, y, hy⟩, hy⟩⟩

/-- If $C$ is nonempty and $C \subseteq T(C)$, then `effectiveDomainOn C T` is nonempty. -/
lemma effectiveDomainOn_nonempty {X : Type*} {C : Set X} {T : X → Set X}
    (hC_ne : C.Nonempty) (hC_sub : C ⊆ multivaluedImage T C) :
    (effectiveDomainOn C T).Nonempty := by
  rcases hC_ne with ⟨y, hyC⟩
  rcases mem_multivaluedImage_iff.mp (hC_sub hyC) with ⟨x, hxC, hyTx⟩
  exact ⟨x, hxC, y, hyTx⟩

/-- If $C \subseteq X$ is convex and $T : X \to \mathcal{P}(Y)$ is convex on $C$, then
`effectiveDomainOn C T` is convex. -/
theorem convex_effectiveDomainOn {X Y : Type*} [AddCommMonoid X] [Module ℝ X]
    [AddCommMonoid Y] [Module ℝ Y] {C : Set X} {T : X → Set Y}
    (hC_conv : Convex ℝ C) (hT_conv : IsConvexMultivaluedOn C T) :
    Convex ℝ (effectiveDomainOn C T) := by
  rintro x ⟨hxC, t, ht⟩ y ⟨hyC, z, hz⟩ a b ha hb hab
  exact ⟨hC_conv hxC hyC ha hb hab, a • t + b • z,
    isConvexMultivaluedOn_iff_convex_combo.mp hT_conv x hxC y hyC t ht z hz a b ha hb hab⟩

/-- If $C \subseteq X$ is closed and $T : X \to \mathcal{P}(Y)$ is upper hemicontinuous on $C$,
then `effectiveDomainOn C T` is closed in $X$. -/
theorem isClosed_effectiveDomainOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} {T : X → Set Y} (hC_closed : IsClosed C) (hT_uhc : UpperHemicontinuousOn T C) :
    IsClosed (effectiveDomainOn C T) := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxC : x ∈ C
  · have hTx_empty : T x ⊆ ∅ := by
      intro y hy
      exact hx ⟨hxC, y, hy⟩
    obtain ⟨V, hVo, hxV, hVsub⟩ :=
      (upperHemicontinuousOn_iff_exists_open.mp hT_uhc) x hxC ∅ isOpen_empty hTx_empty
    exact ⟨V, fun x' hx'V ⟨hx'C, y, hy⟩ ↦ hVsub x' hx'C hx'V hy, hVo, hxV⟩
  · exact ⟨Cᶜ, fun x' hx'C ⟨hx'mem, _⟩ ↦ hx'C hx'mem, hC_closed.isOpen_compl, hxC⟩

/-- If $C \subseteq X$ is compact and $T : X \to \mathcal{P}(Y)$ is upper hemicontinuous on $C$,
then `effectiveDomainOn C T` is compact. -/
theorem isCompact_effectiveDomainOn {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {C : Set X} {T : X → Set Y} (hC_cpt : IsCompact C) (hT_uhc : UpperHemicontinuousOn T C) :
    IsCompact (effectiveDomainOn C T) := by
  have : CompactSpace C := isCompact_iff_compactSpace.mp hC_cpt
  let S : Set C := {z : C | (T z.1).Nonempty}
  have hS_closed : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro z hz
    have hTz_empty : T z.1 ⊆ ∅ := fun y hy ↦ hz ⟨y, hy⟩
    obtain ⟨U, hUo, hzU, hUsub⟩ :=
      (upperHemicontinuousOn_iff_subspace_open_nhds.mp hT_uhc) z ∅ isOpen_empty hTz_empty
    exact ⟨U, fun y hyU ⟨w, hw⟩ ↦ hUsub y hyU hw, hUo, hzU⟩
  have himg : Subtype.val '' S = effectiveDomainOn C T := by
    ext x
    simp only [S, Set.mem_image, Set.mem_ofPred_eq, Subtype.exists, exists_and_right,
      exists_eq_right, mem_effectiveDomainOn_iff]
    exact ⟨fun ⟨hxC, hne⟩ ↦ ⟨hxC, hne⟩, fun ⟨hxC, hne⟩ ↦ ⟨hxC, hne⟩⟩
  rw [← himg]
  exact hS_closed.isCompact.image continuous_subtype_val

/-- If $C \subseteq T(C)$, then the effective domain $D := \mathrm{effectiveDomainOn}(C, T)$
satisfies $D \subseteq T(D)$. -/
lemma effectiveDomainOn_subset_multivaluedImage {X : Type*} {C : Set X} {T : X → Set X}
    (hC_sub : C ⊆ multivaluedImage T C) :
    effectiveDomainOn C T ⊆ multivaluedImage T (effectiveDomainOn C T) := by
  rw [multivaluedImage_effectiveDomainOn]
  exact (effectiveDomainOn_subset C T).trans hC_sub

/-- Fixed-point theorem for outward-covering convex multivalued mappings: let $X$ be a Hausdorff
locally convex real topological vector space, let $C \subseteq X$ be a nonempty convex compact
subset, and let $T : X \to \mathcal{P}(X)$ be convex and upper hemicontinuous on $C$ such that
$T(x)$ is compact for every $x \in C$. If $C \subseteq T(C)$, then there exists $x_0 \in C$ such
that $x_0 \in T(x_0)$. -/
theorem exists_fixedPt_of_subset_multivaluedImage {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {C : Set X} {T : X → Set X}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cpt : IsCompact C)
    (hT_conv : IsConvexMultivaluedOn C T) (hT_uhc : UpperHemicontinuousOn T C)
    (hT_cpt : ∀ x ∈ C, IsCompact (T x)) (hC_sub : C ⊆ multivaluedImage T C) :
    ∃ x₀ ∈ C, x₀ ∈ T x₀ := by
  let S : X → Set X := fun y ↦ {x ∈ C | y ∈ T x}
  have hS_closed : HasClosedGraphOn C S := by
    have hT_graph : IsClosed {q : C × C | (q.2 : X) ∈ T (q.1 : X)} :=
      isClosed_subspace_graph_of_upperHemicontinuousOn_of_isCompact hT_uhc hT_cpt
    have heq : correspondenceSubspaceGraph C S =
        Prod.swap ⁻¹' {q : C × C | (q.2 : X) ∈ T (q.1 : X)} := by
      ext p
      rw [mem_correspondenceSubspaceGraph_iff]
      exact ⟨fun hp ↦ hp.2, fun hp ↦ ⟨p.2.2, hp⟩⟩
    rw [hasClosedGraphOn_iff, heq]
    exact hT_graph.preimage continuous_swap
  have hS_ne : ∀ y ∈ C, (S y).Nonempty := fun y hy ↦
    mem_multivaluedImage_iff.mp (hC_sub hy)
  have hS_conv : ∀ y ∈ C, Convex ℝ (S y) := by
    intro y _ x₁ hx₁ x₂ hx₂ a b ha hb hab
    refine ⟨hC_conv hx₁.1 hx₂.1 ha hb hab, ?_⟩
    have hmem := isConvexMultivaluedOn_iff_convex_combo.mp hT_conv x₁ hx₁.1 x₂ hx₂.1
      y hx₁.2 y hx₂.2 a b ha hb hab
    rwa [← add_smul, hab, one_smul] at hmem
  have hS_sub : ∀ y ∈ C, S y ⊆ C := fun _ _ _ hx ↦ hx.1
  obtain ⟨x₀, hx₀⟩ := exists_isKakutaniFixedPtOn_of_locallyConvexSpace hC_ne hC_cpt hC_conv
    hS_closed hS_ne hS_conv hS_sub
  rcases isKakutaniFixedPtOn_iff.mp hx₀ with ⟨hx₀C, hx₀S⟩
  exact ⟨x₀, hx₀C, hx₀S.2⟩

/-- Kakutani fixed-point interface for outward-covering convex multivalued mappings on nonempty
compact convex subsets of Hausdorff locally convex real topological vector spaces. -/
theorem exists_isKakutaniFixedPtOn_of_subset_multivaluedImage {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {C : Set X} {T : X → Set X}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cpt : IsCompact C)
    (hT_conv : IsConvexMultivaluedOn C T) (hT_uhc : UpperHemicontinuousOn T C)
    (hT_cpt : ∀ x ∈ C, IsCompact (T x)) (hC_sub : C ⊆ multivaluedImage T C) :
    ∃ x₀ : X, IsKakutaniFixedPtOn C T x₀ := by
  obtain ⟨x₀, hx₀C, hx₀T⟩ := exists_fixedPt_of_subset_multivaluedImage hC_ne hC_conv hC_cpt
    hT_conv hT_uhc hT_cpt hC_sub
  exact ⟨x₀, isKakutaniFixedPtOn_iff.mpr ⟨hx₀C, hx₀T⟩⟩

/-- Nonemptiness of `multivaluedFixedPoints C T` for outward-covering convex multivalued mappings on
nonempty compact convex subsets of Hausdorff locally convex real topological vector spaces. -/
theorem multivaluedFixedPoints_nonempty_of_subset_multivaluedImage {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {C : Set X} {T : X → Set X}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cpt : IsCompact C)
    (hT_conv : IsConvexMultivaluedOn C T) (hT_uhc : UpperHemicontinuousOn T C)
    (hT_cpt : ∀ x ∈ C, IsCompact (T x)) (hC_sub : C ⊆ multivaluedImage T C) :
    (multivaluedFixedPoints C T).Nonempty := by
  obtain ⟨x₀, hx₀C, hx₀T⟩ := exists_fixedPt_of_subset_multivaluedImage hC_ne hC_conv hC_cpt
    hT_conv hT_uhc hT_cpt hC_sub
  exact ⟨x₀, hx₀C, hx₀T⟩

end EffectiveDomainAndFixedPointTheorem

section IntendedDomainBenchmarks

open Filter Topology

/-- Partial-domain interval correspondence on $[-1, 1] \subseteq \mathbb{R}$ taking
$x \in [-1/2, 1/2]$ to $[3x - 1/2, 3x + 1/2]$ and $x \notin [-1/2, 1/2]$ to $\emptyset$. -/
noncomputable def partialIntervalMap (x : ℝ) : Set ℝ :=
  if x ∈ Set.Icc (-1 / 2) (1 / 2) then Set.Icc (3 * x - 1 / 2) (3 * x + 1 / 2) else ∅

/-- Definitional unfolding of `partialIntervalMap`. -/
lemma partialIntervalMap_def (x : ℝ) :
    partialIntervalMap x =
      if x ∈ Set.Icc (-1 / 2) (1 / 2) then Set.Icc (3 * x - 1 / 2) (3 * x + 1 / 2) else ∅ :=
  rfl

/-- Evaluation of `partialIntervalMap` on $[-1/2, 1/2]$. -/
lemma partialIntervalMap_of_mem {x : ℝ} (hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    partialIntervalMap x = Set.Icc (3 * x - 1 / 2) (3 * x + 1 / 2) := by
  rw [partialIntervalMap]
  split_ifs with h
  · rfl
  · exact False.elim (h hx)

/-- Evaluation of `partialIntervalMap` outside $[-1/2, 1/2]$. -/
lemma partialIntervalMap_of_notMem {x : ℝ} (hx : x ∉ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :
    partialIntervalMap x = ∅ := by
  rw [partialIntervalMap]
  split_ifs with h
  · exact False.elim (hx h)
  · rfl

/-- At the boundary point $1 \in [-1, 1]$, `partialIntervalMap` has an empty fiber. -/
@[simp]
lemma partialIntervalMap_one_eq_empty : partialIntervalMap 1 = ∅ :=
  partialIntervalMap_of_notMem (by norm_num)

/-- Convexity of `partialIntervalMap` on $[-1, 1]$. -/
lemma isConvexMultivaluedOn_partialIntervalMap :
    IsConvexMultivaluedOn (Set.Icc (-1 : ℝ) 1) partialIntervalMap := by
  intro x _ y _ t ht z hz a ha
  by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
  · by_cases hy : y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [partialIntervalMap_of_mem hx] at ht
      rw [partialIntervalMap_of_mem hy] at hz
      have ha0 : 0 ≤ a := ha.1.le
      have ha1 : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
      have hmid : a * x + (1 - a) * y ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
        ⟨by nlinarith [hx.1, hy.1], by nlinarith [hx.2, hy.2]⟩
      change a * t + (1 - a) * z ∈ partialIntervalMap (a * x + (1 - a) * y)
      rw [partialIntervalMap_of_mem hmid]
      exact ⟨by nlinarith [ht.1, hz.1], by nlinarith [ht.2, hz.2]⟩
    · rw [partialIntervalMap_of_notMem hy] at hz
      exact False.elim hz
  · rw [partialIntervalMap_of_notMem hx] at ht
    exact False.elim ht

/-- Upper hemicontinuity of `partialIntervalMap` on $[-1, 1]$. -/
lemma upperHemicontinuousOn_partialIntervalMap :
    UpperHemicontinuousOn partialIntervalMap (Set.Icc (-1 : ℝ) 1) := by
  refine upperHemicontinuousOn_of_isClosed_subspace_graph (L := Set.Icc (-2 : ℝ) 2)
    isCompact_Icc (fun x _ y hy ↦ ?_) ?_
  · by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
    · rw [partialIntervalMap_of_mem hx] at hy
      exact ⟨by linarith [hx.1, hy.1], by linarith [hx.2, hy.2]⟩
    · rw [partialIntervalMap_of_notMem hx] at hy
      exact False.elim hy
  · have heq : {p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-2 : ℝ) 2 |
        (p.2 : ℝ) ∈ partialIntervalMap (p.1 : ℝ)} =
        {p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-2 : ℝ) 2 |
          (-1 / 2 : ℝ) ≤ p.1.1 ∧ p.1.1 ≤ 1 / 2 ∧
            3 * p.1.1 - 1 / 2 ≤ p.2.1 ∧ p.2.1 ≤ 3 * p.1.1 + 1 / 2} := by
      ext p
      change (p.2 : ℝ) ∈ partialIntervalMap (p.1 : ℝ) ↔
        (-1 / 2 : ℝ) ≤ p.1.1 ∧ p.1.1 ≤ 1 / 2 ∧
          3 * p.1.1 - 1 / 2 ≤ p.2.1 ∧ p.2.1 ≤ 3 * p.1.1 + 1 / 2
      by_cases hp : p.1.1 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [partialIntervalMap_of_mem hp, Set.mem_Icc]
        exact ⟨fun h ↦ ⟨hp.1, hp.2, h.1, h.2⟩, fun h ↦ ⟨h.2.2.1, h.2.2.2⟩⟩
      · rw [partialIntervalMap_of_notMem hp]
        exact ⟨False.elim, fun h ↦ hp ⟨h.1, h.2.1⟩⟩
    rw [heq]
    have hc1 : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-2 : ℝ) 2 ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have hc2 : Continuous (fun p : Set.Icc (-1 : ℝ) 1 × Set.Icc (-2 : ℝ) 2 ↦ p.2.1) :=
      continuous_subtype_val.comp continuous_snd
    exact (isClosed_le continuous_const hc1).inter <|
      (isClosed_le hc1 continuous_const).inter <|
        (isClosed_le ((continuous_const.mul hc1).sub continuous_const) hc2).inter
          (isClosed_le hc2 ((continuous_const.mul hc1).add continuous_const))

/-- Every fiber of `partialIntervalMap` is compact in $\mathbb{R}$. -/
lemma isCompact_partialIntervalMap (x : ℝ) : IsCompact (partialIntervalMap x) := by
  rw [partialIntervalMap]
  split_ifs
  · exact isCompact_Icc
  · exact isCompact_empty

/-- Outward covering $[-1, 1] \subseteq T([-1, 1])$ for `partialIntervalMap`. -/
lemma subset_multivaluedImage_partialIntervalMap :
    Set.Icc (-1 : ℝ) 1 ⊆ multivaluedImage partialIntervalMap (Set.Icc (-1 : ℝ) 1) := by
  intro y hy
  refine mem_multivaluedImage_iff.mpr ⟨y / 3, ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
  have hmid : y / 3 ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  rw [partialIntervalMap_of_mem hmid]
  exact ⟨by linarith, by linarith⟩

/-- Fixed-point existence for `partialIntervalMap` on $[-1, 1]$ despite empty boundary fibers. -/
theorem exists_fixedPt_partialIntervalMap :
    ∃ x₀ ∈ Set.Icc (-1 : ℝ) 1, x₀ ∈ partialIntervalMap x₀ :=
  exists_fixedPt_of_subset_multivaluedImage
    ⟨0, by norm_num, by norm_num⟩ (convex_Icc (-1) 1) isCompact_Icc
    isConvexMultivaluedOn_partialIntervalMap upperHemicontinuousOn_partialIntervalMap
    (fun x _ ↦ isCompact_partialIntervalMap x) subset_multivaluedImage_partialIntervalMap

/-- Infinite-dimensional product cube $[-1, 1]^{\mathbb{N}}$ in the locally convex Fréchet space
$\mathbb{N} \to \mathbb{R}$. -/
def hilbertCube : Set (ℕ → ℝ) :=
  Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1

/-- Definitional unfolding of `hilbertCube`. -/
lemma hilbertCube_def :
    hilbertCube = Set.univ.pi fun _ : ℕ ↦ Set.Icc (-1 : ℝ) 1 :=
  rfl

@[simp, grind =]
lemma mem_hilbertCube_iff {x : ℕ → ℝ} :
    x ∈ hilbertCube ↔ ∀ n : ℕ, x n ∈ Set.Icc (-1 : ℝ) 1 :=
  ⟨fun hx n ↦ hx n (Set.mem_univ n), fun hx n _ ↦ hx n⟩

/-- Outward-expanding multivalued correspondence on $\mathbb{N} \to \mathbb{R}$ mapping $x$ to the
product box $\prod_{n \in \mathbb{N}} [2 x_n - 1/2, 2 x_n + 1/2]$. -/
noncomputable def hilbertCubeOutwardMap (x : ℕ → ℝ) : Set (ℕ → ℝ) :=
  Set.univ.pi fun n : ℕ ↦ Set.Icc (2 * x n - 1 / 2) (2 * x n + 1 / 2)

/-- Definitional unfolding of `hilbertCubeOutwardMap`. -/
lemma hilbertCubeOutwardMap_def (x : ℕ → ℝ) :
    hilbertCubeOutwardMap x =
      Set.univ.pi fun n : ℕ ↦ Set.Icc (2 * x n - 1 / 2) (2 * x n + 1 / 2) :=
  rfl

@[simp, grind =]
lemma mem_hilbertCubeOutwardMap_iff {x y : ℕ → ℝ} :
    y ∈ hilbertCubeOutwardMap x ↔
      ∀ n : ℕ, y n ∈ Set.Icc (2 * x n - 1 / 2) (2 * x n + 1 / 2) :=
  ⟨fun hy n ↦ hy n (Set.mem_univ n), fun hy n _ ↦ hy n⟩

/-- Nonemptiness of `hilbertCube`. -/
lemma hilbertCube_nonempty : hilbertCube.Nonempty :=
  ⟨0, mem_hilbertCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩⟩

/-- Convexity of `hilbertCube` in $\mathbb{N} \to \mathbb{R}$. -/
lemma convex_hilbertCube : Convex ℝ hilbertCube :=
  convex_pi fun _ _ ↦ convex_Icc (-1) 1

/-- Compactness of `hilbertCube` in the product topology on $\mathbb{N} \to \mathbb{R}$. -/
lemma isCompact_hilbertCube : IsCompact hilbertCube :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Global multivalued convexity of `hilbertCubeOutwardMap` on $\mathbb{N} \to \mathbb{R}$. -/
lemma isConvexMultivalued_hilbertCubeOutwardMap :
    IsConvexMultivalued hilbertCubeOutwardMap := by
  intro x y t ht z hz a ha
  rw [mem_hilbertCubeOutwardMap_iff] at ht hz ⊢
  intro n
  exact isConvexMultivalued_Icc_scale 2 (1 / 2) (x n) (y n) (t n) (ht n) (z n) (hz n) a ha

/-- Upper hemicontinuity of `hilbertCubeOutwardMap` on `hilbertCube` in the product space
$\mathbb{N} \to \mathbb{R}$. -/
lemma upperHemicontinuousOn_hilbertCubeOutwardMap :
    UpperHemicontinuousOn hilbertCubeOutwardMap hilbertCube := by
  let L : Set (ℕ → ℝ) := Set.univ.pi fun _ : ℕ ↦ Set.Icc (-5 / 2 : ℝ) (5 / 2)
  have hL_cpt : IsCompact L := isCompact_univ_pi fun _ ↦ isCompact_Icc
  refine upperHemicontinuousOn_of_isClosed_subspace_graph hL_cpt (fun x hx y hy n _ ↦ ?_) ?_
  · have hxn := mem_hilbertCube_iff.mp hx n
    have hyn := mem_hilbertCubeOutwardMap_iff.mp hy n
    exact ⟨by linarith [hxn.1, hyn.1], by linarith [hxn.2, hyn.2]⟩
  · have heq : {p : hilbertCube × L | (p.2 : ℕ → ℝ) ∈ hilbertCubeOutwardMap (p.1 : ℕ → ℝ)} =
        ⋂ n : ℕ, {p : hilbertCube × L |
          2 * p.1.1 n - 1 / 2 ≤ p.2.1 n ∧ p.2.1 n ≤ 2 * p.1.1 n + 1 / 2} := by
      ext p
      simp [mem_hilbertCubeOutwardMap_iff]
    rw [heq]
    refine isClosed_iInter fun n ↦ ?_
    have hc1 : Continuous (fun p : hilbertCube × L ↦ p.1.1 n) :=
      (continuous_apply n).comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous (fun p : hilbertCube × L ↦ p.2.1 n) :=
      (continuous_apply n).comp (continuous_subtype_val.comp continuous_snd)
    exact (isClosed_le ((continuous_const.mul hc1).sub continuous_const) hc2).inter
      (isClosed_le hc2 ((continuous_const.mul hc1).add continuous_const))

/-- Every fiber of `hilbertCubeOutwardMap` is compact in $\mathbb{N} \to \mathbb{R}$. -/
lemma isCompact_hilbertCubeOutwardMap (x : ℕ → ℝ) : IsCompact (hilbertCubeOutwardMap x) :=
  isCompact_univ_pi fun _ ↦ isCompact_Icc

/-- Outward covering `hilbertCube ⊆ T(hilbertCube)` for `hilbertCubeOutwardMap`. -/
lemma hilbertCube_subset_multivaluedImage :
    hilbertCube ⊆ multivaluedImage hilbertCubeOutwardMap hilbertCube := by
  intro y hy
  refine mem_multivaluedImage_iff.mpr ⟨fun n ↦ y n / 2, mem_hilbertCube_iff.mpr fun n ↦ ?_,
    mem_hilbertCubeOutwardMap_iff.mpr fun n ↦ ?_⟩
  · have hyn := mem_hilbertCube_iff.mp hy n
    exact ⟨by linarith [hyn.1], by linarith [hyn.2]⟩
  · exact ⟨by linarith, by linarith⟩

/-- The locally convex sequence space $\mathbb{N} \to \mathbb{R}$ is infinite-dimensional over
$\mathbb{R}$. -/
theorem not_finiteDimensional_pi_nat_real : ¬ FiniteDimensional ℝ (ℕ → ℝ) := by
  intro hfd
  let d : ℕ := Module.finrank ℝ (ℕ → ℝ)
  let proj : (ℕ → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) :=
    { toFun := fun g i ↦ g i.1
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective proj := by
    intro f
    refine ⟨fun n ↦ if h : n < d + 1 then f ⟨n, h⟩ else 0, ?_⟩
    ext i
    change (if h : i.1 < d + 1 then f ⟨i.1, h⟩ else 0) = f i
    split_ifs with h
    · rfl
    · exact False.elim (h i.2)
  have hrange : LinearMap.range proj = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hle : Module.finrank ℝ (LinearMap.range proj) ≤ Module.finrank ℝ (ℕ → ℝ) :=
    LinearMap.finrank_range_le proj
  rw [hrange, finrank_top, Module.finrank_fin_fun] at hle
  omega

/-- Joint non-vacuity on an infinite-dimensional locally convex space: `hilbertCubeOutwardMap`
admits a fixed point in `hilbertCube` inside $\mathbb{N} \to \mathbb{R}$. -/
theorem exists_fixedPt_hilbertCubeOutwardMap :
    ∃ x₀ ∈ hilbertCube, x₀ ∈ hilbertCubeOutwardMap x₀ :=
  exists_fixedPt_of_subset_multivaluedImage hilbertCube_nonempty convex_hilbertCube
    isCompact_hilbertCube (isConvexMultivalued_hilbertCubeOutwardMap.isConvexMultivaluedOn _)
    upperHemicontinuousOn_hilbertCubeOutwardMap
    (fun x _ ↦ isCompact_hilbertCubeOutwardMap x) hilbertCube_subset_multivaluedImage

/-- Centered unit cube $[-1, 1]^3$ in three-dimensional Euclidean space
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$. -/
def euclideanUnitCube : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1}

/-- Definitional unfolding of `euclideanUnitCube`. -/
lemma euclideanUnitCube_def :
    euclideanUnitCube = {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1} :=
  rfl

@[simp, grind =]
lemma mem_euclideanUnitCube_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ euclideanUnitCube ↔ ∀ i : Fin 3, x i ∈ Set.Icc (-1 : ℝ) 1 :=
  Iff.rfl

/-- The center $0$ belongs to `euclideanUnitCube`. -/
lemma zero_mem_euclideanUnitCube : (0 : EuclideanSpace ℝ (Fin 3)) ∈ euclideanUnitCube :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩

/-- Symmetric outward diagonal-stretching correspondence on $\mathbb{R}^3$ mapping $x$ to the cube
$\{y \in \mathbb{R}^3 \mid \forall i,\, y_i \in [c x_i - r, c x_i + r]\}$ of stretch factor $c$
and elastic radius $r$. -/
def elasticCubeDiagonalMap (c r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) :=
  {y | ∀ i : Fin 3, y i ∈ Set.Icc (c * x i - r) (c * x i + r)}

/-- Definitional unfolding of `elasticCubeDiagonalMap`. -/
lemma elasticCubeDiagonalMap_def (c r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    elasticCubeDiagonalMap c r x =
      {y | ∀ i : Fin 3, y i ∈ Set.Icc (c * x i - r) (c * x i + r)} :=
  rfl

@[simp, grind =]
lemma mem_elasticCubeDiagonalMap_iff {c r : ℝ} {x y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ elasticCubeDiagonalMap c r x ↔
      ∀ i : Fin 3, y i ∈ Set.Icc (c * x i - r) (c * x i + r) :=
  Iff.rfl

private lemma isCompact_euclideanBox (l u : Fin 3 → ℝ) :
    IsCompact {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (l i) (u i)} := by
  have heq : {x : EuclideanSpace ℝ (Fin 3) | ∀ i : Fin 3, x i ∈ Set.Icc (l i) (u i)} =
      (EuclideanSpace.equiv (Fin 3) ℝ).symm ''
        (Set.univ.pi fun i : Fin 3 ↦ Set.Icc (l i) (u i)) := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_univ_pi]
    refine ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin 3) ℝ x, hx,
      (EuclideanSpace.equiv (Fin 3) ℝ).symm_apply_apply x⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i
    exact hy i
  rw [heq]
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous

/-- Nonemptiness of `euclideanUnitCube`. -/
lemma euclideanUnitCube_nonempty : euclideanUnitCube.Nonempty :=
  ⟨0, zero_mem_euclideanUnitCube⟩

/-- Convexity of `euclideanUnitCube`. -/
lemma convex_euclideanUnitCube : Convex ℝ euclideanUnitCube := by
  intro x hx y hy a b ha hb hab i
  exact convex_Icc (-1) 1 (hx i) (hy i) ha hb hab

/-- Compactness of `euclideanUnitCube` in three-dimensional Euclidean space
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$. -/
lemma isCompact_euclideanUnitCube : IsCompact euclideanUnitCube :=
  isCompact_euclideanBox (fun _ ↦ -1) (fun _ ↦ 1)

/-- Global multivalued convexity of `elasticCubeDiagonalMap c r`. -/
lemma isConvexMultivalued_elasticCubeDiagonalMap (c r : ℝ) :
    IsConvexMultivalued (elasticCubeDiagonalMap c r) := by
  intro x y t ht z hz a ha i
  exact isConvexMultivalued_Icc_scale c r (x i) (y i) (t i) (ht i) (z i) (hz i) a ha

/-- Upper hemicontinuity of `elasticCubeDiagonalMap c r` on `euclideanUnitCube`. -/
lemma upperHemicontinuousOn_elasticCubeDiagonalMap (c r : ℝ) :
    UpperHemicontinuousOn (elasticCubeDiagonalMap c r) euclideanUnitCube := by
  let B : ℝ := |c| + |r|
  let L : Set (EuclideanSpace ℝ (Fin 3)) :=
    {y | ∀ i : Fin 3, y i ∈ Set.Icc (-B) B}
  have hL_cpt : IsCompact L := isCompact_euclideanBox (fun _ ↦ -B) (fun _ ↦ B)
  refine upperHemicontinuousOn_of_isClosed_subspace_graph hL_cpt (fun x hx y hy i ↦ ?_) ?_
  · have hxi : |x i| ≤ 1 := abs_le.mpr (hx i)
    have hcx : |c * x i| ≤ |c| := by
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg c) hxi
    have hc_bounds := abs_le.mp hcx
    have hr_bounds := le_abs_self r
    have hnr_bounds := neg_abs_le r
    have hyi := hy i
    exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
  · have heq : {p : euclideanUnitCube × L |
        (p.2 : EuclideanSpace ℝ (Fin 3)) ∈
          elasticCubeDiagonalMap c r (p.1 : EuclideanSpace ℝ (Fin 3))} =
        ⋂ i : Fin 3, {p : euclideanUnitCube × L |
          c * p.1.1 i - r ≤ p.2.1 i ∧ p.2.1 i ≤ c * p.1.1 i + r} := by
      ext p
      simp [mem_elasticCubeDiagonalMap_iff]
    rw [heq]
    refine isClosed_iInter fun i ↦ ?_
    have hc1 : Continuous (fun p : euclideanUnitCube × L ↦ p.1.1 i) :=
      (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_fst)
    have hc2 : Continuous (fun p : euclideanUnitCube × L ↦ p.2.1 i) :=
      (EuclideanSpace.proj i).continuous.comp (continuous_subtype_val.comp continuous_snd)
    exact (isClosed_le ((continuous_const.mul hc1).sub continuous_const) hc2).inter
      (isClosed_le hc2 ((continuous_const.mul hc1).add continuous_const))

/-- Every fiber of `elasticCubeDiagonalMap c r` is compact in $\mathbb{R}^3$. -/
lemma isCompact_elasticCubeDiagonalMap (c r : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (elasticCubeDiagonalMap c r x) :=
  isCompact_euclideanBox (fun i ↦ c * x i - r) (fun i ↦ c * x i + r)

/-- Outward covering `euclideanUnitCube ⊆ T(euclideanUnitCube)` under symmetric stretch $c \ge 1$
and elastic radius $r \ge 0$. -/
lemma euclideanUnitCube_subset_multivaluedImage {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) :
    euclideanUnitCube ⊆
      multivaluedImage (elasticCubeDiagonalMap c r) euclideanUnitCube := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  intro y hy
  refine mem_multivaluedImage_iff.mpr ⟨c⁻¹ • y, fun i ↦ ?_, fun i ↦ ?_⟩
  · have hyi := hy i
    have hsmul : (c⁻¹ • y) i = y i / c := inv_mul_eq_div c (y i)
    rw [Set.mem_Icc, hsmul, le_div_iff₀ hc_pos, div_le_iff₀ hc_pos]
    exact ⟨by nlinarith [hyi.1], by nlinarith [hyi.2]⟩
  · have hsmul : c * (c⁻¹ • y) i = y i := mul_inv_cancel_left₀ hc_pos.ne' (y i)
    rw [Set.mem_Icc, hsmul]
    exact ⟨by linarith, by linarith⟩

/-- For any stretch factor $c \in \mathbb{R}$ and nonnegative elastic radius $r \ge 0$, the cube
center $0$ is a fixed point of `elasticCubeDiagonalMap c r` in `euclideanUnitCube`. -/
lemma zero_mem_multivaluedFixedPoints_elasticCubeDiagonalMap (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈
      multivaluedFixedPoints euclideanUnitCube (elasticCubeDiagonalMap c r) :=
  ⟨zero_mem_euclideanUnitCube, fun _ ↦ ⟨by simp [hr], by simp [hr]⟩⟩

/-- Under pure symmetric diagonal stretching ($c > 1$, $r = 0$), the center $0$ is the unique
fixed point of `elasticCubeDiagonalMap c 0` in `euclideanUnitCube`. -/
theorem multivaluedFixedPoints_elasticCubeDiagonalMap_eq_singleton_zero {c : ℝ} (hc : 1 < c) :
    multivaluedFixedPoints euclideanUnitCube (elasticCubeDiagonalMap c 0) = {0} := by
  ext x
  rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, ?_⟩
  · ext i
    have hxi := hx.2 i
    simp only [sub_zero, add_zero, Set.mem_Icc] at hxi
    have h0 : x i = 0 := by nlinarith [hxi.1, hxi.2]
    simpa using h0
  · rintro rfl
    exact zero_mem_multivaluedFixedPoints_elasticCubeDiagonalMap c le_rfl

/-- Fixed-point existence for symmetric outward diagonal stretching (`1 ≤ c`, `0 ≤ r`) of the
three-dimensional unit cube via `exists_fixedPt_of_subset_multivaluedImage`. -/
theorem exists_fixedPt_elasticCubeDiagonalMap {c r : ℝ} (hc : 1 ≤ c) (hr : 0 ≤ r) :
    ∃ x₀ ∈ euclideanUnitCube, x₀ ∈ elasticCubeDiagonalMap c r x₀ :=
  exists_fixedPt_of_subset_multivaluedImage euclideanUnitCube_nonempty convex_euclideanUnitCube
    isCompact_euclideanUnitCube
    ((isConvexMultivalued_elasticCubeDiagonalMap c r).isConvexMultivaluedOn _)
    (upperHemicontinuousOn_elasticCubeDiagonalMap c r)
    (fun x _ ↦ isCompact_elasticCubeDiagonalMap c r x)
    (euclideanUnitCube_subset_multivaluedImage hc hr)

end IntendedDomainBenchmarks

end Papers.«arxiv_1704_04430»
