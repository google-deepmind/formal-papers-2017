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

public import PaperLib.Topology.FixedPoint.FanGlicksberg
public import PaperLib.Topology.FixedPoint.Nadler
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging

/-!
# Foundations for Commutative Set-Valued Mappings and Nonexpansive Retracts

This module introduces the foundational definitions, equivalence APIs, topological/metric bridges,
open-problem predicates, and concrete witness examples on $\mathbb{R}$ for set-valued fixed-point
theorems on locally convex spaces and metric spaces.

## Main declarations

- `Papers.arxiv_1707_06098.setComp`, `Papers.arxiv_1707_06098.mem_setComp_iff`,
  `Papers.arxiv_1707_06098.setComp_mapsTo`, `Papers.arxiv_1707_06098.setComp_singleton_left`,
  `Papers.arxiv_1707_06098.setComp_singleton_right`, `Papers.arxiv_1707_06098.setComp_mono`:
  composition of set-valued mappings and its membership and monotonicity calculus.
- `Papers.arxiv_1707_06098.IsCommutativeOn`, `Papers.arxiv_1707_06098.CommutesRightOn`,
  `Papers.arxiv_1707_06098.isCommutativeOn_iff_commutesRightOn`: commutativity and
  right-commutativity of set-valued mappings on a subset $C$.
- `Papers.arxiv_1707_06098.IsConvexSetValuedOn`,
  `Papers.arxiv_1707_06098.IsConvexSetValuedOn.convex_apply`,
  `Papers.arxiv_1707_06098.isConvexSetValuedOn_iff_convex_graph`: convex set-valued mappings on $C$
  and their graph characterization.
- `Papers.arxiv_1707_06098.multivaluedFixedPtsOn`,
  `Papers.arxiv_1707_06098.mem_multivaluedFixedPtsOn_iff_isKakutaniFixedPtOn`,
  `Papers.arxiv_1707_06098.mem_multivaluedFixedPtsOn_iff_isMultivaluedFixedPt`,
  `Papers.arxiv_1707_06098.multivaluedFixedPtsOn_singleton_eq`,
  `Papers.arxiv_1707_06098.isClosed_multivaluedFixedPtsOn`,
  `Papers.arxiv_1707_06098.isCompact_multivaluedFixedPtsOn`: fixed-point loci on $C$, bridging
  `IsKakutaniFixedPtOn`, `Function.IsMultivaluedFixedPt`, and `fixedPointsOn`.
- `Papers.arxiv_1707_06098.upperHemicontinuousOn_iff_open_mem`,
  `Papers.arxiv_1707_06098.IsSetValuedNonexpansiveOn`,
  `Papers.arxiv_1707_06098.IsSetValuedNonexpansiveOn.upperHemicontinuousOn_of_isCompact`,
  `Papers.arxiv_1707_06098.IsSetValuedNonexpansiveOn.upperHemicontinuousOn_of_mapsTo_isCompact`:
  Hausdorff nonexpansive set-valued mappings and upper hemicontinuity bridges.
- `Papers.arxiv_1707_06098.IsRetractionOn`, `Papers.arxiv_1707_06098.IsRetractOf`,
  `Papers.arxiv_1707_06098.IsNonexpansiveRetractOf`, `Papers.arxiv_1707_06098.clampIcc`,
  `Papers.arxiv_1707_06098.isNonexpansiveRetractOf_Icc`: retractions, nonexpansive retracts, and
  explicit 1D clamping onto compact real intervals.
- `Papers.arxiv_1707_06098.MarkovKakutaniSetValuedProperty`,
  `Papers.arxiv_1707_06098.ExpandingSubspaceCodimZeroProperty`: open-problem predicates for
  infinite commutative convex set-valued families and codimension-zero expanding mappings.
- `Papers.arxiv_1707_06098.commutesRightOn_Icc_third_const`,
  `Papers.arxiv_1707_06098.not_isCommutativeOn_Icc_third_const`,
  `Papers.arxiv_1707_06098.convex_apply_Icc_step`,
  `Papers.arxiv_1707_06098.not_isConvexSetValuedOn_Icc_step`: non-vacuity and sharpness witnesses
  on $\mathbb{R}$.

## Source correspondence

- Source preprint: `arXiv:1707.06098v2` (`main.tex`, Section 1, lines 68–100 and 126–135).
-/

public section

namespace Papers.arxiv_1707_06098

section SetValuedComposition

variable {X : Type*}

/-- Composition of two set-valued mappings $T, S : X \to \mathcal{P}(X)$, defined pointwise by
$(T \circ S)(x) = \bigcup_{y \in S(x)} T(y)$. -/
@[expose]
def setComp (T S : X → Set X) (x : X) : Set X :=
  ⋃ y ∈ S x, T y

/-- Definitional unfolding of `setComp`. -/
lemma setComp_def (T S : X → Set X) (x : X) :
    setComp T S x = ⋃ y ∈ S x, T y := rfl

/-- Membership characterization for set-valued composition `setComp`. -/
@[simp, grind =]
lemma mem_setComp_iff {T S : X → Set X} {x z : X} :
    z ∈ setComp T S x ↔ ∃ y ∈ S x, z ∈ T y := by
  simp only [setComp, Set.mem_iUnion, exists_prop]

/-- If $S(x) \subseteq C$ for all $x \in C$ and $T(x) \subseteq C$ for all $x \in C$, then
$(T \circ S)(x) \subseteq C$ for all $x \in C$. -/
lemma setComp_mapsTo {C : Set X} {T S : X → Set X}
    (hT : ∀ x ∈ C, T x ⊆ C) (hS : ∀ x ∈ C, S x ⊆ C) :
    ∀ x ∈ C, setComp T S x ⊆ C := by
  intro x hx z hz
  rcases mem_setComp_iff.mp hz with ⟨y, hyS, hzT⟩
  exact hT y (hS x hx hyS) hzT

/-- General domain-codomain invariance for set-valued composition: if $S$ maps $C$ into subsets
of $D$ and $T$ maps $D$ into subsets of $E$, then $T \circ S$ maps $C$ into subsets of $E$. -/
lemma setComp_mapsTo_of_subset {C D E : Set X} {T S : X → Set X}
    (hT : ∀ y ∈ D, T y ⊆ E) (hS : ∀ x ∈ C, S x ⊆ D) :
    ∀ x ∈ C, setComp T S x ⊆ E := by
  intro x hx z hz
  rcases mem_setComp_iff.mp hz with ⟨y, hyS, hzT⟩
  exact hT y (hS x hx hyS) hzT

/-- Left composition with a single-valued map $y \mapsto \{f(y)\}$ equals the image under $f$. -/
lemma setComp_singleton_left (f : X → X) (S : X → Set X) (x : X) :
    setComp (fun y ↦ {f y}) S x = f '' S x := by
  ext z
  simp only [mem_setComp_iff, Set.mem_singleton_iff, Set.mem_image, eq_comm]

/-- Right composition with a single-valued map $y \mapsto \{g(y)\}$ equals evaluation at $g(x)$. -/
lemma setComp_singleton_right (T : X → Set X) (g : X → X) (x : X) :
    setComp T (fun y ↦ {g y}) x = T (g x) := by
  ext z
  simp

/-- Pointwise monotonicity of set-valued composition `setComp`. -/
lemma setComp_mono {T₁ T₂ S₁ S₂ : X → Set X} {x : X}
    (hT : ∀ y ∈ S₁ x, T₁ y ⊆ T₂ y) (hS : S₁ x ⊆ S₂ x) :
    setComp T₁ S₁ x ⊆ setComp T₂ S₂ x := by
  intro z hz
  rcases mem_setComp_iff.mp hz with ⟨y, hyS₁, hzT₁⟩
  exact mem_setComp_iff.mpr ⟨y, hS hyS₁, hT y hyS₁ hzT₁⟩

end SetValuedComposition

section CommutativeSetValuedMaps

variable {X : Type*}

/-- Two set-valued mappings $T, S : X \to \mathcal{P}(X)$ commute on $C \subseteq X$ if
$(T \circ S)(x) = (S \circ T)(x)$ for every $x \in C$. -/
@[expose]
def IsCommutativeOn (C : Set X) (T S : X → Set X) : Prop :=
  ∀ x ∈ C, setComp T S x = setComp S T x

/-- Definitional unfolding of `IsCommutativeOn`. -/
lemma isCommutativeOn_def (C : Set X) (T S : X → Set X) :
    IsCommutativeOn C T S = (∀ x ∈ C, setComp T S x = setComp S T x) := rfl

/-- Characterization of `IsCommutativeOn`. -/
@[simp, grind =]
lemma isCommutativeOn_iff {C : Set X} {T S : X → Set X} :
    IsCommutativeOn C T S ↔ ∀ x ∈ C, setComp T S x = setComp S T x := Iff.rfl

/-- Symmetry of commutativity `IsCommutativeOn` on $C$. -/
lemma IsCommutativeOn.symm {C : Set X} {T S : X → Set X} (h : IsCommutativeOn C T S) :
    IsCommutativeOn C S T :=
  fun x hx ↦ (h x hx).symm

/-- Pointwise set equality from `IsCommutativeOn` at $x \in C$. -/
lemma IsCommutativeOn.eq_of_mem {C : Set X} {T S : X → Set X} (h : IsCommutativeOn C T S)
    {x : X} (hx : x ∈ C) : setComp T S x = setComp S T x :=
  h x hx

/-- Single-valued mappings $x \mapsto \{f(x)\}$ and $x \mapsto \{g(x)\}$ commute on $C$ if and
only if $f(g(x)) = g(f(x))$ for all $x \in C$. -/
lemma isCommutativeOn_singleton_iff {C : Set X} {f g : X → X} :
    IsCommutativeOn C (fun x ↦ {f x}) (fun x ↦ {g x}) ↔ ∀ x ∈ C, f (g x) = g (f x) := by
  simp [isCommutativeOn_iff, setComp_singleton_right]

/-- A set-valued mapping $T$ commutes with $S$ on the right on $C \subseteq X$ if
$(S \circ T)(x) \subseteq (T \circ S)(x)$ for every $x \in C$. -/
@[expose]
def CommutesRightOn (C : Set X) (T S : X → Set X) : Prop :=
  ∀ x ∈ C, setComp S T x ⊆ setComp T S x

/-- Definitional unfolding of `CommutesRightOn`. -/
lemma commutesRightOn_def (C : Set X) (T S : X → Set X) :
    CommutesRightOn C T S = (∀ x ∈ C, setComp S T x ⊆ setComp T S x) := rfl

/-- Characterization of `CommutesRightOn`. -/
@[simp, grind =]
lemma commutesRightOn_iff {C : Set X} {T S : X → Set X} :
    CommutesRightOn C T S ↔ ∀ x ∈ C, setComp S T x ⊆ setComp T S x := Iff.rfl

/-- Pointwise set inclusion from `CommutesRightOn` at $x \in C$. -/
lemma CommutesRightOn.subset_of_mem {C : Set X} {T S : X → Set X} (h : CommutesRightOn C T S)
    {x : X} (hx : x ∈ C) : setComp S T x ⊆ setComp T S x :=
  h x hx

/-- Every pair of commutative mappings on $C$ commutes on the right on $C$. -/
lemma IsCommutativeOn.commutesRightOn {C : Set X} {T S : X → Set X} (h : IsCommutativeOn C T S) :
    CommutesRightOn C T S :=
  fun x hx ↦ (h x hx).symm.subset

/-- Two set-valued mappings commute on $C$ if and only if each commutes with the other on the right
on $C$. -/
lemma isCommutativeOn_iff_commutesRightOn {C : Set X} {T S : X → Set X} :
    IsCommutativeOn C T S ↔ CommutesRightOn C T S ∧ CommutesRightOn C S T :=
  ⟨fun h ↦ ⟨h.commutesRightOn, h.symm.commutesRightOn⟩,
   fun ⟨h₁, h₂⟩ x hx ↦ Set.Subset.antisymm (h₂ x hx) (h₁ x hx)⟩

end CommutativeSetValuedMaps

section ConvexSetValuedMaps

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A set-valued mapping $T : E \to \mathcal{P}(E)$ is convex on $C \subseteq E$ if for all
$x, y \in C$, $t \in T(x)$, $z \in T(y)$, and $r \in (0, 1)$, one has
$r t + (1 - r) z \in T(r x + (1 - r) y)$. -/
@[expose]
def IsConvexSetValuedOn (C : Set E) (T : E → Set E) : Prop :=
  ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t⦄, t ∈ T x → ∀ ⦃z⦄, z ∈ T y →
    ∀ ⦃r : ℝ⦄, 0 < r → r < 1 → r • t + (1 - r) • z ∈ T (r • x + (1 - r) • y)

/-- Definitional unfolding of `IsConvexSetValuedOn`. -/
lemma isConvexSetValuedOn_def (C : Set E) (T : E → Set E) :
    IsConvexSetValuedOn C T =
      (∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t⦄, t ∈ T x → ∀ ⦃z⦄, z ∈ T y →
        ∀ ⦃r : ℝ⦄, 0 < r → r < 1 → r • t + (1 - r) • z ∈ T (r • x + (1 - r) • y)) := rfl

/-- Characterization of `IsConvexSetValuedOn`. -/
@[simp, grind =]
lemma isConvexSetValuedOn_iff {C : Set E} {T : E → Set E} :
    IsConvexSetValuedOn C T ↔
      ∀ ⦃x⦄, x ∈ C → ∀ ⦃y⦄, y ∈ C → ∀ ⦃t⦄, t ∈ T x → ∀ ⦃z⦄, z ∈ T y →
        ∀ ⦃r : ℝ⦄, 0 < r → r < 1 → r • t + (1 - r) • z ∈ T (r • x + (1 - r) • y) := Iff.rfl

/-- Endpoint-inclusive convex combination property for a convex set-valued mapping on $C$. -/
lemma IsConvexSetValuedOn.mem_combo_of_nonneg {C : Set E} {T : E → Set E}
    (hT : IsConvexSetValuedOn C T) {x y t z : E} (hx : x ∈ C) (hy : y ∈ C)
    (ht : t ∈ T x) (hz : z ∈ T y) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    a • t + b • z ∈ T (a • x + b • y) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    simpa [hb1] using hz
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    simpa [ha1] using ht
  have ha_lt : a < 1 := by linarith
  have hb_eq : b = 1 - a := by linarith
  simpa [hb_eq] using hT hx hy ht hz ha_pos ha_lt

/-- Every value $T(x)$ ($x \in C$) of a convex set-valued mapping on $C$ is a convex set. -/
lemma IsConvexSetValuedOn.convex_apply {C : Set E} {T : E → Set E}
    (hT : IsConvexSetValuedOn C T) {x : E} (hx : x ∈ C) : Convex ℝ (T x) := by
  intro t ht z hz a b ha hb hab
  have hmem := hT.mem_combo_of_nonneg hx hx ht hz ha hb hab
  rwa [← add_smul, hab, one_smul] at hmem

/-- On a convex set $C \subseteq E$, a set-valued mapping $T$ is convex on $C$ if and only if
its graph $\{(x, y) \in E \times E \mid x \in C \wedge y \in T(x)\}$ is convex in $E \times E$. -/
lemma isConvexSetValuedOn_iff_convex_graph {C : Set E} (hC : Convex ℝ C) {T : E → Set E} :
    IsConvexSetValuedOn C T ↔ Convex ℝ {p : E × E | p.1 ∈ C ∧ p.2 ∈ T p.1} := by
  constructor
  · intro hT p hp q hq a b ha hb hab
    exact ⟨hC hp.1 hq.1 ha hb hab, hT.mem_combo_of_nonneg hp.1 hq.1 hp.2 hq.2 ha hb hab⟩
  · intro hG x hx y hy t ht z hz r hr0 hr1
    have hmem := hG (x := (x, t)) ⟨hx, ht⟩ (y := (y, z)) ⟨hy, hz⟩ hr0.le
      (sub_nonneg.mpr hr1.le) (add_sub_cancel r 1)
    exact hmem.2

/-- On a convex set $C \subseteq E$, a correspondence $T$ mapping $C$ into subsets of $C$ is
convex on $C$ if and only if its ambient graph `correspondenceGraphOn C T` is convex in
$E \times E$. -/
lemma isConvexSetValuedOn_iff_convex_correspondenceGraphOn {C : Set E} (hC : Convex ℝ C)
    {T : E → Set E} (hT_sub : ∀ x ∈ C, T x ⊆ C) :
    IsConvexSetValuedOn C T ↔ Convex ℝ (correspondenceGraphOn C T) := by
  have heq : correspondenceGraphOn C T = {p : E × E | p.1 ∈ C ∧ p.2 ∈ T p.1} := by
    ext p
    rw [mem_correspondenceGraphOn_iff, Set.mem_ofPred_eq]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h3⟩ ↦ ⟨h1, hT_sub p.1 h1 h3, h3⟩⟩
  rw [heq]
  exact isConvexSetValuedOn_iff_convex_graph hC

end ConvexSetValuedMaps

section MultivaluedFixedPoints

/-- The fixed-point locus of a set-valued mapping $T : X \to \mathcal{P}(X)$ on a subset
$C \subseteq X$, given by $\{x \in C \mid x \in T(x)\}$. -/
@[expose]
def multivaluedFixedPtsOn {X : Type*} (C : Set X) (T : X → Set X) : Set X :=
  {x ∈ C | x ∈ T x}

/-- Definitional unfolding of `multivaluedFixedPtsOn`. -/
lemma multivaluedFixedPtsOn_def {X : Type*} (C : Set X) (T : X → Set X) :
    multivaluedFixedPtsOn C T = {x ∈ C | x ∈ T x} := rfl

/-- Membership characterization of `multivaluedFixedPtsOn`. -/
@[simp, grind =]
lemma mem_multivaluedFixedPtsOn_iff {X : Type*} {C : Set X} {T : X → Set X} {x : X} :
    x ∈ multivaluedFixedPtsOn C T ↔ x ∈ C ∧ x ∈ T x := Iff.rfl

/-- The fixed-point locus `multivaluedFixedPtsOn C T` is a subset of $C$. -/
lemma multivaluedFixedPtsOn_subset {X : Type*} (C : Set X) (T : X → Set X) :
    multivaluedFixedPtsOn C T ⊆ C :=
  fun _ hx ↦ hx.1

/-- Membership in `multivaluedFixedPtsOn C T` coincides with `IsKakutaniFixedPtOn C T`. -/
lemma mem_multivaluedFixedPtsOn_iff_isKakutaniFixedPtOn {X : Type*} {C : Set X} {T : X → Set X}
    {x : X} : x ∈ multivaluedFixedPtsOn C T ↔ IsKakutaniFixedPtOn C T x := by
  rw [mem_multivaluedFixedPtsOn_iff, isKakutaniFixedPtOn_iff]

/-- Membership in `multivaluedFixedPtsOn C T` coincides with $x \in C$ and
`Function.IsMultivaluedFixedPt T x`. -/
lemma mem_multivaluedFixedPtsOn_iff_isMultivaluedFixedPt {X : Type*} {C : Set X} {T : X → Set X}
    {x : X} : x ∈ multivaluedFixedPtsOn C T ↔ x ∈ C ∧ Function.IsMultivaluedFixedPt T x := by
  rw [mem_multivaluedFixedPtsOn_iff, Function.isMultivaluedFixedPt_iff]

/-- For a single-valued map $f : X \to X$, `multivaluedFixedPtsOn C (fun y ↦ {f y})` equals
`fixedPointsOn C f`. -/
lemma multivaluedFixedPtsOn_singleton_eq {X : Type*} (C : Set X) (f : X → X) :
    multivaluedFixedPtsOn C (fun y ↦ {f y}) = fixedPointsOn C f := by
  ext x
  rw [mem_multivaluedFixedPtsOn_iff, mem_fixedPointsOn_iff, Set.mem_singleton_iff,
    Function.IsFixedPt, eq_comm]

/-- If $C$ is convex and $T$ is a convex set-valued mapping on $C$, then `multivaluedFixedPtsOn C T`
is convex. -/
lemma IsConvexSetValuedOn.convex_multivaluedFixedPtsOn {E : Type*} [AddCommGroup E] [Module ℝ E]
    {C : Set E} (hC : Convex ℝ C) {T : E → Set E} (hT : IsConvexSetValuedOn C T) :
    Convex ℝ (multivaluedFixedPtsOn C T) := by
  intro x hx y hy a b ha hb hab
  exact ⟨hC hx.1 hy.1 ha hb hab, hT.mem_combo_of_nonneg hx.1 hy.1 hx.2 hy.2 ha hb hab⟩

/-- If $C \subseteq X$ is closed and $T : X \to \mathcal{P}(X)$ has a closed graph on $C$, then
`multivaluedFixedPtsOn C T` is closed in $X$. -/
theorem isClosed_multivaluedFixedPtsOn {X : Type*} [TopologicalSpace X] {C : Set X}
    {T : X → Set X} (hC : IsClosed C) (hT : HasClosedGraphOn C T) :
    IsClosed (multivaluedFixedPtsOn C T) := by
  have hG : IsClosed (correspondenceGraphOn C T) :=
    (hasClosedGraphOn_iff_isClosed_correspondenceGraphOn hC).mp hT
  have hpre : (fun x : X ↦ (x, x)) ⁻¹' correspondenceGraphOn C T = multivaluedFixedPtsOn C T := by
    ext x
    simp [mem_correspondenceGraphOn_iff, mem_multivaluedFixedPtsOn_iff]
  rw [← hpre]
  exact hG.preimage (continuous_id.prodMk continuous_id)

/-- In a Hausdorff space, if $C$ is compact and $T : X \to \mathcal{P}(X)$ is upper
hemicontinuous on $C$ with closed values contained in $C$, then `multivaluedFixedPtsOn C T` is
closed in $X$. -/
theorem isClosed_multivaluedFixedPtsOn_of_upperHemicontinuousOn {X : Type*} [TopologicalSpace X]
    [T2Space X] {C : Set X} {T : X → Set X} (hC : IsCompact C)
    (hT_uhc : UpperHemicontinuousOn T C) (hT_closed : ∀ x ∈ C, IsClosed (T x))
    (hT_sub : ∀ x ∈ C, T x ⊆ C) :
    IsClosed (multivaluedFixedPtsOn C T) :=
  isClosed_multivaluedFixedPtsOn hC.isClosed
    ((hasClosedGraphOn_iff_upperHemicontinuousOn hC hT_sub).mpr ⟨hT_uhc, hT_closed⟩)

/-- In a Hausdorff space, if $C$ is compact and $T$ has a closed graph on $C$, then
`multivaluedFixedPtsOn C T` is compact. -/
theorem isCompact_multivaluedFixedPtsOn {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    {T : X → Set X} (hC : IsCompact C) (hT : HasClosedGraphOn C T) :
    IsCompact (multivaluedFixedPtsOn C T) :=
  hC.of_isClosed_subset (isClosed_multivaluedFixedPtsOn hC.isClosed hT)
    (multivaluedFixedPtsOn_subset C T)

/-- In a Hausdorff space, if $C$ is compact and $T$ is upper hemicontinuous on $C$ with closed
values contained in $C$, then `multivaluedFixedPtsOn C T` is compact. -/
theorem isCompact_multivaluedFixedPtsOn_of_upperHemicontinuousOn {X : Type*} [TopologicalSpace X]
    [T2Space X] {C : Set X} {T : X → Set X} (hC : IsCompact C)
    (hT_uhc : UpperHemicontinuousOn T C) (hT_closed : ∀ x ∈ C, IsClosed (T x))
    (hT_sub : ∀ x ∈ C, T x ⊆ C) :
    IsCompact (multivaluedFixedPtsOn C T) :=
  hC.of_isClosed_subset
    (isClosed_multivaluedFixedPtsOn_of_upperHemicontinuousOn hC hT_uhc hT_closed hT_sub)
    (multivaluedFixedPtsOn_subset C T)

end MultivaluedFixedPoints

section SetValuedNonexpansiveMaps

/-- Open-set neighborhood characterization of `UpperHemicontinuousOn` matching the classical
formulation: for every open set $V$ and every $x \in C$ with $T(x) \subseteq V$, there exists an
open set $U$ containing $x$ such that $T(y) \subseteq V$ for all $y \in C \cap U$. -/
theorem upperHemicontinuousOn_iff_open_mem {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {C : Set E} {T : E → Set F} :
    UpperHemicontinuousOn T C ↔
      ∀ V : Set F, IsOpen V → ∀ x ∈ C, T x ⊆ V →
        ∃ U : Set E, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ C ∩ U, T y ⊆ V := by
  rw [upperHemicontinuousOn_iff_exists_open]
  refine ⟨fun h V hV x hx hTV ↦ ?_, fun h x hx V hV hTV ↦ ?_⟩
  · obtain ⟨U, hUo, hxU, hsub⟩ := h x hx V hV hTV
    exact ⟨U, hUo, hxU, fun y ⟨hyC, hyU⟩ ↦ hsub y hyC hyU⟩
  · obtain ⟨U, hUo, hxU, hsub⟩ := h V hV x hx hTV
    exact ⟨U, hUo, hxU, fun y hyC hyU ↦ hsub y ⟨hyC, hyU⟩⟩

/-- A set-valued mapping $T : X \to \mathcal{P}(X)$ on a pseudometric space is nonexpansive on
$C \subseteq X$ if $T(x)$ is closed-bounded for all $x \in C$ and
$H(T(x), T(y)) \le d(x, y)$ for all $x, y \in C$. -/
@[expose]
def IsSetValuedNonexpansiveOn {X : Type*} [PseudoMetricSpace X] (C : Set X) (T : X → Set X) :
    Prop :=
  (∀ x ∈ C, Metric.IsClosedBounded (T x)) ∧
    ∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffDist (T x) (T y) ≤ dist x y

/-- Definitional unfolding of `IsSetValuedNonexpansiveOn`. -/
lemma isSetValuedNonexpansiveOn_def {X : Type*} [PseudoMetricSpace X] (C : Set X)
    (T : X → Set X) :
    IsSetValuedNonexpansiveOn C T =
      ((∀ x ∈ C, Metric.IsClosedBounded (T x)) ∧
        ∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffDist (T x) (T y) ≤ dist x y) := rfl

/-- Characterization of `IsSetValuedNonexpansiveOn`. -/
@[simp, grind =]
lemma isSetValuedNonexpansiveOn_iff {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → Set X} :
    IsSetValuedNonexpansiveOn C T ↔
      (∀ x ∈ C, Metric.IsClosedBounded (T x)) ∧
        ∀ x ∈ C, ∀ y ∈ C, Metric.hausdorffDist (T x) (T y) ≤ dist x y := Iff.rfl

/-- Every value $T(x)$ ($x \in C$) of a set-valued nonexpansive mapping on $C$ is closed-bounded. -/
lemma IsSetValuedNonexpansiveOn.isClosedBounded {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T) {x : X} (hx : x ∈ C) :
    Metric.IsClosedBounded (T x) :=
  hT.1 x hx

/-- Every value $T(x)$ ($x \in C$) of a set-valued nonexpansive mapping on $C$ is nonempty. -/
lemma IsSetValuedNonexpansiveOn.nonempty {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T) {x : X} (hx : x ∈ C) :
    (T x).Nonempty :=
  (hT.isClosedBounded hx).nonempty

/-- Every value $T(x)$ ($x \in C$) of a set-valued nonexpansive mapping on $C$ is closed. -/
lemma IsSetValuedNonexpansiveOn.isClosed {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T) {x : X} (hx : x ∈ C) :
    IsClosed (T x) :=
  (hT.isClosedBounded hx).isClosed

/-- Every value $T(x)$ ($x \in C$) of a set-valued nonexpansive mapping on $C$ is bounded. -/
lemma IsSetValuedNonexpansiveOn.isBounded {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T) {x : X} (hx : x ∈ C) :
    Bornology.IsBounded (T x) :=
  (hT.isClosedBounded hx).isBounded

/-- Hausdorff nonexpansivity bound on $C$ for `IsSetValuedNonexpansiveOn`. -/
lemma IsSetValuedNonexpansiveOn.hausdorffDist_le {X : Type*} [PseudoMetricSpace X] {C : Set X}
    {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T) {x y : X} (hx : x ∈ C) (hy : y ∈ C) :
    Metric.hausdorffDist (T x) (T y) ≤ dist x y :=
  hT.2 x hx y hy

/-- In a $T_1$ pseudometric space, a singleton mapping $x \mapsto \{f(x)\}$ is set-valued
nonexpansive on $C$ if and only if $d(f(x), f(y)) \le d(x, y)$ for all $x, y \in C$. -/
lemma isSetValuedNonexpansiveOn_singleton_iff {X : Type*} [PseudoMetricSpace X] [T1Space X]
    {C : Set X} {f : X → X} :
    IsSetValuedNonexpansiveOn C (fun x ↦ {f x}) ↔
      ∀ x ∈ C, ∀ y ∈ C, dist (f x) (f y) ≤ dist x y := by
  simp [isSetValuedNonexpansiveOn_iff, Metric.isClosedBounded_singleton,
    Metric.hausdorffDist_singleton]

/-- In a normed additive commutative group, a singleton mapping $x \mapsto \{f(x)\}$ is set-valued
nonexpansive on $C$ if and only if $f$ satisfies `IsNonexpansiveOn C f`. -/
lemma isSetValuedNonexpansiveOn_singleton_normed_iff {E : Type*} [NormedAddCommGroup E]
    {C : Set E} {f : E → E} :
    IsSetValuedNonexpansiveOn C (fun x ↦ {f x}) ↔ IsNonexpansiveOn C f := by
  rw [isSetValuedNonexpansiveOn_singleton_iff, isNonexpansiveOn_iff]
  simp only [dist_eq_norm]

/-- Every set-valued nonexpansive mapping on $C$ with compact values on $C$ is upper
hemicontinuous on $C$. -/
theorem IsSetValuedNonexpansiveOn.upperHemicontinuousOn_of_isCompact {X : Type*}
    [PseudoMetricSpace X] {C : Set X} {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T)
    (hcpt : ∀ x ∈ C, IsCompact (T x)) :
    UpperHemicontinuousOn T C := by
  rw [upperHemicontinuousOn_iff_exists_open]
  intro x hx U hU hTU
  obtain ⟨r, hr_pos, hr_lt⟩ := Metric.exists_pos_forall_lt_edist (hcpt x hx)
    hU.isClosed_compl (Set.disjoint_compl_right_iff_subset.mpr hTU)
  refine ⟨Metric.ball x (r : ℝ), Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
    fun y hyC hyB w hwTy ↦ ?_⟩
  have hH : Metric.hausdorffDist (T y) (T x) < (r : ℝ) :=
    (hT.hausdorffDist_le hyC hx).trans_lt (Metric.mem_ball.mp hyB)
  obtain ⟨z, hzTx, hdist⟩ := (hT.isClosedBounded hyC).exists_dist_lt_of_hausdorffDist_lt
    (hT.isClosedBounded hx) hwTy hH
  by_contra hwU
  have hlt_edist := hr_lt z hzTx w hwU
  have hpos : 0 < dist z w := by
    rw [edist_dist] at hlt_edist
    exact ENNReal.ofReal_pos.mp ((ENNReal.coe_pos.mpr hr_pos).trans hlt_edist)
  rw [edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_lt_ofReal_iff hpos] at hlt_edist
  rw [dist_comm] at hdist
  exact lt_asymm hdist hlt_edist

/-- If $C$ is compact and $T$ is set-valued nonexpansive on $C$ with $T(x) \subseteq C$ for all
$x \in C$, then $T$ is upper hemicontinuous on $C$. -/
theorem IsSetValuedNonexpansiveOn.upperHemicontinuousOn_of_mapsTo_isCompact {X : Type*}
    [PseudoMetricSpace X] {C : Set X} {T : X → Set X} (hT : IsSetValuedNonexpansiveOn C T)
    (hC : IsCompact C) (hT_sub : ∀ x ∈ C, T x ⊆ C) :
    UpperHemicontinuousOn T C :=
  hT.upperHemicontinuousOn_of_isCompact
    fun x hx ↦ hC.of_isClosed_subset (hT.isClosed hx) (hT_sub x hx)

end SetValuedNonexpansiveMaps

section RetractionsAndNonexpansiveRetracts

variable {X : Type*}

/-- A mapping $R : X \to X$ is a retraction from $C \subseteq X$ onto $D \subseteq X$ if
$R(x) \in D$ for all $x \in C$ and $R(x) = x$ for all $x \in D$. -/
@[expose]
def IsRetractionOn (C D : Set X) (R : X → X) : Prop :=
  (∀ x ∈ C, R x ∈ D) ∧ ∀ x ∈ D, R x = x

/-- Definitional unfolding of `IsRetractionOn`. -/
lemma isRetractionOn_def (C D : Set X) (R : X → X) :
    IsRetractionOn C D R = ((∀ x ∈ C, R x ∈ D) ∧ ∀ x ∈ D, R x = x) := rfl

/-- Characterization of `IsRetractionOn`. -/
@[simp, grind =]
lemma isRetractionOn_iff {C D : Set X} {R : X → X} :
    IsRetractionOn C D R ↔ (∀ x ∈ C, R x ∈ D) ∧ ∀ x ∈ D, R x = x := Iff.rfl

/-- A retraction `IsRetractionOn C D R` maps $C$ into $D$. -/
lemma IsRetractionOn.mapsTo {C D : Set X} {R : X → X} (h : IsRetractionOn C D R) :
    Set.MapsTo R C D :=
  h.1

/-- A retraction `IsRetractionOn C D R` fixes every point of $D$. -/
lemma IsRetractionOn.eq_self {C D : Set X} {R : X → X} (h : IsRetractionOn C D R)
    {x : X} (hx : x ∈ D) : R x = x :=
  h.2 x hx

/-- A retraction `IsRetractionOn C D R` is idempotent on $C$: $R(R(x)) = R(x)$ for all
$x \in C$. -/
lemma IsRetractionOn.idempotent {C D : Set X} {R : X → X} (h : IsRetractionOn C D R)
    {x : X} (hx : x ∈ C) : R (R x) = R x :=
  h.2 (R x) (h.1 x hx)

/-- A subset $D \subseteq X$ is a retract of $C \subseteq X$ if $D$ is nonempty, $D \subseteq C$,
and there exists a retraction $R$ from $C$ onto $D$. -/
@[expose]
def IsRetractOf (D C : Set X) : Prop :=
  D.Nonempty ∧ D ⊆ C ∧ ∃ R : X → X, IsRetractionOn C D R

/-- Definitional unfolding of `IsRetractOf`. -/
lemma isRetractOf_def (D C : Set X) :
    IsRetractOf D C = (D.Nonempty ∧ D ⊆ C ∧ ∃ R : X → X, IsRetractionOn C D R) := rfl

/-- Characterization of `IsRetractOf`. -/
@[simp, grind =]
lemma isRetractOf_iff {D C : Set X} :
    IsRetractOf D C ↔ D.Nonempty ∧ D ⊆ C ∧ ∃ R : X → X, IsRetractionOn C D R := Iff.rfl

/-- Every retract of $C$ is nonempty. -/
lemma IsRetractOf.nonempty {D C : Set X} (h : IsRetractOf D C) : D.Nonempty := h.1

/-- Every retract of $C$ is a subset of $C$. -/
lemma IsRetractOf.subset {D C : Set X} (h : IsRetractOf D C) : D ⊆ C := h.2.1

/-- In a pseudometric space $X$, $D \subseteq X$ is a nonexpansive retract of $C \subseteq X$ if
$D$ is nonempty, $D \subseteq C$, and there exists a retraction $R$ from $C$ onto $D$ satisfying
$d(R(x), R(y)) \le d(x, y)$ for all $x, y \in C$. -/
@[expose]
def IsNonexpansiveRetractOf [PseudoMetricSpace X] (D C : Set X) : Prop :=
  D.Nonempty ∧ D ⊆ C ∧ ∃ R : X → X, IsRetractionOn C D R ∧
    ∀ x ∈ C, ∀ y ∈ C, dist (R x) (R y) ≤ dist x y

/-- Definitional unfolding of `IsNonexpansiveRetractOf`. -/
lemma isNonexpansiveRetractOf_def [PseudoMetricSpace X] (D C : Set X) :
    IsNonexpansiveRetractOf D C =
      (D.Nonempty ∧ D ⊆ C ∧ ∃ R : X → X, IsRetractionOn C D R ∧
        ∀ x ∈ C, ∀ y ∈ C, dist (R x) (R y) ≤ dist x y) := rfl

/-- Characterization of `IsNonexpansiveRetractOf`. -/
@[simp, grind =]
lemma isNonexpansiveRetractOf_iff [PseudoMetricSpace X] {D C : Set X} :
    IsNonexpansiveRetractOf D C ↔
      D.Nonempty ∧ D ⊆ C ∧ ∃ R : X → X, IsRetractionOn C D R ∧
        ∀ x ∈ C, ∀ y ∈ C, dist (R x) (R y) ≤ dist x y := Iff.rfl

/-- Every nonexpansive retract of $C$ is a retract of $C$. -/
lemma IsNonexpansiveRetractOf.isRetractOf [PseudoMetricSpace X] {D C : Set X}
    (h : IsNonexpansiveRetractOf D C) : IsRetractOf D C :=
  ⟨h.1, h.2.1, let ⟨R, hR, _⟩ := h.2.2; ⟨R, hR⟩⟩

/-- Every nonempty subset $C$ of a pseudometric space is a nonexpansive retract of itself. -/
lemma isNonexpansiveRetractOf_self [PseudoMetricSpace X] {C : Set X} (hC : C.Nonempty) :
    IsNonexpansiveRetractOf C C :=
  ⟨hC, Set.Subset.rfl, id, ⟨fun _ hx ↦ hx, fun _ _ ↦ rfl⟩, fun _ _ _ _ ↦ le_rfl⟩

/-- Clamping map $x \mapsto \max(a, \min(x, b))$ projecting $\mathbb{R}$ onto $[a, b]$. -/
@[expose]
def clampIcc (a b x : ℝ) : ℝ := max a (min x b)

/-- Definitional unfolding of `clampIcc`. -/
lemma clampIcc_def (a b x : ℝ) : clampIcc a b x = max a (min x b) := rfl

/-- When $a \le b$, `clampIcc a b x` always belongs to $[a, b]$. -/
lemma clampIcc_mem_Icc {a b : ℝ} (hab : a ≤ b) (x : ℝ) : clampIcc a b x ∈ Set.Icc a b :=
  ⟨le_max_left a _, max_le hab (min_le_right x b)⟩

/-- On $[a, b]$, `clampIcc a b` acts as the identity. -/
lemma clampIcc_eq_self {a b x : ℝ} (hx : x ∈ Set.Icc a b) : clampIcc a b x = x := by
  rw [clampIcc_def, min_eq_left hx.2, max_eq_right hx.1]

/-- The clamping map `clampIcc a b` is $1$-Lipschitz (nonexpansive) on $\mathbb{R}$. -/
lemma dist_clampIcc_le (a b x y : ℝ) : dist (clampIcc a b x) (clampIcc a b y) ≤ dist x y := by
  have hle (u v : ℝ) : clampIcc a b u - clampIcc a b v ≤ |u - v| := by
    rw [clampIcc_def, clampIcc_def]
    rcases le_total a (min u b) with hau | hua
    · rw [max_eq_right hau]
      have hsub : min u b - max a (min v b) ≤ min u b - min v b :=
        sub_le_sub_left (le_max_right a (min v b)) (min u b)
      refine hsub.trans ?_
      rcases le_total v b with hvb | hbv
      · rw [min_eq_left hvb]
        exact (sub_le_sub_right (min_le_left u b) v).trans (le_abs_self (u - v))
      · rw [min_eq_right hbv]
        exact (sub_nonpos.mpr (min_le_right u b)).trans (abs_nonneg (u - v))
    · rw [max_eq_left hua]
      exact (sub_nonpos.mpr (le_max_left a (min v b))).trans (abs_nonneg (u - v))
  rw [Real.dist_eq, Real.dist_eq]
  exact abs_sub_le_iff.mpr ⟨hle x y, by rw [abs_sub_comm]; exact hle y x⟩

/-- Any closed interval $[c, d] \subseteq C$ with $c \le d$ in $\mathbb{R}$ is a nonexpansive
retract of $C$. -/
theorem isNonexpansiveRetractOf_Icc {C : Set ℝ} {c d : ℝ} (hcd : c ≤ d)
    (hsub : Set.Icc c d ⊆ C) :
    IsNonexpansiveRetractOf (Set.Icc c d) C :=
  ⟨Set.nonempty_Icc.mpr hcd, hsub, clampIcc c d,
    ⟨fun x _ ↦ clampIcc_mem_Icc hcd x, fun _ hx ↦ clampIcc_eq_self hx⟩,
    fun x _ y _ ↦ dist_clampIcc_le c d x y⟩

end RetractionsAndNonexpansiveRetracts

section OpenProblems

/-- Predicate asserting the infinite-family Markov–Kakutani property for commutative convex
set-valued mappings on Hausdorff locally convex real topological vector spaces: for every such
space $E$, every indexed family of pairwise commutative upper hemicontinuous convex set-valued
mappings from a nonempty compact convex subset $C \subseteq E$ into $2^C$ with nonempty closed
values admits a common fixed point in $C$. -/
@[expose]
def MarkovKakutaniSetValuedProperty : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (ι : Type) (C : Set E) (T : ι → E → Set E),
    C.Nonempty → IsCompact C → Convex ℝ C →
    (∀ i, UpperHemicontinuousOn (T i) C) →
    (∀ i, IsConvexSetValuedOn C (T i)) →
    (∀ i, ∀ x ∈ C, (T i x).Nonempty) →
    (∀ i, ∀ x ∈ C, IsClosed (T i x)) →
    (∀ i, ∀ x ∈ C, T i x ⊆ C) →
    (∀ i j, IsCommutativeOn C (T i) (T j)) →
    ∃ x ∈ C, ∀ i, x ∈ T i x

/-- Definitional unfolding of `MarkovKakutaniSetValuedProperty`. -/
lemma markovKakutaniSetValuedProperty_def :
    MarkovKakutaniSetValuedProperty =
      (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (ι : Type) (C : Set E) (T : ι → E → Set E),
        C.Nonempty → IsCompact C → Convex ℝ C →
        (∀ i, UpperHemicontinuousOn (T i) C) →
        (∀ i, IsConvexSetValuedOn C (T i)) →
        (∀ i, ∀ x ∈ C, (T i x).Nonempty) →
        (∀ i, ∀ x ∈ C, IsClosed (T i x)) →
        (∀ i, ∀ x ∈ C, T i x ⊆ C) →
        (∀ i j, IsCommutativeOn C (T i) (T j)) →
        ∃ x ∈ C, ∀ i, x ∈ T i x) := rfl

/-- Characterization of `MarkovKakutaniSetValuedProperty`. -/
@[simp, grind =]
lemma markovKakutaniSetValuedProperty_iff :
    MarkovKakutaniSetValuedProperty ↔
      ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (ι : Type) (C : Set E) (T : ι → E → Set E),
        C.Nonempty → IsCompact C → Convex ℝ C →
        (∀ i, UpperHemicontinuousOn (T i) C) →
        (∀ i, IsConvexSetValuedOn C (T i)) →
        (∀ i, ∀ x ∈ C, (T i x).Nonempty) →
        (∀ i, ∀ x ∈ C, IsClosed (T i x)) →
        (∀ i, ∀ x ∈ C, T i x ⊆ C) →
        (∀ i j, IsCommutativeOn C (T i) (T j)) →
        ∃ x ∈ C, ∀ i, x ∈ T i x := Iff.rfl

/-- Predicate asserting the codimension-zero expanding-subspace fixed-point property across
Hausdorff locally convex real topological vector spaces: for every such space $E$, whenever
$C \subseteq E$ is nonempty, compact, and convex, $T : E \to \mathcal{P}(E)$ is upper
hemicontinuous on $C$ with nonempty compact convex values satisfying
$C \subseteq \bigcup_{x \in C} T(x)$ and $\mathrm{aff}(T(C)) = \mathrm{aff}(C)$
(codimension zero), $T$ admits a fixed point in $C$. -/
@[expose]
def ExpandingSubspaceCodimZeroProperty : Prop :=
  ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (C : Set E) (T : E → Set E),
    C.Nonempty → IsCompact C → Convex ℝ C →
    UpperHemicontinuousOn T C →
    (∀ x ∈ C, (T x).Nonempty) →
    (∀ x ∈ C, IsCompact (T x)) →
    (∀ x ∈ C, Convex ℝ (T x)) →
    (C ⊆ ⋃ x ∈ C, T x) →
    affineSpan ℝ (⋃ x ∈ C, T x) = affineSpan ℝ C →
    ∃ x ∈ C, x ∈ T x

/-- Definitional unfolding of `ExpandingSubspaceCodimZeroProperty`. -/
lemma expandingSubspaceCodimZeroProperty_def :
    ExpandingSubspaceCodimZeroProperty =
      (∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (C : Set E) (T : E → Set E),
        C.Nonempty → IsCompact C → Convex ℝ C →
        UpperHemicontinuousOn T C →
        (∀ x ∈ C, (T x).Nonempty) →
        (∀ x ∈ C, IsCompact (T x)) →
        (∀ x ∈ C, Convex ℝ (T x)) →
        (C ⊆ ⋃ x ∈ C, T x) →
        affineSpan ℝ (⋃ x ∈ C, T x) = affineSpan ℝ C →
        ∃ x ∈ C, x ∈ T x) := rfl

/-- Characterization of `ExpandingSubspaceCodimZeroProperty`. -/
@[simp, grind =]
lemma expandingSubspaceCodimZeroProperty_iff :
    ExpandingSubspaceCodimZeroProperty ↔
      ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
        [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
        (C : Set E) (T : E → Set E),
        C.Nonempty → IsCompact C → Convex ℝ C →
        UpperHemicontinuousOn T C →
        (∀ x ∈ C, (T x).Nonempty) →
        (∀ x ∈ C, IsCompact (T x)) →
        (∀ x ∈ C, Convex ℝ (T x)) →
        (C ⊆ ⋃ x ∈ C, T x) →
        affineSpan ℝ (⋃ x ∈ C, T x) = affineSpan ℝ C →
        ∃ x ∈ C, x ∈ T x := Iff.rfl

end OpenProblems

section Witnesses

/-- On $[0, 1] \subseteq \mathbb{R}$, $T_1(x) = [x/3, (x+2)/3]$ commutes with the constant mapping
$T_2(x) = [1/4, 3/4]$ on the right. -/
theorem commutesRightOn_Icc_third_const :
    CommutesRightOn (Set.Icc (0 : ℝ) 1)
      (fun x ↦ Set.Icc (x / 3) ((x + 2) / 3))
      (fun _ ↦ Set.Icc (1 / 4) (3 / 4)) := by
  intro x _ z hz
  rcases mem_setComp_iff.mp hz with ⟨y, -, hz2⟩
  refine mem_setComp_iff.mpr ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ?_⟩
  exact ⟨by linarith [hz2.1], by linarith [hz2.2]⟩

/-- On $[0, 1] \subseteq \mathbb{R}$, $T_1(x) = [x/3, (x+2)/3]$ and $T_2(x) = [1/4, 3/4]$ do not
commute, separating `CommutesRightOn` from `IsCommutativeOn`. -/
theorem not_isCommutativeOn_Icc_third_const :
    ¬ IsCommutativeOn (Set.Icc (0 : ℝ) 1)
      (fun x ↦ Set.Icc (x / 3) ((x + 2) / 3))
      (fun _ ↦ Set.Icc (1 / 4) (3 / 4)) := by
  intro hcomm
  have h0 : (0 : ℝ) ∈ Set.Icc 0 1 := ⟨le_rfl, zero_le_one⟩
  have hmem12 : (1 / 12 : ℝ) ∈ setComp (fun x ↦ Set.Icc (x / 3) ((x + 2) / 3))
      (fun _ ↦ Set.Icc (1 / 4) (3 / 4)) 0 :=
    mem_setComp_iff.mpr ⟨1 / 4, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  rw [hcomm 0 h0] at hmem12
  rcases mem_setComp_iff.mp hmem12 with ⟨y, -, hy2⟩
  linarith [hy2.1]

/-- Non-vacuity witness for `IsConvexSetValuedOn`: $T_1(x) = [x/3, (x+2)/3]$ is convex on
$[0, 1] \subseteq \mathbb{R}$. -/
theorem isConvexSetValuedOn_Icc_third :
    IsConvexSetValuedOn (Set.Icc (0 : ℝ) 1) (fun x ↦ Set.Icc (x / 3) ((x + 2) / 3)) := by
  intro x _ y _ t ht z hz r hr0 hr1
  have h1mr : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
  simp only [smul_eq_mul, Set.mem_Icc] at ht hz ⊢
  constructor
  · nlinarith [ht.1, hz.1]
  · nlinarith [ht.2, hz.2]

/-- Non-vacuity witness for `IsSetValuedNonexpansiveOn`: $T_1(x) = [x/3, (x+2)/3]$ is set-valued
nonexpansive on $[0, 1] \subseteq \mathbb{R}$. -/
theorem isSetValuedNonexpansiveOn_Icc_third :
    IsSetValuedNonexpansiveOn (Set.Icc (0 : ℝ) 1) (fun x ↦ Set.Icc (x / 3) ((x + 2) / 3)) := by
  refine ⟨fun x _ ↦ Metric.isClosedBounded_Icc_real (by linarith), fun x _ y _ ↦ ?_⟩
  refine Metric.hausdorffDist_le_of_mem_dist dist_nonneg ?_ ?_
  · intro u hu
    refine ⟨u + (y - x) / 3, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : u - (u + (y - x) / 3) = (x - y) / 3 := by ring
    rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_nonneg (x - y)]
  · intro v hv
    refine ⟨v + (x - y) / 3, ⟨by linarith [hv.1], by linarith [hv.2]⟩, ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    have heq : v - (v + (x - y) / 3) = -((x - y) / 3) := by ring
    rw [heq, abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    linarith [abs_nonneg (x - y)]

/-- On $\mathbb{R}$, the step correspondence $x \mapsto [0, 1/4]$ for $x \le 1/2$ and
$x \mapsto [3/4, 1]$ for $x > 1/2$ has convex values everywhere. -/
theorem convex_apply_Icc_step (x : ℝ) :
    Convex ℝ (if x ≤ 1 / 2 then Set.Icc (0 : ℝ) (1 / 4) else Set.Icc (3 / 4) 1) := by
  split_ifs
  · exact convex_Icc 0 (1 / 4)
  · exact convex_Icc (3 / 4) 1

/-- The pointwise convex step correspondence on $[0, 1] \subseteq \mathbb{R}$ fails
`IsConvexSetValuedOn`, showing `IsConvexSetValuedOn` is strictly stronger than pointwise convex
values. -/
theorem not_isConvexSetValuedOn_Icc_step :
    ¬ IsConvexSetValuedOn (Set.Icc (0 : ℝ) 1)
        (fun x ↦ if x ≤ 1 / 2 then Set.Icc (0 : ℝ) (1 / 4) else Set.Icc (3 / 4) 1) := by
  intro hconv
  have hmem := hconv (x := (0 : ℝ)) ⟨le_rfl, zero_le_one⟩ (y := (1 : ℝ)) ⟨zero_le_one, le_rfl⟩
    (t := (0 : ℝ)) (by norm_num) (z := (1 : ℝ)) (by norm_num) (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)
  norm_num at hmem

end Witnesses

end Papers.arxiv_1707_06098
