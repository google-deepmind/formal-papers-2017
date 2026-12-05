module

public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_1704_04430.ConvexFixedPoint

/-!
# Expanding Energy Systems, High-Density Fixed-Point Loci, and Remnant Fields

This module formalizes discrete-time expanding multivalued systems in Euclidean spaces, fiber
infimum distances and Lebesgue fiber volumes, cumulative and infinite-intersection fixed-point loci,
counterexamples to the unrepaired inductive step on positive-dimensional cubes, sharp dissipative
stagewise, cumulative, and localized high-density fixed-point theorems, and a three-dimensional
Gaussian benchmark.

## Main declarations

- `Papers.«arxiv_1704_04430».infDist_eq_sInf_norm_sub`,
  `Papers.«arxiv_1704_04430».infDist_eq_zero_iff_mem_of_isCompact`,
  `Papers.«arxiv_1704_04430».infDist_pos_iff_notMem_of_isCompact`,
  `Papers.«arxiv_1704_04430».volume_lt_top_of_isCompact`,
  `Papers.«arxiv_1704_04430».volume_real_singleton_eq_zero`: Euclidean fiber distance and
  Lebesgue volume guards.
- `Papers.«arxiv_1704_04430».expandingSystemSet`,
  `Papers.«arxiv_1704_04430».monotone_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».expandingSystemSet_nonempty`,
  `Papers.«arxiv_1704_04430».convex_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».isCompact_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints_expandingSystemSet_nonempty`,
  `Papers.«arxiv_1704_04430».cumulativeFixedPoints`, `Papers.«arxiv_1704_04430».remnantFixedPoints`,
  `Papers.«arxiv_1704_04430».iInter_cumulativeFixedPoints_eq_remnantFixedPoints`: iterated state
  regions $C_n$,
  cumulative fixed-point loci $F_n$, and infinite remnant locus $F$.
- `Papers.«arxiv_1704_04430».euclideanCube`, `Papers.«arxiv_1704_04430».shiftedStretchSeq`,
  `Papers.«arxiv_1704_04430».shiftedStretchDensity`,
  `Papers.«arxiv_1704_04430».shiftedStretchTransfer`,
  `Papers.«arxiv_1704_04430».dissipativeExpTransfer`,
  `Papers.«arxiv_1704_04430».shiftedStretchDensitySeq`,
  `not_cumulativeFixedPoints_zero_subset_multivaluedImage_shiftedStretchSeq_one`,
  `Papers.«arxiv_1704_04430».cumulativeFixedPoints_shiftedStretchSeq_one_eq_empty`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_shiftedStretchSeq_eq_empty`: counterexamples on
  $[-1, 1]^m$
  ($m \ge 1$) and `euclideanUnitCube` in $\mathbb{R}^3$.
- `Papers.«arxiv_1704_04430».maxDensityLocus`,
  `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_dissipative`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_nonempty_of_dissipative`,
  `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_highEnergySubregion`: repaired
  stagewise, cumulative,
  and superlevel-localized high-density fixed-point theorems.
- `Papers.«arxiv_1704_04430».factorialStretchSeq`,
  `Papers.«arxiv_1704_04430».gaussianEnergyDensity`,
  `Papers.«arxiv_1704_04430».dissipativeGaussianLaw`,
  `Papers.«arxiv_1704_04430».highDensityFixedPoints_factorialStretchSeq`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_nonempty`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_eq_singleton_zero`:
  three-dimensional Gaussian
  intended-domain benchmark.

## Source correspondence

- Paper: Issa Mohamadi, "A mathematical proof for the existence of a possible source for dark
  energy", `arXiv:1704.04430`, `dark_energy_2.tex`.
- Section 2, Euclidean fiber distance and volume setup (lines 99–101):
  `Papers.«arxiv_1704_04430».infDist_eq_sInf_norm_sub`,
  `Papers.«arxiv_1704_04430».infDist_eq_zero_iff_mem_of_isCompact`,
  `Papers.«arxiv_1704_04430».infDist_pos_iff_notMem_of_isCompact`,
  `Papers.«arxiv_1704_04430».volume_lt_top_of_isCompact`,
  `Papers.«arxiv_1704_04430».volume_real_singleton_eq_zero`.
- Section 2, Expanding regions $C_{t_n}$, cumulative loci $F_n$, and remnant locus $F$
  (lines 104–105, 114, 119): `Papers.«arxiv_1704_04430».expandingSystemSet`,
  `Papers.«arxiv_1704_04430».monotone_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».subset_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».expandingSystemSet_nonempty`,
  `Papers.«arxiv_1704_04430».convex_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».isCompact_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».multivaluedFixedPoints_expandingSystemSet_nonempty`,
  `Papers.«arxiv_1704_04430».convex_multivaluedFixedPoints_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».isCompact_multivaluedFixedPoints_expandingSystemSet`,
  `Papers.«arxiv_1704_04430».cumulativeFixedPoints`,
  `Papers.«arxiv_1704_04430».antitone_cumulativeFixedPoints`,
  `Papers.«arxiv_1704_04430».cumulativeFixedPoints_subset`,
  `Papers.«arxiv_1704_04430».convex_cumulativeFixedPoints`,
  `Papers.«arxiv_1704_04430».isCompact_cumulativeFixedPoints`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints`,
  `Papers.«arxiv_1704_04430».iInter_cumulativeFixedPoints_eq_remnantFixedPoints`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_subset`,
  `Papers.«arxiv_1704_04430».convex_remnantFixedPoints`,
  `Papers.«arxiv_1704_04430».isCompact_remnantFixedPoints`.
- Section 2, Theorem 2.3 counterexamples, repaired theorems, and 3D benchmark (lines 103–122):
  `Papers.«arxiv_1704_04430».euclideanCube`, `Papers.«arxiv_1704_04430».shiftedStretchSeq`,
  `Papers.«arxiv_1704_04430».shiftedStretchDensity`,
  `Papers.«arxiv_1704_04430».shiftedStretchTransfer`,
  `Papers.«arxiv_1704_04430».dissipativeExpTransfer`,
  `Papers.«arxiv_1704_04430».shiftedStretchDensitySeq`,
  `not_cumulativeFixedPoints_zero_subset_multivaluedImage_shiftedStretchSeq_one`,
  `Papers.«arxiv_1704_04430».cumulativeFixedPoints_shiftedStretchSeq_one_eq_empty`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_shiftedStretchSeq_eq_empty`,
  `Papers.«arxiv_1704_04430».not_cumulativeFixedPoints_zero_subset_euclideanUnitCube`,
  `Papers.«arxiv_1704_04430».cumulativeFixedPoints_one_euclideanUnitCube_eq_empty`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_euclideanUnitCube_shiftedStretchSeq_eq_empty`,
  `Papers.«arxiv_1704_04430».shiftedStretchDensity_dominance_fails_euclideanUnitCube`,
  `Papers.«arxiv_1704_04430».maxDensityLocus`,
  `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_dissipative`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_nonempty_of_dissipative`,
  `Papers.«arxiv_1704_04430».factorialStretchSeq`,
  `Papers.«arxiv_1704_04430».gaussianEnergyDensity`,
  `Papers.«arxiv_1704_04430».dissipativeGaussianLaw`,
  `Papers.«arxiv_1704_04430».highDensityFixedPoints_factorialStretchSeq`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_nonempty`,
  `Papers.«arxiv_1704_04430».remnantFixedPoints_factorialStretchSeq_eq_singleton_zero`.
- Section 2, Localization remark following Theorem 2.3 (line 125):
  `Papers.«arxiv_1704_04430».exists_highDensityFixedPoints_of_highEnergySubregion`.
-/

@[expose] public section

namespace Papers.«arxiv_1704_04430»

section FiberGeometryAndExpandingLoci

open Filter Topology MeasureTheory

/-- On a nonempty subset $A \subseteq \mathbb{R}^m$ equipped with the Euclidean norm,
$\mathrm{infDist}(x, A) = \inf \{\|x - y\| : y \in A\}$. -/
theorem infDist_eq_sInf_norm_sub {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA : A.Nonempty) (x : EuclideanSpace ℝ (Fin m)) :
    Metric.infDist x A = sInf ((fun y ↦ ‖x - y‖) '' A) := by
  have h_eq : (dist x ·) = (fun y : EuclideanSpace ℝ (Fin m) ↦ ‖x - y‖) :=
    funext fun y ↦ dist_eq_norm x y
  exact ((h_eq ▸ Metric.isGLB_infDist hA).csInf_eq (hA.image _)).symm

/-- For nonempty compact $A \subseteq \mathbb{R}^m$, $\mathrm{infDist}(x, A) = 0 \iff x \in A$. -/
theorem infDist_eq_zero_iff_mem_of_isCompact {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_cpt : IsCompact A) (hA_ne : A.Nonempty) (x : EuclideanSpace ℝ (Fin m)) :
    Metric.infDist x A = 0 ↔ x ∈ A :=
  (hA_cpt.isClosed.mem_iff_infDist_zero hA_ne).symm

/-- For nonempty compact $A \subseteq \mathbb{R}^m$,
$0 < \mathrm{infDist}(x, A) \iff x \notin A$. -/
theorem infDist_pos_iff_notMem_of_isCompact {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_cpt : IsCompact A) (hA_ne : A.Nonempty) (x : EuclideanSpace ℝ (Fin m)) :
    0 < Metric.infDist x A ↔ x ∉ A :=
  (hA_cpt.isClosed.notMem_iff_infDist_pos hA_ne).symm

/-- Every compact subset $A \subseteq \mathbb{R}^m$ has strictly finite Lebesgue volume. -/
theorem volume_lt_top_of_isCompact {m : ℕ} {A : Set (EuclideanSpace ℝ (Fin m))}
    (hA_cpt : IsCompact A) : MeasureTheory.volume A < ⊤ := hA_cpt.measure_lt_top

/-- In positive-dimensional Euclidean space $\mathbb{R}^m$ ($m > 0$), every singleton $\{x\}$ has
real Lebesgue volume $0$. -/
theorem volume_real_singleton_eq_zero {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    MeasureTheory.volume.real ({x} : Set (EuclideanSpace ℝ (Fin m))) = 0 := by
  have : Nontrivial (EuclideanSpace ℝ (Fin m)) := by
    refine ⟨EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ), 0, fun h ↦ ?_⟩
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) h
    simp [EuclideanSpace.single] at h0
  simp [Measure.real, measure_singleton]

/-- Sequence of iterated state regions $C_n$ generated from $C_0 = C$ via $C_{n+1} = T_n(C_n)$. -/
def expandingSystemSet {X : Type*} (C : Set X) (T : ℕ → X → Set X) : ℕ → Set X
  | 0 => C
  | n + 1 => multivaluedImage (T n) (expandingSystemSet C T n)
/-- Definitional unfolding of `expandingSystemSet` by cases on the step index. -/
lemma expandingSystemSet_def {X : Type*} (C : Set X) (T : ℕ → X → Set X) (n : ℕ) :
    expandingSystemSet C T n =
      match n with | 0 => C | k + 1 => multivaluedImage (T k) (expandingSystemSet C T k) := by
  cases n <;> rfl
/-- At step $0$, `expandingSystemSet C T 0` equals $C$. -/
@[simp] lemma expandingSystemSet_zero {X : Type*} (C : Set X) (T : ℕ → X → Set X) :
    expandingSystemSet C T 0 = C := rfl
/-- At step $n + 1$, `expandingSystemSet C T (n + 1)` equals $T_n(C_n)$. -/
@[simp] lemma expandingSystemSet_succ {X : Type*} (C : Set X) (T : ℕ → X → Set X) (n : ℕ) :
    expandingSystemSet C T (n + 1) = multivaluedImage (T n) (expandingSystemSet C T n) := rfl

/-- If $C_n \subseteq T_n(C_n)$ at every step $n$, `expandingSystemSet C T` is monotone. -/
theorem monotone_expandingSystemSet {X : Type*} {C : Set X} {T : ℕ → X → Set X}
    (h_sub : ∀ n, expandingSystemSet C T n ⊆ multivaluedImage (T n) (expandingSystemSet C T n)) :
    Monotone (expandingSystemSet C T) :=
  monotone_nat_of_le_succ fun n ↦ by simpa only [expandingSystemSet_succ] using h_sub n
/-- Under outward covering $C_k \subseteq T_k(C_k)$ for all $k$, $C \subseteq C_n$ for all $n$. -/
lemma subset_expandingSystemSet {X : Type*} {C : Set X} {T : ℕ → X → Set X}
    (h_sub : ∀ n, expandingSystemSet C T n ⊆ multivaluedImage (T n) (expandingSystemSet C T n))
    (n : ℕ) : C ⊆ expandingSystemSet C T n := by
  simpa only [expandingSystemSet_zero] using monotone_expandingSystemSet h_sub (Nat.zero_le n)

/-- If $C$ is nonempty and $C_k \subseteq T_k(C_k)$ for all $k$, every $C_n$ is nonempty. -/
theorem expandingSystemSet_nonempty {X : Type*} {C : Set X} {T : ℕ → X → Set X}
    (hC_ne : C.Nonempty)
    (h_sub : ∀ n, expandingSystemSet C T n ⊆ multivaluedImage (T n) (expandingSystemSet C T n))
    (n : ℕ) : (expandingSystemSet C T n).Nonempty :=
  hC_ne.mono (subset_expandingSystemSet h_sub n)

/-- If $C$ is convex and each $T_k$ is convex on $C_k$, every $C_n$ is convex. -/
theorem convex_expandingSystemSet {X : Type*} [AddCommMonoid X] [Module ℝ X] {C : Set X}
    {T : ℕ → X → Set X} (hC_conv : Convex ℝ C)
    (hT_conv : ∀ n, IsConvexMultivaluedOn (expandingSystemSet C T n) (T n)) (n : ℕ) :
    Convex ℝ (expandingSystemSet C T n) := by
  induction n with
  | zero => exact hC_conv
  | succ k ih => exact (hT_conv k).convex_multivaluedImage Set.Subset.rfl ih

/-- If $C$ is compact and each $T_k$ is upper hemicontinuous with compact fibers on $C_k$, every
$C_n$ is compact. -/
theorem isCompact_expandingSystemSet {X : Type*} [TopologicalSpace X] {C : Set X}
    {T : ℕ → X → Set X} (hC_cpt : IsCompact C)
    (hT_uhc : ∀ n, UpperHemicontinuousOn (T n) (expandingSystemSet C T n))
    (hT_cpt : ∀ n, ∀ x ∈ expandingSystemSet C T n, IsCompact (T n x)) (n : ℕ) :
    IsCompact (expandingSystemSet C T n) := by
  induction n with
  | zero => exact hC_cpt
  | succ k ih => exact isCompact_multivaluedImage ih (hT_uhc k) (hT_cpt k)

/-- Stagewise fixed-point nonemptiness for an outward-covering convex upper hemicontinuous
compact-valued sequence on a nonempty compact convex subset $C$ of a Hausdorff locally convex real
topological vector space. -/
theorem multivaluedFixedPoints_expandingSystemSet_nonempty {X : Type*} [AddCommGroup X]
    [Module ℝ X] [TopologicalSpace X] [IsTopologicalAddGroup X] [ContinuousSMul ℝ X]
    [LocallyConvexSpace ℝ X] [T2Space X] {C : Set X} {T : ℕ → X → Set X}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cpt : IsCompact C)
    (hT_conv : ∀ k, IsConvexMultivaluedOn (expandingSystemSet C T k) (T k))
    (hT_uhc : ∀ k, UpperHemicontinuousOn (T k) (expandingSystemSet C T k))
    (hT_cpt : ∀ k, ∀ x ∈ expandingSystemSet C T k, IsCompact (T k x))
    (h_sub : ∀ k, expandingSystemSet C T k ⊆ multivaluedImage (T k) (expandingSystemSet C T k))
    (n : ℕ) : (multivaluedFixedPoints (expandingSystemSet C T n) (T n)).Nonempty :=
  multivaluedFixedPoints_nonempty_of_subset_multivaluedImage
    (expandingSystemSet_nonempty hC_ne h_sub n) (convex_expandingSystemSet hC_conv hT_conv n)
    (isCompact_expandingSystemSet hC_cpt hT_uhc hT_cpt n)
    (hT_conv n) (hT_uhc n) (hT_cpt n) (h_sub n)

/-- Convexity of the stage-$n$ fixed-point set when $C$ is convex and each $T_k$ is convex on
$C_k$. -/
theorem convex_multivaluedFixedPoints_expandingSystemSet {X : Type*} [AddCommMonoid X]
    [Module ℝ X] {C : Set X} {T : ℕ → X → Set X} (hC_conv : Convex ℝ C)
    (hT_conv : ∀ k, IsConvexMultivaluedOn (expandingSystemSet C T k) (T k)) (n : ℕ) :
    Convex ℝ (multivaluedFixedPoints (expandingSystemSet C T n) (T n)) :=
  (hT_conv n).convex_multivaluedFixedPoints (convex_expandingSystemSet hC_conv hT_conv n)

/-- Compactness of the stage-$n$ fixed-point set in a Hausdorff topological space when $C$ is
compact and each $T_k$ is upper hemicontinuous with compact fibers on $C_k$. -/
theorem isCompact_multivaluedFixedPoints_expandingSystemSet {X : Type*} [TopologicalSpace X]
    [T2Space X] {C : Set X} {T : ℕ → X → Set X} (hC_cpt : IsCompact C)
    (hT_uhc : ∀ k, UpperHemicontinuousOn (T k) (expandingSystemSet C T k))
    (hT_cpt : ∀ k, ∀ x ∈ expandingSystemSet C T k, IsCompact (T k x)) (n : ℕ) :
    IsCompact (multivaluedFixedPoints (expandingSystemSet C T n) (T n)) :=
  isCompact_multivaluedFixedPoints
    (isCompact_expandingSystemSet hC_cpt hT_uhc hT_cpt n) (hT_uhc n) (hT_cpt n)

/-- Cumulative fixed-point locus $\bigcap_{i \le n} \mathrm{Fix}_{C_i}(T_i)$ up to step $n$. -/
def cumulativeFixedPoints {X : Type*} (C : Set X) (T : ℕ → X → Set X) (n : ℕ) : Set X :=
  ⋂ i ≤ n, multivaluedFixedPoints (expandingSystemSet C T i) (T i)
/-- Definitional unfolding of `cumulativeFixedPoints`. -/
lemma cumulativeFixedPoints_def {X : Type*} (C : Set X) (T : ℕ → X → Set X) (n : ℕ) :
    cumulativeFixedPoints C T n =
      ⋂ i ≤ n, multivaluedFixedPoints (expandingSystemSet C T i) (T i) := rfl
/-- Membership characterization for `cumulativeFixedPoints`. -/
@[simp, grind =]
lemma mem_cumulativeFixedPoints_iff {X : Type*} {C : Set X} {T : ℕ → X → Set X} {n : ℕ} {x : X} :
    x ∈ cumulativeFixedPoints C T n ↔
      ∀ i ≤ n, x ∈ multivaluedFixedPoints (expandingSystemSet C T i) (T i) := by
  simp [cumulativeFixedPoints]
/-- At stage $0$, `cumulativeFixedPoints C T 0` equals `multivaluedFixedPoints C (T 0)`. -/
@[simp] lemma cumulativeFixedPoints_zero {X : Type*} (C : Set X) (T : ℕ → X → Set X) :
    cumulativeFixedPoints C T 0 = multivaluedFixedPoints C (T 0) := by ext x; simp
/-- Recursive intersection decomposition of `cumulativeFixedPoints C T (n + 1)`. -/
lemma cumulativeFixedPoints_succ {X : Type*} (C : Set X) (T : ℕ → X → Set X) (n : ℕ) :
    cumulativeFixedPoints C T (n + 1) = cumulativeFixedPoints C T n ∩
      multivaluedFixedPoints (expandingSystemSet C T (n + 1)) (T (n + 1)) := by
  ext x; simp only [mem_cumulativeFixedPoints_iff, Set.mem_inter_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i (Nat.le_succ_of_le hi), h (n + 1) le_rfl⟩,
    fun ⟨hn, hsucc⟩ i hi ↦ (Nat.of_le_succ hi).elim (hn i) (· ▸ hsucc)⟩
/-- The sequence `cumulativeFixedPoints C T` is antitone under inclusion. -/
lemma antitone_cumulativeFixedPoints {X : Type*} (C : Set X) (T : ℕ → X → Set X) :
    Antitone (cumulativeFixedPoints C T) :=
  fun _ _ hmn _ hx ↦ mem_cumulativeFixedPoints_iff.mpr fun i hi ↦
    (mem_cumulativeFixedPoints_iff.mp hx) i (hi.trans hmn)
/-- Every cumulative fixed-point locus `cumulativeFixedPoints C T n` is contained in $C$. -/
lemma cumulativeFixedPoints_subset {X : Type*} (C : Set X) (T : ℕ → X → Set X) (n : ℕ) :
    cumulativeFixedPoints C T n ⊆ C :=
  fun _ hx ↦ (mem_multivaluedFixedPoints_iff.mp
    ((mem_cumulativeFixedPoints_iff.mp hx) 0 (Nat.zero_le n))).1

/-- Convexity of `cumulativeFixedPoints C T n`. -/
theorem convex_cumulativeFixedPoints {X : Type*} [AddCommMonoid X] [Module ℝ X] {C : Set X}
    {T : ℕ → X → Set X} (hC_conv : Convex ℝ C)
    (hT_conv : ∀ k, IsConvexMultivaluedOn (expandingSystemSet C T k) (T k)) (n : ℕ) :
    Convex ℝ (cumulativeFixedPoints C T n) :=
  convex_iInter fun i ↦ convex_iInter fun _ ↦
    convex_multivaluedFixedPoints_expandingSystemSet hC_conv hT_conv i
/-- Compactness of `cumulativeFixedPoints C T n` in a Hausdorff topological space. -/
theorem isCompact_cumulativeFixedPoints {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    {T : ℕ → X → Set X} (hC_cpt : IsCompact C)
    (hT_uhc : ∀ k, UpperHemicontinuousOn (T k) (expandingSystemSet C T k))
    (hT_cpt : ∀ k, ∀ x ∈ expandingSystemSet C T k, IsCompact (T k x)) (n : ℕ) :
    IsCompact (cumulativeFixedPoints C T n) :=
  hC_cpt.of_isClosed_subset
    (isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦
      (isCompact_multivaluedFixedPoints_expandingSystemSet hC_cpt hT_uhc hT_cpt i).isClosed)
    (cumulativeFixedPoints_subset C T n)

/-- Remnant fixed-point locus $\bigcap_{n \in \mathbb{N}} \mathrm{Fix}_{C_n}(T_n)$ across all
stages. -/
def remnantFixedPoints {X : Type*} (C : Set X) (T : ℕ → X → Set X) : Set X :=
  ⋂ n : ℕ, multivaluedFixedPoints (expandingSystemSet C T n) (T n)
/-- Definitional unfolding of `remnantFixedPoints`. -/
lemma remnantFixedPoints_def {X : Type*} (C : Set X) (T : ℕ → X → Set X) :
    remnantFixedPoints C T =
      ⋂ n : ℕ, multivaluedFixedPoints (expandingSystemSet C T n) (T n) := rfl
/-- Membership characterization for `remnantFixedPoints`. -/
@[simp, grind =]
lemma mem_remnantFixedPoints_iff {X : Type*} {C : Set X} {T : ℕ → X → Set X} {x : X} :
    x ∈ remnantFixedPoints C T ↔
      ∀ n : ℕ, x ∈ multivaluedFixedPoints (expandingSystemSet C T n) (T n) := by
  simp [remnantFixedPoints]
/-- The intersection of all cumulative fixed-point loci equals `remnantFixedPoints C T`. -/
theorem iInter_cumulativeFixedPoints_eq_remnantFixedPoints {X : Type*} (C : Set X)
    (T : ℕ → X → Set X) : (⋂ n : ℕ, cumulativeFixedPoints C T n) = remnantFixedPoints C T := by
  ext x; simp only [Set.mem_iInter, mem_cumulativeFixedPoints_iff, mem_remnantFixedPoints_iff]
  exact ⟨fun h n ↦ h n n le_rfl, fun h _ i _ ↦ h i⟩
/-- The infinite remnant fixed-point locus `remnantFixedPoints C T` is contained in $C$. -/
lemma remnantFixedPoints_subset {X : Type*} (C : Set X) (T : ℕ → X → Set X) :
    remnantFixedPoints C T ⊆ C :=
  fun _ hx ↦ (mem_multivaluedFixedPoints_iff.mp ((mem_remnantFixedPoints_iff.mp hx) 0)).1

/-- Convexity of `remnantFixedPoints C T`. -/
theorem convex_remnantFixedPoints {X : Type*} [AddCommMonoid X] [Module ℝ X] {C : Set X}
    {T : ℕ → X → Set X} (hC_conv : Convex ℝ C)
    (hT_conv : ∀ k, IsConvexMultivaluedOn (expandingSystemSet C T k) (T k)) :
    Convex ℝ (remnantFixedPoints C T) :=
  convex_iInter fun n ↦ convex_multivaluedFixedPoints_expandingSystemSet hC_conv hT_conv n

/-- Compactness of `remnantFixedPoints C T` in a Hausdorff topological space. -/
theorem isCompact_remnantFixedPoints {X : Type*} [TopologicalSpace X] [T2Space X] {C : Set X}
    {T : ℕ → X → Set X} (hC_cpt : IsCompact C)
    (hT_uhc : ∀ k, UpperHemicontinuousOn (T k) (expandingSystemSet C T k))
    (hT_cpt : ∀ k, ∀ x ∈ expandingSystemSet C T k, IsCompact (T k x)) :
    IsCompact (remnantFixedPoints C T) :=
  hC_cpt.of_isClosed_subset
    (isClosed_iInter fun n ↦
      (isCompact_multivaluedFixedPoints_expandingSystemSet hC_cpt hT_uhc hT_cpt n).isClosed)
    (remnantFixedPoints_subset C T)

end FiberGeometryAndExpandingLoci

section ShiftedStretchCounterexample

open Filter Topology MeasureTheory

private lemma single_apply_self {m : ℕ} (i : Fin m) (c : ℝ) :
    (EuclideanSpace.single i c : EuclideanSpace ℝ (Fin m)) i = c := by
  simp [EuclideanSpace.single]

private lemma norm_single_one {m : ℕ} (i : Fin m) :
    ‖(EuclideanSpace.single i (1 : ℝ) : EuclideanSpace ℝ (Fin m))‖ = 1 := by
  simp [EuclideanSpace.single, PiLp.norm_single]

/-- Centered unit cube $[-1, 1]^m$ in $\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,m)$. -/
def euclideanCube (m : ℕ) : Set (EuclideanSpace ℝ (Fin m)) :=
  {x | ∀ i : Fin m, x i ∈ Set.Icc (-1 : ℝ) 1}
/-- Definitional unfolding of `euclideanCube`. -/
lemma euclideanCube_def (m : ℕ) :
    euclideanCube m = {x : EuclideanSpace ℝ (Fin m) | ∀ i : Fin m, x i ∈ Set.Icc (-1 : ℝ) 1} := rfl
/-- Coordinatewise membership characterization for `euclideanCube m`. -/
@[simp, grind =] lemma mem_euclideanCube_iff {m : ℕ} {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ euclideanCube m ↔ ∀ i : Fin m, x i ∈ Set.Icc (-1 : ℝ) 1 := Iff.rfl
/-- In dimension $m = 3$, `euclideanCube 3` coincides with `euclideanUnitCube`. -/
lemma euclideanCube_three_eq_euclideanUnitCube : euclideanCube 3 = euclideanUnitCube := by
  ext x; rw [mem_euclideanCube_iff, mem_euclideanUnitCube_iff]
/-- The origin $0$ belongs to `euclideanCube m` for every $m \in \mathbb{N}$. -/
lemma zero_mem_euclideanCube (m : ℕ) : (0 : EuclideanSpace ℝ (Fin m)) ∈ euclideanCube m :=
  fun _ ↦ ⟨by norm_num, by norm_num⟩
/-- Nonemptiness of `euclideanCube m` for every $m \in \mathbb{N}$. -/
lemma euclideanCube_nonempty (m : ℕ) : (euclideanCube m).Nonempty := ⟨0, zero_mem_euclideanCube m⟩
/-- Convexity of `euclideanCube m` in $\mathbb{R}^m$. -/
lemma convex_euclideanCube (m : ℕ) : Convex ℝ (euclideanCube m) :=
  fun _ hx _ hy _ _ ha hb hab i ↦ convex_Icc (-1) 1 (hx i) (hy i) ha hb hab
/-- Compactness of `euclideanCube m` in $\mathbb{R}^m$. -/
lemma isCompact_euclideanCube (m : ℕ) : IsCompact (euclideanCube m) := by
  have heq : euclideanCube m = (EuclideanSpace.equiv (Fin m) ℝ).symm ''
      (Set.univ.pi fun _ : Fin m ↦ Set.Icc (-1 : ℝ) 1) := by
    ext x; simp only [mem_euclideanCube_iff, Set.mem_image, Set.mem_univ_pi]
    exact ⟨fun hx ↦ ⟨EuclideanSpace.equiv (Fin m) ℝ x, hx,
      (EuclideanSpace.equiv (Fin m) ℝ).symm_apply_apply x⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy⟩
  exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
    (EuclideanSpace.equiv (Fin m) ℝ).symm.continuous

private lemma upperHemicontinuousOn_singleton_of_continuous {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] {K : Set X} {f : X → Y} (hf : Continuous f) :
    UpperHemicontinuousOn (fun x ↦ {f x}) K :=
  upperHemicontinuousOn_iff_exists_open.mpr fun x _ U hUo hfU ↦
    ⟨f ⁻¹' U, hUo.preimage hf, hfU (Set.mem_singleton (f x)),
      fun _ _ hx' _ hy ↦ (Set.mem_singleton_iff.mp hy).symm ▸ hx'⟩

/-- Sequence of singleton-valued affine expansions on $\mathbb{R}^m$ ($m > 0$) doubling the first
coordinate at steps $0$ and $n + 2$, and applying $x_0 \mapsto 2 x_0 - 1$ at step $1$, while fixing
all other coordinates. -/
noncomputable def shiftedStretchSeq {m : ℕ} (hm : 0 < m) :
    ℕ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))
  | 0, x => {x + x ⟨0, hm⟩ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)}
  | 1, x => {x + (x ⟨0, hm⟩ - 1) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)}
  | _ + 2, x => {x + x ⟨0, hm⟩ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)}
/-- Definitional unfolding of `shiftedStretchSeq`. -/
lemma shiftedStretchSeq_def {m : ℕ} (hm : 0 < m) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchSeq hm n x =
      match n with
      | 0 => {x + x ⟨0, hm⟩ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)}
      | 1 => {x + (x ⟨0, hm⟩ - 1) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)}
      | _ + 2 => {x + x ⟨0, hm⟩ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)} := by
  rcases n with _ | _ | _ <;> rfl
/-- Evaluation of `shiftedStretchSeq` at step $0$. -/
@[simp] lemma shiftedStretchSeq_zero {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchSeq hm 0 x = {x + x ⟨0, hm⟩ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)} := rfl
/-- Evaluation of `shiftedStretchSeq` at step $1$. -/
@[simp] lemma shiftedStretchSeq_one {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchSeq hm 1 x = {x + (x ⟨0, hm⟩ - 1) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)} := rfl
/-- Evaluation of `shiftedStretchSeq` at step $n + 2$. -/
@[simp] lemma shiftedStretchSeq_add_two {m : ℕ} (hm : 0 < m) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchSeq hm (n + 2) x = {x + x ⟨0, hm⟩ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)} := rfl

private noncomputable def shiftedStretchPoint {m : ℕ} (hm : 0 < m) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) : EuclideanSpace ℝ (Fin m) :=
  x + (x ⟨0, hm⟩ + b) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)

private lemma shiftedStretchSeq_eq_singleton_point {m : ℕ} (hm : 0 < m) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchSeq hm n x = {shiftedStretchPoint hm (if n = 1 then (-1 : ℝ) else 0) x} := by
  rcases n with _ | _ | _ <;> simp [shiftedStretchPoint, sub_eq_add_neg]

private lemma shiftedStretchPoint_apply_zero {m : ℕ} (hm : 0 < m) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchPoint hm b x ⟨0, hm⟩ = 2 * x ⟨0, hm⟩ + b := by
  simp only [shiftedStretchPoint, PiLp.add_apply, PiLp.smul_apply, single_apply_self, smul_eq_mul]
  ring

private lemma shiftedStretchPoint_apply_ne {m : ℕ} (hm : 0 < m) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) {j : Fin m} (hj : j ≠ ⟨0, hm⟩) :
    shiftedStretchPoint hm b x j = x j := by simp [shiftedStretchPoint, hj]

private lemma norm_sub_shiftedStretchPoint {m : ℕ} (hm : 0 < m) (b : ℝ)
    (x : EuclideanSpace ℝ (Fin m)) :
    ‖x - shiftedStretchPoint hm b x‖ = |x ⟨0, hm⟩ + b| := by
  have hsub : x - shiftedStretchPoint hm b x =
      (-(x ⟨0, hm⟩ + b)) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) := by
    rw [shiftedStretchPoint, neg_smul, sub_add_eq_sub_sub, sub_self, zero_sub]
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, norm_single_one, mul_one]

/-- Every correspondence `shiftedStretchSeq hm n` is globally convex on $\mathbb{R}^m$. -/
lemma isConvexMultivalued_shiftedStretchSeq {m : ℕ} (hm : 0 < m) (n : ℕ) :
    IsConvexMultivalued (shiftedStretchSeq hm n) := by
  rw [isConvexMultivalued_def]
  intro x y t ht z hz a _
  rw [shiftedStretchSeq_eq_singleton_point, Set.mem_singleton_iff] at ht hz ⊢
  subst ht hz
  ext j
  by_cases hj : j = ⟨0, hm⟩
  · subst hj; simp only [PiLp.add_apply, PiLp.smul_apply, shiftedStretchPoint_apply_zero,
      smul_eq_mul]; ring
  · simp only [PiLp.add_apply, PiLp.smul_apply, shiftedStretchPoint_apply_ne hm _ _ hj]

/-- Every fiber of `shiftedStretchSeq hm n` is nonempty. -/
lemma shiftedStretchSeq_nonempty {m : ℕ} (hm : 0 < m) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    (shiftedStretchSeq hm n x).Nonempty := by
  rw [shiftedStretchSeq_eq_singleton_point]; exact Set.singleton_nonempty _

/-- Every fiber of `shiftedStretchSeq hm n` is compact in $\mathbb{R}^m$. -/
lemma isCompact_shiftedStretchSeq {m : ℕ} (hm : 0 < m) (n : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    IsCompact (shiftedStretchSeq hm n x) := by
  rw [shiftedStretchSeq_eq_singleton_point]; exact isCompact_singleton

/-- Every correspondence `shiftedStretchSeq hm n` is upper hemicontinuous on any $K \subseteq
\mathbb{R}^m$. -/
lemma upperHemicontinuousOn_shiftedStretchSeq {m : ℕ} (hm : 0 < m) (n : ℕ)
    (K : Set (EuclideanSpace ℝ (Fin m))) :
    UpperHemicontinuousOn (shiftedStretchSeq hm n) K := by
  let i₀ : Fin m := ⟨0, hm⟩
  rw [funext (shiftedStretchSeq_eq_singleton_point hm n)]
  exact upperHemicontinuousOn_singleton_of_continuous
    (continuous_id.add (((EuclideanSpace.proj i₀).continuous.add continuous_const).smul
      continuous_const))

private noncomputable def shiftedStretchBounds : ℕ → ℝ × ℝ
  | 0 => (-1, 1)
  | 1 => (-2, 2)
  | k + 2 => (-5 * (2 : ℝ) ^ k, 3 * (2 : ℝ) ^ k)

private lemma multivaluedImage_shiftedStretchPoint_slab {m : ℕ} (hm : 0 < m) (b l u : ℝ) :
    multivaluedImage (fun x ↦ {shiftedStretchPoint hm b x})
      {x : EuclideanSpace ℝ (Fin m) |
        x ⟨0, hm⟩ ∈ Set.Icc l u ∧ ∀ j : Fin m, j ≠ ⟨0, hm⟩ → x j ∈ Set.Icc (-1 : ℝ) 1} =
    {y : EuclideanSpace ℝ (Fin m) |
      y ⟨0, hm⟩ ∈ Set.Icc (2 * l + b) (2 * u + b) ∧
        ∀ j : Fin m, j ≠ ⟨0, hm⟩ → y j ∈ Set.Icc (-1 : ℝ) 1} := by
  ext y; rw [mem_multivaluedImage_iff]
  constructor
  · rintro ⟨x, ⟨hx0, hxj⟩, hy⟩
    rw [Set.mem_singleton_iff] at hy; subst hy
    refine ⟨?_, fun j hj ↦ (shiftedStretchPoint_apply_ne hm b x hj).symm ▸ hxj j hj⟩
    rw [shiftedStretchPoint_apply_zero]; exact ⟨by linarith [hx0.1], by linarith [hx0.2]⟩
  · rintro ⟨hy0, hyj⟩
    let x : EuclideanSpace ℝ (Fin m) :=
      y - ((y ⟨0, hm⟩ + b) / 2) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
    have hx0_val : x ⟨0, hm⟩ = (y ⟨0, hm⟩ - b) / 2 := by
      simp only [x, PiLp.sub_apply, PiLp.smul_apply, single_apply_self, smul_eq_mul]; ring
    have hxj_val : ∀ j : Fin m, j ≠ ⟨0, hm⟩ → x j = y j := fun j hj ↦ by simp [x, hj]
    refine ⟨x, ⟨hx0_val ▸ ⟨by linarith [hy0.1], by linarith [hy0.2]⟩,
      fun j hj ↦ (hxj_val j hj).symm ▸ hyj j hj⟩, Set.mem_singleton_iff.mpr ?_⟩
    ext j
    by_cases hj : j = ⟨0, hm⟩
    · subst hj; rw [shiftedStretchPoint_apply_zero, hx0_val]; ring
    · rw [shiftedStretchPoint_apply_ne hm b x hj, hxj_val j hj]

private lemma expandingSystemSet_shiftedStretchSeq_eq_slab {m : ℕ} (hm : 0 < m) (n : ℕ) :
    expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) n =
      {x : EuclideanSpace ℝ (Fin m) |
        x ⟨0, hm⟩ ∈ Set.Icc (shiftedStretchBounds n).1 (shiftedStretchBounds n).2 ∧
          ∀ j : Fin m, j ≠ ⟨0, hm⟩ → x j ∈ Set.Icc (-1 : ℝ) 1} := by
  induction n with
  | zero =>
    ext x; simp only [expandingSystemSet_zero, mem_euclideanCube_iff, shiftedStretchBounds,
      Set.mem_ofPred_eq]
    exact ⟨fun hx ↦ ⟨hx ⟨0, hm⟩, fun j _ ↦ hx j⟩,
      fun ⟨hx0, hxj⟩ j ↦ if hj : j = ⟨0, hm⟩ then hj ▸ hx0 else hxj j hj⟩
  | succ k ih =>
    rw [expandingSystemSet_succ, ih, funext (shiftedStretchSeq_eq_singleton_point hm k),
      multivaluedImage_shiftedStretchPoint_slab]
    rcases k with _ | _ | r
    · norm_num [shiftedStretchBounds]
    · norm_num [shiftedStretchBounds]
    · have hne : r + 2 ≠ 1 := by omega
      simp only [shiftedStretchBounds, hne, ↓reduceIte, add_zero]
      rw [show 2 * (-5 * (2 : ℝ) ^ r) = -5 * (2 : ℝ) ^ (r + 1) by ring,
        show 2 * (3 * (2 : ℝ) ^ r) = 3 * (2 : ℝ) ^ (r + 1) by ring]

/-- Strict outward expansion $C_n \subsetneq C_{n+1}$ at every step $n \in \mathbb{N}$ for
`shiftedStretchSeq` starting from `euclideanCube m` ($m > 0$). -/
theorem expandingSystemSet_shiftedStretchSeq_ssubset {m : ℕ} (hm : 0 < m) (n : ℕ) :
    expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) n ⊂
      expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) (n + 1) := by
  rw [expandingSystemSet_shiftedStretchSeq_eq_slab hm n,
    expandingSystemSet_shiftedStretchSeq_eq_slab hm (n + 1)]
  have hbounds : (shiftedStretchBounds (n + 1)).1 < (shiftedStretchBounds n).1 ∧
      (shiftedStretchBounds n).2 < (shiftedStretchBounds (n + 1)).2 ∧
      (shiftedStretchBounds n).1 < 0 ∧ 0 < (shiftedStretchBounds n).2 := by
    rcases n with _ | _ | r
    · norm_num [shiftedStretchBounds]
    · norm_num [shiftedStretchBounds]
    · simp only [shiftedStretchBounds, pow_succ]
      have hpow : (0 : ℝ) < (2 : ℝ) ^ r := by positivity
      exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun x ⟨hx0, hxj⟩ ↦
    ⟨⟨hbounds.1.le.trans hx0.1, hx0.2.trans hbounds.2.1.le⟩, hxj⟩, fun heq ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin m) :=
    (shiftedStretchBounds (n + 1)).2 • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have hw_succ : w ∈ {x : EuclideanSpace ℝ (Fin m) |
      x ⟨0, hm⟩ ∈ Set.Icc (shiftedStretchBounds (n + 1)).1 (shiftedStretchBounds (n + 1)).2 ∧
        ∀ j : Fin m, j ≠ ⟨0, hm⟩ → x j ∈ Set.Icc (-1 : ℝ) 1} := by
    refine ⟨?_, fun j hj ↦ by simp [w, hj]⟩
    simp only [w, PiLp.smul_apply, single_apply_self, smul_eq_mul, mul_one, Set.mem_Icc]
    exact ⟨by linarith [hbounds.1, hbounds.2.1, hbounds.2.2.1, hbounds.2.2.2], le_rfl⟩
  rw [← heq] at hw_succ
  have hw0 : w ⟨0, hm⟩ ≤ (shiftedStretchBounds n).2 := hw_succ.1.2
  simp only [w, PiLp.smul_apply, single_apply_self, smul_eq_mul, mul_one] at hw0
  linarith [hbounds.2.1]

/-- Outward inclusion $C_n \subseteq T_n(C_n)$ at every step $n \in \mathbb{N}$ for
`shiftedStretchSeq` on `euclideanCube m` ($m > 0$). -/
lemma expandingSystemSet_shiftedStretchSeq_subset {m : ℕ} (hm : 0 < m) (n : ℕ) :
    expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) n ⊆
      multivaluedImage (shiftedStretchSeq hm n)
        (expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) n) := by
  rw [← expandingSystemSet_succ]; exact (expandingSystemSet_shiftedStretchSeq_ssubset hm n).subset

/-- Pairwise disjointness of fibers for `shiftedStretchSeq hm n` whenever $x \neq y$. -/
theorem disjoint_shiftedStretchSeq {m : ℕ} (hm : 0 < m) (n : ℕ)
    {x y : EuclideanSpace ℝ (Fin m)} (hxy : x ≠ y) :
    Disjoint (shiftedStretchSeq hm n x) (shiftedStretchSeq hm n y) := by
  rw [shiftedStretchSeq_eq_singleton_point, shiftedStretchSeq_eq_singleton_point,
    Set.disjoint_singleton]
  intro heq; apply hxy; ext j
  by_cases hj : j = ⟨0, hm⟩
  · subst hj
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) heq
    rw [shiftedStretchPoint_apply_zero, shiftedStretchPoint_apply_zero] at h0; linarith
  · have hj_eq := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v j) heq
    rwa [shiftedStretchPoint_apply_ne hm _ x hj, shiftedStretchPoint_apply_ne hm _ y hj] at hj_eq

/-- Every fiber of `shiftedStretchSeq hm n` in $\mathbb{R}^m$ ($m > 0$) has volume zero. -/
lemma volume_real_shiftedStretchSeq_eq_zero {m : ℕ} (hm : 0 < m) (n : ℕ)
    (x : EuclideanSpace ℝ (Fin m)) :
    MeasureTheory.volume.real (shiftedStretchSeq hm n x) = 0 := by
  rw [shiftedStretchSeq_eq_singleton_point]; exact volume_real_singleton_eq_zero hm _

/-- Time-independent positive smooth energy density $\delta(x) = \exp(-10 x_0)$ on $\mathbb{R}^m$
($m > 0$). -/
noncomputable def shiftedStretchDensity {m : ℕ} (hm : 0 < m)
    (x : EuclideanSpace ℝ (Fin m)) : ℝ := Real.exp (-10 * x ⟨0, hm⟩)
/-- Definitional unfolding of `shiftedStretchDensity`. -/
lemma shiftedStretchDensity_def {m : ℕ} (hm : 0 < m) (x : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchDensity hm x = Real.exp (-10 * x ⟨0, hm⟩) := rfl
/-- At the origin $0 \in \mathbb{R}^m$, `shiftedStretchDensity hm 0` equals $1$. -/
@[simp] lemma shiftedStretchDensity_zero {m : ℕ} (hm : 0 < m) : shiftedStretchDensity hm 0 = 1 := by
  simp [shiftedStretchDensity]

/-- Strictly positive transfer function $f_n(u, v, w)$ for the static-density shifted-stretch
counterexample, strictly decreasing in both fiber volume $v$ and displacement $w$. -/
noncomputable def shiftedStretchTransfer (n : ℕ) (u v w : ℝ) : ℝ :=
  let b : ℝ := if n = 1 then -1 else 0
  (if 0 < u then
      Real.exp (-10 * (2 * (-(1 / 10 : ℝ) * Real.log u) + b) +
        |-(1 / 10 : ℝ) * Real.log u + b|)
    else 1) * Real.exp (-(v + w))
/-- Definitional unfolding of `shiftedStretchTransfer`. -/
lemma shiftedStretchTransfer_def (n : ℕ) (u v w : ℝ) :
    shiftedStretchTransfer n u v w =
      let b : ℝ := if n = 1 then -1 else 0
      (if 0 < u then
          Real.exp (-10 * (2 * (-(1 / 10 : ℝ) * Real.log u) + b) +
            |-(1 / 10 : ℝ) * Real.log u + b|)
        else 1) * Real.exp (-(v + w)) := rfl

private lemma shiftedStretchTransfer_factor_pos (n : ℕ) (u : ℝ) :
    (0 : ℝ) < (if 0 < u then
      Real.exp (-10 * (2 * (-(1 / 10 : ℝ) * Real.log u) + (if n = 1 then (-1 : ℝ) else 0)) +
        |-(1 / 10 : ℝ) * Real.log u + (if n = 1 then (-1 : ℝ) else 0)|)
      else (1 : ℝ)) := by
  by_cases hu : 0 < u
  · simp only [hu, ↓reduceIte]; exact Real.exp_pos _
  · simp only [hu, ↓reduceIte]; exact zero_lt_one

/-- Nonnegativity of `shiftedStretchTransfer` across all real arguments. -/
lemma shiftedStretchTransfer_nonneg (n : ℕ) (u v w : ℝ) :
    0 ≤ shiftedStretchTransfer n u v w :=
  mul_nonneg (shiftedStretchTransfer_factor_pos n u).le (Real.exp_pos _).le
/-- Strict decrease of `shiftedStretchTransfer n u v w` in the volume variable $v$. -/
lemma shiftedStretchTransfer_strictAnti_volume (n : ℕ) (u : ℝ) {v₁ v₂ : ℝ} (hv : v₁ < v₂)
    (w : ℝ) : shiftedStretchTransfer n u v₂ w < shiftedStretchTransfer n u v₁ w :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
    (shiftedStretchTransfer_factor_pos n u)
/-- Strict decrease of `shiftedStretchTransfer n u v w` in the displacement variable $w$. -/
lemma shiftedStretchTransfer_strictAnti_dist (n : ℕ) (u v : ℝ) {w₁ w₂ : ℝ} (hw : w₁ < w₂) :
    shiftedStretchTransfer n u v w₂ < shiftedStretchTransfer n u v w₁ :=
  mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith))
    (shiftedStretchTransfer_factor_pos n u)
/-- Exact density transfer identity $\delta(y) = f_n(\delta(x), V(T_n(x)), d(x, T_n(x)))$ at every
step $n \in \mathbb{N}$ for `shiftedStretchDensity`, `shiftedStretchTransfer`, and
`shiftedStretchSeq`. -/
theorem shiftedStretchDensity_eq_transfer {m : ℕ} (hm : 0 < m) (n : ℕ)
    {x y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ shiftedStretchSeq hm n x) :
    shiftedStretchDensity hm y =
      shiftedStretchTransfer n (shiftedStretchDensity hm x)
        (MeasureTheory.volume.real (shiftedStretchSeq hm n x))
        (Metric.infDist x (shiftedStretchSeq hm n x)) := by
  rw [volume_real_shiftedStretchSeq_eq_zero hm n x]
  rw [shiftedStretchSeq_eq_singleton_point] at hy ⊢
  rw [Set.mem_singleton_iff] at hy; subst hy
  have hexp_pos : 0 < Real.exp (-10 * x ⟨0, hm⟩) := Real.exp_pos _
  rw [Metric.infDist_singleton, dist_eq_norm, norm_sub_shiftedStretchPoint,
    shiftedStretchDensity_def, shiftedStretchDensity_def, shiftedStretchPoint_apply_zero,
    shiftedStretchTransfer_def]
  simp only [hexp_pos, ↓reduceIte, Real.log_exp]
  rw [show -(1 / 10 : ℝ) * (-10 * x ⟨0, hm⟩) = x ⟨0, hm⟩ by ring, ← Real.exp_add]
  congr 1; ring

/-- Dissipative exponential transfer law $g(u, v, w) = \max(u, 0) \exp(-(v + w))$. -/
noncomputable def dissipativeExpTransfer (u v w : ℝ) : ℝ := max u 0 * Real.exp (-(v + w))
/-- Definitional unfolding of `dissipativeExpTransfer`. -/
lemma dissipativeExpTransfer_def (u v w : ℝ) :
    dissipativeExpTransfer u v w = max u 0 * Real.exp (-(v + w)) := rfl
/-- Nonnegativity of `dissipativeExpTransfer` for all $(u, v, w) \in \mathbb{R}^3$. -/
lemma dissipativeExpTransfer_nonneg (u v w : ℝ) : 0 ≤ dissipativeExpTransfer u v w :=
  mul_nonneg (le_max_right u 0) (Real.exp_pos _).le
/-- Dissipativity `dissipativeExpTransfer u v w ≤ u` for all $u, v, w \ge 0$. -/
lemma dissipativeExpTransfer_le_self {u v w : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) :
    dissipativeExpTransfer u v w ≤ u := by
  rw [dissipativeExpTransfer_def, max_eq_left hu]
  have hexp : Real.exp (-(v + w)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  nlinarith
/-- Strict decrease of `dissipativeExpTransfer` in the volume variable $v$ when $u > 0$. -/
lemma dissipativeExpTransfer_strictAnti_volume {u v₁ v₂ : ℝ} (hu : 0 < u) (hv : v₁ < v₂)
    (w : ℝ) : dissipativeExpTransfer u v₂ w < dissipativeExpTransfer u v₁ w := by
  rw [dissipativeExpTransfer_def, dissipativeExpTransfer_def, max_eq_left hu.le]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hu
/-- Strict decrease of `dissipativeExpTransfer` in the displacement variable $w$ when $u > 0$. -/
lemma dissipativeExpTransfer_strictAnti_dist {u : ℝ} (hu : 0 < u) (v : ℝ) {w₁ w₂ : ℝ}
    (hw : w₁ < w₂) : dissipativeExpTransfer u v w₂ < dissipativeExpTransfer u v w₁ := by
  rw [dissipativeExpTransfer_def, dissipativeExpTransfer_def, max_eq_left hu.le]
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) hu

/-- Time-indexed evolving density sequence $\delta_n : \mathbb{R}^m \to \mathbb{R}$ ($m > 0$)
starting from $\delta_0 \equiv 1$ and evolving along `shiftedStretchSeq` via
`dissipativeExpTransfer`. -/
noncomputable def shiftedStretchDensitySeq {m : ℕ} (hm : 0 < m) :
    ℕ → EuclideanSpace ℝ (Fin m) → ℝ
  | 0, _ => 1
  | n + 1, y =>
      let d := (y ⟨0, hm⟩ + (if n = 1 then (-1 : ℝ) else 0)) / 2
      shiftedStretchDensitySeq hm n (y - d • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)) *
        Real.exp (-|d|)
/-- Definitional unfolding of `shiftedStretchDensitySeq`. -/
lemma shiftedStretchDensitySeq_def {m : ℕ} (hm : 0 < m) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchDensitySeq hm n y =
      match n with
      | 0 => 1
      | k + 1 =>
          let d := (y ⟨0, hm⟩ + (if k = 1 then (-1 : ℝ) else 0)) / 2
          shiftedStretchDensitySeq hm k (y - d • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)) *
            Real.exp (-|d|) := by cases n <;> rfl
/-- Initial uniform unit density `shiftedStretchDensitySeq hm 0 y = 1`. -/
@[simp] lemma shiftedStretchDensitySeq_zero {m : ℕ} (hm : 0 < m) (y : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchDensitySeq hm 0 y = 1 := rfl
/-- Stepwise recursion formula for `shiftedStretchDensitySeq hm (n + 1)`. -/
@[simp] lemma shiftedStretchDensitySeq_succ {m : ℕ} (hm : 0 < m) (n : ℕ)
    (y : EuclideanSpace ℝ (Fin m)) :
    shiftedStretchDensitySeq hm (n + 1) y =
      shiftedStretchDensitySeq hm n
        (y - ((y ⟨0, hm⟩ + (if n = 1 then (-1 : ℝ) else 0)) / 2) •
          EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)) *
        Real.exp (-|(y ⟨0, hm⟩ + (if n = 1 then (-1 : ℝ) else 0)) / 2|) := rfl
/-- Strict positivity of `shiftedStretchDensitySeq hm n y` for all $n$ and $y$. -/
lemma shiftedStretchDensitySeq_pos {m : ℕ} (hm : 0 < m) (n : ℕ) (y : EuclideanSpace ℝ (Fin m)) :
    0 < shiftedStretchDensitySeq hm n y := by
  induction n generalizing y with
  | zero => simp
  | succ _ ih => exact mul_pos (ih _) (Real.exp_pos _)

/-- Exact evolving-density transition law
$\delta_{n+1}(y) = g(\delta_n(x), V(T_n(x)), d(x, T_n(x)))$ at every step $n \in \mathbb{N}$ for
`shiftedStretchDensitySeq`, `dissipativeExpTransfer`, and `shiftedStretchSeq`. -/
theorem shiftedStretchDensitySeq_eq_transfer {m : ℕ} (hm : 0 < m) (n : ℕ)
    {x y : EuclideanSpace ℝ (Fin m)} (hy : y ∈ shiftedStretchSeq hm n x) :
    shiftedStretchDensitySeq hm (n + 1) y =
      dissipativeExpTransfer (shiftedStretchDensitySeq hm n x)
        (MeasureTheory.volume.real (shiftedStretchSeq hm n x))
        (Metric.infDist x (shiftedStretchSeq hm n x)) := by
  rw [volume_real_shiftedStretchSeq_eq_zero hm n x]
  rw [shiftedStretchSeq_eq_singleton_point] at hy ⊢
  rw [Set.mem_singleton_iff] at hy; subst hy
  let b : ℝ := if n = 1 then -1 else 0
  have hd : (shiftedStretchPoint hm b x ⟨0, hm⟩ + b) / 2 = x ⟨0, hm⟩ + b := by
    rw [shiftedStretchPoint_apply_zero]; ring
  have hpre : shiftedStretchPoint hm b x -
      (x ⟨0, hm⟩ + b) • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) = x := by simp [shiftedStretchPoint]
  rw [shiftedStretchDensitySeq_succ, hd, hpre, Metric.infDist_singleton, dist_eq_norm,
    norm_sub_shiftedStretchPoint, dissipativeExpTransfer_def,
    max_eq_left (shiftedStretchDensitySeq_pos hm n x).le, zero_add]

private lemma mem_cumulativeFixedPoints_shiftedStretchSeq_zero_iff {m : ℕ} (hm : 0 < m)
    {x : EuclideanSpace ℝ (Fin m)} :
    x ∈ cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0 ↔
      x ∈ euclideanCube m ∧ x ⟨0, hm⟩ = 0 := by
  rw [cumulativeFixedPoints_zero, mem_multivaluedFixedPoints_iff, shiftedStretchSeq_zero,
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hxC, hfix⟩ ↦ ⟨hxC, ?_⟩, fun ⟨hxC, hx0⟩ ↦ ⟨hxC, by simp [hx0]⟩⟩
  have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) hfix
  simp only [PiLp.add_apply, PiLp.smul_apply, single_apply_self, smul_eq_mul, mul_one] at h0
  linarith

/-- The origin $0$ belongs to `cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0`. -/
lemma zero_mem_cumulativeFixedPoints_shiftedStretchSeq_zero {m : ℕ} (hm : 0 < m) :
    (0 : EuclideanSpace ℝ (Fin m)) ∈
      cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0 :=
  (mem_cumulativeFixedPoints_shiftedStretchSeq_zero_iff hm).mpr ⟨zero_mem_euclideanCube m, rfl⟩

/-- The vector $-e_0$ lies in `expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) 1`
outside `cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0`. -/
lemma neg_single_mem_expandingSystemSet_diff_cumulativeFixedPoints_zero {m : ℕ} (hm : 0 < m) :
    -EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) ∈
      expandingSystemSet (euclideanCube m) (shiftedStretchSeq hm) 1 \
        cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0 := by
  let e₀ : EuclideanSpace ℝ (Fin m) := EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)
  have hmem_cube : -e₀ ∈ euclideanCube m := fun i ↦ by
    by_cases hi : i = ⟨0, hm⟩
    · subst hi; simp [e₀]
    · simp [e₀, hi]
  refine ⟨subset_expandingSystemSet (expandingSystemSet_shiftedStretchSeq_subset hm) 1 hmem_cube,
    fun hfix ↦ ?_⟩
  have h0 := ((mem_cumulativeFixedPoints_shiftedStretchSeq_zero_iff hm).mp hfix).2
  simp at h0

/-- Under `shiftedStretchDensity`, $-e_0 \in C_1 \setminus F_1$ has strictly greater density than
$0 \in F_1$. -/
theorem shiftedStretchDensity_zero_lt_neg_single {m : ℕ} (hm : 0 < m) :
    shiftedStretchDensity hm 0 <
      shiftedStretchDensity hm (-EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)) := by
  rw [shiftedStretchDensity_zero, shiftedStretchDensity_def]
  simp only [PiLp.neg_apply, single_apply_self, mul_neg, mul_one, neg_neg]
  exact Real.one_lt_exp_iff.mpr (by norm_num)

/-- Refutation of $F_1 \subseteq T_{t_2}(F_1)$ for `shiftedStretchSeq` on `euclideanCube m`
($m > 0$). -/
theorem not_cumulativeFixedPoints_zero_subset_multivaluedImage_shiftedStretchSeq_one {m : ℕ}
    (hm : 0 < m) :
    ¬ (cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0 ⊆
        multivaluedImage (shiftedStretchSeq hm 1)
          (cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 0)) := by
  intro hsub
  rcases mem_multivaluedImage_iff.mp
      (hsub (zero_mem_cumulativeFixedPoints_shiftedStretchSeq_zero hm)) with ⟨x, hxF, h0Tx⟩
  have hx0 : x ⟨0, hm⟩ = 0 := ((mem_cumulativeFixedPoints_shiftedStretchSeq_zero_iff hm).mp hxF).2
  rw [shiftedStretchSeq_one, Set.mem_singleton_iff] at h0Tx
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) h0Tx
  simp only [PiLp.zero_apply, PiLp.add_apply, PiLp.smul_apply, single_apply_self, smul_eq_mul,
    mul_one, hx0] at hcoord
  norm_num at hcoord

/-- For every $m > 0$, `cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 1 = ∅`. -/
theorem cumulativeFixedPoints_shiftedStretchSeq_one_eq_empty {m : ℕ} (hm : 0 < m) :
    cumulativeFixedPoints (euclideanCube m) (shiftedStretchSeq hm) 1 = ∅ := by
  ext x
  rw [cumulativeFixedPoints_succ, Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hx0 hx1
  have hx_coord0 : x ⟨0, hm⟩ = 0 :=
    ((mem_cumulativeFixedPoints_shiftedStretchSeq_zero_iff hm).mp hx0).2
  have hx_fix1 : x ∈ shiftedStretchSeq hm 1 x := (mem_multivaluedFixedPoints_iff.mp hx1).2
  rw [shiftedStretchSeq_one, Set.mem_singleton_iff] at hx_fix1
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin m) ↦ v ⟨0, hm⟩) hx_fix1
  simp only [PiLp.add_apply, PiLp.smul_apply, single_apply_self, smul_eq_mul, mul_one,
    hx_coord0] at hcoord
  norm_num at hcoord

/-- For every $m > 0$, `remnantFixedPoints (euclideanCube m) (shiftedStretchSeq hm) = ∅`. -/
theorem remnantFixedPoints_shiftedStretchSeq_eq_empty {m : ℕ} (hm : 0 < m) :
    remnantFixedPoints (euclideanCube m) (shiftedStretchSeq hm) = ∅ := by
  rw [← iInter_cumulativeFixedPoints_eq_remnantFixedPoints]
  refine Set.eq_empty_of_subset_empty ?_
  rw [← cumulativeFixedPoints_shiftedStretchSeq_one_eq_empty hm]
  exact Set.iInter_subset _ 1

/-- Three-dimensional specialization on `euclideanUnitCube`: outward invariance
$F_1 \subseteq T_{t_2}(F_1)$ fails for `shiftedStretchSeq (by decide : 0 < 3)`. -/
theorem not_cumulativeFixedPoints_zero_subset_euclideanUnitCube :
    ¬ (cumulativeFixedPoints euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) 0 ⊆
        multivaluedImage (shiftedStretchSeq (by decide : 0 < 3) 1)
          (cumulativeFixedPoints euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) 0)) := by
  rw [← euclideanCube_three_eq_euclideanUnitCube]
  exact not_cumulativeFixedPoints_zero_subset_multivaluedImage_shiftedStretchSeq_one
    (by decide : 0 < 3)

/-- Three-dimensional specialization on `euclideanUnitCube`: $F_2 = \emptyset$ for
`shiftedStretchSeq (by decide : 0 < 3)`. -/
theorem cumulativeFixedPoints_one_euclideanUnitCube_eq_empty :
    cumulativeFixedPoints euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) 1 = ∅ := by
  rw [← euclideanCube_three_eq_euclideanUnitCube]
  exact cumulativeFixedPoints_shiftedStretchSeq_one_eq_empty (by decide : 0 < 3)

/-- Three-dimensional specialization on `euclideanUnitCube`: $F = \bigcap_n \mathrm{Fix}(T_n) =
\emptyset$ for `shiftedStretchSeq (by decide : 0 < 3)`. -/
theorem remnantFixedPoints_euclideanUnitCube_shiftedStretchSeq_eq_empty :
    remnantFixedPoints euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) = ∅ := by
  rw [← euclideanCube_three_eq_euclideanUnitCube]
  exact remnantFixedPoints_shiftedStretchSeq_eq_empty (by decide : 0 < 3)

/-- Three-dimensional specialization on `euclideanUnitCube`: there exist $x \in F_1$ and
$y \in C_1 \setminus F_1$ with strictly higher static density $\delta(x) < \delta(y)$. -/
theorem shiftedStretchDensity_dominance_fails_euclideanUnitCube :
    ∃ x ∈ cumulativeFixedPoints euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) 0,
      ∃ y ∈ expandingSystemSet euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) 1 \
          cumulativeFixedPoints euclideanUnitCube (shiftedStretchSeq (by decide : 0 < 3)) 0,
        shiftedStretchDensity (by decide : 0 < 3) x <
          shiftedStretchDensity (by decide : 0 < 3) y := by
  rw [← euclideanCube_three_eq_euclideanUnitCube]
  exact ⟨0, zero_mem_cumulativeFixedPoints_shiftedStretchSeq_zero (by decide : 0 < 3),
    -EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ),
    neg_single_mem_expandingSystemSet_diff_cumulativeFixedPoints_zero (by decide : 0 < 3),
    shiftedStretchDensity_zero_lt_neg_single (by decide : 0 < 3)⟩

end ShiftedStretchCounterexample

section DissipativeHighEnergyFixedPoints

open Filter Topology MeasureTheory

/-- Locus $\{x \in A \mid \forall z \in A,\, \delta(z) \le \delta(x)\}$ maximizing $\delta$ on
$A$. -/
def maxDensityLocus {X : Type*} (A : Set X) (δ : X → ℝ) : Set X :=
  {x ∈ A | ∀ z ∈ A, δ z ≤ δ x}
/-- Definitional unfolding of `maxDensityLocus`. -/
lemma maxDensityLocus_def {X : Type*} (A : Set X) (δ : X → ℝ) :
    maxDensityLocus A δ = {x ∈ A | ∀ z ∈ A, δ z ≤ δ x} := rfl
/-- Membership characterization for `maxDensityLocus`. -/
@[simp, grind =] lemma mem_maxDensityLocus_iff {X : Type*} {A : Set X} {δ : X → ℝ} {x : X} :
    x ∈ maxDensityLocus A δ ↔ x ∈ A ∧ ∀ z ∈ A, δ z ≤ δ x := Iff.rfl
/-- Every point of `maxDensityLocus A δ` belongs to $A$. -/
lemma maxDensityLocus_subset {X : Type*} (A : Set X) (δ : X → ℝ) :
    maxDensityLocus A δ ⊆ A := fun _ hx ↦ hx.1
/-- On a nonempty compact set $A \subseteq X$, any upper semicontinuous function $\delta$ on $A$
attains its maximum, so `maxDensityLocus A δ` is nonempty. -/
theorem maxDensityLocus_nonempty {X : Type*} [TopologicalSpace X] {A : Set X} {δ : X → ℝ}
    (hA_ne : A.Nonempty) (hA_cpt : IsCompact A) (hδ_usc : UpperSemicontinuousOn δ A) :
    (maxDensityLocus A δ).Nonempty :=
  let ⟨x, hxA, hx_max⟩ := hδ_usc.exists_isMaxOn hA_ne hA_cpt
  ⟨x, hxA, fun _ hzA ↦ hx_max hzA⟩
/-- Compactness of `maxDensityLocus A δ` when $A$ is compact and $\delta$ is upper semicontinuous
on $A$. -/
theorem isCompact_maxDensityLocus {X : Type*} [TopologicalSpace X] {A : Set X} {δ : X → ℝ}
    (hA_cpt : IsCompact A) (hδ_usc : UpperSemicontinuousOn δ A) :
    IsCompact (maxDensityLocus A δ) := by
  rcases A.eq_empty_or_nonempty with rfl | hA_ne
  · simp [maxDensityLocus]
  · obtain ⟨x₀, hx₀⟩ := maxDensityLocus_nonempty hA_ne hA_cpt hδ_usc
    have heq : maxDensityLocus A δ = A ∩ δ ⁻¹' Set.Ici (δ x₀) := by
      ext x; simp only [mem_maxDensityLocus_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici]
      exact ⟨fun ⟨hxA, hmax⟩ ↦ ⟨hxA, hmax x₀ hx₀.1⟩,
        fun ⟨hxA, hge⟩ ↦ ⟨hxA, fun z hzA ↦ (hx₀.2 z hzA).trans hge⟩⟩
    exact heq ▸ hδ_usc.isCompact_inter_preimage_Ici hA_cpt (δ x₀)
/-- Closedness of `maxDensityLocus A δ` in a Hausdorff topological space when $A$ is compact and
$\delta$ is upper semicontinuous on $A$. -/
theorem isClosed_maxDensityLocus {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    {δ : X → ℝ} (hA_cpt : IsCompact A) (hδ_usc : UpperSemicontinuousOn δ A) :
    IsClosed (maxDensityLocus A δ) :=
  (isCompact_maxDensityLocus hA_cpt hδ_usc).isClosed
/-- Convexity of `maxDensityLocus A δ` whenever $\delta$ has convex restricted superlevel sets
$\{x \in A \mid \alpha \le \delta(x)\}$ for all $\alpha \in \mathbb{R}$. -/
theorem convex_maxDensityLocus {X : Type*} [AddCommMonoid X] [Module ℝ X] {A : Set X}
    {δ : X → ℝ} (hδ_qconc : ∀ α : ℝ, Convex ℝ {x ∈ A | α ≤ δ x}) :
    Convex ℝ (maxDensityLocus A δ) := fun x hx _ hy _ _ ha hb hab ↦
  let ⟨hmemA, hge⟩ := hδ_qconc (δ x) ⟨hx.1, le_rfl⟩ ⟨hy.1, hy.2 x hx.1⟩ ha hb hab
  ⟨hmemA, fun z hzA ↦ (hx.2 z hzA).trans hge⟩
/-- Every point $x \in \mathrm{maxDensityLocus}(A, \delta)$ strictly dominates
$A \setminus \mathrm{maxDensityLocus}(A, \delta)$ in density. -/
lemma lt_of_mem_maxDensityLocus_of_mem_diff {X : Type*} {A : Set X} {δ : X → ℝ} {x y : X}
    (hx : x ∈ maxDensityLocus A δ) (hy : y ∈ A \ maxDensityLocus A δ) : δ y < δ x :=
  lt_of_le_of_ne (hx.2 y hy.1) fun heq ↦ hy.2 ⟨hy.1, fun z hzA ↦ (hx.2 z hzA).trans heq.symm.le⟩

private lemma upperHemicontinuousOn_mono {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {A B : Set X} {T : X → Set Y} (hAB : A ⊆ B) (hT : UpperHemicontinuousOn T B) :
    UpperHemicontinuousOn T A := by
  rw [upperHemicontinuousOn_iff_exists_open] at hT ⊢
  intro x hxA U hUo hTU
  obtain ⟨V, hVo, hxV, hV⟩ := hT x (hAB hxA) U hUo hTU
  exact ⟨V, hVo, hxV, fun x' hx'A hx'V ↦ hV x' (hAB hx'A) hx'V⟩

private lemma upperSemicontinuousOn_mono {X : Type*} [TopologicalSpace X] {A B : Set X}
    {δ : X → ℝ} (hAB : A ⊆ B) (hδ : UpperSemicontinuousOn δ B) : UpperSemicontinuousOn δ A :=
  fun x hxA c hc ↦ Filter.mem_of_superset (nhdsWithin_mono x hAB (hδ x (hAB hxA) c hc))
    Set.Subset.rfl

private lemma nonneg_on_expandingSystemSet {m : ℕ} {C : Set (EuclideanSpace ℝ (Fin m))}
    {T : ℕ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {δ : EuclideanSpace ℝ (Fin m) → ℝ} {f : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hδ_nonneg : ∀ x ∈ C, 0 ≤ δ x)
    (hf_eq : ∀ n, ∀ x ∈ expandingSystemSet C T n, ∀ y ∈ T n x,
      δ y = f n (δ x) (MeasureTheory.volume.real (T n x)) (Metric.infDist x (T n x)))
    (hf_nonneg : ∀ n u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ f n u v w) (n : ℕ) :
    ∀ x ∈ expandingSystemSet C T n, 0 ≤ δ x := by
  induction n with
  | zero => exact hδ_nonneg
  | succ k ih =>
    intro y hy; rcases mem_multivaluedImage_iff.mp hy with ⟨x, hx, hyTx⟩
    exact hf_eq k x hx y hyTx ▸ hf_nonneg k (δ x) _ _ (ih x hx) ENNReal.toReal_nonneg
      Metric.infDist_nonneg

private lemma highDensityFixedPoints_on_set {m : ℕ} {K : Set (EuclideanSpace ℝ (Fin m))}
    {S : EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {δ : EuclideanSpace ℝ (Fin m) → ℝ} {g : ℝ → ℝ → ℝ → ℝ}
    (hK_ne : K.Nonempty) (hK_conv : Convex ℝ K) (hK_cpt : IsCompact K)
    (hS_conv : IsConvexMultivaluedOn K S) (hS_uhc : UpperHemicontinuousOn S K)
    (hS_cpt : ∀ x ∈ K, IsCompact (S x)) (hK_sub : K ⊆ multivaluedImage S K)
    (hδ_usc : UpperSemicontinuousOn δ K) (hδ_nonneg : ∀ x ∈ K, 0 ≤ δ x)
    (hδ_pos : ∃ z ∈ K, 0 < δ z) (hδ_qconc : ∀ α : ℝ, Convex ℝ {x ∈ K | α ≤ δ x})
    (hg_eq : ∀ x ∈ K, ∀ y ∈ S x,
      δ y = g (δ x) (MeasureTheory.volume.real (S x)) (Metric.infDist x (S x)))
    (hg_lt : ∀ u v w, 0 < u → 0 ≤ v → 0 < w → g u v w < g u v 0)
    (hg_dissip : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → g u v w ≤ u) :
    let H := maxDensityLocus K δ
    H.Nonempty ∧ IsCompact H ∧ Convex ℝ H ∧ H ⊆ multivaluedImage S H ∧
      (∀ x ∈ K \ multivaluedFixedPoints K S, Disjoint (S x) H) ∧
      (H ∩ multivaluedFixedPoints K S).Nonempty ∧
      IsCompact (H ∩ multivaluedFixedPoints K S) ∧ Convex ℝ (H ∩ multivaluedFixedPoints K S) ∧
      (∀ x ∈ H ∩ multivaluedFixedPoints K S, ∀ y ∈ K \ H, δ y < δ x) := by
  intro H
  have hH_ne : H.Nonempty := maxDensityLocus_nonempty hK_ne hK_cpt hδ_usc
  have hH_cpt : IsCompact H := isCompact_maxDensityLocus hK_cpt hδ_usc
  have hH_conv : Convex ℝ H := convex_maxDensityLocus hδ_qconc
  rcases hδ_pos with ⟨z₀, hz₀K, hz₀_pos⟩
  have hpre : ∀ x ∈ K, ∀ y ∈ S x, y ∈ H → x ∈ H ∧ x ∈ multivaluedFixedPoints K S := by
    intro x hxK y hySx hyH
    have hy_pos : 0 < δ y := hz₀_pos.trans_le (hyH.2 z₀ hz₀K)
    have hV : 0 ≤ MeasureTheory.volume.real (S x) := ENNReal.toReal_nonneg
    have hW : 0 ≤ Metric.infDist x (S x) := Metric.infDist_nonneg
    have hy_le_x : δ y ≤ δ x :=
      hg_eq x hxK y hySx ▸ hg_dissip (δ x) _ _ (hδ_nonneg x hxK) hV hW
    have hx_pos : 0 < δ x := hy_pos.trans_le hy_le_x
    have hW_zero : Metric.infDist x (S x) = 0 := by
      by_contra hW_ne
      have hlt : δ y < δ x := hg_eq x hxK y hySx ▸
        (hg_lt (δ x) _ _ hx_pos hV (lt_of_le_of_ne hW (Ne.symm hW_ne))).trans_le
          (hg_dissip (δ x) _ 0 hx_pos.le hV le_rfl)
      exact not_lt_of_ge (hyH.2 x hxK) hlt
    exact ⟨⟨hxK, fun z hz ↦ (hyH.2 z hz).trans hy_le_x⟩, mem_multivaluedFixedPoints_iff.mpr
      ⟨hxK, (infDist_eq_zero_iff_mem_of_isCompact (hS_cpt x hxK) ⟨y, hySx⟩ x).mp hW_zero⟩⟩
  have hH_sub : H ⊆ multivaluedImage S H := fun y hyH ↦
    let ⟨x, hxK, hySx⟩ := mem_multivaluedImage_iff.mp (hK_sub hyH.1)
    mem_multivaluedImage_iff.mpr ⟨x, (hpre x hxK y hySx hyH).1, hySx⟩
  obtain ⟨x₀, hx₀H, hx₀Sx₀⟩ :=
    exists_fixedPt_of_subset_multivaluedImage hH_ne hH_conv hH_cpt
      (hS_conv.mono (maxDensityLocus_subset K δ))
      (upperHemicontinuousOn_mono (maxDensityLocus_subset K δ) hS_uhc)
      (fun x hx ↦ hS_cpt x (maxDensityLocus_subset K δ hx)) hH_sub
  exact ⟨hH_ne, hH_cpt, hH_conv, hH_sub,
    fun x hx ↦ Set.disjoint_left.mpr fun y hySx hyH ↦ hx.2 (hpre x hx.1 y hySx hyH).2,
    ⟨x₀, hx₀H, mem_multivaluedFixedPoints_iff.mpr ⟨hx₀H.1, hx₀Sx₀⟩⟩,
    hH_cpt.inter_right (isCompact_multivaluedFixedPoints hK_cpt hS_uhc hS_cpt).isClosed,
    hH_conv.inter (hS_conv.convex_multivaluedFixedPoints hK_conv),
    fun _ hx _ hy ↦ lt_of_mem_maxDensityLocus_of_mem_diff hx.1 hy⟩

/-- Stagewise high-density fixed-point theorem for dissipative expanding multivalued systems in
$\mathbb{R}^m$: under outward covering $C_n \subseteq T_n(C_n)$, upper semicontinuous quasi-concave
density $\delta$ ($\delta \ge 0$ on $C$, $\delta > 0$ somewhere on $C$), and dissipative transfer
$f_n$, at every stage $n$ the maximum-density locus $H_n := \mathrm{maxDensityLocus}(C_n, \delta)$
satisfies $H_n \subseteq T_n(H_n)$, avoids fibers over non-stationary points, and intersects
$\mathrm{Fix}_{C_n}(T_n)$ in a nonempty compact convex high-density fixed-point field strictly
dominating $C_n \setminus H_n$. -/
theorem exists_highDensityFixedPoints_of_dissipative {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {T : ℕ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {δ : EuclideanSpace ℝ (Fin m) → ℝ} {f : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cpt : IsCompact C)
    (hT_conv : ∀ n, IsConvexMultivaluedOn (expandingSystemSet C T n) (T n))
    (hT_uhc : ∀ n, UpperHemicontinuousOn (T n) (expandingSystemSet C T n))
    (hT_cpt : ∀ n, ∀ x ∈ expandingSystemSet C T n, IsCompact (T n x))
    (h_sub : ∀ n, expandingSystemSet C T n ⊆ multivaluedImage (T n) (expandingSystemSet C T n))
    (hδ_usc : UpperSemicontinuous δ) (hδ_nonneg : ∀ x ∈ C, 0 ≤ δ x) (hδ_pos : ∃ x ∈ C, 0 < δ x)
    (hδ_qconc : ∀ α : ℝ, Convex ℝ {x : EuclideanSpace ℝ (Fin m) | α ≤ δ x})
    (hf_eq : ∀ n, ∀ x ∈ expandingSystemSet C T n, ∀ y ∈ T n x,
      δ y = f n (δ x) (MeasureTheory.volume.real (T n x)) (Metric.infDist x (T n x)))
    (hf_nonneg : ∀ n u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ f n u v w)
    (hf_lt : ∀ n u v w, 0 < u → 0 ≤ v → 0 < w → f n u v w < f n u v 0)
    (hf_dissip : ∀ n u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → f n u v w ≤ u) (n : ℕ) :
    let C_n := expandingSystemSet C T n
    let H_n := maxDensityLocus C_n δ
    H_n ⊆ multivaluedImage (T n) H_n ∧
      (∀ x ∈ C_n \ multivaluedFixedPoints C_n (T n), Disjoint (T n x) H_n) ∧
      (H_n ∩ multivaluedFixedPoints C_n (T n)).Nonempty ∧
      IsCompact (H_n ∩ multivaluedFixedPoints C_n (T n)) ∧
      Convex ℝ (H_n ∩ multivaluedFixedPoints C_n (T n)) ∧
      (∀ x ∈ H_n ∩ multivaluedFixedPoints C_n (T n), ∀ y ∈ C_n \ H_n, δ y < δ x) := by
  intro C_n H_n
  rcases hδ_pos with ⟨z₀, hz₀C, hz₀_pos⟩
  have hCn_conv : Convex ℝ C_n := convex_expandingSystemSet hC_conv hT_conv n
  exact (highDensityFixedPoints_on_set
    (expandingSystemSet_nonempty hC_ne h_sub n) hCn_conv
    (isCompact_expandingSystemSet hC_cpt hT_uhc hT_cpt n) (hT_conv n) (hT_uhc n) (hT_cpt n)
    (h_sub n) (hδ_usc.upperSemicontinuousOn C_n)
    (nonneg_on_expandingSystemSet hδ_nonneg hf_eq hf_nonneg n)
    ⟨z₀, subset_expandingSystemSet h_sub n hz₀C, hz₀_pos⟩ (fun α ↦ hCn_conv.inter (hδ_qconc α))
    (hf_eq n) (hf_lt n) (hf_dissip n)).2.2.2

/-- Cumulative and infinite-remnant high-density fixed-point theorem in $\mathbb{R}^m$: under
stationary non-dispersion ($x \in T_n(x) \implies T_n(x) \subseteq \{x\}$ on $C_n$), upper
semicontinuous quasi-concave regularity of $\delta$ on $C$ ($\delta \ge 0$ on $C$, $\delta > 0$
somewhere on $C$), and dissipative transfer $f_n$, the initial maximum-density locus
$M_0 := \mathrm{maxDensityLocus}(C, \delta)$ is nonempty, compact, convex, and contained in
$F := \mathrm{remnantFixedPoints}(C, T)$, so every $F_n$ and $F$ are nonempty, compact, and convex,
with $M_0$ strictly dominating $(\bigcup_n C_n) \setminus M_0$ and $(\bigcup_n C_n) \setminus F$. -/
theorem remnantFixedPoints_nonempty_of_dissipative {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {T : ℕ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {δ : EuclideanSpace ℝ (Fin m) → ℝ} {f : ℕ → ℝ → ℝ → ℝ → ℝ}
    (hC_ne : C.Nonempty) (hC_conv : Convex ℝ C) (hC_cpt : IsCompact C)
    (hT_conv : ∀ n, IsConvexMultivaluedOn (expandingSystemSet C T n) (T n))
    (hT_uhc : ∀ n, UpperHemicontinuousOn (T n) (expandingSystemSet C T n))
    (hT_cpt : ∀ n, ∀ x ∈ expandingSystemSet C T n, IsCompact (T n x))
    (h_sub : ∀ n, expandingSystemSet C T n ⊆ multivaluedImage (T n) (expandingSystemSet C T n))
    (hT_stat : ∀ n, ∀ x ∈ expandingSystemSet C T n, x ∈ T n x → T n x ⊆ {x})
    (hδ_usc : UpperSemicontinuousOn δ C) (hδ_nonneg : ∀ x ∈ C, 0 ≤ δ x) (hδ_pos : ∃ x ∈ C, 0 < δ x)
    (hδ_qconc : ∀ α : ℝ, Convex ℝ {x ∈ C | α ≤ δ x})
    (hf_eq : ∀ n, ∀ x ∈ expandingSystemSet C T n, ∀ y ∈ T n x,
      δ y = f n (δ x) (MeasureTheory.volume.real (T n x)) (Metric.infDist x (T n x)))
    (hf_nonneg : ∀ n u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → 0 ≤ f n u v w)
    (hf_lt : ∀ n u v w, 0 < u → 0 ≤ v → 0 < w → f n u v w < f n u v 0)
    (hf_dissip : ∀ n u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → f n u v w ≤ u) :
    (maxDensityLocus C δ).Nonempty ∧ IsCompact (maxDensityLocus C δ) ∧
      Convex ℝ (maxDensityLocus C δ) ∧ maxDensityLocus C δ ⊆ remnantFixedPoints C T ∧
      (∀ n : ℕ, (cumulativeFixedPoints C T n).Nonempty ∧
        IsCompact (cumulativeFixedPoints C T n) ∧ Convex ℝ (cumulativeFixedPoints C T n)) ∧
      (remnantFixedPoints C T).Nonempty ∧ IsCompact (remnantFixedPoints C T) ∧
      Convex ℝ (remnantFixedPoints C T) ∧
      (∀ x ∈ maxDensityLocus C δ,
        ∀ y ∈ (⋃ n, expandingSystemSet C T n) \ maxDensityLocus C δ, δ y < δ x) ∧
      (∀ x ∈ maxDensityLocus C δ,
        ∀ y ∈ (⋃ n, expandingSystemSet C T n) \ remnantFixedPoints C T, δ y < δ x) := by
  let M₀ := maxDensityLocus C δ
  have hM₀_ne : M₀.Nonempty := maxDensityLocus_nonempty hC_ne hC_cpt hδ_usc
  have ⟨z₀, hz₀M₀⟩ := hM₀_ne
  rcases hδ_pos with ⟨p₀, hp₀C, hp₀_pos⟩
  have hM_pos : 0 < δ z₀ := hp₀_pos.trans_le (hz₀M₀.2 p₀ hp₀C)
  have hδ_Cn_nonneg : ∀ n, ∀ x ∈ expandingSystemSet C T n, 0 ≤ δ x :=
    nonneg_on_expandingSystemSet hδ_nonneg hf_eq hf_nonneg
  have hstep_stat : ∀ n, ∀ x ∈ expandingSystemSet C T n, ∀ y ∈ T n x,
      δ x ≤ δ z₀ → δ z₀ ≤ δ y → x ∈ T n x ∧ y = x ∧ δ x = δ z₀ := by
    intro n x hxCn y hyTx hx_le hy_ge
    have hV : 0 ≤ MeasureTheory.volume.real (T n x) := ENNReal.toReal_nonneg
    have hW : 0 ≤ Metric.infDist x (T n x) := Metric.infDist_nonneg
    have hy_le_x : δ y ≤ δ x :=
      hf_eq n x hxCn y hyTx ▸ hf_dissip n (δ x) _ _ (hδ_Cn_nonneg n x hxCn) hV hW
    have hx_eq : δ x = δ z₀ := le_antisymm hx_le (hy_ge.trans hy_le_x)
    have hx_pos : 0 < δ x := hx_eq.symm ▸ hM_pos
    have hW_zero : Metric.infDist x (T n x) = 0 := by
      by_contra hW_ne
      have hlt : δ y < δ x := hf_eq n x hxCn y hyTx ▸
        (hf_lt n (δ x) _ _ hx_pos hV (lt_of_le_of_ne hW (Ne.symm hW_ne))).trans_le
          (hf_dissip n (δ x) _ 0 hx_pos.le hV le_rfl)
      linarith
    have hx_fix : x ∈ T n x :=
      (infDist_eq_zero_iff_mem_of_isCompact (hT_cpt n x hxCn) ⟨y, hyTx⟩ x).mp hW_zero
    exact ⟨hx_fix, Set.mem_singleton_iff.mp (hT_stat n x hxCn hx_fix hyTx), hx_eq⟩
  have hind : ∀ n, ∀ y ∈ expandingSystemSet C T n,
      δ y ≤ δ z₀ ∧ (δ z₀ ≤ δ y → y ∈ M₀) := fun n ↦ by
    induction n with
    | zero =>
      exact fun y hyC ↦ ⟨hz₀M₀.2 y hyC, fun hge ↦ ⟨hyC, fun z hzC ↦ (hz₀M₀.2 z hzC).trans hge⟩⟩
    | succ k ih =>
      intro y hyCk1; rcases mem_multivaluedImage_iff.mp hyCk1 with ⟨x, hxCk, hyTx⟩
      have hx_le : δ x ≤ δ z₀ := (ih x hxCk).1
      have hy_le_x : δ y ≤ δ x := hf_eq k x hxCk y hyTx ▸
        hf_dissip k (δ x) _ _ (hδ_Cn_nonneg k x hxCk) ENNReal.toReal_nonneg Metric.infDist_nonneg
      refine ⟨hy_le_x.trans hx_le, fun hy_ge ↦ ?_⟩
      obtain ⟨_, hyx, hx_eq⟩ := hstep_stat k x hxCk y hyTx hx_le hy_ge
      exact hyx ▸ (ih x hxCk).2 hx_eq.symm.le
  have hM₀_sub_rem : M₀ ⊆ remnantFixedPoints C T := fun z hzM₀ ↦
    mem_remnantFixedPoints_iff.mpr fun n ↦ by
      have hzCn : z ∈ expandingSystemSet C T n := subset_expandingSystemSet h_sub n hzM₀.1
      rcases mem_multivaluedImage_iff.mp (h_sub n hzCn) with ⟨x, hxCn, hzTx⟩
      obtain ⟨hx_fix, hzx, _⟩ := hstep_stat n x hxCn z hzTx ((hind n x hxCn).1) (hzM₀.2 z₀ hz₀M₀.1)
      exact hzx ▸ mem_multivaluedFixedPoints_iff.mpr ⟨hxCn, hx_fix⟩
  have hdom : ∀ x ∈ M₀, ∀ y ∈ (⋃ n, expandingSystemSet C T n) \ M₀, δ y < δ x := by
    intro x hxM₀ y ⟨hyU, hy_notM₀⟩
    rcases Set.mem_iUnion.mp hyU with ⟨n, hyCn⟩
    exact (lt_of_le_of_ne (hind n y hyCn).1
      fun heq ↦ hy_notM₀ ((hind n y hyCn).2 heq.symm.le)).trans_le (hxM₀.2 z₀ hz₀M₀.1)
  exact ⟨hM₀_ne, isCompact_maxDensityLocus hC_cpt hδ_usc, convex_maxDensityLocus hδ_qconc,
    hM₀_sub_rem, fun n ↦ ⟨hM₀_ne.mono fun z hz ↦ mem_cumulativeFixedPoints_iff.mpr fun i _ ↦
      (mem_remnantFixedPoints_iff.mp (hM₀_sub_rem hz)) i,
      isCompact_cumulativeFixedPoints hC_cpt hT_uhc hT_cpt n,
      convex_cumulativeFixedPoints hC_conv hT_conv n⟩,
    hM₀_ne.mono hM₀_sub_rem, isCompact_remnantFixedPoints hC_cpt hT_uhc hT_cpt,
    convex_remnantFixedPoints hC_conv hT_conv, hdom,
    fun x hxM₀ y ⟨hyU, hy_notRem⟩ ↦ hdom x hxM₀ y ⟨hyU, fun hyM₀ ↦ hy_notRem (hM₀_sub_rem hyM₀)⟩⟩

/-- Superlevel-localized high-density fixed-point theorem: if $C_n$ is compact, $\delta$ is upper
semicontinuous and quasi-concave on $C_n$, $\theta \in \mathbb{R}$ admits $z \in C_n$ with
$\theta \le \delta(z)$ and $0 < \delta(z)$, and on $E_n := \{x \in C_n \mid \theta \le \delta(x)\}$
we have $\delta \ge 0$ together with convexity, upper hemicontinuity, compact values, outward
covering $E_n \subseteq T_n(E_n)$, and dissipative transfer for $T_n$, then
$\mathrm{maxDensityLocus}(E_n, \delta)$ is nonempty, compact, convex, satisfies
$\mathrm{maxDensityLocus}(E_n, \delta) \subseteq T_n(\mathrm{maxDensityLocus}(E_n, \delta))$, and
intersects $\mathrm{Fix}_{E_n}(T_n)$ in a nonempty compact convex high-density fixed-point locus
strictly dominating $E_n \setminus \mathrm{maxDensityLocus}(E_n, \delta)$. -/
theorem exists_highDensityFixedPoints_of_highEnergySubregion {m : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin m))}
    {T : ℕ → EuclideanSpace ℝ (Fin m) → Set (EuclideanSpace ℝ (Fin m))}
    {δ : EuclideanSpace ℝ (Fin m) → ℝ} {f : ℕ → ℝ → ℝ → ℝ → ℝ} {n : ℕ} {θ : ℝ}
    (hCn_cpt : IsCompact (expandingSystemSet C T n))
    (hδ_usc : UpperSemicontinuousOn δ (expandingSystemSet C T n))
    (hδ_qconc : ∀ α : ℝ, Convex ℝ {x ∈ expandingSystemSet C T n | α ≤ δ x})
    (hθ_pos : ∃ z ∈ expandingSystemSet C T n, θ ≤ δ z ∧ 0 < δ z)
    (hδ_nonneg : ∀ x ∈ {x ∈ expandingSystemSet C T n | θ ≤ δ x}, 0 ≤ δ x)
    (hT_conv : IsConvexMultivaluedOn {x ∈ expandingSystemSet C T n | θ ≤ δ x} (T n))
    (hT_uhc : UpperHemicontinuousOn (T n) {x ∈ expandingSystemSet C T n | θ ≤ δ x})
    (hT_cpt : ∀ x ∈ {x ∈ expandingSystemSet C T n | θ ≤ δ x}, IsCompact (T n x))
    (hE_sub : {x ∈ expandingSystemSet C T n | θ ≤ δ x} ⊆
      multivaluedImage (T n) {x ∈ expandingSystemSet C T n | θ ≤ δ x})
    (hf_eq : ∀ x ∈ {x ∈ expandingSystemSet C T n | θ ≤ δ x}, ∀ y ∈ T n x,
      δ y = f n (δ x) (MeasureTheory.volume.real (T n x)) (Metric.infDist x (T n x)))
    (hf_lt : ∀ u v w, 0 < u → 0 ≤ v → 0 < w → f n u v w < f n u v 0)
    (hf_dissip : ∀ u v w, 0 ≤ u → 0 ≤ v → 0 ≤ w → f n u v w ≤ u) :
    let E_n := {x ∈ expandingSystemSet C T n | θ ≤ δ x}
    let M_n := maxDensityLocus E_n δ
    M_n.Nonempty ∧ IsCompact M_n ∧ Convex ℝ M_n ∧ M_n ⊆ multivaluedImage (T n) M_n ∧
      (∀ x ∈ E_n \ multivaluedFixedPoints E_n (T n), Disjoint (T n x) M_n) ∧
      (M_n ∩ multivaluedFixedPoints E_n (T n)).Nonempty ∧
      IsCompact (M_n ∩ multivaluedFixedPoints E_n (T n)) ∧
      Convex ℝ (M_n ∩ multivaluedFixedPoints E_n (T n)) ∧
      (∀ x ∈ M_n ∩ multivaluedFixedPoints E_n (T n), ∀ y ∈ E_n \ M_n, δ y < δ x) := by
  intro E_n M_n
  rcases hθ_pos with ⟨z₀, hz₀Cn, hz₀θ, hz₀_pos⟩
  have hEn_qconc : ∀ α : ℝ, Convex ℝ {x ∈ E_n | α ≤ δ x} := fun α ↦ by
    have heq : {x ∈ E_n | α ≤ δ x} = {x ∈ expandingSystemSet C T n | max θ α ≤ δ x} := by
      ext x; simp [E_n, max_le_iff, and_assoc]
    exact heq ▸ hδ_qconc (max θ α)
  exact highDensityFixedPoints_on_set
    ⟨z₀, hz₀Cn, hz₀θ⟩ (hδ_qconc θ) (hδ_usc.isCompact_inter_preimage_Ici hCn_cpt θ)
    hT_conv hT_uhc hT_cpt hE_sub (upperSemicontinuousOn_mono (fun _ hx ↦ hx.1) hδ_usc) hδ_nonneg
    ⟨z₀, ⟨hz₀Cn, hz₀θ⟩, hz₀_pos⟩ hEn_qconc hf_eq hf_lt hf_dissip

end DissipativeHighEnergyFixedPoints

section GaussianEuclideanBenchmark

open Filter Topology MeasureTheory

/-- Sequence of radial outward expansions $T_n(x) = \{(n + 2) x\}$ on
$\mathrm{EuclideanSpace}\,\mathbb{R}\,(\mathrm{Fin}\,3)$. -/
def factorialStretchSeq (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    Set (EuclideanSpace ℝ (Fin 3)) := {((n : ℝ) + 2) • x}
/-- Definitional unfolding of `factorialStretchSeq`. -/
lemma factorialStretchSeq_def (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    factorialStretchSeq n x = {((n : ℝ) + 2) • x} := rfl
/-- Membership characterization for `factorialStretchSeq`. -/
@[simp, grind =] lemma mem_factorialStretchSeq_iff {n : ℕ} {x y : EuclideanSpace ℝ (Fin 3)} :
    y ∈ factorialStretchSeq n x ↔ y = ((n : ℝ) + 2) • x := Set.mem_singleton_iff

/-- Gaussian energy density $\delta(x) = \exp(-\|x\|^2)$ on $\mathbb{R}^3$. -/
noncomputable def gaussianEnergyDensity (x : EuclideanSpace ℝ (Fin 3)) : ℝ := Real.exp (-‖x‖ ^ 2)
/-- Definitional unfolding of `gaussianEnergyDensity`. -/
lemma gaussianEnergyDensity_def (x : EuclideanSpace ℝ (Fin 3)) :
    gaussianEnergyDensity x = Real.exp (-‖x‖ ^ 2) := rfl
/-- At the origin $0 \in \mathbb{R}^3$, `gaussianEnergyDensity 0` equals $1$. -/
@[simp] lemma gaussianEnergyDensity_zero : gaussianEnergyDensity 0 = 1 := by
  simp [gaussianEnergyDensity]
/-- Strict positivity of `gaussianEnergyDensity` across $\mathbb{R}^3$. -/
lemma gaussianEnergyDensity_pos (x : EuclideanSpace ℝ (Fin 3)) : 0 < gaussianEnergyDensity x :=
  Real.exp_pos _
/-- Global upper semicontinuity of `gaussianEnergyDensity` on $\mathbb{R}^3$. -/
lemma upperSemicontinuous_gaussianEnergyDensity : UpperSemicontinuous gaussianEnergyDensity :=
  (Real.continuous_exp.comp (continuous_norm.pow 2).neg).upperSemicontinuous
/-- Every superlevel set $\{x \in \mathbb{R}^3 \mid \alpha \le \mathrm{gaussianEnergyDensity}(x)\}$
is convex. -/
lemma convex_superlevel_gaussianEnergyDensity (α : ℝ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin 3) | α ≤ gaussianEnergyDensity x} := by
  by_cases hα : α ≤ 0
  · have heq : {x : EuclideanSpace ℝ (Fin 3) | α ≤ gaussianEnergyDensity x} = Set.univ :=
      Set.eq_univ_of_forall fun x ↦ hα.trans (gaussianEnergyDensity_pos x).le
    exact heq ▸ convex_univ
  · push Not at hα
    have heq : {x : EuclideanSpace ℝ (Fin 3) | α ≤ gaussianEnergyDensity x} =
        {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ^ 2 ≤ -Real.log α} := by
      ext x; simp only [Set.mem_ofPred_eq, gaussianEnergyDensity_def, ← Real.log_le_iff_le_exp hα]
      exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    rw [heq]; intro x hx y hy a b ha hb hab
    change ‖x‖ ^ 2 ≤ -Real.log α at hx; change ‖y‖ ^ 2 ≤ -Real.log α at hy
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ :=
      (norm_add_le _ _).trans_eq (by rw [norm_smul_of_nonneg ha, norm_smul_of_nonneg hb])
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    have hdiff : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 := by positivity
    have hid : (a * ‖x‖ + b * ‖y‖) ^ 2 =
        (a + b) * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2) - a * b * (‖x‖ - ‖y‖) ^ 2 := by ring
    rw [hab, one_mul] at hid
    have hax : a * ‖x‖ ^ 2 ≤ a * (-Real.log α) := mul_le_mul_of_nonneg_left hx ha
    have hby : b * ‖y‖ ^ 2 ≤ b * (-Real.log α) := mul_le_mul_of_nonneg_left hy hb
    have hsum : a * (-Real.log α) + b * (-Real.log α) = -Real.log α := by
      rw [← add_mul, hab, one_mul]
    change ‖a • x + b • y‖ ^ 2 ≤ -Real.log α; linarith
/-- On `euclideanUnitCube`, the maximum-density locus of `gaussianEnergyDensity` is $\{0\}$. -/
theorem maxDensityLocus_euclideanUnitCube_gaussianEnergyDensity :
    maxDensityLocus euclideanUnitCube gaussianEnergyDensity = {0} := by
  ext x; rw [mem_maxDensityLocus_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hmax⟩ ↦ ?_, fun h ↦ h ▸ ⟨zero_mem_euclideanUnitCube, fun z _ ↦ ?_⟩⟩
  · have h0 := hmax 0 zero_mem_euclideanUnitCube
    rw [gaussianEnergyDensity_zero, gaussianEnergyDensity_def, Real.one_le_exp_iff] at h0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg ‖x‖)))
  · rw [gaussianEnergyDensity_zero, gaussianEnergyDensity_def, Real.exp_le_one_iff]
    nlinarith [sq_nonneg ‖z‖]

/-- Dissipative Gaussian transfer law
$f_n(u, v, w) = \min(u, u^{(n+2)^2 - 1}) \exp(-v - w^2 / (n+1)^2)$ for $u > 0$ ($0$ for $u \le
0$). -/
noncomputable def dissipativeGaussianLaw (n : ℕ) (u v w : ℝ) : ℝ :=
  (if u ≤ 0 then 0 else min u (u ^ ((n + 2) ^ 2 - 1))) *
    Real.exp (-v - w ^ 2 / ((n + 1 : ℝ) ^ 2))
/-- Definitional unfolding of `dissipativeGaussianLaw`. -/
lemma dissipativeGaussianLaw_def (n : ℕ) (u v w : ℝ) :
    dissipativeGaussianLaw n u v w =
      (if u ≤ 0 then 0 else min u (u ^ ((n + 2) ^ 2 - 1))) *
        Real.exp (-v - w ^ 2 / ((n + 1 : ℝ) ^ 2)) := rfl
/-- Nonnegativity of `dissipativeGaussianLaw` across all arguments. -/
lemma dissipativeGaussianLaw_nonneg (n : ℕ) (u v w : ℝ) :
    0 ≤ dissipativeGaussianLaw n u v w := by
  rw [dissipativeGaussianLaw_def]; refine mul_nonneg ?_ (Real.exp_pos _).le
  split_ifs with hu
  · exact le_rfl
  · push Not at hu; exact le_min hu.le (pow_nonneg hu.le _)
/-- Dissipativity `dissipativeGaussianLaw n u v w ≤ u` for $u, v \ge 0$ and $w \in \mathbb{R}$. -/
lemma dissipativeGaussianLaw_dissipative (n : ℕ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (w : ℝ) :
    dissipativeGaussianLaw n u v w ≤ u := by
  rw [dissipativeGaussianLaw_def]; split_ifs with hu0
  · simp [hu]
  · push Not at hu0
    have hmin_pos : 0 ≤ min u (u ^ ((n + 2) ^ 2 - 1)) := le_min hu0.le (pow_nonneg hu0.le _)
    have hmin_le : min u (u ^ ((n + 2) ^ 2 - 1)) ≤ u := min_le_left _ _
    have hquot : 0 ≤ w ^ 2 / ((n + 1 : ℝ) ^ 2) := by positivity
    have hexp : Real.exp (-v - w ^ 2 / ((n + 1 : ℝ) ^ 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
/-- Strict decrease of `dissipativeGaussianLaw` in the volume variable $v$ when $u > 0$. -/
lemma dissipativeGaussianLaw_strictAnti_volume (n : ℕ) {u v₁ v₂ : ℝ} (hu : 0 < u) (hv : v₁ < v₂)
    (w : ℝ) : dissipativeGaussianLaw n u v₂ w < dissipativeGaussianLaw n u v₁ w := by
  rw [dissipativeGaussianLaw_def, dissipativeGaussianLaw_def]; split_ifs with hu0
  · exact False.elim (not_le.mpr hu hu0)
  · exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (lt_min hu (pow_pos hu _))
/-- Strict decrease of `dissipativeGaussianLaw` in displacement $w \ge 0$ when $u > 0$. -/
lemma dissipativeGaussianLaw_strictAnti_dist (n : ℕ) {u : ℝ} (hu : 0 < u) (v : ℝ) {w₁ w₂ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw : w₁ < w₂) :
    dissipativeGaussianLaw n u v w₂ < dissipativeGaussianLaw n u v w₁ := by
  rw [dissipativeGaussianLaw_def, dissipativeGaussianLaw_def]; split_ifs with hu0
  · exact False.elim (not_le.mpr hu hu0)
  · have hdiv : w₁ ^ 2 / ((n + 1 : ℝ) ^ 2) < w₂ ^ 2 / ((n + 1 : ℝ) ^ 2) :=
      div_lt_div_of_pos_right (pow_lt_pow_left₀ hw hw₁ (by decide)) (by positivity)
    exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by linarith)) (lt_min hu (pow_pos hu _))
/-- Strict decrease at positive displacement relative to $w = 0$ for `dissipativeGaussianLaw`. -/
lemma dissipativeGaussianLaw_lt_at_zero_dist (n : ℕ) {u w : ℝ} (hu : 0 < u) (v : ℝ) (hw : 0 < w) :
    dissipativeGaussianLaw n u v w < dissipativeGaussianLaw n u v 0 :=
  dissipativeGaussianLaw_strictAnti_dist n hu v le_rfl hw
/-- Global multivalued convexity of `factorialStretchSeq n` on $\mathbb{R}^3$. -/
lemma isConvexMultivalued_factorialStretchSeq (n : ℕ) :
    IsConvexMultivalued (factorialStretchSeq n) :=
  isConvexMultivalued_singleton_of_affineMap ((((n : ℝ) + 2) • LinearMap.id).toAffineMap)
/-- Upper hemicontinuity of `factorialStretchSeq n` on any subset $K \subseteq \mathbb{R}^3$. -/
lemma upperHemicontinuousOn_factorialStretchSeq (n : ℕ) (K : Set (EuclideanSpace ℝ (Fin 3))) :
    UpperHemicontinuousOn (factorialStretchSeq n) K :=
  upperHemicontinuousOn_singleton_of_continuous
    (show Continuous (fun x : EuclideanSpace ℝ (Fin 3) ↦ ((n : ℝ) + 2) • x) by fun_prop)
/-- Compactness of every fiber of `factorialStretchSeq n` in $\mathbb{R}^3$. -/
lemma isCompact_factorialStretchSeq (n : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    IsCompact (factorialStretchSeq n x) := isCompact_singleton
/-- Pairwise disjointness of fibers for `factorialStretchSeq n` whenever $x \neq y$. -/
lemma disjoint_factorialStretchSeq (n : ℕ) {x y : EuclideanSpace ℝ (Fin 3)} (hxy : x ≠ y) :
    Disjoint (factorialStretchSeq n x) (factorialStretchSeq n y) := by
  rw [factorialStretchSeq_def, factorialStretchSeq_def, Set.disjoint_singleton]
  have hpos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  exact fun heq ↦ hxy (smul_right_injective _ hpos.ne' heq)
/-- Stationary non-dispersion for `factorialStretchSeq`: $x \in T_n(x) \implies T_n(x) \subseteq
\{x\}$. -/
lemma stationary_subsingleton_factorialStretchSeq (n : ℕ) (x : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ factorialStretchSeq n x) : factorialStretchSeq n x ⊆ {x} := by
  rw [mem_factorialStretchSeq_iff] at hx; rw [factorialStretchSeq_def, ← hx]

private lemma expandingSystemSet_factorialStretchSeq_eq_box (n : ℕ) :
    expandingSystemSet euclideanUnitCube factorialStretchSeq n =
      {x : EuclideanSpace ℝ (Fin 3) |
        ∀ i : Fin 3, x i ∈ Set.Icc (-((n + 1).factorial : ℝ)) ((n + 1).factorial : ℝ)} := by
  induction n with
  | zero =>
    rw [expandingSystemSet_zero, ← euclideanCube_three_eq_euclideanUnitCube]
    simp [euclideanCube_def]
  | succ k ih =>
    rw [expandingSystemSet_succ, ih]; ext y; rw [mem_multivaluedImage_iff]
    have hc_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfac : ((k + 2).factorial : ℝ) = ((k : ℝ) + 2) * ((k + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ (k + 1)]; push_cast; ring
    constructor
    · rintro ⟨x, hx, hy⟩; rw [mem_factorialStretchSeq_iff] at hy; subst hy; intro i
      simp only [PiLp.smul_apply, smul_eq_mul, Set.mem_Icc, hfac]
      exact ⟨by nlinarith [(hx i).1], by nlinarith [(hx i).2]⟩
    · intro hy; refine ⟨((k : ℝ) + 2)⁻¹ • y, fun i ↦ ?_, ?_⟩
      · have hyi := hy i
        rw [Set.mem_Icc, show (((k : ℝ) + 2)⁻¹ • y) i = y i / ((k : ℝ) + 2) from
          inv_mul_eq_div _ _, le_div_iff₀ hc_pos, div_le_iff₀ hc_pos]
        rw [hfac] at hyi; exact ⟨by linarith [hyi.1], by linarith [hyi.2]⟩
      · rw [mem_factorialStretchSeq_iff, smul_inv_smul₀ hc_pos.ne']

/-- Strict outward expansion $C_n \subsetneq C_{n+1}$ at every step $n \in \mathbb{N}$ for
`factorialStretchSeq` on `euclideanUnitCube`. -/
theorem expandingSystemSet_factorialStretchSeq_ssubset (n : ℕ) :
    expandingSystemSet euclideanUnitCube factorialStretchSeq n ⊂
      expandingSystemSet euclideanUnitCube factorialStretchSeq (n + 1) := by
  rw [expandingSystemSet_factorialStretchSeq_eq_box n,
    expandingSystemSet_factorialStretchSeq_eq_box (n + 1)]
  have hfac_pos : (0 : ℝ) < ((n + 1).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos (n + 1))
  have hfac_lt : ((n + 1).factorial : ℝ) < ((n + 2).factorial : ℝ) := by
    rw [Nat.factorial_succ (n + 1)]; push_cast; nlinarith
  refine Set.ssubset_iff_subset_ne.mpr ⟨fun x hx i ↦
    ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩, fun heq ↦ ?_⟩
  let w : EuclideanSpace ℝ (Fin 3) :=
    ((n + 2).factorial : ℝ) • EuclideanSpace.single 0 (1 : ℝ)
  have hw : w ∈ {x : EuclideanSpace ℝ (Fin 3) |
      ∀ i : Fin 3, x i ∈ Set.Icc (-((n + 2).factorial : ℝ)) ((n + 2).factorial : ℝ)} := by
    intro i
    by_cases hi : i = 0
    · subst hi
      simp only [w, PiLp.smul_apply, single_apply_self, smul_eq_mul, mul_one, Set.mem_Icc]
      exact ⟨by linarith, le_rfl⟩
    · have hwi : w i = 0 := by simp [w, hi]
      rw [Set.mem_Icc, hwi]; exact ⟨by linarith, by linarith⟩
  rw [← heq] at hw
  have hw0 := (hw 0).2
  simp only [w, PiLp.smul_apply, single_apply_self, smul_eq_mul, mul_one] at hw0
  linarith

/-- Outward covering $C_n \subseteq T_n(C_n)$ at every step $n \in \mathbb{N}$ for
`factorialStretchSeq` on `euclideanUnitCube`. -/
lemma expandingSystemSet_factorialStretchSeq_subset (n : ℕ) :
    expandingSystemSet euclideanUnitCube factorialStretchSeq n ⊆
      multivaluedImage (factorialStretchSeq n)
        (expandingSystemSet euclideanUnitCube factorialStretchSeq n) := by
  rw [← expandingSystemSet_succ]; exact (expandingSystemSet_factorialStretchSeq_ssubset n).subset

/-- Exact Gaussian density transfer identity
$\delta(y) = f_n(\delta(x), V(T_n(x)), d(x, T_n(x)))$ at every step $n \in \mathbb{N}$ for
`gaussianEnergyDensity`, `dissipativeGaussianLaw`, and `factorialStretchSeq`. -/
theorem gaussianEnergyDensity_eq_dissipativeGaussianLaw (n : ℕ)
    {x y : EuclideanSpace ℝ (Fin 3)} (hy : y ∈ factorialStretchSeq n x) :
    gaussianEnergyDensity y =
      dissipativeGaussianLaw n (gaussianEnergyDensity x)
        (MeasureTheory.volume.real (factorialStretchSeq n x))
        (Metric.infDist x (factorialStretchSeq n x)) := by
  have hvol : MeasureTheory.volume.real (factorialStretchSeq n x) = 0 := by
    rw [factorialStretchSeq_def]; exact volume_real_singleton_eq_zero (by decide : 0 < 3) _
  rw [mem_factorialStretchSeq_iff] at hy; subst hy
  have hdist : Metric.infDist x (factorialStretchSeq n x) = ((n : ℝ) + 1) * ‖x‖ := by
    rw [factorialStretchSeq_def, Metric.infDist_singleton, dist_eq_norm]
    have hsub : x - ((n : ℝ) + 2) • x = -(((n : ℝ) + 1) • x) := by
      ext i; simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]; ring
    rw [hsub, norm_neg, norm_smul_of_nonneg (by positivity)]
  have hge4 : 4 ≤ (n + 2) ^ 2 :=
    sq (n + 2) ▸ Nat.mul_le_mul (Nat.le_add_left 2 n) (Nat.le_add_left 2 n)
  let k : ℕ := (n + 2) ^ 2 - 1
  have hk_pos : 1 ≤ k := by dsimp [k]; omega
  have hk_cast : (k : ℝ) = ((n : ℝ) + 2) ^ 2 - 1 := by
    dsimp [k]; rw [Nat.cast_sub (by omega)]; push_cast; rfl
  have hu_pos : 0 < gaussianEnergyDensity x := gaussianEnergyDensity_pos x
  have hu_le_one : gaussianEnergyDensity x ≤ 1 := by
    rw [gaussianEnergyDensity_def, Real.exp_le_one_iff]; nlinarith [sq_nonneg ‖x‖]
  have hpow_le : gaussianEnergyDensity x ^ k ≤ gaussianEnergyDensity x :=
    (pow_le_pow_of_le_one hu_pos.le hu_le_one hk_pos).trans_eq (pow_one _)
  rw [hvol, hdist, dissipativeGaussianLaw_def]
  split_ifs with hu0
  · exact False.elim (not_le.mpr hu_pos hu0)
  · rw [min_eq_right hpow_le, gaussianEnergyDensity_def, gaussianEnergyDensity_def,
      ← Real.exp_nat_mul, ← Real.exp_add]
    congr 1
    have hpos_n1 : ((n : ℝ) + 1) ^ 2 ≠ 0 := by positivity
    have hdiv : (((n : ℝ) + 1) * ‖x‖) ^ 2 / ((n + 1 : ℝ) ^ 2) = ‖x‖ ^ 2 := by
      rw [show (((n : ℝ) + 1) * ‖x‖) ^ 2 = ((n : ℝ) + 1) ^ 2 * ‖x‖ ^ 2 by ring,
        mul_div_cancel_left₀ _ hpos_n1]
    rw [hdiv, hk_cast, norm_smul_of_nonneg (by positivity)]; ring

/-- Joint three-dimensional benchmark instantiating `exists_highDensityFixedPoints_of_dissipative`
on `euclideanUnitCube`, `factorialStretchSeq`, `gaussianEnergyDensity`, and
`dissipativeGaussianLaw`. -/
theorem highDensityFixedPoints_factorialStretchSeq (n : ℕ) :
    let C_n := expandingSystemSet euclideanUnitCube factorialStretchSeq n
    let H_n := maxDensityLocus C_n gaussianEnergyDensity
    H_n ⊆ multivaluedImage (factorialStretchSeq n) H_n ∧
      (∀ x ∈ C_n \ multivaluedFixedPoints C_n (factorialStretchSeq n),
        Disjoint (factorialStretchSeq n x) H_n) ∧
      (H_n ∩ multivaluedFixedPoints C_n (factorialStretchSeq n)).Nonempty ∧
      IsCompact (H_n ∩ multivaluedFixedPoints C_n (factorialStretchSeq n)) ∧
      Convex ℝ (H_n ∩ multivaluedFixedPoints C_n (factorialStretchSeq n)) ∧
      (∀ x ∈ H_n ∩ multivaluedFixedPoints C_n (factorialStretchSeq n),
        ∀ y ∈ C_n \ H_n, gaussianEnergyDensity y < gaussianEnergyDensity x) :=
  exists_highDensityFixedPoints_of_dissipative
    euclideanUnitCube_nonempty convex_euclideanUnitCube isCompact_euclideanUnitCube
    (fun k ↦ (isConvexMultivalued_factorialStretchSeq k).isConvexMultivaluedOn _)
    (fun k ↦ upperHemicontinuousOn_factorialStretchSeq k _)
    (fun k x _ ↦ isCompact_factorialStretchSeq k x) expandingSystemSet_factorialStretchSeq_subset
    upperSemicontinuous_gaussianEnergyDensity (fun x _ ↦ (gaussianEnergyDensity_pos x).le)
    ⟨0, zero_mem_euclideanUnitCube, gaussianEnergyDensity_pos 0⟩
    convex_superlevel_gaussianEnergyDensity
    (fun k _ _ _ hy ↦ gaussianEnergyDensity_eq_dissipativeGaussianLaw k hy)
    (fun k u v w _ _ _ ↦ dissipativeGaussianLaw_nonneg k u v w)
    (fun k _ v _ hu _ hw ↦ dissipativeGaussianLaw_lt_at_zero_dist k hu v hw)
    (fun k _ _ w hu hv _ ↦ dissipativeGaussianLaw_dissipative k hu hv w) n

/-- Joint three-dimensional benchmark deducing nonemptiness of the infinite remnant fixed-point
locus `remnantFixedPoints euclideanUnitCube factorialStretchSeq` via
`remnantFixedPoints_nonempty_of_dissipative`. -/
theorem remnantFixedPoints_factorialStretchSeq_nonempty :
    (remnantFixedPoints euclideanUnitCube factorialStretchSeq).Nonempty :=
  (remnantFixedPoints_nonempty_of_dissipative
    euclideanUnitCube_nonempty convex_euclideanUnitCube isCompact_euclideanUnitCube
    (fun k ↦ (isConvexMultivalued_factorialStretchSeq k).isConvexMultivaluedOn _)
    (fun k ↦ upperHemicontinuousOn_factorialStretchSeq k _)
    (fun k x _ ↦ isCompact_factorialStretchSeq k x) expandingSystemSet_factorialStretchSeq_subset
    (fun k x _ hx ↦ stationary_subsingleton_factorialStretchSeq k x hx)
    (upperSemicontinuous_gaussianEnergyDensity.upperSemicontinuousOn euclideanUnitCube)
    (fun x _ ↦ (gaussianEnergyDensity_pos x).le)
    ⟨0, zero_mem_euclideanUnitCube, gaussianEnergyDensity_pos 0⟩
    (fun α ↦ convex_euclideanUnitCube.inter (convex_superlevel_gaussianEnergyDensity α))
    (fun k _ _ _ hy ↦ gaussianEnergyDensity_eq_dissipativeGaussianLaw k hy)
    (fun k u v w _ _ _ ↦ dissipativeGaussianLaw_nonneg k u v w)
    (fun k _ v _ hu _ hw ↦ dissipativeGaussianLaw_lt_at_zero_dist k hu v hw)
    (fun k _ _ w hu hv _ ↦ dissipativeGaussianLaw_dissipative k hu hv w)).2.2.2.2.2.1

/-- On `euclideanUnitCube`, the infinite remnant fixed-point locus of `factorialStretchSeq` is
precisely $\{0\}$. -/
theorem remnantFixedPoints_factorialStretchSeq_eq_singleton_zero :
    remnantFixedPoints euclideanUnitCube factorialStretchSeq = {0} := by
  ext x; rw [mem_remnantFixedPoints_iff, Set.mem_singleton_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fun n ↦ mem_multivaluedFixedPoints_iff.mpr
    ⟨subset_expandingSystemSet expandingSystemSet_factorialStretchSeq_subset n
      zero_mem_euclideanUnitCube, by simp⟩⟩
  have h0 : x ∈ factorialStretchSeq 0 x := (mem_multivaluedFixedPoints_iff.mp (h 0)).2
  rw [mem_factorialStretchSeq_iff] at h0; ext i
  have hi := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v i) h0
  simp only [Nat.cast_zero, zero_add, PiLp.smul_apply, smul_eq_mul] at hi
  exact show x i = 0 by linarith

end GaussianEuclideanBenchmark

end Papers.«arxiv_1704_04430»
