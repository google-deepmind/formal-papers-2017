module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadrian Andradi and Weng Kin Ho, "A Topological Scott Convergence Theorem", arXiv:1710.03115 (v2)
(LMCS Vol. 15, Issue 1, 2019, DOI: 10.23638/LMCS-15(1:29)2019),
https://arxiv.org/abs/1710.03115. Original paper copyright (c) 2017-2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.Order.ScottLawson
public import Papers.arxiv_1710_03115.Nets

/-!
# Generalised $\mathcal{M}$-Continuity, $\mathcal{M}$-Convergence, and Poset Scott Convergence

This module formalizes $\mathcal{M}$-subset systems on partially ordered sets, the
$\mathcal{M}$-way-below approximation relation $\ll_{\mathcal{M}}$, the $\mathcal{M}$-inaccessible
upper-set collection $\sigma_{\mathcal{M}}$ and its interior operator
$\mathrm{intr}_{\sigma_{\mathcal{M}}}$, $\mathcal{M}$-convergence of nets and its induced topology
$\tau_{\mathcal{M}}$, $\mathcal{M}$-continuous and strongly $\mathcal{M}$-continuous posets, the
three-element antichain counterexample showing $\sigma_{\mathcal{N}} \subsetneq \tau_{\mathcal{N}}$,
and the specialization to directed subsets yielding the Scott convergence theorem for arbitrary
posets and for directed-complete posets.

## Main declarations

- `Papers.arxiv_1710_03115.ContainsSingletons`, `Papers.arxiv_1710_03115.mSupSets`,
  `Papers.arxiv_1710_03115.mLowerSets`: singleton-containment predicate on subset systems
  $\mathcal{M}$, the subcollection $\mathcal{M}_\vee$ of members admitting least upper bounds, and
  the collection $\mathcal{M}^\wedge$ of lower closures of members of $\mathcal{M}$.
- `Papers.arxiv_1710_03115.mWayBelow`, `Papers.arxiv_1710_03115.mSigma`,
  `Papers.arxiv_1710_03115.mSigmaInterior`, `Papers.arxiv_1710_03115.mWayBelowSet`,
  `Papers.arxiv_1710_03115.mWayAboveSet`, `Papers.arxiv_1710_03115.mWayBelowLower`,
  `Papers.arxiv_1710_03115.mWayAboveUpper`: the $\mathcal{M}$-way-below relation
  $x \ll_{\mathcal{M}} y$, the $\mathcal{M}$-sup-inaccessible upper-set family
  $\sigma_{\mathcal{M}}$ and its union-interior $\mathrm{intr}_{\sigma_{\mathcal{M}}}$, and
  pointwise / setwise way-below and way-above cones $\twoheaddownarrow_{\mathcal{M}}$ and
  $\twoheaduparrow_{\mathcal{M}}$.
- `Papers.arxiv_1710_03115.mConvergence`, `Papers.arxiv_1710_03115.mTopology`,
  `Papers.arxiv_1710_03115.satisfiesConstants_mConvergence`,
  `Papers.arxiv_1710_03115.satisfiesSubnets_mConvergence`,
  `Papers.arxiv_1710_03115.satisfiesConstants_and_subnets_mConvergence`,
  `Papers.arxiv_1710_03115.isOpen_mTopology_iff`,
  `Papers.arxiv_1710_03115.mSigma_subset_isOpen_mTopology`,
  `Papers.arxiv_1710_03115.mTopology_le_generateFrom_mSigma`: $\mathcal{M}$-convergence of nets,
  preservation of constants and subnets, exact open-set characterization of $\tau_{\mathcal{M}}$ via
  finite upper-bound neighborhoods, and the containment
  $\sigma_{\mathcal{M}} \subseteq \tau_{\mathcal{M}}$.
- `Papers.arxiv_1710_03115.ThreeHat`, `Papers.arxiv_1710_03115.antichains`,
  `Papers.arxiv_1710_03115.mSigma_antichains_ssubset_isOpen_mTopology`,
  `Papers.arxiv_1710_03115.ici_a_inter_ici_b_notMem_mSigma_antichains`: the three-element poset
  $\{a, b, c\}$ with $a, b < c$ incomparable, demonstrating strict containment
  $\sigma_{\mathcal{N}} \subsetneq \tau_{\mathcal{N}}$ and non-closure of $\sigma_{\mathcal{N}}$
  under binary intersections.
- `Papers.arxiv_1710_03115.IsMContinuous`, `Papers.arxiv_1710_03115.IsMInterpolative`,
  `Papers.arxiv_1710_03115.IsStronglyMContinuous`,
  `Papers.arxiv_1710_03115.mConvergence_iff_mWayBelowSet_subset_eventualLowerBounds`,
  `Papers.arxiv_1710_03115.mSigmaInterior_upperClosure_subset_mWayAboveUpper`,
  `Papers.arxiv_1710_03115.isMContinuous_iff_exists_subset_mWayBelowSet`,
  `Papers.arxiv_1710_03115.mWayAboveUpper_mem_mSigma_of_interpolative`,
  `Papers.arxiv_1710_03115.isLUB_mWayBelowLower_mWayBelowSet`,
  `Papers.arxiv_1710_03115.isStronglyMContinuous_iff_mWayBelowLower_mWayBelowSet`:
  $\mathcal{M}$-continuous and strongly $\mathcal{M}$-continuous posets, the
  $\mathcal{M}$-convergence characterization via
  $\twoheaddownarrow_{\mathcal{M}} y \subseteq \mathrm{elb}(n)$, interior-to-way-above inclusion,
  basis characterization of $\mathcal{M}$-continuity, $\sigma_{\mathcal{M}}$-membership of
  way-above cones under interpolation, and iterated $\twoheaddownarrow_{\mathcal{M}}$ supremum and
  strong-continuity characterizations.
- `Papers.arxiv_1710_03115.directedSets`, `Papers.arxiv_1710_03115.scottConvergence`,
  `Papers.arxiv_1710_03115.dcpoScottConvergence`,
  `Papers.arxiv_1710_03115.scottConvergence_dcpo_iff`,
  `Papers.arxiv_1710_03115.scottConvergence_completeLattice_iff_liminf`,
  `Papers.arxiv_1710_03115.isTopologicalConvergence_scottConvergence_iff_isContinuousPreorder`,
  `Papers.arxiv_1710_03115.scottConvergence_eq_topConvergence_scott_iff_isContinuousPreorder`,
  `Papers.arxiv_1710_03115.dcpoScottConvergence_eq_topConvergence_scott_iff`:
  classical directed-set specialization $\mathcal{S}$-convergence, dcpo and complete-lattice
  lim-inf characterizations, the Zhao--Zhao poset Scott convergence theorem, and the
  Gierz--Hofmann--Keimel--Lawson--Mislove--Scott dcpo Scott convergence theorem.

## Source correspondence

- `arXiv:1710.03115v2` (`submission.tex`):
  - Section 1 (lines 157–186): `directedSets`, `scottConvergence`, `dcpoScottConvergence`,
    `scottConvergence_dcpo_iff`, `scottConvergence_completeLattice_iff_liminf`,
    `isTopologicalConvergence_scottConvergence_iff_isContinuousPreorder`,
    `scottConvergence_eq_topConvergence_scott_iff_isContinuousPreorder`, and
    Theorem 1.1 (`dcpoScottConvergence_eq_topConvergence_scott_iff`).
  - Section 3 (lines 264–389):
    - Definitions (lines 264–299): `ContainsSingletons`, `mSupSets`, `mLowerSets`, `mWayBelow`,
      `mSigma`, `mSigmaInterior`, `mWayBelowSet`, `mWayAboveSet`, `mWayBelowLower`,
      `mWayAboveUpper`, `mConvergence`, `mTopology`.
    - Lemma 3.3: `satisfiesConstants_mConvergence`,
      `satisfiesSubnets_mConvergence`, `satisfiesConstants_and_subnets_mConvergence`.
    - Lemma 3.4: `isOpen_mTopology_iff`.
    - Lemma 3.5:
      `mSigma_subset_isOpen_mTopology`, `mTopology_le_generateFrom_mSigma`.
    - Remark 3.6: `ThreeHat`, `antichains`,
      `containsSingletons_antichains`, `singleton_top_isOpen_mTopology_antichains`,
      `singleton_top_notMem_mSigma_antichains`, `mSigma_antichains_ssubset_isOpen_mTopology`,
      `ici_a_mem_mSigma_antichains`, `ici_b_mem_mSigma_antichains`,
      `ici_a_inter_ici_b_notMem_mSigma_antichains`.
    - Proposition 3.7: `mWayBelow.le`, `mWayBelow.mono`,
      `mSigmaInterior_ici_subset_mWayAboveSet`.
    - Definition 3.8: `IsMContinuous`, `IsMInterpolative`,
      `IsStronglyMContinuous`.
    - Lemma 3.10: `mWayBelowSet_subset_eventualLowerBounds_of_mConvergence`,
      `mConvergence_iff_mWayBelowSet_subset_eventualLowerBounds`.
    - Lemma 3.11: `mSigmaInterior_upperClosure_subset_mWayAboveUpper`.
    - Lemma 3.12: `isMContinuous_iff_exists_subset_mWayBelowSet`.
    - Lemma 3.13: `mWayAboveUpper_mem_mSigma_of_interpolative`,
      `mWayAboveSet_mem_mSigma_of_interpolative`.
    - Lemma 3.14: `isLUB_mWayBelowLower_mWayBelowSet`,
      `isStronglyMContinuous_iff_mWayBelowLower_mWayBelowSet`.
-/

public section

open Set TopologicalSpace Topology
open scoped Topology

universe u

namespace Papers.arxiv_1710_03115

/-! ### 1. Subset Systems, $\mathcal{M}$-Way-Below, and $\sigma_{\mathcal{M}}$ -/

section SubsetSystem

variable {P : Type u}

/-- A collection `𝓜` of subsets of `P` *contains all singletons* if `{x} ∈ 𝓜` for every `x : P`. -/
@[expose]
def ContainsSingletons (𝓜 : Set (Set P)) : Prop :=
  ∀ x : P, ({x} : Set P) ∈ 𝓜

/-- Unfolding equation for `ContainsSingletons`. -/
theorem containsSingletons_def (𝓜 : Set (Set P)) :
    ContainsSingletons 𝓜 = ∀ x : P, ({x} : Set P) ∈ 𝓜 :=
  rfl

@[simp, grind =]
theorem containsSingletons_iff {𝓜 : Set (Set P)} :
    ContainsSingletons 𝓜 ↔ ∀ x : P, ({x} : Set P) ∈ 𝓜 :=
  Iff.rfl

end SubsetSystem

section PosetMSystem

variable {P : Type u} [PartialOrder P]

/-- The subcollection $\mathcal{M}_\vee$ of members of `𝓜` that admit a least upper bound in `P`. -/
@[expose]
def mSupSets (𝓜 : Set (Set P)) : Set (Set P) :=
  {M : Set P | M ∈ 𝓜 ∧ ∃ s : P, IsLUB M s}

/-- Unfolding equation for `mSupSets`. -/
theorem mSupSets_def (𝓜 : Set (Set P)) :
    mSupSets 𝓜 = {M : Set P | M ∈ 𝓜 ∧ ∃ s : P, IsLUB M s} :=
  rfl

@[simp, grind =]
theorem mem_mSupSets_iff {𝓜 : Set (Set P)} {M : Set P} :
    M ∈ mSupSets 𝓜 ↔ M ∈ 𝓜 ∧ ∃ s : P, IsLUB M s :=
  Iff.rfl

/-- Every singleton `{x}` of a singleton-containing system `𝓜` belongs to `mSupSets 𝓜`. -/
theorem singleton_mem_mSupSets {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜) (x : P) :
    ({x} : Set P) ∈ mSupSets 𝓜 :=
  ⟨h𝓜 x, x, isLUB_singleton⟩

/-- The collection $\mathcal{M}^\wedge$ of all lower sets generated by members of `𝓜`. -/
@[expose]
def mLowerSets (𝓜 : Set (Set P)) : Set (Set P) :=
  {L : Set P | ∃ M ∈ 𝓜, L = (lowerClosure M : Set P)}

/-- Unfolding equation for `mLowerSets`. -/
theorem mLowerSets_def (𝓜 : Set (Set P)) :
    mLowerSets 𝓜 = {L : Set P | ∃ M ∈ 𝓜, L = (lowerClosure M : Set P)} :=
  rfl

@[simp, grind =]
theorem mem_mLowerSets_iff {𝓜 : Set (Set P)} {L : Set P} :
    L ∈ mLowerSets 𝓜 ↔ ∃ M ∈ 𝓜, L = (lowerClosure M : Set P) :=
  Iff.rfl

/-- For any `M ∈ 𝓜`, the lower closure `(lowerClosure M : Set P)` belongs to `mLowerSets 𝓜`. -/
theorem coe_lowerClosure_mem_mLowerSets {𝓜 : Set (Set P)} {M : Set P} (hM : M ∈ 𝓜) :
    (lowerClosure M : Set P) ∈ mLowerSets 𝓜 :=
  ⟨M, hM, rfl⟩

/-- Every set in `mLowerSets 𝓜` is a lower set. -/
theorem isLowerSet_of_mem_mLowerSets {𝓜 : Set (Set P)} {L : Set P} (hL : L ∈ mLowerSets 𝓜) :
    IsLowerSet L := by
  obtain ⟨M, _, rfl⟩ := hL
  exact (lowerClosure M).lower

/-- The $\mathcal{M}$-below (or $\mathcal{M}$-way-below) relation $x \ll_{\mathcal{M}} y$:
for every `M ∈ 𝓜` with least upper bound `s` satisfying `y ≤ s`, `x` lies in the lower closure of
`M` (`∃ m ∈ M, x ≤ m`). -/
@[expose]
def mWayBelow (𝓜 : Set (Set P)) (x y : P) : Prop :=
  ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → y ≤ s → ∃ m ∈ M, x ≤ m

/-- Unfolding equation for `mWayBelow`. -/
theorem mWayBelow_def (𝓜 : Set (Set P)) (x y : P) :
    mWayBelow 𝓜 x y =
      ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → y ≤ s → ∃ m ∈ M, x ≤ m :=
  rfl

@[grind =]
theorem mWayBelow_iff {𝓜 : Set (Set P)} {x y : P} :
    mWayBelow 𝓜 x y ↔
      ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → y ≤ s → ∃ m ∈ M, x ≤ m :=
  Iff.rfl

/-- Characterization of `mWayBelow` directly in terms of `mSupSets 𝓜` and `lowerClosure`. -/
theorem mWayBelow_iff_mSupSets {𝓜 : Set (Set P)} {x y : P} :
    mWayBelow 𝓜 x y ↔
      ∀ M ∈ mSupSets 𝓜, ∀ s : P, IsLUB M s → y ≤ s → x ∈ (lowerClosure M : Set P) := by
  simp only [mWayBelow_iff, mem_mSupSets_iff, SetLike.mem_coe, mem_lowerClosure]
  exact ⟨fun h M ⟨hM, _⟩ s hs hys ↦ h hM hs hys,
    fun h M s hM hs hys ↦ h M ⟨hM, s, hs⟩ s hs hys⟩

/-- The collection $\sigma_{\mathcal{M}}$ of upper sets `U` of `P` that are inaccessible by suprema
of members of `𝓜`: whenever `M ∈ 𝓜` has least upper bound `s ∈ U`, `U ∩ M` is nonempty. -/
@[expose]
def mSigma (𝓜 : Set (Set P)) : Set (Set P) :=
  {U : Set P | IsUpperSet U ∧
    ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → s ∈ U → (U ∩ M).Nonempty}

/-- Unfolding equation for `mSigma`. -/
theorem mSigma_def (𝓜 : Set (Set P)) :
    mSigma 𝓜 = {U : Set P | IsUpperSet U ∧
      ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → s ∈ U → (U ∩ M).Nonempty} :=
  rfl

@[grind =]
theorem mem_mSigma_iff {𝓜 : Set (Set P)} {U : Set P} :
    U ∈ mSigma 𝓜 ↔ IsUpperSet U ∧
      ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → s ∈ U → (U ∩ M).Nonempty :=
  Iff.rfl

/-- Every member of `mSigma 𝓜` is an upper set. -/
theorem isUpperSet_of_mem_mSigma {𝓜 : Set (Set P)} {U : Set P} (hU : U ∈ mSigma 𝓜) :
    IsUpperSet U :=
  hU.1

/-- The empty set belongs to `mSigma 𝓜`. -/
@[simp]
theorem empty_mem_mSigma (𝓜 : Set (Set P)) : (∅ : Set P) ∈ mSigma 𝓜 :=
  ⟨isUpperSet_empty, fun _ _ _ _ hs ↦ absurd hs (notMem_empty _)⟩

/-- The collection `mSigma 𝓜` is closed under arbitrary unions (`sUnion`). -/
theorem sUnion_mem_mSigma {𝓜 : Set (Set P)} {𝒮 : Set (Set P)} (h𝒮 : 𝒮 ⊆ mSigma 𝓜) :
    ⋃₀ 𝒮 ∈ mSigma 𝓜 := by
  refine ⟨isUpperSet_sUnion fun U hU ↦ (h𝒮 hU).1, fun M s hM hs hsU ↦ ?_⟩
  obtain ⟨U, hU𝒮, hsU'⟩ := mem_sUnion.mp hsU
  obtain ⟨m, hmU, hmM⟩ := (h𝒮 hU𝒮).2 hM hs hsU'
  exact ⟨m, mem_sUnion_of_mem hmU hU𝒮, hmM⟩

/-- The $\sigma_{\mathcal{M}}$-interior $\mathrm{intr}_{\sigma_{\mathcal{M}}}(A)$ of `A : Set P`,
defined as the union of all `U ∈ mSigma 𝓜` contained in `A`. -/
@[expose]
def mSigmaInterior (𝓜 : Set (Set P)) (A : Set P) : Set P :=
  ⋃₀ {U : Set P | U ∈ mSigma 𝓜 ∧ U ⊆ A}

/-- Unfolding equation for `mSigmaInterior`. -/
theorem mSigmaInterior_def (𝓜 : Set (Set P)) (A : Set P) :
    mSigmaInterior 𝓜 A = ⋃₀ {U : Set P | U ∈ mSigma 𝓜 ∧ U ⊆ A} :=
  rfl

@[simp, grind =]
theorem mem_mSigmaInterior_iff {𝓜 : Set (Set P)} {A : Set P} {x : P} :
    x ∈ mSigmaInterior 𝓜 A ↔ ∃ U ∈ mSigma 𝓜, U ⊆ A ∧ x ∈ U := by
  simp only [mSigmaInterior_def, mem_sUnion, Set.mem_ofPred_eq]
  exact ⟨fun ⟨U, ⟨hU, hUA⟩, hxU⟩ ↦ ⟨U, hU, hUA, hxU⟩,
    fun ⟨U, hU, hUA, hxU⟩ ↦ ⟨U, ⟨hU, hUA⟩, hxU⟩⟩

/-- For every `A : Set P`, `mSigmaInterior 𝓜 A` belongs to `mSigma 𝓜`. -/
theorem mSigmaInterior_mem_mSigma (𝓜 : Set (Set P)) (A : Set P) :
    mSigmaInterior 𝓜 A ∈ mSigma 𝓜 :=
  sUnion_mem_mSigma fun _ hU ↦ hU.1

/-- For every `A : Set P`, `mSigmaInterior 𝓜 A` is contained in `A`. -/
theorem mSigmaInterior_subset (𝓜 : Set (Set P)) (A : Set P) :
    mSigmaInterior 𝓜 A ⊆ A :=
  sUnion_subset fun _ hU ↦ hU.2

/-- `mSigmaInterior 𝓜` is monotone with respect to set inclusion. -/
theorem mSigmaInterior_mono {𝓜 : Set (Set P)} {A B : Set P} (hAB : A ⊆ B) :
    mSigmaInterior 𝓜 A ⊆ mSigmaInterior 𝓜 B :=
  sUnion_subset fun _ ⟨hU, hUA⟩ ↦ subset_sUnion_of_mem ⟨hU, hUA.trans hAB⟩

/-- Maximality of `mSigmaInterior 𝓜 A`: any `U ∈ mSigma 𝓜` with `U ⊆ A` satisfies
`U ⊆ mSigmaInterior 𝓜 A`. -/
theorem subset_mSigmaInterior_of_mem_mSigma {𝓜 : Set (Set P)} {U A : Set P}
    (hU : U ∈ mSigma 𝓜) (hUA : U ⊆ A) :
    U ⊆ mSigmaInterior 𝓜 A :=
  subset_sUnion_of_mem ⟨hU, hUA⟩

/-- Fixed-point characterization: `U ∈ mSigma 𝓜` if and only if `mSigmaInterior 𝓜 U = U`. -/
theorem mSigmaInterior_eq_self_iff {𝓜 : Set (Set P)} {U : Set P} :
    mSigmaInterior 𝓜 U = U ↔ U ∈ mSigma 𝓜 :=
  ⟨fun h ↦ h ▸ mSigmaInterior_mem_mSigma 𝓜 U,
    fun hU ↦ Subset.antisymm (mSigmaInterior_subset 𝓜 U)
      (subset_mSigmaInterior_of_mem_mSigma hU Subset.rfl)⟩

/-- The set
$\twoheaddownarrow_{\mathcal{M}} Y = \{x \in P \mid \exists y \in Y,\; x \ll_{\mathcal{M}} y\}$
of elements $\mathcal{M}$-way-below some member of `Y`. -/
@[expose]
def mWayBelowLower (𝓜 : Set (Set P)) (Y : Set P) : Set P :=
  {x : P | ∃ y ∈ Y, mWayBelow 𝓜 x y}

/-- Unfolding equation for `mWayBelowLower`. -/
theorem mWayBelowLower_def (𝓜 : Set (Set P)) (Y : Set P) :
    mWayBelowLower 𝓜 Y = {x : P | ∃ y ∈ Y, mWayBelow 𝓜 x y} :=
  rfl

@[simp, grind =]
theorem mem_mWayBelowLower_iff {𝓜 : Set (Set P)} {Y : Set P} {x : P} :
    x ∈ mWayBelowLower 𝓜 Y ↔ ∃ y ∈ Y, mWayBelow 𝓜 x y :=
  Iff.rfl

/-- The set
$\twoheaduparrow_{\mathcal{M}} Y = \{x \in P \mid \exists y \in Y,\; y \ll_{\mathcal{M}} x\}$
of elements $\mathcal{M}$-way-above some member of `Y`. -/
@[expose]
def mWayAboveUpper (𝓜 : Set (Set P)) (Y : Set P) : Set P :=
  {x : P | ∃ y ∈ Y, mWayBelow 𝓜 y x}

/-- Unfolding equation for `mWayAboveUpper`. -/
theorem mWayAboveUpper_def (𝓜 : Set (Set P)) (Y : Set P) :
    mWayAboveUpper 𝓜 Y = {x : P | ∃ y ∈ Y, mWayBelow 𝓜 y x} :=
  rfl

@[simp, grind =]
theorem mem_mWayAboveUpper_iff {𝓜 : Set (Set P)} {Y : Set P} {x : P} :
    x ∈ mWayAboveUpper 𝓜 Y ↔ ∃ y ∈ Y, mWayBelow 𝓜 y x :=
  Iff.rfl

/-- The pointwise $\mathcal{M}$-way-below set
$\twoheaddownarrow_{\mathcal{M}} y = \{x \in P \mid x \ll_{\mathcal{M}} y\}$. -/
@[expose]
def mWayBelowSet (𝓜 : Set (Set P)) (y : P) : Set P :=
  {x : P | mWayBelow 𝓜 x y}

/-- Unfolding equation for `mWayBelowSet`. -/
theorem mWayBelowSet_def (𝓜 : Set (Set P)) (y : P) :
    mWayBelowSet 𝓜 y = {x : P | mWayBelow 𝓜 x y} :=
  rfl

@[simp, grind =]
theorem mem_mWayBelowSet_iff {𝓜 : Set (Set P)} {y x : P} :
    x ∈ mWayBelowSet 𝓜 y ↔ mWayBelow 𝓜 x y :=
  Iff.rfl

/-- The pointwise $\mathcal{M}$-way-above cone
$\twoheaduparrow_{\mathcal{M}} y = \{x \in P \mid y \ll_{\mathcal{M}} x\}$. -/
@[expose]
def mWayAboveSet (𝓜 : Set (Set P)) (y : P) : Set P :=
  {x : P | mWayBelow 𝓜 y x}

/-- Unfolding equation for `mWayAboveSet`. -/
theorem mWayAboveSet_def (𝓜 : Set (Set P)) (y : P) :
    mWayAboveSet 𝓜 y = {x : P | mWayBelow 𝓜 y x} :=
  rfl

@[simp, grind =]
theorem mem_mWayAboveSet_iff {𝓜 : Set (Set P)} {y x : P} :
    x ∈ mWayAboveSet 𝓜 y ↔ mWayBelow 𝓜 y x :=
  Iff.rfl

@[simp]
theorem mWayBelowLower_singleton (𝓜 : Set (Set P)) (y : P) :
    mWayBelowLower 𝓜 {y} = mWayBelowSet 𝓜 y := by
  ext x
  simp

@[simp]
theorem mWayAboveUpper_singleton (𝓜 : Set (Set P)) (y : P) :
    mWayAboveUpper 𝓜 {y} = mWayAboveSet 𝓜 y := by
  ext x
  simp

/-- `mWayBelowLower 𝓜 Y` is the indexed union
$\bigcup_{y \in Y} \twoheaddownarrow_{\mathcal{M}} y$. -/
theorem mWayBelowLower_eq_biUnion (𝓜 : Set (Set P)) (Y : Set P) :
    mWayBelowLower 𝓜 Y = ⋃ y ∈ Y, mWayBelowSet 𝓜 y := by
  ext x
  simp

/-- `mWayAboveUpper 𝓜 Y` is the indexed union
$\bigcup_{y \in Y} \twoheaduparrow_{\mathcal{M}} y$. -/
theorem mWayAboveUpper_eq_biUnion (𝓜 : Set (Set P)) (Y : Set P) :
    mWayAboveUpper 𝓜 Y = ⋃ y ∈ Y, mWayAboveSet 𝓜 y := by
  ext x
  simp

/-! ### 2. $\mathcal{M}$-Convergence and the Induced Topology $\tau_{\mathcal{M}}$ -/

/-- A net `n` in `P` *$\mathcal{M}$-converges* to `x` ($n \xrightarrow{\mathcal{M}} x$) if there
exists `M ∈ 𝓜` with least upper bound `s` such that `M ⊆ eventualLowerBounds n` and `x ≤ s`. -/
@[expose]
def mConvergence (𝓜 : Set (Set P)) (n : Net P) (x : P) : Prop :=
  ∃ M ∈ 𝓜, ∃ s : P, IsLUB M s ∧ M ⊆ eventualLowerBounds n ∧ x ≤ s

/-- Unfolding equation for `mConvergence`. -/
theorem mConvergence_def (𝓜 : Set (Set P)) (n : Net P) (x : P) :
    mConvergence 𝓜 n x =
      (∃ M ∈ 𝓜, ∃ s : P, IsLUB M s ∧ M ⊆ eventualLowerBounds n ∧ x ≤ s) :=
  rfl

@[grind =]
theorem mConvergence_iff {𝓜 : Set (Set P)} {n : Net P} {x : P} :
    mConvergence 𝓜 n x ↔
      ∃ M ∈ 𝓜, ∃ s : P, IsLUB M s ∧ M ⊆ eventualLowerBounds n ∧ x ≤ s :=
  Iff.rfl

/-- Characterization of `mConvergence` via `mSupSets 𝓜`. -/
theorem mConvergence_iff_mSupSets {𝓜 : Set (Set P)} {n : Net P} {x : P} :
    mConvergence 𝓜 n x ↔
      ∃ M ∈ mSupSets 𝓜, M ⊆ eventualLowerBounds n ∧ ∃ s : P, IsLUB M s ∧ x ≤ s := by
  simp only [mConvergence_iff, mem_mSupSets_iff]
  exact ⟨fun ⟨M, hM, s, hs, helb, hxs⟩ ↦ ⟨M, ⟨hM, s, hs⟩, helb, s, hs, hxs⟩,
    fun ⟨M, ⟨hM, _⟩, helb, s, hs, hxs⟩ ↦ ⟨M, hM, s, hs, helb, hxs⟩⟩

/-- If `x' ≤ x` and `n` $\mathcal{M}$-converges to `x`, then `n` $\mathcal{M}$-converges to `x'`. -/
theorem mConvergence.of_le {𝓜 : Set (Set P)} {n : Net P} {x x' : P}
    (h : mConvergence 𝓜 n x) (hle : x' ≤ x) : mConvergence 𝓜 n x' := by
  obtain ⟨M, hM, s, hs, helb, hxs⟩ := h
  exact ⟨M, hM, s, hs, helb, hle.trans hxs⟩

/-- The topology $\tau_{\mathcal{M}}$ on `P` induced by `mConvergence 𝓜`. -/
@[expose, instance_reducible]
def mTopology (𝓜 : Set (Set P)) : TopologicalSpace P :=
  inducedTopology (mConvergence 𝓜)

/-- Unfolding equation for `mTopology`. -/
theorem mTopology_def (𝓜 : Set (Set P)) :
    mTopology 𝓜 = inducedTopology (mConvergence 𝓜) :=
  rfl

/-- Open-set unfolding for `mTopology 𝓜` in terms of `mConvergence 𝓜`. -/
theorem isOpen_mTopology_iff_mConvergence {𝓜 : Set (Set P)} {U : Set P} :
    IsOpen[mTopology 𝓜] U ↔
      ∀ (n : Net P) (x : P), mConvergence 𝓜 n x → x ∈ U → n.Eventually (· ∈ U) :=
  Iff.rfl

/-- When `𝓜` contains all singletons, `mConvergence 𝓜` satisfies the constant-net condition. -/
theorem satisfiesConstants_mConvergence {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜) :
    SatisfiesConstants (mConvergence 𝓜) := by
  intro x I _ _ _
  refine ⟨{x}, h𝓜 x, x, isLUB_singleton, ?_, le_rfl⟩
  rw [eventualLowerBounds_const, singleton_subset_iff, mem_Iic]

/-- For every subset system `𝓜`, `mConvergence 𝓜` satisfies the subnet condition. -/
theorem satisfiesSubnets_mConvergence (𝓜 : Set (Set P)) :
    SatisfiesSubnets (mConvergence 𝓜) := by
  intro n n' x ⟨M, hM, s, hs, helb, hxs⟩ hsub
  exact ⟨M, hM, s, hs, helb.trans (eventualLowerBounds_subset_of_isSubnet hsub), hxs⟩

/-- When `𝓜` contains all singletons, `mConvergence 𝓜` satisfies both `(Constants)` and
`(Subnets)`. -/
theorem satisfiesConstants_and_subnets_mConvergence {𝓜 : Set (Set P)}
    (h𝓜 : ContainsSingletons 𝓜) :
    SatisfiesConstants (mConvergence 𝓜) ∧ SatisfiesSubnets (mConvergence 𝓜) :=
  ⟨satisfiesConstants_mConvergence h𝓜, satisfiesSubnets_mConvergence 𝓜⟩

/-- Characterization of $\tau_{\mathcal{M}}$-open sets: when `𝓜` contains all singletons, a subset
`U : Set P` is open in `mTopology 𝓜` if and only if `U` is an upper set and for every `M ∈ 𝓜` with
least upper bound `s ∈ U`, there exists a finite subset `N ⊆ M` such that `upperBounds N ⊆ U`. -/
theorem isOpen_mTopology_iff {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜) {U : Set P} :
    IsOpen[mTopology 𝓜] U ↔
      IsUpperSet U ∧
        ∀ ⦃M : Set P⦄ ⦃s : P⦄, M ∈ 𝓜 → IsLUB M s → s ∈ U →
          ∃ N : Set P, N ⊆ M ∧ N.Finite ∧ upperBounds N ⊆ U := by
  constructor
  · intro hU
    refine ⟨fun u x hux huU ↦ ?_, fun M s hM hs hsU ↦ ?_⟩
    · have hconv : mConvergence 𝓜 (Net.constPUnit x) u := by
        refine ⟨{x}, h𝓜 x, x, isLUB_singleton, ?_, hux⟩
        rw [Net.constPUnit_def, eventualLowerBounds_const, singleton_subset_iff, mem_Iic]
      exact Net.eventually_constPUnit_iff.mp (hU (Net.constPUnit x) u hconv huU)
    · classical
      let J : Type u := {p : P × Finset P // p.1 ∈ upperBounds (p.2 : Set P) ∧ (p.2 : Set P) ⊆ M}
      let preJ : Preorder J :=
        Preorder.lift fun p : J ↦ OrderDual.toDual (upperBounds (p.1.2 : Set P))
      have hneJ : Nonempty J :=
        ⟨⟨(s, ∅), by simp, by simp⟩⟩
      have hdirJ : @IsDirected J preJ.le := by
        refine ⟨fun p q ↦ ?_⟩
        have hsub : ((p.1.2 ∪ q.1.2 : Finset P) : Set P) ⊆ M := by
          rw [Finset.coe_union]
          exact union_subset p.2.2 q.2.2
        have hub : s ∈ upperBounds ((p.1.2 ∪ q.1.2 : Finset P) : Set P) :=
          fun _ hx ↦ hs.1 (hsub hx)
        refine ⟨⟨(s, p.1.2 ∪ q.1.2), hub, hsub⟩, ?_, ?_⟩
        · intro t ht a ha
          exact ht (Finset.mem_coe.mpr (Finset.mem_union_left _ ha))
        · intro t ht a ha
          exact ht (Finset.mem_coe.mpr (Finset.mem_union_right _ ha))
      let n : Net P :=
        { Index := J
          preorder := preJ
          nonempty := hneJ
          directed := hdirJ
          toFun := fun p ↦ p.1.1 }
      have helb : M ⊆ eventualLowerBounds n := by
        intro m hm
        rw [mem_eventualLowerBounds_iff, Net.eventually_iff]
        have hmub : s ∈ upperBounds (({m} : Finset P) : Set P) := by
          simp [hs.1 hm]
        have hmsub : (({m} : Finset P) : Set P) ⊆ M := by
          simp [hm]
        refine ⟨⟨(s, {m}), hmub, hmsub⟩, fun j hj ↦ ?_⟩
        have hjm : j.1.1 ∈ upperBounds (({m} : Finset P) : Set P) := hj j.2.1
        simpa using hjm
      have hconv : mConvergence 𝓜 n s := ⟨M, hM, s, hs, helb, le_rfl⟩
      obtain ⟨i₀, hi₀⟩ := hU n s hconv hsU
      refine ⟨(i₀.1.2 : Set P), i₀.2.2, i₀.1.2.finite_toSet, fun t ht ↦ ?_⟩
      let j : J := ⟨(t, i₀.1.2), ht, i₀.2.2⟩
      exact hi₀ j Subset.rfl
  · rintro ⟨hUup, hfin⟩ n x ⟨M, hM, s, hs, helb, hxs⟩ hxU
    classical
    obtain ⟨N, hNM, hNfin, hNub⟩ := hfin hM hs (hUup hxs hxU)
    have hfinset : (hNfin.toFinset : Set P) ⊆ eventualLowerBounds n := by
      rw [Finite.coe_toFinset]
      exact hNM.trans helb
    have hev := eventually_mem_upperBounds_of_finset_subset_eventualLowerBounds hfinset
    rw [Finite.coe_toFinset] at hev
    exact hev.mono fun _ hy ↦ hNub hy

/-- Every member of `mSigma 𝓜` is open in `mTopology 𝓜`, i.e.,
$\sigma_{\mathcal{M}} \subseteq \tau_{\mathcal{M}}$. -/
theorem mSigma_subset_isOpen_mTopology {𝓜 : Set (Set P)} {U : Set P} (hU : U ∈ mSigma 𝓜) :
    IsOpen[mTopology 𝓜] U := by
  intro n x ⟨M, hM, s, hs, helb, hxs⟩ hxU
  obtain ⟨m, hmU, hmM⟩ := hU.2 hM hs (hU.1 hxs hxU)
  exact (mem_eventualLowerBounds_iff.mp (helb hmM)).mono fun _ hmy ↦ hU.1 hmy hmU

/-- The topology `mTopology 𝓜` induced by $\mathcal{M}$-convergence is finer than (`≤` in Mathlib's
order on `TopologicalSpace P`) the topology generated by `mSigma 𝓜`. -/
theorem mTopology_le_generateFrom_mSigma (𝓜 : Set (Set P)) :
    mTopology 𝓜 ≤ TopologicalSpace.generateFrom (mSigma 𝓜) :=
  TopologicalSpace.le_generateFrom_iff_subset_isOpen.mpr
    fun _ hU ↦ mSigma_subset_isOpen_mTopology hU

end PosetMSystem

/-! ### 3. Antichain Counterexample ($\sigma_{\mathcal{N}} \subsetneq \tau_{\mathcal{N}}$) -/

/-- The three-element poset $\{a, b, c\}$ with $a$ and $b$ incomparable and $a, b < c$. -/
inductive ThreeHat : Type
  /-- First minimal element $a$. -/
  | a : ThreeHat
  /-- Second minimal element $b$, incomparable with $a$. -/
  | b : ThreeHat
  /-- Top element $c$ strictly above both $a$ and $b$. -/
  | c : ThreeHat
  deriving DecidableEq

namespace ThreeHat

/-- Partial order on `ThreeHat` where $a$ and $b$ are minimal and incomparable, and $c$ is the top
element. -/
@[expose]
def leRel : ThreeHat → ThreeHat → Prop
  | _, .c => True
  | .a, .a => True
  | .b, .b => True
  | _, _ => False

/-- Unfolding equation for `ThreeHat.leRel`. -/
theorem leRel_def (x y : ThreeHat) :
    leRel x y = match x, y with
      | _, .c => True
      | .a, .a => True
      | .b, .b => True
      | _, _ => False :=
  rfl

end ThreeHat

/-- Decidability of `ThreeHat.leRel`. -/
scoped instance instDecidableRelThreeHatLeRel : DecidableRel ThreeHat.leRel := by
  intro x y
  cases x <;> cases y <;> unfold ThreeHat.leRel <;> infer_instance

/-- Partial-order instance on `ThreeHat`. -/
scoped instance instPartialOrderThreeHat : PartialOrder ThreeHat where
  le := ThreeHat.leRel
  le_refl x := by cases x <;> trivial
  le_trans x y z := by cases x <;> cases y <;> cases z <;> simp [ThreeHat.leRel]
  le_antisymm x y := by cases x <;> cases y <;> simp [ThreeHat.leRel]

namespace ThreeHat

@[simp]
theorem le_c (x : ThreeHat) : x ≤ .c := by
  cases x <;> trivial

@[simp]
theorem c_le_iff {x : ThreeHat} : .c ≤ x ↔ x = .c := by
  cases x <;> simp [LE.le, leRel]

@[simp]
theorem a_le_iff {x : ThreeHat} : .a ≤ x ↔ x = .a ∨ x = .c := by
  cases x <;> simp [LE.le, leRel]

@[simp]
theorem b_le_iff {x : ThreeHat} : .b ≤ x ↔ x = .b ∨ x = .c := by
  cases x <;> simp [LE.le, leRel]

end ThreeHat

/-- The collection $\mathcal{N}$ of all antichains in `ThreeHat`. -/
@[expose]
def antichains : Set (Set ThreeHat) :=
  {S : Set ThreeHat | IsAntichain (· ≤ ·) S}

/-- Unfolding equation for `antichains`. -/
theorem antichains_def :
    antichains = {S : Set ThreeHat | IsAntichain (· ≤ ·) S} :=
  rfl

@[simp, grind =]
theorem mem_antichains_iff {S : Set ThreeHat} :
    S ∈ antichains ↔ IsAntichain (· ≤ ·) S :=
  Iff.rfl

/-- Every singleton in `ThreeHat` is an antichain (`ContainsSingletons antichains`). -/
theorem containsSingletons_antichains : ContainsSingletons antichains :=
  fun _ _ hx _ hy hne ↦ absurd (hx.trans hy.symm) hne

private lemma pair_ab_mem_antichains : ({ThreeHat.a, ThreeHat.b} : Set ThreeHat) ∈ antichains := by
  intro x hx y hy hne
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hne
  · simp
  · simp
  · exact absurd rfl hne

private lemma isLUB_pair_ab : IsLUB ({ThreeHat.a, ThreeHat.b} : Set ThreeHat) ThreeHat.c := by
  refine ⟨fun x _ ↦ ThreeHat.le_c x, fun u hu ↦ ?_⟩
  have hau : ThreeHat.a ≤ u := hu (mem_insert _ _)
  have hbu : ThreeHat.b ≤ u := hu (mem_insert_of_mem _ (mem_singleton _))
  cases u with
  | a => simp at hbu
  | b => simp at hau
  | c => exact le_rfl

/-- The singleton `{ThreeHat.c}` is open in `mTopology antichains`. -/
theorem singleton_top_isOpen_mTopology_antichains :
    IsOpen[mTopology antichains] ({ThreeHat.c} : Set ThreeHat) := by
  rw [isOpen_mTopology_iff containsSingletons_antichains]
  refine ⟨fun x y hxy hx ↦ ?_, fun M s _ hs hsc ↦ ?_⟩
  · rw [mem_singleton_iff] at hx ⊢
    subst hx
    exact ThreeHat.c_le_iff.mp hxy
  · rw [mem_singleton_iff] at hsc
    subst hsc
    by_cases hcM : ThreeHat.c ∈ M
    · refine ⟨{ThreeHat.c}, singleton_subset_iff.mpr hcM, finite_singleton _, fun u hu ↦ ?_⟩
      have hcu : ThreeHat.c ≤ u := hu (mem_singleton _)
      exact mem_singleton_iff.mpr (ThreeHat.c_le_iff.mp hcu)
    · have habM : ThreeHat.a ∈ M ∧ ThreeHat.b ∈ M := by
        constructor
        · by_contra haM
          have hsub : M ⊆ {ThreeHat.b} := by
            intro x hx
            cases x with
            | a => exact absurd hx haM
            | b => exact mem_singleton _
            | c => exact absurd hx hcM
          have hcb : ThreeHat.c ≤ ThreeHat.b :=
            hs.2 fun x hx ↦ (mem_singleton_iff.mp (hsub hx)).le
          simp at hcb
        · by_contra hbM
          have hsub : M ⊆ {ThreeHat.a} := by
            intro x hx
            cases x with
            | a => exact mem_singleton _
            | b => exact absurd hx hbM
            | c => exact absurd hx hcM
          have hca : ThreeHat.c ≤ ThreeHat.a :=
            hs.2 fun x hx ↦ (mem_singleton_iff.mp (hsub hx)).le
          simp at hca
      refine ⟨{ThreeHat.a, ThreeHat.b}, ?_, (finite_singleton _).insert _, fun u hu ↦ ?_⟩
      · intro x hx
        rcases hx with rfl | rfl
        · exact habM.1
        · exact habM.2
      · have hau : ThreeHat.a ≤ u := hu (mem_insert _ _)
        have hbu : ThreeHat.b ≤ u := hu (mem_insert_of_mem _ (mem_singleton _))
        cases u with
        | a => simp at hbu
        | b => simp at hau
        | c => exact mem_singleton _

/-- The singleton `{ThreeHat.c}` does not belong to `mSigma antichains`. -/
theorem singleton_top_notMem_mSigma_antichains :
    ({ThreeHat.c} : Set ThreeHat) ∉ mSigma antichains := by
  intro h
  obtain ⟨x, hxc, hxab⟩ := h.2 pair_ab_mem_antichains isLUB_pair_ab (mem_singleton _)
  rw [mem_singleton_iff] at hxc
  subst hxc
  rcases hxab with h | h <;> cases h

/-- Strict containment $\sigma_{\mathcal{N}} \subsetneq \tau_{\mathcal{N}}$ on `ThreeHat`. -/
theorem mSigma_antichains_ssubset_isOpen_mTopology :
    mSigma antichains ⊂ {U : Set ThreeHat | IsOpen[mTopology antichains] U} := by
  refine ssubset_iff_subset_ne.mpr ⟨fun U hU ↦ mSigma_subset_isOpen_mTopology hU, fun heq ↦ ?_⟩
  have hc : ({ThreeHat.c} : Set ThreeHat) ∈ mSigma antichains := by
    rw [heq]
    exact singleton_top_isOpen_mTopology_antichains
  exact singleton_top_notMem_mSigma_antichains hc

/-- The principal upper set `Ici ThreeHat.a` belongs to `mSigma antichains`. -/
theorem ici_a_mem_mSigma_antichains :
    (Ici ThreeHat.a : Set ThreeHat) ∈ mSigma antichains := by
  refine ⟨IsUpperSet.Ici ThreeHat.a, fun M s _ hs hsa ↦ ?_⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hsub : M ⊆ {ThreeHat.b} := by
    intro x hx
    cases x with
    | a =>
      have : ThreeHat.a ∈ Ici ThreeHat.a ∩ M := ⟨mem_Ici.mpr le_rfl, hx⟩
      rw [hdisj] at this
      exact absurd this (notMem_empty _)
    | b => exact mem_singleton _
    | c =>
      have : ThreeHat.c ∈ Ici ThreeHat.a ∩ M := ⟨mem_Ici.mpr (ThreeHat.le_c _), hx⟩
      rw [hdisj] at this
      exact absurd this (notMem_empty _)
  have hsb : s ≤ ThreeHat.b := hs.2 fun x hx ↦ (mem_singleton_iff.mp (hsub hx)).le
  have hab : ThreeHat.a ≤ ThreeHat.b := hsa.trans hsb
  simp at hab

/-- The principal upper set `Ici ThreeHat.b` belongs to `mSigma antichains`. -/
theorem ici_b_mem_mSigma_antichains :
    (Ici ThreeHat.b : Set ThreeHat) ∈ mSigma antichains := by
  refine ⟨IsUpperSet.Ici ThreeHat.b, fun M s _ hs hsb ↦ ?_⟩
  by_contra hdisj
  rw [not_nonempty_iff_eq_empty] at hdisj
  have hsub : M ⊆ {ThreeHat.a} := by
    intro x hx
    cases x with
    | a => exact mem_singleton _
    | b =>
      have : ThreeHat.b ∈ Ici ThreeHat.b ∩ M := ⟨mem_Ici.mpr le_rfl, hx⟩
      rw [hdisj] at this
      exact absurd this (notMem_empty _)
    | c =>
      have : ThreeHat.c ∈ Ici ThreeHat.b ∩ M := ⟨mem_Ici.mpr (ThreeHat.le_c _), hx⟩
      rw [hdisj] at this
      exact absurd this (notMem_empty _)
  have hsa : s ≤ ThreeHat.a := hs.2 fun x hx ↦ (mem_singleton_iff.mp (hsub hx)).le
  have hba : ThreeHat.b ≤ ThreeHat.a := hsb.trans hsa
  simp at hba

/-- The intersection `Ici ThreeHat.a ∩ Ici ThreeHat.b` equals `{ThreeHat.c}` and does not belong to
`mSigma antichains`, showing `mSigma antichains` is not closed under binary intersections. -/
theorem ici_a_inter_ici_b_notMem_mSigma_antichains :
    (Ici ThreeHat.a ∩ Ici ThreeHat.b : Set ThreeHat) ∉ mSigma antichains := by
  have heq : (Ici ThreeHat.a ∩ Ici ThreeHat.b : Set ThreeHat) = {ThreeHat.c} := by
    ext x
    cases x <;> simp
  rw [heq]
  exact singleton_top_notMem_mSigma_antichains

/-! ### 4. Properties of $\ll_{\mathcal{M}}$ and $\mathcal{M}$-Continuous Posets -/

section WayBelowAndMContinuity

variable {P : Type u} [PartialOrder P]

/-- When `𝓜` contains all singletons, `mWayBelow 𝓜 x y` implies `x ≤ y`. -/
theorem mWayBelow.le {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜) {x y : P}
    (h : mWayBelow 𝓜 x y) : x ≤ y := by
  obtain ⟨m, hm, hxm⟩ := h (h𝓜 y) isLUB_singleton le_rfl
  exact hxm.trans (mem_singleton_iff.mp hm).le

/-- Monotonicity of `mWayBelow`: `u ≤ x`, `mWayBelow 𝓜 x y`, and `y ≤ z` imply
`mWayBelow 𝓜 u z`. -/
theorem mWayBelow.mono {𝓜 : Set (Set P)} {u x y z : P}
    (hux : u ≤ x) (hxy : mWayBelow 𝓜 x y) (hyz : y ≤ z) : mWayBelow 𝓜 u z := by
  intro M s hM hs hzs
  obtain ⟨m, hmM, hxm⟩ := hxy hM hs (hyz.trans hzs)
  exact ⟨m, hmM, hux.trans hxm⟩

/-- For every `y : P`, `mWayBelowSet 𝓜 y` is a lower set. -/
theorem isLowerSet_mWayBelowSet (𝓜 : Set (Set P)) (y : P) :
    IsLowerSet (mWayBelowSet 𝓜 y) :=
  fun _ _ hba ha ↦ ha.mono hba le_rfl

/-- For every `Y : Set P`, `mWayBelowLower 𝓜 Y` is a lower set. -/
theorem isLowerSet_mWayBelowLower (𝓜 : Set (Set P)) (Y : Set P) :
    IsLowerSet (mWayBelowLower 𝓜 Y) := by
  rintro a b hba ⟨y, hyY, hay⟩
  exact ⟨y, hyY, hay.mono hba le_rfl⟩

/-- For every `y : P`, `mWayAboveSet 𝓜 y` is an upper set. -/
theorem isUpperSet_mWayAboveSet (𝓜 : Set (Set P)) (y : P) :
    IsUpperSet (mWayAboveSet 𝓜 y) :=
  fun _ _ hab ha ↦ ha.mono le_rfl hab

/-- For every `Y : Set P`, `mWayAboveUpper 𝓜 Y` is an upper set. -/
theorem isUpperSet_mWayAboveUpper (𝓜 : Set (Set P)) (Y : Set P) :
    IsUpperSet (mWayAboveUpper 𝓜 Y) := by
  rintro a b hab ⟨y, hyY, hya⟩
  exact ⟨y, hyY, hya.mono le_rfl hab⟩

/-- When `𝓜` contains all singletons, `mWayBelowSet 𝓜 y ⊆ Iic y`. -/
theorem mWayBelowSet_subset_Iic {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜) (y : P) :
    mWayBelowSet 𝓜 y ⊆ Iic y :=
  fun _ hx ↦ hx.le h𝓜

/-- When `𝓜` contains all singletons, `mWayAboveSet 𝓜 y ⊆ Ici y`. -/
theorem mWayAboveSet_subset_Ici {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜) (y : P) :
    mWayAboveSet 𝓜 y ⊆ Ici y :=
  fun _ hx ↦ hx.le h𝓜

/-- When `𝓜` contains all singletons, `mWayAboveUpper 𝓜 Y ⊆ upperClosure Y`. -/
theorem mWayAboveUpper_subset_upperClosure {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜)
    (Y : Set P) :
    mWayAboveUpper 𝓜 Y ⊆ (upperClosure Y : Set P) := by
  rintro x ⟨y, hyY, hyx⟩
  exact mem_upperClosure.mpr ⟨y, hyY, hyx.le h𝓜⟩

/-- For every `y : P`, the $\sigma_{\mathcal{M}}$-interior of `Ici y` is contained in
`mWayAboveSet 𝓜 y`
($\mathrm{intr}_{\sigma_{\mathcal{M}}}(\uparrow y) \subseteq \twoheaduparrow_{\mathcal{M}} y$). -/
theorem mSigmaInterior_ici_subset_mWayAboveSet (𝓜 : Set (Set P)) (y : P) :
    mSigmaInterior 𝓜 (Ici y) ⊆ mWayAboveSet 𝓜 y := by
  intro x hx M s hM hs hxs
  obtain ⟨U, hU, hUsub, hxU⟩ := mem_mSigmaInterior_iff.mp hx
  obtain ⟨m, hmU, hmM⟩ := hU.2 hM hs (hU.1 hxs hxU)
  exact ⟨m, hmM, hUsub hmU⟩

/-- A poset `P` is *$\mathcal{M}$-continuous* if for every `y : P`, `mWayBelowSet 𝓜 y` belongs to
`mLowerSets 𝓜` and has `y` as its least upper bound. -/
@[expose]
def IsMContinuous (𝓜 : Set (Set P)) : Prop :=
  ∀ y : P, mWayBelowSet 𝓜 y ∈ mLowerSets 𝓜 ∧ IsLUB (mWayBelowSet 𝓜 y) y

/-- Unfolding equation for `IsMContinuous`. -/
theorem isMContinuous_def (𝓜 : Set (Set P)) :
    IsMContinuous 𝓜 = ∀ y : P, mWayBelowSet 𝓜 y ∈ mLowerSets 𝓜 ∧ IsLUB (mWayBelowSet 𝓜 y) y :=
  rfl

@[simp, grind =]
theorem isMContinuous_iff {𝓜 : Set (Set P)} :
    IsMContinuous 𝓜 ↔ ∀ y : P, mWayBelowSet 𝓜 y ∈ mLowerSets 𝓜 ∧ IsLUB (mWayBelowSet 𝓜 y) y :=
  Iff.rfl

/-- The relation `mWayBelow 𝓜` is *interpolative* if whenever `mWayBelow 𝓜 x z`, there exists an
intermediate element `y : P` with `mWayBelow 𝓜 x y` and `mWayBelow 𝓜 y z`. -/
@[expose]
def IsMInterpolative (𝓜 : Set (Set P)) : Prop :=
  ∀ ⦃x z : P⦄, mWayBelow 𝓜 x z → ∃ y : P, mWayBelow 𝓜 x y ∧ mWayBelow 𝓜 y z

/-- Unfolding equation for `IsMInterpolative`. -/
theorem isMInterpolative_def (𝓜 : Set (Set P)) :
    IsMInterpolative 𝓜 =
      ∀ ⦃x z : P⦄, mWayBelow 𝓜 x z → ∃ y : P, mWayBelow 𝓜 x y ∧ mWayBelow 𝓜 y z :=
  rfl

@[simp, grind =]
theorem isMInterpolative_iff {𝓜 : Set (Set P)} :
    IsMInterpolative 𝓜 ↔
      ∀ ⦃x z : P⦄, mWayBelow 𝓜 x z → ∃ y : P, mWayBelow 𝓜 x y ∧ mWayBelow 𝓜 y z :=
  Iff.rfl

/-- A poset `P` is *strongly $\mathcal{M}$-continuous* if `P` is $\mathcal{M}$-continuous and
`mWayBelow 𝓜` satisfies the interpolation property. -/
@[expose]
def IsStronglyMContinuous (𝓜 : Set (Set P)) : Prop :=
  IsMContinuous 𝓜 ∧ IsMInterpolative 𝓜

/-- Unfolding equation for `IsStronglyMContinuous`. -/
theorem isStronglyMContinuous_def (𝓜 : Set (Set P)) :
    IsStronglyMContinuous 𝓜 = (IsMContinuous 𝓜 ∧ IsMInterpolative 𝓜) :=
  rfl

@[simp, grind =]
theorem isStronglyMContinuous_iff {𝓜 : Set (Set P)} :
    IsStronglyMContinuous 𝓜 ↔ IsMContinuous 𝓜 ∧ IsMInterpolative 𝓜 :=
  Iff.rfl

private lemma isLUB_of_isLUB_lowerClosure {M : Set P} {s : P}
    (h : IsLUB (lowerClosure M : Set P) s) : IsLUB M s := by
  refine ⟨fun m hm ↦ h.1 (subset_lowerClosure hm), fun b hb ↦ h.2 ?_⟩
  intro x hx
  obtain ⟨m, hmM, hxm⟩ := mem_lowerClosure.mp hx
  exact hxm.trans (hb hmM)

/-- If `n` $\mathcal{M}$-converges to `y`, then `mWayBelowSet 𝓜 y ⊆ eventualLowerBounds n`. -/
theorem mWayBelowSet_subset_eventualLowerBounds_of_mConvergence {𝓜 : Set (Set P)} {n : Net P}
    {y : P} (h : mConvergence 𝓜 n y) :
    mWayBelowSet 𝓜 y ⊆ eventualLowerBounds n := by
  obtain ⟨M, hM, s, hs, helb, hys⟩ := h
  intro x hx
  obtain ⟨m, hmM, hxm⟩ := hx hM hs hys
  exact isLowerSet_eventualLowerBounds n hxm (helb hmM)

/-- In an $\mathcal{M}$-continuous poset, a net `n` $\mathcal{M}$-converges to `y` if and only if
`mWayBelowSet 𝓜 y ⊆ eventualLowerBounds n`. -/
theorem mConvergence_iff_mWayBelowSet_subset_eventualLowerBounds {𝓜 : Set (Set P)}
    (hcont : IsMContinuous 𝓜) {n : Net P} {y : P} :
    mConvergence 𝓜 n y ↔ mWayBelowSet 𝓜 y ⊆ eventualLowerBounds n := by
  refine ⟨mWayBelowSet_subset_eventualLowerBounds_of_mConvergence, fun hsub ↦ ?_⟩
  obtain ⟨⟨M, hM, heq⟩, hlub⟩ := hcont y
  have hMlub : IsLUB M y := isLUB_of_isLUB_lowerClosure (heq ▸ hlub)
  have hMsub : M ⊆ eventualLowerBounds n :=
    subset_lowerClosure.trans (heq ▸ hsub)
  exact ⟨M, hM, y, hMlub, hMsub, le_rfl⟩

/-- In an $\mathcal{M}$-continuous poset, for every `Y : Set P`, the $\sigma_{\mathcal{M}}$-interior
of `upperClosure Y` is contained in `mWayAboveUpper 𝓜 Y`
($\mathrm{intr}_{\sigma_{\mathcal{M}}}(\uparrow Y) \subseteq \twoheaduparrow_{\mathcal{M}} Y$). -/
theorem mSigmaInterior_upperClosure_subset_mWayAboveUpper {𝓜 : Set (Set P)}
    (hcont : IsMContinuous 𝓜) (Y : Set P) :
    mSigmaInterior 𝓜 (upperClosure Y : Set P) ⊆ mWayAboveUpper 𝓜 Y := by
  intro x hx
  obtain ⟨U, hU, hUY, hxU⟩ := mem_mSigmaInterior_iff.mp hx
  obtain ⟨⟨M, hM, heq⟩, hlub⟩ := hcont x
  have hMlub : IsLUB M x := isLUB_of_isLUB_lowerClosure (heq ▸ hlub)
  obtain ⟨m, hmU, hmM⟩ := hU.2 hM hMlub hxU
  have hmx : mWayBelow 𝓜 m x := by
    have : m ∈ (lowerClosure M : Set P) := subset_lowerClosure hmM
    rwa [← heq, mem_mWayBelowSet_iff] at this
  obtain ⟨y, hyY, hym⟩ := mem_upperClosure.mp (hUY hmU)
  exact ⟨y, hyY, hmx.mono hym le_rfl⟩

/-- When `𝓜` contains all singletons, `P` is $\mathcal{M}$-continuous if and only if for every
`y : P` there exists `M ∈ mSupSets 𝓜` (equivalently `M ∈ 𝓜` with least upper bound `s`) satisfying
`M ⊆ mWayBelowSet 𝓜 y` and `y ≤ s`. -/
theorem isMContinuous_iff_exists_subset_mWayBelowSet {𝓜 : Set (Set P)}
    (h𝓜 : ContainsSingletons 𝓜) :
    IsMContinuous 𝓜 ↔
      ∀ y : P, ∃ M ∈ 𝓜, ∃ s : P, IsLUB M s ∧ M ⊆ mWayBelowSet 𝓜 y ∧ y ≤ s := by
  constructor
  · intro hcont y
    obtain ⟨⟨M, hM, heq⟩, hlub⟩ := hcont y
    refine ⟨M, hM, y, isLUB_of_isLUB_lowerClosure (heq ▸ hlub), ?_, le_rfl⟩
    rw [heq]
    exact subset_lowerClosure
  · intro hex y
    obtain ⟨M, hM, s, hs, hMsub, hys⟩ := hex y
    have hsy : s ≤ y := hs.2 fun m hm ↦ (hMsub hm).le h𝓜
    have hsy_eq : s = y := le_antisymm hsy hys
    subst hsy_eq
    have heq : mWayBelowSet 𝓜 s = (lowerClosure M : Set P) := by
      refine Subset.antisymm (fun x hx ↦ ?_) ?_
      · exact mem_lowerClosure.mpr (hx hM hs le_rfl)
      · exact lowerClosure_min hMsub (isLowerSet_mWayBelowSet 𝓜 s)
    refine ⟨⟨M, hM, heq⟩, ?_⟩
    refine ⟨fun x hx ↦ hx.le h𝓜, fun b hb ↦ hs.2 fun m hm ↦ hb (hMsub hm)⟩

/-- If `mWayBelow 𝓜` is interpolative, then `mWayAboveUpper 𝓜 Y ∈ mSigma 𝓜` for all `Y : Set P`. -/
theorem mWayAboveUpper_mem_mSigma_of_interpolative {𝓜 : Set (Set P)}
    (hint : IsMInterpolative 𝓜) (Y : Set P) :
    mWayAboveUpper 𝓜 Y ∈ mSigma 𝓜 := by
  refine ⟨isUpperSet_mWayAboveUpper 𝓜 Y, fun M s hM hs ⟨y, hyY, hys⟩ ↦ ?_⟩
  obtain ⟨z, hyz, hzs⟩ := hint hys
  obtain ⟨m, hmM, hzm⟩ := hzs hM hs le_rfl
  exact ⟨m, ⟨y, hyY, hyz.mono le_rfl hzm⟩, hmM⟩

/-- If `mWayBelow 𝓜` is interpolative, then `mWayAboveSet 𝓜 y ∈ mSigma 𝓜` for every `y : P`. -/
theorem mWayAboveSet_mem_mSigma_of_interpolative {𝓜 : Set (Set P)}
    (hint : IsMInterpolative 𝓜) (y : P) :
    mWayAboveSet 𝓜 y ∈ mSigma 𝓜 := by
  rw [← mWayAboveUpper_singleton]
  exact mWayAboveUpper_mem_mSigma_of_interpolative hint {y}

/-- In an $\mathcal{M}$-continuous poset (with `ContainsSingletons 𝓜`), every `y : P` is the least
upper bound of the iterated way-below set
$\twoheaddownarrow_{\mathcal{M}}(\twoheaddownarrow_{\mathcal{M}} y)$. -/
theorem isLUB_mWayBelowLower_mWayBelowSet {𝓜 : Set (Set P)} (h𝓜 : ContainsSingletons 𝓜)
    (hcont : IsMContinuous 𝓜) (y : P) :
    IsLUB (mWayBelowLower 𝓜 (mWayBelowSet 𝓜 y)) y := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro x ⟨z, hzy, hxz⟩
    exact (hxz.le h𝓜).trans (hzy.le h𝓜)
  · refine (hcont y).2.2 fun z hzy ↦ (hcont z).2.2 fun x hxz ↦ hb ⟨z, hzy, hxz⟩

/-- When `𝓜` contains all singletons, `P` is strongly $\mathcal{M}$-continuous if and only if for
every `y : P`, the iterated way-below set
$\twoheaddownarrow_{\mathcal{M}}(\twoheaddownarrow_{\mathcal{M}} y)$ belongs to `mLowerSets 𝓜` and
has `y` as its least upper bound. -/
theorem isStronglyMContinuous_iff_mWayBelowLower_mWayBelowSet {𝓜 : Set (Set P)}
    (h𝓜 : ContainsSingletons 𝓜) :
    IsStronglyMContinuous 𝓜 ↔
      ∀ y : P, mWayBelowLower 𝓜 (mWayBelowSet 𝓜 y) ∈ mLowerSets 𝓜 ∧
        IsLUB (mWayBelowLower 𝓜 (mWayBelowSet 𝓜 y)) y := by
  constructor
  · rintro ⟨hcont, hint⟩ y
    have heq : mWayBelowLower 𝓜 (mWayBelowSet 𝓜 y) = mWayBelowSet 𝓜 y := by
      refine Subset.antisymm ?_ (fun x hxy ↦ ?_)
      · rintro x ⟨z, hzy, hxz⟩
        exact hxz.mono le_rfl (hzy.le h𝓜)
      · obtain ⟨z, hxz, hzy⟩ := hint hxy
        exact ⟨z, hzy, hxz⟩
    rw [heq]
    exact hcont y
  · intro hiter
    have hsub_iter : ∀ y : P, mWayBelowLower 𝓜 (mWayBelowSet 𝓜 y) ⊆ mWayBelowSet 𝓜 y := by
      rintro y x ⟨z, hzy, hxz⟩
      exact hxz.mono le_rfl (hzy.le h𝓜)
    have hcont : IsMContinuous 𝓜 := by
      rw [isMContinuous_iff_exists_subset_mWayBelowSet h𝓜]
      intro y
      obtain ⟨⟨M, hM, heq⟩, hlub⟩ := hiter y
      have hMlub : IsLUB M y := isLUB_of_isLUB_lowerClosure (heq ▸ hlub)
      have hMsub : M ⊆ mWayBelowSet 𝓜 y :=
        subset_lowerClosure.trans (heq ▸ hsub_iter y)
      exact ⟨M, hM, y, hMlub, hMsub, le_rfl⟩
    refine ⟨hcont, fun x y hxy ↦ ?_⟩
    obtain ⟨⟨M, hM, heq⟩, hlub⟩ := hiter y
    have hMlub : IsLUB M y := isLUB_of_isLUB_lowerClosure (heq ▸ hlub)
    obtain ⟨m, hmM, hxm⟩ := hxy hM hMlub le_rfl
    have hm_iter : m ∈ mWayBelowLower 𝓜 (mWayBelowSet 𝓜 y) := by
      rw [heq]
      exact subset_lowerClosure hmM
    obtain ⟨z, hzy, hmz⟩ := hm_iter
    exact ⟨z, hmz.mono hxm le_rfl, hzy⟩

end WayBelowAndMContinuity

/-! ### 5. Directed-Set Specialization and the Scott Convergence Theorem -/

section DirectedSetsAndScottConvergence

/-- The collection $\mathcal{D}$ of nonempty upward-directed subsets of a preordered type `P`. -/
@[expose]
def directedSets (P : Type u) [Preorder P] : Set (Set P) :=
  {D : Set P | D.Nonempty ∧ DirectedOn (· ≤ ·) D}

/-- Unfolding equation for `directedSets`. -/
theorem directedSets_def (P : Type u) [Preorder P] :
    directedSets P = {D : Set P | D.Nonempty ∧ DirectedOn (· ≤ ·) D} :=
  rfl

@[simp, grind =]
theorem mem_directedSets_iff {P : Type u} [Preorder P] {D : Set P} :
    D ∈ directedSets P ↔ D.Nonempty ∧ DirectedOn (· ≤ ·) D :=
  Iff.rfl

/-- Every singleton subset is nonempty and upward-directed
(`ContainsSingletons (directedSets P)`). -/
theorem containsSingletons_directedSets (P : Type u) [Preorder P] :
    ContainsSingletons (directedSets P) :=
  fun x ↦ ⟨singleton_nonempty x, directedOn_singleton x⟩

section PosetScott

variable {P : Type u} [PartialOrder P]

/-- For $\mathcal{M} = \mathcal{D}$, `mWayBelow (directedSets P)` coincides with the
domain-theoretic way-below relation `Order.WayBelow`. -/
@[simp]
theorem mWayBelow_directedSets_iff {x y : P} :
    mWayBelow (directedSets P) x y ↔ Order.WayBelow x y := by
  simp only [mWayBelow_iff, mem_directedSets_iff, Order.wayBelow_iff]
  exact ⟨fun h D u hne hdir hlub hyu ↦ h ⟨hne, hdir⟩ hlub hyu,
    fun h D u ⟨hne, hdir⟩ hlub hyu ↦ h u hne hdir hlub hyu⟩

@[simp]
theorem mWayBelowSet_directedSets_eq (y : P) :
    mWayBelowSet (directedSets P) y = {x : P | Order.WayBelow x y} := by
  ext x
  simp

@[simp]
theorem mWayAboveSet_directedSets_eq (y : P) :
    mWayAboveSet (directedSets P) y = Order.wayBelowIoi y := by
  ext x
  simp

/-- For $\mathcal{M} = \mathcal{D}$, `mSigma (directedSets P)` coincides with the collection of
Scott-open subsets of `P` (`IsOpen[Topology.scott P Set.univ]`). -/
@[simp]
theorem mem_mSigma_directedSets_iff_isOpen_scott {U : Set P} :
    U ∈ mSigma (directedSets P) ↔ IsOpen[Topology.scott P univ] U := by
  let _ : TopologicalSpace P := Topology.scott P univ
  have _ : Topology.IsScott P univ := ⟨rfl⟩
  rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ,
    mem_mSigma_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h D hne hdir s hs hsU
    obtain ⟨m, hmU, hmD⟩ := h ⟨hne, hdir⟩ hs hsU
    exact ⟨m, hmD, hmU⟩
  · intro h D s hD hs hsU
    obtain ⟨m, hmD, hmU⟩ := h hD.1 hD.2 hs hsU
    exact ⟨m, hmU, hmD⟩

/-- A poset `P` is `(directedSets P)`-continuous if and only if `P` is a continuous poset
(`Order.IsContinuousPreorder P`). -/
theorem isMContinuous_directedSets_iff_isContinuousPreorder :
    IsMContinuous (directedSets P) ↔ Order.IsContinuousPreorder P := by
  rw [isMContinuous_iff, Order.isContinuousPreorder_iff]
  constructor
  · intro h
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · obtain ⟨⟨D, ⟨⟨d, hd⟩, _⟩, heq⟩, _⟩ := h a
      rw [mWayBelowSet_directedSets_eq] at heq
      exact ⟨d, heq ▸ subset_lowerClosure hd⟩
    · obtain ⟨⟨D, ⟨_, hdir⟩, heq⟩, _⟩ := h a
      rw [mWayBelowSet_directedSets_eq] at heq
      rw [heq]
      intro x₁ hx₁ x₂ hx₂
      obtain ⟨d₁, hd₁, hx₁d₁⟩ := mem_lowerClosure.mp hx₁
      obtain ⟨d₂, hd₂, hx₂d₂⟩ := mem_lowerClosure.mp hx₂
      obtain ⟨d, hd, hd₁d, hd₂d⟩ := hdir d₁ hd₁ d₂ hd₂
      exact ⟨d, subset_lowerClosure hd, hx₁d₁.trans hd₁d, hx₂d₂.trans hd₂d⟩
    · have hlub := (h a).2
      rwa [mWayBelowSet_directedSets_eq] at hlub
  · rintro ⟨hne, hdir, hlub⟩ y
    rw [mWayBelowSet_directedSets_eq]
    have hlow : IsLowerSet {x : P | Order.WayBelow x y} :=
      fun _ _ hba ha ↦ ha.mono hba le_rfl
    refine ⟨⟨{x : P | Order.WayBelow x y}, ⟨hne y, hdir y⟩, hlow.lowerClosure.symm⟩, hlub y⟩

variable (P) in
/-- **Scott Convergence** ($\mathcal{S}$-convergence) of nets in a poset `P`, defined as
`mConvergence (directedSets P)`: a net `n` $\mathcal{S}$-converges to `x` iff there exists a
nonempty upward-directed subset `D ⊆ eventualLowerBounds n` admitting a least upper bound `s` with
`x ≤ s`. -/
@[expose]
def scottConvergence : Net P → P → Prop :=
  mConvergence (directedSets P)

variable (P) in
/-- Unfolding equation for `scottConvergence`. -/
theorem scottConvergence_def :
    scottConvergence P = mConvergence (directedSets P) :=
  rfl

@[grind =]
theorem scottConvergence_iff {n : Net P} {x : P} :
    scottConvergence P n x ↔
      ∃ D : Set P, D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧
        ∃ s : P, IsLUB D s ∧ D ⊆ eventualLowerBounds n ∧ x ≤ s := by
  simp only [scottConvergence_def, mConvergence_iff, mem_directedSets_iff]
  exact ⟨fun ⟨D, ⟨hne, hdir⟩, s, hs, helb, hxs⟩ ↦ ⟨D, hne, hdir, s, hs, helb, hxs⟩,
    fun ⟨D, hne, hdir, s, hs, helb, hxs⟩ ↦ ⟨D, ⟨hne, hdir⟩, s, hs, helb, hxs⟩⟩

/-- In a directed-complete poset (`[Order.IsDirectedComplete P]`), every nonempty upward-directed
set has a canonical least upper bound `Order.directedSup`, so `scottConvergence P n x` holds iff
there exists a nonempty upward-directed `D ⊆ eventualLowerBounds n` with
`x ≤ Order.directedSup D hne hdir`. -/
theorem scottConvergence_dcpo_iff [Order.IsDirectedComplete P] {n : Net P} {x : P} :
    scottConvergence P n x ↔
      ∃ (D : Set P) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
        D ⊆ eventualLowerBounds n ∧ x ≤ Order.directedSup D hne hdir := by
  rw [scottConvergence_iff]
  constructor
  · rintro ⟨D, hne, hdir, s, hs, helb, hxs⟩
    have heq : s = Order.directedSup D hne hdir :=
      hs.unique (Order.isLUB_directedSup hne hdir)
    exact ⟨D, hne, hdir, helb, heq ▸ hxs⟩
  · rintro ⟨D, hne, hdir, helb, hxs⟩
    exact ⟨D, hne, hdir, Order.directedSup D hne hdir,
      Order.isLUB_directedSup hne hdir, helb, hxs⟩

/-- Every `scottConvergence`-induced open set contains all Scott-open sets:
`mTopology (directedSets P) ≤ Topology.scott P univ`, so every $\mathcal{S}$-convergent net
converges in the Scott topology. -/
theorem scottConvergence_imp_topConvergence_scott {n : Net P} {x : P}
    (h : scottConvergence P n x) :
    topConvergence (Topology.scott P univ) n x := by
  intro U hU hxU
  have hUm : U ∈ mSigma (directedSets P) := mem_mSigma_directedSets_iff_isOpen_scott.mpr hU
  exact (mSigma_subset_isOpen_mTopology hUm) n x h hxU

/-- On a continuous poset (`[Order.IsContinuousPreorder P]`), `scottConvergence P` coincides with
topological convergence for the Scott topology `Topology.scott P Set.univ`. -/
theorem scottConvergence_iff_topConvergence_scott_of_isContinuousPreorder
    [Order.IsContinuousPreorder P] {n : Net P} {x : P} :
    scottConvergence P n x ↔ topConvergence (Topology.scott P univ) n x := by
  refine ⟨scottConvergence_imp_topConvergence_scott, fun htop ↦ ?_⟩
  have hcont : IsMContinuous (directedSets P) :=
    isMContinuous_directedSets_iff_isContinuousPreorder.mpr ‹_›
  rw [scottConvergence_def, mConvergence_iff_mWayBelowSet_subset_eventualLowerBounds hcont,
    mWayBelowSet_directedSets_eq]
  intro z hzx
  rw [mem_eventualLowerBounds_iff]
  have hopen : IsOpen[Topology.scott P univ] (Order.wayBelowIoi z) := by
    let _ : TopologicalSpace P := Topology.scott P univ
    have _ : Topology.IsScott P univ := ⟨rfl⟩
    exact Topology.IsScott.isOpen_wayBelowIoi z
  exact (htop (Order.wayBelowIoi z) hopen hzx).mono fun _ hy ↦ hy.le_of_preorder

/-- On a continuous poset (`[Order.IsContinuousPreorder P]`), the topology induced by
`scottConvergence P` is equal to `Topology.scott P Set.univ`. -/
theorem mTopology_directedSets_eq_scott [Order.IsContinuousPreorder P] :
    mTopology (directedSets P) = Topology.scott P univ := by
  have heq : scottConvergence P = topConvergence (Topology.scott P univ) := by
    funext n x
    exact propext scottConvergence_iff_topConvergence_scott_of_isContinuousPreorder
  rw [mTopology_def, ← scottConvergence_def, heq, inducedTopology_topConvergence]

/-- **Converse of the Poset Scott Convergence Theorem** (Zhao--Zhao): if `scottConvergence P` on a
poset `P` is topological, then `P` is a continuous poset (`Order.IsContinuousPreorder P`). -/
theorem isContinuousPreorder_of_isTopologicalConvergence_scottConvergence
    (htop : IsTopologicalConvergence (scottConvergence P)) :
    Order.IsContinuousPreorder P := by
  obtain ⟨τ, hτ⟩ := htop
  rw [← isMContinuous_directedSets_iff_isContinuousPreorder,
    isMContinuous_iff_exists_subset_mWayBelowSet (containsSingletons_directedSets P)]
  intro y
  let 𝒰 : Type u := {U : Set P // IsOpen[τ] U ∧ y ∈ U}
  let J : Type u :=
    {D : Set P // (D.Nonempty ∧ DirectedOn (· ≤ ·) D) ∧ ∃ s : P, IsLUB D s ∧ y ≤ s}
  let j₀ : J := ⟨{y}, ⟨singleton_nonempty y, directedOn_singleton y⟩, y, isLUB_singleton, le_rfl⟩
  let I : Type u := {p : 𝒰 × J × P // p.2.2 ∈ p.2.1.1 ∧ p.2.2 ∈ p.1.1}
  let preI : Preorder I :=
    Preorder.lift fun p : I ↦ OrderDual.toDual p.1.1.1
  have hneI : Nonempty I :=
    ⟨⟨(⟨univ, τ.isOpen_univ, mem_univ y⟩, j₀, y), mem_singleton y, mem_univ y⟩⟩
  have hdirI : @IsDirected I preI.le := by
    refine ⟨fun p q ↦ ?_⟩
    let U : 𝒰 := ⟨p.1.1.1 ∩ q.1.1.1,
      τ.isOpen_inter _ _ p.1.1.2.1 q.1.1.2.1, ⟨p.1.1.2.2, q.1.1.2.2⟩⟩
    exact ⟨⟨(U, j₀, y), mem_singleton y, ⟨p.1.1.2.2, q.1.1.2.2⟩⟩,
      inter_subset_left, inter_subset_right⟩
  let N : Net P :=
    { Index := I
      preorder := preI
      nonempty := hneI
      directed := hdirI
      toFun := fun p ↦ p.1.2.2 }
  have hNτ : topConvergence τ N y := by
    intro V hV hyV
    let p₀ : I := ⟨(⟨V, hV, hyV⟩, j₀, y), mem_singleton y, hyV⟩
    exact ⟨p₀, fun q hq ↦ hq q.2.2⟩
  have hNS : scottConvergence P N y := by
    rw [hτ]
    exact hNτ
  obtain ⟨D, hD, s, hs, hDelb, hys⟩ := hNS
  refine ⟨D, hD, s, hs, fun z hzD ↦ ?_, hys⟩
  rw [mem_mWayBelowSet_iff]
  intro M t hM ht hyt
  obtain ⟨p₀, hp₀⟩ := mem_eventualLowerBounds_iff.mp (hDelb hzD)
  let jM : J := ⟨M, hM, t, ht, hyt⟩
  let nM : Net P := Net.ofDirectedSet M hM.1 hM.2
  have hnM_S : scottConvergence P nM y :=
    ⟨M, hM, t, ht, subset_eventualLowerBounds_ofDirectedSet M hM.1 hM.2, hyt⟩
  have hnM_τ : topConvergence τ nM y := by
    rw [← hτ]
    exact hnM_S
  obtain ⟨⟨m, hmM⟩, hm_ev⟩ := hnM_τ p₀.1.1.1 p₀.1.1.2.1 p₀.1.1.2.2
  have hmU : m ∈ p₀.1.1.1 := hm_ev ⟨m, hmM⟩ (nM.preorder.le_refl ⟨m, hmM⟩)
  let q : I := ⟨(p₀.1.1, jM, m), hmM, hmU⟩
  exact ⟨m, hmM, hp₀ q Subset.rfl⟩

/-- **Poset Scott Convergence Theorem** (Zhao--Zhao): on any poset `P`, `scottConvergence P` is a
topological net convergence relation if and only if `P` is a continuous poset
(`Order.IsContinuousPreorder P`). -/
theorem isTopologicalConvergence_scottConvergence_iff_isContinuousPreorder :
    IsTopologicalConvergence (scottConvergence P) ↔ Order.IsContinuousPreorder P := by
  refine ⟨isContinuousPreorder_of_isTopologicalConvergence_scottConvergence, fun _ ↦ ?_⟩
  refine ⟨Topology.scott P univ, ?_⟩
  funext n x
  exact propext scottConvergence_iff_topConvergence_scott_of_isContinuousPreorder

/-- **Poset Scott Convergence Theorem (Scott-Topology Form)**: on any poset `P`,
`scottConvergence P` coincides with topological convergence for `Topology.scott P Set.univ` if and
only if `P` is a continuous poset (`Order.IsContinuousPreorder P`). -/
theorem scottConvergence_eq_topConvergence_scott_iff_isContinuousPreorder :
    (∀ (n : Net P) (x : P), scottConvergence P n x ↔ topConvergence (Topology.scott P univ) n x) ↔
      Order.IsContinuousPreorder P := by
  refine ⟨fun h ↦ isContinuousPreorder_of_isTopologicalConvergence_scottConvergence ?_,
    fun _ _ _ ↦ scottConvergence_iff_topConvergence_scott_of_isContinuousPreorder⟩
  refine ⟨Topology.scott P univ, ?_⟩
  funext n x
  exact propext (h n x)

variable (P) in
/-- **DCPO Scott Convergence** ($\mathcal{S}$-convergence on a directed-complete poset `P` via
`Order.directedSup`): a net `n` $\mathcal{S}$-converges to `x` iff there exists a nonempty
upward-directed subset `D ⊆ eventualLowerBounds n` with `x ≤ Order.directedSup D hne hdir`. -/
@[expose]
def dcpoScottConvergence [Order.IsDirectedComplete P] (n : Net P) (x : P) : Prop :=
  ∃ (D : Set P) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
    D ⊆ eventualLowerBounds n ∧ x ≤ Order.directedSup D hne hdir

variable (P) in
/-- Unfolding equation for `dcpoScottConvergence`. -/
theorem dcpoScottConvergence_def [Order.IsDirectedComplete P] (n : Net P) (x : P) :
    dcpoScottConvergence P n x =
      (∃ (D : Set P) (hne : D.Nonempty) (hdir : DirectedOn (· ≤ ·) D),
        D ⊆ eventualLowerBounds n ∧ x ≤ Order.directedSup D hne hdir) :=
  rfl

/-- On any directed-complete poset, `dcpoScottConvergence P` coincides with `scottConvergence P`. -/
@[simp, grind =]
theorem dcpoScottConvergence_iff_scottConvergence [Order.IsDirectedComplete P] {n : Net P}
    {x : P} :
    dcpoScottConvergence P n x ↔ scottConvergence P n x :=
  scottConvergence_dcpo_iff.symm

/-- **Scott Convergence Theorem** (Gierz--Hofmann--Keimel--Lawson--Mislove--Scott): for any
directed-complete poset `P` (`[Order.IsDirectedComplete P]`), $\mathcal{S}$-convergence
(`dcpoScottConvergence P`) coincides with topological net convergence for the Scott topology
`Topology.scott P Set.univ` if and only if `P` is a continuous domain
(`Order.IsContinuousPreorder P`). -/
theorem dcpoScottConvergence_eq_topConvergence_scott_iff
    [Order.IsDirectedComplete P] :
    (∀ (n : Net P) (x : P),
      dcpoScottConvergence P n x ↔ topConvergence (Topology.scott P univ) n x) ↔
      Order.IsContinuousPreorder P := by
  simp only [dcpoScottConvergence_iff_scottConvergence]
  exact scottConvergence_eq_topConvergence_scott_iff_isContinuousPreorder

end PosetScott

section CompleteLatticeLimInf

/-- On a complete lattice `L`, $\mathcal{S}$-convergence `scottConvergence L n x` is equivalent to
D. S. Scott's original lim-inf inequality
$x \leq \bigsqcup_{j \in I} \bigsqcap_{i \geq j} x_i$. -/
theorem scottConvergence_completeLattice_iff_liminf {L : Type u} [CompleteLattice L]
    {n : Net L} {x : L} :
    scottConvergence L n x ↔
      x ≤ ⨆ j : n.Index, ⨅ i : {i : n.Index // n.preorder.le j i}, n.toFun i.1 := by
  rw [scottConvergence_iff]
  let d : n.Index → L := fun j ↦ ⨅ i : {i : n.Index // n.preorder.le j i}, n.toFun i.1
  constructor
  · rintro ⟨D, _, _, s, hs, helb, hxs⟩
    refine hxs.trans (hs.2 fun z hzD ↦ ?_)
    obtain ⟨j, hj⟩ := mem_eventualLowerBounds_iff.mp (helb hzD)
    have hzd : z ≤ d j := le_iInf fun i ↦ hj i.1 i.2
    exact hzd.trans (le_iSup d j)
  · intro hle
    have hne : (range d).Nonempty := by
      obtain ⟨j₀⟩ := n.nonempty
      exact ⟨d j₀, j₀, rfl⟩
    have hdir : DirectedOn (· ≤ ·) (range d) := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      let _ := n.preorder
      let _ := n.directed
      obtain ⟨j, hj₁, hj₂⟩ := directed_of (· ≤ ·) j₁ j₂
      refine ⟨d j, ⟨j, rfl⟩, ?_, ?_⟩
      · exact le_iInf fun i ↦
          iInf_le (fun k : {k : n.Index // n.preorder.le j₁ k} ↦ n.toFun k.1)
            ⟨i.1, hj₁.trans i.2⟩
      · exact le_iInf fun i ↦
          iInf_le (fun k : {k : n.Index // n.preorder.le j₂ k} ↦ n.toFun k.1)
            ⟨i.1, hj₂.trans i.2⟩
    have helb : range d ⊆ eventualLowerBounds n := by
      rintro _ ⟨j, rfl⟩
      rw [mem_eventualLowerBounds_iff, Net.eventually_iff]
      exact ⟨j, fun i hij ↦
        iInf_le (fun k : {k : n.Index // n.preorder.le j k} ↦ n.toFun k.1) ⟨i, hij⟩⟩
    refine ⟨range d, hne, hdir, sSup (range d), isLUB_sSup (range d), helb, ?_⟩
    rwa [sSup_range]

end CompleteLatticeLimInf

end DirectedSetsAndScottConvergence

end Papers.arxiv_1710_03115
