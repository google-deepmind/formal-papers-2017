module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Daniel Král', and
   Blair D. Sullivan, "Walk entropy and walk-regularity", arXiv:1708.09700 (v1),
   https://arxiv.org/abs/1708.09700. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SpectralGraph.WalkEntropy

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Topology.Compactness.CountablyCompact

/-!
# Temperatures Classifying Walk-Regularity

This module formalizes Section 3, the infinite-temperature classification statement from the
Abstract and Section 1, and the Section 4 open-conjecture characterizations of Kyle Kloster,
Daniel Král', and Blair D. Sullivan, *"Walk entropy and walk-regularity"*, `arXiv:1708.09700v1`:

1. **Closedness and spectral asymptotic separation**: for any finite simple graph `G`, the set of
   nonnegative inverse temperatures maximizing `G.walkEntropy` is closed, and if `G` is not
   walk-regular then scaling by `exp (-β * θ₀)` at the largest differing eigenvalue `θ₀` shows
   that there exist distinct vertices `u ≠ v` and `β₀ > 0` with
   `G.subgraphCentrality β u ≠ G.subgraphCentrality β v` for all `β ≥ β₀` (without requiring
   `θ₀ > 0` or connectedness).
2. **Finitely many entropy-maximizing temperatures**: if `G` is not walk-regular, only finitely
   many `β ≥ 0` (and hence only finitely many `β > 0`) satisfy
   `G.walkEntropy β = Real.log (Fintype.card V)`.
3. **Countable exceptional set and classifying temperatures**: the set
   `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps` of positive temperatures `β > 0` at
   which some finite non-walk-regular graph attains maximum walk entropy is countable, so its
   complement in `(0, ∞)` is uncountable (hence infinite and nonempty) and every `β₀` in that
   complement classifies walk-regularity across all nonempty finite simple graphs.
4. **Open-conjecture equivalences**: characterizations of
   `SimpleGraph.EstradaWalkEntropyAtOneConjecture`,
   `SimpleGraph.WalkEntropyRationalTempConjecture`, and
   `SimpleGraph.WalkEntropyMaxRootsConjecture` in terms of
   `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps` and unconditional finiteness of the
   maximizing root set.

## Main declarations

- **Closedness and spectral asymptotics**:
  `Papers.arxiv_1708_09700.isClosed_nonneg_walkEntropy_eq_log_card`,
  `Papers.arxiv_1708_09700.tendsto_exp_neg_mul_subgraphCentrality_sub_atTop`,
  `Papers.arxiv_1708_09700.tendsto_subgraphCentrality_sub_atTop_of_pos`,
  `Papers.arxiv_1708_09700.exists_ne_subgraphCentrality_eventually_ne_atTop`.
- **Finiteness of entropy-maximizing temperatures**:
  `Papers.arxiv_1708_09700.finite_nonneg_walkEntropy_eq_log_card`,
  `Papers.arxiv_1708_09700.finite_pos_walkEntropy_eq_log_card`.
- **Exceptional set and classifying temperatures**:
  `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`,
  `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps_def`,
  `Papers.arxiv_1708_09700.mem_nonWalkRegularMaxEntropyTemps_iff`,
  `Papers.arxiv_1708_09700.mem_nonWalkRegularMaxEntropyTemps_iff_exists_graph`,
  `Papers.arxiv_1708_09700.countable_nonWalkRegularMaxEntropyTemps`,
  `Papers.arxiv_1708_09700.forall_isWalkRegular_iff_walkEntropy_eq_iff_notMem`,
  `Papers.arxiv_1708_09700.setOf_pos_forall_isWalkRegular_iff_walkEntropy_eq`,
  `Papers.arxiv_1708_09700.exists_pos_forall_isWalkRegular_iff_walkEntropy_eq`,
  `Papers.arxiv_1708_09700.not_countable_pos_forall_isWalkRegular_iff_walkEntropy_eq`,
  `Papers.arxiv_1708_09700.infinite_pos_forall_isWalkRegular_iff_walkEntropy_eq`.
- **Conjecture characterizations**:
  `Papers.arxiv_1708_09700.estradaWalkEntropyAtOneConjecture_iff_one_notMem`,
  `Papers.arxiv_1708_09700.walkEntropyRationalTempConjecture_iff_forall_rat_notMem`,
  `Papers.arxiv_1708_09700.walkEntropyMaxRootsConjecture_iff_ncard_le`.

## Source correspondence

- Section 3 (lines 357–375): `isClosed_nonneg_walkEntropy_eq_log_card`,
  `tendsto_exp_neg_mul_subgraphCentrality_sub_atTop`,
  `tendsto_subgraphCentrality_sub_atTop_of_pos`,
  `exists_ne_subgraphCentrality_eventually_ne_atTop`.
- Theorem 3 (lines 348–379): `finite_nonneg_walkEntropy_eq_log_card`,
  `finite_pos_walkEntropy_eq_log_card`.
- Corollary 4 and Abstract / Section 1 (lines 56–57, 123–124, 383–395):
  `nonWalkRegularMaxEntropyTemps`, `countable_nonWalkRegularMaxEntropyTemps`,
  `forall_isWalkRegular_iff_walkEntropy_eq_iff_notMem`,
  `exists_pos_forall_isWalkRegular_iff_walkEntropy_eq`,
  `not_countable_pos_forall_isWalkRegular_iff_walkEntropy_eq`,
  `infinite_pos_forall_isWalkRegular_iff_walkEntropy_eq`.
- Section 4 Concluding remarks, Conjectures 4–6 (lines 397–423):
  `estradaWalkEntropyAtOneConjecture_iff_one_notMem`,
  `walkEntropyRationalTempConjecture_iff_forall_rat_notMem`,
  `walkEntropyMaxRootsConjecture_iff_ncard_le`.
-/

public section

open scoped BigOperators Topology
open SimpleGraph

namespace Papers.arxiv_1708_09700

/-! ### 1. Closedness and Spectral Asymptotic Separation -/

section Asymptotics

/-- For any finite simple graph `G`, the set of nonnegative inverse temperatures `β ≥ 0` at which
`G.walkEntropy β = Real.log (Fintype.card V)` is closed in `ℝ`. -/
theorem isClosed_nonneg_walkEntropy_eq_log_card {V : Type*} [Fintype V] (G : SimpleGraph V) :
    IsClosed {β : ℝ | 0 ≤ β ∧ G.walkEntropy β = Real.log (Fintype.card V)} :=
  isClosed_Ici.inter (isClosed_eq G.continuous_walkEntropy continuous_const)

/-- If every eigenvalue `θ > θ₀` of `G` has equal diagonal entries in `G.spectralProj θ` at `u`
and `v`, then `exp(-β * θ₀) * (G.subgraphCentrality β u - G.subgraphCentrality β v)` converges as
`β → ∞` to `G.spectralProj θ₀ u u - G.spectralProj θ₀ v v`. -/
theorem tendsto_exp_neg_mul_subgraphCentrality_sub_atTop {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {θ₀ : ℝ}
    (hmax : ∀ θ ∈ G.spectrumMultiset.toFinset, θ₀ < θ →
      G.spectralProj θ u u = G.spectralProj θ v v) :
    Filter.Tendsto
      (fun β : ℝ ↦ Real.exp (-β * θ₀) * (G.subgraphCentrality β u - G.subgraphCentrality β v))
      Filter.atTop (𝓝 (G.spectralProj θ₀ u u - G.spectralProj θ₀ v v)) := by
  let S := G.spectrumMultiset.toFinset
  have hexpand :
      (fun β : ℝ ↦ Real.exp (-β * θ₀) * (G.subgraphCentrality β u - G.subgraphCentrality β v)) =
        fun β : ℝ ↦ ∑ θ ∈ S,
          (G.spectralProj θ u u - G.spectralProj θ v v) * Real.exp (β * (θ - θ₀)) := by
    ext β
    rw [G.subgraphCentrality_eq_sum_spectralProj, G.subgraphCentrality_eq_sum_spectralProj,
      ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun θ _ ↦ ?_
    have hexp : Real.exp (-β * θ₀) * Real.exp (β * θ) = Real.exp (β * (θ - θ₀)) := by
      rw [← Real.exp_add]
      exact congrArg Real.exp (by ring)
    calc
      Real.exp (-β * θ₀) *
          (G.spectralProj θ u u * Real.exp (β * θ) - G.spectralProj θ v v * Real.exp (β * θ)) =
          (G.spectralProj θ u u - G.spectralProj θ v v) *
            (Real.exp (-β * θ₀) * Real.exp (β * θ)) := by ring
      _ = (G.spectralProj θ u u - G.spectralProj θ v v) * Real.exp (β * (θ - θ₀)) := by rw [hexp]
  rw [hexpand]
  let limTerm : ℝ → ℝ := fun θ ↦
    if θ = θ₀ then G.spectralProj θ₀ u u - G.spectralProj θ₀ v v else 0
  have hterm : ∀ θ ∈ S,
      Filter.Tendsto
        (fun β : ℝ ↦ (G.spectralProj θ u u - G.spectralProj θ v v) * Real.exp (β * (θ - θ₀)))
        Filter.atTop (𝓝 (limTerm θ)) := by
    intro θ hθ
    by_cases heq : θ = θ₀
    · subst heq
      simp only [limTerm, ↓reduceIte, sub_self, mul_zero, Real.exp_zero, mul_one]
      exact tendsto_const_nhds
    · simp only [limTerm, heq, ↓reduceIte]
      rcases lt_or_gt_of_ne heq with hlt | hgt
      · have hbot : Filter.Tendsto (fun β : ℝ ↦ β * (θ - θ₀)) Filter.atTop Filter.atBot :=
          Filter.tendsto_id.atTop_mul_const_of_neg (sub_neg.mpr hlt)
        have hzero : Filter.Tendsto (fun β : ℝ ↦ Real.exp (β * (θ - θ₀))) Filter.atTop (𝓝 0) :=
          Real.tendsto_exp_atBot.comp hbot
        simpa only [mul_zero] using hzero.const_mul (G.spectralProj θ u u - G.spectralProj θ v v)
      · have hsub : G.spectralProj θ u u - G.spectralProj θ v v = 0 :=
          sub_eq_zero.mpr (hmax θ hθ hgt)
        simp only [hsub, zero_mul]
        exact tendsto_const_nhds
  have hsum_aux : ∀ T : Finset ℝ, T ⊆ S → Filter.Tendsto
      (fun β : ℝ ↦ ∑ θ ∈ T,
        (G.spectralProj θ u u - G.spectralProj θ v v) * Real.exp (β * (θ - θ₀)))
      Filter.atTop (𝓝 (∑ θ ∈ T, limTerm θ)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert θ T hθ ih =>
      intro hTS
      simp_rw [Finset.sum_insert hθ]
      exact (hterm θ (hTS (Finset.mem_insert_self θ T))).add
        (ih (Finset.Subset.trans (Finset.subset_insert θ T) hTS))
  have hsum := hsum_aux S Finset.Subset.rfl
  have hlim_eq : ∑ θ ∈ S, limTerm θ = G.spectralProj θ₀ u u - G.spectralProj θ₀ v v := by
    simp only [limTerm, Finset.sum_ite_eq']
    split_ifs with hmem
    · rfl
    · have hnotMem : θ₀ ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
        rwa [← spectrumMultiset_def]
      simp only [G.spectralProj_eq_zero_of_notMem hnotMem, Matrix.zero_apply, sub_self]
  rwa [hlim_eq] at hsum

/-- When the largest differing eigenvalue `θ₀` satisfies `0 < θ₀` and
`G.spectralProj θ₀ v v < G.spectralProj θ₀ u u`, the subgraph centrality difference
`G.subgraphCentrality β u - G.subgraphCentrality β v` tends to `+∞` as `β → +∞`. -/
theorem tendsto_subgraphCentrality_sub_atTop_of_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {θ₀ : ℝ} (hθ₀ : 0 < θ₀)
    (hgt : G.spectralProj θ₀ v v < G.spectralProj θ₀ u u)
    (hmax : ∀ θ ∈ G.spectrumMultiset.toFinset, θ₀ < θ →
      G.spectralProj θ u u = G.spectralProj θ v v) :
    Filter.Tendsto (fun β : ℝ ↦ G.subgraphCentrality β u - G.subgraphCentrality β v)
      Filter.atTop Filter.atTop := by
  have hlim := tendsto_exp_neg_mul_subgraphCentrality_sub_atTop G hmax
  have hexp : Filter.Tendsto (fun β : ℝ ↦ Real.exp (β * θ₀)) Filter.atTop Filter.atTop :=
    Real.tendsto_exp_atTop.comp (Filter.tendsto_id.atTop_mul_const hθ₀)
  have hprod := hexp.atTop_mul_pos (sub_pos.mpr hgt) hlim
  refine hprod.congr fun β ↦ ?_
  rw [← mul_assoc, ← Real.exp_add]
  have hadd : β * θ₀ + -β * θ₀ = 0 := by ring
  rw [hadd, Real.exp_zero, one_mul]

/-- In any finite non-walk-regular simple graph `G`, there exist distinct vertices `u ≠ v` and a
threshold `β₀ > 0` such that `G.subgraphCentrality β u ≠ G.subgraphCentrality β v` for all
`β ≥ β₀`. -/
theorem exists_ne_subgraphCentrality_eventually_ne_atTop {V : Type*} [Fintype V]
    {G : SimpleGraph V} (hG : ¬ G.IsWalkRegular) :
    ∃ u v : V, u ≠ v ∧
      ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β : ℝ, β₀ ≤ β →
        G.subgraphCentrality β u ≠ G.subgraphCentrality β v := by
  classical
  rw [G.isWalkRegular_iff_spectralProj_diag_eq] at hG
  push Not at hG
  obtain ⟨θ₁, u, v, huv_proj⟩ := hG
  have huv : u ≠ v := fun heq ↦ huv_proj (by rw [heq])
  have hθ₁_mem : θ₁ ∈ G.spectrumMultiset.toFinset := by
    by_contra hnot
    have hnot' : θ₁ ∉ ((G.adjMatrix ℝ).charpoly).roots.toFinset := by
      rwa [← spectrumMultiset_def]
    rw [G.spectralProj_eq_zero_of_notMem hnot'] at huv_proj
    exact huv_proj rfl
  let D : Finset ℝ :=
    G.spectrumMultiset.toFinset.filter fun θ ↦ G.spectralProj θ u u ≠ G.spectralProj θ v v
  have hD : D.Nonempty := ⟨θ₁, Finset.mem_filter.mpr ⟨hθ₁_mem, huv_proj⟩⟩
  let θ_max : ℝ := D.max' hD
  have hθ_max_mem : θ_max ∈ D := D.max'_mem hD
  have hne_max : G.spectralProj θ_max u u - G.spectralProj θ_max v v ≠ 0 :=
    sub_ne_zero.mpr (Finset.mem_filter.mp hθ_max_mem).2
  have hmax : ∀ θ ∈ G.spectrumMultiset.toFinset, θ_max < θ →
      G.spectralProj θ u u = G.spectralProj θ v v := by
    intro θ hθ hlt
    by_contra hne
    exact not_le_of_gt hlt (D.le_max' θ (Finset.mem_filter.mpr ⟨hθ, hne⟩))
  have htend := tendsto_exp_neg_mul_subgraphCentrality_sub_atTop G hmax
  have hev : ∀ᶠ β : ℝ in Filter.atTop,
      Real.exp (-β * θ_max) * (G.subgraphCentrality β u - G.subgraphCentrality β v) ≠ 0 :=
    htend.eventually_ne hne_max
  obtain ⟨B, hB⟩ := Filter.eventually_atTop.mp hev
  refine ⟨u, v, huv, max B 1, lt_of_lt_of_le zero_lt_one (le_max_right B 1), fun β hβ ↦ ?_⟩
  have hmul_ne := hB β (le_trans (le_max_left B 1) hβ)
  exact sub_ne_zero.mp (right_ne_zero_of_mul hmul_ne)

end Asymptotics

/-! ### 2. Finitely Many Entropy-Maximizing Temperatures -/

section FiniteMaximizers

/-- If a finite simple graph `G` is not walk-regular, then the set of nonnegative inverse
temperatures `β ≥ 0` with `G.walkEntropy β = Real.log (Fintype.card V)` is finite. -/
theorem finite_nonneg_walkEntropy_eq_log_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.IsWalkRegular) :
    {β : ℝ | 0 ≤ β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.Finite := by
  have hnt : Nontrivial V := IsWalkRegular.nontrivial_of_not hG
  obtain ⟨u, v, -, β₀, -, hne⟩ := exists_ne_subgraphCentrality_eventually_ne_atTop hG
  let I : Set ℝ := {β : ℝ | 0 ≤ β ∧ G.walkEntropy β = Real.log (Fintype.card V)}
  have hsub : I ⊆ Set.Icc 0 β₀ := by
    intro β ⟨hβ_nonneg, hβ_ent⟩
    refine ⟨hβ_nonneg, ?_⟩
    by_contra hgt
    exact hne β (le_of_not_ge hgt) (((G.walkEntropy_eq_log_card_iff β).mp hβ_ent) u v)
  by_contra hinf
  obtain ⟨x₀, -, hx₀⟩ :=
    (isCompact_Icc (a := (0 : ℝ)) (b := β₀)).isCountablyCompact.exists_accPt_of_infinite hsub hinf
  exact hG (isWalkRegular_of_accPt_walkEntropy_eq_log_card ⟨x₀, hx₀⟩ fun β hβ ↦ hβ.2)

/-- If a finite simple graph `G` is not walk-regular, then only finitely many positive inverse
temperatures `β > 0` satisfy `G.walkEntropy β = Real.log (Fintype.card V)`. -/
theorem finite_pos_walkEntropy_eq_log_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : ¬ G.IsWalkRegular) :
    {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.Finite :=
  (finite_nonneg_walkEntropy_eq_log_card hG).subset fun _ h ↦ ⟨h.1.le, h.2⟩

end FiniteMaximizers

/-! ### 3. Exceptional Set and Temperatures Classifying Walk-Regularity -/

section ClassifyingTemperatures

universe u

/-- The exceptional set of positive inverse temperatures `β > 0` at which some finite
non-walk-regular simple graph attains maximum walk entropy. -/
def nonWalkRegularMaxEntropyTemps : Set ℝ :=
  {β : ℝ | 0 < β ∧ ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
    ¬ G.IsWalkRegular ∧ G.walkEntropy β = Real.log n}

/-- Definitional expansion of `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`. -/
theorem nonWalkRegularMaxEntropyTemps_def :
    nonWalkRegularMaxEntropyTemps =
      {β : ℝ | 0 < β ∧ ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
        ¬ G.IsWalkRegular ∧ G.walkEntropy β = Real.log n} := by
  rfl

/-- Membership characterization for `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`. -/
theorem mem_nonWalkRegularMaxEntropyTemps_iff {β : ℝ} :
    β ∈ nonWalkRegularMaxEntropyTemps ↔
      0 < β ∧ ∃ (n : ℕ) (_ : NeZero n) (G : SimpleGraph (Fin n)),
        ¬ G.IsWalkRegular ∧ G.walkEntropy β = Real.log n := by
  rfl

/-- Universe-polymorphic characterization of
`Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`: `β` lies in
`nonWalkRegularMaxEntropyTemps` if and only if `0 < β` and some nonempty finite non-walk-regular
simple graph in `Type u` attains walk entropy `Real.log (Fintype.card V)` at `β`. -/
theorem mem_nonWalkRegularMaxEntropyTemps_iff_exists_graph {β : ℝ} :
    β ∈ nonWalkRegularMaxEntropyTemps ↔
      0 < β ∧ ∃ (V : Type u) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V),
        ¬ G.IsWalkRegular ∧ G.walkEntropy β = Real.log (Fintype.card V) := by
  rw [mem_nonWalkRegularMaxEntropyTemps_iff]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨n, hn, G, hG, hent⟩
    let V : Type u := ULift.{u} (Fin n)
    have hne : Nonempty V := ⟨ULift.up ⟨0, NeZero.pos n⟩⟩
    let iso : G.comap Equiv.ulift ≃g G := Iso.comap Equiv.ulift G
    refine ⟨V, inferInstance, hne, G.comap Equiv.ulift,
      fun hreg ↦ hG (iso.isWalkRegular_iff.mp hreg), ?_⟩
    rw [iso.walkEntropy_eq β, hent, Fintype.card_ulift, Fintype.card_fin]
  · rintro ⟨V, hfin, hne, G, hG, hent⟩
    classical
    let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
    let iso : G ≃g G.map e.toEmbedding := Iso.map e G
    refine ⟨Fintype.card V, ⟨Fintype.card_ne_zero⟩, G.map e.toEmbedding,
      fun hreg ↦ hG (iso.isWalkRegular_iff.mpr hreg), ?_⟩
    rw [← iso.walkEntropy_eq β, hent]

/-- The exceptional set `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps` is countable. -/
theorem countable_nonWalkRegularMaxEntropyTemps : nonWalkRegularMaxEntropyTemps.Countable := by
  have hsub : nonWalkRegularMaxEntropyTemps ⊆
      ⋃ (n : ℕ) (G : SimpleGraph (Fin n)) (hG : ¬ G.IsWalkRegular),
        {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card (Fin n))} := by
    intro β hβ
    obtain ⟨hβ_pos, n, -, G, hG, hent⟩ := mem_nonWalkRegularMaxEntropyTemps_iff.mp hβ
    exact Set.mem_iUnion.mpr ⟨n, Set.mem_iUnion.mpr ⟨G, Set.mem_iUnion.mpr
      ⟨hG, hβ_pos, by simpa only [Fintype.card_fin] using hent⟩⟩⟩
  refine Set.Countable.mono hsub (Set.countable_iUnion fun n ↦ ?_)
  have hfinG : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  refine Set.countable_iUnion fun G ↦ Set.countable_iUnion fun hG ↦ ?_
  exact (finite_pos_walkEntropy_eq_log_card hG).countable

/-- A positive inverse temperature `β₀ > 0` classifies walk-regularity across all nonempty finite
simple graphs in `Type u` if and only if
`β₀ ∉ Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`. -/
theorem forall_isWalkRegular_iff_walkEntropy_eq_iff_notMem {β₀ : ℝ} (hβ₀ : 0 < β₀) :
    (∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsWalkRegular ↔ G.walkEntropy β₀ = Real.log (Fintype.card V)) ↔
        β₀ ∉ nonWalkRegularMaxEntropyTemps := by
  rw [mem_nonWalkRegularMaxEntropyTemps_iff_exists_graph.{u}]
  refine ⟨fun hall ⟨_, V, hfin, hne, G, hnotreg, hent⟩ ↦ hnotreg ((hall G).mpr hent),
    fun hnotMem V hfin hne G ↦ ⟨fun hreg ↦ hreg.walkEntropy_eq_log_card β₀, fun hent ↦ ?_⟩⟩
  by_contra hnotreg
  exact hnotMem ⟨hβ₀, V, hfin, hne, G, hnotreg, hent⟩

/-- The set of positive inverse temperatures classifying walk-regularity across `Type u` equals
`Set.Ioi 0 \ Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`. -/
theorem setOf_pos_forall_isWalkRegular_iff_walkEntropy_eq :
    {β₀ : ℝ | 0 < β₀ ∧ ∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsWalkRegular ↔ G.walkEntropy β₀ = Real.log (Fintype.card V)} =
        Set.Ioi 0 \ nonWalkRegularMaxEntropyTemps := by
  ext β₀
  exact and_congr_right fun hβ₀ ↦ forall_isWalkRegular_iff_walkEntropy_eq_iff_notMem.{u} hβ₀

/-- The set of positive inverse temperatures `β₀ > 0` classifying walk-regularity across all
nonempty finite simple graphs in `Type u` is uncountable. -/
theorem not_countable_pos_forall_isWalkRegular_iff_walkEntropy_eq :
    ¬ {β₀ : ℝ | 0 < β₀ ∧ ∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsWalkRegular ↔ G.walkEntropy β₀ = Real.log (Fintype.card V)}.Countable := by
  rw [setOf_pos_forall_isWalkRegular_iff_walkEntropy_eq.{u}]
  intro hcnt
  have hunion : ((Set.Ioi 0 \ nonWalkRegularMaxEntropyTemps) ∪
      nonWalkRegularMaxEntropyTemps).Countable :=
    hcnt.union countable_nonWalkRegularMaxEntropyTemps
  have hIoo : (Set.Ioo (0 : ℝ) 1).Countable :=
    hunion.mono fun x hx ↦ by
      by_cases hxX : x ∈ nonWalkRegularMaxEntropyTemps
      · exact Or.inr hxX
      · exact Or.inl ⟨hx.1, hxX⟩
  have hle : (1 : ℝ) ≤ 0 := Cardinal.Real.Ioo_countable_iff.mp hIoo
  linarith

/-- There exist infinitely many positive inverse temperatures `β₀ > 0` such that every nonempty
finite simple graph `G` in `Type u` is walk-regular if and only if
`G.walkEntropy β₀ = Real.log (Fintype.card V)`. -/
theorem infinite_pos_forall_isWalkRegular_iff_walkEntropy_eq :
    {β₀ : ℝ | 0 < β₀ ∧ ∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsWalkRegular ↔ G.walkEntropy β₀ = Real.log (Fintype.card V)}.Infinite :=
  fun hfin ↦ not_countable_pos_forall_isWalkRegular_iff_walkEntropy_eq.{u} hfin.countable

/-- There exists a positive inverse temperature `β₀ > 0` such that every nonempty finite simple
graph `G` in `Type u` is walk-regular if and only if
`G.walkEntropy β₀ = Real.log (Fintype.card V)`. -/
theorem exists_pos_forall_isWalkRegular_iff_walkEntropy_eq :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ ⦃V : Type u⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V),
      G.IsWalkRegular ↔ G.walkEntropy β₀ = Real.log (Fintype.card V) :=
  (infinite_pos_forall_isWalkRegular_iff_walkEntropy_eq.{u}).nonempty

end ClassifyingTemperatures

/-! ### 4. Open Conjecture Equivalences -/

section OpenConjectures

/-- Estrada's unit-temperature walk-entropy conjecture holds if and only if `1` does not belong to
`Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`. -/
theorem estradaWalkEntropyAtOneConjecture_iff_one_notMem :
    EstradaWalkEntropyAtOneConjecture ↔ (1 : ℝ) ∉ nonWalkRegularMaxEntropyTemps :=
  estradaWalkEntropyAtOneConjecture_def.trans
    (forall_isWalkRegular_iff_walkEntropy_eq_iff_notMem one_pos)

/-- The rational-temperature walk-entropy conjecture holds if and only if no positive rational
temperature `q > 0` belongs to `Papers.arxiv_1708_09700.nonWalkRegularMaxEntropyTemps`. -/
theorem walkEntropyRationalTempConjecture_iff_forall_rat_notMem :
    WalkEntropyRationalTempConjecture ↔
      ∀ q : ℚ, 0 < q → (q : ℝ) ∉ nonWalkRegularMaxEntropyTemps := by
  rw [walkEntropyRationalTempConjecture_iff_fin]
  refine ⟨fun h q hq hmem ↦ ?_, fun h n _ G ↦ ?_⟩
  · obtain ⟨-, n, hn, G, hnotreg, hent⟩ := mem_nonWalkRegularMaxEntropyTemps_iff.mp hmem
    exact hnotreg ((h n G).mpr ⟨q, hq, hent⟩)
  · refine ⟨fun hreg ↦ ⟨1, one_pos, ?_⟩, ?_⟩
    · simpa only [Rat.cast_one, Fintype.card_fin] using hreg.walkEntropy_eq_log_card 1
    · rintro ⟨q, hq, hent⟩
      by_contra hnotreg
      exact h q hq (mem_nonWalkRegularMaxEntropyTemps_iff.mpr
        ⟨Rat.cast_pos.mpr hq, n, inferInstance, G, hnotreg, hent⟩)

/-- Because the set of positive entropy-maximizing inverse temperatures of any finite
non-walk-regular simple graph is unconditionally finite, `SimpleGraph.WalkEntropyMaxRootsConjecture`
is equivalent to the `Set.ncard` upper bound `Fintype.card V - 1` alone. -/
theorem walkEntropyMaxRootsConjecture_iff_ncard_le :
    WalkEntropyMaxRootsConjecture ↔
      ∀ ⦃V : Type⦄ [Fintype V] [Nonempty V] (G : SimpleGraph V), ¬ G.IsWalkRegular →
        {β : ℝ | 0 < β ∧ G.walkEntropy β = Real.log (Fintype.card V)}.ncard ≤
          Fintype.card V - 1 := by
  rw [walkEntropyMaxRootsConjecture_def]
  exact ⟨fun h _ _ _ G hG ↦ (h G hG).2,
    fun h _ _ _ G hG ↦ ⟨finite_pos_walkEntropy_eq_log_card hG, h G hG⟩⟩

end OpenConjectures

end Papers.arxiv_1708_09700
