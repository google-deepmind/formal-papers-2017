module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ugo Bindini, "Marginals with finite repulsive cost", arXiv:1702.06301v5 (2017-02-21; Can. J. Math.
72 (2020), 373-391, DOI 10.4153/S0008414X18000664), https://arxiv.org/abs/1702.06301v5. Original
paper copyright (c) 2017 Ugo Bindini, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
README.md. -/

public import Papers.arxiv_1702_06301.Basic
public import Papers.arxiv_1702_06301.HyperplanePartition
public import TauCeti.MeasureTheory.Measure.AtomlessStandardBorel.Transport

import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Repulsive Multi-Marginal Optimal Transport for Non-Atomic Marginals

This module formalizes Section 4 ("Non-atomic marginals") of Ugo Bindini, *Marginals with finite
repulsive cost* (`arXiv:1702.06301v5`). When the marginal measure on $\mathbb{R}^d$ ($d \ge 1$) is
finite and atomless, a Monge-type transport plan of finite repulsive cost (and its symmetrization)
is constructed by slicing $\mathbb{R}^d$ along $2N - 1$ parallel null hyperplanes into $2N$ slabs
of equal mass and gluing measure-preserving maps shifting each slab two steps modulo $2N$.

## Main declarations

* `Papers.arxiv_1702_06301.mongePlan`: the Monge pushforward plan
  `(x ↦ (x, φ x, ..., φ^[N - 1] x))_# σ` on `Fin N → EuclideanSpace ℝ (Fin d)` induced by a
  self-map `φ`, together with its mass, marginal, off-diagonal nullity, and repulsive cost bounds.
* `Papers.arxiv_1702_06301.exists_measurePreserving_orbit_dist_ge`: existence of a
  `σ`-measure-preserving map `φ : ℝ^d → ℝ^d` and `γ > 0` with `dist (φ^[a.1] x) (φ^[b.1] x) ≥ γ`
  for all `x` and all distinct `a, b : Fin N` (`2 ≤ N`).
* `Papers.arxiv_1702_06301.exists_monge_plan_of_isAtomless`: existence of a Monge transport plan
  with marginals `σ` supported outside an `α`-diagonal neighborhood for any finite atomless `σ`.
* `Papers.arxiv_1702_06301.exists_symmetric_plan_of_isAtomless`: existence of a symmetric finite
  transport plan `P` with marginals `σ` and finite repulsive cost for any finite atomless `σ`.
* `Papers.arxiv_1702_06301.exists_symmetric_prob_plan_of_isAtomless` and
  `Papers.arxiv_1702_06301.symMultiTransportCost_lt_top_of_isAtomless`: existence of a symmetric
  transport plan of finite repulsive cost and finiteness of `symMultiTransportCost` for every
  atomless Borel probability measure on `ℝ^d`.

## Source correspondence

`arXiv:1702.06301v5`, Section 4 ("Non-atomic marginals"):
* Equal-mass $2N$-slab partition and shift map $\phi$:
  `exists_measurePreserving_orbit_dist_ge`.
* Monge transport plan $P = (x, \phi(x), \dotsc, \phi^{N-1}(x))_{\#} \rho$ and finite repulsive
  cost: `mongePlan`, `exists_monge_plan_of_isAtomless`,
  `exists_symmetric_plan_of_isAtomless`, `exists_symmetric_prob_plan_of_isAtomless`,
  `symMultiTransportCost_lt_top_of_isAtomless`.
-/

@[expose] public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_1702_06301

/-! ### Monge orbit plans -/

/-- The Monge-type pushforward measure on `Fin N → EuclideanSpace ℝ (Fin d)` induced by the orbit
map `x ↦ (x, φ x, ..., φ^[N - 1] x)` of a self-map `φ` under `σ`. -/
def mongePlan (N d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) :
    Measure (Fin N → EuclideanSpace ℝ (Fin d)) :=
  σ.map (fun x (i : Fin N) ↦ φ^[i.1] x)

theorem mongePlan_def (N d : ℕ) (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) :
    mongePlan N d φ σ = σ.map (fun x (i : Fin N) ↦ φ^[i.1] x) :=
  rfl

private lemma measurable_orbit {α : Type*} [MeasurableSpace α] (N : ℕ)
    {φ : α → α} (hφ : Measurable φ) :
    Measurable (fun x (i : Fin N) ↦ φ^[i.1] x) :=
  measurable_pi_iff.mpr fun i ↦ hφ.iterate i.1

/-- Pushing forward along the orbit map preserves total mass when `φ` is measurable. -/
@[simp, grind =]
theorem mongePlan_univ {N d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hφ : Measurable φ) (σ : Measure (EuclideanSpace ℝ (Fin d))) :
    mongePlan N d φ σ Set.univ = σ Set.univ := by
  rw [mongePlan_def,
    Measure.map_apply (measurable_orbit N hφ) MeasurableSet.univ, Set.preimage_univ]

/-- Every one-coordinate marginal of `mongePlan N d φ σ` equals `σ` whenever `φ` preserves `σ`. -/
theorem map_eval_mongePlan {N d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {σ : Measure (EuclideanSpace ℝ (Fin d))} (hφ : MeasurePreserving φ σ σ) (i : Fin N) :
    (mongePlan N d φ σ).map (Function.eval i) = σ := by
  rw [mongePlan_def, Measure.map_map (measurable_pi_apply i) (measurable_orbit N hφ.measurable)]
  exact (hφ.iterate i.1).map_eq

/-- If distinct orbit coordinates of `φ` remain uniformly at distance at least `γ` everywhere, then
`mongePlan N d φ σ` assigns zero mass to `offDiagonalRegion N d γ`. -/
theorem mongePlan_offDiagonalRegion_eq_zero {N d : ℕ}
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ) {γ : ℝ}
    (hsep : ∀ (x : EuclideanSpace ℝ (Fin d)) (a b : Fin N), a ≠ b →
      γ ≤ dist (φ^[a.1] x) (φ^[b.1] x))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) :
    mongePlan N d φ σ (offDiagonalRegion N d γ) = 0 := by
  rw [mongePlan_def,
    Measure.map_apply (measurable_orbit N hφ) (measurableSet_offDiagonalRegion N d γ)]
  have hpre :
      (fun x (i : Fin N) ↦ φ^[i.1] x) ⁻¹' offDiagonalRegion N d γ = ∅ := by
    ext x
    simp only [mem_preimage, mem_offDiagonalRegion_iff, mem_empty_iff_false, iff_false, not_exists,
      not_and, not_lt]
    exact hsep x
  rw [hpre, measure_empty]

/-- If distinct orbit coordinates of `φ` stay at distance at least `γ > 0`, the expected repulsive
cost under `mongePlan N d φ σ` is at most `N.choose 2 * (ENNReal.ofReal (ω γ))⁻¹ * σ Set.univ`. -/
theorem lintegral_repulsiveCost_mongePlan_le {N d : ℕ} {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω)
    {φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hφ : Measurable φ) {γ : ℝ}
    (hγ : 0 < γ)
    (hsep : ∀ (x : EuclideanSpace ℝ (Fin d)) (a b : Fin N), a ≠ b →
      γ ≤ dist (φ^[a.1] x) (φ^[b.1] x))
    (σ : Measure (EuclideanSpace ℝ (Fin d))) :
    ∫⁻ x, repulsiveCost ω x ∂mongePlan N d φ σ ≤
      (N.choose 2 : ℝ≥0∞) * (ENNReal.ofReal (ω γ))⁻¹ * σ Set.univ := by
  rw [mongePlan_def,
    lintegral_map (measurable_repulsiveCost hω) (measurable_orbit N hφ)]
  calc
    ∫⁻ x, repulsiveCost ω (fun i : Fin N ↦ φ^[i.1] x) ∂σ
        ≤ ∫⁻ _, (N.choose 2 : ℝ≥0∞) * (ENNReal.ofReal (ω γ))⁻¹ ∂σ :=
          lintegral_mono fun x ↦ repulsiveCost_le_of_forall_dist_ge hω hγ (hsep x)
    _ = (N.choose 2 : ℝ≥0∞) * (ENNReal.ofReal (ω γ))⁻¹ * σ Set.univ :=
          lintegral_const _

/-! ### Equal-mass hyperplane slabs and Monge shift map -/

private lemma measurableSet_halfspace {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin d) | inner ℝ x y ≤ t} :=
  (isClosed_le (Continuous.inner continuous_id continuous_const) continuous_const).measurableSet

private lemma tendsto_halfspace_measureReal {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (u : ℕ → ℝ) (S : Set (EuclideanSpace ℝ (Fin d)))
    (hS : MeasurableSet S)
    (h_ae : ∀ᵐ x ∂σ, Tendsto
      (fun n ↦ ({z : EuclideanSpace ℝ (Fin d) | inner ℝ z y ≤ u n}).indicator
        (1 : EuclideanSpace ℝ (Fin d) → ℝ) x)
      atTop (𝓝 (S.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ) x))) :
    Tendsto (fun n ↦ σ.real {z | inner ℝ z y ≤ u n}) atTop (𝓝 (σ.real S)) := by
  have hint := MeasureTheory.tendsto_integral_of_dominated_convergence
    (fun _ : EuclideanSpace ℝ (Fin d) ↦ (1 : ℝ))
    (fun n ↦ aestronglyMeasurable_const.indicator (measurableSet_halfspace y (u n)))
    (integrable_const (1 : ℝ))
    (fun n ↦ Eventually.of_forall fun x ↦ by
      by_cases hx : x ∈ {z : EuclideanSpace ℝ (Fin d) | inner ℝ z y ≤ u n}
      · simp only [hx, indicator_of_mem]
        exact norm_one.le
      · simp only [hx, not_false_eq_true, indicator_of_notMem, norm_zero, zero_le_one])
    h_ae
  rw [MeasureTheory.integral_indicator_one hS] at hint
  exact hint.congr fun n ↦
    MeasureTheory.integral_indicator_one (measurableSet_halfspace y (u n))

private lemma continuous_halfspace_measureReal {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (hy_null : ∀ t : ℝ, σ {x | inner ℝ x y = t} = 0) :
    Continuous (fun t : ℝ ↦ σ.real {x | inner ℝ x y ≤ t}) := by
  rw [continuous_iff_seqContinuous]
  intro u t hu
  let Space := EuclideanSpace ℝ (Fin d)
  let H : ℝ → Set Space := fun s ↦ {x | inner ℝ x y ≤ s}
  refine tendsto_halfspace_measureReal σ y u (H t) (measurableSet_halfspace y t) ?_
  have hnull : {x : Space | inner ℝ x y ≠ t} ∈ ae σ := by
    rw [mem_ae_iff]
    have hcompl : ({x : Space | inner ℝ x y ≠ t})ᶜ = {x : Space | inner ℝ x y = t} := by
      ext; simp
    rw [hcompl]
    exact hy_null t
  filter_upwards [hnull] with x hx
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hxt : (H t).indicator (1 : Space → ℝ) x = 1 := by simp [H, hlt.le]
    rw [hxt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually (lt_mem_nhds hlt)] with n hn
    simp [hn.le]
  · have hxt : (H t).indicator (1 : Space → ℝ) x = 0 := by simp [H, not_le.mpr hgt]
    rw [hxt]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hu.eventually (gt_mem_nhds hgt)] with n hn
    simp [not_le.mpr hn]

private lemma exists_halfspace_measureReal_eq {d : ℕ}
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ]
    (y : EuclideanSpace ℝ (Fin d)) (hy_null : ∀ t : ℝ, σ {x | inner ℝ x y = t} = 0)
    {c : ℝ} (hc0 : 0 < c) (hctop : c < σ.real univ) :
    ∃ t : ℝ, σ.real {x | inner ℝ x y ≤ t} = c := by
  let Space := EuclideanSpace ℝ (Fin d)
  let F : ℝ → ℝ := fun t ↦ σ.real {x | inner ℝ x y ≤ t}
  have hcont : Continuous F := continuous_halfspace_measureReal σ y hy_null
  have hmono : Monotone F := fun s t hst ↦
    measureReal_mono (fun _ (hx : inner _ _ y ≤ s) ↦ hx.trans hst)
  have hlim_bot : Tendsto (fun n : ℕ ↦ F (-(n : ℝ))) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = σ.real (∅ : Set Space) := by simp
    rw [h0]
    refine tendsto_halfspace_measureReal σ y (fun n : ℕ ↦ -(n : ℝ)) ∅ MeasurableSet.empty ?_
    refine Eventually.of_forall fun x ↦ ?_
    simp only [indicator_empty]
    refine tendsto_const_nhds.congr' ?_
    have hbot : Tendsto (fun n : ℕ ↦ -(n : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_atBot.mp hbot (inner ℝ x y - 1)] with n hn
    have hlt : -(n : ℝ) < inner ℝ x y := by linarith
    simp [not_le.mpr hlt]
  have hlim_top : Tendsto (fun n : ℕ ↦ F (n : ℝ)) atTop (𝓝 (σ.real univ)) := by
    refine tendsto_halfspace_measureReal σ y (fun n : ℕ ↦ (n : ℝ)) univ MeasurableSet.univ ?_
    refine Eventually.of_forall fun x ↦ ?_
    simp only [indicator_univ]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_atTop.mp tendsto_natCast_atTop_atTop (inner ℝ x y)] with n hn
    simp [hn]
  obtain ⟨na, hna⟩ := ((tendsto_order.mp hlim_bot).2 c hc0).exists
  obtain ⟨nb, hnb⟩ := ((tendsto_order.mp hlim_top).1 c hctop).exists
  have hab : -(na : ℝ) ≤ (nb : ℝ) := by
    by_contra hlt
    push Not at hlt
    linarith [hmono hlt.le, hna, hnb]
  obtain ⟨t, _, ht⟩ := intermediate_value_Icc hab hcont.continuousOn ⟨hna.le, hnb.le⟩
  exact ⟨t, ht⟩

private lemma exists_equal_mass_separated_slabs {d m : ℕ} [NeZero d] (hm : 4 ≤ m)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hσ : 0 < σ univ) :
    ∃ (E : Fin m → Set (EuclideanSpace ℝ (Fin d))) (γ : ℝ),
      0 < γ ∧
      (∀ j, MeasurableSet (E j)) ∧
      Pairwise (Disjoint on E) ∧
      (⋃ j, E j) = univ ∧
      (∀ j, σ (E j) = ENNReal.ofReal (σ.real univ / (m : ℝ))) ∧
      ∀ (i j : Fin m), i.1 + 1 < j.1 → ∀ x ∈ E i, ∀ z ∈ E j, γ ≤ dist x z := by
  let Space := EuclideanSpace ℝ (Fin d)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_real_pos : 0 < σ.real univ := ENNReal.toReal_pos hσ.ne' (measure_ne_top σ univ)
  let mass : ℝ := σ.real univ / (m : ℝ)
  have hmass_pos : 0 < mass := div_pos hσ_real_pos hm_pos
  obtain ⟨y, hy_ne, hy_null⟩ := exists_dir_forall_hyperplane_measure_eq_zero σ
  let c : Fin (m - 1) → ℝ := fun r ↦ ((r.1 + 1 : ℕ) : ℝ) * mass
  have hc_pos : ∀ r : Fin (m - 1), 0 < c r := fun r ↦
    mul_pos (Nat.cast_pos.mpr (by omega)) hmass_pos
  have hc_lt : ∀ r : Fin (m - 1), c r < σ.real univ := fun r ↦ by
    have hlt_m : ((r.1 + 1 : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast (show r.1 + 1 < m by omega)
    calc
      ((r.1 + 1 : ℕ) : ℝ) * (σ.real univ / (m : ℝ))
          = (((r.1 + 1 : ℕ) : ℝ) / (m : ℝ)) * σ.real univ := by ring
      _ < 1 * σ.real univ :=
          mul_lt_mul_of_pos_right ((div_lt_one hm_pos).mpr hlt_m) hσ_real_pos
      _ = σ.real univ := one_mul _
  have hc_mono : StrictMono c := fun r₁ r₂ hr ↦
    mul_lt_mul_of_pos_right (by exact_mod_cast (show r₁.1 + 1 < r₂.1 + 1 by omega)) hmass_pos
  choose t ht using fun r : Fin (m - 1) ↦
    exists_halfspace_measureReal_eq σ y hy_null (hc_pos r) (hc_lt r)
  have ht_mono : StrictMono t := by
    intro r₁ r₂ hr
    refine lt_of_not_ge fun hle ↦ ?_
    have h1 : σ.real {x : Space | inner ℝ x y ≤ t r₂} ≤ σ.real {x : Space | inner ℝ x y ≤ t r₁} :=
      measureReal_mono (fun _ (hx : inner _ _ y ≤ t r₂) ↦ hx.trans hle)
    rw [ht r₁, ht r₂] at h1
    exact (hc_mono hr).not_ge h1
  let slab : Fin m → Set Space := fun j ↦
    {x | (∀ h : 0 < j.1, t ⟨j.1 - 1, by omega⟩ < inner ℝ x y) ∧
         (∀ h : j.1 + 1 < m, inner ℝ x y ≤ t ⟨j.1, by omega⟩)}
  have hne_m2 : (Finset.univ : Finset (Fin (m - 2))).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, by omega⟩⟩
  let gap : Fin (m - 2) → ℝ := fun r ↦
    (t ⟨r.1 + 1, by omega⟩ - t ⟨r.1, by omega⟩) / ‖y‖
  let γ : ℝ := Finset.univ.inf' hne_m2 gap
  have hγ_pos : 0 < γ := by
    rw [Finset.lt_inf'_iff]
    intro r _
    refine div_pos ?_ (norm_pos_iff.mpr hy_ne)
    exact sub_pos.mpr (ht_mono (Fin.mk_lt_mk.mpr (by omega)))
  refine ⟨slab, γ, hγ_pos, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    have h1 : MeasurableSet {x : Space | ∀ h : 0 < j.1, t ⟨j.1 - 1, by omega⟩ < inner ℝ x y} := by
      by_cases hj : 0 < j.1
      · simp only [hj, forall_true_left]
        exact (isOpen_lt continuous_const
          (Continuous.inner continuous_id continuous_const)).measurableSet
      · simp [hj]
    have h2 : MeasurableSet {x : Space | ∀ h : j.1 + 1 < m, inner ℝ x y ≤ t ⟨j.1, by omega⟩} := by
      by_cases hj : j.1 + 1 < m
      · simp only [hj, forall_true_left]
        exact measurableSet_halfspace y _
      · simp [hj]
    exact h1.inter h2
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · have hi_le : inner ℝ x y ≤ t ⟨i.1, by omega⟩ := hxi.2 (by omega)
      have hj_gt : t ⟨j.1 - 1, by omega⟩ < inner ℝ x y := hxj.1 (by omega)
      have ht_le : t ⟨i.1, by omega⟩ ≤ t ⟨j.1 - 1, by omega⟩ :=
        ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
    · have hj_le : inner ℝ x y ≤ t ⟨j.1, by omega⟩ := hxj.2 (by omega)
      have hi_gt : t ⟨i.1 - 1, by omega⟩ < inner ℝ x y := hxi.1 (by omega)
      have ht_le : t ⟨j.1, by omega⟩ ≤ t ⟨i.1 - 1, by omega⟩ :=
        ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
      linarith
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    let S := Finset.univ.filter (fun r : Fin (m - 1) ↦ inner ℝ x y ≤ t r)
    by_cases hS : S.Nonempty
    · set r₀ := S.min' hS
      have hr₀_lt : r₀.1 < m - 1 := r₀.2
      refine ⟨⟨r₀.1, by omega⟩, fun h0 ↦ ?_, fun _ ↦ ?_⟩
      · have h0_pos : 0 < r₀.1 := h0
        have hlt_nat : r₀.1 - 1 < r₀.1 := by omega
        have hr' : (⟨r₀.1 - 1, by omega⟩ : Fin (m - 1)) < r₀ := Fin.mk_lt_mk.mpr hlt_nat
        have hnot : (⟨r₀.1 - 1, by omega⟩ : Fin (m - 1)) ∉ S := fun hm_mem ↦
          not_lt.mpr (S.min'_le _ hm_mem) hr'
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
        exact hnot
      · have hmem := S.min'_mem hS
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
        exact hmem
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨⟨m - 1, by omega⟩, fun _ ↦ ?_, fun hlt ↦ by dsimp at hlt; omega⟩
      have hnot : (⟨m - 2, by omega⟩ : Fin (m - 1)) ∉ S := by
        rw [hS]
        exact Finset.notMem_empty _
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      exact hnot
  · intro j
    have hreal : σ.real (slab j) = mass := by
      by_cases hj0 : j.1 = 0
      · have hslab : slab j = {x : Space | inner ℝ x y ≤ t ⟨0, by omega⟩} := by
          ext x
          simp only [slab, hj0, Set.mem_ofPred_eq, lt_self_iff_false, IsEmpty.forall_iff, true_and]
          exact ⟨fun h ↦ h (by omega), fun h _ ↦ h⟩
        rw [hslab]
        change σ.real {x : Space | inner ℝ x y ≤ t ⟨0, by omega⟩} = mass
        rw [ht ⟨0, by omega⟩]
        simp [c]
      · by_cases hjtop : j.1 + 1 < m
        · let A := {x : Space | inner ℝ x y ≤ t ⟨j.1, by omega⟩}
          let B := {x : Space | inner ℝ x y ≤ t ⟨j.1 - 1, by omega⟩}
          have hslab : slab j = A \ B := by
            ext x
            simp only [slab, A, B, Set.mem_ofPred_eq, Set.mem_sdiff, not_le]
            exact ⟨fun h ↦ ⟨h.2 hjtop, h.1 (by omega)⟩, fun h ↦ ⟨fun _ ↦ h.2, fun _ ↦ h.1⟩⟩
          have hBA : B ⊆ A := fun x (hx : inner ℝ x y ≤ _) ↦
            hx.trans (ht_mono.monotone (Fin.mk_le_mk.mpr (by omega)))
          rw [hslab, measureReal_sdiff (μ := σ) hBA (measurableSet_halfspace y _)]
          change σ.real {x : Space | inner ℝ x y ≤ t ⟨j.1, by omega⟩} -
            σ.real {x : Space | inner ℝ x y ≤ t ⟨j.1 - 1, by omega⟩} = mass
          rw [ht ⟨j.1, by omega⟩, ht ⟨j.1 - 1, by omega⟩]
          have hcast : ((j.1 + 1 : ℕ) : ℝ) = ((j.1 - 1 + 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show j.1 + 1 = (j.1 - 1 + 1) + 1 by omega)
          simp only [c, hcast]
          ring
        · have hjend : j.1 = m - 1 := by omega
          let B := {x : Space | inner ℝ x y ≤ t ⟨m - 2, by omega⟩}
          have hslab : slab j = univ \ B := by
            ext x
            simp only [slab, B, hjend, Set.mem_ofPred_eq, Set.mem_sdiff, mem_univ, true_and, not_le]
            refine ⟨fun h ↦ ?_, fun h ↦ ⟨fun _ ↦ ?_, fun hlt ↦ by omega⟩⟩
            · convert h.1 (by omega) using 2
            · convert h using 2
          rw [hslab, measureReal_sdiff (μ := σ) (subset_univ B) (measurableSet_halfspace y _)]
          change σ.real univ - σ.real {x : Space | inner ℝ x y ≤ t ⟨m - 2, by omega⟩} = mass
          rw [ht ⟨m - 2, by omega⟩]
          have hcast : ((m - 2 + 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            have h1 : ((m - 2 + 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
              exact_mod_cast (show (m - 2 + 1) + 1 = m by omega)
            linarith
          simp only [c, hcast]
          have hmul : ((m : ℝ) - 1) * mass = σ.real univ - mass := by
            dsimp [mass]
            field_simp [hm_pos.ne']
          linarith
    have hmass_eq : mass = σ.real univ / (m : ℝ) := rfl
    rw [← hmass_eq, ← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top σ (slab j))]
  · intro i j hij x hxi z hzj
    have hxi_le : inner ℝ x y ≤ t ⟨i.1, by omega⟩ := hxi.2 (by omega)
    have hzj_gt : t ⟨j.1 - 1, by omega⟩ < inner ℝ z y := hzj.1 (by omega)
    have ht_le : t ⟨i.1 + 1, by omega⟩ ≤ t ⟨j.1 - 1, by omega⟩ :=
      ht_mono.monotone (Fin.mk_le_mk.mpr (by omega))
    have hdiff : t ⟨i.1 + 1, by omega⟩ - t ⟨i.1, by omega⟩ ≤ inner ℝ (z - x) y := by
      rw [inner_sub_left]
      linarith
    have hcs : inner ℝ (z - x) y ≤ dist x z * ‖y‖ := by
      calc inner ℝ (z - x) y ≤ |inner ℝ (z - x) y| := le_abs_self _
        _ ≤ ‖z - x‖ * ‖y‖ := abs_real_inner_le_norm (z - x) y
        _ = dist z x * ‖y‖ := by rw [dist_eq_norm]
        _ = dist x z * ‖y‖ := by rw [dist_comm]
    have hγ_le : γ ≤ gap ⟨i.1, by omega⟩ := Finset.inf'_le gap (Finset.mem_univ _)
    exact hγ_le.trans ((div_le_iff₀ (norm_pos_iff.mpr hy_ne)).mpr (hdiff.trans hcs))

private lemma mod_two_mul_nonadjacent {N : ℕ} (j : Fin (2 * N)) {a b : Fin N} (hab : a ≠ b) :
    (j.1 + 2 * a.1) % (2 * N) + 1 < (j.1 + 2 * b.1) % (2 * N) ∨
      (j.1 + 2 * b.1) % (2 * N) + 1 < (j.1 + 2 * a.1) % (2 * N) := by
  have hmod : ∀ k : Fin N, (j.1 + 2 * k.1) % (2 * N) =
      if j.1 + 2 * k.1 < 2 * N then j.1 + 2 * k.1 else j.1 + 2 * k.1 - 2 * N := by
    intro k
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · rw [Nat.mod_eq_sub_mod (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
  have hab_val : a.1 ≠ b.1 := Fin.val_ne_of_ne hab
  rw [hmod a, hmod b]
  split_ifs <;> omega

private def shiftTwoEquiv (m : ℕ) (hm : 4 ≤ m) : Equiv.Perm (Fin m) where
  toFun j := ⟨(j.1 + 2) % m, Nat.mod_lt _ (by omega)⟩
  invFun j := ⟨(j.1 + (m - 2)) % m, Nat.mod_lt _ (by omega)⟩
  left_inv j := by
    ext
    dsimp
    rw [Nat.mod_add_mod]
    have heq : j.1 + 2 + (m - 2) = j.1 + m := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt j.2
  right_inv j := by
    ext
    dsimp
    rw [Nat.mod_add_mod]
    have heq : j.1 + (m - 2) + 2 = j.1 + m := by omega
    rw [heq, Nat.add_mod_right]
    exact Nat.mod_eq_of_lt j.2

private lemma shiftTwoEquiv_iterate_val (m : ℕ) (hm : 4 ≤ m) (j : Fin m) (a : ℕ) :
    (((shiftTwoEquiv m hm)^[a]) j).1 = (j.1 + 2 * a) % m := by
  induction a with
  | zero =>
      simp [Nat.mod_eq_of_lt j.2]
  | succ a ih =>
      rw [Function.iterate_succ_apply']
      change (((shiftTwoEquiv m hm)^[a] j).1 + 2) % m = (j.1 + 2 * (a + 1)) % m
      rw [ih, Nat.mod_add_mod, Nat.mul_succ, ← Nat.add_assoc]

/-- For `2 ≤ N`, `d ≥ 1`, and a nonzero finite atomless Borel measure `σ` on `ℝ^d`, there exist a
`σ`-measure-preserving map `φ : ℝ^d → ℝ^d` and a separation constant `γ > 0` such that
`dist (φ^[a.1] x) (φ^[b.1] x) ≥ γ` for every `x ∈ ℝ^d` and all distinct `a, b : Fin N`. -/
theorem exists_measurePreserving_orbit_dist_ge {N d : ℕ} [NeZero d] (hN : 2 ≤ N)
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ]
    (hσ : 0 < σ Set.univ) :
    ∃ (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ),
      0 < γ ∧ MeasurePreserving φ σ σ ∧
      ∀ (x : EuclideanSpace ℝ (Fin d)) (a b : Fin N), a ≠ b →
        γ ≤ dist (φ^[a.1] x) (φ^[b.1] x) := by
  classical
  let Space := EuclideanSpace ℝ (Fin d)
  let m := 2 * N
  have hm : 4 ≤ m := by omega
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_real_pos : 0 < σ.real univ := ENNReal.toReal_pos hσ.ne' (measure_ne_top σ univ)
  obtain ⟨E, γ, hγ_pos, hE_meas, hE_disj, hE_union, hE_mass, hE_sep⟩ :=
    exists_equal_mass_separated_slabs (m := m) hm σ hσ
  have hE_pos : ∀ j : Fin m, 0 < σ (E j) := fun j ↦ by
    rw [hE_mass j]
    exact ENNReal.ofReal_pos.mpr (div_pos hσ_real_pos hm_pos)
  have hE_ne : ∀ j : Fin m, (E j).Nonempty := fun j ↦
    nonempty_of_measure_ne_zero (hE_pos j).ne'
  let π := shiftTwoEquiv m hm
  have hex_T : ∀ j : Fin m, ∃ T : Space → Space,
      Measurable T ∧ (∀ x, T x ∈ E (π j)) ∧
      MeasurePreserving T (σ.restrict (E j)) (σ.restrict (E (π j))) := by
    intro j
    have hmass_eq : (σ.restrict (E j)) univ = (σ.restrict (E (π j))) univ := by
      rw [Measure.restrict_apply_univ, Measure.restrict_apply_univ, hE_mass j, hE_mass (π j)]
    obtain ⟨T₀, hT₀_mp⟩ := Measure.exists_measurePreserving_of_nullSingleton_of_measure_univ_eq
      (σ.restrict (E j)) (σ.restrict (E (π j))) hmass_eq
    obtain ⟨x₀, hx₀⟩ := hE_ne (π j)
    let T : Space → Space := fun x ↦ if T₀ x ∈ E (π j) then T₀ x else x₀
    have hTm : Measurable T :=
      Measurable.ite (hT₀_mp.measurable (hE_meas (π j))) hT₀_mp.measurable measurable_const
    have hTmem : ∀ x, T x ∈ E (π j) := fun x ↦ by
      dsimp [T]; split_ifs with h
      · exact h
      · exact hx₀
    have hTae : T =ᵐ[σ.restrict (E j)] T₀ := by
      have hnull : (σ.restrict (E j)) (T₀ ⁻¹' (E (π j))ᶜ) = 0 := by
        rw [← Measure.map_apply hT₀_mp.measurable (hE_meas (π j)).compl, hT₀_mp.map_eq,
          Measure.restrict_apply (hE_meas (π j)).compl, compl_inter_self, measure_empty]
      filter_upwards [compl_mem_ae_iff.mpr hnull] with x hx
      have hx' : T₀ x ∈ E (π j) := by simpa using hx
      exact ite_eq_left hx'
    exact ⟨T, hTm, hTmem, hT₀_mp.congr hTm hTae.symm⟩
  choose T hT_meas hT_mem hT_mp using hex_T
  have hex_idx : ∀ x : Space, ∃ j : Fin m, x ∈ E j := fun x ↦
    mem_iUnion.mp (hE_union ▸ mem_univ x)
  let idxOf : Space → Fin m := fun x ↦ Classical.choose (hex_idx x)
  have hmem_idxOf : ∀ x : Space, x ∈ E (idxOf x) := fun x ↦ Classical.choose_spec (hex_idx x)
  have hidxOf_eq : ∀ {x : Space} {j : Fin m}, x ∈ E j → idxOf x = j := by
    intro x j hx
    by_contra hne
    exact Set.disjoint_left.mp (hE_disj hne) (hmem_idxOf x) hx
  let φ : Space → Space := fun x ↦ T (idxOf x) x
  have hφ_meas : Measurable φ := by
    intro B hB
    have hpre : φ ⁻¹' B = ⋃ j : Fin m, (E j ∩ (T j ⁻¹' B)) := by
      ext x
      simp only [mem_preimage, mem_iUnion, mem_inter_iff, φ]
      refine ⟨fun hx ↦ ⟨idxOf x, hmem_idxOf x, hx⟩, ?_⟩
      rintro ⟨j, hxj, hxB⟩
      rwa [hidxOf_eq hxj]
    rw [hpre]
    exact MeasurableSet.iUnion fun j ↦ (hE_meas j).inter (hT_meas j hB)
  have hφ_maps : ∀ (j : Fin m) {x : Space}, x ∈ E j → φ x ∈ E (π j) := by
    intro j x hx
    dsimp [φ]
    rw [hidxOf_eq hx]
    exact hT_mem j x
  have hφ_mp : MeasurePreserving φ σ σ := by
    refine ⟨hφ_meas, ?_⟩
    ext B hB
    rw [Measure.map_apply hφ_meas hB]
    have hpart_pre : φ ⁻¹' B = ⋃ j ∈ (Finset.univ : Finset (Fin m)), (φ ⁻¹' B ∩ E j) := by
      rw [← inter_iUnion₂]
      have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin m)), E j) = univ := by
        simpa using hE_union
      rw [huniv, inter_univ]
    have hdisj_pre : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun j ↦ φ ⁻¹' B ∩ E j) := fun i _ j _ hij ↦
      (hE_disj hij).mono inter_subset_right inter_subset_right
    have hpart_B : B = ⋃ j ∈ (Finset.univ : Finset (Fin m)), (B ∩ E j) := by
      rw [← inter_iUnion₂]
      have huniv : (⋃ j ∈ (Finset.univ : Finset (Fin m)), E j) = univ := by
        simpa using hE_union
      rw [huniv, inter_univ]
    have hdisj_B : ((Finset.univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint
        (fun j ↦ B ∩ E j) := fun i _ j _ hij ↦
      (hE_disj hij).mono inter_subset_right inter_subset_right
    have hstep : ∀ j : Fin m, σ (φ ⁻¹' B ∩ E j) = σ (B ∩ E (π j)) := by
      intro j
      have heq_set : φ ⁻¹' B ∩ E j = T j ⁻¹' B ∩ E j := by
        ext x
        simp only [mem_inter_iff, mem_preimage, φ]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rwa [hidxOf_eq h2] at h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨by rwa [hidxOf_eq h2], h2⟩⟩
      rw [heq_set, ← Measure.restrict_apply (hT_meas j hB),
        ← Measure.map_apply (hT_meas j) hB, (hT_mp j).map_eq,
        Measure.restrict_apply hB]
    rw [hpart_pre, measure_biUnion_finset hdisj_pre (fun j _ ↦ (hφ_meas hB).inter (hE_meas j)),
      Finset.sum_congr rfl (fun j _ ↦ hstep j),
      Equiv.sum_comp π (fun j ↦ σ (B ∩ E j)),
      ← measure_biUnion_finset hdisj_B (fun j _ ↦ hB.inter (hE_meas j)), ← hpart_B]
  have hφ_iter : ∀ (a : ℕ) (j : Fin m) {x : Space}, x ∈ E j → φ^[a] x ∈ E ((π^[a]) j) := by
    intro a
    induction a with
    | zero =>
        intro j x hx
        simpa using hx
    | succ a ih =>
        intro j x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact hφ_maps _ (ih j hx)
  refine ⟨φ, γ, hγ_pos, hφ_mp, fun x a b hab ↦ ?_⟩
  let j := idxOf x
  have hxa : φ^[a.1] x ∈ E ((π^[a.1]) j) := hφ_iter a.1 j (hmem_idxOf x)
  have hxb : φ^[b.1] x ∈ E ((π^[b.1]) j) := hφ_iter b.1 j (hmem_idxOf x)
  have hadj := mod_two_mul_nonadjacent j hab
  rw [← shiftTwoEquiv_iterate_val m hm j a.1, ← shiftTwoEquiv_iterate_val m hm j b.1] at hadj
  rcases hadj with hlt | hgt
  · exact hE_sep _ _ hlt _ hxa _ hxb
  · rw [dist_comm]
    exact hE_sep _ _ hgt _ hxb _ hxa

/-! ### Existence of Monge and symmetric finite-cost plans for non-atomic marginals -/

/-- For `N ≥ 1`, `d ≥ 1`, and a finite atomless Borel measure `σ` on `ℝ^d`, there exist a
measurable self-map `φ : ℝ^d → ℝ^d` and a threshold `γ > 0` such that the Monge pushforward
`P = mongePlan N d φ σ` has total mass `σ Set.univ`, all one-coordinate marginals equal to `σ`, and
`P (offDiagonalRegion N d γ) = 0`. -/
theorem exists_monge_plan_of_isAtomless {N d : ℕ} [NeZero N] [NeZero d]
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ] :
    ∃ (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (γ : ℝ),
      0 < γ ∧
      Measurable φ ∧
      mongePlan N d φ σ Set.univ = σ Set.univ ∧
      (∀ i : Fin N, (mongePlan N d φ σ).map (Function.eval i) = σ) ∧
      mongePlan N d φ σ (offDiagonalRegion N d γ) = 0 := by
  rcases eq_or_lt_of_le (NeZero.one_le (n := N)) with hN1 | hN2
  · refine ⟨id, 1, zero_lt_one, measurable_id, mongePlan_univ measurable_id σ,
      fun i ↦ map_eval_mongePlan (MeasurePreserving.id σ) i, ?_⟩
    refine mongePlan_offDiagonalRegion_eq_zero measurable_id (fun x a b hab ↦ ?_) σ
    exfalso
    exact hab (Fin.ext (by omega))
  · by_cases hσ0 : σ = 0
    · subst hσ0
      refine ⟨id, 1, zero_lt_one, measurable_id, ?_, fun i ↦ ?_, ?_⟩
      · simp [mongePlan_def]
      · simp [mongePlan_def]
      · simp [mongePlan_def]
    · have hσ_pos : 0 < σ Set.univ := Measure.measure_univ_pos.mpr hσ0
      obtain ⟨φ, γ, hγ_pos, hφ_mp, hsep⟩ :=
        exists_measurePreserving_orbit_dist_ge (Nat.succ_le_of_lt hN2) σ hσ_pos
      exact ⟨φ, γ, hγ_pos, hφ_mp.measurable, mongePlan_univ hφ_mp.measurable σ,
        fun i ↦ map_eval_mongePlan hφ_mp i,
        mongePlan_offDiagonalRegion_eq_zero hφ_mp.measurable hsep σ⟩

/-- For `N ≥ 1`, `d ≥ 1`, and a finite atomless Borel measure `σ` on `ℝ^d`, there exist a symmetric
measure `P` on `Fin N → ℝ^d` and a threshold `γ > 0` such that `P Set.univ = σ Set.univ`, all
one-coordinate marginals of `P` equal `σ`, `P (offDiagonalRegion N d γ) = 0`, and
`∫⁻ x, repulsiveCost ω x ∂P < ⊤` for every repulsive modulus `ω`. -/
theorem exists_symmetric_plan_of_isAtomless {N d : ℕ} [NeZero N] [NeZero d]
    (σ : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure σ] [NullSingletonClass σ] :
    ∃ (P : Measure (Fin N → EuclideanSpace ℝ (Fin d))) (γ : ℝ),
      0 < γ ∧
      IsSymmetricMeasure P ∧
      P Set.univ = σ Set.univ ∧
      (∀ i : Fin N, P.map (Function.eval i) = σ) ∧
      P (offDiagonalRegion N d γ) = 0 ∧
      ∀ {ω : ℝ → ℝ}, IsRepulsiveModulus ω → ∫⁻ x, repulsiveCost ω x ∂P < ⊤ := by
  obtain ⟨φ, γ, hγ_pos, _, hQ_univ, hQ_marg, hQ_off⟩ :=
    exists_monge_plan_of_isAtomless (N := N) σ
  let Q := mongePlan N d φ σ
  have hQ_marg' : ∀ i : Fin N, Q.map (Function.eval i) = σ := hQ_marg
  let P := symmetrizeMeasure Q
  have hP_univ : P Set.univ = σ Set.univ := by
    rw [symmetrizeMeasure_univ, hQ_univ]
  have hP_fin : IsFiniteMeasure P := ⟨by rw [hP_univ]; exact measure_lt_top σ Set.univ⟩
  have hP_marg : ∀ i : Fin N, P.map (Function.eval i) = σ := by
    intro i
    rw [map_eval_symmetrizeMeasure Q i]
    ext s hs
    simp only [hQ_marg', Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_apply,
      smul_eq_mul, nsmul_eq_mul, ← mul_assoc]
    have hN0 : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
    have hNtop : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
    rw [ENNReal.inv_mul_cancel hN0 hNtop, one_mul]
  have hP_off : P (offDiagonalRegion N d γ) = 0 := by
    rw [symmetrizeMeasure_measure_of_perm_invariant Q (measurableSet_offDiagonalRegion N d γ)
      (preimage_perm_offDiagonalRegion N d γ), hQ_off]
  refine ⟨P, γ, hγ_pos, isSymmetricMeasure_symmetrizeMeasure Q, hP_univ, hP_marg, hP_off, ?_⟩
  intro ω hω
  exact lintegral_repulsiveCost_lt_top_of_measure_offDiagonalRegion_eq_zero hω hγ_pos hP_off

/-- For `N ≥ 1`, `d ≥ 1`, and an atomless Borel probability measure `ρ` on `ℝ^d`, there exists a
symmetric multi-coupling `P` of `(ρ, ..., ρ)` with `∫⁻ x, repulsiveCost ω x ∂P < ⊤` for every
repulsive modulus `ω`. -/
theorem exists_symmetric_prob_plan_of_isAtomless {N d : ℕ} [NeZero N] [NeZero d]
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] [NullSingletonClass ρ] :
    ∃ P : Measure (Fin N → EuclideanSpace ℝ (Fin d)),
      IsProbabilityMeasure P ∧
      TauCeti.Measure.IsMultiCoupling P (fun _ ↦ ρ) ∧
      IsSymmetricMeasure P ∧
      ∀ {ω : ℝ → ℝ}, IsRepulsiveModulus ω → ∫⁻ x, repulsiveCost ω x ∂P < ⊤ := by
  obtain ⟨P, _, _, hP_sym, hP_univ, hP_marg, _, hP_cost⟩ :=
    exists_symmetric_plan_of_isAtomless (N := N) ρ
  have hP_prob : IsProbabilityMeasure P := ⟨by rw [hP_univ, measure_univ]⟩
  exact ⟨P, hP_prob, ⟨hP_marg⟩, hP_sym, fun hω ↦ hP_cost hω⟩

/-- For `N ≥ 1`, `d ≥ 1`, an atomless Borel probability measure `ρ` on `ℝ^d`, and any repulsive
modulus `ω`, the symmetric multi-marginal optimal transport cost is finite. -/
theorem symMultiTransportCost_lt_top_of_isAtomless {N d : ℕ} [NeZero N] [NeZero d]
    (ρ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ρ] [NullSingletonClass ρ]
    {ω : ℝ → ℝ} (hω : IsRepulsiveModulus ω) :
    symMultiTransportCost (repulsiveCost (N := N) ω) ρ < ⊤ := by
  obtain ⟨P, hP_prob, hP_coup, hP_sym, hP_cost⟩ :=
    exists_symmetric_prob_plan_of_isAtomless (N := N) ρ
  exact lt_of_le_of_lt (symMultiTransportCost_le_of_isSymmetricMeasure hP_coup hP_sym) (hP_cost hω)

end Papers.arxiv_1702_06301

end
