module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: E. Athanasiadou and C. Papachristodoulos,
"Remarks and improvement regarding the theorem of continuous dependence of solutions of F.D.E.,
using some new results for continuous convergences", arXiv:1703.10014 (arXiv:1703.10014v1),
https://arxiv.org/abs/1703.10014v1. Original paper copyright (c) 2017 E. Athanasiadou and
C. Papachristodoulos, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import Papers.arxiv_1703_10014.ContinuousConvergence
public import Papers.arxiv_1703_10014.RetardedSetup

/-!
# Uniform Neighborhood Boundedness Along Trajectory Graphs

Uniform open-neighborhood boundedness for sequences of maps converging continuously along compact
trajectory-segment graphs `{(t, x_t) : t ∈ [σ, σ + a]}` in `ℝ × C([-r, 0], ℝ^N)`.

## Main declarations

* `Papers.arxiv_1703_10014.exists_open_nhds_uniform_bound_of_tendstoContinuouslyOn`
* `Papers.arxiv_1703_10014.exists_open_nhds_uniform_bound_curve_of_tendstoContinuouslyOn`
* `Papers.arxiv_1703_10014.exists_nhds_abs_bound_of_tendstoContinuouslyOn`

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Proposition 3.5 (lines 183–220).

## Formalization Notes

* None.
-/

public section

noncomputable section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_1703_10014

private lemma exists_open_nhds_uniform_bound_of_isCompact {X Y : Type*}
    [MetricSpace X] [NormedAddCommGroup Y]
    {D W : Set X} (hD : IsOpen D) (hW : IsCompact W) (hWD : W ⊆ D)
    {f : ℕ → X → Y} {f₀ : X → Y} (hcont : TendstoContinuouslyOn f f₀ D) :
    ∃ (V : Set X) (M : ℝ) (k₀ : ℕ),
      IsOpen V ∧ V ⊆ D ∧ W ⊆ V ∧ 0 < M ∧
      (∀ p ∈ V, ‖f₀ p‖ ≤ M) ∧ ∀ k ≥ k₀, ∀ p ∈ V, ‖f k p‖ ≤ M := by
  classical
  rcases tendstoContinuouslyOn_iff_pointwise_and_isExhaustiveSeq.mp hcont with ⟨hpt, hexh⟩
  rw [isExhaustiveSeq_restrict_iff] at hexh
  have hloc : ∀ w : W, ∃ r > 0, ∃ k_w : ℕ, ∃ M_w : ℝ,
      Metric.ball w.1 r ⊆ D ∧ 0 ≤ M_w ∧
      ∀ k ≥ k_w, ∀ p ∈ Metric.ball w.1 r, ‖f k p‖ ≤ M_w + 1 := fun w ↦ by
    have hwD : w.1 ∈ D := hWD w.2
    obtain ⟨δ₁, hδ₁, k₁, hexh_w⟩ := hexh w.1 hwD 1 one_pos
    obtain ⟨δ₂, hδ₂, hball_D⟩ := Metric.isOpen_iff.mp hD w.1 hwD
    obtain ⟨k₂, hpt_w⟩ := Metric.tendsto_atTop.mp (hpt w.1 hwD) 1 one_pos
    let r := min δ₁ δ₂
    have hr_pos : 0 < r := lt_min hδ₁ hδ₂
    have hr_D : Metric.ball w.1 r ⊆ D := fun p hp ↦
      hball_D (Metric.mem_ball.mp hp |>.trans_le (min_le_right _ _))
    refine ⟨r, hr_pos, max k₁ k₂, ‖f₀ w.1‖ + 1, hr_D, by positivity, fun k hk p hp ↦ ?_⟩
    have hpD : p ∈ D := hr_D hp
    have hd1 : ‖f k p - f k w.1‖ < 1 := by
      rw [← dist_eq_norm]
      exact hexh_w p hpD ((Metric.mem_ball.mp hp).trans_le (min_le_left _ _))
        k ((le_max_left k₁ k₂).trans hk)
    have hd2 : ‖f k w.1 - f₀ w.1‖ < 1 := by
      rw [← dist_eq_norm]
      exact hpt_w k ((le_max_right k₁ k₂).trans hk)
    have htri1 := norm_sub_norm_le (f k p) (f k w.1)
    have htri2 := norm_sub_norm_le (f k w.1) (f₀ w.1)
    linarith
  choose rad hrad kw Mw hrad_D hMw_nn hrad_bdd using hloc
  obtain ⟨F, hcov⟩ := hW.elim_finite_subcover (fun w : W ↦ Metric.ball w.1 (rad w))
    (fun w ↦ Metric.isOpen_ball) fun x hx ↦
      Set.mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self (hrad ⟨x, hx⟩)⟩
  let V : Set X := ⋃ w ∈ F, Metric.ball w.1 (rad w)
  let k₀ : ℕ := F.sup kw
  let M : ℝ := 1 + ∑ w ∈ F, (Mw w + 1)
  have hV_open : IsOpen V := isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball
  have hVD : V ⊆ D := Set.iUnion₂_subset fun w _ ↦ hrad_D w
  have hM_pos : 0 < M := by
    have hsum_nn : 0 ≤ ∑ w ∈ F, (Mw w + 1) := Finset.sum_nonneg fun w _ ↦ by linarith [hMw_nn w]
    linarith
  have hfk_bdd : ∀ k ≥ k₀, ∀ p ∈ V, ‖f k p‖ ≤ M := by
    intro k hk p hp
    obtain ⟨w, hwF, hp_ball⟩ := Set.mem_iUnion₂.mp hp
    have h1 : ‖f k p‖ ≤ Mw w + 1 := hrad_bdd w k ((Finset.le_sup hwF).trans hk) p hp_ball
    have h2 : Mw w + 1 ≤ ∑ u ∈ F, (Mw u + 1) :=
      Finset.single_le_sum (f := fun u ↦ Mw u + 1) (fun u _ ↦ by linarith [hMw_nn u]) hwF
    dsimp only [M]
    linarith
  refine ⟨V, M, k₀, hV_open, hVD, hcov, hM_pos, fun p hp ↦ ?_, hfk_bdd⟩
  have hlim : Tendsto (fun k ↦ ‖f k p‖) atTop (𝓝 ‖f₀ p‖) := (hpt p (hVD hp)).norm
  exact le_of_tendsto hlim ((eventually_ge_atTop k₀).mono fun k hk ↦ hfk_bdd k hk p hp)

/-- Uniform open-neighborhood bound along a trajectory-segment graph: if `f` converges continuously
to `f₀` on an open set `D ⊆ ℝ × C([-r, 0], ℝ^N)` into a normed group `Y`, and the graph
`{(t, (x₀)_t) : t ∈ [σ, σ + a]}` of `x₀ ∈ C([σ - r, σ + a], ℝ^N)` lies in `D`, then there exist an
open set `V ⊆ D` containing that graph, a constant `M > 0`, and an index `k₀ : ℕ` such that
`‖f₀ p‖ ≤ M` and `‖f k p‖ ≤ M` for all `p ∈ V` and `k ≥ k₀`. -/
theorem exists_open_nhds_uniform_bound_of_tendstoContinuouslyOn
    {σ r a : ℝ} {N : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → Y} {f₀ : ℝ × HistorySpace r N → Y}
    (hcont : TendstoContinuouslyOn f f₀ D)
    (x₀ : TrajectorySpace σ r a N)
    (hW : ∀ t : Set.Icc σ (σ + a), ((t : ℝ), trajHistorySeg x₀ t t.2) ∈ D) :
    ∃ (V : Set (ℝ × HistorySpace r N)) (M : ℝ) (k₀ : ℕ),
      IsOpen V ∧ V ⊆ D ∧
      (∀ t : Set.Icc σ (σ + a), ((t : ℝ), trajHistorySeg x₀ t t.2) ∈ V) ∧
      0 < M ∧ (∀ p ∈ V, ‖f₀ p‖ ≤ M) ∧ ∀ k ≥ k₀, ∀ p ∈ V, ‖f k p‖ ≤ M := by
  let W : Set (ℝ × HistorySpace r N) :=
    Set.range fun t : Set.Icc σ (σ + a) ↦ ((t : ℝ), trajHistorySeg x₀ t t.2)
  have hWD : W ⊆ D := by
    rintro _ ⟨t, rfl⟩
    exact hW t
  obtain ⟨V, M, k₀, hVo, hVD, hWV, hM, hf₀, hfk⟩ :=
    exists_open_nhds_uniform_bound_of_isCompact hD (isCompact_range_prod_trajHistorySeg x₀)
      hWD hcont
  exact ⟨V, M, k₀, hVo, hVD, fun t ↦ hWV ⟨t, rfl⟩, hM, hf₀, hfk⟩

/-- Curve-level uniform open-neighborhood bound along `{(t, (x₀)_t) : t ∈ [σ, σ + a]}` for an
ambient curve `x₀ : ℝ → ℝ^N` continuous on `[σ - r, σ + a]`. -/
theorem exists_open_nhds_uniform_bound_curve_of_tendstoContinuouslyOn
    {σ r a : ℝ} {N : ℕ} {Y : Type*} [NormedAddCommGroup Y]
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → Y} {f₀ : ℝ × HistorySpace r N → Y}
    (hcont : TendstoContinuouslyOn f f₀ D)
    {x₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx₀ : ContinuousOn x₀ (Set.Icc (σ - r) (σ + a)))
    (hW : ∀ t : Set.Icc σ (σ + a),
      ((t : ℝ), curveHistorySeg (r := r) x₀ t
        (hx₀.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D) :
    ∃ (V : Set (ℝ × HistorySpace r N)) (M : ℝ) (k₀ : ℕ),
      IsOpen V ∧ V ⊆ D ∧
      (∀ t : Set.Icc σ (σ + a),
        ((t : ℝ), curveHistorySeg (r := r) x₀ t
          (hx₀.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ V) ∧
      0 < M ∧ (∀ p ∈ V, ‖f₀ p‖ ≤ M) ∧ ∀ k ≥ k₀, ∀ p ∈ V, ‖f k p‖ ≤ M := by
  let W : Set (ℝ × HistorySpace r N) :=
    Set.range fun t : Set.Icc σ (σ + a) ↦
      ((t : ℝ), curveHistorySeg (r := r) x₀ t
        (hx₀.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))
  have hWD : W ⊆ D := by
    rintro _ ⟨t, rfl⟩
    exact hW t
  obtain ⟨V, M, k₀, hVo, hVD, hWV, hM, hf₀, hfk⟩ :=
    exists_open_nhds_uniform_bound_of_isCompact hD (isCompact_range_prod_curveHistorySeg hx₀)
      hWD hcont
  exact ⟨V, M, k₀, hVo, hVD, fun t ↦ hWV ⟨t, rfl⟩, hM, hf₀, hfk⟩

/-- Scalar specialization of uniform neighborhood boundedness: if `f : ℕ → ℝ × C([-r, 0], ℝ^N) → ℝ`
converges continuously on open `D` to `f₀`, and `W = {(t, (x₀)_t) : t ∈ [σ, σ + a]} ⊆ D`, then
there exist a neighborhood `V ∈ 𝓝ˢ W` (`V ⊆ D`), `M > 0`, and `k₀ : ℕ` such that `|f₀ p| ≤ M` and
`|f k p| ≤ M` for all `p ∈ V` and `k ≥ k₀`. -/
theorem exists_nhds_abs_bound_of_tendstoContinuouslyOn
    {σ r a : ℝ} {N : ℕ}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    {f : ℕ → ℝ × HistorySpace r N → ℝ} {f₀ : ℝ × HistorySpace r N → ℝ}
    (hcont : TendstoContinuouslyOn f f₀ D)
    (x₀ : TrajectorySpace σ r a N)
    (hW : ∀ t : Set.Icc σ (σ + a), ((t : ℝ), trajHistorySeg x₀ t t.2) ∈ D) :
    ∃ V ∈ 𝓝ˢ (Set.range fun t : Set.Icc σ (σ + a) ↦ ((t : ℝ), trajHistorySeg x₀ t t.2)),
      V ⊆ D ∧ ∃ (M : ℝ) (k₀ : ℕ), 0 < M ∧
        (∀ p ∈ V, |f₀ p| ≤ M) ∧ ∀ k ≥ k₀, ∀ p ∈ V, |f k p| ≤ M := by
  obtain ⟨V, M, k₀, hVo, hVD, hWV, hM, hf₀, hfk⟩ :=
    exists_open_nhds_uniform_bound_of_tendstoContinuouslyOn hD hcont x₀ hW
  have hsub : (Set.range fun t : Set.Icc σ (σ + a) ↦ ((t : ℝ), trajHistorySeg x₀ t t.2)) ⊆ V := by
    rintro _ ⟨t, rfl⟩
    exact hWV t
  refine ⟨V, hVo.mem_nhdsSet.mpr hsub, hVD, M, k₀, hM, ?_, ?_⟩
  · simpa only [Real.norm_eq_abs] using hf₀
  · simpa only [Real.norm_eq_abs] using hfk

end Papers.arxiv_1703_10014
