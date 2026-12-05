module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Yang, Ming Ding, Guoqiang Mao, Xiaohu
   Ge, "Performance Analysis of Dense Small Cell Networks with Generalized Fading",
   arXiv:1702.04936 (v1), https://arxiv.org/abs/1702.04936. Original paper copyright (c) 2017
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticGeometry.MarkedThinning
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Papers.arxiv_1702_04936.NakagamiFading
public import TauCeti.MeasureTheory.Measure.IntegerValued.Basic

/-!
# Independent Thinning, Displacement Theorem, and Nearest-Point Distribution

Formalizes the stochastic geometry transformations of the base-station Poisson point process:
1. Distance-dependent independent NLOS/LOS thinning of a homogeneous planar Poisson point process
   into two independent inhomogeneous planar Poisson point processes `Φ^NL` and `Φ^L`.
2. Displacement (mapping) of marked planar Poisson point processes to one-dimensional
   inhomogeneous Poisson point processes `overline{Φ^NL}` and `overline{Φ^L}` of equivalent
   distances `R_i * (B * h)^(-1/α)`, with polar-coordinate intensity measures `Λ([0, t])` and
   intensity densities `λ(t) = d/dt Λ([0, t])`.
3. Void probability `Pr[Y > y] = exp(-Λ([0, y]))` and nearest-point probability density function
   `f_Y(y) = λ(y) * exp(-Λ([0, y]))`.

## Main declarations

- `Papers.arxiv_1702_04936.equivDistance`: displaced 1D equivalent distance
  `‖z‖ * (B * h) ^ (-1 / α)`.
- `Papers.arxiv_1702_04936.independent_nlos_los_thinning`: independent NLOS and LOS planar
  Poisson random measures obtained by distance-dependent thinning.
- `Papers.arxiv_1702_04936.isPoissonRandomMeasure_displaced`: displacement theorem mapping a
  marked planar Poisson random measure to a 1D Poisson random measure.
- `Papers.arxiv_1702_04936.displacedIntensity_Ioc_eq`: polar-coordinate evaluation of the
  displaced 1D cumulative intensity measure `Λ((0, t])`.
- `Papers.arxiv_1702_04936.void_prob_Ioc_eq_expNeg`,
  `Papers.arxiv_1702_04936.nearestPointDistance`,
  `Papers.arxiv_1702_04936.measurable_nearestPointDistance`,
  `Papers.arxiv_1702_04936.nearestPointDistance_pos_and_mem`,
  `Papers.arxiv_1702_04936.nearestPointDistance_rpow_neg_lt_iff`,
  `Papers.arxiv_1702_04936.nearestPointDensity`,
  `Papers.arxiv_1702_04936.hasDerivAt_nearestPointCdf`: void probability and nearest-point
  distribution functions.

## Source correspondence

- `Draft_ICC2017_v4.tex` (`arXiv:1702.04936v1`):
  - Section II-A (lines 208–221): `independent_nlos_los_thinning`.
  - Section III-A & Appendix (Theorem 2, Eqs. (13)–(16), (29), (34), lines 325–367, 665–712,
    763–769): `equivDistance`, `isPoissonRandomMeasure_displaced`, `displacedIntensity_Ioc_eq`,
    `void_prob_Ioc_eq_expNeg`, `nearestPointDistance`, `nearestPointDistance_nonneg`,
    `nearestPointDistance_eq_zero_of_Ioi_eq_zero`, `measurable_nearestPointDistance`,
    `nearestPointDistance_pos_and_mem`, `nearestPointDistance_eq_zero_iff_Ioi_eq_zero`,
    `nearestPointDistance_rpow_neg_lt_iff`, `nearestPointDensity`,
    `hasDerivAt_nearestPointCdf`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_1702_04936

/-- Displaced one-dimensional equivalent distance `‖z‖ * (B * h) ^ (-1 / α)` for a base station
at planar coordinate `z : ℂ` (`ℝ²`) with fading power gain `h : ℝ`. -/
@[expose] def equivDistance (B α : ℝ) (p : ℂ × ℝ) : ℝ :=
  ‖p.1‖ * (B * p.2) ^ (-1 / α)

/-- Defining equation for `equivDistance`. -/
theorem equivDistance_def (B α : ℝ) (p : ℂ × ℝ) :
    equivDistance B α p = ‖p.1‖ * (B * p.2) ^ (-1 / α) :=
  rfl

/-- Measurability of `equivDistance`. -/
theorem measurable_equivDistance (B α : ℝ) : Measurable (equivDistance B α) := by
  unfold equivDistance
  fun_prop

/-- Nearest-point equivalent distance `inf {y > 0 | 1 ≤ N (Ioc 0 y)}` of a counting measure `N` on
`(0, ∞)`. -/
@[expose] def nearestPointDistance (N : Measure ℝ) : ℝ :=
  sInf {y : ℝ | 0 < y ∧ 1 ≤ N (Ioc 0 y)}

/-- Defining equation for `nearestPointDistance`. -/
theorem nearestPointDistance_def (N : Measure ℝ) :
    nearestPointDistance N = sInf {y : ℝ | 0 < y ∧ 1 ≤ N (Ioc 0 y)} :=
  rfl

/-- Nonnegativity of `nearestPointDistance N` for every measure `N` on `ℝ`. -/
theorem nearestPointDistance_nonneg (N : Measure ℝ) : 0 ≤ nearestPointDistance N := by
  rw [nearestPointDistance_def]
  by_cases hne : {y : ℝ | 0 < y ∧ 1 ≤ N (Ioc 0 y)}.Nonempty
  · exact le_csInf hne fun _ hy ↦ hy.1.le
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

/-- When `N (Ioi 0) = 0`, `nearestPointDistance N = 0`. -/
theorem nearestPointDistance_eq_zero_of_Ioi_eq_zero {N : Measure ℝ} (h0 : N (Ioi 0) = 0) :
    nearestPointDistance N = 0 := by
  rw [nearestPointDistance_def]
  have hempty : {y : ℝ | 0 < y ∧ 1 ≤ N (Ioc 0 y)} = ∅ := by
    ext y
    simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and, not_le]
    intro _
    have hle : N (Ioc 0 y) ≤ N (Ioi 0) := measure_mono Ioc_subset_Ioi_self
    rw [h0, nonpos_iff_eq_zero] at hle
    simp [hle]
  rw [hempty, Real.sInf_empty]

private lemma nearestPointDistance_eq_toReal_iInf_rat (N : Measure ℝ) :
    nearestPointDistance N =
      (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 1 ≤ N (Ioc 0 (q : ℝ))
        then ENNReal.ofReal (q : ℝ) else ∞).toReal := by
  set S : Set ℝ := {y : ℝ | 0 < y ∧ 1 ≤ N (Ioc 0 y)}
  set g : ℝ≥0∞ :=
    ⨅ q : ℚ, if 0 < (q : ℝ) ∧ 1 ≤ N (Ioc 0 (q : ℝ)) then ENNReal.ofReal (q : ℝ) else ∞
  by_cases hne : S.Nonempty
  · obtain ⟨y₀, hy₀⟩ := id hne
    obtain ⟨q₀, hq₀⟩ := exists_rat_gt y₀
    have hq₀_pos : 0 < (q₀ : ℝ) := lt_trans hy₀.1 hq₀
    have hq₀_mem : 1 ≤ N (Ioc 0 (q₀ : ℝ)) :=
      hy₀.2.trans (measure_mono (Ioc_subset_Ioc_right hq₀.le))
    have hg_lt_top : g < ∞ := by
      refine lt_of_le_of_lt (iInf_le _ q₀) ?_
      simp [hq₀_pos, hq₀_mem]
    have hbdd : BddBelow S := ⟨0, fun _ hy ↦ hy.1.le⟩
    have hle1 : ENNReal.ofReal (sInf S) ≤ g := by
      refine le_iInf fun q ↦ ?_
      split_ifs with hq
      · exact ENNReal.ofReal_le_ofReal (csInf_le hbdd ⟨hq.1, hq.2⟩)
      · exact le_top
    have h1 : sInf S ≤ g.toReal := by
      have h0 : 0 ≤ sInf S := le_csInf hne fun _ hy ↦ hy.1.le
      have := ENNReal.toReal_mono hg_lt_top.ne hle1
      rwa [ENNReal.toReal_ofReal h0] at this
    have h2 : g.toReal ≤ sInf S := by
      refine le_csInf hne fun y hy ↦ le_of_forall_pos_le_add fun ε hε ↦ ?_
      obtain ⟨q, hqy, hqε⟩ := exists_rat_btwn (lt_add_of_pos_right y hε)
      have hq_pos : 0 < (q : ℝ) := lt_trans hy.1 hqy
      have hq_mem : 1 ≤ N (Ioc 0 (q : ℝ)) :=
        hy.2.trans (measure_mono (Ioc_subset_Ioc_right hqy.le))
      have hg_le : g ≤ ENNReal.ofReal (q : ℝ) := by
        refine (iInf_le _ q).trans ?_
        simp [hq_pos, hq_mem]
      have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_le
      rw [ENNReal.toReal_ofReal hq_pos.le] at htr
      exact htr.trans hqε.le
    exact le_antisymm h1 h2
  · have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hg_top : g = ∞ :=
      iInf_eq_top.mpr fun q ↦ ite_eq_right_iff.mpr fun hq ↦ (hne ⟨(q : ℝ), hq⟩).elim
    change sInf S = g.toReal
    rw [hS0, Real.sInf_empty, hg_top, ENNReal.toReal_top]

/-- Giry measurability of `nearestPointDistance : Measure ℝ → ℝ`. -/
@[fun_prop]
theorem measurable_nearestPointDistance : Measurable nearestPointDistance := by
  have heq : nearestPointDistance = fun N : Measure ℝ ↦
      (⨅ q : ℚ, if 0 < (q : ℝ) ∧ 1 ≤ N (Ioc 0 (q : ℝ))
        then ENNReal.ofReal (q : ℝ) else ∞).toReal :=
    funext nearestPointDistance_eq_toReal_iInf_rat
  rw [heq]
  refine (Measurable.iInf fun q : ℚ ↦ ?_).ennreal_toReal
  exact measurable_const.ite
    ((MeasurableSet.const (0 < (q : ℝ))).inter
      (measurableSet_le measurable_const (Measure.measurable_coe measurableSet_Ioc)))
    measurable_const

/-- For an integer-valued measure `N` finite on bounded intervals `(0, R]` with `N (Ioi 0) ≠ 0`,
`y₀ := nearestPointDistance N` satisfies `0 < y₀`, `1 ≤ N (Ioc 0 y₀)`, and `N (Ioo 0 y₀) = 0`. -/
theorem nearestPointDistance_pos_and_mem {N : Measure ℝ} (hint : N.IsIntegerValued)
    (hfin : ∀ R > 0, N (Ioc 0 R) < ∞) (hne : N (Ioi 0) ≠ 0) :
    0 < nearestPointDistance N ∧
      1 ≤ N (Ioc 0 (nearestPointDistance N)) ∧
      N (Ioo 0 (nearestPointDistance N)) = 0 := by
  set S : Set ℝ := {y : ℝ | 0 < y ∧ 1 ≤ N (Ioc 0 y)}
  have hS_ne : S.Nonempty := by
    by_contra hnot
    rw [Set.not_nonempty_iff_eq_empty] at hnot
    have hzero_n (n : ℕ) : N (Ioc 0 ((n : ℝ) + 1)) = 0 := by
      by_contra hne_n
      have hmem : (n : ℝ) + 1 ∈ S := ⟨by positivity, hint.one_le_apply hne_n⟩
      rw [hnot] at hmem
      exact hmem
    have hcov : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioc 0 ((n : ℝ) + 1) := by
      ext x
      simp only [mem_Ioi, mem_iUnion, mem_Ioc]
      refine ⟨fun hx ↦ ?_, fun ⟨n, hx1, _⟩ ↦ hx1⟩
      obtain ⟨n, hn⟩ := exists_nat_ge x
      exact ⟨n, hx, by linarith⟩
    apply hne
    rw [hcov, measure_iUnion_null_iff]
    exact hzero_n
  set y₀ : ℝ := nearestPointDistance N
  have hy₀_nn : 0 ≤ y₀ := nearestPointDistance_nonneg N
  let E : ℕ → Set ℝ := fun n ↦ Ioc 0 (y₀ + 1 / ((n : ℝ) + 1))
  have hE_anti : Antitone E := fun m n hmn ↦
    Ioc_subset_Ioc_right (by gcongr)
  have hE_inter : (⋂ n : ℕ, E n) = Ioc 0 y₀ := by
    refine Subset.antisymm (fun x hx ↦ ?_)
      (subset_iInter fun n ↦ Ioc_subset_Ioc_right (le_add_of_nonneg_right (by positivity)))
    have hx0 : 0 < x := (mem_iInter.mp hx 0).1
    refine ⟨hx0, ?_⟩
    by_contra! hgt
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hgt)
    have hxn : x ≤ y₀ + 1 / ((n : ℝ) + 1) := (mem_iInter.mp hx n).2
    linarith
  have hE0_fin : ∃ n : ℕ, N (E n) ≠ ∞ :=
    ⟨0, (hfin (y₀ + 1 / (((0 : ℕ) : ℝ) + 1)) (by positivity)).ne⟩
  have hmem_y₀ : 1 ≤ N (Ioc 0 y₀) := by
    rw [← hE_inter, hE_anti.measure_iInter (fun _ ↦ measurableSet_Ioc.nullMeasurableSet) hE0_fin]
    refine le_iInf fun n ↦ ?_
    have hlt : y₀ < y₀ + 1 / ((n : ℝ) + 1) := lt_add_of_pos_right y₀ (by positivity)
    obtain ⟨y, hyS, hy_lt⟩ := exists_lt_of_csInf_lt hS_ne hlt
    exact hyS.2.trans (measure_mono (Ioc_subset_Ioc_right hy_lt.le))
  have hy₀_pos : 0 < y₀ := by
    refine lt_of_le_of_ne hy₀_nn fun h0 ↦ ?_
    rw [← h0, Ioc_self, measure_empty] at hmem_y₀
    exact absurd hmem_y₀ (by norm_num)
  have hIoo_zero : N (Ioo 0 y₀) = 0 := by
    have hbdd : BddBelow S := ⟨0, fun _ hy ↦ hy.1.le⟩
    have hcov : Ioo (0 : ℝ) y₀ = ⋃ (q : ℚ) (_ : (q : ℝ) < y₀), Ioc 0 (q : ℝ) := by
      ext z
      simp only [mem_Ioo, mem_iUnion, mem_Ioc, exists_prop]
      refine ⟨fun ⟨hz0, hzy⟩ ↦ ?_, fun ⟨q, hqy, hz0, hzq⟩ ↦ ⟨hz0, lt_of_le_of_lt hzq hqy⟩⟩
      obtain ⟨q, hzq, hqy⟩ := exists_rat_btwn hzy
      exact ⟨q, hqy, hz0, hzq.le⟩
    rw [hcov, measure_iUnion_null_iff]
    intro q
    rw [measure_iUnion_null_iff]
    intro hqy
    by_cases hq0 : 0 < (q : ℝ)
    · by_contra hne_q
      have hqS : (q : ℝ) ∈ S := ⟨hq0, hint.one_le_apply hne_q⟩
      exact not_lt_of_ge (csInf_le hbdd hqS) hqy
    · rw [Ioc_eq_empty hq0, measure_empty]
  exact ⟨hy₀_pos, hmem_y₀, hIoo_zero⟩

/-- For an integer-valued measure `N` finite on `(0, R]`, `nearestPointDistance N = 0` iff
`N (Ioi 0) = 0`. -/
theorem nearestPointDistance_eq_zero_iff_Ioi_eq_zero {N : Measure ℝ} (hint : N.IsIntegerValued)
    (hfin : ∀ R > 0, N (Ioc 0 R) < ∞) :
    nearestPointDistance N = 0 ↔ N (Ioi 0) = 0 := by
  refine ⟨fun h0 ↦ ?_, nearestPointDistance_eq_zero_of_Ioi_eq_zero⟩
  by_contra hne
  exact (nearestPointDistance_pos_and_mem hint hfin hne).1.ne' h0

/-- Exact equivalence between cross-tier strongest-power dominance
`(nearestPointDistance N) ^ (-αI) < y ^ (-αS)` and the void condition
`N (Ioc 0 (y ^ (αS / αI))) = 0` (Appendix Eq. (29)). -/
theorem nearestPointDistance_rpow_neg_lt_iff {N : Measure ℝ} (hint : N.IsIntegerValued)
    (hfin : ∀ R > 0, N (Ioc 0 R) < ∞) {αS αI y : ℝ}
    (hαI : 0 < αI) (hy : 0 < y) :
    (nearestPointDistance N) ^ (-αI) < y ^ (-αS) ↔
      N (Ioc 0 (y ^ (αS / αI))) = 0 := by
  set a : ℝ := y ^ (αS / αI)
  have ha_pos : 0 < a := Real.rpow_pos_of_pos hy _
  have ha_pow : a ^ (-αI) = y ^ (-αS) := by
    dsimp [a]
    rw [← Real.rpow_mul hy.le]
    congr 1
    field_simp [hαI.ne']
  constructor
  · intro hlt
    by_contra hne_a
    have ha_one : 1 ≤ N (Ioc 0 a) := hint.one_le_apply hne_a
    have hIoi_ne : N (Ioi 0) ≠ 0 := fun h0 ↦ by
      have hle := (measure_mono (Ioc_subset_Ioi_self : Ioc 0 a ⊆ Ioi 0)).trans_eq h0
      rw [nonpos_iff_eq_zero] at hle
      exact hne_a hle
    have hyN_pos : 0 < nearestPointDistance N :=
      (nearestPointDistance_pos_and_mem hint hfin hIoi_ne).1
    have hyN_le : nearestPointDistance N ≤ a :=
      csInf_le ⟨0, fun _ hz ↦ hz.1.le⟩ ⟨ha_pos, ha_one⟩
    have hpow_le : a ^ (-αI) ≤ (nearestPointDistance N) ^ (-αI) :=
      Real.rpow_le_rpow_of_nonpos hyN_pos hyN_le (neg_nonpos.mpr hαI.le)
    rw [ha_pow] at hpow_le
    exact not_lt_of_ge hpow_le hlt
  · intro h0
    by_cases hIoi : N (Ioi 0) = 0
    · rw [nearestPointDistance_eq_zero_of_Ioi_eq_zero hIoi,
        Real.zero_rpow (neg_ne_zero.mpr hαI.ne')]
      exact Real.rpow_pos_of_pos hy (-αS)
    · obtain ⟨hyN_pos, hyN_mem, _⟩ := nearestPointDistance_pos_and_mem hint hfin hIoi
      have ha_lt : a < nearestPointDistance N := by
        by_contra! hle
        have hle_m := hyN_mem.trans (measure_mono (Ioc_subset_Ioc_right hle))
        rw [h0] at hle_m
        exact absurd hle_m (by norm_num)
      rw [← ha_pow]
      exact Real.rpow_lt_rpow_of_neg ha_pos ha_lt (neg_neg_of_pos hαI)

/-- Nearest-point probability density function `f_Y(y) = λ(y) * exp(-Λ(y))`. -/
@[expose] def nearestPointDensity (cumInt dens : ℝ) : ℝ :=
  dens * Real.exp (-cumInt)

/-- Defining equation for `nearestPointDensity`. -/
theorem nearestPointDensity_def (cumInt dens : ℝ) :
    nearestPointDensity cumInt dens = dens * Real.exp (-cumInt) :=
  rfl

/-- Independent distance-dependent NLOS/LOS thinning of a homogeneous planar Poisson point process
on `ℂ` (`ℝ²`) with intensity `lam > 0` and LOS probability `pL : ℝ → ℝ` (`0 ≤ pL r ≤ 1`), yielding
independent NLOS and LOS inhomogeneous Poisson random measures `Φ_NL` and `Φ_L`. -/
theorem independent_nlos_los_thinning {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℂ × Icc (0 : ℝ) 1)} {lam : ℝ} (hlam : 0 < lam)
    (hM : IsPoissonRandomMeasure P M
      ((ENNReal.ofReal lam • (volume : Measure ℂ)).prod (volume : Measure (Icc (0 : ℝ) 1))))
    {pL : ℝ → ℝ} (hpL_meas : Measurable pL)
    (hpL0 : ∀ r, 0 ≤ pL r) (hpL1 : ∀ r, pL r ≤ 1) :
    let pL_sub : ℂ → Icc (0 : ℝ) 1 := fun z ↦ ⟨pL ‖z‖, hpL0 ‖z‖, hpL1 ‖z‖⟩
    let A_L : Set (ℂ × Icc (0 : ℝ) 1) := {q | q.2 ≤ pL_sub q.1}
    let Φ_L : Ω → Measure ℂ := fun ω ↦ ((M ω).restrict A_L).map Prod.fst
    let Φ_NL : Ω → Measure ℂ := fun ω ↦ ((M ω).restrict A_Lᶜ).map Prod.fst
    IsPoissonRandomMeasure P Φ_L
        ((ENNReal.ofReal lam • (volume : Measure ℂ)).withDensity
          fun z ↦ ENNReal.ofReal (pL ‖z‖)) ∧
      IsPoissonRandomMeasure P Φ_NL
        ((ENNReal.ofReal lam • (volume : Measure ℂ)).withDensity
          fun z ↦ ENNReal.ofReal (1 - pL ‖z‖)) ∧
      IndepFun Φ_L Φ_NL P := by
  have _ := hlam
  have hpL_sub_meas : Measurable (fun z : ℂ ↦ (⟨pL ‖z‖, hpL0 ‖z‖, hpL1 ‖z‖⟩ : Icc (0 : ℝ) 1)) :=
    (hpL_meas.comp measurable_norm).subtype_mk
  have hthin := hM.thinning_of_prod_unitInterval hpL_sub_meas
  rcases hthin with ⟨hindep, hL, hNL, _⟩
  exact ⟨hL, hNL, hindep⟩

/-- Displacement (mapping) theorem for a marked planar Poisson random measure `M` on `ℂ × ℝ`,
showing that the displaced equivalent distances `equivDistance B α` form a 1D Poisson random
measure on `ℝ`. -/
theorem isPoissonRandomMeasure_displaced {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {M : Ω → Measure (ℂ × ℝ)} {Λ_R2 : Measure ℂ} {μ_H : Measure ℝ}
    (hM : IsPoissonRandomMeasure P M (Λ_R2.prod μ_H)) (B α : ℝ) :
    IsPoissonRandomMeasure P (fun ω ↦ (M ω).map (equivDistance B α))
      ((Λ_R2.prod μ_H).map (equivDistance B α)) :=
  hM.map (measurable_equivDistance B α)

private theorem planar_radial_set_measure {p : ℝ → ℝ} (hp_meas : Measurable p)
    (hp_nonneg : ∀ r, 0 ≤ p r) (hp_le_one : ∀ r, p r ≤ 1)
    {lam R : ℝ} (hlam : 0 < lam) :
    ((ENNReal.ofReal lam • (volume : Measure ℂ)).withDensity
        fun z ↦ ENNReal.ofReal (p ‖z‖)) {z : ℂ | ‖z‖ ∈ Ioc (0 : ℝ) R} =
      ENNReal.ofReal (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) R, p r * r) := by
  have hset_meas : MeasurableSet {z : ℂ | ‖z‖ ∈ Ioc (0 : ℝ) R} :=
    measurableSet_Ioc.preimage measurable_norm
  rw [withDensity_apply _ hset_meas,
    setLIntegral_smul_measure (ENNReal.ofReal lam),
    ← lintegral_indicator hset_meas]
  have hpolar := Complex.lintegral_comp_polarCoord_symm
    (fun z : ℂ ↦ {z : ℂ | ‖z‖ ∈ Ioc (0 : ℝ) R}.indicator (fun w ↦ ENNReal.ofReal (p ‖w‖)) z)
  rw [← hpolar, polarCoord_target]
  have hcongr : EqOn
      (fun q : ℝ × ℝ ↦ ENNReal.ofReal q.1 •
        {z : ℂ | ‖z‖ ∈ Ioc (0 : ℝ) R}.indicator
          (fun w ↦ ENNReal.ofReal (p ‖w‖)) (Complex.polarCoord.symm q))
      (fun q : ℝ × ℝ ↦
        (Ioc (0 : ℝ) R).indicator (fun r ↦ ENNReal.ofReal (p r * r)) q.1)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro q hq
    have hq1 : 0 < q.1 := hq.1
    simp only [smul_eq_mul, mem_ofPred_eq, indicator, Complex.norm_polarCoord_symm, abs_of_pos hq1]
    split_ifs with hmem
    · rw [← ENNReal.ofReal_mul hq1.le]
      congr 1
      ring
    · simp
  rw [setLIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
  · simp only [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
    have h2pi : ENNReal.ofReal (Real.pi - -Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
      congr 1; ring
    rw [h2pi, lintegral_indicator measurableSet_Ioc]
    have hint_nn : ∀ r ∈ Ioc (0 : ℝ) R, 0 ≤ p r * r := fun r hr ↦
      mul_nonneg (hp_nonneg r) hr.1.le
    have hint_int : IntegrableOn (fun r : ℝ ↦ p r * r) (Ioc (0 : ℝ) R) := by
      have h_id : IntegrableOn (fun r : ℝ ↦ r) (Ioc (0 : ℝ) R) :=
        continuous_id.integrableOn_Ioc
      refine h_id.mono' ?_ ?_
      · exact (hp_meas.mul measurable_id).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        rw [Real.norm_eq_abs, abs_of_nonneg (hint_nn r hr)]
        nlinarith [hp_le_one r, hr.1]
    rw [Measure.restrict_restrict measurableSet_Ioc, Ioc_inter_Ioi, max_eq_left le_rfl,
      ← ofReal_integral_eq_lintegral_ofReal hint_int
      (ae_restrict_of_forall_mem measurableSet_Ioc hint_nn)]
    have hnonneg_int : 0 ≤ ∫ r in Ioc (0 : ℝ) R, p r * r :=
      integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc hint_nn)
    rw [← ENNReal.ofReal_mul (by positivity), smul_eq_mul, ← ENNReal.ofReal_mul hlam.le]
    congr 1
    ring
  · exact (((ENNReal.measurable_ofReal.comp
      (hp_meas.mul measurable_id)).indicator measurableSet_Ioc).comp measurable_fst).aemeasurable

/-- Polar-coordinate evaluation of the displaced 1D cumulative intensity measure `Λ((0, t])`
(Eqs. (13)–(14)): for `t > 0`, `B > 0`, `α > 0`, `lam > 0`, and positive fading gain law `μ_H`
with density `fH`, `Λ((0, t]) = ENNReal.ofReal (cumIntensityFromPdf fH p B α lam t)`. -/
theorem displacedIntensity_Ioc_eq {p fH : ℝ → ℝ}
    (hp_meas : Measurable p) (hp_nonneg : ∀ r, 0 ≤ p r) (hp_le_one : ∀ r, p r ≤ 1)
    (hfH_meas : Measurable fH) (hfH_nonneg : ∀ h, 0 ≤ fH h)
    {B α lam t : ℝ} (hB : 0 < B) (hlam : 0 < lam)
    (hint_h : IntegrableOn
      (fun h ↦ fH h * (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), p r * r))
      (Ioi (0 : ℝ))) :
    let Λ_R2 : Measure ℂ :=
      (ENNReal.ofReal lam • (volume : Measure ℂ)).withDensity fun z ↦ ENNReal.ofReal (p ‖z‖)
    let μ_H : Measure ℝ :=
      (volume.restrict (Ioi (0 : ℝ))).withDensity fun h ↦ ENNReal.ofReal (fH h)
    ((Λ_R2.prod μ_H).map (equivDistance B α)) (Ioc (0 : ℝ) t) =
      ENNReal.ofReal (cumIntensityFromPdf fH p B α lam t) := by
  intro Λ_R2 μ_H
  have hSFinite_R2 : SFinite Λ_R2 := by
    dsimp [Λ_R2]; infer_instance
  have hSFinite_H : SFinite μ_H := by
    dsimp [μ_H]; infer_instance
  have hE_meas : MeasurableSet ((equivDistance B α) ⁻¹' Ioc (0 : ℝ) t) :=
    measurableSet_Ioc.preimage (measurable_equivDistance B α)
  rw [Measure.map_apply (measurable_equivDistance B α) measurableSet_Ioc,
    Measure.prod_apply_symm hE_meas]
  have hpre : ∀ h ∈ Ioi (0 : ℝ),
      (fun z : ℂ ↦ (z, h)) ⁻¹' ((equivDistance B α) ⁻¹' Ioc (0 : ℝ) t) =
        {z : ℂ | ‖z‖ ∈ Ioc (0 : ℝ) (t * (B * h) ^ (1 / α))} := by
    intro h hh
    have hh_pos : 0 < h := hh
    have hBh_pos : 0 < B * h := mul_pos hB hh_pos
    have hpow_pos : 0 < (B * h) ^ (1 / α) := Real.rpow_pos_of_pos hBh_pos _
    have hneg_pow : (B * h) ^ (-1 / α) = ((B * h) ^ (1 / α))⁻¹ := by
      rw [neg_div, Real.rpow_neg hBh_pos.le]
    ext z
    simp only [mem_preimage, mem_Ioc, mem_ofPred_eq, equivDistance_def, hneg_pow]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, ?_⟩
      · exact pos_of_mul_pos_left h1 (inv_nonneg.2 hpow_pos.le)
      · rwa [← div_eq_mul_inv, div_le_iff₀ hpow_pos] at h2
    · rintro ⟨h1, h2⟩
      refine ⟨mul_pos h1 (inv_pos.2 hpow_pos), ?_⟩
      rwa [← div_eq_mul_inv, div_le_iff₀ hpow_pos]
  have hind_rw : (fun y : ℝ ↦ Λ_R2 ((fun z : ℂ ↦ (z, y)) ⁻¹' ((equivDistance B α) ⁻¹' Ioc 0 t))) =
      fun y : ℝ ↦ ∫⁻ z : ℂ, ((equivDistance B α) ⁻¹' Ioc (0 : ℝ) t).indicator
        (fun _ ↦ (1 : ℝ≥0∞)) (z, y) ∂Λ_R2 := by
    ext y
    have hy_meas : MeasurableSet ((fun z : ℂ ↦ (z, y)) ⁻¹' ((equivDistance B α) ⁻¹' Ioc 0 t)) :=
      hE_meas.preimage (measurable_id.prodMk measurable_const)
    rw [← lintegral_indicator_one hy_meas]
    rfl
  have hμ_eq : μ_H = (volume.restrict (Ioi (0 : ℝ))).withDensity (ENNReal.ofReal ∘ fH) := rfl
  rw [hμ_eq, hind_rw,
    lintegral_withDensity_eq_lintegral_mul _ (ENNReal.measurable_ofReal.comp hfH_meas)
      (Measurable.lintegral_prod_left' (measurable_const.indicator hE_meas)),
    ← hind_rw]
  have hcongr : EqOn
      (ENNReal.ofReal ∘ fH * fun h ↦
        Λ_R2 ((fun z : ℂ ↦ (z, h)) ⁻¹' ((equivDistance B α) ⁻¹' Ioc (0 : ℝ) t)))
      (fun h ↦ ENNReal.ofReal
        (fH h * (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), p r * r)))
      (Ioi (0 : ℝ)) := by
    intro h hh
    dsimp only [Pi.mul_apply, Function.comp_apply]
    rw [hpre h hh, planar_radial_set_measure hp_meas hp_nonneg hp_le_one hlam,
      ← ENNReal.ofReal_mul (hfH_nonneg h)]
  rw [setLIntegral_congr_fun measurableSet_Ioi hcongr]
  have hnn : ∀ h ∈ Ioi (0 : ℝ),
      0 ≤ fH h * (2 * Real.pi * lam * ∫ r in Ioc (0 : ℝ) (t * (B * h) ^ (1 / α)), p r * r) := by
    intro h hh
    refine mul_nonneg (hfH_nonneg h) (mul_nonneg (by positivity) ?_)
    exact integral_nonneg_of_ae (ae_restrict_of_forall_mem measurableSet_Ioc
      fun r hr ↦ mul_nonneg (hp_nonneg r) hr.1.le)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_h
    (ae_restrict_of_forall_mem measurableSet_Ioi hnn)]
  rfl

/-- Void probability of a 1D Poisson random measure `N` on `(0, y]` (Eq. (29)):
`P {ω | N ω (Ioc 0 y) = 0} = ENNReal.ofReal (Real.exp (-F y))` whenever
`Λ (Ioc 0 y) = ENNReal.ofReal (F y)` with `0 ≤ F y`. -/
theorem void_prob_Ioc_eq_expNeg {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : Ω → Measure ℝ} {Λ : Measure ℝ} (hN : IsPoissonRandomMeasure P N Λ)
    {y F_y : ℝ} (hFy : 0 ≤ F_y) (hΛy : Λ (Ioc (0 : ℝ) y) = ENNReal.ofReal F_y) :
    P {ω | N ω (Ioc (0 : ℝ) y) = 0} = ENNReal.ofReal (Real.exp (-F_y)) := by
  have hfin : Λ (Ioc (0 : ℝ) y) < ∞ := by
    rw [hΛy]; exact ENNReal.ofReal_lt_top
  have hlaw := hN.hasLaw measurableSet_Ioc hfin
  have hmeas_eval : Measurable (fun ω : Ω ↦ N ω (Ioc (0 : ℝ) y)) :=
    (Measure.measurable_measure.1 hN.measurable) _ measurableSet_Ioc
  have hpre : {ω | N ω (Ioc (0 : ℝ) y) = 0} = (fun ω ↦ N ω (Ioc (0 : ℝ) y)) ⁻¹' {0} := rfl
  rw [hpre, ← Measure.map_apply hmeas_eval (measurableSet_singleton 0), hlaw.map_eq,
    Measure.map_apply Measurable.of_discrete (measurableSet_singleton 0)]
  have hpre0 : (Nat.cast : ℕ → ℝ≥0∞) ⁻¹' {0} = {0} := by
    ext k; simp
  rw [hpre0]
  set r := (Λ (Ioc (0 : ℝ) y)).toNNReal
  have hr_eq : (r : ℝ) = F_y := by
    dsimp [r]
    rw [hΛy]
    exact Real.coe_toNNReal F_y hFy
  rw [← ENNReal.ofReal_toReal (measure_ne_top (poissonMeasure r) {0})]
  change ENNReal.ofReal ((poissonMeasure r).real {0}) = ENNReal.ofReal (Real.exp (-F_y))
  rw [poissonMeasure_real_singleton_zero, hr_eq]

/-- Derivative of the nearest-point cumulative distribution function `1 - exp(-F y)` equals the
nearest-point density `f_Y(y) = λ(y) * exp(-F y)` (Eq. (34)). -/
theorem hasDerivAt_nearestPointCdf {F : ℝ → ℝ} {y lam_y : ℝ}
    (hF : HasDerivAt F lam_y y) :
    HasDerivAt (fun s : ℝ ↦ 1 - Real.exp (-F s))
      (nearestPointDensity (F y) lam_y) y := by
  unfold nearestPointDensity
  have hexp := (Real.hasDerivAt_exp (-F y)).comp y hF.neg
  have hsub := (hasDerivAt_const y (1 : ℝ)).sub hexp
  have hfn : (fun s : ℝ ↦ 1 - Real.exp (-F s)) = (fun x ↦ 1) - Real.exp ∘ (-F) := by
    ext s; rfl
  rw [hfn]
  convert hsub using 1
  ring

end Papers.arxiv_1702_04936
