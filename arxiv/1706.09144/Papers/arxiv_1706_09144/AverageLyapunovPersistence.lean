module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Absos Ali Shaikh, Harekrishna Das, and
   Nijamuddin Ali, "Study of LG-Holling type III predator-prey model with disease in predator",
   arXiv:1706.09144 (v1, 2017-06-28), https://arxiv.org/abs/1706.09144. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4 (licensed
   under Apache-2.0); no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Dynamics.Semigroup.CompactPersistence
public import Papers.arxiv_1706_09144.Persistence

import PaperLib.Analysis.ODE.MonotoneWeightGronwall
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Average-Lyapunov Uniform Persistence and Section 6 Repair Completion

Completes Section 6's average-Lyapunov persistence argument (Repair A) from boundary rate
positivity (`avgLyapunovRate_pos_boundary`) all the way to uniform persistence
(`LeslieGowerParams.IsPersistent` and `Dynamics.Semigroup.IsUniformlyPersistentOn`) on interior
trajectories (Shaikh, Das, and Ali, `arXiv:1706.09144v1`, Section 6).

## Main declarations

* `Papers.arxiv_1706_09144.LeslieGowerParams.continuousOn_semiflowMap`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isSemiflowOn_semiflowMap`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_of_isUniformlyPersistentOn`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_iff_isUniformlyPersistentOn`:
  joint continuity and semiflow structure of `P.semiflowMap hP` on `nonnegOrthant`, and exact
  equivalence between compact-set persistence `P.IsPersistent hP` and semigroup uniform persistence
  `Dynamics.Semigroup.IsUniformlyPersistentOn`.
* `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_of_avgLyapunov_integral_pos`:
  Hutson's average-Lyapunov uniform persistence theorem for `avgLyapunov γ` (`x^γ₀ y^γ₁ z^γ₂`).
* `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_of_avgLyapunov_boundary`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_of_avgLyapunov_eqSix_tendsto`,
  `Papers.arxiv_1706_09144.LeslieGowerParams.isPersistent_of_avgLyapunov_unconditional`:
  repaired Section 6 uniform persistence theorems via average Lyapunov functions under boundary
  invasion inequalities.
* `Papers.arxiv_1706_09144.isPersistent_paramS1`,
  `Papers.arxiv_1706_09144.isUniformlyPersistentOn_paramS1`: concrete verification of
  uniform persistence on Table 2's flagship parameter set `paramS1`.

## Source correspondence

Anchored to `AASK_HKD_NA.tex`:
- Section 6 (Persistence, L416–467): completes the Gard–Hallam / Hutson average-Lyapunov
  persistence method using `V(x, y, z) = x^γ₀ y^γ₁ z^γ₂` to establish `IsPersistent` and
  `IsUniformlyPersistentOn` under the repaired boundary invasion conditions.

## Formalization notes

- Section 6 (L422–467): the printed hypotheses in `paperPersistenceCond` are mutually inconsistent
  (`not_paperPersistenceCond`), and checking `Π(Eᵢ) > 0` at equilibria alone requires lifting
  boundary invasion rates to finite-horizon integral positivity across the compact boundary of the
  absorbing region. Using hierarchical weights `γ = ((2 M + 1) / a₁, 1, 1)` together with
  per-capita integrating-factor bounds on the invariant faces `{x = 0}`, `{y = 0}`, and `{z = 0}`,
  `isPersistent_of_avgLyapunov_boundary` and `isPersistent_of_avgLyapunov_unconditional` prove full
  uniform persistence without excluding boundary limit cycles on `{x = 0}` or `{z = 0}` (and on
  `{y = 0}` whenever `a₂ c₃ > a₃ (c₂ + (k₂ + a₁ / b₁) θ)`, as holds for `paramS1`).
-/

@[expose] public section

open Filter Matrix Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_1706_09144

namespace LeslieGowerParams

/-! ### 1. Joint Continuity of `semiflowMap` and Semigroup Persistence Equivalence -/

private lemma convex_trappingBox (P : LeslieGowerParams) (s₀ : Fin 3 → ℝ) :
    Convex ℝ (P.trappingBox s₀) := by
  intro x hx y hy a b ha hb hab
  rw [mem_trappingBox_iff] at hx hy ⊢
  refine ⟨fun i ↦ add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i)), ?_, ?_⟩
  · calc (a • x + b • y) 0 = a * x 0 + b * y 0 := rfl
      _ ≤ a * P.preyBound s₀ + b * P.preyBound s₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.1 ha) (mul_le_mul_of_nonneg_left hy.2.1 hb)
      _ = P.preyBound s₀ := by linear_combination P.preyBound s₀ * hab
  · calc (a • x + b • y) 1 + (a • x + b • y) 2
        = a * (x 1 + x 2) + b * (y 1 + y 2) := by simp [Pi.add_apply, Pi.smul_apply]; ring
      _ ≤ a * P.predatorSumBound s₀ + b * P.predatorSumBound s₀ :=
          add_le_add (mul_le_mul_of_nonneg_left hx.2.2 ha) (mul_le_mul_of_nonneg_left hy.2.2 hb)
      _ = P.predatorSumBound s₀ := by linear_combination P.predatorSumBound s₀ * hab

private lemma trappingBox_subset_of_coord_le (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} {R : ℝ} (hs : ∀ i, s₀ i ≤ R) :
    P.trappingBox s₀ ⊆ P.trappingBox (fun _ ↦ R) := by
  have hp : P.preyBound s₀ ≤ P.preyBound (fun _ ↦ R) := max_le_max le_rfl (hs 0)
  have hsum : P.predatorSumBound s₀ ≤ P.predatorSumBound (fun _ ↦ R) := by
    rw [predatorSumBound_def, predatorSumBound_def]
    refine max_le_max ?_ (add_le_add (hs 1) (hs 2))
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (add_le_add_right hp P.k₂)
        (le_trans hP.a₂_pos.le (le_max_left _ _)))
      (lt_min hP.c₂_pos hP.c₃_pos).le
  exact fun _ hmem ↦ ⟨hmem.1, hmem.2.1.trans hp, hmem.2.2.trans hsum⟩

private lemma lipschitz_and_bound_trappingBox (P : LeslieGowerParams) (hP : P.IsPositive)
    (sR : Fin 3 → ℝ) :
    (∃ L : ℝ≥0, LipschitzOnWith L P.vectorField (P.trappingBox sR)) ∧
      ∃ M ≥ (0 : ℝ), ∀ s ∈ P.trappingBox sR, ‖P.vectorField s‖ ≤ M := by
  let K := P.trappingBox sR
  have hK_comp : IsCompact K := P.isCompact_trappingBox sR
  have hK_sub : K ⊆ P.domainStrip := P.trappingBox_subset_domainStrip hP.k₂_pos sR
  have hfderiv_cont : ContinuousOn (fun x ↦ fderiv ℝ P.vectorField x) K :=
    ((P.contDiffOn_vectorField hP.k₁_pos).continuousOn_fderiv_of_isOpen P.isOpen_domainStrip
      (by simp)).mono hK_sub
  obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hfderiv_cont
  let L : ℝ≥0 := ⟨max C 0, le_max_right _ _⟩
  have hlip : LipschitzOnWith L P.vectorField K :=
    (P.convex_trappingBox sR).lipschitzOnWith_of_nnNorm_fderiv_le
      (fun x hx ↦ (P.hasFDerivAt_vectorField hP.k₁_pos (hK_sub hx)).differentiableAt)
      (fun x hx ↦ NNReal.coe_le_coe.mp ((hC x hx).trans (le_max_left C 0)))
  obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn
    ((P.continuousOn_vectorField hP.k₁_pos).mono hK_sub)
  exact ⟨⟨L, hlip⟩, ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM s hs).trans (le_max_left _ _)⟩⟩

/-- **Joint continuity of `P.semiflowMap hP` on `[0, ∞) × nonnegOrthant`**. -/
theorem continuousOn_semiflowMap (P : LeslieGowerParams) (hP : P.IsPositive) :
    ContinuousOn (fun p : ℝ × (Fin 3 → ℝ) ↦ P.semiflowMap hP p.1 p.2)
      (Ici 0 ×ˢ nonnegOrthant) := by
  rw [Metric.continuousOn_iff]
  rintro ⟨t₀, x₀⟩ ⟨ht₀, hx₀⟩ ε hε
  let R : ℝ := ‖x₀‖ + 1
  let T : ℝ := t₀ + 1
  let K := P.trappingBox (fun _ ↦ R)
  obtain ⟨⟨L, hL⟩, ⟨M, hM_nn, hM⟩⟩ := P.lipschitz_and_bound_trappingBox hP (fun _ ↦ R)
  have hmem_K : ∀ {y : Fin 3 → ℝ} (hy : y ∈ nonnegOrthant), dist y x₀ < 1 →
      ∀ s ≥ 0, P.globalSol hP y hy s ∈ K := fun {y} hy hdy s hs ↦ by
    have hnorm : ‖y‖ ≤ R := by
      have hd : ‖y - x₀‖ < 1 := by simpa [dist_eq_norm] using hdy
      dsimp [R]; linarith [norm_sub_norm_le y x₀]
    refine P.trappingBox_subset_of_coord_le hP (fun i ↦ ?_) (P.globalSol_mem_trappingBox hP hy hs)
    have hi : |y i| ≤ ‖y‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm y i
    exact (le_abs_self _).trans (hi.trans hnorm)
  let δ := min 1 (min (ε / (2 * Real.exp ((L : ℝ) * T))) (ε / (2 * (M + 1))))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  refine ⟨δ, hδ_pos, fun ⟨t, x⟩ ⟨ht, hx⟩ hp ↦ ?_⟩
  have hdt : |t - t₀| < δ := by
    simpa [Real.dist_eq] using (le_max_left (dist t t₀) (dist x x₀)).trans_lt hp
  have hdx : dist x x₀ < δ := (le_max_right (dist t t₀) (dist x x₀)).trans_lt hp
  have hdx1 : dist x x₀ < 1 := hdx.trans_le (min_le_left _ _)
  have hdt1 : |t - t₀| < 1 := hdt.trans_le (min_le_left _ _)
  have ht_le_T : t ≤ T := by dsimp [T]; linarith [(abs_lt.mp hdt1).2]
  have hgron := dist_le_of_trajectories_ODE_of_mem
    (v := fun _ y ↦ P.vectorField y) (s := fun _ ↦ K) (K := L) (a := 0) (b := T)
    (f := P.globalSol hP x hx) (g := P.globalSol hP x₀ hx₀) (δ := dist x x₀)
    (fun _ _ ↦ hL) ((P.globalSol_continuousOn hP hx).mono Icc_subset_Ici_self)
    (fun s hs ↦ (P.globalSol_hasDerivWithinAt hP hx hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ hmem_K hx hdx1 s hs.1)
    ((P.globalSol_continuousOn hP hx₀).mono Icc_subset_Ici_self)
    (fun s hs ↦ (P.globalSol_hasDerivWithinAt hP hx₀ hs.1).mono (Ici_subset_Ici.mpr hs.1))
    (fun s hs ↦ hmem_K hx₀ (by simp) s hs.1)
    (by simp [P.globalSol_zero]) t ⟨ht, ht_le_T⟩
  simp only [sub_zero] at hgron
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := P.globalSol hP x₀ hx₀)
    (f' := fun u ↦ P.vectorField (P.globalSol hP x₀ hx₀ u))
    (s := Ici 0) (C := M)
    (fun u hu ↦ P.globalSol_hasDerivWithinAt hP hx₀ hu)
    (fun u hu ↦ hM _ (hmem_K hx₀ (by simp) u hu))
    (convex_Ici 0) ht₀ ht
  rw [P.semiflowMap_apply_of_mem_of_nonneg hP hx ht,
    P.semiflowMap_apply_of_mem_of_nonneg hP hx₀ ht₀]
  have hd1 : dist (P.globalSol hP x hx t) (P.globalSol hP x₀ hx₀ t) < ε / 2 := by
    have hexp : Real.exp ((L : ℝ) * t) ≤ Real.exp ((L : ℝ) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht_le_T L.coe_nonneg)
    have hdx_bd : dist x x₀ < ε / (2 * Real.exp ((L : ℝ) * T)) :=
      hdx.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    calc dist (P.globalSol hP x hx t) (P.globalSol hP x₀ hx₀ t)
        ≤ dist x x₀ * Real.exp ((L : ℝ) * t) := hgron
      _ ≤ dist x x₀ * Real.exp ((L : ℝ) * T) := mul_le_mul_of_nonneg_left hexp dist_nonneg
      _ < (ε / (2 * Real.exp ((L : ℝ) * T))) * Real.exp ((L : ℝ) * T) :=
          mul_lt_mul_of_pos_right hdx_bd (Real.exp_pos _)
      _ = ε / 2 := by field_simp
  have hd2 : dist (P.globalSol hP x₀ hx₀ t) (P.globalSol hP x₀ hx₀ t₀) < ε / 2 := by
    have hdt_bd : |t - t₀| < ε / (2 * (M + 1)) :=
      hdt.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    calc dist (P.globalSol hP x₀ hx₀ t) (P.globalSol hP x₀ hx₀ t₀)
        = ‖P.globalSol hP x₀ hx₀ t - P.globalSol hP x₀ hx₀ t₀‖ := dist_eq_norm _ _
      _ ≤ M * |t - t₀| := by simpa [Real.norm_eq_abs] using hmv
      _ ≤ (M + 1) * |t - t₀| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (ε / (2 * (M + 1))) := mul_lt_mul_of_pos_left hdt_bd (by linarith)
      _ = ε / 2 := by field_simp [show M + 1 ≠ 0 by linarith]
  exact (dist_triangle _ (P.globalSol hP x₀ hx₀ t) _).trans_lt (by linarith)

/-- `P.semiflowMap hP` defines a continuous semiflow on `nonnegOrthant`. -/
theorem isSemiflowOn_semiflowMap (P : LeslieGowerParams) (hP : P.IsPositive) :
    Dynamics.Semigroup.IsSemiflowOn (P.semiflowMap hP) nonnegOrthant :=
  ⟨fun x _ ↦ P.semiflowMap_zero hP x,
    fun _ _ ht hs _ hx ↦ by rw [add_comm]; exact P.semiflowMap_add hP hs ht hx,
    fun _ ht ↦ (P.continuousOn_semiflowMap hP).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hx ↦ ⟨ht, hx⟩)⟩

/-- **Converse semigroup bridge**: uniform semigroup `ρ`-persistence of `P.semiflowMap hP` on
`nonnegOrthant` implies compact-set persistence `P.IsPersistent hP`. -/
theorem isPersistent_of_isUniformlyPersistentOn (P : LeslieGowerParams) (hP : P.IsPositive)
    (h : Dynamics.Semigroup.IsUniformlyPersistentOn (P.semiflowMap hP) nonnegOrthant
      (fun s ↦ min (s 0) (min (s 1) (s 2)))) :
    P.IsPersistent hP := by
  rcases h with ⟨ε, hε, hlim⟩
  let ρ : (Fin 3 → ℝ) → ℝ := fun s ↦ min (s 0) (min (s 1) (s 2))
  have hρ_cont : Continuous ρ :=
    (continuous_apply 0).min ((continuous_apply 1).min (continuous_apply 2))
  let D : Set (Fin 3 → ℝ) := P.absorbingBall 1 ∩ {s | ε / 2 ≤ ρ s}
  have hD_comp : IsCompact D :=
    (P.isCompact_absorbingBall 1).inter_right (isClosed_le continuous_const hρ_cont)
  have hD_sub : D ⊆ posOrthant := fun s hs i ↦ by
    have hs2 : ε / 2 ≤ min (s 0) (min (s 1) (s 2)) := hs.2
    have hm := le_min_iff.mp hs2; have hm' := le_min_iff.mp hm.2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      linarith [half_pos hε]
  obtain ⟨T₁, hT₁_nn, hT₁⟩ := P.eventually_mem_absorbingBall hP zero_lt_one
  refine ⟨D, hD_comp, hD_sub, fun s₀ hs₀ ↦ ?_⟩
  have hs₀_nn := posOrthant_subset_nonnegOrthant hs₀
  have hρs₀ : 0 < ρ s₀ := lt_min (hs₀ 0) (lt_min (hs₀ 1) (hs₀ 2))
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun t ↦ ρ (P.semiflowMap hP t s₀)) :=
    ⟨0, eventually_atTop.mpr ⟨0, fun t _ ↦ by
      have hm := P.semiflowMap_mem_nonnegOrthant hP hs₀_nn (t := t)
      exact le_min (hm 0) (le_min (hm 1) (hm 2))⟩⟩
  have hev : ∀ᶠ t in atTop, ε / 2 < ρ (P.semiflowMap hP t s₀) :=
    eventually_lt_of_lt_liminf ((half_lt_self hε).trans (hlim s₀ hs₀_nn hρs₀)) hbdd
  obtain ⟨T₂, hT₂⟩ := eventually_atTop.mp hev
  let T := max T₁ (max T₂ 0)
  refine ⟨T, le_max_of_le_left hT₁_nn,
    fun t ht ↦ ⟨hT₁ s₀ hs₀_nn t ((le_max_left _ _).trans ht), ?_⟩⟩
  have ht_nn : 0 ≤ t := (le_trans (le_max_right _ _) (le_max_right _ _)).trans ht
  have ht₂ : T₂ ≤ t := (le_trans (le_max_left _ _) (le_max_right _ _)).trans ht
  rw [← P.semiflowMap_apply_of_mem_of_nonneg hP hs₀_nn ht_nn]
  exact (hT₂ t ht₂).le

/-- **Exact equivalence between `P.IsPersistent hP` and semigroup uniform persistence**. -/
theorem isPersistent_iff_isUniformlyPersistentOn (P : LeslieGowerParams) (hP : P.IsPositive) :
    P.IsPersistent hP ↔
      Dynamics.Semigroup.IsUniformlyPersistentOn (P.semiflowMap hP) nonnegOrthant
        (fun s ↦ min (s 0) (min (s 1) (s 2))) :=
  ⟨IsPersistent.isUniformlyPersistentOn, P.isPersistent_of_isUniformlyPersistentOn hP⟩

/-! ### 2. Hutson's Average-Lyapunov Uniform Persistence Theorem -/

private lemma continuousOn_perCapita_domainStrip (P : LeslieGowerParams) (hk₁ : 0 < P.k₁) :
    ContinuousOn P.perCapitaPrey P.domainStrip ∧
    ContinuousOn P.perCapitaSusceptible P.domainStrip ∧
    ContinuousOn P.perCapitaInfected P.domainStrip := by
  have hx0 : ContinuousOn (fun s : Fin 3 → ℝ ↦ s 0) P.domainStrip :=
    (continuous_apply 0).continuousOn
  have hx1 : ContinuousOn (fun s : Fin 3 → ℝ ↦ s 1) P.domainStrip :=
    (continuous_apply 1).continuousOn
  have hx2 : ContinuousOn (fun s : Fin 3 → ℝ ↦ s 2) P.domainStrip :=
    (continuous_apply 2).continuousOn
  have hd1 : ContinuousOn (fun s : Fin 3 → ℝ ↦ P.k₁ + s 0 ^ 2) P.domainStrip :=
    continuousOn_const.add (hx0.pow 2)
  have hd2 : ContinuousOn (fun s : Fin 3 → ℝ ↦ P.k₂ + s 0) P.domainStrip :=
    continuousOn_const.add hx0
  have hn1 : ∀ s ∈ P.domainStrip, P.k₁ + s 0 ^ 2 ≠ 0 :=
    fun s _ ↦ (P.k₁_add_sq_pos hk₁ (s 0)).ne'
  have hn2 : ∀ s ∈ P.domainStrip, P.k₂ + s 0 ≠ 0 :=
    fun _ hs ↦ (P.k₂_add_pos_of_mem_domainStrip hs).ne'
  refine ⟨?_, ?_, ?_⟩
  · exact ((continuousOn_const.sub (continuousOn_const.mul hx0)).sub
      (((continuousOn_const.mul hx0).mul hx1).div hd1 hn1)).sub
      (((continuousOn_const.mul hx0).mul hx2).div hd1 hn1)
  · exact (continuousOn_const.sub
      ((continuousOn_const.mul (hx1.add hx2)).div hd2 hn2)).sub (continuousOn_const.mul hx2)
  · exact ((continuousOn_const.mul hx1).add continuousOn_const).sub
      ((continuousOn_const.mul (hx1.add hx2)).div hd2 hn2)

private lemma continuousOn_avgLyapunovRate (P : LeslieGowerParams) (hk₁ : 0 < P.k₁)
    (γ : Fin 3 → ℝ) :
    ContinuousOn (P.avgLyapunovRate γ) P.domainStrip := by
  obtain ⟨h0, h1, h2⟩ := P.continuousOn_perCapita_domainStrip hk₁
  exact ((continuousOn_const.mul h0).add (continuousOn_const.mul h1)).add
    (continuousOn_const.mul h2)

private lemma continuousOn_integral_avgLyapunovRate_absorbingBall (P : LeslieGowerParams)
    (hP : P.IsPositive) (γ : Fin 3 → ℝ) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn
      (fun w ↦ ∫ τ in (0 : ℝ)..T, P.avgLyapunovRate γ (P.semiflowMap hP τ w))
      (P.absorbingBall 1) := by
  let S_prod : Set (ℝ × (Fin 3 → ℝ)) := Icc 0 T ×ˢ P.absorbingBall 1
  have hcomp : IsCompact S_prod := isCompact_Icc.prod (P.isCompact_absorbingBall 1)
  let F : ℝ × (Fin 3 → ℝ) → ℝ := fun p ↦ P.avgLyapunovRate γ (P.semiflowMap hP p.1 p.2)
  have hF_cont : ContinuousOn F S_prod :=
    (P.continuousOn_avgLyapunovRate hP.k₁_pos γ).comp
      ((P.continuousOn_semiflowMap hP).mono
        (prod_mono Icc_subset_Ici_self fun _ hw ↦ hw.1))
      fun ⟨_, _⟩ ⟨_, hw⟩ ↦ P.nonnegOrthant_subset_domainStrip hP.k₂_pos
        (P.semiflowMap_mem_nonnegOrthant hP hw.1)
  have hunif : UniformContinuousOn F S_prod := hcomp.uniformContinuousOn_of_continuous hF_cont
  rw [Metric.uniformContinuousOn_iff] at hunif
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := hunif (ε / (T + 1)) (div_pos hε (by linarith))
  refine ⟨δ, hδ_pos, fun w hw hdw ↦ ?_⟩
  have hint : ∀ u ∈ P.absorbingBall 1,
      IntervalIntegrable (fun τ ↦ P.avgLyapunovRate γ (P.semiflowMap hP τ u)) MeasureTheory.volume
        0 T := fun u hu ↦ by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le hT]
    have hcomp_u : ContinuousOn (F ∘ fun τ ↦ (τ, u)) (Icc 0 T) :=
      hF_cont.comp (continuous_id.prodMk continuous_const).continuousOn fun τ hτ ↦ ⟨hτ, hu⟩
    exact hcomp_u.congr fun _ _ ↦ rfl
  rw [Real.dist_eq, ← intervalIntegral.integral_sub (hint w hw) (hint w₀ hw₀)]
  have hbd : ∀ τ ∈ Set.Ioc (0 : ℝ) T,
      ‖P.avgLyapunovRate γ (P.semiflowMap hP τ w) -
          P.avgLyapunovRate γ (P.semiflowMap hP τ w₀)‖ ≤ ε / (T + 1) := fun τ hτ ↦ by
    have hd : dist (τ, w) (τ, w₀) < δ := by simpa [Prod.dist_eq] using hdw
    exact (hδ (τ, w) ⟨⟨hτ.1.le, hτ.2⟩, hw⟩ (τ, w₀) ⟨⟨hτ.1.le, hτ.2⟩, hw₀⟩ hd).le
  have hle := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (T + 1))
    fun τ hτ ↦ hbd τ (by rwa [Set.uIoc_of_le hT] at hτ)
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hT), sub_zero] at hle
  have hlt : ε / (T + 1) * T < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  exact hle.trans_lt hlt

/-- **Hutson's Average-Lyapunov Uniform Persistence Criterion**: if positive weights
`γ 0, γ 1, γ 2 > 0` give a strictly positive finite-horizon integral of `P.avgLyapunovRate γ` from
every boundary point of `P.absorbingBall 1`, then `P.IsPersistent hP` holds. -/
theorem isPersistent_of_avgLyapunov_integral_pos (P : LeslieGowerParams) (hP : P.IsPositive)
    {γ : Fin 3 → ℝ} (hγ₀ : 0 < γ 0) (hγ₁ : 0 < γ 1) (hγ₂ : 0 < γ 2)
    (hbdy : ∀ z ∈ P.absorbingBall 1, min (z 0) (min (z 1) (z 2)) = 0 →
      ∃ T > (0 : ℝ), 0 < ∫ τ in (0 : ℝ)..T, P.avgLyapunovRate γ (P.semiflowMap hP τ z)) :
    P.IsPersistent hP := by
  let ρ : (Fin 3 → ℝ) → ℝ := fun s ↦ min (s 0) (min (s 1) (s 2))
  have hρ_cont : Continuous ρ :=
    (continuous_apply 0).min ((continuous_apply 1).min (continuous_apply 2))
  obtain ⟨T₀, hT₀_nn, hT₀⟩ := P.eventually_mem_absorbingBall hP zero_lt_one
  refine P.isPersistent_of_isUniformlyPersistentOn hP
    (Dynamics.Semigroup.isUniformlyPersistentOn_of_compact_closure_image
      isClosed_nonnegOrthant
      (fun _ _ _ hx ↦ P.semiflowMap_mem_nonnegOrthant hP hx)
      (P.isSemiflowOn_semiflowMap hP)
      (P.continuousOn_semiflowMap hP)
      hρ_cont.continuousOn
      (fun t _ x _ hρx ↦ by
        have hx_pos : x ∈ posOrthant := fun i ↦ by
          have hm := lt_min_iff.mp hρx; have hm' := lt_min_iff.mp hm.2
          fin_cases i <;> [exact hm.1; exact hm'.1; exact hm'.2]
        have hSt := P.semiflowMap_mem_posOrthant hP hx_pos (t := t)
        exact lt_min (hSt 0) (lt_min (hSt 1) (hSt 2)))
      ⟨T₀, hT₀_nn, (P.isCompact_absorbingBall 1).of_isClosed_subset isClosed_closure
        (closure_minimal (by
          rintro _ ⟨x, hx, rfl⟩
          rw [P.semiflowMap_apply_of_mem_of_nonneg hP hx hT₀_nn]
          exact hT₀ x hx T₀ le_rfl) (P.isCompact_absorbingBall 1).isClosed)⟩ ?_)
  let K_bdy : Set (Fin 3 → ℝ) := P.absorbingBall 1 ∩ {z | ρ z = 0}
  have hKbdy_comp : IsCompact K_bdy :=
    (P.isCompact_absorbingBall 1).inter_right (isClosed_eq hρ_cont continuous_const)
  have h0_mem : (0 : Fin 3 → ℝ) ∈ K_bdy :=
    ⟨P.zero_mem_absorbingBall hP zero_le_one, by simp [ρ]⟩
  choose Tz hTz_pos hIz_pos using fun z : K_bdy ↦ hbdy z.1 z.2.1 z.2.2
  have hopen_nbhd : ∀ z : K_bdy, ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ z.1 ∈ U ∧
      ∀ w ∈ P.absorbingBall 1 ∩ U,
        (∫ τ in (0 : ℝ)..Tz z, P.avgLyapunovRate γ (P.semiflowMap hP τ z.1)) / 2 ≤
          ∫ τ in (0 : ℝ)..Tz z, P.avgLyapunovRate γ (P.semiflowMap hP τ w) := fun z ↦ by
    let δz := (∫ τ in (0 : ℝ)..Tz z, P.avgLyapunovRate γ (P.semiflowMap hP τ z.1)) / 2
    have hδz : 0 < δz := half_pos (hIz_pos z)
    have hcont := P.continuousOn_integral_avgLyapunovRate_absorbingBall hP γ (hTz_pos z).le
      z.1 z.2.1
    rw [Metric.continuousWithinAt_iff] at hcont
    obtain ⟨r, hr_pos, hr⟩ := hcont δz hδz
    refine ⟨Metric.ball z.1 r, Metric.isOpen_ball, Metric.mem_ball_self hr_pos,
      fun w ⟨hw1, hw2⟩ ↦ ?_⟩
    have hd := hr hw1 hw2
    rw [Real.dist_eq] at hd
    dsimp only [δz] at hd
    linarith [(abs_lt.mp hd).1]
  choose Uz hUz_open hz_mem hUz_ge using hopen_nbhd
  obtain ⟨F, hF_cov⟩ := hKbdy_comp.elim_finite_subcover Uz hUz_open
    fun z hz ↦ mem_iUnion.mpr ⟨⟨z, hz⟩, hz_mem ⟨z, hz⟩⟩
  have hF_ne : F.Nonempty := by
    obtain ⟨z, hzF, -⟩ := mem_iUnion₂.mp (hF_cov h0_mem); exact ⟨z, hzF⟩
  let δ_min : ℝ := F.inf' hF_ne fun z ↦
    (∫ τ in (0 : ℝ)..Tz z, P.avgLyapunovRate γ (P.semiflowMap hP τ z.1)) / 2
  have hδ_pos : 0 < δ_min := (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ half_pos (hIz_pos z)
  let U_all : Set (Fin 3 → ℝ) := ⋃ z ∈ F, Uz z
  have hU_open : IsOpen U_all := isOpen_biUnion fun z _ ↦ hUz_open z
  let K_in : Set (Fin 3 → ℝ) := P.absorbingBall 1 \ U_all
  have hKin_comp : IsCompact K_in := (P.isCompact_absorbingBall 1).diff hU_open
  have hKin_pos : ∀ s ∈ K_in, 0 < ρ s := fun s ⟨hs_abs, hs_notU⟩ ↦ by
    have hnn : 0 ≤ ρ s := le_min (hs_abs.1 0) (le_min (hs_abs.1 1) (hs_abs.1 2))
    refine lt_of_le_of_ne hnn fun h0 ↦ hs_notU (hF_cov ⟨hs_abs, h0.symm⟩)
  obtain ⟨ε₀, hε₀_pos, hε₀_sep⟩ : ∃ ε₀ > (0 : ℝ),
      ∀ w ∈ P.absorbingBall 1, ρ w ≤ ε₀ → w ∈ U_all := by
    by_cases hne : K_in.Nonempty
    · obtain ⟨ε₁, hε₁, hle⟩ := hKin_comp.exists_forall_le' hρ_cont.continuousOn (a := (0 : ℝ))
        hKin_pos
      refine ⟨ε₁ / 2, half_pos hε₁, fun w hw hρw ↦ by_contra fun hnotU ↦ ?_⟩
      linarith [hle w ⟨hw, hnotU⟩]
    · rw [not_nonempty_iff_eq_empty] at hne
      refine ⟨1, zero_lt_one, fun w hw _ ↦ by_contra fun hnotU ↦ ?_⟩
      exact absurd (show w ∈ K_in from ⟨hw, hnotU⟩) (by simp [hne])
  refine Dynamics.Semigroup.isUniformlyWeaklyPersistentOn_of_cofinal_gt (ε := ε₀ / 2)
    (half_pos hε₀_pos)
    (fun s₀ hs₀ _ ↦ ⟨P.preyBound s₀, eventually_atTop.mpr ⟨0, fun t ht ↦ by
      dsimp only [ρ]
      rw [P.semiflowMap_apply_of_mem_of_nonneg hP hs₀ ht]
      exact (min_le_left _ _).trans (P.globalSol_prey_le_preyBound hP hs₀ ht)⟩⟩) ?_
  intro s₀ hs₀ hρs₀ T_req
  by_contra hnot; push Not at hnot
  have hs₀_pos : s₀ ∈ posOrthant := fun i ↦ by
    have hm := lt_min_iff.mp hρs₀; have hm' := lt_min_iff.mp hm.2
    fin_cases i <;> [exact hm.1; exact hm'.1; exact hm'.2]
  let s := P.globalSol hP s₀ hs₀
  let t₀ := max T₀ (max T_req 1)
  have ht₀_ge1 : 1 ≤ t₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  have hstep : ∀ t ≥ t₀, ∃ Δ > (0 : ℝ),
      Real.log (avgLyapunov γ (s t)) + δ_min ≤ Real.log (avgLyapunov γ (s (t + Δ))) := by
    intro t ht
    have ht_nn : 0 ≤ t := by linarith
    have hst_abs : s t ∈ P.absorbingBall 1 := hT₀ s₀ hs₀ t ((le_max_left _ _).trans ht)
    have hst_ρ : ρ (s t) ≤ ε₀ := by
      have hlt := hnot t ((le_trans (le_max_left _ _) (le_max_right _ _)).trans ht)
      dsimp only [ρ] at hlt ⊢
      rw [P.semiflowMap_apply_of_mem_of_nonneg hP hs₀ ht_nn] at hlt
      dsimp only [s]; linarith
    obtain ⟨z, hzF, hst_Uz⟩ := mem_iUnion₂.mp (hε₀_sep (s t) hst_abs hst_ρ)
    refine ⟨Tz z, hTz_pos z, ?_⟩
    have hIz : δ_min ≤ ∫ τ in (0 : ℝ)..Tz z, P.avgLyapunovRate γ (P.semiflowMap hP τ (s t)) :=
      (Finset.inf'_le _ hzF).trans (hUz_ge z (s t) ⟨hst_abs, hst_Uz⟩)
    have hshift_eq : (∫ τ in (0 : ℝ)..Tz z, P.avgLyapunovRate γ (P.semiflowMap hP τ (s t))) =
        ∫ u in t..(t + Tz z), P.avgLyapunovRate γ (s u) := by
      have hcongr : EqOn (fun τ ↦ P.avgLyapunovRate γ (P.semiflowMap hP τ (s t)))
          (fun τ ↦ P.avgLyapunovRate γ (s (τ + t))) (Set.uIcc 0 (Tz z)) := fun τ hτ ↦ by
        rw [Set.uIcc_of_le (hTz_pos z).le] at hτ
        dsimp only [s]
        rw [← P.semiflowMap_apply_of_mem_of_nonneg hP hs₀ ht_nn,
          ← P.semiflowMap_add hP ht_nn hτ.1 hs₀, add_comm t τ,
          P.semiflowMap_apply_of_mem_of_nonneg hP hs₀ (add_nonneg hτ.1 ht_nn)]
      rw [intervalIntegral.integral_congr hcongr,
        intervalIntegral.integral_comp_add_right (fun u ↦ P.avgLyapunovRate γ (s u)) t, zero_add,
        add_comm (Tz z) t]
    have hftc : (∫ u in t..(t + Tz z), P.avgLyapunovRate γ (s u)) =
        Real.log (avgLyapunov γ (s (t + Tz z))) - Real.log (avgLyapunov γ (s t)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun u ↦ Real.log (avgLyapunov γ (s u))) (fun u hu ↦ ?_) ?_
      · rw [Set.uIcc_of_le (by linarith [hTz_pos z])] at hu
        have hu_pos : 0 < u := by linarith [hu.1, ht, ht₀_ge1]
        have hVpos := avgLyapunov_pos γ (P.globalSol_mem_posOrthant hP hs₀_pos hu_pos.le)
        exact ((P.hasDerivAt_avgLyapunov_eq hP γ hs₀_pos hu_pos).log hVpos.ne').congr_deriv
          (mul_div_cancel_left₀ _ hVpos.ne')
      · refine ContinuousOn.intervalIntegrable ?_
        rw [Set.uIcc_of_le (by linarith [hTz_pos z])]
        exact (P.continuousOn_avgLyapunovRate hP.k₁_pos γ).comp
          ((P.globalSol_continuousOn hP hs₀).mono fun u hu ↦ ht_nn.trans hu.1)
          fun u hu ↦ P.globalSol_mem_domainStrip hP hs₀ (ht_nn.trans hu.1)
    linarith [hIz, hshift_eq, hftc]
  choose Δf hΔ_pos hΔ_inc using fun p : {t : ℝ // t₀ ≤ t} ↦ hstep p.1 p.2
  let seq : ℕ → {t : ℝ // t₀ ≤ t} := fun n ↦
    Nat.rec ⟨t₀, le_rfl⟩ (fun _ cur ↦ ⟨cur.1 + Δf cur, by linarith [cur.2, (hΔ_pos cur).le]⟩) n
  have hseq_lb : ∀ n : ℕ,
      Real.log (avgLyapunov γ (s t₀)) + (n : ℝ) * δ_min ≤
        Real.log (avgLyapunov γ (s (seq n).1)) := by
    intro n; induction n with
    | zero => simp [seq]
    | succ k ih =>
        have hinc := hΔ_inc (seq k)
        have hstep_val : (seq (k + 1)).1 = (seq k).1 + Δf (seq k) := rfl
        rw [hstep_val, Nat.cast_succ]
        linarith
  let B_up : ℝ := max 1 (P.ultimateBound + 1)
  have hB_pos : 0 < B_up := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let V_max : ℝ := B_up ^ γ 0 * B_up ^ γ 1 * B_up ^ γ 2
  have hseq_ub : ∀ n : ℕ, Real.log (avgLyapunov γ (s (seq n).1)) ≤ Real.log V_max := fun n ↦ by
    have ht_ge : t₀ ≤ (seq n).1 := (seq n).2
    have habs : s (seq n).1 ∈ P.absorbingBall 1 :=
      hT₀ s₀ hs₀ (seq n).1 ((le_max_left _ _).trans ht_ge)
    have hpos_n := P.globalSol_mem_posOrthant hP hs₀_pos (by linarith : 0 ≤ (seq n).1)
    refine Real.log_le_log (avgLyapunov_pos γ hpos_n) ?_
    have hc : ∀ i : Fin 3, (s (seq n).1 i) ^ γ i ≤ B_up ^ γ i := fun i ↦ by
      have hi_le : s (seq n).1 i ≤ B_up := by
        have hsum := habs.2
        have h0 := habs.1 0; have h1 := habs.1 1; have h2 := habs.1 2
        have hle_sum : s (seq n).1 i ≤ s (seq n).1 0 + s (seq n).1 1 + s (seq n).1 2 := by
          fin_cases i <;>
            simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;> linarith
        exact (hle_sum.trans hsum).trans (le_max_right _ _)
      have hγi : 0 ≤ γ i := by fin_cases i <;> [exact hγ₀.le; exact hγ₁.le; exact hγ₂.le]
      exact Real.rpow_le_rpow (hpos_n i).le hi_le hγi
    exact mul_le_mul (mul_le_mul (hc 0) (hc 1) (Real.rpow_nonneg (hpos_n 1).le _)
      (Real.rpow_nonneg hB_pos.le _)) (hc 2) (Real.rpow_nonneg (hpos_n 2).le _)
      (mul_nonneg (Real.rpow_nonneg hB_pos.le _) (Real.rpow_nonneg hB_pos.le _))
  obtain ⟨N, hN⟩ := exists_nat_gt
    ((Real.log V_max - Real.log (avgLyapunov γ (s t₀))) / δ_min)
  have hgt : Real.log V_max < Real.log (avgLyapunov γ (s t₀)) + (N : ℝ) * δ_min := by
    have := (div_lt_iff₀ hδ_pos).mp hN; linarith
  linarith [hseq_lb N, hseq_ub N]

/-! ### 3. Boundary Face Per-Capita Integral Bounds and Repair A Theorems -/

private lemma hasDerivAt_globalSol_coord' (P : LeslieGowerParams) (hP : P.IsPositive)
    {s₀ : Fin 3 → ℝ} (hs₀ : s₀ ∈ nonnegOrthant) (i : Fin 3) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun τ ↦ P.globalSol hP s₀ hs₀ τ i)
      (P.vectorField (P.globalSol hP s₀ hs₀ t) i) t :=
  (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 ↦ ℝ) i
    (P.globalSol hP s₀ hs₀ t)).comp_hasDerivAt t (P.globalSol_hasDerivAt_pos hP hs₀ ht)

private lemma logistic_global_lower_bound {y y' : ℝ → ℝ} {r α : ℝ}
    (hr : 0 < r) (hα : 0 < α) (hy₀ : 0 < y 0) (hy_cont : ContinuousOn y (Ici 0))
    (hy' : ∀ τ > 0, HasDerivAt y (y' τ) τ)
    (hineq : ∀ τ > 0, r * y τ - α * (y τ) ^ 2 ≤ y' τ) :
    ∀ t ≥ 0, min (r / α) (y 0) ≤ y t := by
  intro t ht
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · exact min_le_right _ _
  · have hu₀ : 0 < α * y 0 := mul_pos hα hy₀
    have hcmp := ODE.logisticTrajectory_le_of_le_hasDerivAt (r := r) (y₀ := α * y 0) (T := t)
      (y := fun u ↦ α * y u) (y' := fun u ↦ α * y' u)
      hu₀.le (continuousOn_const.mul (hy_cont.mono Icc_subset_Ici_self)) le_rfl
      (fun u hu ↦ (hy' u hu.1).const_mul α)
      (fun u hu ↦ by nlinarith [hineq u hu.1, hα.le]) t ⟨ht, le_rfl⟩
    have hexp_le : Real.exp (-r * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    have hden_pos := ODE.logisticTrajectory_denom_pos hr hu₀.le ht
    have hden_le : (r - α * y 0) * Real.exp (-r * t) + α * y 0 ≤ max r (α * y 0) := by
      rcases le_total r (α * y 0) with hle | hge
      · rw [max_eq_right hle]; nlinarith [Real.exp_pos (-r * t)]
      · rw [max_eq_left hge]; nlinarith
    have hmin_ge : α * min (r / α) (y 0) ≤ ODE.logisticTrajectory r (α * y 0) t := by
      rw [ODE.logisticTrajectory_of_ne_zero hr.ne', le_div_iff₀ hden_pos]
      rcases le_total (r / α) (y 0) with hle | hge
      · have hr_le : r ≤ α * y 0 := by rw [mul_comm]; exact (div_le_iff₀ hα).mp hle
        rw [min_eq_left hle, mul_div_cancel₀ _ hα.ne']
        rw [max_eq_right hr_le] at hden_le; nlinarith
      · have hr_ge : α * y 0 ≤ r := by rw [mul_comm]; exact (le_div_iff₀ hα).mp hge
        rw [min_eq_right hge]
        rw [max_eq_left hr_ge] at hden_le; nlinarith
    exact le_of_mul_le_mul_left (hmin_ge.trans hcmp) hα

private lemma integral_perCapitaPrey_bdd (P : LeslieGowerParams) (hP : P.IsPositive)
    {z : Fin 3 → ℝ} (hz : z ∈ nonnegOrthant) (hz0 : 0 < z 0) :
    ∃ L₀ : ℝ, ∀ T ≥ (0 : ℝ),
      L₀ ≤ ∫ τ in (0 : ℝ)..T, P.perCapitaPrey (P.globalSol hP z hz τ) := by
  let N_z := P.predatorSumBound z
  have hNz_nn : 0 ≤ N_z := P.predatorSumBound_nonneg_of_mem_nonnegOrthant hz
  let α₀ := P.b₁ + P.c₁ * (1 + P.p) * N_z / P.k₁
  have hα₀ : 0 < α₀ := by
    have : 0 ≤ P.c₁ * (1 + P.p) * N_z / P.k₁ :=
      div_nonneg (mul_nonneg (mul_nonneg hP.c₁_nonneg (by linarith [hP.p_nonneg])) hNz_nn)
        hP.k₁_pos.le
    dsimp [α₀]; linarith [hP.b₁_pos]
  let c₀ := min (P.a₁ / α₀) (z 0)
  have hc₀_pos : 0 < c₀ := lt_min (div_pos hP.a₁_pos hα₀) hz0
  have hx_ge : ∀ t ≥ 0, c₀ ≤ P.globalSol hP z hz t 0 := by
    have hraw := logistic_global_lower_bound (y := fun u ↦ P.globalSol hP z hz u 0)
      hP.a₁_pos hα₀ (by simpa [P.globalSol_zero] using hz0)
      ((continuous_apply 0).comp_continuousOn (P.globalSol_continuousOn hP hz))
      (fun u hu ↦ P.hasDerivAt_globalSol_coord' hP hz 0 hu) (fun u hu ↦ ?_)
    · simpa only [P.globalSol_zero hP hz] using hraw
    let s := P.globalSol hP z hz u
    have hs_nn := P.globalSol_mem_nonnegOrthant hP hz hu.le
    have hs_N := P.globalSol_predatorSum_le_predatorSumBound hP hz hu.le
    rw [vectorField_apply_zero]
    have hden_ge : P.k₁ ≤ P.k₁ + (s 0) ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    have hpred : P.c₁ * s 1 + P.p * P.c₁ * s 2 ≤ P.c₁ * (1 + P.p) * N_z := by
      have h1 : s 1 + P.p * s 2 ≤ (1 + P.p) * (s 1 + s 2) := by
        nlinarith [hs_nn 1, hs_nn 2, hP.p_nonneg]
      calc P.c₁ * s 1 + P.p * P.c₁ * s 2 = P.c₁ * (s 1 + P.p * s 2) := by ring
        _ ≤ P.c₁ * ((1 + P.p) * (s 1 + s 2)) := mul_le_mul_of_nonneg_left h1 hP.c₁_nonneg
        _ ≤ P.c₁ * ((1 + P.p) * N_z) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hs_N (by linarith [hP.p_nonneg])) hP.c₁_nonneg
        _ = P.c₁ * (1 + P.p) * N_z := by ring
    have hq : (P.c₁ * s 1 + P.p * P.c₁ * s 2) / (P.k₁ + (s 0) ^ 2) ≤
        P.c₁ * (1 + P.p) * N_z / P.k₁ := by
      calc (P.c₁ * s 1 + P.p * P.c₁ * s 2) / (P.k₁ + (s 0) ^ 2)
          ≤ (P.c₁ * (1 + P.p) * N_z) / (P.k₁ + (s 0) ^ 2) :=
            div_le_div_of_nonneg_right hpred (P.k₁_add_sq_pos hP.k₁_pos _).le
        _ ≤ (P.c₁ * (1 + P.p) * N_z) / P.k₁ :=
            mul_le_mul_of_nonneg_left (inv_anti₀ hP.k₁_pos hden_ge)
              (mul_nonneg (mul_nonneg hP.c₁_nonneg (by linarith [hP.p_nonneg])) hNz_nn)
    have hq2 := mul_le_mul_of_nonneg_right hq (sq_nonneg (s 0))
    dsimp [α₀]
    linarith [show P.c₁ * s 0 ^ 2 * s 1 / (P.k₁ + s 0 ^ 2) +
      P.p * P.c₁ * s 0 ^ 2 * s 2 / (P.k₁ + s 0 ^ 2) =
      ((P.c₁ * s 1 + P.p * P.c₁ * s 2) / (P.k₁ + s 0 ^ 2)) * s 0 ^ 2 by ring]
  refine ⟨Real.log (c₀ / z 0), fun T hT ↦ ?_⟩
  have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hT
  have heq := P.isLocalForwardODESol_coord_zero_eq hP.k₁_pos hloc ⟨hT, le_rfl⟩
  have hdiv : P.globalSol hP z hz T 0 / z 0 =
      Real.exp (∫ τ in (0 : ℝ)..T, P.perCapitaPrey (P.globalSol hP z hz τ)) := by
    rw [heq, mul_div_cancel_left₀ _ hz0.ne']
  have hlog := Real.log_le_log (div_pos hc₀_pos hz0)
    (div_le_div_of_nonneg_right (hx_ge T hT) hz0.le)
  rwa [hdiv, Real.log_exp] at hlog

private lemma integral_perCapitaSusceptible_abs_bdd_of_z_zero (P : LeslieGowerParams)
    (hP : P.IsPositive) {z : Fin 3 → ℝ} (hz : z ∈ nonnegOrthant) (hz1 : 0 < z 1) (hz2 : z 2 = 0) :
    ∃ C₁ ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ),
      |∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (P.globalSol hP z hz τ)| ≤ C₁ := by
  let α₁ := P.c₂ / P.k₂; have hα₁ : 0 < α₁ := div_pos hP.c₂_pos hP.k₂_pos
  let c₁ := min (P.a₂ / α₁) (z 1); have hc₁_pos : 0 < c₁ := lt_min (div_pos hP.a₂_pos hα₁) hz1
  let B₁ := max 1 (P.predatorSumBound z)
  have hz2_all : ∀ u ≥ 0, P.globalSol hP z hz u 2 = 0 := fun u hu ↦ by
    have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hu
    rw [P.isLocalForwardODESol_coord_two_eq hloc ⟨hu, le_rfl⟩, hz2, zero_mul]
  have hy_ge : ∀ t ≥ 0, c₁ ≤ P.globalSol hP z hz t 1 := by
    have hraw := logistic_global_lower_bound (y := fun u ↦ P.globalSol hP z hz u 1)
      hP.a₂_pos hα₁ (by simpa [P.globalSol_zero] using hz1)
      ((continuous_apply 1).comp_continuousOn (P.globalSol_continuousOn hP hz))
      (fun u hu ↦ P.hasDerivAt_globalSol_coord' hP hz 1 hu) (fun u hu ↦ ?_)
    · simpa only [P.globalSol_zero hP hz] using hraw
    let s := P.globalSol hP z hz u
    have hs_nn := P.globalSol_mem_nonnegOrthant hP hz hu.le
    rw [vectorField_apply_one, hz2_all u hu.le, add_zero, mul_zero, sub_zero]
    have hc2_le : P.c₂ / (P.k₂ + s 0) ≤ α₁ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hP.k₂_pos (le_add_of_nonneg_right (hs_nn 0)))
        hP.c₂_pos.le
    have hsq := mul_le_mul_of_nonneg_right hc2_le (sq_nonneg (s 1))
    linarith [show P.c₂ * s 1 * s 1 / (P.k₂ + s 0) = P.c₂ / (P.k₂ + s 0) * (s 1) ^ 2 by ring]
  let A₁ := |Real.log (c₁ / z 1)|
  let A₂ := |Real.log (B₁ / z 1)|
  refine ⟨max A₁ A₂, le_trans (abs_nonneg _) (le_max_left _ _), fun T hT ↦ ?_⟩
  have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hT
  have heq := P.isLocalForwardODESol_coord_one_eq hloc ⟨hT, le_rfl⟩
  have hdiv : P.globalSol hP z hz T 1 / z 1 =
      Real.exp (∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (P.globalSol hP z hz τ)) := by
    rw [heq, mul_div_cancel_left₀ _ hz1.ne']
  have hy_le : P.globalSol hP z hz T 1 ≤ B₁ := by
    have hsum := P.globalSol_predatorSum_le_predatorSumBound hP hz hT
    have hnn := P.globalSol_nonneg hP hz hT 2
    exact (le_add_of_nonneg_right hnn).trans (hsum.trans (le_max_right _ _))
  have hlo := Real.log_le_log (div_pos hc₁_pos hz1)
    (div_le_div_of_nonneg_right (hy_ge T hT) hz1.le)
  have hhi := Real.log_le_log (div_pos (hc₁_pos.trans_le (hy_ge T hT)) hz1)
    (div_le_div_of_nonneg_right hy_le hz1.le)
  rw [hdiv, Real.log_exp] at hlo hhi
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log (c₁ / z 1)), le_max_left A₁ A₂,
    show A₁ = |Real.log (c₁ / z 1)| from rfl],
    by linarith [le_abs_self (Real.log (B₁ / z 1)), le_max_right A₁ A₂,
      show A₂ = |Real.log (B₁ / z 1)| from rfl]⟩

private lemma integral_perCapitaInfected_abs_bdd_of_y_zero (P : LeslieGowerParams)
    (hP : P.IsPositive) {z : Fin 3 → ℝ} (hz : z ∈ nonnegOrthant) (hz1 : z 1 = 0) (hz2 : 0 < z 2) :
    ∃ C₂ ≥ (0 : ℝ), ∀ T ≥ (0 : ℝ),
      |∫ τ in (0 : ℝ)..T, P.perCapitaInfected (P.globalSol hP z hz τ)| ≤ C₂ := by
  let α₂ := P.c₃ / P.k₂; have hα₂ : 0 < α₂ := div_pos hP.c₃_pos hP.k₂_pos
  let c₂ := min (P.a₃ / α₂) (z 2); have hc₂_pos : 0 < c₂ := lt_min (div_pos hP.a₃_pos hα₂) hz2
  let B₂ := max 1 (P.predatorSumBound z)
  have hy1_all : ∀ u ≥ 0, P.globalSol hP z hz u 1 = 0 := fun u hu ↦ by
    have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hu
    rw [P.isLocalForwardODESol_coord_one_eq hloc ⟨hu, le_rfl⟩, hz1, zero_mul]
  have hz_ge : ∀ t ≥ 0, c₂ ≤ P.globalSol hP z hz t 2 := by
    have hraw := logistic_global_lower_bound (y := fun u ↦ P.globalSol hP z hz u 2)
      hP.a₃_pos hα₂ (by simpa [P.globalSol_zero] using hz2)
      ((continuous_apply 2).comp_continuousOn (P.globalSol_continuousOn hP hz))
      (fun u hu ↦ P.hasDerivAt_globalSol_coord' hP hz 2 hu) (fun u hu ↦ ?_)
    · simpa only [P.globalSol_zero hP hz] using hraw
    let s := P.globalSol hP z hz u
    have hs_nn := P.globalSol_mem_nonnegOrthant hP hz hu.le
    rw [vectorField_apply_two, hy1_all u hu.le, zero_add, mul_zero, zero_mul, zero_add]
    have hc3_le : P.c₃ / (P.k₂ + s 0) ≤ α₂ :=
      mul_le_mul_of_nonneg_left (inv_anti₀ hP.k₂_pos (le_add_of_nonneg_right (hs_nn 0)))
        hP.c₃_pos.le
    have hsq := mul_le_mul_of_nonneg_right hc3_le (sq_nonneg (s 2))
    linarith [show P.c₃ * s 2 * s 2 / (P.k₂ + s 0) = P.c₃ / (P.k₂ + s 0) * (s 2) ^ 2 by ring]
  let A₁ := |Real.log (c₂ / z 2)|
  let A₂ := |Real.log (B₂ / z 2)|
  refine ⟨max A₁ A₂, le_trans (abs_nonneg _) (le_max_left _ _), fun T hT ↦ ?_⟩
  have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hT
  have heq := P.isLocalForwardODESol_coord_two_eq hloc ⟨hT, le_rfl⟩
  have hdiv : P.globalSol hP z hz T 2 / z 2 =
      Real.exp (∫ τ in (0 : ℝ)..T, P.perCapitaInfected (P.globalSol hP z hz τ)) := by
    rw [heq, mul_div_cancel_left₀ _ hz2.ne']
  have hz_le : P.globalSol hP z hz T 2 ≤ B₂ := by
    have hsum := P.globalSol_predatorSum_le_predatorSumBound hP hz hT
    have hnn := P.globalSol_nonneg hP hz hT 1
    exact (le_add_of_nonneg_left hnn).trans (hsum.trans (le_max_right _ _))
  have hlo := Real.log_le_log (div_pos hc₂_pos hz2)
    (div_le_div_of_nonneg_right (hz_ge T hT) hz2.le)
  have hhi := Real.log_le_log (div_pos (hc₂_pos.trans_le (hz_ge T hT)) hz2)
    (div_le_div_of_nonneg_right hz_le hz2.le)
  rw [hdiv, Real.log_exp] at hlo hhi
  rw [abs_le]
  exact ⟨by linarith [neg_abs_le (Real.log (c₂ / z 2)), le_max_left A₁ A₂,
    show A₁ = |Real.log (c₂ / z 2)| from rfl],
    by linarith [le_abs_self (Real.log (B₂ / z 2)), le_max_right A₁ A₂,
      show A₂ = |Real.log (B₂ / z 2)| from rfl]⟩

/-- **Repair A Completed (Average-Lyapunov Uniform Persistence)**: under `P.IsPositive`, the
repaired Section 6 invasion inequality `0 < a₃ c₂ - a₂ c₃ + a₂ k₂ θ` on `{z = 0}`, and eventual
prey upper bounds `X_hi` with `0 < a₂ c₃ - a₃ (c₂ + (k₂ + X_hi) θ)` along positive planar orbits
on `{y = 0}`, the system is uniformly persistent (`P.IsPersistent hP` and
`Dynamics.Semigroup.IsUniformlyPersistentOn`). -/
theorem isPersistent_of_avgLyapunov_boundary (P : LeslieGowerParams) (hP : P.IsPositive)
    (h2 : 0 < P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta)
    (h_y0 : ∀ (z : Fin 3 → ℝ) (hz : z ∈ nonnegOrthant), z ∈ P.absorbingBall 1 →
      0 < z 0 → z 1 = 0 → 0 < z 2 →
      ∃ X_hi : ℝ, 0 < P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + X_hi) * P.theta) ∧
        ∀ᶠ t in atTop, P.globalSol hP z hz t 0 ≤ X_hi) :
    P.IsPersistent hP := by
  let R_abs := P.ultimateBound + 1
  let K_trap := P.trappingBox (fun _ ↦ R_abs)
  have hKt_comp : IsCompact K_trap := P.isCompact_trappingBox _
  have hKt_sub : K_trap ⊆ P.domainStrip := P.trappingBox_subset_domainStrip hP.k₂_pos _
  obtain ⟨hc0, hc1, hc2⟩ := P.continuousOn_perCapita_domainStrip hP.k₁_pos
  obtain ⟨M0, hM0⟩ := hKt_comp.exists_bound_of_continuousOn (hc0.mono hKt_sub)
  obtain ⟨M1, hM1⟩ := hKt_comp.exists_bound_of_continuousOn (hc1.mono hKt_sub)
  obtain ⟨M2, hM2⟩ := hKt_comp.exists_bound_of_continuousOn (hc2.mono hKt_sub)
  let M_pc := max 0 (max M0 (max M1 M2))
  have hM_nn : 0 ≤ M_pc := le_max_left _ _
  let γ₀ := (2 * M_pc + 1) / P.a₁
  have hγ₀ : 0 < γ₀ := div_pos (by linarith) hP.a₁_pos
  let γ : Fin 3 → ℝ := ![γ₀, 1, 1]
  refine P.isPersistent_of_avgLyapunov_integral_pos hP (γ := γ)
    (by simp [γ, hγ₀]) (by simp [γ]) (by simp [γ]) ?_
  intro z hz_abs hz_bdy
  have hz : z ∈ nonnegOrthant := hz_abs.1
  let s := P.globalSol hP z hz
  have hs_trap : ∀ τ ≥ 0, s τ ∈ K_trap := fun τ hτ ↦ by
    refine P.trappingBox_subset_of_coord_le hP (fun i ↦ ?_) (P.globalSol_mem_trappingBox hP hz hτ)
    have h0 := hz 0; have h1 := hz 1; have h2' := hz 2
    fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue] <;>
      dsimp only [R_abs] <;> linarith [hz_abs.2]
  have hint_pc : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      IntervalIntegrable (fun τ ↦ P.perCapitaPrey (s τ)) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun τ ↦ P.perCapitaSusceptible (s τ)) MeasureTheory.volume a b ∧
      IntervalIntegrable (fun τ ↦ P.perCapitaInfected (s τ)) MeasureTheory.volume a b :=
    fun {a b} ha hab ↦ by
      have hm : ∀ τ ∈ Set.uIcc a b, s τ ∈ P.domainStrip := fun τ hτ ↦ by
        rw [Set.uIcc_of_le hab] at hτ
        exact P.globalSol_mem_domainStrip hP hz (ha.trans hτ.1)
      have hsc : ContinuousOn s (Set.uIcc a b) :=
        (P.globalSol_continuousOn hP hz).mono fun τ hτ ↦ by
          rw [Set.uIcc_of_le hab] at hτ; exact ha.trans hτ.1
      exact ⟨(hc0.comp hsc hm).intervalIntegrable, (hc1.comp hsc hm).intervalIntegrable,
        (hc2.comp hsc hm).intervalIntegrable⟩
  have hcongr_rate : ∀ T ≥ 0,
      (∫ τ in (0 : ℝ)..T, P.avgLyapunovRate γ (P.semiflowMap hP τ z)) =
        γ₀ * (∫ τ in (0 : ℝ)..T, P.perCapitaPrey (s τ)) +
          (∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (s τ)) +
          (∫ τ in (0 : ℝ)..T, P.perCapitaInfected (s τ)) := fun T hT ↦ by
    obtain ⟨hi0, hi1, hi2⟩ := hint_pc le_rfl hT
    have heq : EqOn (fun τ ↦ P.avgLyapunovRate γ (P.semiflowMap hP τ z))
        (fun τ ↦ γ₀ * P.perCapitaPrey (s τ) + P.perCapitaSusceptible (s τ) +
          P.perCapitaInfected (s τ)) (Set.uIcc 0 T) := fun τ hτ ↦ by
      rw [Set.uIcc_of_le hT] at hτ
      dsimp only
      rw [P.semiflowMap_apply_of_mem_of_nonneg hP hz hτ.1]
      simp [avgLyapunovRate_def, γ, s]
    rw [intervalIntegral.integral_congr heq,
      intervalIntegral.integral_add ((hi0.const_mul γ₀).add hi1) hi2,
      intervalIntegral.integral_add (hi0.const_mul γ₀) hi1,
      intervalIntegral.integral_const_mul]
  rcases eq_or_lt_of_le (hz 0) with hz0_eq | hz0_pos
  · refine ⟨1, zero_lt_one, ?_⟩
    have hx0_all : ∀ τ ∈ Set.Icc (0 : ℝ) 1, P.perCapitaPrey (s τ) = P.a₁ := fun τ hτ ↦ by
      have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc zero_le_one
      have hs0 := P.isLocalForwardODESol_coord_zero_eq hP.k₁_pos hloc hτ
      rw [← hz0_eq, zero_mul] at hs0
      simp [perCapitaPrey_def, hs0, s]
    have hge1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
        1 ≤ P.avgLyapunovRate γ (P.semiflowMap hP τ z) := fun τ hτ ↦ by
      rw [P.semiflowMap_apply_of_mem_of_nonneg hP hz hτ.1]
      have hpc0 : P.perCapitaPrey (s τ) = P.a₁ := hx0_all τ hτ
      have hm1 : |P.perCapitaSusceptible (s τ)| ≤ M1 := by
        simpa [Real.norm_eq_abs] using hM1 (s τ) (hs_trap τ hτ.1)
      have hpc1 : |P.perCapitaSusceptible (s τ)| ≤ M_pc :=
        hm1.trans ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hm2 : |P.perCapitaInfected (s τ)| ≤ M2 := by
        simpa [Real.norm_eq_abs] using hM2 (s τ) (hs_trap τ hτ.1)
      have hpc2 : |P.perCapitaInfected (s τ)| ≤ M_pc :=
        hm2.trans ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
      have hγa1 : γ₀ * P.a₁ = 2 * M_pc + 1 := div_mul_cancel₀ _ hP.a₁_pos.ne'
      have hγ0 : γ 0 = γ₀ := rfl
      have hγ1 : γ 1 = 1 := rfl
      have hγ2 : γ 2 = 1 := rfl
      dsimp only [s] at hpc0 hpc1 hpc2
      rw [avgLyapunovRate_def, hγ0, hγ1, hγ2, one_mul, hpc0, hγa1]
      linarith [(abs_le.mp hpc1).1, (abs_le.mp hpc2).1]
    obtain ⟨hi0, hi1, hi2⟩ := hint_pc le_rfl zero_le_one
    have hint_rate : IntervalIntegrable
        (fun τ ↦ P.avgLyapunovRate γ (P.semiflowMap hP τ z)) MeasureTheory.volume 0 1 := by
      refine (((hi0.const_mul γ₀).add hi1).add hi2).congr fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hτ
      rw [P.semiflowMap_apply_of_mem_of_nonneg hP hz hτ.1.le]
      simp [avgLyapunovRate_def, γ, s]
    have hcmp := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one
      intervalIntegrable_const hint_rate hge1
    simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul] at hcmp
    linarith
  · obtain ⟨L₀, hL₀⟩ := P.integral_perCapitaPrey_bdd hP hz hz0_pos
    have hz12_zero : z 1 = 0 ∨ z 2 = 0 := by
      have hm : min (z 1) (z 2) = 0 := by
        rcases min_cases (z 0) (min (z 1) (z 2)) with ⟨h0, _⟩ | ⟨h0, _⟩ <;> linarith [h0, hz_bdy]
      rcases min_cases (z 1) (z 2) with ⟨h1, _⟩ | ⟨h2', _⟩
      · exact Or.inl (by linarith)
      · exact Or.inr (by linarith)
    rcases eq_or_lt_of_le (hz 1) with hz1_eq | hz1_pos
    · rcases eq_or_lt_of_le (hz 2) with hz2_eq | hz2_pos
      · let μ := P.a₂ + P.a₃
        have hμ : 0 < μ := add_pos hP.a₂_pos hP.a₃_pos
        let T := max 1 ((|γ₀ * L₀| + 1) / μ)
        have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        refine ⟨T, hT_pos, ?_⟩
        rw [hcongr_rate T hT_pos.le]
        have hs1 : EqOn (fun τ ↦ P.perCapitaSusceptible (s τ)) (fun _ ↦ P.a₂) (Set.uIcc 0 T) :=
          fun τ hτ ↦ by
            rw [Set.uIcc_of_le hT_pos.le] at hτ
            have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hT_pos.le
            have hy := P.isLocalForwardODESol_coord_one_eq hloc hτ
            have hz' := P.isLocalForwardODESol_coord_two_eq hloc hτ
            rw [← hz1_eq, zero_mul] at hy; rw [← hz2_eq, zero_mul] at hz'
            simp [perCapitaSusceptible_def, hy, hz', s]
        have hs2 : EqOn (fun τ ↦ P.perCapitaInfected (s τ)) (fun _ ↦ P.a₃) (Set.uIcc 0 T) :=
          fun τ hτ ↦ by
            rw [Set.uIcc_of_le hT_pos.le] at hτ
            have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hT_pos.le
            have hy := P.isLocalForwardODESol_coord_one_eq hloc hτ
            have hz' := P.isLocalForwardODESol_coord_two_eq hloc hτ
            rw [← hz1_eq, zero_mul] at hy; rw [← hz2_eq, zero_mul] at hz'
            simp [perCapitaInfected_def, hy, hz', s]
        rw [intervalIntegral.integral_congr hs1, intervalIntegral.integral_congr hs2]
        simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
        have hmul_T : |γ₀ * L₀| + 1 ≤ μ * T := by
          have := (div_le_iff₀ hμ).mp (le_max_right 1 ((|γ₀ * L₀| + 1) / μ))
          linarith
        have hp0 := mul_le_mul_of_nonneg_left (hL₀ T hT_pos.le) hγ₀.le
        dsimp only [μ, s] at *
        linarith [neg_abs_le (γ₀ * L₀)]
      · obtain ⟨C₂, hC₂_nn, hC₂⟩ := P.integral_perCapitaInfected_abs_bdd_of_y_zero hP hz
          hz1_eq.symm hz2_pos
        obtain ⟨X_hi, h6_pos, hev_X⟩ := h_y0 z hz hz_abs hz0_pos hz1_eq.symm hz2_pos
        obtain ⟨Tx_raw, hTx_raw⟩ := eventually_atTop.mp hev_X
        let Tx := max 0 Tx_raw
        have hTx_nn : 0 ≤ Tx := le_max_left _ _
        let μ := (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + X_hi) * P.theta)) / P.c₃
        have hμ : 0 < μ := div_pos h6_pos hP.c₃_pos
        let κ := (P.c₂ + (P.k₂ + X_hi) * P.theta) / P.c₃
        let B_bad := |γ₀ * L₀| + M_pc * Tx + (1 + |κ|) * (2 * C₂) + 1
        let T := Tx + max 1 (B_bad / μ)
        have hT_ge : Tx ≤ T := le_add_of_nonneg_right (le_trans zero_le_one (le_max_left _ _))
        have hT_pos : 0 < T := by linarith [le_max_left 1 (B_bad / μ)]
        refine ⟨T, hT_pos, ?_⟩
        rw [hcongr_rate T hT_pos.le]
        obtain ⟨_, hi1_a, _⟩ := hint_pc le_rfl hTx_nn
        obtain ⟨_, hi1_b, hi2_b⟩ := hint_pc hTx_nn hT_ge
        have hsplit1 := (intervalIntegral.integral_add_adjacent_intervals hi1_a hi1_b).symm
        have hpre_bd : -(M_pc * Tx) ≤ ∫ τ in (0 : ℝ)..Tx, P.perCapitaSusceptible (s τ) := by
          have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := Tx)
            (C := M_pc) fun τ hτ ↦ by
              rw [Set.uIoc_of_le hTx_nn] at hτ
              exact (hM1 (s τ) (hs_trap τ hτ.1.le)).trans
                ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _)))
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hTx_nn), sub_zero] at hnorm
          linarith [(abs_le.mp hnorm).1]
        have hface_ineq : ∀ τ ∈ Set.Icc Tx T,
            μ + κ * P.perCapitaInfected (s τ) ≤ P.perCapitaSusceptible (s τ) := fun τ hτ ↦ by
          have hτ_nn : 0 ≤ τ := hTx_nn.trans hτ.1
          have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hτ_nn
          have hy0 : s τ 1 = 0 := by
            have := P.isLocalForwardODESol_coord_one_eq hloc ⟨hτ_nn, le_rfl⟩
            rwa [← hz1_eq, zero_mul] at this
          have hx_le : s τ 0 ≤ X_hi := hTx_raw τ ((le_max_right _ _).trans hτ.1)
          have hs_nn := P.globalSol_mem_nonnegOrthant hP hz hτ_nn
          have hk₂s : 0 < P.k₂ + s τ 0 := add_pos_of_pos_of_nonneg hP.k₂_pos (hs_nn 0)
          have hident : P.perCapitaSusceptible (s τ) - (μ + κ * P.perCapitaInfected (s τ)) =
              P.theta * (X_hi - s τ 0) * s τ 2 / (P.k₂ + s τ 0) := by
            simp only [perCapitaSusceptible_def, perCapitaInfected_def, hy0, zero_add, mul_zero,
              μ, κ]
            field_simp [hP.c₃_pos.ne', hk₂s.ne']; ring
          have hnonneg : 0 ≤ P.theta * (X_hi - s τ 0) * s τ 2 / (P.k₂ + s τ 0) :=
            div_nonneg (mul_nonneg (mul_nonneg hP.theta_pos.le (sub_nonneg.mpr hx_le)) (hs_nn 2))
              hk₂s.le
          linarith
        have htail_ge : μ * (T - Tx) + κ * (∫ τ in Tx..T, P.perCapitaInfected (s τ)) ≤
            ∫ τ in Tx..T, P.perCapitaSusceptible (s τ) := by
          have hcmp := intervalIntegral.integral_mono_on hT_ge
            (intervalIntegrable_const.add (hi2_b.const_mul κ)) hi1_b hface_ineq
          rw [intervalIntegral.integral_add intervalIntegrable_const (hi2_b.const_mul κ),
            intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
            smul_eq_mul, mul_comm (T - Tx) μ] at hcmp
          exact hcmp
        obtain ⟨_, _, hi2_a⟩ := hint_pc le_rfl hTx_nn
        have hsplit2 := (intervalIntegral.integral_add_adjacent_intervals hi2_a hi2_b).symm
        have hI2_tail : |∫ τ in Tx..T, P.perCapitaInfected (s τ)| ≤ 2 * C₂ := by
          have h1 := hC₂ Tx hTx_nn; have h2' := hC₂ T hT_pos.le
          dsimp only [s] at hsplit2 ⊢
          rw [abs_le] at h1 h2' ⊢; constructor <;> linarith [hsplit2]
        have hκ_bd : -(|κ| * (2 * C₂)) ≤ κ * (∫ τ in Tx..T, P.perCapitaInfected (s τ)) := by
          have habs : |κ * (∫ τ in Tx..T, P.perCapitaInfected (s τ))| ≤ |κ| * (2 * C₂) := by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left hI2_tail (abs_nonneg κ)
          have hna := neg_abs_le (κ * (∫ τ in Tx..T, P.perCapitaInfected (s τ)))
          linarith
        have hI2_tot : -C₂ ≤ ∫ τ in (0 : ℝ)..T, P.perCapitaInfected (s τ) :=
          (abs_le.mp (hC₂ T hT_pos.le)).1
        have hp0 := mul_le_mul_of_nonneg_left (hL₀ T hT_pos.le) hγ₀.le
        have hμ_T : B_bad ≤ μ * (T - Tx) := by
          have hdiff : T - Tx = max 1 (B_bad / μ) := by dsimp [T]; ring
          rw [hdiff]
          have := (div_le_iff₀ hμ).mp (le_max_right 1 (B_bad / μ))
          linarith
        dsimp only [B_bad, s] at *
        linarith [neg_abs_le (γ₀ * L₀), hC₂_nn, abs_nonneg κ,
          mul_nonneg (abs_nonneg κ) hC₂_nn]
    · have hz2_eq : z 2 = 0 := hz12_zero.resolve_left hz1_pos.ne'
      obtain ⟨C₁, hC₁_nn, hC₁⟩ := P.integral_perCapitaSusceptible_abs_bdd_of_z_zero hP hz
        hz1_pos hz2_eq
      let μ := (P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta) / P.c₂
      have hμ : 0 < μ := div_pos h2 hP.c₂_pos
      let κ := (P.c₃ - P.k₂ * P.theta) / P.c₂
      let B_bad := |γ₀ * L₀| + (1 + |κ|) * C₁ + 1
      let T := max 1 (B_bad / μ)
      have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      refine ⟨T, hT_pos, ?_⟩
      rw [hcongr_rate T hT_pos.le]
      obtain ⟨_, hi1, hi2⟩ := hint_pc le_rfl hT_pos.le
      have hface_ineq : ∀ τ ∈ Set.Icc (0 : ℝ) T,
          μ + κ * P.perCapitaSusceptible (s τ) ≤ P.perCapitaInfected (s τ) := fun τ hτ ↦ by
        have hloc := (P.globalSol_isGlobalForwardODESol hP hz).restrict_Icc hT_pos.le
        have hz0 : s τ 2 = 0 := by
          have := P.isLocalForwardODESol_coord_two_eq hloc hτ
          rwa [hz2_eq, zero_mul] at this
        have hs_nn := P.globalSol_mem_nonnegOrthant hP hz hτ.1
        have hk₂s : 0 < P.k₂ + s τ 0 := add_pos_of_pos_of_nonneg hP.k₂_pos (hs_nn 0)
        have hident : P.perCapitaInfected (s τ) - (μ + κ * P.perCapitaSusceptible (s τ)) =
            P.theta * s τ 0 * s τ 1 / (P.k₂ + s τ 0) := by
          simp only [perCapitaSusceptible_def, perCapitaInfected_def, hz0, add_zero, mul_zero,
            sub_zero, μ, κ]
          field_simp [hP.c₂_pos.ne', hk₂s.ne']; ring
        have hnonneg : 0 ≤ P.theta * s τ 0 * s τ 1 / (P.k₂ + s τ 0) :=
          div_nonneg (mul_nonneg (mul_nonneg hP.theta_pos.le (hs_nn 0)) (hs_nn 1)) hk₂s.le
        linarith
      have hint_ge : μ * T + κ * (∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (s τ)) ≤
          ∫ τ in (0 : ℝ)..T, P.perCapitaInfected (s τ) := by
        have hcmp := intervalIntegral.integral_mono_on hT_pos.le
          (intervalIntegrable_const.add (hi1.const_mul κ)) hi2 hface_ineq
        rw [intervalIntegral.integral_add intervalIntegrable_const (hi1.const_mul κ),
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
          sub_zero, smul_eq_mul, mul_comm T μ] at hcmp
        exact hcmp
      have hI1 := hC₁ T hT_pos.le
      have hκ_bd : -(|κ| * C₁) ≤ κ * (∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (s τ)) := by
        have habs : |κ * (∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (s τ))| ≤ |κ| * C₁ := by
          dsimp only [s]; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hI1 (abs_nonneg κ)
        have hna := neg_abs_le (κ * (∫ τ in (0 : ℝ)..T, P.perCapitaSusceptible (s τ)))
        linarith
      have hp0 := mul_le_mul_of_nonneg_left (hL₀ T hT_pos.le) hγ₀.le
      have hμ_T : B_bad ≤ μ * T := by
        have := (div_le_iff₀ hμ).mp (le_max_right 1 (B_bad / μ))
        linarith
      dsimp only [B_bad, s] at *
      linarith [neg_abs_le (γ₀ * L₀), (abs_le.mp hI1).1]

/-- **Repair A under planar `{y = 0}` equilibrium convergence**: if
`0 < a₃ c₂ - a₂ c₃ + a₂ k₂ θ`, every positive equilibrium `E₆(x₆)` satisfies `m₂₂(E₆(x₆)) > 0`,
and every positive planar trajectory on `{y = 0, x > 0, z > 0}` converges to some equilibrium
`E₆(x₆)` (`x₆ > 0`), then `P.IsPersistent hP` holds. -/
theorem isPersistent_of_avgLyapunov_eqSix_tendsto (P : LeslieGowerParams) (hP : P.IsPositive)
    (h2 : 0 < P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta)
    (h6 : ∀ x₆ > 0, P.vectorField (P.eqSix x₆) = 0 →
      0 < P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆)
    (htend : ∀ (z : Fin 3 → ℝ) (hz : z ∈ nonnegOrthant),
      0 < z 0 → z 1 = 0 → 0 < z 2 →
      ∃ x₆ > 0, P.vectorField (P.eqSix x₆) = 0 ∧
        Tendsto (P.globalSol hP z hz) atTop (𝓝 (P.eqSix x₆))) :
    P.IsPersistent hP := by
  refine P.isPersistent_of_avgLyapunov_boundary hP h2 fun z hz _ hz0 hz1 hz2 ↦ ?_
  obtain ⟨x₆, hx₆, hvf₆, hlim⟩ := htend z hz hz0 hz1 hz2
  have hm22 := h6 x₆ hx₆ hvf₆
  have hhk₂ : 0 < x₆ + P.k₂ := by linarith [hP.k₂_pos]
  have hnum : 0 < P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta) := by
    have heq : (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta)) / P.c₃ =
        P.a₂ - P.c₂ * P.eqSixZ x₆ / (x₆ + P.k₂) - P.theta * P.eqSixZ x₆ := by
      rw [eqSixZ_def]; field_simp [hP.c₃_pos.ne', hhk₂.ne']; ring
    exact (div_pos_iff_of_pos_right hP.c₃_pos).mp (heq.symm ▸ hm22)
  let δ := (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta)) / (2 * P.a₃ * P.theta)
  have hδ : 0 < δ := div_pos hnum (mul_pos (mul_pos two_pos hP.a₃_pos) hP.theta_pos)
  refine ⟨x₆ + δ, ?_, ?_⟩
  · have hmul : P.a₃ * P.theta * δ =
        (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + x₆) * P.theta)) / 2 := by
      dsimp [δ]; field_simp [hP.a₃_pos.ne', hP.theta_pos.ne']
    linarith
  · have hlim0 : Tendsto (fun t ↦ P.globalSol hP z hz t 0) atTop (𝓝 x₆) := by
      have hc := ((continuous_apply 0).continuousAt (x := P.eqSix x₆)).tendsto.comp hlim
      simpa only [Function.comp_def, eqSix_apply_zero] using hc
    exact (hlim0.eventually (Iio_mem_nhds (lt_add_of_pos_right x₆ hδ))).mono fun _ ht ↦ ht.le

/-- **Unconditional Average-Lyapunov Uniform Persistence (`Repair A` without ruling out boundary
limit cycles)**: under `P.IsPositive`, if `0 < a₃ c₂ - a₂ c₃ + a₂ k₂ θ` and
`0 < a₂ c₃ - a₃ (c₂ + (k₂ + a₁ / b₁) θ)`, then `P.IsPersistent hP` holds unconditionally. -/
theorem isPersistent_of_avgLyapunov_unconditional (P : LeslieGowerParams) (hP : P.IsPositive)
    (h2 : 0 < P.a₃ * P.c₂ - P.a₂ * P.c₃ + P.a₂ * P.k₂ * P.theta)
    (h6_cap : 0 < P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + P.a₁ / P.b₁) * P.theta)) :
    P.IsPersistent hP := by
  let δ := (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + P.a₁ / P.b₁) * P.theta)) / (2 * P.a₃ * P.theta)
  have hδ : 0 < δ := div_pos h6_cap (mul_pos (mul_pos two_pos hP.a₃_pos) hP.theta_pos)
  obtain ⟨T_x, _, hT_x⟩ := P.eventually_prey_le hP hδ
  refine P.isPersistent_of_avgLyapunov_boundary hP h2 fun z hz _ _ _ _ ↦ ⟨P.a₁ / P.b₁ + δ, ?_, ?_⟩
  · have hmul : P.a₃ * P.theta * δ =
        (P.a₂ * P.c₃ - P.a₃ * (P.c₂ + (P.k₂ + P.a₁ / P.b₁) * P.theta)) / 2 := by
      dsimp [δ]; field_simp [hP.a₃_pos.ne', hP.theta_pos.ne']
    linarith
  · exact eventually_atTop.mpr ⟨T_x, fun t ht ↦ hT_x z hz t ht⟩

end LeslieGowerParams

/-- **Concrete Repair A Uniform Persistence Witness on Table 2 `paramS1`**: `paramS1` satisfies
`IsPersistent` (established via `isPersistent_of_avgLyapunov_unconditional`). -/
theorem isPersistent_paramS1 :
    paramS1.IsPersistent paramS1_isBiological.isPositive := by
  refine paramS1.isPersistent_of_avgLyapunov_unconditional paramS1_isBiological.isPositive ?_ ?_
  · simp only [paramS1_a₂, paramS1_a₃, paramS1_c₂, paramS1_c₃, paramS1_k₂, paramS1_theta]; norm_num
  · simp only [paramS1_a₁, paramS1_a₂, paramS1_a₃, paramS1_b₁, paramS1_c₂, paramS1_c₃, paramS1_k₂,
      paramS1_theta]; norm_num

/-- `paramS1.semiflowMap` is uniformly persistent (`liminf > ε > 0`) on `nonnegOrthant` with
respect to `s ↦ min (s 0) (min (s 1) (s 2))`. -/
theorem isUniformlyPersistentOn_paramS1 :
    Dynamics.Semigroup.IsUniformlyPersistentOn
      (paramS1.semiflowMap paramS1_isBiological.isPositive) nonnegOrthant
      (fun s ↦ min (s 0) (min (s 1) (s 2))) :=
  isPersistent_paramS1.isUniformlyPersistentOn

end Papers.arxiv_1706_09144
