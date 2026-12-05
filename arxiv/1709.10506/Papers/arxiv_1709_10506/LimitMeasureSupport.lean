module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1709_10506.CylinderSupport
public import Papers.arxiv_1709_10506.EmpiricalConvergence
public import Papers.arxiv_1709_10506.ShellTrajectory

import Mathlib.Analysis.SpecialFunctions.Exp
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Support Properties of the Stationary Limit Measure `P_p` (`Theorem 7.2` & `Theorem 1.3`)

Formalizes (under standard Lean axioms) Theorem 7.2 (`\label{thm:oneended2}`, `localweak.tex`)
and Theorem 1.3 (`\label{thm:oneended}`, `intro.tex`) of `arXiv:1709.10506`:

1. **Infinite-tree support and DFS cylinder positivity**:
   - `ae_isInfiniteTree_limitTreeMeasure`: `limitTreeMeasure p` is supported on infinite trees for
     every `0 < p ≤ 1`.
   - `limitTreeMeasure_real_treeBall_pos_of_lt_one` and
     `limitTreeMeasure_real_treeBall_eq_pos_of_treeHeight_eq`: for `0 < p < 1`, every finite
     rooted tree `[S₀, x₀]` of height `h` satisfies `P_p({[T, o] : [T, o]_h = [S₀, x₀]}) > 0`.
2. **Exponential root-degree tails**:
   - `exists_limitTreeMeasure_rootDeg_ge_le_uniform` (`0 < p₀ ≤ p ≤ 1`) and
     `exists_limitTreeMeasure_rootDeg_ge_le`: there exist `C, c > 0` such that
     `P_p({[T, o] : deg_T(o) ≥ k}) ≤ C * exp(-c * k)` for all `k ≥ 1`.
3. **One-endedness (`Theorem 7.2` and `Theorem 1.3`)**:
   - `ae_isOneEndedTree_limitTreeMeasure`: for every `0 < p ≤ 1`,
     `∀ᵐ x ∂(limitTreeMeasure p : Measure RootedTreeClass), IsOneEndedTree x`.
   - `exists_limitTreeMeasure_oneEnded_lt_one`: bundled `Theorem 7.2` / `Theorem 1.3` statement.

## Source correspondence

- `localweak.tex` (`arXiv:1709.10506`, §7, Theorem 7.2
  `\label{thm:oneended2}`, lines 75–76, and §7.2, lines 122–162).
- `intro.tex` (`arXiv:1709.10506`, §1.1, Theorem 1.3
  `\label{thm:oneended}`, lines 43–47).

## Formalization notes

- As witnessed in `CylinderSupport.lean` (`invariant_treeBall_two_pathTreeClass_one_eq_zero`,
  `invariant_one_treeBall_three_midPath6Class_eq_zero`), the cylinder-positivity clause of
  Theorem 7.2 and Theorem 1.3 requires the height equality `treeHeight S₀ = h` (rather than
  `diameter ≤ h`) and `0 < p < 1` (at `p = 1`, `midPath6Class` has height `3` and mass `0`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Infinite-Tree Support, Cylinder Positivity, and Exponential Root-Degree Tails -/

section BasicSupportAndTails

/-- For every `0 < p ≤ 1`, `limitTreeMeasure p` is supported on infinite rooted trees. -/
theorem ae_isInfiniteTree_limitTreeMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂(limitTreeMeasure p : Measure RootedTreeClass), IsInfiniteTree x :=
  invariant_isInfiniteTree_ae hp0 hp1 _ (invariant_limitTreeMeasure hp0 hp1)

/-- **Theorem 7.2 / Theorem 1.3 cylinder positivity (`0 < p < 1`)**: for every finite rooted tree
`s₀` of height `h := treeHeight s₀`, `limitTreeMeasure p` gives positive measure to
`{x | treeBall h x = s₀}`. -/
theorem limitTreeMeasure_real_treeBall_pos_of_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s₀ : RootedTreeClass} (hs₀ : IsFiniteTree s₀) :
    0 < (limitTreeMeasure p : Measure RootedTreeClass).real
      {x : RootedTreeClass | treeBall (treeHeight s₀) x = s₀} :=
  invariant_real_treeBall_pos_of_lt_one hp0 hp1 _ (invariant_limitTreeMeasure hp0 hp1.le) hs₀

/-- Explicit-height variant of `limitTreeMeasure_real_treeBall_pos_of_lt_one` when
`treeHeight s₀ = h`. -/
theorem limitTreeMeasure_real_treeBall_eq_pos_of_treeHeight_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {s₀ : RootedTreeClass} (hs₀ : IsFiniteTree s₀) {h : ℕ} (hh : treeHeight s₀ = h) :
    0 < (limitTreeMeasure p : Measure RootedTreeClass).real
      {x : RootedTreeClass | treeBall h x = s₀} :=
  invariant_real_treeBall_eq_pos_of_treeHeight_eq hp0 hp1 _
    (invariant_limitTreeMeasure hp0 hp1.le) hs₀ hh

/-- **Exponential tail of root degree (`Theorem 1.3`, uniform in `p ∈ [p₀, 1]`)**:
given `0 < p₀`, there exist `C, c > 0` depending only on `p₀` such that for all
`p₀ ≤ p ≤ 1` and `k ≥ 1`, `(limitTreeMeasure p).real {x | k ≤ rootDeg x} ≤ C * exp(-c * k)`. -/
theorem exists_limitTreeMeasure_rootDeg_ge_le_uniform {p₀ : ℝ} (hp₀ : 0 < p₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {p : ℝ}, p₀ ≤ p → p ≤ 1 → ∀ {k : ℕ}, 1 ≤ k →
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} ≤
        C * Real.exp (-c * (k : ℝ)) := by
  obtain ⟨C₀, α, hC₀, hα, htail⟩ := limitTreeMeasure_maxBallDeg_ge_le hp₀
  refine ⟨C₀ * (2 / α) * Real.exp (3 * α), α / 2, by positivity, by positivity,
    fun {p} hp_ge hp1 {k} hk ↦ ?_⟩
  have hmono : (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} ≤
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ maxBallDeg 1 x} :=
    measureReal_mono (fun x (hx : k ≤ rootDeg x) ↦
      hx.trans (maxBallDeg_zero x ▸ maxBallDeg_mono (by omega) x)) (measure_ne_top _ _)
  have hk_bound := htail hp_ge hp1 le_rfl hk
  have hpoly_eq : ((((k : ℝ) + 1) ^ (1 + 1) - 1) / (k : ℝ)) = (k : ℝ) + 2 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp; ring
  have hk2_le : ((k : ℝ) + 2) ≤ (2 / α) * Real.exp ((α / 2) * ((k : ℝ) + 2)) := by
    have hlin : (α / 2) * ((k : ℝ) + 2) ≤ Real.exp ((α / 2) * ((k : ℝ) + 2)) := by
      linarith [Real.add_one_le_exp ((α / 2) * ((k : ℝ) + 2))]
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / α)
    have heq : (2 / α) * ((α / 2) * ((k : ℝ) + 2)) = (k : ℝ) + 2 := by
      have : α ≠ 0 := hα.ne'; field_simp
    rwa [heq] at hmul
  have hexp_comb : ((k : ℝ) + 2) * Real.exp (α * (2 - (k : ℝ))) ≤
      (2 / α * Real.exp (3 * α)) * Real.exp (-(α / 2) * (k : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_right hk2_le (Real.exp_pos (α * (2 - (k : ℝ)))).le
    refine h1.trans_eq ?_
    rw [mul_assoc, ← Real.exp_add, mul_assoc, ← Real.exp_add]
    exact congr_arg (fun z ↦ (2 / α) * Real.exp z) (by ring)
  calc (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x}
      ≤ C₀ * ((((k : ℝ) + 1) ^ (1 + 1) - 1) / (k : ℝ)) * Real.exp (α * (2 - (k : ℝ))) :=
          hmono.trans hk_bound
    _ = C₀ * (((k : ℝ) + 2) * Real.exp (α * (2 - (k : ℝ)))) := by rw [hpoly_eq]; ring
    _ ≤ C₀ * ((2 / α * Real.exp (3 * α)) * Real.exp (-(α / 2) * (k : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_comb hC₀.le
    _ = (C₀ * (2 / α) * Real.exp (3 * α)) * Real.exp (-(α / 2) * (k : ℝ)) := by ring

/-- **Exponential tail of root degree (`Theorem 1.3`, `intro.tex:45-46`)**: for every
`0 < p ≤ 1`, there exist `C, c > 0` such that `(limitTreeMeasure p).real {x | k ≤ rootDeg x} ≤
C * exp(-c * k)` for all `k ≥ 1`. -/
theorem exists_limitTreeMeasure_rootDeg_ge_le {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k →
      (limitTreeMeasure p : Measure RootedTreeClass).real {x | k ≤ rootDeg x} ≤
        C * Real.exp (-c * (k : ℝ)) := by
  obtain ⟨C, c, hC, hc, h⟩ := exists_limitTreeMeasure_rootDeg_ge_le_uniform hp0
  exact ⟨C, c, hC, hc, fun {_} hk ↦ h le_rfl hp1 hk⟩

end BasicSupportAndTails

/-! ### 2. One-Ended Support of `P_p` (`Theorem 7.2` and `Theorem 1.3`) -/

section OneEndedSupport

private lemma treeBGRWLaw_real_eq_integral_dirac (P : Measure RootedTreeClass)
    (p : ℝ) {E : Set (ℕ → RootedTreeClass)} (hE : MeasurableSet E) :
    (treeBGRWLaw P p).real E = ∫ x, (treeBGRWLaw (Measure.dirac x) p).real E ∂P := by
  have hm_law : Measurable (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p) := by
    have heq : (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x) =
        fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p := funext fun x ↦ by
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    exact heq ▸ (treeBGRWKernel p).markovChainKernel.measurable
  have hmE : Measurable (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p E) := by
    have heq : (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x E) =
        fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p E := funext fun x ↦ by
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    exact heq ▸ Kernel.measurable_coe _ hE
  rw [Measure.real, treeBGRWLaw_eq_bind_dirac, Measure.bind_apply hE hm_law.aemeasurable,
    ← integral_toReal hmE.aemeasurable
      (ae_of_all _ fun x ↦ measure_lt_top (treeBGRWLaw (Measure.dirac x) p) E)]
  rfl

private lemma measurable_treeBGRWLaw_dirac_real_event (p : ℝ)
    {E : Set (ℕ → RootedTreeClass)} (hE : MeasurableSet E) :
    Measurable (fun x : RootedTreeClass ↦ (treeBGRWLaw (Measure.dirac x) p).real E) := by
  have hmE : Measurable (fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p E) := by
    have heq : (fun x : RootedTreeClass ↦ (treeBGRWKernel p).markovChainKernel x E) =
        fun x : RootedTreeClass ↦ treeBGRWLaw (Measure.dirac x) p E := funext fun x ↦ by
      rw [treeBGRWLaw_def, Kernel.markovChainKernel_apply]
    exact heq ▸ Kernel.measurable_coe _ hE
  exact hmE.ennreal_toReal

private lemma integrable_treeBGRWLaw_dirac_real_event (P : Measure RootedTreeClass)
    [IsProbabilityMeasure P] (p : ℝ) {E : Set (ℕ → RootedTreeClass)} (hE : MeasurableSet E) :
    Integrable (fun x : RootedTreeClass ↦ (treeBGRWLaw (Measure.dirac x) p).real E) P :=
  Integrable.of_bound (measurable_treeBGRWLaw_dirac_real_event p hE).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one)

private lemma dirac_compl_oneEndedShell_le {p C β : ℝ} (hC : 0 < C)
    (heta : ∀ (s₀ : BGRWState) {y : ℕ}, y ∈ s₀.verts →
      (bgrwStateLaw s₀ p).real {η | etaHit y η < ⊤} ≤
        C * Real.exp (-β * (s₀.distNat s₀.posNat y : ℝ)))
    {x : RootedTreeClass} (hx_inf : IsInfiniteTree x) {s ℓ n : ℕ} (hs1 : 1 ≤ s) (hsℓ : s < ℓ) :
    (treeBGRWLaw (Measure.dirac x) p).real {ω | ω n ∉ oneEndedShell s} ≤
      (treeBGRWLaw (Measure.dirac x) p).real {ω | (n : WithTop ℕ) < tauPath ℓ ω} +
        C * Real.exp (-β * ((ℓ - s : ℕ) : ℝ)) := by
  let s₀ := repBGRWState x
  have hs₀_inf : ¬ IsFiniteBGRW s₀ := by
    intro hs₀_fin
    exact (not_isFiniteTree_iff.mpr hx_inf)
      (repBGRWState_toTreeClass x ▸ (isFiniteTree_toTreeClass_iff s₀).mpr hs₀_fin)
  let M : (ℕ → BGRWState) → (ℕ → RootedTreeClass) := fun ω t ↦ (ω t).toTreeClass
  have hM : Measurable M := measurable_pi_iff.mpr fun t ↦
    measurable_toTreeClass.comp (measurable_pi_apply t)
  have hE_m : MeasurableSet {ω : ℕ → RootedTreeClass | ω n ∉ oneEndedShell s} :=
    (measurableSet_oneEndedShell s).compl.preimage (measurable_pi_apply n)
  have hT_m : MeasurableSet {ω : ℕ → RootedTreeClass | (n : WithTop ℕ) < tauPath ℓ ω} := by
    rw [show {ω : ℕ → RootedTreeClass | (n : WithTop ℕ) < tauPath ℓ ω} =
        {ω : ℕ → RootedTreeClass | tauPath ℓ ω ≤ (n : WithTop ℕ)}ᶜ by
      ext ω; simp only [mem_compl_iff, mem_ofPred_eq, not_le]]
    exact (measurableSet_tauPath_le ℓ n).compl
  rw [treeBGRWLaw_dirac_eq_map_bgrwStateLaw_rep x p, Measure.real, Measure.real,
    Measure.map_apply hM hE_m, Measure.map_apply hM hT_m]
  let A : ℕ → ℕ → Set (ℕ → BGRWState) := fun m y ↦
    {ω | (∀ k < m, treeBall ℓ (ω k).toTreeClass ≠ pathTreeClass ℓ) ∧
      treeBall ℓ (ω m).toTreeClass = pathTreeClass ℓ ∧
      tipPathAnc (ω m) ℓ (ℓ - s) = y}
  let B : ℕ → Set (ℕ → BGRWState) := fun y ↦ {η | etaHit y η < ⊤}
  let F : ℕ → ℕ → Set (ℕ → BGRWState) := fun m y ↦ A m y ∩ (fun ω k ↦ ω (m + k)) ⁻¹' B y
  have hm_ball : MeasurableSet {z : RootedTreeClass | treeBall ℓ z = pathTreeClass ℓ} :=
    measurableSet_setOf_treeBall_eq ℓ (pathTreeClass ℓ)
  have hA_filt : ∀ m y : ℕ, MeasurableSet[bgrwFiltration m] (A m y) := fun m y ↦ by
    have hpre : ∀ k ≤ m, MeasurableSet[bgrwFiltration m]
        {ω : ℕ → BGRWState | treeBall ℓ (ω k).toTreeClass ≠ pathTreeClass ℓ} := fun k hkm ↦
      (measurable_toTreeClass hm_ball.compl).preimage
        ((adapted_bgrwFiltration k).mono (bgrwFiltration.mono hkm) le_rfl)
    have h0 : MeasurableSet[bgrwFiltration m]
        {ω : ℕ → BGRWState | ∀ k < m, treeBall ℓ (ω k).toTreeClass ≠ pathTreeClass ℓ} := by
      have heq : {ω : ℕ → BGRWState | ∀ k < m, treeBall ℓ (ω k).toTreeClass ≠ pathTreeClass ℓ} =
          ⋂ k ∈ Finset.range m,
            {ω : ℕ → BGRWState | treeBall ℓ (ω k).toTreeClass ≠ pathTreeClass ℓ} := by
        ext ω; simp [Finset.mem_range]
      rw [heq]
      exact @Finset.measurableSet_biInter _ _ (bgrwFiltration m) _ (Finset.range m) fun k hk ↦
        hpre k (Finset.mem_range.mp hk).le
    have h1 : MeasurableSet[bgrwFiltration m]
        {ω : ℕ → BGRWState | treeBall ℓ (ω m).toTreeClass = pathTreeClass ℓ} :=
      (measurable_toTreeClass hm_ball).preimage (adapted_bgrwFiltration m)
    have h2 : MeasurableSet[bgrwFiltration m]
        {ω : ℕ → BGRWState | tipPathAnc (ω m) ℓ (ℓ - s) = y} :=
      ((measurable_tipPathAnc ℓ (ℓ - s)) (measurableSet_singleton y)).preimage
        (adapted_bgrwFiltration m)
    exact @MeasurableSet.inter _ (bgrwFiltration m) _ _ h0
      (@MeasurableSet.inter _ (bgrwFiltration m) _ _ h1 h2)
  have hA_meas : ∀ m y : ℕ, MeasurableSet (A m y) := fun m y ↦
    bgrwFiltration.le m _ (hA_filt m y)
  have hB_meas : ∀ y : ℕ, MeasurableSet (B y) := fun y ↦ by
    have heq : B y = ⋃ T : ℕ, {η : ℕ → BGRWState | etaHit y η ≤ (T : ℕ∞)} := by
      ext η; simp only [B, mem_ofPred_eq, mem_iUnion, etaHit_lt_top_iff, etaHit_le_coe_iff]
      exact ⟨fun ⟨t, ht1, ht⟩ ↦ ⟨t, t, ht1, le_rfl, ht⟩, fun ⟨_, t, ht1, _, ht⟩ ↦ ⟨t, ht1, ht⟩⟩
    rw [heq]
    exact MeasurableSet.iUnion (measurableSet_etaHit_le_coe y)
  have hF_meas : ∀ m y : ℕ, MeasurableSet (F m y) := fun m y ↦
    (hA_meas m y).inter ((hB_meas y).preimage (measurable_pi_iff.mpr fun k ↦ measurable_pi_apply _))
  let R_ev : Set (ℕ → BGRWState) :=
    M ⁻¹' {ω : ℕ → RootedTreeClass | (n : WithTop ℕ) < tauPath ℓ ω} ∪
      ⋃ m ∈ Finset.range (n + 1), ⋃ y : ℕ, F m y
  have hae_sub : ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      ω ∈ M ⁻¹' {ω | ω n ∉ oneEndedShell s} → ω ∈ R_ev := by
    have hvalid : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ∀ t : ℕ, IsValidBGRWStep (ω t) (ω (t + 1)) := by
      rw [bgrwStateLaw_def]
      exact ae_bgrwLaw_isValidBGRWStep p (Measure.dirac s₀)
    filter_upwards [bgrwStateLaw_ae_zero s₀ p, hvalid] with ω h0 hv hEω
    by_cases hTω : (n : WithTop ℕ) < tauPath ℓ (M ω)
    · exact Or.inl hTω
    · refine Or.inr ?_
      have hτ_le : tauPath ℓ (M ω) ≤ (n : WithTop ℕ) := not_lt.mp hTω
      obtain ⟨m, hmτ, hball_m, hmin_m⟩ :=
        tauPath_eq_natCast_of_lt_top (lt_of_le_of_lt hτ_le (WithTop.natCast_lt_top n))
      have hmn : m ≤ n := by
        rw [hmτ] at hτ_le
        exact Nat.cast_le.mp hτ_le
      let y := tipPathAnc (ω m) ℓ (ℓ - s)
      have hAω : ω ∈ A m y := ⟨hmin_m, hball_m, rfl⟩
      have hback : ¬ ∀ t : ℕ, m ≤ t → t ≤ n → (ω t).posNat ≠ y := by
        intro hno
        exact hEω (mem_oneEndedShell_of_path_no_backtrack hv (h0 ▸ hs₀_inf) hs1 hsℓ hmn
          hball_m hno)
      push Not at hback
      obtain ⟨t, hmt, _, hty⟩ := hback
      have hanc := tipPathAnc_mem_and_distNat hball_m (by omega : ℓ - s ≤ ℓ)
      have hne_m : t ≠ m := fun htm ↦ by
        have h0d := hanc.2
        dsimp only [y] at hty
        subst htm
        rw [← hty, (ω t).distNat_self] at h0d
        omega
      have hBω : (fun k ↦ ω (m + k)) ∈ B y := etaHit_lt_top_iff.mpr
        ⟨t - m, by omega, by simpa [Nat.add_sub_cancel' hmt] using hty⟩
      exact mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_le hmn),
        mem_iUnion.mpr ⟨y, hAω, hBω⟩⟩
  have hmono_ae : bgrwStateLaw s₀ p (M ⁻¹' {ω | ω n ∉ oneEndedShell s}) ≤
      bgrwStateLaw s₀ p R_ev := measure_mono_ae hae_sub
  let c_bnd : ℝ≥0∞ := ENNReal.ofReal (C * Real.exp (-β * ((ℓ - s : ℕ) : ℝ)))
  have hF_le : ∀ m y : ℕ, bgrwStateLaw s₀ p (F m y) ≤ c_bnd * bgrwStateLaw s₀ p (A m y) :=
    fun m y ↦ by
      dsimp only [F]
      rw [bgrwStateLaw_def,
        bgrwLaw_inter_shift_eq_setLIntegral (Measure.dirac s₀) p m (hA_filt m y) (hB_meas y),
        ← bgrwStateLaw_def]
      calc ∫⁻ ω in A m y, bgrwStateLaw (ω m) p (B y) ∂bgrwStateLaw s₀ p
          ≤ ∫⁻ _ in A m y, c_bnd ∂bgrwStateLaw s₀ p := by
            refine setLIntegral_mono' (hA_meas m y) fun ω hω ↦ ?_
            have hanc := tipPathAnc_mem_and_distNat hω.2.1 (by omega : ℓ - s ≤ ℓ)
            rw [hω.2.2] at hanc
            have hreal := heta (ω m) hanc.1
            rw [hanc.2] at hreal
            have hr := ENNReal.ofReal_le_ofReal hreal
            rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ _)] at hr
        _ = c_bnd * bgrwStateLaw s₀ p (A m y) := setLIntegral_const _ _
  have hdisj_y : ∀ m : ℕ, Pairwise (fun y₁ y₂ : ℕ ↦ Disjoint (A m y₁) (A m y₂)) :=
    fun m y₁ y₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro ω h1 h2
      exact hne (h1.2.2.symm.trans h2.2.2)
  have hdisj_Fy : ∀ m : ℕ, Pairwise (fun y₁ y₂ : ℕ ↦ Disjoint (F m y₁) (F m y₂)) :=
    fun m y₁ y₂ hne ↦ (hdisj_y m hne).mono inter_subset_left inter_subset_left
  have hdisj_m : Pairwise (fun m₁ m₂ : ℕ ↦ Disjoint (⋃ y : ℕ, A m₁ y) (⋃ y : ℕ, A m₂ y)) :=
    fun m₁ m₂ hne ↦ by
      dsimp only
      rw [Set.disjoint_left]
      intro ω h1 h2
      obtain ⟨y₁, hy₁⟩ := mem_iUnion.mp h1
      obtain ⟨y₂, hy₂⟩ := mem_iUnion.mp h2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hy₂.1 m₁ hlt hy₁.2.1
      · exact hy₁.1 m₂ hgt hy₂.2.1
  have hm_sum : ∀ m : ℕ,
      bgrwStateLaw s₀ p (⋃ y : ℕ, F m y) ≤ c_bnd * bgrwStateLaw s₀ p (⋃ y : ℕ, A m y) :=
    fun m ↦ by
      rw [measure_iUnion (hdisj_Fy m) (hF_meas m), measure_iUnion (hdisj_y m) (hA_meas m),
        ← ENNReal.tsum_mul_left]
      exact tsum_le_tsum (hF_le m)
  have hbig_le : bgrwStateLaw s₀ p (⋃ m ∈ Finset.range (n + 1), ⋃ y : ℕ, F m y) ≤ c_bnd := by
    calc bgrwStateLaw s₀ p (⋃ m ∈ Finset.range (n + 1), ⋃ y : ℕ, F m y)
        ≤ ∑ m ∈ Finset.range (n + 1), bgrwStateLaw s₀ p (⋃ y : ℕ, F m y) :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ m ∈ Finset.range (n + 1), c_bnd * bgrwStateLaw s₀ p (⋃ y : ℕ, A m y) :=
          Finset.sum_le_sum fun m _ ↦ hm_sum m
      _ = c_bnd * ∑ m ∈ Finset.range (n + 1), bgrwStateLaw s₀ p (⋃ y : ℕ, A m y) := by
          rw [← Finset.mul_sum]
      _ = c_bnd * bgrwStateLaw s₀ p (⋃ m ∈ Finset.range (n + 1), ⋃ y : ℕ, A m y) := by
          congr 1
          exact (measure_biUnion_finset (fun m₁ _ m₂ _ hne ↦ hdisj_m hne)
            (fun m _ ↦ MeasurableSet.iUnion (hA_meas m))).symm
      _ ≤ c_bnd * 1 := mul_le_mul_of_nonneg_left prob_le_one zero_le
      _ = c_bnd := mul_one c_bnd
  have hR_le : bgrwStateLaw s₀ p (M ⁻¹' {ω | ω n ∉ oneEndedShell s}) ≤
      bgrwStateLaw s₀ p (M ⁻¹' {ω | (n : WithTop ℕ) < tauPath ℓ ω}) + c_bnd :=
    hmono_ae.trans ((measure_union_le _ _).trans (add_le_add le_rfl hbig_le))
  have htoReal := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hR_le
  rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity)] at htoReal
  exact htoReal

/-- **Theorem 7.2 / Theorem 1.3 one-endedness (`localweak.tex:75`, `intro.tex:43`)**:
for every `0 < p ≤ 1`, `limitTreeMeasure p` is supported on one-ended infinite rooted trees. -/
theorem ae_isOneEndedTree_limitTreeMeasure {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) :
    ∀ᵐ x ∂(limitTreeMeasure p : Measure RootedTreeClass), IsOneEndedTree x := by
  let P_p := (limitTreeMeasure p : Measure RootedTreeClass)
  have hinv := invariant_limitTreeMeasure hp0 hp1
  have hinf := ae_isInfiniteTree_limitTreeMeasure hp0 hp1
  rw [ae_iff, show {x : RootedTreeClass | ¬ IsOneEndedTree x} =
      {x : RootedTreeClass | IsOneEndedTree x}ᶜ from rfl, setOf_isOneEndedTree_eq_iInter,
    compl_iInter]
  refine measure_iUnion_null fun s ↦ ?_
  rcases Nat.eq_zero_or_pos s with rfl | hs1
  · rw [show (oneEndedShell 0)ᶜ = {x : RootedTreeClass | ¬ IsInfiniteTree x} by
      ext x; simp [mem_oneEndedShell_zero_iff]]
    exact ae_iff.mp hinf
  · have hreal_zero : P_p.real (oneEndedShell s)ᶜ = 0 := by
      refine le_antisymm ?_ measureReal_nonneg
      refine le_of_forall_pos_le_add fun ε hε ↦ ?_
      rw [zero_add]
      obtain ⟨C, β, hC, hβ, heta⟩ := exists_etaHit_lt_top_le_uniform hp0 hp1
      have hlim_eta : Tendsto (fun d : ℕ ↦ C * Real.exp (-β * (d : ℝ))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun d : ℕ ↦ -β * (d : ℝ)) atTop atBot :=
          (tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop_of_neg (neg_lt_zero.mpr hβ)
        simpa using (tendsto_const_nhds (x := C)).mul (Real.tendsto_exp_atBot.comp h1)
      obtain ⟨d, hd1, hd_lt⟩ := ((eventually_ge_atTop 1).and
        (hlim_eta.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2)))).exists
      let ℓ : ℕ := s + d
      have hsℓ : s < ℓ := by omega
      have hℓ1 : 1 ≤ ℓ := by omega
      let T_set : ℕ → Set (ℕ → RootedTreeClass) := fun n ↦ {ω | (n : WithTop ℕ) < tauPath ℓ ω}
      have hT_meas : ∀ n : ℕ, MeasurableSet (T_set n) := fun n ↦ by
        rw [show T_set n = {ω : ℕ → RootedTreeClass | tauPath ℓ ω ≤ (n : WithTop ℕ)}ᶜ by
          ext ω; simp only [T_set, mem_compl_iff, mem_ofPred_eq, not_le]]
        exact (measurableSet_tauPath_le ℓ n).compl
      have hT_anti : Antitone T_set := fun m n hmn ω (hω : (n : WithTop ℕ) < tauPath ℓ ω) ↦
        lt_of_le_of_lt (Nat.cast_le.mpr hmn) hω
      have hT_inter : ⋂ n : ℕ, T_set n = {ω | tauPath ℓ ω = ⊤} := by
        ext ω; simp only [T_set, mem_iInter, mem_ofPred_eq]
        cases tauPath ℓ ω with
        | top => exact ⟨fun _ ↦ rfl, fun _ i ↦ WithTop.coe_lt_top i⟩
        | coe t => exact ⟨fun h ↦ (lt_irrefl _ (h t)).elim, fun h ↦ by cases h⟩
      have htau_null : (treeBGRWLaw P_p p) {ω | tauPath ℓ ω = ⊤} = 0 := by
        have hae := isPEscapable_iff.mp (isPEscapable_limitTreeMeasure hp0 hp1) ℓ hℓ1
        rw [ae_iff] at hae
        simpa [lt_top_iff_ne_top] using hae
      have hlim_T : Tendsto (fun n : ℕ ↦ (treeBGRWLaw P_p p).real (T_set n)) atTop (𝓝 0) := by
        have h1 := tendsto_measure_iInter_atTop
          (fun n ↦ (hT_meas n).nullMeasurableSet) hT_anti
          ⟨0, measure_ne_top (treeBGRWLaw P_p p) _⟩
        rw [hT_inter, htau_null] at h1
        have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h1
        simpa [Measure.real, Function.comp_def] using h2
      obtain ⟨n, hn_lt⟩ :=
        (hlim_T.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < ε / 2))).exists
      let E : Set (ℕ → RootedTreeClass) := {ω | ω n ∉ oneEndedShell s}
      have hEm : MeasurableSet E :=
        (measurableSet_oneEndedShell s).compl.preimage (measurable_pi_apply n)
      have hstat : P_p.real (oneEndedShell s)ᶜ = (treeBGRWLaw P_p p).real E := by
        rw [Measure.real, Measure.real]
        congr 1
        change P_p (oneEndedShell s)ᶜ =
          (treeBGRWLaw P_p p) ((fun ω : ℕ → RootedTreeClass ↦ ω n) ⁻¹' (oneEndedShell s)ᶜ)
        rw [← Measure.map_apply (measurable_pi_apply n) (measurableSet_oneEndedShell s).compl,
          treeBGRWLaw_map_eval, hinv.pow_comp n]
      rw [hstat, treeBGRWLaw_real_eq_integral_dirac P_p p hEm]
      have hT_int := treeBGRWLaw_real_eq_integral_dirac P_p p (hT_meas n)
      let c_d : ℝ := C * Real.exp (-β * ((ℓ - s : ℕ) : ℝ))
      have hc_d : c_d ≤ ε / 2 := by
        dsimp only [c_d]
        rw [show ℓ - s = d by omega]
        exact hd_lt.le
      have hae_le : ∀ᵐ x ∂P_p, (treeBGRWLaw (Measure.dirac x) p).real E ≤
          (treeBGRWLaw (Measure.dirac x) p).real (T_set n) + c_d := by
        filter_upwards [hinf] with x hx_inf
        exact dirac_compl_oneEndedShell_le hC (fun s₀ {_} hy ↦ heta le_rfl hp1 s₀ hy)
          hx_inf hs1 hsℓ
      have hadd_int : Integrable
          (fun x ↦ (treeBGRWLaw (Measure.dirac x) p).real (T_set n) + c_d) P_p :=
        (integrable_treeBGRWLaw_dirac_real_event P_p p (hT_meas n)).add (integrable_const c_d)
      have hint_mono := integral_mono_ae (integrable_treeBGRWLaw_dirac_real_event P_p p hEm)
        hadd_int hae_le
      rw [integral_add (integrable_treeBGRWLaw_dirac_real_event P_p p (hT_meas n))
        (integrable_const c_d), integral_const, probReal_univ, one_smul, ← hT_int] at hint_mono
      linarith
    exact (ENNReal.toReal_eq_zero_iff _).mp hreal_zero |>.resolve_right (measure_ne_top P_p _)

/-- **Theorem 7.2 / Theorem 1.3 (`arXiv:1709.10506`, `\label{thm:oneended2}`,
`\label{thm:oneended}`)**: for every `0 < p < 1`, `limitTreeMeasure p` is supported on
one-ended infinite rooted trees, gives positive mass to every finite rooted tree cylinder
`{x | treeBall h x = s₀}` (`treeHeight s₀ = h`), and satisfies exponential root-degree tails. -/
theorem exists_limitTreeMeasure_oneEnded_lt_one {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    ∃ P : ProbabilityMeasure RootedTreeClass,
      (∀ᵐ x ∂(P : Measure RootedTreeClass), IsOneEndedTree x) ∧
      (∀ {s₀ : RootedTreeClass}, IsFiniteTree s₀ → ∀ {h : ℕ}, treeHeight s₀ = h →
        0 < (P : Measure RootedTreeClass).real {x : RootedTreeClass | treeBall h x = s₀}) ∧
      (∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ {k : ℕ}, 1 ≤ k →
        (P : Measure RootedTreeClass).real {x : RootedTreeClass | k ≤ rootDeg x} ≤
          C * Real.exp (-c * (k : ℝ))) :=
  ⟨limitTreeMeasure p,
    ae_isOneEndedTree_limitTreeMeasure hp0 hp1.le,
    fun {_} hs₀ {_} hh ↦ limitTreeMeasure_real_treeBall_eq_pos_of_treeHeight_eq hp0 hp1 hs₀ hh,
    exists_limitTreeMeasure_rootDeg_ge_le hp0 hp1.le⟩

end OneEndedSupport

end Papers.arxiv_1709_10506
