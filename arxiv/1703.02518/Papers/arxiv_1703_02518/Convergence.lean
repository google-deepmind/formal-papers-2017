module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmytro Perekrestenko, Volkan Cevher, Martin
   Jaggi, "Faster Coordinate Descent via Adaptive Importance Sampling", arXiv:1703.02518 (v1),
   https://arxiv.org/abs/1703.02518. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_02518.BoundedSupportAndDescent
public import Papers.arxiv_1703_02518.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# General Convex Convergence Rates and Sampling Corollaries

This module formalizes Section 3.2 (Theorem 3.3, Remark 3.4) and the corresponding Appendix proof
of Perekrestenko, Cevher, and Jaggi (`arXiv:1703.02518v1`) for non-strongly convex separable
regularizers ($\mu_i = 0$):

- **One-step suboptimality recurrence**: under coherent sampling with minimum active probability
  $p_{\min} \in (0, 1]$, any $\theta \in (0, p_{\min}]$ yields
  $\mathbb{E}[\varepsilon_A^{(t+1)}] \le (1 - \theta)\mathbb{E}[\varepsilon_A^{(t)}]
  + \frac{\theta^2 n^2}{2} F^\circ$ (`oneStep_suboptimality_recurrence`).
- **Theorem 3.3**:
  - Overall $O(1/t)$ primal suboptimality rate (`main_suboptimality_rate`, eq. `(9)`).
  - Two-phase suboptimality bound after the burn-in phase (`main_phase_suboptimality_bound`,
    Appendix A, eq. `(29)`), rounding the real phase-transition time $t_0$ up to the integer step
    $\lceil t_0 \rceil$.
  - Iteration complexity for $\varepsilon/2$ primal suboptimality (`main_suboptimality_threshold`,
    eq. `(11)`).
  - Iteration complexity for $\varepsilon$ expected duality gap of averaged iterates
    (`main_duality_gap_complexity`, eq. `(10)`).
- **Remark 3.4**: specializations to uniform sampling $p_i = 1/n$
  (`uniform_sampling_rate_corollary`) and importance sampling $p_i = L_i / \sum_j L_j$ and
  $p_i = L_i \|a_i\| / \sum_j L_j \|a_j\|$ (`importance_sampling_rate_corollary`,
  `importance_sampling_norm_rate_corollary`).
-/

public section

open Filter Metric Set Topology
open scoped BigOperators InnerProductSpace

namespace Papers.arxiv_1703_02518

/-! ### Private `EReal`, expectation, and scalar recurrence helpers -/
section Helpers
private lemma sum_ereal_ne_bot' {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊥) : ∑ i ∈ s, a i ≠ ⊥ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact EReal.add_ne_bot_iff.2
      ⟨ha x (Finset.mem_insert_self x s), ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi)⟩

private lemma sum_ereal_ne_top' {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (ha : ∀ i ∈ s, a i ≠ ⊤) : ∑ i ∈ s, a i ≠ ⊤ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [Finset.sum_insert hx]
    exact EReal.add_ne_top
      (ha x (Finset.mem_insert_self x s)) (ih fun i hi ↦ ha i (Finset.mem_insert_of_mem hi))

private lemma toReal_sum_ereal' {ι : Type*} (s : Finset ι) {a : ι → EReal}
    (hbot : ∀ i ∈ s, a i ≠ ⊥) (htop : ∀ i ∈ s, a i ≠ ⊤) :
    (∑ i ∈ s, a i).toReal = ∑ i ∈ s, (a i).toReal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hx_bot := hbot x (Finset.mem_insert_self x s)
    have hx_top := htop x (Finset.mem_insert_self x s)
    have hs_bot := sum_ereal_ne_bot' s fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi)
    have hs_top := sum_ereal_ne_top' s fun i hi ↦ htop i (Finset.mem_insert_of_mem hi)
    rw [Finset.sum_insert hx, Finset.sum_insert hx,
      EReal.toReal_add hx_top hx_bot hs_top hs_bot,
      ih (fun i hi ↦ hbot i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ htop i (Finset.mem_insert_of_mem hi))]

private lemma primalObj_ne_bot_of_setup {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    primalObj P α ≠ ⊥ := by
  rw [primalObj_apply]
  exact EReal.add_ne_bot_iff.2 ⟨EReal.coe_ne_bot _,
    sum_ereal_ne_bot' Finset.univ fun i _ ↦ ((isProperFun_iff (P.g i)).mp (P.hg_proper i)).1 (α i)⟩

private lemma primalObj_ne_top_of_dom {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) {α : ι → ℝ}
    (hα : ∀ i, P.g i (α i) ≠ ⊤) : primalObj P α ≠ ⊤ := by
  rw [primalObj_apply]
  exact EReal.add_ne_top (EReal.coe_ne_top _) (sum_ereal_ne_top' Finset.univ fun i _ ↦ hα i)

private lemma dom_of_primalObj_ne_top {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) {α : ι → ℝ}
    (hobj : primalObj P α ≠ ⊤) (i : ι) : P.g i (α i) ≠ ⊤ := by
  classical
  intro htop
  apply hobj
  rw [primalObj_apply, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), htop,
    EReal.top_add_of_ne_bot (sum_ereal_ne_bot' _ fun j _ ↦
      ((isProperFun_iff (P.g j)).mp (P.hg_proper j)).1 (α j)),
    EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]

private lemma dom_of_isExactCoordStep {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DecidableEq ι] (P : PrimalDualSetup ι H)
    {α α' : ι → ℝ} {i : ι} (hα : ∀ j, P.g j (α j) ≠ ⊤)
    (hstep : IsExactCoordStep P α α' i) : ∀ j, P.g j (α' j) ≠ ⊤ := by
  obtain ⟨Δ, rfl, hmin⟩ := (isExactCoordStep_iff P α α' i).mp hstep
  have hle0 : primalObj P (coordUpdate α i Δ) ≤ primalObj P α := by
    have h0 : coordUpdate α i 0 = α := by
      ext j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    simpa [h0] using hmin 0
  have hne : primalObj P (coordUpdate α i Δ) ≠ ⊤ :=
    ne_top_of_le_ne_top (primalObj_ne_top_of_dom P hα) hle0
  exact dom_of_primalObj_ne_top P hne

private lemma dualMap_conjugate_eq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (dualMap P α) =
      ((⟪dataVec P α, dualMap P α⟫_ℝ - P.f (dataVec P α) : ℝ) : EReal) := by
  have h := TauCeti.fenchelConjugate_coe_grad_eq P.hf_conv
    (P.hf_smooth.hasFDerivAt (dataVec P α))
  rwa [← dualMap_apply] at h

private lemma dualObj_dualMap_ne_top {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) (α : ι → ℝ) :
    dualObj P (dualMap P α) ≠ ⊤ := by
  rw [dualObj_apply, dualMap_conjugate_eq]
  refine EReal.add_ne_top (EReal.coe_ne_top _) (sum_ereal_ne_top' Finset.univ fun i _ ↦ ?_)
  obtain ⟨u, hu⟩ := nonempty_dualResidualSet P α i
  rw [mem_dualResidualSet_iff] at hu
  exact TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu

private lemma primalDualityGap_ne_top_of_dom {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) {α : ι → ℝ}
    (hα : ∀ i, P.g i (α i) ≠ ⊤) : primalDualityGap P α ≠ ⊤ := by
  rw [primalDualityGap_apply, dualityGap_apply]
  exact EReal.add_ne_top (primalObj_ne_top_of_dom P hα) (dualObj_dualMap_ne_top P α)

private lemma dualityGap_toReal_eq {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] (P : PrimalDualSetup ι H) {α : ι → ℝ} {w : H}
    (hα : ∀ i, P.g i (α i) ≠ ⊤)
    (hfstar_top : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w ≠ ⊤)
    (hgstar_top : ∀ i, TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ) ≠ ⊤) :
    (dualityGap P α w).toReal =
      P.f (dataVec P α) + ∑ i, (P.g i (α i)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w).toReal +
        ∑ i, (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ)).toReal := by
  have hg_bot : ∀ i : ι, P.g i (α i) ≠ ⊥ := fun i ↦
    ((isProperFun_iff (P.g i)).mp (P.hg_proper i)).1 _
  have hfstar_bot : TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) w ≠ ⊥ :=
    TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (P.f 0)) w
  have hgstar_bot : ∀ i : ι,
      TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, w⟫_ℝ) ≠ ⊥ := fun i ↦ by
    obtain ⟨_, x₀, hx₀⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
    exact TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hx₀ _
  have hdual_top : dualObj P w ≠ ⊤ := by
    rw [dualObj_apply]
    exact EReal.add_ne_top hfstar_top (sum_ereal_ne_top' Finset.univ fun i _ ↦ hgstar_top i)
  have hdual_bot : dualObj P w ≠ ⊥ := by
    rw [dualObj_apply]
    exact EReal.add_ne_bot_iff.2 ⟨hfstar_bot, sum_ereal_ne_bot' Finset.univ fun i _ ↦ hgstar_bot i⟩
  rw [dualityGap_apply, EReal.toReal_add (primalObj_ne_top_of_dom P hα)
    (primalObj_ne_bot_of_setup P α) hdual_top hdual_bot,
    primalObj_apply, EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
      (sum_ereal_ne_top' Finset.univ fun i _ ↦ hα i)
      (sum_ereal_ne_bot' Finset.univ fun i _ ↦ hg_bot i),
    EReal.toReal_coe, toReal_sum_ereal' Finset.univ (fun i _ ↦ hg_bot i) (fun i _ ↦ hα i),
    dualObj_apply, EReal.toReal_add hfstar_top hfstar_bot
      (sum_ereal_ne_top' Finset.univ fun i _ ↦ hgstar_top i)
      (sum_ereal_ne_bot' Finset.univ fun i _ ↦ hgstar_bot i),
    toReal_sum_ereal' Finset.univ (fun i _ ↦ hgstar_bot i) (fun i _ ↦ hgstar_top i)]
  ring

private lemma CDPolicy.iterate_dom {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [DecidableEq ι] {P : PrimalDualSetup ι H} (pol : CDPolicy P)
    {α₀ : ι → ℝ} (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i) :
    ∀ {t : ℕ} (ω : Fin t → ι) (j : ι), P.g j (pol.iterate α₀ ω j) ≠ ⊤
  | 0, _, j => by simpa [CDPolicy.iterate_zero] using hα₀ j
  | _ + 1, ω, j => by
    rw [CDPolicy.iterate_succ]
    have hprev := pol.iterate_dom hα₀ hstep (Fin.init ω)
    exact dom_of_isExactCoordStep P hprev (hstep (Fin.init ω) hprev _) j

private lemma CDPolicy.expectation_const {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (c : ℝ) (t : ℕ) : pol.expectation α₀ t (fun _ ↦ c) = c := by
  rw [CDPolicy.expectation_apply]
  exact pol.trajExpectation_const α₀ c t

private lemma CDPolicy.expectation_const_mul {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (c : ℝ) (Φ : (ι → ℝ) → ℝ) (t : ℕ) :
    pol.expectation α₀ t (fun α ↦ c * Φ α) = c * pol.expectation α₀ t Φ := by
  simp_rw [CDPolicy.expectation_apply]
  exact pol.trajExpectation_const_mul α₀ c t (fun ω ↦ Φ (pol.iterate α₀ ω))

private lemma CDPolicy.expectation_add {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (Φ₁ Φ₂ : (ι → ℝ) → ℝ) (t : ℕ) :
    pol.expectation α₀ t (fun α ↦ Φ₁ α + Φ₂ α) =
      pol.expectation α₀ t Φ₁ + pol.expectation α₀ t Φ₂ := by
  simp_rw [CDPolicy.expectation_apply]
  exact pol.trajExpectation_add α₀ t (fun ω ↦ Φ₁ (pol.iterate α₀ ω)) (fun ω ↦ Φ₂ (pol.iterate α₀ ω))

private lemma CDPolicy.expectation_sub {ι H : Type*} [Fintype ι] [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ)
    (Φ₁ Φ₂ : (ι → ℝ) → ℝ) (t : ℕ) :
    pol.expectation α₀ t (fun α ↦ Φ₁ α - Φ₂ α) =
      pol.expectation α₀ t Φ₁ - pol.expectation α₀ t Φ₂ := by
  simp_rw [CDPolicy.expectation_apply]
  exact pol.trajExpectation_sub α₀ t (fun ω ↦ Φ₁ (pol.iterate α₀ ω)) (fun ω ↦ Φ₂ (pol.iterate α₀ ω))

private lemma CDPolicy.expectation_mono_of_iterate {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {P : PrimalDualSetup ι H} (pol : CDPolicy P)
    (α₀ : ι → ℝ) {Φ₁ Φ₂ : (ι → ℝ) → ℝ} (t : ℕ)
    (h : ∀ ω : Fin t → ι, Φ₁ (pol.iterate α₀ ω) ≤ Φ₂ (pol.iterate α₀ ω)) :
    pol.expectation α₀ t Φ₁ ≤ pol.expectation α₀ t Φ₂ := by
  simp_rw [CDPolicy.expectation_apply]
  exact pol.trajExpectation_mono α₀ h

private lemma sum_Ico_sub (f : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ k ∈ Finset.Ico a b, (f k - f (k + 1)) = f a - f b := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ k hak ih =>
    rw [Finset.sum_Ico_succ_top hak, ih]
    ring

private lemma expectation_F_genconv_le_of_pointwise {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [DecidableEq ι] {P : PrimalDualSetup ι H}
    (pol : CDPolicy P) {α₀ : ι → ℝ} (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {F0 : ℝ}
    (hpt : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)) ≤ F0)
    (k : ℕ) :
    pol.trajExpectation α₀ k
      (fun ω ↦ fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω))) ≤ F0 := by
  rw [← pol.trajExpectation_const α₀ F0 k]
  exact pol.trajExpectation_mono α₀ fun ω ↦ hpt ω (pol.iterate_dom hα₀ hstep ω)

/-- Scalar recurrence solver for the sequence
$u_{k+1} \le (1 - \theta) u_k + \frac{\theta^2}{2} C$ with $\theta \in (0, p_{\min}]$ and
$p_{\min} \in (0, 1]$: if $u_{k_0} \le C p_{\min}$, then
$u_{k_0 + m} \le \frac{2 C}{2 / p_{\min} + m}$ for all $m \in \mathbb{N}$. -/
private lemma scalar_recurrence_rate {u : ℕ → ℝ} {pMin C : ℝ}
    (hpMin_pos : 0 < pMin) (hpMin_le : pMin ≤ 1) (hC_nonneg : 0 ≤ C)
    {k0 T : ℕ}
    (hrec : ∀ k < T, ∀ θ ∈ Set.Ioc 0 pMin, u (k + 1) ≤ (1 - θ) * u k + (θ ^ 2 / 2) * C)
    (hbase : u k0 ≤ C * pMin) :
    ∀ m : ℕ, k0 + m ≤ T → u (k0 + m) ≤ (2 * C) / (2 / pMin + (m : ℝ))
  | 0, _ => by
    have hp_ne : pMin ≠ 0 := hpMin_pos.ne'
    have heq : (2 * C) / (2 / pMin + (0 : ℕ)) = C * pMin := by
      simp only [Nat.cast_zero, add_zero]
      field_simp [hp_ne]
    rw [Nat.add_zero, heq]
    exact hbase
  | m + 1, hmT => by
    have hprev := scalar_recurrence_rate hpMin_pos hpMin_le hC_nonneg hrec hbase m (by omega)
    let D : ℝ := 2 / pMin + (m : ℝ)
    have hD_ge : 2 / pMin ≤ D := by
      dsimp only [D]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hD_pos : 0 < D := lt_of_lt_of_le (div_pos two_pos hpMin_pos) hD_ge
    let θ : ℝ := 2 / D
    have hθ_pos : 0 < θ := div_pos two_pos hD_pos
    have hθ_le_pMin : θ ≤ pMin := by
      dsimp only [θ]
      rw [div_le_iff₀ hD_pos]
      have h1 : 2 ≤ (2 / pMin) * pMin := by
        rw [div_mul_cancel₀ _ hpMin_pos.ne']
      nlinarith
    have hθ_le_one : θ ≤ 1 := le_trans hθ_le_pMin hpMin_le
    have hstep := hrec (k0 + m) (by omega) θ ⟨hθ_pos, hθ_le_pMin⟩
    have hmul : (1 - θ) * u (k0 + m) ≤ (1 - θ) * ((2 * C) / D) :=
      mul_le_mul_of_nonneg_left hprev (sub_nonneg.mpr hθ_le_one)
    have hD_ne : D ≠ 0 := hD_pos.ne'
    have hD1_pos : 0 < D + 1 := by linarith
    have halg : (1 - θ) * ((2 * C) / D) + (θ ^ 2 / 2) * C ≤ (2 * C) / (D + 1) := by
      dsimp only [θ]
      have h1 : (1 - 2 / D) * ((2 * C) / D) + ((2 / D) ^ 2 / 2) * C =
          ((2 * C) * (D - 1)) / D ^ 2 := by
        field_simp [hD_ne]
        ring
      rw [h1, div_le_div_iff₀ (sq_pos_of_pos hD_pos) hD1_pos]
      nlinarith [sq_nonneg D]
    have hcast : 2 / pMin + ((m + 1 : ℕ) : ℝ) = D + 1 := by
      push_cast
      dsimp only [D]
      ring
    rw [← Nat.add_assoc, hcast]
    linarith

private lemma geometric_recurrence_bound {u : ℕ → ℝ} {pMin C : ℝ}
    (hpMin_pos : 0 < pMin) (hpMin_le : pMin ≤ 1)
    {T : ℕ}
    (hrec : ∀ k < T, u (k + 1) ≤ (1 - pMin) * u k + (pMin ^ 2 / 2) * C) :
    ∀ k ≤ T, u k ≤ (1 - pMin) ^ k * u 0 + (C * pMin / 2) * (1 - (1 - pMin) ^ k)
  | 0, _ => by simp
  | k + 1, hk => by
    have hprev := geometric_recurrence_bound hpMin_pos hpMin_le hrec k (by omega)
    have hstep := hrec k (by omega)
    have hnonneg : 0 ≤ 1 - pMin := sub_nonneg.mpr hpMin_le
    have hmul := mul_le_mul_of_nonneg_left hprev hnonneg
    have hp_ne : pMin ≠ 0 := hpMin_pos.ne'
    have hid : (1 - pMin) * ((1 - pMin) ^ k * u 0 + (C * pMin / 2) * (1 - (1 - pMin) ^ k)) +
        (pMin ^ 2 / 2) * C =
        (1 - pMin) ^ (k + 1) * u 0 + (C * pMin / 2) * (1 - (1 - pMin) ^ (k + 1)) := by
      rw [pow_succ']
      field_simp [hp_ne]
      ring
    linarith

end Helpers

/-! ### Theorem 3.3: suboptimality and duality gap convergence rates -/

section MainConvergence

variable {ι H : Type*} [Fintype ι] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Expected primal suboptimality
$\mathbb{E}[\varepsilon_A^{(t)}] =
\mathbb{E}[\mathcal{O}_A(\alpha^{(t)}) - \mathcal{O}_A(\alpha^\star)]$ at iteration $t$. -/
noncomputable def expectedSuboptimality (P : PrimalDualSetup ι H) (pol : CDPolicy P)
    (α₀ αStar : ι → ℝ) (t : ℕ) : ℝ :=
  pol.expectation α₀ t (fun α ↦ (primalObj P α).toReal - (primalObj P αStar).toReal)

@[simp]
theorem expectedSuboptimality_apply (P : PrimalDualSetup ι H) (pol : CDPolicy P)
    (α₀ αStar : ι → ℝ) (t : ℕ) :
    expectedSuboptimality P pol α₀ αStar t =
      pol.expectation α₀ t (fun α ↦ (primalObj P α).toReal - (primalObj P αStar).toReal) := by
  unfold expectedSuboptimality
  simp only [pol.expectation_apply]

/-- Real-valued phase-transition time
$t_0 := \max\bigl\{0, \frac{1}{p_{\min}}
\log\bigl(\frac{2 \varepsilon_A^{(0)}}{n^2 p_{\min} F^\circ}\bigr)\bigr\}$
in Theorem 3.3 (eqs. `(10)`–`(11)` and Appendix A, eq. `(29)`). -/
noncomputable def phaseTransitionTime (pMin F0 ε₀ : ℝ) (n : ℕ) : ℝ :=
  max 0 ((1 / pMin) * Real.log ((2 * ε₀) / ((n : ℝ) ^ 2 * pMin * F0)))

theorem phaseTransitionTime_def (pMin F0 ε₀ : ℝ) (n : ℕ) :
    phaseTransitionTime pMin F0 ε₀ n =
      max 0 ((1 / pMin) * Real.log ((2 * ε₀) / ((n : ℝ) ^ 2 * pMin * F0))) := by
  simp [phaseTransitionTime]

/-- **One-step suboptimality recurrence (Theorem 3.3 proof,
`adaptive-CD-aistats.tex:1430-1439`)**: under coherent (possibly time- and history-dependent)
sampling with minimum active probability $p_{\min} > 0$, any $\theta \in (0, p_{\min}]$ satisfies
$\mathbb{E}[\varepsilon_A^{(t+1)}] \le (1 - \theta)\mathbb{E}[\varepsilon_A^{(t)}] +
\frac{\theta^2 n^2}{2} F^\circ$. -/
theorem oneStep_suboptimality_recurrence [DecidableEq ι] (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    {pMin F0 : ℝ}
    (hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)))
    (hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {t : ℕ}
    (hF0 : pol.trajExpectation α₀ t
      (fun ω ↦ fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω))) ≤ F0)
    {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 pMin) :
    expectedSuboptimality P pol α₀ αStar (t + 1) ≤
      (1 - θ) * expectedSuboptimality P pol α₀ αStar t +
        (θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) * F0 := by
  have hθ_pos : 0 < θ := hθ.1
  have hθ_le : θ ≤ pMin := hθ.2
  have hStar_obj : primalObj P αStar ≠ ⊤ := primalObj_ne_top_of_dom P hαStar
  let cStar : ℝ := (primalObj P αStar).toReal
  have hpt : ∀ ω : Fin t → ι,
      oneStepExpectation (pol.prob ω (pol.iterate α₀ ω)) (pol.step ω (pol.iterate α₀ ω))
        (fun x ↦ (primalObj P x).toReal - cStar) ≤
      (1 - θ) * ((primalObj P (pol.iterate α₀ ω)).toReal - cStar) +
        (θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) *
          fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)) := by
    intro ω
    set α := pol.iterate α₀ ω
    have hα : ∀ j, P.g j (α j) ≠ ⊤ := pol.iterate_dom hα₀ hstep ω
    obtain ⟨hdesc, hF_eq⟩ := coherent_descent_remark P hg_lsc α hα
      (pol.prob ω α) (hcoh ω hα) (pol.step ω α) (hstep ω hα) hθ_pos
      (fun i hi ↦ le_trans hθ_le (hpMin ω hα i hi))
    rw [hF_eq hμ] at hdesc
    have hgap_ge : (primalObj P α).toReal - cStar ≤ (primalDualityGap P α).toReal := by
      have hne := primalDualityGap_ne_top_of_dom P hα
      rw [primalDualityGap_apply] at hne ⊢
      exact suboptimality_le_dualityGap P α αStar (dualMap P α) hStar_obj hne
    have hstep_sub :
        oneStepExpectation (pol.prob ω α) (pol.step ω α)
          (fun x ↦ (primalObj P x).toReal - cStar) =
          oneStepExpectation (pol.prob ω α) (pol.step ω α) (fun x ↦ (primalObj P x).toReal) -
            cStar := by
      simp only [oneStepExpectation_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        ((isProbVec_iff (pol.prob ω α)).mp (pol.hprob ω α)).2, one_mul]
    rw [hstep_sub]
    have hθ_mul : θ * ((primalObj P α).toReal - cStar) ≤ θ * (primalDualityGap P α).toReal :=
      mul_le_mul_of_nonneg_left hgap_ge hθ_pos.le
    linarith
  have hexp := pol.trajExpectation_mono α₀ hpt
  rw [← CDPolicy.expectation_succ, ← expectedSuboptimality_apply,
    pol.trajExpectation_add, pol.trajExpectation_const_mul, pol.trajExpectation_const_mul] at hexp
  have hF_nonneg : 0 ≤ θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2 := by positivity
  rw [expectedSuboptimality_apply (t := t), CDPolicy.expectation_apply]
  linarith [mul_le_mul_of_nonneg_left hF0 hF_nonneg]

/-- **Theorem 3.3 (eq. `(9)`, `adaptive-CD-aistats.tex:599-607`)**: for general convex
regularizers ($\mu_i = 0$) and arbitrary coherent time- and history-dependent sampling with
$p_i^{(t)} \ge p_{\min}$ on the active support,
$\mathbb{E}[\varepsilon_A^{(t)}] \le \frac{2 F^\circ n^2 + 2\varepsilon_A^{(0)} / p_{\min}}
{2 / p_{\min} + t}$. -/
theorem main_suboptimality_rate [DecidableEq ι] (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    (hε₀_nonneg : 0 ≤ expectedSuboptimality P pol α₀ αStar 0)
    {pMin F0 : ℝ} (hpMin_pos : 0 < pMin) (hpMin_le : pMin ≤ 1) (hF0_pos : 0 < F0)
    (hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)))
    (hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {t : ℕ}
    (hF0 : ∀ k < t, pol.trajExpectation α₀ k
      (fun ω ↦ fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω))) ≤ F0) :
    expectedSuboptimality P pol α₀ αStar t ≤
      (2 * F0 * (Fintype.card ι : ℝ) ^ 2 +
        2 * expectedSuboptimality P pol α₀ αStar 0 / pMin) /
        (2 / pMin + (t : ℝ)) := by
  let C : ℝ := F0 * (Fintype.card ι : ℝ) ^ 2 +
    expectedSuboptimality P pol α₀ αStar 0 / pMin
  have hC_nonneg : 0 ≤ C := by
    dsimp only [C]
    exact add_nonneg (mul_nonneg hF0_pos.le (sq_nonneg _))
      (div_nonneg hε₀_nonneg hpMin_pos.le)
  have hbase : expectedSuboptimality P pol α₀ αStar 0 ≤ C * pMin := by
    dsimp only [C]
    rw [add_mul, div_mul_cancel₀ _ hpMin_pos.ne']
    linarith [mul_nonneg (mul_nonneg hF0_pos.le (sq_nonneg (Fintype.card ι : ℝ))) hpMin_pos.le]
  have hrec : ∀ k < t, ∀ θ ∈ Set.Ioc 0 pMin,
      expectedSuboptimality P pol α₀ αStar (k + 1) ≤
        (1 - θ) * expectedSuboptimality P pol α₀ αStar k + (θ ^ 2 / 2) * C := by
    intro k hk θ hθ
    have h1 := oneStep_suboptimality_recurrence P hg_lsc hμ pol α₀ αStar hα₀ hαStar
      hcoh hpMin hstep (hF0 k hk) hθ
    have hF_le : F0 * (Fintype.card ι : ℝ) ^ 2 ≤ C := by
      dsimp only [C]
      linarith [div_nonneg hε₀_nonneg hpMin_pos.le]
    have hcoeff : 0 ≤ θ ^ 2 / 2 := by positivity
    have halg : (θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) * F0 =
        (θ ^ 2 / 2) * (F0 * (Fintype.card ι : ℝ) ^ 2) := by ring
    linarith [mul_le_mul_of_nonneg_left hF_le hcoeff]
  have hrate := scalar_recurrence_rate hpMin_pos hpMin_le hC_nonneg hrec hbase
    (k0 := 0) (T := t) t (by omega)
  rw [zero_add] at hrate
  have hnum : 2 * C = 2 * F0 * (Fintype.card ι : ℝ) ^ 2 +
      2 * expectedSuboptimality P pol α₀ αStar 0 / pMin := by
    dsimp only [C]
    ring
  rwa [hnum] at hrate

/-- **Theorem 3.3 (Appendix A, eq. `(29)`, `adaptive-CD-aistats.tex:1440-1443`)**: after the
burn-in phase $t \ge t_0 := \max\{0, \frac{1}{p_{\min}}
\log(\frac{2\varepsilon_A^{(0)}}{n^2 p_{\min} F^\circ})\}$
(with integer phase transition $k_0 = \lceil t_0 \rceil$),
$\mathbb{E}[\varepsilon_A^{(t)}] \le \frac{2 F^\circ n^2}{2 / p_{\min} + t - \lceil t_0 \rceil}$. -/
theorem main_phase_suboptimality_bound [DecidableEq ι] [Nonempty ι]
    (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    {pMin F0 : ℝ} (hpMin_pos : 0 < pMin) (hpMin_le : pMin ≤ 1) (hF0_pos : 0 < F0)
    (hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)))
    (hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {t : ℕ}
    (hF0 : ∀ k < t, pol.trajExpectation α₀ k
      (fun ω ↦ fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω))) ≤ F0)
    (ht : phaseTransitionTime pMin F0
      (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι) ≤ (t : ℝ)) :
    expectedSuboptimality P pol α₀ αStar t ≤
      (2 * F0 * (Fintype.card ι : ℝ) ^ 2) /
        (2 / pMin + (t : ℝ) -
          (Nat.ceil (phaseTransitionTime pMin F0
            (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι)) : ℝ)) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let C : ℝ := F0 * n ^ 2
  have hC_pos : 0 < C := mul_pos hF0_pos (sq_pos_of_pos hn_pos)
  let t0 : ℝ := phaseTransitionTime pMin F0
    (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι)
  let k0 : ℕ := Nat.ceil t0
  have hk0_le_t : k0 ≤ t := Nat.ceil_le.mpr ht
  have ht0_le_k0 : t0 ≤ (k0 : ℝ) := Nat.le_ceil t0
  have hrec : ∀ k < t, ∀ θ ∈ Set.Ioc 0 pMin,
      expectedSuboptimality P pol α₀ αStar (k + 1) ≤
        (1 - θ) * expectedSuboptimality P pol α₀ αStar k + (θ ^ 2 / 2) * C := by
    intro k hk θ hθ
    have h1 := oneStep_suboptimality_recurrence P hg_lsc hμ pol α₀ αStar hα₀ hαStar
      hcoh hpMin hstep (hF0 k hk) hθ
    have halg : (θ ^ 2 * n ^ 2 / 2) * F0 = (θ ^ 2 / 2) * C := by
      dsimp only [C, n]
      ring
    rwa [halg] at h1
  have hgeom := geometric_recurrence_bound hpMin_pos hpMin_le
    (fun k hk ↦ hrec k hk pMin ⟨hpMin_pos, le_rfl⟩) k0 hk0_le_t
  have hpow_nonneg : 0 ≤ (1 - pMin) ^ k0 := pow_nonneg (sub_nonneg.mpr hpMin_le) k0
  have hsecond : (C * pMin / 2) * (1 - (1 - pMin) ^ k0) ≤ C * pMin / 2 := by
    nlinarith [mul_pos hC_pos hpMin_pos]
  have hfirst : (1 - pMin) ^ k0 * expectedSuboptimality P pol α₀ αStar 0 ≤ C * pMin / 2 := by
    rcases le_or_gt (expectedSuboptimality P pol α₀ αStar 0) 0 with hε0 | hε0
    · have h1 : (1 - pMin) ^ k0 * expectedSuboptimality P pol α₀ αStar 0 ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hpow_nonneg hε0
      have h2 : 0 ≤ C * pMin / 2 := by positivity
      linarith
    · have h1m : 1 - pMin ≤ Real.exp (-pMin) := by
        linarith [Real.add_one_le_exp (-pMin)]
      have hpow_exp : (1 - pMin) ^ k0 ≤ Real.exp (-(k0 : ℝ) * pMin) := by
        calc (1 - pMin) ^ k0 ≤ (Real.exp (-pMin)) ^ k0 :=
              pow_le_pow_left₀ (sub_nonneg.mpr hpMin_le) h1m k0
          _ = Real.exp ((k0 : ℝ) * (-pMin)) := (Real.exp_nat_mul (-pMin) k0).symm
          _ = Real.exp (-(k0 : ℝ) * pMin) := by ring_nf
      have hlog_le : (1 / pMin) * Real.log ((2 * expectedSuboptimality P pol α₀ αStar 0) /
          (C * pMin)) ≤ (k0 : ℝ) := by
        have hCp : C * pMin = n ^ 2 * pMin * F0 := by
          dsimp only [C]
          ring
        have hdef : (1 / pMin) * Real.log ((2 * expectedSuboptimality P pol α₀ αStar 0) /
            (C * pMin)) ≤ t0 := by
          dsimp only [t0, n] at hCp ⊢
          rw [hCp, phaseTransitionTime_def]
          exact le_max_right 0 _
        exact le_trans hdef ht0_le_k0
      have hexp_arg : -(k0 : ℝ) * pMin ≤
          Real.log ((C * pMin) / (2 * expectedSuboptimality P pol α₀ αStar 0)) := by
        have hmul_p : Real.log ((2 * expectedSuboptimality P pol α₀ αStar 0) /
            (C * pMin)) ≤ (k0 : ℝ) * pMin := by
          calc Real.log ((2 * expectedSuboptimality P pol α₀ αStar 0) / (C * pMin))
              = (pMin⁻¹ * Real.log ((2 * expectedSuboptimality P pol α₀ αStar 0) /
                  (C * pMin))) * pMin := by field_simp [hpMin_pos.ne']
            _ ≤ (k0 : ℝ) * pMin := by
                have h := mul_le_mul_of_nonneg_right hlog_le hpMin_pos.le
                rwa [one_div] at h
        have hpos1 : 0 < 2 * expectedSuboptimality P pol α₀ αStar 0 := by linarith
        have hpos2 : 0 < C * pMin := mul_pos hC_pos hpMin_pos
        rw [Real.log_div hpos2.ne' hpos1.ne']
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hmul_p
        linarith
      have hexp_le : Real.exp (-(k0 : ℝ) * pMin) ≤
          (C * pMin) / (2 * expectedSuboptimality P pol α₀ αStar 0) := by
        calc Real.exp (-(k0 : ℝ) * pMin)
            ≤ Real.exp (Real.log ((C * pMin) / (2 * expectedSuboptimality P pol α₀ αStar 0))) :=
              Real.exp_le_exp.mpr hexp_arg
          _ = (C * pMin) / (2 * expectedSuboptimality P pol α₀ αStar 0) :=
              Real.exp_log (div_pos (mul_pos hC_pos hpMin_pos) (by linarith))
      calc (1 - pMin) ^ k0 * expectedSuboptimality P pol α₀ αStar 0
          ≤ Real.exp (-(k0 : ℝ) * pMin) * expectedSuboptimality P pol α₀ αStar 0 :=
            mul_le_mul_of_nonneg_right hpow_exp hε0.le
        _ ≤ ((C * pMin) / (2 * expectedSuboptimality P pol α₀ αStar 0)) *
              expectedSuboptimality P pol α₀ αStar 0 :=
            mul_le_mul_of_nonneg_right hexp_le hε0.le
        _ = C * pMin / 2 := by
            field_simp [hε0.ne']
  have hbase : expectedSuboptimality P pol α₀ αStar k0 ≤ C * pMin := by linarith
  have hrate := scalar_recurrence_rate hpMin_pos hpMin_le hC_pos.le hrec hbase
    (t - k0) (by omega)
  rw [Nat.add_sub_of_le hk0_le_t, Nat.cast_sub hk0_le_t] at hrate
  have hnum : 2 * C = 2 * F0 * (Fintype.card ι : ℝ) ^ 2 := by
    dsimp only [C, n]
    ring
  have hden : 2 / pMin + ((t : ℝ) - (k0 : ℝ)) =
      2 / pMin + (t : ℝ) - (k0 : ℝ) := by ring
  rwa [hnum, hden] at hrate

/-- **Theorem 3.3 (eq. `(11)`, `adaptive-CD-aistats.tex:618-622`)**: whenever
$t \ge \max\bigl\{\lceil t_0 \rceil, \lceil t_0 \rceil + \frac{4 F^\circ n^2}{\varepsilon}
- \frac{2}{p_{\min}}\bigr\}$, the expected suboptimality satisfies
$\mathbb{E}[\varepsilon_A^{(t)}] \le \varepsilon / 2$. -/
theorem main_suboptimality_threshold [DecidableEq ι] [Nonempty ι]
    (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    {pMin F0 ε : ℝ} (hpMin_pos : 0 < pMin) (hpMin_le : pMin ≤ 1)
    (hF0_pos : 0 < F0) (hε_pos : 0 < ε)
    (hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)))
    (hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {t : ℕ}
    (hF0 : ∀ k < t, pol.trajExpectation α₀ k
      (fun ω ↦ fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω))) ≤ F0)
    (ht : max (Nat.ceil (phaseTransitionTime pMin F0
        (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι)) : ℝ)
      ((Nat.ceil (phaseTransitionTime pMin F0
        (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι)) : ℝ) +
        (4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε - 2 / pMin) ≤ (t : ℝ)) :
    expectedSuboptimality P pol α₀ αStar t ≤ ε / 2 := by
  let k0 : ℕ := Nat.ceil (phaseTransitionTime pMin F0
    (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι))
  have hk0_le_t : (k0 : ℝ) ≤ (t : ℝ) := le_trans (le_max_left _ _) ht
  have ht0_le_t : phaseTransitionTime pMin F0
      (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι) ≤ (t : ℝ) :=
    le_trans (Nat.le_ceil _) hk0_le_t
  have hphase := main_phase_suboptimality_bound P hg_lsc hμ pol α₀ αStar hα₀ hαStar
    hpMin_pos hpMin_le hF0_pos hcoh hpMin hstep hF0 ht0_le_t
  have hT0_le_t : (k0 : ℝ) + (4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε - 2 / pMin ≤ (t : ℝ) :=
    le_trans (le_max_right _ _) ht
  have hden_ge : (4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε ≤
      2 / pMin + (t : ℝ) - (k0 : ℝ) := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hnum_pos : 0 < 4 * F0 * (Fintype.card ι : ℝ) ^ 2 := by positivity
  have hlhs_pos : 0 < (4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε := div_pos hnum_pos hε_pos
  have hdiv_le : (2 * F0 * (Fintype.card ι : ℝ) ^ 2) / (2 / pMin + (t : ℝ) - (k0 : ℝ)) ≤
      (2 * F0 * (Fintype.card ι : ℝ) ^ 2) / ((4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε) :=
    div_le_div_of_nonneg_left (by positivity) hlhs_pos hden_ge
  have hsimpl : (2 * F0 * (Fintype.card ι : ℝ) ^ 2) /
      ((4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε) = ε / 2 := by
    have h1 : F0 * (Fintype.card ι : ℝ) ^ 2 ≠ 0 := by positivity
    field_simp [h1, hε_pos.ne']
    ring
  linarith

/-! ### Averaged iterates and expected duality gap complexity (eq. `(10)`) -/

/-- Prefix $\omega|_t : \mathrm{Fin}\, t \to \iota$ of a trajectory
$\omega : \mathrm{Fin}\, T \to \iota$ for $t \le T$. -/
def trajPrefix {T t : ℕ} (ht : t ≤ T) (ω : Fin T → ι) : Fin t → ι :=
  fun k ↦ ω ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩

/-- Trajectory-wise averaged primal iterate
$\bar{\alpha}(\omega) = \frac{1}{T - T_0} \sum_{t = T_0}^{T - 1} \alpha^{(t)}(\omega)$
over the window $[T_0, T)$. -/
noncomputable def trajAvgPrimal (P : PrimalDualSetup ι H) (pol : CDPolicy P) (α₀ : ι → ℝ)
    (T0 T : ℕ) (ω : Fin T → ι) : ι → ℝ :=
  (((T - T0 : ℕ) : ℝ)⁻¹) •
    ∑ t ∈ Finset.Ico T0 T, if ht : t ≤ T then pol.iterate α₀ (trajPrefix ht ω) else 0

/-- Trajectory-wise averaged dual iterate
$\bar{w}(\omega) = \frac{1}{T - T_0} \sum_{t = T_0}^{T - 1} w(\alpha^{(t)}(\omega))$
over the window $[T_0, T)$. -/
noncomputable def trajAvgDual (P : PrimalDualSetup ι H) (pol : CDPolicy P) (α₀ : ι → ℝ)
    (T0 T : ℕ) (ω : Fin T → ι) : H :=
  (((T - T0 : ℕ) : ℝ)⁻¹) •
    ∑ t ∈ Finset.Ico T0 T,
      if ht : t ≤ T then dualMap P (pol.iterate α₀ (trajPrefix ht ω)) else 0

omit [Fintype ι] in
theorem trajPrefix_apply {T t : ℕ} (ht : t ≤ T) (ω : Fin T → ι) (k : Fin t) :
    trajPrefix ht ω k = ω ⟨k.1, Nat.lt_of_lt_of_le k.2 ht⟩ := by rfl

theorem trajAvgPrimal_def (P : PrimalDualSetup ι H) (pol : CDPolicy P) (α₀ : ι → ℝ)
    (T0 T : ℕ) (ω : Fin T → ι) :
    trajAvgPrimal P pol α₀ T0 T ω =
      (((T - T0 : ℕ) : ℝ)⁻¹) •
        ∑ t ∈ Finset.Ico T0 T, if ht : t ≤ T then pol.iterate α₀ (trajPrefix ht ω) else 0 := by rfl

theorem trajAvgDual_def (P : PrimalDualSetup ι H) (pol : CDPolicy P) (α₀ : ι → ℝ)
    (T0 T : ℕ) (ω : Fin T → ι) :
    trajAvgDual P pol α₀ T0 T ω =
      (((T - T0 : ℕ) : ℝ)⁻¹) •
        ∑ t ∈ Finset.Ico T0 T,
          if ht : t ≤ T then dualMap P (pol.iterate α₀ (trajPrefix ht ω)) else 0 := by rfl

private lemma trajPrefix_snoc {κ : Type*} {T t : ℕ} (ht : t ≤ T)
    (ω : Fin T → κ) (i : κ) :
    trajPrefix (Nat.le_succ_of_le ht) (Fin.snoc ω i) = trajPrefix ht ω := by
  ext k
  simp [trajPrefix, Fin.snoc, Nat.lt_of_lt_of_le k.2 ht]

private lemma sum_trajProb_prefix {P : PrimalDualSetup ι H} (pol : CDPolicy P) (α₀ : ι → ℝ) :
    ∀ (T : ℕ) {t : ℕ} (ht : t ≤ T) (Φ : (ι → ℝ) → ℝ),
      ∑ ω : Fin T → ι, pol.trajProb α₀ ω * Φ (pol.iterate α₀ (trajPrefix ht ω)) =
        pol.expectation α₀ t Φ
  | 0, t, ht, Φ => by
    obtain rfl : t = 0 := Nat.eq_zero_of_le_zero ht
    simp [CDPolicy.expectation_zero, CDPolicy.trajProb_zero, CDPolicy.iterate_zero]
  | T + 1, t, ht, Φ => by
    rcases Nat.of_le_succ ht with htT | rfl
    · rw [← (Fin.snocEquiv (fun _ : Fin (T + 1) ↦ ι)).sum_comp]
      simp only [Fin.snocEquiv_apply, CDPolicy.trajProb_succ, trajPrefix_snoc htT,
        Fin.init_snoc, Fin.snoc_last]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      have hinner : ∀ ω : Fin T → ι,
          ∑ i : ι, pol.trajProb α₀ ω * pol.prob ω (pol.iterate α₀ ω) i *
            Φ (pol.iterate α₀ (trajPrefix htT ω)) =
          pol.trajProb α₀ ω * Φ (pol.iterate α₀ (trajPrefix htT ω)) := by
        intro ω
        have hfac : ∀ i : ι,
            pol.trajProb α₀ ω * pol.prob ω (pol.iterate α₀ ω) i *
              Φ (pol.iterate α₀ (trajPrefix htT ω)) =
            (pol.trajProb α₀ ω * Φ (pol.iterate α₀ (trajPrefix htT ω))) *
              pol.prob ω (pol.iterate α₀ ω) i := fun i ↦ by ring
        simp_rw [hfac]
        rw [← Finset.mul_sum,
          ((isProbVec_iff (pol.prob ω (pol.iterate α₀ ω))).mp
            (pol.hprob ω (pol.iterate α₀ ω))).2,
          mul_one]
      refine (Finset.sum_congr rfl fun ω _ ↦ hinner ω).trans
        (sum_trajProb_prefix pol α₀ T htT Φ)
    · have hid : ∀ ω : Fin (T + 1) → ι, trajPrefix le_rfl ω = ω := fun ω ↦ by
        ext k; rfl
      simp_rw [hid]
      rw [CDPolicy.expectation_apply, CDPolicy.trajExpectation_apply]

private lemma dualityGap_trajAvg_le [DecidableEq ι] (P : PrimalDualSetup ι H)
    (pol : CDPolicy P) (α₀ : ι → ℝ) (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {T0 T : ℕ} (hT0 : T0 < T) (ω : Fin T → ι) :
    dualityGap P (trajAvgPrimal P pol α₀ T0 T ω) (trajAvgDual P pol α₀ T0 T ω) ≠ ⊤ ∧
      (dualityGap P (trajAvgPrimal P pol α₀ T0 T ω) (trajAvgDual P pol α₀ T0 T ω)).toReal ≤
        (((T - T0 : ℕ) : ℝ)⁻¹) *
          ∑ t ∈ Finset.Ico T0 T,
            if ht : t ≤ T then
              (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
            else 0 := by
  let S : Finset ℕ := Finset.Ico T0 T
  let m : ℝ := ((T - T0 : ℕ) : ℝ)
  have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hT0)
  let c : ℕ → ℝ := fun _ ↦ m⁻¹
  have hc_nonneg : ∀ t ∈ S, 0 ≤ c t := fun _ _ ↦ inv_nonneg.mpr hm_pos.le
  have hc_sum : ∑ t ∈ S, c t = 1 := by
    simp only [c, S, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm_pos.ne'
  let αt : ℕ → ι → ℝ := fun t ↦ if ht : t ≤ T then pol.iterate α₀ (trajPrefix ht ω) else 0
  let wt : ℕ → H := fun t ↦ if ht : t ≤ T then dualMap P (pol.iterate α₀ (trajPrefix ht ω)) else 0
  have hαt_dom : ∀ t ∈ S, ∀ i, P.g i (αt t i) ≠ ⊤ := by
    intro t ht i
    have htT : t ≤ T := (Finset.mem_Ico.mp ht).2.le
    simp only [αt, htT, ↓reduceDIte]
    exact pol.iterate_dom hα₀ hstep (trajPrefix htT ω) i
  have hwt_eq : ∀ t ∈ S, wt t = dualMap P (αt t) := by
    intro t ht
    have htT : t ≤ T := (Finset.mem_Ico.mp ht).2.le
    simp only [wt, αt, htT, ↓reduceDIte]
  have hwt_gstar_top : ∀ t ∈ S, ∀ i : ι,
      TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ) ≠ ⊤ := by
    intro t ht i
    rw [hwt_eq t ht]
    obtain ⟨u, hu⟩ := nonempty_dualResidualSet P (αt t) i
    rw [mem_dualResidualSet_iff] at hu
    exact TauCeti.ne_top_of_mem_subdifferential (innerₗ ℝ) hu
  let αBar : ι → ℝ := trajAvgPrimal P pol α₀ T0 T ω
  let wBar : H := trajAvgDual P pol α₀ T0 T ω
  have hαBar_eq : αBar = ∑ t ∈ S, c t • αt t := by
    dsimp only [αBar, trajAvgPrimal, c, m, S, αt]
    rw [Finset.smul_sum]
  have hwBar_eq : wBar = ∑ t ∈ S, c t • wt t := by
    dsimp only [wBar, trajAvgDual, c, m, S, wt]
    rw [Finset.smul_sum]
  have hdataVec : dataVec P αBar = ∑ t ∈ S, c t • dataVec P (αt t) := by
    rw [hαBar_eq, dataVec_apply]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [dataVec_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [smul_smul]
  have hf_le : P.f (dataVec P αBar) ≤ ∑ t ∈ S, c t * P.f (dataVec P (αt t)) := by
    rw [hdataVec]
    simpa [smul_eq_mul] using
      P.hf_conv.map_sum_le hc_nonneg hc_sum (fun t _ ↦ Set.mem_univ (dataVec P (αt t)))
  have hg_epi : ∀ i : ι,
      P.g i (αBar i) ≤ ((∑ t ∈ S, c t * (P.g i (αt t i)).toReal : ℝ) : EReal) := by
    intro i
    have hconv_g : Convex ℝ {p : ℝ × ℝ | P.g i p.1 ≤ p.2} :=
      (P.hg_sconv i).convex_epigraph (P.hμ i)
    have hmem : ∀ t ∈ S, (αt t i, (P.g i (αt t i)).toReal) ∈ {p : ℝ × ℝ | P.g i p.1 ≤ p.2} := by
      intro t ht
      rw [Set.mem_ofPred_eq]
      exact EReal.le_coe_toReal (hαt_dom t ht i)
    have hsum_mem := hconv_g.sum_mem hc_nonneg hc_sum hmem
    have h1 : (∑ t ∈ S, c t • (αt t i, (P.g i (αt t i)).toReal)).1 = αBar i := by
      rw [hαBar_eq, Prod.fst_sum]; simp [Finset.sum_apply, smul_eq_mul]
    have h2 : (∑ t ∈ S, c t • (αt t i, (P.g i (αt t i)).toReal)).2 =
        ∑ t ∈ S, c t * (P.g i (αt t i)).toReal := by
      rw [Prod.snd_sum]; simp [smul_eq_mul]
    rw [Set.mem_ofPred_eq, h1, h2] at hsum_mem
    exact hsum_mem
  have hg_ne_top : ∀ i : ι, P.g i (αBar i) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hg_epi i)
  have hfstar_epi :
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) wBar ≤
        ((∑ t ∈ S, c t *
          (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal : ℝ) :
            EReal) := by
    have hconv_fs := TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal))
    have hmem : ∀ t ∈ S,
        (wt t, (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal) ∈
          {p : H × ℝ |
            TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) p.1 ≤ p.2} := by
      intro t ht
      rw [Set.mem_ofPred_eq, hwt_eq t ht, dualMap_conjugate_eq]
      exact EReal.le_coe_toReal (EReal.coe_ne_top _)
    have hsum_mem := hconv_fs.sum_mem hc_nonneg hc_sum hmem
    have h1 : (∑ t ∈ S, c t •
        (wt t, (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal)).1 =
        wBar := by rw [hwBar_eq, Prod.fst_sum]; simp
    have h2 : (∑ t ∈ S, c t •
        (wt t, (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal)).2 =
        ∑ t ∈ S, c t *
          (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal := by
      rw [Prod.snd_sum]; simp [smul_eq_mul]
    rw [Set.mem_ofPred_eq, h1, h2] at hsum_mem
    exact hsum_mem
  have hfstar_ne_top :
      TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) wBar ≠ ⊤ :=
    ne_top_of_le_ne_top (EReal.coe_ne_top _) hfstar_epi
  have hgstar_epi : ∀ i : ι,
      TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wBar⟫_ℝ) ≤
        ((∑ t ∈ S, c t *
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i)
            (-⟪P.a i, wt t⟫_ℝ)).toReal : ℝ) : EReal) := by
    intro i
    have hconv_gs := TauCeti.convex_epigraph_fenchelConjugate (innerₗ ℝ) (P.g i)
    have hmem : ∀ t ∈ S,
        (-⟪P.a i, wt t⟫_ℝ,
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal) ∈
          {p : ℝ × ℝ | TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) p.1 ≤ p.2} := by
      intro t ht
      rw [Set.mem_ofPred_eq]
      exact EReal.le_coe_toReal (hwt_gstar_top t ht i)
    have hsum_mem := hconv_gs.sum_mem hc_nonneg hc_sum hmem
    have h1 : (∑ t ∈ S, c t •
        (-⟪P.a i, wt t⟫_ℝ,
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal)).1 =
        -⟪P.a i, wBar⟫_ℝ := by
      rw [hwBar_eq, Prod.fst_sum, inner_sum]
      simp [inner_smul_right, smul_eq_mul]
    have h2 : (∑ t ∈ S, c t •
        (-⟪P.a i, wt t⟫_ℝ,
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal)).2 =
        ∑ t ∈ S, c t *
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal := by
      rw [Prod.snd_sum]; simp [smul_eq_mul]
    rw [Set.mem_ofPred_eq, h1, h2] at hsum_mem
    exact hsum_mem
  have hgstar_ne_top : ∀ i : ι,
      TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wBar⟫_ℝ) ≠ ⊤ := fun i ↦
    ne_top_of_le_ne_top (EReal.coe_ne_top _) (hgstar_epi i)
  have hgap_ne_top : dualityGap P αBar wBar ≠ ⊤ := by
    rw [dualityGap_apply, dualObj_apply]
    exact EReal.add_ne_top (primalObj_ne_top_of_dom P hg_ne_top)
      (EReal.add_ne_top hfstar_ne_top (sum_ereal_ne_top' Finset.univ fun i _ ↦ hgstar_ne_top i))
  refine ⟨hgap_ne_top, ?_⟩
  have hg_real : ∀ i : ι, (P.g i (αBar i)).toReal ≤ ∑ t ∈ S, c t * (P.g i (αt t i)).toReal :=
    fun i ↦ EReal.toReal_le_toReal (hg_epi i)
      (((isProperFun_iff (P.g i)).mp (P.hg_proper i)).1 _) (EReal.coe_ne_top _)
  have hfstar_real :
      (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) wBar).toReal ≤
        ∑ t ∈ S, c t *
          (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal :=
    EReal.toReal_le_toReal hfstar_epi
      (TauCeti.fenchelConjugate_ne_bot (innerₗ H) (EReal.coe_ne_top (P.f 0)) wBar)
      (EReal.coe_ne_top _)
  have hgstar_real : ∀ i : ι,
      (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wBar⟫_ℝ)).toReal ≤
        ∑ t ∈ S, c t *
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal := fun i ↦ by
    obtain ⟨_, x₀, hx₀⟩ := (isProperFun_iff (P.g i)).mp (P.hg_proper i)
    exact EReal.toReal_le_toReal (hgstar_epi i)
      (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) hx₀ _) (EReal.coe_ne_top _)
  have hterm_real : ∀ t ∈ S, (primalDualityGap P (αt t)).toReal =
      P.f (dataVec P (αt t)) + ∑ i, (P.g i (αt t i)).toReal +
        (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal +
        ∑ i, (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal := by
    intro t ht
    rw [primalDualityGap_apply, ← hwt_eq t ht]
    exact dualityGap_toReal_eq P (hαt_dom t ht)
      (by rw [hwt_eq t ht, dualMap_conjugate_eq]; exact EReal.coe_ne_top _) (hwt_gstar_top t ht)
  have hsum_combine :
      ∑ t ∈ S, c t * (primalDualityGap P (αt t)).toReal =
        (∑ t ∈ S, c t * P.f (dataVec P (αt t))) +
          (∑ i, ∑ t ∈ S, c t * (P.g i (αt t i)).toReal) +
          (∑ t ∈ S, c t *
            (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal) +
          (∑ i, ∑ t ∈ S, c t *
            (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal) := by
    have hrew : ∑ t ∈ S, c t * (primalDualityGap P (αt t)).toReal =
        ∑ t ∈ S, (c t * P.f (dataVec P (αt t)) +
          ∑ i, c t * (P.g i (αt t i)).toReal +
          c t * (TauCeti.fenchelConjugate (innerₗ H) (fun z ↦ (P.f z : EReal)) (wt t)).toReal +
          ∑ i, c t * (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      rw [hterm_real t ht]
      simp only [mul_add, Finset.mul_sum]
    rw [hrew, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_comm (s := S) (t := Finset.univ)
        (f := fun t i ↦ c t * (P.g i (αt t i)).toReal),
      Finset.sum_comm (s := S) (t := Finset.univ)
        (f := fun t i ↦ c t *
          (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal)]
  have hfactor : m⁻¹ * ∑ t ∈ S, (if ht : t ≤ T then
      (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal else 0) =
      ∑ t ∈ S, c t * (primalDualityGap P (αt t)).toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have htT : t ≤ T := (Finset.mem_Ico.mp ht).2.le
    simp only [c, αt, htT, ↓reduceDIte]
  rw [hfactor, dualityGap_toReal_eq P hg_ne_top hfstar_ne_top hgstar_ne_top, hsum_combine]
  have h1 : ∑ i, (P.g i (αBar i)).toReal ≤ ∑ i, ∑ t ∈ S, c t * (P.g i (αt t i)).toReal :=
    Finset.sum_le_sum fun i _ ↦ hg_real i
  have h2 : ∑ i, (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wBar⟫_ℝ)).toReal ≤
      ∑ i, ∑ t ∈ S, c t *
        (TauCeti.fenchelConjugate (innerₗ ℝ) (P.g i) (-⟪P.a i, wt t⟫_ℝ)).toReal :=
    Finset.sum_le_sum fun i _ ↦ hgstar_real i
  linarith

/-- **Theorem 3.3 (eq. `(10)`, `adaptive-CD-aistats.tex:608-615`)**: whenever $\alpha^\star$
minimizes $\mathcal{O}_A$ on the effective domain,
$\frac{2}{p_{\min}} \le \frac{4 F^\circ n^2}{\varepsilon}$,
and $T \ge t_0 + 2 + \frac{5 F^\circ n^2}{\varepsilon} - \frac{1}{p_{\min}}$ (where the $+2$
accounts for integer rounding of $t_0$ and $T_0$), there exists a burn-in cutoff $T_0' < T$ such
that for any coherent (possibly time- and history-dependent) sampling policy, the averaged iterates
$(\bar{\alpha}, \bar{w})$ over $[T_0', T)$ satisfy
$\mathbb{E}[G(\bar{\alpha}, \bar{w})] \le \varepsilon$. -/
theorem main_duality_gap_complexity [DecidableEq ι] [Nonempty ι]
    (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    (hαStar_opt : ∀ α, (∀ i, P.g i (α i) ≠ ⊤) →
      (primalObj P αStar).toReal ≤ (primalObj P α).toReal)
    {pMin F0 ε : ℝ} (hpMin_pos : 0 < pMin) (hpMin_le : pMin ≤ 1)
    (hF0_pos : 0 < F0) (hε_pos : 0 < ε)
    (hε_small : 2 / pMin ≤ (4 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε)
    (hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)))
    (hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {T : ℕ}
    (hF0 : ∀ k < T, pol.trajExpectation α₀ k
      (fun ω ↦ fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω))) ≤ F0)
    (hT : phaseTransitionTime pMin F0
        (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι) + 2 +
        (5 * F0 * (Fintype.card ι : ℝ) ^ 2) / ε - 1 / pMin ≤ (T : ℝ)) :
    ∃ T0' : ℕ, T0' < T ∧
      (∀ ω : Fin T → ι,
        dualityGap P (trajAvgPrimal P pol α₀ T0' T ω) (trajAvgDual P pol α₀ T0' T ω) ≠ ⊤) ∧
      ∑ ω : Fin T → ι,
        pol.trajProb α₀ ω *
          (dualityGap P (trajAvgPrimal P pol α₀ T0' T ω)
            (trajAvgDual P pol α₀ T0' T ω)).toReal ≤ ε := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  let t0 : ℝ := phaseTransitionTime pMin F0
    (expectedSuboptimality P pol α₀ αStar 0) (Fintype.card ι)
  have ht0_nonneg : 0 ≤ t0 := le_max_left 0 _
  let k0 : ℕ := Nat.ceil t0
  have hk0_lt : (k0 : ℝ) < t0 + 1 := Nat.ceil_lt_add_one ht0_nonneg
  let R0 : ℝ := (k0 : ℝ) + (4 * F0 * n ^ 2) / ε - 2 / pMin
  have hR0_ge_k0 : (k0 : ℝ) ≤ R0 := by
    dsimp only [R0, n]
    linarith
  have hR0_nonneg : 0 ≤ R0 := le_trans (Nat.cast_nonneg k0) hR0_ge_k0
  let T0' : ℕ := Nat.ceil R0
  have hR0_le_T0' : R0 ≤ (T0' : ℝ) := Nat.le_ceil R0
  have hT0'_lt : (T0' : ℝ) < R0 + 1 := Nat.ceil_lt_add_one hR0_nonneg
  have hmax_le : max (1 / pMin) ((F0 * n ^ 2) / ε) ≤ 1 / pMin + (F0 * n ^ 2) / ε :=
    max_le_add_of_nonneg (div_nonneg zero_le_one hpMin_pos.le)
      (div_nonneg (mul_nonneg hF0_pos.le (sq_nonneg n)) hε_pos.le)
  have hdiff_ge : max (1 / pMin) ((F0 * n ^ 2) / ε) ≤ (T : ℝ) - (T0' : ℝ) := by
    have hT' : t0 + 2 + (5 * F0 * n ^ 2) / ε - 1 / pMin ≤ (T : ℝ) := hT
    have hT0'' : (T0' : ℝ) < (k0 : ℝ) + (4 * F0 * n ^ 2) / ε - 2 / pMin + 1 := hT0'_lt
    have h5 : (5 * F0 * n ^ 2) / ε = (4 * F0 * n ^ 2) / ε + (F0 * n ^ 2) / ε := by ring
    have hp2 : 2 / pMin = 2 * (1 / pMin) := by ring
    linarith
  have hT0'_lt_T : T0' < T := by
    have hpos : (0 : ℝ) < (T : ℝ) - (T0' : ℝ) :=
      lt_of_lt_of_le (lt_of_lt_of_le (div_pos one_pos hpMin_pos) (le_max_left _ _)) hdiff_ge
    have hlt : (T0' : ℝ) < (T : ℝ) := by linarith
    exact Nat.cast_lt.mp hlt
  refine ⟨T0', hT0'_lt_T, ?_, ?_⟩
  · intro ω
    exact (dualityGap_trajAvg_le P pol α₀ hα₀ hstep hT0'_lt_T ω).1
  · let m : ℝ := ((T - T0' : ℕ) : ℝ)
    have hm_eq : m = (T : ℝ) - (T0' : ℝ) := Nat.cast_sub hT0'_lt_T.le
    have hm_pos : 0 < m := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hT0'_lt_T)
    have hm_ge_inv_pMin : 1 / pMin ≤ m := by
      rw [hm_eq]; exact le_trans (le_max_left _ _) hdiff_ge
    have hm_ge_F0 : (F0 * n ^ 2) / ε ≤ m := by
      rw [hm_eq]; exact le_trans (le_max_right _ _) hdiff_ge
    let θ : ℝ := m⁻¹
    have hθ_pos : 0 < θ := inv_pos.mpr hm_pos
    have hθ_le_pMin : θ ≤ pMin := by
      dsimp only [θ]
      rw [inv_le_comm₀ hm_pos hpMin_pos]
      simpa [one_div] using hm_ge_inv_pMin
    let cStar : ℝ := (primalObj P αStar).toReal
    have hstep_gap : ∀ k < T,
        θ * pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) ≤
          expectedSuboptimality P pol α₀ αStar k -
            expectedSuboptimality P pol α₀ αStar (k + 1) +
            (θ ^ 2 * n ^ 2 / 2) * F0 := by
      intro k hk
      have hpt : ∀ ω : Fin k → ι,
          oneStepExpectation (pol.prob ω (pol.iterate α₀ ω))
              (pol.step ω (pol.iterate α₀ ω))
              (fun x ↦ (primalObj P x).toReal - cStar) ≤
            ((primalObj P (pol.iterate α₀ ω)).toReal - cStar) -
              θ * (primalDualityGap P (pol.iterate α₀ ω)).toReal +
              (θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) *
                fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)) := by
        intro ω
        set α := pol.iterate α₀ ω
        have hα : ∀ j, P.g j (α j) ≠ ⊤ := pol.iterate_dom hα₀ hstep ω
        obtain ⟨hdesc, hF_eq⟩ := coherent_descent_remark P hg_lsc α hα
          (pol.prob ω α) (hcoh ω hα) (pol.step ω α) (hstep ω hα) hθ_pos
          (fun i hi ↦ le_trans hθ_le_pMin (hpMin ω hα i hi))
        rw [hF_eq hμ] at hdesc
        have hstep_sub :
            oneStepExpectation (pol.prob ω α) (pol.step ω α)
                (fun x ↦ (primalObj P x).toReal - cStar) =
              oneStepExpectation (pol.prob ω α) (pol.step ω α)
                  (fun x ↦ (primalObj P x).toReal) - cStar := by
          simp only [oneStepExpectation_apply, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
            ((isProbVec_iff (pol.prob ω α)).mp (pol.hprob ω α)).2, one_mul]
        rw [hstep_sub]
        linarith
      have hexp := pol.trajExpectation_mono α₀ (t := k)
        (Ψ₁ := fun ω ↦ oneStepExpectation (pol.prob ω (pol.iterate α₀ ω))
          (pol.step ω (pol.iterate α₀ ω)) (fun x ↦ (primalObj P x).toReal - cStar))
        (Ψ₂ := fun ω ↦ ((primalObj P (pol.iterate α₀ ω)).toReal - cStar) -
          θ * (primalDualityGap P (pol.iterate α₀ ω)).toReal +
          (θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2) *
            fGenconv P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)))
        hpt
      rw [← CDPolicy.expectation_succ, ← expectedSuboptimality_apply,
        pol.trajExpectation_add, pol.trajExpectation_sub, pol.trajExpectation_const_mul,
        pol.trajExpectation_const_mul] at hexp
      have hF_nonneg : 0 ≤ θ ^ 2 * (Fintype.card ι : ℝ) ^ 2 / 2 := by positivity
      dsimp only [n]
      rw [expectedSuboptimality_apply (t := k), CDPolicy.expectation_apply,
        CDPolicy.expectation_apply]
      linarith [mul_le_mul_of_nonneg_left (hF0 k hk) hF_nonneg]
    have hsum_gap :
        θ * ∑ k ∈ Finset.Ico T0' T,
          pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) ≤
        expectedSuboptimality P pol α₀ αStar T0' -
          expectedSuboptimality P pol α₀ αStar T +
          m * ((θ ^ 2 * n ^ 2 / 2) * F0) := by
      rw [Finset.mul_sum]
      have hle_sum :
          ∑ k ∈ Finset.Ico T0' T,
            θ * pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) ≤
          ∑ k ∈ Finset.Ico T0' T,
            (expectedSuboptimality P pol α₀ αStar k -
              expectedSuboptimality P pol α₀ αStar (k + 1) +
              (θ ^ 2 * n ^ 2 / 2) * F0) :=
        Finset.sum_le_sum fun k hk ↦ hstep_gap k (Finset.mem_Ico.mp hk).2
      rw [Finset.sum_add_distrib, sum_Ico_sub _ hT0'_lt_T.le, Finset.sum_const,
        Nat.card_Ico, nsmul_eq_mul] at hle_sum
      exact hle_sum
    have hεT_nonneg : 0 ≤ expectedSuboptimality P pol α₀ αStar T := by
      rw [expectedSuboptimality_apply, ← pol.expectation_const α₀ 0 T]
      refine pol.expectation_mono_of_iterate α₀ T fun ω ↦ ?_
      have hdom := pol.iterate_dom hα₀ hstep ω
      linarith [hαStar_opt (pol.iterate α₀ ω) hdom]
    have hθ_m : θ * m = 1 := inv_mul_cancel₀ hm_pos.ne'
    have havg_gap_exp :
        m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
          pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) ≤
        expectedSuboptimality P pol α₀ αStar T0' + (F0 * n ^ 2) / (2 * m) := by
      dsimp only [θ] at hsum_gap hθ_m
      have h1 : m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
          pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) ≤
          expectedSuboptimality P pol α₀ αStar T0' + m * ((m⁻¹ ^ 2 * n ^ 2 / 2) * F0) := by
        linarith
      have h2 : m * ((m⁻¹ ^ 2 * n ^ 2 / 2) * F0) = (F0 * n ^ 2) / (2 * m) := by
        field_simp [hm_pos.ne']
      rwa [h2] at h1
    have hT0'_subopt : expectedSuboptimality P pol α₀ αStar T0' ≤ ε / 2 :=
      main_suboptimality_threshold P hg_lsc hμ pol α₀ αStar hα₀ hαStar
        hpMin_pos hpMin_le hF0_pos hε_pos hcoh hpMin hstep
        (fun k hk ↦ hF0 k (lt_trans hk hT0'_lt_T))
        (max_le (le_trans hR0_ge_k0 hR0_le_T0') hR0_le_T0')
    have hsecond_half : (F0 * n ^ 2) / (2 * m) ≤ ε / 2 := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      have hmul := (div_le_iff₀ hε_pos).mp hm_ge_F0
      nlinarith
    have htraj_bound :
        ∑ ω : Fin T → ι,
          pol.trajProb α₀ ω *
            (dualityGap P (trajAvgPrimal P pol α₀ T0' T ω)
              (trajAvgDual P pol α₀ T0' T ω)).toReal ≤
        m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
          pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) := by
      have h1 :
          ∑ ω : Fin T → ι,
            pol.trajProb α₀ ω *
              (dualityGap P (trajAvgPrimal P pol α₀ T0' T ω)
                (trajAvgDual P pol α₀ T0' T ω)).toReal ≤
          ∑ ω : Fin T → ι,
            pol.trajProb α₀ ω *
              (m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
                if ht : k ≤ T then
                  (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
                else 0) :=
        Finset.sum_le_sum fun ω _ ↦
          mul_le_mul_of_nonneg_left
            (dualityGap_trajAvg_le P pol α₀ hα₀ hstep hT0'_lt_T ω).2
            (pol.trajProb_nonneg α₀ ω)
      have h2 :
          ∑ ω : Fin T → ι,
            pol.trajProb α₀ ω *
              (m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
                if ht : k ≤ T then
                  (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
                else 0) =
          m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
            pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) := by
        calc ∑ ω : Fin T → ι,
              pol.trajProb α₀ ω *
                (m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
                  if ht : k ≤ T then
                    (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
                  else 0)
            = m⁻¹ * ∑ ω : Fin T → ι, ∑ k ∈ Finset.Ico T0' T,
                pol.trajProb α₀ ω *
                  (if ht : k ≤ T then
                    (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
                  else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ ↦ ?_
              rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun k _ ↦ ?_
              ring
          _ = m⁻¹ * ∑ k ∈ Finset.Ico T0' T, ∑ ω : Fin T → ι,
                pol.trajProb α₀ ω *
                  (if ht : k ≤ T then
                    (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
                  else 0) := by
              rw [Finset.sum_comm]
          _ = m⁻¹ * ∑ k ∈ Finset.Ico T0' T,
                pol.expectation α₀ k (fun α ↦ (primalDualityGap P α).toReal) := by
              congr 1
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkT : k ≤ T := (Finset.mem_Ico.mp hk).2.le
              have hinner :
                  ∑ ω : Fin T → ι,
                    pol.trajProb α₀ ω *
                      (if ht : k ≤ T then
                        (primalDualityGap P (pol.iterate α₀ (trajPrefix ht ω))).toReal
                      else 0) =
                  ∑ ω : Fin T → ι,
                    pol.trajProb α₀ ω *
                      (primalDualityGap P (pol.iterate α₀ (trajPrefix hkT ω))).toReal := by
                refine Finset.sum_congr rfl fun ω _ ↦ ?_
                simp only [hkT, ↓reduceDIte]
              rw [hinner]
              exact sum_trajProb_prefix pol α₀ T hkT (fun α ↦ (primalDualityGap P α).toReal)
      linarith
    linarith

/-! ### Remark 3.4: Uniform and Importance Sampling Corollaries -/

/-- Uniform coordinate sampling distribution $p_i = 1 / n$. -/
noncomputable def uniformProb : ι → ℝ :=
  fun _ ↦ 1 / (Fintype.card ι : ℝ)

@[simp]
theorem uniformProb_apply (i : ι) :
    (uniformProb : ι → ℝ) i = 1 / (Fintype.card ι : ℝ) := by
  simp [uniformProb]

theorem isProbVec_uniformProb [Nonempty ι] :
    IsProbVec (uniformProb : ι → ℝ) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [isProbVec_iff]
  refine ⟨fun _ ↦ div_nonneg zero_le_one hn_pos.le, ?_⟩
  simp only [uniformProb_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_one_div_cancel hn_pos.ne'

/-- Importance sampling distribution $p_i = L_i / \sum_j L_j$ (Remark 3.4;
Zhao & Zhang 2014, Theorem 5). -/
noncomputable def lipschitzImportanceProb (L : ι → ℝ) : ι → ℝ :=
  fun i ↦ L i / ∑ j, L j

@[simp]
theorem lipschitzImportanceProb_apply (L : ι → ℝ) (i : ι) :
    lipschitzImportanceProb L i = L i / ∑ j, L j := by
  simp [lipschitzImportanceProb]

theorem isProbVec_lipschitzImportanceProb [Nonempty ι] {L : ι → ℝ} (hL : ∀ i, 0 < L i) :
    IsProbVec (lipschitzImportanceProb L) := by
  have hsum_pos : 0 < ∑ j, L j :=
    Finset.sum_pos (fun j _ ↦ hL j) Finset.univ_nonempty
  rw [isProbVec_iff]
  refine ⟨fun i ↦ div_nonneg (hL i).le hsum_pos.le, ?_⟩
  simp only [lipschitzImportanceProb_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Column-norm-weighted importance sampling distribution
$p_i = L_i \|a_i\| / \sum_j L_j \|a_j\|$. -/
noncomputable def lipschitzNormImportanceProb (P : PrimalDualSetup ι H) (L : ι → ℝ) : ι → ℝ :=
  fun i ↦ (L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖

@[simp]
theorem lipschitzNormImportanceProb_apply (P : PrimalDualSetup ι H) (L : ι → ℝ) (i : ι) :
    lipschitzNormImportanceProb P L i = (L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖ := by
  simp [lipschitzNormImportanceProb]

theorem isProbVec_lipschitzNormImportanceProb (P : PrimalDualSetup ι H) {L : ι → ℝ}
    [Nonempty ι] (hL : ∀ i, 0 < L i) (ha : ∀ i, P.a i ≠ 0) :
    IsProbVec (lipschitzNormImportanceProb P L) := by
  have hw_pos : ∀ j, 0 < L j * ‖P.a j‖ := fun j ↦ mul_pos (hL j) (norm_pos_iff.mpr (ha j))
  have hsum_pos : 0 < ∑ j, L j * ‖P.a j‖ :=
    Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  rw [isProbVec_iff]
  refine ⟨fun i ↦ div_nonneg (hw_pos i).le hsum_pos.le, ?_⟩
  simp only [lipschitzNormImportanceProb_apply, ← Finset.sum_div]
  exact div_self hsum_pos.ne'

/-- Pointwise bound on $F^{(t)}_{\mathrm{gen}}$ when each $g_i$ has $L_i$-bounded support
(equivalently $g_i^*$ is $L_i$-Lipschitz by Lemma 2.2) and $p$ is coherent. -/
theorem F_genconv_le_of_boundedSupport (P : PrimalDualSetup ι H)
    {L : ι → ℝ} (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i))
    {α p : ι → ℝ} (hα : ∀ i, P.g i (α i) ≠ ⊤) (hcoh : IsCoherent P α p) :
    fGenconv P α p ≤
      (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
        ∑ i ∈ supportSet P α, (L i ^ 2 * ‖P.a i‖ ^ 2) / p i := by
  obtain ⟨_, hcoh_pos⟩ := (isCoherent_iff P α p).mp hcoh
  rw [F_genconv_def]
  have hpref : 0 ≤ 1 / ((Fintype.card ι : ℝ) ^ 2 * P.β) := by
    have hβ := P.hβ.le
    positivity
  have hsum :
      ∑ i ∈ supportSet P α, ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / p i ≤
      ∑ i ∈ supportSet P α, (4 * L i ^ 2 * ‖P.a i‖ ^ 2) / p i := by
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi' : dualResidual P α i ≠ 0 := (mem_supportSet_iff P α i).mp hi
    have hpi_pos : 0 < p i := hcoh_pos i hi'
    have hκ_nonneg : 0 ≤ dualResidual P α i := dualResidual_nonneg P α i
    have hκ_le : dualResidual P α i ≤ 2 * L i := dualResidual_le_two_mul P hsupp α i (hα i)
    have hsq : (dualResidual P α i) ^ 2 ≤ 4 * L i ^ 2 := by nlinarith
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) hpi_pos.le
  calc (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
        ∑ i ∈ supportSet P α, ((dualResidual P α i) ^ 2 * ‖P.a i‖ ^ 2) / p i
      ≤ (1 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
          ∑ i ∈ supportSet P α, (4 * L i ^ 2 * ‖P.a i‖ ^ 2) / p i :=
        mul_le_mul_of_nonneg_left hsum hpref
    _ = (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
          ∑ i ∈ supportSet P α, (L i ^ 2 * ‖P.a i‖ ^ 2) / p i := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring

private lemma F_genconv_le_of_weighted_bound (P : PrimalDualSetup ι H)
    {L : ι → ℝ} (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i))
    {α p : ι → ℝ} (hα : ∀ i, P.g i (α i) ≠ ⊤) (hcoh : IsCoherent P α p)
    {w : ι → ℝ} (hw : ∀ i ∈ supportSet P α, (L i ^ 2 * ‖P.a i‖ ^ 2) / p i ≤ w i)
    (hw_nonneg : ∀ i, 0 ≤ w i)
    {F0 : ℝ} (hF0_ge : (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * ∑ i, w i ≤ F0) :
    fGenconv P α p ≤ F0 := by
  have hbd := F_genconv_le_of_boundedSupport P hsupp hα hcoh
  have hsub :
      ∑ i ∈ supportSet P α, (L i ^ 2 * ‖P.a i‖ ^ 2) / p i ≤ ∑ i ∈ Finset.univ, w i :=
    le_trans (Finset.sum_le_sum hw)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ hw_nonneg i)
  have hpref : 0 ≤ 4 / ((Fintype.card ι : ℝ) ^ 2 * P.β) := by
    have hβ := P.hβ.le
    positivity
  linarith [mul_le_mul_of_nonneg_left hsub hpref]

/-- **Remark 3.4 (Uniform sampling; `adaptive-CD-aistats.tex:648-650`; Dünner et al. 2016,
Theorem 9)**: setting $p_i^{(t)} = 1/n$ in Theorem 3.3 yields
$\mathbb{E}[\varepsilon_A^{(t)}] \le \frac{2 F^\circ n^2 + 2 n \varepsilon_A^{(0)}}{2n + t}$
with $F^\circ \ge \frac{4}{n\beta}\sum_{i=1}^n L_i^2 \|a_i\|^2$. -/
theorem uniform_sampling_rate_corollary [DecidableEq ι] [Nonempty ι]
    (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    {L : ι → ℝ} (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i))
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hprob : ∀ {k : ℕ} (ω : Fin k → ι),
      pol.prob ω (pol.iterate α₀ ω) = (uniformProb : ι → ℝ))
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    (hε₀_nonneg : 0 ≤ expectedSuboptimality P pol α₀ αStar 0)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {F0 : ℝ} (hF0_pos : 0 < F0)
    (hF0_ge : (4 / ((Fintype.card ι : ℝ) * P.β)) * ∑ i, L i ^ 2 * ‖P.a i‖ ^ 2 ≤ F0)
    (t : ℕ) :
    expectedSuboptimality P pol α₀ αStar t ≤
      (2 * F0 * (Fintype.card ι : ℝ) ^ 2 +
        2 * (Fintype.card ι : ℝ) * expectedSuboptimality P pol α₀ αStar 0) /
        (2 * (Fintype.card ι : ℝ) + (t : ℝ)) := by
  let n : ℝ := (Fintype.card ι : ℝ)
  have hn_pos : 0 < n := Nat.cast_pos.mpr Fintype.card_pos
  have hn_ge_one : 1 ≤ n := Nat.one_le_cast.mpr Fintype.card_pos
  let pMin : ℝ := 1 / n
  have hpMin_pos : 0 < pMin := div_pos one_pos hn_pos
  have hpMin_le : pMin ≤ 1 := by
    dsimp only [pMin]; rw [div_le_one hn_pos]; exact hn_ge_one
  have hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)) := by
    intro k ω _; rw [hprob ω, isCoherent_iff]
    exact ⟨isProbVec_uniformProb, fun _ _ ↦ hpMin_pos⟩
  have hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i := by
    intro k ω _ i _; simp only [hprob ω, uniformProb_apply]; exact le_rfl
  have hF0_ge' :
      (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
        ∑ i, (Fintype.card ι : ℝ) * (L i ^ 2 * ‖P.a i‖ ^ 2) ≤ F0 := by
    have halg : (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) *
          ∑ i, (Fintype.card ι : ℝ) * (L i ^ 2 * ‖P.a i‖ ^ 2) =
        (4 / ((Fintype.card ι : ℝ) * P.β)) * ∑ i, L i ^ 2 * ‖P.a i‖ ^ 2 := by
      rw [← Finset.mul_sum]; field_simp [hn_pos.ne', P.hβ.ne']
    rwa [halg]
  have hmain := main_suboptimality_rate P hg_lsc hμ pol α₀ αStar hα₀ hαStar hε₀_nonneg
    hpMin_pos hpMin_le hF0_pos hcoh hpMin hstep (t := t)
    (fun k _ ↦ expectation_F_genconv_le_of_pointwise pol hα₀ hstep (fun ω hdom ↦
      F_genconv_le_of_weighted_bound P hsupp hdom (hcoh ω hdom)
        (fun i _ ↦ by
          simp only [hprob ω, uniformProb_apply]
          have hdiv : (L i ^ 2 * ‖P.a i‖ ^ 2) / (1 / (Fintype.card ι : ℝ)) =
              (Fintype.card ι : ℝ) * (L i ^ 2 * ‖P.a i‖ ^ 2) := by
            field_simp [hn_pos.ne']
          exact le_of_eq hdiv)
        (fun _ ↦ by positivity) hF0_ge') k)
  have hnum : 2 * F0 * n ^ 2 + 2 * expectedSuboptimality P pol α₀ αStar 0 / pMin =
      2 * F0 * n ^ 2 + 2 * n * expectedSuboptimality P pol α₀ αStar 0 := by
    dsimp only [pMin]; field_simp [hn_pos.ne']
  have hden : 2 / pMin + (t : ℝ) = 2 * n + (t : ℝ) := by
    dsimp only [pMin]; field_simp [hn_pos.ne']
  dsimp only [n] at hmain hnum hden
  rwa [hnum, hden] at hmain

/-- **Remark 3.4 (Importance sampling; `adaptive-CD-aistats.tex:648-650`; Zhao & Zhang 2014,
Theorem 5)**: setting $p_i^{(t)} = L_i / \sum_j L_j$ with $L_i > 0$ in Theorem 3.3 yields the rate
in eq. `(9)` with $p_{\min} = (\min_i L_i) / \sum_j L_j$ and
$F^\circ \ge \frac{4 (\sum_j L_j) \sum_i L_i \|a_i\|^2}{n^2 \beta}$. -/
theorem importance_sampling_rate_corollary [DecidableEq ι] [Nonempty ι]
    (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    {L : ι → ℝ} (hL_pos : ∀ i, 0 < L i) (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i))
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hprob : ∀ {k : ℕ} (ω : Fin k → ι),
      pol.prob ω (pol.iterate α₀ ω) = lipschitzImportanceProb L)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    (hε₀_nonneg : 0 ≤ expectedSuboptimality P pol α₀ αStar 0)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {F0 : ℝ} (hF0_pos : 0 < F0)
    (hF0_ge : (4 * (∑ j, L j) * ∑ i, L i * ‖P.a i‖ ^ 2) /
      ((Fintype.card ι : ℝ) ^ 2 * P.β) ≤ F0)
    (t : ℕ) :
    expectedSuboptimality P pol α₀ αStar t ≤
      (2 * F0 * (Fintype.card ι : ℝ) ^ 2 +
        2 * expectedSuboptimality P pol α₀ αStar 0 /
          ((Finset.univ.inf' Finset.univ_nonempty L) / ∑ j, L j)) /
        (2 / ((Finset.univ.inf' Finset.univ_nonempty L) / ∑ j, L j) + (t : ℝ)) := by
  let S_L : ℝ := ∑ j, L j
  have hSL_pos : 0 < S_L := Finset.sum_pos (fun j _ ↦ hL_pos j) Finset.univ_nonempty
  let Lmin : ℝ := Finset.univ.inf' Finset.univ_nonempty L
  have hLmin_pos : 0 < Lmin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hL_pos i
  let pMin : ℝ := Lmin / S_L
  have hpMin_pos : 0 < pMin := div_pos hLmin_pos hSL_pos
  have hpMin_le : pMin ≤ 1 := by
    dsimp only [pMin]; rw [div_le_one hSL_pos]
    obtain ⟨i₀, _⟩ := Finset.univ_nonempty (α := ι)
    exact le_trans (Finset.inf'_le L (Finset.mem_univ i₀))
      (Finset.single_le_sum (fun j _ ↦ (hL_pos j).le) (Finset.mem_univ i₀))
  have hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)) := by
    intro k ω _; rw [hprob ω, isCoherent_iff]
    exact ⟨isProbVec_lipschitzImportanceProb hL_pos, fun i _ ↦ div_pos (hL_pos i) hSL_pos⟩
  have hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i := by
    intro k ω _ i _; simp only [hprob ω, lipschitzImportanceProb_apply]
    exact div_le_div_of_nonneg_right (Finset.inf'_le L (Finset.mem_univ i)) hSL_pos.le
  have hF0_ge' :
      (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * ∑ i, S_L * (L i * ‖P.a i‖ ^ 2) ≤ F0 := by
    have halg : (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * ∑ i, S_L * (L i * ‖P.a i‖ ^ 2) =
        (4 * (∑ j, L j) * ∑ i, L i * ‖P.a i‖ ^ 2) / ((Fintype.card ι : ℝ) ^ 2 * P.β) := by
      rw [← Finset.mul_sum]; ring
    rwa [halg]
  exact main_suboptimality_rate P hg_lsc hμ pol α₀ αStar hα₀ hαStar hε₀_nonneg
    hpMin_pos hpMin_le hF0_pos hcoh hpMin hstep
    (fun k _ ↦ expectation_F_genconv_le_of_pointwise pol hα₀ hstep (fun ω hdom ↦
      F_genconv_le_of_weighted_bound P hsupp hdom (hcoh ω hdom)
        (fun i _ ↦ by
          simp only [hprob ω, lipschitzImportanceProb_apply]
          have hLi_ne : L i ≠ 0 := (hL_pos i).ne'
          have hdiv : (L i ^ 2 * ‖P.a i‖ ^ 2) / (L i / ∑ j, L j) =
              S_L * (L i * ‖P.a i‖ ^ 2) := by
            dsimp only [S_L]; field_simp [hLi_ne, hSL_pos.ne']
          exact le_of_eq hdiv)
        (fun i ↦ by have hLi := (hL_pos i).le; positivity) hF0_ge') k)

/-- **Remark 3.4 (Column-norm importance sampling, `adaptive-CD-aistats.tex:648-650`)**:
setting $p_i^{(t)} = L_i \|a_i\| / \sum_j L_j \|a_j\|$ with $L_i > 0$ and $a_i \ne 0$ in Theorem 3.3
yields the rate in eq. `(9)` with $p_{\min} = (\min_i L_i \|a_i\|) / \sum_j L_j \|a_j\|$ and
$F^\circ \ge \frac{4 (\sum_i L_i \|a_i\|)^2}{n^2 \beta}$. -/
theorem importance_sampling_norm_rate_corollary [DecidableEq ι] [Nonempty ι]
    (P : PrimalDualSetup ι H)
    (hg_lsc : ∀ i, LowerSemicontinuous (P.g i)) (hμ : ∀ i, P.μ i = 0)
    {L : ι → ℝ} (hL_pos : ∀ i, 0 < L i) (ha_ne : ∀ i, P.a i ≠ 0)
    (hsupp : ∀ i, HasBoundedSupport (L i) (P.g i))
    (pol : CDPolicy P) (α₀ αStar : ι → ℝ)
    (hprob : ∀ {k : ℕ} (ω : Fin k → ι),
      pol.prob ω (pol.iterate α₀ ω) = lipschitzNormImportanceProb P L)
    (hα₀ : ∀ i, P.g i (α₀ i) ≠ ⊤) (hαStar : ∀ i, P.g i (αStar i) ≠ ⊤)
    (hε₀_nonneg : 0 ≤ expectedSuboptimality P pol α₀ αStar 0)
    (hstep : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i, IsExactCoordStep P (pol.iterate α₀ ω) (pol.step ω (pol.iterate α₀ ω) i) i)
    {F0 : ℝ} (hF0_pos : 0 < F0)
    (hF0_ge : (4 * (∑ i, L i * ‖P.a i‖) ^ 2) / ((Fintype.card ι : ℝ) ^ 2 * P.β) ≤ F0)
    (t : ℕ) :
    expectedSuboptimality P pol α₀ αStar t ≤
      (2 * F0 * (Fintype.card ι : ℝ) ^ 2 +
        2 * expectedSuboptimality P pol α₀ αStar 0 /
          ((Finset.univ.inf' Finset.univ_nonempty (fun i ↦ L i * ‖P.a i‖)) /
            ∑ j, L j * ‖P.a j‖)) /
        (2 / ((Finset.univ.inf' Finset.univ_nonempty (fun i ↦ L i * ‖P.a i‖)) /
          ∑ j, L j * ‖P.a j‖) + (t : ℝ)) := by
  let w : ι → ℝ := fun i ↦ L i * ‖P.a i‖
  have hw_pos : ∀ i, 0 < w i := fun i ↦ mul_pos (hL_pos i) (norm_pos_iff.mpr (ha_ne i))
  let S_w : ℝ := ∑ j, w j
  have hSw_pos : 0 < S_w := Finset.sum_pos (fun j _ ↦ hw_pos j) Finset.univ_nonempty
  let wMin : ℝ := Finset.univ.inf' Finset.univ_nonempty w
  have hwMin_pos : 0 < wMin := (Finset.lt_inf'_iff _).mpr fun i _ ↦ hw_pos i
  let pMin : ℝ := wMin / S_w
  have hpMin_pos : 0 < pMin := div_pos hwMin_pos hSw_pos
  have hpMin_le : pMin ≤ 1 := by
    dsimp only [pMin]; rw [div_le_one hSw_pos]
    obtain ⟨i₀, _⟩ := Finset.univ_nonempty (α := ι)
    exact le_trans (Finset.inf'_le w (Finset.mem_univ i₀))
      (Finset.single_le_sum (fun j _ ↦ (hw_pos j).le) (Finset.mem_univ i₀))
  have hcoh : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      IsCoherent P (pol.iterate α₀ ω) (pol.prob ω (pol.iterate α₀ ω)) := by
    intro k ω _; rw [hprob ω, isCoherent_iff]
    exact ⟨isProbVec_lipschitzNormImportanceProb P hL_pos ha_ne,
      fun i _ ↦ div_pos (hw_pos i) hSw_pos⟩
  have hpMin : ∀ {k : ℕ} (ω : Fin k → ι), (∀ j, P.g j (pol.iterate α₀ ω j) ≠ ⊤) →
      ∀ i ∈ supportSet P (pol.iterate α₀ ω),
        pMin ≤ pol.prob ω (pol.iterate α₀ ω) i := by
    intro k ω _ i _; simp only [hprob ω, lipschitzNormImportanceProb_apply]
    exact div_le_div_of_nonneg_right (Finset.inf'_le w (Finset.mem_univ i)) hSw_pos.le
  have hF0_ge' :
      (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * ∑ i, S_w * w i ≤ F0 := by
    have halg : (4 / ((Fintype.card ι : ℝ) ^ 2 * P.β)) * ∑ i, S_w * w i =
        (4 * (∑ i, L i * ‖P.a i‖) ^ 2) / ((Fintype.card ι : ℝ) ^ 2 * P.β) := by
      rw [← Finset.mul_sum]; dsimp only [S_w, w]; ring
    rwa [halg]
  exact main_suboptimality_rate P hg_lsc hμ pol α₀ αStar hα₀ hαStar hε₀_nonneg
    hpMin_pos hpMin_le hF0_pos hcoh hpMin hstep
    (fun k _ ↦ expectation_F_genconv_le_of_pointwise pol hα₀ hstep (fun ω hdom ↦
      F_genconv_le_of_weighted_bound P hsupp hdom (hcoh ω hdom)
        (fun i _ ↦ by
          simp only [hprob ω, lipschitzNormImportanceProb_apply]
          have hwi_ne : w i ≠ 0 := (hw_pos i).ne'
          have hdiv : (L i ^ 2 * ‖P.a i‖ ^ 2) / ((L i * ‖P.a i‖) / ∑ j, L j * ‖P.a j‖) =
              S_w * w i := by
            dsimp only [S_w, w] at hwi_ne ⊢; field_simp [hwi_ne, hSw_pos.ne']
          exact le_of_eq hdiv)
        (fun i ↦ mul_nonneg hSw_pos.le (hw_pos i).le) hF0_ge') k)
end MainConvergence
end Papers.arxiv_1703_02518
