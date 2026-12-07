module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mitrofan M. Choban, Vasile Berinde, "Two
   open problems in the fixed point theory of contractive type mappings on first-countable
   quasimetric spaces", arXiv:1701.00519 (v1), https://arxiv.org/abs/1701.00519. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1701_00519.Defs

import Mathlib.Tactic
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Fixed Point Theorems on Distance, Quasimetric, and Local $b$-Metric Spaces

This module formalizes the fixed point theorems and dislocated-completeness reductions from
Sections 2 and 4 of Mitrofan M. Choban and Vasile Berinde, *Two open problems in the fixed point
theory of contractive type mappings on first-countable quasimetric spaces* (`arXiv:1701.00519v1`).

## Main declarations

- `prop_2_1_lipschitz`, `prop_2_1_continuous`, `prop_2_1_continuous_of_isHDistance`: Proposition
  2.1 on continuity and fixed-point existence when a Picard orbit converges in an
  $H$-distance space.
- `thm_2_2`, `thm_2_2_of_accPt`: Theorem 2.2 on fixed points, absence of
  periodic non-fixed points, first-countability, and Hausdorffness when an orbit has an
  accumulation point and vanishing step sizes.
- `thm_2_3`: Theorem 2.3 on contractions in $(N, H)$-distance spaces with a
  Picard orbit having an accumulation point.
- `cor_2_4`, `cor_2_5`: Corollaries 2.4 and 2.5 on quasimetric
  and complete quasimetric spaces.
- `thm_2_4`: Theorem 2.6 on contractions in complete $H$-distance spaces
  satisfying the local $b$-metric inequality.
- `isCauchySeq_sumSymmetrizeDist_iff`, `isDislocatedComplete_iff_isComplete_sumSymmetrizeDist`,
  `isDislocatedComplete_iff_completeSpace_sumSymmetrize`,
  `isDislocatedComplete_iff_isComplete_of_symm`, `lemma_4_1`,
  `thm_4_2_contraction_dislocatedComplete`: Section 4 equivalence between dislocated completeness
  of $(X, d)$ and completeness of $(X, d_s)$, Lemma 4.1, and the Banach
  contraction principle on dislocated complete quasimetric spaces.

## Source correspondence

- `main.tex`, Section 2 (Proposition 2.1, Theorem 2.2, Theorem 2.3, Corollary 2.4, Corollary 2.5,
  Theorem 2.6, lines 294–478) and Section 4 (Lemma 4.1, lines 900–953).
-/

public section

open Filter Function PaperLib Set TopologicalSpace Topology
open scoped NNReal

namespace Papers.arxiv_1701_00519

/-! ### Proposition 2.1 -/

section Proposition21

variable {X : Type*}

/-- Proposition 2.1 (`main.tex`, lines 294–300, Lipschitz case): in an $H$-distance space $(X, d)$,
any $\lambda$-Lipschitzian self-map $\varphi$ with a convergent Picard orbit $O(x_0, \varphi)$ is
$\mathcal{T}(d)$-continuous and fixes the limit $a$. -/
theorem prop_2_1_lipschitz {d : X → X → ℝ} (hH : IsHDistance d)
    {lam : ℝ} {φ : X → X} (hφ : IsLipschitzWith d lam φ)
    {x₀ a : X} (hconv : ConvergesTo d (fun n ↦ φ^[n] x₀) a) :
    @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∧
      Function.IsFixedPt φ a := by
  refine ⟨hφ.continuous_weakMetricTopology hH.isDistance, ?_⟩
  have hshift : ConvergesTo d (fun n ↦ φ^[n + 1] x₀) a :=
    (convergesTo_shift_iff d (fun n ↦ φ^[n] x₀) a).mpr hconv
  have hmap : ConvergesTo d (fun n ↦ φ^[n + 1] x₀) (φ a) := by
    rw [convergesTo_iff] at hconv ⊢
    have hmul : Tendsto (fun n ↦ lam * d a (φ^[n] x₀)) atTop (nhds 0) := by
      simpa using hconv.const_mul lam
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hmul
      (fun n ↦ hH.isDistance.nonneg (φ a) (φ^[n + 1] x₀)) (fun n ↦ ?_)
    rw [Function.iterate_succ_apply']
    exact hφ.2 a (φ^[n] x₀)
  exact hH.eq_of_convergesTo hmap hshift

private lemma IsHDistance.pos_of_ne {d : X → X → ℝ} (hH : IsHDistance d) {x y : X}
    (hxy : x ≠ y) : 0 < d x y := by
  obtain ⟨δ, hδ, hsum⟩ := hH.2 hxy
  have h := hsum y
  rw [hH.isDistance.self y, add_zero] at h
  exact lt_of_lt_of_le hδ h

private lemma exists_pos_forall_lt_le {X : Type*} {d : X → X → ℝ} (hH : IsHDistance d)
    (u : ℕ → X) (z : X) (N : ℕ) :
    ∃ r > 0, ∀ n < N, u (n + 1) ≠ z → r ≤ d z (u (n + 1)) := by
  induction N with
  | zero => exact ⟨1, zero_lt_one, fun _ hn ↦ absurd hn (Nat.not_lt_zero _)⟩
  | succ N ih =>
    obtain ⟨r₀, hr₀, hN⟩ := ih
    by_cases hEq : u (N + 1) = z
    · refine ⟨r₀, hr₀, fun n hn hne ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact hN n hlt hne
      · exact absurd hEq hne
    · refine ⟨min r₀ (d z (u (N + 1))), lt_min hr₀ (hH.pos_of_ne (Ne.symm hEq)),
        fun n hn hne ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hlt | rfl
      · exact (min_le_left _ _).trans (hN n hlt hne)
      · exact min_le_right _ _

/-- Proposition 2.1 (`main.tex`, lines 294–300, general continuous case in $\mathcal{T}(d)$):
in any $H$-distance space $(X, d)$, if $\varphi : X \to X$ is $\mathcal{T}(d)$-continuous and
$d(a, \varphi^n(x_0)) \to 0$, then $\varphi(a) = a$. -/
theorem prop_2_1_continuous_of_isHDistance {d : X → X → ℝ} (hH : IsHDistance d)
    {φ : X → X}
    (hcont : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ)
    {x₀ a : X} (hconv : ConvergesTo d (fun n ↦ φ^[n] x₀) a) :
    Function.IsFixedPt φ a := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  by_contra hne
  let u : ℕ → X := fun n ↦ φ^[n] x₀
  let K : Set X := {x : X | x ≠ φ a ∧ (x = a ∨ ∃ n : ℕ, x = u (n + 1))}
  have hK_open : IsOpen Kᶜ := by
    rw [Metric.isOpen_weakMetricTopology_iff]
    intro x hx
    simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_ne_iff, not_or,
      not_exists, K] at hx
    rcases hx with rfl | ⟨hxa, hxu⟩
    · obtain ⟨δ, hδ, hsum⟩ := hH.2 (Ne.symm hne)
      obtain ⟨N, hN⟩ := (convergesTo_iff_eps hH.isDistance).mp hconv (δ / 2) (half_pos hδ)
      obtain ⟨r₀, hr₀, hfin⟩ := exists_pos_forall_lt_le hH u (φ a) N
      refine ⟨min (δ / 2) (min r₀ (d (φ a) a)),
        lt_min (half_pos hδ) (lt_min hr₀ (hH.pos_of_ne hne)), fun y hy ↦ ?_⟩
      rw [QuasiUniformity.mem_forwardOpenBall] at hy
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_ne_iff, K]
      by_cases hyφ : y = φ a
      · exact Or.inl hyφ
      · refine Or.inr fun hmem ↦ ?_
        rcases hmem with rfl | ⟨n, rfl⟩
        · exact lt_irrefl _ (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
        · by_cases hnN : n < N
          · exact lt_irrefl _
              (hy.trans_le ((min_le_right _ _).trans ((min_le_left _ _).trans (hfin n hnN hyφ))))
          · have h1 := hN (n + 1) (by omega)
            have h2 := hsum (u (n + 1))
            have h3 : δ / 2 ≤ d (φ a) (u (n + 1)) := by linarith
            exact lt_irrefl _ (hy.trans_le ((min_le_left _ _).trans h3))
    · obtain ⟨δ, hδ, hsum⟩ := hH.2 hxa
      obtain ⟨N, hN⟩ := (convergesTo_iff_eps hH.isDistance).mp hconv (δ / 2) (half_pos hδ)
      obtain ⟨r₀, hr₀, hfin⟩ := exists_pos_forall_lt_le hH u x N
      refine ⟨min (δ / 2) (min r₀ (d x a)),
        lt_min (half_pos hδ) (lt_min hr₀ (hH.pos_of_ne hxa)), fun y hy ↦ ?_⟩
      rw [QuasiUniformity.mem_forwardOpenBall] at hy
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_ne_iff, K]
      refine Or.inr fun hmem ↦ ?_
      rcases hmem with rfl | ⟨n, rfl⟩
      · exact lt_irrefl _ (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      · by_cases hnN : n < N
        · exact lt_irrefl _ (hy.trans_le
            ((min_le_right _ _).trans ((min_le_left _ _).trans (hfin n hnN (Ne.symm (hxu n))))))
        · have h1 := hN (n + 1) (by omega)
          have h2 := hsum (u (n + 1))
          have h3 : δ / 2 ≤ d x (u (n + 1)) := by linarith
          exact lt_irrefl _ (hy.trans_le ((min_le_left _ _).trans h3))
  have hφa_mem : φ a ∈ Kᶜ := by simp [K]
  have htend_u : Tendsto u atTop (nhds a) := hconv.tendsto_weakMetricTopology
  have htend_succ : Tendsto (fun n ↦ u (n + 1)) atTop (nhds (φ a)) := by
    have hcomp : Tendsto (fun n ↦ φ (u n)) atTop (nhds (φ a)) := (hcont.tendsto a).comp htend_u
    simpa only [u, Function.iterate_succ_apply'] using hcomp
  have hev : ∀ᶠ n in atTop, u (n + 1) ∈ Kᶜ := htend_succ.eventually (hK_open.mem_nhds hφa_mem)
  have hpos := hH.pos_of_ne (Ne.symm hne)
  obtain ⟨M, hM⟩ := (convergesTo_iff_eps hH.isDistance).mp hconv (d a (φ a)) hpos
  have hev_eq : ∀ᶠ m in atTop, u (m + 1) = φ a :=
    hev.mono fun m hm ↦ by
      simp only [mem_compl_iff, mem_ofPred_eq, not_and_or, not_ne_iff, K] at hm
      exact hm.resolve_right (fun h ↦ h (Or.inr ⟨m, rfl⟩))
  obtain ⟨m, hm1, hm2⟩ := (hev_eq.and (eventually_ge_atTop M)).exists
  have hlt := hM (m + 1) (by omega)
  dsimp only [u] at hm1
  rw [hm1] at hlt
  exact lt_irrefl _ hlt

/-- Proposition 2.1 (`main.tex`, lines 294–300, continuous case with forward-ball neighborhoods):
in an $H$-distance space $(X, d)$ whose forward open balls are $\mathcal{T}(d)$-neighborhoods of
their centers, any $\mathcal{T}(d)$-continuous self-map with a convergent Picard orbit has a fixed
point. -/
theorem prop_2_1_continuous {d : X → X → ℝ} (hH : IsHDistance d)
    (hball : ∀ x : X, ∀ r > 0,
      QuasiUniformity.forwardOpenBall d x r ∈ @nhds X (Metric.weakMetricTopology d) x)
    {φ : X → X}
    (hcont : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ)
    {x₀ a : X} (hconv : ConvergesTo d (fun n ↦ φ^[n] x₀) a) :
    Function.IsFixedPt φ a := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  have : T2Space X := t2Space_iff_disjoint_nhds.mpr fun {x y} hxy ↦ by
    obtain ⟨δ, hδ, hdisj⟩ := (isHDistance_iff_disjoint_balls.mp hH).2 hxy
    exact Filter.disjoint_of_disjoint_of_mem hdisj (hball x δ hδ) (hball y δ hδ)
  have htend_a : Tendsto (fun n ↦ φ^[n + 1] x₀) atTop (nhds a) :=
    ((convergesTo_shift_iff d (fun n ↦ φ^[n] x₀) a).mpr hconv).tendsto_weakMetricTopology
  have htend_φa : Tendsto (fun n ↦ φ^[n + 1] x₀) atTop (nhds (φ a)) := by
    have hcomp : Tendsto (fun n ↦ φ (φ^[n] x₀)) atTop (nhds (φ a)) :=
      (hcont.tendsto a).comp hconv.tendsto_weakMetricTopology
    simpa only [Function.iterate_succ_apply'] using hcomp
  exact tendsto_nhds_unique htend_φa htend_a

end Proposition21

/-! ### Theorem 2.2, Theorem 2.3, and Corollaries 2.4–2.5 -/

section Theorems22And23

variable {X : Type*}

private lemma isFixedPt_of_iterate_eq_of_tendsto_step {d : X → X → ℝ} (hN : IsNDistance d)
    (hH : IsHDistance d) {φ : X → X} {y : X}
    (hstep : Tendsto (fun n ↦ d (φ^[n] y) (φ^[n + 1] y)) atTop (nhds 0))
    {k m : ℕ} (hm : 1 ≤ m) (hper : φ^[k] y = φ^[k + m] y) :
    Function.IsFixedPt φ (φ^[k] y) := by
  have hmul : ∀ j : ℕ, φ^[k + j * m] y = φ^[k] y := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have heq : k + (j + 1) * m = m + (k + j * m) := by ring
      rw [heq, Function.iterate_add_apply, ih, ← Function.iterate_add_apply, Nat.add_comm m k,
        ← hper]
  have hmono : Tendsto (fun j : ℕ ↦ k + j * m) atTop atTop :=
    tendsto_atTop_atTop.mpr fun B ↦ ⟨B, fun j hj ↦ by nlinarith⟩
  have hconst : Tendsto (fun _ : ℕ ↦ d (φ^[k] y) (φ (φ^[k] y))) atTop (nhds 0) := by
    have hcomp := hstep.comp hmono
    refine hcomp.congr fun j ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Function.iterate_succ_apply', hmul j]
  have hd0 : d (φ^[k] y) (φ (φ^[k] y)) = 0 := tendsto_const_nhds_iff.mp hconst
  exact ((hN.eq_zero_iff_of_isHDistance hH).mp hd0).symm

/-- Theorem 2.2 (`main.tex`, lines 312–330): let $d$ be simultaneously an $N$-distance and an
$H$-distance on $X$, let $\varphi : X \to X$ be $\mathcal{T}(d)$-continuous or
$\lambda$-Lipschitzian, and assume that for some $e \in X$ the Picard orbit $O(e, \varphi)$
has an accumulation point and satisfies
$\lim_{n \to \infty} d(\varphi^n(e), \varphi^{n+1}(e)) = 0$. Then:
1. $\mathrm{Fix}(\varphi) \ne \emptyset$ and every accumulation point of $O(e, \varphi)$ is a
   fixed point of $\varphi$;
2. $O(e, \varphi)$ has no periodic non-fixed points;
3. if $\lim_{n \to \infty} d(\varphi^n(y), \varphi^{n+1}(y)) = 0$ for all $y \in X$, then every
   periodic point of $\varphi$ is a fixed point of $\varphi$;
4. $(X, \mathcal{T}(d))$ is first-countable and Hausdorff. -/
theorem thm_2_2 {d : X → X → ℝ} (hN : IsNDistance d) (hH : IsHDistance d)
    {φ : X → X}
    (hφ : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∨
      ∃ lam, IsLipschitzWith d lam φ)
    (e : X)
    (hacc : ∃ b, @MapClusterPt X (Metric.weakMetricTopology d) ℕ b Filter.atTop
      (fun n ↦ φ^[n] e))
    (hstep : Filter.Tendsto (fun n ↦ d (φ^[n] e) (φ^[n + 1] e)) Filter.atTop (nhds 0)) :
    ((∃ p, Function.IsFixedPt φ p) ∧
      ∀ b, @MapClusterPt X (Metric.weakMetricTopology d) ℕ b Filter.atTop (fun n ↦ φ^[n] e) →
        Function.IsFixedPt φ b) ∧
    (∀ k m : ℕ, 1 ≤ m → φ^[k] e = φ^[k + m] e → Function.IsFixedPt φ (φ^[k] e)) ∧
    ((∀ y : X, Filter.Tendsto (fun n ↦ d (φ^[n] y) (φ^[n + 1] y)) Filter.atTop (nhds 0)) →
      ∀ y : X, ∀ m : ℕ, 1 ≤ m → φ^[m] y = y → Function.IsFixedPt φ y) ∧
    (@FirstCountableTopology X (Metric.weakMetricTopology d) ∧
      @T2Space X (Metric.weakMetricTopology d)) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  have : FirstCountableTopology X := hN.firstCountableTopology
  have : T2Space X := hN.t2Space_of_isHDistance hH
  have hcont : Continuous φ :=
    hφ.elim id fun ⟨_, hlip⟩ ↦ hlip.continuous_weakMetricTopology hN.isDistance
  have hfixed_of_cluster : ∀ b : X,
      MapClusterPt b atTop (fun n ↦ φ^[n] e) → Function.IsFixedPt φ b := by
    intro b hb
    have hfreq := mapClusterPt_iff_frequently.mp hb
    have hex_step : ∀ (j M : ℕ), ∃ n ≥ M,
        φ^[n] e ∈ QuasiUniformity.forwardOpenBall d b (1 / ((j : ℝ) + 1)) := by
      intro j M
      have hf := frequently_atTop.mp (hfreq _
        (hN.forwardOpenBall_mem_nhds b (one_div_pos.mpr (Nat.cast_add_one_pos j)))) M
      exact hf
    choose step hstep_ge hstep_ball using hex_step
    let ns : ℕ → ℕ := Nat.rec (step 0 0) (fun j prev ↦ step (j + 1) (prev + 1))
    have hns_mono : StrictMono ns := by
      refine strictMono_nat_of_lt_succ fun j ↦ ?_
      have hge : ns j + 1 ≤ ns (j + 1) := hstep_ge (j + 1) (ns j + 1)
      omega
    have hconv_b : ConvergesTo d (fun k ↦ φ^[ns k] e) b := by
      rw [convergesTo_iff_eps hN.isDistance]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
      refine ⟨J, fun k hk ↦ ?_⟩
      have hmem : φ^[ns k] e ∈ QuasiUniformity.forwardOpenBall d b (1 / ((k : ℝ) + 1)) := by
        cases k with
        | zero => change φ^[step 0 0] e ∈ _; exact hstep_ball 0 0
        | succ k => change φ^[step (k + 1) (ns k + 1)] e ∈ _; exact hstep_ball (k + 1) (ns k + 1)
      rw [QuasiUniformity.mem_forwardOpenBall] at hmem
      have hle : (J : ℝ) + 1 ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hk 1
      exact hmem.trans_le ((one_div_le_one_div_of_le (by positivity) hle).trans hJ.le)
    have hns_tend : Tendsto (fun k ↦ φ^[ns k] e) atTop (nhds b) :=
      hconv_b.tendsto_weakMetricTopology
    have hstep_sub : Tendsto (fun k ↦ d (φ^[ns k] e) (φ^[ns k + 1] e)) atTop (nhds 0) :=
      hstep.comp hns_mono.tendsto_atTop
    have hconv_succ_b : ConvergesTo d (fun k ↦ φ^[ns k + 1] e) b := by
      rw [convergesTo_iff_eps hN.isDistance]
      intro ε hε
      obtain ⟨δ, hδ, htri⟩ := hN.exists_delta b (half_pos hε)
      obtain ⟨N₁, hN₁⟩ := (convergesTo_iff_eps hN.isDistance).mp hconv_b δ hδ
      have hstep_eps : ∀ᶠ k in atTop, d (φ^[ns k] e) (φ^[ns k + 1] e) < δ :=
        hstep_sub.eventually (Iio_mem_nhds hδ)
      rw [eventually_atTop] at hstep_eps
      obtain ⟨N₂, hN₂⟩ := hstep_eps
      refine ⟨max N₁ N₂, fun k hk ↦ ?_⟩
      have h1 : d b (φ^[ns k] e) ≤ δ := (hN₁ k ((le_max_left N₁ N₂).trans hk)).le
      have h2 : d (φ^[ns k] e) (φ^[ns k + 1] e) ≤ δ :=
        (hN₂ k ((le_max_right N₁ N₂).trans hk)).le
      exact (htri _ _ h1 h2).trans_lt (half_lt_self hε)
    have htend_b : Tendsto (fun k ↦ φ^[ns k + 1] e) atTop (nhds b) :=
      hconv_succ_b.tendsto_weakMetricTopology
    have htend_φb : Tendsto (fun k ↦ φ^[ns k + 1] e) atTop (nhds (φ b)) := by
      have hcomp : Tendsto (fun k ↦ φ (φ^[ns k] e)) atTop (nhds (φ b)) :=
        (hcont.tendsto b).comp hns_tend
      simpa only [Function.iterate_succ_apply'] using hcomp
    exact tendsto_nhds_unique htend_φb htend_b
  obtain ⟨b₀, hb₀⟩ := hacc
  refine ⟨⟨⟨b₀, hfixed_of_cluster b₀ hb₀⟩, hfixed_of_cluster⟩, ?_, ?_,
    ⟨inferInstance, inferInstance⟩⟩
  · intro k m hm hper
    exact isFixedPt_of_iterate_eq_of_tendsto_step hN hH hstep hm hper
  · intro hall y m hm hper
    have hper0 : φ^[0] y = φ^[0 + m] y := by simpa using hper.symm
    simpa using isFixedPt_of_iterate_eq_of_tendsto_step hN hH (hall y) hm hper0

/-- Bridge from set-accumulation point
`AccPt b (Filter.principal (Set.range (fun n ↦ φ^[n + 1] e)))` to Theorem 2.2
(`thm_2_2`, `main.tex`, lines 312–330) in an $(N, H)$-distance space. -/
theorem thm_2_2_of_accPt {d : X → X → ℝ} (hN : IsNDistance d) (hH : IsHDistance d)
    {φ : X → X}
    (hφ : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∨
      ∃ lam, IsLipschitzWith d lam φ)
    (e : X)
    (hacc : ∃ b, @AccPt X (Metric.weakMetricTopology d) b
      (Filter.principal (Set.range (fun n ↦ φ^[n + 1] e))))
    (hstep : Filter.Tendsto (fun n ↦ d (φ^[n] e) (φ^[n + 1] e)) Filter.atTop (nhds 0)) :
    ((∃ p, Function.IsFixedPt φ p) ∧
      ∀ b, @MapClusterPt X (Metric.weakMetricTopology d) ℕ b Filter.atTop (fun n ↦ φ^[n] e) →
        Function.IsFixedPt φ b) ∧
    (∀ k m : ℕ, 1 ≤ m → φ^[k] e = φ^[k + m] e → Function.IsFixedPt φ (φ^[k] e)) ∧
    ((∀ y : X, Filter.Tendsto (fun n ↦ d (φ^[n] y) (φ^[n + 1] y)) Filter.atTop (nhds 0)) →
      ∀ y : X, ∀ m : ℕ, 1 ≤ m → φ^[m] y = y → Function.IsFixedPt φ y) ∧
    (@FirstCountableTopology X (Metric.weakMetricTopology d) ∧
      @T2Space X (Metric.weakMetricTopology d)) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  have : T2Space X := hN.t2Space_of_isHDistance hH
  obtain ⟨b, hb⟩ := hacc
  have hcl : b ∈ closure (Set.range (fun n ↦ φ^[n + 1] e) \ {b}) :=
    mem_closure_iff_clusterPt.mpr (accPt_principal_iff_clusterPt.mp hb)
  have hex_ge : ∀ (r : ℝ) (hr : 0 < r) (M : ℕ),
      ∃ n ≥ M, φ^[n + 1] e ∈ QuasiUniformity.forwardOpenBall d b r := by
    intro r hr M
    let F : Set X := (fun n ↦ φ^[n + 1] e) '' Set.Iio M
    have hF_closed : IsClosed (F \ {b}) := ((Set.finite_Iio M).image _).sdiff.isClosed
    have hb_not_mem : b ∉ F \ {b} := fun h ↦ h.2 rfl
    have hU : QuasiUniformity.forwardOpenBall d b r ∩ (F \ {b})ᶜ ∈ nhds b :=
      Filter.inter_mem (hN.forwardOpenBall_mem_nhds b hr) (hF_closed.compl_mem_nhds hb_not_mem)
    obtain ⟨y, hyU, hyS⟩ := mem_closure_iff_nhds.mp hcl _ hU
    obtain ⟨⟨n, rfl⟩, hyb⟩ := hyS
    refine ⟨n, ?_, hyU.1⟩
    by_contra! hlt
    exact hyU.2 ⟨⟨n, hlt, rfl⟩, hyb⟩
  have hseq : ∃ ns : ℕ → ℕ, StrictMono ns ∧ Tendsto (fun j ↦ φ^[ns j] e) atTop (nhds b) := by
    choose step hstep_ge hstep_ball using fun (j M : ℕ) ↦
      hex_ge (1 / ((j : ℝ) + 1)) (one_div_pos.mpr (Nat.cast_add_one_pos j)) M
    let g : ℕ → ℕ := Nat.rec (step 0 0) (fun j prev ↦ step (j + 1) (prev + 1))
    refine ⟨fun j ↦ g j + 1, ?_, ?_⟩
    · refine strictMono_nat_of_lt_succ fun j ↦ ?_
      have hge : g j + 1 ≤ g (j + 1) := hstep_ge (j + 1) (g j + 1)
      omega
    · refine ConvergesTo.tendsto_weakMetricTopology ?_
      rw [convergesTo_iff_eps hN.isDistance]
      intro ε hε
      obtain ⟨J, hJ⟩ := exists_nat_one_div_lt hε
      refine ⟨J, fun j hj ↦ ?_⟩
      have hmem : φ^[g j + 1] e ∈ QuasiUniformity.forwardOpenBall d b (1 / ((j : ℝ) + 1)) := by
        cases j with
        | zero => change φ^[step 0 0 + 1] e ∈ _; exact hstep_ball 0 0
        | succ j => change φ^[step (j + 1) (g j + 1) + 1] e ∈ _; exact hstep_ball (j + 1) (g j + 1)
      rw [QuasiUniformity.mem_forwardOpenBall] at hmem
      have hle : (J : ℝ) + 1 ≤ (j : ℝ) + 1 := by exact_mod_cast Nat.add_le_add_right hj 1
      exact hmem.trans_le ((one_div_le_one_div_of_le (by positivity) hle).trans hJ.le)
  obtain ⟨ns, hns_mono, hns_tend⟩ := hseq
  have hcluster : MapClusterPt b atTop (fun n ↦ φ^[n] e) := by
    rw [mapClusterPt_iff_frequently]
    intro s hs
    rw [frequently_atTop]
    intro N
    obtain ⟨J, hJ⟩ := eventually_atTop.mp (hns_tend.eventually hs)
    let k := max J N
    exact ⟨ns k, (le_max_right J N).trans (hns_mono.id_le k), hJ k (le_max_left J N)⟩
  exact thm_2_2 hN hH hφ e ⟨b, hcluster⟩ hstep

private lemma IsContractionWith.dist_iterate_le {d : X → X → ℝ} {lam : ℝ} {φ : X → X}
    (hφ : IsContractionWith d lam φ) (x y : X) (n : ℕ) :
    d (φ^[n] x) (φ^[n] y) ≤ lam ^ n * d x y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
    calc d (φ (φ^[n] x)) (φ (φ^[n] y)) ≤ lam * d (φ^[n] x) (φ^[n] y) := hφ.2.2 _ _
      _ ≤ lam * (lam ^ n * d x y) := mul_le_mul_of_nonneg_left ih hφ.1
      _ = lam * lam ^ n * d x y := by ring

private lemma IsContractionWith.tendsto_dist_iterate_zero {d : X → X → ℝ} (hd : IsDistance d)
    {lam : ℝ} {φ : X → X} (hφ : IsContractionWith d lam φ) (x y : X) :
    Tendsto (fun n ↦ d (φ^[n] x) (φ^[n] y)) atTop (nhds 0) := by
  have hpow : Tendsto (fun n ↦ lam ^ n * d x y) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hφ.1 hφ.2.1).mul_const (d x y)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hpow
    (fun n ↦ hd.nonneg _ _) (fun n ↦ hφ.dist_iterate_le x y n)

/-- Theorem 2.3 (`main.tex`, lines 379–392): let $d$ be simultaneously an $N$-distance and an
$H$-distance on $X$ and let $\varphi : X \to X$ be a $\lambda$-contraction such that for some
$a \in X$ the Picard orbit $O(a, \varphi)$ has an accumulation point. Then:
1. $\varphi$ is $\mathcal{T}(d)$-continuous and has a unique fixed point;
2. every periodic point of $\varphi$ is a fixed point of $\varphi$;
3. every Picard orbit converges (and dislocated-converges) to the unique fixed point. -/
theorem thm_2_3 {d : X → X → ℝ} (hN : IsNDistance d) (hH : IsHDistance d)
    {lam : ℝ} {φ : X → X} (hφ : IsContractionWith d lam φ)
    (a : X)
    (hacc : ∃ b, @MapClusterPt X (Metric.weakMetricTopology d) ℕ b Filter.atTop
      (fun n ↦ φ^[n] a)) :
    (@Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∧
      ∃! b, Function.IsFixedPt φ b) ∧
    (∀ y : X, ∀ m : ℕ, 1 ≤ m → φ^[m] y = y → Function.IsFixedPt φ y) ∧
    (∃ b, Function.IsFixedPt φ b ∧
      ∀ x : X,
        ConvergesTo d (fun n ↦ φ^[n] x) b ∧ DislocatedConvergesTo d (fun n ↦ φ^[n] x) b) := by
  have hstep_all : ∀ y : X, Tendsto (fun n ↦ d (φ^[n] y) (φ^[n + 1] y)) atTop (nhds 0) := by
    intro y
    refine (hφ.tendsto_dist_iterate_zero hN.isDistance y (φ y)).congr fun n ↦ ?_
    rw [← Function.iterate_succ_apply, Function.iterate_succ_apply']
  have h22 := thm_2_2 hN hH (Or.inr ⟨lam, hφ.isLipschitzWith⟩) a hacc (hstep_all a)
  obtain ⟨⟨b, hb_fix⟩, _⟩ := h22.1
  have huniq : ∀ y : X, Function.IsFixedPt φ y → y = b := by
    intro y hy
    have hle : d y b ≤ lam * d y b := by
      simpa only [hy.eq, hb_fix.eq] using hφ.2.2 y b
    have hnonneg : 0 ≤ d y b := hN.isDistance.nonneg y b
    have hd0 : d y b = 0 := by nlinarith [hφ.2.1]
    exact (hN.eq_zero_iff_of_isHDistance hH).mp hd0
  have horb_conv : ∀ x : X,
      ConvergesTo d (fun n ↦ φ^[n] x) b ∧ DislocatedConvergesTo d (fun n ↦ φ^[n] x) b := by
    intro x
    have h1 : Tendsto (fun n ↦ d b (φ^[n] x)) atTop (nhds 0) := by
      refine (hφ.tendsto_dist_iterate_zero hN.isDistance b x).congr fun n ↦ ?_
      rw [hb_fix.iterate n]
    have h2 : Tendsto (fun n ↦ d (φ^[n] x) b) atTop (nhds 0) := by
      refine (hφ.tendsto_dist_iterate_zero hN.isDistance x b).congr fun n ↦ ?_
      rw [hb_fix.iterate n]
    refine ⟨h1, ?_⟩
    rw [dislocatedConvergesTo_iff]
    simpa only [Metric.sumSymmetrizeDist_def, add_zero] using h2.add h1
  refine ⟨⟨hφ.isLipschitzWith.continuous_weakMetricTopology hN.isDistance, ⟨b, hb_fix, huniq⟩⟩,
    h22.2.2.1 hstep_all, ⟨b, hb_fix, horb_conv⟩⟩

/-- Corollary 2.4 (`main.tex`, lines 420–439): specialization of Theorem 2.2 to
$T_0$-quasimetric $H$-distance spaces. -/
theorem cor_2_4 {d : X → X → ℝ} [Metric.IsT0QuasiMetric d] (hH : IsHDistance d)
    {φ : X → X}
    (hφ : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∨
      ∃ lam, IsLipschitzWith d lam φ)
    (e : X)
    (hacc : ∃ b, @MapClusterPt X (Metric.weakMetricTopology d) ℕ b Filter.atTop
      (fun n ↦ φ^[n] e))
    (hstep : Filter.Tendsto (fun n ↦ d (φ^[n] e) (φ^[n + 1] e)) Filter.atTop (nhds 0)) :
    ((∃ p, Function.IsFixedPt φ p) ∧
      ∀ b, @MapClusterPt X (Metric.weakMetricTopology d) ℕ b Filter.atTop (fun n ↦ φ^[n] e) →
        Function.IsFixedPt φ b) ∧
    (∀ k m : ℕ, 1 ≤ m → φ^[k] e = φ^[k + m] e → Function.IsFixedPt φ (φ^[k] e)) ∧
    ((∀ y : X, Filter.Tendsto (fun n ↦ d (φ^[n] y) (φ^[n + 1] y)) Filter.atTop (nhds 0)) →
      ∀ y : X, ∀ m : ℕ, 1 ≤ m → φ^[m] y = y → Function.IsFixedPt φ y) ∧
    (@FirstCountableTopology X (Metric.weakMetricTopology d) ∧
      @T2Space X (Metric.weakMetricTopology d)) :=
  thm_2_2 isNDistance_of_isT0QuasiMetric hH hφ e hacc hstep

/-- Corollary 2.5 (`main.tex`, lines 441–459): in a complete $T_0$-quasimetric $H$-distance
space $(X, d)$, any $\mathcal{T}(d)$-continuous or $\lambda$-Lipschitzian self-map $\varphi$
that is contractive along each Picard orbit $O(x, \varphi) = \{\varphi^n(x) : n \ge 1\}$ has a
fixed point, has no periodic non-fixed points, and has every Picard orbit Cauchy-convergent to a
fixed point. -/
theorem cor_2_5 [Nonempty X] {d : X → X → ℝ} [Metric.IsT0QuasiMetric d]
    (hcomp : IsComplete d) (hH : IsHDistance d)
    {φ : X → X}
    (hφ : @Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∨
      ∃ lam, IsLipschitzWith d lam φ)
    (horb : ∀ x : X, ∃ μ : ℝ, 0 ≤ μ ∧ μ < 1 ∧
      ∀ n m : ℕ, 1 ≤ n → 1 ≤ m →
        d (φ (φ^[n] x)) (φ (φ^[m] x)) ≤ μ * d (φ^[n] x) (φ^[m] x)) :
    (∃ p, Function.IsFixedPt φ p) ∧
    (∀ y : X, ∀ m : ℕ, 1 ≤ m → φ^[m] y = y → Function.IsFixedPt φ y) ∧
    (∀ x : X, IsCauchySeq d (fun n ↦ φ^[n] x) ∧
      ∃ p, Function.IsFixedPt φ p ∧ ConvergesTo d (fun n ↦ φ^[n] x) p) ∧
    (@FirstCountableTopology X (Metric.weakMetricTopology d) ∧
      @T2Space X (Metric.weakMetricTopology d)) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  have hd : IsDistance d := isDistance_of_isT0QuasiMetric
  have horb_cauchy : ∀ x : X, IsCauchySeq d (fun n ↦ φ^[n] x) := by
    intro x
    obtain ⟨μ, hμ0, hμ1, hμ⟩ := horb x
    let y : X := φ x
    have hμy : ∀ n m : ℕ, d (φ (φ^[n] y)) (φ (φ^[m] y)) ≤ μ * d (φ^[n] y) (φ^[m] y) := by
      intro n m
      simpa only [y, ← Function.iterate_succ_apply] using
        hμ (n + 1) (m + 1) (Nat.succ_pos n) (Nat.succ_pos m)
    have hy_cauchy : IsCauchySeq d (fun n ↦ φ^[n] y) := by
      have hshift : ∀ k n m : ℕ, d (φ^[n + k] y) (φ^[m + k] y) ≤ μ ^ k * d (φ^[n] y) (φ^[m] y) := by
        intro k
        induction k with
        | zero => intro n m; simp
        | succ k ih =>
          intro n m
          have hn : n + (k + 1) = (n + k) + 1 := by ring
          have hm : m + (k + 1) = (m + k) + 1 := by ring
          rw [hn, hm, Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ']
          calc d (φ (φ^[n + k] y)) (φ (φ^[m + k] y))
              ≤ μ * d (φ^[n + k] y) (φ^[m + k] y) := hμy (n + k) (m + k)
            _ ≤ μ * (μ ^ k * d (φ^[n] y) (φ^[m] y)) := mul_le_mul_of_nonneg_left (ih n m) hμ0
            _ = μ * μ ^ k * d (φ^[n] y) (φ^[m] y) := by ring
      have hchain_fwd : ∀ p q : ℕ, p ≤ q →
          d (φ^[p] y) (φ^[q] y) ≤ d y (φ y) * ∑ i ∈ Finset.Ico p q, μ ^ i := by
        intro p q hpq
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hpq
        induction k with
        | zero => simp [hd.self]
        | succ k ih =>
          have hstep_k : d (φ^[p + k] y) (φ^[p + k + 1] y) ≤ μ ^ (p + k) * d y (φ y) := by
            have h := hshift (p + k) 0 1
            rw [zero_add, Nat.add_comm 1 (p + k), Function.iterate_one] at h
            exact h
          calc d (φ^[p] y) (φ^[p + (k + 1)] y)
              ≤ d (φ^[p] y) (φ^[p + k] y) + d (φ^[p + k] y) (φ^[p + k + 1] y) :=
                Metric.IsT0QuasiMetric.triangle d _ _ _
            _ ≤ d y (φ y) * (∑ i ∈ Finset.Ico p (p + k), μ ^ i) + μ ^ (p + k) * d y (φ y) :=
                add_le_add (ih (Nat.le_add_right p k)) hstep_k
            _ = d y (φ y) * ∑ i ∈ Finset.Ico p (p + (k + 1)), μ ^ i := by
                rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right p k)]
                ring
      have hchain_bwd : ∀ p q : ℕ, q ≤ p →
          d (φ^[p] y) (φ^[q] y) ≤ d (φ y) y * ∑ i ∈ Finset.Ico q p, μ ^ i := by
        intro p q hqp
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hqp
        induction k with
        | zero => simp [hd.self]
        | succ k ih =>
          have hstep_k : d (φ^[q + k + 1] y) (φ^[q + k] y) ≤ μ ^ (q + k) * d (φ y) y := by
            have h := hshift (q + k) 1 0
            rw [zero_add, Nat.add_comm 1 (q + k), Function.iterate_one] at h
            exact h
          calc d (φ^[q + (k + 1)] y) (φ^[q] y)
              ≤ d (φ^[q + k + 1] y) (φ^[q + k] y) + d (φ^[q + k] y) (φ^[q] y) := by
                rw [← Nat.add_assoc]
                exact Metric.IsT0QuasiMetric.triangle d _ _ _
            _ ≤ μ ^ (q + k) * d (φ y) y + d (φ y) y * ∑ i ∈ Finset.Ico q (q + k), μ ^ i :=
                add_le_add hstep_k (ih (Nat.le_add_right q k))
            _ = d (φ y) y * ∑ i ∈ Finset.Ico q (q + (k + 1)), μ ^ i := by
                rw [← Nat.add_assoc, Finset.sum_Ico_succ_top (Nat.le_add_right q k)]
                ring
      rw [isCauchySeq_iff]
      intro ε hε
      let C : ℝ := max (d y (φ y)) (d (φ y) y) + 1
      have hC : 0 < C := by positivity [hd.nonneg y (φ y)]
      have h1μ : 0 < 1 - μ := sub_pos.mpr hμ1
      have htend_geom : Tendsto (fun N : ℕ ↦ C * (μ ^ N / (1 - μ))) atTop (nhds 0) := by
        have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hμ0 hμ1).div_const (1 - μ)
        simpa using h0.const_mul C
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend_geom) ε hε
      refine ⟨N, fun m n hm hn ↦ ?_⟩
      have hgeom_bound : ∀ a b : ℕ, N ≤ a → a ≤ b →
          ∑ i ∈ Finset.Ico a b, μ ^ i ≤ μ ^ N / (1 - μ) := by
        intro a b hNa hab
        calc ∑ i ∈ Finset.Ico a b, μ ^ i
            ≤ ∑ i ∈ Finset.Ico N b, μ ^ i :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hNa)
                fun i _ _ ↦ pow_nonneg hμ0 i
          _ ≤ μ ^ N / (1 - μ) := by
              have hsum_eq : (∑ i ∈ Finset.Ico N b, μ ^ i) * (1 - μ) = μ ^ N - μ ^ b := by
                have h1 := geom_sum_Ico (ne_of_lt hμ1) (show N ≤ b from hNa.trans hab)
                calc (∑ i ∈ Finset.Ico N b, μ ^ i) * (1 - μ)
                    = -((∑ i ∈ Finset.Ico N b, μ ^ i) * (μ - 1)) := by ring
                  _ = -(μ ^ b - μ ^ N) := by
                      rw [h1, div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_lt hμ1))]
                  _ = μ ^ N - μ ^ b := by ring
              rw [le_div_iff₀ h1μ, hsum_eq]
              linarith [pow_nonneg hμ0 b]
      have hN_lt : C * (μ ^ N / (1 - μ)) < ε := by
        have h1 := hN N le_rfl
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h1
        exact h1
      rcases le_total m n with hmn | hnm
      · calc d (φ^[m] y) (φ^[n] y)
            ≤ d y (φ y) * ∑ i ∈ Finset.Ico m n, μ ^ i := hchain_fwd m n hmn
          _ ≤ C * (μ ^ N / (1 - μ)) := by
              refine mul_le_mul ?_ (hgeom_bound m n hm hmn)
                (Finset.sum_nonneg fun i _ ↦ pow_nonneg hμ0 i) hC.le
              linarith [le_max_left (d y (φ y)) (d (φ y) y)]
          _ < ε := hN_lt
      · calc d (φ^[m] y) (φ^[n] y)
            ≤ d (φ y) y * ∑ i ∈ Finset.Ico n m, μ ^ i := hchain_bwd m n hnm
          _ ≤ C * (μ ^ N / (1 - μ)) := by
              refine mul_le_mul ?_ (hgeom_bound n m hn hnm)
                (Finset.sum_nonneg fun i _ ↦ pow_nonneg hμ0 i) hC.le
              linarith [le_max_right (d y (φ y)) (d (φ y) y)]
          _ < ε := hN_lt
    rw [isCauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := (isCauchySeq_iff.mp hy_cauchy) ε hε
    refine ⟨N + 1, fun m n hm hn ↦ ?_⟩
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simpa only [y, Function.iterate_succ_apply] using hN m' n' (by omega) (by omega)
  have horb_fix : ∀ x : X, ∃ p, Function.IsFixedPt φ p ∧ ConvergesTo d (fun n ↦ φ^[n] x) p := by
    intro x
    obtain ⟨p, hp⟩ := (isComplete_iff.mp hcomp) _ (horb_cauchy x)
    have hcl : MapClusterPt p atTop (fun n ↦ φ^[n] x) := hp.tendsto_weakMetricTopology.mapClusterPt
    have h24 := cor_2_4 hH hφ x ⟨p, hcl⟩ ((horb_cauchy x).tendsto_step_zero hd)
    exact ⟨p, h24.1.2 p hcl, hp⟩
  let x₀ : X := Classical.arbitrary X
  obtain ⟨p₀, hp₀, hp₀_conv⟩ := horb_fix x₀
  have h24₀ := cor_2_4 hH hφ x₀ ⟨p₀, hp₀_conv.tendsto_weakMetricTopology.mapClusterPt⟩
    ((horb_cauchy x₀).tendsto_step_zero hd)
  exact ⟨⟨p₀, hp₀⟩,
    h24₀.2.2.1 fun y ↦ (horb_cauchy y).tendsto_step_zero hd,
    fun x ↦ ⟨horb_cauchy x, horb_fix x⟩,
    h24₀.2.2.2⟩

end Theorems22And23

/-! ### Theorem 2.6: Contractions on Local $b$-Metric Distance Spaces -/

section Theorem24

variable {X : Type*}

private lemma IsLocalBMetric.dist_le_sum {d : X → X → ℝ} {δ a : ℝ} (hb : IsLocalBMetric d δ a)
    (y : ℕ → X) (k : ℕ)
    (hsum : ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y i) (y (i + 1)) ≤ δ) :
    d (y 0) (y k) ≤ ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y i) (y (i + 1)) := by
  induction k generalizing y with
  | zero => simp [hb.1.self]
  | succ k ih =>
    rw [Finset.sum_range_succ'] at hsum ⊢
    simp only [zero_add, pow_one] at hsum ⊢
    have ha : 1 ≤ a := hb.2.2.1
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have h01_le_mul : d (y 0) (y 1) ≤ a * d (y 0) (y 1) :=
      le_mul_of_one_le_left (hb.1.nonneg _ _) ha
    have htail_nonneg :
        0 ≤ ∑ i ∈ Finset.range k, a ^ (i + 1 + 1) * d (y (i + 1)) (y (i + 1 + 1)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg ha_pos.le _) (hb.1.nonneg _ _)
    have h01 : d (y 0) (y 1) ≤ δ := by linarith
    have hshift_le :
        ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y (i + 1 + 1)) ≤ δ := by
      calc ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y (i + 1 + 1))
          ≤ ∑ i ∈ Finset.range k, a ^ (i + 1 + 1) * d (y (i + 1)) (y (i + 1 + 1)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (hb.1.nonneg _ _)
            rw [pow_succ a (i + 1)]
            exact le_mul_of_one_le_right (pow_nonneg ha_pos.le _) ha
        _ ≤ δ := by linarith [hsum, h01_le_mul, hb.1.nonneg (y 0) (y 1)]
    have h1k_bound := ih (fun i ↦ y (i + 1)) hshift_le
    simp only [zero_add] at h1k_bound
    have h1k : d (y 1) (y (k + 1)) ≤ δ := h1k_bound.trans hshift_le
    calc d (y 0) (y (k + 1))
        ≤ a * (d (y 0) (y 1) + d (y 1) (y (k + 1))) := hb.2.2.2 (y 0) (y 1) (y (k + 1)) h01 h1k
      _ ≤ a * (d (y 0) (y 1) +
            ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y (i + 1 + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl h1k_bound) ha_pos.le
      _ = ∑ i ∈ Finset.range k, a ^ (i + 1 + 1) * d (y (i + 1)) (y (i + 1 + 1)) +
            a * d (y 0) (y 1) := by
          rw [mul_add, Finset.mul_sum]
          have hpow : ∀ i : ℕ, a * (a ^ (i + 1) * d (y (i + 1)) (y (i + 1 + 1))) =
              a ^ (i + 1 + 1) * d (y (i + 1)) (y (i + 1 + 1)) := fun i ↦ by
            rw [pow_succ a (i + 1)]
            ring
          simp_rw [hpow]
          ring

private lemma IsLocalBMetric.dist_le_sum_bwd {d : X → X → ℝ} {δ a : ℝ}
    (hb : IsLocalBMetric d δ a) (y : ℕ → X) (k : ℕ)
    (hsum : ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y i) ≤ δ) :
    d (y k) (y 0) ≤ ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y i) := by
  induction k generalizing y with
  | zero => simp [hb.1.self]
  | succ k ih =>
    rw [Finset.sum_range_succ'] at hsum ⊢
    simp only [zero_add, pow_one] at hsum ⊢
    have ha : 1 ≤ a := hb.2.2.1
    have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
    have h10_le_mul : d (y 1) (y 0) ≤ a * d (y 1) (y 0) :=
      le_mul_of_one_le_left (hb.1.nonneg _ _) ha
    have htail_nonneg :
        0 ≤ ∑ i ∈ Finset.range k, a ^ (i + 1 + 1) * d (y (i + 1 + 1)) (y (i + 1)) :=
      Finset.sum_nonneg fun i _ ↦ mul_nonneg (pow_nonneg ha_pos.le _) (hb.1.nonneg _ _)
    have h10 : d (y 1) (y 0) ≤ δ := by linarith
    have hshift_le :
        ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1 + 1)) (y (i + 1)) ≤ δ := by
      calc ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1 + 1)) (y (i + 1))
          ≤ ∑ i ∈ Finset.range k, a ^ (i + 1 + 1) * d (y (i + 1 + 1)) (y (i + 1)) := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            refine mul_le_mul_of_nonneg_right ?_ (hb.1.nonneg _ _)
            rw [pow_succ a (i + 1)]
            exact le_mul_of_one_le_right (pow_nonneg ha_pos.le _) ha
        _ ≤ δ := by linarith [hsum, h10_le_mul, hb.1.nonneg (y 1) (y 0)]
    have hk1_bound := ih (fun i ↦ y (i + 1)) hshift_le
    simp only [zero_add] at hk1_bound
    have hk1 : d (y (k + 1)) (y 1) ≤ δ := hk1_bound.trans hshift_le
    calc d (y (k + 1)) (y 0)
        ≤ a * (d (y (k + 1)) (y 1) + d (y 1) (y 0)) := hb.2.2.2 (y (k + 1)) (y 1) (y 0) hk1 h10
      _ ≤ a * (∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1 + 1)) (y (i + 1)) +
            d (y 1) (y 0)) :=
          mul_le_mul_of_nonneg_left (add_le_add hk1_bound le_rfl) ha_pos.le
      _ = ∑ i ∈ Finset.range k, a ^ (i + 1 + 1) * d (y (i + 1 + 1)) (y (i + 1)) +
            a * d (y 1) (y 0) := by
          rw [mul_add, Finset.mul_sum]
          have hpow : ∀ i : ℕ, a * (a ^ (i + 1) * d (y (i + 1 + 1)) (y (i + 1))) =
              a ^ (i + 1 + 1) * d (y (i + 1 + 1)) (y (i + 1)) := fun i ↦ by
            rw [pow_succ a (i + 1)]
            ring
          simp_rw [hpow]

private lemma isCauchySeq_of_isLocalBMetric_contraction {d : X → X → ℝ} {δ a lam : ℝ} {φ : X → X}
    (hb : IsLocalBMetric d δ a) (hφ : IsContractionWith d lam φ) (x : X) :
    IsCauchySeq d (fun n ↦ φ^[n] x) := by
  have hd : IsDistance d := hb.1
  have hδ : 0 < δ := hb.2.1
  have ha : 1 ≤ a := hb.2.2.1
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have htend_p : Tendsto (fun p : ℕ ↦ a * lam ^ p) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hφ.1 hφ.2.1).const_mul a
  obtain ⟨p₀, hp₀⟩ := eventually_atTop.mp (htend_p.eventually (Iio_mem_nhds zero_lt_one))
  let p : ℕ := p₀ + 1
  have hp_pos : 0 < p := Nat.succ_pos p₀
  let r : ℝ := a * lam ^ p
  have hr0 : 0 ≤ r := mul_nonneg ha_pos.le (pow_nonneg hφ.1 p)
  have hr1 : r < 1 := by
    have hle : lam ^ p ≤ lam ^ p₀ := pow_le_pow_of_le_one hφ.1 hφ.2.1.le (Nat.le_succ p₀)
    exact (mul_le_mul_of_nonneg_left hle ha_pos.le).trans_lt (hp₀ p₀ le_rfl)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  let M : ℝ := max (d x (φ^[p] x)) (d (φ^[p] x) x) + 1
  have hM : 0 < M := by positivity [hd.nonneg x (φ^[p] x)]
  have hgeom_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, r ^ i ≤ 1 / (1 - r) := by
    intro k
    rw [geom_sum_eq (ne_of_lt hr1), ← neg_div_neg_eq, neg_sub, neg_sub]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 k]) h1r.le
  have hstep_p_fwd : ∀ m k : ℕ, a * lam ^ m * M / (1 - r) ≤ δ →
      d (φ^[m] x) (φ^[m + p * k] x) ≤ a * lam ^ m * M / (1 - r) := by
    intro m k hsmall
    let y : ℕ → X := fun i ↦ φ^[m + p * i] x
    have hterm : ∀ i : ℕ, a ^ (i + 1) * d (y i) (y (i + 1)) ≤ a * lam ^ m * M * r ^ i := by
      intro i
      have hidx : m + p * (i + 1) = (m + p * i) + p := by ring
      have hd_le : d (y i) (y (i + 1)) ≤ lam ^ (m + p * i) * d x (φ^[p] x) := by
        dsimp only [y]
        rw [hidx]
        simpa only [Function.iterate_add_apply] using hφ.dist_iterate_le x (φ^[p] x) (m + p * i)
      calc a ^ (i + 1) * d (y i) (y (i + 1))
          ≤ a ^ (i + 1) * (lam ^ (m + p * i) * M) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha_pos.le _)
            refine hd_le.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hφ.1 _))
            linarith [le_max_left (d x (φ^[p] x)) (d (φ^[p] x) x)]
        _ = a * lam ^ m * M * r ^ i := by
            dsimp only [r]
            rw [pow_succ a i, pow_add lam m (p * i), pow_mul, mul_pow]
            ring
    have hgeom_sum : ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y i) (y (i + 1)) ≤
        a * lam ^ m * M / (1 - r) := by
      have hm_nonneg : 0 ≤ a * lam ^ m * M :=
        mul_nonneg (mul_nonneg ha_pos.le (pow_nonneg hφ.1 m)) hM.le
      calc ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y i) (y (i + 1))
          ≤ ∑ i ∈ Finset.range k, a * lam ^ m * M * r ^ i :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = a * lam ^ m * M * ∑ i ∈ Finset.range k, r ^ i := by rw [← Finset.mul_sum]
        _ ≤ a * lam ^ m * M * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (hgeom_le k) hm_nonneg
        _ = a * lam ^ m * M / (1 - r) := by ring
    have hy0 : y 0 = φ^[m] x := by simp [y]
    have hyk : y k = φ^[m + p * k] x := rfl
    rw [← hy0, ← hyk]
    exact (hb.dist_le_sum y k (hgeom_sum.trans hsmall)).trans hgeom_sum
  have hstep_p_bwd : ∀ m k : ℕ, a * lam ^ m * M / (1 - r) ≤ δ →
      d (φ^[m + p * k] x) (φ^[m] x) ≤ a * lam ^ m * M / (1 - r) := by
    intro m k hsmall
    let y : ℕ → X := fun i ↦ φ^[m + p * i] x
    have hterm : ∀ i : ℕ, a ^ (i + 1) * d (y (i + 1)) (y i) ≤ a * lam ^ m * M * r ^ i := by
      intro i
      have hidx : m + p * (i + 1) = (m + p * i) + p := by ring
      have hd_le : d (y (i + 1)) (y i) ≤ lam ^ (m + p * i) * d (φ^[p] x) x := by
        dsimp only [y]
        rw [hidx]
        simpa only [Function.iterate_add_apply] using hφ.dist_iterate_le (φ^[p] x) x (m + p * i)
      calc a ^ (i + 1) * d (y (i + 1)) (y i)
          ≤ a ^ (i + 1) * (lam ^ (m + p * i) * M) := by
            refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg ha_pos.le _)
            refine hd_le.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hφ.1 _))
            linarith [le_max_right (d x (φ^[p] x)) (d (φ^[p] x) x)]
        _ = a * lam ^ m * M * r ^ i := by
            dsimp only [r]
            rw [pow_succ a i, pow_add lam m (p * i), pow_mul, mul_pow]
            ring
    have hgeom_sum : ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y i) ≤
        a * lam ^ m * M / (1 - r) := by
      have hm_nonneg : 0 ≤ a * lam ^ m * M :=
        mul_nonneg (mul_nonneg ha_pos.le (pow_nonneg hφ.1 m)) hM.le
      calc ∑ i ∈ Finset.range k, a ^ (i + 1) * d (y (i + 1)) (y i)
          ≤ ∑ i ∈ Finset.range k, a * lam ^ m * M * r ^ i :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = a * lam ^ m * M * ∑ i ∈ Finset.range k, r ^ i := by rw [← Finset.mul_sum]
        _ ≤ a * lam ^ m * M * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left (hgeom_le k) hm_nonneg
        _ = a * lam ^ m * M / (1 - r) := by ring
    have hy0 : y 0 = φ^[m] x := by simp [y]
    have hyk : y k = φ^[m + p * k] x := rfl
    rw [← hy0, ← hyk]
    exact (hb.dist_le_sum_bwd y k (hgeom_sum.trans hsmall)).trans hgeom_sum
  let S_pair : Finset (ℕ × ℕ) := Finset.range p ×ˢ Finset.range p
  have h00 : (0, 0) ∈ S_pair :=
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hp_pos, Finset.mem_range.mpr hp_pos⟩
  have hS_ne : S_pair.Nonempty := ⟨(0, 0), h00⟩
  let D : ℝ := S_pair.sup' hS_ne (fun q ↦ d (φ^[q.1] x) (φ^[q.2] x)) + 1
  have hD : 0 < D := by
    have h0 : d (φ^[0] x) (φ^[0] x) ≤ S_pair.sup' hS_ne (fun q ↦ d (φ^[q.1] x) (φ^[q.2] x)) :=
      Finset.le_sup' (fun q : ℕ × ℕ ↦ d (φ^[q.1] x) (φ^[q.2] x)) h00
    simp only [Function.iterate_zero_apply] at h0
    dsimp only [D]
    linarith [hd.nonneg x x]
  rw [isCauchySeq_iff]
  intro ε hε
  let η : ℝ := min (δ / (2 * a)) (ε / (a * (2 * a + 2)))
  have hη : 0 < η := lt_min (div_pos hδ (by positivity)) (div_pos hε (by positivity))
  have hη_δ : η ≤ δ := by
    have h1 : η ≤ δ / (2 * a) := min_le_left _ _
    have h2 : δ / (2 * a) ≤ δ := div_le_self hδ.le (by linarith)
    exact h1.trans h2
  have h2aη_δ : 2 * a * η ≤ δ := by
    have h1 : η ≤ δ / (2 * a) := min_le_left _ _
    calc 2 * a * η ≤ 2 * a * (δ / (2 * a)) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = δ := mul_div_cancel₀ δ (by positivity)
  have htend1 : Tendsto (fun m : ℕ ↦ a * lam ^ m * M / (1 - r)) atTop (nhds 0) := by
    have h0 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hφ.1 hφ.2.1).const_mul a).mul_const M
    simpa using h0.div_const (1 - r)
  have htend2 : Tendsto (fun m : ℕ ↦ lam ^ m * D) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hφ.1 hφ.2.1).mul_const D
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (htend1.eventually (Iio_mem_nhds hη))
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.mp (htend2.eventually (Iio_mem_nhds hη))
  refine ⟨max N₁ N₂, fun m n hm hn ↦ ?_⟩
  let N := max N₁ N₂
  have hmN : N ≤ m := hm
  have hnN : N ≤ n := hn
  let q₁ := (m - N) / p
  let r₁ := (m - N) % p
  let q₂ := (n - N) / p
  let r₂ := (n - N) % p
  have hr₁ : r₁ < p := Nat.mod_lt _ hp_pos
  have hr₂ : r₂ < p := Nat.mod_lt _ hp_pos
  have hm_eq : m = (N + r₁) + p * q₁ := by
    dsimp only [q₁, r₁]
    have hdiv := Nat.div_add_mod (m - N) p
    omega
  have hn_eq : n = (N + r₂) + p * q₂ := by
    dsimp only [q₂, r₂]
    have hdiv := Nat.div_add_mod (n - N) p
    omega
  have hm₁_small : a * lam ^ (N + r₁) * M / (1 - r) ≤ η :=
    (hN₁ (N + r₁) (by omega)).le
  have hm₂_small : a * lam ^ (N + r₂) * M / (1 - r) ≤ η :=
    (hN₁ (N + r₂) (by omega)).le
  have hd_mu₁ : d (φ^[m] x) (φ^[N + r₁] x) ≤ η := by
    rw [hm_eq]
    exact (hstep_p_bwd (N + r₁) q₁ (hm₁_small.trans hη_δ)).trans hm₁_small
  have hd_u₂n : d (φ^[N + r₂] x) (φ^[n] x) ≤ η := by
    rw [hn_eq]
    exact (hstep_p_fwd (N + r₂) q₂ (hm₂_small.trans hη_δ)).trans hm₂_small
  have hd_u₁u₂ : d (φ^[N + r₁] x) (φ^[N + r₂] x) ≤ η := by
    have hmem : (r₁, r₂) ∈ S_pair :=
      Finset.mem_product.mpr ⟨Finset.mem_range.mpr hr₁, Finset.mem_range.mpr hr₂⟩
    have hle_D : d (φ^[r₁] x) (φ^[r₂] x) ≤ D := by
      have hsup := Finset.le_sup' (fun q : ℕ × ℕ ↦ d (φ^[q.1] x) (φ^[q.2] x)) hmem
      dsimp only [D]
      linarith
    calc d (φ^[N + r₁] x) (φ^[N + r₂] x)
        = d (φ^[N] (φ^[r₁] x)) (φ^[N] (φ^[r₂] x)) := by
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
      _ ≤ lam ^ N * d (φ^[r₁] x) (φ^[r₂] x) := hφ.dist_iterate_le (φ^[r₁] x) (φ^[r₂] x) N
      _ ≤ lam ^ N * D := mul_le_mul_of_nonneg_left hle_D (pow_nonneg hφ.1 N)
      _ ≤ η := (hN₂ N (le_max_right N₁ N₂)).le
  have hd_mu₂ : d (φ^[m] x) (φ^[N + r₂] x) ≤ 2 * a * η := by
    calc d (φ^[m] x) (φ^[N + r₂] x)
        ≤ a * (d (φ^[m] x) (φ^[N + r₁] x) + d (φ^[N + r₁] x) (φ^[N + r₂] x)) :=
          hb.2.2.2 _ _ _ (hd_mu₁.trans hη_δ) (hd_u₁u₂.trans hη_δ)
      _ ≤ a * (η + η) := mul_le_mul_of_nonneg_left (add_le_add hd_mu₁ hd_u₁u₂) ha_pos.le
      _ = 2 * a * η := by ring
  calc d (φ^[m] x) (φ^[n] x)
      ≤ a * (d (φ^[m] x) (φ^[N + r₂] x) + d (φ^[N + r₂] x) (φ^[n] x)) :=
        hb.2.2.2 _ _ _ (hd_mu₂.trans h2aη_δ) (hd_u₂n.trans hη_δ)
    _ ≤ a * (2 * a * η + η) := mul_le_mul_of_nonneg_left (add_le_add hd_mu₂ hd_u₂n) ha_pos.le
    _ < a * (2 * a + 2) * η := by nlinarith
    _ ≤ a * (2 * a + 2) * (ε / (a * (2 * a + 2))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Theorem 2.6 (`main.tex`, lines 462–474): let $(X, d)$ be a complete $H$-distance space
satisfying the local $b$-metric inequality `IsLocalBMetric d δ a`, and let $\varphi : X \to X$ be a
$\lambda$-contraction. Then:
1. $\varphi$ is $\mathcal{T}(d)$-continuous and has a unique fixed point;
2. every periodic point of $\varphi$ is a fixed point of $\varphi$;
3. every Picard orbit is a Cauchy sequence convergent to the unique fixed point of $\varphi$. -/
theorem thm_2_4 [Nonempty X] {d : X → X → ℝ} (hcomp : IsComplete d) (hH : IsHDistance d)
    {δ a lam : ℝ} (hb : IsLocalBMetric d δ a) {φ : X → X} (hφ : IsContractionWith d lam φ) :
    (@Continuous X X (Metric.weakMetricTopology d) (Metric.weakMetricTopology d) φ ∧
      ∃! b, Function.IsFixedPt φ b) ∧
    (∀ y : X, ∀ m : ℕ, 1 ≤ m → φ^[m] y = y → Function.IsFixedPt φ y) ∧
    (∃ b, Function.IsFixedPt φ b ∧
      ∀ x : X, IsCauchySeq d (fun n ↦ φ^[n] x) ∧ ConvergesTo d (fun n ↦ φ^[n] x) b) := by
  let _ : TopologicalSpace X := Metric.weakMetricTopology d
  let x₀ : X := Classical.arbitrary X
  obtain ⟨b₀, hb₀⟩ := (isComplete_iff.mp hcomp) _
    (isCauchySeq_of_isLocalBMetric_contraction hb hφ x₀)
  have hcl : MapClusterPt b₀ atTop (fun n ↦ φ^[n] x₀) :=
    hb₀.tendsto_weakMetricTopology.mapClusterPt
  have h23 := thm_2_3 hb.isNDistance hH hφ x₀ ⟨b₀, hcl⟩
  obtain ⟨b, hb_fix, hconv⟩ := h23.2.2
  exact ⟨h23.1, h23.2.1, ⟨b, hb_fix, fun x ↦
    ⟨isCauchySeq_of_isLocalBMetric_contraction hb hφ x, (hconv x).1⟩⟩⟩

end Theorem24

/-! ### Section 4: Dislocated Completeness and Fixed Point Reduction -/

section DislocatedCompleteness

variable {X : Type*}

/-- A sequence in a distance space $(X, d)$ is Cauchy with respect to the additive symmetrization
$d_s(x, y) = d(x, y) + d(y, x)$ if and only if it is Cauchy with respect to $d$. -/
theorem isCauchySeq_sumSymmetrizeDist_iff {d : X → X → ℝ} (hd : IsDistance d) {u : ℕ → X} :
    IsCauchySeq (Metric.sumSymmetrizeDist d) u ↔ IsCauchySeq d u := by
  rw [isCauchySeq_iff, isCauchySeq_iff]
  refine ⟨fun hs ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := hs ε hε
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    have h1 := hN m n hm hn
    simp only [Metric.sumSymmetrizeDist_def] at h1
    linarith [hd.nonneg (u n) (u m)]
  · obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun m n hm hn ↦ ?_⟩
    simp only [Metric.sumSymmetrizeDist_def]
    linarith [hN m n hm hn, hN n m hn hm]

/-- A distance space $(X, d)$ is dislocated complete if and only if $(X, d_s)$ is complete
(`main.tex`, Section 4, line 917). -/
theorem isDislocatedComplete_iff_isComplete_sumSymmetrizeDist {d : X → X → ℝ}
    (hd : IsDistance d) :
    IsDislocatedComplete d ↔ IsComplete (Metric.sumSymmetrizeDist d) := by
  have hconv : ∀ (u : ℕ → X) (x : X),
      DislocatedConvergesTo d u x ↔ ConvergesTo (Metric.sumSymmetrizeDist d) u x := by
    intro u x
    rw [dislocatedConvergesTo_iff, convergesTo_iff]
    have hfun :
        (fun n ↦ Metric.sumSymmetrizeDist d (u n) x) =
          fun n ↦ Metric.sumSymmetrizeDist d x (u n) := by
      ext n
      simp only [Metric.sumSymmetrizeDist_def, add_comm]
    rw [hfun]
  rw [isDislocatedComplete_iff, isComplete_iff]
  refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := h u ((isCauchySeq_sumSymmetrizeDist_iff hd).mp hu)
    exact ⟨x, (hconv u x).mp hx⟩
  · obtain ⟨x, hx⟩ := h u ((isCauchySeq_sumSymmetrizeDist_iff hd).mpr hu)
    exact ⟨x, (hconv u x).mpr hx⟩

/-- A $T_0$-quasimetric space $(X, d)$ is dislocated complete if and only if $(X, d_s)$ is a
complete metric space (`Metric.sumSymmetrizeMetricSpace d`). -/
theorem isDislocatedComplete_iff_completeSpace_sumSymmetrize (d : X → X → ℝ)
    [Metric.IsT0QuasiMetric d] :
    IsDislocatedComplete d ↔
      @CompleteSpace X (Metric.sumSymmetrizeMetricSpace d).toUniformSpace := by
  let _ : MetricSpace X := Metric.sumSymmetrizeMetricSpace d
  have hd : IsDistance d := isDistance_of_isT0QuasiMetric
  have hcauchy : ∀ u : ℕ → X, CauchySeq u ↔ IsCauchySeq d u := by
    intro u
    rw [Metric.cauchySeq_iff, ← isCauchySeq_sumSymmetrizeDist_iff hd, isCauchySeq_iff]
    simp only [Metric.dist_sumSymmetrizeMetricSpace]
    refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun m n hm hn ↦ hN m hm n hn⟩
    · obtain ⟨N, hN⟩ := h ε hε
      exact ⟨N, fun m hm n hn ↦ hN m n hm hn⟩
  have hconv : ∀ (u : ℕ → X) (x : X),
      Tendsto u atTop (nhds x) ↔ DislocatedConvergesTo d u x := by
    intro u x
    rw [Metric.tendsto_nhds, dislocatedConvergesTo_iff, Metric.tendsto_atTop]
    simp only [Metric.dist_sumSymmetrizeMetricSpace, Real.dist_eq, sub_zero]
    have hnn : ∀ n : ℕ, 0 ≤ Metric.sumSymmetrizeDist d (u n) x := fun n ↦
      add_nonneg (hd.nonneg (u n) x) (hd.nonneg x (u n))
    simp only [abs_of_nonneg (hnn _)]
    exact ⟨fun h ε hε ↦ eventually_atTop.mp (h ε hε),
      fun h ε hε ↦ eventually_atTop.mpr (h ε hε)⟩
  refine ⟨fun h ↦ Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_, fun h u hu ↦ ?_⟩
  · obtain ⟨x, hx⟩ := (isDislocatedComplete_iff.mp h) u ((hcauchy u).mp hu)
    exact ⟨x, (hconv u x).mpr hx⟩
  · obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete ((hcauchy u).mpr hu)
    exact ⟨x, (hconv u x).mp hx⟩

/-- In a symmetric distance space, dislocated completeness is equivalent to completeness. -/
theorem isDislocatedComplete_iff_isComplete_of_symm {d : X → X → ℝ}
    (hsymm : IsSymmetricDistance d) :
    IsDislocatedComplete d ↔ IsComplete d := by
  have hconv : ∀ (u : ℕ → X) (x : X), DislocatedConvergesTo d u x ↔ ConvergesTo d u x := by
    intro u x
    rw [dislocatedConvergesTo_iff, convergesTo_iff]
    have hfun : (fun n ↦ Metric.sumSymmetrizeDist d (u n) x) = fun n ↦ 2 * d x (u n) := by
      ext n
      simp only [Metric.sumSymmetrizeDist_def]
      rw [hsymm.symm (u n) x]
      ring
    rw [hfun]
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · simpa using h.const_mul (1 / 2 : ℝ)
    · simpa using h.const_mul (2 : ℝ)
  rw [isDislocatedComplete_iff, isComplete_iff]
  exact ⟨fun h u hu ↦ let ⟨x, hx⟩ := h u hu; ⟨x, (hconv u x).mp hx⟩,
    fun h u hu ↦ let ⟨x, hx⟩ := h u hu; ⟨x, (hconv u x).mpr hx⟩⟩

/-- Lemma 4.1 (`main.tex`, lines 923–925): in an $N$-distance space $(X, d)$, every dislocated
convergent sequence has a unique dislocated limit. -/
theorem lemma_4_1 {d : X → X → ℝ} (hN : IsNDistance d) {u : ℕ → X} {x y : X}
    (hx : DislocatedConvergesTo d u x) (hy : DislocatedConvergesTo d u y) :
    x = y := by
  have hd : IsDistance d := hN.isDistance
  have h_dir : ∀ a b : X,
      DislocatedConvergesTo d u a → DislocatedConvergesTo d u b → d a b = 0 := by
    intro a b ha hb
    refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hd.nonneg a b)
    rw [zero_add]
    obtain ⟨δ, hδ, htri⟩ := hN.exists_delta a hε
    rw [dislocatedConvergesTo_iff, Metric.tendsto_atTop] at ha hb
    obtain ⟨N₁, hN₁⟩ := ha δ hδ
    obtain ⟨N₂, hN₂⟩ := hb δ hδ
    let N := max N₁ N₂
    have h1 := hN₁ N (le_max_left N₁ N₂)
    have h2 := hN₂ N (le_max_right N₁ N₂)
    simp only [Real.dist_eq, sub_zero, Metric.sumSymmetrizeDist_def] at h1 h2
    rw [abs_of_nonneg (add_nonneg (hd.nonneg _ _) (hd.nonneg _ _))] at h1 h2
    have hda : d a (u N) ≤ δ := by linarith [hd.nonneg (u N) a]
    have hdb : d (u N) b ≤ δ := by linarith [hd.nonneg b (u N)]
    exact htri (u N) b hda hdb
  exact hd.eq_of_eq_zero (h_dir x y hx hy) (h_dir y x hy hx)

/-- Section 4 contraction principle (`main.tex` lines 944–952): any $\lambda$-contraction
$g : X \to X$ on a nonempty dislocated complete $T_0$-quasimetric space $(X, d)$ has a unique
fixed point $b$, and every Picard orbit $(g^n(x))_{n \in \mathbb{N}}$ is Cauchy and dislocated
convergent to $b$. -/
theorem thm_4_2_contraction_dislocatedComplete [Nonempty X] {d : X → X → ℝ}
    [Metric.IsT0QuasiMetric d] (hcomp : IsDislocatedComplete d)
    {lam : ℝ} {g : X → X} (hg : IsContractionWith d lam g) :
    (∃! b, Function.IsFixedPt g b) ∧
      ∃ b, Function.IsFixedPt g b ∧
        ∀ x : X, IsCauchySeq d (fun n ↦ g^[n] x) ∧ DislocatedConvergesTo d (fun n ↦ g^[n] x) b := by
  let _ : MetricSpace X := Metric.sumSymmetrizeMetricSpace d
  have : CompleteSpace X :=
    (isDislocatedComplete_iff_completeSpace_sumSymmetrize d).mp hcomp
  let K : ℝ≥0 := ⟨lam, hg.1⟩
  have hK : K < 1 := hg.2.1
  have hlip : LipschitzWith K g := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro x y
    simp only [Metric.dist_sumSymmetrizeMetricSpace, Metric.sumSymmetrizeDist_def]
    change d (g x) (g y) + d (g y) (g x) ≤ lam * (d x y + d y x)
    linarith [hg.2.2 x y, hg.2.2 y x]
  have hcontr : ContractingWith K g := ⟨hK, hlip⟩
  let b : X := ContractingWith.fixedPoint g hcontr
  have hb_fix : Function.IsFixedPt g b := ContractingWith.fixedPoint_isFixedPt hcontr
  have hb_uniq : ∀ y : X, Function.IsFixedPt g y → y = b :=
    fun _ hy ↦ ContractingWith.fixedPoint_unique hcontr hy
  have hd : IsDistance d := isDistance_of_isT0QuasiMetric
  refine ⟨⟨b, hb_fix, hb_uniq⟩, ⟨b, hb_fix, fun x ↦ ⟨?_, ?_⟩⟩⟩
  · rw [← isCauchySeq_sumSymmetrizeDist_iff hd, isCauchySeq_iff]
    have hc : CauchySeq (fun n ↦ g^[n] x) :=
      (ContractingWith.tendsto_iterate_fixedPoint hcontr x).cauchySeq
    rw [Metric.cauchySeq_iff] at hc
    simp only [Metric.dist_sumSymmetrizeMetricSpace] at hc
    intro ε hε
    obtain ⟨N, hN⟩ := hc ε hε
    exact ⟨N, fun m n hm hn ↦ hN m hm n hn⟩
  · have ht := ContractingWith.tendsto_iterate_fixedPoint hcontr x
    rw [Metric.tendsto_nhds] at ht
    rw [dislocatedConvergesTo_iff, Metric.tendsto_atTop]
    simp only [Metric.dist_sumSymmetrizeMetricSpace, Real.dist_eq, sub_zero] at ht ⊢
    have hnn : ∀ n : ℕ, 0 ≤ Metric.sumSymmetrizeDist d (g^[n] x) b := fun n ↦
      add_nonneg (hd.nonneg (g^[n] x) b) (hd.nonneg b (g^[n] x))
    simp only [abs_of_nonneg (hnn _)]
    exact fun ε hε ↦ eventually_atTop.mp (ht ε hε)

end DislocatedCompleteness

end Papers.arxiv_1701_00519
