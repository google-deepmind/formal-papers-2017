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

public import Mathlib.Topology.MetricSpace.Basic

import Mathlib.Tactic.Positivity
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuous Convergence, Exhaustiveness, and Varying-Domain Convergence

Theory of continuous convergence (also called $\alpha$-convergence), exhaustive and weakly
exhaustive sequences of maps between metric spaces, uniform convergence on compact subsets, local
uniform convergence criteria, and Kuratowski's generalization of continuous convergence to
sequences of functions with varying domains.

## Main declarations (all in `Papers.arxiv_1703_10014`)

* **Continuous convergence and exhaustiveness on metric spaces**:
  `TendstoContinuously`, `tendstoContinuously_def`, `tendstoContinuously_iff`,
  `TendstoContinuously.tendsto`, `TendstoContinuously.tendsto_pointwise`,
  `TendstoContinuously.comp_subseq`, `TendstoContinuously.subseq`,
  `TendstoContinuouslyOn`, `tendstoContinuouslyOn_def`, `tendstoContinuouslyOn_iff`,
  `TendstoContinuouslyOn.tendsto`, `TendstoContinuouslyOn.tendsto_eventually`,
  `TendstoContinuouslyOn.tendsto_pointwise`, `TendstoContinuouslyOn.mono`,
  `TendstoContinuouslyOn.subseq`, `TendstoContinuouslyOn.comp_subseq`,
  `TendstoContinuouslyOn.comp_subseq_eventually`,
  `IsExhaustiveSeq`, `isExhaustiveSeq_def`, `isExhaustiveSeq_iff`,
  `isExhaustiveSeq_restrict_iff`,
  `IsWeaklyExhaustiveSeq`, `isWeaklyExhaustiveSeq_def`, `isWeaklyExhaustiveSeq_iff`,
  `IsExhaustiveSeq.isWeaklyExhaustiveSeq`,
  `exists_continuous_isWeaklyExhaustiveSeq_not_isExhaustiveSeq`.
* **Characterizations, continuity of limits, and uniform convergence**:
  `tendstoContinuously_iff_pointwise_and_isExhaustiveSeq`,
  `tendstoContinuouslyOn_iff_pointwise_and_isExhaustiveSeq`,
  `continuous_iff_isWeaklyExhaustiveSeq_of_tendsto`,
  `TendstoContinuously.continuous`, `TendstoContinuouslyOn.continuousOn`,
  `TendstoContinuously.tendstoUniformlyOn_of_isCompact`,
  `TendstoContinuouslyOn.tendstoUniformlyOn_of_isCompact`,
  `tendstoContinuously_of_locally_tendstoUniformlyOn`,
  `tendstoContinuously_of_tendstoUniformly`,
  `exists_tendstoUniformly_not_tendstoContinuously`,
  `tendstoContinuously_iff_forall_isCompact_tendstoUniformlyOn`.
* **Varying-domain continuous convergence and compact uniform convergence**:
  `TendstoContinuouslyOnDomains`, `tendstoContinuouslyOnDomains_def`,
  `tendstoContinuouslyOnDomains_iff`, `TendstoContinuouslyOnDomains.tendsto`,
  `TendstoContinuouslyPartial`, `tendstoContinuouslyPartial_def`,
  `tendstoContinuouslyPartial_iff`, `TendstoContinuouslyPartial.tendsto`,
  `tendstoContinuouslyOnDomains_restrict_iff`,
  `tendstoContinuouslyPartial_const_iff`, `tendstoContinuouslyPartial_iff_eventually`,
  `TendstoContinuouslyPartial.tendsto_eventually`,
  `TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact`,
  `TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact_eventually`,
  `TendstoContinuouslyOnDomains.tendstoUniformly_of_isCompact`,
  `TendstoContinuouslyOnDomains.eventually_dist_lt_of_isCompact_eventually`.

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`), Section 2:
  - Definitions 2.1(a)–(c) and strictness remark (lines 64–75): `TendstoContinuously`,
    `TendstoContinuouslyOn`, `IsExhaustiveSeq`, `IsWeaklyExhaustiveSeq`,
    `IsExhaustiveSeq.isWeaklyExhaustiveSeq`,
    `exists_continuous_isWeaklyExhaustiveSeq_not_isExhaustiveSeq`.
  - Proposition 2.2 (lines 78–81): `tendstoContinuously_iff_pointwise_and_isExhaustiveSeq`,
    `tendstoContinuouslyOn_iff_pointwise_and_isExhaustiveSeq`.
  - Proposition 2.3 and continuity corollary (lines 83–88):
    `continuous_iff_isWeaklyExhaustiveSeq_of_tendsto`, `TendstoContinuously.continuous`,
    `TendstoContinuouslyOn.continuousOn`.
  - Proposition 2.4 and sharpness remark (lines 90–97):
    `TendstoContinuously.tendstoUniformlyOn_of_isCompact`,
    `TendstoContinuouslyOn.tendstoUniformlyOn_of_isCompact`,
    `exists_tendstoUniformly_not_tendstoContinuously`.
  - Proposition 2.5 and locally compact corollary (lines 99–107):
    `tendstoContinuously_of_locally_tendstoUniformlyOn`,
    `tendstoContinuously_of_tendstoUniformly`,
    `tendstoContinuously_iff_forall_isCompact_tendstoUniformlyOn`.
  - Proposition 2.6 and Remark 2.7 (lines 110–115): `TendstoContinuouslyOnDomains`,
    `TendstoContinuouslyPartial`,
    `TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact`,
    `TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact_eventually`,
    `TendstoContinuouslyOnDomains.tendstoUniformly_of_isCompact`,
    `TendstoContinuouslyOnDomains.eventually_dist_lt_of_isCompact_eventually`.

## Formalization Notes

* None.
-/

public section

open Filter Function Set
open scoped Topology

namespace Papers.arxiv_1703_10014

section MetricSpaces

variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-! ### 1. Continuous Convergence, Exhaustiveness, and Weak Exhaustiveness -/

/-- A sequence of maps `f : ℕ → X → Y` between metric spaces converges continuously to `g : X → Y`
if for every `x : X` and every sequence `u : ℕ → X` converging to `x`, the evaluated sequence
`fun n ↦ f n (u n)` converges to `g x`. -/
def TendstoContinuously (f : ℕ → X → Y) (g : X → Y) : Prop :=
  ∀ x : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) → Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x))

/-- Definitional unfolding of `Papers.arxiv_1703_10014.TendstoContinuously`. -/
theorem tendstoContinuously_def (f : ℕ → X → Y) (g : X → Y) :
    TendstoContinuously f g =
      ∀ x : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x)) := by
  rfl

@[simp, grind =]
theorem tendstoContinuously_iff {f : ℕ → X → Y} {g : X → Y} :
    TendstoContinuously f g ↔
      ∀ x : X, ∀ u : ℕ → X, Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x)) := by
  rfl

/-- Applying continuous convergence along a sequence `u : ℕ → X` converging to `x`. -/
theorem TendstoContinuously.tendsto {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) {x : X} {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x)) :=
  h x u hu

/-- Continuous convergence implies pointwise convergence at every point of `X`. -/
theorem TendstoContinuously.tendsto_pointwise {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) (x : X) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) :=
  h.tendsto tendsto_const_nhds

/-- A sequence of maps `f : ℕ → X → Y` is exhaustive if for every `x : X` and `ε > 0` there exist
`δ > 0` and `n₀ : ℕ` such that `dist (f n t) (f n x) < ε` whenever `dist t x < δ` and `n ≥ n₀`. -/
def IsExhaustiveSeq (f : ℕ → X → Y) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ,
    ∀ t : X, dist t x < δ → ∀ n ≥ n₀, dist (f n t) (f n x) < ε

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsExhaustiveSeq`. -/
theorem isExhaustiveSeq_def (f : ℕ → X → Y) :
    IsExhaustiveSeq f =
      ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ,
        ∀ t : X, dist t x < δ → ∀ n ≥ n₀, dist (f n t) (f n x) < ε := by
  rfl

@[simp, grind =]
theorem isExhaustiveSeq_iff {f : ℕ → X → Y} :
    IsExhaustiveSeq f ↔
      ∀ x : X, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ,
        ∀ t : X, dist t x < δ → ∀ n ≥ n₀, dist (f n t) (f n x) < ε := by
  rfl

/-- Exhaustiveness of the domain restrictions `fun n ↦ D.domRestrict (f n)` expressed in terms of
points in the ambient metric space `X`. -/
theorem isExhaustiveSeq_restrict_iff {f : ℕ → X → Y} {D : Set X} :
    IsExhaustiveSeq (fun n ↦ D.domRestrict (f n)) ↔
      ∀ x ∈ D, ∀ ε > 0, ∃ δ > 0, ∃ n₀ : ℕ,
        ∀ t ∈ D, dist t x < δ → ∀ n ≥ n₀, dist (f n t) (f n x) < ε := by
  simp only [isExhaustiveSeq_iff, Subtype.forall, Subtype.dist_eq, Set.domRestrict_apply]

/-- A sequence of maps `f : ℕ → X → Y` is weakly exhaustive if for every `x : X` and `ε > 0`
there exists `δ > 0` such that for every `t : X` with `dist t x < δ` there exists `n₀ : ℕ`
(allowed to depend on `t`) with `dist (f n t) (f n x) < ε` for all `n ≥ n₀`. -/
def IsWeaklyExhaustiveSeq (f : ℕ → X → Y) : Prop :=
  ∀ x : X, ∀ ε > 0, ∃ δ > 0,
    ∀ t : X, dist t x < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, dist (f n t) (f n x) < ε

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsWeaklyExhaustiveSeq`. -/
theorem isWeaklyExhaustiveSeq_def (f : ℕ → X → Y) :
    IsWeaklyExhaustiveSeq f =
      ∀ x : X, ∀ ε > 0, ∃ δ > 0,
        ∀ t : X, dist t x < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, dist (f n t) (f n x) < ε := by
  rfl

@[simp, grind =]
theorem isWeaklyExhaustiveSeq_iff {f : ℕ → X → Y} :
    IsWeaklyExhaustiveSeq f ↔
      ∀ x : X, ∀ ε > 0, ∃ δ > 0,
        ∀ t : X, dist t x < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀, dist (f n t) (f n x) < ε := by
  rfl

/-- Every exhaustive sequence of maps between metric spaces is weakly exhaustive. -/
theorem IsExhaustiveSeq.isWeaklyExhaustiveSeq {f : ℕ → X → Y} (hf : IsExhaustiveSeq f) :
    IsWeaklyExhaustiveSeq f := by
  intro x ε hε
  obtain ⟨δ, hδ, n₀, h⟩ := hf x ε hε
  exact ⟨δ, hδ, fun t ht ↦ ⟨n₀, h t ht⟩⟩

private lemma isExhaustiveSeq_of_tendstoContinuously {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) : IsExhaustiveSeq f := by
  by_contra hnot
  rw [isExhaustiveSeq_iff] at hnot
  push Not at hnot
  obtain ⟨x, ε, hε, hbad⟩ := hnot
  have hstep : ∀ k : ℕ, ∃ t : X, dist t x < 1 / ((k : ℝ) + 1) ∧
      ∃ n ≥ k, ε ≤ dist (f n t) (f n x) :=
    fun k ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity) k
  choose T hT_dist N hN_ge hfar using hstep
  let ψ : ℕ → ℕ := fun m ↦ Nat.rec 0 (fun _ prev ↦ N prev + 1) m
  have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
    Nat.lt_succ_of_le (hN_ge (ψ m))
  let φ : ℕ → ℕ := fun m ↦ N (ψ m)
  have hφ_mono : StrictMono φ := fun a b hab ↦ by
    have h1 : ψ b ≤ N (ψ b) := hN_ge (ψ b)
    have h2 : ψ (a + 1) ≤ ψ b := hψ_mono.monotone (Nat.succ_le_of_lt hab)
    have h3 : ψ (a + 1) = N (ψ a) + 1 := rfl
    dsimp only [φ]
    omega
  let w : ℕ → X := fun m ↦ T (ψ m)
  have hw : Tendsto w atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop]
    intro r hr
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / r)
    refine ⟨M, fun m hm ↦ (hT_dist (ψ m)).trans ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hle_nat : M ≤ ψ m := hm.trans (hψ_mono.id_le m)
    have hm_le := (Nat.cast_le (α := ℝ)).mpr hle_nat
    have hM' : 1 < (M : ℝ) * r := (div_lt_iff₀ hr).mp hM
    nlinarith
  classical
  let u : ℕ → X := fun n ↦ if hex : ∃ m, φ m = n then w hex.choose else x
  have hu_φ : ∀ m, u (φ m) = w m := fun m ↦ by
    dsimp only [u]
    split_ifs with hex
    · exact congrArg w (hφ_mono.injective hex.choose_spec)
    · exact absurd ⟨m, rfl⟩ hex
  have hu : Tendsto u atTop (𝓝 x) := by
    rw [Metric.tendsto_atTop] at hw ⊢
    intro r hr
    obtain ⟨M, hM⟩ := hw r hr
    refine ⟨φ M, fun n hn ↦ ?_⟩
    dsimp only [u]
    split_ifs with hex
    · exact hM hex.choose (hφ_mono.le_iff_le.mp (hex.choose_spec.symm ▸ hn))
    · simpa only [dist_self] using hr
  have hconv_w : Tendsto (fun m ↦ f (φ m) (w m)) atTop (𝓝 (g x)) := by
    simpa only [Function.comp_def, hu_φ] using (h.tendsto hu).comp hφ_mono.tendsto_atTop
  have hconv_x : Tendsto (fun m ↦ f (φ m) x) atTop (𝓝 (g x)) :=
    (h.tendsto_pointwise x).comp hφ_mono.tendsto_atTop
  have hdist_zero : Tendsto (fun m ↦ dist (f (φ m) (w m)) (f (φ m) x)) atTop (𝓝 0) := by
    simpa only [dist_self] using hconv_w.dist hconv_x
  obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp hdist_zero) ε hε
  have hlt : dist (f (φ M) (w M)) (f (φ M) x) < ε := by
    simpa only [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg] using hM M le_rfl
  linarith [hfar (ψ M)]

private lemma tendsto_subseq_of_pointwise_and_isExhaustiveSeq {f : ℕ → X → Y} {y : Y} {x : X}
    (hpt : Tendsto (fun n ↦ f n x) atTop (𝓝 y)) (hexh : IsExhaustiveSeq f)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 y) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, n₀, hδ_exh⟩ := hexh x (ε / 2) (half_pos hε)
  obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp hpt (ε / 2) (half_pos hε)
  filter_upwards [hφ.eventually (eventually_ge_atTop (max n₀ n₁)),
    hu.eventually (Metric.ball_mem_nhds x hδ)] with k hk_idx hk_ball
  have h1 : dist (f (φ k) (u k)) (f (φ k) x) < ε / 2 :=
    hδ_exh (u k) (Metric.mem_ball.mp hk_ball) (φ k) ((le_max_left n₀ n₁).trans hk_idx)
  have h2 : dist (f (φ k) x) y < ε / 2 :=
    hn₁ (φ k) ((le_max_right n₀ n₁).trans hk_idx)
  exact (dist_triangle (f (φ k) (u k)) (f (φ k) x) y).trans_lt (by linarith)

/-- Continuous convergence is preserved along any index map `φ : ℕ → ℕ` tending to infinity and
any sequence `u : ℕ → X` converging to `x`. -/
theorem TendstoContinuously.comp_subseq {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {x : X} {u : ℕ → X} (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 (g x)) :=
  tendsto_subseq_of_pointwise_and_isExhaustiveSeq (h.tendsto_pointwise x)
    (isExhaustiveSeq_of_tendstoContinuously h) hφ hu

/-- Every reindexing tending to infinity of a continuously convergent sequence converges
continuously to the same limit. -/
theorem TendstoContinuously.subseq {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoContinuously (fun k ↦ f (φ k)) g :=
  fun _ _ hu ↦ h.comp_subseq hφ hu

/-- Continuous convergence of `f : ℕ → X → Y` to `g : X → Y` on a subset `D : Set X`, defined as
continuous convergence of the domain restrictions `fun n ↦ D.domRestrict (f n)` to
`D.domRestrict g`. -/
def TendstoContinuouslyOn (f : ℕ → X → Y) (g : X → Y) (D : Set X) : Prop :=
  TendstoContinuously (fun n ↦ D.domRestrict (f n)) (D.domRestrict g)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.TendstoContinuouslyOn`. -/
theorem tendstoContinuouslyOn_def (f : ℕ → X → Y) (g : X → Y) (D : Set X) :
    TendstoContinuouslyOn f g D =
      TendstoContinuously (fun n ↦ D.domRestrict (f n)) (D.domRestrict g) := by
  rfl

@[simp, grind =]
theorem tendstoContinuouslyOn_iff {f : ℕ → X → Y} {g : X → Y} {D : Set X} :
    TendstoContinuouslyOn f g D ↔
      ∀ x ∈ D, ∀ u : ℕ → X, (∀ n, u n ∈ D) → Tendsto u atTop (𝓝 x) →
        Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x)) := by
  constructor
  · intro h x hx u huD hu
    exact h ⟨x, hx⟩ (fun n ↦ ⟨u n, huD n⟩) (tendsto_subtype_rng.mpr hu)
  · intro h x u hu
    exact h x.1 x.2 (fun n ↦ (u n : X)) (fun n ↦ (u n).2)
      (continuous_subtype_val.tendsto x |>.comp hu)

/-- Applying continuous convergence on `D` along a sequence `u : ℕ → X` in `D` converging to
`x ∈ D`. -/
theorem TendstoContinuouslyOn.tendsto {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) {x : X} (hx : x ∈ D) {u : ℕ → X}
    (huD : ∀ n, u n ∈ D) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x)) :=
  tendstoContinuouslyOn_iff.mp h x hx u huD hu

/-- Applying continuous convergence on `D` along a sequence `u : ℕ → X` that eventually lies in
`D` and converges to `x ∈ D`. -/
theorem TendstoContinuouslyOn.tendsto_eventually {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) {x : X} (hx : x ∈ D) {u : ℕ → X}
    (huD : ∀ᶠ n in atTop, u n ∈ D) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (g x)) := by
  classical
  let u' : ℕ → X := fun n ↦ if u n ∈ D then u n else x
  have hu'D : ∀ n, u' n ∈ D := fun n ↦ by
    dsimp only [u']
    split_ifs with hn
    · exact hn
    · exact hx
  have heq : u' =ᶠ[atTop] u := huD.mono fun n hn ↦ by
    dsimp only [u']
    split_ifs
    rfl
  have hconv := h.tendsto hx hu'D (hu.congr' heq.symm)
  exact hconv.congr' (heq.mono fun n hn ↦ congrArg (f n) hn)

/-- Continuous convergence on `D` implies pointwise convergence at every point `x ∈ D`. -/
theorem TendstoContinuouslyOn.tendsto_pointwise {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) {x : X} (hx : x ∈ D) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) :=
  h.tendsto hx (fun _ ↦ hx) tendsto_const_nhds

/-- Continuous convergence on `D₂` restricts to any subset `D₁ ⊆ D₂`. -/
theorem TendstoContinuouslyOn.mono {f : ℕ → X → Y} {g : X → Y} {D₁ D₂ : Set X}
    (h : TendstoContinuouslyOn f g D₂) (hsub : D₁ ⊆ D₂) :
    TendstoContinuouslyOn f g D₁ :=
  tendstoContinuouslyOn_iff.mpr fun _ hx _ huD₁ hu ↦
    h.tendsto (hsub hx) (fun n ↦ hsub (huD₁ n)) hu

/-- Every reindexing tending to infinity of a sequence converging continuously on `D` converges
continuously on `D` to the same limit. -/
theorem TendstoContinuouslyOn.subseq {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    TendstoContinuouslyOn (fun k ↦ f (φ k)) g D :=
  TendstoContinuously.subseq h hφ

/-- Continuous convergence on `D` is preserved along any index map `φ : ℕ → ℕ` tending to
infinity and any sequence `u : ℕ → X` in `D` converging to `x ∈ D`. -/
theorem TendstoContinuouslyOn.comp_subseq {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {x : X} (hx : x ∈ D) {u : ℕ → X} (huD : ∀ k, u k ∈ D) (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 (g x)) :=
  (h.subseq hφ).tendsto hx huD hu

/-- Continuous convergence on `D` is preserved along any index map `φ : ℕ → ℕ` tending to
infinity and any sequence `u : ℕ → X` eventually in `D` converging to `x ∈ D`. -/
theorem TendstoContinuouslyOn.comp_subseq_eventually {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {x : X} (hx : x ∈ D) {u : ℕ → X} (huD : ∀ᶠ k in atTop, u k ∈ D)
    (hu : Tendsto u atTop (𝓝 x)) :
    Tendsto (fun k ↦ f (φ k) (u k)) atTop (𝓝 (g x)) :=
  (h.subseq hφ).tendsto_eventually hx huD hu

/-! ### 2. Strictness of Weak Exhaustiveness, Characterizations, and Uniform Convergence -/

/-- Weak exhaustiveness does not imply exhaustiveness, even for sequences of continuous real
functions. -/
theorem exists_continuous_isWeaklyExhaustiveSeq_not_isExhaustiveSeq :
    ∃ f : ℕ → ℝ → ℝ, (∀ n, Continuous (f n)) ∧ IsWeaklyExhaustiveSeq f ∧ ¬ IsExhaustiveSeq f := by
  let f : ℕ → ℝ → ℝ := fun n x ↦ max 0 (1 - |((n : ℝ) + 1) * x - 1|)
  have hzero_ev : ∀ x : ℝ, ∃ N : ℕ, ∀ n ≥ N, f n x = 0 := fun x ↦ by
    rcases le_or_gt x 0 with hx | hx
    · refine ⟨0, fun n _ ↦ max_eq_left ?_⟩
      have hmul : ((n : ℝ) + 1) * x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hx
      have habs : 1 ≤ |((n : ℝ) + 1) * x - 1| := le_abs.mpr (Or.inr (by linarith))
      linarith
    · obtain ⟨N, hN⟩ := exists_nat_ge (2 / x)
      refine ⟨N, fun n hn ↦ max_eq_left ?_⟩
      have hNx : 2 ≤ (N : ℝ) * x := (div_le_iff₀ hx).mp hN
      have hnN : (N : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast hn.trans (Nat.le_succ n)
      have hmul : 2 ≤ ((n : ℝ) + 1) * x := hNx.trans (mul_le_mul_of_nonneg_right hnN hx.le)
      have habs : 1 ≤ |((n : ℝ) + 1) * x - 1| := le_abs.mpr (Or.inl (by linarith))
      linarith
  refine ⟨f, fun n ↦ by fun_prop, ?_, ?_⟩
  · intro x ε hε
    obtain ⟨Nx, hNx⟩ := hzero_ev x
    refine ⟨1, zero_lt_one, fun t _ ↦ ?_⟩
    obtain ⟨Nt, hNt⟩ := hzero_ev t
    refine ⟨max Nx Nt, fun n hn ↦ ?_⟩
    rw [hNt n ((le_max_right Nx Nt).trans hn), hNx n ((le_max_left Nx Nt).trans hn), dist_self]
    exact hε
  · intro hexh
    obtain ⟨δ, hδ, n₀, hball⟩ := hexh 0 (1 / 2) (by norm_num)
    obtain ⟨n₁, hn₁⟩ := exists_nat_gt (1 / δ)
    let m : ℕ := max n₀ n₁
    let t : ℝ := 1 / ((m : ℝ) + 1)
    have ht_pos : 0 < t := by positivity
    have ht_dist : dist t 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      have h1 : 1 / δ < (m : ℝ) + 1 :=
        hn₁.trans_le (by exact_mod_cast (le_max_right n₀ n₁).trans (Nat.le_succ m))
      have h2 : 1 < ((m : ℝ) + 1) * δ := (div_lt_iff₀ hδ).mp h1
      exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
    have hf0 : f m 0 = 0 := by simp [f]
    have hft : f m t = 1 := by
      have hmul : ((m : ℝ) + 1) * t = 1 := mul_one_div_cancel (by positivity)
      simp [f, hmul]
    have hlt := hball t ht_dist m (le_max_left n₀ n₁)
    rw [hft, hf0, Real.dist_eq, sub_zero, abs_one] at hlt
    linarith

/-- A sequence of maps between metric spaces converges continuously to `g` if and only if it
converges pointwise to `g` and is exhaustive. -/
theorem tendstoContinuously_iff_pointwise_and_isExhaustiveSeq {f : ℕ → X → Y} {g : X → Y} :
    TendstoContinuously f g ↔
      (∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧ IsExhaustiveSeq f :=
  ⟨fun h ↦ ⟨h.tendsto_pointwise, isExhaustiveSeq_of_tendstoContinuously h⟩,
    fun ⟨hpt, hexh⟩ x _ hu ↦
      tendsto_subseq_of_pointwise_and_isExhaustiveSeq (hpt x) hexh tendsto_id hu⟩

/-- A sequence of maps converges continuously to `g` on `D` if and only if it converges pointwise
to `g` on `D` and its domain restrictions to `D` form an exhaustive sequence. -/
theorem tendstoContinuouslyOn_iff_pointwise_and_isExhaustiveSeq {f : ℕ → X → Y} {g : X → Y}
    {D : Set X} :
    TendstoContinuouslyOn f g D ↔
      (∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) ∧
        IsExhaustiveSeq (fun n ↦ D.domRestrict (f n)) := by
  rw [tendstoContinuouslyOn_def, tendstoContinuously_iff_pointwise_and_isExhaustiveSeq]
  simp only [Subtype.forall, Set.domRestrict_apply]

/-- For a sequence `f : ℕ → X → Y` converging pointwise to `g : X → Y` (without requiring
continuity of the individual maps `f n`), `g` is continuous if and only if `f` is weakly
exhaustive. -/
theorem continuous_iff_isWeaklyExhaustiveSeq_of_tendsto {f : ℕ → X → Y} {g : X → Y}
    (hpt : ∀ x : X, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) :
    Continuous g ↔ IsWeaklyExhaustiveSeq f := by
  rw [Metric.continuous_iff, isWeaklyExhaustiveSeq_iff]
  constructor
  · intro hg x ε hε
    obtain ⟨δ, hδ, hg_δ⟩ := hg x (ε / 3) (by positivity)
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp (hpt x) (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp (hpt t) (ε / 3) (by positivity)
    refine ⟨max n₁ n₂, fun n hn ↦ ?_⟩
    have h_ft : dist (f n t) (g t) < ε / 3 := hn₂ n ((le_max_right n₁ n₂).trans hn)
    have h_gt : dist (g t) (g x) < ε / 3 := hg_δ t ht
    have h_fx : dist (g x) (f n x) < ε / 3 := by
      rw [dist_comm]
      exact hn₁ n ((le_max_left n₁ n₂).trans hn)
    have htri := dist_triangle4 (f n t) (g t) (g x) (f n x)
    linarith
  · intro hw x ε hε
    obtain ⟨δ, hδ, hw_δ⟩ := hw x (ε / 3) (by positivity)
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    obtain ⟨n₀, hn₀⟩ := hw_δ t ht
    obtain ⟨n₁, hn₁⟩ := Metric.tendsto_atTop.mp (hpt x) (ε / 3) (by positivity)
    obtain ⟨n₂, hn₂⟩ := Metric.tendsto_atTop.mp (hpt t) (ε / 3) (by positivity)
    let m : ℕ := max n₀ (max n₁ n₂)
    have h_gt : dist (g t) (f m t) < ε / 3 := by
      rw [dist_comm]
      exact hn₂ m ((le_max_right n₁ n₂).trans (le_max_right n₀ _))
    have h_ftx : dist (f m t) (f m x) < ε / 3 := hn₀ m (le_max_left n₀ _)
    have h_fx : dist (f m x) (g x) < ε / 3 :=
      hn₁ m ((le_max_left n₁ n₂).trans (le_max_right n₀ _))
    have htri := dist_triangle4 (g t) (f m t) (f m x) (g x)
    linarith

/-- The continuous limit of any sequence of maps between metric spaces is continuous. -/
theorem TendstoContinuously.continuous {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) : Continuous g := by
  rcases tendstoContinuously_iff_pointwise_and_isExhaustiveSeq.mp h with ⟨hpt, hexh⟩
  exact (continuous_iff_isWeaklyExhaustiveSeq_of_tendsto hpt).mpr hexh.isWeaklyExhaustiveSeq

/-- The limit of any sequence of maps converging continuously on `D` is continuous on `D`. -/
theorem TendstoContinuouslyOn.continuousOn {f : ℕ → X → Y} {g : X → Y} {D : Set X}
    (h : TendstoContinuouslyOn f g D) : ContinuousOn g D :=
  continuousOn_iff_continuous_domRestrict.mpr (TendstoContinuously.continuous h)

/-- Continuous convergence implies uniform convergence on every compact subset. -/
theorem TendstoContinuously.tendstoUniformlyOn_of_isCompact {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoContinuously f g) {K : Set X} (hK : IsCompact K) :
    TendstoUniformlyOn f g atTop K := by
  rcases tendstoContinuously_iff_pointwise_and_isExhaustiveSeq.mp h with ⟨hpt, hexh⟩
  have hg : Continuous g := h.continuous
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hcover : ∀ x : X, ∃ δ > 0, ∃ N : ℕ,
      (∀ t : X, dist t x < δ → dist (g t) (g x) < ε / 3 ∧
        ∀ n ≥ N, dist (f n t) (f n x) < ε / 3) ∧
      ∀ n ≥ N, dist (f n x) (g x) < ε / 3 := fun x ↦ by
    obtain ⟨δ₁, hδ₁, N₁, hexh_x⟩ := hexh x (ε / 3) (by positivity)
    obtain ⟨δ₂, hδ₂, hg_x⟩ := Metric.continuous_iff.mp hg x (ε / 3) (by positivity)
    obtain ⟨N₂, hpt_x⟩ := Metric.tendsto_atTop.mp (hpt x) (ε / 3) (by positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, max N₁ N₂,
      ⟨fun t ht ↦ ⟨hg_x t (ht.trans_le (min_le_right _ _)),
        fun n hn ↦ hexh_x t (ht.trans_le (min_le_left _ _)) n ((le_max_left N₁ N₂).trans hn)⟩,
      fun n hn ↦ hpt_x n ((le_max_right N₁ N₂).trans hn)⟩⟩
  choose δ hδ N hball hpt_N using hcover
  obtain ⟨s, _, hs_cov⟩ := hK.elim_nhds_subcover (fun x ↦ Metric.ball x (δ x))
    fun x _ ↦ Metric.ball_mem_nhds x (hδ x)
  rw [eventually_atTop]
  refine ⟨s.sup N, fun n hn t ht ↦ ?_⟩
  obtain ⟨x, hx_s, ht_ball⟩ := Set.mem_iUnion₂.mp (hs_cov ht)
  have hn_x : N x ≤ n := (Finset.le_sup hx_s).trans hn
  have h1 : dist (g t) (g x) < ε / 3 := (hball x t (Metric.mem_ball.mp ht_ball)).1
  have h2 : dist (g x) (f n x) < ε / 3 := by
    rw [dist_comm]
    exact hpt_N x n hn_x
  have h3 : dist (f n x) (f n t) < ε / 3 := by
    rw [dist_comm]
    exact (hball x t (Metric.mem_ball.mp ht_ball)).2 n hn_x
  have htri := dist_triangle4 (g t) (g x) (f n x) (f n t)
  linarith

/-- Continuous convergence on `D` implies uniform convergence on every compact subset `K ⊆ D`. -/
theorem TendstoContinuouslyOn.tendstoUniformlyOn_of_isCompact {f : ℕ → X → Y} {g : X → Y}
    {D K : Set X} (h : TendstoContinuouslyOn f g D) (hK : IsCompact K) (hKD : K ⊆ D) :
    TendstoUniformlyOn f g atTop K := by
  have hK' : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hunif := TendstoContinuously.tendstoUniformlyOn_of_isCompact (h.mono hKD)
    (isCompact_univ : IsCompact (Set.univ : Set K))
  rw [Metric.tendstoUniformlyOn_iff] at hunif ⊢
  intro ε hε
  filter_upwards [hunif ε hε] with n hn t ht
  exact hn ⟨t, ht⟩ (Set.mem_univ _)

/-- If every `f n` is continuous and `f` converges uniformly to `g` on a neighborhood of each
point of `X`, then `f` converges continuously to `g`. -/
theorem tendstoContinuously_of_locally_tendstoUniformlyOn {f : ℕ → X → Y} {g : X → Y}
    (hcont : ∀ n, Continuous (f n))
    (hloc : ∀ x : X, ∃ A ∈ 𝓝 x, TendstoUniformlyOn f g atTop A) :
    TendstoContinuously f g := by
  intro x u hu
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA, hunif⟩ := hloc x
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (Metric.tendstoUniformlyOn_iff.mp hunif (ε / 4)
    (by positivity))
  have hxA : x ∈ A := mem_of_mem_nhds hA
  obtain ⟨δ, hδ, hfN⟩ := Metric.continuousAt_iff.mp (hcont N₁).continuousAt (ε / 4)
    (by positivity)
  filter_upwards [eventually_ge_atTop N₁, hu.eventually hA,
    hu.eventually (Metric.ball_mem_nhds x hδ)] with n hn huA hu_ball
  have h1 : dist (f n (u n)) (g (u n)) < ε / 4 := by
    rw [dist_comm]
    exact hN₁ n hn (u n) huA
  have h2 : dist (g (u n)) (f N₁ (u n)) < ε / 4 := hN₁ N₁ le_rfl (u n) huA
  have h3 : dist (f N₁ (u n)) (f N₁ x) < ε / 4 := hfN (Metric.mem_ball.mp hu_ball)
  have h4 : dist (f N₁ x) (g x) < ε / 4 := by
    rw [dist_comm]
    exact hN₁ N₁ le_rfl x hxA
  have htri1 := dist_triangle4 (f n (u n)) (g (u n)) (f N₁ (u n)) (g x)
  have htri2 := dist_triangle (f N₁ (u n)) (f N₁ x) (g x)
  linarith

/-- Uniform convergence of a sequence of continuous maps implies continuous convergence. -/
theorem tendstoContinuously_of_tendstoUniformly {f : ℕ → X → Y} {g : X → Y}
    (h : TendstoUniformly f g atTop) (hcont : ∀ n, Continuous (f n)) :
    TendstoContinuously f g :=
  tendstoContinuously_of_locally_tendstoUniformlyOn hcont fun _ ↦
    ⟨Set.univ, Filter.univ_mem, tendstoUniformlyOn_univ.mpr h⟩

/-- Uniform convergence without continuity of the maps `f n` does not imply continuous
convergence. -/
theorem exists_tendstoUniformly_not_tendstoContinuously :
    ∃ (f : ℕ → ℝ → ℝ) (g : ℝ → ℝ),
      TendstoUniformly f g atTop ∧ ¬ TendstoContinuously f g := by
  let g : ℝ → ℝ := fun x ↦ if 0 < x then 1 else 0
  have hunif : TendstoUniformly (fun _ : ℕ ↦ g) g atTop :=
    Metric.tendstoUniformly_iff.mpr fun _ hε ↦
      Eventually.of_forall fun _ _ ↦ by simpa only [dist_self] using hε
  refine ⟨fun _ ↦ g, g, hunif, fun h ↦ ?_⟩
  let u : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hu : Tendsto u atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hu_pos : 0 < u n := by positivity
    rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos]
    have h1 : 1 / ε < (n : ℝ) + 1 :=
      hN.trans (by exact_mod_cast hn.trans_lt (Nat.lt_succ_self n))
    have h2 : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp h1
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hconv := h.tendsto hu
  have hgu : (fun n ↦ g (u n)) = fun _ ↦ (1 : ℝ) := by
    ext n
    have hupos : 0 < u n := by positivity
    dsimp only [g]
    split_ifs
    rfl
  have hg0 : g 0 = 0 := by
    dsimp only [g]
    split_ifs with hpos
    · exact absurd hpos (lt_irrefl 0)
    · rfl
  rw [hgu, hg0] at hconv
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hconv)

variable [WeaklyLocallyCompactSpace X] in
/-- On a locally compact metric space, a sequence of continuous maps converges continuously to `g`
if and only if it converges uniformly to `g` on every compact subset of `X`. -/
theorem tendstoContinuously_iff_forall_isCompact_tendstoUniformlyOn {f : ℕ → X → Y} {g : X → Y}
    (hcont : ∀ n, Continuous (f n)) :
    TendstoContinuously f g ↔ ∀ K : Set X, IsCompact K → TendstoUniformlyOn f g atTop K :=
  ⟨fun h _ hK ↦ h.tendstoUniformlyOn_of_isCompact hK,
    fun hunif ↦ tendstoContinuously_of_locally_tendstoUniformlyOn hcont fun x ↦
      let ⟨K, hKc, hKx⟩ := exists_compact_mem_nhds x
      ⟨K, hKx, hunif K hKc⟩⟩

/-! ### 3. Varying-Domain Continuous Convergence and Uniform Convergence on Compacts -/

/-- Kuratowski continuous convergence for a sequence of maps `f : ∀ n, D n → Y` with varying
domains `D : ℕ → Set X` toward `f₀ : D₀ → Y` on `D₀ : Set X`: for every `x₀ : D₀` and every
sequence `u : ∀ n, D n` whose underlying points in `X` converge to `(x₀ : X)`, the values
`f n (u n)` converge to `f₀ x₀`. -/
def TendstoContinuouslyOnDomains (D : ℕ → Set X) (f : ∀ n, D n → Y)
    (D₀ : Set X) (f₀ : D₀ → Y) : Prop :=
  ∀ (x₀ : D₀) (u : ∀ n, D n),
    Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x₀ : X)) →
      Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀))

/-- Definitional unfolding of `Papers.arxiv_1703_10014.TendstoContinuouslyOnDomains`. -/
theorem tendstoContinuouslyOnDomains_def (D : ℕ → Set X) (f : ∀ n, D n → Y)
    (D₀ : Set X) (f₀ : D₀ → Y) :
    TendstoContinuouslyOnDomains D f D₀ f₀ =
      ∀ (x₀ : D₀) (u : ∀ n, D n),
        Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x₀ : X)) →
          Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) := by
  rfl

@[simp, grind =]
theorem tendstoContinuouslyOnDomains_iff {D : ℕ → Set X} {f : ∀ n, D n → Y}
    {D₀ : Set X} {f₀ : D₀ → Y} :
    TendstoContinuouslyOnDomains D f D₀ f₀ ↔
      ∀ (x₀ : D₀) (u : ∀ n, D n),
        Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x₀ : X)) →
          Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) := by
  rfl

/-- Applying varying-domain continuous convergence along `u : ∀ n, D n` converging to `x₀ : D₀`. -/
theorem TendstoContinuouslyOnDomains.tendsto {D : ℕ → Set X} {f : ∀ n, D n → Y}
    {D₀ : Set X} {f₀ : D₀ → Y} (h : TendstoContinuouslyOnDomains D f D₀ f₀)
    {x₀ : D₀} {u : ∀ n, D n} (hu : Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x₀ : X))) :
    Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) :=
  h x₀ u hu

/-- Continuous convergence of a sequence of ambiently represented maps `f : ℕ → X → Y` on varying
domains `D : ℕ → Set X` toward `f₀ : X → Y` on `D₀ : Set X`. -/
def TendstoContinuouslyPartial (D : ℕ → Set X) (f : ℕ → X → Y)
    (D₀ : Set X) (f₀ : X → Y) : Prop :=
  TendstoContinuouslyOnDomains D (fun n ↦ (D n).domRestrict (f n)) D₀ (D₀.domRestrict f₀)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.TendstoContinuouslyPartial`. -/
theorem tendstoContinuouslyPartial_def (D : ℕ → Set X) (f : ℕ → X → Y)
    (D₀ : Set X) (f₀ : X → Y) :
    TendstoContinuouslyPartial D f D₀ f₀ =
      TendstoContinuouslyOnDomains D (fun n ↦ (D n).domRestrict (f n)) D₀ (D₀.domRestrict f₀) := by
  rfl

@[simp, grind =]
theorem tendstoContinuouslyPartial_iff {D : ℕ → Set X} {f : ℕ → X → Y}
    {D₀ : Set X} {f₀ : X → Y} :
    TendstoContinuouslyPartial D f D₀ f₀ ↔
      ∀ x₀ ∈ D₀, ∀ u : ℕ → X, (∀ n, u n ∈ D n) → Tendsto u atTop (𝓝 x₀) →
        Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) := by
  constructor
  · intro h x₀ hx₀ u huD hu
    exact h ⟨x₀, hx₀⟩ (fun n ↦ ⟨u n, huD n⟩) hu
  · intro h x₀ u hu
    exact h x₀.1 x₀.2 (fun n ↦ (u n : X)) (fun n ↦ (u n).2) hu

/-- Applying `TendstoContinuouslyPartial` along a sequence `u : ℕ → X` with `u n ∈ D n` converging
to `x₀ ∈ D₀`. -/
theorem TendstoContinuouslyPartial.tendsto {D : ℕ → Set X} {f : ℕ → X → Y}
    {D₀ : Set X} {f₀ : X → Y} (h : TendstoContinuouslyPartial D f D₀ f₀)
    {x₀ : X} (hx₀ : x₀ ∈ D₀) {u : ℕ → X} (huD : ∀ n, u n ∈ D n)
    (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) :=
  tendstoContinuouslyPartial_iff.mp h x₀ hx₀ u huD hu

@[simp high]
theorem tendstoContinuouslyOnDomains_restrict_iff {D : ℕ → Set X} {f : ℕ → X → Y}
    {D₀ : Set X} {f₀ : X → Y} :
    TendstoContinuouslyOnDomains D (fun n ↦ (D n).domRestrict (f n)) D₀ (D₀.domRestrict f₀) ↔
      TendstoContinuouslyPartial D f D₀ f₀ := by
  rfl

/-- Varying-domain continuous convergence on a constant domain `D₀` reduces to continuous
convergence on `D₀`. -/
theorem tendstoContinuouslyPartial_const_iff {f : ℕ → X → Y} {f₀ : X → Y} {D₀ : Set X} :
    TendstoContinuouslyPartial (fun _ ↦ D₀) f D₀ f₀ ↔ TendstoContinuouslyOn f f₀ D₀ := by
  simp only [tendstoContinuouslyPartial_iff, tendstoContinuouslyOn_iff]

/-- When every domain `D n` is nonempty, `TendstoContinuouslyPartial` is equivalent to convergence
along all sequences that eventually belong to `D n`. -/
theorem tendstoContinuouslyPartial_iff_eventually {D : ℕ → Set X} {f : ℕ → X → Y}
    {D₀ : Set X} {f₀ : X → Y} (hD : ∀ n, (D n).Nonempty) :
    TendstoContinuouslyPartial D f D₀ f₀ ↔
      ∀ x₀ ∈ D₀, ∀ u : ℕ → X, (∀ᶠ n in atTop, u n ∈ D n) → Tendsto u atTop (𝓝 x₀) →
        Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) := by
  rw [tendstoContinuouslyPartial_iff]
  constructor
  · intro h x₀ hx₀ u huD hu
    classical
    let u' : ℕ → X := fun n ↦ if u n ∈ D n then u n else (hD n).some
    have hu'D : ∀ n, u' n ∈ D n := fun n ↦ by
      dsimp only [u']
      split_ifs with hn
      · exact hn
      · exact (hD n).some_mem
    have heq : u' =ᶠ[atTop] u := huD.mono fun n hn ↦ by
      dsimp only [u']
      split_ifs
      rfl
    have hconv := h x₀ hx₀ u' hu'D (hu.congr' heq.symm)
    exact hconv.congr' (heq.mono fun n hn ↦ congrArg (f n) hn)
  · exact fun h x₀ hx₀ u huD hu ↦ h x₀ hx₀ u (Eventually.of_forall huD) hu

/-- Applying `TendstoContinuouslyPartial` along a sequence that eventually belongs to `D n` when
every domain `D n` is nonempty. -/
theorem TendstoContinuouslyPartial.tendsto_eventually {D : ℕ → Set X} {f : ℕ → X → Y}
    {D₀ : Set X} {f₀ : X → Y} (h : TendstoContinuouslyPartial D f D₀ f₀)
    (hD : ∀ n, (D n).Nonempty) {x₀ : X} (hx₀ : x₀ ∈ D₀) {u : ℕ → X}
    (huD : ∀ᶠ n in atTop, u n ∈ D n) (hu : Tendsto u atTop (𝓝 x₀)) :
    Tendsto (fun n ↦ f n (u n)) atTop (𝓝 (f₀ x₀)) :=
  (tendstoContinuouslyPartial_iff_eventually hD).mp h x₀ hx₀ u huD hu

/-- Varying-domain continuous convergence of `f` to `f₀` implies uniform convergence on every
compact subset `K` contained in `D₀` and in every `D n`. -/
theorem TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact {D : ℕ → Set X}
    {f : ℕ → X → Y} {D₀ K : Set X} {f₀ : X → Y} (h : TendstoContinuouslyPartial D f D₀ f₀)
    (hK : IsCompact K) (hKD₀ : K ⊆ D₀) (hKD : ∀ n, K ⊆ D n) :
    TendstoUniformlyOn f f₀ atTop K := by
  have hK_cont : TendstoContinuouslyOn f f₀ K :=
    tendstoContinuouslyOn_iff.mpr fun x₀ hx₀ u huK hu ↦
      h.tendsto (hKD₀ hx₀) (fun n ↦ hKD n (huK n)) hu
  exact hK_cont.tendstoUniformlyOn_of_isCompact hK Subset.rfl

/-- When every domain `D n` is nonempty, varying-domain continuous convergence of `f` to `f₀`
implies uniform convergence on every compact subset `K ⊆ D₀` that is eventually contained in
`D n`. -/
theorem TendstoContinuouslyPartial.tendstoUniformlyOn_of_isCompact_eventually {D : ℕ → Set X}
    {f : ℕ → X → Y} {D₀ K : Set X} {f₀ : X → Y} (h : TendstoContinuouslyPartial D f D₀ f₀)
    (hD : ∀ n, (D n).Nonempty) (hK : IsCompact K) (hKD₀ : K ⊆ D₀)
    (hKD : ∀ᶠ n in atTop, K ⊆ D n) :
    TendstoUniformlyOn f f₀ atTop K := by
  have hK_cont : TendstoContinuouslyOn f f₀ K :=
    tendstoContinuouslyOn_iff.mpr fun x₀ hx₀ u huK hu ↦
      h.tendsto_eventually hD (hKD₀ hx₀) (hKD.mono fun n hn ↦ hn (huK n)) hu
  exact hK_cont.tendstoUniformlyOn_of_isCompact hK Subset.rfl

/-- Varying-domain continuous convergence of `f : ∀ n, D n → Y` to `f₀ : D₀ → Y` implies uniform
convergence on every compact subset `K` contained in `D₀` and in every `D n`. -/
theorem TendstoContinuouslyOnDomains.tendstoUniformly_of_isCompact {D : ℕ → Set X}
    {f : ∀ n, D n → Y} {D₀ K : Set X} {f₀ : D₀ → Y}
    (h : TendstoContinuouslyOnDomains D f D₀ f₀)
    (hK : IsCompact K) (hKD₀ : K ⊆ D₀) (hKD : ∀ n, K ⊆ D n) :
    TendstoUniformly (fun n (x : K) ↦ f n ⟨x.1, hKD n x.2⟩)
      (fun x : K ↦ f₀ ⟨x.1, hKD₀ x.2⟩) atTop := by
  have hK' : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : TendstoContinuously (fun n (x : K) ↦ f n ⟨x.1, hKD n x.2⟩)
      (fun x : K ↦ f₀ ⟨x.1, hKD₀ x.2⟩) := fun x₀ u hu ↦
    h.tendsto (x₀ := ⟨x₀.1, hKD₀ x₀.2⟩) (u := fun n ↦ ⟨(u n).1, hKD n (u n).2⟩)
      (continuous_subtype_val.tendsto x₀ |>.comp hu)
  exact tendstoUniformlyOn_univ.mp (hcont.tendstoUniformlyOn_of_isCompact isCompact_univ)

/-- When every domain `D n` is nonempty, varying-domain continuous convergence of
`f : ∀ n, D n → Y` to `f₀ : D₀ → Y` implies eventual uniform proximity on every compact subset
`K ⊆ D₀` that is eventually contained in `D n`. -/
theorem TendstoContinuouslyOnDomains.eventually_dist_lt_of_isCompact_eventually {D : ℕ → Set X}
    {f : ∀ n, D n → Y} {D₀ K : Set X} {f₀ : D₀ → Y}
    (h : TendstoContinuouslyOnDomains D f D₀ f₀) (hD : ∀ n, (D n).Nonempty)
    (hK : IsCompact K) (hKD₀ : K ⊆ D₀) (hKD : ∀ᶠ n in atTop, K ⊆ D n)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∃ hn : K ⊆ D n, ∀ x (hx : x ∈ K),
      dist (f n ⟨x, hn hx⟩) (f₀ ⟨x, hKD₀ hx⟩) < ε := by
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp hKD
  let D' : ℕ → Set X := fun m ↦ D (m + N₀)
  let f' : ∀ m, D' m → Y := fun m ↦ f (m + N₀)
  have h' : TendstoContinuouslyOnDomains D' f' D₀ f₀ := by
    intro x₀ v hv
    classical
    let u : ∀ n, D n := fun n ↦
      if hlt : n < N₀ then ⟨(hD n).some, (hD n).some_mem⟩
      else ⟨(v (n - N₀) : X),
        Eq.mp (congrArg (fun k ↦ (v (n - N₀) : X) ∈ D k)
          (Nat.sub_add_cancel (not_lt.mp hlt))) (v (n - N₀)).2⟩
    have hu_shift : ∀ m, u (m + N₀) = v m := fun m ↦ by
      apply Subtype.ext
      dsimp only [u]
      split_ifs with hlt
      · omega
      · exact congrArg (fun k ↦ (v k : X)) (Nat.add_sub_cancel m N₀)
    have hu_conv : Tendsto (fun n ↦ (u n : X)) atTop (𝓝 (x₀ : X)) := by
      rw [← tendsto_add_atTop_iff_nat N₀]
      simpa only [hu_shift] using hv
    have hfu := (h.tendsto hu_conv).comp (tendsto_add_atTop_nat N₀)
    simpa only [Function.comp_def, hu_shift] using hfu
  have hunif := h'.tendstoUniformly_of_isCompact hK hKD₀ fun m ↦ hN₀ (m + N₀) (Nat.le_add_left N₀ m)
  obtain ⟨M, hM⟩ := eventually_atTop.mp (Metric.tendstoUniformly_iff.mp hunif ε hε)
  rw [eventually_atTop]
  refine ⟨M + N₀, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + N₀ := ⟨n - N₀, (Nat.sub_add_cancel (by omega)).symm⟩
  refine ⟨hN₀ (k + N₀) (by omega), fun x hx ↦ ?_⟩
  have hdist := hM k (by omega) ⟨x, hx⟩
  rwa [dist_comm] at hdist

end MetricSpaces

end Papers.arxiv_1703_10014
