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

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique
import TauCeti.MeasureTheory.Function.StronglyMeasurable.Caratheodory
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Retarded Functional Differential Equations: Spaces, Carathéodory Fields, and Hale's Operator

Banach state spaces, history-segment operators, Carathéodory vector fields, constant extensions,
zero-initial perturbation balls, and Hale's integral operator for retarded functional differential
equations in $\mathbb{R}^N$.

## Main declarations

* **Banach spaces and history segments**:
  `Papers.arxiv_1703_10014.HistorySpace`, `Papers.arxiv_1703_10014.TrajectorySpace`,
  `Papers.arxiv_1703_10014.BaseTrajectorySpace`,
  `Papers.arxiv_1703_10014.baseTrajectoryEquiv`, `Papers.arxiv_1703_10014.curveHistorySeg`,
  `Papers.arxiv_1703_10014.trajHistorySeg`,
  `Papers.arxiv_1703_10014.continuous_trajHistorySeg`,
  `Papers.arxiv_1703_10014.continuous_prod_curveHistorySeg`,
  `Papers.arxiv_1703_10014.baseHistorySeg`, `Papers.arxiv_1703_10014.norm_baseHistorySeg_le`,
  `Papers.arxiv_1703_10014.norm_baseHistorySeg_sub_le`.
* **Carathéodory vector fields**:
  `Papers.arxiv_1703_10014.IsCaratheodoryOn`,
  `Papers.arxiv_1703_10014.IsCaratheodoryOn.of_continuousOn`,
  `Papers.arxiv_1703_10014.IsCaratheodoryOn.aestronglyMeasurable_comp`,
  `Papers.arxiv_1703_10014.IsCaratheodoryOn.exists_open_nhds_and_integrable_of_isCompact`,
  `Papers.arxiv_1703_10014.IsCaratheodoryOn.integrableOn_comp`.
* **Constant extension, zero-initial balls, and Hale's integral operator**:
  `Papers.arxiv_1703_10014.tildeExt`, `Papers.arxiv_1703_10014.tildeHistorySeg`,
  `Papers.arxiv_1703_10014.continuous_tildeHistorySeg`,
  `Papers.arxiv_1703_10014.norm_tildeHistorySeg_sub_le`, `Papers.arxiv_1703_10014.zeroInitBall`,
  `Papers.arxiv_1703_10014.strictZeroInitBall`,
  `Papers.arxiv_1703_10014.not_isClosed_strictZeroInitBall`,
  `Papers.arxiv_1703_10014.fdeIntegrand`, `Papers.arxiv_1703_10014.fdeOperator`.

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Section 1 (lines 29–52): Banach spaces $C = C([-r, 0], \mathbb{R}^N)$ and
    $C_{\sigma, r} = C([\sigma - r, \sigma + a], \mathbb{R}^N)$, history segments $x_t$,
    and the three-part Carathéodory condition on open $D \subseteq \mathbb{R} \times C$.
  - Section 3 preliminaries (lines 126–144): constant extension $\widetilde{\varphi}$, zero-initial
    set $A(a, \beta)$, and integral operator $T$.

## Formalization Notes

* In `main.tex` line 130, $A(a, \beta)$ is written with the strict
  norm inequality $\|\eta\| < \beta$ (`Papers.arxiv_1703_10014.strictZeroInitBall`) and stated to
  be closed in
  $C_{0, r}$, whereas the strict ball is not closed for $r \ge 0$, $a > 0$, $\beta > 0$, $N > 0$
  (`Papers.arxiv_1703_10014.not_isClosed_strictZeroInitBall`) and Schauder's fixed-point theorem
  requires
  Hale's closed ball $\|\eta\| \le \beta$ (`Papers.arxiv_1703_10014.zeroInitBall`, matching J.
  Hale,
  *Functional Differential Equations*, 1971, p. 14). Both sets are defined here, with
  `Papers.arxiv_1703_10014.zeroInitBall` used for closedness and fixed-point theorems.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

/-! ### 1. Banach Function Spaces and History Segments -/

/-- The history Banach space $C([-r, 0], \mathbb{R}^N)$ endowed with the supremum norm. -/
abbrev HistorySpace (r : ℝ) (N : ℕ) : Type :=
  C(Set.Icc (-r) 0, EuclideanSpace ℝ (Fin N))

/-- The trajectory Banach space $C([\sigma - r, \sigma + a], \mathbb{R}^N)$ endowed with the
supremum norm. -/
abbrev TrajectorySpace (σ r a : ℝ) (N : ℕ) : Type :=
  C(Set.Icc (σ - r) (σ + a), EuclideanSpace ℝ (Fin N))

/-- The base trajectory Banach space $C([-r, a], \mathbb{R}^N)$ at starting time $0$, defined
directly on `Set.Icc (-r) a` rather than `Set.Icc (0 - r) (0 + a)`. -/
abbrev BaseTrajectorySpace (r a : ℝ) (N : ℕ) : Type :=
  C(Set.Icc (-r) a, EuclideanSpace ℝ (Fin N))

/-- Canonical linear isometry identifying `BaseTrajectorySpace r a N` with
`TrajectorySpace 0 r a N`. -/
def baseTrajectoryEquiv (r a : ℝ) (N : ℕ) :
    BaseTrajectorySpace r a N ≃ₗᵢ[ℝ] TrajectorySpace 0 r a N where
  toFun η :=
    ⟨fun u ↦ η ⟨(u : ℝ), ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩,
      η.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  invFun x :=
    ⟨fun t ↦ x ⟨(t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
      x.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  left_inv η := ContinuousMap.ext fun _ ↦ rfl
  right_inv x := ContinuousMap.ext fun _ ↦ rfl
  map_add' _ _ := ContinuousMap.ext fun _ ↦ rfl
  map_smul' _ _ := ContinuousMap.ext fun _ ↦ rfl
  norm_map' η := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ (norm_nonneg η)).mpr fun u ↦ ?_
      exact ContinuousMap.norm_coe_le_norm η ⟨(u : ℝ), ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩
    · refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun t ↦ ?_
      exact ContinuousMap.norm_coe_le_norm
        (⟨fun u : Set.Icc (0 - r) (0 + a) ↦
          η ⟨(u : ℝ), ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩,
          η.continuous.comp (continuous_subtype_val.subtype_mk _)⟩ : TrajectorySpace 0 r a N)
        ⟨(t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩

@[simp, grind =]
theorem baseTrajectoryEquiv_apply {r a : ℝ} {N : ℕ} (η : BaseTrajectorySpace r a N)
    (u : Set.Icc (0 - r) (0 + a)) :
    baseTrajectoryEquiv r a N η u =
      η ⟨(u : ℝ), ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩ := by rfl

@[simp, grind =]
theorem baseTrajectoryEquiv_symm_apply {r a : ℝ} {N : ℕ} (x : TrajectorySpace 0 r a N)
    (t : Set.Icc (-r) a) :
    (baseTrajectoryEquiv r a N).symm x t =
      x ⟨(t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by rfl

/-- History segment $x_t(\theta) = x(t + \theta)$ ($\theta \in [-r, 0]$) of a curve
$x : \mathbb{R} \to \mathbb{R}^N$ continuous on $[t - r, t]$. -/
def curveHistorySeg {r : ℝ} {N : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - r) t)) : HistorySpace r N :=
  ⟨fun θ ↦ x (t + (θ : ℝ)),
    hx.comp_continuous (continuous_const.add continuous_subtype_val) fun θ ↦
      ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩⟩

/-- Definitional unfolding of `Papers.arxiv_1703_10014.curveHistorySeg`. -/
theorem curveHistorySeg_def {r : ℝ} {N : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - r) t)) :
    curveHistorySeg x t hx =
      ⟨fun θ ↦ x (t + (θ : ℝ)),
        hx.comp_continuous (continuous_const.add continuous_subtype_val) fun θ ↦
          ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩⟩ := by rfl

@[simp, grind =]
theorem curveHistorySeg_apply {r : ℝ} {N : ℕ} (x : ℝ → EuclideanSpace ℝ (Fin N)) (t : ℝ)
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (θ : Set.Icc (-r) 0) :
    curveHistorySeg x t hx θ = x (t + (θ : ℝ)) := by rfl

/-- Two curves agreeing on $[t - r, t]$ have equal history segments at $t$. -/
theorem curveHistorySeg_congr {r : ℝ} {N : ℕ} {x y : ℝ → EuclideanSpace ℝ (Fin N)} {t : ℝ}
    (hx : ContinuousOn x (Set.Icc (t - r) t)) (hy : ContinuousOn y (Set.Icc (t - r) t))
    (hxy : Set.EqOn x y (Set.Icc (t - r) t)) :
    curveHistorySeg x t hx = curveHistorySeg y t hy :=
  ContinuousMap.ext fun θ ↦ hxy ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

/-- Supremum-norm bound on the difference of two curve history segments at $t$. -/
theorem norm_curveHistorySeg_sub_le {r : ℝ} {N : ℕ} {x y : ℝ → EuclideanSpace ℝ (Fin N)}
    {t C : ℝ} (hx : ContinuousOn x (Set.Icc (t - r) t)) (hy : ContinuousOn y (Set.Icc (t - r) t))
    (hC : 0 ≤ C) (hb : ∀ u ∈ Set.Icc (t - r) t, ‖x u - y u‖ ≤ C) :
    ‖curveHistorySeg x t hx - curveHistorySeg y t hy‖ ≤ C := by
  refine (ContinuousMap.norm_le _ hC).mpr fun θ ↦ ?_
  exact hb (t + (θ : ℝ)) ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩

/-- History segment $x_t \in C([-r, 0], \mathbb{R}^N)$ of $x \in C([\sigma - r, \sigma + a],
\mathbb{R}^N)$ at $t \in [\sigma, \sigma + a]$. -/
def trajHistorySeg {σ r a : ℝ} {N : ℕ} (x : TrajectorySpace σ r a N) (t : ℝ)
    (ht : t ∈ Set.Icc σ (σ + a)) : HistorySpace r N :=
  ⟨fun θ ↦ x ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩,
    x.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

/-- Definitional unfolding of `Papers.arxiv_1703_10014.trajHistorySeg`. -/
theorem trajHistorySeg_def {σ r a : ℝ} {N : ℕ} (x : TrajectorySpace σ r a N) (t : ℝ)
    (ht : t ∈ Set.Icc σ (σ + a)) :
    trajHistorySeg x t ht =
      ⟨fun θ ↦ x ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩,
        x.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩ := by rfl

@[simp, grind =]
theorem trajHistorySeg_apply {σ r a : ℝ} {N : ℕ} (x : TrajectorySpace σ r a N) (t : ℝ)
    (ht : t ∈ Set.Icc σ (σ + a)) (θ : Set.Icc (-r) 0) :
    trajHistorySeg x t ht θ =
      x ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩ := by rfl

/-- The history-segment map $t \mapsto x_t$ from $[\sigma, \sigma + a]$ into $C([-r, 0],
\mathbb{R}^N)$ is continuous. -/
theorem continuous_trajHistorySeg {σ r a : ℝ} {N : ℕ} (x : TrajectorySpace σ r a N) :
    Continuous (fun t : Set.Icc σ (σ + a) ↦ trajHistorySeg x t t.2) := by
  have huc := CompactSpace.uniformContinuous_of_continuous x.continuous
  rw [Metric.continuous_iff]
  intro t₀ ε hε
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc ε hε
  refine ⟨δ, hδ, fun t hdist ↦ ?_⟩
  rw [ContinuousMap.dist_lt_iff hε]
  intro θ
  apply huc_δ
  rw [Subtype.dist_eq, Real.dist_eq] at hdist ⊢
  simpa only [add_sub_add_right_eq_sub] using hdist

/-- For a curve $x : \mathbb{R} \to \mathbb{R}^N$ continuous on $[\sigma - r, \sigma + a]$, the
graph map $t \mapsto (t, x_t)$ on $[\sigma, \sigma + a]$ is continuous. -/
theorem continuous_prod_curveHistorySeg {σ r a : ℝ} {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : ContinuousOn x (Set.Icc (σ - r) (σ + a))) :
    Continuous (fun t : Set.Icc σ (σ + a) ↦
      ((t : ℝ), curveHistorySeg (r := r) x t
        (hx.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) := by
  let xb : TrajectorySpace σ r a N := ⟨(Set.Icc (σ - r) (σ + a)).domRestrict x, hx.domRestrict⟩
  refine continuous_subtype_val.prodMk ?_
  exact (continuous_trajHistorySeg xb).congr fun t ↦ ContinuousMap.ext fun _ ↦ rfl

/-- Compactness of the trajectory-segment graph $\{(t, x_t) : t \in [\sigma, \sigma + a]\}$ in
$\mathbb{R} \times C([-r, 0], \mathbb{R}^N)$. -/
theorem isCompact_range_prod_curveHistorySeg {σ r a : ℝ} {N : ℕ}
    {x : ℝ → EuclideanSpace ℝ (Fin N)} (hx : ContinuousOn x (Set.Icc (σ - r) (σ + a))) :
    IsCompact (Set.range fun t : Set.Icc σ (σ + a) ↦
      ((t : ℝ), curveHistorySeg (r := r) x t
        (hx.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))) :=
  isCompact_range (continuous_prod_curveHistorySeg hx)

/-- Compactness of $\{(t, x_t) : t \in [\sigma, \sigma + a]\}$ for bundled $x \in C_{\sigma, r}$. -/
theorem isCompact_range_prod_trajHistorySeg {σ r a : ℝ} {N : ℕ} (x : TrajectorySpace σ r a N) :
    IsCompact (Set.range fun t : Set.Icc σ (σ + a) ↦ ((t : ℝ), trajHistorySeg x t t.2)) :=
  isCompact_range (continuous_subtype_val.prodMk (continuous_trajHistorySeg x))

/-- History segment $\eta_t \in C([-r, 0], \mathbb{R}^N)$ of $\eta \in C([-r, a], \mathbb{R}^N)$
at $t \in [0, a]$. -/
def baseHistorySeg {r a : ℝ} {N : ℕ} (η : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) : HistorySpace r N :=
  ⟨fun θ ↦ η ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩,
    η.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩

/-- Definitional unfolding of `Papers.arxiv_1703_10014.baseHistorySeg`. -/
theorem baseHistorySeg_def {r a : ℝ} {N : ℕ} (η : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) :
    baseHistorySeg η t ht =
      ⟨fun θ ↦ η ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩,
        η.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)⟩ := by rfl

@[simp, grind =]
theorem baseHistorySeg_apply {r a : ℝ} {N : ℕ} (η : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) (θ : Set.Icc (-r) 0) :
    baseHistorySeg η t ht θ =
      η ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩ := by rfl

@[simp, grind =]
theorem baseHistorySeg_zero_map {r a : ℝ} {N : ℕ} (t : ℝ) (ht : t ∈ Set.Icc 0 a) :
    baseHistorySeg (0 : BaseTrajectorySpace r a N) t ht = 0 :=
  ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem baseHistorySeg_add {r a : ℝ} {N : ℕ} (η₁ η₂ : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) :
    baseHistorySeg (η₁ + η₂) t ht = baseHistorySeg η₁ t ht + baseHistorySeg η₂ t ht :=
  ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem baseHistorySeg_sub {r a : ℝ} {N : ℕ} (η₁ η₂ : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) :
    baseHistorySeg (η₁ - η₂) t ht = baseHistorySeg η₁ t ht - baseHistorySeg η₂ t ht :=
  ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem baseHistorySeg_smul {r a : ℝ} {N : ℕ} (c : ℝ) (η : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) :
    baseHistorySeg (c • η) t ht = c • baseHistorySeg η t ht :=
  ContinuousMap.ext fun _ ↦ rfl

/-- The supremum norm of any history segment $\eta_t$ ($t \in [0, a]$) is at most $\|\eta\|$. -/
theorem norm_baseHistorySeg_le {r a : ℝ} {N : ℕ} (η : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) :
    ‖baseHistorySeg η t ht‖ ≤ ‖η‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg η)).mpr fun θ ↦ ?_
  exact ContinuousMap.norm_coe_le_norm η
    ⟨t + (θ : ℝ), ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩⟩

/-- Taking the history segment at $t \in [0, a]$ is $1$-Lipschitz in the supremum norm. -/
theorem norm_baseHistorySeg_sub_le {r a : ℝ} {N : ℕ} (η₁ η₂ : BaseTrajectorySpace r a N) (t : ℝ)
    (ht : t ∈ Set.Icc 0 a) :
    ‖baseHistorySeg η₁ t ht - baseHistorySeg η₂ t ht‖ ≤ ‖η₁ - η₂‖ := by
  rw [← baseHistorySeg_sub]
  exact norm_baseHistorySeg_le (η₁ - η₂) t ht

/-- Continuity of $t \mapsto \eta_t$ on $[0, a]$ for $\eta \in C([-r, a], \mathbb{R}^N)$. -/
theorem continuous_baseHistorySeg {r a : ℝ} {N : ℕ} (η : BaseTrajectorySpace r a N) :
    Continuous (fun t : Set.Icc 0 a ↦ baseHistorySeg η t t.2) := by
  have h := continuous_trajHistorySeg (baseTrajectoryEquiv r a N η)
  let e : Set.Icc 0 a → Set.Icc (0 : ℝ) (0 + a) :=
    fun t ↦ ⟨(t : ℝ), ⟨t.2.1, by linarith [t.2.2]⟩⟩
  have he : Continuous e := continuous_subtype_val.subtype_mk _
  exact (h.comp he).congr fun _ ↦ ContinuousMap.ext fun _ ↦ rfl

/-! ### 2. Carathéodory Vector Fields -/

/-- A function $f : \mathbb{R} \times C([-r, 0], \mathbb{R}^N) \to \mathbb{R}^N$ satisfies the
**Carathéodory condition** on $D \subseteq \mathbb{R} \times C([-r, 0], \mathbb{R}^N)$ if:
1. $t \mapsto f(t, \varphi)$ is measurable on $\{t \mid (t, \varphi) \in D\}$ for every $\varphi$;
2. $\varphi \mapsto f(t, \varphi)$ is continuous on $\{\varphi \mid (t, \varphi) \in D\}$ for every
   $t$;
3. every $p \in D$ admits a neighborhood $V \in \mathcal{N}(p)$ and a Lebesgue integrable function
   $m : \mathbb{R} \to \mathbb{R}$ such that $\|f(q)\| \le m(q_1)$ for all $q \in V$. -/
def IsCaratheodoryOn {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N)) : Prop :=
  (∀ φ : HistorySpace r N, Measurable (fun t : {t : ℝ | (t, φ) ∈ D} ↦ f (t, φ))) ∧
  (∀ t : ℝ, ContinuousOn (fun φ : HistorySpace r N ↦ f (t, φ)) {φ | (t, φ) ∈ D}) ∧
  (∀ p ∈ D, ∃ V ∈ 𝓝 p, ∃ m : ℝ → ℝ, Integrable m volume ∧ ∀ q ∈ V, ‖f q‖ ≤ m q.1)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsCaratheodoryOn`. -/
theorem isCaratheodoryOn_def {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N)) :
    IsCaratheodoryOn f D =
      ((∀ φ : HistorySpace r N, Measurable (fun t : {t : ℝ | (t, φ) ∈ D} ↦ f (t, φ))) ∧
      (∀ t : ℝ, ContinuousOn (fun φ : HistorySpace r N ↦ f (t, φ)) {φ | (t, φ) ∈ D}) ∧
      (∀ p ∈ D, ∃ V ∈ 𝓝 p, ∃ m : ℝ → ℝ, Integrable m volume ∧ ∀ q ∈ V, ‖f q‖ ≤ m q.1)) := by rfl

@[simp, grind =]
theorem isCaratheodoryOn_iff {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N)) :
    IsCaratheodoryOn f D ↔
      (∀ φ : HistorySpace r N, Measurable (fun t : {t : ℝ | (t, φ) ∈ D} ↦ f (t, φ))) ∧
      (∀ t : ℝ, ContinuousOn (fun φ : HistorySpace r N ↦ f (t, φ)) {φ | (t, φ) ∈ D}) ∧
      (∀ p ∈ D, ∃ V ∈ 𝓝 p, ∃ m : ℝ → ℝ, Integrable m volume ∧ ∀ q ∈ V, ‖f q‖ ≤ m q.1) := by rfl

/-- Every jointly continuous vector field $f$ on an open set $D$ satisfies the Carathéodory
condition on $D$. -/
theorem IsCaratheodoryOn.of_continuousOn {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : ContinuousOn f D) :
    IsCaratheodoryOn f D := by
  refine ⟨fun φ ↦ ?_, fun t ↦ ?_, fun p hp ↦ ?_⟩
  · have hmap : Continuous (fun t : {t : ℝ | (t, φ) ∈ D} ↦ ((t : ℝ), φ)) :=
      continuous_subtype_val.prodMk continuous_const
    exact (hf.comp_continuous hmap fun t ↦ t.2).measurable
  · exact hf.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hφ ↦ hφ
  · have hcont_at : ContinuousAt f p := hf.continuousAt (hD.mem_nhds hp)
    have hnhds : f ⁻¹' Metric.ball (f p) 1 ∈ 𝓝 p :=
      hcont_at.preimage_mem_nhds (Metric.ball_mem_nhds (f p) one_pos)
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    refine ⟨Metric.ball p δ, Metric.ball_mem_nhds p hδ,
      (Set.Icc (p.1 - δ) (p.1 + δ)).indicator (fun _ ↦ ‖f p‖ + 1), ?_, fun q hq ↦ ?_⟩
    · exact (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator
        measurableSet_Icc
    · have hq_ball : dist q p < δ := Metric.mem_ball.mp hq
      have hd : |q.1 - p.1| < δ := by
        rw [← Real.dist_eq]
        rw [Prod.dist_eq] at hq_ball
        exact (le_max_left (dist q.1 p.1) (dist q.2 p.2)).trans_lt hq_ball
      have hq_time : q.1 ∈ Set.Icc (p.1 - δ) (p.1 + δ) :=
        ⟨by linarith [(abs_lt.mp hd).1], by linarith [(abs_lt.mp hd).2]⟩
      rw [Set.indicator_of_mem hq_time]
      have hfp : ‖f q - f p‖ < 1 := by
        have hmem_ball : f q ∈ Metric.ball (f p) 1 := hball hq
        rwa [Metric.mem_ball, dist_eq_norm] at hmem_ball
      linarith [norm_sub_norm_le (f q) (f p)]

/-- Measurability of $t \mapsto f(t, \gamma(t))$ under separate measurability in $t$ and continuity
in $\varphi$ on an open domain $D$. -/
theorem aestronglyMeasurable_comp_of_measurable_of_continuousOn {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D)
    (hmeas : ∀ φ : HistorySpace r N, Measurable (fun t : {t : ℝ | (t, φ) ∈ D} ↦ f (t, φ)))
    (hcont : ∀ t : ℝ, ContinuousOn (fun φ : HistorySpace r N ↦ f (t, φ)) {φ | (t, φ) ∈ D})
    {μ : Measure ℝ} {γ : ℝ → HistorySpace r N}
    (hγ : AEStronglyMeasurable γ μ) (hmem : ∀ᵐ t ∂μ, (t, γ t) ∈ D) :
    AEStronglyMeasurable (fun t ↦ f (t, γ t)) μ := by
  classical
  let g : ℝ → HistorySpace r N → EuclideanSpace ℝ (Fin N) := fun t ψ ↦
    ({τ : ℝ | (τ, ψ) ∈ D}).indicator (fun τ : ℝ ↦ f (τ, ψ)) t
  have hg_meas : ∀ ψ : HistorySpace r N, AEStronglyMeasurable (fun t ↦ g t ψ) μ := fun ψ ↦ by
    have hc : Continuous (fun τ : ℝ ↦ (τ, ψ)) := continuous_id.prodMk continuous_const
    have hS : MeasurableSet {τ : ℝ | (τ, ψ) ∈ D} := (hD.preimage hc).measurableSet
    exact (aestronglyMeasurable_indicator_iff hS).mpr
      (aemeasurable_restrict_of_measurable_subtype hS (hmeas ψ)).aestronglyMeasurable
  have hg_cont : ∀ᵐ t ∂μ, ContinuousAt (g t) (γ t) := by
    filter_upwards [hmem] with t ht
    have hc : Continuous (fun ψ : HistorySpace r N ↦ (t, ψ)) :=
      continuous_const.prodMk continuous_id
    have hU : IsOpen {ψ : HistorySpace r N | (t, ψ) ∈ D} := hD.preimage hc
    have hca : ContinuousAt (fun ψ ↦ f (t, ψ)) (γ t) :=
      (hcont t).continuousAt (hU.mem_nhds ht)
    refine hca.congr ?_
    filter_upwards [hU.mem_nhds ht] with ψ hψ
    have hmem_ψ : t ∈ {τ : ℝ | (τ, ψ) ∈ D} := hψ
    exact (Set.indicator_of_mem hmem_ψ (fun τ : ℝ ↦ f (τ, ψ))).symm
  refine (hγ.apply_of_forall_of_continuousAt hg_meas hg_cont).congr ?_
  filter_upwards [hmem] with t ht
  have hmem_t : t ∈ {τ : ℝ | (τ, γ t) ∈ D} := ht
  exact Set.indicator_of_mem hmem_t (fun τ : ℝ ↦ f (τ, γ t))

/-- Strong a.e.-measurability of $t \mapsto f(t, \gamma(t))$ for a Carathéodory vector field $f$ on
an open domain $D$. -/
theorem IsCaratheodoryOn.aestronglyMeasurable_comp {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hf : IsCaratheodoryOn f D) (hD : IsOpen D)
    {μ : Measure ℝ} {γ : ℝ → HistorySpace r N}
    (hγ : AEStronglyMeasurable γ μ) (hmem : ∀ᵐ t ∂μ, (t, γ t) ∈ D) :
    AEStronglyMeasurable (fun t ↦ f (t, γ t)) μ :=
  aestronglyMeasurable_comp_of_measurable_of_continuousOn hD hf.1 hf.2.1 hγ hmem

/-- Every compact subset $K \subseteq D$ admits an open neighborhood $U$ and a nonnegative
integrable majorant $m \in L^1(\mathbb{R})$ bounding $\|f(q)\| \le m(q_1)$ for all $q \in U$. -/
theorem IsCaratheodoryOn.exists_open_nhds_and_integrable_of_isCompact {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D K : Set (ℝ × HistorySpace r N)} (hf : IsCaratheodoryOn f D)
    (hK : IsCompact K) (hKD : K ⊆ D) :
    ∃ U : Set (ℝ × HistorySpace r N), IsOpen U ∧ K ⊆ U ∧
      ∃ m : ℝ → ℝ, Integrable m volume ∧ (∀ t, 0 ≤ m t) ∧ ∀ q ∈ U, ‖f q‖ ≤ m q.1 := by
  classical
  have hloc : ∀ p : K, ∃ U : Set (ℝ × HistorySpace r N), p.1 ∈ U ∧ IsOpen U ∧
      ∃ m : ℝ → ℝ, Integrable m volume ∧ ∀ q ∈ U, ‖f q‖ ≤ m q.1 := fun p ↦ by
    obtain ⟨V, hV, m, hm, hb⟩ := hf.2.2 p.1 (hKD p.2)
    obtain ⟨U, hUV, hUopen, hpU⟩ := _root_.mem_nhds_iff.mp hV
    exact ⟨U, hpU, hUopen, m, hm, fun q hq ↦ hb q (hUV hq)⟩
  choose U hpU hUopen m hm hb using hloc
  obtain ⟨F, hcov⟩ := hK.elim_finite_subcover U (fun p ↦ hUopen p) fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hpU ⟨x, hx⟩⟩
  refine ⟨⋃ p ∈ F, U p, isOpen_biUnion fun p _ ↦ hUopen p, hcov,
    fun t ↦ ∑ p ∈ F, |m p t|,
    integrable_finsetSum F fun p _ ↦ (hm p).norm,
    fun t ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _, fun q hq ↦ ?_⟩
  obtain ⟨p, hpF, hqU⟩ := Set.mem_iUnion₂.mp hq
  exact (hb p q hqU).trans ((le_abs_self (m p q.1)).trans
    (Finset.single_le_sum (fun i _ ↦ abs_nonneg (m i q.1)) hpF))

/-- Composition integrability: if $f$ satisfies the Carathéodory condition on an open set $D$ and
$\gamma : \mathbb{R} \to C([-r, 0], \mathbb{R}^N)$ is continuous on $[a, b]$ with
$(t, \gamma(t)) \in D$ for all $t \in [a, b]$, then $t \mapsto f(t, \gamma(t))$ is Bochner
integrable on $[a, b]$. -/
theorem IsCaratheodoryOn.integrableOn_comp {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hf : IsCaratheodoryOn f D) (hD : IsOpen D)
    {a b : ℝ} {γ : ℝ → HistorySpace r N} (hγ : ContinuousOn γ (Set.Icc a b))
    (hmem : ∀ t ∈ Set.Icc a b, (t, γ t) ∈ D) :
    IntegrableOn (fun t ↦ f (t, γ t)) (Set.Icc a b) volume := by
  have hK : IsCompact ((fun t ↦ (t, γ t)) '' Set.Icc a b) :=
    isCompact_Icc.image_of_continuousOn (continuousOn_id.prodMk hγ)
  have hKD : ((fun t ↦ (t, γ t)) '' Set.Icc a b) ⊆ D := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmem t ht
  obtain ⟨U, -, hKU, m, hm, -, hb⟩ := hf.exists_open_nhds_and_integrable_of_isCompact hK hKD
  have haesm : AEStronglyMeasurable (fun t ↦ f (t, γ t)) (volume.restrict (Set.Icc a b)) :=
    hf.aestronglyMeasurable_comp hD (hγ.aestronglyMeasurable measurableSet_Icc)
      ((ae_restrict_mem measurableSet_Icc).mono hmem)
  refine hm.integrableOn.mono' haesm ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact hb (t, γ t) (hKU ⟨t, ht, rfl⟩)

/-! ### 3. Constant Extension, Zero-Initial Balls, and Hale's Integral Operator -/

/-- Constant extension $\widetilde{\varphi} \in C([\sigma - r, \sigma + a], \mathbb{R}^N)$ of
$\varphi \in C([-r, 0], \mathbb{R}^N)$ defined by $\widetilde{\varphi}(u) = \varphi(\min(0, u -
\sigma))$. -/
def tildeExt (σ a : ℝ) {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) :
    TrajectorySpace σ r a N :=
  ⟨fun u ↦ φ ⟨min 0 ((u : ℝ) - σ), ⟨le_min (neg_nonpos.mpr hr) (by linarith [u.2.1]),
      min_le_left _ _⟩⟩,
    φ.continuous.comp
      ((continuous_const.min (continuous_subtype_val.sub continuous_const)).subtype_mk _)⟩

/-- Definitional unfolding of `Papers.arxiv_1703_10014.tildeExt`. -/
theorem tildeExt_def (σ a : ℝ) {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) :
    tildeExt σ a hr φ =
      ⟨fun u ↦ φ ⟨min 0 ((u : ℝ) - σ), ⟨le_min (neg_nonpos.mpr hr) (by linarith [u.2.1]),
          min_le_left _ _⟩⟩,
        φ.continuous.comp
          ((continuous_const.min (continuous_subtype_val.sub continuous_const)).subtype_mk _)⟩ := by
  rfl

@[simp, grind =]
theorem tildeExt_apply (σ a : ℝ) {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (u : Set.Icc (σ - r) (σ + a)) :
    tildeExt σ a hr φ u =
      φ ⟨min 0 ((u : ℝ) - σ), ⟨le_min (neg_nonpos.mpr hr) (by linarith [u.2.1]),
        min_le_left _ _⟩⟩ := by rfl

/-- On $[\sigma - r, \sigma]$, $\widetilde{\varphi}(u) = \varphi(u - \sigma)$. -/
theorem tildeExt_apply_of_le (σ a : ℝ) {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    {u : Set.Icc (σ - r) (σ + a)} (hu : (u : ℝ) ≤ σ) :
    tildeExt σ a hr φ u =
      φ ⟨(u : ℝ) - σ, ⟨by linarith [u.2.1], by linarith⟩⟩ := by
  rw [tildeExt_apply]
  congr 1
  ext
  exact min_eq_right (sub_nonpos.mpr hu)

/-- On $[\sigma, \sigma + a]$, $\widetilde{\varphi}(u) = \varphi(0)$. -/
theorem tildeExt_apply_of_ge (σ a : ℝ) {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    {u : Set.Icc (σ - r) (σ + a)} (hu : σ ≤ (u : ℝ)) :
    tildeExt σ a hr φ u = φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ := by
  rw [tildeExt_apply]
  congr 1
  ext
  exact min_eq_left (sub_nonneg.mpr hu)

/-- The initial history segment $\widetilde{\varphi}_\sigma$ equals $\varphi$. -/
@[simp]
theorem trajHistorySeg_tildeExt_sigma (σ : ℝ) {r a : ℝ} {N : ℕ} (hr : 0 ≤ r)
    (hσ : σ ∈ Set.Icc σ (σ + a)) (φ : HistorySpace r N) :
    trajHistorySeg (tildeExt σ a hr φ) σ hσ = φ := by
  refine ContinuousMap.ext fun θ ↦ ?_
  rw [trajHistorySeg_apply, tildeExt_apply_of_le σ a hr φ (by linarith [θ.2.2])]
  congr 1
  ext
  exact add_sub_cancel_left σ (θ : ℝ)

/-- Starting-point-independent history segment $\widetilde{\varphi}_{\sigma + s} \in
C([-r, 0], \mathbb{R}^N)$ evaluated by clamping $s + \theta$ to $[-r, 0]$. -/
def tildeHistorySeg {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) (s : ℝ) :
    HistorySpace r N :=
  ⟨fun θ ↦ φ ⟨max (-r) (min 0 (s + (θ : ℝ))),
      ⟨le_max_left _ _, max_le (neg_nonpos.mpr hr) (min_le_left _ _)⟩⟩,
    φ.continuous.comp ((continuous_const.max
      (continuous_const.min (continuous_const.add continuous_subtype_val))).subtype_mk _)⟩

/-- Definitional unfolding of `Papers.arxiv_1703_10014.tildeHistorySeg`. -/
theorem tildeHistorySeg_def {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) (s : ℝ) :
    tildeHistorySeg hr φ s =
      ⟨fun θ ↦ φ ⟨max (-r) (min 0 (s + (θ : ℝ))),
          ⟨le_max_left _ _, max_le (neg_nonpos.mpr hr) (min_le_left _ _)⟩⟩,
        φ.continuous.comp ((continuous_const.max
          (continuous_const.min (continuous_const.add continuous_subtype_val))).subtype_mk _)⟩ := by
  rfl

@[simp, grind =]
theorem tildeHistorySeg_apply {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) (s : ℝ)
    (θ : Set.Icc (-r) 0) :
    tildeHistorySeg hr φ s θ =
      φ ⟨max (-r) (min 0 (s + (θ : ℝ))),
        ⟨le_max_left _ _, max_le (neg_nonpos.mpr hr) (min_le_left _ _)⟩⟩ := by rfl

/-- For $s \ge 0$, `tildeHistorySeg hr φ s θ` simplifies to $\varphi(\min(0, s + \theta))$. -/
theorem tildeHistorySeg_apply_of_nonneg {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    {s : ℝ} (hs : 0 ≤ s) (θ : Set.Icc (-r) 0) :
    tildeHistorySeg hr φ s θ =
      φ ⟨min 0 (s + (θ : ℝ)),
        ⟨le_min (neg_nonpos.mpr hr) (by linarith [θ.2.1]), min_le_left _ _⟩⟩ := by
  rw [tildeHistorySeg_apply]
  congr 1
  ext
  exact max_eq_right (le_min (neg_nonpos.mpr hr) (by linarith [θ.2.1]))

@[simp, grind =]
theorem tildeHistorySeg_zero {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) :
    tildeHistorySeg hr φ 0 = φ := by
  refine ContinuousMap.ext fun θ ↦ ?_
  rw [tildeHistorySeg_apply_of_nonneg hr φ le_rfl]
  congr 1
  ext
  simpa only [zero_add] using min_eq_right θ.2.2

/-- For $s \in [0, a]$, the trajectory segment $(\widetilde{\varphi})_{\sigma + s}$ equals
`tildeHistorySeg hr φ s`, independent of $\sigma$. -/
@[simp, grind =]
theorem trajHistorySeg_tildeExt {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 a) (hσs : σ + s ∈ Set.Icc σ (σ + a)) :
    trajHistorySeg (tildeExt σ a hr φ) (σ + s) hσs =
      tildeHistorySeg hr φ s := by
  refine ContinuousMap.ext fun θ ↦ ?_
  rw [trajHistorySeg_apply, tildeExt_apply, tildeHistorySeg_apply_of_nonneg hr φ hs.1]
  congr 1
  ext
  ring_nf

@[simp, grind =]
theorem tildeHistorySeg_add {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ₁ φ₂ : HistorySpace r N) (s : ℝ) :
    tildeHistorySeg hr (φ₁ + φ₂) s = tildeHistorySeg hr φ₁ s + tildeHistorySeg hr φ₂ s :=
  ContinuousMap.ext fun _ ↦ rfl

@[simp, grind =]
theorem tildeHistorySeg_sub {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ₁ φ₂ : HistorySpace r N) (s : ℝ) :
    tildeHistorySeg hr (φ₁ - φ₂) s = tildeHistorySeg hr φ₁ s - tildeHistorySeg hr φ₂ s :=
  ContinuousMap.ext fun _ ↦ rfl

/-- Supremum-norm contraction of `tildeHistorySeg`. -/
theorem norm_tildeHistorySeg_le {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N) (s : ℝ) :
    ‖tildeHistorySeg hr φ s‖ ≤ ‖φ‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg φ)).mpr fun θ ↦ ?_
  rw [tildeHistorySeg_apply]
  exact ContinuousMap.norm_coe_le_norm φ _

/-- `tildeHistorySeg` is $1$-Lipschitz in $\varphi$ uniformly in $s \in \mathbb{R}$. -/
theorem norm_tildeHistorySeg_sub_le {r : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ₁ φ₂ : HistorySpace r N)
    (s : ℝ) :
    ‖tildeHistorySeg hr φ₁ s - tildeHistorySeg hr φ₂ s‖ ≤ ‖φ₁ - φ₂‖ := by
  rw [← tildeHistorySeg_sub]
  exact norm_tildeHistorySeg_le hr (φ₁ - φ₂) s

private lemma abs_clamp_sub_le (r x y : ℝ) :
    |max (-r) (min 0 x) - max (-r) (min 0 y)| ≤ |x - y| := by
  have hmin : |min 0 x - min 0 y| ≤ |x - y| := by
    rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy
    · simp [min_eq_left hx, min_eq_left hy]
    · rw [min_eq_left hx, min_eq_right hy, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]
      linarith
    · rw [min_eq_right hx, min_eq_left hy, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]
      linarith
    · simp [min_eq_right hx, min_eq_right hy]
  rcases le_total (-r) (min 0 x) with hx | hx <;> rcases le_total (-r) (min 0 y) with hy | hy
  · simpa only [max_eq_right hx, max_eq_right hy] using hmin
  · calc |max (-r) (min 0 x) - max (-r) (min 0 y)|
      _ = min 0 x - (-r) := by rw [max_eq_right hx, max_eq_left hy, abs_of_nonneg (by linarith)]
      _ ≤ min 0 x - min 0 y := by linarith
      _ ≤ |min 0 x - min 0 y| := le_abs_self _
      _ ≤ |x - y| := hmin
  · calc |max (-r) (min 0 x) - max (-r) (min 0 y)|
      _ = min 0 y - (-r) := by
          rw [max_eq_left hx, max_eq_right hy, abs_sub_comm, abs_of_nonneg (by linarith)]
      _ ≤ min 0 y - min 0 x := by linarith
      _ ≤ |min 0 x - min 0 y| := by rw [abs_sub_comm]; exact le_abs_self _
      _ ≤ |x - y| := hmin
  · simp [max_eq_left hx, max_eq_left hy]

/-- Joint continuity of $(s, \varphi) \mapsto \widetilde{\varphi}_{\sigma + s}$ on
$\mathbb{R} \times C([-r, 0], \mathbb{R}^N)$. -/
theorem continuous_tildeHistorySeg {r : ℝ} {N : ℕ} (hr : 0 ≤ r) :
    Continuous (fun p : ℝ × HistorySpace r N ↦ tildeHistorySeg hr p.2 p.1) := by
  rw [Metric.continuous_iff]
  rintro ⟨s₀, φ₀⟩ ε hε
  have huc := CompactSpace.uniformContinuous_of_continuous φ₀.continuous
  obtain ⟨δ, hδ, huc_δ⟩ := Metric.uniformContinuous_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨min δ (ε / 2), lt_min hδ (half_pos hε), fun ⟨s, φ⟩ hdist ↦ ?_⟩
  have hds : |s - s₀| < δ := by
    rw [← Real.dist_eq]
    have h1 : dist (s, φ) (s₀, φ₀) < min δ (ε / 2) := hdist
    rw [Prod.dist_eq] at h1
    exact (le_max_left (dist s s₀) (dist φ φ₀)).trans_lt (h1.trans_le (min_le_left _ _))
  have hdφ : ‖φ - φ₀‖ < ε / 2 := by
    rw [← dist_eq_norm]
    have h1 : dist (s, φ) (s₀, φ₀) < min δ (ε / 2) := hdist
    rw [Prod.dist_eq] at h1
    exact (le_max_right (dist s s₀) (dist φ φ₀)).trans_lt (h1.trans_le (min_le_right _ _))
  rw [dist_eq_norm]
  calc ‖tildeHistorySeg hr φ s - tildeHistorySeg hr φ₀ s₀‖
    _ = ‖(tildeHistorySeg hr φ s - tildeHistorySeg hr φ₀ s) +
          (tildeHistorySeg hr φ₀ s - tildeHistorySeg hr φ₀ s₀)‖ := by abel_nf
    _ ≤ ‖tildeHistorySeg hr φ s - tildeHistorySeg hr φ₀ s‖ +
          ‖tildeHistorySeg hr φ₀ s - tildeHistorySeg hr φ₀ s₀‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := by
        refine add_lt_add ((norm_tildeHistorySeg_sub_le hr φ φ₀ s).trans_lt hdφ) ?_
        rw [← dist_eq_norm, ContinuousMap.dist_lt_iff (half_pos hε)]
        intro θ
        apply huc_δ
        rw [Subtype.dist_eq, Real.dist_eq]
        exact (abs_clamp_sub_le r (s + (θ : ℝ)) (s₀ + (θ : ℝ))).trans_lt
          (by simpa only [add_sub_add_right_eq_sub] using hds)
    _ = ε := add_halves ε

/-- Hale's closed zero-initial ball $A(a, \beta) = \{\eta \in C([-r, a], \mathbb{R}^N) \mid
\eta|_{[-r, 0]} = 0 \text{ and } \|\eta\| \le \beta\}$. -/
def zeroInitBall (r a β : ℝ) (N : ℕ) : Set (BaseTrajectorySpace r a N) :=
  {η | (∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0) ∧ ‖η‖ ≤ β}

/-- Definitional unfolding of `Papers.arxiv_1703_10014.zeroInitBall`. -/
theorem zeroInitBall_def (r a β : ℝ) (N : ℕ) :
    zeroInitBall r a β N =
      {η : BaseTrajectorySpace r a N |
        (∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0) ∧ ‖η‖ ≤ β} := by rfl

@[simp, grind =]
theorem mem_zeroInitBall_iff {r a β : ℝ} {N : ℕ} {η : BaseTrajectorySpace r a N} :
    η ∈ zeroInitBall r a β N ↔
      (∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0) ∧ ‖η‖ ≤ β := by rfl

/-- The strict zero-initial ball $\{\eta \in C([-r, a], \mathbb{R}^N) \mid \eta|_{[-r, 0]} = 0
\text{ and } \|\eta\| < \beta\}$. -/
def strictZeroInitBall (r a β : ℝ) (N : ℕ) : Set (BaseTrajectorySpace r a N) :=
  {η | (∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0) ∧ ‖η‖ < β}

/-- Definitional unfolding of `Papers.arxiv_1703_10014.strictZeroInitBall`. -/
theorem strictZeroInitBall_def (r a β : ℝ) (N : ℕ) :
    strictZeroInitBall r a β N =
      {η : BaseTrajectorySpace r a N |
        (∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0) ∧ ‖η‖ < β} := by rfl

@[simp, grind =]
theorem mem_strictZeroInitBall_iff {r a β : ℝ} {N : ℕ} {η : BaseTrajectorySpace r a N} :
    η ∈ strictZeroInitBall r a β N ↔
      (∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0) ∧ ‖η‖ < β := by rfl

/-- Every element of `strictZeroInitBall` belongs to `zeroInitBall`. -/
theorem strictZeroInitBall_subset_zeroInitBall (r a β : ℝ) (N : ℕ) :
    strictZeroInitBall r a β N ⊆ zeroInitBall r a β N :=
  fun _ h ↦ ⟨h.1, h.2.le⟩

/-- Monotonicity of `zeroInitBall` in the radius $\beta$. -/
theorem zeroInitBall_mono {r a β₁ β₂ : ℝ} {N : ℕ} (hβ : β₁ ≤ β₂) :
    zeroInitBall r a β₁ N ⊆ zeroInitBall r a β₂ N :=
  fun _ h ↦ ⟨h.1, h.2.trans hβ⟩

/-- Vanishing on $[-r, 0]$ is equivalent to $\eta_0 = 0$ when $a \ge 0$. -/
@[simp]
theorem baseHistorySeg_zero_eq_zero_iff {r a : ℝ} {N : ℕ} (ha : 0 ≤ a)
    (η : BaseTrajectorySpace r a N) :
    baseHistorySeg η 0 (Set.left_mem_Icc.mpr ha) = 0 ↔
      ∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0 := by
  constructor
  · intro h t ht
    have hθ : (t : ℝ) ∈ Set.Icc (-r) 0 := ⟨t.2.1, ht⟩
    have happ := DFunLike.congr_fun h ⟨(t : ℝ), hθ⟩
    rw [baseHistorySeg_apply, ContinuousMap.zero_apply] at happ
    simpa only [zero_add] using happ
  · intro h
    refine ContinuousMap.ext fun θ ↦ ?_
    rw [baseHistorySeg_apply, ContinuousMap.zero_apply]
    exact h ⟨0 + (θ : ℝ), ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩⟩ (by linarith [θ.2.2])

/-- For $\eta \in A(a, \beta)$ and $a \ge 0$, the initial history segment $\eta_0$ vanishes. -/
theorem baseHistorySeg_zero_of_mem_zeroInitBall {r a β : ℝ} {N : ℕ}
    {η : BaseTrajectorySpace r a N} (hη : η ∈ zeroInitBall r a β N) (ha : 0 ≤ a) :
    baseHistorySeg η 0 (Set.left_mem_Icc.mpr ha) = 0 :=
  (baseHistorySeg_zero_eq_zero_iff ha η).mpr hη.1

/-- `zeroInitBall r a β N` is closed in $C([-r, a], \mathbb{R}^N)$. -/
theorem isClosed_zeroInitBall (r a β : ℝ) (N : ℕ) :
    IsClosed (zeroInitBall r a β N) := by
  have h1 : IsClosed {η : BaseTrajectorySpace r a N |
      ∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0} := by
    have heq : {η : BaseTrajectorySpace r a N |
        ∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0} =
        ⋂ (t : Set.Icc (-r) a) (_ : (t : ℝ) ≤ 0),
          {η : BaseTrajectorySpace r a N | η t = 0} := by
      ext η; simp
    rw [heq]
    exact isClosed_iInter fun t ↦ isClosed_iInter fun _ ↦
      isClosed_eq (continuous_eval_const t) continuous_const
  have h2 : IsClosed {η : BaseTrajectorySpace r a N | ‖η‖ ≤ β} :=
    isClosed_le continuous_norm continuous_const
  exact h1.inter h2

/-- `zeroInitBall r a β N` is convex in $C([-r, a], \mathbb{R}^N)$. -/
theorem convex_zeroInitBall (r a β : ℝ) (N : ℕ) :
    Convex ℝ (zeroInitBall r a β N) := by
  intro η₁ hη₁ η₂ hη₂ c₁ c₂ hc₁ hc₂ hsum
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · simp [hη₁.1 t ht, hη₂.1 t ht]
  · calc ‖c₁ • η₁ + c₂ • η₂‖
      _ ≤ ‖c₁ • η₁‖ + ‖c₂ • η₂‖ := norm_add_le _ _
      _ = c₁ * ‖η₁‖ + c₂ * ‖η₂‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg hc₁, Real.norm_of_nonneg hc₂]
      _ ≤ c₁ * β + c₂ * β := add_le_add (mul_le_mul_of_nonneg_left hη₁.2 hc₁)
          (mul_le_mul_of_nonneg_left hη₂.2 hc₂)
      _ = (c₁ + c₂) * β := (add_mul c₁ c₂ β).symm
      _ = β := by rw [hsum, one_mul]

/-- `zeroInitBall r a β N` is bounded in $C([-r, a], \mathbb{R}^N)$. -/
theorem isBounded_zeroInitBall (r a β : ℝ) (N : ℕ) :
    Bornology.IsBounded (zeroInitBall r a β N) :=
  Metric.isBounded_closedBall.subset fun _ h ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]; exact h.2

/-- The zero trajectory lies in `zeroInitBall r a β N` whenever $\beta \ge 0$. -/
theorem zero_mem_zeroInitBall {r a β : ℝ} {N : ℕ} (hβ : 0 ≤ β) :
    (0 : BaseTrajectorySpace r a N) ∈ zeroInitBall r a β N :=
  ⟨fun _ _ ↦ rfl, by simpa only [norm_zero] using hβ⟩

/-- For $r \ge 0$, $a > 0$, $\beta > 0$, $N > 0$, the strict ball `strictZeroInitBall r a β N` is
not closed in $C([-r, a], \mathbb{R}^N)$. -/
theorem not_isClosed_strictZeroInitBall {r a β : ℝ} {N : ℕ}
    (hr : 0 ≤ r) (ha : 0 < a) (hβ : 0 < β) (hN : 0 < N) :
    ¬ IsClosed (strictZeroInitBall r a β N) := by
  intro hclosed
  let v₀ : EuclideanSpace ℝ (Fin N) := (WithLp.equiv 2 (Fin N → ℝ)).symm (fun _ ↦ 1)
  have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by
    have : (WithLp.equiv 2 (Fin N → ℝ)) v₀ ⟨0, hN⟩ = 0 := by rw [h0]; rfl
    exact one_ne_zero this
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let u₀ : EuclideanSpace ℝ (Fin N) := (β / ‖v₀‖) • v₀
  have hu₀_norm : ‖u₀‖ = β := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hβ.le hv₀_pos.le),
      div_mul_cancel₀ β hv₀_pos.ne']
  let η₀ : BaseTrajectorySpace r a N :=
    ⟨fun t ↦ (max 0 (t : ℝ) / a) • u₀,
      ((continuous_const.max continuous_subtype_val).div_const a).smul continuous_const⟩
  have hη₀_zero : ∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η₀ t = 0 := fun t ht ↦ by
    change (max 0 (t : ℝ) / a) • u₀ = 0
    rw [max_eq_left ht, zero_div, zero_smul]
  have hη₀_norm : ‖η₀‖ = β := by
    refine le_antisymm ?_ ?_
    · refine (ContinuousMap.norm_le _ hβ.le).mpr fun t ↦ ?_
      change ‖(max 0 (t : ℝ) / a) • u₀‖ ≤ β
      have h1 : 0 ≤ max 0 (t : ℝ) / a := div_nonneg (le_max_left _ _) ha.le
      have h2 : max 0 (t : ℝ) / a ≤ 1 := (div_le_one ha).mpr (max_le ha.le t.2.2)
      rw [norm_smul, Real.norm_of_nonneg h1, hu₀_norm]
      nlinarith
    · have hta : a ∈ Set.Icc (-r) a := ⟨by linarith, le_rfl⟩
      have heval : ‖η₀ ⟨a, hta⟩‖ ≤ ‖η₀‖ := ContinuousMap.norm_coe_le_norm η₀ ⟨a, hta⟩
      have hval : η₀ ⟨a, hta⟩ = u₀ := by
        change (max 0 a / a) • u₀ = u₀
        rw [max_eq_right ha.le, div_self ha.ne', one_smul]
      rwa [hval, hu₀_norm] at heval
  have hmem_seq : ∀ n : ℕ, (((n : ℝ) / ((n : ℝ) + 1)) • η₀) ∈ strictZeroInitBall r a β N := by
    intro n
    have hnn : 0 ≤ (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hlt1 : (n : ℝ) / ((n : ℝ) + 1) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
    refine ⟨fun t ht ↦ by simp [hη₀_zero t ht], ?_⟩
    rw [norm_smul, Real.norm_of_nonneg hnn, hη₀_norm]
    nlinarith
  have htend : Tendsto (fun n : ℕ ↦ ((n : ℝ) / ((n : ℝ) + 1)) • η₀) atTop (𝓝 η₀) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (β / ε)
    refine ⟨M, fun n hn ↦ ?_⟩
    have hsub : ((n : ℝ) / ((n : ℝ) + 1)) • η₀ - η₀ = (-1 / ((n : ℝ) + 1)) • η₀ := by
      refine ContinuousMap.ext fun t ↦ ?_
      simp only [ContinuousMap.sub_apply, ContinuousMap.smul_apply]
      have hc : (n : ℝ) / ((n : ℝ) + 1) - 1 = -1 / ((n : ℝ) + 1) := by field_simp; ring
      rw [← hc, sub_smul, one_smul]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hη₀_norm,
      abs_div, abs_neg, abs_one, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
    have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hβ_lt : β < ε * (M : ℝ) := by
      have := (div_lt_iff₀ hε).mp hM
      linarith
    nlinarith
  have hη₀_mem : η₀ ∈ strictZeroInitBall r a β N :=
    hclosed.mem_of_tendsto htend (Eventually.of_forall hmem_seq)
  exact (lt_irrefl β) (hη₀_norm ▸ hη₀_mem.2)

/-- Clamped integrand
$s \mapsto f(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_{\mathrm{proj}_{[0, a]}(s)})$
underlying Hale's integral operator on $[-r, a]$. -/
def fdeIntegrand {r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N) (s : ℝ) :
    EuclideanSpace ℝ (Fin N) :=
  f (σ + s, tildeHistorySeg hr φ s +
    baseHistorySeg η (Set.projIcc 0 a ha s) (Set.projIcc 0 a ha s).2)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.fdeIntegrand`. -/
theorem fdeIntegrand_def {r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N) (s : ℝ) :
    fdeIntegrand hr ha f σ φ η s =
      f (σ + s, tildeHistorySeg hr φ s +
        baseHistorySeg η (Set.projIcc 0 a ha s) (Set.projIcc 0 a ha s).2) := by rfl

@[simp, grind =]
theorem fdeIntegrand_of_mem_Icc {r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N)
    {s : ℝ} (hs : s ∈ Set.Icc 0 a) :
    fdeIntegrand hr ha f σ φ η s =
      f (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) := by
  rw [fdeIntegrand_def]
  have hp : (Set.projIcc 0 a ha s : ℝ) = s := congrArg Subtype.val (Set.projIcc_of_mem ha hs)
  congr 2
  refine ContinuousMap.ext fun θ ↦ ?_
  simp only [ContinuousMap.add_apply, baseHistorySeg_apply, hp]

/-- Hale's integral operator $T : C([-r, a], \mathbb{R}^N) \to C([-r, a], \mathbb{R}^N)$
associated to problem $(P)$, equal to $0$ on $[-r, 0]$ and
$\int_0^t f(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s)\,ds$ on $[0, a]$ when
`fdeIntegrand` is integrable on $[0, a]$ (and $0$ otherwise). -/
def fdeOperator {r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N) :
    BaseTrajectorySpace r a N := by
  classical
  exact if hg : IntegrableOn (fdeIntegrand hr ha f σ φ η) (Set.Icc 0 a) volume then
    ⟨fun t ↦ ∫ s in (0 : ℝ)..(Set.projIcc 0 a ha (t : ℝ) : ℝ), fdeIntegrand hr ha f σ φ η s, by
      have hg_i : IntervalIntegrable (fdeIntegrand hr ha f σ φ η) volume 0 a :=
        (intervalIntegrable_iff_integrableOn_Icc_of_le ha).mpr hg
      have hprim : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u, fdeIntegrand hr ha f σ φ η s)
          (Set.uIcc 0 a) :=
        (hg_i.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      exact hprim.comp_continuous (continuous_subtype_val.comp
        (continuous_projIcc.comp continuous_subtype_val)) fun t ↦ by
          rw [Set.uIcc_of_le ha]
          exact (Set.projIcc 0 a ha (t : ℝ)).2⟩
  else 0

/-- On $[-r, 0]$, `fdeOperator` vanishes unconditionally. -/
@[simp, grind =]
theorem fdeOperator_apply_nonpos {r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N)
    (t : Set.Icc (-r) a) (ht : (t : ℝ) ≤ 0) :
    fdeOperator hr ha f σ φ η t = 0 := by
  classical
  dsimp only [fdeOperator]
  split_ifs with hg
  · change ∫ s in (0 : ℝ)..(Set.projIcc 0 a ha (t : ℝ) : ℝ), fdeIntegrand hr ha f σ φ η s = 0
    rw [Set.projIcc_of_le_left ha ht, intervalIntegral.integral_same]
  · rfl

/-- On $[0, a]$, when `fdeIntegrand` is integrable on $[0, a]$, `fdeOperator` evaluates to the
Bochner interval integral
$\int_0^t f(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s)\,ds$. -/
theorem fdeOperator_apply_nonneg_of_integrableOn {r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N)
    (hg : IntegrableOn (fdeIntegrand hr ha f σ φ η) (Set.Icc 0 a) volume)
    (t : Set.Icc (-r) a) (ht : 0 ≤ (t : ℝ)) :
    fdeOperator hr ha f σ φ η t =
      ∫ s in (0 : ℝ)..(t : ℝ), fdeIntegrand hr ha f σ φ η s := by
  classical
  dsimp only [fdeOperator]
  rw [dite_eq_left_of_eq_true (eq_true hg)]
  change ∫ s in (0 : ℝ)..(Set.projIcc 0 a ha (t : ℝ) : ℝ), fdeIntegrand hr ha f σ φ η s = _
  rw [Set.projIcc_of_mem ha ⟨ht, t.2.2⟩]

/-- Integrability of `fdeIntegrand` on $[0, a]$ for any Carathéodory vector field $f$ on an open
set $D$ when $(\sigma + s, \widetilde{\varphi}_{\sigma + s} + \eta_s) \in D$ on $[0, a]$. -/
theorem IsCaratheodoryOn.integrableOn_fdeIntegrand {r a : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hf : IsCaratheodoryOn f D) (hD : IsOpen D)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N)
    (hmem : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D) :
    IntegrableOn (fdeIntegrand hr ha f σ φ η) (Set.Icc 0 a) volume := by
  let γ (u : ℝ) : HistorySpace r N :=
    tildeHistorySeg hr φ (u - σ) +
      baseHistorySeg η (Set.projIcc 0 a ha (u - σ)) (Set.projIcc 0 a ha (u - σ)).2
  have hγ : Continuous γ :=
    ((continuous_tildeHistorySeg hr).comp ((continuous_id.sub continuous_const).prodMk
      continuous_const)).add
      ((continuous_baseHistorySeg η).comp (continuous_projIcc.comp
        (continuous_id.sub continuous_const)))
  have hγ_mem : ∀ u ∈ Set.Icc σ (σ + a), (u, γ u) ∈ D := fun u hu ↦ by
    have hs : u - σ ∈ Set.Icc 0 a := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hp : Set.projIcc 0 a ha (u - σ) = ⟨u - σ, hs⟩ := Set.projIcc_of_mem ha hs
    have hseg : γ u = tildeHistorySeg hr φ (u - σ) + baseHistorySeg η (u - σ) hs := by
      dsimp only [γ]; rw [hp]
    rw [hseg]
    simpa only [add_sub_cancel] using hmem (u - σ) hs
  have hint_u := hf.integrableOn_comp hD hγ.continuousOn hγ_mem
  have hmp : MeasurePreserving (fun s : ℝ ↦ σ + s)
      (volume.restrict (Set.Icc 0 a)) (volume.restrict (Set.Icc σ (σ + a))) := by
    have hpre : (fun s : ℝ ↦ σ + s) ⁻¹' Set.Icc σ (σ + a) = Set.Icc 0 a := by
      ext s; simp only [Set.mem_preimage, Set.mem_Icc]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simpa only [hpre] using
      (measurePreserving_add_left (volume : Measure ℝ) σ).restrict_preimage
        (s := Set.Icc σ (σ + a)) measurableSet_Icc
  refine (hmp.integrable_comp_of_integrable hint_u).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s _
  dsimp only [Function.comp_apply, γ, fdeIntegrand]
  simp only [add_sub_cancel_left]

/-- Evaluation of `fdeOperator` on $[0, a]$ for a Carathéodory vector field $f$ on an open
set $D$. -/
theorem fdeOperator_apply_nonneg_of_isCaratheodoryOn {r a : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hf : IsCaratheodoryOn f D) (hD : IsOpen D)
    (hr : 0 ≤ r) (ha : 0 ≤ a) (σ : ℝ) (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N)
    (hmem : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D)
    (t : Set.Icc (-r) a) (ht : 0 ≤ (t : ℝ)) :
    fdeOperator hr ha f σ φ η t =
      ∫ s in (0 : ℝ)..(t : ℝ), fdeIntegrand hr ha f σ φ η s :=
  fdeOperator_apply_nonneg_of_integrableOn hr ha f σ φ η
    (hf.integrableOn_fdeIntegrand hD hr ha σ φ η hmem) t ht


end Papers.arxiv_1703_10014
