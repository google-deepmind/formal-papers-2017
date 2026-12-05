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

public import Papers.arxiv_1703_10014.RetardedSetup

import PaperLib.Analysis.ODE.Caratheodory
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Retarded Functional Differential Equations: Solutions, Pasting, and Operator Correspondence

Carathéodory solution predicates for retarded functional differential equations in $\mathbb{R}^N$,
integral characterizations, perturbation coordinates around the constant extension
$\widetilde{\varphi}$, the bijection and derivative equivalence with zero-initial perturbations,
the fixed-point correspondence with Hale's integral operator, and restriction/pasting of solutions.

## Main declarations

* **Clamped trajectory extensions and solution predicates**:
  `Papers.arxiv_1703_10014.extendTraj`, `Papers.arxiv_1703_10014.extendBaseTraj`,
  `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveOn`,
  `Papers.arxiv_1703_10014.IsCaratheodoryFDESolOn`,
  `Papers.arxiv_1703_10014.isCaratheodoryFDESolCurveOn_extendTraj_iff`,
  `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveOn.congr`,
  `Papers.arxiv_1703_10014.isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral`,
  `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveOn.mono`,
  `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveOn.paste`.
* **Perturbation coordinates and operator fixed-point correspondence**:
  `Papers.arxiv_1703_10014.trajToPerturb`, `Papers.arxiv_1703_10014.perturbToTraj`,
  `Papers.arxiv_1703_10014.trajHistorySeg_perturbToTraj`,
  `Papers.arxiv_1703_10014.trajHistorySeg_sigma_eq_iff_exists_mem_zeroInitBall`,
  `Papers.arxiv_1703_10014.hasDerivAt_extendTraj_add_iff`,
  `Papers.arxiv_1703_10014.isCaratheodoryFDESolOn_iff_fdeOperator_eq`,
  `Papers.arxiv_1703_10014.isCaratheodoryFDESolOn_perturbToTraj_iff`.

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Section 1 (lines 40–47): retarded functional differential equation problem $(P)$.
  - Fact 3.1 (lines 148–157): bijection and derivative correspondence between $x \in C_{\sigma, r}$
    with $x_\sigma = \varphi$ and zero-initial perturbations $\eta \in A(a, \beta)$.
  - Fact 3.2 (lines 159–169): correspondence between Carathéodory solutions of $(P)$ and fixed
    points of $T$.

## Formalization Notes

* None beyond the zero-initial ball closedness note in `Papers.arxiv_1703_10014.zeroInitBall`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

/-- Constant-clamped extension of $x \in C([\sigma - r, \sigma + a], \mathbb{R}^N)$ to a continuous
curve $\mathbb{R} \to \mathbb{R}^N$ when $\sigma - r \le \sigma + a$. -/
def extendTraj {σ r a : ℝ} {N : ℕ} (hra : σ - r ≤ σ + a) (x : TrajectorySpace σ r a N)
    (u : ℝ) : EuclideanSpace ℝ (Fin N) :=
  x (Set.projIcc (σ - r) (σ + a) hra u)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.extendTraj`. -/
theorem extendTraj_def {σ r a : ℝ} {N : ℕ} (hra : σ - r ≤ σ + a) (x : TrajectorySpace σ r a N)
    (u : ℝ) :
    extendTraj hra x u = x (Set.projIcc (σ - r) (σ + a) hra u) := by rfl

@[simp, grind =]
theorem extendTraj_of_mem {σ r a : ℝ} {N : ℕ} (hra : σ - r ≤ σ + a) (x : TrajectorySpace σ r a N)
    {u : ℝ} (hu : u ∈ Set.Icc (σ - r) (σ + a)) :
    extendTraj hra x u = x ⟨u, hu⟩ := by
  rw [extendTraj_def, Set.projIcc_of_mem hra hu]

/-- Continuity of `extendTraj` on $\mathbb{R}$. -/
theorem continuous_extendTraj {σ r a : ℝ} {N : ℕ} (hra : σ - r ≤ σ + a)
    (x : TrajectorySpace σ r a N) :
    Continuous (extendTraj hra x) :=
  x.continuous.comp continuous_projIcc

/-- Clamped extension of $\eta \in C([-r, a], \mathbb{R}^N)$ to $\mathbb{R} \to \mathbb{R}^N$ when
$-r \le a$. -/
def extendBaseTraj {r a : ℝ} {N : ℕ} (hra : -r ≤ a) (η : BaseTrajectorySpace r a N)
    (t : ℝ) : EuclideanSpace ℝ (Fin N) :=
  η (Set.projIcc (-r) a hra t)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.extendBaseTraj`. -/
theorem extendBaseTraj_def {r a : ℝ} {N : ℕ} (hra : -r ≤ a) (η : BaseTrajectorySpace r a N)
    (t : ℝ) :
    extendBaseTraj hra η t = η (Set.projIcc (-r) a hra t) := by rfl

@[simp, grind =]
theorem extendBaseTraj_of_mem {r a : ℝ} {N : ℕ} (hra : -r ≤ a) (η : BaseTrajectorySpace r a N)
    {t : ℝ} (ht : t ∈ Set.Icc (-r) a) :
    extendBaseTraj hra η t = η ⟨t, ht⟩ := by
  rw [extendBaseTraj_def, Set.projIcc_of_mem hra ht]

/-- Continuity of `extendBaseTraj` on $\mathbb{R}$. -/
theorem continuous_extendBaseTraj {r a : ℝ} {N : ℕ} (hra : -r ≤ a)
    (η : BaseTrajectorySpace r a N) :
    Continuous (extendBaseTraj hra η) :=
  η.continuous.comp continuous_projIcc

/-- A curve $x : \mathbb{R} \to \mathbb{R}^N$ is a **Carathéodory solution** of problem $(P)$ on
$[\sigma - r, \sigma + a]$ if $x$ is continuous on $[\sigma - r, \sigma + a]$, absolutely
continuous on $[\sigma, \sigma + a]$, has initial segment $x_\sigma = \varphi$, satisfies
$(t, x_t) \in D$ for all $t \in [\sigma, \sigma + a]$, and satisfies $\dot{x}(t) = f(t, x_t)$ for
almost every $t \in [\sigma, \sigma + a)$. -/
def IsCaratheodoryFDESolCurveOn {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ a : ℝ) (φ : HistorySpace r N) (x : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  0 ≤ r ∧
  ∃ ha : 0 < a, ∃ hx : ContinuousOn x (Set.Icc (σ - r) (σ + a)),
    curveHistorySeg (r := r) x σ (hx.mono (Set.Icc_subset_Icc le_rfl (by linarith))) = φ ∧
    (∀ t : Set.Icc σ (σ + a),
      ((t : ℝ), curveHistorySeg (r := r) x t
        (hx.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D) ∧
    AbsolutelyContinuousOnInterval x σ (σ + a) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ico σ (σ + a)),
      ∃ ht : t ∈ Set.Icc σ (σ + a),
        HasDerivAt x (f (t, curveHistorySeg (r := r) x t
          (hx.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)))) t)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveOn`. -/
theorem isCaratheodoryFDESolCurveOn_def {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ a : ℝ) (φ : HistorySpace r N) (x : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsCaratheodoryFDESolCurveOn f D σ a φ x =
      (0 ≤ r ∧
      ∃ ha : 0 < a, ∃ hx : ContinuousOn x (Set.Icc (σ - r) (σ + a)),
        curveHistorySeg (r := r) x σ (hx.mono (Set.Icc_subset_Icc le_rfl (by linarith))) = φ ∧
        (∀ t : Set.Icc σ (σ + a),
          ((t : ℝ), curveHistorySeg (r := r) x t
            (hx.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D) ∧
        AbsolutelyContinuousOnInterval x σ (σ + a) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ico σ (σ + a)),
          ∃ ht : t ∈ Set.Icc σ (σ + a),
            HasDerivAt x (f (t, curveHistorySeg (r := r) x t
              (hx.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)))) t)) := by rfl

/-- Bundled Carathéodory solution predicate for
$x \in C([\sigma - r, \sigma + a], \mathbb{R}^N)$. -/
def IsCaratheodoryFDESolOn {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ a : ℝ) (φ : HistorySpace r N) (x : TrajectorySpace σ r a N) : Prop :=
  ∃ _ : 0 ≤ r, ∃ _ : 0 < a,
    trajHistorySeg x σ ⟨le_rfl, by linarith⟩ = φ ∧
    (∀ t : Set.Icc σ (σ + a), ((t : ℝ), trajHistorySeg x t t.2) ∈ D) ∧
    AbsolutelyContinuousOnInterval (extendTraj (by linarith) x) σ (σ + a) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ico σ (σ + a)),
      ∃ ht : t ∈ Set.Icc σ (σ + a),
        HasDerivAt (extendTraj (by linarith) x) (f (t, trajHistorySeg x t ht)) t)

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsCaratheodoryFDESolOn`. -/
theorem isCaratheodoryFDESolOn_def {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ a : ℝ) (φ : HistorySpace r N) (x : TrajectorySpace σ r a N) :
    IsCaratheodoryFDESolOn f D σ a φ x =
      (∃ _ : 0 ≤ r, ∃ _ : 0 < a,
        trajHistorySeg x σ ⟨le_rfl, by linarith⟩ = φ ∧
        (∀ t : Set.Icc σ (σ + a), ((t : ℝ), trajHistorySeg x t t.2) ∈ D) ∧
        AbsolutelyContinuousOnInterval (extendTraj (by linarith) x) σ (σ + a) ∧
        (∀ᵐ t ∂volume.restrict (Set.Ico σ (σ + a)),
          ∃ ht : t ∈ Set.Icc σ (σ + a),
            HasDerivAt (extendTraj (by linarith) x) (f (t, trajHistorySeg x t ht)) t)) := by rfl

/-- Equivalence between `IsCaratheodoryFDESolOn` on $x \in C_{\sigma, r}$ and
`IsCaratheodoryFDESolCurveOn` on `extendTraj`. -/
@[simp]
theorem isCaratheodoryFDESolCurveOn_extendTraj_iff {σ r a : ℝ} {N : ℕ} (hra : σ - r ≤ σ + a)
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)}
    {φ : HistorySpace r N} {x : TrajectorySpace σ r a N} :
    IsCaratheodoryFDESolCurveOn f D σ a φ (extendTraj hra x) ↔
      IsCaratheodoryFDESolOn f D σ a φ x := by
  have hseg : ∀ (t : ℝ) (ht : t ∈ Set.Icc σ (σ + a))
      (hx : ContinuousOn (extendTraj hra x) (Set.Icc (t - r) t)),
      curveHistorySeg (r := r) (extendTraj hra x) t hx = trajHistorySeg x t ht := by
    intro t ht hx
    refine ContinuousMap.ext fun θ ↦ ?_
    rw [curveHistorySeg_apply, trajHistorySeg_apply,
      extendTraj_of_mem hra x ⟨by linarith [ht.1, θ.2.1], by linarith [ht.2, θ.2.2]⟩]
  constructor
  · rintro ⟨hr, ha, hx, hinit, hD, hac, hderiv⟩
    refine ⟨hr, ha, ?_, fun t ↦ ?_, hac, ?_⟩
    · rwa [← hseg σ ⟨le_rfl, by linarith⟩ (hx.mono (Set.Icc_subset_Icc le_rfl (by linarith)))]
    · simpa only [← hseg t t.2 (hx.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))]
        using hD t
    · filter_upwards [hderiv] with t ⟨ht, hd⟩
      exact ⟨ht, by rwa [← hseg t ht (hx.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2))]⟩
  · rintro ⟨hr, ha, hinit, hD, hac, hderiv⟩
    have hx : ContinuousOn (extendTraj hra x) (Set.Icc (σ - r) (σ + a)) :=
      (continuous_extendTraj hra x).continuousOn
    refine ⟨hr, ha, hx, ?_, fun t ↦ ?_, hac, ?_⟩
    · rwa [hseg σ ⟨le_rfl, by linarith⟩ _]
    · simpa only [hseg t t.2 _] using hD t
    · filter_upwards [hderiv] with t ⟨ht, hd⟩
      exact ⟨ht, by rwa [hseg t ht _]⟩

/-- Congruence of `IsCaratheodoryFDESolCurveOn` under equality on $[\sigma - r, \sigma + a]$. -/
theorem IsCaratheodoryFDESolCurveOn.congr {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {σ a : ℝ} {φ : HistorySpace r N}
    {x y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveOn f D σ a φ x)
    (hxy : Set.EqOn x y (Set.Icc (σ - r) (σ + a))) :
    IsCaratheodoryFDESolCurveOn f D σ a φ y := by
  obtain ⟨hr, ha, hxc, hinit, hD, hac, hderiv⟩ := hx
  have hyc : ContinuousOn y (Set.Icc (σ - r) (σ + a)) := hxc.congr hxy.symm
  have hseg : ∀ (t : ℝ) (ht : t ∈ Set.Icc σ (σ + a)),
      curveHistorySeg (r := r) y t (hyc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)) =
        curveHistorySeg (r := r) x t (hxc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2)) :=
    fun t ht ↦ curveHistorySeg_congr _ _
      (hxy.symm.mono (Set.Icc_subset_Icc (by linarith [ht.1]) ht.2))
  refine ⟨hr, ha, hyc, ?_, fun t ↦ ?_, ?_, ?_⟩
  · rw [hseg σ ⟨le_rfl, by linarith⟩, hinit]
  · rw [hseg t t.2]; exact hD t
  · exact hac.congr fun t ht ↦ by
      rw [Set.uIcc_of_le (by linarith)] at ht
      exact hxy ⟨by linarith [ht.1], ht.2⟩
  · have hIoo : Set.Ioo σ (σ + a) =ᵐ[volume] Set.Ico σ (σ + a) := Ioo_ae_eq_Ico
    rw [← Measure.restrict_congr_set hIoo] at hderiv ⊢
    filter_upwards [hderiv, ae_restrict_mem measurableSet_Ioo] with t ⟨ht, hd⟩ ht_oo
    refine ⟨ht, ?_⟩
    rw [hseg t ht]
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds ht_oo.1 ht_oo.2] with u hu
    exact (hxy ⟨by linarith [hu.1], hu.2.le⟩).symm

/-- Integral characterization of `IsCaratheodoryFDESolCurveOn` for a Carathéodory vector field $f$
on an open domain $D$. -/
theorem isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {σ a : ℝ} {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)} :
    IsCaratheodoryFDESolCurveOn f D σ a φ x ↔
      0 ≤ r ∧
      ∃ ha : 0 < a, ∃ hx : ContinuousOn x (Set.Icc (σ - r) (σ + a)),
        curveHistorySeg (r := r) x σ (hx.mono (Set.Icc_subset_Icc le_rfl (by linarith))) = φ ∧
        (∀ t : Set.Icc σ (σ + a),
          ((t : ℝ), curveHistorySeg (r := r) x t
            (hx.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D) ∧
        ∀ t ∈ Set.Icc σ (σ + a),
          x t = x σ + ∫ s in σ..t,
            f (s, curveHistorySeg (r := r) x
              (Set.projIcc σ (σ + a) (by linarith) s)
              (hx.mono (Set.Icc_subset_Icc
                (by linarith [(Set.projIcc σ (σ + a) (by linarith) s).2.1])
                (Set.projIcc σ (σ + a) (by linarith) s).2.2))) := by
  constructor
  · rintro ⟨hr, ha, hx, hinit, hD_mem, hac, hderiv⟩
    have hle : σ ≤ σ + a := by linarith
    let γ (s : ℝ) : HistorySpace r N :=
      curveHistorySeg (r := r) x (Set.projIcc σ (σ + a) hle s)
        (hx.mono (Set.Icc_subset_Icc
          (by linarith [(Set.projIcc σ (σ + a) hle s).2.1])
          (Set.projIcc σ (σ + a) hle s).2.2))
    have hγ_cont : Continuous γ :=
      (continuous_snd.comp (continuous_prod_curveHistorySeg hx)).comp continuous_projIcc
    have hγ_mem : ∀ s ∈ Set.Icc σ (σ + a), (s, γ s) ∈ D := fun s hs ↦ by
      have hp : Set.projIcc σ (σ + a) hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
      have hseg : γ s = curveHistorySeg (r := r) x s
          (hx.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) := by
        dsimp only [γ]; congr 1; exact congrArg Subtype.val hp
      rw [hseg]; exact hD_mem ⟨s, hs⟩
    have hg_int : IntegrableOn (fun s ↦ f (s, γ s)) (Set.Icc σ (σ + a)) volume :=
      hf.integrableOn_comp hD hγ_cont.continuousOn hγ_mem
    have hderiv_Icc : ∀ᵐ s ∂volume.restrict (Set.Icc σ (σ + a)), HasDerivAt x (f (s, γ s)) s := by
      rw [← Measure.restrict_congr_set (Ico_ae_eq_Icc (a := σ) (b := σ + a))]
      filter_upwards [hderiv] with s ⟨hs, hd⟩
      have hp : Set.projIcc σ (σ + a) hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
      have hseg : γ s = curveHistorySeg (r := r) x s
          (hx.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) := by
        dsimp only [γ]; congr 1; exact congrArg Subtype.val hp
      rwa [hseg]
    have heq := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      hle hg_int).mp ⟨hac, hderiv_Icc⟩
    exact ⟨hr, ha, hx, hinit, hD_mem, heq⟩
  · rintro ⟨hr, ha, hx, hinit, hD_mem, heq⟩
    have hle : σ ≤ σ + a := by linarith
    let γ (s : ℝ) : HistorySpace r N :=
      curveHistorySeg (r := r) x (Set.projIcc σ (σ + a) hle s)
        (hx.mono (Set.Icc_subset_Icc
          (by linarith [(Set.projIcc σ (σ + a) hle s).2.1])
          (Set.projIcc σ (σ + a) hle s).2.2))
    have hγ_cont : Continuous γ :=
      (continuous_snd.comp (continuous_prod_curveHistorySeg hx)).comp continuous_projIcc
    have hγ_mem : ∀ s ∈ Set.Icc σ (σ + a), (s, γ s) ∈ D := fun s hs ↦ by
      have hp : Set.projIcc σ (σ + a) hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
      have hseg : γ s = curveHistorySeg (r := r) x s
          (hx.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) := by
        dsimp only [γ]; congr 1; exact congrArg Subtype.val hp
      rw [hseg]; exact hD_mem ⟨s, hs⟩
    have hg_int : IntegrableOn (fun s ↦ f (s, γ s)) (Set.Icc σ (σ + a)) volume :=
      hf.integrableOn_comp hD hγ_cont.continuousOn hγ_mem
    obtain ⟨hac, hderiv_Icc⟩ :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
        hle hg_int).mpr heq
    refine ⟨hr, ha, hx, hinit, hD_mem, hac, ?_⟩
    rw [Measure.restrict_congr_set (Ico_ae_eq_Icc (a := σ) (b := σ + a))]
    filter_upwards [hderiv_Icc, ae_restrict_mem measurableSet_Icc] with s hd hs
    have hp : Set.projIcc σ (σ + a) hle s = ⟨s, hs⟩ := Set.projIcc_of_mem hle hs
    have hseg : γ s = curveHistorySeg (r := r) x s
        (hx.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) := by
      dsimp only [γ]; congr 1; exact congrArg Subtype.val hp
    exact ⟨hs, hseg ▸ hd⟩

/-- Zero-initial perturbation $\eta(t) = x(\sigma + t) - \widetilde{\varphi}(\sigma + t)$ on
$[-r, a]$ extracted from $x \in C_{\sigma, r}$. -/
def trajToPerturb {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (x : TrajectorySpace σ r a N) : BaseTrajectorySpace r a N :=
  ⟨fun t ↦ x ⟨σ + (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ -
      tildeExt σ a hr φ ⟨σ + (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩,
    (x.continuous.comp ((continuous_const.add continuous_subtype_val).subtype_mk _)).sub
      ((tildeExt σ a hr φ).continuous.comp
        ((continuous_const.add continuous_subtype_val).subtype_mk _))⟩

@[simp, grind =]
theorem trajToPerturb_apply {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (x : TrajectorySpace σ r a N) (t : Set.Icc (-r) a) :
    trajToPerturb hr φ x t =
      x ⟨σ + (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ -
        tildeExt σ a hr φ ⟨σ + (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by rfl

/-- Trajectory $x(u) = \widetilde{\varphi}(u) + \eta(u - \sigma)$ on $[\sigma - r, \sigma + a]$
reconstructed from a perturbation $\eta \in C([-r, a], \mathbb{R}^N)$. -/
def perturbToTraj {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (η : BaseTrajectorySpace r a N) : TrajectorySpace σ r a N :=
  tildeExt σ a hr φ +
    ⟨fun u ↦ η ⟨(u : ℝ) - σ, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩,
      η.continuous.comp ((continuous_subtype_val.sub continuous_const).subtype_mk _)⟩

@[simp, grind =]
theorem perturbToTraj_apply {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (η : BaseTrajectorySpace r a N) (u : Set.Icc (σ - r) (σ + a)) :
    perturbToTraj hr φ η u =
      tildeExt σ a hr φ u + η ⟨(u : ℝ) - σ, ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩ := by rfl

@[simp, grind =]
theorem perturbToTraj_trajToPerturb {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (x : TrajectorySpace σ r a N) :
    perturbToTraj hr φ (trajToPerturb hr φ x) = x := by
  refine ContinuousMap.ext fun u ↦ ?_
  rw [perturbToTraj_apply, trajToPerturb_apply]
  have hu : (⟨σ + ((u : ℝ) - σ), ⟨by linarith [u.2.1], by linarith [u.2.2]⟩⟩ :
      Set.Icc (σ - r) (σ + a)) = u := by
    ext; exact add_sub_cancel σ (u : ℝ)
  rw [hu, add_sub_cancel]

@[simp, grind =]
theorem trajToPerturb_perturbToTraj {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (η : BaseTrajectorySpace r a N) :
    trajToPerturb (σ := σ) hr φ (perturbToTraj (σ := σ) hr φ η) = η := by
  refine ContinuousMap.ext fun t ↦ ?_
  rw [trajToPerturb_apply, perturbToTraj_apply, add_sub_cancel_left]
  congr 1
  ext
  exact add_sub_cancel_left σ (t : ℝ)

/-- History segment decomposition $(x)_{\sigma + t} = \widetilde{\varphi}_{\sigma + t} + \eta_t$
for $x = \text{perturbToTraj}\,\varphi\,\eta$ and $t \in [0, a]$. -/
@[simp, grind =]
theorem trajHistorySeg_perturbToTraj {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (φ : HistorySpace r N)
    (η : BaseTrajectorySpace r a N) {t : ℝ} (ht : t ∈ Set.Icc 0 a)
    (hσt : σ + t ∈ Set.Icc σ (σ + a)) :
    trajHistorySeg (perturbToTraj (σ := σ) hr φ η) (σ + t) hσt =
      tildeHistorySeg hr φ t + baseHistorySeg η t ht := by
  refine ContinuousMap.ext fun θ ↦ ?_
  rw [trajHistorySeg_apply, perturbToTraj_apply, ContinuousMap.add_apply,
    ← trajHistorySeg_apply (tildeExt σ a hr φ) (σ + t) hσt θ,
    trajHistorySeg_tildeExt hr φ ht hσt, baseHistorySeg_apply]
  congr 2
  ext
  ring

/-- Equivalence between $x_\sigma = \varphi$ in $C_{\sigma, r}$ ($a \ge 0$) and existence of a
unique perturbation $\eta$ in some zero-initial ball $A(a, \beta)$ ($\beta > 0$) satisfying
$x_{\sigma + t} = \widetilde{\varphi}_{\sigma + t} + \eta_t$ on $[0, a]$. -/
theorem trajHistorySeg_sigma_eq_iff_exists_mem_zeroInitBall
    {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 ≤ a)
    (φ : HistorySpace r N) (x : TrajectorySpace σ r a N) :
    trajHistorySeg x σ (Set.left_mem_Icc.mpr (by linarith)) = φ ↔
      ∃ β > 0, ∃! η : BaseTrajectorySpace r a N,
        η ∈ zeroInitBall r a β N ∧
        ∀ (t : ℝ) (ht : t ∈ Set.Icc 0 a),
          trajHistorySeg x (σ + t)
            (Set.mem_Icc.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) =
            tildeHistorySeg hr φ t + baseHistorySeg η t ht := by
  have hσ_mem : σ ∈ Set.Icc σ (σ + a) := Set.left_mem_Icc.mpr (by linarith)
  constructor
  · intro hxφ
    let η₀ := trajToPerturb hr φ x
    refine ⟨‖η₀‖ + 1, by positivity, η₀,
      ⟨mem_zeroInitBall_iff.mpr ⟨fun t ht ↦ ?_, by linarith⟩, fun t ht ↦ ?_⟩, ?_⟩
    · rw [trajToPerturb_apply, tildeExt_apply_of_le σ a hr φ (by linarith)]
      have hθ : (t : ℝ) ∈ Set.Icc (-r) 0 := ⟨t.2.1, ht⟩
      have happ := DFunLike.congr_fun hxφ ⟨(t : ℝ), hθ⟩
      rw [trajHistorySeg_apply x σ hσ_mem] at happ
      have hsub : (⟨σ + (t : ℝ) - σ, ⟨by linarith [t.2.1], by linarith⟩⟩ :
          Set.Icc (-r) 0) = ⟨(t : ℝ), hθ⟩ := by ext; ring
      rw [hsub, ← happ]
      exact sub_self _
    · conv_lhs => rw [← perturbToTraj_trajToPerturb hr φ x]
      exact trajHistorySeg_perturbToTraj hr φ η₀ ht _
    · rintro η ⟨hη_ball, hη_seg⟩
      refine ContinuousMap.ext fun t ↦ ?_
      rcases le_or_gt (t : ℝ) 0 with ht | ht
      · rw [(mem_zeroInitBall_iff.mp hη_ball).1 t ht]
        symm
        rw [trajToPerturb_apply, tildeExt_apply_of_le σ a hr φ (by linarith)]
        have hθ : (t : ℝ) ∈ Set.Icc (-r) 0 := ⟨t.2.1, ht⟩
        have happ := DFunLike.congr_fun hxφ ⟨(t : ℝ), hθ⟩
        rw [trajHistorySeg_apply x σ hσ_mem] at happ
        have hsub : (⟨σ + (t : ℝ) - σ, ⟨by linarith [t.2.1], by linarith⟩⟩ :
            Set.Icc (-r) 0) = ⟨(t : ℝ), hθ⟩ := by ext; ring
        rw [hsub, ← happ]
        exact sub_self _
      · have ht_Icc : (t : ℝ) ∈ Set.Icc 0 a := ⟨ht.le, t.2.2⟩
        have h0 : (0 : ℝ) ∈ Set.Icc (-r) 0 := ⟨neg_nonpos.mpr hr, le_rfl⟩
        have hσt_mem : σ + (t : ℝ) ∈ Set.Icc σ (σ + a) :=
          Set.mem_Icc.mpr ⟨by linarith [ht_Icc.1], by linarith [ht_Icc.2]⟩
        have heval := DFunLike.congr_fun (hη_seg (t : ℝ) ht_Icc) ⟨0, h0⟩
        rw [trajHistorySeg_apply x (σ + (t : ℝ)) hσt_mem, ContinuousMap.add_apply,
          tildeHistorySeg_apply_of_nonneg hr φ ht.le, baseHistorySeg_apply] at heval
        have hmin : (⟨min 0 ((t : ℝ) + 0), ⟨le_min (neg_nonpos.mpr hr) (by linarith),
            min_le_left _ _⟩⟩ : Set.Icc (-r) 0) = ⟨0, h0⟩ := by
          ext; exact min_eq_left (by linarith)
        rw [hmin] at heval
        have ht_eq : (⟨(t : ℝ) + 0, ⟨by linarith, by linarith [t.2.2]⟩⟩ : Set.Icc (-r) a) = t := by
          ext; exact add_zero (t : ℝ)
        rw [ht_eq] at heval
        rw [trajToPerturb_apply, tildeExt_apply_of_ge σ a hr φ (by linarith)]
        have hu_eq : (⟨σ + (t : ℝ) + 0, ⟨by linarith, by linarith [t.2.2]⟩⟩ :
            Set.Icc (σ - r) (σ + a)) =
            ⟨σ + (t : ℝ), ⟨by linarith [t.2.1], by linarith [t.2.2]⟩⟩ := by
          ext; exact add_zero _
        rw [hu_eq] at heval
        exact eq_sub_of_add_eq' heval.symm
  · rintro ⟨β, -, η, ⟨hη_ball, hη_seg⟩, -⟩
    have h0 := hη_seg 0 (Set.left_mem_Icc.mpr ha)
    have hseg_eq : trajHistorySeg x (σ + 0) (Set.mem_Icc.mpr ⟨by linarith, by linarith⟩) =
        trajHistorySeg x σ hσ_mem := by
      refine ContinuousMap.ext fun θ ↦ ?_
      simp only [trajHistorySeg_apply, add_zero]
    rw [hseg_eq, tildeHistorySeg_zero, baseHistorySeg_zero_of_mem_zeroInitBall hη_ball ha,
      add_zero] at h0
    exact h0

/-- Interior derivative equivalence between $x(u) = \widetilde{\varphi}(u) + \eta(u - \sigma)$ at
$u = \sigma + t \in (\sigma, \sigma + a)$ and $\eta$ at $t \in (0, a)$: $\dot{x}(\sigma + t)$
exists and equals $v$ if and only if $\dot{\eta}(t)$ exists and equals $v$. -/
theorem hasDerivAt_extendTraj_add_iff {σ r a : ℝ} {N : ℕ} (hr : 0 ≤ r) (ha : 0 < a)
    (φ : HistorySpace r N) (η : BaseTrajectorySpace r a N)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 a) (v : EuclideanSpace ℝ (Fin N)) :
    HasDerivAt (extendTraj (by linarith) (perturbToTraj (σ := σ) hr φ η)) v (σ + t) ↔
      HasDerivAt (extendBaseTraj (by linarith) η) v t := by
  have heq : extendTraj (by linarith) (perturbToTraj (σ := σ) hr φ η) ∘ (fun s ↦ σ + s) =ᶠ[𝓝 t]
      fun s ↦ φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ + extendBaseTraj (by linarith) η s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hsu : σ + s ∈ Set.Icc (σ - r) (σ + a) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hst : s ∈ Set.Icc (-r) a := ⟨by linarith [hs.1], hs.2.le⟩
    dsimp only [Function.comp_apply]
    rw [extendTraj_of_mem _ _ hsu, perturbToTraj_apply,
      tildeExt_apply_of_ge σ a hr φ (by linarith [hs.1]), extendBaseTraj_of_mem _ _ hst]
    congr 2
    ext
    exact add_sub_cancel_left σ s
  constructor
  · intro hx
    have hcomp : HasDerivAt
        (extendTraj (by linarith) (perturbToTraj (σ := σ) hr φ η) ∘ (fun s ↦ σ + s)) v t := by
      simpa only [one_smul] using hx.scomp t ((hasDerivAt_id t).const_add σ)
    have hsum := hcomp.congr_of_eventuallyEq heq.symm
    have hsub := hsum.const_add (-φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩)
    exact hsub.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ (neg_add_cancel_left _ _).symm)
  · intro hη
    have hsum : HasDerivAt
        (fun s ↦ φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ + extendBaseTraj (by linarith) η s) v t :=
      hη.const_add (φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩)
    have hcomp := hsum.congr_of_eventuallyEq heq
    have hshift : HasDerivAt
        ((extendTraj (by linarith) (perturbToTraj (σ := σ) hr φ η) ∘ (fun s ↦ σ + s)) ∘
          (fun u ↦ u - σ))
        v (σ + t) := by
      have hc : HasDerivAt (fun u ↦ u - σ) 1 (σ + t) := (hasDerivAt_id (σ + t)).sub_const σ
      have hcomp' := HasDerivAt.scomp (σ + t)
        (by simpa only [add_sub_cancel_left] using hcomp) hc
      simpa only [one_smul] using hcomp'
    refine hshift.congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with u _
    dsimp only [Function.comp_apply]
    exact (congrArg _ (add_sub_cancel σ u)).symm

private lemma isCaratheodoryFDESolOn_mp_fdeOperator_eq {σ r a : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N) (x : TrajectorySpace σ r a N)
    (hx_sol : IsCaratheodoryFDESolOn f D σ a φ x) :
    ∃ β > 0, ∃ η ∈ zeroInitBall r a β N,
      x = perturbToTraj hr φ η ∧
      (∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
        (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D) ∧
      fdeOperator hr ha.le f σ φ η = η := by
  have hra : σ - r ≤ σ + a := by linarith
  have hσ_mem : σ ∈ Set.Icc σ (σ + a) := Set.left_mem_Icc.mpr (by linarith)
  have hsol := (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf).mp
    ((isCaratheodoryFDESolCurveOn_extendTraj_iff hra).mpr hx_sol)
  rcases hsol with ⟨_, _, hx_cont, hrest⟩
  rcases hrest with ⟨hinit, hD_mem, hint_eq⟩
  have hxφ : trajHistorySeg x σ hσ_mem = φ := by
    rw [← hinit]
    refine ContinuousMap.ext fun θ ↦ ?_
    rw [trajHistorySeg_apply x σ hσ_mem, curveHistorySeg_apply,
      extendTraj_of_mem hra x ⟨by linarith [θ.2.1], by linarith [θ.2.2]⟩]
  let η := trajToPerturb hr φ x
  have hη_zero : ∀ t : Set.Icc (-r) a, (t : ℝ) ≤ 0 → η t = 0 := by
    intro t ht
    rw [trajToPerturb_apply, tildeExt_apply_of_le σ a hr φ (by linarith)]
    have hθ : (t : ℝ) ∈ Set.Icc (-r) 0 := ⟨t.2.1, ht⟩
    have happ := DFunLike.congr_fun hxφ ⟨(t : ℝ), hθ⟩
    rw [trajHistorySeg_apply x σ hσ_mem] at happ
    have hsub : (⟨σ + (t : ℝ) - σ, ⟨by linarith [t.2.1], by linarith⟩⟩ :
        Set.Icc (-r) 0) = ⟨(t : ℝ), hθ⟩ := by ext; ring
    rw [hsub, ← happ]
    exact sub_self _
  have hx_eq : x = perturbToTraj hr φ η := (perturbToTraj_trajToPerturb hr φ x).symm
  have hseg_eq : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 a),
      curveHistorySeg (r := r) (extendTraj hra x) (σ + s)
        (hx_cont.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        tildeHistorySeg hr φ s + baseHistorySeg η s hs := by
    intro s hs
    have hσs_mem : σ + s ∈ Set.Icc σ (σ + a) :=
      Set.mem_Icc.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have h1 : curveHistorySeg (r := r) (extendTraj hra x) (σ + s)
        (hx_cont.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        trajHistorySeg x (σ + s) hσs_mem :=
      ContinuousMap.ext fun θ ↦ by
        rw [curveHistorySeg_apply, trajHistorySeg_apply x (σ + s) hσs_mem,
          extendTraj_of_mem hra x ⟨by linarith [hs.1, θ.2.1], by linarith [hs.2, θ.2.2]⟩]
    rw [h1]
    conv_lhs => rw [hx_eq]
    exact trajHistorySeg_perturbToTraj hr φ η hs hσs_mem
  have hmem : ∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
      (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D := fun s hs ↦ by
    rw [← hseg_eq s hs]
    exact hD_mem ⟨σ + s, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
  refine ⟨‖η‖ + 1, by positivity, η, mem_zeroInitBall_iff.mpr ⟨hη_zero, by linarith⟩,
    hx_eq, hmem, ?_⟩
  refine ContinuousMap.ext fun t ↦ ?_
  rcases le_or_gt (t : ℝ) 0 with ht | ht
  · rw [fdeOperator_apply_nonpos hr ha.le f σ φ η t ht, hη_zero t ht]
  · rw [fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha.le σ φ η hmem t ht.le]
    have hσt : σ + (t : ℝ) ∈ Set.Icc σ (σ + a) := ⟨by linarith, by linarith [t.2.2]⟩
    have hx_int := hint_eq (σ + (t : ℝ)) hσt
    have hxσ : extendTraj hra x σ = φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ := by
      have happ := DFunLike.congr_fun hxφ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩
      rw [trajHistorySeg_apply x σ hσ_mem] at happ
      rw [extendTraj_of_mem hra x ⟨by linarith, by linarith⟩, ← happ]
      congr 1; ext; ring
    have hx_val : extendTraj hra x (σ + (t : ℝ)) =
        φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ + η t := by
      rw [extendTraj_of_mem hra x ⟨by linarith, by linarith [t.2.2]⟩]
      conv_lhs => rw [hx_eq]
      rw [perturbToTraj_apply, tildeExt_apply_of_ge σ a hr φ (by linarith)]
      congr 2; ext; ring
    rw [hx_val, hxσ] at hx_int
    have hle_σa : σ ≤ σ + a := by linarith
    let rhs_fn : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦
      f (u, curveHistorySeg (r := r) (extendTraj hra x)
        (Set.projIcc σ (σ + a) hle_σa u)
        (hx_cont.mono (Set.Icc_subset_Icc
          (by linarith [(Set.projIcc σ (σ + a) hle_σa u).2.1])
          (Set.projIcc σ (σ + a) hle_σa u).2.2)))
    have hηt : η t = ∫ u in σ..(σ + (t : ℝ)), rhs_fn u := by
      have hsub := congrArg (fun v ↦ v - φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩) hx_int
      rwa [add_sub_cancel_left, add_sub_cancel_left] at hsub
    rw [hηt]
    have hcomp := intervalIntegral.integral_comp_add_left rhs_fn σ (a := 0) (b := (t : ℝ))
    rw [add_zero] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.le] at hs
    have hs_a : s ∈ Set.Icc 0 a := ⟨hs.1, hs.2.trans t.2.2⟩
    dsimp only [rhs_fn]
    rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ η hs_a, ← hseg_eq s hs_a]
    have hp : Set.projIcc σ (σ + a) hle_σa (σ + s) =
        ⟨σ + s, ⟨by linarith [hs_a.1], by linarith [hs_a.2]⟩⟩ :=
      Set.projIcc_of_mem hle_σa ⟨by linarith [hs_a.1], by linarith [hs_a.2]⟩
    congr 2
    refine ContinuousMap.ext fun θ ↦ ?_
    simp only [curveHistorySeg_apply, hp]

private lemma isCaratheodoryFDESolOn_mpr_fdeOperator_eq {σ r a : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N) {x : TrajectorySpace σ r a N}
    (hx_fix : ∃ β > 0, ∃ η ∈ zeroInitBall r a β N,
      x = perturbToTraj hr φ η ∧
      (∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
        (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D) ∧
      fdeOperator hr ha.le f σ φ η = η) :
    IsCaratheodoryFDESolOn f D σ a φ x := by
  have hra : σ - r ≤ σ + a := by linarith
  rw [← isCaratheodoryFDESolCurveOn_extendTraj_iff hra,
    isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf]
  rcases hx_fix with ⟨β, -, η, hη_ball, rfl, hmem, hfix⟩
  have hx_cont : ContinuousOn (extendTraj hra (perturbToTraj hr φ η))
      (Set.Icc (σ - r) (σ + a)) :=
    (continuous_extendTraj hra _).continuousOn
  have hseg_eq : ∀ (s : ℝ) (hs : s ∈ Set.Icc 0 a),
      curveHistorySeg (r := r) (extendTraj hra (perturbToTraj hr φ η)) (σ + s)
        (hx_cont.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        tildeHistorySeg hr φ s + baseHistorySeg η s hs := by
    intro s hs
    have hσs_mem : σ + s ∈ Set.Icc σ (σ + a) :=
      Set.mem_Icc.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [← trajHistorySeg_perturbToTraj hr φ η hs hσs_mem]
    exact ContinuousMap.ext fun θ ↦ by
      rw [curveHistorySeg_apply, trajHistorySeg_apply _ (σ + s) hσs_mem,
        extendTraj_of_mem hra _ ⟨by linarith [hs.1, θ.2.1], by linarith [hs.2, θ.2.2]⟩]
  refine ⟨hr, ha, hx_cont, ?_, fun t ↦ ?_, fun u hu ↦ ?_⟩
  · have h0 := hseg_eq 0 (Set.left_mem_Icc.mpr ha.le)
    have hbase0 : baseHistorySeg η 0 (Set.left_mem_Icc.mpr ha.le) = 0 :=
      baseHistorySeg_zero_of_mem_zeroInitBall hη_ball ha.le
    have htilde0 : tildeHistorySeg hr φ 0 = φ := tildeHistorySeg_zero hr φ
    refine ContinuousMap.ext fun θ ↦ ?_
    have happ := DFunLike.congr_fun h0 θ
    rw [curveHistorySeg_apply, ContinuousMap.add_apply, htilde0, hbase0,
      ContinuousMap.zero_apply] at happ
    have happ' : extendTraj hra (perturbToTraj hr φ η) (σ + 0 + (θ : ℝ)) = φ θ :=
      happ.trans (add_zero (φ θ))
    rw [curveHistorySeg_apply, ← happ']
    congr 1
    ring
  · have hs : (t : ℝ) - σ ∈ Set.Icc 0 a := ⟨by linarith [t.2.1], by linarith [t.2.2]⟩
    have h1 := hmem ((t : ℝ) - σ) hs
    have h2 := hseg_eq ((t : ℝ) - σ) hs
    have h3 : curveHistorySeg (r := r) (extendTraj hra (perturbToTraj hr φ η)) (t : ℝ)
        (hx_cont.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)) =
        tildeHistorySeg hr φ ((t : ℝ) - σ) + baseHistorySeg η ((t : ℝ) - σ) hs := by
      rw [← h2]
      exact ContinuousMap.ext fun θ ↦ by
        simp only [curveHistorySeg_apply, add_sub_cancel]
    rw [h3]
    simpa only [add_sub_cancel] using h1
  · have ht : u - σ ∈ Set.Icc 0 a := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have ht' : u - σ ∈ Set.Icc (-r) a := ⟨by linarith [ht.1], ht.2⟩
    have hxσ : extendTraj hra (perturbToTraj hr φ η) σ =
        φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ := by
      rw [extendTraj_of_mem hra _ ⟨by linarith, by linarith⟩, perturbToTraj_apply,
        tildeExt_apply_of_ge σ a hr φ le_rfl,
        (mem_zeroInitBall_iff.mp hη_ball).1 ⟨σ - σ, ⟨by linarith, by linarith⟩⟩ (by linarith),
        add_zero]
    have hxu : extendTraj hra (perturbToTraj hr φ η) u =
        φ ⟨0, ⟨neg_nonpos.mpr hr, le_rfl⟩⟩ + η ⟨u - σ, ht'⟩ := by
      rw [extendTraj_of_mem hra _ ⟨by linarith [hu.1], hu.2⟩, perturbToTraj_apply,
        tildeExt_apply_of_ge σ a hr φ hu.1]
    rw [hxu, hxσ]
    congr 1
    have hη_eq : η ⟨u - σ, ht'⟩ =
        ∫ s in (0 : ℝ)..(u - σ), fdeIntegrand hr ha.le f σ φ η s := by
      conv_lhs => rw [← hfix]
      exact fdeOperator_apply_nonneg_of_isCaratheodoryOn hf hD hr ha.le σ φ η hmem
        ⟨u - σ, ht'⟩ ht.1
    rw [hη_eq]
    have hle_σa : σ ≤ σ + a := by linarith
    let rhs_fn : ℝ → EuclideanSpace ℝ (Fin N) := fun w ↦
      f (w, curveHistorySeg (r := r) (extendTraj hra (perturbToTraj hr φ η))
        (Set.projIcc σ (σ + a) hle_σa w)
        (hx_cont.mono (Set.Icc_subset_Icc
          (by linarith [(Set.projIcc σ (σ + a) hle_σa w).2.1])
          (Set.projIcc σ (σ + a) hle_σa w).2.2)))
    have hcomp := intervalIntegral.integral_comp_add_left rhs_fn σ (a := 0) (b := u - σ)
    rw [add_zero, add_sub_cancel] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_a : s ∈ Set.Icc 0 a := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [rhs_fn]
    rw [fdeIntegrand_of_mem_Icc hr ha.le f σ φ η hs_a, ← hseg_eq s hs_a]
    have hp : Set.projIcc σ (σ + a) hle_σa (σ + s) =
        ⟨σ + s, ⟨by linarith [hs_a.1], by linarith [hs_a.2]⟩⟩ :=
      Set.projIcc_of_mem hle_σa ⟨by linarith [hs_a.1], by linarith [hs_a.2]⟩
    congr 2
    refine ContinuousMap.ext fun θ ↦ ?_
    simp only [curveHistorySeg_apply, hp]

/-- Operator fixed-point characterization of Carathéodory solutions on $[\sigma - r, \sigma + a]$:
for open $D$ and Carathéodory $f$, $x \in C_{\sigma, r}$ solves $(P)$ on $[\sigma - r, \sigma + a]$
($r \ge 0$, $a > 0$) if and only if $x = \text{perturbToTraj}\,\varphi\,\eta$ for a fixed point
$\eta$ of `fdeOperator` lying in some $A(a, \beta)$ ($\beta > 0$) whose history segments remain in
$D$. -/
theorem isCaratheodoryFDESolOn_iff_fdeOperator_eq {σ r a : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N) (x : TrajectorySpace σ r a N) :
    IsCaratheodoryFDESolOn f D σ a φ x ↔
      ∃ β > 0, ∃ η ∈ zeroInitBall r a β N,
        x = perturbToTraj hr φ η ∧
        (∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
          (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D) ∧
        fdeOperator hr ha.le f σ φ η = η :=
  ⟨isCaratheodoryFDESolOn_mp_fdeOperator_eq hD hf hr ha φ x,
   isCaratheodoryFDESolOn_mpr_fdeOperator_eq hD hf hr ha φ⟩

/-- Direct fixed-point characterization for a given perturbation $\eta \in A(a, \beta)$. -/
theorem isCaratheodoryFDESolOn_perturbToTraj_iff {σ r a β : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) (ha : 0 < a) (φ : HistorySpace r N)
    {η : BaseTrajectorySpace r a N} (hη : η ∈ zeroInitBall r a β N) :
    IsCaratheodoryFDESolOn f D σ a φ (perturbToTraj (σ := σ) hr φ η) ↔
      (∀ s : ℝ, ∀ hs : s ∈ Set.Icc 0 a,
        (σ + s, tildeHistorySeg hr φ s + baseHistorySeg η s hs) ∈ D) ∧
      fdeOperator hr ha.le f σ φ η = η := by
  rw [isCaratheodoryFDESolOn_iff_fdeOperator_eq hD hf hr ha φ]
  constructor
  · rintro ⟨β', -, η', -, heq, hmem, hfix⟩
    have hη_eq : η' = η := by
      have h1 := congrArg (trajToPerturb hr φ) heq
      rw [trajToPerturb_perturbToTraj, trajToPerturb_perturbToTraj] at h1
      exact h1.symm
    subst hη_eq
    exact ⟨hmem, hfix⟩
  · rintro ⟨hmem, hfix⟩
    exact ⟨max β 1, lt_of_lt_of_le one_pos (le_max_right β 1), η,
      mem_zeroInitBall_iff.mpr ⟨(mem_zeroInitBall_iff.mp hη).1,
        (mem_zeroInitBall_iff.mp hη).2.trans (le_max_left β 1)⟩, rfl, hmem, hfix⟩

/-- Restriction of `IsCaratheodoryFDESolCurveOn` from $[\sigma - r, \sigma + a_2]$ to
$[\sigma - r, \sigma + a_1]$ for $0 < a_1 \le a_2$. -/
theorem IsCaratheodoryFDESolCurveOn.mono {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {σ a₁ a₂ : ℝ} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveOn f D σ a₂ φ x) (ha₁ : 0 < a₁) (hle : a₁ ≤ a₂) :
    IsCaratheodoryFDESolCurveOn f D σ a₁ φ x := by
  rcases hx with ⟨hr, ha₂, hxc, hinit, hD, hac, hderiv⟩
  have hsub_all : Set.Icc (σ - r) (σ + a₁) ⊆ Set.Icc (σ - r) (σ + a₂) :=
    Set.Icc_subset_Icc le_rfl (by linarith)
  have hxc₁ : ContinuousOn x (Set.Icc (σ - r) (σ + a₁)) := hxc.mono hsub_all
  refine ⟨hr, ha₁, hxc₁, hinit, fun t ↦ hD ⟨(t : ℝ), ⟨t.2.1, by linarith [t.2.2]⟩⟩,
    hac.mono (by rw [Set.uIcc_of_le (by linarith), Set.uIcc_of_le (by linarith)]
                 exact Set.Icc_subset_Icc le_rfl (by linarith)), ?_⟩
  have hderiv' := ae_restrict_of_ae_restrict_of_subset
    (Set.Ico_subset_Ico le_rfl (by linarith) : Set.Ico σ (σ + a₁) ⊆ Set.Ico σ (σ + a₂)) hderiv
  filter_upwards [hderiv', ae_restrict_mem measurableSet_Ico] with t ⟨_, hd⟩ ht_co
  exact ⟨⟨ht_co.1, ht_co.2.le⟩, hd⟩

private lemma paste_integral_eq {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {σ a δ : ℝ} (hr : 0 ≤ r) (ha : 0 < a) (hδ : 0 < δ) {x y z : ℝ → EuclideanSpace ℝ (Fin N)}
    (hxc : ContinuousOn x (Set.Icc (σ - r) (σ + a)))
    (hyc : ContinuousOn y (Set.Icc (σ + a - r) (σ + a + δ)))
    (hzc : ContinuousOn z (Set.Icc (σ - r) (σ + (a + δ))))
    (hyx_a : y (σ + a) = x (σ + a))
    (hzx : Set.EqOn z x (Set.Icc (σ - r) (σ + a)))
    (hzy : Set.EqOn z y (Set.Icc (σ + a) (σ + a + δ)))
    (hD_x : ∀ t : Set.Icc σ (σ + a),
      ((t : ℝ), curveHistorySeg (r := r) x t
        (hxc.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D)
    (hD_y : ∀ t : Set.Icc (σ + a) (σ + a + δ),
      ((t : ℝ), curveHistorySeg (r := r) y t
        (hyc.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D)
    (hz_seg_x : ∀ (s : ℝ) (hs : s ∈ Set.Icc σ (σ + a)),
      curveHistorySeg (r := r) z s
        (hzc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        curveHistorySeg (r := r) x s
          (hxc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)))
    (hz_seg_y : ∀ (s : ℝ) (hs : s ∈ Set.Icc (σ + a) (σ + a + δ)),
      curveHistorySeg (r := r) z s
        (hzc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        curveHistorySeg (r := r) y s
          (hyc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)))
    (hint_x : ∀ t ∈ Set.Icc σ (σ + a),
      x t = x σ + ∫ s in σ..t,
        f (s, curveHistorySeg (r := r) x (Set.projIcc σ (σ + a) (by linarith) s)
          (hxc.mono (Set.Icc_subset_Icc
            (by linarith [(Set.projIcc σ (σ + a) (by linarith) s).2.1])
            (Set.projIcc σ (σ + a) (by linarith) s).2.2))))
    (hint_y : ∀ t ∈ Set.Icc (σ + a) (σ + a + δ),
      y t = y (σ + a) + ∫ s in (σ + a)..t,
        f (s, curveHistorySeg (r := r) y (Set.projIcc (σ + a) (σ + a + δ) (by linarith) s)
          (hyc.mono (Set.Icc_subset_Icc
            (by linarith [(Set.projIcc (σ + a) (σ + a + δ) (by linarith) s).2.1])
            (Set.projIcc (σ + a) (σ + a + δ) (by linarith) s).2.2)))) :
    ∀ t ∈ Set.Icc σ (σ + (a + δ)),
      z t = z σ + ∫ s in σ..t,
        f (s, curveHistorySeg (r := r) z (Set.projIcc σ (σ + (a + δ)) (by linarith) s)
          (hzc.mono (Set.Icc_subset_Icc
            (by linarith [(Set.projIcc σ (σ + (a + δ)) (by linarith) s).2.1])
            (Set.projIcc σ (σ + (a + δ)) (by linarith) s).2.2))) := by
  intro t ht
  have hle_ad : σ ≤ σ + (a + δ) := by linarith
  have hle_a : σ ≤ σ + a := by linarith
  have hle_y : σ + a ≤ σ + a + δ := by linarith
  let gz (s : ℝ) : EuclideanSpace ℝ (Fin N) :=
    f (s, curveHistorySeg (r := r) z (Set.projIcc σ (σ + (a + δ)) hle_ad s)
      (hzc.mono (Set.Icc_subset_Icc
        (by linarith [(Set.projIcc σ (σ + (a + δ)) hle_ad s).2.1])
        (Set.projIcc σ (σ + (a + δ)) hle_ad s).2.2)))
  have hgz_int : IntegrableOn gz (Set.Icc σ (σ + (a + δ))) volume := by
    let γz (s : ℝ) : HistorySpace r N :=
      curveHistorySeg (r := r) z (Set.projIcc σ (σ + (a + δ)) hle_ad s)
        (hzc.mono (Set.Icc_subset_Icc
          (by linarith [(Set.projIcc σ (σ + (a + δ)) hle_ad s).2.1])
          (Set.projIcc σ (σ + (a + δ)) hle_ad s).2.2))
    have hγz_c : Continuous γz :=
      (continuous_snd.comp (continuous_prod_curveHistorySeg hzc)).comp continuous_projIcc
    refine hf.integrableOn_comp hD hγz_c.continuousOn fun s hs ↦ ?_
    have hp : Set.projIcc σ (σ + (a + δ)) hle_ad s = ⟨s, hs⟩ :=
      Set.projIcc_of_mem hle_ad hs
    have hseg : γz s = curveHistorySeg (r := r) z s
        (hzc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) := by
      refine ContinuousMap.ext fun θ ↦ ?_
      simp only [γz, curveHistorySeg_apply, hp]
    change (s, γz s) ∈ D
    rw [hseg]
    rcases le_or_gt s (σ + a) with hs_le | hs_gt
    · rw [hz_seg_x s ⟨hs.1, hs_le⟩]; exact hD_x ⟨s, ⟨hs.1, hs_le⟩⟩
    · rw [hz_seg_y s ⟨hs_gt.le, by linarith [hs.2]⟩]
      exact hD_y ⟨s, ⟨hs_gt.le, by linarith [hs.2]⟩⟩
  have hgz_ii : IntervalIntegrable gz volume σ (σ + (a + δ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle_ad).mpr hgz_int
  have hz_σ : z σ = x σ := hzx ⟨by linarith, by linarith⟩
  rcases le_or_gt t (σ + a) with ht_le | ht_gt
  · rw [hzx ⟨by linarith [ht.1], ht_le⟩, hz_σ, hint_x t ⟨ht.1, ht_le⟩]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le ht.1] at hs
    have hs_x : s ∈ Set.Icc σ (σ + a) := ⟨hs.1, hs.2.trans ht_le⟩
    have hs_z : s ∈ Set.Icc σ (σ + (a + δ)) := ⟨hs.1, by linarith [hs_x.2]⟩
    have hp_x : Set.projIcc σ (σ + a) hle_a s = ⟨s, hs_x⟩ := Set.projIcc_of_mem hle_a hs_x
    have hp_z : Set.projIcc σ (σ + (a + δ)) hle_ad s = ⟨s, hs_z⟩ :=
      Set.projIcc_of_mem hle_ad hs_z
    congr 2
    have hx_eq := hz_seg_x s hs_x
    refine ContinuousMap.ext fun θ ↦ ?_
    have happ := DFunLike.congr_fun hx_eq.symm θ
    simpa only [curveHistorySeg_apply, hp_x, hp_z] using happ
  · have ht_y : t ∈ Set.Icc (σ + a) (σ + a + δ) := ⟨ht_gt.le, by linarith [ht.2]⟩
    rw [hzy ht_y, hz_σ, hint_y t ht_y, hyx_a, hint_x (σ + a) ⟨hle_a, le_rfl⟩, add_assoc]
    congr 1
    have hgz_1 : IntervalIntegrable gz volume σ (σ + a) :=
      hgz_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le hle_ad]; exact ⟨hle_a, by linarith⟩))
    have hgz_2 : IntervalIntegrable gz volume (σ + a) t :=
      hgz_ii.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hle_ad]; exact ⟨hle_a, by linarith⟩)
        (by rw [Set.uIcc_of_le hle_ad]; exact ht))
    rw [← intervalIntegral.integral_add_adjacent_intervals hgz_1 hgz_2]
    congr 1
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le hle_a] at hs
      have hs_z : s ∈ Set.Icc σ (σ + (a + δ)) := ⟨hs.1, by linarith [hs.2]⟩
      have hp_x : Set.projIcc σ (σ + a) hle_a s = ⟨s, hs⟩ := Set.projIcc_of_mem hle_a hs
      have hp_z : Set.projIcc σ (σ + (a + δ)) hle_ad s = ⟨s, hs_z⟩ :=
        Set.projIcc_of_mem hle_ad hs_z
      congr 2
      have hx_eq := hz_seg_x s hs
      refine ContinuousMap.ext fun θ ↦ ?_
      have happ := DFunLike.congr_fun hx_eq.symm θ
      simpa only [curveHistorySeg_apply, hp_x, hp_z] using happ
    · refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [Set.uIcc_of_le ht_gt.le] at hs
      have hs_y : s ∈ Set.Icc (σ + a) (σ + a + δ) := ⟨hs.1, hs.2.trans ht_y.2⟩
      have hs_z : s ∈ Set.Icc σ (σ + (a + δ)) := ⟨by linarith [hs.1], by linarith [hs_y.2]⟩
      have hp_y : Set.projIcc (σ + a) (σ + a + δ) hle_y s = ⟨s, hs_y⟩ :=
        Set.projIcc_of_mem hle_y hs_y
      have hp_z : Set.projIcc σ (σ + (a + δ)) hle_ad s = ⟨s, hs_z⟩ :=
        Set.projIcc_of_mem hle_ad hs_z
      congr 2
      have hy_eq := hz_seg_y s hs_y
      refine ContinuousMap.ext fun θ ↦ ?_
      have happ := DFunLike.congr_fun hy_eq.symm θ
      simpa only [curveHistorySeg_apply, hp_y, hp_z] using happ

/-- Pasting of a Carathéodory solution $x$ on $[\sigma - r, \sigma + a]$ with a Carathéodory
solution $y$ starting at $(\sigma + a, x_{\sigma + a})$ on $[\sigma + a - r, \sigma + a + \delta]$:
the combined curve agreeing with $x$ on $[\sigma - r, \sigma + a]$ and $y$ on
$[\sigma + a, \sigma + a + \delta]$ solves $(P)$ on $[\sigma - r, \sigma + a + \delta]$. -/
theorem IsCaratheodoryFDESolCurveOn.paste {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {σ a δ : ℝ} {φ : HistorySpace r N}
    {x y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveOn f D σ a φ x)
    (hy : ∀ (hxc : ContinuousOn x (Set.Icc (σ + a - r) (σ + a))),
      IsCaratheodoryFDESolCurveOn f D (σ + a) δ (curveHistorySeg (r := r) x (σ + a) hxc) y) :
    ∃ z : ℝ → EuclideanSpace ℝ (Fin N),
      Set.EqOn z x (Set.Icc (σ - r) (σ + a)) ∧
      Set.EqOn z y (Set.Icc (σ + a) (σ + a + δ)) ∧
      IsCaratheodoryFDESolCurveOn f D σ (a + δ) φ z := by
  classical
  have hx_int := (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf).mp hx
  rcases hx_int with ⟨hr, ha, hxc, hrest_x⟩
  rcases hrest_x with ⟨hinit_x, hD_x, hint_x⟩
  have hxc_a : ContinuousOn x (Set.Icc (σ + a - r) (σ + a)) :=
    hxc.mono (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hy_sol := hy hxc_a
  have hy_int := (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf).mp hy_sol
  rcases hy_int with ⟨_, hδ, hyc, hrest_y⟩
  rcases hrest_y with ⟨hinit_y, hD_y, hint_y⟩
  have hyx_eq_on : ∀ u ∈ Set.Icc (σ + a - r) (σ + a), y u = x u := by
    intro u hu
    have hθ : u - (σ + a) ∈ Set.Icc (-r) 0 := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have happ := DFunLike.congr_fun hinit_y ⟨u - (σ + a), hθ⟩
    rw [curveHistorySeg_apply, curveHistorySeg_apply] at happ
    simpa only [add_sub_cancel] using happ
  have hyx_a : y (σ + a) = x (σ + a) := hyx_eq_on (σ + a) ⟨by linarith, le_rfl⟩
  let z : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦ if u ≤ σ + a then x u else y u
  have hzx : Set.EqOn z x (Set.Icc (σ - r) (σ + a)) := fun u hu ↦
    ite_eq_left_iff.mpr fun hnot ↦ absurd hu.2 hnot
  have hzy : Set.EqOn z y (Set.Icc (σ + a) (σ + a + δ)) := fun u hu ↦ by
    dsimp only [z]
    split_ifs with hle
    · have hu_eq : u = σ + a := le_antisymm hle hu.1
      rw [hu_eq, hyx_a]
    · rfl
  have hzc : ContinuousOn z (Set.Icc (σ - r) (σ + (a + δ))) := by
    refine ContinuousOn.if ?_ ?_ ?_
    · rintro u ⟨_, hfr⟩
      have hu_eq : u = σ + a := frontier_Iic_subset (σ + a) hfr
      rw [hu_eq, hyx_a]
    · refine hxc.mono ?_
      rintro u ⟨hu1, hu2⟩
      change u ∈ closure (Set.Iic (σ + a)) at hu2
      rw [closure_Iic] at hu2
      exact ⟨hu1.1, hu2⟩
    · refine hyc.mono ?_
      rintro u ⟨hu1, hu2⟩
      have hcompl : {w : ℝ | ¬ w ≤ σ + a} = Set.Ioi (σ + a) := by ext w; simp
      change u ∈ closure {w : ℝ | ¬ w ≤ σ + a} at hu2
      rw [hcompl, closure_Ioi] at hu2
      change σ + a ≤ u at hu2
      exact ⟨by linarith [hu2], by linarith [hu1.2]⟩
  have hz_seg_x : ∀ (s : ℝ) (hs : s ∈ Set.Icc σ (σ + a)),
      curveHistorySeg (r := r) z s
        (hzc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        curveHistorySeg (r := r) x s
          (hxc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) :=
    fun s hs ↦ curveHistorySeg_congr _ _
      (hzx.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2))
  have hz_seg_y : ∀ (s : ℝ) (hs : s ∈ Set.Icc (σ + a) (σ + a + δ)),
      curveHistorySeg (r := r) z s
        (hzc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2]))) =
        curveHistorySeg (r := r) y s
          (hyc.mono (Set.Icc_subset_Icc (by linarith [hs.1]) hs.2)) := by
    intro s hs
    refine curveHistorySeg_congr _ _ fun w hw ↦ ?_
    rcases le_or_gt w (σ + a) with hw_le | hw_gt
    · rw [hzx ⟨by linarith [hw.1, hs.1], hw_le⟩,
        hyx_eq_on w ⟨by linarith [hw.1, hs.1], hw_le⟩]
    · exact hzy ⟨hw_gt.le, hw.2.trans hs.2⟩
  refine ⟨z, hzx, hzy,
    (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf).mpr
      ⟨hr, by linarith, hzc, ?_, fun t ↦ ?_, ?_⟩⟩
  · rw [hz_seg_x σ ⟨le_rfl, by linarith⟩, hinit_x]
  · rcases le_or_gt (t : ℝ) (σ + a) with ht_le | ht_gt
    · rw [hz_seg_x (t : ℝ) ⟨t.2.1, ht_le⟩]
      exact hD_x ⟨(t : ℝ), ⟨t.2.1, ht_le⟩⟩
    · have ht_y : (t : ℝ) ∈ Set.Icc (σ + a) (σ + a + δ) := ⟨ht_gt.le, by linarith [t.2.2]⟩
      rw [hz_seg_y (t : ℝ) ht_y]
      exact hD_y ⟨(t : ℝ), ht_y⟩
  · exact paste_integral_eq hD hf hr ha hδ hxc hyc hzc hyx_a hzx hzy hD_x hD_y hz_seg_x hz_seg_y
      hint_x hint_y

end Papers.arxiv_1703_10014
