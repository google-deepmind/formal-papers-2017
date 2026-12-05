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

public import Papers.arxiv_1703_10014.RetardedExistence

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Retarded Functional Differential Equations: Maximal Continuation and Boundary Behavior

Half-open Carathéodory solutions on $[\sigma - r, b)$ ($b \in \mathbb{R} \cup \{+\infty\}$),
noncontinuability, Zorn existence of maximal noncontinuable solutions, escape from compact subsets
of the open domain $D$, and boundary convergence
$(t, x_t) \to (b, \psi) \in \overline{D} \setminus D$ under boundedness.

## Main declarations

* **Half-open solutions and noncontinuability**:
  `Papers.arxiv_1703_10014.halfOpenTrajDomain`,
  `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveIco`,
  `Papers.arxiv_1703_10014.IsNoncontinuableFDESolIco`,
  `Papers.arxiv_1703_10014.not_exists_solCurveOn_of_isNoncontinuableFDESolIco`,
  `Papers.arxiv_1703_10014.exists_isNoncontinuableFDESolIco_extending`,
  `Papers.arxiv_1703_10014.exists_isNoncontinuableFDESolIco`.
* **History segments and integral identity along half-open solutions**:
  `Papers.arxiv_1703_10014.halfOpenHistorySeg`,
  `Papers.arxiv_1703_10014.halfOpenHistorySeg_mem_domain`,
  `Papers.arxiv_1703_10014.eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco`.
* **Escape from compacts and boundary convergence**:
  `Papers.arxiv_1703_10014.exists_solCurveOn_of_mem_compact`,
  `Papers.arxiv_1703_10014.not_exists_compact_subset_of_isNoncontinuableFDESolIco`,
  `Papers.arxiv_1703_10014.exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco`,
  `Papers.arxiv_1703_10014.norm_unbounded_or_tendsto_closure_diff_of_bddOnBounded`,
  `Papers.arxiv_1703_10014.ne_top_and_tendsto_closure_diff_of_isCompact_closure`.

## Source correspondence

* `main.tex` (`arXiv:1703.10014v1`):
  - Remarks 3.6(ii) (lines 271–273) and Theorem 3.8 (lines 318–394): maximal half-open solution
    domains $[\sigma - r, \sigma + a)$ ($a \in (0, \infty]$), Zorn continuation of local
    Carathéodory solutions to noncontinuable solutions, escape from compact subsets of $D$ for
    finite maximal endpoints, and boundary convergence as $t \to b^-$ (following J. Hale,
    *Functional Differential Equations*, 1971, Chapter 2, §2.3).

## Formalization Notes

* None.
-/

public section

noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_1703_10014

/-- Half-open trajectory domain $[\sigma - r, b)$ in $\mathbb{R}$ for $b \in \mathrm{EReal}$:
`Set.Ici (σ - r)` when $b = \top$ and `Set.Ico (σ - r) b.toReal` when $b < \top$. -/
def halfOpenTrajDomain (σ r : ℝ) (b : EReal) : Set ℝ :=
  if b = ⊤ then Set.Ici (σ - r) else Set.Ico (σ - r) b.toReal

@[simp, grind =]
theorem mem_halfOpenTrajDomain_iff {σ r t : ℝ} {b : EReal} (hσb : (σ : EReal) < b) :
    t ∈ halfOpenTrajDomain σ r b ↔ σ - r ≤ t ∧ (t : EReal) < b := by
  dsimp only [halfOpenTrajDomain]
  split_ifs with hb
  · subst hb
    simp [EReal.coe_lt_top]
  · have hne_bot : b ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe σ) hσb)
    lift b to ℝ using ⟨hb, hne_bot⟩
    simp [EReal.coe_lt_coe_iff]

/-- A curve $x : \mathbb{R} \to \mathbb{R}^N$ is a **Carathéodory solution on $[\sigma - r, b)$**
($\sigma < b \in \mathbb{R} \cup \{+\infty\}$) if $r \ge 0$, $(\sigma : \mathrm{EReal}) < b$, and
for every $a > 0$ with $(\sigma + a : \mathrm{EReal}) < b$, $x$ solves $(P)$ on
$[\sigma - r, \sigma + a]$. -/
def IsCaratheodoryFDESolCurveIco {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ : ℝ) (b : EReal) (φ : HistorySpace r N) (x : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  0 ≤ r ∧ (σ : EReal) < b ∧
  ∀ a : ℝ, 0 < a → ((σ + a : ℝ) : EReal) < b → IsCaratheodoryFDESolCurveOn f D σ a φ x

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsCaratheodoryFDESolCurveIco`. -/
theorem isCaratheodoryFDESolCurveIco_def {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ : ℝ) (b : EReal) (φ : HistorySpace r N) (x : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsCaratheodoryFDESolCurveIco f D σ b φ x =
      (0 ≤ r ∧ (σ : EReal) < b ∧
      ∀ a : ℝ, 0 < a → ((σ + a : ℝ) : EReal) < b →
        IsCaratheodoryFDESolCurveOn f D σ a φ x) := by rfl

/-- Continuity of a half-open Carathéodory solution on `halfOpenTrajDomain σ r b`. -/
theorem IsCaratheodoryFDESolCurveIco.continuousOn {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {σ : ℝ} {b : EReal} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ b φ x) :
    ContinuousOn x (halfOpenTrajDomain σ r b) := by
  intro u hu
  have hu' := (mem_halfOpenTrajDomain_iff hx.2.1).mp hu
  have hmax_lt : ((max u σ : ℝ) : EReal) < b := by
    rcases max_cases u σ with ⟨hmax, _⟩ | ⟨hmax, _⟩ <;> rw [hmax]
    · exact hu'.2
    · exact hx.2.1
  obtain ⟨w, hw_gt, hw_lt⟩ := exists_between hmax_lt
  have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe (max u σ)) hw_gt)
  have hw_ntop : w ≠ ⊤ := ne_top_of_lt hw_lt
  lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
  rw [EReal.coe_lt_coe_iff, max_lt_iff] at hw_gt
  have ha : 0 < w - σ := sub_pos.mpr hw_gt.2
  have hsol := hx.2.2 (w - σ) ha (by simpa only [add_sub_cancel] using hw_lt)
  rw [isCaratheodoryFDESolCurveOn_def] at hsol
  obtain ⟨_, _, hxc, _⟩ := hsol
  have hcont_at : ContinuousWithinAt x (Set.Icc (σ - r) (σ + (w - σ))) u :=
    hxc u ⟨hu'.1, by linarith [hw_gt.1]⟩
  refine hcont_at.mono_of_mem_nhdsWithin ?_
  rw [mem_nhdsWithin]
  refine ⟨Set.Iio w, isOpen_Iio, hw_gt.1, fun v ⟨hv_lt, hv_dom⟩ ↦ ?_⟩
  exact ⟨((mem_halfOpenTrajDomain_iff hx.2.1).mp hv_dom).1, by linarith [hv_lt.out]⟩

/-- A Carathéodory solution $x$ on $[\sigma - r, b)$ is **noncontinuable** if there is no strict
extension $(c, y)$ with $b < c$ and `IsCaratheodoryFDESolCurveIco f D σ c φ y` agreeing with $x$
on $[\sigma - r, b)$. -/
def IsNoncontinuableFDESolIco {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ : ℝ) (b : EReal) (φ : HistorySpace r N) (x : ℝ → EuclideanSpace ℝ (Fin N)) : Prop :=
  IsCaratheodoryFDESolCurveIco f D σ b φ x ∧
  ¬ ∃ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
      b < c ∧ Set.EqOn x y (halfOpenTrajDomain σ r b) ∧
      IsCaratheodoryFDESolCurveIco f D σ c φ y

/-- Definitional unfolding of `Papers.arxiv_1703_10014.IsNoncontinuableFDESolIco`. -/
theorem isNoncontinuableFDESolIco_def {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N))
    (σ : ℝ) (b : EReal) (φ : HistorySpace r N) (x : ℝ → EuclideanSpace ℝ (Fin N)) :
    IsNoncontinuableFDESolIco f D σ b φ x =
      (IsCaratheodoryFDESolCurveIco f D σ b φ x ∧
      ¬ ∃ (c : EReal) (y : ℝ → EuclideanSpace ℝ (Fin N)),
          b < c ∧ Set.EqOn x y (halfOpenTrajDomain σ r b) ∧
          IsCaratheodoryFDESolCurveIco f D σ c φ y) := by rfl

/-- Underlying `IsCaratheodoryFDESolCurveIco` proof from `IsNoncontinuableFDESolIco`. -/
theorem IsNoncontinuableFDESolIco.sol {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {σ : ℝ} {b : EReal} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (h : IsNoncontinuableFDESolIco f D σ b φ x) :
    IsCaratheodoryFDESolCurveIco f D σ b φ x := h.1

/-- If $b \in \mathbb{R}$ ($\sigma < b$), a noncontinuable solution on $[\sigma - r, b)$ cannot be
extended even to the closed interval $[\sigma - r, b]$ as a Carathéodory solution of $(P)$. -/
theorem not_exists_solCurveOn_of_isNoncontinuableFDESolIco {r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {σ b : ℝ} {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hmax : IsNoncontinuableFDESolIco f D σ (b : EReal) φ x) :
    ¬ ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
        Set.EqOn x y (Set.Ico (σ - r) b) ∧
        IsCaratheodoryFDESolCurveOn f D σ (b - σ) φ y := by
  rintro ⟨y, hxy, hy_sol⟩
  have hy_sol' := hy_sol
  rw [isCaratheodoryFDESolCurveOn_def] at hy_sol
  obtain ⟨hr, _, hyc, _, hD_y, _, _⟩ := hy_sol
  have hyc_b : ContinuousOn y (Set.Icc (b - r) b) :=
    hyc.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
  have hb_mem_D : (b, curveHistorySeg (r := r) y b hyc_b) ∈ D := by
    have hb_Icc : b ∈ Set.Icc σ (σ + (b - σ)) := ⟨by linarith, by linarith⟩
    simpa only [add_sub_cancel] using hD_y ⟨b, hb_Icc⟩
  obtain ⟨δ, hδ, w_traj, hw_sol⟩ := exists_isCaratheodoryFDESolOn hD hf hr hb_mem_D
  let w := extendTraj (by linarith) w_traj
  have hw_curve : IsCaratheodoryFDESolCurveOn f D b δ (curveHistorySeg (r := r) y b hyc_b) w :=
    (isCaratheodoryFDESolCurveOn_extendTraj_iff (by linarith)).mpr hw_sol
  have hpaste_res := IsCaratheodoryFDESolCurveOn.paste hD hf hy_sol' (y := w) fun hyc' ↦ by
    have hseg : curveHistorySeg (r := r) y (σ + (b - σ)) hyc' =
        curveHistorySeg (r := r) y b hyc_b := by
      refine ContinuousMap.ext fun θ ↦ ?_
      simp only [curveHistorySeg_apply, add_sub_cancel]
    have h1 : IsCaratheodoryFDESolCurveOn f D (σ + (b - σ)) δ
        (curveHistorySeg (r := r) y b hyc_b) w := by
      simpa only [add_sub_cancel] using hw_curve
    rw [hseg]
    exact h1
  rcases hpaste_res with ⟨z, hzy, _, hz_sol⟩
  refine hmax.2 ⟨((b + δ : ℝ) : EReal), z, EReal.coe_lt_coe_iff.mpr (by linarith), ?_, ?_⟩
  · intro u hu
    have hu' : u ∈ Set.Ico (σ - r) b := by
      have := (mem_halfOpenTrajDomain_iff hmax.1.2.1).mp hu
      exact ⟨this.1, EReal.coe_lt_coe_iff.mp this.2⟩
    rw [hxy hu', ← hzy ⟨hu'.1, by linarith [hu'.2]⟩]
  · refine ⟨hr, EReal.coe_lt_coe_iff.mpr (by linarith), fun a₁ ha₁ hlt₁ ↦ ?_⟩
    rw [EReal.coe_lt_coe_iff] at hlt₁
    have hz_sol' : IsCaratheodoryFDESolCurveOn f D σ (b - σ + δ) φ z := hz_sol
    exact hz_sol'.mono ha₁ (by linarith)

private def PartialSol {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N)) (σ : ℝ) (φ : HistorySpace r N) : Type :=
  {p : EReal × (ℝ → EuclideanSpace ℝ (Fin N)) //
    IsCaratheodoryFDESolCurveIco f D σ p.1 φ p.2 ∧
    ∀ t ∉ halfOpenTrajDomain σ r p.1, p.2 t = 0}

private instance instPartialOrderPartialSol {r : ℝ} {N : ℕ}
    (f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N))
    (D : Set (ℝ × HistorySpace r N)) (σ : ℝ) (φ : HistorySpace r N) :
    PartialOrder (PartialSol f D σ φ) where
  le p q := p.1.1 ≤ q.1.1 ∧ Set.EqOn p.1.2 q.1.2 (halfOpenTrajDomain σ r p.1.1)
  le_refl p := ⟨le_rfl, Set.eqOn_refl _ _⟩
  le_trans p q s hpq hqs := ⟨hpq.1.trans hqs.1, fun t ht ↦ by
    have ht' := (mem_halfOpenTrajDomain_iff p.2.1.2.1).mp ht
    have htq : t ∈ halfOpenTrajDomain σ r q.1.1 :=
      (mem_halfOpenTrajDomain_iff q.2.1.2.1).mpr ⟨ht'.1, ht'.2.trans_le hpq.1⟩
    exact (hpq.2 ht).trans (hqs.2 htq)⟩
  le_antisymm p q hpq hqp := by
    apply Subtype.ext
    ext1
    · exact le_antisymm hpq.1 hqp.1
    · funext t
      have hb : p.1.1 = q.1.1 := le_antisymm hpq.1 hqp.1
      by_cases ht : t ∈ halfOpenTrajDomain σ r p.1.1
      · exact hpq.2 ht
      · have htq : t ∉ halfOpenTrajDomain σ r q.1.1 := hb ▸ ht
        rw [p.2.2 t ht, q.2.2 t htq]

private lemma partialSol_chain_upperBound {σ r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {φ : HistorySpace r N}
    (hr : 0 ≤ r) (c : Set (PartialSol f D σ φ))
    (hc : IsChain (· ≤ ·) c) (y₀ : PartialSol f D σ φ) (hy₀ : y₀ ∈ c) :
    ∃ ub : PartialSol f D σ φ, ∀ p ∈ c, p ≤ ub := by
  classical
  let B : EReal := sSup ((fun p : PartialSol f D σ φ ↦ p.1.1) '' c)
  have hy₀_le_B : y₀.1.1 ≤ B := le_sSup ⟨y₀, hy₀, rfl⟩
  have hσB : (σ : EReal) < B := y₀.2.1.2.1.trans_le hy₀_le_B
  have hex_witness :
      ∀ t ∈ halfOpenTrajDomain σ r B, ∃ p ∈ c, t ∈ halfOpenTrajDomain σ r p.1.1 := by
    intro t ht
    have ht' := (mem_halfOpenTrajDomain_iff hσB).mp ht
    obtain ⟨_, ⟨p, hpc, rfl⟩, htp⟩ := lt_sSup_iff.mp ht'.2
    exact ⟨p, hpc, (mem_halfOpenTrajDomain_iff p.2.1.2.1).mpr ⟨ht'.1, htp⟩⟩
  let x_ub : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    if ht : t ∈ halfOpenTrajDomain σ r B then (Classical.choose (hex_witness t ht)).1.2 t else 0
  have hx_agree : ∀ p ∈ c, ∀ t ∈ halfOpenTrajDomain σ r p.1.1, x_ub t = p.1.2 t := by
    intro p hpc t htp
    have htp' := (mem_halfOpenTrajDomain_iff p.2.1.2.1).mp htp
    have hpB : p.1.1 ≤ B := le_sSup ⟨p, hpc, rfl⟩
    have htB : t ∈ halfOpenTrajDomain σ r B :=
      (mem_halfOpenTrajDomain_iff hσB).mpr ⟨htp'.1, htp'.2.trans_le hpB⟩
    dsimp only [x_ub]
    split_ifs
    let q := Classical.choose (hex_witness t htB)
    have hq_spec := Classical.choose_spec (hex_witness t htB)
    rcases hc.total hq_spec.1 hpc with hqp | hpq
    · exact hqp.2 hq_spec.2
    · exact (hpq.2 htp).symm
  have hub_sol : IsCaratheodoryFDESolCurveIco f D σ B φ x_ub := by
    refine ⟨hr, hσB, fun a ha hlt ↦ ?_⟩
    obtain ⟨_, ⟨p, hpc, rfl⟩, hap⟩ := lt_sSup_iff.mp hlt
    refine (p.2.1.2.2 a ha hap).congr fun t ht ↦ ?_
    have htp : t ∈ halfOpenTrajDomain σ r p.1.1 :=
      (mem_halfOpenTrajDomain_iff p.2.1.2.1).mpr
        ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hap⟩
    exact (hx_agree p hpc t htp).symm
  let ub : PartialSol f D σ φ := ⟨(B, x_ub), hub_sol, fun t ht ↦
    dite_eq_right_iff.mpr fun hm ↦ absurd hm ht⟩
  exact ⟨ub, fun p hpc ↦ ⟨le_sSup ⟨p, hpc, rfl⟩, fun t htp ↦ (hx_agree p hpc t htp).symm⟩⟩

/-- **Zorn continuation of a local Carathéodory solution**: any local Carathéodory solution
$y_0$ of $(P)$ on $[\sigma - r, \sigma + a_0]$ ($a_0 > 0$) extends to a noncontinuable solution
$(b, x)$ on $[\sigma - r, b)$ with $(\sigma + a_0 : \mathrm{EReal}) < b$ and
$x = y_0$ on $[\sigma - r, \sigma + a_0]$. -/
theorem exists_isNoncontinuableFDESolIco_extending {σ r a₀ : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {φ : HistorySpace r N} {y₀ : ℝ → EuclideanSpace ℝ (Fin N)}
    (hy₀ : IsCaratheodoryFDESolCurveOn f D σ a₀ φ y₀) :
    ∃ (b : EReal) (x : ℝ → EuclideanSpace ℝ (Fin N)),
      ((σ + a₀ : ℝ) : EReal) < b ∧
      Set.EqOn x y₀ (Set.Icc (σ - r) (σ + a₀)) ∧
      IsNoncontinuableFDESolIco f D σ b φ x := by
  classical
  have hy₀_def := hy₀
  rw [isCaratheodoryFDESolCurveOn_def] at hy₀_def
  obtain ⟨hr, ha₀, hy₀c, _, hD_y₀, _, _⟩ := hy₀_def
  have hy₀c_end : ContinuousOn y₀ (Set.Icc ((σ + a₀) - r) (σ + a₀)) :=
    hy₀c.mono (Set.Icc_subset_Icc (by linarith) le_rfl)
  have hend_D : (σ + a₀, curveHistorySeg (r := r) y₀ (σ + a₀) hy₀c_end) ∈ D :=
    hD_y₀ ⟨σ + a₀, ⟨by linarith, le_rfl⟩⟩
  obtain ⟨δ, hδ, w_traj, hw_sol⟩ := exists_isCaratheodoryFDESolOn hD hf hr hend_D
  let w := extendTraj (by linarith) w_traj
  have hw_curve :
      IsCaratheodoryFDESolCurveOn f D (σ + a₀) δ
        (curveHistorySeg (r := r) y₀ (σ + a₀) hy₀c_end) w :=
    (isCaratheodoryFDESolCurveOn_extendTraj_iff (by linarith)).mpr hw_sol
  obtain ⟨z, hzy₀, _, hz_sol⟩ :=
    IsCaratheodoryFDESolCurveOn.paste hD hf hy₀ (y := w) fun _ ↦ hw_curve
  let b₀ : EReal := ((σ + (a₀ + δ) : ℝ) : EReal)
  let x₀ : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    if t ∈ halfOpenTrajDomain σ r b₀ then z t else 0
  have hb₀ : (σ : EReal) < b₀ := EReal.coe_lt_coe_iff.mpr (by linarith)
  have hx₀_ico : IsCaratheodoryFDESolCurveIco f D σ b₀ φ x₀ := by
    refine ⟨hr, hb₀, fun a ha hlt ↦ ?_⟩
    have ha_le : a ≤ a₀ + δ := by
      have h1 := EReal.coe_lt_coe_iff.mp hlt
      linarith
    refine (hz_sol.mono ha ha_le).congr fun t ht ↦ ?_
    have htb : t ∈ halfOpenTrajDomain σ r b₀ :=
      (mem_halfOpenTrajDomain_iff hb₀).mpr
        ⟨ht.1, EReal.coe_lt_coe_iff.mpr (lt_of_le_of_lt ht.2 (EReal.coe_lt_coe_iff.mp hlt))⟩
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd htb hnot).symm
  let p₀ : PartialSol f D σ φ := ⟨(b₀, x₀), hx₀_ico, fun t ht ↦
    ite_eq_right_iff.mpr fun hm ↦ absurd hm ht⟩
  let S : Set (PartialSol f D σ φ) := {p | p₀ ≤ p}
  obtain ⟨m, hp₀m, hm_max⟩ := zorn_le₀ S (fun c hcS hc ↦ by
    rcases c.eq_empty_or_nonempty with rfl | ⟨y, hy⟩
    · exact ⟨p₀, Set.mem_ofPred.mpr le_rfl, fun _ h ↦ False.elim h⟩
    · obtain ⟨ub, hub⟩ := partialSol_chain_upperBound hr c hc y hy
      exact ⟨ub, Set.mem_ofPred.mpr ((Set.mem_ofPred.mp (hcS hy)).trans (hub y hy)), hub⟩)
  have hp₀m' : p₀ ≤ m := Set.mem_ofPred.mp hp₀m
  have hlt_b : ((σ + a₀ : ℝ) : EReal) < m.1.1 :=
    lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr (by linarith)) hp₀m'.1
  have heq_y₀ : Set.EqOn m.1.2 y₀ (Set.Icc (σ - r) (σ + a₀)) := fun t ht ↦ by
    have htb₀ : t ∈ halfOpenTrajDomain σ r b₀ :=
      (mem_halfOpenTrajDomain_iff hb₀).mpr
        ⟨ht.1, EReal.coe_lt_coe_iff.mpr (by linarith [ht.2])⟩
    have hm_eq := (hp₀m'.2 htb₀).symm
    have hx₀_eq : x₀ t = z t := ite_eq_left_iff.mpr fun hnot ↦ absurd htb₀ hnot
    exact hm_eq.trans (hx₀_eq.trans (hzy₀ ht))
  refine ⟨m.1.1, m.1.2, hlt_b, heq_y₀, ⟨m.2.1, ?_⟩⟩
  rintro ⟨c_ext, y_ext, hbc, hxy, hy_sol⟩
  let y_clamped : ℝ → EuclideanSpace ℝ (Fin N) := fun t ↦
    if t ∈ halfOpenTrajDomain σ r c_ext then y_ext t else 0
  have hy_clamped_sol : IsCaratheodoryFDESolCurveIco f D σ c_ext φ y_clamped := by
    refine ⟨hr, hy_sol.2.1, fun a ha hlt ↦ (hy_sol.2.2 a ha hlt).congr fun t ht ↦ ?_⟩
    have htc : t ∈ halfOpenTrajDomain σ r c_ext :=
      (mem_halfOpenTrajDomain_iff hy_sol.2.1).mpr
        ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hlt⟩
    exact (ite_eq_left_iff.mpr fun hnot ↦ absurd htc hnot).symm
  let p_ext : PartialSol f D σ φ := ⟨(c_ext, y_clamped), hy_clamped_sol, fun t ht ↦
    ite_eq_right_iff.mpr fun hm ↦ absurd hm ht⟩
  have hm_le : m ≤ p_ext := ⟨hbc.le, fun t htm ↦ by
    have htm' := (mem_halfOpenTrajDomain_iff m.2.1.2.1).mp htm
    have htc : t ∈ halfOpenTrajDomain σ r c_ext :=
      (mem_halfOpenTrajDomain_iff hy_sol.2.1).mpr ⟨htm'.1, htm'.2.trans hbc⟩
    exact (hxy htm).trans (ite_eq_left_iff.mpr fun hnot ↦ absurd htc hnot).symm⟩
  have hp_ext_S : p_ext ∈ S := Set.mem_ofPred.mpr (hp₀m'.trans hm_le)
  exact not_le_of_gt hbc (hm_max hp_ext_S hm_le).1

/-- **Existence of a noncontinuable Carathéodory solution** (Zorn's lemma): for open $D$,
Carathéodory $f$ on $D$, $r \ge 0$, and $(\sigma, \varphi) \in D$, problem $(P)$ admits a
noncontinuable solution on $[\sigma - r, b)$ for some $b \in \mathbb{R} \cup \{+\infty\}$ with
$\sigma < b$. -/
theorem exists_isNoncontinuableFDESolIco {σ r : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hr : 0 ≤ r) {φ : HistorySpace r N} (hσφ : (σ, φ) ∈ D) :
    ∃ (b : EReal) (x : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f D σ b φ x := by
  obtain ⟨a₀, ha₀, x₀_traj, hx₀_sol⟩ := exists_isCaratheodoryFDESolOn hD hf hr hσφ
  have hx₀_curve : IsCaratheodoryFDESolCurveOn f D σ a₀ φ (extendTraj (by linarith) x₀_traj) :=
    (isCaratheodoryFDESolCurveOn_extendTraj_iff (by linarith)).mpr hx₀_sol
  obtain ⟨b, x, -, -, hmax⟩ := exists_isNoncontinuableFDESolIco_extending hD hf hx₀_curve
  exact ⟨b, x, hmax⟩

/-- **Local uniqueness from uniqueness of the noncontinuable solution**: if $(b_0, x_0)$ is the
unique noncontinuable Carathéodory solution of $(P)$, then every local Carathéodory solution $y$
on $[\sigma - r, \sigma + a]$ ($a > 0$) satisfies $(\sigma + a : \mathrm{EReal}) < b_0$ and
agrees with $x_0$ on $[\sigma - r, \sigma + a]$. -/
theorem eqOn_of_unique_isNoncontinuableFDESolIco {σ r a : ℝ} {N : ℕ} {b₀ : EReal}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {φ : HistorySpace r N} {x₀ y : ℝ → EuclideanSpace ℝ (Fin N)}
    (huniq : ∀ (b : EReal) (z : ℝ → EuclideanSpace ℝ (Fin N)),
      IsNoncontinuableFDESolIco f D σ b φ z →
        b = b₀ ∧ Set.EqOn z x₀ (halfOpenTrajDomain σ r b₀))
    (hy : IsCaratheodoryFDESolCurveOn f D σ a φ y) :
    ((σ + a : ℝ) : EReal) < b₀ ∧ Set.EqOn y x₀ (Set.Icc (σ - r) (σ + a)) := by
  obtain ⟨b, z, hlt, hzy, hz_max⟩ := exists_isNoncontinuableFDESolIco_extending hD hf hy
  obtain ⟨rfl, hzx₀⟩ := huniq b z hz_max
  refine ⟨hlt, fun t ht ↦ (hzy ht).symm.trans (hzx₀ ?_)⟩
  exact (mem_halfOpenTrajDomain_iff hz_max.1.2.1).mpr
    ⟨ht.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr ht.2) hlt⟩

/-- History segment $x_t \in C([-r, 0], \mathbb{R}^N)$ along a half-open Carathéodory solution $x$
on $[\sigma - r, b)$ at any $t \in [\sigma, b)$. -/
def halfOpenHistorySeg {r σ : ℝ} {N : ℕ} {b : EReal}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ b φ x)
    (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < b) : HistorySpace r N :=
  curveHistorySeg (r := r) x t (hx.continuousOn.mono fun u hu ↦
    (mem_halfOpenTrajDomain_iff hx.2.1).mpr
      ⟨by linarith [hu.1, ht.1], lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hu.2) ht.2⟩)

@[simp, grind =]
theorem halfOpenHistorySeg_apply {r σ : ℝ} {N : ℕ} {b : EReal}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ b φ x)
    (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < b) (θ : Set.Icc (-r) 0) :
    halfOpenHistorySeg hx t ht θ = x (t + (θ : ℝ)) := by
  rw [halfOpenHistorySeg, curveHistorySeg_apply]

/-- Along a half-open Carathéodory solution on $[\sigma - r, b)$, $(t, x_t) \in D$ for every
$t \in [\sigma, b)$. -/
theorem halfOpenHistorySeg_mem_domain {r σ : ℝ} {N : ℕ} {b : EReal}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ b φ x)
    (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < b) :
    (t, halfOpenHistorySeg hx t ht) ∈ D := by
  obtain ⟨w, htw, hwb⟩ := exists_between ht.2
  have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe t) htw)
  have hw_ntop : w ≠ ⊤ := ne_top_of_lt hwb
  lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
  rw [EReal.coe_lt_coe_iff] at htw
  have ha : 0 < w - σ := by linarith [ht.1]
  have hsol := hx.2.2 (w - σ) ha (by simpa only [add_sub_cancel] using hwb)
  rw [isCaratheodoryFDESolCurveOn_def] at hsol
  obtain ⟨_, _, hxc, _, hD_mem, _, _⟩ := hsol
  have ht_Icc : t ∈ Set.Icc σ (σ + (w - σ)) := ⟨ht.1, by linarith⟩
  have hmem := hD_mem ⟨t, ht_Icc⟩
  have hseg : curveHistorySeg (r := r) x t
      (hxc.mono (Set.Icc_subset_Icc (by linarith [ht.1]) (by linarith))) =
      halfOpenHistorySeg hx t ht := by
    refine ContinuousMap.ext fun θ ↦ ?_
    simp only [curveHistorySeg_apply, halfOpenHistorySeg_apply]
  rwa [hseg] at hmem

/-- Integral formula $x(t) = x(\sigma) + \int_\sigma^t f(s, x_s)\,ds$ on $[\sigma, b)$ along any
half-open Carathéodory solution on $[\sigma - r, b)$. -/
theorem eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco {r σ : ℝ} {N : ℕ} {b : EReal}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ b φ x)
    {t₁ t₂ : ℝ} (ht₁ : σ ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (ht₂ : (t₂ : EReal) < b) :
    ∃ g : ℝ → EuclideanSpace ℝ (Fin N),
      IntegrableOn g (Set.Icc t₁ t₂) volume ∧
      (∀ s : ℝ, ∀ hs : s ∈ Set.Icc t₁ t₂,
        g s = f (s, halfOpenHistorySeg hx s
          ⟨ht₁.trans hs.1, lt_of_le_of_lt (EReal.coe_le_coe_iff.mpr hs.2) ht₂⟩)) ∧
      x t₂ - x t₁ = ∫ s in t₁..t₂, g s := by
  obtain ⟨w, htw, hwb⟩ := exists_between ht₂
  have hw_nbot : w ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe t₂) htw)
  have hw_ntop : w ≠ ⊤ := ne_top_of_lt hwb
  lift w to ℝ using ⟨hw_ntop, hw_nbot⟩
  rw [EReal.coe_lt_coe_iff] at htw
  have ha : 0 < w - σ := by linarith
  have hsol := (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf).mp
    (hx.2.2 (w - σ) ha (by simpa only [add_sub_cancel] using hwb))
  rcases hsol with ⟨_, _, hxc, hrest⟩
  rcases hrest with ⟨_, hD_x, hint_x⟩
  have hle_w : σ ≤ σ + (w - σ) := by linarith
  let g : ℝ → EuclideanSpace ℝ (Fin N) := fun s ↦
    f (s, curveHistorySeg (r := r) x (Set.projIcc σ (σ + (w - σ)) hle_w s)
      (hxc.mono (Set.Icc_subset_Icc
        (by linarith [(Set.projIcc σ (σ + (w - σ)) hle_w s).2.1])
        (Set.projIcc σ (σ + (w - σ)) hle_w s).2.2)))
  let prodSeg_w : Set.Icc σ (σ + (w - σ)) → ℝ × HistorySpace r N := fun s ↦
    ((s : ℝ), curveHistorySeg (r := r) x (s : ℝ)
      (hxc.mono (Set.Icc_subset_Icc (by linarith [s.2.1]) s.2.2)))
  have hprod_w : Continuous prodSeg_w := continuous_prod_curveHistorySeg hxc
  have hg_int_all : IntegrableOn g (Set.Icc σ (σ + (w - σ))) volume := by
    let γ (s : ℝ) : HistorySpace r N := (prodSeg_w (Set.projIcc σ (σ + (w - σ)) hle_w s)).2
    have hγc : Continuous γ := (continuous_snd.comp hprod_w).comp continuous_projIcc
    refine hf.integrableOn_comp hD hγc.continuousOn fun s hs ↦ ?_
    have hp := Set.projIcc_of_mem hle_w hs
    change (s, γ s) ∈ D
    have hγs : γ s = (prodSeg_w ⟨s, hs⟩).2 := by dsimp only [γ]; rw [hp]
    rw [hγs]; exact hD_x ⟨s, hs⟩
  have hsub_t : Set.Icc t₁ t₂ ⊆ Set.Icc σ (σ + (w - σ)) :=
    Set.Icc_subset_Icc ht₁ (by linarith)
  refine ⟨g, hg_int_all.mono_set hsub_t, fun s hs ↦ ?_, ?_⟩
  · have hp := Set.projIcc_of_mem hle_w (hsub_t hs)
    dsimp only [g]
    congr 2
    refine ContinuousMap.ext fun θ ↦ ?_
    simp only [curveHistorySeg_apply, halfOpenHistorySeg_apply, hp]
  · have hg_ii : IntervalIntegrable g volume σ (σ + (w - σ)) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hle_w).mpr hg_int_all
    have hg_1 : IntervalIntegrable g volume σ t₁ :=
      hg_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le hle_w]; exact ⟨ht₁, by linarith⟩))
    have hg_12 : IntervalIntegrable g volume t₁ t₂ :=
      hg_ii.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hle_w]; exact ⟨ht₁, by linarith⟩)
        (by rw [Set.uIcc_of_le hle_w]; exact ⟨ht₁.trans ht₁₂, by linarith⟩))
    have h1 := hint_x t₁ ⟨ht₁, by linarith⟩
    have h2 := hint_x t₂ ⟨ht₁.trans ht₁₂, by linarith⟩
    have hsplit := intervalIntegral.integral_add_adjacent_intervals hg_1 hg_12
    rw [h2, h1, add_sub_add_left_eq_sub, ← hsplit, add_sub_cancel_left]

private lemma continuousOn_extend_leftLimit {r σ b : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} {φ : HistorySpace r N}
    {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ (b : EReal) φ x)
    (hcauchy : Cauchy (Filter.map x (𝓝[Set.Iio b] b))) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
      Set.EqOn x y (Set.Ico (σ - r) b) ∧
      ContinuousOn y (Set.Icc (σ - r) b) ∧
      ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
        ∀ hyc : ContinuousOn y (Set.Icc (t - r) t),
          curveHistorySeg (r := r) y t hyc = halfOpenHistorySeg hx t ht := by
  obtain ⟨L, hL⟩ := cauchy_iff_exists_le_nhds.mp hcauchy
  classical
  let y : ℝ → EuclideanSpace ℝ (Fin N) := fun u ↦ if u < b then x u else L
  have hxy : Set.EqOn x y (Set.Ico (σ - r) b) := fun u hu ↦
    (ite_eq_left_iff.mpr fun hnot ↦ absurd hu.2 hnot).symm
  have hyc : ContinuousOn y (Set.Icc (σ - r) b) := by
    intro u hu
    rcases hu.2.eq_or_lt with rfl | hlt
    · have hyu : y u = L := ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (lt_irrefl u)
      rw [ContinuousWithinAt, hyu, Metric.tendsto_nhds]
      intro ε hε
      have hev : ∀ᶠ w in 𝓝[Set.Iio u] u, dist (x w) L < ε :=
        Metric.tendsto_nhds.mp hL ε hε
      rw [eventually_nhdsWithin_iff] at hev ⊢
      filter_upwards [hev] with w hw _
      dsimp only [y]
      split_ifs with hwb
      · exact hw hwb
      · simp [hε]
    · have hu_dom : u ∈ halfOpenTrajDomain σ r (b : EReal) :=
        (mem_halfOpenTrajDomain_iff hx.2.1).mpr ⟨hu.1, EReal.coe_lt_coe_iff.mpr hlt⟩
      have hxc_u := hx.continuousOn u hu_dom
      have heq_nhds : x =ᶠ[𝓝[Set.Icc (σ - r) b] u] y := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with w hw
        exact (ite_eq_left_iff.mpr fun hnot ↦ absurd hw hnot).symm
      have hyu : y u = x u := ite_eq_left_iff.mpr fun hnot ↦ absurd hlt hnot
      refine (hxc_u.mono_of_mem_nhdsWithin ?_).congr_of_eventuallyEq heq_nhds.symm hyu
      rw [mem_nhdsWithin]
      refine ⟨Set.Iio b, isOpen_Iio, hlt, fun w ⟨hwb, hw_Icc⟩ ↦ ?_⟩
      exact (mem_halfOpenTrajDomain_iff hx.2.1).mpr ⟨hw_Icc.1, EReal.coe_lt_coe_iff.mpr hwb⟩
  refine ⟨y, hxy, hyc, fun t ht _ ↦ ContinuousMap.ext fun θ ↦ ?_⟩
  rw [curveHistorySeg_apply, halfOpenHistorySeg_apply]
  exact (hxy ⟨by linarith [ht.1, θ.2.1],
    by linarith [EReal.coe_lt_coe_iff.mp ht.2, θ.2.2]⟩).symm

private lemma mem_domain_of_extend_mem_compact {r σ b : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D W : Set (ℝ × HistorySpace r N)} (hW : IsCompact W) (hWD : W ⊆ D)
    {φ : HistorySpace r N} {x y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ (b : EReal) φ x)
    (hmem_W : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      (t, halfOpenHistorySeg hx t ht) ∈ W)
    (hyc' : ContinuousOn y (Set.Icc (σ - r) (σ + (b - σ))))
    (hy_seg : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      ∀ hyc_t : ContinuousOn y (Set.Icc (t - r) t),
        curveHistorySeg (r := r) y t hyc_t = halfOpenHistorySeg hx t ht) :
    ∀ t : Set.Icc σ (σ + (b - σ)),
      ((t : ℝ), curveHistorySeg (r := r) y (t : ℝ)
        (hyc'.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D := by
  have hσb : σ < b := EReal.coe_lt_coe_iff.mp hx.2.1
  let prodSeg : Set.Icc σ (σ + (b - σ)) → ℝ × HistorySpace r N := fun t ↦
    ((t : ℝ), curveHistorySeg (r := r) y (t : ℝ)
      (hyc'.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))
  have hprodSeg_cont : Continuous prodSeg := continuous_prod_curveHistorySeg hyc'
  intro t
  have ht_b : (t : ℝ) ≤ b := by linarith [t.2.2]
  rcases ht_b.eq_or_lt with htb | htb
  · let s_seq' : ℕ → Set.Icc σ (σ + (b - σ)) := fun n ↦
      ⟨b - (b - σ) / ((n : ℝ) + 2), ⟨by
        have hle : (b - σ) / ((n : ℝ) + 2) ≤ b - σ := div_le_self (by linarith) (by linarith)
        linarith, by
        have hpos : 0 < (b - σ) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith⟩⟩
    have hs_tend' : Tendsto s_seq' atTop (𝓝 ⟨b, ⟨hσb.le, by linarith⟩⟩) := by
      rw [tendsto_subtype_rng]
      change Tendsto (fun n : ℕ ↦ b - (b - σ) / ((n : ℝ) + 2)) atTop (𝓝 b)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt ((b - σ) / ε)
      refine ⟨M, fun n hn ↦ ?_⟩
      rw [Real.dist_eq, show (b - (b - σ) / ((n : ℝ) + 2)) - b =
        -((b - σ) / ((n : ℝ) + 2)) by ring, abs_neg,
        abs_of_pos (div_pos (by linarith) (by positivity)), div_lt_iff₀ (by positivity)]
      have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1 : b - σ < ε * (M : ℝ) := by have := (div_lt_iff₀ hε).mp hM; linarith
      nlinarith
    have hW_seq : ∀ n, prodSeg (s_seq' n) ∈ W := fun n ↦ by
      have hlt_n : (s_seq' n : ℝ) < b := by
        dsimp only [s_seq']
        have hpos : 0 < (b - σ) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
        linarith
      have hst : σ ≤ (s_seq' n : ℝ) ∧ ((s_seq' n : ℝ) : EReal) < (b : EReal) :=
        ⟨(s_seq' n).2.1, EReal.coe_lt_coe_iff.mpr hlt_n⟩
      dsimp only [prodSeg]
      rw [hy_seg (s_seq' n : ℝ) hst _]
      exact hmem_W (s_seq' n : ℝ) hst
    have hmem_Wb : prodSeg ⟨b, ⟨hσb.le, by linarith⟩⟩ ∈ W :=
      hW.isClosed.mem_of_tendsto (hprodSeg_cont.continuousAt.tendsto.comp hs_tend')
        (Eventually.of_forall hW_seq)
    have hpt : t = ⟨b, ⟨hσb.le, by linarith⟩⟩ := Subtype.ext htb
    rw [hpt]
    exact hWD hmem_Wb
  · have hst : σ ≤ (t : ℝ) ∧ ((t : ℝ) : EReal) < (b : EReal) :=
      ⟨t.2.1, EReal.coe_lt_coe_iff.mpr htb⟩
    change prodSeg t ∈ D
    dsimp only [prodSeg]
    rw [hy_seg (t : ℝ) hst _]
    exact hWD (hmem_W (t : ℝ) hst)

private lemma solCurveOn_integral_of_extend {r σ b : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {φ : HistorySpace r N} {x y : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ (b : EReal) φ x)
    (hle_b : σ ≤ σ + (b - σ))
    (hxy : Set.EqOn x y (Set.Ico (σ - r) b))
    (hyc' : ContinuousOn y (Set.Icc (σ - r) (σ + (b - σ))))
    (hy_seg : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      ∀ hyc_t : ContinuousOn y (Set.Icc (t - r) t),
        curveHistorySeg (r := r) y t hyc_t = halfOpenHistorySeg hx t ht)
    (hy_D : ∀ t : Set.Icc σ (σ + (b - σ)),
      ((t : ℝ), curveHistorySeg (r := r) y (t : ℝ)
        (hyc'.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2))) ∈ D) :
    ∀ t ∈ Set.Icc σ (σ + (b - σ)),
      y t = y σ + ∫ s in σ..t,
        f (s, curveHistorySeg (r := r) y (Set.projIcc σ (σ + (b - σ)) hle_b s)
          (hyc'.mono (Set.Icc_subset_Icc
            (by linarith [(Set.projIcc σ (σ + (b - σ)) hle_b s).2.1])
            (Set.projIcc σ (σ + (b - σ)) hle_b s).2.2))) := by
  have hr : 0 ≤ r := hx.1
  have hσb : σ < b := EReal.coe_lt_coe_iff.mp hx.2.1
  let prodSeg : Set.Icc σ (σ + (b - σ)) → ℝ × HistorySpace r N := fun t ↦
    ((t : ℝ), curveHistorySeg (r := r) y (t : ℝ)
      (hyc'.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))
  have hprodSeg_cont : Continuous prodSeg := continuous_prod_curveHistorySeg hyc'
  let gy (s : ℝ) : EuclideanSpace ℝ (Fin N) :=
    f (s, curveHistorySeg (r := r) y (Set.projIcc σ (σ + (b - σ)) hle_b s)
      (hyc'.mono (Set.Icc_subset_Icc
        (by linarith [(Set.projIcc σ (σ + (b - σ)) hle_b s).2.1])
        (Set.projIcc σ (σ + (b - σ)) hle_b s).2.2)))
  have hgy_int : IntegrableOn gy (Set.Icc σ (σ + (b - σ))) volume := by
    let γy (s : ℝ) : HistorySpace r N := (prodSeg (Set.projIcc σ (σ + (b - σ)) hle_b s)).2
    have hγy_c : Continuous γy := (continuous_snd.comp hprodSeg_cont).comp continuous_projIcc
    refine hf.integrableOn_comp hD hγy_c.continuousOn fun s hs ↦ ?_
    have hp := Set.projIcc_of_mem hle_b hs
    change (s, γy s) ∈ D
    have hγs : γy s = (prodSeg ⟨s, hs⟩).2 := by dsimp only [γy]; rw [hp]
    rw [hγs]; exact hy_D ⟨s, hs⟩
  have hgy_ii : IntervalIntegrable gy volume σ (σ + (b - σ)) :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hle_b).mpr hgy_int
  have hy_lt : ∀ u ∈ Set.Ico σ b, y u = y σ + ∫ s in σ..u, gy s := by
    intro u hu
    obtain ⟨g, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco hD hf hx le_rfl hu.1
        (EReal.coe_lt_coe_iff.mpr hu.2)
    rw [← hxy ⟨by linarith [hu.1], hu.2⟩, ← hxy ⟨by linarith, hσb⟩]
    rw [eq_add_of_sub_eq' hdiff]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le hu.1] at hs
    have hs_co : s ∈ Set.Ico σ b := ⟨hs.1, hs.2.trans_lt hu.2⟩
    have hs_b : s ∈ Set.Icc σ (σ + (b - σ)) := ⟨hs.1, by linarith [hs_co.2]⟩
    have hp := Set.projIcc_of_mem hle_b hs_b
    rw [hg_eq s hs, ← hy_seg s ⟨hs_co.1, EReal.coe_lt_coe_iff.mpr hs_co.2⟩
      (hyc'.mono (Set.Icc_subset_Icc (by linarith [hs_co.1]) (by linarith [hs_co.2])))]
    dsimp only [gy]
    congr 2
    refine ContinuousMap.ext fun θ ↦ ?_
    simp only [curveHistorySeg_apply, hp]
  intro t ht
  have ht_b : t ≤ b := by linarith [ht.2]
  rcases ht_b.eq_or_lt with rfl | htb
  · have hprim_cont : ContinuousOn (fun u : ℝ ↦ y σ + ∫ s in σ..u, gy s) (Set.Icc σ t) := by
      have hc_int : ContinuousOn (fun u : ℝ ↦ ∫ s in σ..u, gy s)
          (Set.uIcc σ (σ + (t - σ))) :=
        (hgy_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
      rw [Set.uIcc_of_le hle_b, add_sub_cancel] at hc_int
      exact continuousOn_const.add hc_int
    have hy_cont_Icc : ContinuousOn y (Set.Icc σ t) :=
      hyc'.mono (Set.Icc_subset_Icc (by linarith) (by linarith))
    let u_seq : ℕ → ℝ := fun n ↦ t - (t - σ) / ((n : ℝ) + 2)
    have hu_mem : ∀ n, u_seq n ∈ Set.Ico σ t := fun n ↦ ⟨by
      dsimp only [u_seq]
      have hle : (t - σ) / ((n : ℝ) + 2) ≤ t - σ := div_le_self (by linarith) (by linarith)
      linarith, by
      dsimp only [u_seq]
      have hpos : 0 < (t - σ) / ((n : ℝ) + 2) := div_pos (by linarith) (by positivity)
      linarith⟩
    have hu_tend : Tendsto u_seq atTop (𝓝[Set.Icc σ t] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n ↦ ⟨(hu_mem n).1, (hu_mem n).2.le⟩⟩
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_gt ((t - σ) / ε)
      refine ⟨M, fun n hn ↦ ?_⟩
      dsimp only [u_seq]
      rw [Real.dist_eq, show (t - (t - σ) / ((n : ℝ) + 2)) - t =
        -((t - σ) / ((n : ℝ) + 2)) by ring, abs_neg,
        abs_of_pos (div_pos (by linarith) (by positivity)), div_lt_iff₀ (by positivity)]
      have hMn : (M : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
      have h1 : t - σ < ε * (M : ℝ) := by have := (div_lt_iff₀ hε).mp hM; linarith
      nlinarith
    have h_lhs := (hy_cont_Icc t ⟨hσb.le, le_rfl⟩).tendsto.comp hu_tend
    have h_rhs := (hprim_cont t ⟨hσb.le, le_rfl⟩).tendsto.comp hu_tend
    have heq_seq : (y ∘ u_seq) = (fun u ↦ y σ + ∫ s in σ..u, gy s) ∘ u_seq :=
      funext fun n ↦ hy_lt (u_seq n) (hu_mem n)
    exact tendsto_nhds_unique h_lhs (heq_seq ▸ h_rhs)
  · exact hy_lt t ⟨ht.1, htb⟩

/-- **Extension to the closed endpoint when $(t, x_t)$ remains in a compact subset of $D$**: if
$x$ is a Carathéodory solution on $[\sigma - r, b)$ with finite endpoint $b \in \mathbb{R}$ and
$(t, x_t)$ lies in a compact set $W \subseteq D$ for all $t \in [\sigma, b)$, then $x$ extends to
$[\sigma - r, b]$ as a Carathéodory solution on $[\sigma - r, b]$. -/
theorem exists_solCurveOn_of_mem_compact {r σ b : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D W : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hW : IsCompact W) (hWD : W ⊆ D)
    {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hx : IsCaratheodoryFDESolCurveIco f D σ (b : EReal) φ x)
    (hmem_W : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      (t, halfOpenHistorySeg hx t ht) ∈ W) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin N),
      Set.EqOn x y (Set.Ico (σ - r) b) ∧
      IsCaratheodoryFDESolCurveOn f D σ (b - σ) φ y := by
  have hr : 0 ≤ r := hx.1
  have hσb : σ < b := EReal.coe_lt_coe_iff.mp hx.2.1
  obtain ⟨U, hU_open, hWU, m, hm_int, hm_bound⟩ :=
    hf.exists_open_nhds_and_integrable_of_isCompact hW hWD
  have hm_ii : IntervalIntegrable (fun s ↦ |m s|) volume σ b := hm_int.norm.intervalIntegrable
  let P : ℝ → ℝ := fun t ↦ ∫ s in σ..t, |m s|
  have hP_cont : ContinuousOn P (Set.Icc σ b) := by
    rw [← Set.uIcc_of_le hσb.le]
    exact (hm_ii.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc).continuousOn
  have hP_uc : UniformContinuousOn P (Set.Icc σ b) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hP_cont
  have hx_diff : ∀ t₁ t₂ : ℝ, σ ≤ t₁ → t₁ ≤ t₂ → t₂ < b →
      ‖x t₂ - x t₁‖ ≤ P t₂ - P t₁ := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    obtain ⟨g, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco hD hf hx ht₁ ht₁₂
        (EReal.coe_lt_coe_iff.mpr ht₂)
    rw [hdiff]
    have hm_1 : IntervalIntegrable (fun s ↦ |m s|) volume σ t₁ :=
      hm_ii.mono_set (Set.uIcc_subset_uIcc left_mem_uIcc
        (by rw [Set.uIcc_of_le hσb.le]; exact ⟨ht₁, ht₁₂.trans ht₂.le⟩))
    have hm_12 : IntervalIntegrable (fun s ↦ |m s|) volume t₁ t₂ :=
      hm_ii.mono_set (Set.uIcc_subset_uIcc
        (by rw [Set.uIcc_of_le hσb.le]; exact ⟨ht₁, ht₁₂.trans ht₂.le⟩)
        (by rw [Set.uIcc_of_le hσb.le]; exact ⟨ht₁.trans ht₁₂, ht₂.le⟩))
    have hP_sub : P t₂ - P t₁ = ∫ s in t₁..t₂, |m s| := by
      dsimp only [P]; linarith [intervalIntegral.integral_add_adjacent_intervals hm_1 hm_12]
    rw [hP_sub]
    refine intervalIntegral.norm_integral_le_of_norm_le ht₁₂ ?_ hm_12
    exact Eventually.of_forall fun s hs ↦ by
      have hs_Icc : s ∈ Set.Icc t₁ t₂ := ⟨hs.1.le, hs.2⟩
      rw [hg_eq s hs_Icc]
      have hW_s := hmem_W s ⟨ht₁.trans hs_Icc.1,
        EReal.coe_lt_coe_iff.mpr (hs_Icc.2.trans_lt ht₂)⟩
      exact (hm_bound.2 _ (hWU hW_s)).trans (le_abs_self _)
  have hcauchy : Cauchy (Filter.map x (𝓝[Set.Iio b] b)) := by
    have hne : Filter.NeBot (𝓝[Set.Iio b] b) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Iio]; exact le_rfl)
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, hP_δ⟩ := Metric.uniformContinuousOn_iff.mp hP_uc ε hε
    refine ⟨x '' Set.Ioo (max σ (b - δ / 2)) b, Filter.image_mem_map ?_,
      fun u ⟨t₁, ht₁, hu⟩ v ⟨t₂, ht₂, hv⟩ ↦ ?_⟩
    · rw [mem_nhdsWithin]
      refine ⟨Set.Ioi (max σ (b - δ / 2)), isOpen_Ioi, max_lt hσb (by linarith),
        fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2⟩⟩
    · subst hu hv
      have ht₁_Icc : t₁ ∈ Set.Icc σ b := ⟨(le_max_left _ _).trans ht₁.1.le, ht₁.2.le⟩
      have ht₂_Icc : t₂ ∈ Set.Icc σ b := ⟨(le_max_left _ _).trans ht₂.1.le, ht₂.2.le⟩
      have hdist_t : dist t₁ t₂ < δ := by
        rw [Real.dist_eq]
        have h1 : b - δ / 2 < t₁ := (le_max_right _ _).trans_lt ht₁.1
        have h2 : b - δ / 2 < t₂ := (le_max_right _ _).trans_lt ht₂.1
        exact abs_lt.mpr ⟨by linarith [ht₁.2, ht₂.2], by linarith [ht₁.2, ht₂.2]⟩
      have hP_lt := hP_δ t₁ ht₁_Icc t₂ ht₂_Icc hdist_t
      rw [Real.dist_eq] at hP_lt
      rcases le_total t₁ t₂ with hle | hle
      · rw [dist_comm, dist_eq_norm]
        exact (hx_diff t₁ t₂ ht₁_Icc.1 hle ht₂.2).trans_lt ((le_abs_self _).trans_lt
          (by rwa [abs_sub_comm] at hP_lt))
      · rw [dist_eq_norm]
        exact (hx_diff t₂ t₁ ht₂_Icc.1 hle ht₁.2).trans_lt ((le_abs_self _).trans_lt hP_lt)
  obtain ⟨y, hxy, hyc, hy_seg⟩ := continuousOn_extend_leftLimit hx hcauchy
  have hyc' : ContinuousOn y (Set.Icc (σ - r) (σ + (b - σ))) := by
    simpa only [add_sub_cancel] using hyc
  have hy_D := mem_domain_of_extend_mem_compact hW hWD hx hmem_W hyc' hy_seg
  refine ⟨y, hxy, (isCaratheodoryFDESolCurveOn_iff_eq_add_intervalIntegral hD hf).mpr
    ⟨hr, sub_pos.mpr hσb, hyc', ?_, hy_D,
      fun t ht ↦ solCurveOn_integral_of_extend hD hf hx (by linarith) hxy hyc' hy_seg hy_D t ht⟩⟩
  obtain ⟨w, hσw, hwb⟩ := exists_between hσb
  have hsol_w := hx.2.2 (w - σ) (sub_pos.mpr hσw) (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [isCaratheodoryFDESolCurveOn_def] at hsol_w
  rcases hsol_w with ⟨_, _, hxc_w, hinit_w, _, _, _⟩
  rw [← hinit_w]
  exact curveHistorySeg_congr _ _ fun u hu ↦ (hxy ⟨hu.1, hu.2.trans_lt hσb⟩).symm

/-- **Escape from compact subsets of $D$ for finite-time noncontinuable solutions**: if $x$ is a
noncontinuable Carathéodory solution on $[\sigma - r, b)$ with finite endpoint $b \in \mathbb{R}$,
then there exists no compact subset $W \subseteq D$ containing $(t, x_t)$ for all
$t \in [\sigma, b)$. -/
theorem not_exists_compact_subset_of_isNoncontinuableFDESolIco {r σ b : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hmax : IsNoncontinuableFDESolIco f D σ (b : EReal) φ x) :
    ¬ ∃ W : Set (ℝ × HistorySpace r N), IsCompact W ∧ W ⊆ D ∧
        ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
          (t, halfOpenHistorySeg hmax.sol t ht) ∈ W := by
  rintro ⟨W, hW, hWD, hmem_W⟩
  exact not_exists_solCurveOn_of_isNoncontinuableFDESolIco hD hf hmax
    (exists_solCurveOn_of_mem_compact hD hf hW hWD hmax.sol hmem_W)

/-- **Boundary convergence under boundedness along $(t, x_t)$**: if $x$ is a noncontinuable
Carathéodory solution on a finite interval $[\sigma - r, b)$ ($\sigma < b < \infty$) and
$\|f(t, x_t)\| \le M$ on $[\sigma, b)$, then $(t, x_t)$ converges as $t \to b^-$ to a boundary
point $(b, \psi) \in \overline{D} \setminus D$. -/
theorem exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco
    {r σ b M : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hmax : IsNoncontinuableFDESolIco f D σ (b : EReal) φ x)
    (hbdd : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      ‖f (t, halfOpenHistorySeg hmax.sol t ht)‖ ≤ M) :
    ∃ ψ : HistorySpace r N,
      (b, ψ) ∈ closure D \ D ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
        b - δ < t → dist (t, halfOpenHistorySeg hmax.sol t ht) (b, ψ) < ε := by
  have hr : 0 ≤ r := hmax.1.1
  have hσb : σ < b := EReal.coe_lt_coe_iff.mp hmax.1.2.1
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hbdd σ ⟨le_rfl, hmax.1.2.1⟩)
  have hx_lip : ∀ t₁ t₂ : ℝ, σ ≤ t₁ → t₁ ≤ t₂ → t₂ < b →
      ‖x t₂ - x t₁‖ ≤ M * (t₂ - t₁) := by
    intro t₁ t₂ ht₁ ht₁₂ ht₂
    obtain ⟨g, _, hg_eq, hdiff⟩ :=
      eq_add_intervalIntegral_of_isCaratheodoryFDESolCurveIco hD hf hmax.1 ht₁ ht₁₂
        (EReal.coe_lt_coe_iff.mpr ht₂)
    rw [hdiff]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M)
      (a := t₁) (b := t₂) (f := g) fun s hs ↦ by
        rw [Set.uIoc_of_le ht₁₂] at hs
        have hs_Icc : s ∈ Set.Icc t₁ t₂ := ⟨hs.1.le, hs.2⟩
        rw [hg_eq s hs_Icc]
        exact hbdd s ⟨ht₁.trans hs_Icc.1, EReal.coe_lt_coe_iff.mpr (hs_Icc.2.trans_lt ht₂)⟩
    rwa [abs_of_nonneg (sub_nonneg.mpr ht₁₂)] at hb
  have hcauchy : Cauchy (Filter.map x (𝓝[Set.Iio b] b)) := by
    have hne : Filter.NeBot (𝓝[Set.Iio b] b) := mem_closure_iff_nhdsWithin_neBot.mp
      (by rw [closure_Iio]; exact le_rfl)
    rw [Metric.cauchy_iff]
    refine ⟨Filter.map_neBot, fun ε hε ↦ ?_⟩
    let δ := ε / (M + 1)
    have hδ : 0 < δ := div_pos hε (by positivity)
    refine ⟨x '' Set.Ioo (max σ (b - δ / 2)) b, Filter.image_mem_map ?_,
      fun u ⟨t₁, ht₁, hu⟩ v ⟨t₂, ht₂, hv⟩ ↦ ?_⟩
    · rw [mem_nhdsWithin]
      refine ⟨Set.Ioi (max σ (b - δ / 2)), isOpen_Ioi, max_lt hσb (by linarith),
        fun w ⟨hw1, hw2⟩ ↦ ⟨hw1, hw2⟩⟩
    · subst hu hv
      have ht₁_σ : σ ≤ t₁ := (le_max_left _ _).trans ht₁.1.le
      have ht₂_σ : σ ≤ t₂ := (le_max_left _ _).trans ht₂.1.le
      have h1 : b - δ / 2 < t₁ := (le_max_right _ _).trans_lt ht₁.1
      have h2 : b - δ / 2 < t₂ := (le_max_right _ _).trans_lt ht₂.1
      rcases le_total t₁ t₂ with hle | hle
      · rw [dist_comm, dist_eq_norm]
        have hd : t₂ - t₁ < δ := by linarith [ht₂.2]
        calc ‖x t₂ - x t₁‖
          _ ≤ M * (t₂ - t₁) := hx_lip t₁ t₂ ht₁_σ hle ht₂.2
          _ ≤ M * δ := mul_le_mul_of_nonneg_left hd.le hM_nn
          _ < (M + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
          _ = ε := mul_div_cancel₀ ε (by positivity)
      · rw [dist_eq_norm]
        have hd : t₁ - t₂ < δ := by linarith [ht₁.2]
        calc ‖x t₁ - x t₂‖
          _ ≤ M * (t₁ - t₂) := hx_lip t₂ t₁ ht₂_σ hle ht₁.2
          _ ≤ M * δ := mul_le_mul_of_nonneg_left hd.le hM_nn
          _ < (M + 1) * δ := mul_lt_mul_of_pos_right (by linarith) hδ
          _ = ε := mul_div_cancel₀ ε (by positivity)
  obtain ⟨y, _, hyc, hy_seg⟩ := continuousOn_extend_leftLimit hmax.1 hcauchy
  have hyc' : ContinuousOn y (Set.Icc (σ - r) (σ + (b - σ))) := by
    simpa only [add_sub_cancel] using hyc
  let ψ : HistorySpace r N :=
    curveHistorySeg (r := r) y b (hyc.mono (Set.Icc_subset_Icc (by linarith) le_rfl))
  let prodSeg : Set.Icc σ (σ + (b - σ)) → ℝ × HistorySpace r N := fun t ↦
    ((t : ℝ), curveHistorySeg (r := r) y (t : ℝ)
      (hyc'.mono (Set.Icc_subset_Icc (by linarith [t.2.1]) t.2.2)))
  have hprodSeg_cont : Continuous prodSeg := continuous_prod_curveHistorySeg hyc'
  have htend_bψ : ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      b - δ < t → dist (t, halfOpenHistorySeg hmax.1 t ht) (b, ψ) < ε := by
    intro ε hε
    have hc_at : ContinuousAt prodSeg ⟨b, ⟨hσb.le, by linarith⟩⟩ := hprodSeg_cont.continuousAt
    obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hc_at ε hε
    refine ⟨δ, hδ, fun t ht htb ↦ ?_⟩
    have hlt : t < b := EReal.coe_lt_coe_iff.mp ht.2
    have hd : dist (⟨t, ⟨ht.1, by linarith⟩⟩ : Set.Icc σ (σ + (b - σ)))
        ⟨b, ⟨hσb.le, by linarith⟩⟩ < δ := by
      change dist t b < δ
      rw [Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      linarith
    have hdist := hball hd
    have hseg_t : prodSeg ⟨t, ⟨ht.1, by linarith⟩⟩ = (t, halfOpenHistorySeg hmax.1 t ht) := by
      ext
      · rfl
      · simp only [prodSeg, hy_seg t ht _]
    have hseg_b : prodSeg ⟨b, ⟨hσb.le, by linarith⟩⟩ = (b, ψ) := by
      ext
      · rfl
      · simp only [prodSeg, ψ, curveHistorySeg_apply]
    rwa [hseg_t, hseg_b] at hdist
  have hbψ_cl : (b, ψ) ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨δ, hδ, hconv⟩ := htend_bψ ε hε
    let t₀ := max σ (b - δ / 2)
    have ht₀_lt : t₀ < b := max_lt hσb (by linarith)
    have ht₀ : σ ≤ t₀ ∧ (t₀ : EReal) < (b : EReal) :=
      ⟨le_max_left _ _, EReal.coe_lt_coe_iff.mpr ht₀_lt⟩
    refine ⟨(t₀, halfOpenHistorySeg hmax.1 t₀ ht₀),
      halfOpenHistorySeg_mem_domain hmax.1 t₀ ht₀, ?_⟩
    rw [dist_comm]
    exact hconv t₀ ht₀ (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  have hbψ_not_D : (b, ψ) ∉ D := by
    intro hbψ_D
    let W : Set (ℝ × HistorySpace r N) := Set.range prodSeg
    have hW_compact : IsCompact W := isCompact_range hprodSeg_cont
    have hWD : W ⊆ D := by
      rintro _ ⟨⟨s, hs⟩, rfl⟩
      have hs_b : s ≤ b := by linarith [hs.2]
      rcases hs_b.eq_or_lt with rfl | hslt
      · have hseg_s : prodSeg ⟨s, hs⟩ = (s, ψ) := by
          ext; · rfl
          · simp only [prodSeg, ψ, curveHistorySeg_apply]
        rw [hseg_s]; exact hbψ_D
      · have hst : σ ≤ s ∧ (s : EReal) < (b : EReal) := ⟨hs.1, EReal.coe_lt_coe_iff.mpr hslt⟩
        have hseg_s : prodSeg ⟨s, hs⟩ = (s, halfOpenHistorySeg hmax.1 s hst) := by
          ext; · rfl
          · simp only [prodSeg, hy_seg s hst _]
        rw [hseg_s]; exact halfOpenHistorySeg_mem_domain hmax.1 s hst
    have hmem_W : ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
        (t, halfOpenHistorySeg hmax.1 t ht) ∈ W := by
      intro t ht
      refine ⟨⟨t, ⟨ht.1, by linarith [EReal.coe_lt_coe_iff.mp ht.2]⟩⟩, ?_⟩
      ext; · rfl
      · simp only [prodSeg, hy_seg t ht _]
    exact not_exists_compact_subset_of_isNoncontinuableFDESolIco hD hf hmax
      ⟨W, hW_compact, hWD, hmem_W⟩
  exact ⟨ψ, ⟨hbψ_cl, hbψ_not_D⟩, htend_bψ⟩

/-- **Alternative / boundary convergence when $f$ is bounded on $D \cap (\text{bounded})$**: if $f$
maps bounded subsets of $D$ to bounded sets in $\mathbb{R}^N$, and $x$ is a noncontinuable
Carathéodory solution on a finite interval $[\sigma - r, b)$ ($\sigma < b < \infty$), then either
$\sup_{t \in [\sigma, b)} \|x_t\| = +\infty$ (norm blow-up on $[\sigma, b)$) or $(t, x_t)$
converges as $t \to b^-$ to a boundary point $(b, \psi) \in \overline{D} \setminus D$. -/
theorem norm_unbounded_or_tendsto_closure_diff_of_bddOnBounded
    {r σ b : ℝ} {N : ℕ}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hf_bdd : ∀ B : Set (ℝ × HistorySpace r N), Bornology.IsBounded B →
      B ⊆ D → ∃ M : ℝ, ∀ p ∈ B, ‖f p‖ ≤ M)
    {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hmax : IsNoncontinuableFDESolIco f D σ (b : EReal) φ x) :
    (∀ R : ℝ, ∃ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      R < ‖halfOpenHistorySeg hmax.sol t ht‖) ∨
    (∃ ψ : HistorySpace r N,
      (b, ψ) ∈ closure D \ D ∧
      ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
        b - δ < t → dist (t, halfOpenHistorySeg hmax.sol t ht) (b, ψ) < ε) := by
  by_cases hunb : ∀ R : ℝ, ∃ (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal)),
      R < ‖halfOpenHistorySeg hmax.1 t ht‖
  · exact Or.inl hunb
  · push Not at hunb
    obtain ⟨R, hR⟩ := hunb
    let B : Set (ℝ × HistorySpace r N) :=
      {(t, halfOpenHistorySeg hmax.1 t ht) | (t : ℝ) (ht : σ ≤ t ∧ (t : EReal) < (b : EReal))}
    have hB_sub : B ⊆ D := by
      rintro _ ⟨t, ht, rfl⟩
      exact halfOpenHistorySeg_mem_domain hmax.1 t ht
    have hB_bdd : Bornology.IsBounded B := by
      rw [Metric.isBounded_iff_subset_closedBall (σ, 0)]
      refine ⟨max (b - σ) (max R 0), ?_⟩
      rintro _ ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
      have hlt : t < b := EReal.coe_lt_coe_iff.mp ht.2
      refine ⟨?_, ?_⟩
      · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
        exact (by linarith : t - σ ≤ b - σ).trans (le_max_left _ _)
      · rw [dist_zero_right]
        exact ((hR t ht).trans (le_max_left R 0)).trans (le_max_right _ _)
    obtain ⟨M, hM⟩ := hf_bdd B hB_bdd hB_sub
    exact Or.inr (exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco hD hf hmax
      fun t ht ↦ hM _ ⟨t, ht, rfl⟩)

/-- **Finite-time and boundary convergence when $\overline{D}$ is compact (or bounded) and $f$ is
bounded on bounded subsets of $D$**: if $\overline{D}$ is compact (in particular bounded) and $f$
maps bounded subsets of $D$ to bounded sets in $\mathbb{R}^N$, then for every noncontinuable
Carathéodory solution $x$ on $[\sigma - r, b)$, the endpoint $b$ is finite ($b \ne \top$) and
$(t, x_t)$ converges as $t \to b^-$ to a boundary point $(b, \psi) \in \overline{D} \setminus D$. -/
theorem ne_top_and_tendsto_closure_diff_of_isCompact_closure
    {r σ : ℝ} {N : ℕ} {b : EReal}
    {f : ℝ × HistorySpace r N → EuclideanSpace ℝ (Fin N)}
    {D : Set (ℝ × HistorySpace r N)} (hD : IsOpen D) (hf : IsCaratheodoryOn f D)
    (hD_cpt : IsCompact (closure D))
    (hf_bdd : ∀ B : Set (ℝ × HistorySpace r N), Bornology.IsBounded B →
      B ⊆ D → ∃ M : ℝ, ∀ p ∈ B, ‖f p‖ ≤ M)
    {φ : HistorySpace r N} {x : ℝ → EuclideanSpace ℝ (Fin N)}
    (hmax : IsNoncontinuableFDESolIco f D σ b φ x) :
    ∃ b₀ : ℝ, b = (b₀ : EReal) ∧ σ < b₀ ∧
      ∃ ψ : HistorySpace r N,
        (b₀, ψ) ∈ closure D \ D ∧
        ∀ ε > 0, ∃ δ > 0, ∀ (t : ℝ)
          (ht : σ ≤ t ∧ (t : EReal) < b),
          b₀ - δ < t → dist (t, halfOpenHistorySeg hmax.sol t ht) (b₀, ψ) < ε := by
  have hD_bdd : Bornology.IsBounded D := hD_cpt.isBounded.subset subset_closure
  have hb_ne_top : b ≠ ⊤ := by
    intro htop
    obtain ⟨R, hR⟩ := Metric.isBounded_iff_subset_closedBall (σ, φ) |>.mp hD_bdd
    let t₁ := σ + max R 0 + 1
    have ht₁ : σ ≤ t₁ ∧ (t₁ : EReal) < b := by
      rw [htop]
      refine ⟨by have : 0 ≤ max R 0 := le_max_right R 0; linarith, EReal.coe_lt_top t₁⟩
    have hmem := hR (halfOpenHistorySeg_mem_domain hmax.1 t₁ ht₁)
    rw [Metric.mem_closedBall, Prod.dist_eq] at hmem
    have hd : dist t₁ σ ≤ R := (le_max_left _ _).trans hmem
    have hd' : |t₁ - σ| ≤ R := by rwa [Real.dist_eq] at hd
    rw [abs_of_nonneg (by dsimp only [t₁]; have : 0 ≤ max R 0 := le_max_right R 0; linarith)]
      at hd'
    dsimp only [t₁] at hd'
    linarith [le_max_left R 0]
  have hb_ne_bot : b ≠ ⊥ := ne_bot_of_gt (lt_trans (EReal.bot_lt_coe σ) hmax.1.2.1)
  lift b to ℝ using ⟨hb_ne_top, hb_ne_bot⟩
  have hσb : σ < b := EReal.coe_lt_coe_iff.mp hmax.1.2.1
  obtain ⟨M, hM⟩ := hf_bdd D hD_bdd Subset.rfl
  obtain ⟨ψ, hbψ, htend⟩ :=
    exists_tendsto_closure_diff_of_bdd_along_of_isNoncontinuableFDESolIco hD hf hmax
      fun t ht ↦ hM _ (halfOpenHistorySeg_mem_domain hmax.1 t ht)
  exact ⟨b, rfl, hσb, ψ, hbψ, htend⟩

end Papers.arxiv_1703_10014
