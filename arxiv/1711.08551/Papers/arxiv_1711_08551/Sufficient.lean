module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nguyen Van Tuyen, Jen-Chih Yao, Ching-Feng
   Wen, "A note on approximate Karush-Kuhn-Tucker conditions in locally Lipschitz multiobjective
   optimization", arXiv:1711.08551v2, https://arxiv.org/abs/1711.08551v2, DOI:
   https://doi.org/10.1007/s11590-018-1261-y. Original paper copyright (c) 2017 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_1711_08551.Defs
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Optimization.VariationalAnalysis.ClarkeCalculus
import PaperLib.Optimization.VariationalAnalysis.MordukhovichCalculus
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Real
import Mathlib.Topology.Sequences

/-!
# Sufficient Optimality Conditions for Convex Locally Lipschitz MOPs

Formalizes Theorem 3.2 (the AKKT' sufficient optimality theorem for global weak efficient
solutions of convex multiobjective optimization problems with affine equality constraints) from
Tuyen–Yao–Wen (`arXiv:1711.08551v2`) under standard Lean axioms, together with a concrete
non-vacuity witness on `EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_1711_08551.sufficient_theorem_seq`: if all `f_l` and `g_i` are convex, all `h_j`
  are continuous affine, and `xBar ∈ P.feasibleSet` satisfies `IsAKKTPrimeSeq` and `ConditionSCZ`
  along `(x, lam, mu, tau)`, then `P.IsWeakEfficient xBar`.
- `Papers.arxiv_1711_08551.sufficient_theorem`: existential sequence formulation matching the
  prose statement of Theorem 3.2.
- `Papers.arxiv_1711_08551.exists_nontrivial_sufficient_witness`: concrete non-vacuity witness
  with `p = 2`, `m = 1`, `r = 1`, nonsmooth convex data, infinite feasible set, and an infeasible
  approaching sequence satisfying all hypotheses of `sufficient_theorem_seq`.

## Source correspondence

- Theorem 3.2 (`OPTL-D-17-00448_R2.tex:359-395`): `sufficient_theorem_seq` and
  `sufficient_theorem`.

## Formalization Notes

None.
-/

public section

open Filter Set VariationalAnalysis Multiobjective
open scoped Topology

namespace Papers.arxiv_1711_08551

private lemma affine_eq_add_fderiv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {h : H → ℝ} (hh : ∃ (L : H →L[ℝ] ℝ) (c : ℝ), h = fun z ↦ L z + c) (x y : H) :
    h y = h x + (fderiv ℝ h x) (y - x) := by
  rcases hh with ⟨L, c, rfl⟩
  have hf : HasFDerivAt (fun z ↦ L z + c) L x := L.hasFDerivAt.add_const c
  rw [hf.fderiv, L.map_sub]
  ring

private lemma convex_mordukhovichSubdiffReal_ineq {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {f : H → ℝ} (hf_lip : LocallyLipschitz f) (hf_conv : ConvexOn ℝ univ f)
    {x : H} {ξ : StrongDual ℝ H} (hξ : ξ ∈ mordukhovichSubdiffReal f x) (y : H) :
    f x + ξ (y - x) ≤ f y := by
  have hcont : ContinuousAt f x :=
    (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp hf_lip x).continuousAt
  rw [mordukhovichSubdiffReal_eq_subdifferential_of_convexOn hf_conv hcont,
    TauCeti.mem_subdifferential_coe_iff] at hξ
  simpa only [evalPairing_apply] using hξ y

private lemma exists_near_inf_mPrimeVal {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {p m r : ℕ} (P : Problem H p m r) (x : H)
    (lam : Fin p → ℝ) (mu : Fin m → ℝ) (tau : Fin r → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H),
      (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x) ∧
      (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) ∧
      ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • fderiv ℝ (P.h j) x)‖ <
        P.mPrimeVal x lam mu tau + δ := by
  let S : Set ℝ :=
    {s : ℝ | ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H),
      (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) x) ∧
      (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) x) ∧
      s = ‖(∑ l, lam l • xi l) + (∑ i, mu i • eta i) + (∑ j, tau j • fderiv ℝ (P.h j) x)‖}
  have hxi_ne : ∀ l, (mordukhovichSubdiffReal (P.f l) x).Nonempty := fun l ↦
    nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (P.hf_lip l) x)
  have heta_ne : ∀ i, (mordukhovichSubdiffReal (P.g i) x).Nonempty := fun i ↦
    nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
      (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (P.hg_lip i) x)
  choose xi₀ hxi₀ using hxi_ne
  choose eta₀ heta₀ using heta_ne
  have hS_ne : S.Nonempty := ⟨_, xi₀, eta₀, hxi₀, heta₀, rfl⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ⟨_, _, _, _, hs⟩ ↦ hs ▸ norm_nonneg _⟩
  have hlt : sInf S < P.mPrimeVal x lam mu tau + δ := by
    rw [Problem.mPrimeVal_def]
    exact lt_add_of_pos_right _ hδ
  obtain ⟨s, ⟨xi, eta, hxi, heta, rfl⟩, hs_lt⟩ := (csInf_lt_iff hS_bdd hS_ne).mp hlt
  exact ⟨xi, eta, hxi, heta, hs_lt⟩

private lemma exists_subseq_simplex_limit {p : ℕ} (lam : ℕ → Fin p → ℝ)
    (hlam_nn : ∀ k l, 0 ≤ lam k l) (hlam_sum : ∀ k, (∑ l, lam k l) = 1) :
    ∃ (lamStar : Fin p → ℝ) (φ : ℕ → ℕ),
      StrictMono φ ∧ Tendsto (lam ∘ φ) atTop (𝓝 lamStar) ∧
      (∀ l, 0 ≤ lamStar l) ∧ (∑ l, lamStar l) = 1 := by
  have hmem : ∀ k, lam k ∈ Set.pi univ (fun _ : Fin p ↦ Set.Icc (0 : ℝ) 1) := fun k l _ ↦ by
    refine ⟨hlam_nn k l, ?_⟩
    rw [← hlam_sum k]
    exact Finset.single_le_sum (fun l' _ ↦ hlam_nn k l') (Finset.mem_univ l)
  obtain ⟨lamStar, hlamStar_mem, φ, hφ, hlam_lim⟩ :=
    (isCompact_univ_pi fun _ : Fin p ↦ isCompact_Icc).tendsto_subseq hmem
  have hlamStar_nn : ∀ l, 0 ≤ lamStar l := fun l ↦ (hlamStar_mem l (mem_univ l)).1
  have hsum_lim : Tendsto (fun k ↦ ∑ l, (lam (φ k) l)) atTop (𝓝 (∑ l, lamStar l)) :=
    tendsto_finsetSum Finset.univ fun l _ ↦ (tendsto_pi_nhds.mp hlam_lim) l
  have hsum_eq : (∑ l, lamStar l) = 1 :=
    tendsto_nhds_unique hsum_lim (tendsto_const_nhds.congr fun k ↦ (hlam_sum (φ k)).symm)
  exact ⟨lamStar, φ, hφ, hlam_lim, hlamStar_nn, hsum_eq⟩

/-- **Sufficient optimality condition (Theorem 3.2, `OPTL-D-17-00448_R2.tex:359-395`)**:
if `f_l` and `g_i` are convex on `H`, `h_j` are continuous affine, and `xBar ∈ P.feasibleSet`
satisfies `AKKT'` and `SCZ` with respect to `(x, lam, mu, tau)`, then `xBar` is a global weak
efficient solution of `P`. -/
theorem sufficient_theorem_seq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {p m r : ℕ} (P : Problem H p m r) {xBar : H}
    (hxBar : xBar ∈ P.feasibleSet)
    (hf_conv : ∀ l, ConvexOn ℝ Set.univ (P.f l))
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (P.g i))
    (hh_aff : ∀ j, ∃ (L : H →L[ℝ] ℝ) (c : ℝ), P.h j = fun z ↦ L z + c)
    {x : ℕ → H} {lam : ℕ → Fin p → ℝ} {mu : ℕ → Fin m → ℝ} {tau : ℕ → Fin r → ℝ}
    (hakkt' : P.IsAKKTPrimeSeq xBar x lam mu tau)
    (hscz : P.ConditionSCZ x mu tau) :
    P.IsWeakEfficient xBar := by
  by_contra hnot
  rw [Problem.isWeakEfficient_iff] at hnot
  push Not at hnot
  obtain ⟨xHat, hxHat_feas, hxHat_lt⟩ := hnot hxBar
  rw [Problem.mem_feasibleSet_iff] at hxHat_feas
  obtain ⟨hg_xHat, hh_xHat⟩ := hxHat_feas
  rw [Problem.isAKKTPrimeSeq_iff] at hakkt'
  obtain ⟨hlam_nn, hmu_nn, hx_lim, hm'_lim, hlam_sum, _⟩ := hakkt'
  rw [Problem.conditionSCZ_iff] at hscz
  obtain ⟨lamStar, φ, hφ, hlam_lim, hlamStar_nn, hlamStar_sum⟩ :=
    exists_subseq_simplex_limit lam hlam_nn hlam_sum
  have hex_sub : ∀ k : ℕ, ∃ (xi : Fin p → StrongDual ℝ H) (eta : Fin m → StrongDual ℝ H),
      (∀ l, xi l ∈ mordukhovichSubdiffReal (P.f l) (x k)) ∧
      (∀ i, eta i ∈ mordukhovichSubdiffReal (P.g i) (x k)) ∧
      ‖(∑ l, lam k l • xi l) + (∑ i, mu k i • eta i) +
          (∑ j, tau k j • fderiv ℝ (P.h j) (x k))‖ <
        P.mPrimeVal (x k) (lam k) (mu k) (tau k) + (1 : ℝ) / ((k : ℝ) + 1) :=
    fun k ↦ exists_near_inf_mPrimeVal P (x k) (lam k) (mu k) (tau k) (by positivity)
  choose xi eta hxi heta hnorm_lt using hex_sub
  let w : ℕ → StrongDual ℝ H := fun k ↦
    (∑ l, lam k l • xi k l) + (∑ i, mu k i • eta k i) +
      (∑ j, tau k j • fderiv ℝ (P.h j) (x k))
  let sigma : ℕ → ℝ := fun k ↦ w k (xHat - x k)
  have hw_norm_lim : Tendsto (fun k ↦ ‖w k‖) atTop (𝓝 0) := by
    have hrhs : Tendsto (fun k ↦ P.mPrimeVal (x k) (lam k) (mu k) (tau k) +
        (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) := by
      simpa using hm'_lim.add tendsto_one_div_add_atTop_nhds_zero_nat
    exact squeeze_zero (fun k ↦ norm_nonneg _) (fun k ↦ (hnorm_lt k).le) hrhs
  have hsigma_lim : Tendsto sigma atTop (𝓝 0) := by
    have hdiff_norm : Tendsto (fun k ↦ ‖xHat - x k‖) atTop (𝓝 ‖xHat - xBar‖) :=
      ((tendsto_const_nhds (x := xHat)).sub hx_lim).norm
    have hbd : ∀ k, ‖sigma k‖ ≤ ‖w k‖ * ‖xHat - x k‖ := fun k ↦ (w k).le_opNorm (xHat - x k)
    exact tendsto_zero_iff_norm_tendsto_zero.2
      (squeeze_zero (fun k ↦ norm_nonneg _) hbd (by simpa using hw_norm_lim.mul hdiff_norm))
  have hineq : ∀ k, (∑ l, lam k l * P.f l (x k)) +
      ((∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) + sigma k ≤
      ∑ l, lam k l * P.f l xHat := fun k ↦ by
    have hf_ineq : ∀ l, lam k l * P.f l (x k) + lam k l * xi k l (xHat - x k) ≤
        lam k l * P.f l xHat := fun l ↦ by
      have h1 := convex_mordukhovichSubdiffReal_ineq (P.hf_lip l) (hf_conv l) (hxi k l) xHat
      have h2 := mul_le_mul_of_nonneg_left h1 (hlam_nn k l)
      linarith
    have hg_ineq : ∀ i, mu k i * P.g i (x k) + mu k i * eta k i (xHat - x k) ≤ 0 := fun i ↦ by
      have h1 := convex_mordukhovichSubdiffReal_ineq (P.hg_lip i) (hg_conv i) (heta k i) xHat
      have h2 := mul_le_mul_of_nonneg_left h1 (hmu_nn k i)
      have h3 : mu k i * P.g i xHat ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hmu_nn k i) (hg_xHat i)
      linarith
    have hh_eq : ∀ j, tau k j * P.h j (x k) + tau k j * fderiv ℝ (P.h j) (x k) (xHat - x k) =
        0 := fun j ↦ by
      have h1 := affine_eq_add_fderiv (hh_aff j) (x k) xHat
      rw [hh_xHat j] at h1
      have h2 := congrArg (tau k j * ·) h1.symm
      simpa [mul_add] using h2
    have hsum_f := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ hf_ineq l
    have hsum_g := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hg_ineq i
    have hsum_h : ∑ j, (tau k j * P.h j (x k) +
        tau k j * fderiv ℝ (P.h j) (x k) (xHat - x k)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ hh_eq j
    simp only [Finset.sum_add_distrib, Finset.sum_const_zero] at hsum_f hsum_g hsum_h
    have hsigma_eq : sigma k = (∑ l, lam k l * xi k l (xHat - x k)) +
        (∑ i, mu k i * eta k i (xHat - x k)) +
        (∑ j, tau k j * fderiv ℝ (P.h j) (x k) (xHat - x k)) := by
      simp [sigma, w, smul_eq_mul]
    linarith
  have hlhs_lim : Tendsto (fun k ↦ (∑ l, lam (φ k) l * P.f l (x (φ k))) +
      ((∑ i, mu (φ k) i * P.g i (x (φ k))) + (∑ j, tau (φ k) j * P.h j (x (φ k)))) +
      sigma (φ k)) atTop (𝓝 (∑ l, lamStar l * P.f l xBar)) := by
    have hf_lim : ∀ l, Tendsto (fun k ↦ lam (φ k) l * P.f l (x (φ k))) atTop
        (𝓝 (lamStar l * P.f l xBar)) := fun l ↦ by
      have hfl_cont : ContinuousAt (P.f l) xBar :=
        (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (P.hf_lip l) xBar).continuousAt
      exact ((tendsto_pi_nhds.mp hlam_lim) l).mul
        (hfl_cont.tendsto.comp (hx_lim.comp hφ.tendsto_atTop))
    have hsum_f_lim : Tendsto (fun k ↦ ∑ l, lam (φ k) l * P.f l (x (φ k))) atTop
        (𝓝 (∑ l, lamStar l * P.f l xBar)) :=
      tendsto_finsetSum Finset.univ fun l _ ↦ hf_lim l
    have hscz_sub := hscz.comp hφ.tendsto_atTop
    have hsigma_sub := hsigma_lim.comp hφ.tendsto_atTop
    simpa using (hsum_f_lim.add hscz_sub).add hsigma_sub
  have hrhs_lim : Tendsto (fun k ↦ ∑ l, lam (φ k) l * P.f l xHat) atTop
      (𝓝 (∑ l, lamStar l * P.f l xHat)) :=
    tendsto_finsetSum Finset.univ fun l _ ↦
      ((tendsto_pi_nhds.mp hlam_lim) l).mul tendsto_const_nhds
  have hle_lim : ∑ l, lamStar l * P.f l xBar ≤ ∑ l, lamStar l * P.f l xHat :=
    le_of_tendsto_of_tendsto hlhs_lim hrhs_lim (Eventually.of_forall fun k ↦ hineq (φ k))
  have hl₀ : ∃ l₀ : Fin p, 0 < lamStar l₀ := by
    by_contra hnone
    push Not at hnone
    have hsum_le : ∑ l, lamStar l ≤ 0 := Finset.sum_nonpos fun l _ ↦ hnone l
    linarith
  obtain ⟨l₀, hl₀_pos⟩ := hl₀
  have hlt_sum : ∑ l, lamStar l * P.f l xHat < ∑ l, lamStar l * P.f l xBar :=
    Finset.sum_lt_sum (fun l _ ↦ mul_le_mul_of_nonneg_left (hxHat_lt l).le (hlamStar_nn l))
      ⟨l₀, Finset.mem_univ l₀, mul_lt_mul_of_pos_left (hxHat_lt l₀) hl₀_pos⟩
  linarith

/-- Existential sequence form of `sufficient_theorem_seq` (Theorem 3.2,
`OPTL-D-17-00448_R2.tex:359-395`). -/
theorem sufficient_theorem {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [FiniteDimensional ℝ H] {p m r : ℕ} (P : Problem H p m r) {xBar : H}
    (hxBar : xBar ∈ P.feasibleSet)
    (hf_conv : ∀ l, ConvexOn ℝ Set.univ (P.f l))
    (hg_conv : ∀ i, ConvexOn ℝ Set.univ (P.g i))
    (hh_aff : ∀ j, ∃ (L : H →L[ℝ] ℝ) (c : ℝ), P.h j = fun z ↦ L z + c)
    (hcond : ∃ (x : ℕ → H) (lam : ℕ → Fin p → ℝ) (mu : ℕ → Fin m → ℝ) (tau : ℕ → Fin r → ℝ),
      P.IsAKKTPrimeSeq xBar x lam mu tau ∧ P.ConditionSCZ x mu tau) :
    P.IsWeakEfficient xBar := by
  obtain ⟨x, lam, mu, tau, hakkt', hscz⟩ := hcond
  exact sufficient_theorem_seq P hxBar hf_conv hg_conv hh_aff hakkt' hscz

/-- Non-vacuity witness for `sufficient_theorem_seq` on `EuclideanSpace ℝ (Fin 2)` with
`p = 2`, `m = 1`, `r = 1`: nonsmooth convex objectives/inequality, affine equality, an infinite
feasible set `[-1, 1] × {0}`, and a non-constant infeasible approaching sequence
`x k ∉ P.feasibleSet` satisfying `AKKT'` and `SCZ`, yielding `P.IsWeakEfficient 0`. -/
theorem exists_nontrivial_sufficient_witness :
    ∃ (P : Problem (EuclideanSpace ℝ (Fin 2)) 2 1 1) (xBar : EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)) (lam : ℕ → Fin 2 → ℝ) (mu : ℕ → Fin 1 → ℝ)
      (tau : ℕ → Fin 1 → ℝ),
      xBar ∈ P.feasibleSet ∧
      (∀ l, ConvexOn ℝ Set.univ (P.f l)) ∧
      (∀ i, ConvexOn ℝ Set.univ (P.g i)) ∧
      (∀ j, ∃ (L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) (c : ℝ), P.h j = fun z ↦ L z + c) ∧
      P.IsAKKTPrimeSeq xBar x lam mu tau ∧
      P.ConditionSCZ x mu tau ∧
      P.IsWeakEfficient xBar ∧
      (x 0 ∉ P.feasibleSet) ∧
      (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ P.feasibleSet) := by
  let H := EuclideanSpace ℝ (Fin 2)
  let e0 : H →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e1 : H →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have he0_lip : ∀ y z : H, |e0 y - e0 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e0.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (0 : Fin 2)
  have he1_lip : ∀ y z : H, |e1 y - e1 z| ≤ ‖y - z‖ := fun y z ↦ by
    rw [← e1.map_sub, ← Real.norm_eq_abs]
    exact PiLp.norm_apply_le (y - z) (1 : Fin 2)
  let f : Fin 2 → H → ℝ := fun l ↦ match l with
    | 0 => fun y ↦ e0 y + e1 y
    | 1 => fun y ↦ -e0 y + |e1 y|
  let g : Fin 1 → H → ℝ := fun _ y ↦ |e0 y| - 1
  let h : Fin 1 → H → ℝ := fun _ y ↦ e1 y
  have hf_lip : ∀ l, LocallyLipschitz (f l) := fun l ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z
    fin_cases l
    · refine ⟨2, zero_le_two, univ, univ_mem, fun y _ w _ ↦ ?_⟩
      dsimp [f]
      rw [show (e0 y + e1 y) - (e0 w + e1 w) = (e0 y - e0 w) + (e1 y - e1 w) by ring]
      have h1 := abs_add_le (e0 y - e0 w) (e1 y - e1 w)
      linarith [he0_lip y w, he1_lip y w]
    · refine ⟨2, zero_le_two, univ, univ_mem, fun y _ w _ ↦ ?_⟩
      dsimp [f]
      rw [show (-e0 y + |e1 y|) - (-e0 w + |e1 w|) = -(e0 y - e0 w) + (|e1 y| - |e1 w|) by ring]
      have h1 := abs_add_le (-(e0 y - e0 w)) (|e1 y| - |e1 w|)
      rw [abs_neg] at h1
      linarith [he0_lip y w, abs_abs_sub_abs_le_abs_sub (e1 y) (e1 w), he1_lip y w]
  have hg_lip : ∀ i, LocallyLipschitz (g i) := fun i ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases i
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    dsimp [g]
    rw [show (|e0 y| - 1) - (|e0 w| - 1) = |e0 y| - |e0 w| by ring, one_mul]
    exact (abs_abs_sub_abs_le_abs_sub (e0 y) (e0 w)).trans (he0_lip y w)
  have hh_lip : ∀ j, LocallyLipschitz (h j) := fun j ↦ by
    rw [locallyLipschitz_iff_forall_isLocallyLipschitzAt]
    intro z; fin_cases j
    refine ⟨1, zero_le_one, univ, univ_mem, fun y _ w _ ↦ ?_⟩
    dsimp [h]
    rw [one_mul]
    exact he1_lip y w
  let P : Problem H 2 1 1 := ⟨f, g, h, hf_lip, hg_lip, hh_lip⟩
  have hf_conv : ∀ l, ConvexOn ℝ Set.univ (P.f l) := fun l ↦ by
    refine ⟨convex_univ, fun y _ w _ a b ha hb hab ↦ ?_⟩
    fin_cases l
    · dsimp only [P, f]
      rw [e0.map_add, e1.map_add, e0.map_smul, e1.map_smul, e0.map_smul, e1.map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      linarith
    · dsimp only [P, f]
      rw [e0.map_add, e1.map_add, e0.map_smul, e1.map_smul, e0.map_smul, e1.map_smul,
        smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      have habs : |a * e1 y + b * e1 w| ≤ a * |e1 y| + b * |e1 w| := by
        calc |a * e1 y + b * e1 w| ≤ |a * e1 y| + |b * e1 w| := abs_add_le _ _
          _ = a * |e1 y| + b * |e1 w| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      linarith
  have hg_conv : ∀ i, ConvexOn ℝ Set.univ (P.g i) := fun i ↦ by
    refine ⟨convex_univ, fun y _ w _ a b ha hb hab ↦ ?_⟩
    fin_cases i
    dsimp only [P, g]
    rw [e0.map_add, e0.map_smul, e0.map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    have habs : |a * e0 y + b * e0 w| ≤ a * |e0 y| + b * |e0 w| := by
      calc |a * e0 y + b * e0 w| ≤ |a * e0 y| + |b * e0 w| := abs_add_le _ _
        _ = a * |e0 y| + b * |e0 w| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    linarith [show a + b = 1 from hab]
  have hh_aff : ∀ j, ∃ (L : H →L[ℝ] ℝ) (c : ℝ), P.h j = fun z ↦ L z + c := fun j ↦ by
    fin_cases j
    exact ⟨e1, 0, funext fun z ↦ by simp [P, h]⟩
  let u1 : H := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have he1_u1 : e1 u1 = 1 := by
    rw [EuclideanSpace.coe_proj]
    simp [u1]
  let x : ℕ → H := fun k ↦ ((1 : ℝ) / ((k : ℝ) + 2)) • u1
  let lam : ℕ → Fin 2 → ℝ := fun _ ↦ ![1 / 2, 1 / 2]
  let mu : ℕ → Fin 1 → ℝ := fun _ ↦ ![0]
  let tau : ℕ → Fin 1 → ℝ := fun _ ↦ ![-1]
  have hx1_pos : ∀ k : ℕ, 0 < e1 (x k) := fun k ↦ by
    dsimp [x]
    rw [e1.map_smul, smul_eq_mul, he1_u1, mul_one]
    positivity
  have hinv2 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by
      simp; ring
  have hx_lim : Tendsto x atTop (𝓝 (0 : H)) := by
    simpa [x] using hinv2.smul_const u1
  have hfderiv_h : ∀ k, fderiv ℝ (P.h 0) (x k) = e1 := fun k ↦ e1.hasFDerivAt.fderiv
  have hm'_zero : ∀ k, P.mPrimeVal (x k) (lam k) (mu k) (tau k) = 0 := fun k ↦ by
    have hf0 : e0 + e1 ∈ mordukhovichSubdiffReal (P.f 0) (x k) :=
      (e0 + e1).hasFDerivAt.mem_mordukhovichSubdiffReal
    have hf1 : -e0 + e1 ∈ mordukhovichSubdiffReal (P.f 1) (x k) := by
      have hloc : P.f 1 =ᶠ[𝓝 (x k)] (fun y : H ↦ (-e0 + e1) y) := by
        filter_upwards [(e1.continuous.isOpen_preimage (Set.Ioi 0) isOpen_Ioi).mem_nhds
          (hx1_pos k)] with y hy
        dsimp [P, f]
        rw [abs_of_pos hy, add_apply, neg_apply]
      exact ((-e0 + e1).hasFDerivAt.congr_of_eventuallyEq hloc).mem_mordukhovichSubdiffReal
    have hg0 : ∃ η₀, η₀ ∈ mordukhovichSubdiffReal (P.g 0) (x k) :=
      nonempty_mordukhovichSubdiffReal_of_isLocallyLipschitzAt
        (locallyLipschitz_iff_forall_isLocallyLipschitzAt.mp (P.hg_lip 0) (x k))
    obtain ⟨η₀, hη₀⟩ := hg0
    let xi : Fin 2 → StrongDual ℝ H := ![e0 + e1, -e0 + e1]
    let eta : Fin 1 → StrongDual ℝ H := ![η₀]
    have hle := P.mPrimeVal_le (x := x k) (lam := lam k) (mu := mu k) (tau := tau k)
      (xi := xi) (eta := eta)
      (fun l ↦ by fin_cases l <;> assumption) (fun i ↦ by fin_cases i; exact hη₀)
    have hzero : (∑ l, lam k l • xi l) + (∑ i, mu k i • eta i) +
        (∑ j, tau k j • fderiv ℝ (P.h j) (x k)) = 0 := by
      simp only [Fin.sum_univ_two, Fin.sum_univ_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, lam, mu, tau, xi, eta, zero_smul, add_zero, hfderiv_h k]
      ext v
      simp
      ring
    rw [hzero, norm_zero] at hle
    exact le_antisymm hle (P.mPrimeVal_nonneg _ _ _ _)
  have hakkt' : P.IsAKKTPrimeSeq 0 x lam mu tau := by
    rw [Problem.isAKKTPrimeSeq_iff]
    refine ⟨fun k l ↦ by fin_cases l <;> norm_num [lam],
      fun k i ↦ by fin_cases i; norm_num [mu],
      hx_lim,
      tendsto_const_nhds.congr (fun k ↦ (hm'_zero k).symm),
      fun k ↦ by simp [lam, Fin.sum_univ_two]; norm_num,
      fun i _ ↦ Eventually.of_forall fun k ↦ by fin_cases i; rfl⟩
  have hscz : P.ConditionSCZ x mu tau := by
    rw [Problem.conditionSCZ_iff]
    have hterm : (fun k ↦ (∑ i, mu k i * P.g i (x k)) + (∑ j, tau k j * P.h j (x k))) =
        fun k : ℕ ↦ -((1 : ℝ) / ((k : ℝ) + 2)) := by
      ext k
      simp [P, mu, tau, h, x, he1_u1]
    rw [hterm]
    simpa using hinv2.neg
  have h0_feas : (0 : H) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    exact ⟨fun i ↦ by fin_cases i; simp [P, g], fun j ↦ by fin_cases j; simp [P, h]⟩
  have hweff : P.IsWeakEfficient 0 :=
    sufficient_theorem_seq P h0_feas hf_conv hg_conv hh_aff hakkt' hscz
  have hx0_nfeas : x 0 ∉ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    rintro ⟨_, hh0⟩
    have hval := hh0 0
    have hpos := hx1_pos 0
    dsimp [P, h] at hval
    linarith
  have hhalf_feas : EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ) ∈ P.feasibleSet := by
    rw [Problem.mem_feasibleSet_iff]
    have he0_half : e0 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 1 / 2 := by
      rw [EuclideanSpace.coe_proj]; simp
    have he1_half : e1 (EuclideanSpace.single (0 : Fin 2) (1 / 2 : ℝ)) = 0 := by
      rw [EuclideanSpace.coe_proj]; simp
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · fin_cases i
      dsimp [P, g]
      rw [he0_half]
      norm_num
    · fin_cases j
      dsimp [P, h]
      exact he1_half
  exact ⟨P, 0, x, lam, mu, tau, h0_feas, hf_conv, hg_conv, hh_aff, hakkt', hscz, hweff,
    hx0_nfeas, hhalf_feas⟩

end Papers.arxiv_1711_08551
