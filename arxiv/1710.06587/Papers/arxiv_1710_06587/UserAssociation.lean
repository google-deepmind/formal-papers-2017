module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu,
   Ming Chen, "Association and Load Optimization with User Priorities in Load-Coupled
   Heterogeneous Networks", arXiv:1710.06587 (v1), https://arxiv.org/abs/1710.06587. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_06587.Model
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# User Association with Fixed Load Distribution and Power Control (Theorem 3)

Formalizes Section III.B and Theorem 3 of Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and
Ming Chen, *Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous
Networks* (`arXiv:1710.06587v1`).

## Main declarations

* `assocLinkCoeff`: link coefficient $c_{ij} = \omega_j \log_2(K B \omega_j d_i \log_2(1 +
  \eta_{ij}))$ connecting Section III.B to `Model.lean`.
* `AssocSimplex`, `convex_assocSimplex`, `isCompact_assocSimplex`, `nonempty_assocSimplex`:
  relaxed user-association product simplex (`max1_2_21`b–c).
* `assocBsLoad`, `assocPrimalObj`, `assocPrimalObj_eq_ratio_form`,
  `assocPrimalObj_eq_reducedUtility`, `concaveOn_assocPrimalObj`: BS weighted load $N_i$, primal
  objective (`max1_2_22`a), equivalence with the ratio form (`max1_2_21`a) and with
  `reducedUtility` (`max1_2`) on all of `AssocSimplex`, and concavity on `AssocSimplex`.
* `assocDualUserVal`, `assocDualLoadVal`, `assocDualObj`: decoupled dual subproblems $f_x(\mu)$
  (`max1_8`), $g_N(\mu)$ (`max1_9`), and dual function $D(\mu)$ (`max1_7`).
* `IsGreedyAssoc`, `exists_isGreedyAssoc`, `isGreedyAssoc_attains_dualUserVal`: binary greedy
  association rule (`sol1`) and optimality for $f_x(\mu)$.
* `dualLoadOpt`, `loadSubproblem_le_dualLoadVal`, `loadSubproblem_eq_iff`,
  `hasDerivAt_assocDualLoadVal_coord`: closed-form load update (`sol2`), sharp upper bound for
  $g_N(\mu)$, and coordinate derivative of $g_N$.
* `dualMultiplierStep`, `hasDerivAt_assocLagrangian_coord`, `assocDualObj_subgradient`,
  `dualMultiplierStep_eq_self`, `assocPrimalObj_le_assocDualObj`: dual subgradient step (`sol3`),
  Lagrangian partial derivative and dual subgradient connection, fixed-point property, and weak
  duality.
* `theorem_3_strong_duality`, `theorem_3_binary_of_unique_argmax`,
  `theorem_3_binary_of_load_eq`: strong duality and KKT complementarity for the continuous
  relaxation (`max1_2_22` / `max1_7`), together with exact sharp sufficient conditions under
  which the dual optimum yields a globally optimal binary association.

See `UserAssociationCounterexamples.lean` (`exists_hetNetParams_binary_optimality`,
`exists_hetNetParams_no_binary_max`, `exists_hetNetParams_two_users_no_binary_max`) for the
non-vacuous intended-domain witness and Theorem 3 counterexamples.

## Source correspondence

* Section III.B (`max1_2_21`, Theorem 3, `max1_2_22`, `max1_7`, `max1_8`, `max1_9`, `sol1`,
  `sol2`, `sol3`): `HetAssociationLong_arxiv_final.tex`, lines 296–409.

## Formalization Notes

1. **Unconditional binary optimality and discrete zero duality gap in Theorem 3
   (`HetAssociationLong_arxiv_final.tex`, lines 312–315 and 406–408, `arXiv:1710.06587v1`)**:
   Theorem 3 asserts that solving the Lagrangian dual problem (`max1_7`) via the binary greedy rule
   (`sol1`) yields an optimal solution to (`max1_2_21`) satisfying $x_{ij} \in \{0, 1\}$. While
   strong duality holds unconditionally between the continuous relaxation (`max1_2_22`) and the
   dual problem (`max1_7`) (`theorem_3_strong_duality`), the Lagrangian is linear in $x$ for fixed
   $\mu$, so ties in (`sol1`) can occur at an optimal multiplier $\mu^*$. When the unique optimal
   BS loads $N_i^*$ cannot be realized by integer assignments, every binary $x$ is strictly
   suboptimal for the continuous relaxation (`max1_2_21`) and retains a strictly positive duality
   gap against (`max1_7`) (see `UserAssociationCounterexamples.lean`:
   `exists_hetNetParams_no_binary_max`, `exists_hetNetParams_two_users_no_binary_max`). Binary
   optimality does hold whenever (`sol1`) has a unique maximizer per user at $\mu^*$
   (`theorem_3_binary_of_unique_argmax`) or, more generally, when some greedy binary association
   matches the optimal dual load profile (`theorem_3_binary_of_load_eq`).
-/

namespace Papers.arxiv_1710_06587

public section

open scoped Topology

/-! ### Link Coefficients and Association Simplex (`max1_2_21`) -/

/-- Link coefficient `c_{ij} = ω_j * log₂(K * B * ω_j * d_i * log₂(1 + η_{ij}))` for fixed
load vector `d` and power vector `p` (Section III.B, line 318). -/
noncomputable def assocLinkCoeff {α κ : Type*} [Fintype α] [DecidableEq α]
    (params : HetNetParams α κ) (d p : α → ℝ) (i : α) (j : κ) : ℝ :=
  params.priority j *
    Real.logb 2
      (params.numBlocks * params.blockBandwidth * params.priority j * d i *
        Real.logb 2 (1 + sinr params d p i j))

theorem assocLinkCoeff_def {α κ : Type*} [Fintype α] [DecidableEq α]
    (params : HetNetParams α κ) (d p : α → ℝ) (i : α) (j : κ) :
    assocLinkCoeff params d p i j =
      params.priority j *
        Real.logb 2
          (params.numBlocks * params.blockBandwidth * params.priority j * d i *
            Real.logb 2 (1 + sinr params d p i j)) := by
  delta assocLinkCoeff
  rfl

/-- Relaxed user-association simplex `{x : α → κ → ℝ | (∀ i j, 0 ≤ x i j) ∧ ∀ j, ∑ i, x i j = 1}`
(`max1_2_21`b–c). -/
def AssocSimplex (α κ : Type*) [Fintype α] : Set (α → κ → ℝ) :=
  {x | (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i : α, x i j = 1)}

theorem mem_assocSimplex_iff {α κ : Type*} [Fintype α] {x : α → κ → ℝ} :
    x ∈ AssocSimplex α κ ↔ (∀ i j, 0 ≤ x i j) ∧ (∀ j, ∑ i : α, x i j = 1) := by
  delta AssocSimplex
  rfl

/-- `AssocSimplex α κ` is convex. -/
theorem convex_assocSimplex (α κ : Type*) [Fintype α] : Convex ℝ (AssocSimplex α κ) := by
  intro x hx y hy a b ha hb hab
  rw [mem_assocSimplex_iff] at hx hy ⊢
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · exact add_nonneg (mul_nonneg ha (hx.1 i j)) (mul_nonneg hb (hy.1 i j))
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, hx.2 j, hy.2 j, mul_one]
    exact hab

/-- `AssocSimplex α κ` is closed in `α → κ → ℝ`. -/
private lemma isClosed_assocSimplex (α κ : Type*) [Fintype α] :
    IsClosed (AssocSimplex α κ) := by
  have hset : AssocSimplex α κ =
      (⋂ (i : α) (j : κ), {x : α → κ → ℝ | 0 ≤ x i j}) ∩
        (⋂ (j : κ), {x : α → κ → ℝ | ∑ i : α, x i j = 1}) := by
    ext x
    simp [mem_assocSimplex_iff]
  rw [hset]
  refine IsClosed.inter ?_ ?_
  · refine isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ ?_
    exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
  · refine isClosed_iInter fun j ↦ ?_
    refine isClosed_eq ?_ continuous_const
    exact continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply j).comp (continuous_apply i)

/-- `AssocSimplex α κ` is compact in `α → κ → ℝ`. -/
theorem isCompact_assocSimplex (α κ : Type*) [Fintype α] :
    IsCompact (AssocSimplex α κ) := by
  have hsub : AssocSimplex α κ ⊆
      Set.univ.pi (fun _ : α ↦ Set.univ.pi (fun _ : κ ↦ Set.Icc 0 1)) := by
    intro x hx i _ j _
    rw [mem_assocSimplex_iff] at hx
    refine ⟨hx.1 i j, ?_⟩
    calc
      x i j ≤ ∑ i' : α, x i' j := Finset.single_le_sum (fun i' _ ↦ hx.1 i' j) (Finset.mem_univ i)
      _ = 1 := hx.2 j
  have hcomp :
      IsCompact (Set.univ.pi (fun _ : α ↦ Set.univ.pi (fun _ : κ ↦ Set.Icc (0 : ℝ) 1))) :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  exact hcomp.of_isClosed_subset (isClosed_assocSimplex α κ) hsub

/-- `AssocSimplex α κ` is nonempty whenever `α` is nonempty. -/
theorem nonempty_assocSimplex (α κ : Type*) [Fintype α] [Nonempty α] :
    (AssocSimplex α κ).Nonempty := by
  classical
  rcases ‹Nonempty α› with ⟨i₀⟩
  refine ⟨fun i _ ↦ if i = i₀ then 1 else 0, ?_⟩
  rw [mem_assocSimplex_iff]
  refine ⟨fun i _ ↦ by split_ifs <;> norm_num, fun j ↦ ?_⟩
  simp

/-! ### BS Weighted Load, Primal Objective, and Concavity (`max1_2_21`–`max1_2_22`) -/

/-- BS priority-weighted load `N_i = ∑_{j ∈ κ} ω_j x_{ij}` (line 318, `max1_2_22`c). -/
def assocBsLoad {α κ : Type*} [Fintype κ] (ω : κ → ℝ) (x : α → κ → ℝ) (i : α) : ℝ :=
  ∑ j : κ, ω j * x i j

theorem assocBsLoad_def {α κ : Type*} [Fintype κ] (ω : κ → ℝ) (x : α → κ → ℝ) :
    assocBsLoad ω x = fun i ↦ ∑ j : κ, ω j * x i j := by
  delta assocBsLoad
  rfl

@[simp]
lemma assocBsLoad_apply {α κ : Type*} [Fintype κ] (ω : κ → ℝ) (x : α → κ → ℝ) (i : α) :
    assocBsLoad ω x i = ∑ j : κ, ω j * x i j := by
  delta assocBsLoad
  rfl

lemma assocBsLoad_nonneg {α κ : Type*} [Fintype α] [Fintype κ] {ω : κ → ℝ}
    (hω : ∀ j, 0 < ω j) {x : α → κ → ℝ} (hx : x ∈ AssocSimplex α κ) (i : α) :
    0 ≤ assocBsLoad ω x i := by
  rw [mem_assocSimplex_iff] at hx
  rw [assocBsLoad_apply]
  exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (le_of_lt (hω j)) (hx.1 i j)

/-- Primal objective `∑_{i, j} c_{ij} x_{ij} - ∑_i N_i log₂(N_i)` (`max1_2_22`a). -/
noncomputable def assocPrimalObj {α κ : Type*} [Fintype α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (x : α → κ → ℝ) : ℝ :=
  (∑ i : α, ∑ j : κ, c i j * x i j) - ∑ i : α, assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i)

theorem assocPrimalObj_def {α κ : Type*} [Fintype α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (x : α → κ → ℝ) :
    assocPrimalObj c ω x =
      (∑ i : α, ∑ j : κ, c i j * x i j) -
        ∑ i : α, assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i) := by
  delta assocPrimalObj
  rfl

/-- Per-BS equivalence between the expanded objective term and the ratio form when `N_i > 0`. -/
private lemma assocPrimalObj_bs_term_eq {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (params : HetNetParams α κ) {d p : α → ℝ} (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    {x : α → κ → ℝ} {i : α} (hNi : 0 < assocBsLoad params.priority x i) :
    (∑ j : κ, assocLinkCoeff params d p i j * x i j) -
      assocBsLoad params.priority x i * Real.logb 2 (assocBsLoad params.priority x i) =
    ∑ j : κ, params.priority j * x i j *
      Real.logb 2
        (params.numBlocks * params.blockBandwidth * params.priority j * d i *
          Real.logb 2 (1 + sinr params d p i j) / assocBsLoad params.priority x i) := by
  have hd0 : ∀ k, 0 ≤ d k := fun k ↦ le_of_lt (hd k)
  have hp0 : ∀ k, 0 ≤ p k := fun k ↦ le_of_lt (hp k)
  have hNi_ne : assocBsLoad params.priority x i ≠ 0 := ne_of_gt hNi
  have hrhs :
      ∑ j : κ, params.priority j * x i j *
        Real.logb 2
          (params.numBlocks * params.blockBandwidth * params.priority j * d i *
            Real.logb 2 (1 + sinr params d p i j) / assocBsLoad params.priority x i) =
      ∑ j : κ,
        (assocLinkCoeff params d p i j * x i j -
          params.priority j * x i j * Real.logb 2 (assocBsLoad params.priority x i)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsinr : 0 < sinr params d p i j := sinr_pos params hd0 hp0 (hp i) j
    have hrate : 0 < Real.logb 2 (1 + sinr params d p i j) :=
      Real.logb_pos one_lt_two (by linarith)
    have hnum :
        params.numBlocks * params.blockBandwidth * params.priority j * d i *
          Real.logb 2 (1 + sinr params d p i j) ≠ 0 :=
      ne_of_gt (mul_pos (mul_pos (mul_pos (mul_pos params.numBlocks_pos
        params.blockBandwidth_pos) (params.priority_pos j)) (hd i)) hrate)
    rw [Real.logb_div hnum hNi_ne, assocLinkCoeff_def]
    ring
  rw [hrhs, Finset.sum_sub_distrib, ← Finset.sum_mul, assocBsLoad_apply]

/-- Equivalence between the expanded primal objective `assocPrimalObj` (`max1_2_22`a) and the
ratio form `∑_{i,j} ω_j x_{ij} log₂(K B ω_j d_i log₂(1 + η_{ij}) / N_i)` (`max1_2_21`a) when every
BS has strictly positive weighted load `N_i > 0` and `K, B, d_i, p_i > 0`. -/
theorem assocPrimalObj_eq_ratio_form {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (params : HetNetParams α κ) {d p : α → ℝ} (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    {x : α → κ → ℝ} (hN : ∀ i, 0 < assocBsLoad params.priority x i) :
    assocPrimalObj (assocLinkCoeff params d p) params.priority x =
      ∑ i : α, ∑ j : κ,
        params.priority j * x i j *
          Real.logb 2
            (params.numBlocks * params.blockBandwidth * params.priority j * d i *
              Real.logb 2 (1 + sinr params d p i j) / assocBsLoad params.priority x i) := by
  rw [assocPrimalObj_def, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ assocPrimalObj_bs_term_eq params hd hp (hN i)

/-- Equivalence between the expanded primal objective `assocPrimalObj` (`max1_2_22`a) and the
priority-reduced objective `reducedUtility` (`max1_2`) across the entire association simplex
`AssocSimplex α κ`, including boundary points where some BSs have zero weighted load. -/
theorem assocPrimalObj_eq_reducedUtility {α κ : Type*} [Fintype α] [DecidableEq α]
    [Fintype κ] (params : HetNetParams α κ) {d p : α → ℝ}
    (hd : ∀ i, 0 < d i) (hp : ∀ i, 0 < p i)
    {x : α → κ → ℝ} (hx : x ∈ AssocSimplex α κ) :
    assocPrimalObj (assocLinkCoeff params d p) params.priority x =
      reducedUtility params x d p := by
  rw [assocPrimalObj_def, reducedUtility_def, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [← assocBsLoad_apply]
  rcases lt_or_eq_of_le (assocBsLoad_nonneg params.priority_pos hx i) with hpos | hzero
  · exact assocPrimalObj_bs_term_eq params hd hp hpos
  · have hN0 : assocBsLoad params.priority x i = 0 := hzero.symm
    have hx_simp := hx
    rw [mem_assocSimplex_iff] at hx_simp
    have hx0 : ∀ j : κ, x i j = 0 := by
      intro j
      have hsum0 : ∑ l : κ, params.priority l * x i l = 0 := by
        simpa [assocBsLoad_apply] using hN0
      have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
        mul_nonneg (le_of_lt (params.priority_pos l)) (hx_simp.1 i l)).mp
          hsum0 j (Finset.mem_univ j)
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (params.priority_pos j))
    simp [hx0]

/-- Continuity of `assocPrimalObj c ω`. -/
lemma continuous_assocPrimalObj {α κ : Type*} [Fintype α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) : Continuous (assocPrimalObj c ω) := by
  have hobj : assocPrimalObj c ω =
      fun x ↦ (∑ i : α, ∑ j : κ, c i j * x i j) +
        ∑ i : α, Real.negMulLog (assocBsLoad ω x i) / Real.log 2 := by
    ext x
    rw [assocPrimalObj_def]
    have hlog : ∀ i : α,
        -(assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i)) =
          Real.negMulLog (assocBsLoad ω x i) / Real.log 2 := by
      intro i
      rw [Real.logb, Real.negMulLog_def]
      ring
    rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ hlog i
  rw [hobj]
  refine Continuous.add ?_ ?_
  · refine continuous_finsetSum Finset.univ fun i _ ↦
      continuous_finsetSum Finset.univ fun j _ ↦ ?_
    exact continuous_const.mul ((continuous_apply j).comp (continuous_apply i))
  · refine continuous_finsetSum Finset.univ fun i _ ↦ Continuous.div_const ?_ _
    refine Real.continuous_negMulLog.comp ?_
    exact continuous_finsetSum Finset.univ fun j _ ↦
      continuous_const.mul ((continuous_apply j).comp (continuous_apply i))

/-- Concavity of `assocPrimalObj c ω` on `AssocSimplex α κ` (`max1_2_22`, lines 334–341). -/
theorem concaveOn_assocPrimalObj {α κ : Type*} [Fintype α] [Fintype κ]
    (c : α → κ → ℝ) {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) :
    ConcaveOn ℝ (AssocSimplex α κ) (assocPrimalObj c ω) := by
  have hconv : Convex ℝ (AssocSimplex α κ) := convex_assocSimplex α κ
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ := inv_nonneg.mpr (le_of_lt (Real.log_pos (by norm_num)))
  have hlin : ConcaveOn ℝ (AssocSimplex α κ)
      (fun x : α → κ → ℝ ↦ ∑ i : α, ∑ j : κ, c i j * x i j) := by
    let L : (α → κ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ i : α, ∑ j : κ, c i j * x i j
        map_add' := fun x y ↦ by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring }
    exact L.concaveOn hconv
  have hneg : ∀ i : α, ConcaveOn ℝ (AssocSimplex α κ)
      (fun x : α → κ → ℝ ↦ -(assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i))) := by
    intro i
    let Li : (α → κ → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ assocBsLoad ω x i
        map_add' := fun x y ↦ by
          simp only [assocBsLoad_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a x ↦ by
          simp only [assocBsLoad_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring }
    have hcomp : ConcaveOn ℝ (Li ⁻¹' Set.Ici (0 : ℝ)) (Real.negMulLog ∘ Li) :=
      Real.concaveOn_negMulLog.comp_linearMap Li
    have hsub : AssocSimplex α κ ⊆ Li ⁻¹' Set.Ici (0 : ℝ) :=
      fun x hx ↦ assocBsLoad_nonneg hω hx i
    have hscaled : ConcaveOn ℝ (AssocSimplex α κ)
        (fun x ↦ (Real.log 2)⁻¹ • Real.negMulLog (Li x)) :=
      (hcomp.subset hsub hconv).smul hlog2
    refine hscaled.congr fun x _ ↦ ?_
    simp only [Li, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_mul, Real.logb, Real.negMulLog_def]
    ring
  have hsum : ConcaveOn ℝ (AssocSimplex α κ)
      (fun x : α → κ → ℝ ↦ ∑ i : α, -(assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i))) := by
    refine ⟨hconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ (hneg i).2 hx hy ha hb hab
  have htotal : ConcaveOn ℝ (AssocSimplex α κ)
      ((fun x : α → κ → ℝ ↦ ∑ i : α, ∑ j : κ, c i j * x i j) +
        fun x : α → κ → ℝ ↦ ∑ i : α, -(assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i))) :=
    hlin.add hsum
  refine htotal.congr fun x _ ↦ ?_
  simp only [Pi.add_apply, Finset.sum_neg_distrib, ← sub_eq_add_neg, assocPrimalObj_def]

/-! ### Lagrangian Dual Problem and Subproblem Solutions (`max1_7`–`max1_9`, `sol1`–`sol3`) -/

/-- Dual user-association subproblem value `f_x(μ) = ∑_j max_{i ∈ α} (c_{ij} - ω_j μ_i)`
(`max1_8`, lines 349–359). -/
def assocDualUserVal {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) : ℝ :=
  ∑ j : κ, Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ c i j - ω j * μ i)

theorem assocDualUserVal_def {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) :
    assocDualUserVal c ω μ =
      ∑ j : κ, Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ c i j - ω j * μ i) := by
  delta assocDualUserVal
  rfl

/-- Dual load subproblem value `g_N(μ) = ∑_i exp((ln 2) * μ_i - 1) / ln 2` (`max1_9`, `sol2`). -/
noncomputable def assocDualLoadVal {α : Type*} [Fintype α] (μ : α → ℝ) : ℝ :=
  ∑ i : α, Real.exp (Real.log 2 * μ i - 1) / Real.log 2

theorem assocDualLoadVal_def {α : Type*} [Fintype α] (μ : α → ℝ) :
    assocDualLoadVal μ = ∑ i : α, Real.exp (Real.log 2 * μ i - 1) / Real.log 2 := by
  delta assocDualLoadVal
  rfl

/-- Lagrangian dual objective `D(μ) = f_x(μ) + g_N(μ)` (`max1_7`, lines 344–347). -/
noncomputable def assocDualObj {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) : ℝ :=
  assocDualUserVal c ω μ + assocDualLoadVal μ

theorem assocDualObj_def {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) :
    assocDualObj c ω μ = assocDualUserVal c ω μ + assocDualLoadVal μ := by
  delta assocDualObj
  rfl

/-- Greedy binary user-association predicate (`sol1`, lines 382–387). -/
def IsGreedyAssoc {α κ : Type*} [Fintype α]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) (x : α → κ → ℝ) : Prop :=
  x ∈ AssocSimplex α κ ∧
    (∀ i j, x i j = 0 ∨ x i j = 1) ∧
      (∀ i j, x i j = 1 → ∀ k : α, c k j - ω j * μ k ≤ c i j - ω j * μ i)

theorem isGreedyAssoc_def {α κ : Type*} [Fintype α]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) (x : α → κ → ℝ) :
    IsGreedyAssoc c ω μ x ↔
      x ∈ AssocSimplex α κ ∧
        (∀ i j, x i j = 0 ∨ x i j = 1) ∧
          (∀ i j, x i j = 1 → ∀ k : α, c k j - ω j * μ k ≤ c i j - ω j * μ i) := by
  delta IsGreedyAssoc
  rfl

/-- Existence of a binary greedy association attaining `IsGreedyAssoc c ω μ` (`sol1`). -/
theorem exists_isGreedyAssoc {α κ : Type*} [Fintype α] [Nonempty α]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) :
    ∃ x : α → κ → ℝ, IsGreedyAssoc c ω μ x := by
  classical
  have hmax : ∀ j : κ, ∃ i₀ : α, ∀ k : α, c k j - ω j * μ k ≤ c i₀ j - ω j * μ i₀ := by
    intro j
    obtain ⟨i₀, _, hi₀⟩ :=
      Finset.exists_max_image Finset.univ (fun k : α ↦ c k j - ω j * μ k) Finset.univ_nonempty
    exact ⟨i₀, fun k ↦ hi₀ k (Finset.mem_univ k)⟩
  let iStar : κ → α := fun j ↦ Classical.choose (hmax j)
  have hiStar : ∀ j : κ, ∀ k : α, c k j - ω j * μ k ≤ c (iStar j) j - ω j * μ (iStar j) :=
    fun j ↦ Classical.choose_spec (hmax j)
  let x : α → κ → ℝ := fun i j ↦ if i = iStar j then 1 else 0
  refine ⟨x, ?_⟩
  rw [isGreedyAssoc_def]
  refine ⟨?_, ?_, ?_⟩
  · rw [mem_assocSimplex_iff]
    refine ⟨fun i j ↦ by simp only [x]; split_ifs <;> norm_num, fun j ↦ ?_⟩
    simp [x]
  · intro i j
    simp only [x]
    split_ifs <;> simp
  · intro i j hij k
    have hi : i = iStar j := by
      by_contra hne
      simp [x, hne] at hij
    subst hi
    exact hiStar j k

/-- Any greedy association `IsGreedyAssoc c ω μ x` achieves the dual user-subproblem value
`assocDualUserVal c ω μ` (`max1_8`, `sol1`). -/
theorem isGreedyAssoc_attains_dualUserVal {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    {c : α → κ → ℝ} {ω : κ → ℝ} {μ : α → ℝ} {x : α → κ → ℝ}
    (hx : IsGreedyAssoc c ω μ x) :
    (∑ i : α, ∑ j : κ, (c i j - ω j * μ i) * x i j) = assocDualUserVal c ω μ := by
  classical
  rw [isGreedyAssoc_def] at hx
  rcases hx with ⟨hsimp, hbin, hopt⟩
  rw [mem_assocSimplex_iff] at hsimp
  rw [assocDualUserVal_def, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hex : ∃ i₀ : α, x i₀ j = 1 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∀ i : α, x i j = 0 := fun i ↦ (hbin i j).resolve_right (hnone i)
    have hsum := hsimp.2 j
    simp [hzero] at hsum
  obtain ⟨i₀, hi₀⟩ := hex
  have hsup : Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ c i j - ω j * μ i) =
      c i₀ j - ω j * μ i₀ := by
    refine le_antisymm ?_ (Finset.le_sup' (fun i : α ↦ c i j - ω j * μ i) (Finset.mem_univ i₀))
    exact Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ hopt i₀ j hi₀ k
  rw [hsup]
  have hother : ∀ i : α, i ≠ i₀ → x i j = 0 := by
    intro i hne
    rcases hbin i j with h0 | h1
    · exact h0
    · exfalso
      have hsum := hsimp.2 j
      have hge : x i j + x i₀ j ≤ ∑ k : α, x k j := by
        have hsub : ({i, i₀} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hsimp.1 k j
        rwa [Finset.sum_pair hne] at hle
      linarith
  have hsum_i :
      (∑ i : α, (c i j - ω j * μ i) * x i j) = (c i₀ j - ω j * μ i₀) * x i₀ j := by
    refine Finset.sum_eq_single i₀ ?_ (fun hmem ↦ (hmem (Finset.mem_univ i₀)).elim)
    intro i _ hne
    rw [hother i hne, mul_zero]
  rw [hsum_i, hi₀, mul_one]

/-- Closed-form maximizer `N_i^* = exp((ln 2) * μ_i - 1)` of the dual load subproblem (`sol2`). -/
noncomputable def dualLoadOpt {α : Type*} (μ : α → ℝ) (i : α) : ℝ :=
  Real.exp (Real.log 2 * μ i - 1)

theorem dualLoadOpt_def {α : Type*} (μ : α → ℝ) (i : α) :
    dualLoadOpt μ i = Real.exp (Real.log 2 * μ i - 1) := by
  delta dualLoadOpt
  rfl

lemma dualLoadOpt_pos {α : Type*} (μ : α → ℝ) (i : α) : 0 < dualLoadOpt μ i := by
  rw [dualLoadOpt_def]
  exact Real.exp_pos _

/-- Sharp upper bound for the per-BS load subproblem (`max1_9`, `sol2`):
for every `N ≥ 0`, `N * (μ_i - log₂ N) ≤ exp((ln 2) * μ_i - 1) / ln 2`. -/
theorem loadSubproblem_le_dualLoadVal {α : Type*} (μ : α → ℝ) (i : α) {N : ℝ} (hN : 0 ≤ N) :
    N * (μ i - Real.logb 2 N) ≤ Real.exp (Real.log 2 * μ i - 1) / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Nstar : ℝ := Real.exp (Real.log 2 * μ i - 1)
  have hNstar_pos : 0 < Nstar := Real.exp_pos _
  have hlogNstar : Real.log Nstar = Real.log 2 * μ i - 1 := Real.log_exp _
  have hu : 0 ≤ N / Nstar := div_nonneg hN (le_of_lt hNstar_pos)
  have hineq : Real.negMulLog (N / Nstar) ≤ 1 - N / Nstar := Real.negMulLog_le_one_sub_self hu
  by_cases hN0 : N = 0
  · subst hN0
    simp only [zero_mul]
    exact div_nonneg (le_of_lt hNstar_pos) (le_of_lt hlog2)
  · have hscale : Nstar / Real.log 2 * Real.negMulLog (N / Nstar) ≤
        Nstar / Real.log 2 * (1 - N / Nstar) :=
      mul_le_mul_of_nonneg_left hineq (div_nonneg (le_of_lt hNstar_pos) (le_of_lt hlog2))
    have hlhs :
        Nstar / Real.log 2 * Real.negMulLog (N / Nstar) =
          N * (μ i - Real.logb 2 N) - N / Real.log 2 := by
      rw [Real.negMulLog_def]
      dsimp only
      rw [Real.log_div hN0 (ne_of_gt hNstar_pos), hlogNstar, Real.logb]
      field_simp
      ring
    have hrhs : Nstar / Real.log 2 * (1 - N / Nstar) = Nstar / Real.log 2 - N / Real.log 2 := by
      field_simp
    linarith

/-- Equality characterization for `loadSubproblem_le_dualLoadVal` (`max1_9`, `sol2`):
equality holds iff `N = dualLoadOpt μ i`. -/
theorem loadSubproblem_eq_iff {α : Type*} (μ : α → ℝ) (i : α) {N : ℝ} (hN : 0 ≤ N) :
    N * (μ i - Real.logb 2 N) = Real.exp (Real.log 2 * μ i - 1) / Real.log 2 ↔
      N = dualLoadOpt μ i := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let Nstar : ℝ := Real.exp (Real.log 2 * μ i - 1)
  have hNstar_pos : 0 < Nstar := Real.exp_pos _
  have hlogNstar : Real.log Nstar = Real.log 2 * μ i - 1 := Real.log_exp _
  rw [dualLoadOpt_def]
  constructor
  · intro heq
    by_contra hne
    by_cases hN0 : N = 0
    · subst hN0
      simp only [zero_mul] at heq
      have hpos : 0 < Nstar / Real.log 2 := div_pos hNstar_pos hlog2
      linarith
    · have hu : 0 ≤ N / Nstar := div_nonneg hN (le_of_lt hNstar_pos)
      have hu1 : N / Nstar ≠ 1 := by
        intro hdiv
        apply hne
        calc
          N = (N / Nstar) * Nstar := by field_simp
          _ = 1 * Nstar := by rw [hdiv]
          _ = Nstar := one_mul Nstar
      have hlt : Real.negMulLog (N / Nstar) < 1 - N / Nstar :=
        Real.negMulLog_lt_one_sub_self hu hu1
      have hscale : Nstar / Real.log 2 * Real.negMulLog (N / Nstar) <
          Nstar / Real.log 2 * (1 - N / Nstar) :=
        mul_lt_mul_of_pos_left hlt (div_pos hNstar_pos hlog2)
      have hlhs :
          Nstar / Real.log 2 * Real.negMulLog (N / Nstar) =
            N * (μ i - Real.logb 2 N) - N / Real.log 2 := by
        rw [Real.negMulLog_def]
        dsimp only
        rw [Real.log_div hN0 (ne_of_gt hNstar_pos), hlogNstar, Real.logb]
        field_simp
        ring
      have hrhs : Nstar / Real.log 2 * (1 - N / Nstar) = Nstar / Real.log 2 - N / Real.log 2 := by
        field_simp
      linarith
  · intro heq
    rw [heq]
    have hlog_eq : Real.logb 2 Nstar = (Real.log 2 * μ i - 1) / Real.log 2 := by
      rw [Real.logb, hlogNstar]
    rw [hlog_eq]
    field_simp
    ring

/-- Dual gradient update step for the Lagrange multiplier `μ_i` (`sol3`, lines 399–402). -/
noncomputable def dualMultiplierStep {α κ : Type*} [Fintype κ]
    (ω : κ → ℝ) (θ : ℝ) (μ : α → ℝ) (x : α → κ → ℝ) (i : α) : ℝ :=
  μ i - θ * (dualLoadOpt μ i - assocBsLoad ω x i)

theorem dualMultiplierStep_def {α κ : Type*} [Fintype κ]
    (ω : κ → ℝ) (θ : ℝ) (μ : α → ℝ) (x : α → κ → ℝ) (i : α) :
    dualMultiplierStep ω θ μ x i = μ i - θ * (dualLoadOpt μ i - assocBsLoad ω x i) := by
  delta dualMultiplierStep
  rfl

/-- Fixed-point property of the dual gradient update (`sol3`): when BS `i`'s weighted load
`assocBsLoad ω x i` equals the dual load optimum `dualLoadOpt μ i`, the multiplier `μ_i` is
stationary under `dualMultiplierStep`. -/
theorem dualMultiplierStep_eq_self {α κ : Type*} [Fintype κ]
    {ω : κ → ℝ} (θ : ℝ) {μ : α → ℝ} {x : α → κ → ℝ} {i : α}
    (h : assocBsLoad ω x i = dualLoadOpt μ i) :
    dualMultiplierStep ω θ μ x i = μ i := by
  rw [dualMultiplierStep_def, h, sub_self, mul_zero, sub_zero]

/-- Partial derivative of the dual load subproblem value `g_N(μ)` with respect to coordinate `μ_i`
equals `dualLoadOpt μ i = exp((ln 2) * μ_i - 1)`. -/
theorem hasDerivAt_assocDualLoadVal_coord {α : Type*} [Fintype α] [DecidableEq α]
    (μ : α → ℝ) (i : α) :
    HasDerivAt (fun t : ℝ ↦ assocDualLoadVal (Function.update μ i t))
      (dualLoadOpt μ i) (μ i) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have hfun :
      (fun t : ℝ ↦ assocDualLoadVal (Function.update μ i t)) =
        fun t : ℝ ↦ ∑ k : α, Real.exp (Real.log 2 * Function.update μ i t k - 1) / Real.log 2 :=
    funext fun t ↦ assocDualLoadVal_def (Function.update μ i t)
  have hterm : ∀ k : α,
      HasDerivAt (fun t : ℝ ↦ Real.exp (Real.log 2 * Function.update μ i t k - 1) / Real.log 2)
        (if k = i then dualLoadOpt μ i else 0) (μ i) := by
    intro k
    by_cases hki : k = i
    · subst hki
      simp only [Function.update_self, ↓reduceIte]
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.log 2 * t - 1) (Real.log 2) (μ k) := by
        simpa using ((hasDerivAt_id (μ k)).const_mul (Real.log 2)).sub_const 1
      have hexp := (Real.hasDerivAt_exp (Real.log 2 * μ k - 1)).comp (μ k) hlin
      have hdiv := hexp.div_const (Real.log 2)
      refine hdiv.congr_deriv ?_
      rw [dualLoadOpt_def]
      field_simp
    · simp only [Function.update_of_ne hki, hki, ↓reduceIte]
      exact hasDerivAt_const (μ i) _
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun k _ ↦ hterm k
  rw [Finset.sum_ite_eq'] at hsum
  simp only [Finset.mem_univ, ↓reduceIte] at hsum
  rw [← hfun] at hsum
  exact hsum

/-- Partial derivative of the Lagrangian with respect to `μ_i` at `(x, μ)` equals
`dualLoadOpt μ i - assocBsLoad ω x i`, giving the descent/ascent direction in
`dualMultiplierStep` (`sol3`). -/
theorem hasDerivAt_assocLagrangian_coord {α κ : Type*} [Fintype α] [DecidableEq α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (μ : α → ℝ) (x : α → κ → ℝ) (i : α) :
    HasDerivAt
      (fun t : ℝ ↦
        (∑ i' : α, ∑ j : κ, (c i' j - ω j * Function.update μ i t i') * x i' j) +
          assocDualLoadVal (Function.update μ i t))
      (dualLoadOpt μ i - assocBsLoad ω x i) (μ i) := by
  have hterm : ∀ i' : α,
      HasDerivAt
        (fun t : ℝ ↦ ∑ j : κ, (c i' j - ω j * Function.update μ i t i') * x i' j)
        (if i' = i then -assocBsLoad ω x i else 0) (μ i) := by
    intro i'
    by_cases hi' : i' = i
    · subst hi'
      simp only [Function.update_self, ↓reduceIte]
      have hfun_i :
          (fun t : ℝ ↦ ∑ j : κ, (c i' j - ω j * t) * x i' j) =
            fun t : ℝ ↦ (∑ j : κ, c i' j * x i' j) - assocBsLoad ω x i' * t := by
        ext t
        have hpt : ∀ j : κ, (c i' j - ω j * t) * x i' j =
            c i' j * x i' j - (ω j * x i' j) * t := fun j ↦ by ring
        simp_rw [hpt, Finset.sum_sub_distrib, ← Finset.sum_mul, assocBsLoad_apply]
      rw [hfun_i]
      have hlin :
          HasDerivAt (fun t : ℝ ↦ assocBsLoad ω x i' * t) (assocBsLoad ω x i') (μ i') := by
        simpa using (hasDerivAt_id (μ i')).const_mul (assocBsLoad ω x i')
      exact ((hasDerivAt_const (μ i') (∑ j : κ, c i' j * x i' j)).sub hlin).congr_deriv
        (by ring)
    · simp only [Function.update_of_ne hi', hi', ↓reduceIte]
      exact hasDerivAt_const (μ i) _
  have huser :
      HasDerivAt
        (fun t : ℝ ↦
          ∑ i' : α, ∑ j : κ, (c i' j - ω j * Function.update μ i t i') * x i' j)
        (-assocBsLoad ω x i) (μ i) := by
    have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i' _ ↦ hterm i'
    rw [Finset.sum_ite_eq'] at hsum
    simp only [Finset.mem_univ, ↓reduceIte] at hsum
    exact hsum
  exact (huser.add (hasDerivAt_assocDualLoadVal_coord μ i)).congr_deriv (by ring)

/-- Algebraic splitting of `assocPrimalObj c ω x` via multipliers `μ : α → ℝ`. -/
private lemma assocPrimalObj_eq_lagrangian_sum {α κ : Type*} [Fintype α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) (x : α → κ → ℝ) (μ : α → ℝ) :
    assocPrimalObj c ω x =
      (∑ i : α, ∑ j : κ, (c i j - ω j * μ i) * x i j) +
        ∑ i : α, assocBsLoad ω x i * (μ i - Real.logb 2 (assocBsLoad ω x i)) := by
  rw [assocPrimalObj_def]
  have hmu :
      (∑ i : α, ∑ j : κ, (c i j - ω j * μ i) * x i j) =
        (∑ i : α, ∑ j : κ, c i j * x i j) - ∑ i : α, assocBsLoad ω x i * μ i := by
    have hterm : ∀ i : α,
        (∑ j : κ, (c i j - ω j * μ i) * x i j) =
          (∑ j : κ, c i j * x i j) - assocBsLoad ω x i * μ i := by
      intro i
      have hsub : ∀ j : κ, (c i j - ω j * μ i) * x i j = c i j * x i j - (ω j * x i j) * μ i :=
        fun j ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, assocBsLoad_apply]
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hN :
      (∑ i : α, assocBsLoad ω x i * (μ i - Real.logb 2 (assocBsLoad ω x i))) =
        (∑ i : α, assocBsLoad ω x i * μ i) -
          ∑ i : α, assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  linarith

/-- User-term upper bound by `assocDualUserVal c ω μ` on `AssocSimplex α κ`. -/
private lemma sum_user_term_le_assocDualUserVal {α κ : Type*} [Fintype α] [Nonempty α]
    [Fintype κ] (c : α → κ → ℝ) (ω : κ → ℝ) {x : α → κ → ℝ} (hx : x ∈ AssocSimplex α κ)
    (μ : α → ℝ) :
    (∑ i : α, ∑ j : κ, (c i j - ω j * μ i) * x i j) ≤ assocDualUserVal c ω μ := by
  rw [mem_assocSimplex_iff] at hx
  rw [assocDualUserVal_def, Finset.sum_comm]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  let Mj : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ c i j - ω j * μ i)
  calc
    (∑ i : α, (c i j - ω j * μ i) * x i j) ≤ ∑ i : α, Mj * x i j := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      exact mul_le_mul_of_nonneg_right
        (Finset.le_sup' (fun i' : α ↦ c i' j - ω j * μ i') (Finset.mem_univ i)) (hx.1 i j)
    _ = Mj * ∑ i : α, x i j := (Finset.mul_sum _ _ _).symm
    _ = Mj := by rw [hx.2 j, mul_one]

/-- Weak duality for (`max1_2_22`) and (`max1_7`): for every feasible `x ∈ AssocSimplex α κ` and
every multiplier vector `μ : α → ℝ`, `assocPrimalObj c ω x ≤ assocDualObj c ω μ`. -/
theorem assocPrimalObj_le_assocDualObj {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) {x : α → κ → ℝ}
    (hx : x ∈ AssocSimplex α κ) (μ : α → ℝ) :
    assocPrimalObj c ω x ≤ assocDualObj c ω μ := by
  have huser := sum_user_term_le_assocDualUserVal c ω hx μ
  have hload :
      (∑ i : α, assocBsLoad ω x i * (μ i - Real.logb 2 (assocBsLoad ω x i))) ≤
        assocDualLoadVal μ := by
    rw [assocDualLoadVal_def]
    exact Finset.sum_le_sum fun i _ ↦
      loadSubproblem_le_dualLoadVal μ i (assocBsLoad_nonneg hω hx i)
  rw [assocPrimalObj_eq_lagrangian_sum c ω x μ, assocDualObj_def]
  exact add_le_add huser hload

/-- Subgradient inequality for the dual objective `assocDualObj` (`max1_7`): if `x` is a greedy
binary association at multiplier `μ` (`IsGreedyAssoc c ω μ x`), then
`i ↦ dualLoadOpt μ i - assocBsLoad ω x i` is a subgradient of `assocDualObj c ω` at `μ`. -/
theorem assocDualObj_subgradient {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    {c : α → κ → ℝ} {ω : κ → ℝ} {μ : α → ℝ} {x : α → κ → ℝ}
    (hx : IsGreedyAssoc c ω μ x) (μ' : α → ℝ) :
    assocDualObj c ω μ + ∑ i : α, (dualLoadOpt μ i - assocBsLoad ω x i) * (μ' i - μ i) ≤
      assocDualObj c ω μ' := by
  have hx_simp : x ∈ AssocSimplex α κ := (isGreedyAssoc_def _ _ _ _ |>.mp hx).1
  have huser_eq : assocDualUserVal c ω μ =
      ∑ i : α, ∑ j : κ, (c i j - ω j * μ i) * x i j :=
    (isGreedyAssoc_attains_dualUserVal hx).symm
  have huser_le : (∑ i : α, ∑ j : κ, (c i j - ω j * μ' i) * x i j) ≤
      assocDualUserVal c ω μ' :=
    sum_user_term_le_assocDualUserVal c ω hx_simp μ'
  have huser_diff :
      (∑ i : α, ∑ j : κ, (c i j - ω j * μ' i) * x i j) -
        (∑ i : α, ∑ j : κ, (c i j - ω j * μ i) * x i j) =
        ∑ i : α, -(assocBsLoad ω x i) * (μ' i - μ i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    have hpt : ∀ j : κ, (c i j - ω j * μ' i) * x i j - (c i j - ω j * μ i) * x i j =
        -(ω j * x i j) * (μ' i - μ i) := fun j ↦ by ring
    simp_rw [hpt, ← Finset.sum_mul, Finset.sum_neg_distrib, assocBsLoad_apply]
  have huser_subgrad :
      assocDualUserVal c ω μ + ∑ i : α, -(assocBsLoad ω x i) * (μ' i - μ i) ≤
        assocDualUserVal c ω μ' := by
    linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hload_subgrad :
      assocDualLoadVal μ + ∑ i : α, dualLoadOpt μ i * (μ' i - μ i) ≤
        assocDualLoadVal μ' := by
    rw [assocDualLoadVal_def, assocDualLoadVal_def, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hexp_le : Real.log 2 * (μ' i - μ i) + 1 ≤ Real.exp (Real.log 2 * (μ' i - μ i)) :=
      Real.add_one_le_exp (Real.log 2 * (μ' i - μ i))
    have hfac : 0 ≤ Real.exp (Real.log 2 * μ i - 1) / Real.log 2 :=
      div_nonneg (le_of_lt (Real.exp_pos _)) (le_of_lt hlog2)
    have hmul := mul_le_mul_of_nonneg_left hexp_le hfac
    have hlhs : Real.exp (Real.log 2 * μ i - 1) / Real.log 2 * (Real.log 2 * (μ' i - μ i) + 1) =
        Real.exp (Real.log 2 * μ i - 1) / Real.log 2 + dualLoadOpt μ i * (μ' i - μ i) := by
      rw [dualLoadOpt_def]
      have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
      field_simp
      ring
    have hrhs : Real.exp (Real.log 2 * μ i - 1) / Real.log 2 *
        Real.exp (Real.log 2 * (μ' i - μ i)) =
        Real.exp (Real.log 2 * μ' i - 1) / Real.log 2 := by
      have hexp_add :
          Real.exp (Real.log 2 * μ i - 1) * Real.exp (Real.log 2 * (μ' i - μ i)) =
            Real.exp (Real.log 2 * μ' i - 1) := by
        rw [← Real.exp_add]
        congr 1
        ring
      rw [div_mul_eq_mul_div, hexp_add]
    linarith
  have hsplit :
      (∑ i : α, (dualLoadOpt μ i - assocBsLoad ω x i) * (μ' i - μ i)) =
        (∑ i : α, dualLoadOpt μ i * (μ' i - μ i)) +
          ∑ i : α, -(assocBsLoad ω x i) * (μ' i - μ i) := by
    have hpt : ∀ i : α, (dualLoadOpt μ i - assocBsLoad ω x i) * (μ' i - μ i) =
        dualLoadOpt μ i * (μ' i - μ i) + -(assocBsLoad ω x i) * (μ' i - μ i) :=
      fun i ↦ by ring
    simp_rw [hpt, Finset.sum_add_distrib]
  rw [assocDualObj_def, assocDualObj_def, hsplit]
  linarith

/-! ### Strong Duality, Complementary Slackness, and Binary Optimality (`Theorem 3`) -/

/-- Lower bound on the decrease of `N * log₂ N` under a positive decrement `0 ≤ t ≤ N / 2`:
`t * (log₂(N / 2) + 1 / ln 2) ≤ N * log₂ N - (N - t) * log₂(N - t)`. -/
private lemma mul_logb_sub_ge_lower {N t : ℝ} (hN : 0 < N) (ht0 : 0 ≤ t) (ht2 : t ≤ N / 2) :
    t * (Real.logb 2 (N / 2) + 1 / Real.log 2) ≤
      N * Real.logb 2 N - (N - t) * Real.logb 2 (N - t) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hNt_pos : 0 < N - t := by linarith
  have hNt_ge : N / 2 ≤ N - t := by linarith
  have hlog_sub := Real.log_le_sub_one_of_pos (div_pos hNt_pos hN)
  have hlog_ratio : Real.log ((N - t) / N) = Real.log (N - t) - Real.log N :=
    Real.log_div (ne_of_gt hNt_pos) (ne_of_gt hN)
  have hmul_N : N * (Real.log (N - t) - Real.log N) ≤ N * ((N - t) / N - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hN)
  have hrhs_N : N * ((N - t) / N - 1) = -t := by field_simp; ring
  have hnat : t * (Real.log (N - t) + 1) ≤ N * Real.log N - (N - t) * Real.log (N - t) := by
    linarith
  have hlog_mono : Real.log (N / 2) ≤ Real.log (N - t) := Real.log_le_log (by linarith) hNt_ge
  have hnat2 : t * (Real.log (N / 2) + 1) ≤ N * Real.log N - (N - t) * Real.log (N - t) :=
    le_trans (mul_le_mul_of_nonneg_left (by linarith) ht0) hnat
  have hdiv := div_le_div_of_nonneg_right hnat2 (le_of_lt hlog2)
  have heq1 : t * (Real.log (N / 2) + 1) / Real.log 2 =
      t * (Real.logb 2 (N / 2) + 1 / Real.log 2) := by rw [Real.logb]; ring
  have heq2 : (N * Real.log N - (N - t) * Real.log (N - t)) / Real.log 2 =
      N * Real.logb 2 N - (N - t) * Real.logb 2 (N - t) := by rw [Real.logb, Real.logb]; ring
  linarith

/-- Perturbation lemma: at any continuous maximizer `x ∈ AssocSimplex α κ` of `assocPrimalObj c ω`,
every BS has strictly positive weighted load `assocBsLoad ω x i > 0`. -/
private lemma assocBsLoad_pos_of_isMaxOn {α κ : Type*} [Fintype α] [Fintype κ]
    [Nonempty κ] (c : α → κ → ℝ) {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) {x : α → κ → ℝ}
    (hx : x ∈ AssocSimplex α κ) (hmax : IsMaxOn (assocPrimalObj c ω) (AssocSimplex α κ) x) :
    ∀ i : α, 0 < assocBsLoad ω x i := by
  classical
  have hx_simp := hx
  rw [mem_assocSimplex_iff] at hx_simp
  intro i₀
  by_contra hle
  push Not at hle
  have hN0 : assocBsLoad ω x i₀ = 0 := le_antisymm hle (assocBsLoad_nonneg hω hx i₀)
  have hx0_all : ∀ j : κ, x i₀ j = 0 := by
    intro j
    have hsum0 : ∑ l : κ, ω l * x i₀ l = 0 := by simpa [assocBsLoad_apply] using hN0
    have hmul0 := (Finset.sum_eq_zero_iff_of_nonneg fun l _ ↦
      mul_nonneg (le_of_lt (hω l)) (hx_simp.1 i₀ l)).mp hsum0 j (Finset.mem_univ j)
    exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (hω j))
  rcases ‹Nonempty κ› with ⟨j₀⟩
  have hex_i1 : ∃ i₁ : α, 0 < x i₁ j₀ := by
    by_contra hnone
    push Not at hnone
    have hle0 : ∑ i : α, x i j₀ ≤ 0 := Finset.sum_nonpos fun i _ ↦ hnone i
    linarith [hx_simp.2 j₀]
  obtain ⟨i₁, hi1_pos⟩ := hex_i1
  have hne : i₁ ≠ i₀ := fun heq ↦ lt_irrefl (0 : ℝ) (by rwa [heq, hx0_all j₀] at hi1_pos)
  have hN1_pos : 0 < assocBsLoad ω x i₁ := by
    rw [assocBsLoad_apply]
    exact lt_of_lt_of_le (mul_pos (hω j₀) hi1_pos)
      (Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hω j)) (hx_simp.1 i₁ j))
        (Finset.mem_univ j₀))
  let pert : ℝ → α → κ → ℝ :=
    fun ε i j ↦ x i j + (if j = j₀ then (if i = i₀ then ε else if i = i₁ then -ε else 0) else 0)
  have hpert_mem : ∀ {ε : ℝ}, 0 ≤ ε → ε ≤ x i₁ j₀ → pert ε ∈ AssocSimplex α κ := by
    intro ε hε0 hε1
    rw [mem_assocSimplex_iff]
    refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
    · dsimp only [pert]
      by_cases hj : j = j₀
      · subst hj
        by_cases hi0 : i = i₀
        · simp only [↓reduceIte, hi0]; linarith [hx_simp.1 i₀ j]
        · by_cases hi1 : i = i₁
          · subst hi1; simp only [↓reduceIte, hi0]; linarith
          · simp [hi0, hi1, hx_simp.1 i j]
      · simp [hj, hx_simp.1 i j]
    · by_cases hj : j = j₀
      · subst hj
        simp only [pert, ↓reduceIte, Finset.sum_add_distrib, hx_simp.2 j]
        have hsum_d :
            (∑ i : α, if i = i₀ then ε else if i = i₁ then -ε else 0) = 0 := by
          have hsplit_i : ∀ i : α, (if i = i₀ then ε else if i = i₁ then -ε else 0) =
              (if i = i₀ then ε else 0) + (if i = i₁ then -ε else 0) := fun i ↦ by
            by_cases h0 : i = i₀ <;> simp [h0, hne.symm]
          simp [hsplit_i, Finset.sum_add_distrib]
        linarith
      · simp [pert, hj, hx_simp.2 j]
  have hpert_load_other : ∀ (ε : ℝ) {i : α}, i ≠ i₀ → i ≠ i₁ →
      assocBsLoad ω (pert ε) i = assocBsLoad ω x i := by
    intro ε i hi0 hi1
    exact Finset.sum_congr rfl fun j _ ↦ by simp [pert, hi0, hi1]
  have hpert_load_i0 : ∀ ε : ℝ, assocBsLoad ω (pert ε) i₀ = ω j₀ * ε := by
    intro ε
    rw [assocBsLoad_apply]
    have hterm : ∀ j : κ,
        ω j * pert ε i₀ j = ω j * x i₀ j + if j = j₀ then ω j₀ * ε else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; dsimp only [pert]; simp only [↓reduceIte]; ring
      · simp [pert, hj]
    simp_rw [hterm, Finset.sum_add_distrib, ← assocBsLoad_apply, hN0, zero_add]
    simp
  have hpert_load_i1 : ∀ ε : ℝ, assocBsLoad ω (pert ε) i₁ = assocBsLoad ω x i₁ - ω j₀ * ε := by
    intro ε
    rw [assocBsLoad_apply]
    have hterm : ∀ j : κ,
        ω j * pert ε i₁ j = ω j * x i₁ j + if j = j₀ then -(ω j₀ * ε) else 0 := by
      intro j
      by_cases hj : j = j₀
      · subst hj; dsimp only [pert]; simp only [↓reduceIte, hne]; ring
      · simp [pert, hj]
    simp_rw [hterm, Finset.sum_add_distrib, ← assocBsLoad_apply]
    simp [sub_eq_add_neg]
  have hpert_lin : ∀ ε : ℝ,
      (∑ i : α, ∑ j : κ, c i j * pert ε i j) - (∑ i : α, ∑ j : κ, c i j * x i j) =
        (c i₀ j₀ - c i₁ j₀) * ε := by
    intro ε
    have hterm : ∀ i : α, ∀ j : κ, c i j * pert ε i j - c i j * x i j = if j = j₀ then
        (if i = i₀ then c i₀ j₀ * ε else if i = i₁ then -(c i₁ j₀ * ε) else 0) else 0 := by
      intro i j
      by_cases hj : j = j₀
      · subst hj
        by_cases hi0 : i = i₀
        · subst hi0; dsimp only [pert]; simp only [↓reduceIte]; ring
        · by_cases hi1 : i = i₁
          · subst hi1; dsimp only [pert]; simp only [↓reduceIte, hi0]; ring
          · simp [pert, hi0, hi1]
      · simp [pert, hj]
    rw [← Finset.sum_sub_distrib]
    simp_rw [← Finset.sum_sub_distrib, hterm]
    rw [Finset.sum_comm]
    have hsum_j :
        (∑ j : κ, ∑ i : α, if j = j₀ then
            (if i = i₀ then c i₀ j₀ * ε else if i = i₁ then -(c i₁ j₀ * ε) else 0)
          else 0) =
          ∑ i : α, if i = i₀ then c i₀ j₀ * ε else if i = i₁ then -(c i₁ j₀ * ε) else 0 := by
      refine (Finset.sum_eq_single j₀ (fun j _ hj ↦ by simp [hj])
        (fun hmem ↦ (hmem (Finset.mem_univ j₀)).elim)).trans ?_
      simp
    have hsum_i :
        (∑ i : α, if i = i₀ then c i₀ j₀ * ε else if i = i₁ then -(c i₁ j₀ * ε) else 0) =
          c i₀ j₀ * ε - c i₁ j₀ * ε := by
      have hsplit_i : ∀ i : α, (if i = i₀ then c i₀ j₀ * ε else if i = i₁ then -(c i₁ j₀ * ε)
          else 0) = (if i = i₀ then c i₀ j₀ * ε else 0) +
            (if i = i₁ then -(c i₁ j₀ * ε) else 0) := fun i ↦ by
        by_cases h0 : i = i₀ <;> simp [h0, hne.symm]
      simp_rw [hsplit_i, Finset.sum_add_distrib]
      simp [sub_eq_add_neg]
    rw [hsum_j, hsum_i]
    ring
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let M : ℝ := ((c i₀ j₀ - c i₁ j₀) +
      ω j₀ * (Real.logb 2 (assocBsLoad ω x i₁ / 2) + 1 / Real.log 2)) / ω j₀ -
    Real.logb 2 (ω j₀)
  let ε : ℝ := min (x i₁ j₀ / 2) (2 ^ (M - 1))
  have hε_pos : 0 < ε := lt_min (half_pos hi1_pos) (Real.rpow_pos_of_pos zero_lt_two _)
  have hε_le_half : ε ≤ x i₁ j₀ / 2 := min_le_left _ _
  have hε_le : ε ≤ x i₁ j₀ := le_trans hε_le_half (by linarith)
  have hlogε : Real.logb 2 ε ≤ M - 1 :=
    (Real.logb_le_iff_le_rpow one_lt_two hε_pos).mpr (min_le_right _ _)
  have hωε_pos : 0 < ω j₀ * ε := mul_pos (hω j₀) hε_pos
  have hωε_le2 : ω j₀ * ε ≤ assocBsLoad ω x i₁ / 2 := by
    rw [assocBsLoad_apply]
    have h1 := mul_le_mul_of_nonneg_left hε_le_half (le_of_lt (hω j₀))
    have h2 := Finset.single_le_sum (fun j _ ↦ mul_nonneg (le_of_lt (hω j)) (hx_simp.1 i₁ j))
      (Finset.mem_univ j₀)
    linarith
  have hdiff_ent := mul_logb_sub_ge_lower hN1_pos (le_of_lt hωε_pos) hωε_le2
  have hsum_ent :
      (∑ i : α, assocBsLoad ω (pert ε) i * Real.logb 2 (assocBsLoad ω (pert ε) i)) -
        (∑ i : α, assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i)) =
        ω j₀ * ε * Real.logb 2 (ω j₀ * ε) +
          ((assocBsLoad ω x i₁ - ω j₀ * ε) * Real.logb 2 (assocBsLoad ω x i₁ - ω j₀ * ε) -
            assocBsLoad ω x i₁ * Real.logb 2 (assocBsLoad ω x i₁)) := by
    rw [← Finset.sum_sub_distrib]
    have hsplit_i : ∀ i : α,
        assocBsLoad ω (pert ε) i * Real.logb 2 (assocBsLoad ω (pert ε) i) -
          assocBsLoad ω x i * Real.logb 2 (assocBsLoad ω x i) =
          (if i = i₀ then ω j₀ * ε * Real.logb 2 (ω j₀ * ε) else 0) +
            (if i = i₁ then
              (assocBsLoad ω x i₁ - ω j₀ * ε) * Real.logb 2 (assocBsLoad ω x i₁ - ω j₀ * ε) -
                assocBsLoad ω x i₁ * Real.logb 2 (assocBsLoad ω x i₁)
              else 0) := by
      intro i
      by_cases h0 : i = i₀
      · subst h0; rw [hpert_load_i0 ε, hN0]; simp [hne.symm]
      · by_cases h1 : i = i₁
        · subst h1; rw [hpert_load_i1 ε]; simp [h0]
        · rw [hpert_load_other ε h0 h1]; simp [h0, h1]
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    simp
  have hobj_diff :
      assocPrimalObj c ω (pert ε) - assocPrimalObj c ω x =
        (c i₀ j₀ - c i₁ j₀) * ε - ω j₀ * ε * Real.logb 2 (ω j₀ * ε) +
          (assocBsLoad ω x i₁ * Real.logb 2 (assocBsLoad ω x i₁) -
            (assocBsLoad ω x i₁ - ω j₀ * ε) * Real.logb 2 (assocBsLoad ω x i₁ - ω j₀ * ε)) := by
    rw [assocPrimalObj_def, assocPrimalObj_def]
    linarith [hpert_lin ε, hsum_ent]
  have hlog_mul : Real.logb 2 (ω j₀ * ε) = Real.logb 2 (ω j₀) + Real.logb 2 ε :=
    Real.logb_mul (ne_of_gt (hω j₀)) (ne_of_gt hε_pos)
  have hM_def : ω j₀ * (M + Real.logb 2 (ω j₀)) =
      (c i₀ j₀ - c i₁ j₀) + ω j₀ * (Real.logb 2 (assocBsLoad ω x i₁ / 2) + 1 / Real.log 2) := by
    have hω0 : ω j₀ ≠ 0 := ne_of_gt (hω j₀)
    dsimp only [M]; field_simp; ring
  have hpos_factor : 0 < (c i₀ j₀ - c i₁ j₀) +
      ω j₀ * (Real.logb 2 (assocBsLoad ω x i₁ / 2) + 1 / Real.log 2) -
      ω j₀ * (Real.logb 2 (ω j₀) + Real.logb 2 ε) := by
    have hsub_le := mul_le_mul_of_nonneg_left (show Real.logb 2 (ω j₀) + Real.logb 2 ε ≤
      M + Real.logb 2 (ω j₀) - 1 by linarith) (le_of_lt (hω j₀))
    linarith [hω j₀]
  have hstrict := mul_pos hpos_factor hε_pos
  have hobj_ge : ((c i₀ j₀ - c i₁ j₀) +
      ω j₀ * (Real.logb 2 (assocBsLoad ω x i₁ / 2) + 1 / Real.log 2) -
      ω j₀ * (Real.logb 2 (ω j₀) + Real.logb 2 ε)) * ε ≤
      assocPrimalObj c ω (pert ε) - assocPrimalObj c ω x := by
    rw [hobj_diff, hlog_mul]
    have hlin_id : ((c i₀ j₀ - c i₁ j₀) +
        ω j₀ * (Real.logb 2 (assocBsLoad ω x i₁ / 2) + 1 / Real.log 2) -
        ω j₀ * (Real.logb 2 (ω j₀) + Real.logb 2 ε)) * ε =
        (c i₀ j₀ - c i₁ j₀) * ε - ω j₀ * ε * (Real.logb 2 (ω j₀) + Real.logb 2 ε) +
          ω j₀ * ε * (Real.logb 2 (assocBsLoad ω x i₁ / 2) + 1 / Real.log 2) := by ring
    linarith [hdiff_ent, hlin_id]
  have hle_max : assocPrimalObj c ω (pert ε) ≤ assocPrimalObj c ω x :=
    hmax (hpert_mem (le_of_lt hε_pos) hε_le)
  linarith

/-- First-order optimality condition on `AssocSimplex`: at a continuous maximizer `x` with
`∀ i, 0 < assocBsLoad ω x i`, for `μStar i = log₂(assocBsLoad ω x i) + 1 / ln 2`, the matrix `x`
maximizes the linearized objective `∑ i j, (c i j - ω j * μStar i) * z i j` over
`AssocSimplex α κ`. -/
private lemma linear_isMaxOn_of_assocPrimalObj_isMaxOn {α κ : Type*} [Fintype α] [Fintype κ]
    (c : α → κ → ℝ) (ω : κ → ℝ) {x : α → κ → ℝ}
    (hx : x ∈ AssocSimplex α κ) (hmax : IsMaxOn (assocPrimalObj c ω) (AssocSimplex α κ) x)
    (hNpos : ∀ i : α, 0 < assocBsLoad ω x i) :
    let μStar : α → ℝ := fun i ↦ Real.logb 2 (assocBsLoad ω x i) + 1 / Real.log 2
    ∀ z ∈ AssocSimplex α κ,
      (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * z i j) ≤
        (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * x i j) := by
  intro μStar z hz
  have hconv : Convex ℝ (AssocSimplex α κ) := convex_assocSimplex α κ
  let φ : ℝ → ℝ := fun t ↦ assocPrimalObj c ω (t • z + (1 - t) • x)
  have hφ_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≤ φ 0 := by
    intro t ht
    have ht_mem := hconv hz hx ht.1 (sub_nonneg.mpr ht.2) (by ring)
    have hφ0_eq : φ 0 = assocPrimalObj c ω x := by dsimp only [φ]; simp
    rw [hφ0_eq]
    exact hmax ht_mem
  have hderiv_each : ∀ i : α, HasDerivAt (fun t : ℝ ↦ assocBsLoad ω (t • z + (1 - t) • x) i *
      Real.logb 2 (assocBsLoad ω (t • z + (1 - t) • x) i))
      ((assocBsLoad ω z i - assocBsLoad ω x i) * μStar i) 0 := by
    intro i
    let N0 : ℝ := assocBsLoad ω x i
    let dN : ℝ := assocBsLoad ω z i - assocBsLoad ω x i
    have hlin_pt : ∀ t : ℝ, assocBsLoad ω (t • z + (1 - t) • x) i = N0 + t * dN := by
      intro t
      simp only [assocBsLoad_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, N0, dN]
      have hterm : ∀ j : κ, ω j * (t * z i j + (1 - t) * x i j) =
          ω j * x i j + t * (ω j * z i j - ω j * x i j) := fun j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hd_aff : HasDerivAt (fun t : ℝ ↦ N0 + t * dN) dN 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const dN).const_add N0
    have hcomp_neg := (Real.hasDerivAt_negMulLog (ne_of_gt (hNpos i))).comp_of_eq (0 : ℝ) hd_aff
      (by ring)
    have hcomp_logb : HasDerivAt (fun t : ℝ ↦ -(Real.negMulLog (N0 + t * dN) / Real.log 2))
        (-(dN * (-Real.log N0 - 1) / Real.log 2)) 0 :=
      ((hcomp_neg.div_const (Real.log 2)).neg).congr_deriv (by ring)
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    have hfun_eq : (fun t : ℝ ↦ assocBsLoad ω (t • z + (1 - t) • x) i *
        Real.logb 2 (assocBsLoad ω (t • z + (1 - t) • x) i)) =
        fun t : ℝ ↦ -(Real.negMulLog (N0 + t * dN) / Real.log 2) := by
      ext t; rw [hlin_pt t, Real.negMulLog_def, Real.logb]; dsimp only; field_simp
    have hderiv_val : -(dN * (-Real.log N0 - 1) / Real.log 2) = dN * μStar i := by
      dsimp only [μStar, N0]; rw [Real.logb]; field_simp; ring
    rw [hfun_eq, ← hderiv_val]
    exact hcomp_logb
  have hderiv_lin :
      HasDerivAt (fun t : ℝ ↦ ∑ i : α, ∑ j : κ, c i j * (t • z + (1 - t) • x) i j)
        ((∑ i : α, ∑ j : κ, c i j * z i j) - ∑ i : α, ∑ j : κ, c i j * x i j) 0 := by
    have haff : (fun t : ℝ ↦ ∑ i : α, ∑ j : κ, c i j * (t • z + (1 - t) • x) i j) = fun t : ℝ ↦
        (∑ i : α, ∑ j : κ, c i j * x i j) +
          t * ((∑ i : α, ∑ j : κ, c i j * z i j) - ∑ i : α, ∑ j : κ, c i j * x i j) := by
      ext t
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have hterm : ∀ i : α, ∀ j : κ, c i j * (t * z i j + (1 - t) * x i j) =
          c i j * x i j + t * (c i j * z i j - c i j * x i j) := fun i j ↦ by ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    rw [haff]
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      ((∑ i : α, ∑ j : κ, c i j * z i j) - ∑ i : α, ∑ j : κ, c i j * x i j)).const_add
      (∑ i : α, ∑ j : κ, c i j * x i j)
  have hderiv_sum_ent :
      HasDerivAt (fun t : ℝ ↦ ∑ i : α, assocBsLoad ω (t • z + (1 - t) • x) i *
          Real.logb 2 (assocBsLoad ω (t • z + (1 - t) • x) i))
        (∑ i : α, (assocBsLoad ω z i - assocBsLoad ω x i) * μStar i) 0 := by
    simpa using HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hderiv_each i
  let derivVal : ℝ := ((∑ i : α, ∑ j : κ, c i j * z i j) - ∑ i : α, ∑ j : κ, c i j * x i j) -
    ∑ i : α, (assocBsLoad ω z i - assocBsLoad ω x i) * μStar i
  have hderiv_φ : HasDerivAt φ derivVal 0 := by
    have hφ_eq : φ = fun t : ℝ ↦ (∑ i : α, ∑ j : κ, c i j * (t • z + (1 - t) • x) i j) -
        ∑ i : α, assocBsLoad ω (t • z + (1 - t) • x) i *
          Real.logb 2 (assocBsLoad ω (t • z + (1 - t) • x) i) :=
      funext fun t ↦ assocPrimalObj_def c ω (t • z + (1 - t) • x)
    rw [hφ_eq]; exact hderiv_lin.sub hderiv_sum_ent
  have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ * (φ (0 + t) - φ 0)) (𝓝[>] 0) (𝓝 derivVal) := by
    simpa [smul_eq_mul] using hderiv_φ.tendsto_slope_zero_right
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t⁻¹ * (φ (0 + t) - φ 0) ≤ 0 := by
    have hmem : Set.Icc (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) :=
      Set.ordConnected_Icc.mem_nhdsGT (Set.left_mem_Icc.mpr zero_le_one)
        (Set.right_mem_Icc.mpr zero_le_one) zero_lt_one
    filter_upwards [hmem, self_mem_nhdsWithin] with t ht htpos
    rw [Set.mem_Ioi] at htpos
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (le_of_lt htpos))
      (sub_nonpos.mpr (by rw [zero_add]; exact hφ_le t ht))
  have hderiv_nonpos : derivVal ≤ 0 := le_of_tendsto htend hev
  have hrewrite : derivVal = (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * z i j) -
      (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * x i j) := by
    dsimp only [derivVal]
    have hexpand : ∀ w : α → κ → ℝ, (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * w i j) =
        (∑ i : α, ∑ j : κ, c i j * w i j) - ∑ i : α, assocBsLoad ω w i * μStar i := by
      intro w
      have hterm : ∀ i : α, (∑ j : κ, (c i j - ω j * μStar i) * w i j) =
          (∑ j : κ, c i j * w i j) - assocBsLoad ω w i * μStar i := by
        intro i
        have hsub : ∀ j : κ, (c i j - ω j * μStar i) * w i j =
            c i j * w i j - (ω j * w i j) * μStar i := fun j ↦ by ring
        simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.sum_mul, assocBsLoad_apply]
      simp_rw [hterm, Finset.sum_sub_distrib]
    rw [hexpand z, hexpand x]; simp_rw [sub_mul, Finset.sum_sub_distrib]; ring
  linarith

/-- **Strong duality and KKT complementarity for the relaxed user-association problem**
(`max1_2_22` / `max1_7`, lines 372–387): for any nonempty finite BS set `α`, nonempty finite user
set `κ`, positive user priorities `ω > 0`, and link coefficients `c : α → κ → ℝ`, there exist dual
multipliers `μStar : α → ℝ` and a continuous association matrix `xTil ∈ AssocSimplex α κ` such that:
1. `xTil` has strictly positive load `0 < assocBsLoad ω xTil i = dualLoadOpt μStar i` at every BS;
2. `xTil` satisfies complementary slackness with respect to (`sol1`): every positive entry
   `0 < xTil i j` maximizes `k ↦ c k j - ω j * μStar k`;
3. zero duality gap holds: `assocPrimalObj c ω xTil = assocDualObj c ω μStar`; and
4. `xTil` globally maximizes `assocPrimalObj c ω` over `AssocSimplex α κ`. -/
theorem theorem_3_strong_duality {α κ : Type*} [Fintype α]
    [Nonempty α] [Fintype κ] [Nonempty κ] (c : α → κ → ℝ) {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) :
    ∃ (μStar : α → ℝ) (xTil : α → κ → ℝ),
      xTil ∈ AssocSimplex α κ ∧
        (∀ i : α, 0 < assocBsLoad ω xTil i ∧ assocBsLoad ω xTil i = dualLoadOpt μStar i) ∧
          (∀ i j, 0 < xTil i j → ∀ k : α, c k j - ω j * μStar k ≤ c i j - ω j * μStar i) ∧
            assocPrimalObj c ω xTil = assocDualObj c ω μStar ∧
              IsMaxOn (assocPrimalObj c ω) (AssocSimplex α κ) xTil := by
  classical
  obtain ⟨xTil, hxTil, hmaxTil⟩ :=
    (isCompact_assocSimplex α κ).exists_isMaxOn (nonempty_assocSimplex α κ)
      (continuous_assocPrimalObj c ω).continuousOn
  have hNpos : ∀ i : α, 0 < assocBsLoad ω xTil i :=
    assocBsLoad_pos_of_isMaxOn c hω hxTil hmaxTil
  let μStar : α → ℝ := fun i ↦ Real.logb 2 (assocBsLoad ω xTil i) + 1 / Real.log 2
  have hlin_max := linear_isMaxOn_of_assocPrimalObj_isMaxOn c ω hxTil hmaxTil hNpos
  obtain ⟨xBin, hxBin_greedy⟩ := exists_isGreedyAssoc c ω μStar
  have hxBin_simp : xBin ∈ AssocSimplex α κ := (isGreedyAssoc_def _ _ _ _ |>.mp hxBin_greedy).1
  have hxBin_user :
      (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * xBin i j) = assocDualUserVal c ω μStar :=
    isGreedyAssoc_attains_dualUserVal hxBin_greedy
  have hxTil_user_ge :
      assocDualUserVal c ω μStar ≤ ∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * xTil i j := by
    rw [← hxBin_user]
    exact hlin_max xBin hxBin_simp
  have hxTil_user_le := sum_user_term_le_assocDualUserVal c ω hxTil μStar
  have huser_eq :
      (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * xTil i j) = assocDualUserVal c ω μStar :=
    le_antisymm hxTil_user_le hxTil_user_ge
  have hN_eq_opt : ∀ i : α, assocBsLoad ω xTil i = dualLoadOpt μStar i := by
    intro i
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [dualLoadOpt_def]
    dsimp only [μStar]
    have harg :
        Real.log 2 * (Real.logb 2 (assocBsLoad ω xTil i) + 1 / Real.log 2) - 1 =
          Real.log (assocBsLoad ω xTil i) := by
      rw [Real.logb]
      field_simp
      ring
    rw [harg, Real.exp_log (hNpos i)]
  have hxTil_load :
      (∑ i : α, assocBsLoad ω xTil i * (μStar i - Real.logb 2 (assocBsLoad ω xTil i))) =
        assocDualLoadVal μStar := by
    rw [assocDualLoadVal_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (loadSubproblem_eq_iff μStar i (le_of_lt (hNpos i))).mpr (hN_eq_opt i)
  have hxTil_eq_dual : assocPrimalObj c ω xTil = assocDualObj c ω μStar := by
    rw [assocPrimalObj_eq_lagrangian_sum c ω xTil μStar, huser_eq, hxTil_load, assocDualObj_def]
  have hcs : ∀ i j, 0 < xTil i j → ∀ k : α, c k j - ω j * μStar k ≤ c i j - ω j * μStar i := by
    intro i₀ j₀ hx0 k
    have hx_simp := hxTil
    rw [mem_assocSimplex_iff] at hx_simp
    let Mj : κ → ℝ :=
      fun j ↦ Finset.univ.sup' Finset.univ_nonempty (fun i : α ↦ c i j - ω j * μStar i)
    have hterm_le : ∀ j : κ,
        (∑ i : α, (c i j - ω j * μStar i) * xTil i j) ≤ Mj j := by
      intro j
      calc
        (∑ i : α, (c i j - ω j * μStar i) * xTil i j) ≤ ∑ i : α, Mj j * xTil i j := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          exact mul_le_mul_of_nonneg_right
            (Finset.le_sup' (fun i' : α ↦ c i' j - ω j * μStar i') (Finset.mem_univ i))
            (hx_simp.1 i j)
        _ = Mj j * ∑ i : α, xTil i j := (Finset.mul_sum _ _ _).symm
        _ = Mj j := by rw [hx_simp.2 j, mul_one]
    have hsum_j_eq :
        (∑ j : κ, ∑ i : α, (c i j - ω j * μStar i) * xTil i j) = ∑ j : κ, Mj j := by
      rw [Finset.sum_comm]
      exact huser_eq.trans (assocDualUserVal_def c ω μStar)
    have hj0_eq :
        (∑ i : α, (c i j₀ - ω j₀ * μStar i) * xTil i j₀) = Mj j₀ := by
      by_contra hne_j
      have hlt_j : (∑ i : α, (c i j₀ - ω j₀ * μStar i) * xTil i j₀) < Mj j₀ :=
        lt_of_le_of_ne (hterm_le j₀) hne_j
      have hlt_sum :
          (∑ j : κ, ∑ i : α, (c i j - ω j * μStar i) * xTil i j) < ∑ j : κ, Mj j :=
        Finset.sum_lt_sum (fun j _ ↦ hterm_le j) ⟨j₀, Finset.mem_univ j₀, hlt_j⟩
      linarith
    have hdiff_nonneg : ∀ i : α, 0 ≤ (Mj j₀ - (c i j₀ - ω j₀ * μStar i)) * xTil i j₀ :=
      fun i ↦ mul_nonneg (sub_nonneg.mpr
        (Finset.le_sup' (fun i' : α ↦ c i' j₀ - ω j₀ * μStar i') (Finset.mem_univ i)))
        (hx_simp.1 i j₀)
    have hdiff_sum :
        (∑ i : α, (Mj j₀ - (c i j₀ - ω j₀ * μStar i)) * xTil i j₀) = 0 := by
      have hsub : ∀ i : α,
          (Mj j₀ - (c i j₀ - ω j₀ * μStar i)) * xTil i j₀ =
            Mj j₀ * xTil i j₀ - (c i j₀ - ω j₀ * μStar i) * xTil i j₀ := fun i ↦ by ring
      simp_rw [hsub, Finset.sum_sub_distrib, ← Finset.mul_sum, hx_simp.2 j₀, mul_one, hj0_eq,
        sub_self]
    have hi0_zero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hdiff_nonneg i).mp hdiff_sum i₀
      (Finset.mem_univ i₀)
    have hgap0 : Mj j₀ - (c i₀ j₀ - ω j₀ * μStar i₀) = 0 :=
      (mul_eq_zero.mp hi0_zero).resolve_right (ne_of_gt hx0)
    have hle_M : c k j₀ - ω j₀ * μStar k ≤ Mj j₀ :=
      Finset.le_sup' (fun i' : α ↦ c i' j₀ - ω j₀ * μStar i') (Finset.mem_univ k)
    linarith
  exact ⟨μStar, xTil, hxTil, fun i ↦ ⟨hNpos i, hN_eq_opt i⟩, hcs, hxTil_eq_dual, hmaxTil⟩

/-- **Sharp sufficient condition 1 (load-matching greedy rule)**: if `xStar` satisfies the greedy
rule `IsGreedyAssoc c ω μStar xStar` and matches the dual load optimum
`assocBsLoad ω xStar i = dualLoadOpt μStar i` for every BS `i`, then `xStar` achieves zero duality
gap and global optimality over the continuous relaxation `AssocSimplex α κ`. -/
theorem theorem_3_binary_of_load_eq {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) {ω : κ → ℝ} (hω : ∀ j, 0 < ω j) {μStar : α → ℝ} {xStar : α → κ → ℝ}
    (hgreedy : IsGreedyAssoc c ω μStar xStar)
    (hload : ∀ i : α, assocBsLoad ω xStar i = dualLoadOpt μStar i) :
    assocPrimalObj c ω xStar = assocDualObj c ω μStar ∧
      IsMaxOn (assocPrimalObj c ω) (AssocSimplex α κ) xStar := by
  have hx_simp : xStar ∈ AssocSimplex α κ := (isGreedyAssoc_def _ _ _ _ |>.mp hgreedy).1
  have huser : (∑ i : α, ∑ j : κ, (c i j - ω j * μStar i) * xStar i j) =
      assocDualUserVal c ω μStar :=
    isGreedyAssoc_attains_dualUserVal hgreedy
  have hload_val :
      (∑ i : α, assocBsLoad ω xStar i * (μStar i - Real.logb 2 (assocBsLoad ω xStar i))) =
        assocDualLoadVal μStar := by
    rw [assocDualLoadVal_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (loadSubproblem_eq_iff μStar i (assocBsLoad_nonneg hω hx_simp i)).mpr (hload i)
  have heq : assocPrimalObj c ω xStar = assocDualObj c ω μStar := by
    rw [assocPrimalObj_eq_lagrangian_sum c ω xStar μStar, huser, hload_val, assocDualObj_def]
  refine ⟨heq, fun z hz ↦ ?_⟩
  rw [heq]
  exact assocPrimalObj_le_assocDualObj c hω hz μStar

/-- **Sharp sufficient condition 2 (no dual ties at optimal multipliers)**: if at a primal-dual
optimal pair `(μStar, xTil)` from `theorem_3_strong_duality`, every user `j : κ` has a unique
BS attaining `max_k (c k j - ω j * μStar k)`, then `xTil` itself is binary (`IsGreedyAssoc`),
achieves zero duality gap, and is globally optimal over `AssocSimplex α κ`. -/
theorem theorem_3_binary_of_unique_argmax {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
    (c : α → κ → ℝ) {ω : κ → ℝ} (hω : ∀ j, 0 < ω j)
    {μStar : α → ℝ} {xTil : α → κ → ℝ}
    (hxTil : xTil ∈ AssocSimplex α κ)
    (hcs : ∀ i j, 0 < xTil i j → ∀ k : α, c k j - ω j * μStar k ≤ c i j - ω j * μStar i)
    (hgap : assocPrimalObj c ω xTil = assocDualObj c ω μStar)
    (huniq : ∀ j : κ, ∃! i : α, ∀ k : α, c k j - ω j * μStar k ≤ c i j - ω j * μStar i) :
    IsGreedyAssoc c ω μStar xTil ∧
      assocPrimalObj c ω xTil = assocDualObj c ω μStar ∧
        IsMaxOn (assocPrimalObj c ω) (AssocSimplex α κ) xTil := by
  have hx_simp := hxTil
  rw [mem_assocSimplex_iff] at hx_simp
  have hbin : ∀ i j, xTil i j = 0 ∨ xTil i j = 1 := by
    intro i j
    rcases huniq j with ⟨i₀, _, hi₀_uniq⟩
    have hother : ∀ i' : α, i' ≠ i₀ → xTil i' j = 0 := by
      intro i' hne
      by_contra hnz
      have hpos : 0 < xTil i' j := lt_of_le_of_ne (hx_simp.1 i' j) (Ne.symm hnz)
      exact hne (hi₀_uniq i' (hcs i' j hpos))
    by_cases hi : i = i₀
    · subst hi
      right
      have hsum := hx_simp.2 j
      have hsingle : (∑ i' : α, xTil i' j) = xTil i j :=
        Finset.sum_eq_single i (fun i' _ hne ↦ hother i' hne)
          (fun hmem ↦ (hmem (Finset.mem_univ i)).elim)
      linarith
    · left
      exact hother i hi
  have hgreedy : IsGreedyAssoc c ω μStar xTil := by
    rw [isGreedyAssoc_def]
    exact ⟨hxTil, hbin, fun i j hij k ↦ hcs i j (by linarith) k⟩
  refine ⟨hgreedy, hgap, fun z hz ↦ ?_⟩
  rw [hgap]
  exact assocPrimalObj_le_assocDualObj c hω hz μStar

end

end Papers.arxiv_1710_06587
