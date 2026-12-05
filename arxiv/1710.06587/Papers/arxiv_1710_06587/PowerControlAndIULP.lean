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

public import Papers.arxiv_1710_06587.ResourceAndLoad
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Convex Power Control and KKT Dual Updates

Formalizes Section III.C and Appendix C of Zhaohui Yang, Wei Xu, Jianfeng Shi, Hao Xu, and
Ming Chen, *Association and Load Optimization with User Priorities in Load-Coupled Heterogeneous
Networks* (`arXiv:1710.06587v1`).

## Main declarations

* `activeSinrBound`, `IsPowerRateFeasible`, `powerRateObj`, `expFormB`, `expFormA`,
  `IsExpFormFeasible`, `expPowerObj`: fixed-association power control problem (`max1_3_2`) and
  its exponential-variable reformulation (`AlEq1`, `max1_4`).
* `reducedUtility_eq_affine_powerRateObj`, `isMaxOn_powerRateObj_sinr_eq`: affine bridge from
  (`max1_3`) to (`max1_3_2`) and binding SINR equality at any optimum.
* `isPowerRateFeasible_iff_expForm`, `powerRateObj_exp_eq_expPowerObj`: equivalence of feasible
  sets and objectives between (`max1_3_2`) and (`max1_4`) on the positive domain.
* `strictConcaveOn_log_log_one_add_exp`, `concaveOn_expPowerObj`,
  `convex_expFormFeasibleSet`: strict concavity of $u \mapsto \ln(\ln(1 + e^u))$, concavity of
  the transformed objective (`max1_4`a), and convexity of the transformed feasible set
  (`max1_4`b–e).
* `kktF`, `strictAntiOn_kktF`, `kktF_mem_Ioo`, `kktLagrangian2`, `hasDerivAt_kktLagrangian2_u`,
  `hasDerivAt_kktLagrangian2_v`, `hasDerivAt_kktLagrangian2_w`, `hasDerivAt_kktLagrangian2_s`,
  `kkt1_literal_contradicts_dual_nonneg`, `IsPowerControlKKT`: properties of $f(x)$, partial
  derivatives of $\mathcal{L}_2$ (`Aeq6`), refutation of the literal sign error in (`KKT1`c–d),
  and repaired KKT conditions.
* `kkt1_dualSum_neg`, `kkt1_f_u_eq`, `existsUnique_kktF_eq`, `kkt1_alpha_ne_zero`,
  `kkt1_alpha_pos`, `kkt1_beta_neg`, `kkt1_lam_neg`, `kkt1_w_eq`, `kkt1_s_eq`, `barrierObj`,
  `concaveOn_barrierObj`, `barrierPowerOpt`, `hasDerivAt_barrierLagrangian_v`,
  `dualAlphaStep`–`dualZetaStep`, `dualAlphaStep_eq_self`–`dualZetaStep_eq_self`,
  `exists_isPowerControlKKT`: KKT inversion (`kkt1_11`, `kkt1_1`), multiplier sign bounds,
  repaired closed-form slack updates (`kkt1_2`, `kkt1_3`), log-barrier regularization (`max3_2`)
  with its maximizer (`kkt1_4`), dual fixed-point theorems (`eqnar1`–`eqnar4`), and a `Fin 2`
  KKT non-vacuity witness.

## Source correspondence

* Section III.C (`max1_3`, `max1_3_2`, `AlEq1`, `max1_4`, `Aeq6`):
  `HetAssociationLong_arxiv_final.tex`, lines 410–518.
* Appendix C (`KKT1`, `kkt1_11`, `kkt1_1`, `max3_2`, `kkt1_4`, `kkt1_2`, `kkt1_3`,
  `eqnar1`–`eqnar4`): `HetAssociationLong_arxiv_final.tex`, lines 1070–1177.

## Formalization Notes

1. **Missing constant factor $\omega_j$ in `max3_2` (`HetAssociationLong_arxiv_final.tex`,
   line 1116, `arXiv:1710.06587v1`)**: The first sum in the barrier-modified objective (`max3_2`)
   omits the user priority factor $\omega_j$ present in (`max1_4`a) and (`KKT1`a); our
   `barrierObj` restores $\omega_j$ consistently with (`max1_4`a) and (`kkt1_4`).
2. **Sign and indexing errors in Appendix C (`HetAssociationLong_arxiv_final.tex`,
   lines 1078–1146, `arXiv:1710.06587v1`)**:
   - In (`KKT1`b) (lines 1078–1084), the third sum writes $\lambda_{ij}$ instead of $\lambda_{kj}$
     and quantifies over $i \in \mathcal{I}$ instead of $i \in \mathcal{A}$; line 1130 repeats the
     same $\lambda_{ij}$ typo inside $E$.
   - In (`KKT1`c)–(`KKT1`d) (lines 1085–1093), $\alpha_j e^{w_j} - \beta_j = 0$ and
     $\alpha_j e^{s_{ij}} - \lambda_{ij} = 0$ omit the minus signs on the exponential terms coming
     from $-\sum \alpha_j (\cdots)$ in $\mathcal{L}_2$ (`Aeq6`). Under $\alpha_j \ge 0$ and
     nonempty $\mathcal{J}$, those literal equations contradict (`KKT1`a)
     (`kkt1_literal_contradicts_dual_nonneg`). The true partial derivatives give
     $-\alpha_j e^{w_j} - \beta_j = 0$ and $-\alpha_j e^{s_{ij}} - \lambda_{ij} = 0$, yielding
     $\alpha_j > 0$, $\beta_j < 0$, and $\lambda_{ij} < 0$.
   - Consequently, (`kkt1_2`)–(`kkt1_3`) (lines 1141–1145) omit the minus sign inside the
     logarithms (correctly $w_j = \ln(-\beta_j / \alpha_j)$ and
     $s_{ij} = \ln(-\lambda_{ij} / \alpha_j)$), and line 1139 mislabels (`KKT1`c)–(`KKT1`d) as
     (`KKT1`b)–(`KKT1`c).
-/

namespace Papers.arxiv_1710_06587

public section

/-! ### Exponential Variable Transformation (`max1_3_2`, `AlEq1`, `max1_4`) -/

/-- Upper SINR bound `p_{b(j)} g_{b(j),j} / (∑_{k ∈ A \ {b(j)}} p_k g_{kj} + σ²)` in
(`max1_3_2`b). -/
noncomputable def activeSinrBound {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) (p : ι → ℝ) (j : κ) : ℝ :=
  p (b j) * params.gain (b j) j /
    ((∑ k ∈ A.erase (b j), p k * params.gain k j) + params.noisePower)

theorem activeSinrBound_def {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) (p : ι → ℝ) (j : κ) :
    activeSinrBound params A b p j =
      p (b j) * params.gain (b j) j /
        ((∑ k ∈ A.erase (b j), p k * params.gain k j) + params.noisePower) := by
  delta activeSinrBound; rfl

/-- Under full binary load `d k = 1` on `k ∈ A` and `d k = 0` on `k ∉ A`, the general SINR
`sinr params d p (b j) j` of (`max1_3`) coincides with `activeSinrBound params A b p j` of
(`max1_3_2`) (lines 433–452). -/
theorem sinr_eq_activeSinrBound {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    {d p : ι → ℝ} (hd_on : ∀ k ∈ A, d k = 1) (hd_off : ∀ k ∉ A, d k = 0) (j : κ) :
    sinr params d p (b j) j = activeSinrBound params A b p j := by
  rw [sinr_def, activeSinrBound_def]
  have hsum : (∑ k ∈ Finset.univ.erase (b j), d k * p k * params.gain k j) =
      ∑ k ∈ A.erase (b j), p k * params.gain k j := by
    rw [← Finset.sum_subset (Finset.erase_subset_erase (b j) (Finset.subset_univ A))]
    · exact Finset.sum_congr rfl fun k hk ↦ by rw [hd_on k (Finset.mem_of_mem_erase hk), one_mul]
    · intro k hk hnot
      have hk_not_A : k ∉ A :=
        fun hkA ↦ hnot (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, hkA⟩)
      rw [hd_off k hk_not_A, zero_mul, zero_mul]
  rw [hsum]

/-- Positive-domain feasibility predicate for the fixed-association power control problem
(`max1_3_2`b–c). -/
def IsPowerRateFeasible {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (p : ι → ℝ) (η : κ → ℝ) : Prop :=
  (∀ i ∈ A, 0 < p i ∧ p i ≤ params.maxPower i) ∧
  (∀ j, 0 < η j ∧ η j ≤ activeSinrBound params A b p j)

theorem isPowerRateFeasible_def {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (p : ι → ℝ) (η : κ → ℝ) :
    IsPowerRateFeasible params A b p η =
      ((∀ i ∈ A, 0 < p i ∧ p i ≤ params.maxPower i) ∧
       (∀ j, 0 < η j ∧ η j ≤ activeSinrBound params A b p j)) := by
  delta IsPowerRateFeasible; rfl

/-- Natural-logarithm objective `∑_{j ∈ J} ω_j ln(ln(1 + η_j))` of (`max1_3_2`a). -/
noncomputable def powerRateObj {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (η : κ → ℝ) : ℝ :=
  ∑ j : κ, params.priority j * Real.log (Real.log (1 + η j))

theorem powerRateObj_def {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (η : κ → ℝ) :
    powerRateObj params η = ∑ j : κ, params.priority j * Real.log (Real.log (1 + η j)) := by
  delta powerRateObj; rfl

/-- Affine bridge between (`max1_3`) and (`max1_3_2`): for binary association `x` matching
`b : κ → ι` inside active BS set `A` with full load `d = 1` on `A` and `d = 0` off `A`,
`reducedUtility` equals an affine rescaling of `powerRateObj` plus `assocConstant`. -/
theorem reducedUtility_eq_affine_powerRateObj {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hx : ∀ j, x (b j) j = 1 ∧ ∀ i ≠ b j, x i j = 0) (hb : ∀ j, b j ∈ A)
    (hd_on : ∀ i ∈ A, d i = 1) (hd_off : ∀ i ∉ A, d i = 0)
    (hp_nonneg : ∀ i, 0 ≤ p i) (hp_pos : ∀ i ∈ A, 0 < p i) :
    reducedUtility params x d p =
      (powerRateObj params (activeSinrBound params A b p) -
        (∑ j : κ, params.priority j) * Real.log (Real.log 2)) / Real.log 2 +
      assocConstant params x := by
  have hx_bin : ∀ i j, x i j = 0 ∨ x i j = 1 := fun i j ↦ by
    by_cases hi : i = b j
    · right; rw [hi]; exact (hx j).1
    · left; exact (hx j).2 i hi
  have hd_nonneg : ∀ i, 0 ≤ d i := fun i ↦ by
    by_cases hi : i ∈ A
    · rw [hd_on i hi]; exact zero_le_one
    · rw [hd_off i hi]
  have hactive : ∀ i, (∃ j, x i j = 1) → 0 < d i ∧ 0 < p i := by
    rintro i ⟨j, hxij⟩
    have hi : i = b j := by by_contra hne; linarith [(hx j).2 i hne]
    subst hi; rw [hd_on (b j) (hb j)]; exact ⟨zero_lt_one, hp_pos (b j) (hb j)⟩
  rw [reducedUtility_eq_assocConstant_add hx_bin hd_nonneg hp_nonneg hactive, Finset.sum_comm]
  congr 1
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsum :
      ∑ j : κ, ∑ i : ι,
          params.priority j * x i j *
            Real.logb 2 (d i * Real.logb 2 (1 + sinr params d p i j)) =
        ∑ j : κ,
          (params.priority j * Real.log (Real.log (1 + activeSinrBound params A b p j)) -
            params.priority j * Real.log (Real.log 2)) / Real.log 2 := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_eq_single (b j)]
    · rw [(hx j).1, mul_one, hd_on (b j) (hb j), one_mul,
        sinr_eq_activeSinrBound params A b hd_on hd_off j]
      have hden_pos : 0 < (∑ k ∈ A.erase (b j), p k * params.gain k j) + params.noisePower := by
        have hs : 0 ≤ ∑ k ∈ A.erase (b j), p k * params.gain k j :=
          Finset.sum_nonneg fun k _ ↦ mul_nonneg (hp_nonneg k) (le_of_lt (params.gain_pos k j))
        linarith [params.noisePower_pos]
      have hsinr_pos : 0 < activeSinrBound params A b p j := by
        rw [activeSinrBound_def]
        exact div_pos (mul_pos (hp_pos (b j) (hb j)) (params.gain_pos (b j) j)) hden_pos
      have hlog_pos : 0 < Real.log (1 + activeSinrBound params A b p j) :=
        Real.log_pos (by linarith)
      rw [Real.logb, Real.logb, Real.log_div (ne_of_gt hlog_pos) (ne_of_gt hlog2_pos)]; ring
    · intro i _ hib; rw [(hx j).2 i hib, mul_zero, zero_mul]
    · intro hmem; exact absurd (Finset.mem_univ (b j)) hmem
  rw [hsum, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, powerRateObj_def]

/-- At any maximizer `(p, η)` of (`max1_3_2`), every SINR constraint binds with equality
`η j = activeSinrBound params A b p j`. -/
theorem isMaxOn_powerRateObj_sinr_eq {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) {p : ι → ℝ} {η : κ → ℝ}
    (hfeas : IsPowerRateFeasible params A b p η)
    (hmax : IsMaxOn (fun q : (ι → ℝ) × (κ → ℝ) ↦ powerRateObj params q.2)
      {q | IsPowerRateFeasible params A b q.1 q.2} (p, η)) :
    ∀ j : κ, η j = activeSinrBound params A b p j := by
  let η' : κ → ℝ := activeSinrBound params A b p
  have hfeas0 := hfeas
  rw [isPowerRateFeasible_def] at hfeas0
  have hfeas' : (p, η') ∈ {q : (ι → ℝ) × (κ → ℝ) | IsPowerRateFeasible params A b q.1 q.2} := by
    change IsPowerRateFeasible params A b p η'
    rw [isPowerRateFeasible_def]
    exact ⟨hfeas0.1, fun j ↦ ⟨lt_of_lt_of_le (hfeas0.2 j).1 (hfeas0.2 j).2, le_rfl⟩⟩
  have hterm_le : ∀ j : κ,
      params.priority j * Real.log (Real.log (1 + η j)) ≤
        params.priority j * Real.log (Real.log (1 + η' j)) := fun j ↦ by
    have hηj_pos : 0 < η j := (hfeas0.2 j).1
    refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (params.priority_pos j))
    exact Real.log_le_log (Real.log_pos (by linarith))
      (Real.log_le_log (by linarith) (by linarith [(hfeas0.2 j).2]))
  have heq : powerRateObj params η = powerRateObj params η' := by
    refine le_antisymm ?_ (hmax hfeas')
    rw [powerRateObj_def, powerRateObj_def]
    exact Finset.sum_le_sum fun j _ ↦ hterm_le j
  rw [powerRateObj_def, powerRateObj_def] at heq
  have hterm_eq := (Finset.sum_eq_sum_iff_of_le fun j _ ↦ hterm_le j).mp heq
  intro j
  have ht := mul_left_cancel₀ (ne_of_gt (params.priority_pos j)) (hterm_eq j (Finset.mem_univ j))
  have hηj_pos : 0 < η j := (hfeas0.2 j).1
  have hη'j_pos : 0 < η' j := lt_of_lt_of_le hηj_pos (hfeas0.2 j).2
  have hlog1 := Real.log_injOn_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith)) ht
  have h1 := Real.log_injOn_pos (Set.mem_Ioi.mpr (by linarith))
    (Set.mem_Ioi.mpr (by linarith)) hlog1
  linarith

/-- Constant `b_j = ln(σ² / g_{b(j),j})` in the exponential reformulation (`AlEq1`, line 466). -/
noncomputable def expFormB {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι) (j : κ) : ℝ :=
  Real.log (params.noisePower / params.gain (b j) j)

theorem expFormB_def {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι) (j : κ) :
    expFormB params b j = Real.log (params.noisePower / params.gain (b j) j) := by
  delta expFormB; rfl

/-- Constant `a_{kj} = ln(g_{kj} / g_{b(j),j})` in (`AlEq1`, line 466). -/
noncomputable def expFormA {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι) (k : ι) (j : κ) : ℝ :=
  Real.log (params.gain k j / params.gain (b j) j)

theorem expFormA_def {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι) (k : ι) (j : κ) :
    expFormA params b k j = Real.log (params.gain k j / params.gain (b j) j) := by
  delta expFormA; rfl

/-- Feasibility predicate for the convex exponential-variable reformulation (`max1_4`b–e). -/
def IsExpFormFeasible {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ) : Prop :=
  (∀ j, Real.exp (w j) + ∑ k ∈ A.erase (b j), Real.exp (s k j) ≤ 1) ∧
  (∀ j, w j = u j - v (b j) + expFormB params b j) ∧
  (∀ j, ∀ k ∈ A.erase (b j), s k j = u j + v k - v (b j) + expFormA params b k j) ∧
  (∀ i ∈ A, v i ≤ Real.log (params.maxPower i))

theorem isExpFormFeasible_def {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ) :
    IsExpFormFeasible params A b u v w s =
      ((∀ j, Real.exp (w j) + ∑ k ∈ A.erase (b j), Real.exp (s k j) ≤ 1) ∧
       (∀ j, w j = u j - v (b j) + expFormB params b j) ∧
       (∀ j, ∀ k ∈ A.erase (b j), s k j = u j + v k - v (b j) + expFormA params b k j) ∧
       (∀ i ∈ A, v i ≤ Real.log (params.maxPower i))) := by
  delta IsExpFormFeasible; rfl

/-- Convexified objective `∑_{j ∈ J} ω_j ln(ln(1 + exp(u_j)))` of (`max1_4`a). -/
noncomputable def expPowerObj {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (u : κ → ℝ) : ℝ :=
  ∑ j : κ, params.priority j * Real.log (Real.log (1 + Real.exp (u j)))

theorem expPowerObj_def {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (u : κ → ℝ) :
    expPowerObj params u =
      ∑ j : κ, params.priority j * Real.log (Real.log (1 + Real.exp (u j))) := by
  delta expPowerObj; rfl

/-- Helper identity connecting `exp(w_j) + ∑_{k ∈ A \ {b(j)}} exp(s_{kj})` to the interference
denominator divided by `p_{b(j)} g_{b(j),j}`. -/
private lemma exp_sum_eq_sinr_ratio {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (j : κ) :
    Real.exp (u j - v (b j) + expFormB params b j) +
        ∑ k ∈ A.erase (b j), Real.exp (u j + v k - v (b j) + expFormA params b k j) =
      Real.exp (u j) *
          ((∑ k ∈ A.erase (b j), Real.exp (v k) * params.gain k j) + params.noisePower) /
        (Real.exp (v (b j)) * params.gain (b j) j) := by
  have hB :
      Real.exp (u j - v (b j) + expFormB params b j) =
        Real.exp (u j) * params.noisePower / (Real.exp (v (b j)) * params.gain (b j) j) := by
    rw [expFormB_def, Real.exp_add, Real.exp_sub,
      Real.exp_log (div_pos params.noisePower_pos (params.gain_pos (b j) j))]; ring
  have hA : ∀ k,
      Real.exp (u j + v k - v (b j) + expFormA params b k j) =
        Real.exp (u j) * (Real.exp (v k) * params.gain k j) /
          (Real.exp (v (b j)) * params.gain (b j) j) := fun k ↦ by
    rw [expFormA_def, Real.exp_add, Real.exp_sub, Real.exp_add,
      Real.exp_log (div_pos (params.gain_pos k j) (params.gain_pos (b j) j))]; ring
  rw [hB]; simp_rw [hA, ← Finset.sum_div, ← Finset.mul_sum]; ring

/-- Feasibility equivalence between (`max1_3_2`) and (`max1_4`) under `p = exp ∘ v`,
`η = exp ∘ u`, and the explicit slack definitions (`AlEq1`, lines 462–481). -/
theorem isPowerRateFeasible_iff_expForm {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) :
    let w := fun j ↦ u j - v (b j) + expFormB params b j
    let s := fun k j ↦ u j + v k - v (b j) + expFormA params b k j
    IsPowerRateFeasible params A b (fun i ↦ Real.exp (v i)) (fun j ↦ Real.exp (u j)) ↔
      IsExpFormFeasible params A b u v w s := by
  intro w s
  have hden_pos : ∀ j,
      0 < (∑ k ∈ A.erase (b j), Real.exp (v k) * params.gain k j) + params.noisePower :=
    fun j ↦ by
      have hsum : 0 ≤ ∑ k ∈ A.erase (b j), Real.exp (v k) * params.gain k j :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (le_of_lt (Real.exp_pos (v k))) (le_of_lt (params.gain_pos k j))
      linarith [params.noisePower_pos]
  have hnum_pos : ∀ j, 0 < Real.exp (v (b j)) * params.gain (b j) j := fun j ↦
    mul_pos (Real.exp_pos (v (b j))) (params.gain_pos (b j) j)
  rw [isPowerRateFeasible_def, isExpFormFeasible_def]
  constructor
  · rintro ⟨hp, hη⟩
    refine ⟨fun j ↦ ?_, fun _ ↦ rfl, fun _ _ _ ↦ rfl, fun i hi ↦
      (Real.le_log_iff_exp_le (params.maxPower_pos i)).mpr (hp i hi).2⟩
    rw [show w j = u j - v (b j) + expFormB params b j from rfl]
    simp_rw [show ∀ k, s k j = u j + v k - v (b j) + expFormA params b k j from fun _ ↦ rfl]
    rw [exp_sum_eq_sinr_ratio, div_le_one (hnum_pos j)]
    have hle := (hη j).2
    rwa [activeSinrBound_def, le_div_iff₀ (hden_pos j)] at hle
  · rintro ⟨hineq, _, _, hv⟩
    refine ⟨fun i hi ↦ ⟨Real.exp_pos (v i),
        (Real.le_log_iff_exp_le (params.maxPower_pos i)).mp (hv i hi)⟩,
      fun j ↦ ⟨Real.exp_pos (u j), ?_⟩⟩
    have hj := hineq j
    rw [show w j = u j - v (b j) + expFormB params b j from rfl] at hj
    simp_rw [show ∀ k, s k j = u j + v k - v (b j) + expFormA params b k j
      from fun _ ↦ rfl] at hj
    rw [exp_sum_eq_sinr_ratio, div_le_one (hnum_pos j)] at hj
    rwa [activeSinrBound_def, le_div_iff₀ (hden_pos j)]

/-- Inverse-transform equivalence between (`max1_3_2`) and (`max1_4`): any feasible positive
`(p, η)` yields an exponentially feasible `(u, v, w, s)` via `u_j = ln(η_j)` and `v_i = ln(p_i)`,
and conversely any feasible `(u, v, w, s)` maps back to a feasible `(exp ∘ v, exp ∘ u)`. -/
theorem isPowerRateFeasible_iff_expForm_log {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) (hb : ∀ j, b j ∈ A)
    {p : ι → ℝ} {η : κ → ℝ} (hp : ∀ i ∈ A, 0 < p i) (hη : ∀ j, 0 < η j) :
    let u := fun j ↦ Real.log (η j)
    let v := fun i ↦ Real.log (p i)
    let w := fun j ↦ u j - v (b j) + expFormB params b j
    let s := fun k j ↦ u j + v k - v (b j) + expFormA params b k j
    IsPowerRateFeasible params A b p η ↔ IsExpFormFeasible params A b u v w s := by
  intro u v w s
  have hp_eq : ∀ i ∈ A, Real.exp (v i) = p i := fun i hi ↦ Real.exp_log (hp i hi)
  have hη_eq : ∀ j, Real.exp (u j) = η j := fun j ↦ Real.exp_log (hη j)
  have hpr :
      IsPowerRateFeasible params A b p η ↔
        IsPowerRateFeasible params A b (fun i ↦ Real.exp (v i)) (fun j ↦ Real.exp (u j)) := by
    rw [isPowerRateFeasible_def, isPowerRateFeasible_def]
    refine and_congr (forall₂_congr fun i hi ↦ ?_) (forall_congr' fun j ↦ ?_)
    · rw [hp_eq i hi]
    · have hsum_eq : (∑ k ∈ A.erase (b j), Real.exp (v k) * params.gain k j) =
          ∑ k ∈ A.erase (b j), p k * params.gain k j :=
        Finset.sum_congr rfl fun k hk ↦ by rw [hp_eq k (Finset.mem_of_mem_erase hk)]
      rw [hη_eq j, activeSinrBound_def, activeSinrBound_def, hp_eq (b j) (hb j), hsum_eq]
  exact hpr.trans (isPowerRateFeasible_iff_expForm params A b u v)

/-- Objective identity `powerRateObj params (exp ∘ u) = expPowerObj params u`. -/
@[simp]
theorem powerRateObj_exp_eq_expPowerObj {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (u : κ → ℝ) :
    powerRateObj params (fun j ↦ Real.exp (u j)) = expPowerObj params u := by
  rw [powerRateObj_def, expPowerObj_def]

/-! ### Concavity and Convexity of the Reformulated Problem (`max1_4`, lines 485–494) -/

/-- Auxiliary function `f(x) = exp(x) / ((1 + exp(x)) * ln(1 + exp(x)))` appearing in the first
derivative of `u ↦ ln(ln(1 + exp(u)))` and in Appendix C (`kkt1_1`, line 1106). -/
noncomputable def kktF (x : ℝ) : ℝ :=
  Real.exp x / ((1 + Real.exp x) * Real.log (1 + Real.exp x))

theorem kktF_def (x : ℝ) :
    kktF x = Real.exp x / ((1 + Real.exp x) * Real.log (1 + Real.exp x)) := by
  delta kktF; rfl

private lemma one_add_exp_pos (u : ℝ) : 0 < 1 + Real.exp u := by linarith [Real.exp_pos u]

private lemma log_one_add_exp_pos (u : ℝ) : 0 < Real.log (1 + Real.exp u) :=
  Real.log_pos (by linarith [Real.exp_pos u])

private lemma hasDerivAt_log_log_one_add_exp (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (Real.log (1 + Real.exp t))) (kktF u) u := by
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add 1
  have hd3 := (hd1.log (ne_of_gt (one_add_exp_pos u))).log (ne_of_gt (log_one_add_exp_pos u))
  convert hd3 using 1; rw [kktF_def, div_div]

private lemma hasDerivAt_kktF (u : ℝ) :
    HasDerivAt kktF
      (Real.exp u * (Real.log (1 + Real.exp u) - Real.exp u) /
        ((1 + Real.exp u) ^ 2 * (Real.log (1 + Real.exp u)) ^ 2)) u := by
  have h1e := one_add_exp_pos u
  have hlog := log_one_add_exp_pos u
  have hd1 : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp u) u :=
    (Real.hasDerivAt_exp u).const_add 1
  have hdden : HasDerivAt (fun t : ℝ ↦ (1 + Real.exp t) * Real.log (1 + Real.exp t))
      (Real.exp u * Real.log (1 + Real.exp u) +
        (1 + Real.exp u) * (Real.exp u / (1 + Real.exp u))) u :=
    hd1.mul (hd1.log (ne_of_gt h1e))
  have hquot := (Real.hasDerivAt_exp u).div hdden (mul_ne_zero (ne_of_gt h1e) (ne_of_gt hlog))
  rw [show kktF = fun t ↦ Real.exp t / ((1 + Real.exp t) * Real.log (1 + Real.exp t))
    from funext kktF_def]
  convert hquot using 1
  have h1e_ne := ne_of_gt h1e
  have hlog_ne := ne_of_gt hlog
  field_simp; ring

/-- Second derivative of `u ↦ ln(ln(1 + exp(u)))` equals
`exp(u) * (ln(1 + exp(u)) - exp(u)) / ((1 + exp(u))^2 * ln^2(1 + exp(u))) < 0`
(line 487). -/
theorem deriv2_log_log_one_add_exp (u : ℝ) :
    deriv^[2] (fun t : ℝ ↦ Real.log (Real.log (1 + Real.exp t))) u =
      Real.exp u * (Real.log (1 + Real.exp u) - Real.exp u) /
        ((1 + Real.exp u) ^ 2 * (Real.log (1 + Real.exp u)) ^ 2) := by
  have hderiv1 : deriv (fun t : ℝ ↦ Real.log (Real.log (1 + Real.exp t))) = kktF :=
    deriv_eq hasDerivAt_log_log_one_add_exp
  change deriv (deriv (fun t : ℝ ↦ Real.log (Real.log (1 + Real.exp t)))) u = _
  rw [hderiv1]; exact (hasDerivAt_kktF u).deriv

/-- `u ↦ ln(ln(1 + exp(u)))` is strictly concave on `ℝ` (`max1_4`a, lines 485–491). -/
theorem strictConcaveOn_log_log_one_add_exp :
    StrictConcaveOn ℝ Set.univ (fun u : ℝ ↦ Real.log (Real.log (1 + Real.exp u))) := by
  refine strictConcaveOn_univ_of_deriv2_neg
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_log_log_one_add_exp u).continuousAt)
    fun u ↦ ?_
  rw [deriv2_log_log_one_add_exp]
  have hlt := Real.log_lt_sub_one_of_pos (one_add_exp_pos u) (by linarith [Real.exp_pos u])
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos u) (by linarith))
    (mul_pos (sq_pos_of_pos (one_add_exp_pos u)) (sq_pos_of_pos (log_one_add_exp_pos u)))

/-- The reformulated objective `expPowerObj params` is concave on `ℝ^κ` (`max1_4`a, line 491). -/
theorem concaveOn_expPowerObj {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) :
    ConcaveOn ℝ Set.univ (expPowerObj params) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  simp only [expPowerObj_def, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have h1 := strictConcaveOn_log_log_one_add_exp.concaveOn.2
    (Set.mem_univ (u j)) (Set.mem_univ (v j)) ha hb hab
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply] at h1 ⊢
  nlinarith [mul_le_mul_of_nonneg_left h1 (le_of_lt (params.priority_pos j))]

/-- Convexity of the feasible set of (`max1_4`b–e) (line 492). -/
theorem convex_expFormFeasibleSet {ι κ : Type*} [DecidableEq ι]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) :
    Convex ℝ {p : (κ → ℝ) × (ι → ℝ) × (κ → ℝ) × (ι → κ → ℝ) |
      IsExpFormFeasible params A b p.1 p.2.1 p.2.2.1 p.2.2.2} := by
  intro x hx y hy a b0 ha hb0 hab
  rcases hx with ⟨hxexp, hxw, hxs, hxv⟩
  rcases hy with ⟨hyexp, hyw, hys, hyv⟩
  change IsExpFormFeasible params A b (a • x + b0 • y).1 (a • x + b0 • y).2.1
    (a • x + b0 • y).2.2.1 (a • x + b0 • y).2.2.2
  rw [isExpFormFeasible_def]
  have hexp_conv : ConvexOn ℝ Set.univ Real.exp := by
    refine convexOn_univ_of_deriv2_nonneg Real.differentiable_exp
      (by rw [Real.deriv_exp]; exact Real.differentiable_exp) fun z ↦ ?_
    change 0 ≤ deriv (deriv Real.exp) z
    rw [Real.deriv_exp, Real.deriv_exp]; exact le_of_lt (Real.exp_pos z)
  have hexp_comb : ∀ r s : ℝ, Real.exp (a * r + b0 * s) ≤ a * Real.exp r + b0 * Real.exp s :=
    fun r s ↦ by
      simpa [smul_eq_mul] using hexp_conv.2 (Set.mem_univ r) (Set.mem_univ s) ha hb0 hab
  refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k hk ↦ ?_, fun i hi ↦ ?_⟩
  · calc Real.exp ((a • x + b0 • y).2.2.1 j) +
          ∑ k ∈ A.erase (b j), Real.exp ((a • x + b0 • y).2.2.2 k j)
        ≤ (a * Real.exp (x.2.2.1 j) + b0 * Real.exp (y.2.2.1 j)) +
            ∑ k ∈ A.erase (b j), (a * Real.exp (x.2.2.2 k j) + b0 * Real.exp (y.2.2.2 k j)) :=
          add_le_add (hexp_comb _ _) (Finset.sum_le_sum fun k _ ↦ hexp_comb _ _)
      _ = a * (Real.exp (x.2.2.1 j) + ∑ k ∈ A.erase (b j), Real.exp (x.2.2.2 k j)) +
            b0 * (Real.exp (y.2.2.1 j) + ∑ k ∈ A.erase (b j), Real.exp (y.2.2.2 k j)) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
      _ ≤ a * 1 + b0 * 1 := add_le_add (mul_le_mul_of_nonneg_left (hxexp j) ha)
            (mul_le_mul_of_nonneg_left (hyexp j) hb0)
      _ = 1 := by linarith
  · change a * x.2.2.1 j + b0 * y.2.2.1 j =
      (a * x.1 j + b0 * y.1 j) - (a * x.2.1 (b j) + b0 * y.2.1 (b j)) + expFormB params b j
    rw [hxw j, hyw j]
    have h1 : (a + b0) * expFormB params b j = expFormB params b j := by rw [hab, one_mul]
    linarith
  · change a * x.2.2.2 k j + b0 * y.2.2.2 k j =
      (a * x.1 j + b0 * y.1 j) + (a * x.2.1 k + b0 * y.2.1 k) -
        (a * x.2.1 (b j) + b0 * y.2.1 (b j)) + expFormA params b k j
    rw [hxs j k hk, hys j k hk]
    have h1 : (a + b0) * expFormA params b k j = expFormA params b k j := by rw [hab, one_mul]
    linarith
  · change a * x.2.1 i + b0 * y.2.1 i ≤ Real.log (params.maxPower i)
    have h1 : (a + b0) * Real.log (params.maxPower i) = Real.log (params.maxPower i) := by
      rw [hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left (hxv i hi) ha,
      mul_le_mul_of_nonneg_left (hyv i hi) hb0]

/-! ### Appendix C: KKT Function `f`, Lagrangian `L₂`, Barrier Objective, and Dual Steps -/

/-- `kktF` is strictly decreasing on `ℝ` (line 1106). -/
theorem strictAntiOn_kktF : StrictAntiOn kktF Set.univ := by
  refine strictAntiOn_of_deriv_neg convex_univ
    (fun u _ ↦ (hasDerivAt_kktF u).continuousAt.continuousWithinAt) fun u _ ↦ ?_
  rw [(hasDerivAt_kktF u).deriv]
  have hlt := Real.log_lt_sub_one_of_pos (one_add_exp_pos u) (by linarith [Real.exp_pos u])
  exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.exp_pos u) (by linarith))
    (mul_pos (sq_pos_of_pos (one_add_exp_pos u)) (sq_pos_of_pos (log_one_add_exp_pos u)))

/-- For every `x ∈ ℝ`, `kktF x ∈ (0, 1)` (line 1103 & line 1107). -/
theorem kktF_mem_Ioo (x : ℝ) : kktF x ∈ Set.Ioo 0 1 := by
  have he : 0 < Real.exp x := Real.exp_pos x
  have h1e : 0 < 1 + Real.exp x := one_add_exp_pos x
  have hlog : 0 < Real.log (1 + Real.exp x) := log_one_add_exp_pos x
  rw [Set.mem_Ioo, kktF_def]
  refine ⟨div_pos he (mul_pos h1e hlog), (div_lt_one (mul_pos h1e hlog)).mpr ?_⟩
  have hinv_ne : (1 + Real.exp x)⁻¹ ≠ 1 := by
    intro h
    have hmul := congrArg (· * (1 + Real.exp x)) h
    rw [inv_mul_cancel₀ h1e.ne', one_mul] at hmul
    linarith
  have hlt := Real.log_lt_sub_one_of_pos (inv_pos.mpr h1e) hinv_ne
  rw [Real.log_inv] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt h1e
  rw [mul_sub, mul_one, mul_inv_cancel₀ h1e.ne'] at hmul
  linarith

/-- Lagrangian `L₂(u, v, w, s, α, β, λ, ζ)` of the convexified power control problem
(`Aeq6`, lines 497–512). -/
noncomputable def kktLagrangian2 {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) : ℝ :=
  expPowerObj params u
    - ∑ j : κ, α j * (Real.exp (w j) + (∑ k ∈ A.erase (b j), Real.exp (s k j)) - 1)
    - ∑ j : κ, β j * (w j - u j + v (b j) - expFormB params b j)
    - ∑ i ∈ A, ζ i * (v i - Real.log (params.maxPower i))
    - ∑ j : κ, ∑ k ∈ A.erase (b j),
        lam k j * (s k j - u j - v k + v (b j) - expFormA params b k j)

theorem kktLagrangian2_def {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) :
    kktLagrangian2 params A b u v w s α β lam ζ =
      expPowerObj params u
        - ∑ j : κ, α j * (Real.exp (w j) + (∑ k ∈ A.erase (b j), Real.exp (s k j)) - 1)
        - ∑ j : κ, β j * (w j - u j + v (b j) - expFormB params b j)
        - ∑ i ∈ A, ζ i * (v i - Real.log (params.maxPower i))
        - ∑ j : κ, ∑ k ∈ A.erase (b j),
            lam k j * (s k j - u j - v k + v (b j) - expFormA params b k j) := by
  delta kktLagrangian2
  rfl

private lemma hasDerivAt_update_coord {α : Type*} [DecidableEq α]
    (f : α → ℝ) (i a : α) :
    HasDerivAt (fun t : ℝ ↦ Function.update f i t a) (if a = i then 1 else 0) (f i) := by
  by_cases h : a = i
  · subst h; simp only [↓reduceIte, Function.update_self]; exact hasDerivAt_id (f a)
  · simp only [h, ↓reduceIte, Function.update_of_ne h]; exact hasDerivAt_const (f i) (f a)

private lemma hasDerivAt_sum_update_mem {α : Type*} [DecidableEq α] (S : Finset α) {i : α}
    (hi : i ∈ S) (f : α → ℝ) (g : α → ℝ → ℝ) {d : ℝ}
    (hd : HasDerivAt (g i) d (f i)) :
    HasDerivAt (fun t : ℝ ↦ ∑ a ∈ S, g a (Function.update f i t a)) d (f i) := by
  have hs : HasDerivAt (fun t : ℝ ↦ ∑ a ∈ S, g a (Function.update f i t a))
      (∑ a ∈ S, if a = i then d else 0) (f i) := by
    refine HasDerivAt.fun_sum fun a _ ↦ ?_
    by_cases ha : a = i
    · subst ha; simpa only [↓reduceIte, Function.update_self] using hd
    · simp only [ha, ↓reduceIte, Function.update_of_ne ha]; exact hasDerivAt_const (f i) _
  simp only [Finset.sum_ite_eq', hi, ↓reduceIte] at hs; exact hs

private lemma hasDerivAt_mat_sum_update {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    [Fintype κ] (A : Finset ι) (b : κ → ι) (s : ι → κ → ℝ) {i : ι} {j : κ}
    (hi : i ∈ A.erase (b j)) (g : κ → ι → ℝ → ℝ) {d : ℝ}
    (hd : HasDerivAt (g j i) d (s i j)) :
    HasDerivAt
      (fun t : ℝ ↦ ∑ j' : κ, ∑ k ∈ A.erase (b j'),
        g j' k (Function.update s i (Function.update (s i) j t) k j'))
      d (s i j) := by
  have hs : HasDerivAt
      (fun t : ℝ ↦ ∑ j' : κ, ∑ k ∈ A.erase (b j'),
        g j' k (Function.update s i (Function.update (s i) j t) k j'))
      (∑ j' : κ, if j' = j then d else 0) (s i j) := by
    refine HasDerivAt.fun_sum fun j' _ ↦ ?_
    by_cases hj' : j' = j
    · subst hj'; simp only [↓reduceIte]
      have hrow : ∀ t,
          (∑ k ∈ A.erase (b j'),
            g j' k (Function.update s i (Function.update (s i) j' t) k j')) =
          ∑ k ∈ A.erase (b j'), g j' k (Function.update (fun k ↦ s k j') i t k) := fun t ↦
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]
      simp_rw [hrow]
      exact hasDerivAt_sum_update_mem (A.erase (b j')) hi (fun k ↦ s k j') (g j') hd
    · simp only [hj', ↓reduceIte]
      have hconst : ∀ t,
          (∑ k ∈ A.erase (b j'),
            g j' k (Function.update s i (Function.update (s i) j t) k j')) =
          ∑ k ∈ A.erase (b j'), g j' k (s k j') := fun t ↦
        Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk, hj']
      simp_rw [hconst]; exact hasDerivAt_const _ _
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs; exact hs

/-- Partial derivative of `kktLagrangian2` with respect to `u j` (`KKT1`a). -/
theorem hasDerivAt_kktLagrangian2_u {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) (j : κ) :
    HasDerivAt
      (fun t : ℝ ↦ kktLagrangian2 params A b (Function.update u j t) v w s α β lam ζ)
      (params.priority j * kktF (u j) + β j + ∑ i ∈ A.erase (b j), lam i j) (u j) := by
  have h1 : HasDerivAt (fun t : ℝ ↦ expPowerObj params (Function.update u j t))
      (params.priority j * kktF (u j)) (u j) := by
    simp_rw [expPowerObj_def]
    exact hasDerivAt_sum_update_mem Finset.univ (Finset.mem_univ j) u
      (fun j' t ↦ params.priority j' * Real.log (Real.log (1 + Real.exp t)))
      ((hasDerivAt_log_log_one_add_exp (u j)).const_mul (params.priority j))
  have h3_j : HasDerivAt
      (fun t : ℝ ↦ β j * (w j - t + v (b j) - expFormB params b j)) (-β j) (u j) :=
    (((((hasDerivAt_const _ (w j)).sub (hasDerivAt_id (u j))).add
      (hasDerivAt_const _ (v (b j)))).sub
      (hasDerivAt_const _ (expFormB params b j))).const_mul (β j)).congr_deriv (by ring)
  have h3 := hasDerivAt_sum_update_mem Finset.univ (Finset.mem_univ j) u
    (fun j' t ↦ β j' * (w j' - t + v (b j') - expFormB params b j')) h3_j
  have h5_j : HasDerivAt
      (fun t : ℝ ↦ ∑ k ∈ A.erase (b j),
        lam k j * (s k j - t - v k + v (b j) - expFormA params b k j))
      (-(∑ i ∈ A.erase (b j), lam i j)) (u j) := by
    rw [← Finset.sum_neg_distrib]
    exact HasDerivAt.fun_sum fun k _ ↦
      ((((((hasDerivAt_const _ (s k j)).sub (hasDerivAt_id (u j))).sub
        (hasDerivAt_const _ (v k))).add (hasDerivAt_const _ (v (b j)))).sub
        (hasDerivAt_const _ (expFormA params b k j))).const_mul (lam k j)).congr_deriv (by ring)
  have h5 := hasDerivAt_sum_update_mem Finset.univ (Finset.mem_univ j) u
    (fun j' t ↦ ∑ k ∈ A.erase (b j'),
      lam k j' * (s k j' - t - v k + v (b j') - expFormA params b k j')) h5_j
  simp_rw [kktLagrangian2_def]
  exact ((((h1.sub (hasDerivAt_const _ _)).sub h3).sub
    (hasDerivAt_const _ _)).sub h5).congr_deriv (by ring)

/-- Partial derivative of `kktLagrangian2` with respect to `v i` for `i ∈ A`
(corrected `KKT1`b). -/
theorem hasDerivAt_kktLagrangian2_v {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) (hb : ∀ j, b j ∈ A)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) {i : ι} (hiA : i ∈ A) :
    HasDerivAt
      (fun t : ℝ ↦ kktLagrangian2 params A b u (Function.update v i t) w s α β lam ζ)
      (-(∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), β j) - ζ i +
        (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j) -
        (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j)) (v i) := by
  have h3 : HasDerivAt
      (fun t : ℝ ↦
        ∑ j : κ, β j * (w j - u j + Function.update v i t (b j) - expFormB params b j))
      (∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), β j) (v i) := by
    rw [Finset.sum_filter]
    refine HasDerivAt.fun_sum fun j _ ↦ ?_
    have haff := ((((hasDerivAt_const (v i) (w j)).sub (hasDerivAt_const (v i) (u j))).add
      (hasDerivAt_update_coord v i (b j))).sub
      (hasDerivAt_const (v i) (expFormB params b j))).const_mul (β j)
    exact haff.congr_deriv (by by_cases hbj : b j = i <;> simp [hbj])
  have h4_i : HasDerivAt (fun t : ℝ ↦ ζ i * (t - Real.log (params.maxPower i))) (ζ i) (v i) :=
    (((hasDerivAt_id (v i)).sub (hasDerivAt_const _ _)).const_mul (ζ i)).congr_deriv (by ring)
  have h4 := hasDerivAt_sum_update_mem A hiA v
    (fun i' t ↦ ζ i' * (t - Real.log (params.maxPower i'))) h4_i
  have hlam1 :
      (∑ j : κ, ∑ k ∈ A.erase (b j), if k = i then lam k j else 0) =
        ∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j := by
    have hlhs :
        (∑ j : κ, ∑ k ∈ A.erase (b j), if k = i then lam k j else 0) =
          ∑ j : κ, if i ∈ A.erase (b j) then lam i j else 0 :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_ite_eq' (A.erase (b j)) i (fun k ↦ lam k j)
    have hrhs :
        (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j) =
          ∑ j : κ, if b j ∈ A.erase i then lam i j else 0 := by
      simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_ite_eq (A.erase i) (b j) (fun _ ↦ lam i j)
    rw [hlhs, hrhs]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heqv : i ∈ A.erase (b j) ↔ b j ∈ A.erase i := by
      simp only [Finset.mem_erase, ne_comm]; exact ⟨fun h ↦ ⟨h.1, hb j⟩, fun h ↦ ⟨h.1, hiA⟩⟩
    simp [heqv]
  have hlam2 :
      (∑ j : κ, ∑ k ∈ A.erase (b j), if b j = i then lam k j else 0) =
        ∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j := by
    calc ∑ j : κ, ∑ k ∈ A.erase (b j), (if b j = i then lam k j else 0)
      _ = ∑ j : κ, if b j = i then ∑ k ∈ A.erase (b j), lam k j else 0 :=
        Finset.sum_congr rfl fun j _ ↦ by by_cases hbj : b j = i <;> simp [hbj]
      _ = ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), ∑ k ∈ A.erase i, lam k j := by
        rw [← Finset.sum_filter]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      _ = ∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j := Finset.sum_comm
  have h5 : HasDerivAt
      (fun t : ℝ ↦ ∑ j : κ, ∑ k ∈ A.erase (b j),
        lam k j * (s k j - u j - Function.update v i t k +
          Function.update v i t (b j) - expFormA params b k j))
      ((∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j) -
       (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j)) (v i) := by
    rw [← hlam2, ← hlam1]
    simp_rw [← Finset.sum_sub_distrib]
    refine HasDerivAt.fun_sum fun j _ ↦ HasDerivAt.fun_sum fun k _ ↦ ?_
    have haff := (((((hasDerivAt_const (v i) (s k j)).sub (hasDerivAt_const (v i) (u j))).sub
      (hasDerivAt_update_coord v i k)).add (hasDerivAt_update_coord v i (b j))).sub
      (hasDerivAt_const (v i) (expFormA params b k j))).const_mul (lam k j)
    exact haff.congr_deriv
      (by by_cases hki : k = i <;> by_cases hbi : b j = i <;> simp [hki, hbi])
  simp_rw [kktLagrangian2_def]
  exact (((((hasDerivAt_const _ _).sub (hasDerivAt_const _ _)).sub h3).sub h4).sub
    h5).congr_deriv (by ring)

/-- Partial derivative of `kktLagrangian2` with respect to `w j` (corrected `KKT1`c). -/
theorem hasDerivAt_kktLagrangian2_w {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) (j : κ) :
    HasDerivAt
      (fun t : ℝ ↦ kktLagrangian2 params A b u v (Function.update w j t) s α β lam ζ)
      (-α j * Real.exp (w j) - β j) (w j) := by
  have h2_j : HasDerivAt
      (fun t : ℝ ↦ α j * (Real.exp t + (∑ k ∈ A.erase (b j), Real.exp (s k j)) - 1))
      (α j * Real.exp (w j)) (w j) :=
    ((((Real.hasDerivAt_exp (w j)).add (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).const_mul (α j)).congr_deriv (by ring)
  have h2 := hasDerivAt_sum_update_mem Finset.univ (Finset.mem_univ j) w
    (fun j' t ↦ α j' * (Real.exp t + (∑ k ∈ A.erase (b j'), Real.exp (s k j')) - 1)) h2_j
  have h3_j : HasDerivAt
      (fun t : ℝ ↦ β j * (t - u j + v (b j) - expFormB params b j)) (β j) (w j) :=
    (((((hasDerivAt_id (w j)).sub (hasDerivAt_const _ _)).add
      (hasDerivAt_const _ _)).sub (hasDerivAt_const _ _)).const_mul (β j)).congr_deriv (by ring)
  have h3 := hasDerivAt_sum_update_mem Finset.univ (Finset.mem_univ j) w
    (fun j' t ↦ β j' * (t - u j' + v (b j') - expFormB params b j')) h3_j
  simp_rw [kktLagrangian2_def]
  exact (((((hasDerivAt_const _ _).sub h2).sub h3).sub
    (hasDerivAt_const _ _)).sub (hasDerivAt_const _ _)).congr_deriv (by ring)

/-- Partial derivative of `kktLagrangian2` with respect to `s i j` for `i ∈ A \ {b(j)}`
(corrected `KKT1`d). -/
theorem hasDerivAt_kktLagrangian2_s {ι κ : Type*} [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ)
    {i : ι} {j : κ} (hi : i ∈ A.erase (b j)) :
    HasDerivAt
      (fun t : ℝ ↦ kktLagrangian2 params A b u v w
        (Function.update s i (Function.update (s i) j t)) α β lam ζ)
      (-α j * Real.exp (s i j) - lam i j) (s i j) := by
  have h2 : HasDerivAt
      (fun t : ℝ ↦ ∑ j' : κ,
        α j' * (Real.exp (w j') + (∑ k ∈ A.erase (b j'),
          Real.exp (Function.update s i (Function.update (s i) j t) k j')) - 1))
      (α j * Real.exp (s i j)) (s i j) := by
    have hs : HasDerivAt
        (fun t : ℝ ↦ ∑ j' : κ,
          α j' * (Real.exp (w j') + (∑ k ∈ A.erase (b j'),
            Real.exp (Function.update s i (Function.update (s i) j t) k j')) - 1))
        (∑ j' : κ, if j' = j then α j * Real.exp (s i j) else 0) (s i j) := by
      refine HasDerivAt.fun_sum fun j' _ ↦ ?_
      by_cases hj' : j' = j
      · subst hj'; simp only [↓reduceIte]
        have hsum_exp := hasDerivAt_sum_update_mem (A.erase (b j')) hi (fun k ↦ s k j')
          (fun _ t ↦ Real.exp t) (Real.hasDerivAt_exp (s i j'))
        have hrow : ∀ t,
            (∑ k ∈ A.erase (b j'),
              Real.exp (Function.update s i (Function.update (s i) j' t) k j')) =
            ∑ k ∈ A.erase (b j'), Real.exp (Function.update (fun k ↦ s k j') i t k) := fun t ↦
          Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk]
        simp_rw [hrow]
        exact ((((hasDerivAt_const (s i j') (Real.exp (w j'))).add hsum_exp).sub
          (hasDerivAt_const (s i j') (1 : ℝ))).const_mul (α j')).congr_deriv (by ring)
      · simp only [hj', ↓reduceIte]
        have hsum_const : ∀ t,
            (∑ k ∈ A.erase (b j'),
              Real.exp (Function.update s i (Function.update (s i) j t) k j')) =
            ∑ k ∈ A.erase (b j'), Real.exp (s k j') := fun t ↦
          Finset.sum_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk, hj']
        simp_rw [hsum_const]; exact hasDerivAt_const _ _
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hs; exact hs
  have h5_ji : HasDerivAt
      (fun t : ℝ ↦ lam i j * (t - u j - v i + v (b j) - expFormA params b i j)) (lam i j)
      (s i j) :=
    (((((hasDerivAt_id (s i j)).sub (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).add (hasDerivAt_const _ _)).sub
      (hasDerivAt_const _ _)).const_mul (lam i j) |>.congr_deriv (by ring)
  have h5 := hasDerivAt_mat_sum_update A b s hi
    (fun j' k t ↦ lam k j' * (t - u j' - v k + v (b j') - expFormA params b k j')) h5_ji
  simp_rw [kktLagrangian2_def]
  exact (((((hasDerivAt_const _ _).sub h2).sub (hasDerivAt_const _ _)).sub
    (hasDerivAt_const _ _)).sub h5).congr_deriv (by ring)

/-- Refutation of the literal sign error in Appendix C (`KKT1`c–d,
`HetAssociationLong_arxiv_final.tex`, lines 1085–1093): under dual nonnegativity `0 ≤ α j` and
nonempty user set `κ`, the literal equations `+α_j e^{w_j} - β_j = 0` and
`+α_j e^{s_{ij}} - λ_{ij} = 0` contradict (`KKT1`a). -/
theorem kkt1_literal_contradicts_dual_nonneg {ι κ : Type*} [DecidableEq ι]
    [Nonempty κ] {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ} {α β : κ → ℝ} {lam : ι → κ → ℝ}
    (hα_nonneg : ∀ j, 0 ≤ α j)
    (hkkt_a : ∀ j, params.priority j * kktF (u j) + β j + ∑ i ∈ A.erase (b j), lam i j = 0)
    (hkkt_c_lit : ∀ j, α j * Real.exp (w j) - β j = 0)
    (hkkt_d_lit : ∀ j, ∀ i ∈ A.erase (b j), α j * Real.exp (s i j) - lam i j = 0) :
    False := by
  rcases ‹Nonempty κ› with ⟨j⟩
  have hβ_nonneg : 0 ≤ β j := by
    linarith [hkkt_c_lit j, mul_nonneg (hα_nonneg j) (le_of_lt (Real.exp_pos (w j)))]
  have hsum_nonneg : 0 ≤ ∑ i ∈ A.erase (b j), lam i j := Finset.sum_nonneg fun i hi ↦ by
    linarith [hkkt_d_lit j i hi, mul_nonneg (hα_nonneg j) (le_of_lt (Real.exp_pos (s i j)))]
  have hpos : 0 < params.priority j * kktF (u j) :=
    mul_pos (params.priority_pos j) (kktF_mem_Ioo (u j)).1
  linarith [hkkt_a j]

/-- Repaired KKT stationarity and dual nonnegativity conditions (`KKT1`a–d) for problem (`max1_4`)
(`Aeq6`, lines 517, 1072–1094), using the true partial derivatives `-α_j e^{w_j} - β_j = 0` and
`-α_j e^{s_{ij}} - λ_{ij} = 0` together with `0 ≤ α_j` and `0 ≤ ζ_i`. -/
def IsPowerControlKKT {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) : Prop :=
  (∀ j, params.priority j * kktF (u j) + β j + ∑ i ∈ A.erase (b j), lam i j = 0) ∧
  (∀ i ∈ A,
    -(∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), β j) - ζ i +
      (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j) -
      (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j) = 0) ∧
  (∀ j, -α j * Real.exp (w j) - β j = 0) ∧
  (∀ j, ∀ i ∈ A.erase (b j), -α j * Real.exp (s i j) - lam i j = 0) ∧
  (∀ j, 0 ≤ α j) ∧
  (∀ i ∈ A, 0 ≤ ζ i)

theorem isPowerControlKKT_def {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι)
    (u : κ → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) :
    IsPowerControlKKT params A b u w s α β lam ζ =
      ((∀ j, params.priority j * kktF (u j) + β j + ∑ i ∈ A.erase (b j), lam i j = 0) ∧
       (∀ i ∈ A,
         -(∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), β j) - ζ i +
           (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j) -
           (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j) = 0) ∧
       (∀ j, -α j * Real.exp (w j) - β j = 0) ∧
       (∀ j, ∀ i ∈ A.erase (b j), -α j * Real.exp (s i j) - lam i j = 0) ∧
       (∀ j, 0 ≤ α j) ∧
       (∀ i ∈ A, 0 ≤ ζ i)) := by
  delta IsPowerControlKKT
  rfl

/-- Negativity `β_j + ∑_{i ∈ A \ {b(j)}} λ_{ij} = -ω_j f(u_j) < 0` (`kkt1_11`,
lines 1100–1104). -/
theorem kkt1_dualSum_neg {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ} {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ) (j : κ) :
    β j + ∑ i ∈ A.erase (b j), lam i j = -(params.priority j * kktF (u j)) ∧
      β j + ∑ i ∈ A.erase (b j), lam i j < 0 := by
  rw [isPowerControlKKT_def] at hkkt
  have hpos : 0 < params.priority j * kktF (u j) :=
    mul_pos (params.priority_pos j) (kktF_mem_Ioo (u j)).1
  exact ⟨by linarith [hkkt.1 j], by linarith [hkkt.1 j]⟩

/-- Inversion equation `kktF (u j) = -(β_j + ∑_{i ∈ A \ {b(j)}} λ_{ij}) / ω_j` (`kkt1_1`,
lines 1108–1111) together with uniqueness of `u j` and existence of a unique preimage `u ∈ ℝ` for
every target value `y ∈ (0, 1)`. -/
theorem kkt1_f_u_eq {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ} {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ) (j : κ) :
    kktF (u j) = -(β j + ∑ i ∈ A.erase (b j), lam i j) / params.priority j := by
  have h1 := (kkt1_dualSum_neg hkkt j).1
  rw [eq_div_iff (ne_of_gt (params.priority_pos j))]
  linarith [mul_comm (kktF (u j)) (params.priority j)]

/-- Uniqueness of `u j` solving (`KKT1`a) for fixed multipliers `(β, λ)` (`kkt1_1`). -/
theorem kkt1_u_unique {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u₁ u₂ w₁ w₂ : κ → ℝ} {s₁ s₂ : ι → κ → ℝ}
    {α₁ α₂ β : κ → ℝ} {lam : ι → κ → ℝ} {ζ₁ ζ₂ : ι → ℝ}
    (hkkt₁ : IsPowerControlKKT params A b u₁ w₁ s₁ α₁ β lam ζ₁)
    (hkkt₂ : IsPowerControlKKT params A b u₂ w₂ s₂ α₂ β lam ζ₂) (j : κ) :
    u₁ j = u₂ j :=
  strictAntiOn_kktF.injOn (Set.mem_univ _) (Set.mem_univ _)
    ((kkt1_f_u_eq hkkt₁ j).trans (kkt1_f_u_eq hkkt₂ j).symm)

/-- Every target value `y ∈ (0, 1)` admits a unique `x ∈ ℝ` with `kktF x = y`, justifying the
inverse `f⁻¹` in (`kkt1_1`, lines 1107–1111). -/
theorem existsUnique_kktF_eq {y : ℝ} (hy : y ∈ Set.Ioo 0 1) :
    ∃! x : ℝ, kktF x = y := by
  rcases hy with ⟨hy0, hy1⟩
  have hcont : Continuous kktF :=
    continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_kktF x).continuousAt
  set xHi : ℝ := Real.log (max 1 (Real.exp (1 / y)))
  have hM_pos : 0 < max 1 (Real.exp (1 / y)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlog_hi : 1 / y < Real.log (1 + Real.exp xHi) := by
    rw [Real.exp_log hM_pos]
    calc 1 / y = Real.log (Real.exp (1 / y)) := (Real.log_exp (1 / y)).symm
      _ < Real.log (1 + max 1 (Real.exp (1 / y))) :=
        Real.log_lt_log (Real.exp_pos _) (by linarith [le_max_right (1 : ℝ) (Real.exp (1 / y))])
  have hk_hi : kktF xHi < y := by
    rw [kktF_def, div_lt_iff₀ (mul_pos (one_add_exp_pos xHi) (log_one_add_exp_pos xHi))]
    have h1 : 1 < y * Real.log (1 + Real.exp xHi) := by rwa [div_lt_iff₀ hy0, mul_comm] at hlog_hi
    nlinarith [Real.exp_pos xHi]
  set δ : ℝ := (1 - y) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  set xLo : ℝ := Real.log (δ / y)
  have hexp_xLo : Real.exp xLo = δ / y := Real.exp_log (div_pos hδ0 hy0)
  have hk_lo : y < kktF xLo := by
    rw [kktF_def, lt_div_iff₀ (mul_pos (one_add_exp_pos xLo) (log_one_add_exp_pos xLo))]
    have hlog_le : Real.log (1 + Real.exp xLo) ≤ Real.exp xLo := by
      linarith [Real.log_le_sub_one_of_pos (one_add_exp_pos xLo)]
    have hy1e : y * (1 + Real.exp xLo) < 1 := by
      rw [hexp_xLo, show y * (1 + δ / y) = y + δ by field_simp]; dsimp [δ]; linarith
    calc y * ((1 + Real.exp xLo) * Real.log (1 + Real.exp xLo))
      _ ≤ y * ((1 + Real.exp xLo) * Real.exp xLo) := by gcongr
      _ = (y * (1 + Real.exp xLo)) * Real.exp xLo := by ring
      _ < 1 * Real.exp xLo := mul_lt_mul_of_pos_right hy1e (Real.exp_pos xLo)
      _ = Real.exp xLo := one_mul _
  have hxLo_lt_xHi : xLo < xHi := by
    by_contra hle; push Not at hle
    linarith [strictAntiOn_kktF.antitoneOn (Set.mem_univ xHi) (Set.mem_univ xLo) hle]
  rcases intermediate_value_Icc' (le_of_lt hxLo_lt_xHi) hcont.continuousOn
      ⟨le_of_lt hk_hi, le_of_lt hk_lo⟩ with ⟨x, _, hx⟩
  exact ⟨x, hx, fun x' hx' ↦
    strictAntiOn_kktF.injOn (Set.mem_univ x') (Set.mem_univ x) (hx'.trans hx.symm)⟩

/-- Contradiction proof that `α j ≠ 0` at any solution of (`KKT1`) (lines 1135–1138). -/
theorem kkt1_alpha_ne_zero {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ}
    {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ) (j : κ) :
    α j ≠ 0 := by
  have hneg := (kkt1_dualSum_neg hkkt j).2
  rw [isPowerControlKKT_def] at hkkt
  intro hα
  have hβ0 : β j = 0 := by have h := hkkt.2.2.1 j; rw [hα] at h; linarith
  have hlam0 : ∀ i ∈ A.erase (b j), lam i j = 0 := fun i hi ↦ by
    have := hkkt.2.2.2.1 j i hi; rw [hα] at this; linarith
  linarith [Finset.sum_eq_zero hlam0]

/-- Strict positivity `0 < α j` from `0 ≤ α j` and `α j ≠ 0` at any KKT solution. -/
theorem kkt1_alpha_pos {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ}
    {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ) (j : κ) :
    0 < α j := by
  have hne := kkt1_alpha_ne_zero hkkt j
  rw [isPowerControlKKT_def] at hkkt
  exact lt_of_le_of_ne (hkkt.2.2.2.2.1 j) (Ne.symm hne)

/-- Strict negativity `β j < 0` from `-α_j e^{w_j} - β_j = 0` and `0 < α_j`. -/
theorem kkt1_beta_neg {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ}
    {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ) (j : κ) :
    β j < 0 := by
  have hα := kkt1_alpha_pos hkkt j
  rw [isPowerControlKKT_def] at hkkt
  linarith [hkkt.2.2.1 j, mul_pos hα (Real.exp_pos (w j))]

/-- Strict negativity `λ_{ij} < 0` for `i ∈ A \ {b(j)}` from `-α_j e^{s_{ij}} - λ_{ij} = 0`
and `0 < α_j`. -/
theorem kkt1_lam_neg {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ}
    {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ)
    (j : κ) {i : ι} (hi : i ∈ A.erase (b j)) :
    lam i j < 0 := by
  have hα := kkt1_alpha_pos hkkt j
  rw [isPowerControlKKT_def] at hkkt
  linarith [hkkt.2.2.2.1 j i hi, mul_pos hα (Real.exp_pos (s i j))]

/-- Repaired closed-form update `w_j = ln(-β_j / α_j)` (correcting `kkt1_2`, line 1141). -/
theorem kkt1_w_eq {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ}
    {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ) (j : κ) :
    w j = Real.log (-β j / α j) := by
  have hα_ne := kkt1_alpha_ne_zero hkkt j
  rw [isPowerControlKKT_def] at hkkt
  have hexp : Real.exp (w j) = -β j / α j := by
    rw [eq_div_iff hα_ne]; linarith [hkkt.2.2.1 j, mul_comm (Real.exp (w j)) (α j)]
  rw [← hexp, Real.log_exp]

/-- Repaired closed-form update `s_{ij} = ln(-λ_{ij} / α_j)` (correcting `kkt1_3`, line 1145). -/
theorem kkt1_s_eq {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {A : Finset ι} {b : κ → ι}
    {u w : κ → ℝ} {s : ι → κ → ℝ}
    {α β : κ → ℝ} {lam : ι → κ → ℝ} {ζ : ι → ℝ}
    (hkkt : IsPowerControlKKT params A b u w s α β lam ζ)
    (j : κ) {i : ι} (hi : i ∈ A.erase (b j)) :
    s i j = Real.log (-lam i j / α j) := by
  have hα_ne := kkt1_alpha_ne_zero hkkt j
  rw [isPowerControlKKT_def] at hkkt
  have hexp : Real.exp (s i j) = -lam i j / α j := by
    rw [eq_div_iff hα_ne]; linarith [hkkt.2.2.2.1 j i hi, mul_comm (Real.exp (s i j)) (α j)]
  rw [← hexp, Real.log_exp]

/-- Log-barrier modified objective (`max3_2`, lines 1115–1118) with priority weights `ω_j`
matching (`max1_4`a) and (`KKT1`a). -/
noncomputable def barrierObj {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (T : ℝ) (u : κ → ℝ) (v : ι → ℝ) : ℝ :=
  expPowerObj params u + T * ∑ i ∈ A, Real.log (1 + Real.log (params.maxPower i) - v i)

theorem barrierObj_def {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (T : ℝ) (u : κ → ℝ) (v : ι → ℝ) :
    barrierObj params A T u v =
      expPowerObj params u + T * ∑ i ∈ A, Real.log (1 + Real.log (params.maxPower i) - v i) := by
  delta barrierObj
  rfl

/-- Concavity of the barrier-regularized objective (`max3_2`, line 1119) on the barrier domain
`{v | ∀ i ∈ A, v i < 1 + ln(P_i)}`. -/
theorem concaveOn_barrierObj {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) {T : ℝ} (hT : 0 < T) :
    let D : Set ((κ → ℝ) × (ι → ℝ)) := {p | ∀ i ∈ A, p.2 i < 1 + Real.log (params.maxPower i)}
    ConcaveOn ℝ D (fun p ↦ barrierObj params A T p.1 p.2) := by
  intro D
  have hD_conv : Convex ℝ D := by
    intro p hp q hq a b ha hb hab i hi
    change a * p.2 i + b * q.2 i < 1 + Real.log (params.maxPower i)
    have h1 : (a + b) * (1 + Real.log (params.maxPower i)) = 1 + Real.log (params.maxPower i) :=
      by rw [hab, one_mul]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · rw [zero_add] at hab; rw [hab, zero_mul, zero_add, one_mul]; exact hq i hi
    · nlinarith [mul_lt_mul_of_pos_left (hp i hi) ha_pos,
        mul_le_mul_of_nonneg_left (le_of_lt (hq i hi)) hb]
  refine ⟨hD_conv, fun p hp q hq a b ha hb hab ↦ ?_⟩
  have hterm : ∀ i ∈ A,
      a * Real.log (1 + Real.log (params.maxPower i) - p.2 i) +
        b * Real.log (1 + Real.log (params.maxPower i) - q.2 i) ≤
      Real.log (1 + Real.log (params.maxPower i) - (a • p + b • q).2 i) := fun i hi ↦ by
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2
      (sub_pos.mpr (hp i hi)) (sub_pos.mpr (hq i hi)) ha hb hab
    simp only [smul_eq_mul, Prod.snd_add, Pi.add_apply] at hlog ⊢
    change _ ≤ Real.log (1 + Real.log (params.maxPower i) - (a * p.2 i + b * q.2 i))
    have hlin :
        (a + b) * (1 + Real.log (params.maxPower i)) = 1 + Real.log (params.maxPower i) := by
      rw [hab, one_mul]
    rwa [show a * (1 + Real.log (params.maxPower i) - p.2 i) +
      b * (1 + Real.log (params.maxPower i) - q.2 i) =
      1 + Real.log (params.maxPower i) - (a * p.2 i + b * q.2 i) by linarith] at hlog
  have hsum :
      a * (∑ i ∈ A, Real.log (1 + Real.log (params.maxPower i) - p.2 i)) +
        b * (∑ i ∈ A, Real.log (1 + Real.log (params.maxPower i) - q.2 i)) ≤
      ∑ i ∈ A, Real.log (1 + Real.log (params.maxPower i) - (a • p + b • q).2 i) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum hterm
  have hobj1 := (concaveOn_expPowerObj params).2 (Set.mem_univ p.1) (Set.mem_univ q.1) ha hb hab
  simp only [smul_eq_mul] at hobj1 ⊢
  change a * expPowerObj params p.1 + b * expPowerObj params q.1 ≤
    expPowerObj params (a • p + b • q).1 at hobj1
  rw [barrierObj_def, barrierObj_def, barrierObj_def]
  nlinarith [mul_le_mul_of_nonneg_left hsum (le_of_lt hT)]

/-- Barrier-regularized `v_i` subproblem maximizer `min(1 + ln(P_i) - T / E, ln(P_i))`
(`kkt1_4`, line 1123). -/
noncomputable def barrierPowerOpt (P_i T E : ℝ) : ℝ :=
  min (1 + Real.log P_i - T / E) (Real.log P_i)

theorem barrierPowerOpt_def (P_i T E : ℝ) :
    barrierPowerOpt P_i T E = min (1 + Real.log P_i - T / E) (Real.log P_i) := by
  delta barrierPowerOpt; rfl

/-- `barrierPowerOpt` maximizes `v ↦ T * ln(1 + ln(P_i) - v) + E * v` over `v ≤ ln(P_i)`
whenever `0 < T` and `0 < E` (`kkt1_4`, lines 1121–1132). -/
theorem barrierPowerOpt_isMaxOn {P_i T E v : ℝ} (hT : 0 < T) (hE : 0 < E)
    (hv : v ≤ Real.log P_i) :
    T * Real.log (1 + Real.log P_i - v) + E * v ≤
      T * Real.log (1 + Real.log P_i - barrierPowerOpt P_i T E) +
        E * barrierPowerOpt P_i T E := by
  let g : ℝ → ℝ := fun x ↦ T * Real.log (1 + Real.log P_i - x) + E * x
  change g v ≤ g (barrierPowerOpt P_i T E)
  have hconc : ConcaveOn ℝ (Set.Iio (1 + Real.log P_i)) g := by
    refine ⟨convex_Iio _, fun x hx y hy a b ha hb hab ↦ ?_⟩
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 (sub_pos.mpr hx) (sub_pos.mpr hy) ha hb hab
    simp only [smul_eq_mul] at hlog ⊢
    have h1 : (a + b) * (1 + Real.log P_i) = 1 + Real.log P_i := by rw [hab, one_mul]
    rw [show a * (1 + Real.log P_i - x) + b * (1 + Real.log P_i - y) =
      1 + Real.log P_i - (a * x + b * y) by linarith] at hlog
    dsimp [g]; nlinarith [mul_le_mul_of_nonneg_left hlog (le_of_lt hT)]
  have hderiv : ∀ x ∈ Set.Iio (1 + Real.log P_i),
      HasDerivAt g (E - T / (1 + Real.log P_i - x)) x := fun x hx ↦ by
    have hsub : HasDerivAt (fun t ↦ 1 + Real.log P_i - t) (-1) x :=
      ((hasDerivAt_id x).const_sub (1 + Real.log P_i)).congr_deriv (by ring)
    have htot := ((hsub.log (ne_of_gt (sub_pos.mpr hx))).const_mul T).add
      (hasDerivAt_const_mul E (x := x))
    convert htot using 1; ring
  have hv_mem : v ∈ Set.Iio (1 + Real.log P_i) := show v < 1 + Real.log P_i by linarith
  rw [barrierPowerOpt_def]
  by_cases hcmp : 1 + Real.log P_i - T / E ≤ Real.log P_i
  · rw [min_eq_left hcmp]
    set x₀ := 1 + Real.log P_i - T / E
    have hx₀_mem : x₀ ∈ Set.Iio (1 + Real.log P_i) :=
      show x₀ < 1 + Real.log P_i by dsimp [x₀]; linarith [div_pos hT hE]
    have hderiv0 : HasDerivAt g 0 x₀ := (hderiv x₀ hx₀_mem).congr_deriv <| by
      dsimp [x₀]
      rw [show 1 + Real.log P_i - (1 + Real.log P_i - T / E) = T / E by ring,
        div_div_eq_mul_div, mul_div_cancel_left₀ _ (ne_of_gt hT), sub_self]
    rcases lt_trichotomy v x₀ with hlt | rfl | hgt
    · have hsl := hconc.le_slope_of_hasDerivAt hv_mem hx₀_mem hlt hderiv0
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hsl; linarith
    · exact le_rfl
    · have hsl := hconc.slope_le_of_hasDerivAt hx₀_mem hv_mem hgt hderiv0
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hgt), zero_mul] at hsl; linarith
  · push Not at hcmp
    rw [min_eq_right (le_of_lt hcmp)]
    set pMax := Real.log P_i
    have hpMax_mem : pMax ∈ Set.Iio (1 + Real.log P_i) :=
      show pMax < 1 + Real.log P_i by dsimp [pMax]; linarith
    rcases eq_or_lt_of_le hv with rfl | hlt
    · exact le_rfl
    · have hd := hconc.le_slope_of_hasDerivAt hv_mem hpMax_mem hlt (hderiv pMax hpMax_mem)
      have hderiv_nonneg : 0 ≤ E - T / (1 + Real.log P_i - pMax) := by
        rw [show 1 + Real.log P_i - pMax = 1 by dsimp [pMax]; ring, div_one]
        linarith [(div_lt_one hE).mp (by linarith : T / E < 1)]
      rw [slope_def_field] at hd
      have hslope_nonneg := le_trans hderiv_nonneg hd
      rw [le_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hslope_nonneg; linarith

/-- Partial derivative of the barrier-regularized Lagrangian
`kktLagrangian2 + T * ∑ k ∈ A, ln(1 + ln(P_k) - v_k)` with respect to `v_i` (`i ∈ A`), matching
the linear-plus-barrier subproblem maximized by `barrierPowerOpt_isMaxOn`. -/
theorem hasDerivAt_barrierLagrangian_v {ι κ : Type*} [DecidableEq ι] [Fintype κ]
    (params : HetNetParams ι κ) (A : Finset ι) (b : κ → ι) (hb : ∀ j, b j ∈ A)
    (u : κ → ℝ) (v : ι → ℝ) (w : κ → ℝ) (s : ι → κ → ℝ)
    (α β : κ → ℝ) (lam : ι → κ → ℝ) (ζ : ι → ℝ) (T : ℝ)
    {i : ι} (hiA : i ∈ A) (hvi : v i < 1 + Real.log (params.maxPower i)) :
    HasDerivAt
      (fun t : ℝ ↦
        kktLagrangian2 params A b u (Function.update v i t) w s α β lam ζ +
          T * ∑ k ∈ A, Real.log (1 + Real.log (params.maxPower k) - Function.update v i t k))
      ((-(∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), β j) - ζ i +
          (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = k), lam i j) -
          (∑ k ∈ A.erase i, ∑ j ∈ Finset.univ.filter (fun j ↦ b j = i), lam k j)) -
        T / (1 + Real.log (params.maxPower i) - v i)) (v i) := by
  have hL := hasDerivAt_kktLagrangian2_v params A b hb u v w s α β lam ζ hiA
  have hbar_sum : HasDerivAt
      (fun t : ℝ ↦
        ∑ k ∈ A, Real.log (1 + Real.log (params.maxPower k) - Function.update v i t k))
      (-1 / (1 + Real.log (params.maxPower i) - v i)) (v i) :=
    hasDerivAt_sum_update_mem A hiA v
      (fun k t ↦ Real.log (1 + Real.log (params.maxPower k) - t))
      ((((hasDerivAt_id (v i)).const_sub _).congr_deriv (by ring)).log
        (ne_of_gt (sub_pos.mpr hvi)))
  exact (hL.add (hbar_sum.const_mul T)).congr_deriv (by ring)

/-- Dual gradient step for `α_j` (`eqnar1`, lines 1154–1157). -/
noncomputable def dualAlphaStep {ι κ : Type*} [DecidableEq ι]
    (A : Finset ι) (b : κ → ι) (α stepSize : ℝ) (w : κ → ℝ) (s : ι → κ → ℝ) (j : κ) : ℝ :=
  max 0 (α + stepSize * Real.exp (w j) + stepSize * (∑ k ∈ A.erase (b j), Real.exp (s k j)) -
    stepSize)

theorem dualAlphaStep_def {ι κ : Type*} [DecidableEq ι]
    (A : Finset ι) (b : κ → ι) (α stepSize : ℝ) (w : κ → ℝ) (s : ι → κ → ℝ) (j : κ) :
    dualAlphaStep A b α stepSize w s j =
      max 0 (α + stepSize * Real.exp (w j) +
        stepSize * (∑ k ∈ A.erase (b j), Real.exp (s k j)) - stepSize) := by
  delta dualAlphaStep; rfl

/-- Dual gradient step for `β_j` (`eqnar2`, lines 1160–1163). -/
noncomputable def dualBetaStep {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι) (β stepSize w_j u_j v_bj : ℝ) (j : κ) : ℝ :=
  β + stepSize * (w_j - u_j + v_bj - expFormB params b j)

theorem dualBetaStep_def {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι) (β stepSize w_j u_j v_bj : ℝ) (j : κ) :
    dualBetaStep params b β stepSize w_j u_j v_bj j =
      β + stepSize * (w_j - u_j + v_bj - expFormB params b j) := by
  delta dualBetaStep; rfl

/-- Dual gradient step for `λ_{ij}` (`eqnar3`, lines 1166–1169). -/
noncomputable def dualLambdaStep {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι)
    (lam stepSize s_ij u_j v_i v_bj : ℝ) (i : ι) (j : κ) : ℝ :=
  lam + stepSize * (s_ij - u_j - v_i + v_bj - expFormA params b i j)

theorem dualLambdaStep_def {ι κ : Type*}
    (params : HetNetParams ι κ) (b : κ → ι)
    (lam stepSize s_ij u_j v_i v_bj : ℝ) (i : ι) (j : κ) :
    dualLambdaStep params b lam stepSize s_ij u_j v_i v_bj i j =
      lam + stepSize * (s_ij - u_j - v_i + v_bj - expFormA params b i j) := by
  delta dualLambdaStep; rfl

/-- Dual gradient step for `ζ_i` (`eqnar4`, lines 1172–1173). -/
noncomputable def dualZetaStep {ι κ : Type*}
    (params : HetNetParams ι κ) (ζ stepSize v_i : ℝ) (i : ι) : ℝ :=
  max 0 (ζ + stepSize * (v_i - Real.log (params.maxPower i)))

theorem dualZetaStep_def {ι κ : Type*}
    (params : HetNetParams ι κ) (ζ stepSize v_i : ℝ) (i : ι) :
    dualZetaStep params ζ stepSize v_i i =
      max 0 (ζ + stepSize * (v_i - Real.log (params.maxPower i))) := by
  delta dualZetaStep; rfl

/-- Fixed-point property of the dual `α_j` update (`eqnar1`) under primal feasibility, dual
nonnegativity, and complementary slackness. -/
theorem dualAlphaStep_eq_self {ι κ : Type*} [DecidableEq ι]
    {A : Finset ι} {b : κ → ι} {α stepSize : ℝ} {w : κ → ℝ} {s : ι → κ → ℝ} {j : κ}
    (hstep : 0 ≤ stepSize) (hα : 0 ≤ α)
    (hfeas : Real.exp (w j) + ∑ k ∈ A.erase (b j), Real.exp (s k j) ≤ 1)
    (hcs : α * (Real.exp (w j) + (∑ k ∈ A.erase (b j), Real.exp (s k j)) - 1) = 0) :
    dualAlphaStep A b α stepSize w s j = α := by
  rw [dualAlphaStep_def, show α + stepSize * Real.exp (w j) +
      stepSize * (∑ k ∈ A.erase (b j), Real.exp (s k j)) - stepSize =
    α + stepSize * (Real.exp (w j) + (∑ k ∈ A.erase (b j), Real.exp (s k j)) - 1) by ring]
  rcases mul_eq_zero.mp hcs with rfl | hslack
  · rw [zero_add, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hstep (by linarith))]
  · rw [hslack, mul_zero, add_zero, max_eq_right hα]

/-- Fixed-point property of the dual `β_j` update (`eqnar2`) when the equality constraint
`w_j = u_j - v_{b(j)} + b_j` holds. -/
theorem dualBetaStep_eq_self {ι κ : Type*}
    {params : HetNetParams ι κ} {b : κ → ι} {β stepSize w_j u_j v_bj : ℝ} {j : κ}
    (hw : w_j = u_j - v_bj + expFormB params b j) :
    dualBetaStep params b β stepSize w_j u_j v_bj j = β := by
  rw [dualBetaStep_def, hw]; ring

/-- Fixed-point property of the dual `λ_{ij}` update (`eqnar3`) when the equality constraint
`s_{ij} = u_j + v_i - v_{b(j)} + a_{ij}` holds. -/
theorem dualLambdaStep_eq_self {ι κ : Type*}
    {params : HetNetParams ι κ} {b : κ → ι}
    {lam stepSize s_ij u_j v_i v_bj : ℝ} {i : ι} {j : κ}
    (hs : s_ij = u_j + v_i - v_bj + expFormA params b i j) :
    dualLambdaStep params b lam stepSize s_ij u_j v_i v_bj i j = lam := by
  rw [dualLambdaStep_def, hs]; ring

/-- Fixed-point property of the dual `ζ_i` update (`eqnar4`) under primal feasibility, dual
nonnegativity, and complementary slackness. -/
theorem dualZetaStep_eq_self {ι κ : Type*}
    {params : HetNetParams ι κ} {ζ stepSize v_i : ℝ} {i : ι}
    (hstep : 0 ≤ stepSize) (hζ : 0 ≤ ζ) (hfeas : v_i ≤ Real.log (params.maxPower i))
    (hcs : ζ * (v_i - Real.log (params.maxPower i)) = 0) :
    dualZetaStep params ζ stepSize v_i i = ζ := by
  rw [dualZetaStep_def]
  rcases mul_eq_zero.mp hcs with rfl | hslack
  · rw [zero_add, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hstep (by linarith))]
  · rw [hslack, mul_zero, add_zero, max_eq_right hζ]

/-- Non-vacuity witness for `IsExpFormFeasible` and `IsPowerControlKKT` (together with
complementary slackness) on a symmetric 2-BS 2-user network. -/
theorem exists_isPowerControlKKT :
    ∃ (params : HetNetParams (Fin 2) (Fin 2)) (A : Finset (Fin 2)) (b : Fin 2 → Fin 2)
      (u : Fin 2 → ℝ) (v : Fin 2 → ℝ) (w : Fin 2 → ℝ) (s : Fin 2 → Fin 2 → ℝ)
      (α β : Fin 2 → ℝ) (lam : Fin 2 → Fin 2 → ℝ) (ζ : Fin 2 → ℝ),
      A = Finset.univ ∧ (∀ j, b j ∈ A) ∧ (∃ j₀ j₁, b j₀ ≠ b j₁) ∧
      IsExpFormFeasible params A b u v w s ∧
      IsPowerControlKKT params A b u w s α β lam ζ ∧
      (∀ j, α j * (Real.exp (w j) + (∑ k ∈ A.erase (b j), Real.exp (s k j)) - 1) = 0) ∧
      (∀ i ∈ A, ζ i * (v i - Real.log (params.maxPower i)) = 0) := by
  let params : HetNetParams (Fin 2) (Fin 2) :=
    { numBlocks := 1, blockBandwidth := 1, noisePower := 1, maxPower := fun _ ↦ 1
      gain := fun _ _ ↦ 1, priority := fun _ ↦ 1, numBlocks_pos := zero_lt_one
      blockBandwidth_pos := zero_lt_one, noisePower_pos := zero_lt_one
      maxPower_pos := fun _ ↦ zero_lt_one, gain_pos := fun _ _ ↦ zero_lt_one
      priority_pos := fun _ ↦ zero_lt_one }
  let A : Finset (Fin 2) := Finset.univ
  let b : Fin 2 → Fin 2 := id
  let z : ℝ := Real.log (1 / 2)
  let c : ℝ := kktF z
  have hc_pos : 0 < c := (kktF_mem_Ioo z).1
  have hexp_z : Real.exp z = 1 / 2 := Real.exp_log (by norm_num)
  have he0 : (Finset.univ.erase (0 : Fin 2)) = {1} := by decide
  have he1 : (Finset.univ.erase (1 : Fin 2)) = {0} := by decide
  have hf0 : Finset.univ.filter (fun j : Fin 2 ↦ j = 0) = {0} := by decide
  have hf1 : Finset.univ.filter (fun j : Fin 2 ↦ j = 1) = {1} := by decide
  have hexpB : ∀ j, expFormB params b j = 0 := fun j ↦ by simp [expFormB_def, params]
  have hexpA : ∀ k j, expFormA params b k j = 0 := fun k j ↦ by simp [expFormA_def, params]
  refine ⟨params, A, b, (fun _ ↦ z), (fun _ ↦ 0), (fun _ ↦ z), (fun _ _ ↦ z),
    (fun _ ↦ c), (fun _ ↦ -c / 2), (fun _ _ ↦ -c / 2), (fun _ ↦ c / 2),
    rfl, (fun _ ↦ Finset.mem_univ _), ⟨0, 1, by decide⟩, ?_, ?_, ?_, ?_⟩
  · rw [isExpFormFeasible_def]
    refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j k _ ↦ ?_, fun i _ ↦ ?_⟩
    · fin_cases j <;> simp [A, b, he0, he1, hexp_z] <;> norm_num
    · rw [hexpB]; ring
    · rw [hexpA]; ring
    · simp [params]
  · rw [isPowerControlKKT_def]
    refine ⟨fun j ↦ ?_, fun i _ ↦ ?_, fun j ↦ ?_, fun j i _ ↦ ?_, fun _ ↦ le_of_lt hc_pos,
      fun _ _ ↦ by linarith⟩
    · fin_cases j <;> simp [params, A, b, he0, he1, c] <;> ring
    · fin_cases i <;> simp [A, b, he0, he1, hf0, hf1] <;> ring
    · rw [hexp_z]; ring
    · rw [hexp_z]; ring
  · intro j
    fin_cases j <;> simp [A, b, he0, he1, hexp_z] <;> norm_num
  · intro i _; simp [params]

end

end Papers.arxiv_1710_06587

