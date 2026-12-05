module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, "A Duality Between
   Depth-Three Formulas and Approximation by Depth-Two", arXiv:1705.03588,
   https://arxiv.org/abs/1705.03588. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_03588.Duality
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exponential Separation for Monotone CNF Approximation (Section 4)

Formalizes Section 4 of Shuichi Hirahara, "A Duality Between Depth-Three Formulas and
Approximation by Depth-Two" (`arXiv:1705.03588`), strictly under standard Lean axioms:

- Recall of Quine's theorem (`quine_exact_monotone_cnf`, Section 1).
- Compiling disproof under standard Lean axioms (`monotone_approx_literal_le_false`) of the
  literal `≤ ε(n)` inequality typo in `depth3.tex:1119,1122` (the constant-false monotone CNF
  `[[]]` of size `1` trivially has probability `0 ≤ ε(n)`).
- General standard-Lean-axioms duality transfer (`monotone_approx_separation_of_depthThree_gap`):
  any monotone family with polynomial `L₃(f_n)` and exponential `L₃⁺(f_n)` exhibits an exponential
  separation between nonmonotone and monotone CNF one-sided approximation with `≥ ε(n)`.
- Theorem 11 (`thm:monotoneapprox`, repaired with `≥ ε(n)`): `monotone_cnf_approx_separation`,
  proved unconditionally under standard Lean axioms via bipartite perfect matching on `m × m`
  graphs (`m = 2 ⌊√n / 2⌋`), the uniform distribution over permutation matrices, an explicit
  `O(n²)`-clause nonmonotone CNF accepting all permutation matrices, and a Hall-violating
  rectangle covering lower bound showing every one-sided monotone CNF approximator of advantage
  `≥ 1/2` requires size at least `2^{(1/3) n^{1/4}}`.
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib Cslib.Logic.PL PaperLib.Circuit

/-! ### Quine's Theorem (Section 1 recall) -/

/-- **Quine's Theorem** (Quine, 1954; Section 1 of `depth3.tex:163–167`): for every monotone
Boolean function `f`, the minimum monotone CNF size computing `f` exactly equals the minimum
unrestricted CNF size. -/
theorem quine_exact_monotone_cnf {n : ℕ} {f : BooleanFunction n} (hf : Monotone f) :
    minMonotoneCNFSize f = minCNFSize f :=
  minMonotoneCNFSize_eq_minCNFSize hf

/-! ### Formalization note witness: literal `≤ ε(n)` typo in `depth3.tex:1119,1122` -/

/-- **Formalization note disproof (standard Lean axioms)**: The literal statement of
`Theorem \ref{thm:monotoneapprox}` at `depth3.tex:1119,1122` writes
`Pr_{x ∼ μ_n}[φ_n^+(x) = 1] ≤ ε(n)` rather than `≥ ε(n)`. Under `≤ ε(n)`, the constant-false
monotone CNF `[[]]` of size `1` satisfies `([[]])⁻¹(1) ⊆ f_n⁻¹(1)` and
`Pr_{x ∼ μ_n}[[[]](x) = 1] = 0 ≤ ε(n)` for every `f_n`, every `μ_n`, and every `ε(n) > 0`,
refuting any lower bound larger than `1` on `|φ_n^+|`. -/
theorem monotone_approx_literal_le_false {n : ℕ} (f : BooleanFunction n)
    (μ : DistOn (ones f)) {ε : ℝ} (hε : 0 < ε) :
    ∃ φ : CNF (Fin n),
      IsMonotoneCNF φ ∧
      OneSidedSub (fun x ↦ φ.eval x) f ∧
      μ.probEvent (fun x ↦ φ.eval x) ≤ ε ∧
      φ.length = 1 := by
  refine ⟨[[]], isMonotoneCNF_cons.mpr ⟨isMonotoneClause_nil, isMonotoneCNF_nil⟩, ?_, ?_, rfl⟩
  · intro x hx
    simp [CNF.eval_cons] at hx
  · have h0 : μ.probEvent (fun x ↦ CNF.eval x [[]]) = 0 := by
      rw [μ.probEvent_congr (q := fun _ ↦ false) (fun x _ ↦ by simp [CNF.eval_cons]),
        DistOn.probEvent_const_false]
    linarith

/-! ### General duality transfer (standard Lean axioms) -/

/-- **Standard-Lean-axioms duality transfer**: given any family of monotone Boolean functions
`f_n` with `L₃(f_n) ≤ C n^k` and `L₃⁺(f_n) ≥ 2^{c n^α}` for `n ≥ N₀` (`c, α > 0`), there exist
`ε : ℕ → ℝ` with `∀ n, 0 < ε n ∧ ε n < 1`, distributions `μ_n` on `f_n⁻¹(1)` (for `n ≥ N₁`), and
`N₁ ≥ N₀` such that for all `n ≥ N₁`:
1. there is a nonmonotone CNF `φ_n` of size at most `C n^k` with `φ_n⁻¹(1) ⊆ f_n⁻¹(1)` and
   `Pr_{x ∼ μ_n}[φ_n(x) = 1] ≥ ε(n)`, and
2. every monotone CNF `φ_n^+` with `(φ_n^+)⁻¹(1) ⊆ f_n⁻¹(1)` and
   `Pr_{x ∼ μ_n}[φ_n^+(x) = 1] ≥ ε(n)` has size at least `2^{(c / 2) n^α}`. -/
theorem monotone_approx_separation_of_depthThree_gap
    (f : ∀ n, BooleanFunction n) (C k N₀ : ℕ) (c α : ℝ)
    (hc : 0 < c) (hα : 0 < α)
    (hmono : ∀ n, Monotone (f n))
    (hup : ∀ n, N₀ ≤ n → (minDepthThreeSize (f n) : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ k)
    (hlow : ∀ n, N₀ ≤ n →
      (2 : ℝ) ^ (c * (n : ℝ) ^ α) ≤ (minMonotoneDepthThreeSize (f n) : ℝ)) :
    ∃ (ε : ℕ → ℝ) (N₁ : ℕ),
      (∀ n, 0 < ε n ∧ ε n < 1) ∧
      (∀ n, N₁ ≤ n →
        ∃ μ : DistOn (ones (f n)),
          (∃ φ : CNF (Fin n),
            OneSidedSub (fun x ↦ φ.eval x) (f n) ∧
            (φ.length : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ k ∧
            ε n ≤ μ.probEvent (fun x ↦ φ.eval x)) ∧
          (∀ φ : CNF (Fin n),
            IsMonotoneCNF φ →
            OneSidedSub (fun x ↦ φ.eval x) (f n) →
            ε n ≤ μ.probEvent (fun x ↦ φ.eval x) →
            (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) ≤ (φ.length : ℝ))) := by
  let ε : ℕ → ℝ := fun n ↦ 1 / ((C : ℝ) * (n : ℝ) ^ k + 2)
  have hεRange : ∀ n, 0 < ε n ∧ ε n < 1 := fun n ↦ by
    have hden : (2 : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ k + 2 := by
      have : 0 ≤ (C : ℝ) * (n : ℝ) ^ k := by positivity
      linarith
    exact ⟨by positivity, (div_lt_one (by linarith)).mpr (by linarith)⟩
  have hdom : ∀ᶠ n : ℕ in Filter.atTop,
      N₀ ≤ n ∧ 1 ≤ n ∧
      (1 : ℝ) < (2 : ℝ) ^ (c * (n : ℝ) ^ α) ∧
      ((C : ℝ) * (n : ℝ) ^ k + 2) * (1 + (n : ℝ) * Real.log 2) ≤
        (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) := by
    have hgrow : Filter.Tendsto (fun n : ℕ ↦ (c / 2) * (n : ℝ) ^ α) Filter.atTop Filter.atTop :=
      ((tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    have hratio : Filter.Tendsto
        (fun n : ℕ ↦ ((C : ℝ) * (n : ℝ) ^ k + 2) * (1 + (n : ℝ) * Real.log 2) /
          (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α)) Filter.atTop (nhds 0) := by
      let δ : ℝ := (c / 2) * Real.log 2
      have hδpos : 0 < δ := mul_pos (by positivity) (Real.log_pos (by norm_num))
      have hlim : Filter.Tendsto
          (fun x : ℝ ↦ x ^ (k + 1) / Real.exp (δ * x ^ α)) Filter.atTop (nhds 0) := by
        have hsub : Filter.Tendsto (fun y : ℝ ↦ y ^ (((k + 1 : ℕ) : ℝ) / α) / Real.exp (δ * y))
            Filter.atTop (nhds 0) := by
          have h1 := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (Nat.ceil (((k + 1 : ℕ) : ℝ) / α))
          have h2 : Filter.Tendsto (fun y : ℝ ↦ (δ * y) ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)) *
              Real.exp (-(δ * y))) Filter.atTop (nhds 0) :=
            h1.comp (Filter.tendsto_id.const_mul_atTop hδpos)
          have h3 : Filter.Tendsto (fun y : ℝ ↦
              (δ ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)))⁻¹ *
                ((δ * y) ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)) * Real.exp (-(δ * y))))
              Filter.atTop (nhds 0) := by simpa only [mul_zero] using h2.const_mul _
          refine squeeze_zero_norm' ?_ h3
          filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with y hy
          rw [Real.norm_of_nonneg (by positivity)]
          have hyr : y ^ (((k + 1 : ℕ) : ℝ) / α) ≤ y ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)) := by
            rw [← Real.rpow_natCast]
            exact Real.rpow_le_rpow_of_exponent_le hy (Nat.le_ceil _)
          have hcancel : (δ ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)))⁻¹ *
              ((δ * y) ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)) * Real.exp (-(δ * y))) =
              y ^ (Nat.ceil (((k + 1 : ℕ) : ℝ) / α)) * Real.exp (-(δ * y)) := by
            rw [mul_pow (a := δ) (b := y), ← mul_assoc, ← mul_assoc,
              inv_mul_cancel₀ (pow_ne_zero _ hδpos.ne'), one_mul]
          rw [hcancel, div_eq_mul_inv, ← Real.exp_neg]
          exact mul_le_mul_of_nonneg_right hyr (Real.exp_pos _).le
        have hcomp := hsub.comp (tendsto_rpow_atTop hα)
        refine hcomp.congr' ?_
        filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [Function.comp_apply]
        congr 1
        rw [← Real.rpow_mul hx.le, mul_div_cancel₀ _ hα.ne', Real.rpow_natCast]
      let K : ℝ := ((C : ℝ) + 2) * (1 + Real.log 2) * (2 : ℝ) ^ (k + 1)
      have hKlim : Filter.Tendsto
          (fun n : ℕ ↦ K * ((n : ℝ) ^ (k + 1) / Real.exp (δ * (n : ℝ) ^ α)))
          Filter.atTop (nhds 0) := by
        simpa using (hlim.comp tendsto_natCast_atTop_atTop).const_mul K
      refine squeeze_zero_norm' ?_ hKlim
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      rw [Real.norm_of_nonneg (by positivity)]
      have hnum : ((C : ℝ) * (n : ℝ) ^ k + 2) * (1 + (n : ℝ) * Real.log 2) ≤
          K * (n : ℝ) ^ (k + 1) := by
        have h1 : (C : ℝ) * (n : ℝ) ^ k + 2 ≤ ((C : ℝ) + 2) * (n : ℝ) ^ k := by
          have : (1 : ℝ) ≤ (n : ℝ) ^ k := one_le_pow₀ hn1
          nlinarith
        have h2 : 1 + (n : ℝ) * Real.log 2 ≤ (1 + Real.log 2) * (n : ℝ) := by
          have : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
          nlinarith
        have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ (k + 1) := one_le_pow₀ (by norm_num)
        have hprod : ((C : ℝ) * (n : ℝ) ^ k + 2) * (1 + (n : ℝ) * Real.log 2) ≤
            ((C : ℝ) + 2) * (1 + Real.log 2) * (n : ℝ) ^ (k + 1) := by
          calc ((C : ℝ) * (n : ℝ) ^ k + 2) * (1 + (n : ℝ) * Real.log 2)
              ≤ (((C : ℝ) + 2) * (n : ℝ) ^ k) * ((1 + Real.log 2) * (n : ℝ)) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
            _ = ((C : ℝ) + 2) * (1 + Real.log 2) * (n : ℝ) ^ (k + 1) := by
                rw [pow_succ]; ring
        have : ((C : ℝ) + 2) * (1 + Real.log 2) * (n : ℝ) ^ (k + 1) ≤ K * (n : ℝ) ^ (k + 1) := by
          dsimp only [K]
          have hnn : 0 ≤ ((C : ℝ) + 2) * (1 + Real.log 2) * (n : ℝ) ^ (k + 1) := by positivity
          nlinarith
        linarith
      have hden : (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) = Real.exp (δ * (n : ℝ) ^ α) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
        congr 1; dsimp only [δ]; ring
      rw [hden, ← mul_div_assoc]
      exact div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
    filter_upwards [Filter.eventually_ge_atTop N₀, Filter.eventually_ge_atTop 1,
      hgrow.eventually_gt_atTop 0,
      hratio.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))] with n hN₀ hn1 hpos hle1
    refine ⟨hN₀, hn1, ?_, ?_⟩
    · exact Real.one_lt_rpow (by norm_num) (by linarith)
    · exact (div_le_one (by positivity)).mp hle1
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp hdom
  refine ⟨ε, N₁, hεRange, fun n hn ↦ ?_⟩
  obtain ⟨hN₀, hn1, hgt1, hdomIneq⟩ := hN₁ n hn
  have hL3plusGe := hlow n hN₀
  have hL3plusPos : 0 < minMonotoneDepthThreeSize (f n) := by
    have : (1 : ℝ) < (minMonotoneDepthThreeSize (f n) : ℝ) := lt_of_lt_of_le hgt1 hL3plusGe
    exact_mod_cast (lt_trans (by norm_num : (0 : ℝ) < 1) this)
  have hL3pos : 0 < minDepthThreeSize (f n) :=
    (minDepthThreeSize_pos_iff (f n)).mpr
      ((minMonotoneDepthThreeSize_pos_iff (hmono n)).mp hL3plusPos)
  have hadmMono := admissible_monotoneCnfClass (hmono n) hL3plusPos
  have hadmCnf := admissible_cnfClass hL3pos
  obtain ⟨μ, hμEq⟩ := hadmMono.exists_hardest_dist
  refine ⟨μ, ?_, ?_⟩
  · have ⟨hdualLow, _⟩ := duality_cnf hL3pos
    obtain ⟨φ, hφValid, hφEq⟩ := hadmCnf.exists_valid_corrPerSize_eq_corrAtDist μ
    have hDge : ((minDepthThreeSize (f n) : ℝ))⁻¹ ≤ (cnfClass n).corrAtDist (f n) μ := by
      have hDpos := hadmCnf.maxOneSidedCorr_pos
      have hinv : ((minDepthThreeSize (f n) : ℝ))⁻¹ ≤ (cnfClass n).maxOneSidedCorr (f n) :=
        (inv_le_comm₀ hDpos (Nat.cast_pos.mpr hL3pos)).mp hdualLow
      exact hinv.trans (hadmCnf.maxOneSidedCorr_le_corrAtDist μ)
    rw [← hφEq, CircuitClass.corrPerSize_eq, cnfClass_eval, cnfClass_size] at hDge
    have hφPos : 0 < φ.length := by
      by_contra h0
      have hlen0 : φ.length = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [hlen0, Nat.cast_zero, div_zero] at hDge
      have : (0 : ℝ) < ((minDepthThreeSize (f n) : ℝ))⁻¹ :=
        inv_pos.mpr (Nat.cast_pos.mpr hL3pos)
      linarith
    have hφPosR : (0 : ℝ) < (φ.length : ℝ) := Nat.cast_pos.mpr hφPos
    have hprobGe : (φ.length : ℝ) / (minDepthThreeSize (f n) : ℝ) ≤
        μ.probEvent (fun x ↦ φ.eval x) := by
      have := (le_div_iff₀ hφPosR).mp hDge
      linarith [show ((minDepthThreeSize (f n) : ℝ))⁻¹ * (φ.length : ℝ) =
        (φ.length : ℝ) / (minDepthThreeSize (f n) : ℝ) by ring]
    have hlenLe : (φ.length : ℝ) ≤ (minDepthThreeSize (f n) : ℝ) := by
      have hprob1 : μ.probEvent (fun x ↦ φ.eval x) ≤ 1 := μ.probEvent_le_one _
      have hle1 : (φ.length : ℝ) / (minDepthThreeSize (f n) : ℝ) ≤ 1 := hprobGe.trans hprob1
      exact (div_le_one (Nat.cast_pos.mpr hL3pos)).mp hle1
    have hφGe1 : (1 : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast hφPos
    refine ⟨φ, hφValid.2, hlenLe.trans (hup n hN₀), ?_⟩
    have h1 : ε n ≤ 1 / (minDepthThreeSize (f n) : ℝ) := by
      dsimp only [ε]
      gcongr
      linarith [hup n hN₀]
    have h2 : 1 / (minDepthThreeSize (f n) : ℝ) ≤
      (φ.length : ℝ) / (minDepthThreeSize (f n) : ℝ) := by
      gcongr
    exact h1.trans (h2.trans hprobGe)
  · intro φ hφMono hφSub hφProb
    have ⟨_, hdualUp⟩ := duality_monotone_cnf (hmono n) hL3plusPos
    have hDpos := hadmMono.maxOneSidedCorr_pos
    have hDle : monotoneCnfCorr (f n) ≤
        (1 + (n : ℝ) * Real.log 2) / (minMonotoneDepthThreeSize (f n) : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hL3plusPos)]
      have hmul := mul_le_mul_of_nonneg_right hdualUp hDpos.le
      rw [mul_assoc, inv_mul_cancel₀ hDpos.ne', mul_one, mul_comm] at hmul
      exact hmul
    have hφValid : φ ∈ (monotoneCnfClass n).valid (f n) := ⟨hφMono, hφSub⟩
    have hcorrLe := hadmMono.corrPerSize_le_corrAtDist μ hφValid
    rw [hμEq, CircuitClass.corrPerSize_eq, monotoneCnfClass_eval, monotoneCnfClass_size] at hcorrLe
    have hφPos : 0 < φ.length := by
      by_contra h0
      have hlen0 : φ.length = 0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      have hnil : φ = [] := List.eq_nil_of_length_eq_zero hlen0
      obtain ⟨_, ⟨y, hy⟩⟩ := (minMonotoneDepthThreeSize_pos_iff (hmono n)).mp hL3plusPos
      exact Bool.noConfusion ((hφSub y (by simp [hnil])).symm.trans hy)
    have hφPosR : (0 : ℝ) < (φ.length : ℝ) := Nat.cast_pos.mpr hφPos
    have hprobLe : μ.probEvent (fun x ↦ φ.eval x) ≤
        (φ.length : ℝ) * ((1 + (n : ℝ) * Real.log 2) / (minMonotoneDepthThreeSize (f n) : ℝ)) := by
      have h1 : μ.probEvent (fun x ↦ φ.eval x) ≤ monotoneCnfCorr (f n) * (φ.length : ℝ) :=
        (div_le_iff₀ hφPosR).mp hcorrLe
      have h2 := mul_le_mul_of_nonneg_right hDle hφPosR.le
      linarith
    have hstep1 : ε n * (minMonotoneDepthThreeSize (f n) : ℝ) ≤
        (φ.length : ℝ) * (1 + (n : ℝ) * Real.log 2) := by
      have h := hφProb.trans hprobLe
      have hmul := mul_le_mul_of_nonneg_right h (Nat.cast_pos.mpr hL3plusPos).le
      have hne : (minMonotoneDepthThreeSize (f n) : ℝ) ≠ 0 :=
        (Nat.cast_pos.mpr hL3plusPos).ne'
      have hsimp : (φ.length : ℝ) *
          ((1 + (n : ℝ) * Real.log 2) / (minMonotoneDepthThreeSize (f n) : ℝ)) *
          (minMonotoneDepthThreeSize (f n) : ℝ) =
          (φ.length : ℝ) * (1 + (n : ℝ) * Real.log 2) := by field_simp
      linarith
    have hpowSplit : (2 : ℝ) ^ (c * (n : ℝ) ^ α) =
        (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) * (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      congr 1; ring
    have hdenPos : (0 : ℝ) < (C : ℝ) * (n : ℝ) ^ k + 2 := by positivity
    have hlogPos : (0 : ℝ) < 1 + (n : ℝ) * Real.log 2 := by positivity
    have hstep2 : (2 : ℝ) ^ (c * (n : ℝ) ^ α) ≤
        (φ.length : ℝ) * (((C : ℝ) * (n : ℝ) ^ k + 2) * (1 + (n : ℝ) * Real.log 2)) := by
      have hmul := mul_le_mul_of_nonneg_left hstep1 hdenPos.le
      have hcancel : ((C : ℝ) * (n : ℝ) ^ k + 2) * (ε n * (minMonotoneDepthThreeSize (f n) : ℝ)) =
          (minMonotoneDepthThreeSize (f n) : ℝ) := by
        dsimp only [ε]; field_simp
      linarith
    have hstep3 : (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) * (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) ≤
        (φ.length : ℝ) * (2 : ℝ) ^ ((c / 2) * (n : ℝ) ^ α) := by
      have := mul_le_mul_of_nonneg_left hdomIneq hφPosR.le
      linarith
    exact le_of_mul_le_mul_right hstep3 (by positivity)

/-! ### Unconditional separation via bipartite perfect matching (standard Lean axioms) -/

/-- Even side length `m = 2 ⌊√n / 2⌋` for an `m × m` bipartite graph embedded in `n` bits. -/
private def bpmDim (n : ℕ) : ℕ :=
  2 * (Nat.sqrt n / 2)

private theorem bpmDim_mul_le (n : ℕ) : bpmDim n * bpmDim n ≤ n := by
  have h1 : bpmDim n ≤ Nat.sqrt n := by dsimp only [bpmDim]; omega
  exact (Nat.mul_le_mul h1 h1).trans (Nat.sqrt_le n)

private theorem n_le_four_mul_sq_bpmDim {n : ℕ} (hn : 16 ≤ n) : n ≤ 4 * (bpmDim n) ^ 2 := by
  have hs4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have hlt : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
  have hbound : Nat.sqrt n + 1 ≤ 2 * bpmDim n := by dsimp only [bpmDim]; omega
  have hsq : (Nat.sqrt n + 1) * (Nat.sqrt n + 1) ≤ (2 * bpmDim n) * (2 * bpmDim n) :=
    Nat.mul_le_mul hbound hbound
  nlinarith

/-- Row-major coordinate index `(i, j) ↦ i * m + j` inside `Fin n`. -/
private def bpmIdx {n : ℕ} (i j : Fin (bpmDim n)) : Fin n :=
  ⟨i.val * bpmDim n + j.val, by
    have hmul := bpmDim_mul_le n
    have hlt : i.val * bpmDim n + j.val < bpmDim n * bpmDim n := by
      have hi1 : i.val + 1 ≤ bpmDim n := i.isLt
      have hj : j.val < bpmDim n := j.isLt
      nlinarith
    omega⟩

private theorem bpmIdx_val {n : ℕ} (i j : Fin (bpmDim n)) :
    (bpmIdx i j).val = i.val * bpmDim n + j.val :=
  rfl

private theorem bpmIdx_injective {n : ℕ} {i₁ j₁ i₂ j₂ : Fin (bpmDim n)}
    (h : bpmIdx i₁ j₁ = bpmIdx i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hv : i₁.val * bpmDim n + j₁.val = i₂.val * bpmDim n + j₂.val := congrArg Fin.val h
  have hi : i₁.val = i₂.val := by nlinarith [i₁.isLt, j₁.isLt, i₂.isLt, j₂.isLt]
  exact ⟨Fin.ext hi, Fin.ext (by nlinarith)⟩

/-- Monotone Boolean function on `n` bits testing whether the embedded `m × m` bipartite graph
(`m = bpmDim n`) contains a perfect matching. -/
private noncomputable def bpmFunc (n : ℕ) : BooleanFunction n := fun x ↦ by
  classical
  exact decide (∃ π : Equiv.Perm (Fin (bpmDim n)), ∀ i, x (bpmIdx i (π i)) = true)

private theorem bpmFunc_eq_true_iff {n : ℕ} (x : BitString n) :
    bpmFunc n x = true ↔ ∃ π : Equiv.Perm (Fin (bpmDim n)), ∀ i, x (bpmIdx i (π i)) = true := by
  classical
  simp [bpmFunc]

private theorem monotone_bpmFunc (n : ℕ) : Monotone (bpmFunc n) := by
  intro x y hxy
  cases hx : bpmFunc n x
  · exact Bool.false_le _
  · obtain ⟨π, hπ⟩ := (bpmFunc_eq_true_iff x).mp hx
    rw [(bpmFunc_eq_true_iff y).mpr ⟨π, fun i ↦ le_antisymm (Bool.le_true _) (hπ i ▸ hxy _)⟩]

/-- Permutation matrix embedded as an `n`-bit string (padding bits outside `m × m` are `false`). -/
private def permMat {n : ℕ} (π : Equiv.Perm (Fin (bpmDim n))) : BitString n := fun k ↦
  if hk : k.val < bpmDim n * bpmDim n then
    have hmpos : 0 < bpmDim n := by
      by_contra h0
      have hm0 : bpmDim n = 0 := by omega
      rw [hm0] at hk
      omega
    decide (π ⟨k.val / bpmDim n, Nat.div_lt_of_lt_mul hk⟩ =
      ⟨k.val % bpmDim n, Nat.mod_lt _ hmpos⟩)
  else false

private theorem permMat_bpmIdx {n : ℕ} (π : Equiv.Perm (Fin (bpmDim n)))
    (i j : Fin (bpmDim n)) : permMat π (bpmIdx i j) = decide (π i = j) := by
  have hmpos : 0 < bpmDim n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : (bpmIdx i j).val < bpmDim n * bpmDim n := by
    have hi1 : i.val + 1 ≤ bpmDim n := i.isLt
    have hj : j.val < bpmDim n := j.isLt
    dsimp only [bpmIdx]
    nlinarith
  have hdiv : (bpmIdx i j).val / bpmDim n = i.val := by
    rw [bpmIdx_val, Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (bpmIdx i j).val % bpmDim n = j.val := by
    rw [bpmIdx_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [permMat, hlt, ↓reduceDIte]
  congr 1
  exact propext ⟨fun h ↦ by
    have := congrArg Fin.val h
    have hi' : (⟨(bpmIdx i j).val / bpmDim n, Nat.div_lt_of_lt_mul hlt⟩ : Fin (bpmDim n)) = i :=
      Fin.ext hdiv
    rw [hi'] at this
    exact Fin.ext (this.trans hmod), fun h ↦ by
    have hi' : (⟨(bpmIdx i j).val / bpmDim n, Nat.div_lt_of_lt_mul hlt⟩ : Fin (bpmDim n)) = i :=
      Fin.ext hdiv
    have hj' : (⟨(bpmIdx i j).val % bpmDim n, Nat.mod_lt _ hmpos⟩ : Fin (bpmDim n)) = j :=
      Fin.ext hmod
    rw [hi', hj', h]⟩

private theorem permMat_of_ge {n : ℕ} (π : Equiv.Perm (Fin (bpmDim n))) {k : Fin n}
    (hk : bpmDim n * bpmDim n ≤ k.val) : permMat π k = false := by
  simp [permMat, Nat.not_lt.mpr hk]

private theorem permMat_injective {n : ℕ} : Function.Injective (permMat (n := n)) := by
  intro π₁ π₂ heq
  ext i
  have h := congrFun heq (bpmIdx i (π₁ i))
  simp only [permMat_bpmIdx, decide_true] at h
  exact congrArg Fin.val (of_decide_eq_true h.symm).symm

private theorem bpmFunc_permMat {n : ℕ} (π : Equiv.Perm (Fin (bpmDim n))) :
    bpmFunc n (permMat π) = true :=
  (bpmFunc_eq_true_iff _).mpr ⟨π, fun i ↦ by simp [permMat_bpmIdx]⟩

/-- Uniform distribution over the `m!` embedded permutation matrices inside `ones (bpmFunc n)`. -/
private noncomputable def permMatDist (n : ℕ) : DistOn (ones (bpmFunc n)) := by
  classical
  let S : Finset (BitString n) := univ.image (permMat (n := n))
  have hSsub : S ⊆ ones (bpmFunc n) := by
    intro x hx
    obtain ⟨π, _, rfl⟩ := mem_image.mp hx
    exact mem_ones.mpr (bpmFunc_permMat π)
  have hSne : S.Nonempty := ⟨permMat 1, mem_image_of_mem _ (mem_univ _)⟩
  exact {
    prob := fun x ↦ if x ∈ S then (1 : ℝ) / (#S : ℝ) else 0
    nonneg := fun x ↦ by split_ifs <;> positivity
    zero_of_notMem := fun x hx ↦ by
      have hxS : x ∉ S := fun h ↦ hx (hSsub h)
      simp [hxS]
    sum_eq_one := by
      have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
      calc ∑ x ∈ ones (bpmFunc n), (if x ∈ S then (1 : ℝ) / (#S : ℝ) else 0)
          = ∑ x ∈ S, (1 : ℝ) / (#S : ℝ) := by
            rw [← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr hSsub]
        _ = (#S : ℝ) * (1 / (#S : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ = 1 := by field_simp
  }

private theorem probEvent_permMatDist (n : ℕ) (p : BooleanFunction n) :
    (permMatDist n).probEvent p =
      (#(univ.filter fun π : Equiv.Perm (Fin (bpmDim n)) ↦ p (permMat π) = true) : ℝ) /
        (Fintype.card (Equiv.Perm (Fin (bpmDim n))) : ℝ) := by
  classical
  set S : Finset (BitString n) := univ.image (permMat (n := n))
  have hSsub : S ⊆ ones (bpmFunc n) := by
    intro x hx
    obtain ⟨π, _, rfl⟩ := mem_image.mp hx
    exact mem_ones.mpr (bpmFunc_permMat π)
  have hScard : #S = Fintype.card (Equiv.Perm (Fin (bpmDim n))) := by
    rw [card_image_of_injective _ permMat_injective, card_univ]
  rw [DistOn.probEvent_eq_sum_filter]
  have h1 : ∑ x ∈ (ones (bpmFunc n)).filter (fun x ↦ p x = true), (permMatDist n).prob x =
      ∑ _x ∈ S.filter (fun x ↦ p x = true), (1 : ℝ) / (#S : ℝ) := by
    have hsplit : ∑ x ∈ (ones (bpmFunc n)).filter (fun x ↦ p x = true),
        (if x ∈ S then (1 : ℝ) / (#S : ℝ) else 0) =
        ∑ _x ∈ ((ones (bpmFunc n)).filter fun x ↦ p x = true).filter (fun x ↦ x ∈ S),
          (1 : ℝ) / (#S : ℝ) := (sum_filter _ _).symm
    have hset : ((ones (bpmFunc n)).filter fun x ↦ p x = true).filter (fun x ↦ x ∈ S) =
        S.filter fun x ↦ p x = true := by
      ext x
      simp only [mem_filter]
      exact ⟨fun ⟨⟨_, hp⟩, hxS⟩ ↦ ⟨hxS, hp⟩, fun ⟨hxS, hp⟩ ↦ ⟨⟨hSsub hxS, hp⟩, hxS⟩⟩
    dsimp only [permMatDist]
    rw [hsplit, hset]
  have hbi : #(S.filter fun x ↦ p x = true) =
      #(univ.filter fun π : Equiv.Perm (Fin (bpmDim n)) ↦ p (permMat π) = true) := by
    refine (card_nbij (permMat (n := n)) ?_ ?_ ?_).symm
    · intro π hπ
      exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _), (mem_filter.mp hπ).2⟩
    · intro _ _ _ _ h
      exact permMat_injective h
    · intro x hx
      obtain ⟨hxS, hpx⟩ := mem_filter.mp hx
      obtain ⟨π, _, rfl⟩ := mem_image.mp hxS
      exact ⟨π, mem_filter.mpr ⟨mem_univ _, hpx⟩, rfl⟩
  rw [h1, sum_const, nsmul_eq_mul, hbi, hScard]
  ring

private theorem length_flatMap_le {α β : Type*} (L : List α) (f : α → List β) (B : ℕ)
    (hB : ∀ a ∈ L, (f a).length ≤ B) : (L.flatMap f).length ≤ L.length * B := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have h1 := hB a List.mem_cons_self
    have h2 := ih fun b hb ↦ hB b (List.mem_cons_of_mem _ hb)
    nlinarith

/-- Nonmonotone CNF of size `≤ 2 n²` asserting that every row has at least one `1` and every column
has at most one `1` (hence accepting every permutation matrix and only perfect-matching graphs). -/
private def bpmNonMonoCNF (n : ℕ) : CNF (Fin n) :=
  let m := bpmDim n
  let rowHasOne : CNF (Fin n) :=
    (List.finRange m).map fun i ↦ (List.finRange m).map fun j ↦ (bpmIdx i j, true)
  let colAtMostOne : CNF (Fin n) :=
    (List.finRange m).flatMap fun j ↦
      (List.finRange m).flatMap fun i₁ ↦
        ((List.finRange m).filter fun i₂ ↦ decide (i₁ ≠ i₂)).map fun i₂ ↦
          [(bpmIdx i₁ j, false), (bpmIdx i₂ j, false)]
  rowHasOne ++ colAtMostOne

private theorem bpmNonMonoCNF_length_le {n : ℕ} (hn : 16 ≤ n) :
    (bpmNonMonoCNF n).length ≤ 2 * n ^ 2 := by
  set m := bpmDim n
  have hm2 : m * m ≤ n := bpmDim_mul_le n
  have hmn : m ≤ n := by
    have : m ≤ Nat.sqrt n := by dsimp only [m, bpmDim]; omega
    exact this.trans (Nat.sqrt_le_self n)
  have hcol : ((List.finRange m).flatMap fun j ↦
      (List.finRange m).flatMap fun i₁ ↦
        ((List.finRange m).filter fun i₂ ↦ decide (i₁ ≠ i₂)).map fun i₂ ↦
          [(bpmIdx i₁ j, false), (bpmIdx i₂ j, false)]).length ≤ m * (m * m) := by
    refine (length_flatMap_le _ _ (m * m) fun j _ ↦ ?_).trans_eq (by simp)
    refine (length_flatMap_le _ _ m fun i₁ _ ↦ ?_).trans_eq (by simp)
    rw [List.length_map]
    exact (List.length_filter_le _ _).trans_eq (List.length_finRange)
  have htot : (bpmNonMonoCNF n).length ≤ m + m * (m * m) := by
    dsimp only [bpmNonMonoCNF]
    rw [List.length_append, List.length_map, List.length_finRange]
    exact Nat.add_le_add_left hcol m
  have hm3 : m * (m * m) ≤ n * n := Nat.mul_le_mul hmn hm2
  nlinarith

private theorem bpmNonMonoCNF_oneSidedSub (n : ℕ) :
    OneSidedSub (fun x ↦ (bpmNonMonoCNF n).eval x) (bpmFunc n) := by
  classical
  intro x hx
  rw [CNF.eval_eq_true_iff] at hx
  rw [bpmFunc_eq_true_iff]
  have hrow : ∀ i : Fin (bpmDim n), ∃ j : Fin (bpmDim n), x (bpmIdx i j) = true := by
    intro i
    have hc : ((List.finRange (bpmDim n)).map fun j ↦ (bpmIdx i j, true)) ∈ bpmNonMonoCNF n :=
      List.mem_append_left _ (List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩)
    obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp (hx _ hc)
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
    exact ⟨j, hlx⟩
  let f : Fin (bpmDim n) → Fin (bpmDim n) := fun i ↦ (hrow i).choose
  have hfTrue : ∀ i, x (bpmIdx i (f i)) = true := fun i ↦ (hrow i).choose_spec
  have hfInj : Function.Injective f := by
    intro i₁ i₂ heq
    by_contra hne
    set j := f i₁
    have hc : [(bpmIdx i₁ j, false), (bpmIdx i₂ j, false)] ∈ bpmNonMonoCNF n := by
      refine List.mem_append_right _ ?_
      refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
      refine List.mem_flatMap.mpr ⟨i₁, List.mem_finRange i₁, ?_⟩
      refine List.mem_map.mpr ⟨i₂, List.mem_filter.mpr ⟨List.mem_finRange i₂,
        decide_eq_true hne⟩, rfl⟩
    obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp (hx _ hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl
    · exact Bool.false_ne_true (hlx.symm.trans (hfTrue i₁))
    · exact Bool.false_ne_true (hlx.symm.trans (heq ▸ hfTrue i₂))
  let π : Equiv.Perm (Fin (bpmDim n)) :=
    Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfInj)
  exact ⟨π, fun i ↦ hfTrue i⟩

private theorem bpmNonMonoCNF_eval_permMat {n : ℕ} (π : Equiv.Perm (Fin (bpmDim n))) :
    (bpmNonMonoCNF n).eval (permMat π) = true := by
  rw [CNF.eval_eq_true_iff]
  intro c hc
  dsimp only [bpmNonMonoCNF] at hc
  rcases List.mem_append.mp hc with hrow | hcol
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hrow
    refine (Clause.eval_eq_true_iff _ _).mpr
      ⟨(bpmIdx i (π i), true), List.mem_map.mpr ⟨π i, List.mem_finRange _, rfl⟩, ?_⟩
    simp [permMat_bpmIdx]
  · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hcol
    obtain ⟨i₁, _, hi₁⟩ := List.mem_flatMap.mp hj
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_map.mp hi₁
    have hne : i₁ ≠ i₂ := of_decide_eq_true (List.mem_filter.mp hi₂).2
    by_cases h1 : π i₁ = j
    · have h2 : π i₂ ≠ j := fun h ↦ hne (π.injective (h1.trans h.symm))
      refine (Clause.eval_eq_true_iff _ _).mpr
        ⟨(bpmIdx i₂ j, false), List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp [permMat_bpmIdx, h2]
    · refine (Clause.eval_eq_true_iff _ _).mpr
        ⟨(bpmIdx i₁ j, false), List.mem_cons_self, ?_⟩
      simp [permMat_bpmIdx, h1]

/-- For every `i, j : Fin m`, exactly `1 / m` of all permutations map `i` to `j`. -/
private theorem mul_card_perm_apply_eq (m : ℕ) (i j : Fin m) :
    m * #(univ.filter fun π : Equiv.Perm (Fin m) ↦ π i = j) =
      Fintype.card (Equiv.Perm (Fin m)) := by
  classical
  have heq : ∀ j' : Fin m,
      #(univ.filter fun π : Equiv.Perm (Fin m) ↦ π i = j') =
        #(univ.filter fun π : Equiv.Perm (Fin m) ↦ π i = j) := by
    intro j'
    refine card_nbij (fun π ↦ Equiv.swap j' j * π) ?_ ?_ ?_
    · intro π hπ
      have h1 : π i = j' := (mem_filter.mp hπ).2
      exact mem_filter.mpr ⟨mem_univ _, by simp [Equiv.Perm.mul_apply, h1]⟩
    · intro π₁ _ π₂ _ h
      exact mul_left_cancel h
    · intro σ hσ
      have h1 : σ i = j := (mem_filter.mp hσ).2
      refine ⟨Equiv.swap j' j * σ,
        mem_filter.mpr ⟨mem_univ _, by simp [Equiv.Perm.mul_apply, h1]⟩, ?_⟩
      dsimp only
      rw [← mul_assoc, Equiv.swap_mul_self, one_mul]
  have hpart : (univ : Finset (Equiv.Perm (Fin m))) =
      (univ : Finset (Fin m)).biUnion fun j' ↦
        univ.filter fun π : Equiv.Perm (Fin m) ↦ π i = j' := by
    ext π
    simp
  have hdisj : ((univ : Finset (Fin m)) : Set (Fin m)).PairwiseDisjoint fun j' ↦
      univ.filter fun π : Equiv.Perm (Fin m) ↦ π i = j' := by
    intro j₁ _ j₂ _ hne
    rw [Function.onFun, disjoint_left]
    intro π h1 h2
    exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have htot := congrArg Finset.card hpart
  rw [card_univ, card_biUnion hdisj] at htot
  rw [sum_congr rfl fun j' _ ↦ heq j', sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at htot
  exact htot.symm

/-- Elementary binomial ratio bound: `C(m - d, r - d) / C(m, r) ≤ (r / m)^d` for `d ≤ r ≤ m`. -/
private theorem choose_sub_div_choose_le (m r d : ℕ) (hdr : d ≤ r) (hrm : r ≤ m) (hm : 0 < m) :
    ((m - d).choose (r - d) : ℝ) / (m.choose r : ℝ) ≤ ((r : ℝ) / (m : ℝ)) ^ d := by
  induction d with
  | zero =>
    have hcpos : (m.choose r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hrm).ne'
    simp [div_self hcpos]
  | succ d ih =>
    have hdr' : d ≤ r := by omega
    have hstep := ih hdr'
    set a := m - d - 1
    set b := r - d - 1
    have ha : a + 1 = m - d := by omega
    have hb : b + 1 = r - d := by omega
    have hsub1 : m - (d + 1) = a := by omega
    have hsub2 : r - (d + 1) = b := by omega
    have hident : (m - d) * a.choose b = (m - d).choose (r - d) * (r - d) := by
      have h1 := Nat.choose_succ_succ a b
      have h2 := Nat.choose_succ_right_eq a b
      have hba : b ≤ a := by omega
      have h3 : (a + 1).choose (b + 1) * (b + 1) = a.choose b * (a + 1) := by
        calc (a + 1).choose (b + 1) * (b + 1)
            = a.choose b * (b + 1) + a.choose (b + 1) * (b + 1) := by rw [h1, add_mul]
          _ = a.choose b * (b + 1) + a.choose b * (a - b) := by rw [h2]
          _ = a.choose b * (b + 1 + (a - b)) := by rw [← mul_add]
          _ = a.choose b * (a + 1) := by congr 1; omega
      rw [ha, hb] at h3
      linarith
    have hmdPos : (0 : ℝ) < ((m - d : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hchPos : (0 : ℝ) < ((m - d).choose (r - d) : ℝ) :=
      Nat.cast_pos.mpr (Nat.choose_pos (by omega))
    have hmPos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hratio : (a.choose b : ℝ) / ((m - d).choose (r - d) : ℝ) =
        ((r - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ) := by
      rw [div_eq_div_iff hchPos.ne' hmdPos.ne']
      have hR : ((m - d : ℕ) : ℝ) * (a.choose b : ℝ) =
          ((m - d).choose (r - d) : ℝ) * ((r - d : ℕ) : ℝ) := by exact_mod_cast hident
      linarith
    have hfrac : ((r - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ) ≤ (r : ℝ) / (m : ℝ) := by
      rw [div_le_div_iff₀ hmdPos hmPos]
      have hnat : (r - d) * m ≤ r * (m - d) := by
        zify [hdr', (show d ≤ m by omega)]
        nlinarith
      exact_mod_cast hnat
    rw [hsub1, hsub2, pow_succ]
    calc (a.choose b : ℝ) / (m.choose r : ℝ)
        = ((m - d).choose (r - d) : ℝ) / (m.choose r : ℝ) *
            ((a.choose b : ℝ) / ((m - d).choose (r - d) : ℝ)) := by field_simp
      _ = ((m - d).choose (r - d) : ℝ) / (m.choose r : ℝ) *
            (((r - d : ℕ) : ℝ) / ((m - d : ℕ) : ℝ)) := by rw [hratio]
      _ ≤ ((r : ℝ) / (m : ℝ)) ^ d * ((r : ℝ) / (m : ℝ)) :=
          mul_le_mul hstep hfrac (by positivity) (by positivity)

/-- Number of `r`-subsets of a finite set containing a given subset `A`. -/
private theorem card_powersetCard_superset {α : Type*} [Fintype α] [DecidableEq α]
    (A : Finset α) (r : ℕ) :
    #((powersetCard r (univ : Finset α)).filter fun S ↦ A ⊆ S) =
      if #A ≤ r then (Fintype.card α - #A).choose (r - #A) else 0 := by
  split_ifs with hle
  · have hbi : #((powersetCard r (univ : Finset α)).filter fun S ↦ A ⊆ S) =
        #(powersetCard (r - #A) (univ \ A)) := by
      refine card_nbij (fun S ↦ S \ A) ?_ ?_ ?_
      · intro S hS
        obtain ⟨hSp, hAS⟩ := mem_filter.mp hS
        obtain ⟨_, hSc⟩ := mem_powersetCard.mp hSp
        refine mem_powersetCard.mpr ⟨fun x hx ↦ mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩, ?_⟩
        rw [card_sdiff, inter_eq_left.mpr hAS, hSc]
      · intro S₁ h1 S₂ h2 heq
        dsimp only at heq
        have hA1 := (mem_filter.mp h1).2
        have hA2 := (mem_filter.mp h2).2
        rw [← sdiff_union_of_subset hA1, ← sdiff_union_of_subset hA2, heq]
      · intro T hT
        obtain ⟨hTsub, hTc⟩ := mem_powersetCard.mp hT
        have hdisj : Disjoint T A :=
          disjoint_left.mpr fun x hxT hxA ↦ (mem_sdiff.mp (hTsub hxT)).2 hxA
        refine ⟨T ∪ A, mem_filter.mpr
          ⟨mem_powersetCard.mpr ⟨subset_univ _, ?_⟩, subset_union_right⟩, ?_⟩
        · rw [card_union_of_disjoint hdisj, hTc]; omega
        · ext x
          simp only [mem_sdiff, mem_union]
          exact ⟨fun ⟨hx, hnotA⟩ ↦ hx.resolve_right hnotA,
            fun hxT ↦ ⟨Or.inl hxT, fun hxA ↦ disjoint_left.mp hdisj hxT hxA⟩⟩
    rw [hbi, card_powersetCard, card_sdiff, inter_univ, card_univ]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro S hS hAS
    have hSc := (mem_powersetCard.mp hS).2
    have := card_le_card hAS
    omega

/-- Hall-violating bipartite graph on `m × m`: all edges present except `S × U`, and all padding
bits set to `true`. -/
private def hallGraph {n : ℕ} (S U : Finset (Fin (bpmDim n))) : BitString n := fun k ↦
  if hk : k.val < bpmDim n * bpmDim n then
    have hmpos : 0 < bpmDim n := by
      by_contra h0
      have hm0 : bpmDim n = 0 := by omega
      rw [hm0] at hk
      omega
    !decide (⟨k.val / bpmDim n, Nat.div_lt_of_lt_mul hk⟩ ∈ S ∧
      ⟨k.val % bpmDim n, Nat.mod_lt _ hmpos⟩ ∈ U)
  else true

private theorem hallGraph_bpmIdx {n : ℕ} (S U : Finset (Fin (bpmDim n)))
    (i j : Fin (bpmDim n)) : hallGraph S U (bpmIdx i j) = !decide (i ∈ S ∧ j ∈ U) := by
  have hmpos : 0 < bpmDim n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  have hlt : (bpmIdx i j).val < bpmDim n * bpmDim n := by
    have hi1 : i.val + 1 ≤ bpmDim n := i.isLt
    have hj : j.val < bpmDim n := j.isLt
    dsimp only [bpmIdx]
    nlinarith
  have hdiv : (bpmIdx i j).val / bpmDim n = i.val := by
    rw [bpmIdx_val, Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt j.isLt, add_zero]
  have hmod : (bpmIdx i j).val % bpmDim n = j.val := by
    rw [bpmIdx_val, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
  simp only [hallGraph, hlt, ↓reduceDIte]
  have hi' : (⟨(bpmIdx i j).val / bpmDim n, Nat.div_lt_of_lt_mul hlt⟩ : Fin (bpmDim n)) = i :=
    Fin.ext hdiv
  have hj' : (⟨(bpmIdx i j).val % bpmDim n, Nat.mod_lt _ hmpos⟩ : Fin (bpmDim n)) = j :=
    Fin.ext hmod
  rw [hi', hj']

private theorem hallGraph_of_ge {n : ℕ} (S U : Finset (Fin (bpmDim n))) {k : Fin n}
    (hk : bpmDim n * bpmDim n ≤ k.val) : hallGraph S U k = true := by
  simp [hallGraph, Nat.not_lt.mpr hk]

private theorem bpmFunc_hallGraph_eq_false {n : ℕ} {S U : Finset (Fin (bpmDim n))}
    (hSU : bpmDim n < #S + #U) : bpmFunc n (hallGraph S U) = false := by
  rw [← Bool.not_eq_true, bpmFunc_eq_true_iff]
  rintro ⟨π, hπ⟩
  have hsub : S.image π ⊆ univ \ U := by
    intro j hj
    obtain ⟨i, hiS, rfl⟩ := mem_image.mp hj
    have h1 := hπ i
    rw [hallGraph_bpmIdx] at h1
    refine mem_sdiff.mpr ⟨mem_univ _, fun hpiU ↦ ?_⟩
    simp [hiS, hpiU] at h1
  have hcard := card_le_card hsub
  have hUle : #U ≤ bpmDim n := (card_le_univ U).trans_eq (Fintype.card_fin _)
  rw [card_image_of_injective _ π.injective, card_sdiff, inter_univ, card_univ,
    Fintype.card_fin] at hcard
  omega

/-- Every monotone CNF `φ ≤ bpmFunc n` with acceptance probability `≥ 1/2` on permutation matrices
requires size at least `2^{(1/3) n^{1/4}}` for all `n ≥ 16`. -/
private theorem monotone_cnf_bpm_size_lower {n : ℕ} (hn : 16 ≤ n) {φ : CNF (Fin n)}
    (hmono : IsMonotoneCNF φ) (hsub : OneSidedSub (fun x ↦ φ.eval x) (bpmFunc n))
    (hprob : (1 : ℝ) / 2 ≤ (permMatDist n).probEvent (fun x ↦ φ.eval x)) :
    (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (φ.length : ℝ) := by
  classical
  set t : ℕ := Nat.sqrt n / 2
  set m : ℕ := bpmDim n
  have hs4 : 4 ≤ Nat.sqrt n := Nat.le_sqrt.mpr (by omega)
  have ht2 : 2 ≤ t := by dsimp only [t]; omega
  have hmEq : m = 2 * t := rfl
  have hm4 : 4 ≤ m := by omega
  have hmPos : 0 < m := by omega
  have hpermPos : (0 : ℝ) < (Fintype.card (Equiv.Perm (Fin m)) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  -- Associate to each clause `c ∈ φ` its matrix edge set `E c` and projections `A c, B c`.
  let E (c : Clause (Fin n)) : Finset (Fin m × Fin m) :=
    univ.filter fun p ↦ (bpmIdx p.1 p.2, true) ∈ c
  let A (c : Clause (Fin n)) : Finset (Fin m) := (E c).image Prod.fst
  let B (c : Clause (Fin n)) : Finset (Fin m) := (E c).image Prod.snd
  -- Step 1: Every clause `c ∈ φ` must have `#(E c) ≥ m / 2`, hence `n ≤ (#(A c) + #(B c))^4`.
  have hABlarge : ∀ c ∈ φ, n ≤ (#(A c) + #(B c)) ^ 4 := by
    intro c hc
    have hsatSub : (univ.filter fun π : Equiv.Perm (Fin m) ↦ φ.eval (permMat π) = true) ⊆
        (E c).biUnion fun p ↦ univ.filter fun π : Equiv.Perm (Fin m) ↦ π p.1 = p.2 := by
      intro π hπ
      have hφπ : φ.eval (permMat π) = true := (mem_filter.mp hπ).2
      have hcπ : c.eval (permMat π) = true := (CNF.eval_eq_true_iff _ φ).mp hφπ c hc
      obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff _ c).mp hcπ
      have hlpos : l.2 = true := isMonotoneClause_iff.mp (isMonotoneCNF_iff.mp hmono c hc) l hl
      rw [hlpos] at hlx
      have hlt : l.1.val < m * m := by
        by_contra hge
        exact Bool.false_ne_true ((permMat_of_ge π (not_lt.mp hge)).symm.trans hlx)
      let i : Fin m := ⟨l.1.val / m, Nat.div_lt_of_lt_mul hlt⟩
      let j : Fin m := ⟨l.1.val % m, Nat.mod_lt _ hmPos⟩
      have hidx : bpmIdx i j = l.1 := Fin.ext (by
        rw [bpmIdx_val, Nat.mul_comm]; exact Nat.div_add_mod l.1.val m)
      have hlEq : (bpmIdx i j, true) = l := Prod.ext hidx hlpos.symm
      have hmemE : (i, j) ∈ E c := mem_filter.mpr ⟨mem_univ _, hlEq ▸ hl⟩
      rw [← hidx, permMat_bpmIdx] at hlx
      exact mem_biUnion.mpr ⟨(i, j), hmemE, mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hlx⟩⟩
    have hcardLe : #(univ.filter fun π : Equiv.Perm (Fin m) ↦ φ.eval (permMat π) = true) ≤
        ∑ p ∈ E c, #(univ.filter fun π : Equiv.Perm (Fin m) ↦ π p.1 = p.2) :=
      (card_le_card hsatSub).trans card_biUnion_le
    have hmulLe : m * #(univ.filter fun π : Equiv.Perm (Fin m) ↦ φ.eval (permMat π) = true) ≤
        #(E c) * Fintype.card (Equiv.Perm (Fin m)) := by
      calc m * #(univ.filter fun π : Equiv.Perm (Fin m) ↦ φ.eval (permMat π) = true)
          ≤ m * ∑ p ∈ E c, #(univ.filter fun π : Equiv.Perm (Fin m) ↦ π p.1 = p.2) :=
            Nat.mul_le_mul_left m hcardLe
        _ = ∑ p ∈ E c, (m * #(univ.filter fun π : Equiv.Perm (Fin m) ↦ π p.1 = p.2)) :=
            mul_sum _ _ _
        _ = ∑ _p ∈ E c, Fintype.card (Equiv.Perm (Fin m)) :=
            sum_congr rfl fun p _ ↦ mul_card_perm_apply_eq m p.1 p.2
        _ = #(E c) * Fintype.card (Equiv.Perm (Fin m)) := by rw [sum_const, smul_eq_mul]
    rw [probEvent_permMatDist] at hprob
    have hmulR : (m : ℝ) * (#(univ.filter fun π : Equiv.Perm (Fin m) ↦
        φ.eval (permMat π) = true) : ℝ) ≤
        (#(E c) : ℝ) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by exact_mod_cast hmulLe
    have hhalf : (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤
        2 * (#(univ.filter fun π : Equiv.Perm (Fin m) ↦ φ.eval (permMat π) = true) : ℝ) := by
      have := (le_div_iff₀ hpermPos).mp hprob
      linarith
    have hmLe2E : m ≤ 2 * #(E c) := by
      have h1 : (m : ℝ) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) ≤
          (2 * (#(E c) : ℝ)) * (Fintype.card (Equiv.Perm (Fin m)) : ℝ) := by nlinarith
      have h2 : (m : ℝ) ≤ 2 * (#(E c) : ℝ) := le_of_mul_le_mul_right h1 hpermPos
      exact_mod_cast h2
    have hEsub : E c ⊆ A c ×ˢ B c := fun p hp ↦
      mem_product.mpr ⟨mem_image_of_mem Prod.fst hp, mem_image_of_mem Prod.snd hp⟩
    have hEleAB : #(E c) ≤ #(A c) * #(B c) := (card_le_card hEsub).trans_eq (card_product _ _)
    have h2m : 2 * m ≤ (#(A c) + #(B c)) ^ 2 := by
      have h4 : 4 * (#(A c) * #(B c)) ≤ (#(A c) + #(B c)) ^ 2 := by
        zify; nlinarith [sq_nonneg ((#(A c) : ℤ) - (#(B c) : ℤ))]
      omega
    have hnLe : n ≤ 4 * m ^ 2 := n_le_four_mul_sq_bpmDim hn
    have hsq : (2 * m) ^ 2 ≤ ((#(A c) + #(B c)) ^ 2) ^ 2 := Nat.pow_le_pow_left h2m 2
    nlinarith
  -- Step 2: Every Hall-violating pair `(S, U)` with `#S = t + 1, #U = t` contains `A c × B c` for
  -- some `c ∈ φ`.
  let allPairs : Finset (Finset (Fin m) × Finset (Fin m)) :=
    powersetCard (t + 1) (univ : Finset (Fin m)) ×ˢ powersetCard t (univ : Finset (Fin m))
  let covered (c : Clause (Fin n)) : Finset (Finset (Fin m) × Finset (Fin m)) :=
    allPairs.filter fun p ↦ A c ⊆ p.1 ∧ B c ⊆ p.2
  have hcover : allPairs ⊆ φ.toFinset.biUnion covered := by
    intro ⟨S, U⟩ hSU
    obtain ⟨hSp, hUp⟩ := mem_product.mp hSU
    have hSc : #S = t + 1 := (mem_powersetCard.mp hSp).2
    have hUc : #U = t := (mem_powersetCard.mp hUp).2
    have hbpmF : bpmFunc n (hallGraph S U) = false := bpmFunc_hallGraph_eq_false (by omega)
    have hφF : φ.eval (hallGraph S U) = false := by
      by_contra htrue
      exact Bool.noConfusion ((hsub _ (Bool.eq_true_of_not_eq_false htrue)).symm.trans hbpmF)
    have hex : ∃ c ∈ φ, c.eval (hallGraph S U) = false := by
      by_contra hall
      push Not at hall
      have htrue : φ.eval (hallGraph S U) = true :=
        (CNF.eval_eq_true_iff _ φ).mpr fun c hc ↦ Bool.eq_true_of_not_eq_false (hall c hc)
      exact Bool.noConfusion (htrue.symm.trans hφF)
    obtain ⟨c, hc, hcf⟩ := hex
    refine mem_biUnion.mpr ⟨c, List.mem_toFinset.mpr hc, mem_filter.mpr ⟨hSU, ?_, ?_⟩⟩
    · intro i hi
      obtain ⟨⟨i', j⟩, hpE, rfl⟩ := mem_image.mp hi
      have hlMem : (bpmIdx i' j, true) ∈ c := (mem_filter.mp hpE).2
      have hval : hallGraph S U (bpmIdx i' j) = false := by
        by_contra htrue
        exact Bool.noConfusion (hcf.symm.trans ((Clause.eval_eq_true_iff _ c).mpr
          ⟨(bpmIdx i' j, true), hlMem, Bool.eq_true_of_not_eq_false htrue⟩))
      rw [hallGraph_bpmIdx] at hval
      have hmem : i' ∈ S ∧ j ∈ U := by simpa using hval
      exact hmem.1
    · intro j hj
      obtain ⟨⟨i, j'⟩, hpE, rfl⟩ := mem_image.mp hj
      have hlMem : (bpmIdx i j', true) ∈ c := (mem_filter.mp hpE).2
      have hval : hallGraph S U (bpmIdx i j') = false := by
        by_contra htrue
        exact Bool.noConfusion (hcf.symm.trans ((Clause.eval_eq_true_iff _ c).mpr
          ⟨(bpmIdx i j', true), hlMem, Bool.eq_true_of_not_eq_false htrue⟩))
      rw [hallGraph_bpmIdx] at hval
      have hmem : i ∈ S ∧ j' ∈ U := by simpa using hval
      exact hmem.2
  -- Step 3: Bound `#(covered c) / #allPairs ≤ (3 / 4) ^ (n ^ (1 / 4))` for each `c ∈ φ`.
  have hAllCard : #allPairs = m.choose (t + 1) * m.choose t := by
    rw [card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin]
  have hAllPos : (0 : ℝ) < (#allPairs : ℝ) := by
    rw [hAllCard]
    have h1 : 0 < m.choose (t + 1) := Nat.choose_pos (by omega)
    have h2 : 0 < m.choose t := Nat.choose_pos (by omega)
    exact_mod_cast Nat.mul_pos h1 h2
  have hcovFrac : ∀ c ∈ φ.toFinset,
      (#(covered c) : ℝ) / (#allPairs : ℝ) ≤ (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
    intro c hc
    have hcMem : c ∈ φ := List.mem_toFinset.mp hc
    have hcovEq : #(covered c) =
        #((powersetCard (t + 1) (univ : Finset (Fin m))).filter fun S ↦ A c ⊆ S) *
        #((powersetCard t (univ : Finset (Fin m))).filter fun U ↦ B c ⊆ U) := by
      rw [← card_product]
      congr 1
      ext ⟨S, U⟩
      simp only [covered, allPairs, mem_filter, mem_product]
      tauto
    rw [hcovEq, card_powersetCard_superset, card_powersetCard_superset, Fintype.card_fin]
    split_ifs with hA hB
    · have h1 : ((m - #(A c)).choose (t + 1 - #(A c)) : ℝ) / (m.choose (t + 1) : ℝ) ≤
          (3 / 4 : ℝ) ^ (#(A c)) := by
        have hstep := choose_sub_div_choose_le m (t + 1) (#(A c)) hA (by omega) hmPos
        have hle34 : ((t + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hmPos) (by norm_num)]
          have hnat : (t + 1) * 4 ≤ 3 * m := by omega
          exact_mod_cast hnat
        exact hstep.trans (pow_le_pow_left₀ (by positivity) hle34 _)
      have h2 : ((m - #(B c)).choose (t - #(B c)) : ℝ) / (m.choose t : ℝ) ≤
          (3 / 4 : ℝ) ^ (#(B c)) := by
        have hstep := choose_sub_div_choose_le m t (#(B c)) hB (by omega) hmPos
        have hle34 : (t : ℝ) / (m : ℝ) ≤ 3 / 4 := by
          rw [div_le_div_iff₀ (Nat.cast_pos.mpr hmPos) (by norm_num)]
          have hnat : t * 4 ≤ 3 * m := by omega
          exact_mod_cast hnat
        exact hstep.trans (pow_le_pow_left₀ (by positivity) hle34 _)
      have hprod : (((m - #(A c)).choose (t + 1 - #(A c)) *
          (m - #(B c)).choose (t - #(B c)) : ℕ) : ℝ) / (#allPairs : ℝ) ≤
          (3 / 4 : ℝ) ^ (#(A c) + #(B c)) := by
        rw [hAllCard, Nat.cast_mul, Nat.cast_mul, mul_div_mul_comm, pow_add]
        exact mul_le_mul h1 h2 (by positivity) (by positivity)
      have hexpGe : (n : ℝ) ^ ((1 : ℝ) / 4) ≤ ((#(A c) + #(B c) : ℕ) : ℝ) := by
        by_contra hlt
        push Not at hlt
        have hpowLt : (((#(A c) + #(B c) : ℕ) : ℝ)) ^ (4 : ℕ) <
            ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
          pow_lt_pow_left₀ hlt (Nat.cast_nonneg _) (by norm_num)
        have h4 : ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = (n : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
          norm_num
        rw [h4] at hpowLt
        have hleR : (n : ℝ) ≤ (((#(A c) + #(B c) : ℕ) : ℝ)) ^ (4 : ℕ) := by
          exact_mod_cast hABlarge c hcMem
        linarith
      have hpowLe : (3 / 4 : ℝ) ^ (#(A c) + #(B c)) ≤ (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) hexpGe
      exact hprod.trans hpowLe
    · rw [mul_zero, Nat.cast_zero, zero_div]; positivity
    · rw [zero_mul, Nat.cast_zero, zero_div]; positivity
    · rw [zero_mul, Nat.cast_zero, zero_div]; positivity
  -- Step 4: Union bound over `c ∈ φ.toFinset` yields `|φ| ≥ (4/3)^{n^{1/4}} ≥ 2^{(1/3) n^{1/4}}`.
  have hsumLe : (#allPairs : ℝ) ≤ ∑ c ∈ φ.toFinset, (#(covered c) : ℝ) := by
    have hnat : #allPairs ≤ ∑ c ∈ φ.toFinset, #(covered c) :=
      (card_le_card hcover).trans card_biUnion_le
    exact_mod_cast hnat
  have honeLe : (1 : ℝ) ≤ (φ.length : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
    have hlenGe : (#φ.toFinset : ℝ) ≤ (φ.length : ℝ) := by
      exact_mod_cast List.toFinset_card_le φ
    calc (1 : ℝ) = (#allPairs : ℝ) / (#allPairs : ℝ) := (div_self hAllPos.ne').symm
      _ ≤ (∑ c ∈ φ.toFinset, (#(covered c) : ℝ)) / (#allPairs : ℝ) :=
          div_le_div_of_nonneg_right hsumLe hAllPos.le
      _ = ∑ c ∈ φ.toFinset, (#(covered c) : ℝ) / (#allPairs : ℝ) := sum_div _ _ _
      _ ≤ ∑ _c ∈ φ.toFinset, (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := sum_le_sum hcovFrac
      _ = (#φ.toFinset : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (φ.length : ℝ) * (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) :=
          mul_le_mul_of_nonneg_right hlenGe (by positivity)
  have hbase : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 4 / 3 := by
    by_contra hlt
    push Not at hlt
    have h3 : ((4 / 3 : ℝ)) ^ (3 : ℕ) < ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hlt (by norm_num) (by norm_num)
    have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h2] at h3
    norm_num at h3
  have hpowBase : (2 : ℝ) ^ ((1 / 3 : ℝ) * (n : ℝ) ^ ((1 : ℝ) / 4)) ≤
      (4 / 3 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.rpow_le_rpow (by positivity) hbase (by positivity)
  have hinvProd : (3 / 4 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) *
      (4 / 3 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) = 1 := by
    rw [← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have h43Le : (4 / 3 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)) ≤ (φ.length : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_right honeLe
      (by positivity : (0 : ℝ) ≤ (4 / 3 : ℝ) ^ ((n : ℝ) ^ ((1 : ℝ) / 4)))
    rw [one_mul, mul_assoc, hinvProd, mul_one] at hmul
    exact hmul
  exact hpowBase.trans h43Le

/-! ### Theorem `thm:monotoneapprox` (proved unconditionally under standard Lean axioms) -/

/-- **Theorem 11 (`thm:monotoneapprox`, repaired with `≥ ε(n)`, standard Lean axioms)**: There
exist a function `ε : ℕ → (0, 1)`, a family of monotone Boolean functions
`f_n : {0,1}^n → {0,1}`, constants `C, k, N₁ : ℕ` and `c, α > 0`, and distributions `μ_n` on
`f_n⁻¹(1)` (for `n ≥ N₁`) such that:
1. there is a nonmonotone CNF `φ_n` of size at most `C n^k` with `φ_n⁻¹(1) ⊆ f_n⁻¹(1)` and
   `Pr_{x ∼ μ_n}[φ_n(x) = 1] ≥ ε(n)`, whereas
2. every monotone CNF `φ_n^+` with `(φ_n^+)⁻¹(1) ⊆ f_n⁻¹(1)` and
   `Pr_{x ∼ μ_n}[φ_n^+(x) = 1] ≥ ε(n)` requires size at least `2^{c n^α}`. -/
theorem monotone_cnf_approx_separation :
    ∃ (ε : ℕ → ℝ) (f : ∀ n, BooleanFunction n) (C k N₁ : ℕ) (c α : ℝ),
      0 < c ∧ 0 < α ∧
      (∀ n, 0 < ε n ∧ ε n < 1) ∧
      (∀ n, Monotone (f n)) ∧
      (∀ n, N₁ ≤ n →
        ∃ μ : DistOn (ones (f n)),
          (∃ φ : CNF (Fin n),
            OneSidedSub (fun x ↦ φ.eval x) (f n) ∧
            (φ.length : ℝ) ≤ (C : ℝ) * (n : ℝ) ^ k ∧
            ε n ≤ μ.probEvent (fun x ↦ φ.eval x)) ∧
          (∀ φ : CNF (Fin n),
            IsMonotoneCNF φ →
            OneSidedSub (fun x ↦ φ.eval x) (f n) →
            ε n ≤ μ.probEvent (fun x ↦ φ.eval x) →
            (2 : ℝ) ^ (c * (n : ℝ) ^ α) ≤ (φ.length : ℝ))) := by
  refine ⟨fun _ ↦ (1 : ℝ) / 2, bpmFunc, 2, 2, 16, 1 / 3, 1 / 4, by norm_num, by norm_num,
    fun _ ↦ by norm_num, monotone_bpmFunc, fun n hn ↦ ⟨permMatDist n, ?_, ?_⟩⟩
  · refine ⟨bpmNonMonoCNF n, bpmNonMonoCNF_oneSidedSub n, ?_, ?_⟩
    · exact_mod_cast bpmNonMonoCNF_length_le hn
    · rw [probEvent_permMatDist]
      have hall : (univ.filter fun π : Equiv.Perm (Fin (bpmDim n)) ↦
          (bpmNonMonoCNF n).eval (permMat π) = true) = univ := by
        ext π; simp [bpmNonMonoCNF_eval_permMat]
      have hpos : (Fintype.card (Equiv.Perm (Fin (bpmDim n))) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
      rw [hall, card_univ, div_self hpos]
      norm_num
  · intro φ hmono hsub hprob
    exact monotone_cnf_bpm_size_lower hn hmono hsub hprob

end Papers.arxiv_1705_03588
