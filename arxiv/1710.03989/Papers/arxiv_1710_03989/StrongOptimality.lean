module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Bin Xiao, Nguyen Van Tuyen, Jen-Chih Yao,
   Ching-Feng Wen, "Locally Lipschitz vector optimization problems: second-order constraint
   qualifications, regularity condition and KKT necessary optimality conditions",
   arXiv:1710.03989 (v4), https://arxiv.org/abs/1710.03989v4. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_03989.ConstraintQualifications

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Strong Second-Order Optimality Conditions for Local Geoffrion Proper Efficiency

This module formalizes strong second-order and strong first-order Karush–Kuhn–Tucker necessary
optimality conditions in primal form for locally Geoffrion properly efficient solutions of
inequality-constrained locally Lipschitz vector optimization problems on a real normed space `X`
under standard Lean axioms:

- **Strong second-order directional and lexicographic primal necessary conditions**: under the
  weak Abadie second-order regularity condition `HasWASRC` along critical directions, no
  second-order direction `v` (or pair `(u, v)`) can simultaneously make all directional objective
  and active constraint variations nonpositive with at least one objective variation in
  `objZeroDirSet` strictly negative; specialized to global Geoffrion proper efficiency and to
  `HasASCQ`, `HasZSCQ`, and `HasMFSCQ`.
- **Strong first-order primal necessary conditions**: zero-direction specialization under `HasWARC`
  (Kuhn–Tucker properness in terms of Clarke directional derivatives), together with global
  Geoffrion and `HasACQ`, `HasZCQ`, and `HasMFCQ` corollaries.
- **Extended generalized Abadie regularity condition (`HasEGARC`)**: definition via intersection of
  positive tangent cones to individual objective-feasible sublevel sets, implication
  `HasEGARC → HasWARC` on `[Nonempty I]`, and strong first-order primal necessity under `HasEGARC`.
- **Nonsmooth two-objective benchmark on `EuclideanSpace ℝ (Fin 2)`**: complete analysis of
  `(ex51Obj, ex51Con)` at `0`, establishing global and local Geoffrion proper efficiency, local
  Lipschitz continuity, non-differentiability of both objectives at `0`, exact first- and
  second-order Clarke generalized directional derivatives, strict separation between `HasWARC` and
  `HasEGARC`, `HasWASRC` along every critical direction (including the nonzero critical direction
  `-EuclideanSpace.single 1 1`), and instantiated strong first- and second-order necessary
  optimality conditions.

## Main declarations

In `namespace Papers.arxiv_1710_03989`:

- `not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderDirSystem_of_isGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderLexSystem_of_isGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderLexSystem_of_hasASCQ`,
  `not_exists_strongSecondOrderLexSystem_of_hasZSCQ`,
  `not_exists_strongSecondOrderLexSystem_of_hasMFSCQ`.
- `not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient`,
  `not_exists_strongFirstOrderSystem_of_isGeoffrionProperlyEfficient`,
  `not_exists_strongFirstOrderSystem_of_hasACQ`,
  `not_exists_strongFirstOrderSystem_of_hasZCQ`,
  `not_exists_strongFirstOrderSystem_of_hasMFCQ`.
- `HasEGARC`, `HasEGARC.hasWARC`, `not_exists_strongFirstOrderSystem_of_hasEGARC`.
- `ex51Obj`, `ex51Con`, `isGeoffrionProperlyEfficient_ex51`,
  `not_differentiableAt_ex51Obj_zero`, `not_differentiableAt_ex51Obj_one`,
  `clarkeDirDeriv_ex51Obj_zero`, `clarkeDirDeriv_ex51Obj_one`,
  `clarkeDirDeriv_ex51Obj_one_ne_neg_abs`, `clarkeDirDeriv_ex51Obj_one_single_zero`,
  `criticalDirections_ex51`, `firstOrderLinearizedLevelSet_ex51`, `not_hasEGARC_ex51`,
  `hasWARC_ex51`, `forall_mem_criticalDirections_hasWASRC_ex51`,
  `not_exists_strongSecondOrderLexSystem_ex51`, `not_exists_strongFirstOrderSystem_ex51`.

## Source correspondence

Anchored to `POST-D-18-00159-R1.tex` (`arXiv:1710.03989v4`, lines 700–871):

- Theorem 5.1 (`\label{Geoffrion_necessary_I}`, lines 703–799) and CQ specializations (lines
  492–495):
  `not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderLexSystem_of_isGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderLexSystem_of_hasASCQ`,
  `not_exists_strongSecondOrderLexSystem_of_hasZSCQ`,
  `not_exists_strongSecondOrderLexSystem_of_hasMFSCQ`.
- Corollary 5.1 (`\label{Geoffrion_necessary_II}`, lines 802–811):
  `not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderDirSystem_of_isGeoffrionProperlyEfficient`,
  `not_exists_strongSecondOrderDirSystem_of_hasASCQ`,
  `not_exists_strongSecondOrderDirSystem_of_hasZSCQ`,
  `not_exists_strongSecondOrderDirSystem_of_hasMFSCQ`.
- Corollary 5.2 (`\label{first_order_nec_cond}`, lines 814–825):
  `not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient`,
  `not_exists_strongFirstOrderSystem_of_isGeoffrionProperlyEfficient`,
  `not_exists_strongFirstOrderSystem_of_hasACQ`,
  `not_exists_strongFirstOrderSystem_of_hasZCQ`,
  `not_exists_strongFirstOrderSystem_of_hasMFCQ`.
- Remark 5.1 (`\label{EGARC}`, lines 826–836): `HasEGARC`, `hasEGARC_def`, `hasEGARC_iff`,
  `HasEGARC.hasWARC`, `not_exists_strongFirstOrderSystem_of_hasEGARC`.
- Example 5.1 (lines 837–870): `ex51Obj`, `ex51Con`, `isGeoffrionProperlyEfficient_ex51`,
  `isLocallyGeoffrionProperlyEfficient_ex51`, `isLocallyLipschitzAt_ex51Obj`,
  `isLocallyLipschitzAt_ex51Con`, `not_differentiableAt_ex51Obj_zero`,
  `not_differentiableAt_ex51Obj_one`, `clarkeDirDeriv_ex51Obj_zero`,
  `clarkeDirDeriv_ex51Obj_one`, `clarkeDirDeriv_ex51Con`, `criticalDirections_ex51`,
  `firstOrderLinearizedLevelSet_ex51`, `ex51_sublevel_zero`, `ex51_sublevel_one`,
  `posTangentConeAt_ex51_sublevel_zero`, `posTangentConeAt_ex51_feasibleSet`,
  `iInter_posTangentConeAt_ex51_eq_singleton_zero`, `not_hasEGARC_ex51`, `hasWARC_ex51`,
  `forall_mem_criticalDirections_hasWASRC_ex51`,
  `not_exists_strongSecondOrderLexSystem_ex51`, `not_exists_strongFirstOrderSystem_ex51`.

## Formalization notes

- **Display formula in Example 5.1** (`arXiv:1710.03989v4`, line 848): For
  `f_1(x) = |x_1| + x_2^2` and `f_2(x) = -f_1(x)` at `\bar x = (0, 0)`, line 848 writes
  `f_2^\circ(\bar x, u) = -|u_1|`. Because Clarke's generalized directional derivative is defined as
  an upper limit (`\limsup_{y \to \bar x,\, t \downarrow 0}`) and satisfies reflection symmetry
  `(-f_1)^\circ(\bar x, u) = f_1^\circ(\bar x, -u)`, the value is
  `f_2^\circ(0, u) = |-u_1| = |u_1|` (`clarkeDirDeriv_ex51Obj_one`), which differs from `-|u_1|`
  whenever `u_1 \neq 0` (`clarkeDirDeriv_ex51Obj_one_ne_neg_abs`, and concretely `1 \neq -1` at
  `u = (1, 0)` in `clarkeDirDeriv_ex51Obj_one_single_zero`). Because `f_1^\circ(0, u) = |u_1| \le 0`
  already forces `u_1 = 0` (where `|u_1| = -|u_1| = 0`), all subsequent sets and conclusions in
  Example 5.1 (`\mathcal{C}(\bar x)`, `L(Q; \bar x)`, `M^1`, `M^2`, `T(M^i; \bar x)`,
  `T(Q_0; \bar x)`, failure of `(EGARC)`, validity of `(WARC)`, and inconsistency of the strong
  first-order system) remain valid as stated.
-/

@[expose] public section

namespace Papers.arxiv_1710_03989

open Filter Set
open scoped Topology

/-! ### Strong second-order necessary optimality conditions -/

section StrongSecondOrder

/-- Pigeonhole subsequence extraction: any sequence `idx : ℕ → I` into a finite index type `I`
is constant along some strictly increasing subsequence `φ : ℕ → ℕ`. -/
private lemma exists_strictMono_const_of_finite {I : Type*} [Finite I] (idx : ℕ → I) :
    ∃ (j : I) (φ : ℕ → ℕ), StrictMono φ ∧ ∀ l : ℕ, idx (φ l) = j := by
  obtain ⟨j, hj_inf⟩ := Finite.exists_infinite_fiber idx
  have hS : (idx ⁻¹' {j}).Infinite := Set.infinite_coe_iff.mp hj_inf
  obtain ⟨n₀, hn₀⟩ := hS.nonempty
  have hstep : ∀ m : ℕ, ∃ n : ℕ, m < n ∧ idx n = j := fun m ↦ by
    obtain ⟨n, hn_mem, hmn⟩ := hS.exists_gt m
    exact ⟨n, hmn, hn_mem⟩
  choose next hlt heq using hstep
  let φ : ℕ → ℕ := fun l ↦ next^[l] n₀
  have hφ_succ : ∀ l, φ (l + 1) = next (φ l) := fun l ↦ Function.iterate_succ_apply' next l n₀
  refine ⟨j, φ, strictMono_nat_of_lt_succ fun l ↦ ?_, fun l ↦ ?_⟩
  · rw [hφ_succ]; exact hlt (φ l)
  · cases l with
    | zero => exact hn₀
    | succ l => rw [hφ_succ]; exact heq (φ l)

/-- Every negative extended real `z < 0` is strictly bounded above by some negative real `δ < 0`. -/
private lemma exists_neg_real_gt_of_lt_zero {z : EReal} (hz : z < 0) :
    ∃ δ : ℝ, δ < 0 ∧ z < (δ : EReal) := by
  induction z with
  | bot => exact ⟨-1, by norm_num, EReal.bot_lt_coe (-1)⟩
  | top => exact False.elim (not_top_lt hz)
  | coe r =>
    have hr : r < 0 := EReal.coe_lt_coe_iff.mp hz
    exact ⟨r / 2, by linarith, EReal.coe_lt_coe_iff.mpr (by linarith)⟩

/-- Strong second-order directional primal necessary optimality condition for a locally Geoffrion
properly efficient solution `xBar` along a critical direction `u` satisfying `HasWASRC`. -/
theorem not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hWASRC : HasWASRC f g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i ∈ objZeroDirSet f xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
            clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) := by
  rintro ⟨v, hObjLe, ⟨i₀, hi₀_zero, hi₀_lt⟩, hConLe⟩
  obtain ⟨hu_obj, -, hu_con⟩ := isCriticalDirection_iff.mp (mem_criticalDirections_iff.mp hu)
  have hv_lin : v ∈ secondOrderLinearizedLevelSet f g xBar u := by
    rw [mem_secondOrderLinearizedLevelSet_iff]
    refine ⟨fun i ↦ ?_, fun j hj ↦ ?_⟩
    · rw [secondOrderObjPair_apply, lexLe_zero_iff]
      exact ⟨hu_obj i, fun hi0 ↦ hObjLe i (mem_objZeroDirSet_iff.mpr hi0)⟩
    · rw [secondOrderConPair_apply, lexLe_zero_iff]
      exact ⟨hu_con j hj, fun hj0 ↦ hConLe j (mem_activeDirSet_iff.mpr ⟨hj, hj0⟩)⟩
  obtain ⟨t, vSeq, ht_pos, ht_lim, hv_lim, hfeas⟩ :=
    mem_secondOrderTangentSet_iff.mp (hasWASRC_iff.mp hWASRC hv_lin)
  obtain ⟨-, U, hU, hGU⟩ := isLocallyGeoffrionProperlyEfficient_iff.mp hEff
  obtain ⟨-, M, hM_pos, hTrade⟩ := Multiobjective.isGeoffrionProperlyEfficient_iff.mp hGU
  obtain ⟨δ, hδ_neg, hδ_gt⟩ := exists_neg_real_gt_of_lt_zero hi₀_lt
  let xSeq : ℕ → X := fun k ↦ xBar + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • vSeq k
  have hxSeq_lim : Tendsto xSeq atTop (𝓝 xBar) := by
    have h1 : Tendsto (fun k ↦ xBar + t k • u) atTop (𝓝 xBar) := by
      simpa using (tendsto_const_nhds (x := xBar)).add (ht_lim.smul_const u)
    have h2 : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k ^ 2) atTop (𝓝 0) := by
      simpa using (ht_lim.pow 2).const_mul (1 / 2 : ℝ)
    simpa [xSeq] using h1.add (h2.smul hv_lim)
  have hev_i₀ : ∀ᶠ k in atTop, -(1 / 2 : ℝ) * δ * t k ^ 2 < f xBar i₀ - f (xSeq k) i₀ := by
    refine (eventually_secondOrder_quotient_lt_of_clarkeDirDeriv_eq_zero (hLipF i₀)
      (mem_objZeroDirSet_iff.mp hi₀_zero) hδ_gt ht_pos ht_lim hv_lim).mono fun k hk ↦ ?_
    have hs_pos : 0 < (1 / 2 : ℝ) * t k ^ 2 := by have := ht_pos k; positivity
    have hmul := (div_lt_iff₀ hs_pos).mp hk
    linarith
  have hev_notZero :
      ∀ᶠ k in atTop, ∀ i : I, i ∉ objZeroDirSet f xBar u → f (xSeq k) i < f xBar i := by
    refine Filter.eventually_all.mpr fun i ↦ ?_
    by_cases hi : i ∈ objZeroDirSet f xBar u
    · exact Eventually.of_forall fun _ hni ↦ False.elim (hni hi)
    · have hlt_i : VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0 :=
        lt_of_le_of_ne (hu_obj i) fun heq ↦ hi (mem_objZeroDirSet_iff.mpr heq)
      let uSeq : ℕ → X := fun k ↦ u + ((1 / 2 : ℝ) * t k) • vSeq k
      have huSeq_lim : Tendsto uSeq atTop (𝓝 u) := by
        have hcoef : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k) atTop (𝓝 0) := by
          simpa using ht_lim.const_mul (1 / 2 : ℝ)
        simpa [uSeq] using (tendsto_const_nhds (x := u)).add (hcoef.smul hv_lim)
      refine (eventually_lt_of_clarkeDirDeriv_lt_zero (hLipF i) hlt_i ht_pos ht_lim
        huSeq_lim).mono fun k hk _ ↦ ?_
      have hrew : xSeq k = xBar + t k • uSeq k := by
        dsimp [xSeq, uSeq]; rw [smul_add, smul_smul, ← add_assoc]; congr 2; ring
      rwa [hrew]
  obtain ⟨K₀, hK₀⟩ :=
    eventually_atTop.mp (((hxSeq_lim.eventually hU).and hev_i₀).and hev_notZero)
  let t₁ : ℕ → ℝ := fun k ↦ t (k + K₀)
  let v₁ : ℕ → X := fun k ↦ vSeq (k + K₀)
  let x₁ : ℕ → X := fun k ↦ xBar + t₁ k • u + ((1 / 2 : ℝ) * t₁ k ^ 2) • v₁ k
  have ht₁_pos : ∀ k, 0 < t₁ k := fun k ↦ ht_pos (k + K₀)
  have ht₁_lim : Tendsto t₁ atTop (𝓝 0) := ht_lim.comp (tendsto_add_atTop_nat K₀)
  have hv₁_lim : Tendsto v₁ atTop (𝓝 v) := hv_lim.comp (tendsto_add_atTop_nat K₀)
  have hx₁_mem : ∀ k, x₁ k ∈ feasibleSet g ∩ U := fun k ↦
    ⟨hfeas (k + K₀), ((hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1).1⟩
  have hi₀_dec : ∀ k, -(1 / 2 : ℝ) * δ * t₁ k ^ 2 < f xBar i₀ - f (x₁ k) i₀ := fun k ↦
    ((hK₀ (k + K₀) (Nat.le_add_left K₀ k)).1).2
  have hnotZero_dec : ∀ k, ∀ i : I, i ∉ objZeroDirSet f xBar u → f (x₁ k) i < f xBar i := fun k ↦
    (hK₀ (k + K₀) (Nat.le_add_left K₀ k)).2
  have hex_j : ∀ k : ℕ, ∃ j : I,
      f xBar j < f (x₁ k) j ∧ f xBar i₀ - f (x₁ k) i₀ ≤ M * (f (x₁ k) j - f xBar j) := fun k ↦ by
    have hpos_rhs : 0 < -(1 / 2 : ℝ) * δ * t₁ k ^ 2 := by
      have htk : 0 < t₁ k ^ 2 := sq_pos_of_pos (ht₁_pos k)
      nlinarith
    exact hTrade (x₁ k) (hx₁_mem k) i₀ (by linarith [hi₀_dec k])
  choose jSeq hj_gt hj_trade using hex_j
  obtain ⟨j, φ, hφ_mono, hj_const⟩ := exists_strictMono_const_of_finite jSeq
  have hj_gt_φ : ∀ l, f xBar j < f (x₁ (φ l)) j := fun l ↦ hj_const l ▸ hj_gt (φ l)
  have hj_trade_φ : ∀ l, f xBar i₀ - f (x₁ (φ l)) i₀ ≤ M * (f (x₁ (φ l)) j - f xBar j) :=
    fun l ↦ hj_const l ▸ hj_trade (φ l)
  have hj_zero : j ∈ objZeroDirSet f xBar u := by
    by_contra hj_not
    exact not_lt_of_ge (hj_gt_φ 0).le (hnotZero_dec (φ 0) j hj_not)
  let t₂ : ℕ → ℝ := t₁ ∘ φ
  let v₂ : ℕ → X := v₁ ∘ φ
  have ht₂_pos : ∀ l, 0 < t₂ l := fun l ↦ ht₁_pos (φ l)
  have ht₂_lim : Tendsto t₂ atTop (𝓝 0) := ht₁_lim.comp hφ_mono.tendsto_atTop
  have hv₂_lim : Tendsto v₂ atTop (𝓝 v) := hv₁_lim.comp hφ_mono.tendsto_atTop
  have hsum_nonneg :
      (0 : EReal) ≤
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x j) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x j) xBar u :=
    clarkeDirDeriv_add_clarkeSecondDirDeriv_nonneg_of_seq_ge (hLipF j) ht₂_pos ht₂_lim hv₂_lim
      (fun l ↦ (hj_gt_φ l).le) (mem_objZeroDirSet_iff.mp hj_zero)
  have hsum_eq_zero :
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x j) xBar v +
        clarkeSecondDirDeriv (fun x ↦ f x j) xBar u = 0 :=
    le_antisymm (hObjLe j hj_zero) hsum_nonneg
  let c : ℝ := (-δ) / (2 * M)
  have hc_pos : 0 < c := div_pos (neg_pos.mpr hδ_neg) (by positivity)
  have hsum_lt_c :
      VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x j) xBar v +
        clarkeSecondDirDeriv (fun x ↦ f x j) xBar u < (c : EReal) := by
    rw [hsum_eq_zero]; exact EReal.coe_pos.mpr hc_pos
  obtain ⟨l, hl⟩ :=
    (eventually_secondOrder_quotient_lt_of_clarkeDirDeriv_eq_zero (hLipF j)
      (mem_objZeroDirSet_iff.mp hj_zero) hsum_lt_c ht₂_pos ht₂_lim hv₂_lim).exists
  have hs₂_pos : 0 < (1 / 2 : ℝ) * (t₂ l) ^ 2 := by have := ht₂_pos l; positivity
  have hdiff_j : f (x₁ (φ l)) j - f xBar j < c * ((1 / 2 : ℝ) * (t₂ l) ^ 2) :=
    (div_lt_iff₀ hs₂_pos).mp hl
  have hM_mul : M * (f (x₁ (φ l)) j - f xBar j) < (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * δ * (t₂ l) ^ 2) :=
    calc M * (f (x₁ (φ l)) j - f xBar j)
        < M * (c * ((1 / 2 : ℝ) * (t₂ l) ^ 2)) := mul_lt_mul_of_pos_left hdiff_j hM_pos
      _ = (1 / 2 : ℝ) * (-(1 / 2 : ℝ) * δ * (t₂ l) ^ 2) := by
          dsimp [c]; field_simp [hM_pos.ne']
  have hpos_term : 0 < -(1 / 2 : ℝ) * δ * (t₂ l) ^ 2 := by
    have htsq : 0 < (t₂ l) ^ 2 := sq_pos_of_pos (ht₂_pos l)
    nlinarith
  have hi₀_l : -(1 / 2 : ℝ) * δ * (t₂ l) ^ 2 < f xBar i₀ - f (x₁ (φ l)) i₀ := hi₀_dec (φ l)
  linarith [hj_trade_φ l]

/-- Global Geoffrion specialization of
`not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient`. -/
theorem not_exists_strongSecondOrderDirSystem_of_isGeoffrionProperlyEfficient
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hWASRC : HasWASRC f g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i ∈ objZeroDirSet f xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
            clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient
    (isLocallyGeoffrionProperlyEfficient_of_isGeoffrionProperlyEfficient hEff) hLipF hu hWASRC

/-- Strong second-order directional necessary optimality condition under `HasASCQ`. -/
theorem not_exists_strongSecondOrderDirSystem_of_hasASCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hASCQ : HasASCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i ∈ objZeroDirSet f xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
            clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF hu
    (hASCQ.hasWASRC f)

/-- Strong second-order directional necessary optimality condition under `HasZSCQ`. -/
theorem not_exists_strongSecondOrderDirSystem_of_hasZSCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hZSCQ : HasZSCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i ∈ objZeroDirSet f xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
            clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF hu
    (hZSCQ.hasWASRC f hEff.mem hLipG hContG)

/-- Strong second-order directional necessary optimality condition under `HasMFSCQ`. -/
theorem not_exists_strongSecondOrderDirSystem_of_hasMFSCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar u : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hu : u ∈ criticalDirections f g xBar) (hMFSCQ : HasMFSCQ g xBar u) :
    ¬ ∃ v : X,
      (∀ i ∈ objZeroDirSet f xBar u,
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
          clarkeSecondDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i ∈ objZeroDirSet f xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar v +
            clarkeSecondDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeDirSet g xBar u,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar v +
            clarkeSecondDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF hu
    (hMFSCQ.hasWASRC f hEff.mem hLipG hContG)

/-- Strong second-order lexicographic primal necessary optimality condition for a locally Geoffrion
properly efficient solution `xBar` when `HasWASRC` holds at `xBar` along every critical direction.
-/
theorem not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWASRC : ∀ u ∈ criticalDirections f g xBar, HasWASRC f g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLe (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∃ i ∈ objZeroDirSet f xBar p.1,
          lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) := by
  rintro ⟨⟨u, v⟩, hG1, ⟨i₀, hi₀_zero, hi₀_lt⟩, hG3⟩
  have hu : u ∈ criticalDirections f g xBar := by
    rw [mem_criticalDirections_iff, isCriticalDirection_iff]
    refine ⟨fun i ↦ ?_, ⟨i₀, mem_objZeroDirSet_iff.mp hi₀_zero⟩, fun j hj ↦ ?_⟩
    · have h := hG1 i
      rw [secondOrderObjPair_apply, lexLe_zero_iff] at h
      exact h.1
    · have h := hG3 j hj
      rw [secondOrderConPair_apply, lexLe_zero_iff] at h
      exact h.1
  refine not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient
    hEff hLipF hu (hWASRC u hu) ⟨v, fun i hi ↦ ?_, ⟨i₀, hi₀_zero, ?_⟩, fun j hj ↦ ?_⟩
  · have h := hG1 i
    rw [secondOrderObjPair_apply, lexLe_zero_iff] at h
    exact h.2 (mem_objZeroDirSet_iff.mp hi)
  · rw [secondOrderObjPair_apply, lexLt_zero_iff] at hi₀_lt
    exact hi₀_lt.2 (mem_objZeroDirSet_iff.mp hi₀_zero)
  · obtain ⟨hj_act, hj0⟩ := mem_activeDirSet_iff.mp hj
    have h := hG3 j hj_act
    rw [secondOrderConPair_apply, lexLe_zero_iff] at h
    exact h.2 hj0

/-- Global Geoffrion specialization of
`not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient`. -/
theorem not_exists_strongSecondOrderLexSystem_of_isGeoffrionProperlyEfficient
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWASRC : ∀ u ∈ criticalDirections f g xBar, HasWASRC f g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLe (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∃ i ∈ objZeroDirSet f xBar p.1,
          lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient
    (isLocallyGeoffrionProperlyEfficient_of_isGeoffrionProperlyEfficient hEff) hLipF hWASRC

/-- Strong second-order lexicographic primal necessary optimality condition under `HasASCQ` along
all critical directions. -/
theorem not_exists_strongSecondOrderLexSystem_of_hasASCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hASCQ : ∀ u ∈ criticalDirections f g xBar, HasASCQ g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLe (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∃ i ∈ objZeroDirSet f xBar p.1,
          lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF
    fun u hu ↦ (hASCQ u hu).hasWASRC f

/-- Strong second-order lexicographic primal necessary optimality condition under `HasZSCQ` along
all critical directions. -/
theorem not_exists_strongSecondOrderLexSystem_of_hasZSCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZSCQ : ∀ u ∈ criticalDirections f g xBar, HasZSCQ g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLe (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∃ i ∈ objZeroDirSet f xBar p.1,
          lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF
    fun u hu ↦ (hZSCQ u hu).hasWASRC f hEff.mem hLipG hContG

/-- Strong second-order lexicographic primal necessary optimality condition under `HasMFSCQ` along
all critical directions. -/
theorem not_exists_strongSecondOrderLexSystem_of_hasMFSCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMFSCQ : ∀ u ∈ criticalDirections f g xBar, HasMFSCQ g xBar u) :
    ¬ ∃ p : X × X,
      (∀ i : I, lexLe (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∃ i ∈ objZeroDirSet f xBar p.1,
          lexLt (secondOrderObjPair f xBar p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet g xBar, lexLe (secondOrderConPair g xBar p.1 p.2 j) (0, 0)) :=
  not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF
    fun u hu ↦ (hMFSCQ u hu).hasWASRC f hEff.mem hLipG hContG

end StrongSecondOrder

/-! ### Strong first-order necessary optimality conditions and extended Abadie regularity -/

section StrongFirstOrderAndEGARC

/-- Strong first-order Karush–Kuhn–Tucker necessary optimality condition in primal form for a
locally Geoffrion properly efficient solution `xBar` under `HasWARC`. -/
theorem not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWARC : HasWARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) := by
  rintro ⟨u, hObjLe, ⟨i₀, hi₀_lt⟩, hConLe⟩
  let _ : Nonempty I := ⟨i₀⟩
  have hWASRC0 : HasWASRC f g xBar 0 := hasWARC_def f g xBar ▸ hWARC
  refine not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient
    hEff hLipF (zero_mem_criticalDirections f g xBar) hWASRC0
    ⟨u, fun i _ ↦ ?_, ⟨i₀, by simp, ?_⟩, fun j hj ↦ ?_⟩
  · simpa only [clarkeSecondDirDeriv_zero_right, add_zero] using hObjLe i
  · simpa only [clarkeSecondDirDeriv_zero_right, add_zero] using hi₀_lt
  · rw [activeDirSet_zero] at hj
    simpa only [clarkeSecondDirDeriv_zero_right, add_zero] using hConLe j hj

/-- Global Geoffrion specialization of
`not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient`. -/
theorem not_exists_strongFirstOrderSystem_of_isGeoffrionProperlyEfficient
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hWARC : HasWARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient
    (isLocallyGeoffrionProperlyEfficient_of_isGeoffrionProperlyEfficient hEff) hLipF hWARC

/-- Strong first-order primal necessary optimality condition under `HasACQ`. -/
theorem not_exists_strongFirstOrderSystem_of_hasACQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hACQ : HasACQ g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF
    (hACQ.hasWARC f)

/-- Strong first-order primal necessary optimality condition under `HasZCQ`. -/
theorem not_exists_strongFirstOrderSystem_of_hasZCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hZCQ : HasZCQ g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF
    (hZCQ.hasWARC f hEff.mem hLipG hContG)

/-- Strong first-order primal necessary optimality condition under `HasMFCQ`. -/
theorem not_exists_strongFirstOrderSystem_of_hasMFCQ
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I] [Finite J]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hLipG : ∀ j ∈ activeSet g xBar,
      VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ g x j) xBar)
    (hContG : ∀ j, j ∉ activeSet g xBar → ContinuousAt (fun x ↦ g x j) xBar)
    (hMFCQ : HasMFCQ g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) :=
  not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient hEff hLipF
    (hMFCQ.hasWARC f hEff.mem hLipG hContG)

/-- Extended generalized Abadie regularity condition (`EGARC`) at `xBar`: the first-order
linearized sublevel set `firstOrderLinearizedLevelSet f g xBar` is contained in the intersection of
the positive tangent cones to `{x ∈ feasibleSet g | f x i ≤ f xBar i}` over all `i : I`. -/
def HasEGARC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) : Prop :=
  firstOrderLinearizedLevelSet f g xBar ⊆
    ⋂ i : I, posTangentConeAt {x ∈ feasibleSet g | f x i ≤ f xBar i} xBar

/-- Definitional equality for `HasEGARC`. -/
theorem hasEGARC_def {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : X → I → ℝ) (g : X → J → ℝ) (xBar : X) :
    HasEGARC f g xBar =
      (firstOrderLinearizedLevelSet f g xBar ⊆
        ⋂ i : I, posTangentConeAt {x ∈ feasibleSet g | f x i ≤ f xBar i} xBar) := rfl

/-- Logical characterization of `HasEGARC`. -/
@[simp, grind =]
theorem hasEGARC_iff {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X} :
    HasEGARC f g xBar ↔
      firstOrderLinearizedLevelSet f g xBar ⊆
        ⋂ i : I, posTangentConeAt {x ∈ feasibleSet g | f x i ≤ f xBar i} xBar := Iff.rfl

/-- When `[Nonempty I]`, `HasEGARC` implies `HasWARC`. -/
theorem HasEGARC.hasWARC {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Nonempty I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEGARC : HasEGARC f g xBar) : HasWARC f g xBar := by
  let ⟨i₀⟩ := ‹Nonempty I›
  rw [hasWARC_iff_subset_posTangentConeAt]
  intro u hu
  have hu_i₀ : u ∈ posTangentConeAt {x ∈ feasibleSet g | f x i₀ ≤ f xBar i₀} xBar :=
    Set.mem_iInter.mp (hasEGARC_iff.mp hEGARC hu) i₀
  have hsub : {x ∈ feasibleSet g | f x i₀ ≤ f xBar i₀} ⊆ feasibleSet g := fun _ hx ↦ hx.1
  exact tangentConeAt_mono hsub hu_i₀

/-- Strong first-order primal necessary optimality condition under `HasEGARC`. -/
theorem not_exists_strongFirstOrderSystem_of_hasEGARC
    {X I J : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [Finite I]
    {f : X → I → ℝ} {g : X → J → ℝ} {xBar : X}
    (hEff : IsLocallyGeoffrionProperlyEfficient (feasibleSet g) f xBar)
    (hLipF : ∀ i : I, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ f x i) xBar)
    (hEGARC : HasEGARC f g xBar) :
    ¬ ∃ u : X,
      (∀ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u ≤ 0) ∧
        (∃ i : I, VariationalAnalysis.clarkeDirDeriv (fun x ↦ f x i) xBar u < 0) ∧
        (∀ j ∈ activeSet g xBar,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ g x j) xBar u ≤ 0) := by
  rintro ⟨u, hObjLe, ⟨i₀, hi₀_lt⟩, hConLe⟩
  let _ : Nonempty I := ⟨i₀⟩
  exact not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient
    hEff hLipF hEGARC.hasWARC ⟨u, hObjLe, ⟨i₀, hi₀_lt⟩, hConLe⟩

end StrongFirstOrderAndEGARC

/-! ### Nonsmooth two-objective benchmark separating `WARC` from `EGARC` -/

section NonsmoothBenchmark

/-- Two-objective map `x ↦ (|x 0| + (x 1)^2, -(|x 0| + (x 1)^2))` on
`EuclideanSpace ℝ (Fin 2)`. -/
def ex51Obj (x : EuclideanSpace ℝ (Fin 2)) : Fin 2 → ℝ :=
  fun i ↦ if i = 0 then |x 0| + (x 1) ^ 2 else -(|x 0| + (x 1) ^ 2)

/-- Definitional equality for `ex51Obj`. -/
theorem ex51Obj_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex51Obj x = fun i ↦ if i = 0 then |x 0| + (x 1) ^ 2 else -(|x 0| + (x 1) ^ 2) := rfl

/-- Coordinate evaluation rule for `ex51Obj`. -/
@[simp, grind =]
theorem ex51Obj_apply (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    ex51Obj x i = if i = 0 then |x 0| + (x 1) ^ 2 else -(|x 0| + (x 1) ^ 2) := rfl

/-- First objective component `ex51Obj x 0 = |x 0| + (x 1)^2`. -/
theorem ex51Obj_zero (x : EuclideanSpace ℝ (Fin 2)) :
    ex51Obj x 0 = |x 0| + (x 1) ^ 2 := rfl

/-- Second objective component `ex51Obj x 1 = -(|x 0| + (x 1)^2)`. -/
theorem ex51Obj_one (x : EuclideanSpace ℝ (Fin 2)) :
    ex51Obj x 1 = -(|x 0| + (x 1) ^ 2) := rfl

/-- Scalar inequality constraint `x ↦ x 1` on `EuclideanSpace ℝ (Fin 2)`. -/
def ex51Con (x : EuclideanSpace ℝ (Fin 2)) : Fin 1 → ℝ :=
  fun _ ↦ x 1

/-- Definitional equality for `ex51Con`. -/
theorem ex51Con_def (x : EuclideanSpace ℝ (Fin 2)) :
    ex51Con x = fun _ ↦ x 1 := rfl

/-- Coordinate evaluation rule for `ex51Con`. -/
@[simp, grind =]
theorem ex51Con_apply (x : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    ex51Con x j = x 1 := rfl

/-- The origin `0 : EuclideanSpace ℝ (Fin 2)` belongs to `feasibleSet ex51Con`. -/
theorem zero_mem_feasibleSet_ex51 :
    (0 : EuclideanSpace ℝ (Fin 2)) ∈ feasibleSet ex51Con := by
  rw [mem_feasibleSet_iff]; intro _; simp

/-- Global Geoffrion proper efficiency of `0` for `ex51Obj` on `feasibleSet ex51Con`. -/
theorem isGeoffrionProperlyEfficient_ex51 :
    Multiobjective.IsGeoffrionProperlyEfficient (feasibleSet ex51Con) ex51Obj 0 := by
  refine Multiobjective.isGeoffrionProperlyEfficient_of_isMinOn_weightedObj
    (w := fun _ ↦ (1 : ℝ)) zero_mem_feasibleSet_ex51 (fun _ ↦ zero_lt_one) fun x _ ↦ ?_
  change Multiobjective.weightedObj (fun _ ↦ (1 : ℝ)) ex51Obj 0 ≤
    Multiobjective.weightedObj (fun _ ↦ (1 : ℝ)) ex51Obj x
  rw [Multiobjective.weightedObj_fin_two, Multiobjective.weightedObj_fin_two]
  simp

/-- Local Geoffrion proper efficiency of `0` for `ex51Obj` on `feasibleSet ex51Con`. -/
theorem isLocallyGeoffrionProperlyEfficient_ex51 :
    IsLocallyGeoffrionProperlyEfficient (feasibleSet ex51Con) ex51Obj 0 :=
  isLocallyGeoffrionProperlyEfficient_of_isGeoffrionProperlyEfficient
    isGeoffrionProperlyEfficient_ex51

/-- Strict Fréchet differentiability of `x ↦ (x 1)^2` at `0` with derivative `0`. -/
private lemma hasStrictFDerivAt_sq_coord_one_zero :
    HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2)
      (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 := by
  let L₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have h1 : HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) L₁ 0 := L₁.hasStrictFDerivAt
  simpa [L₁, sq] using h1.fun_mul h1

/-- Local `1`-Lipschitz continuity of `x ↦ |x 0|` at `0` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma isLocallyLipschitzWithAt_abs_coord_zero :
    VariationalAnalysis.IsLocallyLipschitzWithAt 1
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) 0 := by
  rw [VariationalAnalysis.isLocallyLipschitzWithAt_iff]
  refine ⟨zero_le_one, Set.univ, Filter.univ_mem, fun x _ y _ ↦ ?_⟩
  rw [one_mul]
  exact (abs_abs_sub_abs_le_abs_sub (x 0) (y 0)).trans
    (by simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 0)

/-- Local Lipschitz continuity of `x ↦ (x 1)^2` at `0` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma isLocallyLipschitzAt_sq_coord_one_zero :
    VariationalAnalysis.IsLocallyLipschitzAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 1) ^ 2) 0 := by
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.mpr
    ⟨2, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨by norm_num, Metric.ball 0 1, Metric.ball_mem_nhds 0 zero_lt_one, fun x hx y hy ↦ ?_⟩⟩
  have hx1 : |x 1| ≤ 1 := by
    have h1 : ‖x 1‖ ≤ ‖x‖ := PiLp.norm_apply_le x 1
    have h2 : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
    rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
  have hy1 : |y 1| ≤ 1 := by
    have h1 : ‖y 1‖ ≤ ‖y‖ := PiLp.norm_apply_le y 1
    have h2 : ‖y‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hy
    rw [Real.norm_eq_abs] at h1; exact h1.trans h2.le
  have hsum : |x 1 + y 1| ≤ 2 := (abs_add_le (x 1) (y 1)).trans (by linarith)
  have hdiff : |x 1 - y 1| ≤ ‖x - y‖ := by
    simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (x - y) 1
  calc |(x 1) ^ 2 - (y 1) ^ 2|
      = |x 1 + y 1| * |x 1 - y 1| := by rw [← abs_mul]; ring_nf
    _ ≤ 2 * ‖x - y‖ := mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)

/-- Both components of `ex51Obj` are locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_ex51Obj :
    ∀ i : Fin 2, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ex51Obj x i) 0 := by
  have h0 : VariationalAnalysis.IsLocallyLipschitzAt
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0| + (x 1) ^ 2) 0 :=
    isLocallyLipschitzWithAt_abs_coord_zero.isLocallyLipschitzAt.add
      isLocallyLipschitzAt_sq_coord_one_zero
  intro i
  fin_cases i
  · exact h0
  · exact h0.neg

/-- The constraint component of `ex51Con` is locally Lipschitz at `0`. -/
theorem isLocallyLipschitzAt_ex51Con :
    ∀ j : Fin 1, VariationalAnalysis.IsLocallyLipschitzAt (fun x ↦ ex51Con x j) 0 := by
  intro _
  refine VariationalAnalysis.isLocallyLipschitzAt_iff.mpr
    ⟨1, VariationalAnalysis.isLocallyLipschitzWithAt_iff.mpr
      ⟨zero_le_one, Set.univ, Filter.univ_mem, fun x _ y _ ↦ ?_⟩⟩
  simpa only [ex51Con_apply, one_mul, Real.norm_eq_abs, PiLp.sub_apply] using
    PiLp.norm_apply_le (x - y) 1

/-- The first objective `x ↦ ex51Obj x 0` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_ex51Obj_zero :
    ¬ DifferentiableAt ℝ (fun x ↦ ex51Obj x 0) 0 := by
  intro hd
  let L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := fderiv ℝ (fun x ↦ ex51Obj x 0) 0
  have hf : HasFDerivAt (fun x ↦ ex51Obj x 0) L 0 := hd.hasFDerivAt
  obtain ⟨r, hr_pos, hball⟩ :=
    Metric.eventually_nhds_iff.mp (hf.isLittleO.bound (by norm_num : (0 : ℝ) < 1 / 2))
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  let t : ℝ := r / 2
  have ht_pos : 0 < t := half_pos hr_pos
  have hpos_dist : dist (t • e₀) 0 < r := by
    rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm, mul_one]
    exact half_lt_self hr_pos
  have hneg_dist : dist ((-t) • e₀) 0 < r := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ht_pos, he₀_norm,
      mul_one]
    exact half_lt_self hr_pos
  have hb_pos := hball hpos_dist
  have hb_neg := hball hneg_dist
  change ‖ex51Obj (t • e₀) 0 - ex51Obj 0 0 - L (t • e₀ - 0)‖ ≤ (1 / 2 : ℝ) * ‖t • e₀ - 0‖ at hb_pos
  change ‖ex51Obj ((-t) • e₀) 0 - ex51Obj 0 0 - L ((-t) • e₀ - 0)‖ ≤
    (1 / 2 : ℝ) * ‖(-t) • e₀ - 0‖ at hb_neg
  rw [sub_zero, L.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le, he₀_norm,
    mul_one, Real.norm_eq_abs] at hb_pos
  simp only [sub_zero, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs, abs_neg,
    abs_of_pos ht_pos, he₀_norm, mul_one] at hb_neg
  have hv_pos : ex51Obj (t • e₀) 0 - ex51Obj 0 0 = t := by simp [e₀, abs_of_pos ht_pos]
  have hv_neg : ex51Obj ((-t) • e₀) 0 - ex51Obj 0 0 = t := by simp [e₀, abs_of_pos ht_pos]
  rw [hv_pos] at hb_pos
  rw [hv_neg] at hb_neg
  have h1 : t - t * L e₀ ≤ (1 / 2 : ℝ) * t := (le_abs_self _).trans hb_pos
  have h2 : t + t * L e₀ ≤ (1 / 2 : ℝ) * t :=
    (by ring_nf : t + t * L e₀ = t - -t * L e₀) ▸ (le_abs_self _).trans hb_neg
  linarith

/-- The second objective `x ↦ ex51Obj x 1` is not Fréchet differentiable at `0`. -/
theorem not_differentiableAt_ex51Obj_one :
    ¬ DifferentiableAt ℝ (fun x ↦ ex51Obj x 1) 0 := by
  intro hd
  have h0 : DifferentiableAt ℝ (fun x ↦ -(ex51Obj x 1)) 0 := hd.neg
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ -(ex51Obj x 1)) = fun x ↦ ex51Obj x 0 := by
    ext x; simp
  rw [hfun] at h0
  exact not_differentiableAt_ex51Obj_zero h0

/-- Clarke directional derivative of `x ↦ |x 0|` at `0` on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma clarkeDirDeriv_abs_coord_zero (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) 0 u =
      ((|u 0| : ℝ) : EReal) := by
  rw [VariationalAnalysis.clarkeDirDeriv_def]
  refine le_antisymm ?_ ?_
  · refine le_of_le_of_eq ?_
      (Filter.limsup_const (f := 𝓝 (0 : EuclideanSpace ℝ (Fin 2)) ×ˢ 𝓝[>] (0 : ℝ))
        ((|u 0| : ℝ) : EReal))
    rw [Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun b hb ↦ ?_
    have hev : ∀ᶠ p : EuclideanSpace ℝ (Fin 2) × ℝ in 𝓝 0 ×ˢ 𝓝[>] (0 : ℝ),
        ((((|(p.1 + p.2 • u) 0| - |p.1 0|) / p.2 : ℝ) : EReal)) ≤ ((|u 0| : ℝ) : EReal) := by
      filter_upwards [Filter.prod_mem_prod Filter.univ_mem
        (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))] with p ⟨_, hp_pos⟩
      have ht : 0 < p.2 := hp_pos
      rw [EReal.coe_le_coe_iff, div_le_iff₀ ht]
      have htri : |(p.1 + p.2 • u) 0| - |p.1 0| ≤ |p.2 * u 0| := by
        have h := abs_add_le (p.1 0) (p.2 * u 0)
        simpa only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using sub_le_iff_le_add'.mpr h
      rwa [abs_mul, abs_of_pos ht, mul_comm] at htri
    exact (hev.and hb).mono fun _ ⟨h1, h2⟩ ↦ h1.trans h2
  · have hslice :
        Tendsto (fun t : ℝ ↦ ((0 : EuclideanSpace ℝ (Fin 2)), t))
          (𝓝[>] (0 : ℝ)) (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) :=
      tendsto_const_nhds.prodMk tendsto_id
    have hcomp :
        Filter.limsup
          (fun t : ℝ ↦ (((|((0 : EuclideanSpace ℝ (Fin 2)) + t • u) 0| -
              |(0 : EuclideanSpace ℝ (Fin 2)) 0|) / t : ℝ) : EReal))
          (𝓝[>] (0 : ℝ)) ≤
        Filter.limsup
          (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦
            ((((|(p.1 + p.2 • u) 0| - |p.1 0|) / p.2 : ℝ) : EReal)))
          (𝓝 0 ×ˢ 𝓝[>] (0 : ℝ)) := by
      rw [Filter.limsup_eq, Filter.limsup_eq]
      exact sInf_le_sInf fun _ ha ↦ hslice.eventually ha
    refine le_trans ?_ hcomp
    have hcongr :
        (fun t : ℝ ↦ (((|((0 : EuclideanSpace ℝ (Fin 2)) + t • u) 0| -
            |(0 : EuclideanSpace ℝ (Fin 2)) 0|) / t : ℝ) : EReal)) =ᶠ[𝓝[>] (0 : ℝ)]
          fun _ : ℝ ↦ ((|u 0| : ℝ) : EReal) := by
      filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
      simp [abs_mul, abs_of_pos ht, mul_div_cancel_left₀ _ ht.ne']
    rw [Filter.limsup_congr hcongr, Filter.limsup_const]

/-- Adding a perturbation with zero strict Fréchet derivative at `xBar` leaves `clarkeDirDeriv`
unchanged. -/
private lemma clarkeDirDeriv_add_eq_of_hasStrictFDerivAt_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F G : E → ℝ} {xBar : E}
    (hG_lip : VariationalAnalysis.IsLocallyLipschitzAt G xBar)
    (hG_deriv : HasStrictFDerivAt G (0 : E →L[ℝ] ℝ) xBar) (u : E) :
    VariationalAnalysis.clarkeDirDeriv (F + G) xBar u =
      VariationalAnalysis.clarkeDirDeriv F xBar u := by
  refine le_antisymm ?_ ?_
  · have hle := VariationalAnalysis.clarkeDirDeriv_add_le (f := F) (g := G) (.inr hG_lip) u
    simpa [hG_deriv.clarkeDirDeriv_eq u] using hle
  · have hneg_deriv : HasStrictFDerivAt (-G) (0 : E →L[ℝ] ℝ) xBar := by simpa using hG_deriv.neg
    have hle := VariationalAnalysis.clarkeDirDeriv_add_le (f := F + G) (g := -G)
      (.inr hG_lip.neg) u
    have hcancel : (F + G) + -G = F := by ext x; simp
    rw [hcancel] at hle
    simpa [hneg_deriv.clarkeDirDeriv_eq u] using hle

/-- Exact Clarke directional derivative of `ex51Obj · 0` at `0`:
`f_1°(0, u) = |u 0|`. -/
theorem clarkeDirDeriv_ex51Obj_zero (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x 0) 0 u = ((|u 0| : ℝ) : EReal) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex51Obj x 0) =
      ((fun x ↦ |x 0|) + fun x ↦ (x 1) ^ 2) := by ext x; rfl
  rw [hfun, clarkeDirDeriv_add_eq_of_hasStrictFDerivAt_zero isLocallyLipschitzAt_sq_coord_one_zero
    hasStrictFDerivAt_sq_coord_one_zero u]
  exact clarkeDirDeriv_abs_coord_zero u

/-- Exact Clarke directional derivative of `ex51Obj · 1` at `0`:
`f_2°(0, u) = |u 0|`. -/
theorem clarkeDirDeriv_ex51Obj_one (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x 1) 0 u = ((|u 0| : ℝ) : EReal) := by
  have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex51Obj x 1) = fun x ↦ -ex51Obj x 0 := by
    ext x; rfl
  rw [hfun, VariationalAnalysis.clarkeDirDeriv_neg_fun, clarkeDirDeriv_ex51Obj_zero]
  simp

/-- Whenever `u 0 ≠ 0`, `clarkeDirDeriv (fun x ↦ ex51Obj x 1) 0 u` is strictly positive (`|u 0|`)
and hence distinct from `-|u 0|`. -/
theorem clarkeDirDeriv_ex51Obj_one_ne_neg_abs {u : EuclideanSpace ℝ (Fin 2)} (hu : u 0 ≠ 0) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x 1) 0 u ≠ ((-|u 0| : ℝ) : EReal) := by
  rw [clarkeDirDeriv_ex51Obj_one, ne_eq, EReal.coe_eq_coe_iff]
  have hpos : 0 < |u 0| := abs_pos.mpr hu
  linarith

/-- Concrete evaluation at `u = (1, 0)`: `clarkeDirDeriv (fun x ↦ ex51Obj x 1) 0 (1, 0) = 1`
(whereas `-|u 0| = -1`). -/
theorem clarkeDirDeriv_ex51Obj_one_single_zero :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x 1) 0
      (EuclideanSpace.single 0 (1 : ℝ)) = 1 := by
  rw [clarkeDirDeriv_ex51Obj_one]
  simp

/-- Exact Clarke directional derivative of `ex51Con · 0` at `0`: `g°(0, u) = u 1`. -/
theorem clarkeDirDeriv_ex51Con (u : EuclideanSpace ℝ (Fin 2)) :
    VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Con x 0) 0 u = ((u 1 : ℝ) : EReal) := by
  have hderiv :
      HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex51Con x 0)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
  simpa using hderiv.clarkeDirDeriv_eq u

/-- The active constraint index set `activeSet ex51Con 0` is `Set.univ`. -/
@[simp]
theorem activeSet_ex51 : activeSet ex51Con 0 = Set.univ := by
  ext j; fin_cases j; simp

/-- Exact description of the critical direction set at `0` for `(ex51Obj, ex51Con)`. -/
theorem criticalDirections_ex51 :
    criticalDirections ex51Obj ex51Con 0 =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∧ u 1 ≤ 0} := by
  ext u
  rw [mem_criticalDirections_iff, isCriticalDirection_iff]
  simp only [Fin.forall_fin_two, Fin.exists_fin_two, clarkeDirDeriv_ex51Obj_zero,
    clarkeDirDeriv_ex51Obj_one, activeSet_ex51, mem_univ, Unique.forall_iff,
    Fin.default_eq_zero, clarkeDirDeriv_ex51Con, Set.mem_ofPred_eq]
  have habs_le : (((|u 0| : ℝ) : EReal) ≤ 0) ↔ u 0 = 0 := by
    change ((|u 0| : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ↔ u 0 = 0
    rw [EReal.coe_le_coe_iff, abs_nonpos_iff]
  have habs_eq : (((|u 0| : ℝ) : EReal) = 0) ↔ u 0 = 0 := by
    change ((|u 0| : ℝ) : EReal) = ((0 : ℝ) : EReal) ↔ u 0 = 0
    rw [EReal.coe_eq_coe_iff, abs_eq_zero]
  have hu1_le : (((u 1 : ℝ) : EReal) ≤ 0) ↔ u 1 ≤ 0 := EReal.coe_nonpos
  rw [habs_le, habs_eq, hu1_le]
  tauto

/-- Exact description of the first-order linearized sublevel set at `0` for `(ex51Obj, ex51Con)`. -/
theorem firstOrderLinearizedLevelSet_ex51 :
    firstOrderLinearizedLevelSet ex51Obj ex51Con 0 =
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∧ u 1 ≤ 0} := by
  ext u
  rw [mem_firstOrderLinearizedLevelSet_iff]
  simp only [Fin.forall_fin_two, clarkeDirDeriv_ex51Obj_zero, clarkeDirDeriv_ex51Obj_one,
    activeSet_ex51, mem_univ, Unique.forall_iff, Fin.default_eq_zero,
    clarkeDirDeriv_ex51Con, Set.mem_ofPred_eq]
  have habs_le : (((|u 0| : ℝ) : EReal) ≤ 0) ↔ u 0 = 0 := by
    change ((|u 0| : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) ↔ u 0 = 0
    rw [EReal.coe_le_coe_iff, abs_nonpos_iff]
  have hu1_le : (((u 1 : ℝ) : EReal) ≤ 0) ↔ u 1 ≤ 0 := EReal.coe_nonpos
  rw [habs_le, hu1_le, and_self]

/-- Individual feasible sublevel set for the first objective `ex51Obj · 0` at `0`. -/
theorem ex51_sublevel_zero :
    {x ∈ feasibleSet ex51Con | ex51Obj x 0 ≤ ex51Obj 0 0} = {0} := by
  ext x
  simp only [Set.mem_ofPred_eq, mem_feasibleSet_iff, Unique.forall_iff,
    ex51Con_apply, ex51Obj_zero, PiLp.zero_apply, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, Set.mem_singleton_iff]
  refine ⟨fun ⟨_, hle⟩ ↦ ?_, fun hx ↦ by subst hx; simp⟩
  have hx0 : x 0 = 0 := abs_nonpos_iff.mp (by nlinarith [sq_nonneg (x 1)])
  have hx1 : x 1 = 0 := by nlinarith [abs_nonneg (x 0), sq_nonneg (x 1)]
  ext i; fin_cases i <;> simp [hx0, hx1]

/-- Individual feasible sublevel set for the second objective `ex51Obj · 1` at `0`. -/
theorem ex51_sublevel_one :
    {x ∈ feasibleSet ex51Con | ex51Obj x 1 ≤ ex51Obj 0 1} = feasibleSet ex51Con := by
  ext x
  simp only [Set.mem_ofPred_eq, ex51Obj_one, PiLp.zero_apply, abs_zero, ne_eq,
    OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, neg_zero, and_iff_left_iff_imp]
  intro _
  linarith [abs_nonneg (x 0), sq_nonneg (x 1)]

/-- Positive tangent cone at `0` to the first objective's feasible sublevel set. -/
theorem posTangentConeAt_ex51_sublevel_zero :
    posTangentConeAt {x ∈ feasibleSet ex51Con | ex51Obj x 0 ≤ ex51Obj 0 0} 0 = {0} := by
  rw [ex51_sublevel_zero]
  ext v
  rw [VariationalAnalysis.mem_posTangentConeAt_iff_exists_seq_pos, Set.mem_singleton_iff]
  refine ⟨?_, fun hv ↦ ?_⟩
  · rintro ⟨h, w, hh_pos, -, hw, hmem⟩
    have hw0 : ∀ n, w n = 0 := fun n ↦ by
      have hn : h n • w n = 0 := by simpa using hmem n
      exact (smul_eq_zero.mp hn).resolve_left (hh_pos n).ne'
    have hw_eq : w = fun _ ↦ 0 := funext hw0
    exact tendsto_nhds_unique hw (hw_eq ▸ tendsto_const_nhds)
  · subst hv
    exact ⟨fun n ↦ 1 / ((n : ℝ) + 1), fun _ ↦ 0, fun n ↦ by positivity,
      tendsto_one_div_add_atTop_nhds_zero_nat, tendsto_const_nhds, fun _ ↦ by simp⟩

/-- Positive tangent cone at `0` to `feasibleSet ex51Con`. -/
theorem posTangentConeAt_ex51_feasibleSet :
    posTangentConeAt (feasibleSet ex51Con) 0 = feasibleSet ex51Con := by
  have hclosed : IsClosed (feasibleSet ex51Con) := by
    have heq : feasibleSet ex51Con = {x : EuclideanSpace ℝ (Fin 2) | x 1 ≤ 0} := by ext x; simp
    rw [heq]
    exact isClosed_le
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous
      continuous_const
  have hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ feasibleSet ex51Con, c • v ∈ feasibleSet ex51Con := by
    intro c hc v hv
    rw [mem_feasibleSet_iff] at hv ⊢
    intro j
    simpa using mul_nonpos_of_nonneg_of_nonpos hc (hv j)
  have hshift : ((0 : EuclideanSpace ℝ (Fin 2)) + ·) '' feasibleSet ex51Con =
      feasibleSet ex51Con := by ext x; simp
  simpa only [hshift] using VariationalAnalysis.posTangentConeAt_cone_eq hclosed hcone 0

/-- Intersection of the positive tangent cones to the individual feasible sublevel sets at `0`. -/
theorem iInter_posTangentConeAt_ex51_eq_singleton_zero :
    (⋂ i : Fin 2, posTangentConeAt {x ∈ feasibleSet ex51Con | ex51Obj x i ≤ ex51Obj 0 i} 0) =
      {0} := by
  ext v
  simp only [Set.mem_iInter, Fin.forall_fin_two, posTangentConeAt_ex51_sublevel_zero,
    ex51_sublevel_one, posTangentConeAt_ex51_feasibleSet, Set.mem_singleton_iff,
    and_iff_left_iff_imp]
  intro hv
  subst hv
  exact zero_mem_feasibleSet_ex51

/-- Failure of `HasEGARC` at `0` for `(ex51Obj, ex51Con)`. -/
theorem not_hasEGARC_ex51 : ¬ HasEGARC ex51Obj ex51Con 0 := by
  rw [hasEGARC_iff, firstOrderLinearizedLevelSet_ex51,
    iInter_posTangentConeAt_ex51_eq_singleton_zero]
  intro hsub
  have hmem : -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈
      {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∧ u 1 ≤ 0} := by simp
  have heq : (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) = 0 :=
    Set.mem_singleton_iff.mp (hsub hmem)
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
  simp at h1

/-- Validity of `HasWARC` at `0` for `(ex51Obj, ex51Con)`. -/
theorem hasWARC_ex51 : HasWARC ex51Obj ex51Con 0 := by
  rw [hasWARC_iff_subset_posTangentConeAt, firstOrderLinearizedLevelSet_ex51,
    posTangentConeAt_ex51_feasibleSet]
  intro u hu
  rw [mem_feasibleSet_iff]
  intro _
  exact hu.2

/-- The nonzero downward direction `(0, -1)` belongs to `criticalDirections ex51Obj ex51Con 0`. -/
theorem neg_single_one_mem_criticalDirections_ex51 :
    -EuclideanSpace.single (1 : Fin 2) (1 : ℝ) ∈ criticalDirections ex51Obj ex51Con 0 := by
  rw [criticalDirections_ex51]
  simp

/-- The critical direction `-EuclideanSpace.single 1 1` is nonzero. -/
theorem neg_single_one_ne_zero_ex51 :
    (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro heq
  have h1 := congr_arg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) heq
  simp at h1

/-- Whenever `u 1 < 0`, the second-order tangent set
`secondOrderTangentSet (feasibleSet ex51Con) 0 u` is all of `EuclideanSpace ℝ (Fin 2)`. -/
theorem secondOrderTangentSet_ex51_eq_univ_of_lt_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu : u 1 < 0) :
    secondOrderTangentSet (feasibleSet ex51Con) 0 u = Set.univ := by
  ext v
  simp only [Set.mem_univ, iff_true]
  rw [mem_secondOrderTangentSet_iff_eventually]
  let t : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  have ht_pos : ∀ k, 0 < t k := fun k ↦ by dsimp [t]; positivity
  have ht_lim : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hlin_lim : Tendsto (fun k ↦ u 1 + (1 / 2 : ℝ) * t k * v 1) atTop (𝓝 (u 1)) := by
    have h0 : Tendsto (fun k ↦ (1 / 2 : ℝ) * t k * v 1) atTop (𝓝 0) := by
      simpa using (ht_lim.const_mul (1 / 2 : ℝ)).mul_const (v 1)
    simpa using (tendsto_const_nhds (x := u 1)).add h0
  refine ⟨t, fun _ ↦ v, ht_pos, ht_lim, tendsto_const_nhds, ?_⟩
  refine (hlin_lim.eventually (Iio_mem_nhds hu)).mono fun k hk ↦ ?_
  rw [mem_feasibleSet_iff]
  intro _
  have hval : ((0 : EuclideanSpace ℝ (Fin 2)) + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • v) 1 =
      t k * (u 1 + (1 / 2 : ℝ) * t k * v 1) := by simp; ring
  change ((0 : EuclideanSpace ℝ (Fin 2)) + t k • u + ((1 / 2 : ℝ) * t k ^ 2) • v) 1 ≤ 0
  rw [hval]
  exact mul_nonpos_of_nonneg_of_nonpos (ht_pos k).le hk.le

/-- `HasWASRC` holds at `0` along every critical direction of `(ex51Obj, ex51Con)`. -/
theorem forall_mem_criticalDirections_hasWASRC_ex51 :
    ∀ u ∈ criticalDirections ex51Obj ex51Con 0, HasWASRC ex51Obj ex51Con 0 u := by
  intro u hu
  rw [criticalDirections_ex51, Set.mem_ofPred_eq] at hu
  obtain ⟨hu0, hu1⟩ := hu
  rcases lt_or_eq_of_le hu1 with hu1_lt | hu1_eq
  · rw [hasWASRC_iff, secondOrderTangentSet_ex51_eq_univ_of_lt_zero hu1_lt]
    exact Set.subset_univ _
  · have hu_zero : u = 0 := by ext i; fin_cases i <;> simp [hu0, hu1_eq]
    subst hu_zero
    exact hasWARC_def ex51Obj ex51Con 0 ▸ hasWARC_ex51

/-- Second-order upper generalized directional derivative of `ex51Obj · 0` at `0` along any
direction `u` with `u 0 = 0`. -/
theorem clarkeSecondDirDeriv_ex51Obj_zero_of_eq_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = 0) :
    clarkeSecondDirDeriv (fun x ↦ ex51Obj x 0) 0 u = ((2 * (u 1) ^ 2 : ℝ) : EReal) := by
  rw [clarkeSecondDirDeriv_eq_of_isLocallyLipschitzAt (isLocallyLipschitzAt_ex51Obj 0) u,
    clarkeDirDeriv_ex51Obj_zero, hu0, abs_zero, EReal.toReal_coe]
  have hcongr :
      (fun t : ℝ ↦
          (((ex51Obj (0 + t • u) 0 - ex51Obj 0 0 - t * 0) / ((1 / 2 : ℝ) * t ^ 2) : ℝ) : EReal))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ ((2 * (u 1) ^ 2 : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    congr 1
    have hnum : ex51Obj (0 + t • u) 0 - ex51Obj 0 0 - t * 0 = t ^ 2 * (u 1) ^ 2 := by
      rw [ex51Obj_zero, ex51Obj_zero]; simp [hu0]; ring
    rw [hnum, div_eq_iff (by positivity)]
    ring
  rw [Filter.limsup_congr hcongr, Filter.limsup_const]

/-- Second-order upper generalized directional derivative of `ex51Obj · 1` at `0` along any
direction `u` with `u 0 = 0`. -/
theorem clarkeSecondDirDeriv_ex51Obj_one_of_eq_zero {u : EuclideanSpace ℝ (Fin 2)}
    (hu0 : u 0 = 0) :
    clarkeSecondDirDeriv (fun x ↦ ex51Obj x 1) 0 u = ((-2 * (u 1) ^ 2 : ℝ) : EReal) := by
  rw [clarkeSecondDirDeriv_eq_of_isLocallyLipschitzAt (isLocallyLipschitzAt_ex51Obj 1) u,
    clarkeDirDeriv_ex51Obj_one, hu0, abs_zero, EReal.toReal_coe]
  have hcongr :
      (fun t : ℝ ↦
          (((ex51Obj (0 + t • u) 1 - ex51Obj 0 1 - t * 0) / ((1 / 2 : ℝ) * t ^ 2) : ℝ) : EReal))
        =ᶠ[𝓝[>] (0 : ℝ)] fun _ : ℝ ↦ ((-2 * (u 1) ^ 2 : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ))] with t (ht : 0 < t)
    congr 1
    have hnum : ex51Obj (0 + t • u) 1 - ex51Obj 0 1 - t * 0 = -(t ^ 2 * (u 1) ^ 2) := by
      rw [ex51Obj_one, ex51Obj_one]; simp [hu0]; ring
    rw [hnum, div_eq_iff (by positivity)]
    ring
  rw [Filter.limsup_congr hcongr, Filter.limsup_const]

/-- Second-order upper generalized directional derivative of `ex51Con · j` at `0` vanishes in
every direction `u`. -/
theorem clarkeSecondDirDeriv_ex51Con (u : EuclideanSpace ℝ (Fin 2)) (j : Fin 1) :
    clarkeSecondDirDeriv (fun x ↦ ex51Con x j) 0 u = 0 := by
  have hderiv :
      HasStrictFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ ex51Con x j)
        (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) 0 :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasStrictFDerivAt
  simpa using clarkeSecondDirDeriv_eq_of_hasStrictFDerivAt hderiv (d := 0) (by simp)

/-- Instantiated strong second-order lexicographic necessary optimality condition at `0` for
`(ex51Obj, ex51Con)`. -/
theorem not_exists_strongSecondOrderLexSystem_ex51 :
    ¬ ∃ p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 2, lexLe (secondOrderObjPair ex51Obj 0 p.1 p.2 i) (0, 0)) ∧
        (∃ i ∈ objZeroDirSet ex51Obj 0 p.1,
          lexLt (secondOrderObjPair ex51Obj 0 p.1 p.2 i) (0, 0)) ∧
        (∀ j ∈ activeSet ex51Con 0, lexLe (secondOrderConPair ex51Con 0 p.1 p.2 j) (0, 0)) :=
  not_exists_strongSecondOrderLexSystem_of_isLocallyGeoffrionProperlyEfficient
    isLocallyGeoffrionProperlyEfficient_ex51 isLocallyLipschitzAt_ex51Obj
    forall_mem_criticalDirections_hasWASRC_ex51

/-- Instantiated strong second-order directional necessary optimality condition at `0` along the
nonzero critical direction `-EuclideanSpace.single 1 1` for `(ex51Obj, ex51Con)`. -/
theorem not_exists_strongSecondOrderDirSystem_ex51_neg_single_one :
    ¬ ∃ v : EuclideanSpace ℝ (Fin 2),
      (∀ i ∈ objZeroDirSet ex51Obj 0 (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
        VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x i) 0 v +
          clarkeSecondDirDeriv (fun x ↦ ex51Obj x i) 0
            (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤ 0) ∧
        (∃ i ∈ objZeroDirSet ex51Obj 0 (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x i) 0 v +
            clarkeSecondDirDeriv (fun x ↦ ex51Obj x i) 0
              (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) < 0) ∧
        (∀ j ∈ activeDirSet ex51Con 0 (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)),
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Con x j) 0 v +
            clarkeSecondDirDeriv (fun x ↦ ex51Con x j) 0
              (-EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) ≤ 0) :=
  not_exists_strongSecondOrderDirSystem_of_isLocallyGeoffrionProperlyEfficient
    isLocallyGeoffrionProperlyEfficient_ex51 isLocallyLipschitzAt_ex51Obj
    neg_single_one_mem_criticalDirections_ex51
    (forall_mem_criticalDirections_hasWASRC_ex51 _ neg_single_one_mem_criticalDirections_ex51)

/-- Instantiated strong first-order necessary optimality condition at `0` for
`(ex51Obj, ex51Con)`. -/
theorem not_exists_strongFirstOrderSystem_ex51 :
    ¬ ∃ u : EuclideanSpace ℝ (Fin 2),
      (∀ i : Fin 2, VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x i) 0 u ≤ 0) ∧
        (∃ i : Fin 2, VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Obj x i) 0 u < 0) ∧
        (∀ j ∈ activeSet ex51Con 0,
          VariationalAnalysis.clarkeDirDeriv (fun x ↦ ex51Con x j) 0 u ≤ 0) :=
  not_exists_strongFirstOrderSystem_of_isLocallyGeoffrionProperlyEfficient
    isLocallyGeoffrionProperlyEfficient_ex51 isLocallyLipschitzAt_ex51Obj hasWARC_ex51

end NonsmoothBenchmark

end Papers.arxiv_1710_03989
