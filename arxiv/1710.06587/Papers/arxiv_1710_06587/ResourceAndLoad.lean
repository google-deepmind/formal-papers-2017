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

import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Optimal Resource Allocation and Binary BS Load Distribution

Formalizes Section III.A, Appendix A, and Appendix B of Zhaohui Yang, Wei Xu, Jianfeng Shi,
Hao Xu, and Ming Chen, *Association and Load Optimization with User Priorities in Load-Coupled
Heterogeneous Networks* (`arXiv:1710.06587v1`).

## Main declarations

* `propAlloc`: priority-proportional resource allocation
  `y_{ij}* = ω_j x_{ij} d_i / ∑_l ω_l x_{il}` (`eqresour`).
* `load_propAlloc`, `isPositiveRateFeasible_propAlloc`: preservation of BS loads and
  positive-rate feasibility under `propAlloc`.
* `networkUtility_le_propAlloc`, `networkUtility_eq_propAlloc_iff`: Gibbs/Jensen dominance and
  equality characterization for resource allocation (Appendix A).
* `theorem_1_optimal_resource_allocation`, `theorem_1_equal_priority`: Theorem 1 (`eqresour`)
  and its uniform-allocation specialization when all user priorities are equal.
* `networkUtility_propAlloc_eq_reducedUtility`, `assocConstant`,
  `reducedUtility_eq_assocConstant_add`: objective reformulation into `reducedUtility` and the
  association constant `C` (`AeqObj6a`, `Aeqmax1_3`, `Aeqmax1_3Constant`).
* `strictMonoOn_log_mul_log_one_add_div`: strict monotonicity of `ϑ(x) = ln(x ln(1 + a/x))` on
  `(0, ∞)` (Appendix B).
* `binaryLoadOfAssoc`, `scaledPowerOfAssoc`, `lemma_1_load_dominance`,
  `lemma_1_strict_dominance`: Lemma 1 showing full-load (`d_i = 1`) / shut-off (`d_i = 0`)
  dominance for fixed binary user association.
* `theorem_2_optimal_load_binary`: Theorem 2 establishing that every BS operates at binary load
  `d_i* ∈ {0, 1}` at any optimal solution of (`max1_1`).

## Source correspondence

* Theorem 1 & (`eqresour`) (`HetAssociationLong_arxiv_final.tex`, lines 231–249).
* Appendix A (`apend2_1`–`apend2_7`, `HetAssociationLong_arxiv_final.tex`, lines 890–965).
* Reformulation (`AeqObj6a`, `Aeqmax1_3`, `Aeqmax1_3Constant`, lines 985–1023).
* Lemma 1 & Appendix B (`Aeqmax1_3_2`, `HetAssociationLong_arxiv_final.tex`, lines 1026–1066).
* Theorem 2 (`HetAssociationLong_arxiv_final.tex`, lines 250–254).

## Formalization Notes

None.
-/

namespace Papers.arxiv_1710_06587

public section

/-- Priority-proportional resource block allocation `y_{ij}* = ω_j x_{ij} d_i / ∑_l ω_l x_{il}`,
evaluating to `0` when no users are associated with BS `i` (`eqresour`). -/
noncomputable def propAlloc {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d : ι → ℝ) (i : ι) (j : κ) : ℝ :=
  params.priority j * x i j * d i / (∑ l : κ, params.priority l * x i l)

theorem propAlloc_def {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d : ι → ℝ) :
    propAlloc params x d = fun i j ↦
      params.priority j * x i j * d i / (∑ l : κ, params.priority l * x i l) := by
  delta propAlloc
  rfl

@[simp]
lemma propAlloc_apply {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) (d : ι → ℝ) (i : ι) (j : κ) :
    propAlloc params x d i j =
      params.priority j * x i j * d i / (∑ l : κ, params.priority l * x i l) := by
  delta propAlloc
  rfl

/-! ### Auxiliary Helpers -/

private lemma exists_unique_assoc {ι : Type*} [Fintype ι] {f : ι → ℝ}
    (hsum : ∑ i : ι, f i = 1) (hbin : ∀ i, f i = 0 ∨ f i = 1) :
    ∃ b : ι, f b = 1 ∧ ∀ i, i ≠ b → f i = 0 := by
  classical
  have hex : ∃ b : ι, f b = 1 := by
    by_contra h
    push Not at h
    have hzero : ∀ i : ι, f i = 0 := fun i ↦ (hbin i).resolve_right (h i)
    simp [hzero] at hsum
  rcases hex with ⟨b, hb⟩
  refine ⟨b, hb, fun i hib ↦ ?_⟩
  by_contra hne
  have hi1 : f i = 1 := (hbin i).resolve_left hne
  have hnonneg : ∀ k ∈ Finset.univ, 0 ≤ f k := fun k _ ↦ by
    rcases hbin k with hk | hk <;> linarith
  have hpair : f b + f i ≤ ∑ k : ι, f k := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ ({b, i} : Finset ι))
      (fun k _ _ ↦ hnonneg k (Finset.mem_univ k))
    rwa [Finset.sum_pair hib.symm] at hle
  linarith

private lemma priority_weighted_sum_nonneg {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j) (i : ι) :
    0 ≤ ∑ l : κ, params.priority l * x i l :=
  Finset.sum_nonneg fun l _ ↦ mul_nonneg (le_of_lt (params.priority_pos l)) (hx i l)

private lemma priority_weighted_sum_pos {ι κ : Type*} [Fintype κ]
    (params : HetNetParams ι κ) {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    {i : ι} {j : κ} (hxij : 0 < x i j) :
    0 < ∑ l : κ, params.priority l * x i l := by
  have hpos : 0 < params.priority j * x i j := mul_pos (params.priority_pos j) hxij
  have hle : params.priority j * x i j ≤ ∑ l : κ, params.priority l * x i l :=
    Finset.single_le_sum (fun l _ ↦ mul_nonneg (le_of_lt (params.priority_pos l)) (hx i l))
      (Finset.mem_univ j)
  linarith

private lemma log_lt_sub_one_of_pos_of_ne_one {x : ℝ} (hx : 0 < x) (hx1 : x ≠ 1) :
    Real.log x < x - 1 := by
  have hlog : Real.log x ≠ 0 := Real.log_ne_zero.mpr ⟨hx.ne', hx1, by linarith⟩
  have hexp := Real.add_one_lt_exp hlog
  rw [Real.exp_log hx] at hexp
  linarith

private lemma log_eq_sub_one_iff_of_pos {x : ℝ} (hx : 0 < x) :
    Real.log x = x - 1 ↔ x = 1 := by
  constructor
  · intro heq
    by_contra hx1
    exact ne_of_lt (log_lt_sub_one_of_pos_of_ne_one hx hx1) heq
  · rintro rfl
    simp

private lemma active_user_pos_of_feasible {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) {i : ι} {j : κ} (hxij : sol.assoc i j = 1) :
    0 < sol.alloc i j ∧ 0 < load sol.alloc i ∧
      0 < Real.logb 2 (1 + sinr params (load sol.alloc) sol.power i j) ∧
      0 < propAlloc params sol.assoc (load sol.alloc) i j := by
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨hxsum, hd, hp, halloc, hxbin⟩, hrate⟩
  have hxnonneg : ∀ a b, 0 ≤ sol.assoc a b := fun a b ↦ by
    rcases hxbin a b with h | h <;> linarith
  rcases exists_unique_assoc (hxsum j) (fun k ↦ hxbin k j) with ⟨b, hxb1, hxother⟩
  have hbi : b = i := by
    by_contra hne
    have := hxother i (Ne.symm hne)
    linarith
  subst hbi
  have hkb_pos : 0 < params.numBlocks * params.blockBandwidth :=
    mul_pos params.numBlocks_pos params.blockBandwidth_pos
  have hsinr_nonneg : 0 ≤ sinr params (load sol.alloc) sol.power b j :=
    sinr_nonneg params (fun k ↦ (hd k).1) (fun k ↦ (hp k).1) b j
  have hlog_nonneg : 0 ≤ Real.logb 2 (1 + sinr params (load sol.alloc) sol.power b j) :=
    Real.logb_nonneg one_lt_two (by linarith)
  have hr := hrate j
  rw [userRate_def] at hr
  have hsum_old :
      ∑ k : ι, linkRate params sol.alloc (load sol.alloc) sol.power k j =
        linkRate params sol.alloc (load sol.alloc) sol.power b j := by
    rw [Finset.sum_eq_single b]
    · intro k _ hkb
      have hy0 : sol.alloc k j = 0 := by
        have h1 := (halloc k j).1
        have h2 := (halloc k j).2
        linarith [hxother k hkb]
      simp [linkRate_def, hy0]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hsum_old, linkRate_def] at hr
  have hy_pos : 0 < sol.alloc b j := by
    by_contra hle
    push Not at hle
    have hnonpos : params.numBlocks * params.blockBandwidth * sol.alloc b j *
        Real.logb 2 (1 + sinr params (load sol.alloc) sol.power b j) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hkb_pos) hle)
        hlog_nonneg
    linarith
  have hlog_pos : 0 < Real.logb 2 (1 + sinr params (load sol.alloc) sol.power b j) :=
    pos_of_mul_pos_right hr (mul_nonneg (le_of_lt hkb_pos) (le_of_lt hy_pos))
  have hdb_pos : 0 < load sol.alloc b := by
    rw [load_apply]
    exact lt_of_lt_of_le hy_pos
      (Finset.single_le_sum (fun l _ ↦ (halloc b l).1) (Finset.mem_univ j))
  have hSb_pos : 0 < ∑ l : κ, params.priority l * sol.assoc b l :=
    priority_weighted_sum_pos params hxnonneg (by linarith)
  have hystar_pos : 0 < propAlloc params sol.assoc (load sol.alloc) b j := by
    rw [propAlloc_apply, hxij, mul_one]
    exact div_pos (mul_pos (params.priority_pos j) hdb_pos) hSb_pos
  exact ⟨hy_pos, hdb_pos, hlog_pos, hystar_pos⟩

/-! ### Theorem 1: Priority-Proportional Resource Allocation -/

/-- Priority-proportional resource allocation preserves BS load (`apend2_1`b). -/
theorem load_propAlloc {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) (i : ι) :
    load (propAlloc params sol.assoc (load sol.alloc)) i = load sol.alloc i := by
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨_, _, _, halloc, hxbin⟩, _⟩
  have hxnonneg : ∀ a b, 0 ≤ sol.assoc a b := fun a b ↦ by
    rcases hxbin a b with h | h <;> linarith
  set S : ℝ := ∑ l : κ, params.priority l * sol.assoc i l
  have hS_nonneg : 0 ≤ S := priority_weighted_sum_nonneg params hxnonneg i
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hzero_terms : ∀ l : κ, params.priority l * sol.assoc i l = 0 := fun l ↦
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun m _ ↦ mul_nonneg (le_of_lt (params.priority_pos m)) (hxnonneg i m))).mp
        hS0.symm l (Finset.mem_univ l)
    have hx0 : ∀ l : κ, sol.assoc i l = 0 := fun l ↦
      (mul_eq_zero.mp (hzero_terms l)).resolve_left (ne_of_gt (params.priority_pos l))
    have hy0 : ∀ l : κ, sol.alloc i l = 0 := fun l ↦ by
      have h1 := (halloc i l).1
      have h2 := (halloc i l).2
      linarith [hx0 l]
    simp [load_apply, propAlloc_apply, hx0, hy0]
  · rw [load_apply]
    simp only [propAlloc_apply, div_eq_mul_inv, ← Finset.sum_mul]
    rw [mul_right_comm, mul_inv_cancel₀ (ne_of_gt hSpos), one_mul]

/-- Replacing `sol.alloc` with `propAlloc params sol.assoc (load sol.alloc)` preserves
positive-rate feasibility (`apend2_1`). -/
theorem isPositiveRateFeasible_propAlloc {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) :
    IsPositiveRateFeasible params
      { assoc := sol.assoc
        alloc := propAlloc params sol.assoc (load sol.alloc)
        power := sol.power } := by
  have hfeas0 := hfeas
  have hload_eq : ∀ i, load (propAlloc params sol.assoc (load sol.alloc)) i = load sol.alloc i :=
    load_propAlloc hfeas
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas ⊢
  rcases hfeas with ⟨⟨hxsum, hd, hp, _, hxbin⟩, _⟩
  have hxnonneg : ∀ a b, 0 ≤ sol.assoc a b := fun a b ↦ by
    rcases hxbin a b with h | h <;> linarith
  refine ⟨⟨hxsum, ?_, hp, ?_, hxbin⟩, ?_⟩
  · intro i
    rw [hload_eq i]
    exact hd i
  · intro i j
    simp only [propAlloc_apply]
    set S : ℝ := ∑ l : κ, params.priority l * sol.assoc i l
    have hS_nonneg : 0 ≤ S := priority_weighted_sum_nonneg params hxnonneg i
    refine ⟨div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (params.priority_pos j)) (hxnonneg i j))
      (hd i).1) hS_nonneg, ?_⟩
    rcases hxbin i j with hx0 | hx1
    · simp [hx0]
    · rw [hx1, mul_one]
      have hSpos : 0 < S := priority_weighted_sum_pos params hxnonneg (by linarith)
      have hleS : params.priority j ≤ S := by
        simpa [hx1] using Finset.single_le_sum
          (fun l _ ↦ mul_nonneg (le_of_lt (params.priority_pos l)) (hxnonneg i l))
          (Finset.mem_univ j)
      rw [div_le_one hSpos]
      nlinarith [params.priority_pos j, (hd i).2]
  · intro j
    rcases exists_unique_assoc (hxsum j) (fun k ↦ hxbin k j) with ⟨b, hxb1, hxother⟩
    obtain ⟨_, _, hlog_pos, hystar_pos⟩ := active_user_pos_of_feasible hfeas0 hxb1
    have hkb_pos : 0 < params.numBlocks * params.blockBandwidth :=
      mul_pos params.numBlocks_pos params.blockBandwidth_pos
    rw [userRate_def, Finset.sum_eq_single b]
    · rw [linkRate_def]
      have hload_fn : load (propAlloc params sol.assoc (load sol.alloc)) = load sol.alloc :=
        funext hload_eq
      rw [hload_fn]
      exact mul_pos (mul_pos hkb_pos hystar_pos) hlog_pos
    · intro i _ hib
      simp [linkRate_def, propAlloc_apply, hxother i hib]
    · intro hb
      exact absurd (Finset.mem_univ b) hb

private lemma utility_diff_eq_gibbs_sum {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) :
    networkUtility params sol.alloc sol.power -
        networkUtility params (propAlloc params sol.assoc (load sol.alloc)) sol.power =
      (1 / Real.log 2) *
        ∑ i : ι, ∑ j : κ,
          params.priority j * sol.assoc i j *
            Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) := by
  have hfeas0 := hfeas
  have hload_fn : load (propAlloc params sol.assoc (load sol.alloc)) = load sol.alloc :=
    funext (load_propAlloc hfeas)
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨hxsum, _, _, halloc, hxbin⟩, _⟩
  have hkb_pos : 0 < params.numBlocks * params.blockBandwidth :=
    mul_pos params.numBlocks_pos params.blockBandwidth_pos
  rw [networkUtility_def, networkUtility_def, ← Finset.sum_sub_distrib,
    Finset.sum_comm (f := fun i j ↦ params.priority j * sol.assoc i j *
      Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j)),
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases exists_unique_assoc (hxsum j) (fun k ↦ hxbin k j) with ⟨b, hxb1, hxother⟩
  obtain ⟨hy_pos, _, hlog_pos, hystar_pos⟩ := active_user_pos_of_feasible hfeas0 hxb1
  have hrate_j : userRate params sol.alloc (load sol.alloc) sol.power j =
      linkRate params sol.alloc (load sol.alloc) sol.power b j := by
    rw [userRate_def, Finset.sum_eq_single b]
    · intro i _ hib
      have hy0 : sol.alloc i j = 0 := by
        have h1 := (halloc i j).1
        have h2 := (halloc i j).2
        linarith [hxother i hib]
      simp [linkRate_def, hy0]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hrate'_j : userRate params (propAlloc params sol.assoc (load sol.alloc))
      (load (propAlloc params sol.assoc (load sol.alloc))) sol.power j =
      linkRate params (propAlloc params sol.assoc (load sol.alloc)) (load sol.alloc)
        sol.power b j := by
    rw [userRate_def, hload_fn, Finset.sum_eq_single b]
    · intro i _ hib
      simp [linkRate_def, propAlloc_apply, hxother i hib]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  have hinner_rhs :
      ∑ i : ι, params.priority j * sol.assoc i j *
        Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) =
      params.priority j *
        Real.log (sol.alloc b j / propAlloc params sol.assoc (load sol.alloc) b j) := by
    rw [Finset.sum_eq_single b]
    · rw [hxb1, mul_one]
    · intro i _ hib
      simp [hxother i hib]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  rw [hrate_j, hrate'_j, hinner_rhs, ← mul_sub, linkRate_def, linkRate_def]
  set C : ℝ := params.numBlocks * params.blockBandwidth *
    Real.logb 2 (1 + sinr params (load sol.alloc) sol.power b j)
  have hC_pos : 0 < C := mul_pos hkb_pos hlog_pos
  have h1 : params.numBlocks * params.blockBandwidth * sol.alloc b j *
      Real.logb 2 (1 + sinr params (load sol.alloc) sol.power b j) = C * sol.alloc b j := by
    dsimp [C]; ring
  have h2 : params.numBlocks * params.blockBandwidth *
      propAlloc params sol.assoc (load sol.alloc) b j *
      Real.logb 2 (1 + sinr params (load sol.alloc) sol.power b j) =
      C * propAlloc params sol.assoc (load sol.alloc) b j := by
    dsimp [C]; ring
  rw [h1, h2, ← Real.logb_div (mul_ne_zero (ne_of_gt hC_pos) (ne_of_gt hy_pos))
    (mul_ne_zero (ne_of_gt hC_pos) (ne_of_gt hystar_pos)),
    mul_div_mul_left _ _ (ne_of_gt hC_pos), Real.logb]
  ring

private lemma bs_gibbs_term_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) {i : ι} (hdi_pos : 0 < load sol.alloc i)
    (hSi_pos : 0 < ∑ l : κ, params.priority l * sol.assoc i l) (j : κ) :
    params.priority j * sol.assoc i j *
      Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) ≤
    ((∑ l : κ, params.priority l * sol.assoc i l) / load sol.alloc i) * sol.alloc i j -
      params.priority j * sol.assoc i j := by
  have hfeas0 := hfeas
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨_, _, _, halloc, hxbin⟩, _⟩
  rcases hxbin i j with hx0 | hx1
  · have hy0 : sol.alloc i j = 0 := by
      have h1 := (halloc i j).1
      have h2 := (halloc i j).2
      linarith
    simp [hx0, hy0]
  · obtain ⟨hy_pos, _, _, hystar_pos⟩ := active_user_pos_of_feasible hfeas0 hx1
    have hlog_le := Real.log_le_sub_one_of_pos (div_pos hy_pos hystar_pos)
    have hmul := mul_le_mul_of_nonneg_left hlog_le (le_of_lt (params.priority_pos j))
    have hident :
        params.priority j *
          (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j - 1) =
        ((∑ l : κ, params.priority l * sol.assoc i l) / load sol.alloc i) * sol.alloc i j -
          params.priority j := by
      rw [propAlloc_apply, hx1]
      have hω : params.priority j ≠ 0 := ne_of_gt (params.priority_pos j)
      have hd_ne : load sol.alloc i ≠ 0 := ne_of_gt hdi_pos
      have hS_ne : (∑ l : κ, params.priority l * sol.assoc i l) ≠ 0 := ne_of_gt hSi_pos
      field_simp [hω, hd_ne, hS_ne]
    rw [hx1, mul_one]
    linarith

private lemma bs_gibbs_nonpos {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) (i : ι) :
    ∑ j : κ, params.priority j * sol.assoc i j *
      Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) ≤ 0 := by
  have hfeas0 := hfeas
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨_, _, _, _, hxbin⟩, _⟩
  have hxnonneg : ∀ a b, 0 ≤ sol.assoc a b := fun a b ↦ by
    rcases hxbin a b with h | h <;> linarith
  by_cases hex : ∃ j : κ, sol.assoc i j = 1
  · rcases hex with ⟨j₀, hxij₀⟩
    obtain ⟨_, hdi_pos, _, _⟩ := active_user_pos_of_feasible hfeas0 hxij₀
    have hSi_pos : 0 < ∑ l : κ, params.priority l * sol.assoc i l :=
      priority_weighted_sum_pos params hxnonneg (by linarith)
    calc
      ∑ j : κ, params.priority j * sol.assoc i j *
          Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j)
        ≤ ∑ j : κ, (((∑ l : κ, params.priority l * sol.assoc i l) / load sol.alloc i) *
            sol.alloc i j - params.priority j * sol.assoc i j) :=
          Finset.sum_le_sum fun j _ ↦ bs_gibbs_term_le hfeas0 hdi_pos hSi_pos j
      _ = ((∑ l : κ, params.priority l * sol.assoc i l) / load sol.alloc i) *
            (∑ j : κ, sol.alloc i j) - ∑ j : κ, params.priority j * sol.assoc i j := by
          rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      _ = 0 := by
          rw [← load_apply, div_mul_cancel₀ _ (ne_of_gt hdi_pos), sub_self]
  · push Not at hex
    have hx0 : ∀ j : κ, sol.assoc i j = 0 := fun j ↦ (hxbin i j).resolve_right (hex j)
    simp [hx0]

/-- Priority-proportional resource allocation maximizes network utility for fixed association
and transmit power (Gibbs/Jensen dominance, Appendix A). -/
theorem networkUtility_le_propAlloc {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) :
    networkUtility params sol.alloc sol.power ≤
      networkUtility params (propAlloc params sol.assoc (load sol.alloc)) sol.power := by
  have hdiff := utility_diff_eq_gibbs_sum hfeas
  have hsum_nonpos :
      ∑ i : ι, ∑ j : κ,
        params.priority j * sol.assoc i j *
          Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) ≤ 0 :=
    Finset.sum_nonpos fun i _ ↦ bs_gibbs_nonpos hfeas i
  have hpos : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos one_lt_two)
  nlinarith

/-- Equality in Gibbs/Jensen dominance holds iff the resource allocation coincides with
`propAlloc` everywhere (`apend2_7`). -/
theorem networkUtility_eq_propAlloc_iff {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) :
    networkUtility params sol.alloc sol.power =
      networkUtility params (propAlloc params sol.assoc (load sol.alloc)) sol.power ↔
    ∀ i j, sol.alloc i j = propAlloc params sol.assoc (load sol.alloc) i j := by
  constructor
  · intro heq
    have hdiff := utility_diff_eq_gibbs_sum hfeas
    rw [heq, sub_self] at hdiff
    have hpos : 0 < 1 / Real.log 2 := one_div_pos.mpr (Real.log_pos one_lt_two)
    have hsum_zero :
        ∑ i : ι, ∑ j : κ,
          params.priority j * sol.assoc i j *
            Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) = 0 :=
      (mul_eq_zero.mp hdiff.symm).resolve_left (ne_of_gt hpos)
    have hbs_zero : ∀ i : ι,
        ∑ j : κ, params.priority j * sol.assoc i j *
          Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) = 0 := by
      rw [Finset.sum_eq_zero_iff_of_nonpos (fun i _ ↦ bs_gibbs_nonpos hfeas i)] at hsum_zero
      exact fun i ↦ hsum_zero i (Finset.mem_univ i)
    have hfeas0 := hfeas
    rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
    rcases hfeas with ⟨⟨_, _, _, halloc, hxbin⟩, _⟩
    have hxnonneg : ∀ a b, 0 ≤ sol.assoc a b := fun a b ↦ by
      rcases hxbin a b with h | h <;> linarith
    intro i j
    rcases hxbin i j with hx0 | hx1
    · have hy0 : sol.alloc i j = 0 := by
        have h1 := (halloc i j).1
        have h2 := (halloc i j).2
        linarith
      simp [hy0, propAlloc_apply, hx0]
    · obtain ⟨hy_pos, hdi_pos, _, hystar_pos⟩ := active_user_pos_of_feasible hfeas0 hx1
      have hSi_pos : 0 < ∑ l : κ, params.priority l * sol.assoc i l :=
        priority_weighted_sum_pos params hxnonneg (by linarith)
      have hsum_eq :
          ∑ l : κ, params.priority l * sol.assoc i l *
            Real.log (sol.alloc i l / propAlloc params sol.assoc (load sol.alloc) i l) =
          ∑ l : κ, (((∑ m : κ, params.priority m * sol.assoc i m) / load sol.alloc i) *
            sol.alloc i l - params.priority l * sol.assoc i l) := by
        rw [hbs_zero i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← load_apply,
          div_mul_cancel₀ _ (ne_of_gt hdi_pos), sub_self]
      have hterm_eq := (Finset.sum_eq_sum_iff_of_le
        (fun l _ ↦ bs_gibbs_term_le hfeas0 hdi_pos hSi_pos l)).mp hsum_eq j (Finset.mem_univ j)
      have hident_j :
          params.priority j *
            (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j - 1) =
          ((∑ m : κ, params.priority m * sol.assoc i m) / load sol.alloc i) * sol.alloc i j -
            params.priority j := by
        rw [propAlloc_apply, hx1]
        have hω : params.priority j ≠ 0 := ne_of_gt (params.priority_pos j)
        have hd_ne : load sol.alloc i ≠ 0 := ne_of_gt hdi_pos
        have hS_ne : (∑ m : κ, params.priority m * sol.assoc i m) ≠ 0 := ne_of_gt hSi_pos
        field_simp [hω, hd_ne, hS_ne]
      rw [hx1, mul_one, ← hident_j] at hterm_eq
      have hlog_eq : Real.log (sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j) =
          sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j - 1 :=
        mul_left_cancel₀ (ne_of_gt (params.priority_pos j)) hterm_eq
      have hratio_one : sol.alloc i j / propAlloc params sol.assoc (load sol.alloc) i j = 1 :=
        (log_eq_sub_one_iff_of_pos (div_pos hy_pos hystar_pos)).mp hlog_eq
      exact (div_eq_one_iff_eq (ne_of_gt hystar_pos)).mp hratio_one
  · intro h
    have halloc_eq : sol.alloc = propAlloc params sol.assoc (load sol.alloc) :=
      funext fun i ↦ funext fun j ↦ h i j
    rw [← halloc_eq]

/-- **Theorem 1 (`eqresour`)**: Any optimal solution `(x*, y*, p*)` to (`max1_1`) satisfies
`y_{ij}* = ω_j x_{ij}* d_i* / ∑_{l ∈ J} ω_l x_{il}*`. -/
theorem theorem_1_optimal_resource_allocation {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol)
    (hopt : ∀ sol', IsPositiveRateFeasible params sol' →
      networkUtility params sol'.alloc sol'.power ≤ networkUtility params sol.alloc sol.power) :
    ∀ i j, sol.alloc i j = propAlloc params sol.assoc (load sol.alloc) i j := by
  have hle1 := networkUtility_le_propAlloc hfeas
  have hle2 := hopt _ (isPositiveRateFeasible_propAlloc hfeas)
  exact (networkUtility_eq_propAlloc_iff hfeas).mp (le_antisymm hle1 hle2)

/-- Equal-priority specialization of Theorem 1: when `ω_j = ω₀` for all `j`, optimal resource
allocation distributes each BS's load uniformly across its associated users. -/
theorem theorem_1_equal_priority {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ} {ω₀ : ℝ}
    (hω : ∀ j, params.priority j = ω₀)
    (hfeas : IsPositiveRateFeasible params sol)
    (hopt : ∀ sol', IsPositiveRateFeasible params sol' →
      networkUtility params sol'.alloc sol'.power ≤ networkUtility params sol.alloc sol.power) :
    ∀ i j, sol.alloc i j = sol.assoc i j * load sol.alloc i / (∑ l : κ, sol.assoc i l) := by
  intro i j
  rw [theorem_1_optimal_resource_allocation hfeas hopt i j, propAlloc_apply]
  simp only [hω, ← Finset.mul_sum, mul_assoc]
  by_cases hκ : Nonempty κ
  · rcases hκ with ⟨j₀⟩
    have hω₀ : ω₀ ≠ 0 := by
      rw [← hω j₀]
      exact ne_of_gt (params.priority_pos j₀)
    exact mul_div_mul_left _ _ hω₀
  · rw [not_nonempty_iff] at hκ
    simp

/-! ### Objective Reformulation (`AeqObj6a` and `Aeqmax1_3`) -/

/-- Substituting `propAlloc` into `networkUtility` yields `reducedUtility` (`AeqObj6a`). -/
theorem networkUtility_propAlloc_eq_reducedUtility {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol) :
    networkUtility params (propAlloc params sol.assoc (load sol.alloc)) sol.power =
      reducedUtility params sol.assoc (load sol.alloc) sol.power := by
  have hload : load (propAlloc params sol.assoc (load sol.alloc)) = load sol.alloc :=
    funext (load_propAlloc hfeas)
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨hxsum, _, _, _, hxbin⟩, _⟩
  rw [networkUtility_def, reducedUtility_def, hload,
    Finset.sum_comm (f := fun i j ↦ params.priority j * sol.assoc i j *
      Real.logb 2 (params.numBlocks * params.blockBandwidth * params.priority j *
        load sol.alloc i * Real.logb 2 (1 + sinr params (load sol.alloc) sol.power i j) /
        (∑ l : κ, params.priority l * sol.assoc i l)))]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases exists_unique_assoc (hxsum j) (fun k ↦ hxbin k j) with ⟨b, hxb1, hxother⟩
  rw [userRate_def, Finset.sum_eq_single b, Finset.sum_eq_single b]
  · simp only [linkRate_def, propAlloc_apply, hxb1, mul_one]
    ring_nf
  · intro i _ hib
    simp [hxother i hib]
  · intro hb
    exact absurd (Finset.mem_univ b) hb
  · intro i _ hib
    simp [linkRate_def, propAlloc_apply, hxother i hib]
  · intro hb
    exact absurd (Finset.mem_univ b) hb

/-- Association-dependent constant `C` in the reformulated objective (`Aeqmax1_3Constant`). -/
noncomputable def assocConstant {ι κ : Type*} [Fintype ι] [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) : ℝ :=
  ∑ i : ι, ∑ j : κ,
    params.priority j * x i j *
      Real.logb 2
        (params.numBlocks * params.blockBandwidth * params.priority j /
          (∑ l : κ, params.priority l * x i l))

theorem assocConstant_def {ι κ : Type*} [Fintype ι] [Fintype κ]
    (params : HetNetParams ι κ) (x : ι → κ → ℝ) :
    assocConstant params x =
      ∑ i : ι, ∑ j : κ,
        params.priority j * x i j *
          Real.logb 2
            (params.numBlocks * params.blockBandwidth * params.priority j /
              (∑ l : κ, params.priority l * x i l)) := by
  delta assocConstant
  rfl

/-- Splitting `reducedUtility` into the `(d, p)`-dependent objective and `assocConstant`
(`Aeqmax1_3`a) when every active BS has strictly positive load and transmit power. -/
theorem reducedUtility_eq_assocConstant_add {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {params : HetNetParams ι κ} {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hx : ∀ i j, x i j = 0 ∨ x i j = 1) (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 ≤ p i)
    (hactive : ∀ i, (∃ j, x i j = 1) → 0 < d i ∧ 0 < p i) :
    reducedUtility params x d p =
      (∑ i : ι, ∑ j : κ,
        params.priority j * x i j *
          Real.logb 2 (d i * Real.logb 2 (1 + sinr params d p i j))) +
      assocConstant params x := by
  have hxnonneg : ∀ a b, 0 ≤ x a b := fun a b ↦ by
    rcases hx a b with h | h <;> linarith
  rw [reducedUtility_def, assocConstant_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases hx i j with hx0 | hx1
  · simp [hx0]
  · obtain ⟨hdi, hpi⟩ := hactive i ⟨j, hx1⟩
    have hSi_pos : 0 < ∑ l : κ, params.priority l * x i l :=
      priority_weighted_sum_pos params hxnonneg (by linarith)
    have hsinr_pos : 0 < sinr params d p i j := sinr_pos params hd hp hpi j
    have hlog_pos : 0 < Real.logb 2 (1 + sinr params d p i j) :=
      Real.logb_pos one_lt_two (by linarith)
    have hA_pos : 0 < d i * Real.logb 2 (1 + sinr params d p i j) := mul_pos hdi hlog_pos
    have hB_pos : 0 < params.numBlocks * params.blockBandwidth * params.priority j /
        (∑ l : κ, params.priority l * x i l) :=
      div_pos (mul_pos (mul_pos params.numBlocks_pos params.blockBandwidth_pos)
        (params.priority_pos j)) hSi_pos
    have hprod :
        params.numBlocks * params.blockBandwidth * params.priority j * d i *
          Real.logb 2 (1 + sinr params d p i j) / (∑ l : κ, params.priority l * x i l) =
        (d i * Real.logb 2 (1 + sinr params d p i j)) *
          (params.numBlocks * params.blockBandwidth * params.priority j /
            (∑ l : κ, params.priority l * x i l)) := by
      ring
    rw [hprod, Real.logb_mul (ne_of_gt hA_pos) (ne_of_gt hB_pos)]
    ring

/-! ### Lemma 1 and Theorem 2: Binary BS Load Distribution (Appendix B) -/

private lemma aux_func_pos {u : ℝ} (hu : 0 < u) :
    0 < (1 + u) * Real.log (1 + u) - u := by
  have hinv_pos : 0 < (1 + u)⁻¹ := inv_pos.mpr (by linarith)
  have hinv_ne_one : (1 + u)⁻¹ ≠ 1 := by
    intro h
    have hmul := congrArg (· * (1 + u)) h
    rw [inv_mul_cancel₀ (by linarith : 1 + u ≠ 0), one_mul] at hmul
    linarith
  have hlt := log_lt_sub_one_of_pos_of_ne_one hinv_pos hinv_ne_one
  rw [Real.log_inv] at hlt
  have hmul := mul_lt_mul_of_pos_left hlt (by linarith : 0 < 1 + u)
  rw [mul_sub, mul_one, mul_inv_cancel₀ (by linarith : 1 + u ≠ 0)] at hmul
  linarith

private lemma hasDerivAt_log_mul_log_one_add_div {a x : ℝ} (ha : 0 < a) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t * Real.log (1 + a / t)))
      (((1 + a / x) * Real.log (1 + a / x) - a / x) /
        (x * (1 + a / x) * Real.log (1 + a / x))) x := by
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hu_pos : 0 < a / x := div_pos ha hx
  have h1u_pos : 0 < 1 + a / x := by linarith
  have h1u_ne : 1 + a / x ≠ 0 := ne_of_gt h1u_pos
  have hlog_pos : 0 < Real.log (1 + a / x) := Real.log_pos (by linarith)
  have hlog_ne : Real.log (1 + a / x) ≠ 0 := ne_of_gt hlog_pos
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 + a / t) ((0 * x - a * 1) / x ^ 2) x :=
    ((hasDerivAt_const x a).div (hasDerivAt_id x) hx_ne).const_add 1
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.log (1 + a / t))
      (((0 * x - a * 1) / x ^ 2) / (1 + a / x)) x :=
    h1.log h1u_ne
  have h3 : HasDerivAt (fun t : ℝ ↦ t * Real.log (1 + a / t))
      (1 * Real.log (1 + a / x) + x * (((0 * x - a * 1) / x ^ 2) / (1 + a / x))) x :=
    (hasDerivAt_id x).mul h2
  have hprod_pos : 0 < x * Real.log (1 + a / x) := mul_pos hx hlog_pos
  have h4 := h3.log (ne_of_gt hprod_pos)
  convert h4 using 1
  field_simp [hx_ne, h1u_ne, hlog_ne]
  ring

/-- Strict monotonicity of `ϑ(x) = ln(x ln(1 + a/x))` for `a > 0` on `(0, ∞)`
(Appendix B, Lemma 1). -/
theorem strictMonoOn_log_mul_log_one_add_div {a : ℝ} (ha : 0 < a) :
    StrictMonoOn (fun x : ℝ ↦ Real.log (x * Real.log (1 + a / x))) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) ?_ ?_
  · intro x hx
    exact (hasDerivAt_log_mul_log_one_add_div ha hx).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ioi] at hx
    rw [(hasDerivAt_log_mul_log_one_add_div ha hx).deriv]
    have hu_pos : 0 < a / x := div_pos ha hx
    have hnum_pos : 0 < (1 + a / x) * Real.log (1 + a / x) - a / x := aux_func_pos hu_pos
    have hden_pos : 0 < x * (1 + a / x) * Real.log (1 + a / x) :=
      mul_pos (mul_pos hx (by linarith)) (Real.log_pos (by linarith))
    exact div_pos hnum_pos hden_pos

/-- Binary BS load `d_i* = 1` if at least one user is associated with BS `i`, else `0`
(Lemma 1). -/
noncomputable def binaryLoadOfAssoc {ι κ : Type*} (x : ι → κ → ℝ) (i : ι) : ℝ := by
  classical exact if ∃ j : κ, x i j = 1 then 1 else 0

/-- Rescaled BS power `p_i* = d_i p_i` if BS `i` has an associated user, else `0`
(Lemma 1). -/
noncomputable def scaledPowerOfAssoc {ι κ : Type*} (x : ι → κ → ℝ) (d p : ι → ℝ) (i : ι) : ℝ := by
  classical exact if ∃ j : κ, x i j = 1 then d i * p i else 0

lemma binaryLoadOfAssoc_eq_one_of_exists {ι κ : Type*} {x : ι → κ → ℝ} {i : ι}
    (hex : ∃ j : κ, x i j = 1) :
    binaryLoadOfAssoc x i = 1 := by
  unfold binaryLoadOfAssoc
  classical
  split_ifs
  rfl

lemma binaryLoadOfAssoc_eq_zero_of_forall {ι κ : Type*} {x : ι → κ → ℝ} {i : ι}
    (hall : ∀ j : κ, x i j ≠ 1) :
    binaryLoadOfAssoc x i = 0 := by
  unfold binaryLoadOfAssoc
  classical
  split_ifs with h
  · exact absurd h (not_exists.mpr hall)
  · rfl

lemma scaledPowerOfAssoc_eq_of_exists {ι κ : Type*} {x : ι → κ → ℝ} {d p : ι → ℝ} {i : ι}
    (hex : ∃ j : κ, x i j = 1) :
    scaledPowerOfAssoc x d p i = d i * p i := by
  unfold scaledPowerOfAssoc
  classical
  split_ifs
  rfl

lemma scaledPowerOfAssoc_eq_zero_of_forall {ι κ : Type*} {x : ι → κ → ℝ} {d p : ι → ℝ} {i : ι}
    (hall : ∀ j : κ, x i j ≠ 1) :
    scaledPowerOfAssoc x d p i = 0 := by
  unfold scaledPowerOfAssoc
  classical
  split_ifs with h
  · exact absurd h (not_exists.mpr hall)
  · rfl

private lemma a_le_sinr_binaryLoad {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (params : HetNetParams ι κ) {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i) (hp : ∀ i, 0 ≤ p i)
    {i : ι} (hex : ∃ j : κ, x i j = 1) (j : κ) :
    d i * p i * params.gain i j /
      ((∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j) + params.noisePower) ≤
      sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j := by
  have hprod_le : ∀ k : ι,
      binaryLoadOfAssoc x k * scaledPowerOfAssoc x d p k ≤ d k * p k := by
    intro k
    by_cases h : ∃ l : κ, x k l = 1
    · rw [binaryLoadOfAssoc_eq_one_of_exists h, scaledPowerOfAssoc_eq_of_exists h, one_mul]
    · push Not at h
      rw [binaryLoadOfAssoc_eq_zero_of_forall h, scaledPowerOfAssoc_eq_zero_of_forall h, zero_mul]
      exact mul_nonneg (hd k) (hp k)
  have hdenom_le :
      (∑ k ∈ Finset.univ.erase i,
        binaryLoadOfAssoc x k * scaledPowerOfAssoc x d p k * params.gain k j) +
        params.noisePower ≤
      (∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j) + params.noisePower :=
    add_le_add_left (Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hprod_le k) (le_of_lt (params.gain_pos k j))) _
  have hdenom_pos :
      0 < (∑ k ∈ Finset.univ.erase i,
        binaryLoadOfAssoc x k * scaledPowerOfAssoc x d p k * params.gain k j) +
        params.noisePower := by
    refine sinr_denom_pos params (fun k ↦ ?_) (fun k ↦ ?_) i j
    · by_cases h : ∃ l : κ, x k l = 1
      · rw [binaryLoadOfAssoc_eq_one_of_exists h]; exact zero_le_one
      · push Not at h; rw [binaryLoadOfAssoc_eq_zero_of_forall h]
    · by_cases h : ∃ l : κ, x k l = 1
      · rw [scaledPowerOfAssoc_eq_of_exists h]; exact mul_nonneg (hd k) (hp k)
      · push Not at h; rw [scaledPowerOfAssoc_eq_zero_of_forall h]
  rw [sinr_def, scaledPowerOfAssoc_eq_of_exists hex]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (mul_nonneg (hd i) (hp i)) (le_of_lt (params.gain_pos i j)))
    hdenom_pos hdenom_le

private lemma active_logb_term_le_and_eq {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    {params : HetNetParams ι κ} {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ params.maxPower i)
    (hactive : ∀ i, (∃ j, x i j = 1) → 0 < d i ∧ 0 < p i)
    {i : ι} {j : κ} (hxij : x i j = 1) :
    Real.logb 2 (d i * Real.logb 2 (1 + sinr params d p i j)) ≤
      Real.logb 2 (binaryLoadOfAssoc x i *
        Real.logb 2 (1 + sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j)) ∧
    (Real.logb 2 (d i * Real.logb 2 (1 + sinr params d p i j)) =
      Real.logb 2 (binaryLoadOfAssoc x i *
        Real.logb 2 (1 + sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j)) →
      d i = 1 ∧
      sinr params d p i j = sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j) := by
  have hex : ∃ l : κ, x i l = 1 := ⟨j, hxij⟩
  obtain ⟨hdi_pos, hpi_pos⟩ := hactive i hex
  set denom : ℝ := (∑ k ∈ Finset.univ.erase i, d k * p k * params.gain k j) + params.noisePower
  have hdenom_pos : 0 < denom := sinr_denom_pos params (fun k ↦ (hd k).1) (fun k ↦ (hp k).1) i j
  set a : ℝ := d i * p i * params.gain i j / denom
  have ha_pos : 0 < a :=
    div_pos (mul_pos (mul_pos hdi_pos hpi_pos) (params.gain_pos i j)) hdenom_pos
  have hsinr_eq : sinr params d p i j = a / d i := by
    rw [sinr_def]; dsimp [a, denom]; field_simp [ne_of_gt hdi_pos, ne_of_gt hdenom_pos]
  have ha_le_sinrstar :
      a ≤ sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j :=
    a_le_sinr_binaryLoad params (fun k ↦ (hd k).1) (fun k ↦ (hp k).1) hex j
  have hmono := strictMonoOn_log_mul_log_one_add_div ha_pos
  have hstep1 : Real.log (d i * Real.log (1 + a / d i)) ≤ Real.log (1 * Real.log (1 + a / 1)) :=
    hmono.monotoneOn hdi_pos zero_lt_one (hd i).2
  have hlog1a_pos : 0 < Real.log (1 + a) := Real.log_pos (by linarith)
  have hlog1s_pos : 0 < Real.log (1 + sinr params (binaryLoadOfAssoc x)
      (scaledPowerOfAssoc x d p) i j) := Real.log_pos (by linarith)
  have hstep2 : Real.log (1 * Real.log (1 + a / 1)) ≤
      Real.log (1 * Real.log (1 + sinr params (binaryLoadOfAssoc x)
        (scaledPowerOfAssoc x d p) i j)) := by
    rw [div_one, one_mul, one_mul]
    exact Real.log_le_log hlog1a_pos (Real.log_le_log (by linarith) (by linarith))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hrew1 :
      Real.log (d i * (Real.log (1 + sinr params d p i j) / Real.log 2)) =
        Real.log (d i * Real.log (1 + a / d i)) - Real.log (Real.log 2) := by
    rw [hsinr_eq, ← mul_div_assoc, Real.log_div
      (mul_ne_zero (ne_of_gt hdi_pos)
        (ne_of_gt (Real.log_pos (by linarith [div_pos ha_pos hdi_pos]))))
      (ne_of_gt hlog2_pos)]
  have hrew2 :
      Real.log (1 * (Real.log (1 + sinr params (binaryLoadOfAssoc x)
        (scaledPowerOfAssoc x d p) i j) / Real.log 2)) =
      Real.log (1 * Real.log (1 + sinr params (binaryLoadOfAssoc x)
        (scaledPowerOfAssoc x d p) i j)) - Real.log (Real.log 2) := by
    rw [← mul_div_assoc, Real.log_div (mul_ne_zero one_ne_zero (ne_of_gt hlog1s_pos))
      (ne_of_gt hlog2_pos)]
  rw [binaryLoadOfAssoc_eq_one_of_exists hex, Real.logb, Real.logb, Real.logb, Real.logb,
    hrew1, hrew2]
  refine ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hlog2_pos), fun heq ↦ ?_⟩
  have hlog_tot :
      Real.log (d i * Real.log (1 + a / d i)) - Real.log (Real.log 2) =
      Real.log (1 * Real.log (1 + sinr params (binaryLoadOfAssoc x)
        (scaledPowerOfAssoc x d p) i j)) - Real.log (Real.log 2) :=
    mul_right_cancel₀ (inv_ne_zero (ne_of_gt hlog2_pos))
      (by simpa [div_eq_mul_inv] using heq)
  have h1_eq : Real.log (d i * Real.log (1 + a / d i)) = Real.log (1 * Real.log (1 + a / 1)) := by
    linarith
  have h2_eq : Real.log (1 * Real.log (1 + a / 1)) =
      Real.log (1 * Real.log (1 + sinr params (binaryLoadOfAssoc x)
        (scaledPowerOfAssoc x d p) i j)) := by
    linarith
  have hdi_one : d i = 1 := by
    by_contra hne
    exact ne_of_lt (hmono hdi_pos zero_lt_one (lt_of_le_of_ne (hd i).2 hne)) h1_eq
  rw [div_one, one_mul, one_mul] at h2_eq
  have ha_eq : a = sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j := by
    have h3 := (Real.log_injOn_pos hlog1a_pos hlog1s_pos) h2_eq
    have h4 := (Real.log_injOn_pos (add_pos zero_lt_one ha_pos)
      (add_pos zero_lt_one (lt_of_lt_of_le ha_pos ha_le_sinrstar))) h3
    linarith
  refine ⟨hdi_one, ?_⟩
  rw [hsinr_eq, hdi_one, div_one, ha_eq]

/-- **Lemma 1 (Weak Dominance)**: For fixed binary association `x`, replacing `(d, p)` by
`(binaryLoadOfAssoc x, scaledPowerOfAssoc x d p)` never decreases `reducedUtility`. -/
theorem lemma_1_load_dominance {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hx_bin : ∀ i j, x i j = 0 ∨ x i j = 1)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ params.maxPower i)
    (hactive : ∀ i, (∃ j, x i j = 1) → 0 < d i ∧ 0 < p i) :
    reducedUtility params x d p ≤
      reducedUtility params x (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) := by
  have hdstar_nonneg : ∀ i, 0 ≤ binaryLoadOfAssoc x i := fun i ↦ by
    by_cases h : ∃ j, x i j = 1
    · rw [binaryLoadOfAssoc_eq_one_of_exists h]; exact zero_le_one
    · push Not at h; rw [binaryLoadOfAssoc_eq_zero_of_forall h]
  have hpstar_nonneg : ∀ i, 0 ≤ scaledPowerOfAssoc x d p i := fun i ↦ by
    by_cases h : ∃ j, x i j = 1
    · rw [scaledPowerOfAssoc_eq_of_exists h]; exact mul_nonneg (hd i).1 (hp i).1
    · push Not at h; rw [scaledPowerOfAssoc_eq_zero_of_forall h]
  have hactive' : ∀ i, (∃ j, x i j = 1) →
      0 < binaryLoadOfAssoc x i ∧ 0 < scaledPowerOfAssoc x d p i := by
    intro i hex
    obtain ⟨hdi, hpi⟩ := hactive i hex
    rw [binaryLoadOfAssoc_eq_one_of_exists hex, scaledPowerOfAssoc_eq_of_exists hex]
    exact ⟨zero_lt_one, mul_pos hdi hpi⟩
  rw [reducedUtility_eq_assocConstant_add hx_bin (fun i ↦ (hd i).1) (fun i ↦ (hp i).1) hactive,
    reducedUtility_eq_assocConstant_add hx_bin hdstar_nonneg hpstar_nonneg hactive']
  refine add_le_add_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_) _
  rcases hx_bin i j with hx0 | hx1
  · simp [hx0]
  · simp only [hx1, mul_one]
    exact mul_le_mul_of_nonneg_left
      (active_logb_term_le_and_eq hd hp hactive hx1).1 (le_of_lt (params.priority_pos j))

/-- **Lemma 1 (Strict Dominance / Equality Characterization)**: Equality in
`lemma_1_load_dominance` holds iff every active BS operates at full load `d_i = 1` and
every inactive BS has zero effective interference `d_i p_i = 0`. -/
theorem lemma_1_strict_dominance {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [Nonempty κ] {params : HetNetParams ι κ} {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hx_sum : ∀ j, ∑ i : ι, x i j = 1) (hx_bin : ∀ i j, x i j = 0 ∨ x i j = 1)
    (hd : ∀ i, 0 ≤ d i ∧ d i ≤ 1) (hp : ∀ i, 0 ≤ p i ∧ p i ≤ params.maxPower i)
    (hactive : ∀ i, (∃ j, x i j = 1) → 0 < d i ∧ 0 < p i) :
    reducedUtility params x d p =
      reducedUtility params x (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) ↔
    (∀ i, (∃ j, x i j = 1) → d i = 1) ∧ (∀ i, (∀ j, x i j = 0) → d i * p i = 0) := by
  have hdstar_nonneg : ∀ i, 0 ≤ binaryLoadOfAssoc x i := fun i ↦ by
    by_cases h : ∃ j, x i j = 1
    · rw [binaryLoadOfAssoc_eq_one_of_exists h]; exact zero_le_one
    · push Not at h; rw [binaryLoadOfAssoc_eq_zero_of_forall h]
  have hpstar_nonneg : ∀ i, 0 ≤ scaledPowerOfAssoc x d p i := fun i ↦ by
    by_cases h : ∃ j, x i j = 1
    · rw [scaledPowerOfAssoc_eq_of_exists h]; exact mul_nonneg (hd i).1 (hp i).1
    · push Not at h; rw [scaledPowerOfAssoc_eq_zero_of_forall h]
  have hactive' : ∀ i, (∃ j, x i j = 1) →
      0 < binaryLoadOfAssoc x i ∧ 0 < scaledPowerOfAssoc x d p i := by
    intro i hex
    obtain ⟨hdi, hpi⟩ := hactive i hex
    rw [binaryLoadOfAssoc_eq_one_of_exists hex, scaledPowerOfAssoc_eq_of_exists hex]
    exact ⟨zero_lt_one, mul_pos hdi hpi⟩
  constructor
  · intro heq
    rw [reducedUtility_eq_assocConstant_add hx_bin (fun i ↦ (hd i).1) (fun i ↦ (hp i).1) hactive,
      reducedUtility_eq_assocConstant_add hx_bin hdstar_nonneg hpstar_nonneg hactive'] at heq
    have hsum_eq := add_right_cancel heq
    have hpair_le : ∀ i : ι, ∀ j : κ,
        params.priority j * x i j *
          Real.logb 2 (d i * Real.logb 2 (1 + sinr params d p i j)) ≤
        params.priority j * x i j *
          Real.logb 2 (binaryLoadOfAssoc x i *
            Real.logb 2
              (1 + sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j)) := by
      intro i j
      rcases hx_bin i j with hx0 | hx1
      · simp [hx0]
      · simp only [hx1, mul_one]
        exact mul_le_mul_of_nonneg_left
          (active_logb_term_le_and_eq hd hp hactive hx1).1 (le_of_lt (params.priority_pos j))
    have hbs_eq := (Finset.sum_eq_sum_iff_of_le
      (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair_le i j)).mp hsum_eq
    have hactive_pair_eq : ∀ i j, x i j = 1 →
        d i = 1 ∧
        sinr params d p i j = sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j := by
      intro i j hxij
      have ht := (Finset.sum_eq_sum_iff_of_le (fun l _ ↦ hpair_le i l)).mp
        (hbs_eq i (Finset.mem_univ i)) j (Finset.mem_univ j)
      simp only [hxij, mul_one] at ht
      exact (active_logb_term_le_and_eq hd hp hactive hxij).2
        (mul_left_cancel₀ (ne_of_gt (params.priority_pos j)) ht)
    refine ⟨fun i ⟨j, hxij⟩ ↦ (hactive_pair_eq i j hxij).1, ?_⟩
    intro k hkinactive
    rcases ‹Nonempty κ› with ⟨j₀⟩
    rcases exists_unique_assoc (hx_sum j₀) (fun i ↦ hx_bin i j₀) with ⟨i₀, hxi₀j₀, _⟩
    have hki₀ : k ≠ i₀ := by
      rintro rfl
      linarith [hkinactive j₀]
    obtain ⟨_, hsinr_eq⟩ := hactive_pair_eq i₀ j₀ hxi₀j₀
    have hex_i₀ : ∃ l : κ, x i₀ l = 1 := ⟨j₀, hxi₀j₀⟩
    have hdi₀_one : d i₀ = 1 := (hactive_pair_eq i₀ j₀ hxi₀j₀).1
    obtain ⟨_, hpi₀_pos⟩ := hactive i₀ hex_i₀
    rw [sinr_def, sinr_def, scaledPowerOfAssoc_eq_of_exists hex_i₀, hdi₀_one, one_mul] at hsinr_eq
    have hnum_ne : p i₀ * params.gain i₀ j₀ ≠ 0 :=
      ne_of_gt (mul_pos hpi₀_pos (params.gain_pos i₀ j₀))
    have hdenom1_pos :
        0 < (∑ m ∈ Finset.univ.erase i₀, d m * p m * params.gain m j₀) + params.noisePower :=
      sinr_denom_pos params (fun m ↦ (hd m).1) (fun m ↦ (hp m).1) i₀ j₀
    have hdenom2_pos :
        0 < (∑ m ∈ Finset.univ.erase i₀,
          binaryLoadOfAssoc x m * scaledPowerOfAssoc x d p m * params.gain m j₀) +
          params.noisePower :=
      sinr_denom_pos params hdstar_nonneg hpstar_nonneg i₀ j₀
    have hdenom_eq :
        (∑ m ∈ Finset.univ.erase i₀, d m * p m * params.gain m j₀) + params.noisePower =
        (∑ m ∈ Finset.univ.erase i₀,
          binaryLoadOfAssoc x m * scaledPowerOfAssoc x d p m * params.gain m j₀) +
          params.noisePower :=
      mul_left_cancel₀ hnum_ne
        ((div_eq_div_iff (ne_of_gt hdenom1_pos) (ne_of_gt hdenom2_pos)).mp hsinr_eq).symm
    have hsum_er_eq :
        ∑ m ∈ Finset.univ.erase i₀,
          binaryLoadOfAssoc x m * scaledPowerOfAssoc x d p m * params.gain m j₀ =
        ∑ m ∈ Finset.univ.erase i₀, d m * p m * params.gain m j₀ :=
      (add_right_cancel hdenom_eq).symm
    have hprod_le : ∀ m ∈ Finset.univ.erase i₀,
        binaryLoadOfAssoc x m * scaledPowerOfAssoc x d p m * params.gain m j₀ ≤
          d m * p m * params.gain m j₀ := by
      intro m _
      refine mul_le_mul_of_nonneg_right ?_ (le_of_lt (params.gain_pos m j₀))
      by_cases h : ∃ l : κ, x m l = 1
      · rw [binaryLoadOfAssoc_eq_one_of_exists h, scaledPowerOfAssoc_eq_of_exists h, one_mul]
      · push Not at h
        rw [binaryLoadOfAssoc_eq_zero_of_forall h, scaledPowerOfAssoc_eq_zero_of_forall h, zero_mul]
        exact mul_nonneg (hd m).1 (hp m).1
    have hk_term := (Finset.sum_eq_sum_iff_of_le hprod_le).mp hsum_er_eq k
      (Finset.mem_erase.mpr ⟨hki₀, Finset.mem_univ k⟩)
    have hkin_ne : ∀ l : κ, x k l ≠ 1 := fun l h1 ↦ by linarith [hkinactive l]
    rw [binaryLoadOfAssoc_eq_zero_of_forall hkin_ne, zero_mul, zero_mul] at hk_term
    exact (mul_eq_zero.mp hk_term.symm).resolve_right (ne_of_gt (params.gain_pos k j₀))
  · rintro ⟨hd1, hdp0⟩
    have hprod_eq : ∀ k : ι,
        binaryLoadOfAssoc x k * scaledPowerOfAssoc x d p k = d k * p k := by
      intro k
      by_cases h : ∃ l : κ, x k l = 1
      · rw [binaryLoadOfAssoc_eq_one_of_exists h, scaledPowerOfAssoc_eq_of_exists h, one_mul]
      · push Not at h
        have h0 : ∀ l : κ, x k l = 0 := fun l ↦ (hx_bin k l).resolve_right (h l)
        rw [binaryLoadOfAssoc_eq_zero_of_forall h, scaledPowerOfAssoc_eq_zero_of_forall h, zero_mul,
          hdp0 k h0]
    rw [reducedUtility_eq_assocConstant_add hx_bin (fun i ↦ (hd i).1) (fun i ↦ (hp i).1) hactive,
      reducedUtility_eq_assocConstant_add hx_bin hdstar_nonneg hpstar_nonneg hactive']
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rcases hx_bin i j with hx0 | hx1
    · simp [hx0]
    · have hex : ∃ l : κ, x i l = 1 := ⟨j, hx1⟩
      have hsinr_eq :
          sinr params d p i j =
            sinr params (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) i j := by
        rw [sinr_def, sinr_def, scaledPowerOfAssoc_eq_of_exists hex, hd1 i hex, one_mul]
        simp only [hprod_eq]
      rw [binaryLoadOfAssoc_eq_one_of_exists hex, hd1 i hex, hsinr_eq]

private lemma isBinaryReducedFeasible_binaryLoadOfAssoc {ι κ : Type*} [Fintype ι]
    {params : HetNetParams ι κ} {x : ι → κ → ℝ} {d p : ι → ℝ}
    (hfeas : IsBinaryReducedFeasible params x d p) :
    IsBinaryReducedFeasible params x (binaryLoadOfAssoc x) (scaledPowerOfAssoc x d p) := by
  rw [isBinaryReducedFeasible_def, isReducedFeasible_def] at hfeas ⊢
  rcases hfeas with ⟨⟨hxsum, hd, hp, hxnonneg⟩, hxbin⟩
  refine ⟨⟨hxsum, ?_, ?_, hxnonneg⟩, hxbin⟩
  · intro i
    by_cases h : ∃ j : κ, x i j = 1
    · rw [binaryLoadOfAssoc_eq_one_of_exists h]; exact ⟨zero_le_one, le_rfl⟩
    · push Not at h; rw [binaryLoadOfAssoc_eq_zero_of_forall h]; exact ⟨le_rfl, zero_le_one⟩
  · intro i
    by_cases h : ∃ j : κ, x i j = 1
    · rw [scaledPowerOfAssoc_eq_of_exists h]
      refine ⟨mul_nonneg (hd i).1 (hp i).1, ?_⟩
      calc d i * p i ≤ 1 * params.maxPower i :=
            mul_le_mul (hd i).2 (hp i).2 (hp i).1 zero_le_one
        _ = params.maxPower i := one_mul _
    · push Not at h
      rw [scaledPowerOfAssoc_eq_zero_of_forall h]
      exact ⟨le_rfl, le_of_lt (params.maxPower_pos i)⟩

/-- **Theorem 2**: At any optimal solution `(x*, y*, p*)` of (`max1_1`), every BS operates
at binary load `d_i* = ∑_j y_{ij}* ∈ {0, 1}`, with `d_i* = 1` iff BS `i` serves at least
one user. -/
theorem theorem_2_optimal_load_binary {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    {params : HetNetParams ι κ} {sol : JointAllocation ι κ}
    (hfeas : IsPositiveRateFeasible params sol)
    (hopt : ∀ sol', IsPositiveRateFeasible params sol' →
      networkUtility params sol'.alloc sol'.power ≤ networkUtility params sol.alloc sol.power) :
    (∀ i, load sol.alloc i = 1 ↔ ∃ j, sol.assoc i j = 1) ∧
    (∀ i, load sol.alloc i = 0 ∨ load sol.alloc i = 1) := by
  have hfeas0 := hfeas
  rw [isPositiveRateFeasible_def, isFeasible_def] at hfeas
  rcases hfeas with ⟨⟨hxsum, hd, hp, halloc, hxbin⟩, hrate⟩
  have hxnonneg : ∀ a b, 0 ≤ sol.assoc a b := fun a b ↦ by
    rcases hxbin a b with h | h <;> linarith
  have hactive : ∀ i, (∃ j, sol.assoc i j = 1) → 0 < load sol.alloc i ∧ 0 < sol.power i := by
    intro i ⟨j, hxij⟩
    obtain ⟨_, hdi_pos, _, _⟩ := active_user_pos_of_feasible hfeas0 hxij
    rcases exists_unique_assoc (hxsum j) (fun k ↦ hxbin k j) with ⟨b, hxb1, hxother⟩
    have hbi : b = i := by
      by_contra hne
      have := hxother i (Ne.symm hne)
      linarith
    subst hbi
    have hr := hrate j
    rw [userRate_def, Finset.sum_eq_single b] at hr
    · rw [linkRate_def] at hr
      have hpb_pos : 0 < sol.power b := by
        by_contra hle
        push Not at hle
        have hp0 : sol.power b = 0 := le_antisymm hle (hp b).1
        have hsinr0 : sinr params (load sol.alloc) sol.power b j = 0 := by
          simp [sinr_def, hp0]
        rw [hsinr0, add_zero, Real.logb_one, mul_zero] at hr
        linarith
      exact ⟨hdi_pos, hpb_pos⟩
    · intro k _ hkb
      have hy0 : sol.alloc k j = 0 := by
        have h1 := (halloc k j).1
        have h2 := (halloc k j).2
        linarith [hxother k hkb]
      simp [linkRate_def, hy0]
    · intro hb
      exact absurd (Finset.mem_univ b) hb
  let dstar : ι → ℝ := binaryLoadOfAssoc sol.assoc
  let pstar : ι → ℝ := scaledPowerOfAssoc sol.assoc (load sol.alloc) sol.power
  let solstar : JointAllocation ι κ :=
    { assoc := sol.assoc
      alloc := propAlloc params sol.assoc dstar
      power := pstar }
  have hload_solstar : ∀ i, load solstar.alloc i = dstar i := by
    intro i
    dsimp [solstar, dstar]
    by_cases hex : ∃ j : κ, sol.assoc i j = 1
    · rcases hex with ⟨j, hxij⟩
      have hSi_pos : 0 < ∑ l : κ, params.priority l * sol.assoc i l :=
        priority_weighted_sum_pos params hxnonneg (by linarith)
      rw [binaryLoadOfAssoc_eq_one_of_exists ⟨j, hxij⟩, load_apply]
      simp only [propAlloc_apply, div_eq_mul_inv, ← Finset.sum_mul]
      rw [binaryLoadOfAssoc_eq_one_of_exists ⟨j, hxij⟩, mul_one]
      exact mul_inv_cancel₀ (ne_of_gt hSi_pos)
    · push Not at hex
      have hx0 : ∀ l : κ, sol.assoc i l = 0 := fun l ↦ (hxbin i l).resolve_right (hex l)
      rw [binaryLoadOfAssoc_eq_zero_of_forall hex, load_apply]
      simp [propAlloc_apply, hx0]
  have hred_feas := isBinaryReducedFeasible_binaryLoadOfAssoc
    (x := sol.assoc) (d := load sol.alloc) (p := sol.power)
    (by
      rw [isBinaryReducedFeasible_def, isReducedFeasible_def]
      exact ⟨⟨hxsum, hd, hp, hxnonneg⟩, hxbin⟩)
  rw [isBinaryReducedFeasible_def, isReducedFeasible_def] at hred_feas
  have hsolstar_feas : IsPositiveRateFeasible params solstar := by
    rw [isPositiveRateFeasible_def, isFeasible_def]
    rcases hred_feas with ⟨⟨_, hdstar, hpstar, _⟩, _⟩
    refine ⟨⟨hxsum, ?_, hpstar, ?_, hxbin⟩, ?_⟩
    · intro i; rw [hload_solstar i]; exact hdstar i
    · intro i j
      dsimp [solstar]
      simp only [propAlloc_apply]
      set S : ℝ := ∑ l : κ, params.priority l * sol.assoc i l
      have hS_nonneg : 0 ≤ S := priority_weighted_sum_nonneg params hxnonneg i
      refine ⟨div_nonneg (mul_nonneg (mul_nonneg (le_of_lt (params.priority_pos j)) (hxnonneg i j))
        (hdstar i).1) hS_nonneg, ?_⟩
      rcases hxbin i j with hx0 | hx1
      · simp [hx0]
      · rw [hx1, mul_one]
        have hSpos : 0 < S := priority_weighted_sum_pos params hxnonneg (by linarith)
        have hleS : params.priority j ≤ S := by
          simpa [hx1] using Finset.single_le_sum
            (fun l _ ↦ mul_nonneg (le_of_lt (params.priority_pos l)) (hxnonneg i l))
            (Finset.mem_univ j)
        rw [div_le_one hSpos]
        nlinarith [params.priority_pos j, (hdstar i).2]
    · intro j
      rcases exists_unique_assoc (hxsum j) (fun k ↦ hxbin k j) with ⟨b, hxb1, hxother⟩
      obtain ⟨hdb_pos, hpb_pos⟩ := hactive b ⟨j, hxb1⟩
      have hSb_pos : 0 < ∑ l : κ, params.priority l * sol.assoc b l :=
        priority_weighted_sum_pos params hxnonneg (by linarith)
      have hkb_pos : 0 < params.numBlocks * params.blockBandwidth :=
        mul_pos params.numBlocks_pos params.blockBandwidth_pos
      have hystar_pos : 0 < solstar.alloc b j := by
        dsimp [solstar, dstar]
        rw [propAlloc_apply, hxb1, mul_one, binaryLoadOfAssoc_eq_one_of_exists ⟨j, hxb1⟩, mul_one]
        exact div_pos (params.priority_pos j) hSb_pos
      have hpstar_pos : 0 < solstar.power b := by
        dsimp [solstar, pstar]
        rw [scaledPowerOfAssoc_eq_of_exists ⟨j, hxb1⟩]
        exact mul_pos hdb_pos hpb_pos
      have hsinr_star_pos :
          0 < sinr params (load solstar.alloc) solstar.power b j :=
        sinr_pos params (fun k ↦ by rw [hload_solstar k]; exact (hdstar k).1)
          (fun k ↦ (hpstar k).1) hpstar_pos j
      have hlog_pos : 0 < Real.logb 2 (1 + sinr params (load solstar.alloc) solstar.power b j) :=
        Real.logb_pos one_lt_two (by linarith)
      rw [userRate_def, Finset.sum_eq_single b]
      · rw [linkRate_def]
        exact mul_pos (mul_pos hkb_pos hystar_pos) hlog_pos
      · intro i _ hib
        dsimp [solstar]
        simp [linkRate_def, propAlloc_apply, hxother i hib]
      · intro hb
        exact absurd (Finset.mem_univ b) hb
  have hutil_orig :
      networkUtility params sol.alloc sol.power =
        reducedUtility params sol.assoc (load sol.alloc) sol.power := by
    have halloc_eq : sol.alloc = propAlloc params sol.assoc (load sol.alloc) :=
      funext fun i ↦ funext fun j ↦ theorem_1_optimal_resource_allocation hfeas0 hopt i j
    conv_lhs => rw [halloc_eq]
    exact networkUtility_propAlloc_eq_reducedUtility hfeas0
  have hutil_star :
      networkUtility params solstar.alloc solstar.power =
        reducedUtility params sol.assoc dstar pstar := by
    have hload_fn : load solstar.alloc = dstar := funext hload_solstar
    have h1 := networkUtility_propAlloc_eq_reducedUtility hsolstar_feas
    have halloc_star : propAlloc params solstar.assoc (load solstar.alloc) = solstar.alloc := by
      dsimp [solstar]; rw [hload_fn]
    rw [halloc_star, hload_fn] at h1
    exact h1
  have hred_le1 := lemma_1_load_dominance hxbin hd hp hactive
  have hred_le2 :
      reducedUtility params sol.assoc dstar pstar ≤
        reducedUtility params sol.assoc (load sol.alloc) sol.power := by
    rw [← hutil_star, ← hutil_orig]
    exact hopt solstar hsolstar_feas
  have hred_eq :
      reducedUtility params sol.assoc (load sol.alloc) sol.power =
        reducedUtility params sol.assoc dstar pstar :=
    le_antisymm hred_le1 hred_le2
  have hiff : ∀ i, load sol.alloc i = 1 ↔ ∃ j, sol.assoc i j = 1 := by
    intro i
    constructor
    · intro hd1
      by_contra hno
      push Not at hno
      have hx0 : ∀ j, sol.assoc i j = 0 := fun j ↦ (hxbin i j).resolve_right (hno j)
      have hy0 : ∀ j, sol.alloc i j = 0 := fun j ↦ by
        have h1 := (halloc i j).1
        have h2 := (halloc i j).2
        linarith [hx0 j]
      have hd0 : load sol.alloc i = 0 := by simp [load_apply, hy0]
      linarith
    · intro hex
      rcases hex with ⟨j₀, hj₀⟩
      have : Nonempty κ := ⟨j₀⟩
      exact ((lemma_1_strict_dominance hxsum hxbin hd hp hactive).mp hred_eq).1 i ⟨j₀, hj₀⟩
  refine ⟨hiff, fun i ↦ ?_⟩
  by_cases hex : ∃ j, sol.assoc i j = 1
  · exact Or.inr ((hiff i).mpr hex)
  · push Not at hex
    have hx0 : ∀ j, sol.assoc i j = 0 := fun j ↦ (hxbin i j).resolve_right (hex j)
    have hy0 : ∀ j, sol.alloc i j = 0 := fun j ↦ by
      have h1 := (halloc i j).1
      have h2 := (halloc i j).2
      linarith [hx0 j]
    exact Or.inl (by simp [load_apply, hy0])

end

end Papers.arxiv_1710_06587
