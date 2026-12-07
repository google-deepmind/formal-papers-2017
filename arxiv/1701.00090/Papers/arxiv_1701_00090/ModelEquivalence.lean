module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Felix T. S. Chan, Stephen Karungaru,
   Kenji Terada, Zuren Feng, and Liangjun Ke, "Two-stage robust optimization for orienteering
   problem with stochastic weights", arXiv:1701.00090 (v3), https://arxiv.org/abs/1701.00090.
   Original paper copyright (c) 2016–2017 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00090.TwoStageConcurrent
public import Papers.arxiv_1701_00090.TwoStageSequential

/-!
# Equivalence of Sequential and Concurrent Robust Orienteering Models

Formalization of Section 4.3 of Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren
Feng, and Liangjun Ke, *Two-stage robust optimization for orienteering problem with stochastic
weights* (`2ro.tex`, `arXiv:1701.00090v3`):

- Recourse alignment between Forward Checking (`Algorithm 1`) / `Recourse-Sequential`
  (`\label{eq:rs}`) and Backward Checking (`Algorithm 2`) / `Recourse-Concurrent` (`\label{eq:rc}`)
  under the depot triangle inequality.
- Equivalence between `Static-Sequential` (`\label{sro:1}`) and `Static-Concurrent`
  (`\label{sro:2}`) under box uncertainty (Theorem 3, `\label{thm:4}`), via constructive
  feasible and optimal solution maps.
- Equivalence between `Two-stage-Sequential` (`\label{2ro:1}`) and `Two-stage-Concurrent`
  (`\label{2roc:1}`) (Corollary 1, `\label{cor:1}`), unifying all four robust models and their
  Euclidean specialization.

## Main declarations

- **Recourse alignment**: `Orienteering.forwardCheckingCutoff_eq_succ_backwardCheckingIndex`,
  `Orienteering.forwardCheckingRecourse_eq_repairedBackwardCheckingRecourse`,
  `Orienteering.rsValue_eq_rcValue_of_triangle`.
- **Static equivalence (Theorem 3, `\label{thm:4}`)**:
  `Orienteering.exists_isStaticConcFeasible_of_isStaticSeqFeasible_box`,
  `Orienteering.exists_isStaticSeqFeasible_of_isStaticConcFeasible_box`,
  `Orienteering.staticSeqOptVal_box_eq_staticConcOptVal`,
  `Orienteering.IsStaticSeqOptimal.exists_isStaticConcOptimal_box`,
  `Orienteering.IsStaticConcOptimal.exists_isStaticSeqOptimal_box`.
- **Two-stage & four-model equivalence (Corollary 1, `\label{cor:1}`)**:
  `Orienteering.twoStageSeqObj_box_eq_twoStageConcObj`,
  `Orienteering.twoStageSeqOptVal_box_eq_twoStageConcOptVal`,
  `Orienteering.isTwoStageSeqOptimal_box_iff_isTwoStageConcOptimal`,
  `Orienteering.fourModelOptVal_eq_box`,
  `Orienteering.fourModelOptVal_eq_box_euclidean`.
- **Non-vacuity witness**: `Orienteering.exists_fourModel_equivalence_fin2`.

## Source correspondence

- Section 4.3 (Theorem 3, `\label{thm:4}`):
  `Orienteering.exists_isStaticConcFeasible_of_isStaticSeqFeasible_box`,
  `Orienteering.exists_isStaticSeqFeasible_of_isStaticConcFeasible_box`,
  `Orienteering.staticSeqOptVal_box_eq_staticConcOptVal`,
  `Orienteering.IsStaticSeqOptimal.exists_isStaticConcOptimal_box`,
  `Orienteering.IsStaticConcOptimal.exists_isStaticSeqOptimal_box`.
- Section 4.3 (Corollary 1, `\label{cor:1}`, and four-model summary):
  `Orienteering.twoStageSeqObj_box_eq_twoStageConcObj`,
  `Orienteering.twoStageSeqOptVal_box_eq_twoStageConcOptVal`,
  `Orienteering.isTwoStageSeqOptimal_box_iff_isTwoStageConcOptimal`,
  `Orienteering.fourModelOptVal_eq_box`,
  `Orienteering.fourModelOptVal_eq_box_euclidean`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

/-! ### Recourse alignment under depot triangle inequality -/

section RecourseAlignment

/-- Under the depot triangle inequality on `dBar` and `dBar ≤ d`, the Forward Checking cutoff on
any nonempty customer list `T` equals `backwardCheckingIndex d dBar L T + 1`. -/
theorem forwardCheckingCutoff_eq_succ_backwardCheckingIndex {N : Type*}
    {d dBar : Option N → Option N → ℝ}
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hle : ∀ a b : Option N, dBar a b ≤ d a b) (L : ℝ) {T : List N} (hne : T ≠ []) :
    forwardCheckingCutoff d dBar L T = backwardCheckingIndex d dBar L T + 1 := by
  set b := backwardCheckingIndex d dBar L T
  have hb_le : b ≤ T.length := backwardCheckingIndex_le_length d dBar L T
  have hTpos : 1 ≤ T.length := List.length_pos_of_ne_nil hne
  by_cases hlast : tourPrefixReturnLength d dBar T T.length ≤ L
  · have hb_eq : b = T.length :=
      le_antisymm hb_le (le_backwardCheckingIndex hTpos le_rfl hlast)
    have hcut : forwardCheckingCutoff d dBar L T = T.length + 1 :=
      forwardCheckingCutoff_eq_succ_iff.mpr fun k hk ↦
        (tourPrefixReturnLength_le_of_le htri hle (Finset.mem_Icc.mp hk).1
          (Finset.mem_Icc.mp hk).2 le_rfl).trans hlast
    rw [hcut, hb_eq]
  · have hlast_lt : L < tourPrefixReturnLength d dBar T T.length := lt_of_not_ge hlast
    by_cases hb0 : b = 0
    · have hprev := backwardCheckingIndex_eq_zero_iff.mp hb0
      rw [hb0, forwardCheckingCutoff_eq_of_first_violation (by decide) hTpos
        (hprev 1 (by decide) hTpos) fun j hj1 hj2 ↦ by omega]
    · have hb_pos : 1 ≤ b := Nat.pos_of_ne_zero hb0
      have hb_ret : tourPrefixReturnLength d dBar T b ≤ L :=
        tourPrefixReturnLength_backwardCheckingIndex_le hb_pos
      have hb_lt_len : b < T.length :=
        lt_of_le_of_ne hb_le fun hEq ↦ hlast_lt.not_ge (hEq ▸ hb_ret)
      have hsucc_gt : L < tourPrefixReturnLength d dBar T (b + 1) := by
        by_contra hle_succ
        have hle_b := le_backwardCheckingIndex (by omega) hb_lt_len (not_lt.mp hle_succ)
        omega
      exact forwardCheckingCutoff_eq_of_first_violation (by omega) hb_lt_len hsucc_gt
        fun j hj1 hj2 ↦
          (tourPrefixReturnLength_le_of_le htri hle hj1 (by omega) hb_le).trans hb_ret

/-- Under the depot triangle inequality on `dBar` and `dBar ≤ d`, Forward Checking and repaired
Backward Checking produce identical recourse values along any nonempty duplicate-free tour `T`. -/
theorem forwardCheckingRecourse_eq_repairedBackwardCheckingRecourse {N : Type*} [Fintype N]
    (s : N → ℝ) {d dBar : Option N → Option N → ℝ}
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hle : ∀ a b : Option N, dBar a b ≤ d a b) (L : ℝ) {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) :
    forwardCheckingRecourse s d dBar L T = repairedBackwardCheckingRecourse s d dBar L T := by
  rw [forwardCheckingRecourse_def, repairedBackwardCheckingRecourse_def,
    forwardCheckingCutoff_eq_succ_backwardCheckingIndex htri hle L hne]
  simp only [Nat.add_sub_cancel]
  by_cases hfull : tourArcWeightSum d (Optimization.tourArcFlow T) ≤ L
  · have hlast : tourPrefixReturnLength d dBar T T.length ≤ L :=
      (tourPrefixReturnLength_le_total htri hle hne hnd
        (List.length_pos_of_ne_nil hne) le_rfl).trans hfull
    have hb_eq : backwardCheckingIndex d dBar L T = T.length :=
      le_antisymm (backwardCheckingIndex_le_length d dBar L T)
        (le_backwardCheckingIndex (List.length_pos_of_ne_nil hne) le_rfl hlast)
    simp [hfull, hb_eq]
  · simp only [hfull, ↓reduceIte]
    split_ifs with hb0
    · rw [hb0, Nat.Ico_zero_eq_range]
    · rfl

/-- Exact equality between sequential recourse value `rsValue` and concurrent recourse value
`rcValue` along a tour `T` under the depot triangle inequality and `dBar ≤ d`. -/
theorem rsValue_eq_rcValue_of_triangle {N : Type*} [Fintype N] (s : N → ℝ)
    {dBar d : Option N → Option N → ℝ} {L M : ℝ} {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hle : ∀ a b : Option N, dBar a b ≤ d a b)
    (hd : ∀ a b : Option N, 0 ≤ d a b)
    (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M) :
    rsValue s dBar d L M (Optimization.tourArcFlow T) =
      rcValue s dBar d L (Optimization.tourArcFlow T) := by
  rw [rsValue_eq_forwardCheckingRecourse hne hnd hd hdBar hs hM,
    rcValue_eq_repairedBackwardCheckingRecourse s dBar d L hne hnd hL hs,
    forwardCheckingRecourse_eq_repairedBackwardCheckingRecourse s htri hle L hne hnd]

end RecourseAlignment

/-! ### Constructive solution maps and Static Equivalence (`\label{thm:4}`) -/

section StaticEquivalence

variable {N : Type*} [Fintype N]

private lemma sum_canonicalTourXPos_in_le_one' (T : List N) (j : N)
    (k : Fin (Fintype.card N)) : ∑ i : Option N, canonicalTourXPos T i (some j) k ≤ 1 := by
  classical
  by_cases hk : k.1 < T.length
  · have hle : ∑ i : Option N, canonicalTourXPos T i (some j) k ≤ ∑ i : Option N,
        if i = (Optimization.tourNodes T)[k.1]'(by simp; omega) then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun i _ ↦ by
        split_ifs with hi
        · exact (isBinary_canonicalTourXPos T i (some j) k).le_one
        · rw [canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, heq, _⟩ ↦ hi heq]
    simpa using hle
  · rw [Finset.sum_eq_zero fun i _ ↦ canonicalTourXPos_of_length_le i (some j) (by omega)]
    exact zero_le_one

private lemma isRSFeasible_canonical_of_cutoff {dBar d : Option N → Option N → ℝ} {L M : ℝ}
    {T : List N} (hne : T ≠ []) (hnd : T.Nodup) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    {cutoff : ℕ} (hc1 : 1 ≤ cutoff) (hc2 : cutoff ≤ T.length + 1)
    (hpre : ∀ m : ℕ, 1 ≤ m → m < cutoff → tourPrefixReturnLength d dBar T m ≤ L)
    (hM : ∀ m : ℕ, 1 ≤ m → m ≤ T.length → tourPrefixReturnLength d dBar T m ≤ L + M) :
    IsRSFeasible dBar d L M (Optimization.tourArcFlow T)
      (canonicalTourXPos T) (canonicalSeqY T cutoff) (canonicalSeqZ cutoff) := by
  classical
  refine ⟨fun j h ↦ ?_, fun i j k ↦ ?_, fun K ↦ ?_, fun k hk ↦ ?_, fun j k ↦ ?_,
    isBinary_canonicalTourXPos T, isBinary_canonicalSeqY T cutoff, isBinary_canonicalSeqZ cutoff⟩
  · rcases Optimization.isBinary_tourArcFlow T none (some j) with h0 | h1
    · rw [h0]; exact (isBinary_canonicalTourXPos T none (some j) ⟨0, h⟩).nonneg
    · have harc := Optimization.tourArcFlow_eq_one_iff.mp h1
      rw [Optimization.isTourArc_none_left_iff_of_ne_nil hne, List.head_eq_getElem_zero] at harc
      rw [h1, canonicalTourXPos_eq_one_iff.mpr ⟨List.length_pos_of_ne_nil hne,
        (Optimization.tourNodes_getElem_zero T).symm, Option.some.inj harc ▸ rfl⟩]
  · have hprev_le : prevXPosSum (canonicalTourXPos T) i k ≤ 1 := by
      rw [prevXPosSum_def]; split_ifs
      · exact sum_canonicalTourXPos_in_le_one' T i ⟨k.1 - 1, by omega⟩
      · exact zero_le_one
    rcases Optimization.isBinary_tourArcFlow T (some i) (some j) with h0 | h1
    · rw [h0]; linarith [(isBinary_canonicalTourXPos T (some i) (some j) k).nonneg]
    · obtain ⟨r, hr, hi, hj⟩ :=
        Optimization.isTourArc_some_some_iff_getElem.mp (Optimization.tourArcFlow_eq_one_iff.mp h1)
      by_cases hk0 : k.1 = 0
      · rw [h1, show prevXPosSum (canonicalTourXPos T) i k = 0 by rw [prevXPosSum_def]; simp [hk0]]
        linarith [(isBinary_canonicalTourXPos T (some i) (some j) k).nonneg]
      · by_cases hkr : k.1 - 1 = r
        · have hk_eq : k.1 = r + 1 := by omega
          have ha_eq : some i = (Optimization.tourNodes T)[k.1]'(by simp; omega) := by
            have hc := Optimization.tourNodes_getElem_customer T (by omega : r < T.length)
            rw [← hi]; simpa [hk_eq] using hc.symm
          rw [h1, canonicalTourXPos_eq_one_iff.mpr ⟨by omega, ha_eq,
            by rw [← hj]; congr 2; exact hk_eq.symm⟩]; linarith
        · have hprev0 : prevXPosSum (canonicalTourXPos T) i k = 0 := by
            rw [prevXPosSum_of_pos _ i (Nat.pos_of_ne_zero hk0)]
            exact Finset.sum_eq_zero fun l _ ↦ canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, _, hb⟩ ↦
              hkr ((List.Nodup.getElem_inj_iff hnd).mp ((Option.some.inj hb).symm.trans hi.symm))
          rw [h1, hprev0]; linarith [(isBinary_canonicalTourXPos T (some i) (some j) k).nonneg]
  · by_cases hK : K.1 < T.length
    · rw [rsPrefixSum_canonicalTourXPos_of_lt d hnd hK, rsReturnSum_canonicalTourXPos dBar hnd K]
      simp only [hK, ↓reduceDIte]
      have hret := tourPrefixReturnLength_eq_add d dBar (by omega : 1 ≤ K.1 + 1) hK
      simp only [Nat.add_sub_cancel] at hret; rw [← hret, canonicalSeqZ_apply]
      split_ifs with hc
      · rw [mul_one]; exact hM (K.1 + 1) (by omega) hK
      · rw [mul_zero, add_zero]; exact hpre (K.1 + 1) (by omega) (lt_of_not_ge hc)
    · have hcut_le : cutoff ≤ K.1 + 1 :=
        hc2.trans (Nat.add_le_add_right (Nat.le_of_not_lt hK) 1)
      rw [rsPrefixSum_canonicalTourXPos_of_le d hnd (Nat.le_of_not_lt hK),
        rsReturnSum_canonicalTourXPos dBar hnd K,
        show canonicalSeqZ cutoff K = 1 by simp [canonicalSeqZ_apply, hcut_le], mul_one]
      simp only [hK, ↓reduceDIte, add_zero]
      exact tourPrefixDist_le_add_of_bigM hne (hdBar (some (T.getLast hne))) hM
  · simp only [canonicalSeqZ_apply]; split_ifs <;> first | exact le_rfl | exact zero_le_one | omega
  · have hsum_le := sum_canonicalTourXPos_in_le_one' T j k
    have hy0 := (isBinary_canonicalSeqY T cutoff j).nonneg
    have hz1 := (isBinary_canonicalSeqZ cutoff k).le_one
    by_cases hk : k.1 < T.length
    · by_cases htj : T[k.1] = j
      · by_cases hc : cutoff ≤ k.1 + 1
        · rw [show canonicalSeqZ cutoff k = 1 by simp [hc],
            canonicalSeqY_eq_one_iff.mpr ⟨k.1, hk, by omega, htj⟩]; linarith
        · rw [show canonicalSeqZ cutoff k = 0 by simp [hc]]; linarith
      · rw [Finset.sum_eq_zero fun i _ ↦ canonicalTourXPos_eq_zero_iff.mpr fun ⟨_, _, hb⟩ ↦
          htj (Option.some.inj hb).symm]; linarith
    · rw [Finset.sum_eq_zero fun i _ ↦ canonicalTourXPos_of_length_le i (some j) (by omega)]
      linarith

/-- Forward solution map (`Static-Sequential` to `Static-Concurrent`): every `Static-Sequential`
feasible tuple `(x, u, xPos, y, z)` maps to a `Static-Concurrent` feasible recourse flow `y'`
with `staticSeqObj s x y ≤ staticConcObj s x y'`. -/
theorem exists_isStaticConcFeasible_of_isStaticSeqFeasible_box (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b) (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hfeas : IsStaticSeqFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L M x u xPos y z) :
    ∃ y' : Option N → Option N → ℝ,
      IsStaticConcFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y' ∧
        staticSeqObj s x y ≤ staticConcObj s x y' := by
  classical
  obtain ⟨T, hTne, hTnd, rfl, _, _⟩ := hfeas.isFirstStageFeasible.isMTZTourFlow.exists_tourList
  let dU := upperExtremeWeight dBar dHat Θ
  have hdU_mem : dU ∈ boxUncertaintySet dBar dHat Θ :=
    upperExtremeWeight_mem_boxUncertaintySet dBar dHat hΘ
  have hRS : IsRSFeasible dBar dU L M (Optimization.tourArcFlow T) xPos y z :=
    hfeas.isRSFeasible hdU_mem
  have hdU_nn : ∀ a b : Option N, 0 ≤ dU a b := fun a b ↦
    add_nonneg (hdBar a b) (mul_nonneg hΘ (hdHat a b))
  let P : Prop := ∃ r : ℕ, ∃ hr : r < T.length, z ⟨r, hr.trans_le hTnd.length_le_card⟩ = 1
  let kCut : ℕ := if hP : P then Nat.find hP else T.length
  have hkCut_le : kCut ≤ T.length := by
    dsimp only [kCut]
    split_ifs with hP
    · exact (Nat.find_spec hP).1.le
    · exact le_rfl
  refine ⟨suffixCancelFlow T kCut, ?_, ?_⟩
  · rw [isStaticConcFeasible_boxUncertaintySet_iff hΘ hdHat]
    refine ⟨hfeas.isFirstStageFeasible,
      (isRCFeasible_suffixCancelFlow_iff dBar dU L hTne hTnd
        (hkCut_le.trans (Nat.le_succ _))).mpr ?_⟩
    by_cases hk0 : kCut = 0
    · simp [hk0, hL]
    · simp only [hk0, ↓reduceIte, hkCut_le]
      let K : Fin (Fintype.card N) := ⟨kCut - 1, by have := hTnd.length_le_card; omega⟩
      have hK_lt : K.1 < T.length := by change kCut - 1 < T.length; omega
      have hzK : z K = 0 := (hRS.z_bin K).eq_zero_of_ne_one fun hz1 ↦ by
        have hP : P := ⟨kCut - 1, hK_lt, hz1⟩
        have hmin : Nat.find hP ≤ kCut - 1 := Nat.find_min' hP ⟨hK_lt, hz1⟩
        have hkCut_eq : kCut = Nat.find hP := by simp only [kCut, hP, ↓reduceDIte]
        omega
      have hbd := hRS.length_bound K
      rw [hzK, mul_zero, add_zero] at hbd
      have hsum_le : rsPrefixSum dU (canonicalTourXPos T) K +
          rsReturnSum dBar (canonicalTourXPos T) K ≤ rsPrefixSum dU xPos K +
            rsReturnSum dBar xPos K := add_le_add
        (rsPrefixSum_mono_xPos (fun a b _ ↦ hdU_nn a b) (canonicalTourXPos_le_xPos hRS) K)
        (rsReturnSum_mono_xPos (fun a ↦ hdBar a none) (canonicalTourXPos_le_xPos hRS) K)
      have hret_eq : tourPrefixReturnLength dU dBar T kCut =
          rsPrefixSum dU (canonicalTourXPos T) K +
            rsReturnSum dBar (canonicalTourXPos T) K := by
        rw [rsPrefixSum_canonicalTourXPos_of_lt dU hTnd hK_lt,
          rsReturnSum_canonicalTourXPos dBar hTnd K,
          tourPrefixReturnLength_eq_add dU dBar (by omega) hkCut_le]
        simp only [hK_lt, ↓reduceDIte, show K.1 + 1 = kCut from Nat.sub_add_cancel
          (Nat.pos_of_ne_zero hk0)]
        rfl
      linarith
  · rw [staticSeqObj_eq_dopObj_add_rsObj, staticConcObj_def, rsObj_def,
      rcObj_suffixCancelFlow s hTnd hkCut_le]
    refine add_le_add_right (neg_le_neg ?_) _
    have hy_one : ∀ r, ∀ hr : r ∈ Finset.Ico kCut T.length,
        y (T[r]'(Finset.mem_Ico.mp hr).2) = 1 := by
      intro r hr
      obtain ⟨hkr, hrlen⟩ := Finset.mem_Ico.mp hr
      have hP : P := by
        by_contra hnP
        have hkEq : kCut = T.length := by simp only [kCut, hnP, ↓reduceDIte]
        omega
      have hfind := Nat.find_spec hP
      have hkCut_eq : kCut = Nat.find hP := by simp only [kCut, hP, ↓reduceDIte]
      let k₀ : Fin (Fintype.card N) :=
        ⟨kCut, (hrlen.trans_le' hkr).trans_le hTnd.length_le_card⟩
      let kr : Fin (Fintype.card N) := ⟨r, hrlen.trans_le hTnd.length_le_card⟩
      have hk₀_eq : k₀ = ⟨Nat.find hP, hfind.1.trans_le hTnd.length_le_card⟩ :=
        Fin.ext hkCut_eq
      have hzk₀ : z k₀ = 1 := by
        rw [hk₀_eq]
        exact hfind.2
      have hzkr : z kr = 1 := le_antisymm (hRS.z_bin kr).le_one (hzk₀ ▸ hRS.z_mono_le hkr)
      have hcan : canonicalTourXPos T ((Optimization.tourNodes T)[r]'(by simp; omega))
          (some T[r]) kr = 1 := canonicalTourXPos_eq_one_iff.mpr ⟨hrlen, rfl, rfl⟩
      have hx_r : xPos ((Optimization.tourNodes T)[r]'(by simp; omega)) (some T[r]) kr = 1 :=
        le_antisymm (hRS.xPos_bin _ _ _).le_one (hcan ▸ canonicalTourXPos_le_xPos hRS _ _ kr)
      have hsum_ge : 1 ≤ ∑ i : Option N, xPos i (some T[r]) kr :=
        hx_r ▸ Finset.single_le_sum (fun i _ ↦ (hRS.xPos_bin i (some T[r]) kr).nonneg)
          (Finset.mem_univ ((Optimization.tourNodes T)[r]'(by simp; omega)))
      exact le_antisymm (hRS.y_bin T[r]).le_one (by linarith [hRS.y_reach T[r] kr])
    let f : ℕ → N := fun r ↦ if hr : r < T.length then T[r] else T.head hTne
    calc ∑ r ∈ Finset.Ico kCut T.length, (if hr : r < T.length then s T[r] else 0)
        = ∑ r ∈ Finset.Ico kCut T.length, s (f r) * y (f r) := by
          refine Finset.sum_congr rfl fun r hr ↦ ?_
          have hrlen := (Finset.mem_Ico.mp hr).2
          simp only [f, hrlen, ↓reduceDIte, hy_one r hr, mul_one]
      _ = ∑ i ∈ (Finset.Ico kCut T.length).image f, s i * y i := by
          symm
          refine Finset.sum_image fun r₁ hr₁ r₂ hr₂ hEq ↦ ?_
          have h1 := (Finset.mem_Ico.mp hr₁).2
          have h2 := (Finset.mem_Ico.mp hr₂).2
          simp only [f, h1, h2, ↓reduceDIte] at hEq
          exact (List.Nodup.getElem_inj_iff hTnd).mp hEq
      _ ≤ ∑ i : N, s i * y i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦
            mul_nonneg (hs i) (hRS.y_bin i).nonneg

/-- Backward solution map (`Static-Concurrent` to `Static-Sequential`): every `Static-Concurrent`
feasible triple `(x, u, y')` maps to a `Static-Sequential` feasible tuple `(x, u, xPos, y, z)` with
identical objective value `staticSeqObj s x y = staticConcObj s x y'`. -/
theorem exists_isStaticSeqFeasible_of_isStaticConcFeasible_box (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M)
    {x : Option N → Option N → ℝ} {u : N → ℝ} {y' : Option N → Option N → ℝ}
    (hfeas : IsStaticConcFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y') :
    ∃ (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
      (z : Fin (Fintype.card N) → ℝ),
      IsStaticSeqFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L M x u xPos y z ∧
        staticSeqObj s x y = staticConcObj s x y' := by
  obtain ⟨T, hTne, hTnd, rfl, _, _⟩ := hfeas.isFirstStageFeasible.isMTZTourFlow.exists_tourList
  let dU := upperExtremeWeight dBar dHat Θ
  have hd_ge : ∀ a b : Option N, dBar a b ≤ dU a b := fun a b ↦ by
    simp only [dU, upperExtremeWeight_apply]
    linarith [mul_nonneg hΘ (hdHat a b)]
  have hRC : IsRCFeasible dBar dU L (Optimization.tourArcFlow T) y' :=
    ((isStaticConcFeasible_boxUncertaintySet_iff hΘ hdHat).mp hfeas).2
  obtain ⟨k, hk_le, rfl⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible hTnd hRC
  have hcond := (isRCFeasible_suffixCancelFlow_iff dBar dU L hTne hTnd hk_le).mp hRC
  let cutoff := min (k + 1) (T.length + 1)
  have hM_T : ∀ m : ℕ, 1 ≤ m → m ≤ T.length → tourPrefixReturnLength dU dBar T m ≤ L + M :=
    hM T hTne hTnd (isFirstStageFeasible_iff.mpr
      ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd,
        hfeas.isFirstStageFeasible.length_le⟩)
  have hpre : ∀ m : ℕ, 1 ≤ m → m < cutoff → tourPrefixReturnLength dU dBar T m ≤ L := by
    intro m hm1 hm2
    by_cases hk0 : k = 0
    · simp only [cutoff, hk0] at hm2; omega
    · by_cases hklen : k ≤ T.length
      · simp only [hk0, hklen, ↓reduceIte] at hcond
        have hmk : m ≤ k := by simp only [cutoff] at hm2; omega
        exact (tourPrefixReturnLength_le_of_le htri hd_ge hm1 hmk hklen).trans hcond
      · simp only [hk0, hklen, ↓reduceIte] at hcond
        have hm_len : m ≤ T.length := by simp only [cutoff] at hm2; omega
        exact (tourPrefixReturnLength_le_total htri hd_ge hTne hTnd hm1 hm_len).trans hcond
  refine ⟨canonicalTourXPos T, canonicalSeqY T cutoff, canonicalSeqZ cutoff, ?_, ?_⟩
  · rw [isStaticSeqFeasible_boxUncertaintySet_iff hΘ hdHat]
    exact ⟨hfeas.isFirstStageFeasible, isRSFeasible_canonical_of_cutoff hTne hTnd
      (fun a ↦ hdBar a none) (by simp only [cutoff]; omega) (min_le_right _ _) hpre hM_T⟩
  · rw [staticSeqObj_eq_dopObj_add_rsObj, staticConcObj_def, rsObj_canonicalSeqY s hTnd cutoff]
    congr 1
    by_cases hklen : k ≤ T.length
    · have hcut_eq : cutoff - 1 = k := by simp only [cutoff]; omega
      rw [hcut_eq, rcObj_suffixCancelFlow s hTnd hklen]
    · have hk_eq : k = T.length + 1 := by omega
      have hcut_eq : cutoff - 1 = T.length := by simp only [cutoff, hk_eq]; omega
      rw [hk_eq, hcut_eq, rcObj_suffixCancelFlow_succ_length]
      simp

/-- Under box uncertainty (with nonnegative deviations and weights, depot triangle inequality,
nonnegative budget and scores, and big-`M` bound), `Static-Sequential` and `Static-Concurrent`
have identical optimal objective values. -/
theorem staticSeqOptVal_box_eq_staticConcOptVal (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M) :
    staticSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M =
      staticConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L := by
  let U := boxUncertaintySet dBar dHat Θ
  let S_s := {v : ℝ | ∃ x u xPos y z,
    IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}
  let S_c := {v : ℝ | ∃ x u y',
    IsStaticConcFeasible dBar dHat U L x u y' ∧ v = staticConcObj s x y'}
  rw [staticSeqOptVal_def, staticConcOptVal_def]
  change sSup S_s = sSup S_c
  by_cases hne : ∃ x u y', IsStaticConcFeasible dBar dHat U L x u y'
  · obtain ⟨x₀, u₀, y'₀, hc₀⟩ := hne
    have hSc_ne : S_c.Nonempty := ⟨staticConcObj s x₀ y'₀, x₀, u₀, y'₀, hc₀, rfl⟩
    obtain ⟨xPos₀, y₀, z₀, hs₀, _⟩ :=
      exists_isStaticSeqFeasible_of_isStaticConcFeasible_box s hΘ hdHat hdBar htri hM hc₀
    have hSs_ne : S_s.Nonempty := ⟨staticSeqObj s x₀ y₀, x₀, u₀, xPos₀, y₀, z₀, hs₀, rfl⟩
    have hSs_fin : S_s.Finite := by
      have himg : S_s = (fun t : (Option N → Option N → ℝ) ×
            (Option N → Option N → Fin (Fintype.card N) → ℝ) ×
            (N → ℝ) × (Fin (Fintype.card N) → ℝ) ↦ staticSeqObj s t.1 t.2.2.1) ''
          {t | ∃ u, IsStaticSeqFeasible dBar dHat U L M t.1 u t.2.1 t.2.2.1 t.2.2.2} := by
        ext v; simp only [S_s, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
        exact ⟨fun ⟨x, u, xPos, y, z, h, e⟩ ↦ ⟨x, xPos, y, z, ⟨u, h⟩, e.symm⟩,
          fun ⟨x, xPos, y, z, ⟨u, h⟩, e⟩ ↦ ⟨x, u, xPos, y, z, h, e.symm⟩⟩
      exact himg ▸ (finite_isStaticSeqFeasible_vars dBar dHat U L M).image _
    have hSc_fin : S_c.Finite := by
      have himg : S_c = (fun p : (Option N → Option N → ℝ) × (Option N → Option N → ℝ) ↦
            staticConcObj s p.1 p.2) ''
          {p | ∃ u, IsStaticConcFeasible dBar dHat U L p.1 u p.2} := by
        ext v; simp only [S_c, Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
        exact ⟨fun ⟨x, u, y', h, e⟩ ↦ ⟨x, y', ⟨u, h⟩, e.symm⟩,
          fun ⟨x, y', ⟨u, h⟩, e⟩ ↦ ⟨x, u, y', h, e.symm⟩⟩
      exact himg ▸ (finite_isStaticConcFeasible_vars dBar dHat U L).image _
    refine le_antisymm (csSup_le hSs_ne ?_) (csSup_le hSc_ne ?_)
    · rintro _ ⟨x, u, xPos, y, z, hs_feas, rfl⟩
      obtain ⟨y', hc_feas, hle⟩ :=
        exists_isStaticConcFeasible_of_isStaticSeqFeasible_box s hΘ hdHat hdBar hL hs hs_feas
      exact hle.trans (le_csSup hSc_fin.bddAbove ⟨x, u, y', hc_feas, rfl⟩)
    · rintro _ ⟨x, u, y', hc_feas, rfl⟩
      obtain ⟨xPos, y, z, hs_feas, hEq⟩ :=
        exists_isStaticSeqFeasible_of_isStaticConcFeasible_box s hΘ hdHat hdBar htri hM hc_feas
      exact hEq ▸ le_csSup hSs_fin.bddAbove ⟨x, u, xPos, y, z, hs_feas, rfl⟩
  · have hSc_empty : S_c = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, y', hc, _⟩ ↦ hne ⟨x, u, y', hc⟩
    have hSs_empty : S_s = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, xPos, y, z, hs_f, _⟩ ↦
      let ⟨y', hc, _⟩ :=
        exists_isStaticConcFeasible_of_isStaticSeqFeasible_box s hΘ hdHat hdBar hL hs hs_f
      hne ⟨x, u, y', hc⟩
    rw [hSs_empty, hSc_empty]

/-- Every `Static-Sequential` optimal solution extends to a `Static-Concurrent` optimal solution
with equal objective value under box uncertainty. -/
theorem IsStaticSeqOptimal.exists_isStaticConcOptimal_box {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M)
    (hopt : IsStaticSeqOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M x u xPos y z) :
    ∃ y' : Option N → Option N → ℝ,
      IsStaticConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y' ∧
        staticConcObj s x y' = staticSeqObj s x y := by
  obtain ⟨y', hc_feas, hle⟩ := exists_isStaticConcFeasible_of_isStaticSeqFeasible_box s
    hΘ hdHat hdBar hL hs hopt.isStaticSeqFeasible
  have hc_opt : IsStaticConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y' := by
    refine ⟨hc_feas, fun x'' u'' y'' hc'' ↦ ?_⟩
    obtain ⟨xPos'', y'', z'', hs'', hEq''⟩ :=
      exists_isStaticSeqFeasible_of_isStaticConcFeasible_box s hΘ hdHat hdBar htri hM hc''
    exact hEq'' ▸ (hopt.le hs'').trans hle
  refine ⟨y', hc_opt, ?_⟩
  rw [hc_opt.obj_eq_optVal, hopt.obj_eq_optVal,
    staticSeqOptVal_box_eq_staticConcOptVal s dBar dHat hΘ hdHat hdBar htri hL hs hM]

/-- Every `Static-Concurrent` optimal solution extends to a `Static-Sequential` optimal solution
with equal objective value under box uncertainty. -/
theorem IsStaticConcOptimal.exists_isStaticSeqOptimal_box {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} {y' : Option N → Option N → ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M)
    (hopt : IsStaticConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y') :
    ∃ (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
      (z : Fin (Fintype.card N) → ℝ),
      IsStaticSeqOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M x u xPos y z ∧
        staticSeqObj s x y = staticConcObj s x y' := by
  obtain ⟨xPos, y, z, hs_feas, hEq⟩ := exists_isStaticSeqFeasible_of_isStaticConcFeasible_box s
    hΘ hdHat hdBar htri hM hopt.isStaticConcFeasible
  refine ⟨xPos, y, z, ⟨hs_feas, fun x'' u'' xPos'' y'' z'' hs'' ↦ ?_⟩, hEq⟩
  obtain ⟨y'₂, hc'₂, hle'₂⟩ :=
    exists_isStaticConcFeasible_of_isStaticSeqFeasible_box s hΘ hdHat hdBar hL hs hs''
  exact hle'₂.trans ((hopt.le hc'₂).trans_eq hEq.symm)

end StaticEquivalence

/-! ### Equivalence of two-stage and static robust models (`\label{cor:1}`) -/

section TwoStageAndFourModelEquivalence

variable {N : Type*} [Fintype N]

/-- Pointwise equality of `Two-stage-Sequential` and `Two-stage-Concurrent` objective values along
any MTZ tour flow `(x, u)` under box uncertainty. -/
theorem twoStageSeqObj_box_eq_twoStageConcObj (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    {x : Option N → Option N → ℝ} {u : N → ℝ} (hmtz : Optimization.IsMTZTourFlow x u)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → x = Optimization.tourArcFlow T →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M) :
    twoStageSeqObj s dBar (boxUncertaintySet dBar dHat Θ) L M x =
      twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x := by
  obtain ⟨T, hTne, hTnd, rfl, _, _⟩ := hmtz.exists_tourList
  have hM_T := hM T hTne hTnd rfl
  have hd_ge : ∀ a b : Option N, dBar a b ≤ upperExtremeWeight dBar dHat Θ a b := fun a b ↦ by
    simp only [upperExtremeWeight_apply]; linarith [mul_nonneg hΘ (hdHat a b)]
  have hdU_nn : ∀ a b : Option N, 0 ≤ upperExtremeWeight dBar dHat Θ a b := fun a b ↦
    (hdBar a b).trans (hd_ge a b)
  rw [twoStageSeqObj_box_eq_upperExtremeWeight s hΘ hdHat (fun a ↦ hdBar a none) hTne hTnd hM_T,
    twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat hL hTne hTnd,
    rsValue_eq_rcValue_of_triangle s hTne hTnd hL hs (fun a ↦ hdBar a none) htri hd_ge hdU_nn
      hM_T]

/-- Under box uncertainty (with nonnegative deviations and weights, depot triangle inequality,
nonnegative budget and scores, and big-`M` bound), `Two-stage-Sequential` and
`Two-stage-Concurrent` have equal optimal objective values. -/
theorem twoStageSeqOptVal_box_eq_twoStageConcOptVal (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M) :
    twoStageSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M =
      twoStageConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L := by
  rw [twoStageSeqOptVal_def, twoStageConcOptVal_def]
  congr 1
  ext v
  constructor <;> rintro ⟨x, u, hx, rfl⟩ <;> refine ⟨x, u, hx, ?_⟩
  · exact twoStageSeqObj_box_eq_twoStageConcObj s hΘ hdHat hdBar htri hL hs hx.isMTZTourFlow
      fun T hTne hTnd hEq ↦ hM T hTne hTnd (isFirstStageFeasible_iff.mpr
        ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd,
          hEq ▸ hx.length_le⟩)
  · refine (twoStageSeqObj_box_eq_twoStageConcObj s hΘ hdHat hdBar htri hL hs hx.isMTZTourFlow
      fun T hTne hTnd hEq ↦ hM T hTne hTnd (isFirstStageFeasible_iff.mpr
        ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd,
          hEq ▸ hx.length_le⟩)).symm

/-- Optimal solution equivalence under box uncertainty: `(x, u)` is optimal for
`Two-stage-Sequential` if and only if it is optimal for `Two-stage-Concurrent`. -/
theorem isTwoStageSeqOptimal_box_iff_isTwoStageConcOptimal {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M)
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsTwoStageSeqOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M x u ↔
      IsTwoStageConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u := by
  have hobj : ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
      twoStageSeqObj s dBar (boxUncertaintySet dBar dHat Θ) L M x' =
        twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x' := fun x' u' hx' ↦
    twoStageSeqObj_box_eq_twoStageConcObj s hΘ hdHat hdBar htri hL hs hx'.isMTZTourFlow
      fun T hTne hTnd hEq ↦ hM T hTne hTnd (isFirstStageFeasible_iff.mpr
        ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd,
          hEq ▸ hx'.length_le⟩)
  constructor <;> rintro ⟨hx, hmax⟩ <;> refine ⟨hx, fun x' u' hx' ↦ ?_⟩
  · rw [← hobj x u hx, ← hobj x' u' hx']; exact hmax x' u' hx'
  · rw [hobj x u hx, hobj x' u' hx']; exact hmax x' u' hx'

/-- Simultaneous four-model equivalence under box uncertainty: `Two-stage-Sequential`,
`Static-Sequential`, `Static-Concurrent`, and `Two-stage-Concurrent` all attain identical optimal
objective values. -/
theorem fourModelOptVal_eq_box (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    {Θ L M : ℝ} (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M) :
    twoStageSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M =
        staticSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M ∧
      staticSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L M =
        staticConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L ∧
      staticConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L =
        twoStageConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L := by
  have h1 := twoStageSeqOptVal_box_eq_twoStageConcOptVal s dBar dHat hΘ hdHat hdBar htri hL hs hM
  have h2 := twoStageConcOptVal_box_eq_staticConcOptVal s dBar dHat hΘ hdHat hL
  have h3 := staticSeqOptVal_box_eq_staticConcOptVal s dBar dHat hΘ hdHat hdBar htri hL hs hM
  exact ⟨h1.trans (h2.trans h3.symm), h3, h2.symm⟩

/-- Specialization of the four-model equivalence (plus the `Static-Sequential` LP relaxation when
`∀ a b, Θ * dHat a b ≤ dBar a b`) to Euclidean expected arc weights on
`EuclideanSpace ℝ (Fin 2)` with canonical big-`M`. -/
theorem fourModelOptVal_eq_box_euclidean (pos : Option N → EuclideanSpace ℝ (Fin 2))
    (s : N → ℝ) (dHat : Option N → Option N → ℝ) {Θ L : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hnn : ∀ a b : Option N, Θ * dHat a b ≤ euclideanWeights pos a b)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i) :
    let dBar := euclideanWeights pos
    let U := boxUncertaintySet dBar dHat Θ
    let M : ℝ := (∑ a : Option N, ∑ b : Option N, upperExtremeWeight dBar dHat Θ a b) +
      (∑ a : Option N, dBar a none) + ∑ a : Option N, ∑ b : Option N, dHat a b
    twoStageSeqOptVal s dBar dHat U L M = staticSeqOptVal s dBar dHat U L M ∧
      staticSeqOptVal s dBar dHat U L M = staticConcOptVal s dBar dHat U L ∧
      staticConcOptVal s dBar dHat U L = twoStageConcOptVal s dBar dHat U L ∧
      staticSeqRelaxedOptVal s dBar dHat U L M = staticSeqOptVal s dBar dHat U L M := by
  intro dBar U M
  have hdBar : ∀ a b : Option N, 0 ≤ dBar a b := euclideanWeights_nonneg pos
  have htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none := fun a b ↦
    euclideanWeights_triangle pos a b none
  have hM_all := bigM_sufficient_of_boxBounds (N := N) (L := L) hΘ hdHat hdBar
  have hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M :=
    hM_all (upperExtremeWeight dBar dHat Θ) (upperExtremeWeight_mem_boxUncertaintySet dBar dHat hΘ)
  have h4 := fourModelOptVal_eq_box s dBar dHat hΘ hdHat hdBar htri hL hs hM
  have hdU_nn : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b := fun d hd a b ↦ by
    have hlow := lowerExtremeWeight_le_of_mem_boxUncertaintySet hdHat hd a b
    simp only [lowerExtremeWeight_apply] at hlow
    linarith [hnn a b]
  exact ⟨h4.1, h4.2.1, h4.2.2,
    staticSeqRelaxedOptVal_eq_staticSeqOptVal s hdU_nn (fun a ↦ hdBar a none) hs⟩

end TwoStageAndFourModelEquivalence

/-! ### Concrete 2D Euclidean non-vacuity witness -/

section Witness

private noncomputable def eqTriPos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => WithLp.toLp 2 ![0, 0]
  | some 0 => WithLp.toLp 2 ![3, 0]
  | some 1 => WithLp.toLp 2 ![3, 4]

private lemma eqTri_dists :
    let dBar := euclideanWeights eqTriPos
    dBar none (some 0) = 3 ∧ dBar (some 0) none = 3 ∧
      dBar none (some 1) = 5 ∧ dBar (some 1) none = 5 ∧
      dBar (some 0) (some 1) = 4 ∧ dBar (some 1) (some 0) = 4 := by
  let dBar := euclideanWeights eqTriPos
  have h0 : dBar none (some 0) = 3 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h1 : dBar none (some 1) = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h01 : dBar (some 0) (some 1) = 4 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  refine ⟨h0, by simpa [dBar, dist_comm] using h0, h1, by simpa [dBar, dist_comm] using h1,
    h01, by simpa [dBar, dist_comm] using h01⟩

private lemma eqTri_metrics :
    let dBar := euclideanWeights eqTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    tourArcWeightSum dU (Optimization.tourArcFlow ([0, 1] : List (Fin 2))) = 66 / 5 ∧
      tourArcWeightSum dU (Optimization.tourArcFlow ([1, 0] : List (Fin 2))) = 66 / 5 ∧
      tourPrefixReturnLength dU dBar [0] 1 = 63 / 10 ∧
      tourPrefixReturnLength dU dBar [1] 1 = 105 / 10 ∧
      tourPrefixReturnLength dU dBar [0, 1] 1 = 63 / 10 ∧
      tourPrefixReturnLength dU dBar [0, 1] 2 = 127 / 10 ∧
      tourPrefixReturnLength dU dBar [1, 0] 1 = 21 / 2 ∧
      tourPrefixReturnLength dU dBar [1, 0] 2 = 129 / 10 := by
  intro dBar dU
  obtain ⟨hn0, h0n, hn1, h1n, h01, h10⟩ := eqTri_dists
  have hdu : ∀ a b, dU a b = (11 / 10 : ℝ) * dBar a b := fun a b ↦ by
    simp only [dU, upperExtremeWeight_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tourArcWeightSum_tourArcFlow (by decide) (by decide) dU]
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, Finset.sum_range_one, Nat.zero_add,
      Nat.lt_add_one, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hdu, hn0,
      h01, h1n]; norm_num
  · rw [tourArcWeightSum_tourArcFlow (by decide) (by decide) dU]
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, Finset.sum_range_one, Nat.zero_add,
      Nat.lt_add_one, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hdu, hn1,
      h10, h0n]; norm_num
  · rw [tourPrefixReturnLength_one dU dBar (by decide)]
    simp only [List.getElem_cons_zero, dBar, hdu, hn0, h0n]; norm_num
  · rw [tourPrefixReturnLength_one dU dBar (by decide)]
    simp only [List.getElem_cons_zero, dBar, hdu, hn1, h1n]; norm_num
  · rw [tourPrefixReturnLength_one dU dBar (by decide)]
    simp only [List.getElem_cons_zero, dBar, hdu, hn0, h0n]; norm_num
  · rw [tourPrefixReturnLength_succ dU dBar le_rfl (by decide), tourPrefixDist_one dU (by decide)]
    simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hdu, hn0, h01,
      h1n]; norm_num
  · rw [tourPrefixReturnLength_one dU dBar (by decide)]
    simp only [List.getElem_cons_zero, dBar, hdu, hn1, h1n]; norm_num
  · rw [tourPrefixReturnLength_succ dU dBar le_rfl (by decide), tourPrefixDist_one dU (by decide)]
    simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hdu, hn1, h10,
      h0n]; norm_num

private lemma eqTri_hM :
    let dBar := euclideanWeights eqTriPos
    let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
    let dU := upperExtremeWeight dBar dHat (1 / 2)
    ∀ T' : List (Fin 2), T' ≠ [] → T'.Nodup → IsFirstStageFeasible dBar dHat 12
        (Optimization.tourArcFlow T') (Optimization.tourOrderPotential T') →
      ∀ k : ℕ, 1 ≤ k → k ≤ T'.length → tourPrefixReturnLength dU dBar T' k ≤ 12 + 10 := by
  intro dBar dHat dU T' hne' hnd' hfirst' k hk1 hk2
  obtain ⟨_, _, hr0, hr1, hr01_1, hr01_2, hr10_1, hr10_2⟩ := eqTri_metrics
  dsimp only [dU, dBar, dHat]
  rcases tourList_fin2_eq_of_isMTZTourFlow hne' hnd' hfirst'.isMTZTourFlow with
    rfl | rfl | rfl | rfl
  · obtain rfl : k = 1 := (by simp at hk2; omega)
    linarith [hr0]
  · obtain rfl : k = 1 := (by simp at hk2; omega)
    linarith [hr1]
  · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> linarith [hr01_1, hr01_2]
  · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> linarith [hr10_1, hr10_2]

private lemma eqTri_rcOptimal_10 :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights eqTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    let T : List (Fin 2) := [1, 0]
    IsRCOptimal s dBar dU 12 (Optimization.tourArcFlow T) (suffixCancelFlow T 1) := by
  intro s dBar dU T
  obtain ⟨_, hlen10, _, _, _, _, hpre1, hpre2⟩ := eqTri_metrics
  have hTne : T ≠ [] := List.cons_ne_nil _ _; have hTnd : T.Nodup := by decide
  refine ⟨(isRCFeasible_suffixCancelFlow_iff dBar dU 12 hTne hTnd (by decide)).mpr (by
    simp only [T, List.length_cons, List.length_nil]
    norm_num
    dsimp only [dU, dBar]; linarith [hpre1]), fun y' hy' ↦ ?_⟩
  obtain ⟨k, hk_le, rfl⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible hTnd hy'
  have hfk := (isRCFeasible_suffixCancelFlow_iff dBar dU 12 hTne hTnd hk_le).mp hy'
  dsimp only [dU, dBar] at hfk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [T] at hk_le; omega with
    rfl | rfl | rfl | rfl
  · rw [rcObj_suffixCancelFlow s hTnd (by decide), rcObj_suffixCancelFlow s hTnd (by decide)]
    simp [T, Finset.sum_range_succ, s]
  · exact le_rfl
  · simp only [T, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hpre2]
  · simp only [T, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hlen10]

private lemma eqTri_rcValue_01_le :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights eqTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    rcValue s dBar dU 12 (Optimization.tourArcFlow ([0, 1] : List (Fin 2))) ≤ -20 := by
  intro s dBar dU
  obtain ⟨hlen01, _, _, _, _, hpre01_2, _, _⟩ := eqTri_metrics
  let T01 : List (Fin 2) := [0, 1]
  have h01ne : T01 ≠ [] := List.cons_ne_nil _ _; have h01nd : T01.Nodup := by decide
  obtain ⟨y', hy'_opt, hy'_val⟩ := exists_isRCOptimal_of_nonempty s dBar dU 12
    (Optimization.tourArcFlow T01)
    (exists_isRCFeasible_of_tourArcFlow dBar dU (by norm_num) h01ne h01nd)
  obtain ⟨k, hk_le, hy'k⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible h01nd hy'_opt.isRCFeasible
  have hfk := (isRCFeasible_suffixCancelFlow_iff dBar dU 12 h01ne h01nd hk_le).mp
    (hy'k ▸ hy'_opt.isRCFeasible)
  dsimp only [dU, dBar] at hfk
  rw [← hy'_val, hy'k]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [T01] at hk_le; omega with
    rfl | rfl | rfl | rfl
  · rw [rcObj_suffixCancelFlow s h01nd (by decide)]; simp [T01, Finset.sum_range_succ, s]
  · rw [rcObj_suffixCancelFlow s h01nd (by decide)]; simp [T01, s]
  · simp only [T01, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hpre01_2]
  · simp only [T01, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hlen01]

private lemma eqTri_rcValue_nonpos (dBar dU : Option (Fin 2) → Option (Fin 2) → ℝ)
    {T : List (Fin 2)} (hne : T ≠ []) (hnd : T.Nodup) :
    rcValue ![10, 20] dBar dU 12 (Optimization.tourArcFlow T) ≤ 0 := by
  have hs_nn : ∀ i : Fin 2, 0 ≤ (![10, 20] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨y', hy'_opt, hy'_val⟩ := exists_isRCOptimal_of_nonempty ![10, 20] dBar dU 12
    (Optimization.tourArcFlow T) (exists_isRCFeasible_of_tourArcFlow dBar dU (by norm_num) hne hnd)
  rw [← hy'_val]
  exact rcObj_nonpos_of_nonneg hs_nn fun a b ↦ (hy'_opt.isRCFeasible.y_bin a b).nonneg

/-- Concrete 2-customer Euclidean witness on `Fin 2` (the `3–4–5` right triangle with
`dHat = (1 / 5 : ℝ) • dBar`, `Θ = 1 / 2`, `L = 12`, `M = 10`, and tour `T = [1, 0]`): jointly
exhibits optimal solutions across all four robust models (`Two-stage-Sequential`,
`Static-Sequential`, `Static-Concurrent`, `Two-stage-Concurrent`) and the `Static-Sequential`
LP relaxation, all attaining optimal value `20` with nontrivial recourse. -/
theorem exists_fourModel_equivalence_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)) (s : Fin 2 → ℝ)
      (x : Option (Fin 2) → Option (Fin 2) → ℝ) (u : Fin 2 → ℝ)
      (xPos : Option (Fin 2) → Option (Fin 2) → Fin 2 → ℝ) (ySeq : Fin 2 → ℝ)
      (z : Fin 2 → ℝ) (yConc : Option (Fin 2) → Option (Fin 2) → ℝ),
      let dBar := euclideanWeights pos
      let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
      let U := boxUncertaintySet dBar dHat (1 / 2)
      IsTwoStageSeqOptimal s dBar dHat U 12 10 x u ∧
        IsStaticSeqOptimal s dBar dHat U 12 10 x u xPos ySeq z ∧
        IsStaticSeqRelaxedOptimal s dBar dHat U 12 10 x u xPos ySeq z ∧
        IsStaticConcOptimal s dBar dHat U 12 x u yConc ∧
        IsTwoStageConcOptimal s dBar dHat U 12 x u ∧
        twoStageSeqOptVal s dBar dHat U 12 10 = 20 ∧
        staticSeqOptVal s dBar dHat U 12 10 = 20 ∧
        staticSeqRelaxedOptVal s dBar dHat U 12 10 = 20 ∧
        staticConcOptVal s dBar dHat U 12 = 20 ∧
        twoStageConcOptVal s dBar dHat U 12 = 20 := by
  let s : Fin 2 → ℝ := ![10, 20]; let dBar := euclideanWeights eqTriPos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
  let U := boxUncertaintySet dBar dHat (1 / 2); let dU := upperExtremeWeight dBar dHat (1 / 2)
  let T : List (Fin 2) := [1, 0]; let x := Optimization.tourArcFlow T
  let u := Optimization.tourOrderPotential T; let yConc := suffixCancelFlow T 1
  have hΘ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hdHat_nn : ∀ a b, 0 ≤ dHat a b :=
    fun a b ↦ mul_nonneg (by norm_num) (euclideanWeights_nonneg eqTriPos a b)
  have hdBar_nn : ∀ a b, 0 ≤ dBar a b := euclideanWeights_nonneg eqTriPos
  have htri : ∀ a b : Option (Fin 2), dBar a none ≤ dBar a b + dBar b none := fun a b ↦
    euclideanWeights_triangle eqTriPos a b none
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hd_nn : ∀ d ∈ U, ∀ a b, 0 ≤ d a b := fun d hd a b ↦ by
    have hlow := lowerExtremeWeight_le_of_mem_boxUncertaintySet hdHat_nn hd a b
    simp only [lowerExtremeWeight_apply, dHat, Pi.smul_apply, smul_eq_mul] at hlow
    linarith [euclideanWeights_nonneg eqTriPos a b]
  obtain ⟨_, h0n, hn1, _, _, h10⟩ := eqTri_dists
  have hfirstT : IsFirstStageFeasible dBar dHat 12 x u := by
    refine ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential (by decide) (by decide), ?_⟩
    rw [tourArcWeightSum_tourArcFlow (by decide) (by decide), show T.length - 1 = 1 from rfl,
      Finset.sum_range_one]
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.getElem_cons_zero, List.getElem_cons_succ, dHat, dBar, Pi.smul_apply, smul_eq_mul,
      hn1, h10, h0n]; norm_num
  have hyConc_rc := eqTri_rcOptimal_10
  have hyConc_stat : IsStaticConcFeasible dBar dHat U 12 x u yConc :=
    (isStaticConcFeasible_boxUncertaintySet_iff hΘ hdHat_nn).mpr ⟨hfirstT, hyConc_rc.isRCFeasible⟩
  have hobjConc : staticConcObj s x yConc = 20 := by
    rw [staticConcObj_def, dopObj_tourArcFlow_eq_listSum s (by decide),
      rcObj_suffixCancelFlow s (by decide) (by decide)]; norm_num [T, s]
  have htwoStageVal : twoStageConcObj s dBar U 12 x = 20 := by
    rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
      (by decide) (by decide), ← hyConc_rc.rcObj_eq_rcValue, ← staticConcObj_def, hobjConc]
  have htwoConcOpt : IsTwoStageConcOptimal s dBar dHat U 12 x u := by
    refine ⟨hfirstT, fun x' u' hx' ↦ ?_⟩
    rw [htwoStageVal]
    rcases isMTZTourFlow_fin2_cases hx'.isMTZTourFlow with rfl | rfl | rfl | rfl
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := eqTri_rcValue_nonpos dBar dU (T := [0]) (by decide) (by decide)
      norm_num [s]; linarith
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := eqTri_rcValue_nonpos dBar dU (T := [1]) (by decide) (by decide)
      norm_num [s]; linarith
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := eqTri_rcValue_01_le
      norm_num [s]; linarith
    · exact le_of_eq htwoStageVal
  have hstatConcOpt : IsStaticConcOptimal s dBar dHat U 12 x u yConc :=
    ⟨hyConc_stat, fun x' u' y' hy' ↦ by
      obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat_nn (by norm_num)
        hy'.isFirstStageFeasible
      exact (hgreat.2 ⟨y', hy', rfl⟩).trans ((htwoConcOpt.le hy'.isFirstStageFeasible).trans
        (by rw [htwoStageVal, hobjConc]))⟩
  obtain ⟨xPos, ySeq, z, hstatSeqOpt, _⟩ := hstatConcOpt.exists_isStaticSeqOptimal_box
    hΘ hdHat_nn hdBar_nn htri (by norm_num) hs_nn eqTri_hM
  have h4 := fourModelOptVal_eq_box s dBar dHat hΘ hdHat_nn hdBar_nn htri (by norm_num) hs_nn
    eqTri_hM
  have hconcVal : twoStageConcOptVal s dBar dHat U 12 = 20 := by
    rw [← htwoConcOpt.obj_eq_optVal, htwoStageVal]
  have hrelVal :
      staticSeqRelaxedOptVal s dBar dHat U 12 10 = staticSeqOptVal s dBar dHat U 12 10 :=
    staticSeqRelaxedOptVal_eq_staticSeqOptVal s hd_nn (fun a ↦ hdBar_nn a none) hs_nn
  exact ⟨eqTriPos, s, x, u, xPos, ySeq, z, yConc,
    (isTwoStageSeqOptimal_box_iff_isTwoStageConcOptimal hΘ hdHat_nn hdBar_nn htri (by norm_num)
      hs_nn eqTri_hM).mpr htwoConcOpt, hstatSeqOpt,
    hstatSeqOpt.to_relaxedOptimal hd_nn (fun a ↦ hdBar_nn a none) hs_nn, hstatConcOpt,
    htwoConcOpt, by linarith [h4.1, h4.2.1, h4.2.2, hconcVal],
    by linarith [h4.2.1, h4.2.2, hconcVal], by linarith [hrelVal, h4.2.1, h4.2.2, hconcVal],
    by linarith [h4.2.2, hconcVal], hconcVal⟩

end Witness

end Papers.arxiv_1701_00090.Orienteering
