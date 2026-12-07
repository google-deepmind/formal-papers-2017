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

public import Papers.arxiv_1701_00090.ModelEquivalence

/-!
# One-Stage Robust Orienteering Model and Two-Stage Comparison

Formalization of the one-stage robust orienteering model (`One-stage-RO`, `\label{eq:onestage}`)
and the uncertainty-monotonicity and dominance properties from Section 5 (`\label{section:cs}`) of
Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren Feng, and Liangjun Ke,
*Two-stage robust optimization for orienteering problem with stochastic weights*
(`2ro.tex`, `arXiv:1701.00090v3`).

## Main declarations

- **One-stage robust model (`\label{eq:onestage}`)**: `Orienteering.IsOneStageROFeasible`,
  `Orienteering.isOneStageROFeasible_iff_forall_dop`,
  `Orienteering.isOneStageROFeasible_boxUncertaintySet_iff`,
  `Orienteering.finite_isOneStageROFeasible_x`, `Orienteering.oneStageROOptVal`,
  `Orienteering.IsOneStageROOptimal`, `Orienteering.IsOneStageROOptimal.obj_eq_optVal`,
  `Orienteering.exists_isOneStageROOptimal_of_nonempty`,
  `Orienteering.oneStageROOptVal_box_eq_dopOptVal`.
- **Uncertainty-size monotonicity (`Θ`-antitonicity)**:
  `Orienteering.oneStageROOptVal_antitone_uncertainty`,
  `Orienteering.oneStageROOptVal_antitone_uncertainty_of_nonneg`,
  `Orienteering.oneStageROOptVal_box_antitone_theta`,
  `Orienteering.twoStageConcOptVal_antitone_uncertainty`,
  `Orienteering.twoStageConcOptVal_box_antitone_theta`,
  `Orienteering.twoStageSeqOptVal_box_antitone_theta`.
- **One-stage vs. two-stage comparison**:
  `Orienteering.dopObj_le_twoStageConcObj_of_isOneStageROFeasible`,
  `Orienteering.oneStageROOptVal_le_twoStageConcOptVal_box`,
  `Orienteering.oneStageROOptVal_le_fourModel_box`.
- **Strict-separation witness**: `Orienteering.exists_oneStageRO_lt_twoStage_fin2`.

## Source correspondence

- Section 5 (`\label{eq:onestage}`): `Orienteering.IsOneStageROFeasible`,
  `Orienteering.isOneStageROFeasible_boxUncertaintySet_iff`, `Orienteering.oneStageROOptVal`,
  `Orienteering.IsOneStageROOptimal`, `Orienteering.oneStageROOptVal_box_eq_dopOptVal`.
- Section 5 (`\label{section:cs}`, monotonicity in `Θ` and comparison against two-stage RO):
  `Orienteering.oneStageROOptVal_box_antitone_theta`,
  `Orienteering.twoStageConcOptVal_box_antitone_theta`,
  `Orienteering.twoStageSeqOptVal_box_antitone_theta`,
  `Orienteering.oneStageROOptVal_le_twoStageConcOptVal_box`,
  `Orienteering.oneStageROOptVal_le_fourModel_box`,
  `Orienteering.exists_oneStageRO_lt_twoStage_fin2`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

/-! ### One-stage robust model (`One-stage-RO`, `\label{eq:onestage}`) -/

section OneStageModel

variable {N : Type*} [Fintype N]

/-- Feasibility predicate for `One-stage-RO`: `(x, u)` satisfies the MTZ tour-flow constraints
and the tour length constraint `∑ d * x ≤ L` for all `d ∈ U`. -/
def IsOneStageROFeasible (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  Optimization.IsMTZTourFlow x u ∧ ∀ d ∈ U, tourArcWeightSum d x ≤ L

lemma isOneStageROFeasible_def (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsOneStageROFeasible U L x u =
      (Optimization.IsMTZTourFlow x u ∧ ∀ d ∈ U, tourArcWeightSum d x ≤ L) := rfl

@[simp, grind =]
lemma isOneStageROFeasible_iff {U : Set (Option N → Option N → ℝ)} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsOneStageROFeasible U L x u ↔
      Optimization.IsMTZTourFlow x u ∧ ∀ d ∈ U, tourArcWeightSum d x ≤ L := Iff.rfl

section OneStageProjections

variable {U : Set (Option N → Option N → ℝ)} {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}

lemma IsOneStageROFeasible.isMTZTourFlow (h : IsOneStageROFeasible U L x u) :
    Optimization.IsMTZTourFlow x u := h.1

lemma IsOneStageROFeasible.length_le_of_mem (h : IsOneStageROFeasible U L x u)
    {d : Option N → Option N → ℝ} (hd : d ∈ U) : tourArcWeightSum d x ≤ L := h.2 d hd

/-- Antitonicity of `IsOneStageROFeasible` with respect to uncertainty-set inclusion. -/
theorem IsOneStageROFeasible.mono_uncertainty {U₁ U₂ : Set (Option N → Option N → ℝ)}
    (hsub : U₁ ⊆ U₂) (h : IsOneStageROFeasible U₂ L x u) :
    IsOneStageROFeasible U₁ L x u :=
  ⟨h.isMTZTourFlow, fun _ hd ↦ h.length_le_of_mem (hsub hd)⟩

/-- Every one-stage robust feasible tour under a nonempty box uncertainty set (`0 ≤ Θ`,
`0 ≤ dHat`) satisfies the optimistic first-stage constraint `IsFirstStageFeasible`. -/
theorem IsOneStageROFeasible.to_isFirstStageFeasible_box {dBar dHat : Option N → Option N → ℝ}
    {Θ : ℝ} (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (h : IsOneStageROFeasible (boxUncertaintySet dBar dHat Θ) L x u) :
    IsFirstStageFeasible dBar dHat L x u :=
  isFirstStageFeasible_of_forall_mem_boxUncertaintySet hΘ hdHat h.isMTZTourFlow
    (fun _ hd ↦ h.length_le_of_mem hd)

end OneStageProjections

/-- For any nonempty uncertainty set `U`, `One-stage-RO` feasibility is equivalent to `DOP`
feasibility for every realization `d ∈ U`. -/
theorem isOneStageROFeasible_iff_forall_dop {U : Set (Option N → Option N → ℝ)} (hU : U.Nonempty)
    {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsOneStageROFeasible U L x u ↔ ∀ d ∈ U, IsDOPFeasible d L x u := by
  refine ⟨fun h d hd ↦ ⟨h.isMTZTourFlow, h.length_le_of_mem hd⟩, fun h ↦ ?_⟩
  obtain ⟨d₀, hd₀⟩ := hU
  exact ⟨(h d₀ hd₀).isMTZTourFlow, fun d hd ↦ (h d hd).length_le⟩

/-- Deterministic robust counterpart of `One-stage-RO` under box uncertainty
`boxUncertaintySet dBar dHat Θ` (`0 ≤ Θ`, `0 ≤ dHat`): equivalent to `DOP` at
`upperExtremeWeight dBar dHat Θ`. -/
theorem isOneStageROFeasible_boxUncertaintySet_iff {dBar dHat : Option N → Option N → ℝ}
    {Θ L : ℝ} (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsOneStageROFeasible (boxUncertaintySet dBar dHat Θ) L x u ↔
      IsDOPFeasible (upperExtremeWeight dBar dHat Θ) L x u := by
  refine ⟨fun h ↦ ⟨h.isMTZTourFlow,
      h.length_le_of_mem (upperExtremeWeight_mem_boxUncertaintySet dBar dHat hΘ)⟩,
    fun h ↦ ⟨h.isMTZTourFlow, fun d hd ↦ ?_⟩⟩
  have hmono : tourArcWeightSum d x ≤ tourArcWeightSum (upperExtremeWeight dBar dHat Θ) x :=
    tourArcWeightSum_mono (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat hd)
      (fun a b ↦ (h.isMTZTourFlow.isBinary a b).nonneg)
  exact hmono.trans h.length_le

/-- Finiteness of the set of `One-stage-RO`-feasible arc-flow matrices `x`. -/
theorem finite_isOneStageROFeasible_x (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsOneStageROFeasible U L x u}.Finite :=
  Optimization.finite_isMTZTourFlow_x.subset fun _ ⟨u, hu⟩ ↦ ⟨u, hu.isMTZTourFlow⟩

/-- Optimal objective value of `One-stage-RO`. -/
noncomputable def oneStageROOptVal (s : N → ℝ) (U : Set (Option N → Option N → ℝ))
    (L : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u, IsOneStageROFeasible U L x u ∧ v = dopObj s x}

lemma oneStageROOptVal_def (s : N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    oneStageROOptVal s U L =
      sSup {v : ℝ | ∃ x u, IsOneStageROFeasible U L x u ∧ v = dopObj s x} := rfl

/-- Optimality predicate for `(x, u)` in `One-stage-RO`. -/
def IsOneStageROOptimal (s : N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  IsOneStageROFeasible U L x u ∧
    ∀ x' u', IsOneStageROFeasible U L x' u' → dopObj s x' ≤ dopObj s x

lemma isOneStageROOptimal_def (s : N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsOneStageROOptimal s U L x u =
      (IsOneStageROFeasible U L x u ∧
        ∀ x' u', IsOneStageROFeasible U L x' u' → dopObj s x' ≤ dopObj s x) := rfl

@[simp, grind =]
lemma isOneStageROOptimal_iff {s : N → ℝ} {U : Set (Option N → Option N → ℝ)} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsOneStageROOptimal s U L x u ↔
      IsOneStageROFeasible U L x u ∧
        ∀ x' u', IsOneStageROFeasible U L x' u' → dopObj s x' ≤ dopObj s x := Iff.rfl

section OneStageOptProjections

variable {s : N → ℝ} {U : Set (Option N → Option N → ℝ)} {L : ℝ}
  {x : Option N → Option N → ℝ} {u : N → ℝ}

lemma IsOneStageROOptimal.isOneStageROFeasible (h : IsOneStageROOptimal s U L x u) :
    IsOneStageROFeasible U L x u := h.1

lemma IsOneStageROOptimal.le (h : IsOneStageROOptimal s U L x u)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ} (h' : IsOneStageROFeasible U L x' u') :
    dopObj s x' ≤ dopObj s x := h.2 x' u' h'

/-- Any `IsOneStageROOptimal` solution attains `oneStageROOptVal`. -/
theorem IsOneStageROOptimal.obj_eq_optVal (h : IsOneStageROOptimal s U L x u) :
    dopObj s x = oneStageROOptVal s U L := by
  have hg : IsGreatest
      {v : ℝ | ∃ x' u', IsOneStageROFeasible U L x' u' ∧ v = dopObj s x'} (dopObj s x) :=
    ⟨⟨x, u, h.isOneStageROFeasible, rfl⟩, by rintro _ ⟨x', u', hx', rfl⟩; exact h.le hx'⟩
  rw [oneStageROOptVal_def, hg.csSup_eq]

end OneStageOptProjections

/-- Existence and attainment of an optimal `One-stage-RO` solution whenever feasible. -/
theorem exists_isOneStageROOptimal_of_nonempty (s : N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (hne : ∃ x u, IsOneStageROFeasible U L x u) :
    ∃ x u, IsOneStageROOptimal s U L x u ∧ dopObj s x = oneStageROOptVal s U L := by
  have hSfin := finite_isOneStageROFeasible_x U L
  obtain ⟨xStar, hxM, hxMax⟩ := hSfin.toFinset.exists_max_image (dopObj s)
    (let ⟨x, u, h⟩ := hne; ⟨x, hSfin.mem_toFinset.mpr ⟨u, h⟩⟩)
  obtain ⟨uStar, huStar⟩ := hSfin.mem_toFinset.mp hxM
  have hopt : IsOneStageROOptimal s U L xStar uStar :=
    ⟨huStar, fun x' u' h' ↦ hxMax x' (hSfin.mem_toFinset.mpr ⟨u', h'⟩)⟩
  exact ⟨xStar, uStar, hopt, hopt.obj_eq_optVal⟩

/-- Optimal-value identity between `One-stage-RO` under box uncertainty
`boxUncertaintySet dBar dHat Θ` (`0 ≤ Θ`, `0 ≤ dHat`) and `DOP` at
`upperExtremeWeight dBar dHat Θ`. -/
theorem oneStageROOptVal_box_eq_dopOptVal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    {Θ L : ℝ} (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b) :
    oneStageROOptVal s (boxUncertaintySet dBar dHat Θ) L =
      dopOptVal s (upperExtremeWeight dBar dHat Θ) L := by
  rw [oneStageROOptVal_def, dopOptVal_def]
  congr 1
  ext v
  simp only [isOneStageROFeasible_boxUncertaintySet_iff hΘ hdHat]

end OneStageModel

/-! ### Monotonicity in uncertainty set and `Θ` (Section 5) -/

section Monotonicity

variable {N : Type*} [Fintype N]

private lemma finite_oneStageObj_image (s : N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    {v : ℝ | ∃ x u, IsOneStageROFeasible U L x u ∧ v = dopObj s x}.Finite := by
  have himg : {v : ℝ | ∃ x u, IsOneStageROFeasible U L x u ∧ v = dopObj s x} =
      dopObj s '' {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsOneStageROFeasible U L x u} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨x, u, h, e⟩ ↦ ⟨x, ⟨u, h⟩, e.symm⟩, fun ⟨x, ⟨u, h⟩, e⟩ ↦ ⟨x, u, h, e.symm⟩⟩
  exact himg ▸ (finite_isOneStageROFeasible_x U L).image _

private lemma finite_twoStageConcObj_image (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧
      v = twoStageConcObj s dBar U L x}.Finite := by
  have himg : {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧
        v = twoStageConcObj s dBar U L x} =
      twoStageConcObj s dBar U L ''
        {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsFirstStageFeasible dBar dHat L x u} := by
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    exact ⟨fun ⟨x, u, h, e⟩ ↦ ⟨x, ⟨u, h⟩, e.symm⟩, fun ⟨x, ⟨u, h⟩, e⟩ ↦ ⟨x, u, h, e.symm⟩⟩
  exact himg ▸ (finite_isFirstStageFeasible_x dBar dHat L).image _

private lemma dopObj_nonneg_of_isMTZTourFlow {s : N → ℝ} (hs : ∀ i : N, 0 ≤ s i)
    {x : Option N → Option N → ℝ} {u : N → ℝ} (hmtz : Optimization.IsMTZTourFlow x u) :
    0 ≤ dopObj s x := by
  rw [dopObj_def]
  refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hs i) ?_
  rw [dopCustomerVisit_eq_sum_of_diag_zero (hmtz.self_eq_zero (some i))]
  exact Finset.sum_nonneg fun j _ ↦ (hmtz.isBinary (some i) j).nonneg

private lemma isRCFeasible_self_of_nonneg {dBar d : Option N → Option N → ℝ} {L : ℝ} (hL : 0 ≤ L)
    {x : Option N → Option N → ℝ} {u : N → ℝ} (hmtz : Optimization.IsMTZTourFlow x u) :
    IsRCFeasible dBar d L x x := by
  rw [isRCFeasible_iff]
  refine ⟨hmtz.isBinary, hmtz.self_eq_zero, fun _ _ ↦ le_rfl, fun j ↦ ?_, ?_⟩
  · rw [offDiagInSum_eq_sum_of_diag_zero hmtz.self_eq_zero (some j),
      offDiagOutSum_eq_sum_of_diag_zero hmtz.self_eq_zero (some j), hmtz.sum_out_eq_in_some j]
  · have hdiff : ∀ j : N, offDiagOutSum x (some j) - offDiagInSum x (some j) = 0 := fun j ↦ by
      rw [offDiagInSum_eq_sum_of_diag_zero hmtz.self_eq_zero (some j),
        offDiagOutSum_eq_sum_of_diag_zero hmtz.self_eq_zero (some j),
        hmtz.sum_out_eq_in_some j, sub_self]
    simp [hdiff, hL]

private lemma rcObj_self_eq_neg_dopObj (s : N → ℝ)
    {x : Option N → Option N → ℝ} {u : N → ℝ} (hmtz : Optimization.IsMTZTourFlow x u) :
    rcObj s x = -dopObj s x := by
  rw [rcObj_def, dopObj_def]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [offDiagInSum_eq_sum_of_diag_zero hmtz.self_eq_zero (some j),
    dopCustomerVisit_eq_sum_of_diag_zero (hmtz.self_eq_zero (some j)), hmtz.sum_out_eq_in_some j]

private lemma neg_dopObj_le_rcValue {s : N → ℝ} {dBar d : Option N → Option N → ℝ} {L : ℝ}
    (hL : 0 ≤ L) {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hmtz : Optimization.IsMTZTourFlow x u) : -dopObj s x ≤ rcValue s dBar d L x := by
  rw [rcValue_def, ← rcObj_self_eq_neg_dopObj s hmtz]
  have hset : {v : ℝ | ∃ y, IsRCFeasible dBar d L x y ∧ v = rcObj s y} =
      rcObj s '' {y | IsRCFeasible dBar d L x y} := by ext v; simp [eq_comm]
  exact le_csSup (hset ▸ ((finite_isRCFeasible_y dBar d L x).image (rcObj s)).bddAbove)
    ⟨x, isRCFeasible_self_of_nonneg hL hmtz, rfl⟩

/-- Antitonicity of `oneStageROOptVal` in `U` whenever the larger uncertainty set admits at least
one feasible tour. -/
theorem oneStageROOptVal_antitone_uncertainty (s : N → ℝ)
    {U₁ U₂ : Set (Option N → Option N → ℝ)} {L : ℝ} (hsub : U₁ ⊆ U₂)
    (hne : ∃ x u, IsOneStageROFeasible U₂ L x u) :
    oneStageROOptVal s U₂ L ≤ oneStageROOptVal s U₁ L := by
  rw [oneStageROOptVal_def, oneStageROOptVal_def]
  obtain ⟨x₀, u₀, hx₀⟩ := hne
  refine csSup_le_csSup (finite_oneStageObj_image s U₁ L).bddAbove
    ⟨dopObj s x₀, x₀, u₀, hx₀, rfl⟩ ?_
  rintro v ⟨x, u, hx, rfl⟩
  exact ⟨x, u, hx.mono_uncertainty hsub, rfl⟩

/-- Unconditional antitonicity of `oneStageROOptVal` in `U` when vertex scores are nonnegative. -/
theorem oneStageROOptVal_antitone_uncertainty_of_nonneg {s : N → ℝ} (hs : ∀ i : N, 0 ≤ s i)
    {U₁ U₂ : Set (Option N → Option N → ℝ)} {L : ℝ} (hsub : U₁ ⊆ U₂) :
    oneStageROOptVal s U₂ L ≤ oneStageROOptVal s U₁ L := by
  by_cases hne : ∃ x u, IsOneStageROFeasible U₂ L x u
  · exact oneStageROOptVal_antitone_uncertainty s hsub hne
  · have hS₂ : {v : ℝ | ∃ x u, IsOneStageROFeasible U₂ L x u ∧ v = dopObj s x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦ hne ⟨x, u, hx⟩
    rw [oneStageROOptVal_def, hS₂, Real.sSup_empty]
    by_cases hne₁ : ∃ x u, IsOneStageROFeasible U₁ L x u
    · obtain ⟨x₁, u₁, hx₁⟩ := hne₁
      rw [oneStageROOptVal_def]
      exact (dopObj_nonneg_of_isMTZTourFlow hs hx₁.isMTZTourFlow).trans
        (le_csSup (finite_oneStageObj_image s U₁ L).bddAbove ⟨x₁, u₁, hx₁, rfl⟩)
    · have hS₁ : {v : ℝ | ∃ x u, IsOneStageROFeasible U₁ L x u ∧ v = dopObj s x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦ hne₁ ⟨x, u, hx⟩
      rw [oneStageROOptVal_def, hS₁, Real.sSup_empty]

/-- Antitonicity of `oneStageROOptVal` in the box uncertainty size parameter `Θ`. -/
theorem oneStageROOptVal_box_antitone_theta {s : N → ℝ} (hs : ∀ i : N, 0 ≤ s i)
    (dBar dHat : Option N → Option N → ℝ) {Θ₁ Θ₂ L : ℝ} (hΘ : Θ₁ ≤ Θ₂) :
    oneStageROOptVal s (boxUncertaintySet dBar dHat Θ₂) L ≤
      oneStageROOptVal s (boxUncertaintySet dBar dHat Θ₁) L :=
  oneStageROOptVal_antitone_uncertainty_of_nonneg hs (boxUncertaintySet_mono dBar dHat hΘ)

/-- Antitonicity of `twoStageConcOptVal` under inclusion `U₁ ⊆ U₂` for nonempty `U₁` and `0 ≤ L`.
-/
theorem twoStageConcOptVal_antitone_uncertainty (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {U₁ U₂ : Set (Option N → Option N → ℝ)} {L : ℝ}
    (hU₁ : U₁.Nonempty) (hsub : U₁ ⊆ U₂) (hL : 0 ≤ L) :
    twoStageConcOptVal s dBar dHat U₂ L ≤ twoStageConcOptVal s dBar dHat U₁ L := by
  rw [twoStageConcOptVal_def, twoStageConcOptVal_def]
  by_cases hne : ∃ x u, IsFirstStageFeasible dBar dHat L x u
  · refine csSup_le (let ⟨x₀, u₀, hx₀⟩ := hne; ⟨_, x₀, u₀, hx₀, rfl⟩) ?_
    rintro _ ⟨x, u, hx, rfl⟩
    have hobj_le : twoStageConcObj s dBar U₂ L x ≤ twoStageConcObj s dBar U₁ L x := by
      rw [twoStageConcObj_def, twoStageConcObj_def, add_le_add_iff_left]
      obtain ⟨d₁, hd₁⟩ := hU₁
      refine csInf_le_csInf ⟨-dopObj s x, ?_⟩ ⟨rcValue s dBar d₁ L x, d₁, hd₁, rfl⟩ ?_
      · rintro _ ⟨d, _, rfl⟩
        exact neg_dopObj_le_rcValue hL hx.isMTZTourFlow
      · rintro v ⟨d, hd, rfl⟩
        exact ⟨d, hsub hd, rfl⟩
    exact hobj_le.trans
      (le_csSup (finite_twoStageConcObj_image s dBar dHat U₁ L).bddAbove ⟨x, u, hx, rfl⟩)
  · have hempty : ∀ U', {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧
        v = twoStageConcObj s dBar U' L x} = ∅ := fun U' ↦
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦ hne ⟨x, u, hx⟩
    rw [hempty U₂, hempty U₁]

/-- Antitonicity of `twoStageConcOptVal` in `Θ` (`0 ≤ Θ₁ ≤ Θ₂`, `0 ≤ L`). -/
theorem twoStageConcOptVal_box_antitone_theta (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ₁ Θ₂ L : ℝ} (hΘ₁ : 0 ≤ Θ₁) (hΘ : Θ₁ ≤ Θ₂)
    (hL : 0 ≤ L) :
    twoStageConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ₂) L ≤
      twoStageConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ₁) L :=
  twoStageConcOptVal_antitone_uncertainty s dBar dHat
    ((boxUncertaintySet_nonempty_iff dBar dHat).mpr hΘ₁) (boxUncertaintySet_mono dBar dHat hΘ) hL

/-- Antitonicity of `twoStageSeqOptVal` in `Θ` (`0 ≤ Θ₁ ≤ Θ₂`) under the triangle inequality on
`dBar` and big-`M` bound at `Θ₂`. -/
theorem twoStageSeqOptVal_box_antitone_theta (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ₁ Θ₂ L M : ℝ}
    (hΘ₁ : 0 ≤ Θ₁) (hΘ : Θ₁ ≤ Θ₂) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ₂) dBar T k ≤ L + M) :
    twoStageSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ₂) L M ≤
      twoStageSeqOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ₁) L M := by
  have hM₁ : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ₁) dBar T k ≤ L + M := by
    intro T hne hnd hfirst k hk1 hk2
    have hle : ∀ a b, upperExtremeWeight dBar dHat Θ₁ a b ≤
        upperExtremeWeight dBar dHat Θ₂ a b := fun a b ↦ by
      simp only [upperExtremeWeight_apply]
      linarith [mul_le_mul_of_nonneg_right hΘ (hdHat a b)]
    exact (tourPrefixReturnLength_mono_weight hle (fun _ _ ↦ le_rfl) T k).trans
      (hM T hne hnd hfirst k hk1 hk2)
  rw [twoStageSeqOptVal_box_eq_twoStageConcOptVal s dBar dHat hΘ₁ hdHat hdBar htri hL hs hM₁,
    twoStageSeqOptVal_box_eq_twoStageConcOptVal s dBar dHat (hΘ₁.trans hΘ) hdHat hdBar htri hL
      hs hM]
  exact twoStageConcOptVal_box_antitone_theta s dBar dHat hΘ₁ hΘ hL

end Monotonicity

/-! ### Comparison between `One-stage-RO` and two-stage robust models -/

section Comparison

variable {N : Type*} [Fintype N]

/-- Any `One-stage-RO`-feasible tour `(x, u)` attains at least as high an objective in
`Two-stage-Concurrent` as in `One-stage-RO` whenever `U` is nonempty. -/
theorem dopObj_le_twoStageConcObj_of_isOneStageROFeasible (s : N → ℝ)
    {dBar : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L : ℝ}
    (hU : U.Nonempty) {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hfeas : IsOneStageROFeasible U L x u) :
    dopObj s x ≤ twoStageConcObj s dBar U L x := by
  rw [twoStageConcObj_def, le_add_iff_nonneg_right]
  refine le_csInf ?_ ?_
  · obtain ⟨d₀, hd₀⟩ := hU
    exact ⟨rcValue s dBar d₀ L x, d₀, hd₀, rfl⟩
  · rintro _ ⟨d, hd, rfl⟩
    have h0_feas : IsRCFeasible dBar d L x 0 := by
      rw [isRCFeasible_iff]
      refine ⟨fun _ _ ↦ Or.inl rfl, fun _ ↦ rfl,
        fun a b ↦ (hfeas.isMTZTourFlow.isBinary a b).nonneg, fun j ↦ by simp, ?_⟩
      simpa [tourArcWeightSum_def] using hfeas.length_le_of_mem hd
    rw [rcValue_def, ← rcObj_zero s]
    have hset : {v : ℝ | ∃ y, IsRCFeasible dBar d L x y ∧ v = rcObj s y} =
        rcObj s '' {y | IsRCFeasible dBar d L x y} := by ext v; simp [eq_comm]
    exact le_csSup (hset ▸ ((finite_isRCFeasible_y dBar d L x).image (rcObj s)).bddAbove)
      ⟨0, h0_feas, rfl⟩

/-- Optimal value dominance: under box uncertainty `boxUncertaintySet dBar dHat Θ` (`0 ≤ Θ`,
`0 ≤ dHat`, `0 ≤ L`), `One-stage-RO` never exceeds `Two-stage-Concurrent`. -/
theorem oneStageROOptVal_le_twoStageConcOptVal_box (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ L : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b) (hL : 0 ≤ L) :
    oneStageROOptVal s (boxUncertaintySet dBar dHat Θ) L ≤
      twoStageConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L := by
  let U := boxUncertaintySet dBar dHat Θ
  have hU : U.Nonempty := (boxUncertaintySet_nonempty_iff dBar dHat).mpr hΘ
  rw [oneStageROOptVal_def, twoStageConcOptVal_def]
  change sSup {v : ℝ | ∃ x u, IsOneStageROFeasible U L x u ∧ v = dopObj s x} ≤
    sSup {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧ v = twoStageConcObj s dBar U L x}
  by_cases hne1 : ∃ x u, IsOneStageROFeasible U L x u
  · obtain ⟨x₀, u₀, hx₀⟩ := hne1
    refine csSup_le ⟨dopObj s x₀, x₀, u₀, hx₀, rfl⟩ ?_
    rintro _ ⟨x, u, hx, rfl⟩
    have hfirst := hx.to_isFirstStageFeasible_box hΘ hdHat
    exact (dopObj_le_twoStageConcObj_of_isOneStageROFeasible s hU hx).trans
      (le_csSup (finite_twoStageConcObj_image s dBar dHat U L).bddAbove ⟨x, u, hfirst, rfl⟩)
  · have hS₁ : {v : ℝ | ∃ x u, IsOneStageROFeasible U L x u ∧ v = dopObj s x} = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦ hne1 ⟨x, u, hx⟩
    rw [hS₁, Real.sSup_empty]
    by_cases hne2 : ∃ x u, IsFirstStageFeasible dBar dHat L x u
    · obtain ⟨x₂, u₂, hx₂⟩ := hne2
      have h0 : 0 ≤ twoStageConcObj s dBar U L x₂ := by
        rw [twoStageConcObj_def, ← neg_le_iff_add_nonneg']
        refine le_csInf ?_ ?_
        · obtain ⟨d₀, hd₀⟩ := hU
          exact ⟨rcValue s dBar d₀ L x₂, d₀, hd₀, rfl⟩
        · rintro _ ⟨d, _, rfl⟩
          exact neg_dopObj_le_rcValue hL hx₂.isMTZTourFlow
      exact h0.trans
        (le_csSup (finite_twoStageConcObj_image s dBar dHat U L).bddAbove ⟨x₂, u₂, hx₂, rfl⟩)
    · have hS₂ : {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧
          v = twoStageConcObj s dBar U L x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦ hne2 ⟨x, u, hx⟩
      rw [hS₂, Real.sSup_empty]

/-- Optimal value dominance against all four equivalent two-stage and static robust models. -/
theorem oneStageROOptVal_le_fourModel_box (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ L M : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b)
    (htri : ∀ a b : Option N, dBar a none ≤ dBar a b + dBar b none)
    (hL : 0 ≤ L) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
        tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M) :
    let U := boxUncertaintySet dBar dHat Θ
    oneStageROOptVal s U L ≤ twoStageSeqOptVal s dBar dHat U L M ∧
      oneStageROOptVal s U L ≤ staticSeqOptVal s dBar dHat U L M ∧
      oneStageROOptVal s U L ≤ staticConcOptVal s dBar dHat U L ∧
      oneStageROOptVal s U L ≤ twoStageConcOptVal s dBar dHat U L := by
  intro U
  have hle := oneStageROOptVal_le_twoStageConcOptVal_box s dBar dHat hΘ hdHat hL
  have h4 := fourModelOptVal_eq_box s dBar dHat hΘ hdHat hdBar htri hL hs hM
  exact ⟨hle.trans_eq (h4.1.trans (h4.2.1.trans h4.2.2)).symm,
    hle.trans_eq (h4.2.1.trans h4.2.2).symm, hle.trans_eq h4.2.2.symm, hle⟩

end Comparison

/-! ### Concrete 2D Euclidean strict-separation witness (`One-stage-RO` < two-stage) -/

section Witness

private noncomputable def cmpTriPos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => WithLp.toLp 2 ![0, 0]
  | some 0 => WithLp.toLp 2 ![3, 0]
  | some 1 => WithLp.toLp 2 ![3, 4]

private lemma cmpTri_dists :
    let dBar := euclideanWeights cmpTriPos
    dBar none (some 0) = 3 ∧ dBar (some 0) none = 3 ∧
      dBar none (some 1) = 5 ∧ dBar (some 1) none = 5 ∧
      dBar (some 0) (some 1) = 4 ∧ dBar (some 1) (some 0) = 4 := by
  let dBar := euclideanWeights cmpTriPos
  have h0 : dBar none (some 0) = 3 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h1 : dBar none (some 1) = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h01 : dBar (some 0) (some 1) = 4 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  refine ⟨h0, by simpa [dBar, dist_comm] using h0, h1, by simpa [dBar, dist_comm] using h1,
    h01, by simpa [dBar, dist_comm] using h01⟩

private lemma cmpTri_metrics :
    let dBar := euclideanWeights cmpTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    tourArcWeightSum dU (Optimization.tourArcFlow ([0] : List (Fin 2))) = 33 / 5 ∧
      tourArcWeightSum dU (Optimization.tourArcFlow ([1] : List (Fin 2))) = 11 ∧
      tourArcWeightSum dU (Optimization.tourArcFlow ([0, 1] : List (Fin 2))) = 66 / 5 ∧
      tourArcWeightSum dU (Optimization.tourArcFlow ([1, 0] : List (Fin 2))) = 66 / 5 ∧
      tourPrefixReturnLength dU dBar [0] 1 = 63 / 10 ∧
      tourPrefixReturnLength dU dBar [1] 1 = 105 / 10 ∧
      tourPrefixReturnLength dU dBar [0, 1] 1 = 63 / 10 ∧
      tourPrefixReturnLength dU dBar [0, 1] 2 = 127 / 10 ∧
      tourPrefixReturnLength dU dBar [1, 0] 1 = 21 / 2 ∧
      tourPrefixReturnLength dU dBar [1, 0] 2 = 129 / 10 := by
  intro dBar dU
  obtain ⟨hn0, h0n, hn1, h1n, h01, h10⟩ := cmpTri_dists
  have hdu : ∀ a b, dU a b = (11 / 10 : ℝ) * dBar a b := fun a b ↦ by
    simp only [dU, upperExtremeWeight_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [tourArcWeightSum_tourArcFlow (by decide) (by decide) dU]
    simp only [List.head_cons, List.getLast_singleton, List.length_cons, List.length_nil,
      Nat.sub_self, Finset.sum_range_zero, add_zero, dBar, hdu, hn0, h0n]; norm_num
  · rw [tourArcWeightSum_tourArcFlow (by decide) (by decide) dU]
    simp only [List.head_cons, List.getLast_singleton, List.length_cons, List.length_nil,
      Nat.sub_self, Finset.sum_range_zero, add_zero, dBar, hdu, hn1, h1n]; norm_num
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

private lemma cmpTri_hM :
    let dBar := euclideanWeights cmpTriPos
    let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
    let dU := upperExtremeWeight dBar dHat (1 / 2)
    ∀ T' : List (Fin 2), T' ≠ [] → T'.Nodup → IsFirstStageFeasible dBar dHat (21 / 2)
        (Optimization.tourArcFlow T') (Optimization.tourOrderPotential T') →
      ∀ k : ℕ, 1 ≤ k → k ≤ T'.length → tourPrefixReturnLength dU dBar T' k ≤ 21 / 2 + 10 := by
  intro dBar dHat dU T' hne' hnd' hfirst' k hk1 hk2
  obtain ⟨_, _, _, _, hr0, hr1, hr01_1, hr01_2, hr10_1, hr10_2⟩ := cmpTri_metrics
  dsimp only [dU, dBar, dHat]
  rcases tourList_fin2_eq_of_isMTZTourFlow hne' hnd' hfirst'.isMTZTourFlow with
    rfl | rfl | rfl | rfl
  · obtain rfl : k = 1 := (by simp at hk2; omega)
    linarith [hr0]
  · obtain rfl : k = 1 := (by simp at hk2; omega)
    linarith [hr1]
  · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> linarith [hr01_1, hr01_2]
  · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> linarith [hr10_1, hr10_2]

private lemma cmpTri_oneStageROOptimal :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights cmpTriPos
    let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
    IsOneStageROOptimal s (boxUncertaintySet dBar dHat (1 / 2)) (21 / 2)
      (Optimization.tourArcFlow [0]) (Optimization.tourOrderPotential [0]) := by
  intro s dBar dHat
  have hΘ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hdHat_nn : ∀ a b, 0 ≤ dHat a b :=
    fun a b ↦ mul_nonneg (by norm_num) (euclideanWeights_nonneg cmpTriPos a b)
  obtain ⟨hlen0, hlen1, hlen01, hlen10, _, _, _, _, _, _⟩ := cmpTri_metrics
  refine ⟨(isOneStageROFeasible_boxUncertaintySet_iff hΘ hdHat_nn).mpr
    ((isDOPFeasible_tourArcFlow_iff (by decide) (by decide)).mpr
      (by dsimp only [dBar, dHat]; linarith [hlen0])),
    fun x' u' hx' ↦ ?_⟩
  have hdop' := (isOneStageROFeasible_boxUncertaintySet_iff hΘ hdHat_nn).mp hx'
  obtain ⟨T', hne', hnd', rfl, _, _⟩ := hdop'.isMTZTourFlow.exists_tourList
  have hlen' := hdop'.length_le
  dsimp only [dBar, dHat] at hlen'
  rw [dopObj_tourArcFlow_eq_listSum s hnd', dopObj_tourArcFlow_eq_listSum s (by decide)]
  rcases tourList_fin2_eq_of_isMTZTourFlow hne' hnd' hdop'.isMTZTourFlow with
    rfl | rfl | rfl | rfl
  · exact le_rfl
  · linarith [hlen1]
  · linarith [hlen01]
  · linarith [hlen10]

private lemma cmpTri_rcOptimal_10 :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights cmpTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    let T : List (Fin 2) := [1, 0]
    IsRCOptimal s dBar dU (21 / 2) (Optimization.tourArcFlow T) (suffixCancelFlow T 1) := by
  intro s dBar dU T
  obtain ⟨_, _, _, hlen10, _, _, _, _, hpre1, hpre2⟩ := cmpTri_metrics
  have hTne : T ≠ [] := List.cons_ne_nil _ _; have hTnd : T.Nodup := by decide
  refine ⟨(isRCFeasible_suffixCancelFlow_iff dBar dU (21 / 2) hTne hTnd (by decide)).mpr (by
    simp only [T, List.length_cons, List.length_nil]
    norm_num
    dsimp only [dU, dBar]; linarith [hpre1]), fun y' hy' ↦ ?_⟩
  obtain ⟨k, hk_le, rfl⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible hTnd hy'
  have hfk := (isRCFeasible_suffixCancelFlow_iff dBar dU (21 / 2) hTne hTnd hk_le).mp hy'
  dsimp only [dU, dBar] at hfk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [T] at hk_le; omega with
    rfl | rfl | rfl | rfl
  · rw [rcObj_suffixCancelFlow s hTnd (by decide), rcObj_suffixCancelFlow s hTnd (by decide)]
    simp [T, Finset.sum_range_succ, s]
  · exact le_rfl
  · simp only [T, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hpre2]
  · simp only [T, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hlen10]

private lemma cmpTri_rcValue_01_le :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights cmpTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    rcValue s dBar dU (21 / 2) (Optimization.tourArcFlow ([0, 1] : List (Fin 2))) ≤ -20 := by
  intro s dBar dU
  obtain ⟨_, _, hlen01, _, _, _, _, hpre01_2, _, _⟩ := cmpTri_metrics
  let T01 : List (Fin 2) := [0, 1]
  have h01ne : T01 ≠ [] := List.cons_ne_nil _ _; have h01nd : T01.Nodup := by decide
  obtain ⟨y', hy'_opt, hy'_val⟩ := exists_isRCOptimal_of_nonempty s dBar dU (21 / 2)
    (Optimization.tourArcFlow T01)
    (exists_isRCFeasible_of_tourArcFlow dBar dU (by norm_num) h01ne h01nd)
  obtain ⟨k, hk_le, hy'k⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible h01nd hy'_opt.isRCFeasible
  have hfk := (isRCFeasible_suffixCancelFlow_iff dBar dU (21 / 2) h01ne h01nd hk_le).mp
    (hy'k ▸ hy'_opt.isRCFeasible)
  dsimp only [dU, dBar] at hfk
  rw [← hy'_val, hy'k]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [T01] at hk_le; omega with
    rfl | rfl | rfl | rfl
  · rw [rcObj_suffixCancelFlow s h01nd (by decide)]; simp [T01, Finset.sum_range_succ, s]
  · rw [rcObj_suffixCancelFlow s h01nd (by decide)]; simp [T01, s]
  · simp only [T01, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hpre01_2]
  · simp only [T01, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hlen01]

private lemma cmpTri_rcValue_nonpos (dBar dU : Option (Fin 2) → Option (Fin 2) → ℝ)
    {T : List (Fin 2)} (hne : T ≠ []) (hnd : T.Nodup) :
    rcValue ![10, 20] dBar dU (21 / 2) (Optimization.tourArcFlow T) ≤ 0 := by
  have hs_nn : ∀ i : Fin 2, 0 ≤ (![10, 20] : Fin 2 → ℝ) i := fun i ↦ by fin_cases i <;> norm_num
  obtain ⟨y', hy'_opt, hy'_val⟩ := exists_isRCOptimal_of_nonempty ![10, 20] dBar dU (21 / 2)
    (Optimization.tourArcFlow T) (exists_isRCFeasible_of_tourArcFlow dBar dU (by norm_num) hne hnd)
  rw [← hy'_val]
  exact rcObj_nonpos_of_nonneg hs_nn fun a b ↦ (hy'_opt.isRCFeasible.y_bin a b).nonneg

/-- Concrete 2-customer Euclidean separation witness on `Fin 2` (`3–4–5` right triangle with
`dHat = (1 / 5 : ℝ) • dBar`, `Θ = 1 / 2`, `L = 21 / 2`, `M = 10`): `One-stage-RO` attains optimal
value `10` (via tour `[0]`), whereas all four equivalent two-stage and static robust models (plus
the `Static-Sequential` LP relaxation) attain `20` (via tour `[1, 0]` with nontrivial recourse),
strictly dominating `One-stage-RO` (`10 < 20`). -/
theorem exists_oneStageRO_lt_twoStage_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)) (s : Fin 2 → ℝ)
      (x₁ : Option (Fin 2) → Option (Fin 2) → ℝ) (u₁ : Fin 2 → ℝ)
      (x₂ : Option (Fin 2) → Option (Fin 2) → ℝ) (u₂ : Fin 2 → ℝ)
      (xPos : Option (Fin 2) → Option (Fin 2) → Fin 2 → ℝ) (ySeq : Fin 2 → ℝ)
      (z : Fin 2 → ℝ) (yConc : Option (Fin 2) → Option (Fin 2) → ℝ),
      let dBar := euclideanWeights pos
      let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
      let U := boxUncertaintySet dBar dHat (1 / 2)
      IsOneStageROOptimal s U (21 / 2) x₁ u₁ ∧
        IsTwoStageSeqOptimal s dBar dHat U (21 / 2) 10 x₂ u₂ ∧
        IsStaticSeqOptimal s dBar dHat U (21 / 2) 10 x₂ u₂ xPos ySeq z ∧
        IsStaticSeqRelaxedOptimal s dBar dHat U (21 / 2) 10 x₂ u₂ xPos ySeq z ∧
        IsStaticConcOptimal s dBar dHat U (21 / 2) x₂ u₂ yConc ∧
        IsTwoStageConcOptimal s dBar dHat U (21 / 2) x₂ u₂ ∧
        yConc ≠ 0 ∧
        oneStageROOptVal s U (21 / 2) = 10 ∧
        twoStageSeqOptVal s dBar dHat U (21 / 2) 10 = 20 ∧
        staticSeqOptVal s dBar dHat U (21 / 2) 10 = 20 ∧
        staticSeqRelaxedOptVal s dBar dHat U (21 / 2) 10 = 20 ∧
        staticConcOptVal s dBar dHat U (21 / 2) = 20 ∧
        twoStageConcOptVal s dBar dHat U (21 / 2) = 20 ∧
        oneStageROOptVal s U (21 / 2) < twoStageConcOptVal s dBar dHat U (21 / 2) := by
  let s : Fin 2 → ℝ := ![10, 20]; let dBar := euclideanWeights cmpTriPos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
  let U := boxUncertaintySet dBar dHat (1 / 2); let dU := upperExtremeWeight dBar dHat (1 / 2)
  let x₁ := Optimization.tourArcFlow ([0] : List (Fin 2))
  let u₁ := Optimization.tourOrderPotential ([0] : List (Fin 2))
  let T₂ : List (Fin 2) := [1, 0]; let x₂ := Optimization.tourArcFlow T₂
  let u₂ := Optimization.tourOrderPotential T₂; let yConc := suffixCancelFlow T₂ 1
  have hΘ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hdHat_nn : ∀ a b, 0 ≤ dHat a b :=
    fun a b ↦ mul_nonneg (by norm_num) (euclideanWeights_nonneg cmpTriPos a b)
  have hdBar_nn : ∀ a b, 0 ≤ dBar a b := euclideanWeights_nonneg cmpTriPos
  have htri : ∀ a b : Option (Fin 2), dBar a none ≤ dBar a b + dBar b none := fun a b ↦
    euclideanWeights_triangle cmpTriPos a b none
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hd_nn : ∀ d ∈ U, ∀ a b, 0 ≤ d a b := fun d hd a b ↦ by
    have hlow := lowerExtremeWeight_le_of_mem_boxUncertaintySet hdHat_nn hd a b
    simp only [lowerExtremeWeight_apply, dHat, Pi.smul_apply, smul_eq_mul] at hlow
    linarith [euclideanWeights_nonneg cmpTriPos a b]
  obtain ⟨_, h0n, hn1, _, _, h10⟩ := cmpTri_dists
  have hfirst₂ : IsFirstStageFeasible dBar dHat (21 / 2) x₂ u₂ := by
    refine ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential (by decide) (by decide), ?_⟩
    rw [tourArcWeightSum_tourArcFlow (by decide) (by decide), show T₂.length - 1 = 1 from rfl,
      Finset.sum_range_one]
    simp only [T₂, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.getElem_cons_zero, List.getElem_cons_succ, dHat, dBar, Pi.smul_apply, smul_eq_mul,
      hn1, h10, h0n]; norm_num
  have hyConc_rc := cmpTri_rcOptimal_10
  have hyConc_stat : IsStaticConcFeasible dBar dHat U (21 / 2) x₂ u₂ yConc :=
    (isStaticConcFeasible_boxUncertaintySet_iff hΘ hdHat_nn).mpr ⟨hfirst₂, hyConc_rc.isRCFeasible⟩
  have hyConc_ne0 : yConc ≠ 0 := fun h0 ↦ by
    have h1 : offDiagInSum yConc (some 0) = 1 := by
      rw [offDiagInSum_suffixCancelFlow (by decide) 1 0]; simp [T₂]
    have h1' : offDiagInSum yConc (some 0) = 0 := by rw [h0, offDiagInSum_zero]
    linarith
  have hobjConc : staticConcObj s x₂ yConc = 20 := by
    rw [staticConcObj_def, dopObj_tourArcFlow_eq_listSum s (by decide),
      rcObj_suffixCancelFlow s (by decide) (by decide)]; norm_num [T₂, s]
  have htwoStageVal : twoStageConcObj s dBar U (21 / 2) x₂ = 20 := by
    rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
      (by decide) (by decide), ← hyConc_rc.rcObj_eq_rcValue, ← staticConcObj_def, hobjConc]
  have htwoConcOpt : IsTwoStageConcOptimal s dBar dHat U (21 / 2) x₂ u₂ := by
    refine ⟨hfirst₂, fun x' u' hx' ↦ ?_⟩
    rw [htwoStageVal]
    rcases isMTZTourFlow_fin2_cases hx'.isMTZTourFlow with rfl | rfl | rfl | rfl
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := cmpTri_rcValue_nonpos dBar dU (T := [0]) (by decide) (by decide)
      norm_num [s]; linarith
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := cmpTri_rcValue_nonpos dBar dU (T := [1]) (by decide) (by decide)
      norm_num [s]; linarith
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat_nn (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := cmpTri_rcValue_01_le
      norm_num [s]; linarith
    · exact le_of_eq htwoStageVal
  have hstatConcOpt : IsStaticConcOptimal s dBar dHat U (21 / 2) x₂ u₂ yConc :=
    ⟨hyConc_stat, fun x' u' y' hy' ↦ by
      obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat_nn (by norm_num)
        hy'.isFirstStageFeasible
      exact (hgreat.2 ⟨y', hy', rfl⟩).trans ((htwoConcOpt.le hy'.isFirstStageFeasible).trans
        (by rw [htwoStageVal, hobjConc]))⟩
  obtain ⟨xPos, ySeq, z, hstatSeqOpt, _⟩ := hstatConcOpt.exists_isStaticSeqOptimal_box
    hΘ hdHat_nn hdBar_nn htri (by norm_num) hs_nn cmpTri_hM
  have hOneOpt := cmpTri_oneStageROOptimal
  have hOneVal : oneStageROOptVal s U (21 / 2) = 10 := by
    rw [← hOneOpt.obj_eq_optVal, dopObj_tourArcFlow_eq_listSum s (by decide)]; norm_num [s]
  have h4 := fourModelOptVal_eq_box s dBar dHat hΘ hdHat_nn hdBar_nn htri (by norm_num) hs_nn
    cmpTri_hM
  have hconcVal : twoStageConcOptVal s dBar dHat U (21 / 2) = 20 := by
    rw [← htwoConcOpt.obj_eq_optVal, htwoStageVal]
  have hrelVal :
      staticSeqRelaxedOptVal s dBar dHat U (21 / 2) 10 =
        staticSeqOptVal s dBar dHat U (21 / 2) 10 :=
    staticSeqRelaxedOptVal_eq_staticSeqOptVal s hd_nn (fun a ↦ hdBar_nn a none) hs_nn
  exact ⟨cmpTriPos, s, x₁, u₁, x₂, u₂, xPos, ySeq, z, yConc, hOneOpt,
    (isTwoStageSeqOptimal_box_iff_isTwoStageConcOptimal hΘ hdHat_nn hdBar_nn htri (by norm_num)
      hs_nn cmpTri_hM).mpr htwoConcOpt, hstatSeqOpt,
    hstatSeqOpt.to_relaxedOptimal hd_nn (fun a ↦ hdBar_nn a none) hs_nn, hstatConcOpt,
    htwoConcOpt, hyConc_ne0, hOneVal, by linarith [h4.1, h4.2.1, h4.2.2, hconcVal],
    by linarith [h4.2.1, h4.2.2, hconcVal], by linarith [hrelVal, h4.2.1, h4.2.2, hconcVal],
    by linarith [h4.2.2, hconcVal], hconcVal, by linarith [hOneVal, hconcVal]⟩

end Witness

end Papers.arxiv_1701_00090.Orienteering
