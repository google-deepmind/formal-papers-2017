module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ke Shang, Felix T. S. Chan, Stephen Karungaru,
   Kenji Terada, Zuren Feng, and Liangjun Ke, "Two-stage robust optimization for orienteering
   problem with stochastic weights", arXiv:1701.00090 (v1), https://arxiv.org/abs/1701.00090.
   Original paper copyright (c) 2016–2017 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no endorsement by
   the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00090.ConcurrentRecourse

/-!
# Two-Stage and Static Concurrent Robust Models for OPSW

Formalization of Section 4.2 of Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren
Feng, and Liangjun Ke, *Two-stage robust optimization for orienteering problem with stochastic
weights* (`2ro.tex`, `arXiv:1701.00090v1`): the two-stage robust
concurrent-recourse model (`Two-stage-Concurrent`, `\label{2roc:1}`), the static robust
concurrent-recourse model (`Static-Concurrent`, `\label{sro:2}`, `\label{sroc:2}`), their exact
equivalence under box uncertainty (Theorem 2, `\label{thm:3}`), and a concrete 2D Euclidean
non-vacuity witness on `Fin 2`.

## Main declarations

- **Two-stage Concurrent model (`\label{2roc:1}`)**: `Orienteering.twoStageConcObj`,
  `Orienteering.isRCFeasible_suffixCancelFlow_zero`,
  `Orienteering.exists_isRCFeasible_of_tourArcFlow`,
  `Orienteering.exists_isRCFeasible_of_isMTZTourFlow`, `Orienteering.finite_rcValue_set`,
  `Orienteering.exists_isLeast_rcValue_of_nonempty`,
  `Orienteering.twoStageConcObj_box_eq_upperExtremeWeight`,
  `Orienteering.twoStageConcObj_box_eq_upperExtremeWeight_of_isMTZTourFlow`,
  `Orienteering.twoStageConcOptVal`, `Orienteering.IsTwoStageConcOptimal`,
  `Orienteering.IsTwoStageConcOptimal.obj_eq_optVal`,
  `Orienteering.exists_isTwoStageConcOptimal_of_nonempty`.
- **Static Concurrent model (`\label{sro:2}`, `\label{sroc:2}`)**:
  `Orienteering.IsStaticConcFeasible`, `Orienteering.IsStaticConcFeasible.isRCFeasible`,
  `Orienteering.isStaticConcFeasible_iff_forall`,
  `Orienteering.isStaticConcFeasible_boxUncertaintySet_iff`, `Orienteering.staticConcObj`,
  `Orienteering.staticConcObj_eq_sum`, `Orienteering.finite_isStaticConcFeasible_vars`,
  `Orienteering.staticConcOptVal`, `Orienteering.IsStaticConcOptimal`,
  `Orienteering.IsStaticConcOptimal.obj_eq_optVal`,
  `Orienteering.exists_isStaticConcOptimal_of_nonempty`.
- **Equivalence under box uncertainty (`\label{thm:3}`)**:
  `Orienteering.twoStageConcObj_box_eq_sSup_staticConc`,
  `Orienteering.twoStageConcOptVal_box_eq_staticConcOptVal`,
  `Orienteering.IsStaticConcOptimal.staticConcObj_eq_twoStageConcObj_box`,
  `Orienteering.IsStaticConcOptimal.to_isTwoStageConcOptimal_box`,
  `Orienteering.IsTwoStageConcOptimal.exists_isStaticConcOptimal_box`.
- **Non-vacuity witness**: `Orienteering.exists_twoStageConc_and_staticConc_equiv_fin2`.

## Source correspondence

- Section 4.2 (`\label{2roc:1}`): `Orienteering.twoStageConcObj`,
  `Orienteering.exists_isLeast_rcValue_of_nonempty`,
  `Orienteering.twoStageConcObj_box_eq_upperExtremeWeight`, `Orienteering.twoStageConcOptVal`,
  `Orienteering.IsTwoStageConcOptimal`, `Orienteering.exists_isTwoStageConcOptimal_of_nonempty`.
- Section 4.2 (`\label{sro:2}`, `\label{sroc:2}`): `Orienteering.IsStaticConcFeasible`,
  `Orienteering.isStaticConcFeasible_iff_forall`,
  `Orienteering.isStaticConcFeasible_boxUncertaintySet_iff`, `Orienteering.staticConcObj`,
  `Orienteering.staticConcObj_eq_sum`, `Orienteering.finite_isStaticConcFeasible_vars`,
  `Orienteering.staticConcOptVal`, `Orienteering.IsStaticConcOptimal`,
  `Orienteering.exists_isStaticConcOptimal_of_nonempty`.
- Section 4.2 (Theorem 2, `\label{thm:3}`): `Orienteering.twoStageConcObj_box_eq_sSup_staticConc`,
  `Orienteering.twoStageConcOptVal_box_eq_staticConcOptVal`,
  `Orienteering.IsStaticConcOptimal.to_isTwoStageConcOptimal_box`,
  `Orienteering.IsTwoStageConcOptimal.exists_isStaticConcOptimal_box`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

/-! ### Two-stage Concurrent model (`Two-stage-Concurrent`, `\label{2roc:1}`) -/

section TwoStageConcurrent

/-- Objective function `dopObj s x + sInf {v | ∃ d ∈ U, v = rcValue s dBar d L x}` of the
two-stage robust concurrent-recourse model `Two-stage-Concurrent`. -/
noncomputable def twoStageConcObj {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) : ℝ :=
  dopObj s x + sInf {v : ℝ | ∃ d ∈ U, v = rcValue s dBar d L x}

lemma twoStageConcObj_def {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) :
    twoStageConcObj s dBar U L x =
      dopObj s x + sInf {v : ℝ | ∃ d ∈ U, v = rcValue s dBar d L x} := rfl

/-- Whenever `0 ≤ L` and `T` is a nonempty duplicate-free customer list, `suffixCancelFlow T 0`
is concurrent-recourse feasible for `Optimization.tourArcFlow T` under arbitrary weights
`(dBar, d)`. -/
theorem isRCFeasible_suffixCancelFlow_zero {N : Type*} [Fintype N]
    (dBar d : Option N → Option N → ℝ) {L : ℝ} (hL : 0 ≤ L) {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) :
    IsRCFeasible dBar d L (Optimization.tourArcFlow T) (suffixCancelFlow T 0) :=
  (isRCFeasible_suffixCancelFlow_iff dBar d L hne hnd (Nat.zero_le _)).mpr (by simpa using hL)

/-- Whenever `0 ≤ L` and `T` is a nonempty duplicate-free customer list, the concurrent-recourse
feasible set for `Optimization.tourArcFlow T` is nonempty for any `(dBar, d)`. -/
theorem exists_isRCFeasible_of_tourArcFlow {N : Type*} [Fintype N]
    (dBar d : Option N → Option N → ℝ) {L : ℝ} (hL : 0 ≤ L) {T : List N}
    (hne : T ≠ []) (hnd : T.Nodup) :
    ∃ y, IsRCFeasible dBar d L (Optimization.tourArcFlow T) y :=
  ⟨suffixCancelFlow T 0, isRCFeasible_suffixCancelFlow_zero dBar d hL hne hnd⟩

/-- Whenever `0 ≤ L` and `(x, u)` satisfies `Optimization.IsMTZTourFlow`, the concurrent-recourse
feasible set for `x` is nonempty for any `(dBar, d)`. -/
theorem exists_isRCFeasible_of_isMTZTourFlow {N : Type*} [Fintype N]
    (dBar d : Option N → Option N → ℝ) {L : ℝ} (hL : 0 ≤ L)
    {x : Option N → Option N → ℝ} {u : N → ℝ} (hmtz : Optimization.IsMTZTourFlow x u) :
    ∃ y, IsRCFeasible dBar d L x y := by
  obtain ⟨T, hne, hnd, rfl, _, _⟩ := hmtz.exists_tourList
  exact exists_isRCFeasible_of_tourArcFlow dBar d hL hne hnd

/-- Whenever every realization `d ∈ U` admits a concurrent-recourse feasible flow `y`, the set
`{v | ∃ d ∈ U, v = rcValue s dBar d L x}` of optimal recourse values is finite. -/
theorem finite_rcValue_set {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (hfeas : ∀ d ∈ U, ∃ y, IsRCFeasible dBar d L x y) :
    {v : ℝ | ∃ d ∈ U, v = rcValue s dBar d L x}.Finite := by
  classical
  let decode : (Option N → Option N → Bool) → (Option N → Option N → ℝ) :=
    fun g a b ↦ if g a b then (1 : ℝ) else 0
  refine ((Set.finite_range decode).image (rcObj s)).subset ?_
  rintro v ⟨d, hd, rfl⟩
  obtain ⟨y, hy_opt, hy_val⟩ := exists_isRCOptimal_of_nonempty s dBar d L x (hfeas d hd)
  refine ⟨y, ⟨fun a b ↦ decide (y a b = 1), funext fun a ↦ funext fun b ↦ ?_⟩, hy_val⟩
  rcases hy_opt.isRCFeasible.y_bin a b with h0 | h1 <;> [simp [decode, h0]; simp [decode, h1]]

/-- Whenever `U` is nonempty and every realization `d ∈ U` admits a concurrent-recourse feasible
flow `y`, the set `{v | ∃ d ∈ U, v = rcValue s dBar d L x}` is nonempty and finite, and its
minimum is attained at some `d ∈ U`. -/
theorem exists_isLeast_rcValue_of_nonempty {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (hUne : U.Nonempty)
    (hfeas : ∀ d ∈ U, ∃ y, IsRCFeasible dBar d L x y) :
    ∃ d ∈ U, IsLeast {v : ℝ | ∃ d' ∈ U, v = rcValue s dBar d' L x} (rcValue s dBar d L x) := by
  let S : Set ℝ := {v : ℝ | ∃ d ∈ U, v = rcValue s dBar d L x}
  have hSfin : S.Finite := finite_rcValue_set s dBar U L x hfeas
  have hSne : S.Nonempty := let ⟨d, hd⟩ := hUne; ⟨rcValue s dBar d L x, d, hd, rfl⟩
  have hSfin_ne : hSfin.toFinset.Nonempty := by
    simpa [Set.Finite.mem_toFinset] using hSne
  let vStar : ℝ := hSfin.toFinset.min' hSfin_ne
  have hvStar_mem : vStar ∈ hSfin.toFinset := Finset.min'_mem _ hSfin_ne
  obtain ⟨dStar, hdStar_U, hdStar_eq⟩ := hSfin.mem_toFinset.mp hvStar_mem
  refine ⟨dStar, hdStar_U, ⟨dStar, hdStar_U, rfl⟩, fun v hv ↦ ?_⟩
  rw [← hdStar_eq]
  exact Finset.min'_le _ v (hSfin.mem_toFinset.mpr hv)

/-- Under box uncertainty `boxUncertaintySet dBar dHat Θ` with `0 ≤ Θ`, `∀ a b, 0 ≤ dHat a b`,
and `0 ≤ L`, the worst-case concurrent recourse value along a nonempty duplicate-free tour `T`
is attained at `upperExtremeWeight dBar dHat Θ`. -/
theorem twoStageConcObj_box_eq_upperExtremeWeight {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ L : ℝ} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) {T : List N} (hne : T ≠ []) (hnd : T.Nodup) :
    twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L (Optimization.tourArcFlow T) =
      dopObj s (Optimization.tourArcFlow T) +
        rcValue s dBar (upperExtremeWeight dBar dHat Θ) L (Optimization.tourArcFlow T) := by
  rw [twoStageConcObj_def]
  congr 1
  refine IsLeast.csInf_eq ⟨⟨upperExtremeWeight dBar dHat Θ,
    upperExtremeWeight_mem_boxUncertaintySet dBar dHat hΘ, rfl⟩, ?_⟩
  rintro v ⟨d, hd, rfl⟩
  exact rcValue_antitone_weight s hne hnd hL
    (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat hd) (fun _ ↦ le_rfl)

/-- Under box uncertainty `boxUncertaintySet dBar dHat Θ` with `0 ≤ Θ`, `∀ a b, 0 ≤ dHat a b`,
and `0 ≤ L`, `twoStageConcObj` on any MTZ tour flow `(x, u)` evaluates its recourse at
`upperExtremeWeight dBar dHat Θ`. -/
theorem twoStageConcObj_box_eq_upperExtremeWeight_of_isMTZTourFlow {N : Type*} [Fintype N]
    (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ) {Θ L : ℝ} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hmtz : Optimization.IsMTZTourFlow x u) :
    twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x =
      dopObj s x + rcValue s dBar (upperExtremeWeight dBar dHat Θ) L x := by
  obtain ⟨T, hne, hnd, rfl, _, _⟩ := hmtz.exists_tourList
  exact twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat hΘ hdHat hL hne hnd

/-- Optimal objective value of `Two-stage-Concurrent`. -/
noncomputable def twoStageConcOptVal {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ))
    (L : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧ v = twoStageConcObj s dBar U L x}

lemma twoStageConcOptVal_def {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    twoStageConcOptVal s dBar dHat U L =
      sSup {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧
        v = twoStageConcObj s dBar U L x} := rfl

/-- Optimality predicate for a first-stage feasible pair `(x, u)` in `Two-stage-Concurrent`. -/
def IsTwoStageConcOptimal {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) : Prop :=
  IsFirstStageFeasible dBar dHat L x u ∧
    ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
      twoStageConcObj s dBar U L x' ≤ twoStageConcObj s dBar U L x

lemma isTwoStageConcOptimal_def {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsTwoStageConcOptimal s dBar dHat U L x u =
      (IsFirstStageFeasible dBar dHat L x u ∧
        ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
          twoStageConcObj s dBar U L x' ≤ twoStageConcObj s dBar U L x) := rfl

section TwoStageConcProjections

variable {N : Type*} [Fintype N] {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
  {U : Set (Option N → Option N → ℝ)} {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}

@[simp, grind =]
lemma isTwoStageConcOptimal_iff :
    IsTwoStageConcOptimal s dBar dHat U L x u ↔
      IsFirstStageFeasible dBar dHat L x u ∧
        ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
          twoStageConcObj s dBar U L x' ≤ twoStageConcObj s dBar U L x := Iff.rfl

lemma IsTwoStageConcOptimal.isFirstStageFeasible
    (h : IsTwoStageConcOptimal s dBar dHat U L x u) :
    IsFirstStageFeasible dBar dHat L x u := h.1

lemma IsTwoStageConcOptimal.le (h : IsTwoStageConcOptimal s dBar dHat U L x u)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ}
    (h' : IsFirstStageFeasible dBar dHat L x' u') :
    twoStageConcObj s dBar U L x' ≤ twoStageConcObj s dBar U L x := h.2 x' u' h'

/-- Any `IsTwoStageConcOptimal` pair `(x, u)` attains `twoStageConcOptVal`. -/
theorem IsTwoStageConcOptimal.obj_eq_optVal
    (h : IsTwoStageConcOptimal s dBar dHat U L x u) :
    twoStageConcObj s dBar U L x = twoStageConcOptVal s dBar dHat U L := by
  have hg : IsGreatest
      {v : ℝ | ∃ x' u', IsFirstStageFeasible dBar dHat L x' u' ∧
        v = twoStageConcObj s dBar U L x'}
      (twoStageConcObj s dBar U L x) :=
    ⟨⟨x, u, h.isFirstStageFeasible, rfl⟩, fun _ ⟨_, _, hx', hEq⟩ ↦ hEq ▸ h.le hx'⟩
  rw [twoStageConcOptVal_def, hg.csSup_eq]

end TwoStageConcProjections

/-- Existence and attainment of an optimal `Two-stage-Concurrent` solution whenever the
first-stage feasible region is nonempty. -/
theorem exists_isTwoStageConcOptimal_of_nonempty {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (hne : ∃ x u, IsFirstStageFeasible dBar dHat L x u) :
    ∃ x u, IsTwoStageConcOptimal s dBar dHat U L x u ∧
      twoStageConcObj s dBar U L x = twoStageConcOptVal s dBar dHat U L := by
  let S : Set (Option N → Option N → ℝ) := {x | ∃ u : N → ℝ, IsFirstStageFeasible dBar dHat L x u}
  have hSfin : S.Finite := finite_isFirstStageFeasible_x dBar dHat L
  have hSfin_ne : hSfin.toFinset.Nonempty := by
    obtain ⟨x, u, hu⟩ := hne
    exact ⟨x, hSfin.mem_toFinset.mpr ⟨u, hu⟩⟩
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ :=
    hSfin.toFinset.exists_max_image (twoStageConcObj s dBar U L) hSfin_ne
  obtain ⟨uStar, huStar⟩ := hSfin.mem_toFinset.mp hxStar_mem
  have hopt : IsTwoStageConcOptimal s dBar dHat U L xStar uStar :=
    ⟨huStar, fun x' u' hx' ↦ hxStar_max x' (hSfin.mem_toFinset.mpr ⟨u', hx'⟩)⟩
  exact ⟨xStar, uStar, hopt, hopt.obj_eq_optVal⟩

end TwoStageConcurrent

/-! ### Static Concurrent model (`Static-Concurrent`, `\label{sro:2}`, `\label{sroc:2}`) -/

section StaticConcurrent

/-- Feasibility predicate for `Static-Concurrent`: `(x, u)` satisfies the optimistic first-stage
constraints and `y` is a valid concurrent-recourse flow for all weight realizations `d ∈ U`. -/
def IsStaticConcFeasible {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) (y : Option N → Option N → ℝ) : Prop :=
  IsFirstStageFeasible dBar dHat L x u ∧
    (∀ a b : Option N, Optimization.IsBinary (y a b)) ∧
    (∀ a : Option N, y a a = 0) ∧
    (∀ a b : Option N, y a b ≤ x a b) ∧
    (∀ j : N, offDiagInSum y (some j) ≤ offDiagOutSum y (some j)) ∧
    (∀ d ∈ U, tourArcWeightSum d x - tourArcWeightSum d y +
      ∑ j : N, (offDiagOutSum y (some j) - offDiagInSum y (some j)) * dBar (some j) none ≤ L)

lemma isStaticConcFeasible_def {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) (y : Option N → Option N → ℝ) :
    IsStaticConcFeasible dBar dHat U L x u y =
      (IsFirstStageFeasible dBar dHat L x u ∧
        (∀ a b : Option N, Optimization.IsBinary (y a b)) ∧
        (∀ a : Option N, y a a = 0) ∧
        (∀ a b : Option N, y a b ≤ x a b) ∧
        (∀ j : N, offDiagInSum y (some j) ≤ offDiagOutSum y (some j)) ∧
        (∀ d ∈ U, tourArcWeightSum d x - tourArcWeightSum d y +
          ∑ j : N, (offDiagOutSum y (some j) - offDiagInSum y (some j)) *
            dBar (some j) none ≤ L)) := rfl

section StaticConcProjections

variable {N : Type*} [Fintype N] {dBar dHat : Option N → Option N → ℝ}
  {U : Set (Option N → Option N → ℝ)} {L : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
  {y : Option N → Option N → ℝ}

@[simp, grind =]
lemma isStaticConcFeasible_iff :
    IsStaticConcFeasible dBar dHat U L x u y ↔
      IsFirstStageFeasible dBar dHat L x u ∧
      (∀ a b : Option N, Optimization.IsBinary (y a b)) ∧
      (∀ a : Option N, y a a = 0) ∧
      (∀ a b : Option N, y a b ≤ x a b) ∧
      (∀ j : N, offDiagInSum y (some j) ≤ offDiagOutSum y (some j)) ∧
      (∀ d ∈ U, tourArcWeightSum d x - tourArcWeightSum d y +
        ∑ j : N, (offDiagOutSum y (some j) - offDiagInSum y (some j)) *
          dBar (some j) none ≤ L) := Iff.rfl

lemma IsStaticConcFeasible.isFirstStageFeasible
    (h : IsStaticConcFeasible dBar dHat U L x u y) :
    IsFirstStageFeasible dBar dHat L x u := h.1

lemma IsStaticConcFeasible.isMTZTourFlow
    (h : IsStaticConcFeasible dBar dHat U L x u y) :
    Optimization.IsMTZTourFlow x u := h.1.isMTZTourFlow

lemma IsStaticConcFeasible.y_bin (h : IsStaticConcFeasible dBar dHat U L x u y)
    (a b : Option N) : Optimization.IsBinary (y a b) := h.2.1 a b

lemma IsStaticConcFeasible.y_diag (h : IsStaticConcFeasible dBar dHat U L x u y)
    (a : Option N) : y a a = 0 := h.2.2.1 a

lemma IsStaticConcFeasible.y_le_x (h : IsStaticConcFeasible dBar dHat U L x u y)
    (a b : Option N) : y a b ≤ x a b := h.2.2.2.1 a b

lemma IsStaticConcFeasible.flow_subpath (h : IsStaticConcFeasible dBar dHat U L x u y) (j : N) :
    offDiagInSum y (some j) ≤ offDiagOutSum y (some j) := h.2.2.2.2.1 j

lemma IsStaticConcFeasible.length_bound (h : IsStaticConcFeasible dBar dHat U L x u y)
    {d : Option N → Option N → ℝ} (hd : d ∈ U) :
    tourArcWeightSum d x - tourArcWeightSum d y +
      ∑ j : N, (offDiagOutSum y (some j) - offDiagInSum y (some j)) * dBar (some j) none ≤ L :=
  h.2.2.2.2.2 d hd

/-- Every `Static-Concurrent` feasible triple `(x, u, y)` induces a `Recourse-Concurrent`
feasible flow `y` for each realization `d ∈ U`. -/
theorem IsStaticConcFeasible.isRCFeasible (h : IsStaticConcFeasible dBar dHat U L x u y)
    {d : Option N → Option N → ℝ} (hd : d ∈ U) :
    IsRCFeasible dBar d L x y :=
  ⟨h.y_bin, h.y_diag, h.y_le_x, h.flow_subpath, h.length_bound hd⟩

end StaticConcProjections

/-- Whenever `U` is nonempty, `IsStaticConcFeasible` is equivalent to `IsFirstStageFeasible`
together with `IsRCFeasible dBar d L x y` for every realization `d ∈ U`. -/
theorem isStaticConcFeasible_iff_forall {N : Type*} [Fintype N]
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} {y : Option N → Option N → ℝ}
    (hUne : U.Nonempty) :
    IsStaticConcFeasible dBar dHat U L x u y ↔
      IsFirstStageFeasible dBar dHat L x u ∧ ∀ d ∈ U, IsRCFeasible dBar d L x y := by
  refine ⟨fun h ↦ ⟨h.isFirstStageFeasible, fun d hd ↦ h.isRCFeasible hd⟩, fun ⟨hf, hall⟩ ↦ ?_⟩
  obtain ⟨d₀, hd₀⟩ := hUne
  have hrc₀ := hall d₀ hd₀
  exact ⟨hf, hrc₀.y_bin, hrc₀.y_diag, hrc₀.y_le_x, hrc₀.flow_subpath,
    fun d hd ↦ (hall d hd).length_bound⟩

/-- Under box uncertainty `boxUncertaintySet dBar dHat Θ` with `0 ≤ Θ` and `∀ a b, 0 ≤ dHat a b`,
`IsStaticConcFeasible` reduces to `IsFirstStageFeasible` together with concurrent-recourse
feasibility at the upper extreme weight `upperExtremeWeight dBar dHat Θ`. -/
theorem isStaticConcFeasible_boxUncertaintySet_iff {N : Type*} [Fintype N]
    {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b, 0 ≤ dHat a b) {x : Option N → Option N → ℝ} {u : N → ℝ}
    {y : Option N → Option N → ℝ} :
    IsStaticConcFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y ↔
      IsFirstStageFeasible dBar dHat L x u ∧
        IsRCFeasible dBar (upperExtremeWeight dBar dHat Θ) L x y := by
  rw [isStaticConcFeasible_iff_forall ((boxUncertaintySet_nonempty_iff dBar dHat).mpr hΘ)]
  refine and_congr_right fun _ ↦
    ⟨fun h ↦ h _ (upperExtremeWeight_mem_boxUncertaintySet dBar dHat hΘ),
      fun h d hd ↦ h.mono_weight (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat hd)
        (fun _ ↦ le_rfl)⟩

/-- Objective function `dopObj s x + rcObj s y` of `Static-Concurrent`. -/
noncomputable def staticConcObj {N : Type*} [Fintype N] (s : N → ℝ)
    (x y : Option N → Option N → ℝ) : ℝ :=
  dopObj s x + rcObj s y

lemma staticConcObj_def {N : Type*} [Fintype N] (s : N → ℝ) (x y : Option N → Option N → ℝ) :
    staticConcObj s x y = dopObj s x + rcObj s y := rfl

/-- Explicit difference-of-sums representation of `staticConcObj`. -/
theorem staticConcObj_eq_sum {N : Type*} [Fintype N] (s : N → ℝ)
    (x y : Option N → Option N → ℝ) :
    staticConcObj s x y = dopObj s x - ∑ j : N, s j * offDiagInSum y (some j) := by
  rw [staticConcObj_def, rcObj_def, sub_eq_add_neg]

/-- Finiteness of the set of feasible `Static-Concurrent` decision-variable pairs `(x, y)`. -/
theorem finite_isStaticConcFeasible_vars {N : Type*} [Fintype N]
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    {p : (Option N → Option N → ℝ) × (Option N → Option N → ℝ) |
      ∃ u : N → ℝ, IsStaticConcFeasible dBar dHat U L p.1 u p.2}.Finite := by
  classical
  let decode : (Option N → Option N → Bool) × (Option N → Option N → Bool) →
      (Option N → Option N → ℝ) × (Option N → Option N → ℝ) := fun b ↦
    (fun a c ↦ if b.1 a c then 1 else 0, fun a c ↦ if b.2 a c then 1 else 0)
  refine (Set.finite_range decode).subset ?_
  rintro ⟨x, y⟩ ⟨u, h⟩
  have hmtz : Optimization.IsMTZTourFlow x u := h.isMTZTourFlow
  have hy : ∀ a c, Optimization.IsBinary (y a c) := h.y_bin
  refine ⟨(fun a c ↦ decide (x a c = 1), fun a c ↦ decide (y a c = 1)),
    Prod.ext (funext fun a ↦ funext fun c ↦ ?_) (funext fun a ↦ funext fun c ↦ ?_)⟩
  · rcases hmtz.isBinary a c with h0 | h1 <;> [simp [decode, h0]; simp [decode, h1]]
  · rcases hy a c with h0 | h1 <;> [simp [decode, h0]; simp [decode, h1]]

/-- Optimal objective value of `Static-Concurrent`. -/
noncomputable def staticConcOptVal {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ))
    (L : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u y, IsStaticConcFeasible dBar dHat U L x u y ∧ v = staticConcObj s x y}

lemma staticConcOptVal_def {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ) :
    staticConcOptVal s dBar dHat U L =
      sSup {v : ℝ | ∃ x u y, IsStaticConcFeasible dBar dHat U L x u y ∧
        v = staticConcObj s x y} := rfl

/-- Optimality predicate for a feasible triple `(x, u, y)` in `Static-Concurrent`. -/
def IsStaticConcOptimal {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) (y : Option N → Option N → ℝ) : Prop :=
  IsStaticConcFeasible dBar dHat U L x u y ∧
    ∀ x' u' y', IsStaticConcFeasible dBar dHat U L x' u' y' →
      staticConcObj s x' y' ≤ staticConcObj s x y

lemma isStaticConcOptimal_def {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (x : Option N → Option N → ℝ) (u : N → ℝ) (y : Option N → Option N → ℝ) :
    IsStaticConcOptimal s dBar dHat U L x u y =
      (IsStaticConcFeasible dBar dHat U L x u y ∧
        ∀ x' u' y', IsStaticConcFeasible dBar dHat U L x' u' y' →
          staticConcObj s x' y' ≤ staticConcObj s x y) := rfl

section StaticConcOptProjections

variable {N : Type*} [Fintype N] {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
  {U : Set (Option N → Option N → ℝ)} {L : ℝ}
  {x : Option N → Option N → ℝ} {u : N → ℝ} {y : Option N → Option N → ℝ}

@[simp, grind =]
lemma isStaticConcOptimal_iff :
    IsStaticConcOptimal s dBar dHat U L x u y ↔
      IsStaticConcFeasible dBar dHat U L x u y ∧
        ∀ x' u' y', IsStaticConcFeasible dBar dHat U L x' u' y' →
          staticConcObj s x' y' ≤ staticConcObj s x y := Iff.rfl

lemma IsStaticConcOptimal.isStaticConcFeasible
    (h : IsStaticConcOptimal s dBar dHat U L x u y) :
    IsStaticConcFeasible dBar dHat U L x u y := h.1

lemma IsStaticConcOptimal.isFirstStageFeasible
    (h : IsStaticConcOptimal s dBar dHat U L x u y) :
    IsFirstStageFeasible dBar dHat L x u := h.1.isFirstStageFeasible

lemma IsStaticConcOptimal.le (h : IsStaticConcOptimal s dBar dHat U L x u y)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ} {y' : Option N → Option N → ℝ}
    (h' : IsStaticConcFeasible dBar dHat U L x' u' y') :
    staticConcObj s x' y' ≤ staticConcObj s x y := h.2 x' u' y' h'

/-- Any `IsStaticConcOptimal` triple `(x, u, y)` attains `staticConcOptVal`. -/
theorem IsStaticConcOptimal.obj_eq_optVal
    (h : IsStaticConcOptimal s dBar dHat U L x u y) :
    staticConcObj s x y = staticConcOptVal s dBar dHat U L := by
  have hg : IsGreatest
      {v : ℝ | ∃ x' u' y', IsStaticConcFeasible dBar dHat U L x' u' y' ∧
        v = staticConcObj s x' y'}
      (staticConcObj s x y) :=
    ⟨⟨x, u, y, h.isStaticConcFeasible, rfl⟩, fun _ ⟨_, _, _, hy', hEq⟩ ↦ hEq ▸ h.le hy'⟩
  rw [staticConcOptVal_def, hg.csSup_eq]

end StaticConcOptProjections

/-- Existence and attainment of an optimal `Static-Concurrent` solution whenever the static
feasible region is nonempty. -/
theorem exists_isStaticConcOptimal_of_nonempty {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L : ℝ)
    (hne : ∃ x u y, IsStaticConcFeasible dBar dHat U L x u y) :
    ∃ x u y, IsStaticConcOptimal s dBar dHat U L x u y ∧
      staticConcObj s x y = staticConcOptVal s dBar dHat U L := by
  have hSfin := finite_isStaticConcFeasible_vars dBar dHat U L
  obtain ⟨pStar, hpM, hpMax⟩ := hSfin.toFinset.exists_max_image (fun p ↦ staticConcObj s p.1 p.2)
    (let ⟨x, u, y, h⟩ := hne; ⟨(x, y), hSfin.mem_toFinset.mpr ⟨u, h⟩⟩)
  obtain ⟨uStar, huStar⟩ := hSfin.mem_toFinset.mp hpM
  have hopt : IsStaticConcOptimal s dBar dHat U L pStar.1 uStar pStar.2 :=
    ⟨huStar, fun x' u' y' h' ↦ hpMax (x', y') (hSfin.mem_toFinset.mpr ⟨u', h'⟩)⟩
  exact ⟨pStar.1, uStar, pStar.2, hopt, hopt.obj_eq_optVal⟩

end StaticConcurrent

/-! ### Equivalence of Two-stage-Concurrent and Static-Concurrent (`\label{thm:3}`) -/

section BoxEquivalence

/-- For any first-stage feasible pair `(x, u)`, under box uncertainty
`boxUncertaintySet dBar dHat Θ` with `0 ≤ Θ`, `∀ a b, 0 ≤ dHat a b`, and `0 ≤ L`, there exists a
static-concurrent feasible recourse flow `y`, and `twoStageConcObj` equals the maximum of
`staticConcObj s x y'` over all static-concurrent feasible `y'`. -/
theorem twoStageConcObj_box_eq_sSup_staticConc {N : Type*} [Fintype N] (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hx : IsFirstStageFeasible dBar dHat L x u) :
    ∃ y, IsStaticConcFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y ∧
      IsGreatest {v : ℝ | ∃ y',
        IsStaticConcFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y' ∧
        v = staticConcObj s x y'}
        (twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x) := by
  have hrc_ne : ∃ y, IsRCFeasible dBar (upperExtremeWeight dBar dHat Θ) L x y :=
    exists_isRCFeasible_of_isMTZTourFlow dBar (upperExtremeWeight dBar dHat Θ) hL hx.isMTZTourFlow
  obtain ⟨y, hy_opt, hy_val⟩ := exists_isRCOptimal_of_nonempty s dBar
    (upperExtremeWeight dBar dHat Θ) L x hrc_ne
  have hy_stat : IsStaticConcFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y :=
    (isStaticConcFeasible_boxUncertaintySet_iff hΘ hdHat).mpr ⟨hx, hy_opt.isRCFeasible⟩
  have hobj_eq : staticConcObj s x y =
      twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x := by
    rw [staticConcObj_def, hy_val,
      twoStageConcObj_box_eq_upperExtremeWeight_of_isMTZTourFlow s dBar dHat hΘ hdHat hL
        hx.isMTZTourFlow]
  refine ⟨y, hy_stat, ⟨y, hy_stat, hobj_eq.symm⟩, ?_⟩
  rintro v ⟨y', hy', rfl⟩
  have hy'_rc : IsRCFeasible dBar (upperExtremeWeight dBar dHat Θ) L x y' :=
    ((isStaticConcFeasible_boxUncertaintySet_iff hΘ hdHat).mp hy').2
  rw [← hobj_eq, staticConcObj_def, staticConcObj_def]
  exact add_le_add le_rfl (hy_opt.le hy'_rc)

/-- Equality of the optimal values of `Two-stage-Concurrent` and `Static-Concurrent` under box
uncertainty `boxUncertaintySet dBar dHat Θ` when `0 ≤ Θ`, `∀ a b, 0 ≤ dHat a b`, and `0 ≤ L`. -/
theorem twoStageConcOptVal_box_eq_staticConcOptVal {N : Type*} [Fintype N] (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) {Θ L : ℝ} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) :
    twoStageConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L =
      staticConcOptVal s dBar dHat (boxUncertaintySet dBar dHat Θ) L := by
  let U := boxUncertaintySet dBar dHat Θ
  rw [twoStageConcOptVal_def, staticConcOptVal_def]
  let S₁ : Set ℝ := {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧
    v = twoStageConcObj s dBar U L x}
  let S₂ : Set ℝ := {v : ℝ | ∃ x u y, IsStaticConcFeasible dBar dHat U L x u y ∧
    v = staticConcObj s x y}
  change sSup S₁ = sSup S₂
  by_cases hne : ∃ x u, IsFirstStageFeasible dBar dHat L x u
  · have hS₁_ne : S₁.Nonempty :=
      let ⟨x, u, hx⟩ := hne; ⟨twoStageConcObj s dBar U L x, x, u, hx, rfl⟩
    have hS₂_ne : S₂.Nonempty := by
      obtain ⟨x, u, hx⟩ := hne
      obtain ⟨y, hy, _⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL hx
      exact ⟨staticConcObj s x y, x, u, y, hy, rfl⟩
    have hS₁_fin : S₁.Finite := by
      have himg : S₁ = twoStageConcObj s dBar U L ''
          {x : Option N → Option N → ℝ | ∃ u : N → ℝ, IsFirstStageFeasible dBar dHat L x u} := by
        ext v
        exact ⟨fun ⟨a, b, h, e⟩ ↦ ⟨a, ⟨b, h⟩, e.symm⟩, fun ⟨a, ⟨b, h⟩, e⟩ ↦ ⟨a, b, h, e.symm⟩⟩
      rw [himg]
      exact (finite_isFirstStageFeasible_x dBar dHat L).image _
    have hS₂_fin : S₂.Finite := by
      have himg : S₂ = (fun p : (Option N → Option N → ℝ) × (Option N → Option N → ℝ) ↦
            staticConcObj s p.1 p.2) ''
          {p : (Option N → Option N → ℝ) × (Option N → Option N → ℝ) |
            ∃ u : N → ℝ, IsStaticConcFeasible dBar dHat U L p.1 u p.2} := by
        ext v
        constructor
        · rintro ⟨a, u, b, h, rfl⟩; exact ⟨(a, b), ⟨u, h⟩, rfl⟩
        · rintro ⟨⟨a, b⟩, ⟨u, h⟩, rfl⟩; exact ⟨a, u, b, h, rfl⟩
      rw [himg]
      exact (finite_isStaticConcFeasible_vars dBar dHat U L).image _
    refine le_antisymm ?_ ?_
    · refine csSup_le_csSup hS₂_fin.bddAbove hS₁_ne ?_
      rintro v ⟨x, u, hx, rfl⟩
      obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL hx
      obtain ⟨y', hy', hEq⟩ := hgreat.1
      exact ⟨x, u, y', hy', hEq⟩
    · refine csSup_le hS₂_ne ?_
      rintro v ⟨x, u, y, hy, rfl⟩
      obtain ⟨_, _, hgreat⟩ :=
        twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL hy.isFirstStageFeasible
      have hle1 : staticConcObj s x y ≤ twoStageConcObj s dBar U L x :=
        hgreat.2 ⟨y, hy, rfl⟩
      have hle2 : twoStageConcObj s dBar U L x ≤ sSup S₁ :=
        le_csSup hS₁_fin.bddAbove ⟨x, u, hy.isFirstStageFeasible, rfl⟩
      exact hle1.trans hle2
  · have hS₁_empty : S₁ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦
      hne ⟨x, u, hx⟩
    have hS₂_empty : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, _, hy, _⟩ ↦
      hne ⟨x, u, hy.isFirstStageFeasible⟩
    rw [hS₁_empty, hS₂_empty]

/-- Every `Static-Concurrent` optimal triple `(x, u, y)` under box uncertainty attains
`twoStageConcObj`. -/
theorem IsStaticConcOptimal.staticConcObj_eq_twoStageConcObj_box {N : Type*} [Fintype N]
    {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} {y : Option N → Option N → ℝ}
    (hopt : IsStaticConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y)
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) :
    staticConcObj s x y = twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x := by
  obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL
    hopt.isFirstStageFeasible
  obtain ⟨y', hy', hEq⟩ := hgreat.1
  exact le_antisymm (hgreat.2 ⟨y, hopt.isStaticConcFeasible, rfl⟩) (hEq ▸ hopt.le hy')

/-- Every `Static-Concurrent` optimal solution `(x, u, y)` yields a `Two-stage-Concurrent`
optimal solution `(x, u)` under box uncertainty. -/
theorem IsStaticConcOptimal.to_isTwoStageConcOptimal_box {N : Type*} [Fintype N] {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ} {y : Option N → Option N → ℝ}
    (hopt : IsStaticConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y)
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) :
    IsTwoStageConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u := by
  refine ⟨hopt.isFirstStageFeasible, fun x' u' hx' ↦ ?_⟩
  obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL hx'
  obtain ⟨y', hy', hEq⟩ := hgreat.1
  rw [hEq, ← hopt.staticConcObj_eq_twoStageConcObj_box hΘ hdHat hL]
  exact hopt.le hy'

/-- Every `Two-stage-Concurrent` optimal solution `(x, u)` extends to a `Static-Concurrent`
optimal solution `(x, u, y)` under box uncertainty. -/
theorem IsTwoStageConcOptimal.exists_isStaticConcOptimal_box {N : Type*} [Fintype N]
    {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hopt : IsTwoStageConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u)
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b, 0 ≤ dHat a b) (hL : 0 ≤ L) :
    ∃ y, IsStaticConcOptimal s dBar dHat (boxUncertaintySet dBar dHat Θ) L x u y := by
  obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL
    hopt.isFirstStageFeasible
  obtain ⟨y, hy, hEq⟩ := hgreat.1
  refine ⟨y, hy, fun x' u' y' hy' ↦ ?_⟩
  obtain ⟨_, _, hgreat'⟩ := twoStageConcObj_box_eq_sSup_staticConc s hΘ hdHat hL
    hy'.isFirstStageFeasible
  have hle1 : staticConcObj s x' y' ≤
      twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x' := hgreat'.2 ⟨y', hy', rfl⟩
  have hle2 : twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x' ≤
      twoStageConcObj s dBar (boxUncertaintySet dBar dHat Θ) L x :=
    hopt.le hy'.isFirstStageFeasible
  rw [← hEq]
  exact hle1.trans hle2

end BoxEquivalence

/-! ### Concrete 2D Euclidean non-vacuity witness -/

section Witness

private lemma rcValue_nonpos_of_nonneg {N : Type*} [Fintype N] {s : N → ℝ}
    (dBar d : Option N → Option N → ℝ) (L : ℝ) (hs : ∀ i, 0 ≤ s i)
    (x : Option N → Option N → ℝ) (hne : ∃ y, IsRCFeasible dBar d L x y) :
    rcValue s dBar d L x ≤ 0 := by
  obtain ⟨y, hy_opt, hy_val⟩ := exists_isRCOptimal_of_nonempty s dBar d L x hne
  rw [← hy_val]
  exact rcObj_nonpos_of_nonneg hs (fun a b ↦ (hy_opt.isRCFeasible.y_bin a b).nonneg)

private noncomputable def concTriPos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => WithLp.toLp 2 ![0, 0]
  | some 0 => WithLp.toLp 2 ![3, 0]
  | some 1 => WithLp.toLp 2 ![3, 4]

private lemma concTri_dists :
    let dBar := euclideanWeights concTriPos
    dBar none (some 0) = 3 ∧ dBar (some 0) none = 3 ∧
      dBar none (some 1) = 5 ∧ dBar (some 1) none = 5 ∧
      dBar (some 0) (some 1) = 4 ∧ dBar (some 1) (some 0) = 4 := by
  let dBar := euclideanWeights concTriPos
  have h0 : dBar none (some 0) = 3 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h1 : dBar none (some 1) = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h01 : dBar (some 0) (some 1) = 4 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  refine ⟨h0, by simpa [dBar, dist_comm] using h0, h1, by simpa [dBar, dist_comm] using h1,
    h01, by simpa [dBar, dist_comm] using h01⟩

private lemma concTri_metrics :
    let dBar := euclideanWeights concTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    tourArcWeightSum dU (Optimization.tourArcFlow ([0, 1] : List (Fin 2))) = 66 / 5 ∧
      tourArcWeightSum dU (Optimization.tourArcFlow ([1, 0] : List (Fin 2))) = 66 / 5 ∧
      tourPrefixReturnLength dU dBar [0, 1] 2 = 127 / 10 ∧
      tourPrefixReturnLength dU dBar [1, 0] 1 = 21 / 2 ∧
      tourPrefixReturnLength dU dBar [1, 0] 2 = 129 / 10 := by
  intro dBar dU
  obtain ⟨hn0, h0n, hn1, h1n, h01, h10⟩ := concTri_dists
  have hdu : ∀ a b, dU a b = (11 / 10 : ℝ) * dBar a b := fun a b ↦ by
    simp only [dU, upperExtremeWeight_apply, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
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
  · rw [tourPrefixReturnLength_succ dU dBar le_rfl (by decide), tourPrefixDist_one dU (by decide)]
    simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hdu, hn0, h01,
      h1n]; norm_num
  · rw [tourPrefixReturnLength_one dU dBar (by decide)]
    simp only [List.getElem_cons_zero, dBar, hdu, hn1, h1n]; norm_num
  · rw [tourPrefixReturnLength_succ dU dBar le_rfl (by decide), tourPrefixDist_one dU (by decide)]
    simp only [Nat.sub_self, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hdu, hn1, h10,
      h0n]; norm_num

private lemma concTri_rcOptimal_10 {L : ℝ} (hL1 : 21 / 2 ≤ L) (hL2 : L < 127 / 10) :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights concTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    let T : List (Fin 2) := [1, 0]
    IsRCOptimal s dBar dU L (Optimization.tourArcFlow T) (suffixCancelFlow T 1) := by
  intro s dBar dU T
  obtain ⟨_, hlen10, _, hpre1, hpre2⟩ := concTri_metrics
  have hTne : T ≠ [] := List.cons_ne_nil _ _; have hTnd : T.Nodup := by decide
  refine ⟨(isRCFeasible_suffixCancelFlow_iff dBar dU L hTne hTnd (by decide)).mpr (by
    simp only [T, List.length_cons, List.length_nil]
    norm_num
    dsimp only [dU, dBar]; linarith [hpre1]), fun y' hy' ↦ ?_⟩
  obtain ⟨k, hk_le, rfl⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible hTnd hy'
  have hfk := (isRCFeasible_suffixCancelFlow_iff dBar dU L hTne hTnd hk_le).mp hy'
  dsimp only [dU, dBar] at hfk
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [T] at hk_le; omega with
    rfl | rfl | rfl | rfl
  · rw [rcObj_suffixCancelFlow s hTnd (by decide), rcObj_suffixCancelFlow s hTnd (by decide)]
    simp [T, Finset.sum_range_succ, s]
  · exact le_rfl
  · simp only [T, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hpre2]
  · simp only [T, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hlen10]

private lemma concTri_rcValue_01_le {L : ℝ} (hL : 0 ≤ L) (hL2 : L < 127 / 10) :
    let s : Fin 2 → ℝ := ![10, 20]
    let dBar := euclideanWeights concTriPos
    let dU := upperExtremeWeight dBar ((1 / 5 : ℝ) • dBar) (1 / 2)
    rcValue s dBar dU L (Optimization.tourArcFlow ([0, 1] : List (Fin 2))) ≤ -20 := by
  intro s dBar dU
  obtain ⟨hlen01, _, hpre01_2, _, _⟩ := concTri_metrics
  let T01 : List (Fin 2) := [0, 1]
  have h01ne : T01 ≠ [] := List.cons_ne_nil _ _; have h01nd : T01.Nodup := by decide
  obtain ⟨y', hy'_opt, hy'_val⟩ := exists_isRCOptimal_of_nonempty s dBar dU L
    (Optimization.tourArcFlow T01) (exists_isRCFeasible_of_tourArcFlow dBar dU hL h01ne h01nd)
  obtain ⟨k, hk_le, hy'k⟩ := exists_eq_suffixCancelFlow_of_isRCFeasible h01nd hy'_opt.isRCFeasible
  have hfk := (isRCFeasible_suffixCancelFlow_iff dBar dU L h01ne h01nd hk_le).mp
    (hy'k ▸ hy'_opt.isRCFeasible)
  dsimp only [dU, dBar] at hfk
  rw [← hy'_val, hy'k]
  rcases show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp [T01] at hk_le; omega with
    rfl | rfl | rfl | rfl
  · rw [rcObj_suffixCancelFlow s h01nd (by decide)]; simp [T01, Finset.sum_range_succ, s]
  · rw [rcObj_suffixCancelFlow s h01nd (by decide)]; simp [T01, s]
  · simp only [T01, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hpre01_2]
  · simp only [T01, List.length_cons, List.length_nil] at hfk; norm_num at hfk; linarith [hlen01]

/-- Concrete 2-customer Euclidean witness on `Fin 2` (the `3–4–5` right triangle with
`dHat = (1 / 5 : ℝ) • dBar`, `Θ = 1 / 2`, and `L = 12`) jointly inhabiting
`IsFirstStageFeasible`, `IsStaticConcFeasible`, `IsStaticConcOptimal`,
`IsTwoStageConcOptimal`, nontrivial recourse `y ≠ 0`, and exact optimal value `20`. -/
theorem exists_twoStageConc_and_staticConc_equiv_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (s : Fin 2 → ℝ) (dHat : Option (Fin 2) → Option (Fin 2) → ℝ)
      (x : Option (Fin 2) → Option (Fin 2) → ℝ) (u : Fin 2 → ℝ)
      (y : Option (Fin 2) → Option (Fin 2) → ℝ),
      let dBar := euclideanWeights pos
      let U := boxUncertaintySet dBar dHat (1 / 2)
      dHat = (1 / 5 : ℝ) • dBar ∧
        IsFirstStageFeasible dBar dHat 12 x u ∧
        IsStaticConcFeasible dBar dHat U 12 x u y ∧
        y ≠ 0 ∧
        IsStaticConcOptimal s dBar dHat U 12 x u y ∧
        IsTwoStageConcOptimal s dBar dHat U 12 x u ∧
        twoStageConcObj s dBar U 12 x = 20 ∧
        staticConcObj s x y = 20 ∧
        twoStageConcOptVal s dBar dHat U 12 = 20 ∧
        staticConcOptVal s dBar dHat U 12 = 20 := by
  let s : Fin 2 → ℝ := ![10, 20]; let dBar := euclideanWeights concTriPos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
  let U := boxUncertaintySet dBar dHat (1 / 2); let dU := upperExtremeWeight dBar dHat (1 / 2)
  let T : List (Fin 2) := [1, 0]; let x := Optimization.tourArcFlow T
  let u := Optimization.tourOrderPotential T; let y := suffixCancelFlow T 1
  have hs0 : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hdHat0 : ∀ a b, 0 ≤ dHat a b :=
    fun a b ↦ mul_nonneg (by norm_num) (euclideanWeights_nonneg concTriPos a b)
  have hTne : T ≠ [] := List.cons_ne_nil _ _; have hTnd : T.Nodup := by decide
  obtain ⟨_, h0n, hn1, _, _, h10⟩ := concTri_dists
  have hlenT_bar : tourArcWeightSum dBar x = 12 := by
    rw [tourArcWeightSum_tourArcFlow hTne hTnd dBar]
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.length_cons, List.length_nil, Nat.add_sub_cancel, Finset.sum_range_one, Nat.zero_add,
      Nat.lt_add_one, ↓reduceDIte, List.getElem_cons_zero, List.getElem_cons_succ, dBar, hn1, h10,
      h0n]
    norm_num
  have hmtzT : Optimization.IsMTZTourFlow x u :=
    Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd
  have hfirstT : IsFirstStageFeasible dBar dHat 12 x u := by
    refine ⟨hmtzT, ?_⟩
    have hsub : tourArcWeightSum (fun a b ↦ dBar a b - dHat a b) x ≤ tourArcWeightSum dBar x :=
      tourArcWeightSum_mono (fun a b ↦ sub_le_self _ (hdHat0 a b))
        (fun a b ↦ (hmtzT.isBinary a b).nonneg)
    linarith [hlenT_bar]
  have hy_opt := concTri_rcOptimal_10 (L := 12) (by norm_num) (by norm_num)
  have hy_stat_feas : IsStaticConcFeasible dBar dHat U 12 x u y :=
    (isStaticConcFeasible_boxUncertaintySet_iff (by norm_num) hdHat0).mpr
      ⟨hfirstT, hy_opt.isRCFeasible⟩
  have hy_ne0 : y ≠ 0 := fun h0 ↦ by
    have h1 : offDiagInSum y (some 0) = 1 := by
      rw [offDiagInSum_suffixCancelFlow hTnd 1 0]; simp [T]
    have h1' : offDiagInSum y (some 0) = 0 := by rw [h0, offDiagInSum_zero]
    linarith
  have hdopT : dopObj s x = 30 := by rw [dopObj_tourArcFlow_eq_listSum s hTnd]; norm_num [T, s]
  have hy_obj : rcObj s y = -10 := by rw [rcObj_suffixCancelFlow s hTnd (by decide)]; simp [T, s]
  have hstatObjT : staticConcObj s x y = 20 := by rw [staticConcObj_def, hdopT, hy_obj]; norm_num
  have htwoStageT : twoStageConcObj s dBar U 12 x = 20 := by
    rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat (by norm_num) hdHat0 (by norm_num)
      hTne hTnd, hdopT, ← hy_opt.rcObj_eq_rcValue, hy_obj]; norm_num
  have htwoStageOpt : IsTwoStageConcOptimal s dBar dHat U 12 x u := by
    refine ⟨hfirstT, fun x' u' hx' ↦ ?_⟩
    rw [htwoStageT]
    rcases isMTZTourFlow_fin2_cases hx'.isMTZTourFlow with rfl | rfl | rfl | rfl
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat (by norm_num) hdHat0 (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := rcValue_nonpos_of_nonneg dBar dU 12 hs0 _
        (exists_isRCFeasible_of_tourArcFlow dBar dU (by norm_num) (T := [0]) (by decide)
          (by decide))
      norm_num [s]; linarith
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat (by norm_num) hdHat0 (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := rcValue_nonpos_of_nonneg dBar dU 12 hs0 _
        (exists_isRCFeasible_of_tourArcFlow dBar dU (by norm_num) (T := [1]) (by decide)
          (by decide))
      norm_num [s]; linarith
    · rw [twoStageConcObj_box_eq_upperExtremeWeight s dBar dHat (by norm_num) hdHat0 (by norm_num)
        (by decide) (by decide), dopObj_tourArcFlow_eq_listSum s (by decide)]
      have hrc := concTri_rcValue_01_le (L := 12) (by norm_num) (by norm_num)
      norm_num [s]; linarith
    · exact le_of_eq htwoStageT
  have hstatOpt : IsStaticConcOptimal s dBar dHat U 12 x u y := by
    refine ⟨hy_stat_feas, fun x' u' y' hy' ↦ ?_⟩
    obtain ⟨_, _, hgreat⟩ := twoStageConcObj_box_eq_sSup_staticConc s (Θ := 1 / 2) (L := 12)
      (by norm_num) hdHat0 (by norm_num) hy'.isFirstStageFeasible
    linarith [hgreat.2 ⟨y', hy', rfl⟩, htwoStageOpt.le hy'.isFirstStageFeasible,
      htwoStageT, hstatObjT]
  exact ⟨concTriPos, s, dHat, x, u, y, rfl, hfirstT, hy_stat_feas, hy_ne0, hstatOpt,
    htwoStageOpt, htwoStageT, hstatObjT, htwoStageOpt.obj_eq_optVal.symm.trans htwoStageT,
    hstatOpt.obj_eq_optVal.symm.trans hstatObjT⟩

end Witness

end Papers.arxiv_1701_00090.Orienteering
