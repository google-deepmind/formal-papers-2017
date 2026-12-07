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

public import Papers.arxiv_1701_00090.SequentialRecourse

/-!
# Two-Stage and Static Sequential Robust Orienteering Models

Formalization of Section 4.1 of Ke Shang, Felix T. S. Chan, Stephen Karungaru, Kenji Terada, Zuren
Feng, and Liangjun Ke, *Two-stage robust optimization for orienteering problem with stochastic
weights* (`2ro.tex`, `arXiv:1701.00090v3`): `Two-stage-Sequential`
(`\label{2ro:1}`), `Static-Sequential` (`\label{sro:1}`, `\label{sro:2}`), their equivalence
(`\label{thm:1}` and Remark), Proposition 1 (LP relaxation), and a 2D Euclidean witness.

## Main declarations

- **Two-stage-Sequential (`\label{2ro:1}`)**: `Orienteering.twoStageSeqObj`,
  `Orienteering.exists_isLeast_rsValue_of_nonempty`,
  `Orienteering.twoStageSeqObj_box_eq_upperExtremeWeight`, `Orienteering.twoStageSeqOptVal`,
  `Orienteering.IsTwoStageSeqOptimal`, `Orienteering.exists_isTwoStageSeqOptimal_of_nonempty`.
- **Static-Sequential (`\label{sro:1}`, `\label{sro:2}`)**: `Orienteering.IsStaticSeqFeasible`,
  `Orienteering.isStaticSeqFeasible_iff_forall`,
  `Orienteering.isStaticSeqFeasible_boxUncertaintySet_iff`, `Orienteering.staticSeqObj`,
  `Orienteering.staticSeqObj_eq_dopObj_add_rsObj`, `Orienteering.staticSeqOptVal`,
  `Orienteering.IsStaticSeqOptimal`, `Orienteering.finite_isStaticSeqFeasible_vars`,
  `Orienteering.exists_isStaticSeqOptimal_of_nonempty`.
- **Equivalence (`\label{thm:1}`, Remark)**: `Orienteering.twoStageSeqObj_eq_sSup_staticSeq`,
  `Orienteering.twoStageSeqOptVal_eq_staticSeqOptVal`,
  `Orienteering.IsStaticSeqOptimal.to_isTwoStageSeqOptimal`,
  `Orienteering.IsTwoStageSeqOptimal.exists_isStaticSeqOptimal`,
  `Orienteering.bigM_sufficient_of_boxBounds`.
- **LP relaxation**: `Orienteering.IsStaticSeqRelaxedFeasible`,
  `Orienteering.staticSeqRelaxedOptVal`, `Orienteering.IsStaticSeqRelaxedOptimal`,
  `Orienteering.IsStaticSeqFeasible.to_relaxed`,
  `Orienteering.floor_isStaticSeqFeasible_of_relaxed`,
  `Orienteering.staticSeqRelaxedOptVal_eq_staticSeqOptVal`,
  `Orienteering.IsStaticSeqOptimal.to_relaxedOptimal`,
  `Orienteering.IsStaticSeqRelaxedOptimal.floor_isStaticSeqOptimal`.
- **Witness**: `Orienteering.exists_twoStageSeq_and_staticSeq_equiv_fin2`.

## Source correspondence

- Section 4.1 (`\label{2ro:1}`, `\label{2ro:2}`, `\label{sro:1}`, `\label{sro:2}`, `\label{thm:1}`,
  Remark, Proposition 1): `Orienteering.twoStageSeqObj`,
  `Orienteering.IsStaticSeqFeasible`, `Orienteering.twoStageSeqObj_eq_sSup_staticSeq`,
  `Orienteering.twoStageSeqOptVal_eq_staticSeqOptVal`, `Orienteering.IsStaticSeqRelaxedFeasible`,
  `Orienteering.staticSeqRelaxedOptVal_eq_staticSeqOptVal`.

-/

@[expose] public section

namespace Papers.arxiv_1701_00090.Orienteering

open PaperLib

private lemma z_mono_le_of_step {N : Type*} [Fintype N] {z : Fin (Fintype.card N) → ℝ}
    (hstep : ∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩)
    {k₁ k₂ : Fin (Fintype.card N)} (hle : k₁ ≤ k₂) : z k₁ ≤ z k₂ := by
  have haux : ∀ d : ℕ, ∀ (hd : k₁.1 + d < Fintype.card N), z k₁ ≤ z ⟨k₁.1 + d, hd⟩ := by
    intro d; induction d with
    | zero => intro _; exact le_of_eq (congrArg z (Fin.ext rfl))
    | succ m ih => intro hd; exact (ih (by omega)).trans (hstep ⟨k₁.1 + m, by omega⟩ hd)
  have hdiff := haux (k₂.1 - k₁.1) (by omega)
  rw [show (⟨k₁.1 + (k₂.1 - k₁.1), by omega⟩ : Fin (Fintype.card N)) = k₂ from
    Fin.ext (Nat.add_sub_cancel' hle)] at hdiff; exact hdiff

/-! ### Two-stage Sequential model (`\label{2ro:1}`) -/

section TwoStageSequentialModel

variable {N : Type*} [Fintype N]

/-- Objective `dopObj s x + sInf {v | ∃ d ∈ U, v = rsValue s dBar d L M x}` of the
`Two-stage-Sequential` robust model. -/
noncomputable def twoStageSeqObj (s : N → ℝ) (dBar : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) : ℝ :=
  dopObj s x + sInf {v : ℝ | ∃ d ∈ U, v = rsValue s dBar d L M x}
lemma twoStageSeqObj_def (s : N → ℝ) (dBar : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) :
    twoStageSeqObj s dBar U L M x =
      dopObj s x + sInf {v : ℝ | ∃ d ∈ U, v = rsValue s dBar d L M x} := rfl

/-- When `U` is nonempty and every `d ∈ U` admits a feasible sequential recourse solution for `x`,
the set `{v | ∃ d ∈ U, v = rsValue s dBar d L M x}` is nonempty and finite, so some `d ∈ U` attains
its minimum. -/
theorem exists_isLeast_rsValue_of_nonempty (s : N → ℝ) (dBar : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ)
    (hU : U.Nonempty) (hfeas : ∀ d ∈ U, ∃ xPos y z, IsRSFeasible dBar d L M x xPos y z) :
    ∃ d ∈ U, IsLeast {v : ℝ | ∃ d' ∈ U, v = rsValue s dBar d' L M x} (rsValue s dBar d L M x) ∧
      sInf {v : ℝ | ∃ d' ∈ U, v = rsValue s dBar d' L M x} = rsValue s dBar d L M x := by
  classical
  let S : Set ℝ := {v : ℝ | ∃ d' ∈ U, v = rsValue s dBar d' L M x}
  let decode : (N → Bool) → ℝ := fun b ↦ rsObj s (fun i ↦ if b i then 1 else 0)
  have hSsub : S ⊆ Set.range decode := by
    rintro v ⟨d, hd, rfl⟩
    obtain ⟨_, y, _, hopt, hval⟩ := exists_isRSOptimal_of_nonempty s dBar d L M x (hfeas d hd)
    refine ⟨fun i ↦ decide (y i = 1), ?_⟩
    have hy : (fun i ↦ if decide (y i = 1) then (1 : ℝ) else 0) = y := funext fun i ↦ by
      rcases (Optimization.isBinary_iff _).mp (hopt.isRSFeasible.y_bin i) with h0 | h1 <;>
        [simp [h0]; simp [h1]]
    change rsObj s (fun i ↦ if decide (y i = 1) then (1 : ℝ) else 0) = rsValue s dBar d L M x
    rw [hy, hval]
  have hSfin := (Set.finite_range decode).subset hSsub
  have hSne : S.Nonempty := let ⟨d₀, hd₀⟩ := hU; ⟨rsValue s dBar d₀ L M x, d₀, hd₀, rfl⟩
  obtain ⟨vMin, hvMin_mem, hvMin_le⟩ :=
    hSfin.toFinset.exists_min_image id (by simpa [Set.Finite.mem_toFinset] using hSne)
  obtain ⟨dStar, hdStar_mem, rfl⟩ := hSfin.mem_toFinset.mp hvMin_mem
  have hleast : IsLeast S (rsValue s dBar dStar L M x) :=
    ⟨⟨dStar, hdStar_mem, rfl⟩, fun v hv ↦ hvMin_le v (hSfin.mem_toFinset.mpr hv)⟩
  exact ⟨dStar, hdStar_mem, hleast, hleast.csInf_eq⟩

/-- On `boxUncertaintySet dBar dHat Θ` (`0 ≤ Θ`, `0 ≤ dHat`, `0 ≤ dBar · none`) and under the
big-`M` prefix-return bound along `T`, `twoStageSeqObj` attains its inner minimum at
`upperExtremeWeight dBar dHat Θ`. -/
theorem twoStageSeqObj_box_eq_upperExtremeWeight (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {Θ L M : ℝ} {T : List N} (hΘ : 0 ≤ Θ)
    (hdHat : ∀ a b : Option N, 0 ≤ dHat a b) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hne : T ≠ []) (hnd : T.Nodup) (hM : ∀ k : ℕ, 1 ≤ k → k ≤ T.length →
      tourPrefixReturnLength (upperExtremeWeight dBar dHat Θ) dBar T k ≤ L + M) :
    twoStageSeqObj s dBar (boxUncertaintySet dBar dHat Θ) L M (Optimization.tourArcFlow T) =
      dopObj s (Optimization.tourArcFlow T) +
        rsValue s dBar (upperExtremeWeight dBar dHat Θ) L M (Optimization.tourArcFlow T) := by
  have hleast : IsLeast {v : ℝ | ∃ d ∈ boxUncertaintySet dBar dHat Θ,
      v = rsValue s dBar d L M (Optimization.tourArcFlow T)}
      (rsValue s dBar (upperExtremeWeight dBar dHat Θ) L M (Optimization.tourArcFlow T)) :=
    ⟨⟨upperExtremeWeight dBar dHat Θ, upperExtremeWeight_mem_boxUncertaintySet dBar dHat hΘ, rfl⟩,
      fun _ ⟨_, hd, e⟩ ↦ e ▸ rsValue_tourArcFlow_antitone_weight s hne hnd
        (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat hd) (fun _ ↦ le_rfl) hdBar hM⟩
  rw [twoStageSeqObj_def, hleast.csInf_eq]

/-- Optimal objective value of the `Two-stage-Sequential` robust model. -/
noncomputable def twoStageSeqOptVal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u, IsFirstStageFeasible dBar dHat L x u ∧ v = twoStageSeqObj s dBar U L M x}
lemma twoStageSeqOptVal_def (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : twoStageSeqOptVal s dBar dHat U L M =
      sSup {v : ℝ | ∃ x u,
        IsFirstStageFeasible dBar dHat L x u ∧ v = twoStageSeqObj s dBar U L M x} := rfl

/-- Optimality predicate for `(x, u)` in the `Two-stage-Sequential` model. -/
def IsTwoStageSeqOptimal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ) :
    Prop := IsFirstStageFeasible dBar dHat L x u ∧
  ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
    twoStageSeqObj s dBar U L M x' ≤ twoStageSeqObj s dBar U L M x
lemma isTwoStageSeqOptimal_def (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ) :
    IsTwoStageSeqOptimal s dBar dHat U L M x u = (IsFirstStageFeasible dBar dHat L x u ∧
      ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
        twoStageSeqObj s dBar U L M x' ≤ twoStageSeqObj s dBar U L M x) := rfl
@[simp, grind =]
lemma isTwoStageSeqOptimal_iff {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ} :
    IsTwoStageSeqOptimal s dBar dHat U L M x u ↔ IsFirstStageFeasible dBar dHat L x u ∧
      ∀ x' u', IsFirstStageFeasible dBar dHat L x' u' →
        twoStageSeqObj s dBar U L M x' ≤ twoStageSeqObj s dBar U L M x := Iff.rfl

section TwoStageProjections
variable {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
  {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
lemma IsTwoStageSeqOptimal.isFirstStageFeasible (h : IsTwoStageSeqOptimal s dBar dHat U L M x u) :
    IsFirstStageFeasible dBar dHat L x u := h.1
lemma IsTwoStageSeqOptimal.le (h : IsTwoStageSeqOptimal s dBar dHat U L M x u)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ} (h' : IsFirstStageFeasible dBar dHat L x' u') :
    twoStageSeqObj s dBar U L M x' ≤ twoStageSeqObj s dBar U L M x := h.2 x' u' h'

/-- Any optimal `Two-stage-Sequential` solution attains `twoStageSeqOptVal`. -/
theorem IsTwoStageSeqOptimal.obj_eq_optVal (h : IsTwoStageSeqOptimal s dBar dHat U L M x u) :
    twoStageSeqObj s dBar U L M x = twoStageSeqOptVal s dBar dHat U L M := by
  have hg : IsGreatest {v : ℝ | ∃ x' u', IsFirstStageFeasible dBar dHat L x' u' ∧
      v = twoStageSeqObj s dBar U L M x'} (twoStageSeqObj s dBar U L M x) :=
    ⟨⟨x, u, h.isFirstStageFeasible, rfl⟩, by rintro v ⟨x', u', hx', rfl⟩; exact h.le hx'⟩
  rw [twoStageSeqOptVal_def, hg.csSup_eq]
end TwoStageProjections

/-- Existence and attainment of a `Two-stage-Sequential`-optimal solution whenever the first-stage
feasible region is nonempty. -/
theorem exists_isTwoStageSeqOptimal_of_nonempty (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L M : ℝ)
    (hne : ∃ x u, IsFirstStageFeasible dBar dHat L x u) :
    ∃ x u, IsTwoStageSeqOptimal s dBar dHat U L M x u ∧
      twoStageSeqObj s dBar U L M x = twoStageSeqOptVal s dBar dHat U L M := by
  let S : Set (Option N → Option N → ℝ) := {x | ∃ u : N → ℝ, IsFirstStageFeasible dBar dHat L x u}
  have hSfin : S.Finite := finite_isFirstStageFeasible_x dBar dHat L
  have hSne : S.Nonempty := let ⟨x, u, hu⟩ := hne; ⟨x, u, hu⟩
  obtain ⟨xStar, hxStar_mem, hxStar_max⟩ := hSfin.toFinset.exists_max_image
    (twoStageSeqObj s dBar U L M) (by simpa [Set.Finite.mem_toFinset] using hSne)
  obtain ⟨uStar, huStar⟩ := hSfin.mem_toFinset.mp hxStar_mem
  have hopt : IsTwoStageSeqOptimal s dBar dHat U L M xStar uStar :=
    ⟨huStar, fun x' u' hx' ↦ hxStar_max x' (hSfin.mem_toFinset.mpr ⟨u', hx'⟩)⟩
  exact ⟨xStar, uStar, hopt, hopt.obj_eq_optVal⟩

end TwoStageSequentialModel

/-! ### Static Sequential model (`\label{sro:1}`, `\label{sro:2}`) -/

section StaticSequentialModel

variable {N : Type*} [Fintype N]

/-- Feasibility predicate for the `Static-Sequential` robust model. -/
def IsStaticSeqFeasible (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : Prop :=
  IsFirstStageFeasible dBar dHat L x u ∧ (∀ j : N, ∀ h : 0 < Fintype.card N,
    x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧ (∀ i j : N, ∀ k : Fin (Fintype.card N),
    x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
  (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
  (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
  (∀ a b k, Optimization.IsBinary (xPos a b k)) ∧ (∀ i, Optimization.IsBinary (y i)) ∧
  (∀ k, Optimization.IsBinary (z k)) ∧
  (∀ d ∈ U, ∀ K : Fin (Fintype.card N),
    rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K)
lemma isStaticSeqFeasible_def (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : IsStaticSeqFeasible dBar dHat U L M x u xPos y z =
      (IsFirstStageFeasible dBar dHat L x u ∧ (∀ j : N, ∀ h : 0 < Fintype.card N,
        x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧ (∀ i j : N, ∀ k : Fin (Fintype.card N),
        x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
      (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
      (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
      (∀ a b k, Optimization.IsBinary (xPos a b k)) ∧ (∀ i, Optimization.IsBinary (y i)) ∧
      (∀ k, Optimization.IsBinary (z k)) ∧ (∀ d ∈ U, ∀ K : Fin (Fintype.card N),
        rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K)) := rfl
@[simp, grind =]
lemma isStaticSeqFeasible_iff {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} : IsStaticSeqFeasible dBar dHat U L M x u xPos y z ↔
      IsFirstStageFeasible dBar dHat L x u ∧ (∀ j : N, ∀ h : 0 < Fintype.card N,
        x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧ (∀ i j : N, ∀ k : Fin (Fintype.card N),
        x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
      (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
      (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
      (∀ a b k, Optimization.IsBinary (xPos a b k)) ∧ (∀ i, Optimization.IsBinary (y i)) ∧
      (∀ k, Optimization.IsBinary (z k)) ∧ (∀ d ∈ U, ∀ K : Fin (Fintype.card N),
        rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K) := Iff.rfl

section StaticSeqProjections
variable {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
  {x : Option N → Option N → ℝ} {u : N → ℝ}
  {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
  {z : Fin (Fintype.card N) → ℝ}
lemma IsStaticSeqFeasible.isFirstStageFeasible
    (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z) :
    IsFirstStageFeasible dBar dHat L x u := h.1
lemma IsStaticSeqFeasible.xPos_0j1 (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z) (j : N)
    (hp : 0 < Fintype.card N) : x none (some j) ≤ xPos none (some j) ⟨0, hp⟩ := h.2.1 j hp
lemma IsStaticSeqFeasible.xPos_step (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z) (i j : N)
    (k : Fin (Fintype.card N)) :
    x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k := h.2.2.1 i j k
lemma IsStaticSeqFeasible.z_mono (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z)
    (k : Fin (Fintype.card N)) (hk : k.1 + 1 < Fintype.card N) :
    z k ≤ z ⟨k.1 + 1, hk⟩ := h.2.2.2.1 k hk
lemma IsStaticSeqFeasible.z_mono_le (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z)
    {k₁ k₂ : Fin (Fintype.card N)} (hle : k₁ ≤ k₂) : z k₁ ≤ z k₂ := z_mono_le_of_step h.z_mono hle
lemma IsStaticSeqFeasible.y_reach (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z) (j : N)
    (k : Fin (Fintype.card N)) :
    (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j := h.2.2.2.2.1 j k
lemma IsStaticSeqFeasible.xPos_bin (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z)
    (a b : Option N) (k : Fin (Fintype.card N)) :
    Optimization.IsBinary (xPos a b k) := h.2.2.2.2.2.1 a b k
lemma IsStaticSeqFeasible.y_bin (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z) (i : N) :
    Optimization.IsBinary (y i) := h.2.2.2.2.2.2.1 i
lemma IsStaticSeqFeasible.z_bin (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z)
    (k : Fin (Fintype.card N)) : Optimization.IsBinary (z k) := h.2.2.2.2.2.2.2.1 k
lemma IsStaticSeqFeasible.length_bound (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z)
    {d : Option N → Option N → ℝ} (hd : d ∈ U) (K : Fin (Fintype.card N)) :
    rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K := h.2.2.2.2.2.2.2.2 d hd K
lemma IsStaticSeqFeasible.isRSFeasible (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z)
    {d : Option N → Option N → ℝ} (hd : d ∈ U) : IsRSFeasible dBar d L M x xPos y z :=
  ⟨h.xPos_0j1, h.xPos_step, h.length_bound hd, h.z_mono, h.y_reach, h.xPos_bin, h.y_bin, h.z_bin⟩
end StaticSeqProjections

/-- Universal-recourse characterization of `IsStaticSeqFeasible` for nonempty uncertainty sets. -/
theorem isStaticSeqFeasible_iff_forall {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} (hU : U.Nonempty) :
    IsStaticSeqFeasible dBar dHat U L M x u xPos y z ↔
      IsFirstStageFeasible dBar dHat L x u ∧ ∀ d ∈ U, IsRSFeasible dBar d L M x xPos y z := by
  refine ⟨fun h ↦ ⟨h.isFirstStageFeasible, fun d hd ↦ h.isRSFeasible hd⟩, fun ⟨h1, hall⟩ ↦ ?_⟩
  obtain ⟨d₀, hd₀⟩ := hU; have h0 := hall d₀ hd₀
  exact ⟨h1, h0.xPos_0j1, h0.xPos_step, h0.z_mono, h0.y_reach, h0.xPos_bin, h0.y_bin, h0.z_bin,
    fun d hd K ↦ (hall d hd).length_bound K⟩

/-- Single worst-case scenario reduction of `IsStaticSeqFeasible` on `boxUncertaintySet dBar dHat Θ`
when `0 ≤ Θ` and `0 ≤ dHat`. -/
theorem isStaticSeqFeasible_boxUncertaintySet_iff {dBar dHat : Option N → Option N → ℝ}
    {Θ L M : ℝ} (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} :
    IsStaticSeqFeasible dBar dHat (boxUncertaintySet dBar dHat Θ) L M x u xPos y z ↔
      IsFirstStageFeasible dBar dHat L x u ∧
        IsRSFeasible dBar (upperExtremeWeight dBar dHat Θ) L M x xPos y z := by
  rw [isStaticSeqFeasible_iff_forall ((boxUncertaintySet_nonempty_iff dBar dHat).mpr hΘ)]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h _ (upperExtremeWeight_mem_boxUncertaintySet _ _ hΘ),
    fun h d hd ↦ h.mono_weight (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat hd)
      fun _ ↦ le_rfl⟩

/-- Objective function `dopObj s x - ∑ i, s i * y i` of the `Static-Sequential` model. -/
noncomputable def staticSeqObj (s : N → ℝ) (x : Option N → Option N → ℝ) (y : N → ℝ) : ℝ :=
  dopObj s x - ∑ i : N, s i * y i
lemma staticSeqObj_def (s : N → ℝ) (x : Option N → Option N → ℝ) (y : N → ℝ) :
    staticSeqObj s x y = dopObj s x - ∑ i : N, s i * y i := rfl

/-- Decomposition of `staticSeqObj` as the sum of first-stage `dopObj` and second-stage `rsObj`. -/
theorem staticSeqObj_eq_dopObj_add_rsObj (s : N → ℝ) (x : Option N → Option N → ℝ) (y : N → ℝ) :
    staticSeqObj s x y = dopObj s x + rsObj s y := by
  rw [staticSeqObj_def, rsObj_def, sub_eq_add_neg]

/-- Optimal objective value of the `Static-Sequential` robust model. -/
noncomputable def staticSeqOptVal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u xPos y z,
    IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}
lemma staticSeqOptVal_def (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : staticSeqOptVal s dBar dHat U L M =
      sSup {v : ℝ | ∃ x u xPos y z,
        IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y} := rfl

/-- Optimality predicate for `(x, u, xPos, y, z)` in the `Static-Sequential` model. -/
def IsStaticSeqOptimal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : Prop :=
  IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧
    ∀ x' u' xPos' y' z', IsStaticSeqFeasible dBar dHat U L M x' u' xPos' y' z' →
      staticSeqObj s x' y' ≤ staticSeqObj s x y
lemma isStaticSeqOptimal_def (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z =
      (IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ ∀ x' u' xPos' y' z',
        IsStaticSeqFeasible dBar dHat U L M x' u' xPos' y' z' →
          staticSeqObj s x' y' ≤ staticSeqObj s x y) := rfl
@[simp, grind =]
lemma isStaticSeqOptimal_iff {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z ↔
      IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ ∀ x' u' xPos' y' z',
        IsStaticSeqFeasible dBar dHat U L M x' u' xPos' y' z' →
          staticSeqObj s x' y' ≤ staticSeqObj s x y := Iff.rfl

section StaticOptProjections
variable {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
  {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
  {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
  {z : Fin (Fintype.card N) → ℝ}
lemma IsStaticSeqOptimal.isStaticSeqFeasible
    (h : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z) :
    IsStaticSeqFeasible dBar dHat U L M x u xPos y z := h.1
lemma IsStaticSeqOptimal.le (h : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ}
    {xPos' : Option N → Option N → Fin (Fintype.card N) → ℝ} {y' : N → ℝ}
    {z' : Fin (Fintype.card N) → ℝ} (h' : IsStaticSeqFeasible dBar dHat U L M x' u' xPos' y' z') :
    staticSeqObj s x' y' ≤ staticSeqObj s x y := h.2 x' u' xPos' y' z' h'

/-- Any optimal `Static-Sequential` solution attains `staticSeqOptVal`. -/
theorem IsStaticSeqOptimal.obj_eq_optVal (h : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z) :
    staticSeqObj s x y = staticSeqOptVal s dBar dHat U L M := by
  have hg : IsGreatest {v : ℝ | ∃ x' u' xPos' y' z',
      IsStaticSeqFeasible dBar dHat U L M x' u' xPos' y' z' ∧ v = staticSeqObj s x' y'}
      (staticSeqObj s x y) := ⟨⟨x, u, xPos, y, z, h.isStaticSeqFeasible, rfl⟩,
    by rintro v ⟨x', u', xPos', y', z', hx', rfl⟩; exact h.le hx'⟩
  rw [staticSeqOptVal_def, hg.csSup_eq]
end StaticOptProjections

/-- Finiteness of the set of binary variable tuples `(x, xPos, y, z)` admitting an order potential
`u` satisfying `IsStaticSeqFeasible`. -/
theorem finite_isStaticSeqFeasible_vars (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) :
    {t : (Option N → Option N → ℝ) × (Option N → Option N → Fin (Fintype.card N) → ℝ) ×
        (N → ℝ) × (Fin (Fintype.card N) → ℝ) |
      ∃ u : N → ℝ, IsStaticSeqFeasible dBar dHat U L M t.1 u t.2.1 t.2.2.1 t.2.2.2}.Finite := by
  classical
  let decode : (Option N → Option N → Bool) × (Option N → Option N → Fin (Fintype.card N) → Bool) ×
      (N → Bool) × (Fin (Fintype.card N) → Bool) → (Option N → Option N → ℝ) ×
      (Option N → Option N → Fin (Fintype.card N) → ℝ) × (N → ℝ) × (Fin (Fintype.card N) → ℝ) :=
    fun b ↦ (fun a₁ a₂ ↦ if b.1 a₁ a₂ then 1 else 0, fun a₁ a₂ k ↦ if b.2.1 a₁ a₂ k then 1 else 0,
      fun i ↦ if b.2.2.1 i then 1 else 0, fun k ↦ if b.2.2.2 k then 1 else 0)
  refine (Set.finite_range decode).subset fun ⟨x, xPos, y, z⟩ ⟨u, hu⟩ ↦ ?_
  have hf : IsStaticSeqFeasible dBar dHat U L M x u xPos y z := hu
  refine ⟨(fun a₁ a₂ ↦ decide (x a₁ a₂ = 1), fun a₁ a₂ k ↦ decide (xPos a₁ a₂ k = 1),
    fun i ↦ decide (y i = 1), fun k ↦ decide (z k = 1)),
    Prod.ext (funext fun a₁ ↦ funext fun a₂ ↦ ?_) (Prod.ext (funext fun a₁ ↦ funext fun a₂ ↦
      funext fun k ↦ ?_) (Prod.ext (funext fun i ↦ ?_) (funext fun k ↦ ?_)))⟩
  · rcases (Optimization.isBinary_iff _).mp
      (hf.isFirstStageFeasible.isMTZTourFlow.isBinary a₁ a₂) with h0 | h1 <;>
      [simp [decode, h0]; simp [decode, h1]]
  · rcases (Optimization.isBinary_iff _).mp (hf.xPos_bin a₁ a₂ k) with h0 | h1 <;>
      [simp [decode, h0]; simp [decode, h1]]
  · rcases (Optimization.isBinary_iff _).mp (hf.y_bin i) with h0 | h1 <;>
      [simp [decode, h0]; simp [decode, h1]]
  · rcases (Optimization.isBinary_iff _).mp (hf.z_bin k) with h0 | h1 <;>
      [simp [decode, h0]; simp [decode, h1]]

private lemma finite_staticSeqObj_image (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : {v : ℝ | ∃ x u xPos y z,
      IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}.Finite := by
  have himg : {v : ℝ | ∃ x u xPos y z,
        IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y} =
      (fun t : (Option N → Option N → ℝ) × (Option N → Option N → Fin (Fintype.card N) → ℝ) ×
          (N → ℝ) × (Fin (Fintype.card N) → ℝ) ↦ staticSeqObj s t.1 t.2.2.1) ''
        {t | ∃ u, IsStaticSeqFeasible dBar dHat U L M t.1 u t.2.1 t.2.2.1 t.2.2.2} := by
    ext v; simp only [Set.mem_ofPred_eq, Set.mem_image, Prod.exists]
    exact ⟨fun ⟨x, u, xPos, y, z, h, e⟩ ↦ ⟨x, xPos, y, z, ⟨u, h⟩, e.symm⟩,
      fun ⟨x, xPos, y, z, ⟨u, h⟩, e⟩ ↦ ⟨x, u, xPos, y, z, h, e.symm⟩⟩
  exact himg ▸ (finite_isStaticSeqFeasible_vars dBar dHat U L M).image _

/-- Existence and attainment of a `Static-Sequential`-optimal solution on nonempty regions. -/
theorem exists_isStaticSeqOptimal_of_nonempty (s : N → ℝ)
    (dBar dHat : Option N → Option N → ℝ) (U : Set (Option N → Option N → ℝ)) (L M : ℝ)
    (hne : ∃ x u xPos y z, IsStaticSeqFeasible dBar dHat U L M x u xPos y z) :
    ∃ x u xPos y z, IsStaticSeqOptimal s dBar dHat U L M x u xPos y z ∧
      staticSeqObj s x y = staticSeqOptVal s dBar dHat U L M := by
  have hSfin := finite_isStaticSeqFeasible_vars dBar dHat U L M
  have hne' : hSfin.toFinset.Nonempty := by
    obtain ⟨x, u, xPos, y, z, h⟩ := hne; exact ⟨(x, xPos, y, z), hSfin.mem_toFinset.mpr ⟨u, h⟩⟩
  obtain ⟨tStar, htStar_mem, htStar_max⟩ :=
    hSfin.toFinset.exists_max_image (fun t ↦ staticSeqObj s t.1 t.2.2.1) hne'
  obtain ⟨uStar, huStar⟩ := hSfin.mem_toFinset.mp htStar_mem
  have hopt :
      IsStaticSeqOptimal s dBar dHat U L M tStar.1 uStar tStar.2.1 tStar.2.2.1 tStar.2.2.2 :=
    ⟨huStar, fun x' u' xPos' y' z' h' ↦
      htStar_max (x', xPos', y', z') (hSfin.mem_toFinset.mpr ⟨u', h'⟩)⟩
  exact ⟨tStar.1, uStar, tStar.2.1, tStar.2.2.1, tStar.2.2.2, hopt, hopt.obj_eq_optVal⟩

end StaticSequentialModel

/-! ### Equivalence of `Two-stage-Sequential` and `Static-Sequential` (`\label{thm:1}`) -/

section EquivalenceTheorem

variable {N : Type*} [Fintype N]

/-- Pointwise equivalence between `Two-stage-Sequential` and `Static-Sequential` for any
first-stage feasible tour `(x, u)` and any nonempty uncertainty set `U` under nonnegative weights
and scores and sufficient big-`M`. -/
theorem twoStageSeqObj_eq_sSup_staticSeq (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hU : U.Nonempty) (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ d ∈ U, ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M)
    (hx : IsFirstStageFeasible dBar dHat L x u) :
    ∃ xPos y z, IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧
      staticSeqObj s x y = twoStageSeqObj s dBar U L M x ∧
      IsGreatest {v : ℝ | ∃ xPos' y' z',
        IsStaticSeqFeasible dBar dHat U L M x u xPos' y' z' ∧ v = staticSeqObj s x y'}
        (twoStageSeqObj s dBar U L M x) := by
  obtain ⟨T, hTne, hTnd, rfl, _, _⟩ := hx.isMTZTourFlow.exists_tourList
  have hM_T : ∀ d ∈ U, ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M :=
    fun d hdU ↦ hM d hdU T hTne hTnd (isFirstStageFeasible_iff.mpr
      ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd, hx.length_le⟩)
  let C : Set ℕ := {c : ℕ | ∃ d ∈ U, c = forwardCheckingCutoff d dBar L T}
  have hCne : C.Nonempty := let ⟨d₀, hd₀⟩ := hU; ⟨_, d₀, hd₀, rfl⟩
  obtain ⟨dMin, hdMinU, hcMin_eq⟩ := Nat.sInf_mem hCne
  have hcMin_le : ∀ d ∈ U, forwardCheckingCutoff dMin dBar L T ≤ forwardCheckingCutoff d dBar L T :=
    fun d hdU ↦ by rw [← hcMin_eq]; exact Nat.sInf_le ⟨d, hdU, rfl⟩
  let cMin := forwardCheckingCutoff dMin dBar L T
  let xPosStar := canonicalTourXPos T; let yStar := canonicalSeqY T cMin
  let zStar : Fin (Fintype.card N) → ℝ := canonicalSeqZ cMin
  have hRS_min := isRSFeasible_canonical hTne hTnd hdBar (hM_T dMin hdMinU)
  have hstat : IsStaticSeqFeasible dBar dHat U L M (Optimization.tourArcFlow T) u
      xPosStar yStar zStar := by
    rw [isStaticSeqFeasible_iff_forall hU]
    refine ⟨hx, fun d hdU ↦ ⟨hRS_min.xPos_0j1, hRS_min.xPos_step, fun K ↦ ?_,
      hRS_min.z_mono, hRS_min.y_reach, hRS_min.xPos_bin, hRS_min.y_bin, hRS_min.z_bin⟩⟩
    by_cases hK : K.1 < T.length
    · rw [rsPrefixSum_canonicalTourXPos_of_lt d hTnd hK, rsReturnSum_canonicalTourXPos dBar hTnd K]
      simp only [hK, ↓reduceDIte]
      have hret := tourPrefixReturnLength_eq_add d dBar (by omega : 1 ≤ K.1 + 1) hK
      simp only [Nat.add_sub_cancel] at hret; rw [← hret]; dsimp only [zStar]
      rw [canonicalSeqZ_apply]; split_ifs with hc
      · rw [mul_one]; exact hM_T d hdU (K.1 + 1) (by omega) hK
      · rw [mul_zero, add_zero]; exact tourPrefixReturnLength_le_of_lt_cutoff (by omega)
          (lt_of_lt_of_le (lt_of_not_ge hc) (hcMin_le d hdU))
    · have hKge : T.length ≤ K.1 := Nat.le_of_not_lt hK
      have hcut_le : cMin ≤ K.1 + 1 :=
        (forwardCheckingCutoff_le dMin dBar L T).trans (Nat.add_le_add_right hKge 1)
      dsimp only [zStar]
      rw [rsPrefixSum_canonicalTourXPos_of_le d hTnd hKge,
        rsReturnSum_canonicalTourXPos dBar hTnd K, canonicalSeqZ_apply]
      simp only [hK, hcut_le, ↓reduceDIte, ↓reduceIte, mul_one, add_zero]
      exact tourPrefixDist_le_add_of_bigM hTne (hdBar (some (T.getLast hTne))) (hM_T d hdU)
  have hleast : IsLeast {v : ℝ | ∃ d ∈ U, v = rsValue s dBar d L M (Optimization.tourArcFlow T)}
      (rsValue s dBar dMin L M (Optimization.tourArcFlow T)) := by
    refine ⟨⟨dMin, hdMinU, rfl⟩, ?_⟩; rintro _ ⟨d, hdU, rfl⟩
    rw [rsValue_eq_forwardCheckingRecourse hTne hTnd (hd dMin hdMinU) hdBar hs (hM_T dMin hdMinU),
      rsValue_eq_forwardCheckingRecourse hTne hTnd (hd d hdU) hdBar hs (hM_T d hdU),
      forwardCheckingRecourse_def, forwardCheckingRecourse_def, neg_le_neg_iff]
    refine Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.Ico_subset_Ico_left (Nat.sub_le_sub_right (hcMin_le d hdU) 1)) fun r _ _ ↦ ?_
    split_ifs with hr <;> [exact hs T[r]; exact le_rfl]
  have hopt_min := isRSOptimal_canonical (s := s) hTne hTnd (hd dMin hdMinU) hdBar hs
    (hM_T dMin hdMinU)
  have hobj_eq : staticSeqObj s (Optimization.tourArcFlow T) yStar =
      twoStageSeqObj s dBar U L M (Optimization.tourArcFlow T) := by
    rw [staticSeqObj_eq_dopObj_add_rsObj, twoStageSeqObj_def, hleast.csInf_eq,
      hopt_min.rsObj_eq_rsValue]
  refine ⟨xPosStar, yStar, zStar, hstat, hobj_eq, ⟨xPosStar, yStar, zStar, hstat, hobj_eq.symm⟩, ?_⟩
  rintro _ ⟨xPos', y', z', hstat', rfl⟩
  rw [← hobj_eq, staticSeqObj_eq_dopObj_add_rsObj, staticSeqObj_eq_dopObj_add_rsObj]
  exact add_le_add_right (hopt_min.le (hstat'.isRSFeasible hdMinU)) _

/-- Equality of optimal values of `Two-stage-Sequential` and `Static-Sequential` for any nonempty
uncertainty set `U` under nonnegative weights and scores and sufficient big-`M`. -/
theorem twoStageSeqOptVal_eq_staticSeqOptVal (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    (hU : U.Nonempty) (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ d ∈ U, ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M) :
    twoStageSeqOptVal s dBar dHat U L M = staticSeqOptVal s dBar dHat U L M := by
  let S₂ := {v : ℝ | ∃ x u,
    IsFirstStageFeasible dBar dHat L x u ∧ v = twoStageSeqObj s dBar U L M x}
  let S_s := {v : ℝ | ∃ x u xPos y z,
    IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}
  rw [twoStageSeqOptVal_def, staticSeqOptVal_def]; change sSup S₂ = sSup S_s
  by_cases hne : ∃ x u, IsFirstStageFeasible dBar dHat L x u
  · obtain ⟨x₀, u₀, hx₀⟩ := hne
    have hS₂_ne : S₂.Nonempty := ⟨twoStageSeqObj s dBar U L M x₀, x₀, u₀, hx₀, rfl⟩
    obtain ⟨xPos₀, y₀, z₀, hstat₀, _, _⟩ := twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hx₀
    have hSs_ne : S_s.Nonempty := ⟨staticSeqObj s x₀ y₀, x₀, u₀, xPos₀, y₀, z₀, hstat₀, rfl⟩
    have hS₂_fin : S₂.Finite := by
      have himg : S₂ = (fun x ↦ twoStageSeqObj s dBar U L M x) ''
          {x : Option N → Option N → ℝ | ∃ u, IsFirstStageFeasible dBar dHat L x u} := by
        ext v; simp only [S₂, Set.mem_ofPred_eq, Set.mem_image]
        exact ⟨fun ⟨x, u, hx, e⟩ ↦ ⟨x, ⟨u, hx⟩, e.symm⟩, fun ⟨x, ⟨u, hx⟩, e⟩ ↦ ⟨x, u, hx, e.symm⟩⟩
      exact himg ▸ (finite_isFirstStageFeasible_x dBar dHat L).image _
    have hSs_fin := finite_staticSeqObj_image s dBar dHat U L M
    refine le_antisymm (csSup_le hS₂_ne ?_) (csSup_le hSs_ne ?_)
    · rintro _ ⟨x, u, hx, rfl⟩
      obtain ⟨xPos, y, z, hstat, heq, _⟩ := twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hx
      exact heq ▸ le_csSup hSs_fin.bddAbove ⟨x, u, xPos, y, z, hstat, rfl⟩
    · rintro _ ⟨x, u, xPos, y, z, hstat, rfl⟩
      obtain ⟨_, _, _, _, _, hg⟩ :=
        twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hstat.isFirstStageFeasible
      exact (hg.2 ⟨xPos, y, z, hstat, rfl⟩).trans
        (le_csSup hS₂_fin.bddAbove ⟨x, u, hstat.isFirstStageFeasible, rfl⟩)
  · have h1 : S₂ = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨x, u, hx, _⟩ ↦ hne ⟨x, u, hx⟩
    have h2 : S_s = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨x, u, _, _, _, hstat, _⟩ ↦ hne ⟨x, u, hstat.isFirstStageFeasible⟩
    rw [h1, h2]

/-- Any `Static-Sequential`-optimal solution yields a `Two-stage-Sequential`-optimal first-stage
solution. -/
theorem IsStaticSeqOptimal.to_isTwoStageSeqOptimal {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hU : U.Nonempty) (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ d ∈ U, ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M)
    (hopt : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z) :
    IsTwoStageSeqOptimal s dBar dHat U L M x u := by
  have hfirst := hopt.isStaticSeqFeasible.isFirstStageFeasible
  obtain ⟨_, _, _, hstat₀, heq₀, hg₀⟩ := twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hfirst
  have hobj_eq : staticSeqObj s x y = twoStageSeqObj s dBar U L M x :=
    le_antisymm (hg₀.2 ⟨xPos, y, z, hopt.isStaticSeqFeasible, rfl⟩) (heq₀ ▸ hopt.le hstat₀)
  refine ⟨hfirst, fun x' u' hx' ↦ ?_⟩
  obtain ⟨_, _, _, hstat', heq', _⟩ := twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hx'
  rw [← heq', ← hobj_eq]; exact hopt.le hstat'

/-- For an optimal `Static-Sequential` solution,
`staticSeqObj s x y = twoStageSeqObj s dBar U L M x`. -/
theorem IsStaticSeqOptimal.staticSeqObj_eq_twoStageSeqObj {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hU : U.Nonempty) (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ d ∈ U, ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M)
    (hopt : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z) :
    staticSeqObj s x y = twoStageSeqObj s dBar U L M x := by
  rw [hopt.obj_eq_optVal, (hopt.to_isTwoStageSeqOptimal hU hd hdBar hs hM).obj_eq_optVal,
    twoStageSeqOptVal_eq_staticSeqOptVal s hU hd hdBar hs hM]

/-- Any `Two-stage-Sequential`-optimal solution `(x, u)` extends to a `Static-Sequential`-optimal
solution `(x, u, xPos, y, z)`. -/
theorem IsTwoStageSeqOptimal.exists_isStaticSeqOptimal {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    (hU : U.Nonempty) (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b)
    (hdBar : ∀ a : Option N, 0 ≤ dBar a none) (hs : ∀ i : N, 0 ≤ s i)
    (hM : ∀ d ∈ U, ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible dBar dHat L
      (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M)
    (hopt : IsTwoStageSeqOptimal s dBar dHat U L M x u) :
    ∃ xPos y z, IsStaticSeqOptimal s dBar dHat U L M x u xPos y z ∧
      staticSeqObj s x y = twoStageSeqObj s dBar U L M x := by
  obtain ⟨xPos, y, z, hstat, heq, _⟩ :=
    twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hopt.isFirstStageFeasible
  refine ⟨xPos, y, z, ⟨hstat, fun x' u' xPos' y' z' hstat' ↦ ?_⟩, heq⟩
  obtain ⟨_, _, _, _, _, hg'⟩ :=
    twoStageSeqObj_eq_sSup_staticSeq s hU hd hdBar hs hM hstat'.isFirstStageFeasible
  rw [heq]; exact (hg'.2 ⟨xPos', y', z', hstat', rfl⟩).trans (hopt.le hstat'.isFirstStageFeasible)

/-- Concrete sufficient big-`M` bound on `boxUncertaintySet dBar dHat Θ` when `0 ≤ Θ`, `0 ≤ dHat`,
and `0 ≤ dBar`. -/
theorem bigM_sufficient_of_boxBounds {dBar dHat : Option N → Option N → ℝ} {Θ L : ℝ}
    (hΘ : 0 ≤ Θ) (hdHat : ∀ a b : Option N, 0 ≤ dHat a b)
    (hdBar : ∀ a b : Option N, 0 ≤ dBar a b) :
    let M : ℝ := (∑ a : Option N, ∑ b : Option N, upperExtremeWeight dBar dHat Θ a b) +
      (∑ a : Option N, dBar a none) + ∑ a : Option N, ∑ b : Option N, dHat a b
    ∀ d ∈ boxUncertaintySet dBar dHat Θ, ∀ T : List N, T ≠ [] → T.Nodup → IsFirstStageFeasible
      dBar dHat L (Optimization.tourArcFlow T) (Optimization.tourOrderPotential T) →
      ∀ k : ℕ, 1 ≤ k → k ≤ T.length → tourPrefixReturnLength d dBar T k ≤ L + M := by
  classical
  intro M d hd T hne hnd hfirst k hk1 hk2
  let w := upperExtremeWeight dBar dHat Θ
  have hw_nn : ∀ a b, 0 ≤ w a b := fun a b ↦ add_nonneg (hdBar a b) (mul_nonneg hΘ (hdHat a b))
  have h1 := tourPrefixReturnLength_mono_weight (dBar₁ := dBar) (dBar₂ := dBar)
    (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat hd) (fun _ _ ↦ le_rfl) T k
  have hpref : tourPrefixDist w T k ≤ ∑ a : Option N, ∑ b : Option N, w a b := by
    rw [tourPrefixDist_def]; simp only [hk1, hk2, and_self, ↓reduceDIte]
    have h0_le := Finset.single_le_sum (fun b _ ↦ hw_nn none b)
      (Finset.mem_univ (some (T[0]'(by omega))))
    let g : N → ℝ := fun i ↦ ∑ b : Option N, w (some i) b
    let f : ℕ → N := fun r ↦ if hr : r < T.length then T[r] else T.head hne
    have hsum_step : (∑ r ∈ Finset.range (k - 1),
        if hr : r + 1 < T.length then w (some T[r]) (some T[r + 1]) else 0) ≤
        ∑ r ∈ Finset.range (k - 1), g (f r) := Finset.sum_le_sum fun r hr ↦ by
      have hr_lt := Finset.mem_range.mp hr; have hr1_lt : r + 1 < T.length := by omega
      have hfr : f r = T[r] := by simp [f, show r < T.length by omega]
      simp only [hr1_lt, ↓reduceDIte, g, hfr]
      exact Finset.single_le_sum (fun b _ ↦ hw_nn (some T[r]) b) (Finset.mem_univ _)
    have hinj : ∀ r₁ ∈ Finset.range (k - 1), ∀ r₂ ∈ Finset.range (k - 1),
        f r₁ = f r₂ → r₁ = r₂ := fun r₁ hr₁ r₂ hr₂ heq ↦ by
      have h₁ : r₁ < T.length := by have := Finset.mem_range.mp hr₁; omega
      have h₂ : r₂ < T.length := by have := Finset.mem_range.mp hr₂; omega
      simp only [f, h₁, h₂, ↓reduceDIte] at heq; exact (List.Nodup.getElem_inj_iff hnd).mp heq
    have hsum_univ := Finset.sum_le_sum_of_subset_of_nonneg (f := g)
      (Finset.subset_univ ((Finset.range (k - 1)).image f))
      fun i _ _ ↦ Finset.sum_nonneg fun b _ ↦ hw_nn (some i) b
    have hsplit := (Fintype.sum_option (fun a ↦ ∑ b : Option N, w a b)).symm
    linarith [hsum_step.trans ((Finset.sum_image hinj).symm.trans_le hsum_univ)]
  have hret := Finset.single_le_sum (fun a _ ↦ hdBar a none)
    (Finset.mem_univ (some (T[k - 1]'(by omega))))
  have hL : - ∑ a : Option N, ∑ b : Option N, dHat a b ≤ L := by
    have hlen := hfirst.length_le; rw [tourArcWeightSum_def] at hlen; refine le_trans ?_ hlen
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun a _ ↦ ?_
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_le_sum fun b _ ↦ ?_
    rcases Optimization.isBinary_tourArcFlow T a b with h0 | h1
    · rw [h0, mul_zero]; linarith [hdHat a b]
    · rw [h1, mul_one]; linarith [hdBar a b]
  rw [tourPrefixReturnLength_eq_add w dBar hk1 hk2] at h1; linarith

end EquivalenceTheorem

/-! ### LP-relaxation proposition (Section 4.1) -/

section StaticSeqRelaxation

variable {N : Type*} [Fintype N]

private lemma isBinary_intFloor_of_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    Optimization.IsBinary ((⌊t⌋ : ℤ) : ℝ) := by
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · simp [Optimization.isBinary_iff]
  · have hfl : ⌊t⌋ = 0 := Int.floor_eq_iff.mpr ⟨by exact_mod_cast ht.1, by push_cast; linarith⟩
    simp [hfl, Optimization.isBinary_iff]

private lemma add_intCast_sub_one_le_zero_of_lt_two {a : ℝ} {n : ℤ}
    (ha : Optimization.IsBinary a) (hlt : a + (n : ℝ) < 2) : a + (n : ℝ) - 1 ≤ 0 := by
  rcases (Optimization.isBinary_iff _).mp ha with rfl | rfl
  · have hn : n < 2 := by exact_mod_cast (by linarith : (n : ℝ) < 2)
    have hnr : (n : ℝ) ≤ 1 := by exact_mod_cast (by omega : n ≤ 1)
    linarith
  · have hn : n < 1 := by exact_mod_cast (by linarith : (n : ℝ) < 1)
    have hnr : (n : ℝ) ≤ 0 := by exact_mod_cast (by omega : n ≤ 0)
    linarith

/-- Feasibility predicate for the continuous relaxation of `Static-Sequential` with
`xPos a b k ∈ [0, 1]` and `y i ∈ [0, 1]`. -/
def IsStaticSeqRelaxedFeasible (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : Prop :=
  IsFirstStageFeasible dBar dHat L x u ∧ (∀ j : N, ∀ h : 0 < Fintype.card N,
    x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧ (∀ i j : N, ∀ k : Fin (Fintype.card N),
    x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
  (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
  (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
  (∀ a b k, xPos a b k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ k, Optimization.IsBinary (z k)) ∧
  (∀ d ∈ U, ∀ K : Fin (Fintype.card N),
    rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K)
lemma isStaticSeqRelaxedFeasible_def (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z =
      (IsFirstStageFeasible dBar dHat L x u ∧ (∀ j : N, ∀ h : 0 < Fintype.card N,
        x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧ (∀ i j : N, ∀ k : Fin (Fintype.card N),
        x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
      (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
      (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
      (∀ a b k, xPos a b k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, Optimization.IsBinary (z k)) ∧ (∀ d ∈ U, ∀ K : Fin (Fintype.card N),
        rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K)) := rfl
@[simp, grind =]
lemma isStaticSeqRelaxedFeasible_iff {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ↔
      IsFirstStageFeasible dBar dHat L x u ∧ (∀ j : N, ∀ h : 0 < Fintype.card N,
        x none (some j) ≤ xPos none (some j) ⟨0, h⟩) ∧ (∀ i j : N, ∀ k : Fin (Fintype.card N),
        x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k) ∧
      (∀ k : Fin (Fintype.card N), ∀ hk : k.1 + 1 < Fintype.card N, z k ≤ z ⟨k.1 + 1, hk⟩) ∧
      (∀ j : N, ∀ k : Fin (Fintype.card N), (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j) ∧
      (∀ a b k, xPos a b k ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ i, y i ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ k, Optimization.IsBinary (z k)) ∧ (∀ d ∈ U, ∀ K : Fin (Fintype.card N),
        rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K) := Iff.rfl

section StaticSeqRelaxedProjections
variable {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
  {x : Option N → Option N → ℝ} {u : N → ℝ}
  {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
  {z : Fin (Fintype.card N) → ℝ}
lemma IsStaticSeqRelaxedFeasible.isFirstStageFeasible
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) :
    IsFirstStageFeasible dBar dHat L x u := h.1
lemma IsStaticSeqRelaxedFeasible.xPos_0j1
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (j : N)
    (hp : 0 < Fintype.card N) : x none (some j) ≤ xPos none (some j) ⟨0, hp⟩ := h.2.1 j hp
lemma IsStaticSeqRelaxedFeasible.xPos_step
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (i j : N)
    (k : Fin (Fintype.card N)) :
    x (some i) (some j) + prevXPosSum xPos i k - 1 ≤ xPos (some i) (some j) k := h.2.2.1 i j k
lemma IsStaticSeqRelaxedFeasible.z_mono
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (k : Fin (Fintype.card N))
    (hk : k.1 + 1 < Fintype.card N) : z k ≤ z ⟨k.1 + 1, hk⟩ := h.2.2.2.1 k hk
lemma IsStaticSeqRelaxedFeasible.z_mono_le
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z)
    {k₁ k₂ : Fin (Fintype.card N)} (hle : k₁ ≤ k₂) : z k₁ ≤ z k₂ := z_mono_le_of_step h.z_mono hle
lemma IsStaticSeqRelaxedFeasible.y_reach
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (j : N)
    (k : Fin (Fintype.card N)) :
    (∑ i : Option N, xPos i (some j) k) + z k - 1 ≤ y j := h.2.2.2.2.1 j k
lemma IsStaticSeqRelaxedFeasible.xPos_mem_Icc
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (a b : Option N)
    (k : Fin (Fintype.card N)) : xPos a b k ∈ Set.Icc (0 : ℝ) 1 := h.2.2.2.2.2.1 a b k
lemma IsStaticSeqRelaxedFeasible.y_mem_Icc
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (i : N) :
    y i ∈ Set.Icc (0 : ℝ) 1 := h.2.2.2.2.2.2.1 i
lemma IsStaticSeqRelaxedFeasible.z_bin
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) (k : Fin (Fintype.card N)) :
    Optimization.IsBinary (z k) := h.2.2.2.2.2.2.2.1 k
lemma IsStaticSeqRelaxedFeasible.length_bound
    (h : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) {d : Option N → Option N → ℝ}
    (hd : d ∈ U) (K : Fin (Fintype.card N)) :
    rsPrefixSum d xPos K + rsReturnSum dBar xPos K ≤ L + M * z K := h.2.2.2.2.2.2.2.2 d hd K
end StaticSeqRelaxedProjections

/-- Optimal objective value of the relaxed `Static-Sequential` model. -/
noncomputable def staticSeqRelaxedOptVal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : ℝ :=
  sSup {v : ℝ | ∃ x u xPos y z,
    IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}
lemma staticSeqRelaxedOptVal_def (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) : staticSeqRelaxedOptVal s dBar dHat U L M =
      sSup {v : ℝ | ∃ x u xPos y z,
        IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y} := rfl

/-- Optimality predicate for `(x, u, xPos, y, z)` in the relaxed `Static-Sequential` model. -/
def IsStaticSeqRelaxedOptimal (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : Prop :=
  IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ∧
    ∀ x' u' xPos' y' z', IsStaticSeqRelaxedFeasible dBar dHat U L M x' u' xPos' y' z' →
      staticSeqObj s x' y' ≤ staticSeqObj s x y
lemma isStaticSeqRelaxedOptimal_def (s : N → ℝ) (dBar dHat : Option N → Option N → ℝ)
    (U : Set (Option N → Option N → ℝ)) (L M : ℝ) (x : Option N → Option N → ℝ) (u : N → ℝ)
    (xPos : Option N → Option N → Fin (Fintype.card N) → ℝ) (y : N → ℝ)
    (z : Fin (Fintype.card N) → ℝ) : IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z =
      (IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ∧ ∀ x' u' xPos' y' z',
        IsStaticSeqRelaxedFeasible dBar dHat U L M x' u' xPos' y' z' →
          staticSeqObj s x' y' ≤ staticSeqObj s x y) := rfl
@[simp, grind =]
lemma isStaticSeqRelaxedOptimal_iff {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} : IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z ↔
      IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ∧ ∀ x' u' xPos' y' z',
        IsStaticSeqRelaxedFeasible dBar dHat U L M x' u' xPos' y' z' →
          staticSeqObj s x' y' ≤ staticSeqObj s x y := Iff.rfl

section StaticRelaxedOptProjections
variable {s : N → ℝ} {dBar dHat : Option N → Option N → ℝ}
  {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
  {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
  {z : Fin (Fintype.card N) → ℝ}
lemma IsStaticSeqRelaxedOptimal.isStaticSeqRelaxedFeasible
    (h : IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z) :
    IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z := h.1
lemma IsStaticSeqRelaxedOptimal.le (h : IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z)
    {x' : Option N → Option N → ℝ} {u' : N → ℝ}
    {xPos' : Option N → Option N → Fin (Fintype.card N) → ℝ} {y' : N → ℝ}
    {z' : Fin (Fintype.card N) → ℝ}
    (h' : IsStaticSeqRelaxedFeasible dBar dHat U L M x' u' xPos' y' z') :
    staticSeqObj s x' y' ≤ staticSeqObj s x y := h.2 x' u' xPos' y' z' h'

/-- Any optimal relaxed `Static-Sequential` solution attains `staticSeqRelaxedOptVal`. -/
theorem IsStaticSeqRelaxedOptimal.obj_eq_optVal
    (h : IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z) :
    staticSeqObj s x y = staticSeqRelaxedOptVal s dBar dHat U L M := by
  have hg : IsGreatest {v : ℝ | ∃ x' u' xPos' y' z',
      IsStaticSeqRelaxedFeasible dBar dHat U L M x' u' xPos' y' z' ∧ v = staticSeqObj s x' y'}
      (staticSeqObj s x y) := ⟨⟨x, u, xPos, y, z, h.isStaticSeqRelaxedFeasible, rfl⟩,
    by rintro v ⟨x', u', xPos', y', z', hx', rfl⟩; exact h.le hx'⟩
  rw [staticSeqRelaxedOptVal_def, hg.csSup_eq]
end StaticRelaxedOptProjections

/-- Every `Static-Sequential` feasible tuple is feasible for the continuous LP relaxation. -/
theorem IsStaticSeqFeasible.to_relaxed {dBar dHat : Option N → Option N → ℝ}
    {U : Set (Option N → Option N → ℝ)} {L M : ℝ} {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ} (h : IsStaticSeqFeasible dBar dHat U L M x u xPos y z) :
    IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z :=
  ⟨h.isFirstStageFeasible, h.xPos_0j1, h.xPos_step, h.z_mono, h.y_reach,
    fun a b k ↦ ⟨(h.xPos_bin a b k).nonneg, (h.xPos_bin a b k).le_one⟩,
    fun i ↦ ⟨(h.y_bin i).nonneg, (h.y_bin i).le_one⟩, h.z_bin, fun _ hd K ↦ h.length_bound hd K⟩

/-- Componentwise floor rounding sends any feasible relaxed `Static-Sequential` tuple `(xPos, y)`
to a binary `Static-Sequential` feasible tuple with at least as large objective value. -/
theorem floor_isStaticSeqFeasible_of_relaxed {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hs : ∀ i : N, 0 ≤ s i)
    (hrel : IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z) :
    IsStaticSeqFeasible dBar dHat U L M x u
      (fun a b k ↦ ((⌊xPos a b k⌋ : ℤ) : ℝ)) (fun i ↦ ((⌊y i⌋ : ℤ) : ℝ)) z ∧
      staticSeqObj s x y ≤ staticSeqObj s x (fun i ↦ ((⌊y i⌋ : ℤ) : ℝ)) := by
  let xPosF : Option N → Option N → Fin (Fintype.card N) → ℝ :=
    fun a b k ↦ ((⌊xPos a b k⌋ : ℤ) : ℝ)
  let yF : N → ℝ := fun i ↦ ((⌊y i⌋ : ℤ) : ℝ)
  change IsStaticSeqFeasible dBar dHat U L M x u xPosF yF z ∧
    staticSeqObj s x y ≤ staticSeqObj s x yF
  have hxPosF_bin : ∀ a b k, Optimization.IsBinary (xPosF a b k) :=
    fun a b k ↦ isBinary_intFloor_of_mem_Icc (hrel.xPos_mem_Icc a b k)
  have hyF_bin : ∀ i, Optimization.IsBinary (yF i) :=
    fun i ↦ isBinary_intFloor_of_mem_Icc (hrel.y_mem_Icc i)
  have hxPosF_le : ∀ a b k, xPosF a b k ≤ xPos a b k := fun a b k ↦ Int.floor_le (xPos a b k)
  have hyF_le : ∀ i, yF i ≤ y i := fun i ↦ Int.floor_le (y i)
  have hprev_le : ∀ i k, prevXPosSum xPosF i k ≤ prevXPosSum xPos i k := fun i k ↦ by
    rw [prevXPosSum_def, prevXPosSum_def]; split_ifs
    · exact Finset.sum_le_sum fun l _ ↦ hxPosF_le l (some i) ⟨k.1 - 1, by omega⟩
    · exact le_rfl
  refine ⟨⟨hrel.isFirstStageFeasible, fun j h ↦ ?_, fun i j k ↦ ?_, hrel.z_mono, fun j k ↦ ?_,
      hxPosF_bin, hyF_bin, hrel.z_bin, fun d hdU K ↦ ?_⟩, ?_⟩
  · rcases (Optimization.isBinary_iff _).mp
        (hrel.isFirstStageFeasible.isMTZTourFlow.isBinary none (some j)) with h0 | h1
    · rw [h0]; exact (hxPosF_bin none (some j) ⟨0, h⟩).nonneg
    · have heq1 : xPos none (some j) ⟨0, h⟩ = 1 := le_antisymm
        (hrel.xPos_mem_Icc none (some j) ⟨0, h⟩).2 (by simpa [h1] using hrel.xPos_0j1 j h)
      simp [xPosF, h1, heq1]
  · rcases eq_or_lt_of_le (hrel.xPos_mem_Icc (some i) (some j) k).2 with heq1 | hlt1
    · rw [show xPosF (some i) (some j) k = 1 by simp [xPosF, heq1]]
      linarith [hprev_le i k, hrel.xPos_step i j k]
    · have hfl : ⌊xPos (some i) (some j) k⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast (hrel.xPos_mem_Icc (some i) (some j) k).1, by push_cast; linarith⟩
      let np : ℤ := if hk : 0 < k.1 then ∑ l : Option N, ⌊xPos l (some i) ⟨k.1 - 1, by omega⟩⌋
        else 0
      have hnp : prevXPosSum xPosF i k = (np : ℝ) := by
        rw [prevXPosSum_def]; dsimp only [np]; split_ifs <;> simp [xPosF]
      have hlt2 : x (some i) (some j) + (np : ℝ) < 2 := by
        rw [← hnp]; linarith [hprev_le i k, hrel.xPos_step i j k]
      rw [show xPosF (some i) (some j) k = 0 by simp [xPosF, hfl], hnp]
      exact add_intCast_sub_one_le_zero_of_lt_two
        (hrel.isFirstStageFeasible.isMTZTourFlow.isBinary (some i) (some j)) hlt2
  · rcases eq_or_lt_of_le (hrel.y_mem_Icc j).2 with heq1 | hlt1
    · have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hxPosF_le i (some j) k
      rw [show yF j = 1 by simp [yF, heq1]]; linarith [hrel.y_reach j k]
    · have hfl : ⌊y j⌋ = 0 := Int.floor_eq_iff.mpr
        ⟨by exact_mod_cast (hrel.y_mem_Icc j).1, by push_cast; linarith⟩
      let ns : ℤ := ∑ i : Option N, ⌊xPos i (some j) k⌋
      have hns : ∑ i : Option N, xPosF i (some j) k = (ns : ℝ) := by simp [ns, xPosF]
      have hsum_le := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hxPosF_le i (some j) k
      have hlt2 : z k + (ns : ℝ) < 2 := by rw [← hns]; linarith [hrel.y_reach j k]
      rw [show yF j = 0 by simp [yF, hfl], hns]
      linarith [add_intCast_sub_one_le_zero_of_lt_two (hrel.z_bin k) hlt2]
  · exact (add_le_add (rsPrefixSum_mono_xPos (fun a b _ ↦ hd d hdU a b) hxPosF_le K)
      (rsReturnSum_mono_xPos hdBar hxPosF_le K)).trans (hrel.length_bound hdU K)
  · rw [staticSeqObj_def, staticSeqObj_def, sub_le_sub_iff_left]
    exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hyF_le i) (hs i)

/-- Equality of optimal values between the continuous LP relaxation and original
`Static-Sequential` models under nonnegative weights and scores. -/
theorem staticSeqRelaxedOptVal_eq_staticSeqOptVal (s : N → ℝ)
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hs : ∀ i : N, 0 ≤ s i) :
    staticSeqRelaxedOptVal s dBar dHat U L M = staticSeqOptVal s dBar dHat U L M := by
  let S_r := {v : ℝ | ∃ x u xPos y z,
    IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}
  let S_s := {v : ℝ | ∃ x u xPos y z,
    IsStaticSeqFeasible dBar dHat U L M x u xPos y z ∧ v = staticSeqObj s x y}
  rw [staticSeqRelaxedOptVal_def, staticSeqOptVal_def]; change sSup S_r = sSup S_s
  by_cases hne : ∃ x u xPos y z, IsStaticSeqRelaxedFeasible dBar dHat U L M x u xPos y z
  · obtain ⟨x₀, u₀, xPos₀, y₀, z₀, h₀⟩ := hne
    have hSr_ne : S_r.Nonempty := ⟨staticSeqObj s x₀ y₀, x₀, u₀, xPos₀, y₀, z₀, h₀, rfl⟩
    obtain ⟨hstat₀, _⟩ := floor_isStaticSeqFeasible_of_relaxed hd hdBar hs h₀
    have hSs_ne : S_s.Nonempty := ⟨staticSeqObj s x₀ _, x₀, u₀, _, _, z₀, hstat₀, rfl⟩
    have hSs_fin := finite_staticSeqObj_image s dBar dHat U L M
    have hSr_bdd : BddAbove S_r := by
      obtain ⟨M₀, hM₀⟩ := hSs_fin.bddAbove; refine ⟨M₀, ?_⟩
      rintro _ ⟨x, u, xPos, y, z, hrel, rfl⟩
      obtain ⟨hstat, hobj⟩ := floor_isStaticSeqFeasible_of_relaxed hd hdBar hs hrel
      exact hobj.trans (hM₀ ⟨x, u, _, _, z, hstat, rfl⟩)
    refine le_antisymm (csSup_le hSr_ne ?_) (csSup_le hSs_ne ?_)
    · rintro _ ⟨x, u, xPos, y, z, hrel, rfl⟩
      obtain ⟨hstat, hobj⟩ := floor_isStaticSeqFeasible_of_relaxed hd hdBar hs hrel
      exact hobj.trans (le_csSup hSs_fin.bddAbove ⟨x, u, _, _, z, hstat, rfl⟩)
    · rintro _ ⟨x, u, xPos, y, z, hstat, rfl⟩
      exact le_csSup hSr_bdd ⟨x, u, xPos, y, z, hstat.to_relaxed, rfl⟩
  · have h1 : S_r = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨x, u, xPos, y, z, hrel, _⟩ ↦ hne ⟨x, u, xPos, y, z, hrel⟩
    have h2 : S_s = ∅ := Set.eq_empty_iff_forall_notMem.mpr
      fun _ ⟨x, u, xPos, y, z, hstat, _⟩ ↦ hne ⟨x, u, xPos, y, z, hstat.to_relaxed⟩
    rw [h1, h2]

/-- Every optimal `Static-Sequential` solution is also optimal for the continuous LP relaxation. -/
theorem IsStaticSeqOptimal.to_relaxedOptimal {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hs : ∀ i : N, 0 ≤ s i) (hopt : IsStaticSeqOptimal s dBar dHat U L M x u xPos y z) :
    IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z := by
  refine ⟨hopt.isStaticSeqFeasible.to_relaxed, fun x' u' xPos' y' z' hrel' ↦ ?_⟩
  obtain ⟨hstat', hobj'⟩ := floor_isStaticSeqFeasible_of_relaxed hd hdBar hs hrel'
  exact hobj'.trans (hopt.le hstat')

/-- Componentwise floor rounding sends any optimal relaxed `Static-Sequential` solution to an
optimal `Static-Sequential` solution. -/
theorem IsStaticSeqRelaxedOptimal.floor_isStaticSeqOptimal {s : N → ℝ}
    {dBar dHat : Option N → Option N → ℝ} {U : Set (Option N → Option N → ℝ)} {L M : ℝ}
    {x : Option N → Option N → ℝ} {u : N → ℝ}
    {xPos : Option N → Option N → Fin (Fintype.card N) → ℝ} {y : N → ℝ}
    {z : Fin (Fintype.card N) → ℝ}
    (hd : ∀ d ∈ U, ∀ a b : Option N, 0 ≤ d a b) (hdBar : ∀ a : Option N, 0 ≤ dBar a none)
    (hs : ∀ i : N, 0 ≤ s i) (hopt : IsStaticSeqRelaxedOptimal s dBar dHat U L M x u xPos y z) :
    IsStaticSeqOptimal s dBar dHat U L M x u
      (fun a b k ↦ ((⌊xPos a b k⌋ : ℤ) : ℝ)) (fun i ↦ ((⌊y i⌋ : ℤ) : ℝ)) z := by
  obtain ⟨hstat, hobj⟩ :=
    floor_isStaticSeqFeasible_of_relaxed hd hdBar hs hopt.isStaticSeqRelaxedFeasible
  exact ⟨hstat, fun x' u' xPos' y' z' hstat' ↦ (hopt.le hstat'.to_relaxed).trans hobj⟩

end StaticSeqRelaxation

/-! ### Concrete 2D Euclidean non-vacuity witness -/

section Witness

private noncomputable def seqTriPos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => WithLp.toLp 2 ![0, 0]
  | some 0 => WithLp.toLp 2 ![3, 0]
  | some 1 => WithLp.toLp 2 ![3, 4]

private lemma seqTri_dists :
    let dBar := euclideanWeights seqTriPos
    dBar none (some 0) = 3 ∧ dBar (some 0) none = 3 ∧
      dBar none (some 1) = 5 ∧ dBar (some 1) none = 5 ∧
      dBar (some 0) (some 1) = 4 ∧ dBar (some 1) (some 0) = 4 := by
  let dBar := euclideanWeights seqTriPos
  have h0 : dBar none (some 0) = 3 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h1 : dBar none (some 1) = 5 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  have h01 : dBar (some 0) (some 1) = 4 :=
    euclideanWeights_toLp_fin2 rfl rfl (by norm_num) (by norm_num)
  refine ⟨h0, by simpa [dBar, euclideanWeights_apply, dist_comm] using h0,
    h1, by simpa [dBar, euclideanWeights_apply, dist_comm] using h1,
    h01, by simpa [dBar, euclideanWeights_apply, dist_comm] using h01⟩

private lemma seqTri_prefixReturns :
    let dBar := euclideanWeights seqTriPos
    let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
    let dU := upperExtremeWeight dBar dHat (1 / 2)
    tourPrefixReturnLength dU dBar [0] 1 = 63 / 10 ∧
      tourPrefixReturnLength dU dBar [1] 1 = 105 / 10 ∧
      tourPrefixReturnLength dU dBar [0, 1] 1 = 63 / 10 ∧
      tourPrefixReturnLength dU dBar [0, 1] 2 = 127 / 10 ∧
      tourPrefixReturnLength dU dBar [1, 0] 1 = 105 / 10 ∧
      tourPrefixReturnLength dU dBar [1, 0] 2 = 129 / 10 := by
  intro dBar dHat dU
  obtain ⟨hn0, h0n, hn1, h1n, h01, h10⟩ := seqTri_dists
  have hdu : ∀ a b, dU a b = (11 / 10 : ℝ) * dBar a b := fun a b ↦ by
    simp only [dU, upperExtremeWeight_apply, dHat, Pi.smul_apply, smul_eq_mul]; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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

private lemma seqTri_hM (L : ℝ) (hL1 : 129 / 10 ≤ L + 10) :
    let dBar := euclideanWeights seqTriPos
    let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
    ∀ d ∈ boxUncertaintySet dBar dHat (1 / 2), ∀ T' : List (Fin 2), T' ≠ [] → T'.Nodup →
      IsFirstStageFeasible dBar dHat L (Optimization.tourArcFlow T')
        (Optimization.tourOrderPotential T') →
      ∀ k : ℕ, 1 ≤ k → k ≤ T'.length → tourPrefixReturnLength d dBar T' k ≤ L + 10 := by
  intro dBar dHat d hd T' hne' hnd' hfirst' k hk1 hk2
  have hdHat_nn : ∀ a b, 0 ≤ dHat a b :=
    fun a b ↦ mul_nonneg (by norm_num) (euclideanWeights_nonneg seqTriPos a b)
  refine (tourPrefixReturnLength_mono_weight (dBar₁ := dBar) (dBar₂ := dBar)
    (le_upperExtremeWeight_of_mem_boxUncertaintySet hdHat_nn hd) (fun _ _ ↦ le_rfl) T' k).trans ?_
  obtain ⟨hr0, hr1, hr01_1, hr01_2, hr10_1, hr10_2⟩ := seqTri_prefixReturns
  dsimp only [dBar, dHat]
  rcases tourList_fin2_eq_of_isMTZTourFlow hne' hnd' hfirst'.isMTZTourFlow with
    rfl | rfl | rfl | rfl
  · obtain rfl : k = 1 := (by simp at hk2; omega)
    linarith [hr0]
  · obtain rfl : k = 1 := (by simp at hk2; omega)
    linarith [hr1]
  · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;>
      linarith [hr01_1, hr01_2]
  · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;>
      linarith [hr10_1, hr10_2]

/-- Concrete 2-customer Euclidean non-vacuity witness on `Fin 2` (`3–4–5` right triangle with
`dHat = (1 / 5 : ℝ) • dBar`, `Θ = 1 / 2`, `L = 12`, `M = 10`, and tour `T = [1, 0]`): jointly
instantiates `IsFirstStageFeasible`, the big-`M` bound, optimal equivalence across
`Two-stage-Sequential`, `Static-Sequential`, and the LP relaxation with optimal value `20`, and
concrete recourse variables `y 0 = 1`, `y 1 = 0`, `z 0 = 0`, `z 1 = 1`. -/
theorem exists_twoStageSeq_and_staticSeq_equiv_fin2 :
    ∃ (pos : Option (Fin 2) → EuclideanSpace ℝ (Fin 2)) (s : Fin 2 → ℝ),
      let dBar := euclideanWeights pos
      let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
      let U := boxUncertaintySet dBar dHat (1 / 2); let T : List (Fin 2) := [1, 0]
      let x := Optimization.tourArcFlow T; let u := Optimization.tourOrderPotential T
      let xPos := canonicalTourXPos T; let y := canonicalSeqY T 2; let z := canonicalSeqZ 2
      IsFirstStageFeasible dBar dHat 12 x u ∧
        (∀ d ∈ U, ∀ T' : List (Fin 2), T' ≠ [] → T'.Nodup →
          IsFirstStageFeasible dBar dHat 12 (Optimization.tourArcFlow T')
            (Optimization.tourOrderPotential T') →
          ∀ k : ℕ, 1 ≤ k → k ≤ T'.length → tourPrefixReturnLength d dBar T' k ≤ 12 + 10) ∧
        IsTwoStageSeqOptimal s dBar dHat U 12 10 x u ∧
        IsStaticSeqOptimal s dBar dHat U 12 10 x u xPos y z ∧
        IsStaticSeqRelaxedOptimal s dBar dHat U 12 10 x u xPos y z ∧
        twoStageSeqObj s dBar U 12 10 x = 20 ∧ staticSeqObj s x y = 20 ∧
        twoStageSeqOptVal s dBar dHat U 12 10 = staticSeqOptVal s dBar dHat U 12 10 ∧
        staticSeqOptVal s dBar dHat U 12 10 = staticSeqRelaxedOptVal s dBar dHat U 12 10 ∧
        twoStageSeqOptVal s dBar dHat U 12 10 = 20 ∧
        y 0 = 1 ∧ y 1 = 0 ∧ z 0 = 0 ∧ z 1 = 1 := by
  let s : Fin 2 → ℝ := ![10, 20]; let dBar := euclideanWeights seqTriPos
  let dHat : Option (Fin 2) → Option (Fin 2) → ℝ := (1 / 5 : ℝ) • dBar
  let U := boxUncertaintySet dBar dHat (1 / 2); let dU := upperExtremeWeight dBar dHat (1 / 2)
  let T : List (Fin 2) := [1, 0]
  obtain ⟨hn0, h0n, hn1, h1n, h01, h10⟩ := seqTri_dists
  obtain ⟨hr0, hr1, hr01_1, hr01_2, hr10_1, hr10_2⟩ := seqTri_prefixReturns
  have hΘ : (0 : ℝ) ≤ 1 / 2 := by norm_num
  have hdHat_nn : ∀ a b, 0 ≤ dHat a b :=
    fun a b ↦ mul_nonneg (by norm_num) (euclideanWeights_nonneg seqTriPos a b)
  have hdU_nn : ∀ a b, 0 ≤ dU a b := fun a b ↦
    add_nonneg (euclideanWeights_nonneg seqTriPos a b) (mul_nonneg hΘ (hdHat_nn a b))
  have hd_nn : ∀ d ∈ U, ∀ a b, 0 ≤ d a b := fun d hd a b ↦ by
    have hlow := lowerExtremeWeight_le_of_mem_boxUncertaintySet hdHat_nn hd a b
    simp only [lowerExtremeWeight_apply, dHat, Pi.smul_apply, smul_eq_mul] at hlow
    linarith [euclideanWeights_nonneg seqTriPos a b]
  have hdBar_nn : ∀ a, 0 ≤ dBar a none := fun a ↦ euclideanWeights_nonneg seqTriPos a none
  have hs_nn : ∀ i : Fin 2, 0 ≤ s i := fun i ↦ by fin_cases i <;> norm_num [s]
  have hU_ne : U.Nonempty := (boxUncertaintySet_nonempty_iff dBar dHat).mpr hΘ
  have hM := seqTri_hM 12 (by norm_num)
  have hTne : T ≠ [] := List.cons_ne_nil _ _; have hTnd : T.Nodup := by decide
  have hfirst_T : IsFirstStageFeasible dBar dHat 12 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hTne hTnd, ?_⟩
    rw [tourArcWeightSum_tourArcFlow hTne hTnd, show T.length - 1 = 1 from rfl,
      Finset.sum_range_one]
    simp only [T, List.head_cons, List.getLast_cons (List.cons_ne_nil _ _), List.getLast_singleton,
      List.getElem_cons_zero, List.getElem_cons_succ, dHat, dBar, Pi.smul_apply, smul_eq_mul,
      hn1, h10, h0n]; norm_num
  have hM_list : ∀ T' : List (Fin 2), T' ≠ [] → T'.Nodup →
      ∀ k : ℕ, 1 ≤ k → k ≤ T'.length → tourPrefixReturnLength dU dBar T' k ≤ 12 + 10 := by
    intro T' hne' hnd' k hk1 hk2
    dsimp only [dU, dBar, dHat]
    rcases tourList_fin2_eq_of_isMTZTourFlow hne' hnd'
      (Optimization.isMTZTourFlow_tourArcFlow_tourOrderPotential hne' hnd') with
      rfl | rfl | rfl | rfl
    · obtain rfl : k = 1 := (by simp at hk2; omega)
      linarith [hr0]
    · obtain rfl : k = 1 := (by simp at hk2; omega)
      linarith [hr1]
    · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> linarith [hr01_1, hr01_2]
    · rcases show k = 1 ∨ k = 2 by simp at hk2; omega with rfl | rfl <;> linarith [hr10_1, hr10_2]
  have hcut_T : forwardCheckingCutoff dU dBar 12 T = 2 :=
    forwardCheckingCutoff_eq_of_first_violation (by decide) (by decide)
      (by dsimp only [dU, dBar, dHat]; linarith [hr10_2])
      fun j _ hj2 ↦ by
        obtain rfl : j = 1 := (by omega)
        dsimp only [dU, dBar, dHat]; linarith [hr10_1]
  have hobj_T : twoStageSeqObj s dBar U 12 10 (Optimization.tourArcFlow T) = 20 := by
    rw [twoStageSeqObj_box_eq_upperExtremeWeight s hΘ hdHat_nn hdBar_nn hTne hTnd
        (hM_list T hTne hTnd),
      rsValue_eq_forwardCheckingRecourse hTne hTnd hdU_nn hdBar_nn hs_nn (hM_list T hTne hTnd),
      dopObj_tourArcFlow_eq_listSum s hTnd, forwardCheckingRecourse_def]
    dsimp only [dU, dBar, dHat] at hcut_T; rw [hcut_T]; norm_num [T, s]
  have htwo_opt : IsTwoStageSeqOptimal s dBar dHat U 12 10 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) := by
    refine ⟨hfirst_T, fun x' u' hx' ↦ ?_⟩
    obtain ⟨T', hne', hnd', rfl, _, _⟩ := hx'.isMTZTourFlow.exists_tourList
    rw [hobj_T, twoStageSeqObj_box_eq_upperExtremeWeight s hΘ hdHat_nn hdBar_nn hne' hnd'
        (hM_list T' hne' hnd'),
      rsValue_eq_forwardCheckingRecourse hne' hnd' hdU_nn hdBar_nn hs_nn (hM_list T' hne' hnd'),
      dopObj_tourArcFlow_eq_listSum s hnd']
    dsimp only [dU, dBar, dHat]
    rcases tourList_fin2_eq_of_isMTZTourFlow hne' hnd' hx'.isMTZTourFlow with rfl | rfl | rfl | rfl
    · rw [forwardCheckingRecourse_of_no_violation s fun k hk ↦ by
        obtain rfl : k = 1 := (by simp at hk; omega)
        linarith [hr0]]
      norm_num [s]
    · rw [forwardCheckingRecourse_of_no_violation s fun k hk ↦ by
        obtain rfl : k = 1 := (by simp at hk; omega)
        linarith [hr1]]
      norm_num [s]
    · rw [forwardCheckingRecourse_of_cutoff s (k := 2) (by decide) (by decide)
        (by linarith [hr01_2]) fun j _ hj2 ↦ by obtain rfl : j = 1 := (by omega); linarith [hr01_1]]
      norm_num [s]
    · rw [forwardCheckingRecourse_def, show ([1, 0] : List (Fin 2)) = T from rfl]
      dsimp only [dU, dBar, dHat] at hcut_T; rw [hcut_T]; norm_num [T, s]
  have hstat_feas : IsStaticSeqFeasible dBar dHat U 12 10 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) (canonicalTourXPos T) (canonicalSeqY T 2)
      (canonicalSeqZ 2) := by
    rw [isStaticSeqFeasible_boxUncertaintySet_iff hΘ hdHat_nn]
    have hrs := isRSFeasible_canonical hTne hTnd hdBar_nn (hM_list T hTne hTnd)
    dsimp only at hrs; rw [hcut_T] at hrs; exact ⟨hfirst_T, hrs⟩
  have hstat_obj : staticSeqObj s (Optimization.tourArcFlow T) (canonicalSeqY T 2) = 20 := by
    rw [staticSeqObj_eq_dopObj_add_rsObj, dopObj_tourArcFlow_eq_listSum s hTnd,
      rsObj_canonicalSeqY s hTnd 2]; norm_num [T, s]
  have hstat_opt : IsStaticSeqOptimal s dBar dHat U 12 10 (Optimization.tourArcFlow T)
      (Optimization.tourOrderPotential T) (canonicalTourXPos T) (canonicalSeqY T 2)
      (canonicalSeqZ 2) := by
    refine ⟨hstat_feas, fun x' u' xPos' y' z' hstat' ↦ ?_⟩
    obtain ⟨_, _, _, _, _, hgreatest'⟩ :=
      twoStageSeqObj_eq_sSup_staticSeq s hU_ne hd_nn hdBar_nn hs_nn hM hstat'.isFirstStageFeasible
    linarith [hgreatest'.2 ⟨xPos', y', z', hstat', rfl⟩,
      (htwo_opt.le hstat'.isFirstStageFeasible).trans_eq hobj_T]
  have hy1 : canonicalSeqY T 2 1 = 0 := by
    rw [canonicalSeqY_eq_zero_iff]; rintro ⟨r, hr, hr1, hr0⟩
    obtain rfl : r = 1 := (by simp [T] at hr; omega)
    simp [T] at hr0
  exact ⟨seqTriPos, s, hfirst_T, hM, htwo_opt, hstat_opt,
    hstat_opt.to_relaxedOptimal hd_nn hdBar_nn hs_nn, hobj_T, hstat_obj,
    twoStageSeqOptVal_eq_staticSeqOptVal s hU_ne hd_nn hdBar_nn hs_nn hM,
    (staticSeqRelaxedOptVal_eq_staticSeqOptVal s hd_nn hdBar_nn hs_nn).symm,
    by rw [← htwo_opt.obj_eq_optVal, hobj_T],
    canonicalSeqY_eq_one_iff.mpr ⟨1, by decide, le_rfl, rfl⟩, hy1,
    by simp [canonicalSeqZ_apply], by simp [canonicalSeqZ_apply]⟩

end Witness

end Papers.arxiv_1701_00090.Orienteering
