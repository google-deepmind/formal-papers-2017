module

public import Papers.arxiv_1704_01866.Syntax

import Mathlib.Data.Set.Basic

/-!
# Intuitionistic Team Semantics, Dependencies, and Alternative Setups (Section 3)

Complete formalization of Section 3 of Ciardelli, Iemhoff, and Yang
(*Questions and dependency in intuitionistic logic*, `arXiv:1704.01866v1`):

- Persistency (downward/upward extension closure), empty-team property, persistency of partial
  truth values $T(w, \varphi)$, truth-conditionality of all standard formulas, and recovery of
  standard intuitionistic Kripke forcing on singleton teams.
- Support conditions for polar questions $?\alpha$ ($\alpha \in \mathcal{L}_!$).
- General semantic features: up-set property $M, t \models \varphi \iff M, R[t] \models \varphi$,
  minimal-set property for well-founded orders $M, t \models \varphi \iff M, \min(t) \models
  \varphi$, restriction (generated submodel) property $M, t \models \varphi \iff M_t, t \models
  \varphi$, and the single-world property.
- Dependence formulas: binary characterizations of ${?p} \to {?q}$ and general $n$-ary
  characterization of ${?\alpha_1} \land \dots \land {?\alpha_n} \to {?\beta}$ for standard
  formulas, plus concrete Figure 5 counterexample at a singleton team.
- Alternative semantic setups (Section 3.5): teams as sets of rooted Kripke models and semantics
  restricted to upward-closed teams, both proved semantically equivalent to $\mathsf{InqI}$.

## Main declarations

- `Papers.arxiv_1704_01866.Supports.extend`, `Papers.arxiv_1704_01866.Supports.anti`,
  `Papers.arxiv_1704_01866.supports_empty`, `Papers.arxiv_1704_01866.Truth.mono`,
  `Papers.arxiv_1704_01866.truthValue_defined_mono`,
  `Papers.arxiv_1704_01866.Formula.IsStandard.isTruthConditional`,
  `Papers.arxiv_1704_01866.truth_ofIntFormula_iff_forces`: Section 3.1–3.3 foundational semantic
  properties.
- `Papers.arxiv_1704_01866.supports_polar_iff_truthValueDefEq`,
  `Papers.arxiv_1704_01866.supports_upwardClosure_iff`, `Papers.arxiv_1704_01866.minimalElements`,
  `Papers.arxiv_1704_01866.supports_minimalElements_iff`,
  `Papers.arxiv_1704_01866.generatedSubmodel`,
  `Papers.arxiv_1704_01866.supports_generatedSubmodel_iff`,
  `Papers.arxiv_1704_01866.exists_not_truth_of_not_supports`: Section 3.2–3.3 propositions.
- `Papers.arxiv_1704_01866.supports_depAtom_singleton_iff`,
  `Papers.arxiv_1704_01866.supports_depAtom_singleton_iff_exists_fun`,
  `Papers.arxiv_1704_01866.supports_depFormula_tfae`,
  `Papers.arxiv_1704_01866.singleton_dependency_failure_witness`: Section 3.4 dependence
  characterizations and singleton-team counterexample.
- `Papers.arxiv_1704_01866.UpSetSupports`, `Papers.arxiv_1704_01866.upSetSupports_iff_supports`,
  `Papers.arxiv_1704_01866.supports_iff_upSetSupports_upwardClosure`,
  `Papers.arxiv_1704_01866.RootedKripkeModel`, `Papers.arxiv_1704_01866.RootedTeamSupports`,
  `Papers.arxiv_1704_01866.supports_iff_rootedTeamSupports`,
  `Papers.arxiv_1704_01866.rootedTeamSupports_iff_disjointUnion`: Section 3.5 equivalent setups.

## Source correspondence

Corresponds to `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Section 3 (lines 906–1585):
- Section 3.1 (lines 1049–1113): `truthValue_defined_mono` (Proposition 3.8),
  `Formula.IsStandard.isTruthConditional` (Proposition 3.10), `truth_standard_var`,
  `truth_standard_bot`, `truth_standard_and`, `truth_lor_iff`, `truth_standard_imp`,
  `truth_ofIntFormula_iff_forces` (Proposition 3.11).
- Section 3.2 (Proposition 3.13, lines 1147–1157): `supports_polar_iff_truthValueDefEq`.
- Section 3.3 (lines 1349–1419): `Supports.extend`, `supports_empty` (Proposition 3.15),
  `supports_upwardClosure_iff` (Proposition 3.16), `supports_minimalElements_iff`
  (Proposition 3.17), `supports_generatedSubmodel_iff` (Proposition 3.18),
  `exists_not_truth_of_not_supports` (Proposition 3.19).
- Section 3.4 (lines 1446–1526): `supports_depAtom_singleton_iff` (Proposition 3.20),
  `supports_depAtom_singleton_iff_exists_fun` (Proposition 3.21), `supports_depFormula_tfae`
  (Proposition 3.22), `singleton_dependency_failure_witness` (Figure 5).
- Section 3.5 (lines 1551–1579): `RootedKripkeModel`, `RootedTeamSupports`,
  `supports_iff_rootedTeamSupports`, `rootedTeamSupports_iff_disjointUnion`,
  `UpSetSupports`, `upSetSupports_iff_supports`, `supports_iff_upSetSupports_upwardClosure`.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_1704_01866
section SemanticProperties
variable {P : Type u}

/-! ### Persistency, Empty Team Property, and Partial Truth Values -/

/-- Persistency property:
if $M, t \models \varphi$ and $s \subseteq R[t]$, then $M, s \models \varphi$. -/
theorem Supports.extend {M : KripkeModel.{u, v} P} {φ : Formula P} {s t : Team M}
    (h : Supports M t φ) (hst : s ⊆ upwardClosure M t) : Supports M s φ := by
  induction φ generalizing s t with
  | var p =>
    intro v hv
    obtain ⟨w, hwt, hwv⟩ := hst hv
    exact (M.val p).upper hwv (h w hwt)
  | bot =>
    rw [supports_bot] at h ⊢
    rw [h, upwardClosure_empty] at hst
    exact Set.subset_empty_iff.mp hst
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ h.1 hst, ih₂ h.2 hst⟩
  | lor _ _ ih₁ ih₂ =>
    rcases h with ⟨t₁, t₂, rfl, h₁, h₂⟩
    rw [upwardClosure_union] at hst
    refine ⟨s ∩ upwardClosure M t₁, s ∩ upwardClosure M t₂, ?_,
      ih₁ h₁ Set.inter_subset_right, ih₂ h₂ Set.inter_subset_right⟩
    rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hst]
  | imp _ _ _ _ =>
    intro r hr hψ
    exact h r (hr.trans (upwardClosure_subset_of_subset hst)) hψ
  | lori _ _ ih₁ ih₂ =>
    exact h.elim (fun h₁ ↦ Or.inl (ih₁ h₁ hst)) (fun h₂ ↦ Or.inr (ih₂ h₂ hst))

/-- Downward closure as a corollary of persistency: if $M, t \models \varphi$ and $s \subseteq t$,
then $M, s \models \varphi$. -/
theorem Supports.anti {M : KripkeModel.{u, v} P} {φ : Formula P} {s t : Team M}
    (h : Supports M t φ) (hst : s ⊆ t) : Supports M s φ :=
  h.extend (hst.trans (subset_upwardClosure M t))

/-- Empty team property:
$M, \emptyset \models \varphi$ for every formula $\varphi \in \mathcal{L}$. -/
@[simp] theorem supports_empty (M : KripkeModel.{u, v} P) (φ : Formula P) :
    Supports M ∅ φ := by
  induction φ with
  | var _ => simp
  | bot => rfl
  | and _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | lor _ _ ih₁ ih₂ => exact ⟨∅, ∅, (Set.union_empty ∅).symm, ih₁, ih₂⟩
  | imp _ _ _ ih₂ =>
    intro t' ht' _
    rw [upwardClosure_empty] at ht'
    exact (Set.subset_empty_iff.mp ht').symm ▸ ih₂
  | lori _ _ ih₁ _ => exact Or.inl ih₁

/-- World-level persistence: if $M, w \models \varphi$ and $w \le w'$, then
$M, w' \models \varphi$. -/
theorem Truth.mono {M : KripkeModel.{u, v} P} {φ : Formula P} {w w' : M.World}
    (h : Truth M w φ) (hle : w ≤ w') : Truth M w' φ :=
  h.extend fun _ hu ↦ ⟨w, rfl, (Set.mem_singleton_iff.mp hu) ▸ hle⟩

/-- No world makes both $\varphi$ and $\neg\varphi$ true. -/
theorem not_truth_and_neg {M : KripkeModel.{u, v} P} {w : M.World} {φ : Formula P}
    (h1 : Truth M w φ) (h2 : Truth M w φ.neg) : False :=
  Set.singleton_ne_empty w (h2 {w} (subset_upwardClosure M {w}) h1)

/-- Characterization of `truthValue M w φ = some true`. -/
@[simp] theorem truthValue_eq_some_true {M : KripkeModel.{u, v} P} {w : M.World}
    {φ : Formula P} : truthValue M w φ = some true ↔ Truth M w φ := by
  classical
  rw [truthValue_def]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by injection h with h'; cases h'), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h1⟩

/-- Characterization of `truthValue M w φ = some false`. -/
@[simp] theorem truthValue_eq_some_false {M : KripkeModel.{u, v} P} {w : M.World}
    {φ : Formula P} : truthValue M w φ = some false ↔ Truth M w φ.neg := by
  classical
  rw [truthValue_def]
  split_ifs with h1 h2
  · exact ⟨fun h ↦ (by injection h with h'; cases h'),
      fun h ↦ absurd h1 (fun h1' ↦ not_truth_and_neg h1' h)⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ (by cases h), fun h ↦ absurd h h2⟩

/-- Definedness of `truthValue M w φ` is equivalent to $M, w \models \varphi$ or
$M, w \models \neg\varphi$. -/
theorem truthValue_isSome_iff {M : KripkeModel.{u, v} P} {w : M.World} {φ : Formula P} :
    (truthValue M w φ).isSome ↔ Truth M w φ ∨ Truth M w φ.neg := by
  cases h : truthValue M w φ with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_or]
    refine ⟨fun h1 ↦ ?_, fun h2 ↦ ?_⟩
    · rw [truthValue_eq_some_true.mpr h1] at h; cases h
    · rw [truthValue_eq_some_false.mpr h2] at h; cases h
  | some b =>
    cases b
    · simp only [Option.isSome_some, true_iff]; exact Or.inr (truthValue_eq_some_false.mp h)
    · simp only [Option.isSome_some, true_iff]; exact Or.inl (truthValue_eq_some_true.mp h)

/-- Persistency of truth-values:
if $w \le w'$ and $T(w, \varphi)$ is defined, then $T(w', \varphi)$ is defined and equals
$T(w, \varphi)$. -/
theorem truthValue_defined_mono {M : KripkeModel.{u, v} P} {w w' : M.World} {φ : Formula P}
    (hle : w ≤ w') (hdef : (truthValue M w φ).isSome) :
    truthValue M w' φ = truthValue M w φ := by
  cases hb : truthValue M w φ with
  | none => simp [hb] at hdef
  | some b =>
    cases b
    · exact truthValue_eq_some_false.mpr ((truthValue_eq_some_false.mp hb).mono hle)
    · exact truthValue_eq_some_true.mpr ((truthValue_eq_some_true.mp hb).mono hle)

/-! ### Truth-Conditionality of Standard Formulas and Recovery of Kripke Semantics -/

/-- World truth of `φ ∨ ψ` is equivalent to world truth of `φ` or world truth of `ψ` for any
formulas `φ, ψ ∈ L`. -/
@[simp] theorem truth_lor_iff (M : KripkeModel.{u, v} P) (w : M.World) (φ ψ : Formula P) :
    Truth M w (.lor φ ψ) ↔ Truth M w φ ∨ Truth M w ψ := by
  rw [truth_iff, supports_lor]
  refine ⟨fun ⟨t₁, t₂, heq, h₁, h₂⟩ ↦ ?_, fun h ↦ h.elim
    (fun h₁ ↦ ⟨{w}, ∅, (Set.union_empty {w}).symm, h₁, supports_empty M ψ⟩)
    (fun h₂ ↦ ⟨∅, {w}, (Set.empty_union {w}).symm, supports_empty M φ, h₂⟩)⟩
  have hw : w ∈ t₁ ∪ t₂ := heq ▸ Set.mem_singleton w
  exact hw.elim (fun h1 ↦ Or.inl (h₁.anti (Set.singleton_subset_iff.mpr h1)))
    (fun h2 ↦ Or.inr (h₂.anti (Set.singleton_subset_iff.mpr h2)))

/-- World truth of `φ ⩖ ψ` is equivalent to world truth of `φ` or world truth of `ψ`. -/
@[simp] theorem truth_lori_iff (M : KripkeModel.{u, v} P) (w : M.World) (φ ψ : Formula P) :
    Truth M w (.lori φ ψ) ↔ Truth M w φ ∨ Truth M w ψ := Iff.rfl

/-- World truth of `bigLor l` (for nonempty `l`) holds iff some disjunct is true at `w`. -/
theorem truth_bigLor_iff (M : KripkeModel.{u, v} P) (w : M.World)
    {l : List (Formula P)} (hl : l ≠ []) :
    Truth M w (Formula.bigLor l) ↔ ∃ φ ∈ l, Truth M w φ := by
  induction l with
  | nil => exact absurd rfl hl
  | cons a r ih =>
    cases r with
    | nil => simp
    | cons b r' =>
      rw [Formula.bigLor_cons_cons, truth_lor_iff, ih (List.cons_ne_nil b r')]
      simp only [List.mem_cons, exists_eq_or_imp]

/-- Every standard formula $\varphi \in \mathcal{L}_!$ is truth-conditional. -/
theorem Formula.IsStandard.isTruthConditional {φ : Formula P} (hφ : φ.IsStandard) :
    IsTruthConditional.{u, v} φ := by
  intro M t
  induction φ generalizing t with
  | var p => simp [truth_iff]
  | bot => simp [truth_iff, Set.eq_empty_iff_forall_notMem]
  | and _ _ ih₁ ih₂ =>
    rw [supports_and, ih₁ hφ.1, ih₂ hφ.2]
    exact ⟨fun ⟨h₁, h₂⟩ w hw ↦ ⟨h₁ w hw, h₂ w hw⟩,
      fun h ↦ ⟨fun w hw ↦ (h w hw).1, fun w hw ↦ (h w hw).2⟩⟩
  | lor ψ χ ih₁ ih₂ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h ↦ ?_⟩
    refine ⟨{w ∈ t | Truth M w ψ}, {w ∈ t | Truth M w χ}, ?_,
      (ih₁ hφ.1 _).mpr fun _ hw ↦ hw.2, (ih₂ hφ.2 _).mpr fun _ hw ↦ hw.2⟩
    refine Set.Subset.antisymm (fun w hwt ↦ ?_)
      (Set.union_subset (fun _ hw ↦ hw.1) (fun _ hw ↦ hw.1))
    exact ((truth_lor_iff M w ψ χ).mp (h w hwt)).elim
      (fun h1 ↦ Or.inl ⟨hwt, h1⟩) (fun h2 ↦ Or.inr ⟨hwt, h2⟩)
  | imp ψ χ _ ih₂ =>
    refine ⟨fun h w hw ↦ h.anti (Set.singleton_subset_iff.mpr hw), fun h t' ht' hψ ↦ ?_⟩
    rw [ih₂ hφ.2 t']
    intro w' hw'
    obtain ⟨w, hwt, hww'⟩ := ht' hw'
    exact h w hwt {w'} (fun _ hu ↦ ⟨w, rfl, (Set.mem_singleton_iff.mp hu) ▸ hww'⟩)
      (hψ.anti (Set.singleton_subset_iff.mpr hw'))
  | lori _ _ => exact hφ.elim

/-- World-level truth of an atomic formula `var p` coincides with membership `w ∈ M.val p`. -/
@[simp] theorem truth_standard_var (M : KripkeModel.{u, v} P) (w : M.World) (p : P) :
    Truth M w (.var p) ↔ w ∈ M.val p := by
  simp [truth_iff]

/-- World-level truth of falsum `⊥` never holds at any world `w`. -/
@[simp] theorem truth_standard_bot (M : KripkeModel.{u, v} P) (w : M.World) :
    ¬ Truth M w .bot := by
  simp [truth_iff, Set.singleton_ne_empty]

/-- World-level truth of conjunction `φ ∧ ψ` distributes as a conjunction of world truths. -/
@[simp] theorem truth_standard_and (M : KripkeModel.{u, v} P) (w : M.World) (φ ψ : Formula P) :
    Truth M w (.and φ ψ) ↔ Truth M w φ ∧ Truth M w ψ := Iff.rfl

/-- World-level truth of implication `φ → ψ` between standard formulas coincides with standard
intuitionistic Kripke forcing across accessible extensions `v ≥ w`. -/
theorem truth_standard_imp (M : KripkeModel.{u, v} P) (w : M.World) {φ ψ : Formula P}
    (hφ : φ.IsStandard) (hψ : ψ.IsStandard) :
    Truth M w (.imp φ ψ) ↔ ∀ v : M.World, w ≤ v → Truth M v φ → Truth M v ψ := by
  refine ⟨fun h v hwv hvφ ↦ h {v} (fun _ hu ↦ ⟨w, rfl, (Set.mem_singleton_iff.mp hu) ▸ hwv⟩) hvφ,
    fun h t ht hφt ↦ ?_⟩
  rw [hψ.isTruthConditional M t]
  intro u hu
  obtain ⟨_, hwu, hle⟩ := ht hu
  rw [Set.mem_singleton_iff] at hwu
  subst hwu
  exact h u hle ((hφ.isTruthConditional M t).mp hφt u hu)

/-- Exact recovery of `IntFormula.Forces` from `Truth` on embedded standard formulas. -/
theorem truth_ofIntFormula_iff_forces (M : KripkeModel.{u, v} P) (w : M.World)
    (α : IntFormula P) :
    Truth M w (Formula.ofIntFormula α) ↔ IntFormula.Forces M.val w α := by
  induction α generalizing w with
  | var p => exact truth_standard_var M w p
  | bot => simp
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ w) (ih₂ w)
  | or _ _ ih₁ ih₂ => rw [Formula.ofIntFormula_or, truth_lor_iff]; exact or_congr (ih₁ w) (ih₂ w)
  | imp φ ψ ih₁ ih₂ =>
    rw [Formula.ofIntFormula_imp,
      truth_standard_imp M w (Formula.isStandard_ofIntFormula φ)
        (Formula.isStandard_ofIntFormula ψ),
      IntFormula.forces_imp]
    exact forall_congr' fun v ↦ imp_congr_right fun _ ↦ imp_congr (ih₁ v) (ih₂ v)

/-! ### Polar Questions (Section 3.2) -/

/-- Defined equality $T(w, \alpha) \overset{*}{=} T(w', \alpha)$: both partial truth values are
defined and equal. -/
def TruthValueDefEq (M : KripkeModel.{u, v} P) (w w' : M.World) (φ : Formula P) : Prop :=
  ∃ b : Bool, truthValue M w φ = some b ∧ truthValue M w' φ = some b

lemma truthValueDefEq_def (M : KripkeModel.{u, v} P) (w w' : M.World) (φ : Formula P) :
    TruthValueDefEq M w w' φ =
      ∃ b : Bool, truthValue M w φ = some b ∧ truthValue M w' φ = some b := rfl

@[grind =] lemma truthValueDefEq_iff {M : KripkeModel.{u, v} P} {w w' : M.World}
    {φ : Formula P} :
    TruthValueDefEq M w w' φ ↔
      ∃ b : Bool, truthValue M w φ = some b ∧ truthValue M w' φ = some b := Iff.rfl

/-- For any standard formula $\alpha \in \mathcal{L}_!$, $M, t \models {?\alpha}$ iff for all
$w, w' \in t$, $T(w, \alpha) \overset{*}{=} T(w', \alpha)$. -/
theorem supports_polar_iff_truthValueDefEq (M : KripkeModel.{u, v} P) (t : Team M)
    {α : Formula P} (hα : α.IsStandard) :
    Supports M t α.polar ↔ ∀ w ∈ t, ∀ w' ∈ t, TruthValueDefEq M w w' α := by
  have hneg : α.neg.IsStandard := (Formula.isStandard_neg α).mpr hα
  rw [supports_polar, hα.isTruthConditional M t, hneg.isTruthConditional M t]
  constructor
  · intro h w hw w' hw'
    rcases h with ht | hf
    · exact ⟨true, truthValue_eq_some_true.mpr (ht w hw), truthValue_eq_some_true.mpr (ht w' hw')⟩
    · exact ⟨false, truthValue_eq_some_false.mpr (hf w hw),
        truthValue_eq_some_false.mpr (hf w' hw')⟩
  · intro h
    rcases Set.eq_empty_or_nonempty t with rfl | ⟨w₀, hw₀⟩
    · exact Or.inl fun _ hw ↦ hw.elim
    · obtain ⟨b, hb₀, _⟩ := h w₀ hw₀ w₀ hw₀
      cases b
      · right
        intro w hw
        obtain ⟨b', hb'₀, hb'w⟩ := h w₀ hw₀ w hw
        have hb'eq : b' = false := Option.some.inj (hb'₀.symm.trans hb₀)
        exact truthValue_eq_some_false.mp (hb'eq ▸ hb'w)
      · left
        intro w hw
        obtain ⟨b', hb'₀, hb'w⟩ := h w₀ hw₀ w hw
        have hb'eq : b' = true := Option.some.inj (hb'₀.symm.trans hb₀)
        exact truthValue_eq_some_true.mp (hb'eq ▸ hb'w)

/-! ### General Features of the Semantics (Section 3.3) -/

/-- Up-set property:
$M, t \models \varphi \iff M, R[t] \models \varphi$. -/
theorem supports_upwardClosure_iff (M : KripkeModel.{u, v} P) (t : Team M) (φ : Formula P) :
    Supports M t φ ↔ Supports M (upwardClosure M t) φ :=
  ⟨fun h ↦ h.extend Set.Subset.rfl, fun h ↦ h.anti (subset_upwardClosure M t)⟩

/-- Set of $R$-minimal elements $\min(t) = \{w \in t \mid \forall v \in t,\; v \le w \to v = w\}$
of a team `t` in `M`. -/
def minimalElements (M : KripkeModel.{u, v} P) (t : Team M) : Team M :=
  {w ∈ t | ∀ v ∈ t, v ≤ w → v = w}

lemma minimalElements_def (M : KripkeModel.{u, v} P) (t : Team M) :
    minimalElements M t = {w ∈ t | ∀ v ∈ t, v ≤ w → v = w} := rfl

@[simp, grind =] lemma mem_minimalElements_iff {M : KripkeModel.{u, v} P} {t : Team M}
    {w : M.World} : w ∈ minimalElements M t ↔ w ∈ t ∧ ∀ v ∈ t, v ≤ w → v = w := Iff.rfl

/-- If the strict order `<` on `M.World` is well-founded, then $R[\min(t)] = R[t]$. -/
theorem upwardClosure_minimalElements {M : KripkeModel.{u, v} P}
    (hwf : WellFounded ((· < ·) : M.World → M.World → Prop)) (t : Team M) :
    upwardClosure M (minimalElements M t) = upwardClosure M t := by
  refine Set.Subset.antisymm (upwardClosure_mono fun _ hw ↦ hw.1) ?_
  intro u ⟨w, hwt, hwu⟩
  have hmin : ∃ m ∈ minimalElements M t, m ≤ w := by
    obtain ⟨m, hmt, hm⟩ := hwf.has_min {x ∈ t | x ≤ w} ⟨w, hwt, le_rfl⟩
    refine ⟨m, ⟨hmt.1, fun v hvt hvm ↦ ?_⟩, hmt.2⟩
    by_contra hne
    exact hm v ⟨hvt, hvm.trans hmt.2⟩ (lt_of_le_of_ne hvm hne)
  obtain ⟨m, hm, hmw⟩ := hmin
  exact ⟨m, hm, hmw.trans hwu⟩

/-- Minimal-set property:
when the partial order of `M` is well-founded,
$M, t \models \varphi \iff M, \min(t) \models \varphi$. -/
theorem supports_minimalElements_iff {M : KripkeModel.{u, v} P}
    (hwf : WellFounded ((· < ·) : M.World → M.World → Prop)) (t : Team M) (φ : Formula P) :
    Supports M t φ ↔ Supports M (minimalElements M t) φ := by
  rw [supports_upwardClosure_iff M t φ, supports_upwardClosure_iff M (minimalElements M t) φ,
    upwardClosure_minimalElements hwf t]

/-- Generated submodel $M_t$ of `M` restricted to the upward closure $R[t]$. -/
def generatedSubmodel (M : KripkeModel.{u, v} P) (t : Team M) : KripkeModel.{u, v} P where
  World := {w : M.World // w ∈ upwardClosure M t}
  instPartialOrder := inferInstance
  val := fun p ↦ ⟨{w | w.1 ∈ M.val p}, fun _ _ hle hmem ↦ (M.val p).upper hle hmem⟩

/-- Canonical team in `generatedSubmodel M t` corresponding to a team `s ⊆ R[t]`. -/
def restrictTeam (M : KripkeModel.{u, v} P) (t s : Team M) : Team (generatedSubmodel M t) :=
  {w | w.1 ∈ s}

@[simp, grind =] lemma mem_restrictTeam_iff {M : KripkeModel.{u, v} P} {t s : Team M}
    {w : (generatedSubmodel M t).World} : w ∈ restrictTeam M t s ↔ w.1 ∈ s := Iff.rfl

/-- Upward closure commutes with restriction to `generatedSubmodel M t` for any `s ⊆ R[t]`. -/
theorem upwardClosure_restrictTeam {M : KripkeModel.{u, v} P} {t s : Team M}
    (hs : s ⊆ upwardClosure M t) :
    upwardClosure (generatedSubmodel M t) (restrictTeam M t s) =
      restrictTeam M t (upwardClosure M s) := by
  ext v
  simp only [mem_upwardClosure_iff, mem_restrictTeam_iff]
  exact ⟨fun ⟨w, hw, hle⟩ ↦ ⟨w.1, hw, hle⟩,
    fun ⟨w, hw, hle⟩ ↦ ⟨⟨w, hs hw⟩, hw, hle⟩⟩

/-- General restriction lemma: for any `s ⊆ R[t]`, support in `M` coincides with support in
$M_t$. -/
theorem supports_generatedSubmodel_of_subset {M : KripkeModel.{u, v} P} {t s : Team M}
    (hs : s ⊆ upwardClosure M t) (φ : Formula P) :
    Supports M s φ ↔ Supports (generatedSubmodel M t) (restrictTeam M t s) φ := by
  induction φ generalizing s with
  | var p =>
    exact ⟨fun h w hw ↦ h w.1 hw, fun h w hw ↦ h ⟨w, hs hw⟩ hw⟩
  | bot =>
    simp only [supports_bot, Set.eq_empty_iff_forall_notMem, mem_restrictTeam_iff]
    exact ⟨fun h w hw ↦ h w.1 hw, fun h w hw ↦ h ⟨w, hs hw⟩ hw⟩
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ hs) (ih₂ hs)
  | lori _ _ ih₁ ih₂ => exact or_congr (ih₁ hs) (ih₂ hs)
  | lor _ _ ih₁ ih₂ =>
    constructor
    · rintro ⟨s₁, s₂, rfl, h₁, h₂⟩
      refine ⟨restrictTeam M t s₁, restrictTeam M t s₂, ?_,
        (ih₁ (Set.subset_union_left.trans hs)).mp h₁,
        (ih₂ (Set.subset_union_right.trans hs)).mp h₂⟩
      ext w; rfl
    · rintro ⟨r₁, r₂, heq, h₁, h₂⟩
      have hsub₁ : Subtype.val '' r₁ ⊆ upwardClosure M t := by
        rintro _ ⟨w, _, rfl⟩; exact w.2
      have hsub₂ : Subtype.val '' r₂ ⊆ upwardClosure M t := by
        rintro _ ⟨w, _, rfl⟩; exact w.2
      have hr₁ : restrictTeam M t (Subtype.val '' r₁) = r₁ := by
        ext w; rw [mem_restrictTeam_iff]; exact Subtype.val_injective.mem_set_image
      have hr₂ : restrictTeam M t (Subtype.val '' r₂) = r₂ := by
        ext w; rw [mem_restrictTeam_iff]; exact Subtype.val_injective.mem_set_image
      refine ⟨Subtype.val '' r₁, Subtype.val '' r₂, ?_,
        (ih₁ hsub₁).mpr (hr₁.symm ▸ h₁), (ih₂ hsub₂).mpr (hr₂.symm ▸ h₂)⟩
      ext w
      constructor
      · intro hws
        have hmem : (⟨w, hs hws⟩ : (generatedSubmodel M t).World) ∈ r₁ ∪ r₂ := by
          rw [← heq]; exact hws
        exact hmem.elim (fun h ↦ Or.inl ⟨⟨w, hs hws⟩, h, rfl⟩)
          (fun h ↦ Or.inr ⟨⟨w, hs hws⟩, h, rfl⟩)
      · rintro (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
        · have : v ∈ restrictTeam M t s := heq ▸ Or.inl hv
          exact this
        · have : v ∈ restrictTeam M t s := heq ▸ Or.inr hv
          exact this
  | imp _ _ ih₁ ih₂ =>
    simp only [supports_imp, upwardClosure_restrictTeam hs]
    constructor
    · intro h r hr hψ
      have hsub_s : Subtype.val '' r ⊆ upwardClosure M s := by
        rintro _ ⟨w, hw, rfl⟩; exact hr hw
      have hsub_t : Subtype.val '' r ⊆ upwardClosure M t :=
        hsub_s.trans (upwardClosure_subset_of_subset hs)
      have hreq : restrictTeam M t (Subtype.val '' r) = r := by
        ext w; rw [mem_restrictTeam_iff]; exact Subtype.val_injective.mem_set_image
      exact hreq ▸ (ih₂ hsub_t).mp (h (Subtype.val '' r) hsub_s ((ih₁ hsub_t).mpr (hreq.symm ▸ hψ)))
    · intro h s' hs' hψ
      have hsub_t : s' ⊆ upwardClosure M t := hs'.trans (upwardClosure_subset_of_subset hs)
      exact (ih₂ hsub_t).mpr (h (restrictTeam M t s') (fun w hw ↦ hs' hw) ((ih₁ hsub_t).mp hψ))

/-- Restriction property:
$M, t \models \varphi \iff M_t, t \models \varphi$. -/
theorem supports_generatedSubmodel_iff (M : KripkeModel.{u, v} P) (t : Team M) (φ : Formula P) :
    Supports M t φ ↔ Supports (generatedSubmodel M t) (restrictTeam M t t) φ :=
  supports_generatedSubmodel_of_subset (subset_upwardClosure M t) φ

/-- Support invariance under valuation-preserving $p$-morphisms (back-and-forth monotone maps):
if $f : M_1 \to M_2$ is monotone, lifts upper bounds ($f(a) \le y \implies \exists b \ge a,\;
f(b) = y$), and preserves/reflects atomic valuations, then $M_1, r \models \varphi \iff
M_2, f''r \models \varphi$. -/
theorem supports_of_pMorphism {M₁ : KripkeModel.{u, v} P} {M₂ : KripkeModel.{u, w} P}
    (f : M₁.World → M₂.World)
    (hmono : ∀ ⦃a b : M₁.World⦄, a ≤ b → f a ≤ f b)
    (hlift : ∀ (a : M₁.World) (y : M₂.World), f a ≤ y → ∃ b : M₁.World, a ≤ b ∧ f b = y)
    (hval : ∀ p a, a ∈ M₁.val p ↔ f a ∈ M₂.val p)
    (r : Team M₁) (φ : Formula P) :
    Supports M₁ r φ ↔ Supports M₂ (f '' r) φ := by
  have hup : ∀ q : Team M₁, upwardClosure M₂ (f '' q) = f '' upwardClosure M₁ q := by
    intro q; ext y
    constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, hle⟩
      obtain ⟨b, hab, rfl⟩ := hlift a y hle
      exact ⟨b, ⟨a, ha, hab⟩, rfl⟩
    · rintro ⟨b, ⟨a, ha, hab⟩, rfl⟩
      exact ⟨f a, ⟨a, ha, rfl⟩, hmono hab⟩
  induction φ generalizing r with
  | var p =>
    simp only [supports_var, Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr fun a _ ↦ hval p a
  | bot => simp [Set.image_eq_empty]
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ r) (ih₂ r)
  | lori _ _ ih₁ ih₂ => exact or_congr (ih₁ r) (ih₂ r)
  | lor _ _ ih₁ ih₂ =>
    constructor
    · rintro ⟨r₁, r₂, heq, h₁, h₂⟩
      exact ⟨f '' r₁, f '' r₂, by rw [← Set.image_union, heq], (ih₁ r₁).mp h₁, (ih₂ r₂).mp h₂⟩
    · rintro ⟨s₁, s₂, heq, h₁, h₂⟩
      refine ⟨r ∩ f ⁻¹' s₁, r ∩ f ⁻¹' s₂, ?_, ?_, ?_⟩
      · ext a
        simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · intro har
          have : f a ∈ s₁ ∪ s₂ := heq ▸ ⟨a, har, rfl⟩
          exact this.elim (fun h ↦ Or.inl ⟨har, h⟩) (fun h ↦ Or.inr ⟨har, h⟩)
        · rintro (⟨har, _⟩ | ⟨har, _⟩) <;> exact har
      · have hs₁ : f '' (r ∩ f ⁻¹' s₁) = s₁ := by
          rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (heq ▸ Set.subset_union_left)]
        exact (ih₁ _).mpr (hs₁.symm ▸ h₁)
      · have hs₂ : f '' (r ∩ f ⁻¹' s₂) = s₂ := by
          rw [Set.image_inter_preimage, Set.inter_eq_right.mpr (heq ▸ Set.subset_union_right)]
        exact (ih₂ _).mpr (hs₂.symm ▸ h₂)
  | imp _ _ ih₁ ih₂ =>
    simp only [supports_imp, hup]
    constructor
    · intro h s₂ hs₂ hψ
      have hs₂eq : f '' (upwardClosure M₁ r ∩ f ⁻¹' s₂) = s₂ := by
        rw [Set.image_inter_preimage, Set.inter_eq_right.mpr hs₂]
      exact hs₂eq ▸ (ih₂ _).mp (h _ Set.inter_subset_left ((ih₁ _).mpr (hs₂eq.symm ▸ hψ)))
    · intro h r' hr' hψ
      exact (ih₂ r').mpr (h (f '' r') (Set.image_mono hr') ((ih₁ r').mp hψ))

/-- Order-and-valuation isomorphism between two intuitionistic Kripke models preserves support. -/
theorem supports_of_iso {M₁ : KripkeModel.{u, v} P} {M₂ : KripkeModel.{u, w} P}
    (e : M₁.World ≃o M₂.World) (hval : ∀ p w, w ∈ M₁.val p ↔ e w ∈ M₂.val p)
    (t : Team M₁) (φ : Formula P) :
    Supports M₁ t φ ↔ Supports M₂ (e '' t) φ :=
  supports_of_pMorphism e (fun _ _ h ↦ e.monotone h)
    (fun a y hle ↦ ⟨e.symm y, e.map_rel_iff.mp (by simpa using hle), e.apply_symm_apply y⟩)
    hval t φ

/-- Adjoining a fresh bottom root `⊥` below `M` where all propositional atoms are false. -/
def addRoot (M : KripkeModel.{u, v} P) : KripkeModel.{u, v} P where
  World := WithBot M.World
  instPartialOrder := inferInstance
  val := fun p ↦ ⟨{w | ∃ v : M.World, w = (v : WithBot M.World) ∧ v ∈ M.val p}, by
    rintro _ y hle ⟨v, rfl, hv⟩
    cases y using WithBot.recBotCoe with
    | bot => exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe v))
    | coe u => exact ⟨u, rfl, (M.val p).upper (WithBot.coe_le_coe.mp hle) hv⟩⟩

/-- Canonical inclusion `M.World → (addRoot M).World`. -/
def addRootInl (M : KripkeModel.{u, v} P) : M.World → (addRoot M).World :=
  fun w ↦ (w : WithBot M.World)

/-- Embedding of a team `t` of `M` into `addRoot M`. -/
def liftTeamAddRoot (M : KripkeModel.{u, v} P) (t : Team M) : Team (addRoot M) :=
  addRootInl M '' t

/-- Lifting a team into `addRoot M` preserves and reflects support of all formulas. -/
theorem supports_addRoot_liftTeam_iff (M : KripkeModel.{u, v} P) (t : Team M) (φ : Formula P) :
    Supports (addRoot M) (liftTeamAddRoot M t) φ ↔ Supports M t φ :=
  (supports_of_pMorphism (addRootInl M)
    (fun _ _ h ↦ WithBot.coe_le_coe.mpr h)
    (fun a y hle ↦ by
      cases y using WithBot.recBotCoe with
      | bot => exact absurd hle (not_le_of_gt (WithBot.bot_lt_coe a))
      | coe b => exact ⟨b, WithBot.coe_le_coe.mp hle, rfl⟩)
    (fun p a ↦ ⟨fun ha ↦ ⟨a, rfl, ha⟩,
      fun ⟨v, hveq, hv⟩ ↦ (WithBot.coe_injective hveq) ▸ hv⟩)
    t φ).symm

/-- Single world property:
if $M, t \not\models \varphi$ for some Kripke model `M` and team `t`, then there is a Kripke
model `M'` and a single world `w` such that $M', w \not\models \varphi$. -/
theorem exists_not_truth_of_not_supports {M : KripkeModel.{u, v} P} {t : Team M} {φ : Formula P}
    (h : ¬ Supports M t φ) :
    ∃ (M' : KripkeModel.{u, v} P) (w : M'.World), ¬ Truth M' w φ := by
  let r : (addRoot M).World := (⊥ : WithBot M.World)
  refine ⟨addRoot M, r, fun hroot ↦ h ?_⟩
  rw [← supports_addRoot_liftTeam_iff]
  exact hroot.extend fun x _ ↦ ⟨r, rfl, (bot_le : (⊥ : WithBot M.World) ≤ x)⟩

/-! ### Expressing Dependencies in $\mathsf{InqI}$ (Section 3.4) -/

/-- $M, t \models {?p} \to {?q}$ iff for all $w, w' \in R[t]$,
$T(w, p) \overset{*}{=} T(w', p) \implies T(w, q) \overset{*}{=} T(w', q)$. -/
theorem supports_depAtom_singleton_iff (M : KripkeModel.{u, v} P) (t : Team M) (p q : P) :
    Supports M t (.imp (Formula.polar (.var p)) (Formula.polar (.var q))) ↔
      ∀ w ∈ upwardClosure M t, ∀ w' ∈ upwardClosure M t,
        TruthValueDefEq M w w' (.var p) → TruthValueDefEq M w w' (.var q) := by
  rw [supports_imp]
  constructor
  · intro h w hw w' hw' hp
    have hpair : Supports M {w, w'} (Formula.polar (.var p)) := by
      rw [supports_polar_iff_truthValueDefEq M {w, w'} (Formula.isStandard_var p)]
      intro u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · obtain ⟨b, hbw, _⟩ := hp; exact ⟨b, hbw, hbw⟩
      · exact hp
      · obtain ⟨b, hbw, hbw'⟩ := hp; exact ⟨b, hbw', hbw⟩
      · obtain ⟨b, _, hbw'⟩ := hp; exact ⟨b, hbw', hbw'⟩
    have hq := h {w, w'} (Set.pair_subset hw hw') hpair
    exact (supports_polar_iff_truthValueDefEq M {w, w'} (Formula.isStandard_var q)).mp hq w
      (Or.inl rfl) w' (Or.inr rfl)
  · intro h s hst hs
    rw [supports_polar_iff_truthValueDefEq M s (Formula.isStandard_var p)] at hs
    rw [supports_polar_iff_truthValueDefEq M s (Formula.isStandard_var q)]
    exact fun w hw w' hw' ↦ h w (hst hw) w' (hst hw') (hs w hw w' hw')

/-- $M, t \models {?p} \to {?q}$ iff there exists $f : \mathrm{Bool} \to \mathrm{Bool}$ such that
for all $w \in R[t]$, whenever $T(w, p) = \mathrm{some}\, b$, we have
$T(w, q) = \mathrm{some}\, (f\, b)$. -/
theorem supports_depAtom_singleton_iff_exists_fun (M : KripkeModel.{u, v} P) (t : Team M)
    (p q : P) :
    Supports M t (.imp (Formula.polar (.var p)) (Formula.polar (.var q))) ↔
      ∃ f : Bool → Bool, ∀ w ∈ upwardClosure M t, ∀ b : Bool,
        truthValue M w (.var p) = some b → truthValue M w (.var q) = some (f b) := by
  classical
  rw [supports_depAtom_singleton_iff]
  constructor
  · intro h
    let f : Bool → Bool := fun b ↦
      if hb : ∃ w ∈ upwardClosure M t, truthValue M w (.var p) = some b then
        (truthValue M hb.choose (.var q)).getD false
      else false
    refine ⟨f, fun w hw b hwp ↦ ?_⟩
    have hex : ∃ u ∈ upwardClosure M t, truthValue M u (.var p) = some b := ⟨w, hw, hwp⟩
    have hq := h w hw hex.choose hex.choose_spec.1 ⟨b, hwp, hex.choose_spec.2⟩
    obtain ⟨bq, hbwq, hbchoose⟩ := hq
    simp only [f, hex, ↓reduceDIte, hbchoose, Option.getD_some]
    exact hbwq
  · rintro ⟨f, hf⟩ w hw w' hw' ⟨b, hbp, hbp'⟩
    exact ⟨f b, hf w hw b hbp, hf w' hw' b hbp'⟩

/-- General $n$-ary dependence characterization:
for standard formulas $\alpha_1, \dots, \alpha_n, \beta \in \mathcal{L}_!$, the following are
equivalent:
1. $M, t \models {?\alpha_1} \land \dots \land {?\alpha_n} \to {?\beta}$;
2. $\forall w, w' \in R[t],\; (\forall i,\; T(w, \alpha_i) \overset{*}{=} T(w', \alpha_i))
   \implies T(w, \beta) \overset{*}{=} T(w', \beta)$;
3. $\exists f : (\mathrm{Fin}\, n \to \mathrm{Bool}) \to \mathrm{Bool},\; \forall w \in R[t],\;
   \forall \vec{b},\; (\forall i,\; T(w, \alpha_i) = \mathrm{some}\, b_i) \implies
   T(w, \beta) = \mathrm{some}\, (f\, \vec{b})$. -/
theorem supports_depFormula_tfae (M : KripkeModel.{u, v} P) (t : Team M)
    {n : ℕ} (α : Fin n → Formula P) (β : Formula P)
    (hα : ∀ i, (α i).IsStandard) (hβ : β.IsStandard) :
    [Supports M t (Formula.depFormula (List.ofFn α) β),
     ∀ w ∈ upwardClosure M t, ∀ w' ∈ upwardClosure M t,
       (∀ i : Fin n, TruthValueDefEq M w w' (α i)) → TruthValueDefEq M w w' β,
     ∃ f : (Fin n → Bool) → Bool, ∀ w ∈ upwardClosure M t, ∀ b : Fin n → Bool,
       (∀ i : Fin n, truthValue M w (α i) = some (b i)) →
         truthValue M w β = some (f b)].TFAE := by
  classical
  have hmem : ∀ s : Team M,
      Supports M s (Formula.bigAnd ((List.ofFn α).map Formula.polar)) ↔
        ∀ i : Fin n, Supports M s (α i).polar := fun s ↦ by
    rw [supports_bigAnd_iff]
    constructor
    · intro h i
      exact h (α i).polar (List.mem_map.mpr ⟨α i, List.mem_ofFn.mpr ⟨i, rfl⟩, rfl⟩)
    · intro h φ hφ
      rcases List.mem_map.mp hφ with ⟨θ, hθ, rfl⟩
      rcases List.mem_ofFn.mp hθ with ⟨i, rfl⟩
      exact h i
  tfae_have 1 → 2 := by
    intro h w hw w' hw' hagree
    rw [Formula.depFormula_def, supports_imp] at h
    have hpair : Supports M {w, w'} (Formula.bigAnd ((List.ofFn α).map Formula.polar)) := by
      rw [hmem]
      intro i
      rw [supports_polar_iff_truthValueDefEq M {w, w'} (hα i)]
      intro u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · obtain ⟨b, hbw, _⟩ := hagree i; exact ⟨b, hbw, hbw⟩
      · exact hagree i
      · obtain ⟨b, hbw, hbw'⟩ := hagree i; exact ⟨b, hbw', hbw⟩
      · obtain ⟨b, _, hbw'⟩ := hagree i; exact ⟨b, hbw', hbw'⟩
    have hq := h {w, w'} (Set.pair_subset hw hw') hpair
    exact (supports_polar_iff_truthValueDefEq M {w, w'} hβ).mp hq w (Or.inl rfl) w' (Or.inr rfl)
  tfae_have 2 → 3 := by
    intro h
    let f : (Fin n → Bool) → Bool := fun b ↦
      if hb : ∃ w ∈ upwardClosure M t, ∀ i, truthValue M w (α i) = some (b i) then
        (truthValue M hb.choose β).getD false
      else false
    refine ⟨f, fun w hw b hwb ↦ ?_⟩
    have hex : ∃ u ∈ upwardClosure M t, ∀ i, truthValue M u (α i) = some (b i) := ⟨w, hw, hwb⟩
    have hq := h w hw hex.choose hex.choose_spec.1 fun i ↦ ⟨b i, hwb i, hex.choose_spec.2 i⟩
    obtain ⟨bq, hbwq, hbchoose⟩ := hq
    simp only [f, hex, ↓reduceDIte, hbchoose, Option.getD_some]
    exact hbwq
  tfae_have 3 → 1 := by
    rintro ⟨f, hf⟩
    rw [Formula.depFormula_def, supports_imp]
    intro s hst hs
    rw [hmem] at hs
    rw [supports_polar_iff_truthValueDefEq M s hβ]
    intro w hw w' hw'
    have hdef : ∀ i : Fin n, ∃ b : Bool,
        truthValue M w (α i) = some b ∧ truthValue M w' (α i) = some b := fun i ↦
      (supports_polar_iff_truthValueDefEq M s (hα i)).mp (hs i) w hw w' hw'
    let b : Fin n → Bool := fun i ↦ (hdef i).choose
    exact ⟨f b, hf w (hst hw) b fun i ↦ (hdef i).choose_spec.1,
      hf w' (hst hw') b fun i ↦ (hdef i).choose_spec.2⟩
  tfae_finish

/-- In the 3-world fork model (`Order.ForkPoset`), with $p$ true at both `left` and `right` and $q$
true only at `left`, the dependency ${?p} \to {?q}$ fails at the singleton team
$\{\mathrm{root}\}$. -/
theorem singleton_dependency_failure_witness {p q : P} (hpq : p ≠ q) :
    ∃ (M : KripkeModel.{u, 0} P) (w : M.World),
      ¬ Truth M w (.imp (Formula.polar (.var p)) (Formula.polar (.var q))) := by
  classical
  let M : KripkeModel.{u, 0} P := {
    World := Order.ForkPoset
    instPartialOrder := inferInstance
    val := fun r ↦
      if r = p then ⟨{x | x = Order.ForkPoset.left ∨ x = Order.ForkPoset.right}, by
        rintro x y hxy (rfl | rfl)
        · left
          cases y using WithBot.recBotCoe with
          | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
          | coe a =>
            rcases a with ⟨b, ⟨⟩⟩
            cases b
            · rfl
            · exact absurd hxy Order.ForkPoset.not_left_le_right
        · right
          cases y using WithBot.recBotCoe with
          | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
          | coe a =>
            rcases a with ⟨b, ⟨⟩⟩
            cases b
            · exact absurd hxy Order.ForkPoset.not_right_le_left
            · rfl⟩
      else if r = q then ⟨{x | x = Order.ForkPoset.left}, by
        rintro x y hxy rfl
        cases y using WithBot.recBotCoe with
        | bot => exact absurd hxy (not_le_of_gt (WithBot.bot_lt_coe _))
        | coe a =>
          rcases a with ⟨b, ⟨⟩⟩
          cases b
          · rfl
          · exact absurd hxy Order.ForkPoset.not_left_le_right⟩
      else ⊤
  }
  refine ⟨M, Order.ForkPoset.root, fun h ↦ ?_⟩
  rw [truth_iff, supports_depAtom_singleton_iff] at h
  have hleft_mem : Order.ForkPoset.left ∈ upwardClosure M {Order.ForkPoset.root} :=
    ⟨Order.ForkPoset.root, rfl, Order.ForkPoset.root_le _⟩
  have hright_mem : Order.ForkPoset.right ∈ upwardClosure M {Order.ForkPoset.root} :=
    ⟨Order.ForkPoset.root, rfl, Order.ForkPoset.root_le _⟩
  have hp_left : Truth M Order.ForkPoset.left (.var p) := by
    rw [truth_standard_var]
    change Order.ForkPoset.left ∈ M.val p
    simp only [M, ↓reduceIte]
    exact Or.inl rfl
  have hp_right : Truth M Order.ForkPoset.right (.var p) := by
    rw [truth_standard_var]
    change Order.ForkPoset.right ∈ M.val p
    simp only [M, ↓reduceIte]
    exact Or.inr rfl
  have hq_left : Truth M Order.ForkPoset.left (.var q) := by
    rw [truth_standard_var]; change Order.ForkPoset.left ∈ M.val q; simp [M, hpq.symm]
  have hq_right_neg : Truth M Order.ForkPoset.right (Formula.var q).neg := by
    rw [truth_iff, supports_neg]
    intro s hs hqs
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x hxs
    obtain ⟨_, hr, hrx⟩ := hs hxs
    rw [Set.mem_singleton_iff] at hr; subst hr
    have hxq : x ∈ M.val q := hqs x hxs
    have hxeq : x = Order.ForkPoset.left := by simpa [M, hpq.symm] using hxq
    subst hxeq
    exact Order.ForkPoset.not_right_le_left hrx
  obtain ⟨b, hbl, hbr⟩ := h Order.ForkPoset.left hleft_mem Order.ForkPoset.right hright_mem
    ⟨true, truthValue_eq_some_true.mpr hp_left, truthValue_eq_some_true.mpr hp_right⟩
  have hb1 : b = true := Option.some.inj (hbl.symm.trans (truthValue_eq_some_true.mpr hq_left))
  have hb2 : b = false :=
    Option.some.inj (hbr.symm.trans (truthValue_eq_some_false.mpr hq_right_neg))
  exact Bool.false_ne_true (hb2.symm.trans hb1)

/-! ### Alternative Setup 1: Restricting to Upward-Closed Teams (Section 3.5.2) -/

/-- Support semantics $M, u \models' \varphi$ restricted to upward-closed teams
`u : UpperSet M.World`, where extensions are plain inclusions $u' \subseteq u$. -/
def UpSetSupports (M : KripkeModel.{u, v} P) (u : UpperSet M.World) : Formula P → Prop
  | .var p => ∀ w ∈ u, w ∈ M.val p
  | .bot => (u : Set M.World) = ∅
  | .and φ ψ => UpSetSupports M u φ ∧ UpSetSupports M u ψ
  | .lor φ ψ => ∃ u₁ u₂ : UpperSet M.World,
      (u : Set M.World) = (u₁ : Set M.World) ∪ (u₂ : Set M.World) ∧
      UpSetSupports M u₁ φ ∧ UpSetSupports M u₂ ψ
  | .imp φ ψ => ∀ u' : UpperSet M.World, (u' : Set M.World) ⊆ (u : Set M.World) →
      UpSetSupports M u' φ → UpSetSupports M u' ψ
  | .lori φ ψ => UpSetSupports M u φ ∨ UpSetSupports M u ψ

@[simp, grind =] lemma upSetSupports_var (M : KripkeModel.{u, v} P) (u : UpperSet M.World)
    (p : P) : UpSetSupports M u (.var p) ↔ ∀ w ∈ u, w ∈ M.val p := Iff.rfl
@[simp, grind =] lemma upSetSupports_bot (M : KripkeModel.{u, v} P) (u : UpperSet M.World) :
    UpSetSupports M u .bot ↔ (u : Set M.World) = ∅ := Iff.rfl
@[simp, grind =] lemma upSetSupports_and (M : KripkeModel.{u, v} P) (u : UpperSet M.World)
    (φ ψ : Formula P) :
    UpSetSupports M u (.and φ ψ) ↔ UpSetSupports M u φ ∧ UpSetSupports M u ψ := Iff.rfl
@[simp, grind =] lemma upSetSupports_lor (M : KripkeModel.{u, v} P) (u : UpperSet M.World)
    (φ ψ : Formula P) :
    UpSetSupports M u (.lor φ ψ) ↔ ∃ u₁ u₂ : UpperSet M.World,
      (u : Set M.World) = (u₁ : Set M.World) ∪ (u₂ : Set M.World) ∧
      UpSetSupports M u₁ φ ∧ UpSetSupports M u₂ ψ := Iff.rfl
@[simp, grind =] lemma upSetSupports_imp (M : KripkeModel.{u, v} P) (u : UpperSet M.World)
    (φ ψ : Formula P) :
    UpSetSupports M u (.imp φ ψ) ↔
      ∀ u' : UpperSet M.World, (u' : Set M.World) ⊆ (u : Set M.World) →
        UpSetSupports M u' φ → UpSetSupports M u' ψ := Iff.rfl
@[simp, grind =] lemma upSetSupports_lori (M : KripkeModel.{u, v} P) (u : UpperSet M.World)
    (φ ψ : Formula P) :
    UpSetSupports M u (.lori φ ψ) ↔ UpSetSupports M u φ ∨ UpSetSupports M u ψ := Iff.rfl

/-- For every upward-closed team `u : UpperSet M.World`,
$M, u \models' \varphi \iff M, u \models \varphi$. -/
theorem upSetSupports_iff_supports (M : KripkeModel.{u, v} P) (u : UpperSet M.World)
    (φ : Formula P) :
    UpSetSupports M u φ ↔ Supports M (u : Set M.World) φ := by
  induction φ generalizing u with
  | var _ | bot => rfl
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ u) (ih₂ u)
  | lori _ _ ih₁ ih₂ => exact or_congr (ih₁ u) (ih₂ u)
  | lor ψ χ ih₁ ih₂ =>
    constructor
    · rintro ⟨u₁, u₂, heq, h₁, h₂⟩
      exact ⟨u₁, u₂, heq, (ih₁ u₁).mp h₁, (ih₂ u₂).mp h₂⟩
    · rintro ⟨t₁, t₂, heq, h₁, h₂⟩
      let u₁ : UpperSet M.World := ⟨upwardClosure M t₁, isUpperSet_upwardClosure M t₁⟩
      let u₂ : UpperSet M.World := ⟨upwardClosure M t₂, isUpperSet_upwardClosure M t₂⟩
      refine ⟨u₁, u₂, ?_, (ih₁ u₁).mpr ((supports_upwardClosure_iff M t₁ ψ).mp h₁),
        (ih₂ u₂).mpr ((supports_upwardClosure_iff M t₂ χ).mp h₂)⟩
      calc (u : Set M.World) = upwardClosure M (u : Set M.World) :=
              (upwardClosure_eq_of_isUpperSet u.upper).symm
        _ = upwardClosure M (t₁ ∪ t₂) := by rw [heq]
        _ = upwardClosure M t₁ ∪ upwardClosure M t₂ := upwardClosure_union M t₁ t₂
  | imp ψ χ ih₁ ih₂ =>
    simp only [upSetSupports_imp, supports_imp, upwardClosure_eq_of_isUpperSet u.upper]
    constructor
    · intro h t' ht' hψ
      let u' : UpperSet M.World := ⟨upwardClosure M t', isUpperSet_upwardClosure M t'⟩
      have hu'sub : (u' : Set M.World) ⊆ (u : Set M.World) :=
        (upwardClosure_mono ht').trans (upwardClosure_eq_of_isUpperSet u.upper).subset
      exact (supports_upwardClosure_iff M t' χ).mpr
        ((ih₂ u').mp (h u' hu'sub ((ih₁ u').mpr ((supports_upwardClosure_iff M t' ψ).mp hψ))))
    · intro h u' hu' hψ
      exact (ih₂ u').mpr (h u' hu' ((ih₁ u').mp hψ))

/-- $M, t \models \varphi \iff M, R[t] \models' \varphi$. -/
theorem supports_iff_upSetSupports_upwardClosure (M : KripkeModel.{u, v} P) (t : Team M)
    (φ : Formula P) :
    Supports M t φ ↔
      UpSetSupports M ⟨upwardClosure M t, isUpperSet_upwardClosure M t⟩ φ := by
  let u : UpperSet M.World := ⟨upwardClosure M t, isUpperSet_upwardClosure M t⟩
  exact (supports_upwardClosure_iff M t φ).trans (upSetSupports_iff_supports M u φ).symm

/-! ### Alternative Setup 2: Teams as Sets of Rooted Kripke Models (Section 3.5.1) -/

/-- A rooted intuitionistic Kripke model $(M, r)$ where `r` is the root (minimum element) of `M`. -/
structure RootedKripkeModel (P : Type u) extends KripkeModel.{u, v} P where
  /-- Designated root world $r$ of the model. -/
  root : World
  /-- Every world refines the root: $r \le w$ for all $w \in W$. -/
  root_le : ∀ w : World, root ≤ w

/-- The rooted submodel $M_w$ generated by a single world `w` in `M`. -/
def KripkeModel.generatedAt (M : KripkeModel.{u, v} P) (w : M.World) :
    RootedKripkeModel.{u, v} P where
  World := {v : M.World // w ≤ v}
  instPartialOrder := inferInstance
  val := fun p ↦ ⟨{v | v.1 ∈ M.val p}, fun _ _ hle hmem ↦ (M.val p).upper hle hmem⟩
  root := ⟨w, le_rfl⟩
  root_le := fun v ↦ v.2

/-- A rooted model `N'` is a generated submodel of `N` if `N'` is isomorphic to `N.generatedAt w`
for some world `w` of `N`. -/
def IsGeneratedSubmodel (N N' : RootedKripkeModel.{u, v} P) : Prop :=
  ∃ (w : N.World) (e : N'.World ≃o {v : N.World // w ≤ v}),
    e N'.root = ⟨w, le_rfl⟩ ∧ ∀ p u, u ∈ N'.val p ↔ (e u).1 ∈ N.val p

/-- Support semantics for a set `T` of rooted Kripke models:
an extension `T'` of `T` is a set of rooted models each of which is a generated submodel of some
model in `T`. -/
def RootedTeamSupports (T : Set (RootedKripkeModel.{u, v} P)) : Formula P → Prop
  | .var p => ∀ N ∈ T, N.root ∈ N.val p
  | .bot => T = ∅
  | .and φ ψ => RootedTeamSupports T φ ∧ RootedTeamSupports T ψ
  | .lor φ ψ => ∃ T₁ T₂, T = T₁ ∪ T₂ ∧ RootedTeamSupports T₁ φ ∧ RootedTeamSupports T₂ ψ
  | .imp φ ψ => ∀ T', (∀ N' ∈ T', ∃ N ∈ T, IsGeneratedSubmodel N N') →
      RootedTeamSupports T' φ → RootedTeamSupports T' ψ
  | .lori φ ψ => RootedTeamSupports T φ ∨ RootedTeamSupports T ψ

@[simp, grind =] lemma rootedTeamSupports_var (T : Set (RootedKripkeModel.{u, v} P)) (p : P) :
    RootedTeamSupports T (.var p) ↔ ∀ N ∈ T, N.root ∈ N.val p := Iff.rfl
@[simp, grind =] lemma rootedTeamSupports_bot (T : Set (RootedKripkeModel.{u, v} P)) :
    RootedTeamSupports T .bot ↔ T = ∅ := Iff.rfl
@[simp, grind =] lemma rootedTeamSupports_and (T : Set (RootedKripkeModel.{u, v} P))
    (φ ψ : Formula P) :
    RootedTeamSupports T (.and φ ψ) ↔ RootedTeamSupports T φ ∧ RootedTeamSupports T ψ := Iff.rfl
@[simp, grind =] lemma rootedTeamSupports_lor (T : Set (RootedKripkeModel.{u, v} P))
    (φ ψ : Formula P) :
    RootedTeamSupports T (.lor φ ψ) ↔
      ∃ T₁ T₂, T = T₁ ∪ T₂ ∧ RootedTeamSupports T₁ φ ∧ RootedTeamSupports T₂ ψ := Iff.rfl
@[simp, grind =] lemma rootedTeamSupports_imp (T : Set (RootedKripkeModel.{u, v} P))
    (φ ψ : Formula P) :
    RootedTeamSupports T (.imp φ ψ) ↔
      ∀ T', (∀ N' ∈ T', ∃ N ∈ T, IsGeneratedSubmodel N N') →
        RootedTeamSupports T' φ → RootedTeamSupports T' ψ := Iff.rfl
@[simp, grind =] lemma rootedTeamSupports_lori (T : Set (RootedKripkeModel.{u, v} P))
    (φ ψ : Formula P) :
    RootedTeamSupports T (.lori φ ψ) ↔ RootedTeamSupports T φ ∨ RootedTeamSupports T ψ := Iff.rfl

/-- Disjoint union Kripke model $M_T = \biguplus_{N \in T} N$ of a family of rooted models. -/
def disjointUnionRooted (T : Set (RootedKripkeModel.{u, v} P)) :
    KripkeModel.{u, max u (v + 1)} P where
  World := Σ N : T, N.1.World
  instPartialOrder := inferInstance
  val := fun p ↦ ⟨{x | x.2 ∈ x.1.1.val p}, by
    rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle ha
    cases hle with
    | fiber _ _ _ hle' => exact (a₁.1.val p).upper hle' ha⟩

/-- The root team $t_T = \{\mathrm{root}(N) \mid N \in T\}$ inside `disjointUnionRooted T`. -/
def rootTeam (T : Set (RootedKripkeModel.{u, v} P)) : Team (disjointUnionRooted T) :=
  {x | x.2 = x.1.1.root}

private lemma supports_disjointUnionRooted_subset {A B : Set (RootedKripkeModel.{u, v} P)}
    (hAB : A ⊆ B) (θ : Formula P) :
    Supports (disjointUnionRooted A) (rootTeam A) θ ↔
      Supports (disjointUnionRooted B)
        {x : (disjointUnionRooted B).World | x.1.1 ∈ A ∧ x.2 = x.1.1.root} θ := by
  let f : (disjointUnionRooted A).World → (disjointUnionRooted B).World :=
    fun x ↦ ⟨⟨x.1.1, hAB x.1.2⟩, x.2⟩
  have himg : f '' rootTeam A = {x | x.1.1 ∈ A ∧ x.2 = x.1.1.root} := by
    ext ⟨⟨N, hNB⟩, w⟩
    constructor
    · rintro ⟨⟨⟨N', hN'A⟩, w'⟩, hw', heq⟩
      cases heq; exact ⟨hN'A, hw'⟩
    · rintro ⟨hNA, hw⟩
      exact ⟨⟨⟨N, hNA⟩, w⟩, hw, rfl⟩
  rw [← himg]
  refine supports_of_pMorphism f ?_ ?_ (fun _ _ ↦ Iff.rfl) (rootTeam A) θ
  · rintro ⟨⟨N₁, h₁⟩, w₁⟩ ⟨⟨N₂, h₂⟩, w₂⟩ hle
    cases hle with
    | fiber _ _ _ hle' => exact Sigma.LE.fiber _ _ _ hle'
  · rintro ⟨⟨N₁, h₁⟩, w₁⟩ ⟨⟨N₂, h₂⟩, w₂⟩ hle
    cases hle with
    | fiber _ _ _ hle' => exact ⟨⟨⟨N₁, h₁⟩, _⟩, Sigma.LE.fiber _ _ _ hle', rfl⟩

/-- For any set `T` of rooted Kripke models, $T \models \varphi \iff M_T, t_T \models \varphi$. -/
theorem rootedTeamSupports_iff_disjointUnion (T : Set (RootedKripkeModel.{u, v} P))
    (φ : Formula P) :
    RootedTeamSupports T φ ↔ Supports (disjointUnionRooted T) (rootTeam T) φ := by
  induction φ generalizing T with
  | var p =>
    constructor
    · rintro h ⟨⟨N, hNT⟩, w⟩ hw
      change w = N.root at hw; subst hw; exact h N hNT
    · intro h N hNT; exact h ⟨⟨N, hNT⟩, N.root⟩ rfl
  | bot =>
    constructor
    · rintro rfl; ext ⟨⟨_, hN⟩, _⟩; exact hN.elim
    · intro h
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro N hNT
      have hmem : (⟨⟨N, hNT⟩, N.root⟩ : (disjointUnionRooted T).World) ∈ rootTeam T := rfl
      rw [h] at hmem; exact hmem
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ T) (ih₂ T)
  | lori _ _ ih₁ ih₂ => exact or_congr (ih₁ T) (ih₂ T)
  | lor ψ χ ih₁ ih₂ =>
    constructor
    · rintro ⟨T₁, T₂, rfl, h₁, h₂⟩
      refine ⟨{x | x.1.1 ∈ T₁ ∧ x.2 = x.1.1.root}, {x | x.1.1 ∈ T₂ ∧ x.2 = x.1.1.root}, ?_,
        (supports_disjointUnionRooted_subset Set.subset_union_left ψ).mp ((ih₁ T₁).mp h₁),
        (supports_disjointUnionRooted_subset Set.subset_union_right χ).mp ((ih₂ T₂).mp h₂)⟩
      ext ⟨⟨N, hN⟩, w⟩
      exact ⟨fun hw ↦ hN.elim (fun h ↦ Or.inl ⟨h, hw⟩) (fun h ↦ Or.inr ⟨h, hw⟩),
        fun h ↦ h.elim And.right And.right⟩
    · rintro ⟨t₁, t₂, heq, h₁, h₂⟩
      let T₁ : Set (RootedKripkeModel.{u, v} P) :=
        {N | ∃ hN : N ∈ T, (⟨⟨N, hN⟩, N.root⟩ : (disjointUnionRooted T).World) ∈ t₁}
      let T₂ : Set (RootedKripkeModel.{u, v} P) :=
        {N | ∃ hN : N ∈ T, (⟨⟨N, hN⟩, N.root⟩ : (disjointUnionRooted T).World) ∈ t₂}
      have hT₁sub : T₁ ⊆ T := fun _ h ↦ h.1
      have hT₂sub : T₂ ⊆ T := fun _ h ↦ h.1
      have ht₁eq : t₁ = {x : (disjointUnionRooted T).World | x.1.1 ∈ T₁ ∧ x.2 = x.1.1.root} := by
        ext ⟨⟨N, hN⟩, w⟩
        constructor
        · intro hx
          have hroot : (⟨⟨N, hN⟩, w⟩ : (disjointUnionRooted T).World) ∈ rootTeam T :=
            heq ▸ Or.inl hx
          change w = N.root at hroot; subst hroot; exact ⟨⟨hN, hx⟩, rfl⟩
        · rintro ⟨⟨_, hx⟩, hw⟩
          change w = N.root at hw; subst hw; exact hx
      have ht₂eq : t₂ = {x : (disjointUnionRooted T).World | x.1.1 ∈ T₂ ∧ x.2 = x.1.1.root} := by
        ext ⟨⟨N, hN⟩, w⟩
        constructor
        · intro hx
          have hroot : (⟨⟨N, hN⟩, w⟩ : (disjointUnionRooted T).World) ∈ rootTeam T :=
            heq ▸ Or.inr hx
          change w = N.root at hroot; subst hroot; exact ⟨⟨hN, hx⟩, rfl⟩
        · rintro ⟨⟨_, hx⟩, hw⟩
          change w = N.root at hw; subst hw; exact hx
      refine ⟨T₁, T₂, ?_,
        (ih₁ T₁).mpr ((supports_disjointUnionRooted_subset hT₁sub ψ).mpr (ht₁eq ▸ h₁)),
        (ih₂ T₂).mpr ((supports_disjointUnionRooted_subset hT₂sub χ).mpr (ht₂eq ▸ h₂))⟩
      ext N
      constructor
      · intro hNT
        have hmem : (⟨⟨N, hNT⟩, N.root⟩ : (disjointUnionRooted T).World) ∈ t₁ ∪ t₂ :=
          heq ▸ (rfl : (⟨⟨N, hNT⟩, N.root⟩ : (disjointUnionRooted T).World) ∈ rootTeam T)
        exact hmem.elim (fun h ↦ Or.inl ⟨hNT, h⟩) (fun h ↦ Or.inr ⟨hNT, h⟩)
      · rintro (⟨hNT, _⟩ | ⟨hNT, _⟩) <;> exact hNT
  | imp ψ χ ih₁ ih₂ =>
    constructor
    · intro h s _ hψ
      let Ts : Set (RootedKripkeModel.{u, v} P) :=
        {N' | ∃ x ∈ s, N' = x.1.1.toKripkeModel.generatedAt x.2}
      have hTs_ext : ∀ N' ∈ Ts, ∃ N ∈ T, IsGeneratedSubmodel N N' := by
        rintro _ ⟨⟨⟨N, hNT⟩, w⟩, _, rfl⟩
        exact ⟨N, hNT, w, OrderIso.refl _, rfl, fun _ _ ↦ Iff.rfl⟩
      let Mmid : KripkeModel.{u, max u (v + 1)} P := {
        World := Σ x : s, {u : x.1.1.1.World // x.1.2 ≤ u}
        instPartialOrder := inferInstance
        val := fun p ↦ ⟨{a | a.2.1 ∈ a.1.1.1.1.val p}, by
          rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle ha
          cases hle with
          | fiber _ _ _ hle' => exact (a₁.1.1.1.val p).upper hle' ha⟩
      }
      let rmid : Team Mmid := {a | a.2.1 = a.1.1.2}
      let f₁ : Mmid.World → (disjointUnionRooted T).World := fun a ↦ ⟨a.1.1.1, a.2.1⟩
      have hf₁_img : f₁ '' rmid = s := by
        ext x
        constructor
        · rintro ⟨⟨⟨x', hx'⟩, ⟨u, _⟩⟩, hu, rfl⟩
          change u = x'.2 at hu
          have hxeq : (⟨x'.1, u⟩ : (disjointUnionRooted T).World) = x' :=
            Sigma.ext rfl (heq_of_eq hu)
          change (⟨x'.1, u⟩ : (disjointUnionRooted T).World) ∈ s
          rw [hxeq]; exact hx'
        · intro hx; exact ⟨⟨⟨x, hx⟩, ⟨x.2, le_rfl⟩⟩, rfl, rfl⟩
      have hf₁ : ∀ θ, Supports Mmid rmid θ ↔ Supports (disjointUnionRooted T) s θ := fun θ ↦ by
        rw [← hf₁_img]
        refine supports_of_pMorphism f₁ ?_ ?_ (fun _ _ ↦ Iff.rfl) rmid θ
        · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
          cases hle with
          | fiber _ _ _ hle' => exact Sigma.LE.fiber _ _ _ hle'
        · rintro ⟨⟨⟨N, w⟩, hNw⟩, ⟨u, hwu⟩⟩ ⟨N', v⟩ hle
          cases hle with
          | fiber _ _ v' huv =>
            exact ⟨⟨⟨⟨N, w⟩, hNw⟩, ⟨v', hwu.trans huv⟩⟩, Sigma.LE.fiber _ _ _ huv, rfl⟩
      let f₂ : Mmid.World → (disjointUnionRooted Ts).World := fun a ↦
        ⟨⟨a.1.1.1.1.toKripkeModel.generatedAt a.1.1.2, ⟨a.1.1, a.1.2, rfl⟩⟩, a.2⟩
      have hf₂_img : f₂ '' rmid = rootTeam Ts := by
        ext ⟨⟨N', hN'⟩, u⟩
        constructor
        · rintro ⟨⟨⟨x, hx⟩, ⟨v, hxv⟩⟩, hv, heq⟩
          cases heq; exact Subtype.ext hv
        · intro hu; change u = N'.root at hu
          rcases hN' with ⟨x, hx, rfl⟩; subst hu
          exact ⟨⟨⟨x, hx⟩, ⟨x.2, le_rfl⟩⟩, rfl, rfl⟩
      have hf₂ : ∀ θ, Supports Mmid rmid θ ↔ Supports (disjointUnionRooted Ts) (rootTeam Ts) θ :=
        fun θ ↦ by
          rw [← hf₂_img]
          refine supports_of_pMorphism f₂ ?_ ?_ (fun _ _ ↦ Iff.rfl) rmid θ
          · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
            cases hle with
            | fiber _ _ _ hle' => exact Sigma.LE.fiber _ _ _ hle'
          · rintro ⟨⟨⟨N, w⟩, hNw⟩, ⟨u, hwu⟩⟩ ⟨⟨N', hN'⟩, v⟩ hle
            cases hle with
            | fiber _ _ v' huv => exact ⟨⟨⟨⟨N, w⟩, hNw⟩, v'⟩, Sigma.LE.fiber _ _ _ huv, rfl⟩
      exact (hf₁ χ).mp ((hf₂ χ).mpr ((ih₂ Ts).mp (h Ts hTs_ext
        ((ih₁ Ts).mpr ((hf₂ ψ).mp ((hf₁ ψ).mpr hψ))))))
    · intro h T' hT' hψ
      classical
      let s : Team (disjointUnionRooted T) :=
        {x | ∃ N' ∈ T', ∃ (e : N'.World ≃o {v : x.1.1.World // x.2 ≤ v}),
          e N'.root = ⟨x.2, le_rfl⟩ ∧ ∀ p u, u ∈ N'.val p ↔ (e u).1 ∈ x.1.1.val p}
      have hs_up : s ⊆ upwardClosure (disjointUnionRooted T) (rootTeam T) := by
        rintro ⟨⟨N, hNT⟩, w⟩ _
        exact ⟨⟨⟨N, hNT⟩, N.root⟩, rfl, Sigma.LE.fiber _ _ _ (N.root_le w)⟩
      let PairType := {p : T' × (disjointUnionRooted T).World //
        ∃ e : p.1.1.World ≃o {v : p.2.1.1.World // p.2.2 ≤ v},
          e p.1.1.root = ⟨p.2.2, le_rfl⟩ ∧
          ∀ q u, u ∈ p.1.1.val q ↔ (e u).1 ∈ p.2.1.1.val q}
      let Mmid : KripkeModel.{u, max u (v + 1)} P := {
        World := Σ pair : PairType, pair.1.1.1.World
        instPartialOrder := inferInstance
        val := fun p ↦ ⟨{a | a.2 ∈ a.1.1.1.1.val p}, by
          rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle ha
          cases hle with
          | fiber _ _ _ hle' => exact (a₁.1.1.1.val p).upper hle' ha⟩
      }
      let rmid : Team Mmid := {a | a.2 = a.1.1.1.1.root}
      let f₁ : Mmid.World → (disjointUnionRooted T').World := fun a ↦ ⟨a.1.1.1, a.2⟩
      have hf₁_img : f₁ '' rmid = rootTeam T' := by
        ext ⟨⟨N', hN'⟩, u⟩
        constructor
        · rintro ⟨⟨⟨⟨⟨N'', hN''⟩, x⟩, hpair⟩, v⟩, ha, heq⟩
          dsimp only [f₁] at heq
          have hN : (⟨N'', hN''⟩ : T') = ⟨N', hN'⟩ := congrArg Sigma.fst heq
          cases hN
          have hv : v = u := eq_of_heq (Sigma.mk.inj heq).2
          subst hv; exact ha
        · intro hu
          obtain ⟨N, hNT, w, e, hroot, hval⟩ := hT' N' hN'
          exact ⟨⟨⟨(⟨N', hN'⟩, ⟨⟨N, hNT⟩, w⟩), ⟨e, hroot, hval⟩⟩, u⟩, hu, rfl⟩
      have hf₁ : ∀ θ, Supports Mmid rmid θ ↔ Supports (disjointUnionRooted T') (rootTeam T') θ :=
        fun θ ↦ by
          rw [← hf₁_img]
          refine supports_of_pMorphism f₁ ?_ ?_ (fun _ _ ↦ Iff.rfl) rmid θ
          · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
            cases hle with
            | fiber _ _ _ hle' => exact Sigma.LE.fiber _ _ _ hle'
          · rintro ⟨a₁, a₂⟩ ⟨N', v⟩ hle
            cases hle with
            | fiber _ _ v' hle' => exact ⟨⟨a₁, v'⟩, Sigma.LE.fiber _ _ _ hle', rfl⟩
      let f₂ : Mmid.World → (disjointUnionRooted T).World :=
        fun a ↦ ⟨a.1.1.2.1, (a.1.2.choose a.2).1⟩
      have hf₂_img : f₂ '' rmid = s := by
        ext x
        constructor
        · rintro ⟨a, ha, rfl⟩
          dsimp only [rmid, Set.mem_ofPred_eq] at ha
          have heval : (a.1.2.choose a.2).1 = a.1.1.2.2 := by rw [ha, a.1.2.choose_spec.1]
          have hx : f₂ a = a.1.1.2 := Sigma.ext rfl (heq_of_eq heval)
          rw [hx]
          exact ⟨a.1.1.1.1, a.1.1.1.2, a.1.2.choose, a.1.2.choose_spec⟩
        · rintro ⟨N', hN', e, hroot, hval⟩
          let pair : PairType := ⟨(⟨N', hN'⟩, x), ⟨e, hroot, hval⟩⟩
          refine ⟨⟨pair, N'.root⟩, rfl, ?_⟩
          exact Sigma.ext rfl (heq_of_eq (congrArg Subtype.val pair.2.choose_spec.1))
      have hf₂ : ∀ θ, Supports Mmid rmid θ ↔ Supports (disjointUnionRooted T) s θ := fun θ ↦ by
        rw [← hf₂_img]
        refine supports_of_pMorphism f₂ ?_ ?_ (fun p a ↦ a.1.2.choose_spec.2 p a.2) rmid θ
        · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
          cases hle with
          | fiber _ _ _ hle' => exact Sigma.LE.fiber _ _ _ (a₁.2.choose.monotone hle')
        · rintro ⟨a₁, a₂⟩ ⟨N, v⟩ hle
          cases hle with
          | fiber _ _ v' hle' =>
            have hv : a₁.1.2.2 ≤ v' := (a₁.2.choose a₂).2.trans hle'
            let b₂ := a₁.2.choose.symm ⟨v', hv⟩
            have hle_sub : a₁.2.choose a₂ ≤ ⟨v', hv⟩ := hle'
            have hle_a₂ : a₂ ≤ b₂ := a₁.2.choose.map_rel_iff.mp (by simpa [b₂] using hle_sub)
            refine ⟨⟨a₁, b₂⟩, Sigma.LE.fiber _ _ _ hle_a₂, ?_⟩
            exact Sigma.ext rfl (heq_of_eq (by dsimp only [f₂, b₂]; simp))
      rw [ih₂ T', ← hf₁ χ, hf₂ χ]
      exact h s hs_up ((hf₂ ψ).mp ((hf₁ ψ).mpr ((ih₁ T').mp hψ)))

/-- For any Kripke model `M` and team `t`, $M, t \models \varphi \iff T_t \models \varphi$ where
$T_t = \{M_w \mid w \in t\}$. -/
theorem supports_iff_rootedTeamSupports (M : KripkeModel.{u, v} P) (t : Team M) (φ : Formula P) :
    Supports M t φ ↔ RootedTeamSupports ((fun w ↦ M.generatedAt w) '' t) φ := by
  let Tt : Set (RootedKripkeModel.{u, v} P) := (fun w ↦ M.generatedAt w) '' t
  rw [rootedTeamSupports_iff_disjointUnion Tt φ]
  let Mmid : KripkeModel.{u, v} P := {
    World := Σ w : t, {u : M.World // w.1 ≤ u}
    instPartialOrder := inferInstance
    val := fun p ↦ ⟨{a | a.2.1 ∈ M.val p}, by
      rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle ha
      cases hle with
      | fiber _ _ _ hle' => exact (M.val p).upper hle' ha⟩
  }
  let rmid : Team Mmid := {a | a.2.1 = a.1.1}
  let g₁ : Mmid.World → M.World := fun a ↦ a.2.1
  have hg₁_img : g₁ '' rmid = t := by
    ext w
    constructor
    · rintro ⟨⟨⟨w', hw'⟩, ⟨u, _⟩⟩, hu, rfl⟩
      change u = w' at hu; subst hu; exact hw'
    · intro hw; exact ⟨⟨⟨w, hw⟩, ⟨w, le_rfl⟩⟩, rfl, rfl⟩
  have hg₁ : Supports Mmid rmid φ ↔ Supports M t φ := by
    rw [← hg₁_img]
    refine supports_of_pMorphism g₁ ?_ ?_ (fun _ _ ↦ Iff.rfl) rmid φ
    · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
      cases hle with
      | fiber _ _ _ hle' => exact hle'
    · rintro ⟨⟨w, hw⟩, ⟨u, hwu⟩⟩ v huv
      exact ⟨⟨⟨w, hw⟩, ⟨v, hwu.trans huv⟩⟩, Sigma.LE.fiber _ _ _ huv, rfl⟩
  let g₂ : Mmid.World → (disjointUnionRooted Tt).World :=
    fun a ↦ ⟨⟨M.generatedAt a.1.1, ⟨a.1.1, a.1.2, rfl⟩⟩, a.2⟩
  have hg₂_img : g₂ '' rmid = rootTeam Tt := by
    ext ⟨⟨N, hN⟩, u⟩
    constructor
    · rintro ⟨⟨⟨w, hw⟩, ⟨v, hwv⟩⟩, hv, heq⟩
      cases heq; exact Subtype.ext hv
    · intro hu; change u = N.root at hu
      rcases hN with ⟨w, hw, rfl⟩; subst hu
      exact ⟨⟨⟨w, hw⟩, ⟨w, le_rfl⟩⟩, rfl, rfl⟩
  have hg₂ : Supports Mmid rmid φ ↔ Supports (disjointUnionRooted Tt) (rootTeam Tt) φ := by
    rw [← hg₂_img]
    refine supports_of_pMorphism g₂ ?_ ?_ (fun _ _ ↦ Iff.rfl) rmid φ
    · rintro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩ hle
      cases hle with
      | fiber _ _ _ hle' => exact Sigma.LE.fiber _ _ _ hle'
    · rintro ⟨⟨w, hw⟩, ⟨u, hwu⟩⟩ ⟨⟨N', hN'⟩, v⟩ hle
      cases hle with
      | fiber _ _ v' huv => exact ⟨⟨⟨w, hw⟩, v'⟩, Sigma.LE.fiber _ _ _ huv, rfl⟩
  exact hg₁.symm.trans hg₂

end SemanticProperties
end Papers.arxiv_1704_01866
