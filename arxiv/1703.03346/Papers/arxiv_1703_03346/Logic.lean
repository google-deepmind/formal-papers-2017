module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
"Reasoning About Bounds in Weighted Transition Systems", arXiv:1703.03346 (v6),
https://arxiv.org/abs/1703.03346 (Logical Methods in Computer Science 14(4:19), 2018,
DOI: 10.23638/LMCS-14(4:19)2018). Original paper copyright (c) 2017-2018 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1703_03346.Model
public import Mathlib.Data.Rat.Cast.Order

/-!
# Modal Logic for Transition Weight Bounds and Bisimulation Invariance

This module formalizes Section 3 of *Reasoning About Bounds in Weighted Transition Systems*
(Hansen, Larsen, Mardare, and Pedersen, `arXiv:1703.03346v6`). It defines the syntax of the modal
logic `WeightedModalFormula AP` (`p`, `¬ φ`, `φ ∧ ψ`, `L_r φ`, `M_r φ` for `r : NNRat`), derived
connectives (`bot`, `top`, `or`, `imp`, `iff`, `diamond`, `box`), Tarskian satisfaction semantics
over `WeightedTransitionSystem AP S`, validity, satisfiability, the robot vacuum cleaner formula
evaluation example, the finite-distinguishing formula lemma for image-finite WTSs, the
infinite-branching counterexample to image-finite-free Hennessy–Milner characterization, and the
Hennessy–Milner bisimulation invariance theorem.

## Main declarations

- `WeightedModalFormula`: inductive formula syntax with `atom`, `neg`, `and`, `L`, `M`.
- `WeightedModalFormula.Satisfies`, `truthSet`, `IsSatisfiable`, `IsValid`: semantics, truth sets,
  satisfiability, and validity over weighted transition systems.
- `WeightedModalFormula.ModalEquiv`: modal equivalence of states in a WTS.
- `WeightedModalFormula.exists_formula_theta_eq`: image-set definability of modal equivalence
  classes in image-finite WTSs.
- `WeightedModalFormula.bisimulation_invariance_forward`,
  `WeightedModalFormula.bisimulation_invariance_backward`,
  `WeightedModalFormula.generalizedBisimilar_iff_modalEquiv`: Hennessy–Milner bisimulation
  invariance theorem.
- `WeightedModalFormula.nonImageFiniteWTS`,
  `WeightedModalFormula.nonImageFinite_modalEquiv_not_bisimilar`,
  `WeightedModalFormula.not_modalEquiv_nonImageFiniteProseOnlyWTS`: counterexample showing
  image-finiteness is required for the converse direction (together with a witness for the Figure 4
  vs. prose transition-weight discrepancy).

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v6`) (Section 3):
  - Definition 3.1 (syntax of $\mathcal{L}$): `WeightedModalFormula`.
  - Definition 3.2 (semantics $\models$, $\llbracket \varphi \rrbracket$, satisfiability, validity):
    `WeightedModalFormula.Satisfies`, `WeightedModalFormula.truthSet`,
    `WeightedModalFormula.IsSatisfiable`, `WeightedModalFormula.IsValid`.
  - Example 3.3: `WeightedModalFormula.not_satisfies_robotVacuum_waiting_M1_charging`.
  - Lemma 3.4: `WeightedModalFormula.exists_formula_theta_eq`.
  - Example 3.5 (Figure 4): `WeightedModalFormula.nonImageFiniteWTS`,
    `WeightedModalFormula.nonImageFinite_modalEquiv_not_bisimilar`,
    `WeightedModalFormula.not_modalEquiv_nonImageFiniteProseOnlyWTS`.
  - Theorem 3.6:
    `WeightedModalFormula.bisimulation_invariance_forward`,
    `WeightedModalFormula.bisimulation_invariance_backward`,
    `WeightedModalFormula.generalizedBisimilar_iff_modalEquiv`.

## Formalization notes

- Prose vs. Figure 4 in the non-image-finite example (`paper.tex` lines
  790–793 vs. lines 763–781 and 803): the inline prose omits the weight-`4` transitions
  `s →^4 n` and `t →^4 n` depicted in Figure 4, without which `M_2 ⊤` distinguishes `s` and `t`
  (`not_modalEquiv_nonImageFiniteProseOnlyWTS`); `nonImageFiniteWTS` includes the Figure 4
  weight-`4` transitions (`nonImageFinite_modalEquiv_not_bisimilar`).
-/

public section

namespace Papers.arxiv_1703_03346

/-- Formula syntax of the weighted transition bound modal logic $\mathcal{L}$ over an atomic
proposition type `AP`, with rational lower-bound (`L`) and upper-bound (`M`) modalities indexed
by non-negative rationals `r : NNRat`. -/
inductive WeightedModalFormula (AP : Type*) : Type _ where
  /-- Atomic proposition `p ∈ AP`. -/
  | atom : AP → WeightedModalFormula AP
  /-- Classical negation `¬ φ`. -/
  | neg : WeightedModalFormula AP → WeightedModalFormula AP
  /-- Classical conjunction `φ ∧ ψ`. -/
  | and : WeightedModalFormula AP → WeightedModalFormula AP → WeightedModalFormula AP
  /-- Lower-bound modality `L_r φ` (`θ⁻(s)(⟦φ⟧) ≥ r`). -/
  | L : NNRat → WeightedModalFormula AP → WeightedModalFormula AP
  /-- Upper-bound modality `M_r φ` (`θ⁺(s)(⟦φ⟧) ≤ r`). -/
  | M : NNRat → WeightedModalFormula AP → WeightedModalFormula AP
  deriving DecidableEq

namespace WeightedModalFormula

section Derived

variable {AP : Type*}

/-- Derived disjunction `φ ∨ ψ := ¬(¬φ ∧ ¬ψ)`. -/
@[expose] def or (φ ψ : WeightedModalFormula AP) : WeightedModalFormula AP :=
  .neg (.and (.neg φ) (.neg ψ))

/-- Derived implication `φ → ψ := ¬(φ ∧ ¬ψ)`. -/
@[expose] def imp (φ ψ : WeightedModalFormula AP) : WeightedModalFormula AP :=
  .neg (.and φ (.neg ψ))

/-- Derived biconditional `φ ↔ ψ := (φ → ψ) ∧ (ψ → φ)`. -/
@[expose] def iff (φ ψ : WeightedModalFormula AP) : WeightedModalFormula AP :=
  .and (imp φ ψ) (imp ψ φ)

/-- Derived falsum `⊥` built from a fixed base atom `p₀ : AP` as `p₀ ∧ ¬p₀`. -/
@[expose] def botOf (p₀ : AP) : WeightedModalFormula AP :=
  .and (.atom p₀) (.neg (.atom p₀))

/-- Derived falsum `⊥` when `AP` is nonempty. -/
@[expose] noncomputable def bot [Nonempty AP] : WeightedModalFormula AP :=
  botOf (Classical.arbitrary AP)

/-- Derived verum `⊤ := ¬⊥`. -/
@[expose] noncomputable def top [Nonempty AP] : WeightedModalFormula AP :=
  .neg bot

/-- Derived diamond modality `◇ φ := L_0 φ`. -/
@[expose] def diamond (φ : WeightedModalFormula AP) : WeightedModalFormula AP :=
  .L 0 φ

/-- Derived box modality `□ φ := ¬ ◇ ¬ φ`. -/
@[expose] def box (φ : WeightedModalFormula AP) : WeightedModalFormula AP :=
  .neg (diamond (.neg φ))

/-- Predicate asserting that a formula is a literal (`p` or `¬p`). -/
@[expose] def IsLiteral : WeightedModalFormula AP → Prop
  | .atom _ => True
  | .neg (.atom _) => True
  | _ => False

/-- Finite conjunction of a list of formulae (with empty list equal to `top`). -/
@[expose] noncomputable def conjList [Nonempty AP] :
    List (WeightedModalFormula AP) → WeightedModalFormula AP
  | [] => top
  | [φ] => φ
  | φ :: ψ :: rest => .and φ (conjList (ψ :: rest))

/-- Finite disjunction of a list of formulae (with empty list equal to `bot`). -/
@[expose] noncomputable def disjList [Nonempty AP] :
    List (WeightedModalFormula AP) → WeightedModalFormula AP
  | [] => bot
  | [φ] => φ
  | φ :: ψ :: rest => or φ (disjList (ψ :: rest))

lemma or_def (φ ψ : WeightedModalFormula AP) : or φ ψ = .neg (.and (.neg φ) (.neg ψ)) := rfl
lemma imp_def (φ ψ : WeightedModalFormula AP) : imp φ ψ = .neg (.and φ (.neg ψ)) := rfl
lemma iff_def (φ ψ : WeightedModalFormula AP) : iff φ ψ = .and (imp φ ψ) (imp ψ φ) := rfl
lemma botOf_def (p₀ : AP) : botOf p₀ = .and (.atom p₀) (.neg (.atom p₀)) := rfl
lemma bot_def [Nonempty AP] :
    (bot : WeightedModalFormula AP) = botOf (Classical.arbitrary AP) := rfl
lemma top_def [Nonempty AP] : (top : WeightedModalFormula AP) = .neg bot := rfl
lemma diamond_def (φ : WeightedModalFormula AP) : diamond φ = .L 0 φ := rfl
lemma box_def (φ : WeightedModalFormula AP) : box φ = .neg (diamond (.neg φ)) := rfl

lemma isLiteral_iff (φ : WeightedModalFormula AP) :
    IsLiteral φ ↔ (∃ p, φ = .atom p) ∨ (∃ p, φ = .neg (.atom p)) := by
  cases φ with
  | atom p => exact ⟨fun _ ↦ Or.inl ⟨p, rfl⟩, fun _ ↦ trivial⟩
  | neg ψ =>
    cases ψ with
    | atom p => exact ⟨fun _ ↦ Or.inr ⟨p, rfl⟩, fun _ ↦ trivial⟩
    | _ => simp [IsLiteral]
  | _ => simp [IsLiteral]

@[simp] lemma isLiteral_atom (p : AP) : IsLiteral (.atom p) := trivial
@[simp] lemma isLiteral_neg_atom (p : AP) : IsLiteral (.neg (.atom p)) := trivial
@[simp] lemma not_isLiteral_and (φ ψ : WeightedModalFormula AP) :
    ¬ IsLiteral (.and φ ψ) := id
@[simp] lemma not_isLiteral_L (r : NNRat) (φ : WeightedModalFormula AP) :
    ¬ IsLiteral (.L r φ) := id
@[simp] lemma not_isLiteral_M (r : NNRat) (φ : WeightedModalFormula AP) :
    ¬ IsLiteral (.M r φ) := id
@[simp] lemma not_isLiteral_neg_neg (φ : WeightedModalFormula AP) :
    ¬ IsLiteral (.neg (.neg φ)) := id
@[simp] lemma not_isLiteral_neg_and (φ ψ : WeightedModalFormula AP) :
    ¬ IsLiteral (.neg (.and φ ψ)) := id
@[simp] lemma not_isLiteral_neg_L (r : NNRat) (φ : WeightedModalFormula AP) :
    ¬ IsLiteral (.neg (.L r φ)) := id
@[simp] lemma not_isLiteral_neg_M (r : NNRat) (φ : WeightedModalFormula AP) :
    ¬ IsLiteral (.neg (.M r φ)) := id

@[simp, grind =] lemma conjList_nil [Nonempty AP] :
    (conjList [] : WeightedModalFormula AP) = top := rfl
@[simp, grind =] lemma conjList_singleton [Nonempty AP] (φ : WeightedModalFormula AP) :
    conjList [φ] = φ := rfl
@[simp, grind =] lemma conjList_cons_cons [Nonempty AP]
    (φ ψ : WeightedModalFormula AP) (rest : List (WeightedModalFormula AP)) :
    conjList (φ :: ψ :: rest) = .and φ (conjList (ψ :: rest)) := rfl

@[simp, grind =] lemma disjList_nil [Nonempty AP] :
    (disjList [] : WeightedModalFormula AP) = bot := rfl
@[simp, grind =] lemma disjList_singleton [Nonempty AP] (φ : WeightedModalFormula AP) :
    disjList [φ] = φ := rfl
@[simp, grind =] lemma disjList_cons_cons [Nonempty AP]
    (φ ψ : WeightedModalFormula AP) (rest : List (WeightedModalFormula AP)) :
    disjList (φ :: ψ :: rest) = or φ (disjList (ψ :: rest)) := rfl

/-- Modal depth `md(φ)` of a formula. -/
@[expose] def modalDepth : WeightedModalFormula AP → ℕ
  | .atom _ => 0
  | .neg φ => modalDepth φ
  | .and φ ψ => max (modalDepth φ) (modalDepth ψ)
  | .L _ φ => 1 + modalDepth φ
  | .M _ φ => 1 + modalDepth φ

@[simp, grind =] lemma modalDepth_atom (p : AP) : modalDepth (.atom p) = 0 := rfl
@[simp, grind =] lemma modalDepth_neg (φ : WeightedModalFormula AP) :
    modalDepth (.neg φ) = modalDepth φ := rfl
@[simp, grind =] lemma modalDepth_and (φ ψ : WeightedModalFormula AP) :
    modalDepth (.and φ ψ) = max (modalDepth φ) (modalDepth ψ) := rfl
@[simp, grind =] lemma modalDepth_L (r : NNRat) (φ : WeightedModalFormula AP) :
    modalDepth (.L r φ) = 1 + modalDepth φ := rfl
@[simp, grind =] lemma modalDepth_M (r : NNRat) (φ : WeightedModalFormula AP) :
    modalDepth (.M r φ) = 1 + modalDepth φ := rfl
@[simp, grind =] lemma modalDepth_or (φ ψ : WeightedModalFormula AP) :
    modalDepth (or φ ψ) = max (modalDepth φ) (modalDepth ψ) := rfl
@[simp, grind =] lemma modalDepth_imp (φ ψ : WeightedModalFormula AP) :
    modalDepth (imp φ ψ) = max (modalDepth φ) (modalDepth ψ) := rfl
@[simp, grind =] lemma modalDepth_botOf (p₀ : AP) : modalDepth (botOf p₀) = 0 := rfl
@[simp, grind =] lemma modalDepth_bot [Nonempty AP] :
    modalDepth (bot : WeightedModalFormula AP) = 0 := rfl
@[simp, grind =] lemma modalDepth_top [Nonempty AP] :
    modalDepth (top : WeightedModalFormula AP) = 0 := rfl

end Derived

/-! ### Semantics -/

section Semantics

variable {AP S : Type*}

/-- Tarskian satisfaction relation `M, s ⊨ φ` for the weighted bound modal logic. -/
@[expose] def Satisfies (M : WeightedTransitionSystem AP S) (s : S) : WeightedModalFormula AP → Prop
  | .atom p => p ∈ M.label s
  | .neg φ => ¬ Satisfies M s φ
  | .and φ ψ => Satisfies M s φ ∧ Satisfies M s ψ
  | .L r φ => ((r : ℝ) : EReal) ≤ M.thetaLower s {t | Satisfies M t φ}
  | .M r φ => M.thetaUpper s {t | Satisfies M t φ} ≤ ((r : ℝ) : EReal)

/-- Truth set `⟦φ⟧_M = {s ∈ S | M, s ⊨ φ}` of a formula `φ` in a WTS `M`. -/
@[expose] def truthSet (M : WeightedTransitionSystem AP S) (φ : WeightedModalFormula AP) : Set S :=
  {s : S | Satisfies M s φ}

lemma truthSet_def (M : WeightedTransitionSystem AP S) (φ : WeightedModalFormula AP) :
    truthSet M φ = {s : S | Satisfies M s φ} := rfl

@[simp, grind =] lemma mem_truthSet_iff {M : WeightedTransitionSystem AP S} {s : S}
    {φ : WeightedModalFormula AP} : s ∈ truthSet M φ ↔ Satisfies M s φ := Iff.rfl

@[simp, grind =] lemma satisfies_atom {M : WeightedTransitionSystem AP S} {s : S} {p : AP} :
    Satisfies M s (.atom p) ↔ p ∈ M.label s := Iff.rfl

@[simp, grind =] lemma satisfies_neg {M : WeightedTransitionSystem AP S} {s : S}
    {φ : WeightedModalFormula AP} : Satisfies M s (.neg φ) ↔ ¬ Satisfies M s φ := Iff.rfl

@[simp, grind =] lemma satisfies_and {M : WeightedTransitionSystem AP S} {s : S}
    {φ ψ : WeightedModalFormula AP} :
    Satisfies M s (.and φ ψ) ↔ Satisfies M s φ ∧ Satisfies M s ψ := Iff.rfl

@[simp, grind =] lemma satisfies_L {M : WeightedTransitionSystem AP S} {s : S}
    {r : NNRat} {φ : WeightedModalFormula AP} :
    Satisfies M s (.L r φ) ↔ ((r : ℝ) : EReal) ≤ M.thetaLower s (truthSet M φ) := Iff.rfl

@[simp, grind =] lemma satisfies_M {M : WeightedTransitionSystem AP S} {s : S}
    {r : NNRat} {φ : WeightedModalFormula AP} :
    Satisfies M s (.M r φ) ↔ M.thetaUpper s (truthSet M φ) ≤ ((r : ℝ) : EReal) := Iff.rfl

@[simp, grind =] lemma satisfies_or {M : WeightedTransitionSystem AP S} {s : S}
    {φ ψ : WeightedModalFormula AP} :
    Satisfies M s (or φ ψ) ↔ Satisfies M s φ ∨ Satisfies M s ψ := by
  simp only [or, satisfies_neg, satisfies_and]; tauto

@[simp, grind =] lemma satisfies_imp {M : WeightedTransitionSystem AP S} {s : S}
    {φ ψ : WeightedModalFormula AP} :
    Satisfies M s (imp φ ψ) ↔ (Satisfies M s φ → Satisfies M s ψ) := by
  simp only [imp, satisfies_neg, satisfies_and]; tauto

@[simp, grind =] lemma satisfies_iff {M : WeightedTransitionSystem AP S} {s : S}
    {φ ψ : WeightedModalFormula AP} :
    Satisfies M s (iff φ ψ) ↔ (Satisfies M s φ ↔ Satisfies M s ψ) := by
  simp only [iff, satisfies_and, satisfies_imp]; tauto

@[simp, grind =] lemma satisfies_botOf {M : WeightedTransitionSystem AP S} {s : S} {p₀ : AP} :
    Satisfies M s (botOf p₀) ↔ False := by
  simp [botOf]

@[simp, grind =] lemma satisfies_bot [Nonempty AP] {M : WeightedTransitionSystem AP S}
    {s : S} : Satisfies M s bot ↔ False :=
  satisfies_botOf

@[simp, grind =] lemma satisfies_top [Nonempty AP] {M : WeightedTransitionSystem AP S}
    {s : S} : Satisfies M s top ↔ True := by
  simp [top]

lemma truthSet_neg (M : WeightedTransitionSystem AP S) (φ : WeightedModalFormula AP) :
    truthSet M (.neg φ) = (truthSet M φ)ᶜ := rfl

lemma truthSet_and (M : WeightedTransitionSystem AP S) (φ ψ : WeightedModalFormula AP) :
    truthSet M (.and φ ψ) = truthSet M φ ∩ truthSet M ψ := rfl

lemma truthSet_or (M : WeightedTransitionSystem AP S) (φ ψ : WeightedModalFormula AP) :
    truthSet M (or φ ψ) = truthSet M φ ∪ truthSet M ψ := by
  ext s; simp

lemma truthSet_bot [Nonempty AP] (M : WeightedTransitionSystem AP S) :
    truthSet M bot = ∅ := by
  ext s; simp

/-- `M, s ⊨ L_0 φ` iff `θ(s)(⟦φ⟧) ≠ ∅`. -/
theorem satisfies_L_zero_iff {M : WeightedTransitionSystem AP S} {s : S}
    {φ : WeightedModalFormula AP} :
    Satisfies M s (.L 0 φ) ↔ (M.theta s (truthSet M φ)).Nonempty := by
  rw [satisfies_L]
  simpa using M.zero_le_thetaLower_iff (s := s) (T := truthSet M φ)

/-- `M, s ⊨ L_r φ` iff `θ(s)(⟦φ⟧)` is nonempty and every weight in it is at least `r`. -/
theorem satisfies_L_iff {M : WeightedTransitionSystem AP S} {s : S}
    {r : NNRat} {φ : WeightedModalFormula AP} :
    Satisfies M s (.L r φ) ↔
      (M.theta s (truthSet M φ)).Nonempty ∧ ∀ w ∈ M.theta s (truthSet M φ), (r : NNReal) ≤ w := by
  rw [satisfies_L]
  exact M.coe_le_thetaLower_iff (s := s) (T := truthSet M φ) (q := (r : NNReal))

/-- `M, s ⊨ M_r φ` iff `θ(s)(⟦φ⟧)` is nonempty and every weight in it is at most `r`. -/
theorem satisfies_M_iff {M : WeightedTransitionSystem AP S} {s : S}
    {r : NNRat} {φ : WeightedModalFormula AP} :
    Satisfies M s (.M r φ) ↔
      (M.theta s (truthSet M φ)).Nonempty ∧ ∀ w ∈ M.theta s (truthSet M φ), w ≤ (r : NNReal) := by
  rw [satisfies_M]
  exact M.thetaUpper_le_coe_iff (s := s) (T := truthSet M φ) (q := (r : NNReal))

lemma satisfies_conjList [Nonempty AP] {M : WeightedTransitionSystem AP S} {s : S}
    (L : List (WeightedModalFormula AP)) :
    Satisfies M s (conjList L) ↔ ∀ φ ∈ L, Satisfies M s φ := by
  induction L with
  | nil => simp [conjList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [conjList]
    | cons ψ rest' =>
      simp only [conjList, satisfies_and, ih, List.mem_cons, forall_eq_or_imp]

lemma satisfies_disjList [Nonempty AP] {M : WeightedTransitionSystem AP S} {s : S}
    (L : List (WeightedModalFormula AP)) :
    Satisfies M s (disjList L) ↔ ∃ φ ∈ L, Satisfies M s φ := by
  induction L with
  | nil => simp [disjList]
  | cons φ rest ih =>
    cases rest with
    | nil => simp [disjList]
    | cons ψ rest' =>
      simp only [disjList, satisfies_or, ih, List.mem_cons]
      constructor
      · rintro (hφ | ⟨χ, hχ, hsat⟩)
        · exact ⟨φ, Or.inl rfl, hφ⟩
        · exact ⟨χ, Or.inr hχ, hsat⟩
      · rintro ⟨χ, rfl | hχ, hsat⟩
        · exact Or.inl hsat
        · exact Or.inr ⟨χ, hχ, hsat⟩

/-- A formula `φ` is satisfiable (for state types in universe `u`) if there exists a WTS `M`
and state `s` with `M, s ⊨ φ`. -/
@[expose] def IsSatisfiable.{u, v} {AP : Type v} (φ : WeightedModalFormula AP) : Prop :=
  ∃ (S : Type u) (M : WeightedTransitionSystem AP S) (s : S), Satisfies M s φ

/-- A formula `φ` is valid (for state types in universe `u`) if `M, s ⊨ φ` for every WTS `M`
and state `s`. -/
@[expose] def IsValid.{u, v} {AP : Type v} (φ : WeightedModalFormula AP) : Prop :=
  ∀ (S : Type u) (M : WeightedTransitionSystem AP S) (s : S), Satisfies M s φ

lemma isValid_iff_not_isSatisfiable_neg.{u, v} {AP : Type v} (φ : WeightedModalFormula AP) :
    IsValid.{u, v} φ ↔ ¬ IsSatisfiable.{u, v} (.neg φ) := by
  simp [IsValid, IsSatisfiable]

/-- A set of formulae `Φ` is satisfiable (for state types in universe `u`) if some WTS state
satisfies every formula in `Φ`. -/
@[expose] def IsSetSatisfiable.{u, v} {AP : Type v} (Φ : Set (WeightedModalFormula AP)) : Prop :=
  ∃ (S : Type u) (M : WeightedTransitionSystem AP S) (s : S), ∀ φ ∈ Φ, Satisfies M s φ

/-- Modal equivalence of two states `s, t` in a WTS `M`. -/
@[expose] def ModalEquiv (M : WeightedTransitionSystem AP S) (s t : S) : Prop :=
  ∀ φ : WeightedModalFormula AP, Satisfies M s φ ↔ Satisfies M t φ

lemma modalEquiv_def (M : WeightedTransitionSystem AP S) (s t : S) :
    ModalEquiv M s t ↔ ∀ φ : WeightedModalFormula AP, Satisfies M s φ ↔ Satisfies M t φ :=
  Iff.rfl

lemma equivalence_modalEquiv (M : WeightedTransitionSystem AP S) : Equivalence (ModalEquiv M) :=
  ⟨fun _ _ ↦ Iff.rfl, fun h φ ↦ (h φ).symm, fun h₁ h₂ φ ↦ (h₁ φ).trans (h₂ φ)⟩

/-- In the robot vacuum cleaner WTS, state `waiting` does not satisfy `M_1 charging`. -/
theorem not_satisfies_robotVacuum_waiting_M1_charging :
    ¬ Satisfies WeightedTransitionSystem.robotVacuumWTS
        WeightedTransitionSystem.RobotState.waiting (.M 1 (.atom .charging)) := by
  rw [satisfies_M_iff]
  rintro ⟨-, hle⟩
  have hmem : (2 : NNReal) ∈ WeightedTransitionSystem.robotVacuumWTS.theta
      WeightedTransitionSystem.RobotState.waiting
      (truthSet WeightedTransitionSystem.robotVacuumWTS (.atom .charging)) := by
    refine ⟨.charging, ?_, Or.inr (Or.inl ⟨rfl, rfl, Or.inr rfl⟩)⟩
    simp
  have h21 := hle 2 hmem
  norm_num at h21

end Semantics

/-! ### Bisimulation Invariance (Hennessy–Milner Theorem) -/

section BisimulationInvariance

variable {AP S : Type*}

/-- Soundness of generalized weighted bisimulation for modal equivalence: generalized weighted
bisimilar states satisfy the exact same formulae of `WeightedModalFormula AP`. -/
theorem bisimulation_invariance_forward (M : WeightedTransitionSystem AP S) {s t : S}
    (hst : M.GeneralizedBisimilar s t) : ModalEquiv M s t := by
  intro φ
  induction φ generalizing s t with
  | atom p =>
    have hlab := M.isGeneralizedBisimulation_generalizedBisimilar.label_eq hst
    simp [hlab]
  | neg φ ih =>
    simp [ih hst]
  | and φ ψ ih₁ ih₂ =>
    simp [ih₁ hst, ih₂ hst]
  | L r φ ih =>
    have hdir : ∀ {a b : S}, M.GeneralizedBisimilar a b →
        Satisfies M a (.L r φ) → Satisfies M b (.L r φ) := by
      intro a b hab ha
      rw [satisfies_L_iff] at ha ⊢
      obtain ⟨⟨w₀, t₀, ht₀, ha_tr⟩, hbound⟩ := ha
      have hne_cls_a :
          (M.theta a (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t₀)).Nonempty :=
        ⟨w₀, t₀, M.equivalence_generalizedBisimilar.refl t₀, ha_tr⟩
      have hlow_eq := M.isGeneralizedBisimulation_generalizedBisimilar.lower_eq hab t₀
      have hne_cls_b :
          (M.theta b (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t₀)).Nonempty := by
        rw [← M.thetaLower_ne_bot_iff, ← hlow_eq, M.thetaLower_ne_bot_iff]
        exact hne_cls_a
      obtain ⟨w₁, u₁, hu₁, hb_tr⟩ := hne_cls_b
      have hne_b : (M.theta b (truthSet M φ)).Nonempty :=
        ⟨w₁, u₁, (ih hu₁).mp ht₀, hb_tr⟩
      refine ⟨hne_b, fun w ⟨t', ht', hbt'⟩ ↦ ?_⟩
      have hsub : WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t' ⊆ truthSet M φ :=
        fun u hu ↦ (ih hu).mp ht'
      have hne_b' :
          (M.theta b (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t')).Nonempty :=
        ⟨w, t', M.equivalence_generalizedBisimilar.refl t', hbt'⟩
      have hlow_eq' := M.isGeneralizedBisimulation_generalizedBisimilar.lower_eq hab t'
      have hne_a' :
          (M.theta a (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t')).Nonempty := by
        rw [← M.thetaLower_ne_bot_iff, hlow_eq', M.thetaLower_ne_bot_iff]
        exact hne_b'
      have hle_er : ((r : ℝ) : EReal) ≤ ((w : ℝ) : EReal) :=
        calc ((r : ℝ) : EReal)
            ≤ M.thetaLower a (truthSet M φ) :=
              (M.coe_le_thetaLower_iff (q := (r : NNReal))).mpr ⟨⟨w₀, t₀, ht₀, ha_tr⟩, hbound⟩
          _ ≤ M.thetaLower a (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t') :=
              M.thetaLower_antitone hsub hne_a'
          _ = M.thetaLower b (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t') :=
              hlow_eq'
          _ ≤ ((w : ℝ) : EReal) :=
              M.thetaLower_le_coe_of_mem
                ⟨t', M.equivalence_generalizedBisimilar.refl t', hbt'⟩
      exact NNReal.coe_le_coe.mp (EReal.coe_le_coe_iff.mp hle_er)
    exact ⟨hdir hst, hdir (M.equivalence_generalizedBisimilar.symm hst)⟩
  | M r φ ih =>
    have hdir : ∀ {a b : S}, M.GeneralizedBisimilar a b →
        Satisfies M a (.M r φ) → Satisfies M b (.M r φ) := by
      intro a b hab ha
      rw [satisfies_M_iff] at ha ⊢
      obtain ⟨⟨w₀, t₀, ht₀, ha_tr⟩, hbound⟩ := ha
      have hne_cls_a :
          (M.theta a (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t₀)).Nonempty :=
        ⟨w₀, t₀, M.equivalence_generalizedBisimilar.refl t₀, ha_tr⟩
      have hlow_eq := M.isGeneralizedBisimulation_generalizedBisimilar.lower_eq hab t₀
      have hne_cls_b :
          (M.theta b (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t₀)).Nonempty := by
        rw [← M.thetaLower_ne_bot_iff, ← hlow_eq, M.thetaLower_ne_bot_iff]
        exact hne_cls_a
      obtain ⟨w₁, u₁, hu₁, hb_tr⟩ := hne_cls_b
      have hne_b : (M.theta b (truthSet M φ)).Nonempty :=
        ⟨w₁, u₁, (ih hu₁).mp ht₀, hb_tr⟩
      refine ⟨hne_b, fun w ⟨t', ht', hbt'⟩ ↦ ?_⟩
      have hsub : WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t' ⊆ truthSet M φ :=
        fun u hu ↦ (ih hu).mp ht'
      have hne_b' :
          (M.theta b (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t')).Nonempty :=
        ⟨w, t', M.equivalence_generalizedBisimilar.refl t', hbt'⟩
      have hlow_eq' := M.isGeneralizedBisimulation_generalizedBisimilar.lower_eq hab t'
      have hup_eq' := M.isGeneralizedBisimulation_generalizedBisimilar.upper_eq hab t'
      have hne_a' :
          (M.theta a (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t')).Nonempty := by
        rw [← M.thetaLower_ne_bot_iff, hlow_eq', M.thetaLower_ne_bot_iff]
        exact hne_b'
      have hle_er : ((w : ℝ) : EReal) ≤ ((r : ℝ) : EReal) :=
        calc ((w : ℝ) : EReal)
            ≤ M.thetaUpper b (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t') :=
              M.coe_le_thetaUpper_of_mem
                ⟨t', M.equivalence_generalizedBisimilar.refl t', hbt'⟩
          _ = M.thetaUpper a (WeightedTransitionSystem.equivClass M.GeneralizedBisimilar t') :=
              hup_eq'.symm
          _ ≤ M.thetaUpper a (truthSet M φ) := M.thetaUpper_mono hsub hne_a'
          _ ≤ ((r : ℝ) : EReal) :=
              (M.thetaUpper_le_coe_iff (q := (r : NNReal))).mpr ⟨⟨w₀, t₀, ht₀, ha_tr⟩, hbound⟩
      exact NNReal.coe_le_coe.mp (EReal.coe_le_coe_iff.mp hle_er)
    exact ⟨hdir hst, hdir (M.equivalence_generalizedBisimilar.symm hst)⟩

/-- Characteristic-formula separation for image-finite WTSs: if all elements of `T` satisfy the
same formulae and every `t' ∉ T` is separated from `T` by some formula, then for any state `s`
there exists a formula `φ` with `T ⊆ ⟦φ⟧` and `θ(s)(T) = θ(s)(⟦φ⟧)`. -/
theorem exists_formula_theta_eq [Nonempty AP] (M : WeightedTransitionSystem AP S)
    (hfin : M.IsImageFinite) (s : S) (T : Set S)
    (hsame : ∀ t₁ ∈ T, ∀ t₂ ∈ T, ModalEquiv M t₁ t₂)
    (hsep : ∀ t ∈ T, ∀ t' ∉ T, ∃ φ : WeightedModalFormula AP,
      Satisfies M t φ ∧ ¬ Satisfies M t' φ) :
    ∃ φ : WeightedModalFormula AP, T ⊆ truthSet M φ ∧ M.theta s T = M.theta s (truthSet M φ) := by
  classical
  by_cases hT : T.Nonempty
  · obtain ⟨t₀, ht₀⟩ := hT
    let badSet : Set S := {t' : S | t' ∉ T ∧ ∃ r : NNReal, M.trans s r t'}
    have hbadFin : badSet.Finite := (hfin s).subset fun _ h ↦ h.2
    let badList : List S := hbadFin.toFinset.toList
    let pick : S → WeightedModalFormula AP := fun t' ↦
      if h : t' ∉ T then Classical.choose (hsep t₀ ht₀ t' h) else top
    let φ : WeightedModalFormula AP := conjList (badList.map pick)
    have hTsub : T ⊆ truthSet M φ := by
      intro t ht
      rw [mem_truthSet_iff, satisfies_conjList]
      intro ψ hψ
      rw [List.mem_map] at hψ
      obtain ⟨t', ht'mem, rfl⟩ := hψ
      have ht'bad : t' ∈ badSet := hbadFin.mem_toFinset.mp (Finset.mem_toList.mp ht'mem)
      rw [show pick t' = Classical.choose (hsep t₀ ht₀ t' ht'bad.1) from
        dite_eq_left_of_eq_true (eq_true ht'bad.1)]
      exact (hsame t₀ ht₀ t ht _).mp (Classical.choose_spec (hsep t₀ ht₀ t' ht'bad.1)).1
    refine ⟨φ, hTsub, Set.Subset.antisymm (M.theta_mono hTsub) ?_⟩
    rintro r ⟨t', ht'sat, htr⟩
    by_cases ht'T : t' ∈ T
    · exact ⟨t', ht'T, htr⟩
    · exfalso
      have ht'bad : t' ∈ badSet := ⟨ht'T, r, htr⟩
      have ht'list : t' ∈ badList := Finset.mem_toList.mpr (hbadFin.mem_toFinset.mpr ht'bad)
      have hsat_pick : Satisfies M t' (pick t') :=
        (satisfies_conjList (badList.map pick)).mp ht'sat (pick t') (List.mem_map_of_mem ht'list)
      rw [show pick t' = Classical.choose (hsep t₀ ht₀ t' ht'T) from
        dite_eq_left_of_eq_true (eq_true ht'T)] at hsat_pick
      exact (Classical.choose_spec (hsep t₀ ht₀ t' ht'T)).2 hsat_pick
  · refine ⟨bot, ?_, ?_⟩
    · intro t ht; exact (hT ⟨t, ht⟩).elim
    · rw [Set.not_nonempty_iff_eq_empty.mp hT, truthSet_bot]

/-- Completeness of modal equivalence for generalized weighted bisimilarity on image-finite WTSs:
if `M` is image-finite, modally equivalent states are generalized weighted bisimilar. -/
theorem bisimulation_invariance_backward [Nonempty AP] (M : WeightedTransitionSystem AP S)
    (hfin : M.IsImageFinite) {s t : S} (hst : ModalEquiv M s t) :
    M.GeneralizedBisimilar s t := by
  refine ⟨ModalEquiv M, ?_, hst⟩
  have heq := equivalence_modalEquiv M
  have hsep_of : ∀ (u : S),
      let T : Set S := WeightedTransitionSystem.equivClass (ModalEquiv M) u
      (∀ t₁ ∈ T, ∀ t₂ ∈ T, ModalEquiv M t₁ t₂) ∧
      (∀ t₁ ∈ T, ∀ t₂ ∉ T, ∃ φ : WeightedModalFormula AP,
        Satisfies M t₁ φ ∧ ¬ Satisfies M t₂ φ) := by
    intro u T
    refine ⟨fun _ h₁ _ h₂ ↦ heq.trans (heq.symm h₁) h₂, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
    have hne : ¬ ModalEquiv M t₁ t₂ := fun h ↦ ht₂ (heq.trans ht₁ h)
    unfold ModalEquiv at hne
    push Not at hne
    obtain ⟨φ, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ := hne
    · exact ⟨φ, h1, h2⟩
    · exact ⟨.neg φ, h1, fun h ↦ h h2⟩
  refine ⟨heq, fun {a b} hab ↦ ?_, fun {a b} hab u ↦ ?_, fun {a b} hab u ↦ ?_⟩
  · ext p
    exact hab (.atom p)
  · let T : Set S := WeightedTransitionSystem.equivClass (ModalEquiv M) u
    obtain ⟨hsame, hsep⟩ := hsep_of u
    have hne_iff : (M.theta a T).Nonempty ↔ (M.theta b T).Nonempty := by
      have hdir : ∀ {x y : S}, ModalEquiv M x y →
          (M.theta x T).Nonempty → (M.theta y T).Nonempty := by
        intro x y hxy hne
        obtain ⟨φ, hTsub, hth_y⟩ := exists_formula_theta_eq M hfin y T hsame hsep
        have hsat_x : Satisfies M x (.L 0 φ) :=
          satisfies_L_zero_iff.mpr (hne.mono (M.theta_mono hTsub))
        have hsat_y : Satisfies M y (.L 0 φ) := (hxy (.L 0 φ)).mp hsat_x
        rw [satisfies_L_zero_iff, ← hth_y] at hsat_y
        exact hsat_y
      exact ⟨hdir hab, hdir (heq.symm hab)⟩
    by_cases hne : (M.theta a T).Nonempty
    · have hne_b : (M.theta b T).Nonempty := hne_iff.mp hne
      have hnotlt : ∀ {x y : S}, ModalEquiv M x y →
          (M.theta x T).Nonempty → (M.theta y T).Nonempty →
          ¬ (M.thetaLower x T < M.thetaLower y T) := by
        intro x y hxy hnex hney hlt
        obtain ⟨r₀, hr₀, hr₀lt⟩ := (M.thetaLower_lt_iff hnex).mp hlt
        have h0le : (0 : ℝ) ≤ (r₀ : ℝ) := r₀.2
        have hr₀_lt_y : ((r₀ : ℝ) : EReal) < M.thetaLower y T := hr₀lt
        have h_exists_q : ∃ q : NNRat,
            ((r₀ : ℝ) : EReal) < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < M.thetaLower y T := by
          cases hy : M.thetaLower y T with
          | bot =>
            exact ((M.thetaLower_ne_bot_iff.mpr hney) hy).elim
          | top =>
            exact ((M.thetaLower_lt_top_of_nonempty hney).ne hy).elim
          | coe yval =>
            rw [hy] at hr₀_lt_y
            have hlt_real : (r₀ : ℝ) < yval := EReal.coe_lt_coe_iff.mp hr₀_lt_y
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_real
            have hq0 : (0 : ℚ) ≤ q := by
              have h0q : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt h0le hq1
              exact Rat.cast_nonneg.mp h0q.le
            refine ⟨⟨q, hq0⟩, ?_, ?_⟩
            · exact EReal.coe_lt_coe_iff.mpr hq1
            · exact EReal.coe_lt_coe_iff.mpr hq2
        obtain ⟨q, hq1, hq2⟩ := h_exists_q
        obtain ⟨φ, hTsub, hth_y⟩ := exists_formula_theta_eq M hfin y T hsame hsep
        have hy_sat : Satisfies M y (.L q φ) := by
          rw [satisfies_L]
          have hlow_y : M.thetaLower y (truthSet M φ) = M.thetaLower y T :=
            M.thetaLower_congr hth_y.symm
          rw [hlow_y]
          exact hq2.le
        have hx_sat : Satisfies M x (.L q φ) := (hxy (.L q φ)).mpr hy_sat
        rw [satisfies_L] at hx_sat
        have hlow_x : M.thetaLower x (truthSet M φ) ≤ ((r₀ : ℝ) : EReal) :=
          M.thetaLower_le_coe_of_mem (M.theta_mono hTsub hr₀)
        exact not_lt_of_ge (hx_sat.trans hlow_x) hq1
      exact le_antisymm
        (not_lt.mp (hnotlt (heq.symm hab) hne_b hne))
        (not_lt.mp (hnotlt hab hne hne_b))
    · have hne_b : ¬ (M.theta b T).Nonempty := fun h ↦ hne (hne_iff.mpr h)
      rw [M.thetaLower_of_empty (Set.not_nonempty_iff_eq_empty.mp hne),
        M.thetaLower_of_empty (Set.not_nonempty_iff_eq_empty.mp hne_b)]
  · let T : Set S := WeightedTransitionSystem.equivClass (ModalEquiv M) u
    obtain ⟨hsame, hsep⟩ := hsep_of u
    have hne_iff : (M.theta a T).Nonempty ↔ (M.theta b T).Nonempty := by
      have hdir : ∀ {x y : S}, ModalEquiv M x y →
          (M.theta x T).Nonempty → (M.theta y T).Nonempty := by
        intro x y hxy hne
        obtain ⟨φ, hTsub, hth_y⟩ := exists_formula_theta_eq M hfin y T hsame hsep
        have hsat_x : Satisfies M x (.L 0 φ) :=
          satisfies_L_zero_iff.mpr (hne.mono (M.theta_mono hTsub))
        have hsat_y : Satisfies M y (.L 0 φ) := (hxy (.L 0 φ)).mp hsat_x
        rw [satisfies_L_zero_iff, ← hth_y] at hsat_y
        exact hsat_y
      exact ⟨hdir hab, hdir (heq.symm hab)⟩
    by_cases hne : (M.theta a T).Nonempty
    · have hne_b : (M.theta b T).Nonempty := hne_iff.mp hne
      have hnotlt : ∀ {x y : S}, ModalEquiv M x y →
          (M.theta x T).Nonempty → (M.theta y T).Nonempty →
          ¬ (M.thetaUpper x T < M.thetaUpper y T) := by
        intro x y hxy hnex hney hlt
        obtain ⟨r₀, hr₀, hlt_r₀⟩ := (M.lt_thetaUpper_iff hney).mp hlt
        have h_exists_q : ∃ q : NNRat,
            M.thetaUpper x T < ((q : ℝ) : EReal) ∧ ((q : ℝ) : EReal) < ((r₀ : ℝ) : EReal) := by
          cases hx : M.thetaUpper x T with
          | bot =>
            exfalso
            obtain ⟨rx, hrx⟩ := hnex
            have hle := M.coe_le_thetaUpper_of_mem hrx
            rw [hx] at hle
            exact not_lt_of_ge hle (EReal.bot_lt_coe (rx : ℝ))
          | top =>
            rw [hx] at hlt_r₀
            exact (not_lt_of_ge le_top hlt_r₀).elim
          | coe xval =>
            rw [hx] at hlt_r₀
            have hlt_real : xval < (r₀ : ℝ) := EReal.coe_lt_coe_iff.mp hlt_r₀
            obtain ⟨rx, hrx⟩ := hnex
            have hx0 : (0 : ℝ) ≤ xval := by
              have hle := M.coe_le_thetaUpper_of_mem hrx
              rw [hx] at hle
              exact le_trans rx.2 (EReal.coe_le_coe_iff.mp hle)
            obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt_real
            have hq0 : (0 : ℚ) ≤ q := by
              have h0q : (0 : ℝ) < (q : ℝ) := lt_of_le_of_lt hx0 hq1
              exact Rat.cast_nonneg.mp h0q.le
            refine ⟨⟨q, hq0⟩, ?_, ?_⟩
            · exact EReal.coe_lt_coe_iff.mpr hq1
            · exact EReal.coe_lt_coe_iff.mpr hq2
        obtain ⟨q, hq1, hq2⟩ := h_exists_q
        obtain ⟨φ, hTsub, hth_x⟩ := exists_formula_theta_eq M hfin x T hsame hsep
        have hx_sat : Satisfies M x (.M q φ) := by
          rw [satisfies_M]
          have hup_x : M.thetaUpper x (truthSet M φ) = M.thetaUpper x T :=
            M.thetaUpper_congr hth_x.symm
          rw [hup_x]
          exact hq1.le
        have hy_sat : Satisfies M y (.M q φ) := (hxy (.M q φ)).mp hx_sat
        rw [satisfies_M] at hy_sat
        have hup_y : ((r₀ : ℝ) : EReal) ≤ M.thetaUpper y (truthSet M φ) :=
          M.coe_le_thetaUpper_of_mem (M.theta_mono hTsub hr₀)
        exact not_lt_of_ge (hup_y.trans hy_sat) hq2
      exact le_antisymm
        (not_lt.mp (hnotlt (heq.symm hab) hne_b hne))
        (not_lt.mp (hnotlt hab hne hne_b))
    · have hne_b : ¬ (M.theta b T).Nonempty := fun h ↦ hne (hne_iff.mpr h)
      rw [M.thetaUpper_of_empty (Set.not_nonempty_iff_eq_empty.mp hne),
        M.thetaUpper_of_empty (Set.not_nonempty_iff_eq_empty.mp hne_b)]

/-- Hennessy–Milner bisimulation invariance for image-finite WTSs: two states of an image-finite
WTS are generalized weighted bisimilar if and only if they satisfy the same modal formulae. -/
theorem generalizedBisimilar_iff_modalEquiv [Nonempty AP] (M : WeightedTransitionSystem AP S)
    (hfin : M.IsImageFinite) {s t : S} :
    M.GeneralizedBisimilar s t ↔ ModalEquiv M s t :=
  ⟨bisimulation_invariance_forward M, bisimulation_invariance_backward M hfin⟩

end BisimulationInvariance

/-! ### Non-Image-Finite Counterexample -/

section NonImageFiniteExample

/-- States `ℕ ∪ {ω, s, t}` of the non-image-finite counterexample WTS. -/
inductive InfBranchState where
  | fin : ℕ → InfBranchState
  | omega : InfBranchState
  | s : InfBranchState
  | t : InfBranchState
  deriving DecidableEq

/-- Transition predicate for `nonImageFiniteWTS`. -/
@[expose] def nonImageFiniteTrans (u : InfBranchState) (r : NNReal) (v : InfBranchState) : Prop :=
  match u, v with
  | .omega, .omega => r = 0
  | .fin (n + 1), .fin m => n = m ∧ r = 0
  | .s, .omega => r = 2
  | .t, .omega => r = 3
  | .s, .fin _ => r = 1 ∨ r = 4
  | .t, .fin _ => r = 1 ∨ r = 4
  | _, _ => False

/-- Non-image-finite WTS with transitions `ω --0--> ω`, `fin (n+1) --0--> fin n`, `s --2--> ω`,
`t --3--> ω`, and `s, t --1,4--> fin n` for every `n : ℕ`. -/
@[expose] def nonImageFiniteWTS : WeightedTransitionSystem PUnit.{1} InfBranchState where
  nonempty := ⟨.s⟩
  trans := nonImageFiniteTrans
  label _ := ∅

private lemma theta_nonImageFinite_omega (T : Set InfBranchState) :
    nonImageFiniteWTS.theta .omega T =
      @ite (Set NNReal) (.omega ∈ T) (Classical.propDecidable _) {0} ∅ := by
  classical
  ext w
  split_ifs with h
  · simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, -, htr⟩
      cases v with
      | omega => exact htr
      | fin _ => exact absurd htr False.elim
      | s => exact absurd htr False.elim
      | t => exact absurd htr False.elim
    · rintro rfl
      exact ⟨.omega, h, rfl⟩
  · simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, htr⟩
    cases v with
    | omega => exact h hv
    | fin _ => exact htr
    | s => exact htr
    | t => exact htr

private lemma theta_nonImageFinite_fin_succ (m : ℕ) (T : Set InfBranchState) :
    nonImageFiniteWTS.theta (.fin (m + 1)) T =
      @ite (Set NNReal) (.fin m ∈ T) (Classical.propDecidable _) {0} ∅ := by
  classical
  ext w
  split_ifs with h
  · simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, -, htr⟩
      cases v with
      | fin k => exact htr.2
      | omega => exact absurd htr False.elim
      | s => exact absurd htr False.elim
      | t => exact absurd htr False.elim
    · rintro rfl
      exact ⟨.fin m, h, ⟨rfl, rfl⟩⟩
  · simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_empty_iff_false, iff_false]
    rintro ⟨v, hv, htr⟩
    cases v with
    | fin k =>
      rcases htr with ⟨rfl, -⟩
      exact h hv
    | omega => exact htr
    | s => exact htr
    | t => exact htr

private lemma satisfies_omega_iff_fin_of_ge (φ : WeightedModalFormula PUnit.{1}) :
    ∀ n : ℕ, modalDepth φ ≤ n →
      (Satisfies nonImageFiniteWTS .omega φ ↔ Satisfies nonImageFiniteWTS (.fin n) φ) := by
  induction φ with
  | atom p =>
    intro n _
    simp [Satisfies, nonImageFiniteWTS]
  | neg φ ih =>
    intro n hn
    simp [ih n hn]
  | and φ ψ ih₁ ih₂ =>
    intro n hn
    simp only [modalDepth_and, max_le_iff] at hn
    simp [ih₁ n hn.1, ih₂ n hn.2]
  | L r φ ih =>
    intro n hn
    simp only [modalDepth_L] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hiff := ih m (by omega)
    have hth_om := theta_nonImageFinite_omega (truthSet nonImageFiniteWTS φ)
    have hth_fin := theta_nonImageFinite_fin_succ m (truthSet nonImageFiniteWTS φ)
    have hmem : .omega ∈ truthSet nonImageFiniteWTS φ ↔ .fin m ∈ truthSet nonImageFiniteWTS φ :=
      hiff
    classical
    rw [satisfies_L_iff, satisfies_L_iff, hth_om, hth_fin]
    by_cases hom : .omega ∈ truthSet nonImageFiniteWTS φ
    · have hfinm : .fin m ∈ truthSet nonImageFiniteWTS φ := hmem.mp hom
      simp [hom, hfinm]
    · have hfinm : .fin m ∉ truthSet nonImageFiniteWTS φ := fun h ↦ hom (hmem.mpr h)
      simp [hom, hfinm]
  | M r φ ih =>
    intro n hn
    simp only [modalDepth_M] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
    have hiff := ih m (by omega)
    have hth_om := theta_nonImageFinite_omega (truthSet nonImageFiniteWTS φ)
    have hth_fin := theta_nonImageFinite_fin_succ m (truthSet nonImageFiniteWTS φ)
    have hmem : .omega ∈ truthSet nonImageFiniteWTS φ ↔ .fin m ∈ truthSet nonImageFiniteWTS φ :=
      hiff
    classical
    rw [satisfies_M_iff, satisfies_M_iff, hth_om, hth_fin]
    by_cases hom : .omega ∈ truthSet nonImageFiniteWTS φ
    · have hfinm : .fin m ∈ truthSet nonImageFiniteWTS φ := hmem.mp hom
      simp [hom, hfinm]
    · have hfinm : .fin m ∉ truthSet nonImageFiniteWTS φ := fun h ↦ hom (hmem.mpr h)
      simp [hom, hfinm]

private lemma nonImageFinite_modalEquiv_s_t :
    ModalEquiv nonImageFiniteWTS .s .t := by
  intro φ
  induction φ with
  | atom p => simp [Satisfies, nonImageFiniteWTS]
  | neg φ ih => simp [ih]
  | and φ ψ ih₁ ih₂ => simp [ih₁, ih₂]
  | L r φ _ =>
    rw [satisfies_L_iff, satisfies_L_iff]
    have hs_iff :
        ((nonImageFiniteWTS.theta .s (truthSet nonImageFiniteWTS φ)).Nonempty ∧
          ∀ w ∈ nonImageFiniteWTS.theta .s (truthSet nonImageFiniteWTS φ), (r : NNReal) ≤ w) ↔
          (∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ) ∧ (r : NNReal) ≤ 1 := by
      constructor
      · rintro ⟨⟨w, v, hv, htr⟩, hbound⟩
        have hex : ∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ := by
          cases v with
          | fin n => exact ⟨n, hv⟩
          | omega => exact ⟨modalDepth φ, (satisfies_omega_iff_fin_of_ge φ _ le_rfl).mp hv⟩
          | s => exact absurd htr False.elim
          | t => exact absurd htr False.elim
        obtain ⟨n, hn⟩ := hex
        exact ⟨⟨n, hn⟩, hbound 1 ⟨.fin n, hn, Or.inl rfl⟩⟩
      · rintro ⟨⟨n, hn⟩, hr1⟩
        refine ⟨⟨1, .fin n, hn, Or.inl rfl⟩, ?_⟩
        intro w hw
        rcases hw with ⟨v, -, htr⟩
        cases v with
        | fin _ =>
          rcases htr with rfl | rfl
          · exact hr1
          · exact hr1.trans (by norm_num)
        | omega =>
          change w = 2 at htr
          rw [htr]
          exact hr1.trans (by norm_num)
        | s => exact absurd htr False.elim
        | t => exact absurd htr False.elim
    have ht_iff :
        ((nonImageFiniteWTS.theta .t (truthSet nonImageFiniteWTS φ)).Nonempty ∧
          ∀ w ∈ nonImageFiniteWTS.theta .t (truthSet nonImageFiniteWTS φ), (r : NNReal) ≤ w) ↔
          (∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ) ∧ (r : NNReal) ≤ 1 := by
      constructor
      · rintro ⟨⟨w, v, hv, htr⟩, hbound⟩
        have hex : ∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ := by
          cases v with
          | fin n => exact ⟨n, hv⟩
          | omega => exact ⟨modalDepth φ, (satisfies_omega_iff_fin_of_ge φ _ le_rfl).mp hv⟩
          | s => exact absurd htr False.elim
          | t => exact absurd htr False.elim
        obtain ⟨n, hn⟩ := hex
        exact ⟨⟨n, hn⟩, hbound 1 ⟨.fin n, hn, Or.inl rfl⟩⟩
      · rintro ⟨⟨n, hn⟩, hr1⟩
        refine ⟨⟨1, .fin n, hn, Or.inl rfl⟩, ?_⟩
        intro w hw
        rcases hw with ⟨v, -, htr⟩
        cases v with
        | fin _ =>
          rcases htr with rfl | rfl
          · exact hr1
          · exact hr1.trans (by norm_num)
        | omega =>
          change w = 3 at htr
          rw [htr]
          exact hr1.trans (by norm_num)
        | s => exact absurd htr False.elim
        | t => exact absurd htr False.elim
    exact hs_iff.trans ht_iff.symm
  | M r φ _ =>
    rw [satisfies_M_iff, satisfies_M_iff]
    have hs_iff :
        ((nonImageFiniteWTS.theta .s (truthSet nonImageFiniteWTS φ)).Nonempty ∧
          ∀ w ∈ nonImageFiniteWTS.theta .s (truthSet nonImageFiniteWTS φ), w ≤ (r : NNReal)) ↔
          (∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ) ∧ (4 : NNReal) ≤ (r : NNReal) := by
      constructor
      · rintro ⟨⟨w, v, hv, htr⟩, hbound⟩
        have hex : ∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ := by
          cases v with
          | fin n => exact ⟨n, hv⟩
          | omega => exact ⟨modalDepth φ, (satisfies_omega_iff_fin_of_ge φ _ le_rfl).mp hv⟩
          | s => exact absurd htr False.elim
          | t => exact absurd htr False.elim
        obtain ⟨n, hn⟩ := hex
        exact ⟨⟨n, hn⟩, hbound 4 ⟨.fin n, hn, Or.inr rfl⟩⟩
      · rintro ⟨⟨n, hn⟩, h4r⟩
        refine ⟨⟨4, .fin n, hn, Or.inr rfl⟩, ?_⟩
        intro w hw
        rcases hw with ⟨v, -, htr⟩
        cases v with
        | fin _ =>
          rcases htr with rfl | rfl
          · exact le_trans (by norm_num) h4r
          · exact h4r
        | omega =>
          change w = 2 at htr
          rw [htr]
          exact le_trans (by norm_num) h4r
        | s => exact absurd htr False.elim
        | t => exact absurd htr False.elim
    have ht_iff :
        ((nonImageFiniteWTS.theta .t (truthSet nonImageFiniteWTS φ)).Nonempty ∧
          ∀ w ∈ nonImageFiniteWTS.theta .t (truthSet nonImageFiniteWTS φ), w ≤ (r : NNReal)) ↔
          (∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ) ∧ (4 : NNReal) ≤ (r : NNReal) := by
      constructor
      · rintro ⟨⟨w, v, hv, htr⟩, hbound⟩
        have hex : ∃ n : ℕ, Satisfies nonImageFiniteWTS (.fin n) φ := by
          cases v with
          | fin n => exact ⟨n, hv⟩
          | omega => exact ⟨modalDepth φ, (satisfies_omega_iff_fin_of_ge φ _ le_rfl).mp hv⟩
          | s => exact absurd htr False.elim
          | t => exact absurd htr False.elim
        obtain ⟨n, hn⟩ := hex
        exact ⟨⟨n, hn⟩, hbound 4 ⟨.fin n, hn, Or.inr rfl⟩⟩
      · rintro ⟨⟨n, hn⟩, h4r⟩
        refine ⟨⟨4, .fin n, hn, Or.inr rfl⟩, ?_⟩
        intro w hw
        rcases hw with ⟨v, -, htr⟩
        cases v with
        | fin _ =>
          rcases htr with rfl | rfl
          · exact le_trans (by norm_num) h4r
          · exact h4r
        | omega =>
          change w = 3 at htr
          rw [htr]
          exact le_trans (by norm_num) h4r
        | s => exact absurd htr False.elim
        | t => exact absurd htr False.elim
    exact hs_iff.trans ht_iff.symm

private noncomputable def stepFormula : ℕ → WeightedModalFormula PUnit.{1}
  | 0 => top
  | k + 1 => .L 0 (stepFormula k)

private lemma omega_not_bisimilar_other (u : InfBranchState) (hu : u ≠ .omega) :
    ¬ nonImageFiniteWTS.GeneralizedBisimilar .omega u := by
  intro hbis
  have hmod : ModalEquiv nonImageFiniteWTS .omega u :=
    bisimulation_invariance_forward nonImageFiniteWTS hbis
  cases u with
  | omega => exact hu rfl
  | fin n =>
    have hom : ∀ k, Satisfies nonImageFiniteWTS .omega (stepFormula k) := by
      intro k
      induction k with
      | zero => simp [stepFormula]
      | succ k ih =>
        rw [stepFormula, satisfies_L_zero_iff]
        exact ⟨0, .omega, ih, rfl⟩
    have hfin_not : ∀ k, ¬ Satisfies nonImageFiniteWTS (.fin k) (stepFormula (k + 1)) := by
      intro k
      induction k with
      | zero =>
        rw [stepFormula, satisfies_L_zero_iff]
        rintro ⟨w, v, -, htr⟩
        cases v with
        | fin _ => exact absurd htr False.elim
        | omega => exact absurd htr False.elim
        | s => exact absurd htr False.elim
        | t => exact absurd htr False.elim
      | succ k ih =>
        rw [stepFormula, satisfies_L_zero_iff]
        rintro ⟨w, v, hv, htr⟩
        cases v with
        | fin _ =>
          rcases htr with ⟨rfl, -⟩
          exact ih hv
        | omega => exact absurd htr False.elim
        | s => exact absurd htr False.elim
        | t => exact absurd htr False.elim
    exact hfin_not n ((hmod (stepFormula (n + 1))).mp (hom (n + 1)))
  | s =>
    have hom : Satisfies nonImageFiniteWTS .omega (.M 0 top) := by
      rw [satisfies_M_iff]
      refine ⟨⟨0, .omega, by simp, rfl⟩, ?_⟩
      intro w hw
      rcases hw with ⟨v, -, htr⟩
      cases v with
      | omega => rw [show w = 0 from htr]; norm_num
      | fin _ => exact absurd htr False.elim
      | s => exact absurd htr False.elim
      | t => exact absurd htr False.elim
    have hs : Satisfies nonImageFiniteWTS .s (.M 0 top) := (hmod (.M 0 top)).mp hom
    rw [satisfies_M_iff] at hs
    have h20 := hs.2 2 ⟨.omega, by simp, rfl⟩
    norm_num at h20
  | t =>
    have hom : Satisfies nonImageFiniteWTS .omega (.M 0 top) := by
      rw [satisfies_M_iff]
      refine ⟨⟨0, .omega, by simp, rfl⟩, ?_⟩
      intro w hw
      rcases hw with ⟨v, -, htr⟩
      cases v with
      | omega => rw [show w = 0 from htr]; norm_num
      | fin _ => exact absurd htr False.elim
      | s => exact absurd htr False.elim
      | t => exact absurd htr False.elim
    have ht : Satisfies nonImageFiniteWTS .t (.M 0 top) := (hmod (.M 0 top)).mp hom
    rw [satisfies_M_iff] at ht
    have h30 := ht.2 3 ⟨.omega, by simp, rfl⟩
    norm_num at h30

/-- In `nonImageFiniteWTS`, states `s` and `t` satisfy the exact same formulae of
`WeightedModalFormula PUnit`, yet are not generalized weighted bisimilar (`s ≁ t`). -/
theorem nonImageFinite_modalEquiv_not_bisimilar :
    ModalEquiv nonImageFiniteWTS .s .t ∧ ¬ nonImageFiniteWTS.GeneralizedBisimilar .s .t := by
  refine ⟨nonImageFinite_modalEquiv_s_t, fun hst ↦ ?_⟩
  have hcls : WeightedTransitionSystem.equivClass nonImageFiniteWTS.GeneralizedBisimilar .omega =
      {.omega} := by
    ext u
    simp only [WeightedTransitionSystem.mem_equivClass_iff, Set.mem_singleton_iff]
    constructor
    · intro h
      by_contra hne
      exact omega_not_bisimilar_other u hne h
    · rintro rfl
      exact nonImageFiniteWTS.equivalence_generalizedBisimilar.refl .omega
  have hlow := nonImageFiniteWTS.isGeneralizedBisimulation_generalizedBisimilar.lower_eq hst .omega
  rw [hcls] at hlow
  have hs_th : nonImageFiniteWTS.theta .s {.omega} = {2} := by
    ext w
    simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl, htr⟩
      exact htr
    · rintro rfl
      exact ⟨.omega, rfl, rfl⟩
  have ht_th : nonImageFiniteWTS.theta .t {.omega} = {3} := by
    ext w
    simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨v, rfl, htr⟩
      exact htr
    · rintro rfl
      exact ⟨.omega, rfl, rfl⟩
  have hs2 : nonImageFiniteWTS.thetaLower .s {.omega} = (2 : EReal) := by
    have h2mem : (2 : NNReal) ∈ nonImageFiniteWTS.theta .s {.omega} := by rw [hs_th]; simp
    have hcoe2 : (((2 : NNReal) : ℝ) : EReal) = (2 : EReal) := by norm_cast
    apply le_antisymm
    · rw [← hcoe2]; exact nonImageFiniteWTS.thetaLower_le_coe_of_mem h2mem
    · rw [← hcoe2]
      refine (nonImageFiniteWTS.coe_le_thetaLower_iff (q := 2)).mpr ⟨⟨2, h2mem⟩, fun r hr ↦ ?_⟩
      rw [hs_th] at hr; rw [hr]
  have ht3 : nonImageFiniteWTS.thetaLower .t {.omega} = (3 : EReal) := by
    have h3mem : (3 : NNReal) ∈ nonImageFiniteWTS.theta .t {.omega} := by rw [ht_th]; simp
    have hcoe3 : (((3 : NNReal) : ℝ) : EReal) = (3 : EReal) := by norm_cast
    apply le_antisymm
    · rw [← hcoe3]; exact nonImageFiniteWTS.thetaLower_le_coe_of_mem h3mem
    · rw [← hcoe3]
      refine (nonImageFiniteWTS.coe_le_thetaLower_iff (q := 3)).mpr ⟨⟨3, h3mem⟩, fun r hr ↦ ?_⟩
      rw [ht_th] at hr; rw [hr]
  rw [hs2, ht3] at hlow
  have h23 : (2 : ℝ) = (3 : ℝ) := EReal.coe_eq_coe_iff.mp hlow
  norm_num at h23

/-- Variant of `nonImageFiniteWTS` omitting the weight-`4` transitions `s →⁴ fin n` and
`t →⁴ fin n` (retaining only `s →¹ fin n` and `t →¹ fin n`). -/
@[expose] def nonImageFiniteProseOnlyWTS : WeightedTransitionSystem PUnit.{1} InfBranchState where
  nonempty := ⟨.omega⟩
  trans u w v :=
    match u, v with
    | .omega, .omega => w = 0
    | .fin (n + 1), .fin m => m = n ∧ w = 0
    | .s, .omega => w = 2
    | .t, .omega => w = 3
    | .s, .fin _ => w = 1
    | .t, .fin _ => w = 1
    | _, _ => False
  label _ := ∅

/-- In `nonImageFiniteProseOnlyWTS` (without the weight-`4` transitions to `fin n`), states `s`
and `t` are distinguished by `M_2 ⊤` (`s ⊨ M_2 ⊤` while `t ⊭ M_2 ⊤`), so they are not modally
equivalent. -/
theorem not_modalEquiv_nonImageFiniteProseOnlyWTS :
    ¬ ModalEquiv nonImageFiniteProseOnlyWTS .s .t := by
  intro hmod
  have hs : Satisfies nonImageFiniteProseOnlyWTS .s (.M 2 top) := by
    rw [satisfies_M_iff]
    refine ⟨⟨2, .omega, by simp, rfl⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨v, -, htr⟩
    cases v with
    | omega => rw [show w = 2 from htr]; norm_num
    | fin _ => rw [show w = 1 from htr]; norm_num
    | s => exact False.elim htr
    | t => exact False.elim htr
  have ht : Satisfies nonImageFiniteProseOnlyWTS .t (.M 2 top) := (hmod (.M 2 top)).mp hs
  rw [satisfies_M_iff] at ht
  have h32 := ht.2 3 ⟨.omega, by simp, rfl⟩
  norm_num at h32

end NonImageFiniteExample

end WeightedModalFormula

end Papers.arxiv_1703_03346
