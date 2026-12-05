module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hans van Ditmarsch, Tim French,
   "Quantifying over Boolean announcements", arXiv:1712.05310, https://arxiv.org/abs/1712.05310,
   DOI: https://doi.org/10.46298/lmcs-18(1:20)2022. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_1712_05310.NormalForms

/-!
# Semantics and Basic Semantic Results for BAPAL

This module formalizes Sections 2.2, 2.3, and the first part of Section 2.4 of Hans van Ditmarsch
and Tim French, *Quantifying over boolean announcements* (`arXiv:1712.05310`, `3bapal.tex` lines
392–598):

* 1-to-1 recall of epistemic Kripke models (`EpistemicModel`), `Q`-restricted and full
  bisimulations (`bisimulation`), and `n`-bisimulations (`n-bisimulation`) from
  `PaperLib.EpistemicKripke`;
* BAPAL truth semantics (`Satisfies`, `truthSet`, `announce`, Definition `def.truthlyingpub`),
  validity, satisfiability, semantic equivalence, and modal equivalence (`ModEquiv`, `ModEquivN`);
* Bisimulation invariance of BAPAL (Lemma `bisimulation-preserves`) and announcement preservation
  (Corollary at `3bapal.tex:513-515`);
* `n`-bisimulation invariance (Lemma `lemma.nequiv`): both the counterexample
  `not_nBisimilar_modEquivN` for `d([φ]ψ) = max(d(φ), d(ψ))` on nested epistemic announcements
  and the sharp repaired theorem `NBisimilar.satisfies_iff` / `NBisimilar.modEquivAnnN` using
  additive announcement modal depth `Formula.annModalDepth` (which coincides with `modalDepth` on
  all epistemic and announcement-free `□`-formulas);
* Truth-preserving translation into arbitrary announcement normal form (Lemma `lem:aanf`);
* Semantic duality between necessity and possibility forms (Lemma `asdf`);
* BAPAL validities `(4)`, `(MK)`, and `(CR)` (Proposition at `3bapal.tex:583-589`).
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w w₁ w₂ w₃

/-- Recall of multi-agent S5 epistemic models (`3bapal.tex:395-396`) from
`PaperLib.EpistemicKripke`. -/
abbrev EpistemicModel (A : Type u) (P : Type v) (S : Type w) :=
  PaperLib.EpistemicKripke A P S

/-- Structural-recursion helper defining BAPAL satisfaction `M_s ⊨ φ` (`3bapal.tex:455-468`). -/
@[expose]
def Formula.Satisfies {A : Type u} {P : Type v} :
    Formula A P → ∀ {S : Type w}, EpistemicModel A P S → S → Prop
  | .atom p, _, M, s => s ∈ M.val p
  | .neg φ, _, M, s => ¬ φ.Satisfies M s
  | .and φ ψ, _, M, s => φ.Satisfies M s ∧ ψ.Satisfies M s
  | .know a φ, _, M, s => ∀ t, M.Rel a s t → φ.Satisfies M t
  | .ann φ ψ, _, M, s =>
      ∀ h : φ.Satisfies M s, ψ.Satisfies (M.restrict {t | φ.Satisfies M t}) ⟨s, h⟩
  | .box ψ, _, M, s =>
      ∀ φ₀ : BoolFormula P, ∀ h : φ₀.eval (fun p ↦ s ∈ M.val p),
        ψ.Satisfies (M.restrict {t | φ₀.eval (fun p ↦ t ∈ M.val p)}) ⟨s, h⟩

/-- Satisfaction relation `M_s ⊨ φ` for BAPAL (Definition `def.truthlyingpub`). -/
@[expose]
def EpistemicKripke.Satisfies {A : Type u} {P : Type v} {S : Type w}
    (M : EpistemicModel A P S) (s : S) (φ : Formula A P) : Prop :=
  φ.Satisfies M s

/-- Truth set `⟦φ⟧_M = {s ∈ S | M_s ⊨ φ}` of `φ` in model `M` (`3bapal.tex:467`). -/
@[expose]
def EpistemicKripke.truthSet {A : Type u} {P : Type v} {S : Type w}
    (M : EpistemicModel A P S) (φ : Formula A P) : Set S :=
  {s | EpistemicKripke.Satisfies M s φ}

/-- Announced submodel `M^φ`, obtained by restricting `M` to `⟦φ⟧_M` (`3bapal.tex:467`). -/
@[expose]
def EpistemicKripke.announce {A : Type u} {P : Type v} {S : Type w}
    (M : EpistemicModel A P S) (φ : Formula A P) :
    EpistemicModel A P (EpistemicKripke.truthSet M φ) :=
  M.restrict (EpistemicKripke.truthSet M φ)

section SemanticsAPI

variable {A : Type u} {P : Type v} {S : Type w}

@[simp]
lemma EpistemicKripke.mem_truthSet_iff (M : EpistemicModel A P S) (s : S) (φ : Formula A P) :
    s ∈ (EpistemicKripke.truthSet M) φ ↔ (EpistemicKripke.Satisfies M) s φ := by rfl

/-- Unfolding identity `M.announce φ = M.restrict (M.truthSet φ)`. -/
lemma EpistemicKripke.announce_eq_restrict (M : EpistemicModel A P S) (φ : Formula A P) :
    (EpistemicKripke.announce M) φ = M.restrict ((EpistemicKripke.truthSet M) φ) := by rfl

@[simp]
lemma EpistemicKripke.satisfies_atom (M : EpistemicModel A P S) (s : S) (p : P) :
    (EpistemicKripke.Satisfies M) s (.atom p) ↔ s ∈ M.val p := by rfl

@[simp]
lemma EpistemicKripke.satisfies_neg (M : EpistemicModel A P S) (s : S) (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s φ.neg ↔ ¬ (EpistemicKripke.Satisfies M) s φ := by rfl

@[simp]
lemma EpistemicKripke.satisfies_and (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (φ.and ψ) ↔
      (EpistemicKripke.Satisfies M) s φ ∧ (EpistemicKripke.Satisfies M) s ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfies_know (M : EpistemicModel A P S) (s : S) (a : A) (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.know a φ) ↔ ∀ t, M.Rel a s t →
      (EpistemicKripke.Satisfies M) t φ := by rfl

@[simp]
lemma EpistemicKripke.satisfies_ann (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.ann φ ψ) ↔
      ∀ h : (EpistemicKripke.Satisfies M) s φ,
        (EpistemicKripke.Satisfies ((EpistemicKripke.announce M) φ)) ⟨s, h⟩ ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfies_boolFormula (M : EpistemicModel A P S) (s : S)
    (φ₀ : BoolFormula P) : (EpistemicKripke.Satisfies M) s φ₀.toFormula ↔
      φ₀.eval (fun p ↦ s ∈ M.val p) := by
  induction φ₀ with
  | atom _ => rfl
  | neg _ ih => exact not_congr ih
  | and _ _ ih₁ ih₂ => exact and_congr ih₁ ih₂

/-- Embedded epistemic formulas agree with `PaperLib.EpistemicKripke.SatisfiesEl`. -/
@[simp]
lemma EpistemicKripke.satisfies_embedEpistemic (M : EpistemicModel A P S) (s : S)
    (φ : EpistemicFormula A P) :
    (EpistemicKripke.Satisfies M) s (embedEpistemic φ) ↔ M.SatisfiesEl s φ := by
  induction φ generalizing s with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih s)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | know _ _ ih => exact forall₂_congr fun t _ ↦ ih t

/-- Truth set of an embedded boolean formula. -/
lemma EpistemicKripke.truthSet_boolFormula (M : EpistemicModel A P S) (φ₀ : BoolFormula P) :
    (EpistemicKripke.truthSet M) φ₀.toFormula = {t | φ₀.eval (fun p ↦ t ∈ M.val p)} := by
  ext t
  exact (EpistemicKripke.satisfies_boolFormula M) t φ₀

private lemma satisfies_restrict_eq {M : EpistemicModel A P S} {T₁ T₂ : Set S}
    (hT : T₁ = T₂) (s : S) (ψ : Formula A P) :
    (∀ h : s ∈ T₁, (EpistemicKripke.Satisfies (M.restrict T₁)) ⟨s, h⟩ ψ) ↔
      (∀ h : s ∈ T₂, (EpistemicKripke.Satisfies (M.restrict T₂)) ⟨s, h⟩ ψ) := by
  subst hT
  exact Iff.rfl

/-- Semantic clause for `□ψ` (`3bapal.tex:465`): `M_s ⊨ □ψ` iff `M_s ⊨ [φ₀]ψ` for all boolean
`φ₀`. -/
@[simp]
lemma EpistemicKripke.satisfies_box (M : EpistemicModel A P S) (s : S) (ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.box ψ) ↔
      ∀ φ₀ : BoolFormula P, (EpistemicKripke.Satisfies M) s (.ann φ₀.toFormula ψ) :=
  forall_congr' fun φ₀ ↦ satisfies_restrict_eq ((EpistemicKripke.truthSet_boolFormula M) φ₀).symm s
    ψ

/-- Characterization of `M_s ⊨ □ψ` quantifying over `IsPropositional` formulas. -/
lemma EpistemicKripke.satisfies_box_iff_isPropositional (M : EpistemicModel A P S) (s : S)
    (ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.box ψ) ↔
      ∀ φ₀ : Formula A P, φ₀.IsPropositional → (EpistemicKripke.Satisfies M) s (.ann φ₀ ψ) := by
  rw [satisfies_box]
  exact ⟨fun h _ hp ↦ by rcases hp.exists_boolFormula with ⟨χ, rfl⟩; exact h χ,
    fun h φ₀ ↦ h φ₀.toFormula φ₀.isPropositional_toFormula⟩

@[simp]
lemma EpistemicKripke.satisfies_imp (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (φ.imp ψ) ↔ ((EpistemicKripke.Satisfies M) s φ →
      (EpistemicKripke.Satisfies M) s ψ) := by
  change ¬ ((EpistemicKripke.Satisfies M) s φ ∧ ¬ (EpistemicKripke.Satisfies M) s ψ) ↔ _
  simp only [not_and, Classical.not_not]

@[simp]
lemma EpistemicKripke.satisfies_or (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (φ.or ψ) ↔
      (EpistemicKripke.Satisfies M) s φ ∨ (EpistemicKripke.Satisfies M) s ψ := by
  change ¬ (¬ (EpistemicKripke.Satisfies M) s φ ∧ ¬ (EpistemicKripke.Satisfies M) s ψ) ↔ _
  tauto

@[simp]
lemma EpistemicKripke.satisfies_iff (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (φ.iff ψ) ↔ ((EpistemicKripke.Satisfies M) s φ ↔
      (EpistemicKripke.Satisfies M) s ψ) := by
  change (EpistemicKripke.Satisfies M) s ((φ.imp ψ).and (ψ.imp φ)) ↔ _
  simp only [satisfies_and, satisfies_imp, iff_iff_implies_and_implies]

@[simp]
lemma EpistemicKripke.satisfies_hatK (M : EpistemicModel A P S) (s : S) (a : A)
    (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.hatK a φ) ↔
      ∃ t, M.Rel a s t ∧ (EpistemicKripke.Satisfies M) t φ := by
  change ¬ (EpistemicKripke.Satisfies M) s (.know a φ.neg) ↔ _
  simp only [satisfies_know, satisfies_neg, not_forall, Classical.not_not, exists_prop]

@[simp]
lemma EpistemicKripke.satisfies_diaAnn (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.diaAnn φ ψ) ↔
      ∃ h : (EpistemicKripke.Satisfies M) s φ,
        (EpistemicKripke.Satisfies ((EpistemicKripke.announce M) φ)) ⟨s, h⟩ ψ := by
  change ¬ (EpistemicKripke.Satisfies M) s (.ann φ ψ.neg) ↔ _
  simp only [satisfies_ann, satisfies_neg, not_forall, Classical.not_not]

@[simp]
lemma EpistemicKripke.satisfies_dia (M : EpistemicModel A P S) (s : S) (ψ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.dia ψ) ↔
      ∃ φ₀ : BoolFormula P, (EpistemicKripke.Satisfies M) s (.diaAnn φ₀.toFormula ψ) := by
  change ¬ (EpistemicKripke.Satisfies M) s (.box ψ.neg) ↔ _
  simp only [satisfies_box, satisfies_ann, satisfies_neg, satisfies_diaAnn, not_forall,
    Classical.not_not]

@[simp]
lemma EpistemicKripke.satisfies_topOf (M : EpistemicModel A P S) (s : S) (p : P) :
    (EpistemicKripke.Satisfies M) s (.topOf p) := by
  change (EpistemicKripke.Satisfies M) s ((Formula.atom p).imp (.atom p))
  rw [satisfies_imp]
  exact id

@[simp]
lemma EpistemicKripke.satisfies_top [Inhabited P] (M : EpistemicModel A P S) (s : S) :
    (EpistemicKripke.Satisfies M) s .top :=
  (EpistemicKripke.satisfies_topOf M) s default

@[simp]
lemma EpistemicKripke.satisfies_botOf (M : EpistemicModel A P S) (s : S) (p : P) :
    ¬ (EpistemicKripke.Satisfies M) s (.botOf p) := by
  change ¬ (EpistemicKripke.Satisfies M) s (Formula.topOf p).neg
  simp

@[simp]
lemma EpistemicKripke.satisfies_bot [Inhabited P] (M : EpistemicModel A P S) (s : S) :
    ¬ (EpistemicKripke.Satisfies M) s .bot :=
  (EpistemicKripke.satisfies_botOf M) s default

end SemanticsAPI

section Validity

variable {A : Type u} {P : Type v}

/-- Formula validity `⊨ φ` (`3bapal.tex:470`) across all epistemic models with state domain in
universe `w`. -/
@[expose]
def Formula.Valid (φ : Formula A P) : Prop :=
  ∀ {S : Type w} (M : EpistemicModel A P S) (s : S), (EpistemicKripke.Satisfies M) s φ

/-- Formula satisfiability across epistemic models with state domain in universe `w`. -/
@[expose]
def Formula.Satisfiable (φ : Formula A P) : Prop :=
  ∃ (S : Type w) (M : EpistemicModel A P S) (s : S), (EpistemicKripke.Satisfies M) s φ

/-- Semantic equivalence of formulas across all epistemic models with domain in universe `w`. -/
@[expose]
def Formula.SemEquiv (φ ψ : Formula A P) : Prop :=
  ∀ {S : Type w} (M : EpistemicModel A P S) (s : S), (EpistemicKripke.Satisfies M) s φ ↔
    (EpistemicKripke.Satisfies M) s ψ

/-- Modal equivalence `M_s ≡ N_{s'}` (`3bapal.tex:470`): pointed models satisfy the same BAPAL
formulas. -/
@[expose]
def EpistemicKripke.ModEquiv {S : Type w₁} {S' : Type w₂}
    (M : EpistemicModel A P S) (s : S) (N : EpistemicModel A P S') (s' : S') : Prop :=
  ∀ φ : Formula A P, (EpistemicKripke.Satisfies M) s φ ↔ (EpistemicKripke.Satisfies N) s' φ

/-- `n`-modal equivalence `M_s ≡^n N_{s'}` (`3bapal.tex:470`) for formulas with `modalDepth ≤ n`. -/
@[expose]
def EpistemicKripke.ModEquivN {S : Type w₁} {S' : Type w₂}
    (n : ℕ) (M : EpistemicModel A P S) (s : S) (N : EpistemicModel A P S') (s' : S') : Prop :=
  ∀ φ : Formula A P, φ.modalDepth ≤ n →
    ((EpistemicKripke.Satisfies M) s φ ↔ (EpistemicKripke.Satisfies N) s' φ)

/-- `φ` is valid iff `¬φ` is unsatisfiable. -/
lemma Formula.valid_iff_not_satisfiable_neg (φ : Formula A P) :
    Formula.Valid.{u, v, w} φ ↔ ¬ Formula.Satisfiable.{u, v, w} φ.neg := by
  simp [Valid, Satisfiable]

/-- `φ` and `ψ` are semantically equivalent iff `φ ↔ ψ` is valid. -/
lemma Formula.semEquiv_iff_valid_iff (φ ψ : Formula A P) :
    Formula.SemEquiv.{u, v, w} φ ψ ↔ Formula.Valid.{u, v, w} (φ.iff ψ) := by
  simp [SemEquiv, Valid]

end Validity

section BisimulationInvariance

variable {A : Type u} {P : Type v}

/-- Bisimulation invariance of BAPAL (Lemma `bisimulation-preserves`, `3bapal.tex:483-485`):
bisimilar pointed models across arbitrary state universes satisfy the same formulas. -/
theorem EpistemicKripke.Bisimilar.satisfies_iff {S : Type w₁} {S' : Type w₂}
    {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.Bisimilar M s N s') (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s φ ↔ (EpistemicKripke.Satisfies N) s' φ := by
  induction φ generalizing S S' with
  | atom p =>
    rcases h with ⟨R, hR, hrs⟩
    exact hR.atoms hrs p (Set.mem_univ p)
  | neg _ ih =>
    simp only [EpistemicKripke.satisfies_neg]
    exact not_congr (ih h)
  | and _ _ ih₁ ih₂ =>
    simp only [EpistemicKripke.satisfies_and]
    exact and_congr (ih₁ h) (ih₂ h)
  | know a _ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [EpistemicKripke.satisfies_know]
    refine ⟨fun hM t' ht' ↦ ?_, fun hN t ht ↦ ?_⟩
    · rcases hR.back hrs a t' ht' with ⟨t, ht, htt'⟩
      exact (ih ⟨R, hR, htt'⟩).mp (hM t ht)
    · rcases hR.forth hrs a t ht with ⟨t', ht', htt'⟩
      exact (ih ⟨R, hR, htt'⟩).mpr (hN t' ht')
  | ann φ ψ ih₁ ih₂ =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    have hagree : ∀ ⦃t t'⦄, R t t' →
      (t ∈ (EpistemicKripke.truthSet M) φ ↔ t' ∈ (EpistemicKripke.truthSet N) φ) :=
      fun _ _ htt' ↦ ih₁ ⟨R, hR, htt'⟩
    exact ⟨fun hM hNφ ↦ (ih₂ (EpistemicKripke.bisimilar_restrict_of_agree hR hagree hrs
        ((hagree hrs).mpr hNφ) hNφ)).mp (hM ((hagree hrs).mpr hNφ)),
      fun hN hMφ ↦ (ih₂ (EpistemicKripke.bisimilar_restrict_of_agree hR hagree hrs hMφ
        ((hagree hrs).mp hMφ))).mpr (hN ((hagree hrs).mp hMφ))⟩
  | box ψ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_ann,
      EpistemicKripke.announce_eq_restrict]
    have hagree : ∀ (φ₀ : BoolFormula P) ⦃t t'⦄, R t t' →
        (t ∈ (EpistemicKripke.truthSet M) φ₀.toFormula ↔
          t' ∈ (EpistemicKripke.truthSet N) φ₀.toFormula) := fun φ₀ _ _ htt' ↦ by
      simp only [EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_boolFormula]
      exact BoolFormula.eval_congr φ₀ fun p _ ↦ hR.atoms htt' p (Set.mem_univ p)
    exact ⟨fun hM φ₀ hNφ ↦ (ih (EpistemicKripke.bisimilar_restrict_of_agree hR (hagree φ₀) hrs
        ((hagree φ₀ hrs).mpr hNφ) hNφ)).mp (hM φ₀ ((hagree φ₀ hrs).mpr hNφ)),
      fun hN φ₀ hMφ ↦ (ih (EpistemicKripke.bisimilar_restrict_of_agree hR (hagree φ₀) hrs hMφ
        ((hagree φ₀ hrs).mp hMφ))).mpr (hN φ₀ ((hagree φ₀ hrs).mp hMφ))⟩

/-- Bisimilar pointed models are modally equivalent (`M_s ↔ N_{s'} → M_s ≡ N_{s'}`, Lemma
`bisimulation-preserves`). -/
theorem EpistemicKripke.Bisimilar.modEquiv {S : Type w₁} {S' : Type w₂}
    {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.Bisimilar M s N s') : EpistemicKripke.ModEquiv M s N s' :=
  fun φ ↦ (EpistemicKripke.Bisimilar.satisfies_iff h) φ

/-- Bisimulation preservation under public announcement (Corollary at `3bapal.tex:513-515`): if
`M_s ⊨ φ` and `M_s ↔ N_{s'}`, then `M_s^φ ↔ N_{s'}^φ`. -/
theorem EpistemicKripke.Bisimilar.announce {S : Type w₁} {S' : Type w₂}
    {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (φ : Formula A P) (h : EpistemicKripke.Bisimilar M s N s')
      (hs : (EpistemicKripke.Satisfies M) s φ) :
    EpistemicKripke.Bisimilar ((EpistemicKripke.announce M) φ) ⟨s,
      hs⟩ ((EpistemicKripke.announce N) φ)
      ⟨s', ((EpistemicKripke.Bisimilar.satisfies_iff h) φ).mp hs⟩ := by
  rcases h with ⟨R, hR, hrs⟩
  exact EpistemicKripke.bisimilar_restrict_of_agree hR
    (fun _ _ htt' ↦ EpistemicKripke.Bisimilar.satisfies_iff ⟨R, hR, htt'⟩ φ)
    hrs hs ((EpistemicKripke.Bisimilar.satisfies_iff ⟨R, hR, hrs⟩ φ).mp hs)

/-- Additive announcement modal depth `d_A(φ)` (`d_A([φ]ψ) = d_A(φ) + d_A(ψ)`), which agrees with
`Formula.modalDepth` on epistemic and announcement-free BAPAL formulas. -/
@[expose, simp]
def Formula.annModalDepth : Formula A P → ℕ
  | .atom _ => 0
  | .neg φ => φ.annModalDepth
  | .and φ ψ => max φ.annModalDepth ψ.annModalDepth
  | .know _ φ => φ.annModalDepth + 1
  | .ann φ ψ => φ.annModalDepth + ψ.annModalDepth
  | .box φ => φ.annModalDepth

/-- `Formula.modalDepth` is bounded by `Formula.annModalDepth`. -/
lemma Formula.modalDepth_le_annModalDepth (φ : Formula A P) :
    φ.modalDepth ≤ φ.annModalDepth := by
  induction φ with
  | atom _ => exact le_rfl
  | neg _ ih | box _ ih => exact ih
  | and _ _ ih₁ ih₂ => exact max_le_max ih₁ ih₂
  | know _ _ ih => exact Nat.add_le_add_right ih 1
  | ann _ _ _ _ => calc max _ _ ≤ _ + _ := by omega

/-- On epistemic formulas, `annModalDepth` equals `modalDepth`. -/
lemma Formula.IsEpistemic.annModalDepth_eq_modalDepth {φ : Formula A P} (h : φ.IsEpistemic) :
    φ.annModalDepth = φ.modalDepth := by
  induction h <;> simp_all

private lemma nBisimilar_restrict_shift {S : Type w₁} {S' : Type w₂}
    {M : EpistemicModel A P S} {N : EpistemicModel A P S'} {T : Set S} {T' : Set S'}
    {R : S → S' → Prop} {k m : ℕ}
    (hagree : ∀ ⦃j⦄, k ≤ j → j ≤ k + m → ∀ ⦃t t'⦄,
      EpistemicKripke.IsQNBisimulation Set.univ M N R j t t' → (t ∈ T ↔ t' ∈ T'))
    {s : S} {s' : S'} (h : EpistemicKripke.IsQNBisimulation Set.univ M N R (k + m) s s')
    (hs : s ∈ T) (hs' : s' ∈ T') :
    EpistemicKripke.IsQNBisimulation Set.univ (M.restrict T) (N.restrict T')
      (fun x y ↦ R x.1 y.1) m ⟨s, hs⟩ ⟨s', hs'⟩ := by
  induction m generalizing s s' with
  | zero => exact ⟨h.rel_mem, h.atoms⟩
  | succ m ih =>
    have hsucc : k + (m + 1) = (k + m) + 1 := by omega
    rw [hsucc] at h
    refine ⟨h.1, h.2.1, fun a t ht ↦ ?_, fun a t' ht' ↦ ?_⟩
    · rcases h.2.2.1 a t.1 ht with ⟨t', ht', hrec⟩
      have ht'T := (hagree (Nat.le_add_right k m) (by omega) hrec).mp t.2
      exact ⟨⟨t', ht'T⟩, ht', ih (fun _ hj₁ _ _ _ h₁₂ ↦ hagree hj₁ (by omega) h₁₂) hrec t.2 ht'T⟩
    · rcases h.2.2.2 a t'.1 ht' with ⟨t, ht, hrec⟩
      have htT := (hagree (Nat.le_add_right k m) (by omega) hrec).mpr t'.2
      exact ⟨⟨t, htT⟩, ht, ih (fun _ hj₁ _ _ _ h₁₂ ↦ hagree hj₁ (by omega) h₁₂) hrec htT t'.2⟩

/-- `n`-bisimulation invariance of BAPAL (repaired Lemma `lemma.nequiv`, `3bapal.tex:517-519`): if
`M_s ↔^n N_{s'}` and `φ.annModalDepth ≤ n`, then `M_s ⊨ φ ↔ N_{s'} ⊨ φ`. -/
theorem EpistemicKripke.NBisimilar.satisfies_iff {S : Type w₁} {S' : Type w₂}
    {n : ℕ} {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.NBisimilar n M s N s') {φ : Formula A P} (hd : φ.annModalDepth ≤ n) :
    (EpistemicKripke.Satisfies M) s φ ↔ (EpistemicKripke.Satisfies N) s' φ := by
  induction φ generalizing S S' n with
  | atom p =>
    rcases h with ⟨R, hR⟩
    exact hR.atoms p (Set.mem_univ p)
  | neg _ ih =>
    simp only [EpistemicKripke.satisfies_neg]
    exact not_congr (ih h hd)
  | and _ _ ih₁ ih₂ =>
    simp only [Formula.annModalDepth, max_le_iff] at hd
    exact and_congr (ih₁ h hd.1) (ih₂ h hd.2)
  | know a _ ih =>
    cases n with
    | zero => simp at hd
    | succ n =>
      have hd' := Nat.le_of_succ_le_succ hd
      rcases h with ⟨R, hR⟩
      simp only [EpistemicKripke.satisfies_know]
      refine ⟨fun hM t' ht' ↦ ?_, fun hN t ht ↦ ?_⟩
      · rcases hR.2.2.2 a t' ht' with ⟨t, ht, hrec⟩
        exact (ih ⟨R, hrec⟩ hd').mp (hM t ht)
      · rcases hR.2.2.1 a t ht with ⟨t', ht', hrec⟩
        exact (ih ⟨R, hrec⟩ hd').mpr (hN t' ht')
  | ann φ ψ ih₁ ih₂ =>
    simp only [Formula.annModalDepth] at hd
    rcases h with ⟨R, hR⟩
    have hR' := hR.of_le hd
    have hagree : ∀ ⦃j⦄, φ.annModalDepth ≤ j → j ≤ φ.annModalDepth + ψ.annModalDepth →
        ∀ ⦃t t'⦄, EpistemicKripke.IsQNBisimulation Set.univ M N R j t t' →
          (t ∈ (EpistemicKripke.truthSet M) φ ↔ t' ∈ (EpistemicKripke.truthSet N) φ) :=
      fun _ hj _ _ _ htt' ↦ ih₁ ⟨R, htt'⟩ hj
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    exact ⟨fun hM hNφ ↦
        have hMφ := (ih₁ ⟨R, hR⟩ (by omega)).mpr hNφ
        (ih₂ ⟨_, nBisimilar_restrict_shift hagree hR' hMφ hNφ⟩ le_rfl).mp (hM hMφ),
      fun hN hMφ ↦
        have hNφ := (ih₁ ⟨R, hR⟩ (by omega)).mp hMφ
        (ih₂ ⟨_, nBisimilar_restrict_shift hagree hR' hMφ hNφ⟩ le_rfl).mpr (hN hNφ)⟩
  | box ψ ih =>
    rcases h with ⟨R, hR⟩
    simp only [EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_ann,
      EpistemicKripke.announce_eq_restrict]
    have hagree : ∀ (φ₀ : BoolFormula P) ⦃j⦄, 0 ≤ j → j ≤ 0 + n → ∀ ⦃t t'⦄,
        EpistemicKripke.IsQNBisimulation Set.univ M N R j t t' →
          (t ∈ (EpistemicKripke.truthSet M) φ₀.toFormula ↔
            t' ∈ (EpistemicKripke.truthSet N) φ₀.toFormula) :=
      fun φ₀ _ _ _ _ _ htt' ↦ by
        simp only [EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_boolFormula]
        exact BoolFormula.eval_congr φ₀ fun p _ ↦ htt'.atoms p (Set.mem_univ p)
    have hR0 : EpistemicKripke.IsQNBisimulation Set.univ M N R (0 + n) s s' := by simpa using hR
    exact ⟨fun hM φ₀ hNφ ↦
        have hMφ := (hagree φ₀ (Nat.zero_le _) le_rfl hR0).mpr hNφ
        (ih ⟨_, nBisimilar_restrict_shift (hagree φ₀) hR0 hMφ hNφ⟩ hd).mp (hM φ₀ hMφ),
      fun hN φ₀ hMφ ↦
        have hNφ := (hagree φ₀ (Nat.zero_le _) le_rfl hR0).mp hMφ
        (ih ⟨_, nBisimilar_restrict_shift (hagree φ₀) hR0 hMφ hNφ⟩ hd).mpr (hN φ₀ hNφ)⟩

/-- For epistemic formulas, `n`-bisimilarity preserves truth up to `modalDepth ≤ n`. -/
theorem EpistemicKripke.NBisimilar.satisfies_iff_of_isEpistemic {S : Type w₁} {S' : Type w₂}
    {n : ℕ} {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.NBisimilar n M s N s') {φ : Formula A P}
    (hepi : φ.IsEpistemic) (hd : φ.modalDepth ≤ n) : (EpistemicKripke.Satisfies M) s φ ↔
      (EpistemicKripke.Satisfies N) s' φ :=
  (EpistemicKripke.NBisimilar.satisfies_iff h) (hepi.annModalDepth_eq_modalDepth.symm ▸ hd)

/-- `n`-modal equivalence with respect to `Formula.annModalDepth`. -/
@[expose]
def EpistemicKripke.ModEquivAnnN {S : Type w₁} {S' : Type w₂}
    (n : ℕ) (M : EpistemicModel A P S) (s : S) (N : EpistemicModel A P S') (s' : S') : Prop :=
  ∀ φ : Formula A P, φ.annModalDepth ≤ n →
    ((EpistemicKripke.Satisfies M) s φ ↔ (EpistemicKripke.Satisfies N) s' φ)

/-- `n`-bisimilar pointed models satisfy the same formulas of `annModalDepth ≤ n`. -/
theorem EpistemicKripke.NBisimilar.modEquivAnnN {S : Type w₁} {S' : Type w₂}
    {n : ℕ} {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.NBisimilar n M s N s') : EpistemicKripke.ModEquivAnnN n M s N s' :=
  fun _ hd ↦ (EpistemicKripke.NBisimilar.satisfies_iff h) hd

/-- Counterexample to the literal `max`-depth statement of Lemma `lemma.nequiv`
(`3bapal.tex:517-519`): over any `[Nontrivial A]` and `[Nontrivial P]`, there exist `1`-bisimilar
pointed epistemic models `M` and `N` separated by `[K_a q](K_b p)` of `modalDepth = 1`. -/
theorem not_nBisimilar_modEquivN [Nontrivial A] [Nontrivial P] :
    ∃ (M : EpistemicModel A P (Option Bool)) (N : EpistemicModel A P Bool)
      (φ : Formula A P),
      EpistemicKripke.NBisimilar 1 M (some false) N false ∧
      φ.modalDepth ≤ 1 ∧ (EpistemicKripke.Satisfies M) (some false) φ ∧
        ¬ (EpistemicKripke.Satisfies N) false φ := by
  classical
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  rcases exists_pair_ne P with ⟨p, q, hpq⟩
  let M : EpistemicModel A P (Option Bool) :=
    EpistemicKripke.ofEquiv
      (fun c x y ↦
        if c = a then (x = some false ↔ y = some false)
        else if c = b then (x = none ↔ y = none)
        else x = y)
      (fun c ↦ by
        split_ifs <;> exact ⟨fun _ ↦ by rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
      (fun r ↦ if r = p then {x | x = some false} else if r = q then {x | x ≠ none} else ∅)
  let N : EpistemicModel A P Bool :=
    EpistemicKripke.ofEquiv
      (fun c x y ↦ if c = a then x = y else if c = b then True else x = y)
      (fun c ↦ by
        split_ifs
        · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
        · exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
        · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
      (fun r ↦ if r = p then {x | x = false} else if r = q then Set.univ else ∅)
  let φ : Formula A P := .ann (.know a (.atom q)) (.know b (.atom p))
  have hval : ∀ (b₀ : Bool) (r : P), (some b₀ ∈ M.val r ↔ b₀ ∈ N.val r) := by
    intro b₀ r
    by_cases hrp : r = p
    · subst hrp
      cases b₀ <;> simp [M, N]
    · by_cases hrq : r = q
      · subst hrq
        simp [M, N, hrp]
      · simp [M, N, hrp, hrq]
  refine ⟨M, N, φ, ⟨fun x y ↦ x = some y, rfl, fun r _ ↦ hval false r, ?_, ?_⟩,
    by simp [φ], ?_, ?_⟩
  · intro c t ht
    by_cases hca : c = a
    · subst hca
      have ht' : t = some false := by simpa [M] using ht
      subst ht'
      exact ⟨false, by simp [N], rfl, fun r _ ↦ hval false r⟩
    · by_cases hcb : c = b
      · subst hcb
        cases t with
        | none => simp [M, hab.symm] at ht
        | some b₀ => exact ⟨b₀, by simp [N, hab.symm], rfl, fun r _ ↦ hval b₀ r⟩
      · have ht' : some false = t := by simpa [M, hca, hcb] using ht
        subst ht'
        exact ⟨false, by simp [N, hca, hcb], rfl, fun r _ ↦ hval false r⟩
  · intro c t' ht'
    by_cases hca : c = a
    · subst hca
      have ht'' : false = t' := by simpa [N] using ht'
      subst ht''
      exact ⟨some false, by simp [M], rfl, fun r _ ↦ hval false r⟩
    · by_cases hcb : c = b
      · subst hcb
        exact ⟨some t', by simp [M, hab.symm], rfl, fun r _ ↦ hval t' r⟩
      · have ht'' : false = t' := by simpa [N, hca, hcb] using ht'
        subst ht''
        exact ⟨some false, by simp [M, hca, hcb], rfl, fun r _ ↦ hval false r⟩
  · rintro _ ⟨t, htφ⟩ ht
    cases t with
    | none => simp [M, hab.symm] at ht
    | some b₀ =>
      cases b₀
      · change some false ∈ M.val p
        simp [M]
      · exfalso
        have hnone : none ∈ M.val q := htφ none (by simp [M])
        simp [M, hpq.symm] at hnone
  · intro hN
    have hq_all : ∀ u : Bool, (EpistemicKripke.Satisfies N) u (.know a (.atom q)) :=
      fun _ v _ ↦ by
        change v ∈ N.val q
        simp [N, hpq.symm]
    have hfalse : true ∈ N.val p :=
      hN (hq_all false) ⟨true, hq_all true⟩ (by simp [N, hab.symm])
    simp [N] at hfalse

end BisimulationInvariance

section AanfTranslation

variable {A : Type u} {P : Type v}

/-- Push a public announcement `α` inside an AANF formula `β` using the PAL reduction axioms
(`3bapal.tex:555-566`). -/
@[expose, simp]
def AanfFormula.pushAnn (α : AanfFormula A P) : AanfFormula A P → AanfFormula A P
  | .atom p => α.imp (.atom p)
  | .neg β => α.imp (α.pushAnn β).neg
  | .and β₁ β₂ => (α.pushAnn β₁).and (α.pushAnn β₂)
  | .know a β => α.imp (.know a (α.pushAnn β))
  | .annBox γ β => .annBox (α.and (α.pushAnn γ)) β

/-- Translate any BAPAL formula into an equivalent AANF formula using atom `p₀ : P` for `⊤`
(`δ` in `3bapal.tex:555-566`). -/
@[expose, simp]
def Formula.toAanfOf (p₀ : P) : Formula A P → AanfFormula A P
  | .atom p => .atom p
  | .neg φ => (φ.toAanfOf p₀).neg
  | .and φ ψ => (φ.toAanfOf p₀).and (ψ.toAanfOf p₀)
  | .know a φ => .know a (φ.toAanfOf p₀)
  | .ann φ ψ => (φ.toAanfOf p₀).pushAnn (ψ.toAanfOf p₀)
  | .box φ => .annBox (.topOf p₀) (φ.toAanfOf p₀)

/-- Translate any BAPAL formula into an equivalent AANF formula using `[Inhabited P]`. -/
def Formula.toAanf [Inhabited P] (φ : Formula A P) : AanfFormula A P :=
  φ.toAanfOf default

/-- Pushing an announcement bounds modal depth on AANF formulas by `α.modalDepth + β.modalDepth`. -/
lemma AanfFormula.modalDepth_pushAnn_le (α β : AanfFormula A P) :
    (α.pushAnn β).modalDepth ≤ α.modalDepth + β.modalDepth := by
  induction β with
  | atom _ => simp
  | neg _ ih | know _ _ ih => simp; omega
  | and _ _ ih₁ ih₂ => simp; omega
  | annBox _ _ ihγ _ => simp; omega

/-- The AANF translation `toAanfOf p₀ φ` has `modalDepth ≤ φ.annModalDepth`. -/
lemma Formula.modalDepth_toAanfOf_le (p₀ : P) (φ : Formula A P) :
    (φ.toAanfOf p₀).modalDepth ≤ φ.annModalDepth := by
  induction φ with
  | atom _ => simp
  | neg _ ih | box _ ih => simpa using ih
  | and _ _ ih₁ ih₂ => simp; omega
  | know _ _ ih => simp; omega
  | ann φ ψ ih₁ ih₂ =>
    exact (AanfFormula.modalDepth_pushAnn_le _ _).trans (Nat.add_le_add ih₁ ih₂)

private lemma bisimilar_restrict_comp {S : Type w} (M : EpistemicModel A P S)
    (T : Set S) (U : Set T) (s : S) (hsT : s ∈ T) (hsU : (⟨s, hsT⟩ : T) ∈ U) :
    EpistemicKripke.Bisimilar ((M.restrict T).restrict U) ⟨⟨s, hsT⟩, hsU⟩
      (M.restrict {x | ∃ hx : x ∈ T, (⟨x, hx⟩ : T) ∈ U}) ⟨s, ⟨hsT, hsU⟩⟩ :=
  ⟨fun x y ↦ x.1.1 = y.1, ⟨⟨⟨⟨s, hsT⟩, hsU⟩, ⟨s, ⟨hsT, hsU⟩⟩, rfl⟩,
    fun _ _ hxy _ _ ↦ by simp [hxy],
    fun _ _ hxy _ t ht ↦ ⟨⟨t.1.1, ⟨t.1.2, t.2⟩⟩, by simpa [hxy] using ht, rfl⟩,
    fun _ _ hxy _ ⟨u, huT, huU⟩ ht' ↦ ⟨⟨⟨u, huT⟩, huU⟩, by simpa [hxy] using ht', rfl⟩⟩, rfl⟩

/-- Congruent subsets yield bisimilar restricted models. -/
lemma bisimilar_restrict_congr {S : Type w} (M : EpistemicModel A P S)
    {T₁ T₂ : Set S} (hT : ∀ x, x ∈ T₁ ↔ x ∈ T₂) (s : S) (hs₁ : s ∈ T₁) :
    EpistemicKripke.Bisimilar (M.restrict T₁) ⟨s, hs₁⟩ (M.restrict T₂) ⟨s, (hT s).mp hs₁⟩ := by
  have heq : T₁ = T₂ := Set.ext hT
  subst heq
  exact EpistemicKripke.Bisimilar.refl _ _

/-- PAL composition law `[φ][ψ]χ ↔ [φ ∧ [φ]ψ]χ`. -/
lemma satisfies_ann_ann_iff {S : Type w} (M : EpistemicModel A P S) (s : S)
    (φ ψ χ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (.ann φ (.ann ψ χ)) ↔
      (EpistemicKripke.Satisfies M) s (.ann (φ.and (.ann φ ψ)) χ) := by
  simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.satisfies_and,
    EpistemicKripke.announce_eq_restrict]
  have hset : ∀ x : S,
      (x ∈ {y | ∃ hy : y ∈ (EpistemicKripke.truthSet M) φ, (⟨y,
        hy⟩ : (EpistemicKripke.truthSet M) φ) ∈ (EpistemicKripke.truthSet
          ((EpistemicKripke.announce M) φ)) ψ}) ↔
      x ∈ (EpistemicKripke.truthSet M) (φ.and (.ann φ ψ)) := fun x ↦ by
    simp only [Set.mem_ofPred_eq, EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_and,
      EpistemicKripke.satisfies_ann]
    exact ⟨fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun _ ↦ h₂⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, h₂ h₁⟩⟩
  exact ⟨fun h ⟨hsφ,
    h₂⟩ ↦ ((EpistemicKripke.Bisimilar.satisfies_iff ((bisimilar_restrict_comp M _ _ s hsφ (h₂
      hsφ)).trans
      (bisimilar_restrict_congr M hset s ⟨hsφ, h₂ hsφ⟩))) χ).mp (h hsφ (h₂ hsφ)),
    fun h hsφ hsψ ↦ ((EpistemicKripke.Bisimilar.satisfies_iff ((bisimilar_restrict_comp M _ _ s hsφ
      hsψ).trans
      (bisimilar_restrict_congr M hset s ⟨hsφ, hsψ⟩))) χ).mpr
      (h ⟨hsφ, fun _ ↦ hsψ⟩)⟩

/-- Semantic correctness of `AanfFormula.pushAnn`: `(α.pushAnn β)` is equivalent to `[α]β`. -/
lemma satisfies_pushAnn_iff {S : Type w} (M : EpistemicModel A P S) (s : S)
    (α β : AanfFormula A P) :
    (EpistemicKripke.Satisfies M) s (α.pushAnn β).toFormula ↔
      (EpistemicKripke.Satisfies M) s (.ann α.toFormula β.toFormula) := by
  induction β generalizing S with
  | atom p => simp [EpistemicKripke.announce_eq_restrict]
  | neg β ih =>
    have hstep : (α.pushAnn β.neg).toFormula = α.toFormula.imp (α.pushAnn β).toFormula.neg := by
      simp
    have hneg : β.neg.toFormula = β.toFormula.neg := by simp
    rw [hstep, hneg]
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_neg, ih,
      EpistemicKripke.satisfies_ann]
    tauto
  | and β₁ β₂ ih₁ ih₂ =>
    have hstep : (α.pushAnn (β₁.and β₂)).toFormula =
        (α.pushAnn β₁).toFormula.and (α.pushAnn β₂).toFormula := by simp
    have hand : (β₁.and β₂).toFormula = β₁.toFormula.and β₂.toFormula := by simp
    rw [hstep, hand]
    simp only [EpistemicKripke.satisfies_and, ih₁, ih₂, EpistemicKripke.satisfies_ann]
    exact ⟨fun ⟨h₁, h₂⟩ hα ↦ ⟨h₁ hα, h₂ hα⟩, fun h ↦ ⟨fun hα ↦ (h hα).1, fun hα ↦ (h hα).2⟩⟩
  | know a β ih =>
    have hstep : (α.pushAnn (.know a β)).toFormula =
        α.toFormula.imp (.know a (α.pushAnn β).toFormula) := by simp
    have hknow : (AanfFormula.know a β).toFormula = .know a β.toFormula := by simp
    rw [hstep, hknow]
    simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_know, ih,
      EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict,
      EpistemicKripke.restrict_rel]
    exact ⟨fun h hα t ht ↦ h hα t.1 ht t.2, fun h hα t ht htα ↦ h hα ⟨t, htα⟩ ht⟩
  | annBox γ β ihγ _ =>
    have hstep : (α.pushAnn (.annBox γ β)).toFormula =
        .ann (α.toFormula.and (α.pushAnn γ).toFormula) (.box β.toFormula) := by simp
    have hannBox : (AanfFormula.annBox γ β).toFormula = .ann γ.toFormula (.box β.toFormula) := by
      simp
    rw [hstep, hannBox, satisfies_ann_ann_iff]
    have hset : ∀ x : S,
        x ∈ (EpistemicKripke.truthSet M) (α.toFormula.and (α.pushAnn γ).toFormula) ↔
        x ∈ (EpistemicKripke.truthSet M) (α.toFormula.and (.ann α.toFormula γ.toFormula)) :=
          fun x ↦ by
      simp only [EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_and, ihγ]
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    exact ⟨fun h hR ↦ ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr M hset s
      ((hset s).mpr hR)))
        (.box β.toFormula)).mp (h ((hset s).mpr hR)),
      fun h hL ↦ ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr M hset s hL))
        (.box β.toFormula)).mpr (h ((hset s).mp hL))⟩

/-- Truth-preserving translation into arbitrary announcement normal form (Lemma `lem:aanf`,
`3bapal.tex:547-549`). -/
theorem satisfies_toAanfOf_iff {S : Type w} (M : EpistemicModel A P S) (s : S)
    (p₀ : P) (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (φ.toAanfOf p₀).toFormula ↔
      (EpistemicKripke.Satisfies M) s φ := by
  induction φ generalizing S with
  | atom _ => rfl
  | neg φ ih =>
    have hstep : (φ.neg.toAanfOf p₀).toFormula = (φ.toAanfOf p₀).toFormula.neg := by simp
    rw [hstep]
    exact not_congr (ih M s)
  | and φ ψ ih₁ ih₂ =>
    have hstep : ((φ.and ψ).toAanfOf p₀).toFormula =
        (φ.toAanfOf p₀).toFormula.and (ψ.toAanfOf p₀).toFormula := by simp
    rw [hstep]
    exact and_congr (ih₁ M s) (ih₂ M s)
  | know a φ ih =>
    have hstep : ((Formula.know a φ).toAanfOf p₀).toFormula =
        .know a (φ.toAanfOf p₀).toFormula := by simp
    rw [hstep]
    exact forall₂_congr fun _ _ ↦ ih _ _
  | ann φ ψ ih₁ ih₂ =>
    simp only [Formula.toAanfOf, satisfies_pushAnn_iff, EpistemicKripke.satisfies_ann,
      EpistemicKripke.announce_eq_restrict]
    have hset : ∀ x : S, x ∈ (EpistemicKripke.truthSet M) (φ.toAanfOf p₀).toFormula ↔
      x ∈ (EpistemicKripke.truthSet M) φ := ih₁ M
    exact ⟨fun h hφ ↦ (ih₂ _ _).mp (((EpistemicKripke.Bisimilar.satisfies_iff
      (bisimilar_restrict_congr M hset s
        ((hset s).mpr hφ))) _).mp (h ((hset s).mpr hφ))),
      fun h hφ' ↦ ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr M hset s
        hφ')) _).mpr
        ((ih₂ _ _).mpr (h ((hset s).mp hφ')))⟩
  | box φ ih =>
    have hstep : ((Formula.box φ).toAanfOf p₀).toFormula =
        .ann (.topOf p₀) (.box (φ.toAanfOf p₀).toFormula) := by simp
    rw [hstep]
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    have htop := (EpistemicKripke.satisfies_topOf M) s p₀
    have hbis : EpistemicKripke.Bisimilar (M.restrict ((EpistemicKripke.truthSet M) (.topOf p₀)))
      ⟨s, htop⟩ M s :=
      ⟨fun x y ↦ x.1 = y, ⟨⟨⟨s, htop⟩, s, rfl⟩, fun _ _ hxy _ _ ↦ by simp [hxy],
        fun _ _ hxy _ t ht ↦ ⟨t.1, hxy ▸ ht, rfl⟩,
        fun _ _ hxy _ t ht ↦ ⟨⟨t, (EpistemicKripke.satisfies_topOf M) t p₀⟩,
          by simpa [hxy] using ht, rfl⟩⟩, rfl⟩
    refine ⟨fun h ↦ ?_, fun h _ ↦ ?_⟩
    · have h1 := ((EpistemicKripke.Bisimilar.satisfies_iff hbis) (.box (φ.toAanfOf
      p₀).toFormula)).mp (h htop)
      simp only [EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_ann] at h1 ⊢
      exact fun φ₀ hφ₀ ↦ (ih _ _).mp (h1 φ₀ hφ₀)
    · apply ((EpistemicKripke.Bisimilar.satisfies_iff hbis) (.box (φ.toAanfOf p₀).toFormula)).mpr
      simp only [EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_ann] at h ⊢
      exact fun φ₀ hφ₀ ↦ (ih _ _).mpr (h φ₀ hφ₀)

/-- Existential semantic equivalence version of Lemma `lem:aanf` (`3bapal.tex:547-549`) requiring
zero extra typeclass assumptions on `P`. -/
theorem exists_aanf_semEquiv (φ : Formula A P) :
    ∃ ψ : AanfFormula A P, Formula.SemEquiv.{u, v, w} ψ.toFormula φ := by
  rcases φ.varSet_nonempty with ⟨p₀, _⟩
  exact ⟨φ.toAanfOf p₀, fun M s ↦ satisfies_toAanfOf_iff M s p₀ φ⟩

/-- Truth-preserving translation into AANF using `[Inhabited P]` (Lemma `lem:aanf`). -/
theorem satisfies_toAanf_iff [Inhabited P] {S : Type w} (M : EpistemicModel A P S) (s : S)
    (φ : Formula A P) : (EpistemicKripke.Satisfies M) s φ.toAanf.toFormula ↔
      (EpistemicKripke.Satisfies M) s φ :=
  satisfies_toAanfOf_iff M s default φ

end AanfTranslation

section NecPosDuality

variable {A : Type u} {P : Type v}

/-- Semantic duality between necessity forms and possibility forms (Lemma `asdf`,
`3bapal.tex:572-574`): `M_s ⊨ ¬ψ(φ) ↔ M_s ⊨ ψ̄{¬φ}`. -/
theorem satisfies_neg_necForm_iff_posForm_dual {S : Type w} (M : EpistemicModel A P S) (s : S)
    (ψ : NecForm A P) (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (ψ.fill φ).neg ↔
      (EpistemicKripke.Satisfies M) s (ψ.dual.fill φ.neg) := by
  induction ψ generalizing S with
  | hole => rfl
  | imp χ ψ ih =>
    have hL : ((NecForm.imp χ ψ).fill φ).neg = (χ.imp (ψ.fill φ)).neg := by simp
    have hR : (NecForm.imp χ ψ).dual.fill φ.neg = χ.and (ψ.dual.fill φ.neg) := by simp
    rw [hL, hR]
    simp only [EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_imp,
      EpistemicKripke.satisfies_and, not_imp]
    exact and_congr_right fun _ ↦ ih M s
  | know a ψ ih =>
    have hL : ((NecForm.know a ψ).fill φ).neg = (Formula.know a (ψ.fill φ)).neg := by simp
    have hR : (NecForm.know a ψ).dual.fill φ.neg = Formula.hatK a (ψ.dual.fill φ.neg) := by simp
    rw [hL, hR]
    simp only [EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_know,
      EpistemicKripke.satisfies_hatK, not_forall, exists_prop]
    exact exists_congr fun t ↦ and_congr_right fun _ ↦ ih M t
  | ann χ ψ ih =>
    have hL : ((NecForm.ann χ ψ).fill φ).neg = (Formula.ann χ (ψ.fill φ)).neg := by simp
    have hR : (NecForm.ann χ ψ).dual.fill φ.neg = Formula.diaAnn χ (ψ.dual.fill φ.neg) := by simp
    rw [hL, hR]
    simp only [EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_ann,
      EpistemicKripke.satisfies_diaAnn, not_forall]
    exact exists_congr fun hχ ↦ ih ((EpistemicKripke.announce M) χ) ⟨s, hχ⟩

end NecPosDuality

section RenamingAndSingleton

variable {A : Type u} {P : Type v}

/-- Pullback of truth along an atom equivalence `e : P ≃ Q`: `M_s ⊨ φ.mapAtom e` iff
`(M.comapVal e)_s ⊨ φ`. -/
theorem satisfies_mapAtom_iff {Q : Type*} {S : Type w} (e : P ≃ Q)
    (M : EpistemicModel A Q S) (s : S) (φ : Formula A P) :
    (EpistemicKripke.Satisfies M) s (φ.mapAtom e) ↔
      (EpistemicKripke.Satisfies (M.comapVal e)) s φ := by
  induction φ generalizing S with
  | atom _ => rfl
  | neg φ ih =>
    have hstep : φ.neg.mapAtom e = (φ.mapAtom e).neg := by simp
    rw [hstep]
    exact not_congr (ih M s)
  | and φ ψ ih₁ ih₂ =>
    have hstep : (φ.and ψ).mapAtom e = (φ.mapAtom e).and (ψ.mapAtom e) := by simp
    rw [hstep]
    exact and_congr (ih₁ M s) (ih₂ M s)
  | know a φ ih =>
    have hstep : (Formula.know a φ).mapAtom e = .know a (φ.mapAtom e) := by simp
    rw [hstep]
    exact forall₂_congr fun _ _ ↦ ih _ _
  | ann φ ψ ih₁ ih₂ =>
    have hstep : (Formula.ann φ ψ).mapAtom e = .ann (φ.mapAtom e) (ψ.mapAtom e) := by simp
    rw [hstep]
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    have hset : ∀ t, t ∈ (EpistemicKripke.truthSet M) (φ.mapAtom e) ↔
      t ∈ (EpistemicKripke.truthSet (M.comapVal e)) φ := ih₁ M
    constructor
    · intro h hφ
      have hφ' := (hset s).mpr hφ
      have h1 := (ih₂ (M.restrict ((EpistemicKripke.truthSet M) (φ.mapAtom e))) ⟨s, hφ'⟩).mp (h hφ')
      rw [EpistemicKripke.comapVal_restrict] at h1
      exact ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr (M.comapVal e) hset
        s hφ')) ψ).mp h1
    · intro h hφ'
      have h1 := ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr (M.comapVal e)
        hset s hφ')) ψ).mpr
        (h ((hset s).mp hφ'))
      apply (ih₂ (M.restrict ((EpistemicKripke.truthSet M) (φ.mapAtom e))) ⟨s, hφ'⟩).mpr
      rwa [EpistemicKripke.comapVal_restrict]
  | box ψ ih =>
    have hstep : (Formula.box ψ).mapAtom e = .box (ψ.mapAtom e) := by simp
    rw [hstep]
    simp only [EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_ann,
      EpistemicKripke.announce_eq_restrict]
    constructor
    · intro h φ₀ hφ₀
      have hset : ∀ t, t ∈ (EpistemicKripke.truthSet M) (φ₀.mapAtom e).toFormula ↔
          t ∈ (EpistemicKripke.truthSet (M.comapVal e)) φ₀.toFormula := fun t ↦ by simp; rfl
      have hφ₀' := (hset s).mpr hφ₀
      have h1 := (ih (M.restrict ((EpistemicKripke.truthSet M) (φ₀.mapAtom e).toFormula)) ⟨s,
        hφ₀'⟩).mp
        (h (φ₀.mapAtom e) hφ₀')
      rw [EpistemicKripke.comapVal_restrict] at h1
      exact ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr (M.comapVal e) hset
        s hφ₀')) ψ).mp h1
    · intro h ψ₀ hψ₀
      let φ₀ : BoolFormula P := ψ₀.mapAtom e.symm
      have hset : ∀ t, t ∈ (EpistemicKripke.truthSet M) ψ₀.toFormula ↔
          t ∈ (EpistemicKripke.truthSet (M.comapVal e)) φ₀.toFormula := fun t ↦ by
        simp only [φ₀, EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_boolFormula,
          BoolFormula.eval_mapAtom, EpistemicKripke.comapVal_val]
        exact BoolFormula.eval_congr ψ₀ fun q _ ↦ by simp
      have h1 := ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_restrict_congr (M.comapVal e)
        hset s hψ₀)) ψ).mpr
        (h φ₀ ((hset s).mp hψ₀))
      apply (ih (M.restrict ((EpistemicKripke.truthSet M) ψ₀.toFormula)) ⟨s, hψ₀⟩).mpr
      rwa [EpistemicKripke.comapVal_restrict]

/-- Epistemic formulas depend only on the valuation of atoms in `φ.varSet`. -/
theorem satisfies_iff_of_val_eq_on {S : Type w} {M N : EpistemicModel A P S}
    (hrel : ∀ a x y, M.Rel a x y ↔ N.Rel a x y) {φ : Formula A P} (hepi : φ.IsEpistemic)
    (hval : ∀ p ∈ φ.varSet, M.val p = N.val p) (s : S) : (EpistemicKripke.Satisfies M) s φ ↔
      (EpistemicKripke.Satisfies N) s φ := by
  induction hepi generalizing s with
  | atom p =>
    simp only [EpistemicKripke.satisfies_atom]
    rw [hval p (Set.mem_singleton p)]
  | neg _ ih => exact not_congr (ih hval s)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ (fun p hp ↦ hval p (Or.inl hp)) s) (ih₂ (fun p hp ↦ hval p (Or.inr hp)) s)
  | know a _ ih =>
    simp only [EpistemicKripke.satisfies_know]
    exact forall_congr' fun t ↦ imp_congr (hrel a s t) (ih hval t)

/-- Restricted bisimilarity to a singleton model preserves truth of all BAPAL formulas whose
atoms have constant valuation across the domain (`3bapal.tex:593`). -/
theorem satisfies_iff_of_bisim_singleton_on_vars {S : Type w}
    (M : EpistemicModel A P S) (s : S) (v : P → Prop) (φ : Formula A P)
    (hconst : ∀ t : S, ∀ p ∈ φ.varSet, t ∈ M.val p ↔ v p) :
    (EpistemicKripke.Satisfies M) s φ ↔
      (EpistemicKripke.Satisfies (EpistemicKripke.singleton.{u, v, w} v)) PUnit.unit φ := by
  let SV : EpistemicModel A P PUnit.{w + 1} := EpistemicKripke.singleton.{u, v, w} v
  change (EpistemicKripke.Satisfies M) s φ ↔ (EpistemicKripke.Satisfies SV) PUnit.unit φ
  induction φ generalizing S with
  | atom p =>
    simpa only [SV, EpistemicKripke.satisfies_atom, EpistemicKripke.singleton_val] using
      hconst s p (Set.mem_singleton p)
  | neg _ ih => exact not_congr (ih M s hconst)
  | and _ _ ih₁ ih₂ =>
    exact and_congr (ih₁ M s fun t p hp ↦ hconst t p (Or.inl hp))
      (ih₂ M s fun t p hp ↦ hconst t p (Or.inr hp))
  | know a _ ih =>
    simp only [SV, EpistemicKripke.satisfies_know, EpistemicKripke.singleton_rel, forall_true_left]
    exact ⟨fun h ⟨⟩ ↦ (ih M s hconst).mp (h s (M.rel_refl a s)),
      fun h t _ ↦ (ih M t hconst).mpr (h PUnit.unit)⟩
  | ann φ ψ ih₁ ih₂ =>
    simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    have h1 := ih₁ M s fun t p hp ↦ hconst t p (Or.inl hp)
    have hconst' : ∀ (t : (EpistemicKripke.truthSet M) φ), ∀ p ∈ ψ.varSet,
        t ∈ (M.restrict ((EpistemicKripke.truthSet M) φ)).val p ↔ v p :=
          fun t p hp ↦ hconst t.1 p (Or.inr hp)
    have hSconst : ∀ (t : (EpistemicKripke.truthSet SV) φ), ∀ p ∈ ψ.varSet,
        t ∈ (SV.restrict ((EpistemicKripke.truthSet SV) φ)).val p ↔ v p :=
      fun t p _ ↦ EpistemicKripke.singleton_val (A := A) v p t.1
    exact ⟨fun hM hSφ ↦ (ih₂ _ ⟨PUnit.unit, hSφ⟩ hSconst).mpr
        ((ih₂ _ ⟨s, h1.mpr hSφ⟩ hconst').mp (hM (h1.mpr hSφ))),
      fun hS hMφ ↦ (ih₂ _ ⟨s, hMφ⟩ hconst').mpr
        ((ih₂ _ ⟨PUnit.unit, h1.mp hMφ⟩ hSconst).mp (hS (h1.mp hMφ)))⟩
  | box ψ ih =>
    simp only [EpistemicKripke.satisfies_box, EpistemicKripke.satisfies_ann,
      EpistemicKripke.announce_eq_restrict]
    rcases Formula.varSet_nonempty ψ with ⟨p₀, _⟩
    exact ⟨fun hM φ₀ hSφ ↦ (ih (SV.restrict ((EpistemicKripke.truthSet SV) φ₀.toFormula))
      ⟨PUnit.unit, hSφ⟩
        (fun t p _ ↦ EpistemicKripke.singleton_val (A := A) v p t.1)).mpr
        ((ih (M.restrict ((EpistemicKripke.truthSet M) (BoolFormula.topOf p₀).toFormula)) ⟨s,
          (EpistemicKripke.satisfies_topOf M) s p₀⟩
          (fun t p hp ↦ hconst t.1 p hp)).mp (hM (BoolFormula.topOf p₀)
            ((EpistemicKripke.satisfies_topOf M) s p₀))),
      fun hS φ₀ hMφ ↦ (ih (M.restrict ((EpistemicKripke.truthSet M) φ₀.toFormula)) ⟨s, hMφ⟩
        (fun t p hp ↦ hconst t.1 p hp)).mpr
        ((ih (SV.restrict ((EpistemicKripke.truthSet SV) (BoolFormula.topOf p₀).toFormula))
          ⟨PUnit.unit, (EpistemicKripke.satisfies_topOf SV) PUnit.unit p₀⟩
          (fun t p _ ↦ EpistemicKripke.singleton_val (A := A) v p t.1)).mp
          (hS (BoolFormula.topOf p₀) ((EpistemicKripke.satisfies_topOf SV) PUnit.unit p₀)))⟩

end RenamingAndSingleton

section Validities

variable {A : Type u} {P : Type v}

private lemma bisimilar_announce_bool_and {S : Type w} (M : EpistemicModel A P S)
    (φ₀ ψ₀ : BoolFormula P) (s : S)
    (hsφ : (EpistemicKripke.Satisfies M) s φ₀.toFormula)
    (hsψ : (EpistemicKripke.Satisfies ((EpistemicKripke.announce M) φ₀.toFormula)) ⟨s,
      hsφ⟩ ψ₀.toFormula) :
    EpistemicKripke.Bisimilar
      ((EpistemicKripke.announce ((EpistemicKripke.announce M) φ₀.toFormula)) ψ₀.toFormula) ⟨⟨s,
        hsφ⟩, hsψ⟩
      ((EpistemicKripke.announce M) (φ₀.and ψ₀).toFormula)
      ⟨s, by
        simp only [EpistemicKripke.mem_truthSet_iff, EpistemicKripke.satisfies_boolFormula] at hsφ ⊢
        simp only [EpistemicKripke.satisfies_boolFormula, EpistemicKripke.announce_eq_restrict,
          EpistemicKripke.restrict_val] at hsψ
        simpa using ⟨hsφ, hsψ⟩⟩ := by
  have h1 := bisimilar_restrict_comp M ((EpistemicKripke.truthSet M) φ₀.toFormula)
    ((EpistemicKripke.truthSet ((EpistemicKripke.announce M) φ₀.toFormula)) ψ₀.toFormula) s hsφ hsψ
  have hset : ∀ x : S,
      (x ∈ {y | ∃ hy : y ∈ (EpistemicKripke.truthSet M) φ₀.toFormula,
        (⟨y, hy⟩ : (EpistemicKripke.truthSet M) φ₀.toFormula) ∈ (EpistemicKripke.truthSet
          ((EpistemicKripke.announce M) φ₀.toFormula)) ψ₀.toFormula}) ↔
      x ∈ (EpistemicKripke.truthSet M) (φ₀.and ψ₀).toFormula :=
    fun _ ↦ by simp [EpistemicKripke.announce_eq_restrict]
  exact h1.trans (bisimilar_restrict_congr M hset s ⟨hsφ, hsψ⟩)

/-- Validity `(4)` (`3bapal.tex:585`): `⊨ □φ → □□φ`. -/
theorem valid_box_imp_box_box (φ : Formula A P) :
    Formula.Valid.{u, v, w} ((Formula.box φ).imp (.box (.box φ))) := by
  intro S M s
  simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_box,
    EpistemicKripke.satisfies_ann]
  intro hM φ₀ hφ₀ ψ₀ hψ₀
  have hboth : (EpistemicKripke.Satisfies M) s (φ₀.and ψ₀).toFormula := by
    simpa [EpistemicKripke.announce_eq_restrict] using ⟨((EpistemicKripke.satisfies_boolFormula M)
      s φ₀).mp hφ₀,
      ((EpistemicKripke.satisfies_boolFormula ((EpistemicKripke.announce M) φ₀.toFormula)) ⟨s,
        hφ₀⟩ ψ₀).mp hψ₀⟩
  exact ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_announce_bool_and M φ₀ ψ₀ s hφ₀ hψ₀))
    φ).mpr
    (hM (φ₀.and ψ₀) hboth)

/-- Validity `(MK)` (McKinsey, `3bapal.tex:586`): `⊨ □◇φ → ◇□φ`. -/
theorem valid_box_dia_imp_dia_box (φ : Formula A P) :
    Formula.Valid.{u, v, w} ((Formula.box (.dia φ)).imp (.dia (.box φ))) := by
  classical
  intro S M s
  simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_box,
    EpistemicKripke.satisfies_dia, EpistemicKripke.satisfies_ann,
    EpistemicKripke.satisfies_diaAnn]
  intro hM
  rcases φ.vars_nonempty with ⟨p₀, _⟩
  let δ : BoolFormula P := BoolFormula.conjList p₀
    (φ.vars.toList.map fun p ↦ if s ∈ M.val p then BoolFormula.atom p else (BoolFormula.atom p).neg)
  have hδ_eval : ∀ t : S, (EpistemicKripke.Satisfies M) t δ.toFormula ↔
      ∀ p ∈ φ.varSet, (t ∈ M.val p ↔ s ∈ M.val p) := by
    intro t
    simp only [δ, EpistemicKripke.satisfies_boolFormula, BoolFormula.eval_conjList,
      List.mem_map, Finset.mem_toList, Formula.mem_vars_iff_mem_varSet]
    refine ⟨fun h p hp ↦ ?_, fun h _ ⟨p, hp, hfl⟩ ↦ ?_⟩
    · have hp' := h (if s ∈ M.val p then BoolFormula.atom p else (BoolFormula.atom p).neg)
        ⟨p, hp, rfl⟩
      split_ifs at hp' with hs
      · exact ⟨fun _ ↦ hs, fun _ ↦ hp'⟩
      · exact ⟨fun ht ↦ (hp' ht).elim, fun h' ↦ (hs h').elim⟩
    · subst hfl
      split_ifs with hs
      · exact (h p hp).mpr hs
      · exact fun ht ↦ hs ((h p hp).mp ht)
  have hsδ : (EpistemicKripke.Satisfies M) s δ.toFormula := (hδ_eval s).mpr fun _ _ ↦ Iff.rfl
  rcases hM δ hsδ with ⟨ψ₀, hsψ₀, hφ⟩
  refine ⟨δ, hsδ, fun χ₀ hχ₀ ↦ ?_⟩
  have hsing := (satisfies_iff_of_bisim_singleton_on_vars
    ((EpistemicKripke.announce ((EpistemicKripke.announce M) δ.toFormula)) ψ₀.toFormula) ⟨⟨s, hsδ⟩,
      hsψ₀⟩
    (fun p ↦ s ∈ M.val p) φ (fun t p hp ↦ (hδ_eval t.1.1).mp t.1.2 p hp)).mp hφ
  exact (satisfies_iff_of_bisim_singleton_on_vars
    ((EpistemicKripke.announce ((EpistemicKripke.announce M) δ.toFormula)) χ₀.toFormula) ⟨⟨s, hsδ⟩,
      hχ₀⟩
    (fun p ↦ s ∈ M.val p) φ (fun t p hp ↦ (hδ_eval t.1.1).mp t.1.2 p hp)).mpr hsing

/-- Validity `(CR)` (Church–Rosser, `3bapal.tex:587`): `⊨ ◇□φ → □◇φ`. -/
theorem valid_dia_box_imp_box_dia (φ : Formula A P) :
    Formula.Valid.{u, v, w} ((Formula.dia (.box φ)).imp (.box (.dia φ))) := by
  intro S M s
  simp only [EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_box,
    EpistemicKripke.satisfies_dia, EpistemicKripke.satisfies_ann,
    EpistemicKripke.satisfies_diaAnn]
  rintro ⟨φ₀, hsφ₀, hbox⟩ ψ₀ hsψ₀
  have hsψ₀' : (EpistemicKripke.Satisfies ((EpistemicKripke.announce M) φ₀.toFormula)) ⟨s,
    hsφ₀⟩ ψ₀.toFormula :=
    ((EpistemicKripke.satisfies_boolFormula ((EpistemicKripke.announce M) φ₀.toFormula)) ⟨s,
      hsφ₀⟩ ψ₀).mpr
      (((EpistemicKripke.satisfies_boolFormula M) s ψ₀).mp hsψ₀)
  have hsφ₀' : (EpistemicKripke.Satisfies ((EpistemicKripke.announce M) ψ₀.toFormula)) ⟨s,
    hsψ₀⟩ φ₀.toFormula :=
    ((EpistemicKripke.satisfies_boolFormula ((EpistemicKripke.announce M) ψ₀.toFormula)) ⟨s,
      hsψ₀⟩ φ₀).mpr
      (((EpistemicKripke.satisfies_boolFormula M) s φ₀).mp hsφ₀)
  refine ⟨φ₀, hsφ₀', ?_⟩
  have hset : ∀ x : S,
      x ∈ (EpistemicKripke.truthSet M) (φ₀.and ψ₀).toFormula ↔
        x ∈ (EpistemicKripke.truthSet M) (ψ₀.and φ₀).toFormula :=
    fun _ ↦ by simp [and_comm]
  have hs_and : s ∈ (EpistemicKripke.truthSet M) (φ₀.and ψ₀).toFormula := by
    simpa using ⟨((EpistemicKripke.satisfies_boolFormula M) s φ₀).mp hsφ₀,
      ((EpistemicKripke.satisfies_boolFormula M) s ψ₀).mp hsψ₀⟩
  have hbis := ((bisimilar_announce_bool_and M φ₀ ψ₀ s hsφ₀ hsψ₀').trans
    (bisimilar_restrict_congr M hset s hs_and)).trans
    (bisimilar_announce_bool_and M ψ₀ φ₀ s hsψ₀ hsφ₀').symm
  exact ((EpistemicKripke.Bisimilar.satisfies_iff hbis) φ).mp (hbox ψ₀ hsψ₀')

end Validities

end Papers.arxiv_1712_05310
