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

public import Mathlib.Basic.Countable.Defs
public import Papers.arxiv_1712_05310.Semantics
import Mathlib.Data.Fintype.EquivFin

/-!
# Expressivity of Boolean Arbitrary Public Announcement Logic (BAPAL)

This module formalizes Section 3 (Expressivity) and the APAL semantics comparison from Section 2.3
of Hans van Ditmarsch and Tim French, *Quantifying over boolean announcements* (`arXiv:1712.05310`,
`3bapal.tex` lines 474–478 and 741–869):

* Multi-agent epistemic logic semantics (`EpistemicKripke.SatisfiesEl`, recalled from
  `PaperLib.EpistemicKripke`), APAL semantics (`EpistemicKripke.SatisfiesApal`), and group
  announcement logic (`GalFormula`, `EpistemicKripke.SatisfiesGal`);
* Expressivity comparisons (`AtLeastAsExpressive`, `EquallyExpressive`, `MoreExpressive`);
* Proposition `prop.bapalmoreel` (`3bapal.tex:748-750`): BAPAL is strictly more expressive than
  multi-agent epistemic logic (`bapal_more_expressive_than_el`);
* Proposition `prop.notasap` (`3bapal.tex:785-787`): BAPAL is not at least as expressive as APAL
  (`not_bapal_atLeastAsExpressive_apal`);
* Section 3 GAL corollary (`3bapal.tex:868`): BAPAL is not at least as expressive as group
  announcement logic (`not_bapal_atLeastAsExpressive_gal`).
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w w₂ l₁ l₂

/-! ### Arbitrary Public Announcement Logic (`\logicapal`) -/

/-- Structural-recursion helper defining APAL satisfaction `M_s ⊨_APAL φ` (`3bapal.tex:476`). -/
@[expose]
def Formula.SatisfiesApal {A : Type u} {P : Type v} :
    Formula A P → ∀ {S : Type w}, EpistemicModel A P S → S → Prop
  | .atom p, _, M, s => s ∈ M.val p
  | .neg φ, _, M, s => ¬ φ.SatisfiesApal M s
  | .and φ ψ, _, M, s => φ.SatisfiesApal M s ∧ ψ.SatisfiesApal M s
  | .know a φ, _, M, s => ∀ t, M.Rel a s t → φ.SatisfiesApal M t
  | .ann φ ψ, _, M, s =>
      ∀ h : φ.SatisfiesApal M s, ψ.SatisfiesApal (M.restrict {t | φ.SatisfiesApal M t}) ⟨s, h⟩
  | .box ψ, _, M, s =>
      ∀ φ₀ : EpistemicFormula A P, ∀ h : EpistemicKripke.Satisfies M s (embedEpistemic φ₀),
        ψ.SatisfiesApal
          (M.restrict {t | EpistemicKripke.Satisfies M t (embedEpistemic φ₀)}) ⟨s, h⟩

/-- Satisfaction relation `M_s ⊨_APAL φ` for arbitrary public announcement logic (`\logicapal`). -/
@[expose]
def EpistemicKripke.SatisfiesApal {A : Type u} {P : Type v} {S : Type w}
    (M : EpistemicModel A P S) (s : S) (φ : Formula A P) : Prop :=
  φ.SatisfiesApal M s

/-- APAL satisfaction agrees with BAPAL satisfaction on all epistemic formulas. -/
theorem satisfiesApal_eq_satisfies_of_isEpistemic {A : Type u} {P : Type v} {S : Type w}
    (M : EpistemicModel A P S) (s : S) {φ : Formula A P} (h : φ.IsEpistemic) :
    (EpistemicKripke.SatisfiesApal M) s φ ↔ (EpistemicKripke.Satisfies M) s φ := by
  induction h generalizing s with
  | atom _ => rfl
  | neg _ ih => exact not_congr (ih s)
  | and _ _ ih₁ ih₂ => exact and_congr (ih₁ s) (ih₂ s)
  | know _ _ ih => exact forall₂_congr fun t _ ↦ ih t

section ApalAPI

variable {A : Type u} {P : Type v} {S : Type w}

@[simp]
lemma EpistemicKripke.satisfiesApal_atom (M : EpistemicModel A P S) (s : S) (p : P) :
    (EpistemicKripke.SatisfiesApal M) s (.atom p) ↔ s ∈ M.val p := by rfl

@[simp]
lemma EpistemicKripke.satisfiesApal_neg (M : EpistemicModel A P S) (s : S) (φ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s φ.neg ↔ ¬ (EpistemicKripke.SatisfiesApal M) s φ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesApal_and (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s (φ.and ψ) ↔
      (EpistemicKripke.SatisfiesApal M) s φ ∧ (EpistemicKripke.SatisfiesApal M) s ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesApal_know (M : EpistemicModel A P S) (s : S) (a : A)
    (φ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s (.know a φ) ↔ ∀ t, M.Rel a s t →
      (EpistemicKripke.SatisfiesApal M) t φ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesApal_ann (M : EpistemicModel A P S) (s : S) (φ ψ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s (.ann φ ψ) ↔ ∀ h : (EpistemicKripke.SatisfiesApal M) s φ,
      (EpistemicKripke.SatisfiesApal (M.restrict {t | (EpistemicKripke.SatisfiesApal M) t φ})) ⟨s,
        h⟩ ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesApal_box (M : EpistemicModel A P S) (s : S) (ψ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s (.box ψ) ↔
      ∀ φ₀ : EpistemicFormula A P, ∀ h : (EpistemicKripke.Satisfies M) s (embedEpistemic φ₀),
        (EpistemicKripke.SatisfiesApal ((EpistemicKripke.announce M) (embedEpistemic φ₀))) ⟨s,
          h⟩ ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesApal_dia (M : EpistemicModel A P S) (s : S) (ψ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s (.dia ψ) ↔
      ∃ φ₀ : EpistemicFormula A P, ∃ h : (EpistemicKripke.Satisfies M) s (embedEpistemic φ₀),
        (EpistemicKripke.SatisfiesApal ((EpistemicKripke.announce M) (embedEpistemic φ₀))) ⟨s,
          h⟩ ψ := by
  change ¬ (EpistemicKripke.SatisfiesApal M) s (.box ψ.neg) ↔ _
  simp only [satisfiesApal_box, satisfiesApal_neg, not_forall, not_not]

private lemma bisimilar_know_iff {S' : Type w₂} {M : EpistemicModel A P S}
    {N : EpistemicModel A P S'} {R : S → S' → Prop} (hR : EpistemicKripke.IsBisimulation M N R)
    {s : S} {s' : S'} (hrs : R s s') (a : A) {P₁ : S → Prop} {P₂ : S' → Prop}
    (hP : ∀ ⦃t t'⦄, R t t' → (P₁ t ↔ P₂ t')) :
    (∀ t, M.Rel a s t → P₁ t) ↔ (∀ t', N.Rel a s' t' → P₂ t') := by
  refine ⟨fun hM t' ht' ↦ ?_, fun hN t ht ↦ ?_⟩
  · rcases hR.back hrs a t' ht' with ⟨t, ht, htt'⟩
    exact (hP htt').mp (hM t ht)
  · rcases hR.forth hrs a t ht with ⟨t', ht', htt'⟩
    exact (hP htt').mpr (hN t' ht')

/-- Bisimulation invariance of APAL satisfaction across arbitrary state universes. -/
theorem EpistemicKripke.Bisimilar.satisfiesApal_iff {S' : Type w₂}
    {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.Bisimilar M s N s') (φ : Formula A P) :
    (EpistemicKripke.SatisfiesApal M) s φ ↔ (EpistemicKripke.SatisfiesApal N) s' φ := by
  induction φ generalizing S S' with
  | atom p =>
    rcases h with ⟨R, hR, hrs⟩
    exact hR.atoms hrs p (Set.mem_univ p)
  | neg _ ih =>
    simp only [satisfiesApal_neg]
    exact not_congr (ih h)
  | and _ _ ih₁ ih₂ =>
    simp only [satisfiesApal_and]
    exact and_congr (ih₁ h) (ih₂ h)
  | know a _ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [satisfiesApal_know]
    exact bisimilar_know_iff hR hrs a fun _ _ htt' ↦ ih ⟨R, hR, htt'⟩
  | ann φ ψ ih₁ ih₂ =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [satisfiesApal_ann]
    have hag : ∀ ⦃t t'⦄, R t t' →
      ((EpistemicKripke.SatisfiesApal M) t φ ↔ (EpistemicKripke.SatisfiesApal N) t' φ) :=
      fun _ _ htt' ↦ ih₁ ⟨R, hR, htt'⟩
    exact ⟨fun hM hNφ ↦ (ih₂ (EpistemicKripke.bisimilar_restrict_of_agree hR hag hrs
        ((hag hrs).mpr hNφ) hNφ)).mp (hM ((hag hrs).mpr hNφ)),
      fun hN hMφ ↦ (ih₂ (EpistemicKripke.bisimilar_restrict_of_agree hR hag hrs hMφ
        ((hag hrs).mp hMφ))).mpr (hN ((hag hrs).mp hMφ))⟩
  | box ψ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [satisfiesApal_box, announce_eq_restrict]
    have hag : ∀ (φ₀ : EpistemicFormula A P) ⦃t t'⦄, R t t' →
        (t ∈ (EpistemicKripke.truthSet M) (embedEpistemic φ₀) ↔
          t' ∈ (EpistemicKripke.truthSet N) (embedEpistemic φ₀)) :=
      fun φ₀ _ _ htt' ↦ Bisimilar.satisfies_iff ⟨R, hR, htt'⟩ (embedEpistemic φ₀)
    exact ⟨fun hM φ₀ hNφ ↦ (ih (EpistemicKripke.bisimilar_restrict_of_agree hR (hag φ₀) hrs
        ((hag φ₀ hrs).mpr hNφ) hNφ)).mp (hM φ₀ ((hag φ₀ hrs).mpr hNφ)),
      fun hN φ₀ hMφ ↦ (ih (EpistemicKripke.bisimilar_restrict_of_agree hR (hag φ₀) hrs hMφ
        ((hag φ₀ hrs).mp hMφ))).mpr (hN φ₀ ((hag φ₀ hrs).mp hMφ))⟩

end ApalAPI

/-! ### Group Announcement Logic (`\logicgal`) -/

/-- Formulas of group announcement logic (`\logicgal`) over agents `A` and atoms `P`. -/
inductive GalFormula (A : Type u) (P : Type v) : Type (max u v)
  | atom (p : P)
  | neg (φ : GalFormula A P)
  | and (φ ψ : GalFormula A P)
  | know (a : A) (φ : GalFormula A P)
  | ann (φ ψ : GalFormula A P)
  | groupBox (G : Finset A) (φ : GalFormula A P)
  deriving DecidableEq

namespace GalFormula

variable {A : Type u} {P : Type v}

instance instInhabited [Inhabited P] : Inhabited (GalFormula A P) :=
  ⟨.atom default⟩

/-- Dual group announcement modality `⟨G⟩φ`, defined as `¬[G]¬φ`. -/
@[expose]
def diaGroup (G : Finset A) (φ : GalFormula A P) : GalFormula A P := (groupBox G φ.neg).neg

/-- Embed an epistemic formula into `GalFormula A P`. -/
@[expose, simp]
def ofEpistemic : EpistemicFormula A P → GalFormula A P
  | .atom p => .atom p
  | .neg φ => (ofEpistemic φ).neg
  | .and φ ψ => (ofEpistemic φ).and (ofEpistemic ψ)
  | .know a φ => .know a (ofEpistemic φ)

/-- Structural-recursion helper defining GAL satisfaction `M_s ⊨_GAL φ`. -/
@[expose]
def SatisfiesGal : GalFormula A P → ∀ {S : Type w}, EpistemicModel A P S → S → Prop
  | .atom p, _, M, s => s ∈ M.val p
  | .neg φ, _, M, s => ¬ φ.SatisfiesGal M s
  | .and φ ψ, _, M, s => φ.SatisfiesGal M s ∧ ψ.SatisfiesGal M s
  | .know a φ, _, M, s => ∀ t, M.Rel a s t → φ.SatisfiesGal M t
  | .ann φ ψ, _, M, s =>
      ∀ h : φ.SatisfiesGal M s, ψ.SatisfiesGal (M.restrict {t | φ.SatisfiesGal M t}) ⟨s, h⟩
  | .groupBox G ψ, _, M, s =>
      ∀ χ : ∀ a : A, a ∈ G → EpistemicFormula A P,
        ∀ h : ∀ a (ha : a ∈ G), EpistemicKripke.Satisfies M s (.know a (embedEpistemic (χ a ha))),
          ψ.SatisfiesGal
            (M.restrict {t | ∀ a (ha : a ∈ G),
              EpistemicKripke.Satisfies M t (.know a (embedEpistemic (χ a ha)))}) ⟨s, h⟩

end GalFormula

/-- Satisfaction relation `M_s ⊨_GAL φ` for group announcement logic (`\logicgal`). -/
@[expose]
def EpistemicKripke.SatisfiesGal {A : Type u} {P : Type v} {S : Type w}
    (M : EpistemicModel A P S) (s : S) (φ : GalFormula A P) : Prop :=
  φ.SatisfiesGal M s

section GalAPI

variable {A : Type u} {P : Type v} {S : Type w}

@[simp]
lemma EpistemicKripke.satisfiesGal_atom (M : EpistemicModel A P S) (s : S) (p : P) :
    (EpistemicKripke.SatisfiesGal M) s (.atom p) ↔ s ∈ M.val p := by rfl

@[simp]
lemma EpistemicKripke.satisfiesGal_neg (M : EpistemicModel A P S) (s : S) (φ : GalFormula A P) :
    (EpistemicKripke.SatisfiesGal M) s φ.neg ↔ ¬ (EpistemicKripke.SatisfiesGal M) s φ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesGal_and (M : EpistemicModel A P S) (s : S)
    (φ ψ : GalFormula A P) :
    (EpistemicKripke.SatisfiesGal M) s (φ.and ψ) ↔
      (EpistemicKripke.SatisfiesGal M) s φ ∧ (EpistemicKripke.SatisfiesGal M) s ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesGal_know (M : EpistemicModel A P S) (s : S) (a : A)
    (φ : GalFormula A P) :
    (EpistemicKripke.SatisfiesGal M) s (.know a φ) ↔ ∀ t, M.Rel a s t →
      (EpistemicKripke.SatisfiesGal M) t φ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesGal_ann (M : EpistemicModel A P S) (s : S)
    (φ ψ : GalFormula A P) :
    (EpistemicKripke.SatisfiesGal M) s (.ann φ ψ) ↔ ∀ h : (EpistemicKripke.SatisfiesGal M) s φ,
      (EpistemicKripke.SatisfiesGal (M.restrict {t | (EpistemicKripke.SatisfiesGal M) t φ})) ⟨s,
        h⟩ ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesGal_groupBox (M : EpistemicModel A P S) (s : S)
    (G : Finset A) (ψ : GalFormula A P) : (EpistemicKripke.SatisfiesGal M) s (.groupBox G ψ) ↔
      ∀ χ : ∀ a : A, a ∈ G → EpistemicFormula A P,
        ∀ h : ∀ a (ha : a ∈ G), (EpistemicKripke.Satisfies M) s (.know a (embedEpistemic (χ a ha))),
          (EpistemicKripke.SatisfiesGal (M.restrict {t | ∀ a (ha : a ∈ G),
            (EpistemicKripke.Satisfies M) t (.know a (embedEpistemic (χ a ha)))})) ⟨s,
              h⟩ ψ := by rfl

@[simp]
lemma EpistemicKripke.satisfiesGal_diaGroup (M : EpistemicModel A P S) (s : S)
    (G : Finset A) (ψ : GalFormula A P) : (EpistemicKripke.SatisfiesGal M) s (.diaGroup G ψ) ↔
      ∃ χ : ∀ a : A, a ∈ G → EpistemicFormula A P,
        ∃ h : ∀ a (ha : a ∈ G), (EpistemicKripke.Satisfies M) s (.know a (embedEpistemic (χ a ha))),
          (EpistemicKripke.SatisfiesGal (M.restrict {t | ∀ a (ha : a ∈ G),
            (EpistemicKripke.Satisfies M) t (.know a (embedEpistemic (χ a ha)))})) ⟨s,
              h⟩ ψ := by
  change ¬ (EpistemicKripke.SatisfiesGal M) s (.groupBox G ψ.neg) ↔ _
  simp only [satisfiesGal_groupBox, satisfiesGal_neg, not_forall, not_not]

/-- Embedded epistemic formulas agree between GAL satisfaction and BAPAL satisfaction. -/
@[simp]
lemma EpistemicKripke.satisfiesGal_ofEpistemic (M : EpistemicModel A P S) (s : S)
    (φ : EpistemicFormula A P) :
    (EpistemicKripke.SatisfiesGal M) s (.ofEpistemic φ) ↔
      (EpistemicKripke.Satisfies M) s (embedEpistemic φ) := by
  induction φ generalizing s with
  | atom _ => rfl
  | neg φ ih =>
    change (EpistemicKripke.SatisfiesGal M) s (GalFormula.ofEpistemic φ).neg ↔
      (EpistemicKripke.Satisfies M) s (embedEpistemic φ).neg
    simp only [satisfiesGal_neg, satisfies_neg]
    exact not_congr (ih s)
  | and φ ψ ih₁ ih₂ =>
    change (EpistemicKripke.SatisfiesGal M) s ((GalFormula.ofEpistemic φ).and (.ofEpistemic ψ)) ↔
      (EpistemicKripke.Satisfies M) s ((embedEpistemic φ).and (embedEpistemic ψ))
    simp only [satisfiesGal_and, satisfies_and]
    exact and_congr (ih₁ s) (ih₂ s)
  | know a φ ih =>
    change (EpistemicKripke.SatisfiesGal M) s (.know a (.ofEpistemic φ)) ↔
      (EpistemicKripke.Satisfies M) s (.know a (embedEpistemic φ))
    simp only [satisfiesGal_know, satisfies_know]
    exact forall₂_congr fun t _ ↦ ih t

/-- Bisimulation invariance of GAL satisfaction across arbitrary state universes. -/
theorem EpistemicKripke.Bisimilar.satisfiesGal_iff {S' : Type w₂}
    {M : EpistemicModel A P S} {s : S} {N : EpistemicModel A P S'} {s' : S'}
    (h : EpistemicKripke.Bisimilar M s N s') (φ : GalFormula A P) :
    (EpistemicKripke.SatisfiesGal M) s φ ↔ (EpistemicKripke.SatisfiesGal N) s' φ := by
  induction φ generalizing S S' with
  | atom p =>
    rcases h with ⟨R, hR, hrs⟩
    exact hR.atoms hrs p (Set.mem_univ p)
  | neg _ ih =>
    simp only [satisfiesGal_neg]
    exact not_congr (ih h)
  | and _ _ ih₁ ih₂ =>
    simp only [satisfiesGal_and]
    exact and_congr (ih₁ h) (ih₂ h)
  | know a _ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [satisfiesGal_know]
    exact bisimilar_know_iff hR hrs a fun _ _ htt' ↦ ih ⟨R, hR, htt'⟩
  | ann φ ψ ih₁ ih₂ =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [satisfiesGal_ann]
    have hag : ∀ ⦃t t'⦄, R t t' →
      ((EpistemicKripke.SatisfiesGal M) t φ ↔ (EpistemicKripke.SatisfiesGal N) t' φ) :=
      fun _ _ htt' ↦ ih₁ ⟨R, hR, htt'⟩
    exact ⟨fun hM hNφ ↦ (ih₂ (EpistemicKripke.bisimilar_restrict_of_agree hR hag hrs
        ((hag hrs).mpr hNφ) hNφ)).mp (hM ((hag hrs).mpr hNφ)),
      fun hN hMφ ↦ (ih₂ (EpistemicKripke.bisimilar_restrict_of_agree hR hag hrs hMφ
        ((hag hrs).mp hMφ))).mpr (hN ((hag hrs).mp hMφ))⟩
  | groupBox G ψ ih =>
    rcases h with ⟨R, hR, hrs⟩
    simp only [satisfiesGal_groupBox]
    have hag : ∀ (χ : ∀ a : A, a ∈ G → EpistemicFormula A P) ⦃t t'⦄, R t t' →
        ((∀ a ha, (EpistemicKripke.Satisfies M) t (.know a (embedEpistemic (χ a ha)))) ↔
          (∀ a ha, (EpistemicKripke.Satisfies N) t' (.know a (embedEpistemic (χ a ha))))) :=
            fun χ _ _ htt' ↦
      forall₂_congr fun a ha ↦
        Bisimilar.satisfies_iff ⟨R, hR, htt'⟩ (.know a (embedEpistemic (χ a ha)))
    exact ⟨fun hM χ hNχ ↦ (ih (EpistemicKripke.bisimilar_restrict_of_agree hR (hag χ) hrs
        ((hag χ hrs).mpr hNχ) hNχ)).mp (hM χ ((hag χ hrs).mpr hNχ)),
      fun hN χ hMχ ↦ (ih (EpistemicKripke.bisimilar_restrict_of_agree hR (hag χ) hrs hMχ
        ((hag χ hrs).mp hMχ))).mpr (hN χ ((hag χ hrs).mp hMχ))⟩

end GalAPI

/-! ### Expressivity Comparisons and Section 3 Theorems -/

section Expressivity

variable {A : Type u} {P : Type v} {L₁ : Type l₁} {L₂ : Type l₂}
  (sem₁ : ∀ {S : Type w}, EpistemicModel A P S → S → L₁ → Prop)
  (sem₂ : ∀ {S : Type w}, EpistemicModel A P S → S → L₂ → Prop)

/-- Logic `(L₁, sem₁)` is at least as expressive as `(L₂, sem₂)` over models in `Type w`
(`3bapal.tex:743`). -/
@[expose]
def AtLeastAsExpressive : Prop :=
  ∀ φ : L₂, ∃ ψ : L₁, ∀ {S : Type w} (M : EpistemicModel A P S) (s : S), sem₁ M s ψ ↔ sem₂ M s φ

/-- Logics `(L₁, sem₁)` and `(L₂, sem₂)` are equally expressive (`3bapal.tex:743`). -/
@[expose]
def EquallyExpressive : Prop :=
  AtLeastAsExpressive sem₁ sem₂ ∧ AtLeastAsExpressive sem₂ sem₁

/-- Logic `(L₁, sem₁)` is strictly more expressive than `(L₂, sem₂)` (`3bapal.tex:743`). -/
@[expose]
def MoreExpressive : Prop :=
  AtLeastAsExpressive sem₁ sem₂ ∧ ¬ AtLeastAsExpressive sem₂ sem₁

end Expressivity

private def uliftModel {A : Type u} {P : Type v} {S : Type*} (M : EpistemicModel A P S) :
    EpistemicModel A P (ULift.{w} S) :=
  EpistemicKripke.ofEquiv (fun a x y ↦ M.Rel a x.down y.down)
    (fun a ↦ ⟨fun x ↦ M.rel_refl a x.down, fun h ↦ M.rel_symm h, fun h₁ h₂ ↦ M.rel_trans h₁ h₂⟩)
    (fun p ↦ {x | x.down ∈ M.val p})

private lemma bisimilar_uliftModel {A : Type u} {P : Type v} {S : Type*}
    (M : EpistemicModel A P S) (s : S) :
    EpistemicKripke.Bisimilar M s (uliftModel.{u, v, w} M) (ULift.up s) :=
  ⟨fun x y ↦ x = y.down, ⟨⟨s, ULift.up s, rfl⟩, fun _ _ h _ _ ↦ by simp [uliftModel, h],
    fun _ _ h a t ht ↦ ⟨ULift.up t, by simpa [uliftModel, h] using ht, rfl⟩,
    fun _ _ h a t' ht' ↦ ⟨t'.down, by simpa [uliftModel, h] using ht', rfl⟩⟩, rfl⟩

/-- BAPAL is at least as expressive as epistemic logic (`\langel ⊆ \langbapal`). -/
theorem bapal_atLeastAsExpressive_el {A : Type u} {P : Type v} :
    AtLeastAsExpressive (@EpistemicKripke.Satisfies.{u, v, w} A P)
      (@EpistemicKripke.SatisfiesEl.{u, v, w} A P) :=
  fun φ ↦ ⟨embedEpistemic φ, fun M s ↦ (EpistemicKripke.satisfies_embedEpistemic M) s φ⟩

private def modelM {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a : A) (p : P) : EpistemicModel A P Bool :=
  EpistemicKripke.ofEquiv
    (fun x s₁ s₂ ↦ if x = a then True else s₁ = s₂)
    (fun x ↦ by
      split_ifs
      · exact ⟨fun _ ↦ trivial, fun _ ↦ trivial, fun _ _ ↦ trivial⟩
      · exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
    (fun r ↦ if r = p then {s | s = true} else ∅)

private def modelM' {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a b : A) (p q : P) : EpistemicModel A P (Bool × Bool) :=
  EpistemicKripke.ofEquiv
    (fun x u v ↦ if x = a then u.2 = v.2 else if x = b then u.1 = v.1 else u = v)
    (fun x ↦ by split_ifs <;> exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
    (fun r ↦ if r = p then {u | u.1 = true} else if r = q then {u | u ≠ (false, true)} else ∅)

private lemma qBisimilar_modelM_modelM' {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    {a b : A} (hab : a ≠ b) {p q : P} (hpq : p ≠ q) :
    EpistemicKripke.QBisimilar ({q}ᶜ : Set P)
      (modelM a p) true (modelM' a b p q) (true, true) := by
  refine ⟨fun x u ↦ x = u.1, ⟨⟨true, (true, true), rfl⟩, ?_, ?_, ?_⟩, rfl⟩
  · intro x u hxu r hr
    by_cases hrp : r = p
    · subst hrp
      simp [modelM, modelM', hxu]
    · have hrq : r ≠ q := hr
      simp [modelM, modelM', hrp, hrq]
  · intro x u hxu c x' hrel
    by_cases hca : c = a
    · exact ⟨(x', u.2), by simp [modelM', hca], rfl⟩
    · exact ⟨u, (modelM' a b p q).rel_refl c u,
        (by simpa [modelM, hca] using hrel : x = x') ▸ hxu⟩
  · intro x u hxu c u' hrel
    by_cases hca : c = a
    · exact ⟨u'.1, by simp [modelM, hca], rfl⟩
    · by_cases hcb : c = b
      · exact ⟨x, (modelM a p).rel_refl c x,
          hxu.trans (by simpa [modelM', hca, hcb, hab.symm] using hrel)⟩
      · exact ⟨x, (modelM a p).rel_refl c x,
          (by simpa [modelM', hca, hcb] using hrel : u = u') ▸ hxu⟩

private lemma not_restrict_epistemicWitness_of_rel_b_eq {A : Type u} {P : Type v} {S : Type*}
    {M : EpistemicModel A P S} {a b : A} {p : P} {s : S}
    (hb : ∀ t, M.Rel b s t → s = t) (T : Set S) (hs : s ∈ T) :
    ¬ (EpistemicKripke.Satisfies (M.restrict T)) ⟨s, hs⟩
      ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p))))) := by
  simp only [EpistemicKripke.satisfies_and, EpistemicKripke.satisfies_neg,
    EpistemicKripke.satisfies_know]
  rintro ⟨hK, hNK⟩
  push Not at hNK
  rcases hNK with ⟨t, hbt, t₁, hat, hnp⟩
  exact hnp (hK t₁ ((Subtype.ext (hb t.1 (by simpa [EpistemicKripke.restrict_rel] using hbt)) :
    (⟨s, hs⟩ : T) = t) ▸ hat))

private lemma satisfies_bapalWitness_modelM' {A : Type u} {P : Type v}
    [DecidableEq A] [DecidableEq P] {a b : A} (hab : a ≠ b) {p q : P} (hpq : p ≠ q) :
    (EpistemicKripke.Satisfies (modelM' a b p q)) (true, true)
      (.dia ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p)))))) := by
  simp only [EpistemicKripke.satisfies_dia, EpistemicKripke.satisfies_diaAnn,
    EpistemicKripke.satisfies_and, EpistemicKripke.satisfies_neg, EpistemicKripke.satisfies_know,
    EpistemicKripke.satisfies_atom, EpistemicKripke.announce_eq_restrict,
    EpistemicKripke.restrict_rel, EpistemicKripke.restrict_val]
  refine ⟨BoolFormula.atom q, by simp [modelM', hpq.symm], fun t ht ↦ ?_, fun hNK ↦ ?_⟩
  · have htq : t.1 ≠ (false, true) := by simpa [modelM', hpq.symm] using t.2
    have hta : t.1.2 = true := by simpa [modelM'] using ht
    have ht1 : t.1.1 = true := by cases h1 : t.1.1 <;> cases h2 : t.1.2 <;> simp_all [Prod.ext_iff]
    simp [modelM', ht1]
  · have hbs : (true,
    false) ∈ (EpistemicKripke.truthSet (modelM' a b p q)) (BoolFormula.atom q).toFormula := by
      simp [modelM', hpq.symm]
    have hbsr : (false,
      false) ∈ (EpistemicKripke.truthSet (modelM' a b p q)) (BoolFormula.atom q).toFormula := by
      simp [modelM', hpq.symm]
    simpa [modelM'] using hNK ⟨(true, false), hbs⟩ (by simp [modelM', hab.symm])
      ⟨(false, false), hbsr⟩ (by simp [modelM'])

/-- Epistemic logic is not at least as expressive as BAPAL (`3bapal.tex:753-783`). -/
theorem not_el_atLeastAsExpressive_bapal {A : Type u} {P : Type v} [Nontrivial A] [Infinite P] :
    ¬ AtLeastAsExpressive (@EpistemicKripke.SatisfiesEl.{u, v, w} A P)
        (@EpistemicKripke.Satisfies.{u, v, w} A P) := by
  classical
  intro h
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  rcases Infinite.nonempty P with ⟨p⟩
  let Φ : Formula A P := .dia ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p)))))
  rcases h Φ with ⟨ψ, hψ⟩
  rcases Infinite.exists_notMem_finset (insert p ψ.vars) with ⟨q, hq⟩
  have hpq : p ≠ q := fun hpe ↦ hq (hpe ▸ Finset.mem_insert_self p _)
  have hqψ : ψ.varSet ⊆ ({q}ᶜ : Set P) := fun r hr hre ↦
    hq (Finset.mem_insert_of_mem ((ψ.mem_vars_iff_mem_varSet r).mpr hr) |> (hre ▸ ·))
  have hEl := (qBisimilar_modelM_modelM' hab hpq).satisfiesEl_iff (φ := ψ) hqψ
  have hM : ¬ (EpistemicKripke.Satisfies (modelM a p)) true Φ := by
    rw [EpistemicKripke.satisfies_dia]
    rintro ⟨φ₀, hφ⟩
    rw [EpistemicKripke.satisfies_diaAnn] at hφ
    exact not_restrict_epistemicWitness_of_rel_b_eq
      (fun t ht ↦ by simpa [modelM,
        hab.symm] using ht) ((EpistemicKripke.truthSet (modelM a p)) φ₀.toFormula)
      hφ.1 hφ.2
  have bM := bisimilar_uliftModel.{u, v, w} (modelM a p) true
  have bM' := bisimilar_uliftModel.{u, v, w} (modelM' a b p q) (true, true)
  have hM' : (modelM' a b p q).SatisfiesEl (true, true) ψ :=
    ((bM'.satisfiesEl_iff ψ).trans ((hψ _ (ULift.up (true, true))).trans
      ((EpistemicKripke.Bisimilar.satisfies_iff bM') Φ).symm)).mpr (satisfies_bapalWitness_modelM'
        hab hpq)
  exact hM (((bM.satisfiesEl_iff ψ).trans ((hψ _ (ULift.up true)).trans
    ((EpistemicKripke.Bisimilar.satisfies_iff bM) Φ).symm)).mp (hEl.mpr hM'))

/-- BAPAL is strictly more expressive than epistemic logic (Proposition `prop.bapalmoreel`,
`3bapal.tex:748-750`). -/
theorem bapal_more_expressive_than_el {A : Type u} {P : Type v} [Nontrivial A] [Infinite P] :
    MoreExpressive (@EpistemicKripke.Satisfies.{u, v, w} A P)
      (@EpistemicKripke.SatisfiesEl.{u, v, w} A P) :=
  ⟨bapal_atLeastAsExpressive_el, not_el_atLeastAsExpressive_bapal⟩

private def modelN {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a b : A) (p : P) : EpistemicModel A P ℤ :=
  EpistemicKripke.ofEquiv
    (fun x y z ↦
      if x = a then y / 2 = z / 2 else if x = b then (y + 1) / 2 = (z + 1) / 2 else y = z)
    (fun x ↦ by split_ifs <;> exact ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩)
    (fun r ↦ if r = p then {y : ℤ | y % 4 = 3 ∨ y % 4 = 0} else ∅)

private def modelO {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a b : A) (p : P) (j : ℕ) : EpistemicModel A P {i : ℤ // i ≤ 4 * (j : ℤ)} :=
  (modelN a b p).restrict {i : ℤ | i ≤ 4 * (j : ℤ)}

private lemma modelO_rel_a {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a b : A) (p : P) (j : ℕ) (x y : {i : ℤ // i ≤ 4 * (j : ℤ)}) :
    (modelO a b p j).Rel a x y ↔ x.1 / 2 = y.1 / 2 := by
  change (modelN a b p).Rel a x.1 y.1 ↔ _
  simp [modelN]

private lemma modelO_rel_b {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    {a b : A} (hab : a ≠ b) (p : P) (j : ℕ) (x y : {i : ℤ // i ≤ 4 * (j : ℤ)}) :
    (modelO a b p j).Rel b x y ↔ (x.1 + 1) / 2 = (y.1 + 1) / 2 := by
  change (modelN a b p).Rel b x.1 y.1 ↔ _
  simp [modelN, hab.symm]

private lemma modelO_val_p {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a b : A) (p : P) (j : ℕ) (x : {i : ℤ // i ≤ 4 * (j : ℤ)}) :
    x ∈ (modelO a b p j).val p ↔ x.1 % 4 = 3 ∨ x.1 % 4 = 0 := by
  change x.1 ∈ (modelN a b p).val p ↔ _
  simp [modelN]

private lemma bisimilar_modelM_modelN {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    {a b : A} (hab : a ≠ b) (p : P) :
    EpistemicKripke.Bisimilar (modelM a p) true (modelN a b p) 0 := by
  refine ⟨fun x y ↦ x = true ↔ y % 4 = 3 ∨ y % 4 = 0, ⟨⟨true, 0, by simp⟩, ?_, ?_, ?_⟩, by simp⟩
  · intro x y hxy r _
    by_cases hrp : r = p
    · subst hrp
      simpa [modelM, modelN] using hxy
    · simp [modelM, modelN, hrp]
  · intro x y hxy c x' hrel
    by_cases hca : c = a
    · by_cases hmod : (2 * (y / 2)) % 4 = 3 ∨ (2 * (y / 2)) % 4 = 0 <;> cases x' <;>
        first
        | exact ⟨2 * (y / 2) + 1, by simp [modelN, hca]; omega, by simp; omega⟩
        | exact ⟨2 * (y / 2), by simp [modelN, hca], by simp; omega⟩
    · exact ⟨y, (modelN a b p).rel_refl c y, (by simpa [modelM, hca] using hrel : x = x') ▸ hxy⟩
  · intro x y hxy c y' hrel
    by_cases hca : c = a
    · exact ⟨decide (y' % 4 = 3 ∨ y' % 4 = 0), by simp [modelM, hca], by simp⟩
    · by_cases hcb : c = b
      · have hmod : (y + 1) / 2 = (y' + 1) / 2 := by
          simpa [modelN, hca, hcb, hab.symm] using hrel
        refine ⟨x, (modelM a p).rel_refl c x, hxy.trans ?_⟩
        omega
      · exact ⟨x, (modelM a p).rel_refl c x,
          (by simpa [modelN, hca, hcb] using hrel : y = y') ▸ hxy⟩

private lemma nBisimilar_modelN_modelO {A : Type u} {P : Type v} [DecidableEq A] [DecidableEq P]
    (a b : A) (p : P) (j k : ℕ) (x : ℤ) (hx : x + (k : ℤ) ≤ 4 * (j : ℤ)) :
    EpistemicKripke.IsQNBisimulation Set.univ (modelN a b p) (modelO a b p j)
      (fun u v ↦ u = v.1) k x ⟨x, by omega⟩ := by
  induction k generalizing x with
  | zero => exact ⟨rfl, fun _ _ ↦ Iff.rfl⟩
  | succ k ih =>
    refine ⟨rfl, fun _ _ ↦ Iff.rfl, fun c t ht ↦ ?_, fun c t' ht' ↦ ?_⟩
    · have htx : t ≤ x + 1 := by
        simp only [modelN, EpistemicKripke.ofEquiv_rel] at ht
        split_ifs at ht <;> omega
      exact ⟨⟨t, by omega⟩, ht, ih t (by omega)⟩
    · have ht'n : (modelN a b p).Rel c x t'.1 := ht'
      have ht'x : t'.1 ≤ x + 1 := by
        simp only [modelN, EpistemicKripke.ofEquiv_rel] at ht'n
        split_ifs at ht'n <;> omega
      exact ⟨t'.1, ht'n, by simpa using ih t'.1 (by omega)⟩

private def distinguish {A : Type u} {P : Type v} (a b : A) (p : P) : ℕ → EpistemicFormula A P
  | 0 => .know a (.atom p)
  | n + 1 =>
      (EpistemicFormula.hatK (if n % 2 = 0 then b else a) (distinguish a b p n)).and
        (distinguish a b p n).neg

private lemma satisfiesEl_distinguish_iff {A : Type u} {P : Type v}
    [DecidableEq A] [DecidableEq P] {a b : A} (hab : a ≠ b) (p : P) (j : ℕ) :
    ∀ (n : ℕ) (x : {i : ℤ // i ≤ 4 * (j : ℤ)}),
      (modelO a b p j).SatisfiesEl x (distinguish a b p n) ↔ x.1 = 4 * (j : ℤ) - (n : ℤ) := by
  intro n
  induction n with
  | zero =>
    intro x
    change (∀ t, (modelO a b p j).Rel a x t → t ∈ (modelO a b p j).val p) ↔
      x.1 = 4 * (j : ℤ) - ↑(0 : ℕ)
    simp only [modelO_rel_a, modelO_val_p]
    refine ⟨fun h ↦ by_contra fun hne ↦ ?_, fun hx t ht ↦ by omega⟩
    have hxlt : x.1 < 4 * (j : ℤ) := lt_of_le_of_ne x.2 hne
    have hmod : x.1 % 4 = 0 ∨ x.1 % 4 = 1 ∨ x.1 % 4 = 2 ∨ x.1 % 4 = 3 := by omega
    rcases hmod with h0 | h1 | h2 | h3
    · have hbad := h ⟨x.1 + 1, by omega⟩ (by dsimp; omega)
      dsimp at hbad
      omega
    · have hbad := h x rfl
      omega
    · have hbad := h x rfl
      omega
    · have hbad := h ⟨x.1 - 1, by omega⟩ (by dsimp; omega)
      dsimp at hbad
      omega
  | succ n ih =>
    intro x
    change ((modelO a b p j).SatisfiesEl x
        (.hatK (if n % 2 = 0 then b else a) (distinguish a b p n)) ∧
      ¬ (modelO a b p j).SatisfiesEl x (distinguish a b p n)) ↔
      x.1 = 4 * (j : ℤ) - ↑(n + 1)
    simp only [EpistemicKripke.satisfiesEl_hatK, ih]
    have hmem : 4 * (j : ℤ) - (n : ℤ) ≤ 4 * (j : ℤ) := by omega
    by_cases hn : n % 2 = 0 <;> simp only [hn, ↓reduceIte, modelO_rel_b hab, modelO_rel_a] <;>
      exact ⟨fun ⟨⟨y, _, _⟩, _⟩ ↦ by omega,
        fun hx ↦ ⟨⟨⟨4 * (j : ℤ) - (n : ℤ), hmem⟩, by dsimp; omega, rfl⟩, by omega⟩⟩

private def distinguishFour {A : Type u} {P : Type v} (a b : A) (p : P) (k : ℕ) :
    EpistemicFormula A P :=
  (((distinguish a b p (k + 3)).or (distinguish a b p (k + 2))).or
    (distinguish a b p (k + 1))).or (distinguish a b p k)

private lemma satisfiesEl_distinguishFour_iff {A : Type u} {P : Type v}
    [DecidableEq A] [DecidableEq P] {a b : A} (hab : a ≠ b) (p : P) (j k : ℕ)
    (x : {i : ℤ // i ≤ 4 * (j : ℤ)}) :
    (modelO a b p j).SatisfiesEl x (distinguishFour a b p k) ↔
      4 * (j : ℤ) - (k : ℤ) - 3 ≤ x.1 ∧ x.1 ≤ 4 * (j : ℤ) - (k : ℤ) := by
  simp only [distinguishFour, EpistemicKripke.satisfiesEl_or, satisfiesEl_distinguish_iff hab p j]
  omega

private lemma satisfies_witness_modelO_threeState {A : Type u} {P : Type v}
    [DecidableEq A] [DecidableEq P] {a b : A} (hab : a ≠ b) (p : P) (j : ℕ) (hj : 0 < j)
    (T : Set {i : ℤ // i ≤ 4 * (j : ℤ)}) (hT : ∀ x, x ∈ T ↔ x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0) :
    let t₀ : {i : ℤ // i ≤ 4 * (j : ℤ)} := ⟨0, by omega⟩
    (EpistemicKripke.Satisfies ((modelO a b p j).restrict T)) ⟨t₀,
      (hT t₀).mpr (Or.inr (Or.inr rfl))⟩
      ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p))))) := by
  intro t₀
  have ht₀ : t₀ ∈ T := (hT t₀).mpr (Or.inr (Or.inr rfl))
  simp only [EpistemicKripke.satisfies_and, EpistemicKripke.satisfies_neg,
    EpistemicKripke.satisfies_know, EpistemicKripke.satisfies_atom, EpistemicKripke.restrict_rel,
    EpistemicKripke.restrict_val, modelO_rel_a, modelO_rel_b hab, modelO_val_p]
  refine ⟨fun t ht ↦ ?_, fun hNK ↦ ?_⟩
  · have htT := (hT t.1).mp t.2
    dsimp [t₀] at ht
    omega
  · have hbad := hNK ⟨⟨-1, by omega⟩, (hT _).mpr (Or.inr (Or.inl rfl))⟩ rfl
      ⟨⟨-2, by omega⟩, (hT _).mpr (Or.inl rfl)⟩ rfl
    dsimp at hbad
    omega

private lemma modelN_not_atLeastAsExpressive_of_witness {A : Type u} {P : Type v} {L : Type*}
    [DecidableEq A] [DecidableEq P] (a b : A) (p : P)
    (sem : ∀ {S : Type w}, EpistemicModel A P S → S → L → Prop) (Φ : L)
    (hN : ¬ sem (uliftModel.{u, v, w} (modelN a b p)) (ULift.up 0) Φ)
    (hO : ∀ j : ℕ, 0 < j →
      sem (uliftModel.{u, v, w} (modelO a b p j)) (ULift.up ⟨0, by omega⟩) Φ) :
    ¬ AtLeastAsExpressive (@EpistemicKripke.Satisfies.{u, v, w} A P) sem := by
  intro h
  rcases h Φ with ⟨ψ, hψ⟩
  let j : ℕ := ψ.annModalDepth + 1
  have hNOψ : (EpistemicKripke.Satisfies (modelN a b p)) 0 ψ ↔
    (EpistemicKripke.Satisfies (modelO a b p j)) ⟨0, by omega⟩ ψ :=
    EpistemicKripke.NBisimilar.satisfies_iff
      ⟨fun u v ↦ u = v.1, nBisimilar_modelN_modelO a b p j ψ.annModalDepth 0 (by omega)⟩ le_rfl
  have hOψ : (EpistemicKripke.Satisfies (modelO a b p j)) ⟨0, by omega⟩ ψ :=
    ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_uliftModel.{u, v, w} (modelO a b p j) ⟨0,
      by omega⟩)) ψ).mpr
      ((hψ (uliftModel (modelO a b p j)) (ULift.up ⟨0, by omega⟩)).mpr (hO j (Nat.succ_pos _)))
  have hNψ : (EpistemicKripke.Satisfies (uliftModel.{u, v, w} (modelN a b p))) (ULift.up 0) ψ :=
    ((EpistemicKripke.Bisimilar.satisfies_iff (bisimilar_uliftModel.{u, v,
      w} (modelN a b p) 0)) ψ).mp (hNOψ.mpr hOψ)
  exact hN ((hψ (uliftModel (modelN a b p)) (ULift.up 0)).mp hNψ)

/-- BAPAL is not at least as expressive as APAL (Proposition `prop.notasap`,
`3bapal.tex:785-787`). -/
theorem not_bapal_atLeastAsExpressive_apal {A : Type u} {P : Type v} [Nontrivial A] [Nonempty P] :
    ¬ AtLeastAsExpressive (@EpistemicKripke.Satisfies.{u, v, w} A P)
        (@EpistemicKripke.SatisfiesApal.{u, v, w} A P) := by
  classical
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  rcases ‹Nonempty P› with ⟨p⟩
  let Φ : Formula A P := .dia ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p)))))
  refine modelN_not_atLeastAsExpressive_of_witness a b p
    (@EpistemicKripke.SatisfiesApal.{u, v, w} A P) Φ ?_ fun j hj ↦ ?_
  · rw [← (EpistemicKripke.Bisimilar.satisfiesApal_iff ((bisimilar_modelM_modelN hab p).trans
        (bisimilar_uliftModel.{u, v, w} (modelN a b p) 0))) Φ,
      EpistemicKripke.satisfiesApal_dia]
    rintro ⟨φ₀, hφ₀, hsat⟩
    have hepi : ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p))))).IsEpistemic :=
      .and (.know a (.atom p)) (.neg (.know b (.know a (.atom p))))
    rw [satisfiesApal_eq_satisfies_of_isEpistemic _ _ hepi] at hsat
    exact not_restrict_epistemicWitness_of_rel_b_eq
      (fun t ht ↦ by simpa [modelM, hab.symm] using ht)
      ((EpistemicKripke.truthSet (modelM a p)) (embedEpistemic φ₀)) hφ₀ hsat
  · rw [← (EpistemicKripke.Bisimilar.satisfiesApal_iff (bisimilar_uliftModel.{u, v,
    w} (modelO a b p j) ⟨0, by omega⟩)) Φ,
      EpistemicKripke.satisfiesApal_dia]
    let φ₀ : EpistemicFormula A P := ((distinguish a b p (4 * j + 2)).or
      (distinguish a b p (4 * j + 1))).or (distinguish a b p (4 * j))
    have hφ₀_iff : ∀ x : {i : ℤ // i ≤ 4 * (j : ℤ)},
        (EpistemicKripke.Satisfies (modelO a b p j)) x (embedEpistemic φ₀) ↔
          x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 :=
      fun x ↦ by
        rw [EpistemicKripke.satisfies_embedEpistemic]
        simp only [φ₀, EpistemicKripke.satisfiesEl_or, satisfiesEl_distinguish_iff hab p j]
        omega
    refine ⟨φ₀, (hφ₀_iff ⟨0, by omega⟩).mpr (Or.inr (Or.inr rfl)), ?_⟩
    have hepi : ((Formula.know a (.atom p)).and (.neg (.know b (.know a (.atom p))))).IsEpistemic :=
      .and (.know a (.atom p)) (.neg (.know b (.know a (.atom p))))
    rw [satisfiesApal_eq_satisfies_of_isEpistemic _ _ hepi]
    exact satisfies_witness_modelO_threeState hab p j hj _
      (fun x ↦ (EpistemicKripke.mem_truthSet_iff _ _ _).trans (hφ₀_iff x))

/-- BAPAL is not at least as expressive as group announcement logic (Section 3 corollary,
`3bapal.tex:868`). -/
theorem not_bapal_atLeastAsExpressive_gal {A : Type u} {P : Type v} [Nontrivial A] [Nonempty P] :
    ¬ AtLeastAsExpressive (@EpistemicKripke.Satisfies.{u, v, w} A P)
        (@EpistemicKripke.SatisfiesGal.{u, v, w} A P) := by
  classical
  rcases exists_pair_ne A with ⟨a, b, hab⟩
  rcases ‹Nonempty P› with ⟨p⟩
  let Φ : GalFormula A P := .diaGroup {a, b}
    (.ofEpistemic (.and (.know a (.atom p)) (.neg (.know b (.know a (.atom p))))))
  refine modelN_not_atLeastAsExpressive_of_witness a b p
    (@EpistemicKripke.SatisfiesGal.{u, v, w} A P) Φ ?_ fun j hj ↦ ?_
  · rw [← (EpistemicKripke.Bisimilar.satisfiesGal_iff ((bisimilar_modelM_modelN hab p).trans
        (bisimilar_uliftModel.{u, v, w} (modelN a b p) 0))) Φ,
      EpistemicKripke.satisfiesGal_diaGroup]
    rintro ⟨χ, hχ, hsat⟩
    rw [EpistemicKripke.satisfiesGal_ofEpistemic] at hsat
    exact not_restrict_epistemicWitness_of_rel_b_eq
      (fun t ht ↦ by simpa [modelM, hab.symm] using ht) _ hχ hsat
  · rw [← (EpistemicKripke.Bisimilar.satisfiesGal_iff (bisimilar_uliftModel.{u, v,
    w} (modelO a b p j) ⟨0, by omega⟩)) Φ,
      EpistemicKripke.satisfiesGal_diaGroup]
    let χ₀ : A → EpistemicFormula A P := fun ag ↦
      if ag = a then distinguishFour a b p (4 * j - 1) else distinguishFour a b p (4 * j)
    let χ : ∀ ag : A, ag ∈ ({a, b} : Finset A) → EpistemicFormula A P := fun ag _ ↦ χ₀ ag
    have hT_iff : ∀ x : {i : ℤ // i ≤ 4 * (j : ℤ)}, (∀ ag (hag : ag ∈ ({a, b} : Finset A)),
        (EpistemicKripke.Satisfies (modelO a b p j)) x (.know ag (embedEpistemic (χ ag hag)))) ↔
        x.1 = -2 ∨ x.1 = -1 ∨ x.1 = 0 := by
      intro x
      simp only [EpistemicKripke.satisfies_know, EpistemicKripke.satisfies_embedEpistemic]
      refine ⟨fun hx ↦ ?_, fun hx ag hag y hr ↦ ?_⟩
      · have hxa := (satisfiesEl_distinguishFour_iff hab p j (4 * j - 1) x).mp (by
          simpa [χ, χ₀] using hx a (by simp) x ((modelO a b p j).rel_refl a x))
        have hxb := (satisfiesEl_distinguishFour_iff hab p j (4 * j) x).mp (by
          simpa [χ, χ₀, hab.symm] using hx b (by simp) x ((modelO a b p j).rel_refl b x))
        omega
      · rcases Finset.mem_insert.mp hag with hag | hag
        · have hxy := (modelO_rel_a a b p j x y).mp (hag ▸ hr)
          simpa [χ, χ₀, hag] using
            (satisfiesEl_distinguishFour_iff hab p j (4 * j - 1) y).mpr (by omega)
        · have hbg := Finset.mem_singleton.mp hag
          have hxy := (modelO_rel_b hab p j x y).mp (hbg ▸ hr)
          simpa [χ, χ₀, hbg, hab.symm] using
            (satisfiesEl_distinguishFour_iff hab p j (4 * j) y).mpr (by omega)
    refine ⟨χ, (hT_iff ⟨0, by omega⟩).mpr (Or.inr (Or.inr rfl)), ?_⟩
    rw [EpistemicKripke.satisfiesGal_ofEpistemic]
    exact satisfies_witness_modelO_threeState hab p j hj _ hT_iff

/-- Joint standing-hypothesis non-vacuity witness: `Bool` (two distinct agents) and `ℕ`
(countably infinite atoms) satisfy all Section 2–3 standing assumptions simultaneously and inhabit
non-bisimilar multi-world epistemic models. -/
theorem nonvacuity_standing_hypotheses :
    Nontrivial Bool ∧ Countable Bool ∧ Infinite ℕ ∧ Countable ℕ ∧
      MoreExpressive (@EpistemicKripke.Satisfies.{0, 0, 0} Bool ℕ)
        (@EpistemicKripke.SatisfiesEl.{0, 0, 0} Bool ℕ) :=
  ⟨inferInstance, inferInstance, inferInstance, inferInstance, bapal_more_expressive_than_el⟩

end Papers.arxiv_1712_05310
