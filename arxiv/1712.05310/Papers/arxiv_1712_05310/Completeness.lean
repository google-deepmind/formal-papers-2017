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

public import Papers.arxiv_1712_05310.Axiomatization
import Mathlib.Basic.Countable.Basic

/-!
# Canonical-Model Completeness of BAPAL

This module formalizes the completeness theorems of Section 4 of Hans van Ditmarsch and Tim French,
*Quantifying over boolean announcements* (`arXiv:1712.05310`, `3bapal.tex` lines 941–976), proved
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
megatheorems:

* `Formula.instCountable` and `NecForm.instCountable`: countability of BAPAL formulas and necessity
  forms over countable agent and atom sets.
* `ProvableOmega.complete` (Proposition at `3bapal.tex:943-945`, following Balbiani and van
  Ditmarsch 2015): canonical-model completeness of `\axiombapal^\omega` over countable `A` and `P`
  via Rasiowa–Sikorski / Goldblatt necessity-form saturation (`exists_omegaMCS_extending`) and the
  Truth Lemma (`canonical_truth_lemma`).
* `Provable1.complete` and `Provable.complete` (Theorem at `3bapal.tex:974-976`): completeness of
  the finitary axiomatizations `\axiombapal^1` and `\axiombapal`, plus `provable_iff_valid`.
-/

public section

namespace Papers.arxiv_1712_05310

open PaperLib

universe u v w

/-! ### Canonical-Model Completeness of `\axiombapal^\omega`, `\axiombapal^1`, and `\axiombapal` -/

section Completeness

variable {A : Type u} {P : Type v}

private def Formula.toTokens : Formula A P → List (Fin 5 ⊕ A ⊕ P)
  | .atom p => [Sum.inr (Sum.inr p)]
  | .neg φ => Sum.inl 0 :: φ.toTokens
  | .and φ ψ => Sum.inl 1 :: (φ.toTokens ++ ψ.toTokens)
  | .know a φ => Sum.inl 2 :: Sum.inr (Sum.inl a) :: φ.toTokens
  | .ann φ ψ => Sum.inl 3 :: (φ.toTokens ++ ψ.toTokens)
  | .box φ => Sum.inl 4 :: φ.toTokens

private lemma Formula.toTokens_parse_aux :
    ∀ (φ ψ : Formula A P) (r₁ r₂ : List (Fin 5 ⊕ A ⊕ P)),
      φ.toTokens ++ r₁ = ψ.toTokens ++ r₂ → φ = ψ ∧ r₁ = r₂
  | .atom p, .atom q, r₁, r₂, h => by
    simp only [toTokens, List.singleton_append, List.cons.injEq, Sum.inr.injEq] at h
    exact ⟨congrArg Formula.atom h.1, h.2⟩
  | .neg φ, .neg ψ, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, true_and] at h
    rcases toTokens_parse_aux φ ψ r₁ r₂ h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .and φ₁ φ₂, .and ψ₁ ψ₂, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    rcases toTokens_parse_aux φ₁ ψ₁ (φ₂.toTokens ++ r₁) (ψ₂.toTokens ++ r₂) h with ⟨rfl, h'⟩
    rcases toTokens_parse_aux φ₂ ψ₂ r₁ r₂ h' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .know a φ, .know b ψ, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq,
      true_and] at h
    rcases h with ⟨rfl, h⟩
    rcases toTokens_parse_aux φ ψ r₁ r₂ h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .ann φ₁ φ₂, .ann ψ₁ ψ₂, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.append_assoc, List.cons.injEq, true_and] at h
    rcases toTokens_parse_aux φ₁ ψ₁ (φ₂.toTokens ++ r₁) (ψ₂.toTokens ++ r₂) h with ⟨rfl, h'⟩
    rcases toTokens_parse_aux φ₂ ψ₂ r₁ r₂ h' with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .box φ, .box ψ, r₁, r₂, h => by
    simp only [toTokens, List.cons_append, List.cons.injEq, true_and] at h
    rcases toTokens_parse_aux φ ψ r₁ r₂ h with ⟨rfl, rfl⟩
    exact ⟨rfl, rfl⟩
  | .atom _, .neg _, _, _, h | .atom _, .and _ _, _, _, h | .atom _, .know _ _, _, _, h
  | .atom _, .ann _ _, _, _, h | .atom _, .box _, _, _, h
  | .neg _, .atom _, _, _, h | .neg _, .and _ _, _, _, h | .neg _, .know _ _, _, _, h
  | .neg _, .ann _ _, _, _, h | .neg _, .box _, _, _, h
  | .and _ _, .atom _, _, _, h | .and _ _, .neg _, _, _, h | .and _ _, .know _ _, _, _, h
  | .and _ _, .ann _ _, _, _, h | .and _ _, .box _, _, _, h
  | .know _ _, .atom _, _, _, h | .know _ _, .neg _, _, _, h | .know _ _, .and _ _, _, _, h
  | .know _ _, .ann _ _, _, _, h | .know _ _, .box _, _, _, h
  | .ann _ _, .atom _, _, _, h | .ann _ _, .neg _, _, _, h | .ann _ _, .and _ _, _, _, h
  | .ann _ _, .know _ _, _, _, h | .ann _ _, .box _, _, _, h
  | .box _, .atom _, _, _, h | .box _, .neg _, _, _, h | .box _, .and _ _, _, _, h
  | .box _, .know _ _, _, _, h | .box _, .ann _ _, _, _, h => by simp [toTokens] at h

private def encodeNatList : List ℕ → ℕ
  | [] => 0
  | k :: l => Nat.pairEquiv (k, encodeNatList l) + 1

private lemma encodeNatList_injective : Function.Injective encodeNatList := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp [encodeNatList] at h ⊢
  | cons k₁ l₁ ih =>
    cases l₂ with
    | nil => simp [encodeNatList] at h
    | cons k₂ l₂ =>
      have hp : (k₁, encodeNatList l₁) = (k₂, encodeNatList l₂) :=
        Nat.pairEquiv.injective (Nat.succ.inj h)
      exact congrArg₂ List.cons (Prod.mk.inj hp).1 (ih (Prod.mk.inj hp).2)

private lemma countable_of_toList {α β : Type*} [Countable β] (toL : α → List β)
    (htoL : Function.Injective toL) : Countable α := by
  rcases exists_injective_nat β with ⟨f, hf⟩
  have hmap : Function.Injective (List.map f) := by
    intro l₁ l₂ hm
    induction l₁ generalizing l₂ with
    | nil => cases l₂ <;> simp at hm ⊢
    | cons x l₁ ih =>
      cases l₂ with
      | nil => simp at hm
      | cons y l₂ =>
        simp only [List.map_cons, List.cons.injEq] at hm
        exact congrArg₂ List.cons (hf hm.1) (ih hm.2)
  exact (encodeNatList_injective.comp (hmap.comp htoL)).countable

/-- `Formula A P` is countable whenever `A` and `P` are countable. -/
instance Formula.instCountable [Countable A] [Countable P] : Countable (Formula A P) :=
  countable_of_toList Formula.toTokens fun φ ψ h ↦
    (Formula.toTokens_parse_aux φ ψ [] [] (by simpa using h)).1

private def NecForm.toTokens : NecForm A P → List (Fin 4 ⊕ A ⊕ Formula A P)
  | .hole => [Sum.inl 0]
  | .imp φ ψ => Sum.inl 1 :: Sum.inr (Sum.inr φ) :: ψ.toTokens
  | .know a ψ => Sum.inl 2 :: Sum.inr (Sum.inl a) :: ψ.toTokens
  | .ann φ ψ => Sum.inl 3 :: Sum.inr (Sum.inr φ) :: ψ.toTokens

private lemma NecForm.toTokens_injective :
    Function.Injective (NecForm.toTokens (A := A) (P := P)) := by
  intro ψ₁ ψ₂ h
  induction ψ₁ generalizing ψ₂ with
  | hole => cases ψ₂ <;> simp [toTokens] at h ⊢
  | imp φ₁ ψ₁ ih =>
    cases ψ₂ with
    | imp φ₂ ψ₂ =>
      simp only [toTokens, List.cons.injEq, Sum.inr.injEq, true_and] at h
      exact congrArg₂ NecForm.imp h.1 (ih h.2)
    | _ => simp [toTokens] at h
  | know a₁ ψ₁ ih =>
    cases ψ₂ with
    | know a₂ ψ₂ =>
      simp only [toTokens, List.cons.injEq, Sum.inr.injEq, Sum.inl.injEq, true_and] at h
      exact congrArg₂ NecForm.know h.1 (ih h.2)
    | _ => simp [toTokens] at h
  | ann φ₁ ψ₁ ih =>
    cases ψ₂ with
    | ann φ₂ ψ₂ =>
      simp only [toTokens, List.cons.injEq, Sum.inr.injEq, true_and] at h
      exact congrArg₂ NecForm.ann h.1 (ih h.2)
    | _ => simp [toTokens] at h

/-- `NecForm A P` is countable whenever `A` and `P` are countable. -/
instance NecForm.instCountable [Countable A] [Countable P] : Countable (NecForm A P) :=
  countable_of_toList NecForm.toTokens NecForm.toTokens_injective

private lemma ProvableOmega.taut {φ : Formula A P} (h : φ.IsPropTautology) : ProvableOmega φ :=
  .ax (.propTaut h)

private lemma ProvableOmega.imp_trans {φ ψ χ : Formula A P}
    (h₁ : ProvableOmega (φ.imp ψ)) (h₂ : ProvableOmega (ψ.imp χ)) : ProvableOmega (φ.imp χ) :=
  .mp h₂ (.mp h₁ (.taut fun _ ↦ by simp; tauto))

private lemma ProvableOmega.iff_mp_left {φ ψ : Formula A P} (h : ProvableOmega (φ.iff ψ)) :
    ProvableOmega (φ.imp ψ) :=
  .mp h (.taut fun _ ↦ by simp; tauto)

private lemma ProvableOmega.iff_mp_right {φ ψ : Formula A P} (h : ProvableOmega (φ.iff ψ)) :
    ProvableOmega (ψ.imp φ) :=
  .mp h (.taut fun _ ↦ by simp; tauto)

private lemma ProvableOmega.iff_intro {φ ψ : Formula A P}
    (h₁ : ProvableOmega (φ.imp ψ)) (h₂ : ProvableOmega (ψ.imp φ)) : ProvableOmega (φ.iff ψ) :=
  .mp h₂ (.mp h₁ (.taut fun _ ↦ by simp; tauto))

private lemma ProvableOmega.iff_symm {φ ψ : Formula A P} (h : ProvableOmega (φ.iff ψ)) :
    ProvableOmega (ψ.iff φ) :=
  .iff_intro (.iff_mp_right h) (.iff_mp_left h)

private lemma ProvableOmega.iff_trans {φ ψ χ : Formula A P}
    (h₁ : ProvableOmega (φ.iff ψ)) (h₂ : ProvableOmega (ψ.iff χ)) : ProvableOmega (φ.iff χ) :=
  .iff_intro (.imp_trans (.iff_mp_left h₁) (.iff_mp_left h₂))
    (.imp_trans (.iff_mp_right h₂) (.iff_mp_right h₁))

private lemma ProvableOmega.know_imp (a : A) {φ ψ : Formula A P} (h : ProvableOmega (φ.imp ψ)) :
    ProvableOmega ((Formula.know a φ).imp (.know a ψ)) :=
  .mp (.necK a h) (.ax (.axiomK a φ ψ))

private lemma ProvableOmega.neg_imp_ann (α ψ : Formula A P) :
    ProvableOmega (α.neg.imp (.ann α ψ)) := by
  induction ψ generalizing α with
  | atom p => exact .mp (.ax (.axiomAP α p)) (.taut Formula.taut_neg_imp_of_iff)
  | neg χ _ => exact .mp (.ax (.axiomAN α χ)) (.taut Formula.taut_neg_imp_of_iff)
  | and χ₁ χ₂ ih₁ ih₂ =>
    exact .mp (ih₂ α) (.mp (ih₁ α) (.mp (.ax (.axiomAC α χ₁ χ₂)) (.taut Formula.taut_neg_imp_and)))
  | know a χ _ => exact .mp (.ax (.axiomAK a α χ)) (.taut Formula.taut_neg_imp_of_iff)
  | ann β χ _ ihχ =>
    exact .mp (.ax (.axiomAA α β χ)) (.mp (ihχ (α.and (.ann α β))) (.taut Formula.taut_neg_imp_aa))
  | box χ ih =>
    refine .rBoxOmega (ψ := NecForm.imp α.neg (.ann α .hole)) fun φ₀ ↦ ?_
    exact .mp (.ax (.axiomAA α φ₀.toFormula χ)) (.mp (ih (α.and (.ann α φ₀.toFormula)))
      (.taut Formula.taut_neg_imp_aa))

private lemma ProvableOmega.ann_imp_iff (α φ ψ : Formula A P) :
    ProvableOmega ((Formula.ann α (φ.imp ψ)).iff ((Formula.ann α φ).imp (.ann α ψ))) :=
  .mp (.neg_imp_ann α ψ) (.mp (.ax (.axiomAN α ψ))
    (.mp (.ax (.axiomAC α φ ψ.neg)) (.mp (.ax (.axiomAN α (φ.and ψ.neg)))
      (.taut Formula.taut_ann_imp))))

private lemma ProvableOmega.ann_mono (α : Formula A P) {φ ψ : Formula A P}
    (h : ProvableOmega (φ.imp ψ)) : ProvableOmega ((Formula.ann α φ).imp (.ann α ψ)) :=
  .mp (.necA α h) (.iff_mp_left (.ann_imp_iff α φ ψ))

private lemma ProvableOmega.ann_congr_bool {α₁ α₂ : Formula A P}
    (hα : ProvableOmega (α₁.iff α₂)) (φ₀ : BoolFormula P) :
    ProvableOmega ((Formula.ann α₁ φ₀.toFormula).iff (.ann α₂ φ₀.toFormula)) := by
  induction φ₀ with
  | atom p =>
    exact .mp (.ax (.axiomAP α₂ p)) (.mp (.ax (.axiomAP α₁ p))
      (.mp hα (.taut Formula.taut_congr_imp_same)))
  | neg φ₀ ih =>
    exact .mp ih (.mp (.ax (.axiomAN α₂ φ₀.toFormula))
      (.mp (.ax (.axiomAN α₁ φ₀.toFormula)) (.mp hα (.taut Formula.taut_congr_an))))
  | and φ₁ φ₂ ih₁ ih₂ =>
    exact .mp ih₂ (.mp ih₁ (.mp (.ax (.axiomAC α₂ φ₁.toFormula φ₂.toFormula))
      (.mp (.ax (.axiomAC α₁ φ₁.toFormula φ₂.toFormula)) (.taut Formula.taut_congr_ac))))

private lemma ProvableOmega.ann_congr_left {α₁ α₂ : Formula A P}
    (hα : ProvableOmega (α₁.iff α₂)) (φ : Formula A P) :
    ProvableOmega ((Formula.ann α₁ φ).iff (.ann α₂ φ)) := by
  induction φ generalizing α₁ α₂ with
  | atom p =>
    exact .mp (.ax (.axiomAP α₂ p)) (.mp (.ax (.axiomAP α₁ p))
      (.mp hα (.taut Formula.taut_congr_imp_same)))
  | neg φ ih =>
    exact .mp (ih hα) (.mp (.ax (.axiomAN α₂ φ))
      (.mp (.ax (.axiomAN α₁ φ)) (.mp hα (.taut Formula.taut_congr_an))))
  | and φ₁ φ₂ ih₁ ih₂ =>
    exact .mp (ih₂ hα) (.mp (ih₁ hα) (.mp (.ax (.axiomAC α₂ φ₁ φ₂))
      (.mp (.ax (.axiomAC α₁ φ₁ φ₂)) (.taut Formula.taut_congr_ac))))
  | know a φ ih =>
    have hk : ProvableOmega ((Formula.know a (.ann α₁ φ)).iff (.know a (.ann α₂ φ))) :=
      .iff_intro (.know_imp a (.iff_mp_left (ih hα))) (.know_imp a (.iff_mp_right (ih hα)))
    exact .mp hk (.mp (.ax (.axiomAK a α₂ φ))
      (.mp (.ax (.axiomAK a α₁ φ)) (.mp hα (.taut Formula.taut_congr_ak))))
  | ann β φ ihβ ihφ =>
    have hcomb : ProvableOmega ((α₁.and (.ann α₁ β)).iff (α₂.and (.ann α₂ β))) :=
      .mp (ihβ hα) (.mp hα (.taut Formula.taut_congr_guard))
    exact .iff_trans (.ax (.axiomAA α₁ β φ))
      (.iff_trans (ihφ hcomb) (.iff_symm (.ax (.axiomAA α₂ β φ))))
  | box φ ih =>
    have step : ∀ {γ₁ γ₂ : Formula A P}, ProvableOmega (γ₁.iff γ₂) →
        ProvableOmega ((Formula.ann γ₁ (.box φ)).imp (.ann γ₂ (.box φ))) := by
      intro γ₁ γ₂ hγ
      refine .rBoxOmega (ψ := NecForm.imp (.ann γ₁ (.box φ)) (.ann γ₂ .hole)) fun φ₀ ↦ ?_
      have s1 : ProvableOmega ((Formula.ann γ₁ (.box φ)).imp (.ann γ₁ (.ann φ₀.toFormula φ))) :=
        .ann_mono γ₁ (.ax (.axiomABox φ φ₀))
      have hguard : ProvableOmega ((γ₁.and (.ann γ₁ φ₀.toFormula)).iff
          (γ₂.and (.ann γ₂ φ₀.toFormula))) :=
        .mp (.ann_congr_bool hγ φ₀) (.mp hγ (.taut Formula.taut_congr_guard))
      exact .imp_trans s1 (.imp_trans (.iff_mp_left (.ax (.axiomAA γ₁ φ₀.toFormula φ)))
        (.imp_trans (.iff_mp_left (ih hguard))
          (.iff_mp_right (.ax (.axiomAA γ₂ φ₀.toFormula φ)))))
    exact .iff_intro (step hα) (step (.iff_symm hα))

private lemma ProvableOmega.ann_topOf_iff (p₀ : P) (χ : Formula A P) :
    ProvableOmega ((Formula.ann (.topOf p₀) χ).iff χ) := by
  induction χ with
  | atom p => exact .mp (.ax (.axiomAP (.topOf p₀) p)) (.taut (Formula.taut_top_imp p₀))
  | neg χ ih =>
    exact .mp ih (.mp (.ax (.axiomAN (.topOf p₀) χ)) (.taut (Formula.taut_top_an p₀)))
  | and χ₁ χ₂ ih₁ ih₂ =>
    exact .mp ih₂ (.mp ih₁ (.mp (.ax (.axiomAC (.topOf p₀) χ₁ χ₂)) (.taut Formula.taut_top_ac)))
  | know a χ ih =>
    have hk : ProvableOmega ((Formula.know a (.ann (.topOf p₀) χ)).iff (.know a χ)) :=
      .iff_intro (.know_imp a (.iff_mp_left ih)) (.know_imp a (.iff_mp_right ih))
    exact .mp hk (.mp (.ax (.axiomAK a (.topOf p₀) χ)) (.taut (Formula.taut_top_ak p₀)))
  | ann β χ ihβ _ =>
    have hcomb : ProvableOmega (((Formula.topOf p₀).and (.ann (.topOf p₀) β)).iff β) :=
      .mp ihβ (.taut (Formula.taut_top_and_iff p₀))
    exact .iff_trans (.ax (.axiomAA (.topOf p₀) β χ)) (.ann_congr_left hcomb χ)
  | box φ _ =>
    have bool_top : ∀ φ₀ : BoolFormula P,
        ProvableOmega (A := A) (((Formula.topOf p₀).and (.ann (.topOf p₀) φ₀.toFormula)).iff
          φ₀.toFormula) := by
      intro φ₀
      induction φ₀ with
      | atom p => exact .mp (.ax (.axiomAP (.topOf p₀) p)) (.taut (Formula.taut_top_guard_fwd p₀))
      | neg ψ₀ ih =>
        have ih' : ProvableOmega (A := A) (((Formula.topOf p₀).ann ψ₀.toFormula).iff
            ψ₀.toFormula) :=
          .mp ih (.taut (Formula.taut_top_neg_step p₀))
        have h2 : ProvableOmega (A := A) (((Formula.topOf p₀).ann ψ₀.toFormula.neg).iff
            ψ₀.toFormula.neg) :=
          .mp ih' (.mp (.ax (.axiomAN (.topOf p₀) ψ₀.toFormula)) (.taut (Formula.taut_top_an p₀)))
        exact .mp h2 (.taut (Formula.taut_top_and_iff p₀))
      | and ψ₁ ψ₂ ih₁ ih₂ =>
        have ih₁' : ProvableOmega (A := A) (((Formula.topOf p₀).ann ψ₁.toFormula).iff
            ψ₁.toFormula) :=
          .mp ih₁ (.taut (Formula.taut_top_neg_step p₀))
        have ih₂' : ProvableOmega (A := A) (((Formula.topOf p₀).ann ψ₂.toFormula).iff
            ψ₂.toFormula) :=
          .mp ih₂ (.taut (Formula.taut_top_neg_step p₀))
        have h1 : ProvableOmega (A := A)
            (((Formula.topOf p₀).ann (ψ₁.toFormula.and ψ₂.toFormula)).iff
              (ψ₁.toFormula.and ψ₂.toFormula)) :=
          .mp ih₂' (.mp ih₁' (.mp (.ax (.axiomAC (.topOf p₀) ψ₁.toFormula ψ₂.toFormula))
            (.taut Formula.taut_top_ac)))
        exact .mp h1 (.taut (Formula.taut_top_and_iff p₀))
    refine .iff_intro ?_ ?_
    · refine .rBoxOmega (ψ := NecForm.imp (.ann (.topOf p₀) (.box φ)) .hole) fun φ₀ ↦ ?_
      have s1 : ProvableOmega ((Formula.ann (.topOf p₀) (.box φ)).imp
          (.ann (.topOf p₀) (.ann φ₀.toFormula φ))) :=
        .ann_mono (.topOf p₀) (.ax (.axiomABox φ φ₀))
      exact .imp_trans s1 (.imp_trans (.iff_mp_left (.ax (.axiomAA (.topOf p₀) φ₀.toFormula φ)))
        (.iff_mp_left (.ann_congr_left (bool_top φ₀) φ)))
    · refine .rBoxOmega (ψ := NecForm.imp (.box φ) (.ann (.topOf p₀) .hole)) fun φ₀ ↦ ?_
      exact .imp_trans (.ax (.axiomABox φ φ₀))
        (.imp_trans (.iff_mp_right (.ann_congr_left (bool_top φ₀) φ))
          (.iff_mp_right (.ax (.axiomAA (.topOf p₀) φ₀.toFormula φ))))

/-- An `ω`-saturated maximal consistent set (`IsOmegaMCS`) for `\axiombapal^\omega`. -/
private structure IsOmegaMCS (Γ : Set (Formula A P)) : Prop where
  thm : ∀ {θ : Formula A P}, ProvableOmega θ → θ ∈ Γ
  mp : ∀ {θ₁ θ₂ : Formula A P}, θ₁ ∈ Γ → θ₁.imp θ₂ ∈ Γ → θ₂ ∈ Γ
  neg_iff : ∀ θ : Formula A P, θ.neg ∈ Γ ↔ θ ∉ Γ
  box_sat : ∀ (ψ : NecForm A P) (χ : Formula A P),
    (∀ φ₀ : BoolFormula P, ψ.fill (.ann φ₀.toFormula χ) ∈ Γ) → ψ.fill (.box χ) ∈ Γ

private lemma IsOmegaMCS.and_iff {Γ : Set (Formula A P)} (hΓ : IsOmegaMCS Γ)
    (φ ψ : Formula A P) : φ.and ψ ∈ Γ ↔ φ ∈ Γ ∧ ψ ∈ Γ :=
  ⟨fun h ↦ ⟨hΓ.mp h (hΓ.thm (.taut fun _ ↦ by simp; tauto)),
      hΓ.mp h (hΓ.thm (.taut fun _ ↦ by simp))⟩,
    fun ⟨h₁, h₂⟩ ↦ hΓ.mp h₂ (hΓ.mp h₁ (hΓ.thm (.taut fun _ ↦ by simp; tauto)))⟩

private lemma IsOmegaMCS.imp_iff {Γ : Set (Formula A P)} (hΓ : IsOmegaMCS Γ)
    (φ ψ : Formula A P) : φ.imp ψ ∈ Γ ↔ (φ ∈ Γ → ψ ∈ Γ) := by
  change (φ.and ψ.neg).neg ∈ Γ ↔ _
  rw [hΓ.neg_iff, hΓ.and_iff, hΓ.neg_iff]
  tauto

private lemma IsOmegaMCS.iff_iff {Γ : Set (Formula A P)} (hΓ : IsOmegaMCS Γ)
    (φ ψ : Formula A P) : φ.iff ψ ∈ Γ ↔ (φ ∈ Γ ↔ ψ ∈ Γ) := by
  change (φ.imp ψ).and (ψ.imp φ) ∈ Γ ↔ _
  rw [hΓ.and_iff, hΓ.imp_iff, hΓ.imp_iff]
  tauto

/-- Unified Rasiowa–Sikorski / Goldblatt Lindenbaum extension lemma for any `NecForm`-saturated
filter predicate `F : Formula A P → Prop`. -/
private lemma exists_omegaMCS_extending [Countable A] [Countable P] [Nonempty P]
    (F : Formula A P → Prop)
    (hF_thm : ∀ {θ : Formula A P}, ProvableOmega θ → F θ)
    (hF_mp : ∀ {θ₁ θ₂ : Formula A P}, F θ₁ → F (θ₁.imp θ₂) → F θ₂)
    (hF_box : ∀ (ψ : NecForm A P) (χ : Formula A P),
      (∀ φ₀ : BoolFormula P, F (ψ.fill (.ann φ₀.toFormula χ))) → F (ψ.fill (.box χ)))
    {δ₀ : Formula A P} (hδ₀ : ¬ F δ₀.neg) :
    ∃ Γ : Set (Formula A P), IsOmegaMCS Γ ∧ δ₀ ∈ Γ ∧ ∀ η : Formula A P, F η → η ∈ Γ := by
  classical
  rcases ‹Nonempty P› with ⟨p₀⟩
  have : Nonempty (Formula A P ⊕ (NecForm A P × Formula A P)) := ⟨.inl (.atom p₀)⟩
  rcases exists_surjective_nat (Formula A P ⊕ (NecForm A P × Formula A P)) with ⟨enum, henum⟩
  let step : ∀ (δ : Formula A P), ¬ F δ.neg →
      Formula A P ⊕ (NecForm A P × Formula A P) → {δ' : Formula A P // ¬ F δ'.neg ∧
        ProvableOmega (δ'.imp δ)} := fun δ hδ item ↦
    match item with
    | .inl θ =>
      if h : ¬ F (δ.and θ).neg then
        ⟨δ.and θ, h, .taut fun _ ↦ by simp; tauto⟩
      else
        ⟨δ.and θ.neg, fun h₂ ↦ hδ (hF_mp h₂ (hF_mp (not_not.mp h)
          (hF_thm (.taut fun _ ↦ by simp; tauto)))), .taut fun _ ↦ by simp; tauto⟩
    | .inr (ψ, χ) =>
      if h : ¬ F (δ.and (ψ.fill (.box χ)).neg).neg then
        have hex : ∃ φ₀ : BoolFormula P, ¬ F (δ.and (ψ.fill (.ann φ₀.toFormula χ)).neg).neg := by
          by_contra hall
          push Not at hall
          exact h (hF_box (NecForm.imp δ ψ) χ hall)
        ⟨δ.and (ψ.fill (.ann hex.choose.toFormula χ)).neg, hex.choose_spec,
          .taut fun _ ↦ by simp; tauto⟩
      else
        ⟨δ.and (ψ.fill (.box χ)), fun h₂ ↦ hδ (hF_mp h₂ (hF_mp (not_not.mp h)
          (hF_thm (.taut fun _ ↦ by simp; tauto)))), .taut fun _ ↦ by simp; tauto⟩
  let chain : ∀ n : ℕ, {δ : Formula A P // ¬ F δ.neg} :=
    Nat.rec ⟨δ₀, hδ₀⟩ fun n prev ↦
      let nxt := step prev.1 prev.2 (enum n)
      ⟨nxt.1, nxt.2.1⟩
  have hchain_step : ∀ n : ℕ, ProvableOmega ((chain (n + 1)).1.imp (chain n).1) :=
    fun n ↦ (step (chain n).1 (chain n).2 (enum n)).2.2
  have hchain_le : ∀ {m n : ℕ}, m ≤ n → ProvableOmega ((chain n).1.imp (chain m).1) := by
    intro m n hmn
    induction hmn with
    | refl => exact .taut fun _ ↦ by simp
    | @step k _ ih => exact .imp_trans (hchain_step k) ih
  let Γ : Set (Formula A P) := {θ | ∃ n : ℕ, ProvableOmega ((chain n).1.imp θ)}
  have hthm : ∀ {θ : Formula A P}, ProvableOmega θ → θ ∈ Γ := fun hθ ↦
    ⟨0, .mp hθ (.taut fun _ ↦ by simp; tauto)⟩
  have hmp : ∀ {θ₁ θ₂ : Formula A P}, θ₁ ∈ Γ → θ₁.imp θ₂ ∈ Γ → θ₂ ∈ Γ := by
    rintro θ₁ θ₂ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    refine ⟨max n₁ n₂, ?_⟩
    have c₁ := ProvableOmega.imp_trans (hchain_le (le_max_left n₁ n₂)) hn₁
    have c₂ := ProvableOmega.imp_trans (hchain_le (le_max_right n₁ n₂)) hn₂
    exact .mp c₂ (.mp c₁ (.taut fun _ ↦ by simp; tauto))
  have hcons : ∀ {θ : Formula A P}, θ ∈ Γ → θ.neg ∈ Γ → False := by
    rintro θ ⟨n₁, hn₁⟩ ⟨n₂, hn₂⟩
    let N := max n₁ n₂
    have c₁ := ProvableOmega.imp_trans (hchain_le (le_max_left n₁ n₂)) hn₁
    have c₂ := ProvableOmega.imp_trans (hchain_le (le_max_right n₁ n₂)) hn₂
    have hneg : ProvableOmega (chain N).1.neg :=
      .mp c₂ (.mp c₁ (.taut fun _ ↦ by simp; tauto))
    exact (chain N).2 (hF_thm hneg)
  have mem_of_eq_and : ∀ {n : ℕ} {α β : Formula A P},
      (chain (n + 1)).1 = α.and β → β ∈ Γ := by
    intro n α β hEq
    refine ⟨n + 1, ?_⟩
    rw [hEq]
    exact .taut fun _ ↦ by simp
  have hneg_iff : ∀ θ : Formula A P, θ.neg ∈ Γ ↔ θ ∉ Γ := by
    intro θ
    refine ⟨fun hneg hpos ↦ hcons hpos hneg, fun hnot ↦ ?_⟩
    rcases henum (.inl θ) with ⟨n, hn⟩
    have hstep_eq : (chain (n + 1)).1 = (step (chain n).1 (chain n).2 (.inl θ)).1 := by
      change (step (chain n).1 (chain n).2 (enum n)).1 = _
      rw [hn]
    dsimp only [step] at hstep_eq
    split_ifs at hstep_eq
    · dsimp at hstep_eq
      exact mem_of_eq_and hstep_eq
    · dsimp at hstep_eq
      exact (hnot (mem_of_eq_and hstep_eq)).elim
  have hbox_sat : ∀ (ψ : NecForm A P) (χ : Formula A P),
      (∀ φ₀ : BoolFormula P, ψ.fill (.ann φ₀.toFormula χ) ∈ Γ) → ψ.fill (.box χ) ∈ Γ := by
    intro ψ χ hall
    rcases henum (.inr (ψ, χ)) with ⟨n, hn⟩
    have hstep_eq : (chain (n + 1)).1 = (step (chain n).1 (chain n).2 (.inr (ψ, χ))).1 := by
      change (step (chain n).1 (chain n).2 (enum n)).1 = _
      rw [hn]
    dsimp only [step] at hstep_eq
    split_ifs at hstep_eq
    · dsimp at hstep_eq
      exact mem_of_eq_and hstep_eq
    · dsimp at hstep_eq
      exact (hcons (hall _) (mem_of_eq_and hstep_eq)).elim
  have hF_sub : ∀ η : Formula A P, F η → η ∈ Γ := by
    intro η hη
    by_contra hnot
    rcases (hneg_iff η).mpr hnot with ⟨n, hn⟩
    have hneg : F (chain n).1.neg :=
      hF_mp hη (hF_mp (hF_thm hn) (hF_thm (.taut fun _ ↦ by simp; tauto)))
    exact (chain n).2 hneg
  exact ⟨Γ, ⟨hthm, hmp, hneg_iff, hbox_sat⟩,
    ⟨0, show ProvableOmega (δ₀.imp δ₀) from .taut fun _ ↦ by simp⟩, hF_sub⟩

private def CanonicalWorld (A : Type u) (P : Type v) : Type (max u v) :=
  {Γ : Set (Formula A P) // IsOmegaMCS Γ}

private def canonicalModel (A : Type u) (P : Type v) :
    EpistemicModel A P (CanonicalWorld A P) :=
  EpistemicKripke.ofEquiv
    (fun a Γ Δ ↦ ∀ θ : Formula A P, Formula.know a θ ∈ Γ.1 ↔ Formula.know a θ ∈ Δ.1)
    (fun _ ↦ ⟨fun _ _ ↦ Iff.rfl, fun h θ ↦ (h θ).symm, fun h₁ h₂ θ ↦ (h₁ θ).trans (h₂ θ)⟩)
    (fun p ↦ {Γ | Formula.atom p ∈ Γ.1})

private lemma canonical_know_iff [Countable A] [Countable P] [Nonempty P]
    (a : A) {ξ : Formula A P}
    (hξ : ∀ Δ : CanonicalWorld A P, (EpistemicKripke.Satisfies (canonicalModel A P)) Δ ξ ↔ ξ ∈ Δ.1)
    (Γ : CanonicalWorld A P) :
    (EpistemicKripke.Satisfies (canonicalModel A P)) Γ (.know a ξ) ↔ Formula.know a ξ ∈ Γ.1 := by
  rw [EpistemicKripke.satisfies_know]
  refine ⟨fun h ↦ ?_, fun h Δ hrel ↦ ?_⟩
  · by_contra hnot
    have hF_not : Formula.know a ξ.neg.neg ∉ Γ.1 := fun hnn ↦
      hnot (Γ.2.mp hnn (Γ.2.thm (.know_imp a (.taut fun _ ↦ by simp))))
    rcases exists_omegaMCS_extending
      (fun θ ↦ Formula.know a θ ∈ Γ.1)
      (fun hθ ↦ Γ.2.thm (.necK a hθ))
      (fun h₁ h₂ ↦ Γ.2.mp h₁ (Γ.2.mp h₂ (Γ.2.thm (.ax (.axiomK a _ _)))))
      (fun ψ χ hall ↦ Γ.2.box_sat (.know a ψ) χ hall)
      hF_not with ⟨Δset, hΔmcs, hξneg, hF_sub⟩
    let Δ : CanonicalWorld A P := ⟨Δset, hΔmcs⟩
    have hrel : (canonicalModel A P).Rel a Γ Δ := by
      intro θ
      refine ⟨fun hk ↦ hF_sub (.know a θ) (Γ.2.mp hk (Γ.2.thm (.ax (.axiom4 a θ)))),
        fun hk ↦ by_contra fun hnk ↦ ?_⟩
      have hnegk : (Formula.know a θ).neg ∈ Γ.1 := (Γ.2.neg_iff _).mpr hnk
      have h5 : (Formula.know a θ).neg ∈ Δ.1 :=
        hF_sub _ (Γ.2.mp hnegk (Γ.2.thm (.ax (.axiom5 a θ))))
      exact (Δ.2.neg_iff _).mp h5 hk
    exact (Δ.2.neg_iff ξ).mp hξneg ((hξ Δ).mp (h Δ hrel))
  · have hkΔ : Formula.know a ξ ∈ Δ.1 := (hrel ξ).mp h
    exact (hξ Δ).mpr (Δ.2.mp hkΔ (Δ.2.thm (.ax (.axiomT a ξ))))

private lemma canonical_ann_truth [Countable A] [Countable P] [Nonempty P] :
    ∀ (n : ℕ) (ψ : Formula A P), ψ.quantDepth ≤ n →
      ∀ (α : Formula A P),
        (∀ Δ : CanonicalWorld A P, (EpistemicKripke.Satisfies (canonicalModel A P)) Δ α ↔ α ∈ Δ.1) →
        ∀ Γ : CanonicalWorld A P,
          (EpistemicKripke.Satisfies (canonicalModel A P)) Γ (.ann α ψ) ↔
            Formula.ann α ψ ∈ Γ.1 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih_outer =>
    intro ψ hψ α hα Γ
    induction ψ generalizing α Γ with
    | atom p =>
      have hsem := (EpistemicKripke.satisfies_iff (canonicalModel A P)) Γ _ _
        |>.mp ((IsBaseAxiom.axiomAP α p).valid (canonicalModel A P) Γ)
      have hsyn := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ax (.axiomAP α p)))
      rw [hsem, hsyn, EpistemicKripke.satisfies_imp, Γ.2.imp_iff, hα Γ]
      rfl
    | neg β ih =>
      have hsem := ((EpistemicKripke.satisfies_iff (canonicalModel A P)) Γ _ _).mp
        ((IsBaseAxiom.axiomAN α β).valid (canonicalModel A P) Γ)
      have hsyn := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ax (.axiomAN α β)))
      have ih' := ih hψ α hα Γ
      rw [hsem, hsyn, EpistemicKripke.satisfies_imp, EpistemicKripke.satisfies_neg,
        Γ.2.imp_iff, Γ.2.neg_iff, hα Γ, ih']
    | and β₁ β₂ ih₁ ih₂ =>
      change max β₁.quantDepth β₂.quantDepth ≤ n at hψ
      rw [max_le_iff] at hψ
      have hsem := ((EpistemicKripke.satisfies_iff (canonicalModel A P)) Γ _ _).mp
        ((IsBaseAxiom.axiomAC α β₁ β₂).valid (canonicalModel A P) Γ)
      have hsyn := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ax (.axiomAC α β₁ β₂)))
      rw [hsem, hsyn, EpistemicKripke.satisfies_and, Γ.2.and_iff,
        ih₁ hψ.1 α hα Γ, ih₂ hψ.2 α hα Γ]
    | know a β ih =>
      have hsem := ((EpistemicKripke.satisfies_iff (canonicalModel A P)) Γ _ _).mp
        ((IsBaseAxiom.axiomAK a α β).valid (canonicalModel A P) Γ)
      have hsyn := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ax (.axiomAK a α β)))
      have hknow := canonical_know_iff a (fun Δ ↦ ih hψ α hα Δ) Γ
      rw [hsem, hsyn, EpistemicKripke.satisfies_imp, Γ.2.imp_iff, hα Γ, hknow]
    | ann γ β ihγ ihβ =>
      change max γ.quantDepth β.quantDepth ≤ n at hψ
      rw [max_le_iff] at hψ
      have hsem := ((EpistemicKripke.satisfies_iff (canonicalModel A P)) Γ _ _).mp
        ((IsBaseAxiom.axiomAA α γ β).valid (canonicalModel A P) Γ)
      have hsyn := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ax (.axiomAA α γ β)))
      have hcomb : ∀ Δ : CanonicalWorld A P,
          (EpistemicKripke.Satisfies (canonicalModel A P)) Δ (α.and (.ann α γ)) ↔
            α.and (.ann α γ) ∈ Δ.1 :=
        fun Δ ↦ by
          rw [EpistemicKripke.satisfies_and, Δ.2.and_iff, hα Δ, ihγ hψ.1 α hα Δ]
      rw [hsem, hsyn, ihβ hψ.2 (α.and (.ann α γ)) hcomb Γ]
    | box β _ =>
      rcases n with _ | m
      · change β.quantDepth + 1 ≤ 0 at hψ
        omega
      · have hβ : β.quantDepth ≤ m := Nat.le_of_succ_le_succ hψ
        have hsem : (EpistemicKripke.Satisfies (canonicalModel A P)) Γ (.ann α (.box β)) ↔
            ∀ φ₀ : BoolFormula P,
              (EpistemicKripke.Satisfies (canonicalModel A P)) Γ (.ann α (.ann φ₀.toFormula β))
                := by
          simp only [EpistemicKripke.satisfies_ann, EpistemicKripke.satisfies_box]
          exact forall_comm
        have hsyn : Formula.ann α (.box β) ∈ Γ.1 ↔
            ∀ φ₀ : BoolFormula P, Formula.ann α (.ann φ₀.toFormula β) ∈ Γ.1 :=
          ⟨fun h φ₀ ↦ Γ.2.mp h (Γ.2.thm (.ann_mono α (.ax (.axiomABox β φ₀)))),
            fun hall ↦ Γ.2.box_sat (.ann α .hole) β hall⟩
        rw [hsem, hsyn]
        refine forall_congr' fun φ₀ ↦ ?_
        have hφ₀_truth : ∀ Δ : CanonicalWorld A P,
            (EpistemicKripke.Satisfies (canonicalModel A P)) Δ (.ann α φ₀.toFormula) ↔
              Formula.ann α φ₀.toFormula ∈ Δ.1 :=
          ih_outer m (Nat.lt_succ_self m) φ₀.toFormula
            (by simp) α hα
        have hcomb : ∀ Δ : CanonicalWorld A P,
            (EpistemicKripke.Satisfies (canonicalModel A P)) Δ (α.and (.ann α φ₀.toFormula)) ↔
              α.and (.ann α φ₀.toFormula) ∈ Δ.1 :=
          fun Δ ↦ by
            rw [EpistemicKripke.satisfies_and, Δ.2.and_iff, hα Δ, hφ₀_truth Δ]
        have hsem_aa := ((EpistemicKripke.satisfies_iff (canonicalModel A P)) Γ _ _).mp
          ((IsBaseAxiom.axiomAA α φ₀.toFormula β).valid (canonicalModel A P) Γ)
        have hsyn_aa := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ax (.axiomAA α φ₀.toFormula β)))
        rw [hsem_aa, hsyn_aa]
        exact ih_outer m (Nat.lt_succ_self m) β hβ (α.and (.ann α φ₀.toFormula)) hcomb Γ

/-- Truth Lemma for the canonical model of `\axiombapal^\omega`. -/
private lemma canonical_truth_lemma [Countable A] [Countable P] [Nonempty P]
    (φ : Formula A P) (Γ : CanonicalWorld A P) :
    (EpistemicKripke.Satisfies (canonicalModel A P)) Γ φ ↔ φ ∈ Γ.1 := by
  rcases ‹Nonempty P› with ⟨p₀⟩
  have htop : ∀ Δ : CanonicalWorld A P,
      (EpistemicKripke.Satisfies (canonicalModel A P)) Δ (.topOf p₀) ↔ Formula.topOf p₀ ∈ Δ.1 :=
    fun Δ ↦ ⟨fun _ ↦ Δ.2.thm (.taut fun v ↦ Formula.evalProp_topOf v p₀),
      fun _ ↦ (EpistemicKripke.satisfies_topOf (canonicalModel A P)) Δ p₀⟩
  have hann := canonical_ann_truth φ.quantDepth φ le_rfl (.topOf p₀) htop Γ
  have hsyn := (Γ.2.iff_iff _ _).mp (Γ.2.thm (.ann_topOf_iff p₀ φ))
  have htopΓ := (EpistemicKripke.satisfies_topOf (canonicalModel A P)) Γ p₀
  have hbis : EpistemicKripke.Bisimilar
      ((canonicalModel A P).restrict ((EpistemicKripke.truthSet (canonicalModel A P)) (.topOf p₀)))
      ⟨Γ, htopΓ⟩ (canonicalModel A P) Γ :=
    ⟨fun x y ↦ x.1 = y, ⟨⟨⟨Γ, htopΓ⟩, Γ, rfl⟩, fun _ _ hxy _ _ ↦ by simp [hxy],
      fun _ _ hxy _ t ht ↦ ⟨t.1, hxy ▸ ht, rfl⟩,
      fun _ _ hxy _ t ht ↦
        ⟨⟨t, (EpistemicKripke.satisfies_topOf (canonicalModel A P)) t p₀⟩, by simpa [hxy] using ht,
          rfl⟩⟩, rfl⟩
  have hsem : (EpistemicKripke.Satisfies (canonicalModel A P)) Γ (.ann (.topOf p₀) φ) ↔
      (EpistemicKripke.Satisfies (canonicalModel A P)) Γ φ := by
    rw [EpistemicKripke.satisfies_ann, EpistemicKripke.announce_eq_restrict]
    exact ⟨fun h ↦ ((EpistemicKripke.Bisimilar.satisfies_iff hbis) φ).mp (h htopΓ),
      fun h _ ↦ ((EpistemicKripke.Bisimilar.satisfies_iff hbis) φ).mpr h⟩
  exact hsem.symm.trans (hann.trans hsyn)

/-- Completeness of `\axiombapal^\omega` (Proposition at `3bapal.tex:943-945`, following Balbiani
and van Ditmarsch 2015): over countable `A` and `P`, every valid BAPAL formula is derivable in
`\axiombapal^\omega`. -/
theorem ProvableOmega.complete [Countable A] [Countable P]
    {φ : Formula A P} (h : Formula.Valid.{u, v, w} φ) : ProvableOmega φ := by
  classical
  have : Nonempty P := by
    rcases φ.varSet_nonempty with ⟨p₀, _⟩
    exact ⟨p₀⟩
  by_contra hnot
  have hnot_nn : ¬ ProvableOmega φ.neg.neg := fun hnn ↦
    hnot (.mp hnn (.taut fun _ ↦ by simp))
  rcases exists_omegaMCS_extending ProvableOmega id (fun h₁ h₂ ↦ .mp h₁ h₂)
      (fun _ _ hall ↦ .rBoxOmega hall) hnot_nn with ⟨Γset, hΓmcs, hφneg, _⟩
  let Γ₀ : CanonicalWorld A P := ⟨Γset, hΓmcs⟩
  rcases Countable.exists_injective_nat (Formula A P) with ⟨enc, henc⟩
  let S₀ : Type := {X : Set ℕ // ∃ Δ : CanonicalWorld A P, enc '' Δ.1 = X}
  let decode : S₀ → CanonicalWorld A P := fun x ↦ x.2.choose
  have hdecode_inj : ∀ Δ : CanonicalWorld A P,
      decode ⟨enc '' Δ.1, ⟨Δ, rfl⟩⟩ = Δ := by
    intro Δ
    have himg : enc '' (decode ⟨enc '' Δ.1, ⟨Δ, rfl⟩⟩).1 = enc '' Δ.1 :=
      (⟨enc '' Δ.1, ⟨Δ, rfl⟩⟩ : S₀).2.choose_spec
    exact Subtype.ext (Set.image_injective.mpr henc himg)
  let M_w : EpistemicModel A P (ULift.{w} S₀) :=
    EpistemicKripke.ofEquiv
      (fun a x y ↦ (canonicalModel A P).Rel a (decode x.down) (decode y.down))
      (fun a ↦ ⟨fun x ↦ (canonicalModel A P).rel_refl a _,
        fun hr ↦ (canonicalModel A P).rel_symm hr,
        fun h₁ h₂ ↦ (canonicalModel A P).rel_trans h₁ h₂⟩)
      (fun p ↦ {x | decode x.down ∈ (canonicalModel A P).val p})
  let s₀ : ULift.{w} S₀ := ULift.up ⟨enc '' Γ₀.1, ⟨Γ₀, rfl⟩⟩
  have hbis : EpistemicKripke.Bisimilar M_w s₀ (canonicalModel A P) Γ₀ := by
    refine ⟨fun x Δ ↦ decode x.down = Δ, ⟨⟨s₀, Γ₀, hdecode_inj Γ₀⟩, ?_, ?_, ?_⟩, hdecode_inj Γ₀⟩
    · intro x Δ hxΔ p _
      subst hxΔ
      rfl
    · intro x Δ hxΔ a x' hrel
      subst hxΔ
      exact ⟨decode x'.down, hrel, rfl⟩
    · intro x Δ hxΔ a Δ' hrel
      subst hxΔ
      refine ⟨ULift.up ⟨enc '' Δ'.1, ⟨Δ', rfl⟩⟩, ?_, hdecode_inj Δ'⟩
      change (canonicalModel A P).Rel a _ _
      rwa [hdecode_inj Δ']
  have hsat_can : (EpistemicKripke.Satisfies (canonicalModel A P)) Γ₀ φ :=
    ((EpistemicKripke.Bisimilar.satisfies_iff hbis) φ).mp (h M_w s₀)
  have hmem : φ ∈ Γ₀.1 := (canonical_truth_lemma φ Γ₀).mp hsat_can
  exact (Γ₀.2.neg_iff φ).mp hφneg hmem

/-- Soundness and completeness of the finitary necessity-form system `\axiombapal^1`. -/
theorem Provable1.complete [Countable A] [Countable P] [Infinite P]
    {φ : Formula A P} (h : Formula.Valid.{u, v, w} φ) : Provable1 φ :=
  (ProvableOmega.complete h).to_provable1

/-- Completeness of the finitary axiomatization `\axiombapal` (Theorem at `3bapal.tex:974-976`). -/
theorem Provable.complete [Countable A] [Countable P] [Infinite P]
    {φ : Formula A P} (h : Formula.Valid.{u, v, w} φ) : Provable φ :=
  (Provable1.complete h).to_provable

/-- Exact biconditional soundness and completeness characterization for `\axiombapal`. -/
theorem provable_iff_valid [Countable A] [Countable P] [Infinite P] (φ : Formula A P) :
    Provable φ ↔ Formula.Valid.{u, v, w} φ :=
  ⟨Provable.sound, Provable.complete⟩

end Completeness

end Papers.arxiv_1712_05310
