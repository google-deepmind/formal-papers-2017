module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
"Reasoning About Bounds in Weighted Transition Systems", arXiv:1703.03346 (v2),
https://arxiv.org/abs/1703.03346 (Logical Methods in Computer Science 14(4:19), 2018,
DOI: 10.23638/LMCS-14(4:19)2018). Original paper copyright (c) 2017-2018 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1703_03346.Satisfiability

/-!
# Executable Tableau Decision Procedure for Satisfiability

This module provides a constructive, executable `List`-based tableau satisfiability checker
`WeightedModalFormula.tableauSatCheck` and `DecidablePred` instance
`WeightedModalFormula.decidableIsSatisfiable` formalizing the algorithmic decidability theorem of
Section 5 of *Reasoning About Bounds in Weighted Transition Systems* (Hansen, Larsen, Mardare, and
Pedersen, `arXiv:1703.03346v2`).

## Main declarations

- `WeightedModalFormula.tableauSatCheck`: executable `List`-based tableau satisfiability checker.
- `WeightedModalFormula.tableauSatCheck_eq_true_iff`: soundness and completeness of
  `tableauSatCheck` relative to `IsSatisfiable`.
- `WeightedModalFormula.decidableIsSatisfiable`: computable `DecidablePred` instance for
  `IsSatisfiable`.
- `WeightedModalFormula.decidableEqOfDecidableIsSatisfiable`: converse showing any computable
  satisfiability decision procedure yields `DecidableEq AP`.

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v2`) (Section 5):
  - Theorem 5.8 (satisfiability is decidable via the tableau method):
    `tableauSatCheck`, `tableauSatCheck_eq_true_iff`, `decidableIsSatisfiable`.

## Formalization notes

None (all Section 5 statement discrepancies are documented and witnessed in `TableauExamples.lean`).
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedModalFormula

section ComputableTableauDecider

private def isPosModalBool {AP : Type*} : WeightedModalFormula AP → Bool
  | .L _ _ => true
  | .M _ _ => true
  | _ => false

private def isNegModalBool {AP : Type*} : WeightedModalFormula AP → Bool
  | .neg (.L _ _) => true
  | .neg (.M _ _) => true
  | _ => false

private lemma isPosModalBool_eq_true_iff {AP : Type*} {φ : WeightedModalFormula AP} :
    isPosModalBool φ = true ↔ IsPosModal φ := by
  cases φ <;> simp [isPosModalBool]

private lemma isNegModalBool_eq_true_iff {AP : Type*} {φ : WeightedModalFormula AP} :
    isNegModalBool φ = true ↔ IsNegModal φ := by
  cases φ with
  | neg ψ => cases ψ <;> simp [isNegModalBool]
  | _ => simp [isNegModalBool]

private inductive DecompStep (AP : Type*) where
  | and (φ ψ : WeightedModalFormula AP)
  | negAnd (φ ψ : WeightedModalFormula AP)
  | negNeg (φ : WeightedModalFormula AP)

private def DecompStep.formula {AP : Type*} : DecompStep AP → WeightedModalFormula AP
  | .and φ ψ => .and φ ψ
  | .negAnd φ ψ => .neg (.and φ ψ)
  | .negNeg φ => .neg (.neg φ)

private def findDecomp {AP : Type*} :
    (Γ : List (WeightedModalFormula AP)) → Option { s : DecompStep AP // s.formula ∈ Γ }
  | [] => none
  | .and φ ψ :: _ => some ⟨.and φ ψ, List.mem_cons_self⟩
  | .neg (.and φ ψ) :: _ => some ⟨.negAnd φ ψ, List.mem_cons_self⟩
  | .neg (.neg φ) :: _ => some ⟨.negNeg φ, List.mem_cons_self⟩
  | _ :: rest => (findDecomp rest).map fun ⟨s, hs⟩ ↦ ⟨s, List.mem_cons_of_mem _ hs⟩

private lemma isBooleanSaturated_of_findDecomp_none {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} (h : findDecomp Γ = none) :
    IsBooleanSaturated Γ.toFinset := by
  intro χ hχ
  rw [List.mem_toFinset] at hχ
  induction Γ with
  | nil => simp at hχ
  | cons x xs ih =>
    simp only [List.mem_cons] at hχ
    cases x with
    | and a b => simp [findDecomp] at h
    | atom p =>
      rcases hχ with rfl | hχ'
      · exact Or.inl trivial
      · exact ih (by simpa [findDecomp] using h) hχ'
    | L _ _ | M _ _ =>
      rcases hχ with rfl | hχ'
      · exact Or.inr (Or.inl trivial)
      · exact ih (by simpa [findDecomp] using h) hχ'
    | neg θ =>
      cases θ with
      | and a b => simp [findDecomp] at h
      | neg a => simp [findDecomp] at h
      | atom p =>
        rcases hχ with rfl | hχ'
        · exact Or.inl trivial
        · exact ih (by simpa [findDecomp] using h) hχ'
      | L _ _ | M _ _ =>
        rcases hχ with rfl | hχ'
        · exact Or.inr (Or.inr trivial)
        · exact ih (by simpa [findDecomp] using h) hχ'

private lemma sum_map_dedup_le {α : Type*} [DecidableEq α] (l : List α) (f : α → ℕ) :
    (l.dedup.map f).sum ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a t ih =>
    by_cases ha : a ∈ t
    · simp only [List.dedup_cons_of_mem ha, List.map_cons, List.sum_cons]
      omega
    · simp only [List.dedup_cons_of_notMem ha, List.map_cons, List.sum_cons]
      omega

private lemma sum_map_erase_add {α : Type*} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) (f : α → ℕ) :
    ((l.erase x).map f).sum + f x = (l.map f).sum := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
    by_cases hax : a = x
    · subst hax
      simp [List.erase_cons_head, Nat.add_comm]
    · rw [List.erase_cons_tail (Bool.eq_false_iff.mp (beq_false_of_ne hax)),
        List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
      have hx' : x ∈ t := (List.mem_cons.mp hx).resolve_left (Ne.symm hax)
      have hih := ih hx'
      omega

private lemma mem_erase_of_nodup_iff {α : Type*} [DecidableEq α] {l : List α}
    (hnd : l.Nodup) {x y : α} :
    x ∈ l.erase y ↔ x ≠ y ∧ x ∈ l := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    by_cases hay : a = y
    · subst hay
      rw [List.erase_cons_head]
      constructor
      · intro hx
        exact ⟨fun hxy ↦ hnd.1 (hxy ▸ hx), List.mem_cons_of_mem _ hx⟩
      · rintro ⟨hxy, hx⟩
        exact (List.mem_cons.mp hx).resolve_left hxy
    · rw [List.erase_cons_tail (Bool.eq_false_iff.mp (beq_false_of_ne hay)),
        List.mem_cons, List.mem_cons, ih hnd.2]
      constructor
      · rintro (rfl | ⟨hxy, hxt⟩)
        · exact ⟨hay, Or.inl rfl⟩
        · exact ⟨hxy, Or.inr hxt⟩
      · rintro ⟨hxy, rfl | hxt⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hxy, hxt⟩

private lemma list_sum_erase_and_lt {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .and φ ψ ∈ Γ.dedup) :
    ((φ :: ψ :: Γ.dedup.erase (.and φ ψ)).dedup.map formulaSize).sum <
      (Γ.dedup.map formulaSize).sum := by
  have h1 := sum_map_dedup_le (φ :: ψ :: Γ.dedup.erase (.and φ ψ)) formulaSize
  have h2 := sum_map_erase_add hmem formulaSize
  simp only [List.map_cons, List.sum_cons, formulaSize_and] at h1 h2
  omega

private lemma list_sum_erase_negAnd_left_lt {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .neg (.and φ ψ) ∈ Γ.dedup) :
    ((.neg φ :: Γ.dedup.erase (.neg (.and φ ψ))).dedup.map formulaSize).sum <
      (Γ.dedup.map formulaSize).sum := by
  have h1 := sum_map_dedup_le (.neg φ :: Γ.dedup.erase (.neg (.and φ ψ))) formulaSize
  have h2 := sum_map_erase_add hmem formulaSize
  have hpos : 0 < formulaSize ψ := formulaSize_pos ψ
  simp only [List.map_cons, List.sum_cons, formulaSize_neg, formulaSize_and] at h1 h2
  omega

private lemma list_sum_erase_negAnd_right_lt {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .neg (.and φ ψ) ∈ Γ.dedup) :
    ((.neg ψ :: Γ.dedup.erase (.neg (.and φ ψ))).dedup.map formulaSize).sum <
      (Γ.dedup.map formulaSize).sum := by
  have h1 := sum_map_dedup_le (.neg ψ :: Γ.dedup.erase (.neg (.and φ ψ))) formulaSize
  have h2 := sum_map_erase_add hmem formulaSize
  have hpos : 0 < formulaSize φ := formulaSize_pos φ
  simp only [List.map_cons, List.sum_cons, formulaSize_neg, formulaSize_and] at h1 h2
  omega

private lemma list_sum_erase_negNeg_lt {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {φ : WeightedModalFormula AP}
    (hmem : .neg (.neg φ) ∈ Γ.dedup) :
    ((φ :: Γ.dedup.erase (.neg (.neg φ))).dedup.map formulaSize).sum <
      (Γ.dedup.map formulaSize).sum := by
  have h1 := sum_map_dedup_le (φ :: Γ.dedup.erase (.neg (.neg φ))) formulaSize
  have h2 := sum_map_erase_add hmem formulaSize
  simp only [List.map_cons, List.sum_cons, formulaSize_neg] at h1 h2
  omega

private def posModalTargetsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : List (WeightedModalFormula AP) :=
  (Γ.filterMap fun χ ↦
    match χ with
    | .L _ φ => some φ
    | .M _ φ => some φ
    | _ => none).dedup

private def negModalTargetsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : List (WeightedModalFormula AP) :=
  (Γ.filterMap fun χ ↦
    match χ with
    | .neg (.L _ φ) => some φ
    | .neg (.M _ φ) => some φ
    | _ => none).dedup

private def allModalTargetsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : List (WeightedModalFormula AP) :=
  (posModalTargetsList Γ ++ negModalTargetsList Γ).dedup

private lemma toFinset_posModalTargetsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) :
    (posModalTargetsList Γ).toFinset = posModalTargets Γ.toFinset := by
  ext φ
  simp only [posModalTargetsList, List.toFinset_dedup, List.mem_toFinset, List.mem_filterMap,
    mem_posModalTargets_iff]
  constructor
  · rintro ⟨χ, hχ, hmatch⟩
    cases χ with
    | L r ψ =>
      dsimp only at hmatch; injection hmatch with hmatch; subst hmatch; exact ⟨r, Or.inl hχ⟩
    | M r ψ =>
      dsimp only at hmatch; injection hmatch with hmatch; subst hmatch; exact ⟨r, Or.inr hχ⟩
    | _ => simp at hmatch
  · rintro ⟨r, hL | hM⟩
    · exact ⟨.L r φ, hL, rfl⟩
    · exact ⟨.M r φ, hM, rfl⟩

private lemma toFinset_negModalTargetsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) :
    (negModalTargetsList Γ).toFinset = negModalTargets Γ.toFinset := by
  ext φ
  simp only [negModalTargetsList, List.toFinset_dedup, List.mem_toFinset, List.mem_filterMap,
    mem_negModalTargets_iff]
  constructor
  · rintro ⟨χ, hχ, hmatch⟩
    cases χ with
    | neg θ =>
      cases θ with
      | L r ψ =>
        dsimp only at hmatch; injection hmatch with hmatch; subst hmatch; exact ⟨r, Or.inl hχ⟩
      | M r ψ =>
        dsimp only at hmatch; injection hmatch with hmatch; subst hmatch; exact ⟨r, Or.inr hχ⟩
      | _ => simp at hmatch
    | _ => simp at hmatch
  · rintro ⟨r, hL | hM⟩
    · exact ⟨.neg (.L r φ), hL, rfl⟩
    · exact ⟨.neg (.M r φ), hM, rfl⟩

private lemma toFinset_allModalTargetsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) :
    (allModalTargetsList Γ).toFinset = allModalTargets Γ.toFinset := by
  ext φ
  simp only [allModalTargetsList, List.toFinset_dedup, List.toFinset_append, Finset.mem_union,
    toFinset_posModalTargetsList, toFinset_negModalTargetsList, mem_allModalTargets_iff]

private def listLPos {AP : Type*} [DecidableEq AP]
    (Γ A : List (WeightedModalFormula AP)) : List NNRat :=
  (Γ.filterMap fun χ ↦
    match χ with
    | .L r φ => if φ ∈ A then some r else none
    | _ => none).dedup

private def listMPos {AP : Type*} [DecidableEq AP]
    (Γ A : List (WeightedModalFormula AP)) : List NNRat :=
  (Γ.filterMap fun χ ↦
    match χ with
    | .M r φ => if φ ∈ A then some r else none
    | _ => none).dedup

private lemma toFinset_listLPos {AP : Type*} [DecidableEq AP]
    (Γ A : List (WeightedModalFormula AP)) :
    (listLPos Γ A).toFinset = subsetLPos Γ.toFinset A.toFinset := by
  ext r
  simp only [listLPos, List.toFinset_dedup, List.mem_toFinset, List.mem_filterMap,
    mem_subsetLPos_iff]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | L q φ =>
      by_cases hA : φ ∈ A
      · simp only [hA, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact ⟨φ, hA, hχ⟩
      · simp [hA] at hr
    | _ => simp at hr
  · rintro ⟨φ, hA, hL⟩
    exact ⟨.L r φ, hL, by simp [hA]⟩

private lemma toFinset_listMPos {AP : Type*} [DecidableEq AP]
    (Γ A : List (WeightedModalFormula AP)) :
    (listMPos Γ A).toFinset = subsetMPos Γ.toFinset A.toFinset := by
  ext r
  simp only [listMPos, List.toFinset_dedup, List.mem_toFinset, List.mem_filterMap,
    mem_subsetMPos_iff]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | M q φ =>
      by_cases hA : φ ∈ A
      · simp only [hA, ↓reduceIte, Option.some.injEq] at hr
        subst hr
        exact ⟨φ, hA, hχ⟩
      · simp [hA] at hr
    | _ => simp at hr
  · rintro ⟨φ, hA, hM⟩
    exact ⟨.M r φ, hM, by simp [hA]⟩

private def negLPairsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : List (NNRat × WeightedModalFormula AP) :=
  (Γ.filterMap fun χ ↦
    match χ with
    | .neg (.L r φ') => some (r, φ')
    | _ => none).dedup

private def negMPairsList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : List (NNRat × WeightedModalFormula AP) :=
  (Γ.filterMap fun χ ↦
    match χ with
    | .neg (.M r φ') => some (r, φ')
    | _ => none).dedup

private lemma mem_negLPairsList_iff {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {p : NNRat × WeightedModalFormula AP} :
    p ∈ negLPairsList Γ ↔ .neg (.L p.1 p.2) ∈ Γ := by
  simp only [negLPairsList, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hp⟩
    cases χ with
    | neg θ =>
      cases θ with
      | L r φ' => dsimp only at hp; injection hp with hp; subst hp; exact hχ
      | _ => simp at hp
    | _ => simp at hp
  · intro h
    exact ⟨.neg (.L p.1 p.2), h, rfl⟩

private lemma mem_negMPairsList_iff {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {p : NNRat × WeightedModalFormula AP} :
    p ∈ negMPairsList Γ ↔ .neg (.M p.1 p.2) ∈ Γ := by
  simp only [negMPairsList, List.mem_dedup, List.mem_filterMap]
  constructor
  · rintro ⟨χ, hχ, hp⟩
    cases χ with
    | neg θ =>
      cases θ with
      | M r φ' => dsimp only at hp; injection hp with hp; subst hp; exact hχ
      | _ => simp at hp
    | _ => simp at hp
  · intro h
    exact ⟨.neg (.M p.1 p.2), h, rfl⟩

private def mintermList {AP : Type*} [DecidableEq AP]
    (Γ A : List (WeightedModalFormula AP)) : List (WeightedModalFormula AP) :=
  (A ++ ((allModalTargetsList Γ).filter fun θ ↦ decide (θ ∉ A)).map WeightedModalFormula.neg).dedup

private lemma toFinset_mintermList {AP : Type*} [DecidableEq AP]
    (Γ A : List (WeightedModalFormula AP)) :
    (mintermList Γ A).toFinset = mintermFormulas Γ.toFinset A.toFinset := by
  ext ψ
  simp only [mintermList, List.mem_toFinset, List.mem_dedup, List.mem_append, List.mem_map,
    List.mem_filter, decide_eq_true_eq, mem_mintermFormulas_iff]
  constructor
  · rintro (hA | ⟨θ, ⟨hθ, hnA⟩, rfl⟩)
    · exact Or.inl hA
    · rw [← List.mem_toFinset, toFinset_allModalTargetsList] at hθ
      exact Or.inr ⟨θ, hθ, hnA, rfl⟩
  · rintro (hA | ⟨θ, hθ, hnA, rfl⟩)
    · exact Or.inl hA
    · rw [← toFinset_allModalTargetsList, List.mem_toFinset] at hθ
      exact Or.inr ⟨θ, ⟨hθ, hnA⟩, rfl⟩

private structure ListModalChild (AP : Type*) where
  targets : List (WeightedModalFormula AP)
  witnessL : List (NNRat × WeightedModalFormula AP)
  witnessM : List (NNRat × WeightedModalFormula AP)
  deriving DecidableEq

private def toModalChild {AP : Type*} [DecidableEq AP] (c : ListModalChild AP) :
    ModalChild AP :=
  ⟨c.targets.toFinset, c.witnessL.toFinset, c.witnessM.toFinset⟩

private def listChildLNeg {AP : Type*} (c : ListModalChild AP) : List NNRat :=
  c.witnessL.map Prod.fst

private def listChildMNeg {AP : Type*} (c : ListModalChild AP) : List NNRat :=
  c.witnessM.map Prod.fst

private lemma toFinset_listChildLNeg {AP : Type*} [DecidableEq AP] (c : ListModalChild AP) :
    (listChildLNeg c).toFinset = modalChildLNeg (toModalChild c) := by
  ext r
  simp only [listChildLNeg, List.mem_toFinset, List.mem_map, Prod.exists,
    mem_modalChildLNeg_iff, toModalChild]
  exact ⟨fun ⟨a, b, hab, ha⟩ ↦ ⟨b, ha ▸ hab⟩, fun ⟨b, hb⟩ ↦ ⟨r, b, hb, rfl⟩⟩

private lemma toFinset_listChildMNeg {AP : Type*} [DecidableEq AP] (c : ListModalChild AP) :
    (listChildMNeg c).toFinset = modalChildMNeg (toModalChild c) := by
  ext r
  simp only [listChildMNeg, List.mem_toFinset, List.mem_map, Prod.exists,
    mem_modalChildMNeg_iff, toModalChild]
  exact ⟨fun ⟨a, b, hab, ha⟩ ↦ ⟨b, ha ▸ hab⟩, fun ⟨b, hb⟩ ↦ ⟨r, b, hb, rfl⟩⟩

private lemma exists_mem_sublists_toFinset_eq {α : Type*} [DecidableEq α]
    {xs : List α} {S : Finset α} (hS : S ⊆ xs.toFinset) :
    ∃ l ∈ xs.sublists, l.toFinset = S := by
  classical
  refine ⟨xs.filter (fun x ↦ decide (x ∈ S)), List.mem_sublists.mpr (List.filter_sublist), ?_⟩
  ext x
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨List.mem_toFinset.mp (hS hx), hx⟩⟩

private def allValidModalChildrenList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : List (ListModalChild AP) :=
  (allModalTargetsList Γ).sublists.flatMap fun A ↦
    let nL := (negLPairsList Γ).filter fun p ↦ decide (p.2 ∈ A)
    let nM := (negMPairsList Γ).filter fun p ↦ decide (p.2 ∈ A)
    nL.sublists.flatMap fun wL ↦
      nM.sublists.map fun wM ↦ ⟨A, wL, wM⟩

private lemma isValidModalChild_of_mem_allValidModalChildrenList {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {c : ListModalChild AP}
    (hc : c ∈ allValidModalChildrenList Γ) :
    IsValidModalChild Γ.toFinset (toModalChild c) := by
  simp only [allValidModalChildrenList, List.mem_flatMap, List.mem_map, List.mem_sublists] at hc
  obtain ⟨A, hA, wL, hwL, wM, hwM, rfl⟩ := hc
  rw [isValidModalChild_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro θ hθ
    rw [← toFinset_allModalTargetsList, List.mem_toFinset]
    exact hA.subset (List.mem_toFinset.mp hθ)
  · intro p hp
    have hp_f := hwL.subset (List.mem_toFinset.mp hp)
    rw [List.mem_filter, decide_eq_true_eq, mem_negLPairsList_iff] at hp_f
    exact ⟨List.mem_toFinset.mpr hp_f.1, List.mem_toFinset.mpr hp_f.2⟩
  · intro p hp
    have hp_f := hwM.subset (List.mem_toFinset.mp hp)
    rw [List.mem_filter, decide_eq_true_eq, mem_negMPairsList_iff] at hp_f
    exact ⟨List.mem_toFinset.mpr hp_f.1, List.mem_toFinset.mpr hp_f.2⟩

private lemma exists_mem_allValidModalChildrenList_of_isValid {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {m : ModalChild AP}
    (hm : IsValidModalChild Γ.toFinset m) :
    ∃ c ∈ allValidModalChildrenList Γ, toModalChild c = m := by
  rw [isValidModalChild_iff] at hm
  have hA_sub : m.targets ⊆ (allModalTargetsList Γ).toFinset := by
    rw [toFinset_allModalTargetsList]; exact hm.1
  obtain ⟨A, hA_subl, hA_eq⟩ := exists_mem_sublists_toFinset_eq hA_sub
  let nL := (negLPairsList Γ).filter fun p ↦ decide (p.2 ∈ A)
  let nM := (negMPairsList Γ).filter fun p ↦ decide (p.2 ∈ A)
  have hwL_sub : m.witnessL ⊆ nL.toFinset := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_negLPairsList_iff]
    exact ⟨List.mem_toFinset.mp (hm.2.1 p hp).1,
      List.mem_toFinset.mp (hA_eq ▸ (hm.2.1 p hp).2)⟩
  have hwM_sub : m.witnessM ⊆ nM.toFinset := by
    intro p hp
    rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, mem_negMPairsList_iff]
    exact ⟨List.mem_toFinset.mp (hm.2.2 p hp).1,
      List.mem_toFinset.mp (hA_eq ▸ (hm.2.2 p hp).2)⟩
  obtain ⟨wL, hwL_subl, hwL_eq⟩ := exists_mem_sublists_toFinset_eq hwL_sub
  obtain ⟨wM, hwM_subl, hwM_eq⟩ := exists_mem_sublists_toFinset_eq hwM_sub
  refine ⟨⟨A, wL, wM⟩, ?_, ?_⟩
  · simp only [allValidModalChildrenList, List.mem_flatMap, List.mem_map, List.mem_sublists]
    exact ⟨A, List.mem_sublists.mp hA_subl, wL, List.mem_sublists.mp hwL_subl,
      wM, List.mem_sublists.mp hwM_subl, rfl⟩
  · ext : 1
    · exact hA_eq
    · exact hwL_eq
    · exact hwM_eq

private def isValidModalCoverList {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) (cover : List (ListModalChild AP)) : Bool :=
  (posModalTargetsList Γ).all (fun φ ↦ cover.any fun c ↦ decide (φ ∈ c.targets)) &&
  ((negLPairsList Γ).all fun p ↦
    if cover.any fun c ↦ decide (p.2 ∈ c.targets) then
      cover.any fun c ↦ decide (p ∈ c.witnessL)
    else true) &&
  ((negMPairsList Γ).all fun p ↦
    if cover.any fun c ↦ decide (p.2 ∈ c.targets) then
      cover.any fun c ↦ decide (p ∈ c.witnessM)
    else true)

private lemma isValidModalCoverList_eq_true_iff {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {cover : List (ListModalChild AP)}
    (hvalid : ∀ c ∈ cover, IsValidModalChild Γ.toFinset (toModalChild c)) :
    isValidModalCoverList Γ cover = true ↔
      IsValidModalCoverSet Γ.toFinset (cover.map toModalChild).toFinset := by
  simp only [isValidModalCoverList, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    decide_eq_true_eq, isValidModalCoverSet_iff, List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨⟨hpos, hnegL⟩, hnegM⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro _ ⟨c, hc, rfl⟩
      exact hvalid c hc
    · intro φ hφ
      rw [← toFinset_posModalTargetsList, List.mem_toFinset] at hφ
      obtain ⟨c, hc, hφc⟩ := hpos φ hφ
      exact ⟨toModalChild c, ⟨c, hc, rfl⟩, List.mem_toFinset.mpr hφc⟩
    · rintro r φ' hneg ⟨_, ⟨c, hc, rfl⟩, hφ'⟩
      have hp : (r, φ') ∈ negLPairsList Γ := mem_negLPairsList_iff.mpr hneg
      have hres := hnegL (r, φ') hp
      have htrig : ∃ x ∈ cover, (r, φ').2 ∈ x.targets :=
        ⟨c, hc, List.mem_toFinset.mp hφ'⟩
      simp only [htrig, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hres
      obtain ⟨c', hc', hmem'⟩ := hres
      exact ⟨toModalChild c', ⟨c', hc', rfl⟩, List.mem_toFinset.mpr hmem'⟩
    · rintro r φ' hneg ⟨_, ⟨c, hc, rfl⟩, hφ'⟩
      have hp : (r, φ') ∈ negMPairsList Γ := mem_negMPairsList_iff.mpr hneg
      have hres := hnegM (r, φ') hp
      have htrig : ∃ x ∈ cover, (r, φ').2 ∈ x.targets :=
        ⟨c, hc, List.mem_toFinset.mp hφ'⟩
      simp only [htrig, ↓reduceIte, List.any_eq_true, decide_eq_true_eq] at hres
      obtain ⟨c', hc', hmem'⟩ := hres
      exact ⟨toModalChild c', ⟨c', hc', rfl⟩, List.mem_toFinset.mpr hmem'⟩
  · rintro ⟨-, hpos, hnegL, hnegM⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro φ hφ
      rw [← List.mem_toFinset, toFinset_posModalTargetsList] at hφ
      obtain ⟨_, ⟨c, hc, rfl⟩, hφc⟩ := hpos φ hφ
      exact ⟨c, hc, List.mem_toFinset.mp hφc⟩
    · intro p hp
      split_ifs with htrig
      · obtain ⟨c, hc, hc_mem⟩ := htrig
        have hneg : .neg (.L p.1 p.2) ∈ Γ := mem_negLPairsList_iff.mp hp
        obtain ⟨_, ⟨c', hc', rfl⟩, hwc⟩ :=
          hnegL p.1 p.2 hneg ⟨toModalChild c, ⟨c, hc, rfl⟩, List.mem_toFinset.mpr hc_mem⟩
        rw [List.any_eq_true]
        exact ⟨c', hc', decide_eq_true (List.mem_toFinset.mp hwc)⟩
      · rfl
    · intro p hp
      split_ifs with htrig
      · obtain ⟨c, hc, hc_mem⟩ := htrig
        have hneg : .neg (.M p.1 p.2) ∈ Γ := mem_negMPairsList_iff.mp hp
        obtain ⟨_, ⟨c', hc', rfl⟩, hwc⟩ :=
          hnegM p.1 p.2 hneg ⟨toModalChild c, ⟨c, hc, rfl⟩, List.mem_toFinset.mpr hc_mem⟩
        rw [List.any_eq_true]
        exact ⟨c', hc', decide_eq_true (List.mem_toFinset.mp hwc)⟩
      · rfl

private def listAtomsConsistent {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) : Bool :=
  !(Γ.any fun χ ↦
    match χ with
    | .atom p => decide (.neg (.atom p) ∈ Γ)
    | _ => false)

private lemma listAtomsConsistent_eq_true_iff {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} :
    listAtomsConsistent Γ = true ↔
      ∀ p : AP, ¬ (.atom p ∈ Γ.toFinset ∧ .neg (.atom p) ∈ Γ.toFinset) := by
  simp only [listAtomsConsistent, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
    List.any_eq_true, not_exists, not_and, List.mem_toFinset]
  constructor
  · intro h p hp hnp
    exact h (.atom p) hp (by simp [hnp])
  · intro h χ hχ
    cases χ with
    | atom p => simp [h p hχ]
    | _ => simp

private def listBoundsConsistent (Lpos Lneg Mpos Mneg : List NNRat) : Bool :=
  (Lneg.all fun b ↦ decide ((0 : NNRat) < b)) &&
  (Lpos.all fun a ↦ Lneg.all fun b ↦ decide (a < b)) &&
  (Mneg.all fun a ↦ Mpos.all fun b ↦ decide (a < b)) &&
  (Lpos.all fun a ↦ Mpos.all fun b ↦ decide (a ≤ b))

private lemma listBoundsConsistent_eq_true_iff {Lpos Lneg Mpos Mneg : List NNRat} :
    listBoundsConsistent Lpos Lneg Mpos Mneg = true ↔
      (buildIntervalL Lpos.toFinset Lneg.toFinset).IsConsistent ∧
      (buildIntervalM Mpos.toFinset Mneg.toFinset).IsConsistent ∧
      TableauNode.BoundsCompatible
        (buildIntervalL Lpos.toFinset Lneg.toFinset)
        (buildIntervalM Mpos.toFinset Mneg.toFinset) := by
  rw [isConsistent_buildIntervalL_iff, isConsistent_buildIntervalM_iff,
    boundsCompatible_buildInterval_iff]
  simp only [listBoundsConsistent, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    lowerVal_buildIntervalL_eq, List.mem_toFinset]
  constructor
  · rintro ⟨⟨⟨h0L, hL⟩, hM⟩, hC⟩
    refine ⟨fun b hb ↦ ?_, fun a ha b hb ↦ ?_, fun b hb ↦ ?_⟩
    · split_ifs with hLp
      · exact NNRat.cast_lt.mpr (hL _ (List.mem_toFinset.mp (Finset.max'_mem _ hLp)) _ hb)
      · rw [← NNRat.cast_zero]
        exact NNRat.cast_lt.mpr (h0L b hb)
    · exact NNRat.cast_lt.mpr (hM a ha b hb)
    · split_ifs with hLp
      · exact NNRat.cast_le.mpr (hC _ (List.mem_toFinset.mp (Finset.max'_mem _ hLp)) b hb)
      · exact zero_le
  · rintro ⟨hL, hM, hC⟩
    refine ⟨⟨⟨fun b hb ↦ ?_, fun a ha b hb ↦ ?_⟩, fun a ha b hb ↦ ?_⟩, fun a ha b hb ↦ ?_⟩
    · have hlt := hL b hb
      split_ifs at hlt with hLp
      · have h0 : ((0 : NNRat) : NNReal) ≤ ((Lpos.toFinset.max' hLp : NNRat) : NNReal) := by simp
        exact NNRat.cast_lt.mp (lt_of_le_of_lt h0 hlt)
      · rw [← NNRat.cast_zero] at hlt
        exact NNRat.cast_lt.mp hlt
    · have hlt := hL b hb
      have hLp : Lpos.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr ha⟩
      rw [dite_eq_left_of_eq_true (eq_true hLp)] at hlt
      have hle : (a : NNReal) ≤ (Lpos.toFinset.max' hLp : NNReal) :=
        NNRat.cast_le.mpr (Finset.le_max' _ _ (List.mem_toFinset.mpr ha))
      exact NNRat.cast_lt.mp (lt_of_le_of_lt hle hlt)
    · exact NNRat.cast_lt.mp (hM a ha b hb)
    · have hle := hC b hb
      have hLp : Lpos.toFinset.Nonempty := ⟨a, List.mem_toFinset.mpr ha⟩
      rw [dite_eq_left_of_eq_true (eq_true hLp)] at hle
      have ha_le : (a : NNReal) ≤ (Lpos.toFinset.max' hLp : NNReal) :=
        NNRat.cast_le.mpr (Finset.le_max' _ _ (List.mem_toFinset.mpr ha))
      exact NNRat.cast_le.mp (ha_le.trans hle)

private def listNodeConsistent {AP : Type*} [DecidableEq AP]
    (Γ : List (WeightedModalFormula AP)) (Lpos Lneg Mpos Mneg : List NNRat) : Bool :=
  listAtomsConsistent Γ && listBoundsConsistent Lpos Lneg Mpos Mneg

private lemma listNodeConsistent_eq_true_iff {AP : Type*} [DecidableEq AP]
    {Γ : List (WeightedModalFormula AP)} {Lpos Lneg Mpos Mneg : List NNRat} :
    listNodeConsistent Γ Lpos Lneg Mpos Mneg = true ↔
      (⟨Γ.toFinset, buildIntervalL Lpos.toFinset Lneg.toFinset,
        buildIntervalM Mpos.toFinset Mneg.toFinset⟩ : TableauNode AP).IsConsistent := by
  rw [listNodeConsistent, Bool.and_eq_true, TableauNode.isConsistent_iff,
    listAtomsConsistent_eq_true_iff, listBoundsConsistent_eq_true_iff]

private def satCheckBool {AP : Type*} [DecidableEq AP]
    (modalCont : List (WeightedModalFormula AP) → List NNRat → List NNRat →
      List NNRat → List NNRat → Bool)
    (Γ : List (WeightedModalFormula AP)) (Lpos Lneg Mpos Mneg : List NNRat) : Bool :=
  match findDecomp Γ.dedup with
  | some s =>
    match _ : s.1 with
    | .and φ ψ =>
      satCheckBool modalCont (φ :: ψ :: Γ.dedup.erase (.and φ ψ)) Lpos Lneg Mpos Mneg
    | .negAnd φ ψ =>
      satCheckBool modalCont (.neg φ :: Γ.dedup.erase (.neg (.and φ ψ))) Lpos Lneg Mpos Mneg ||
        satCheckBool modalCont (.neg ψ :: Γ.dedup.erase (.neg (.and φ ψ))) Lpos Lneg Mpos Mneg
    | .negNeg φ =>
      satCheckBool modalCont (φ :: Γ.dedup.erase (.neg (.neg φ))) Lpos Lneg Mpos Mneg
  | none => modalCont Γ.dedup Lpos Lneg Mpos Mneg
termination_by (Γ.dedup.map formulaSize).sum
decreasing_by
  · exact list_sum_erase_and_lt (by simpa [‹_›, DecompStep.formula] using s.2)
  · exact list_sum_erase_negAnd_left_lt (by simpa [‹_›, DecompStep.formula] using s.2)
  · exact list_sum_erase_negAnd_right_lt (by simpa [‹_›, DecompStep.formula] using s.2)
  · exact list_sum_erase_negNeg_lt (by simpa [‹_›, DecompStep.formula] using s.2)

private lemma satCheckBool_eq_true_iff {AP : Type*} [DecidableEq AP]
    {d : ℕ}
    {modalCont : List (WeightedModalFormula AP) → List NNRat → List NNRat →
      List NNRat → List NNRat → Bool}
    (hcont : ∀ Δ Lpos Lneg Mpos Mneg, IsBooleanSaturated Δ.toFinset →
      (Δ.toFinset.sup modalDepth ≤ d) →
      (modalCont Δ Lpos Lneg Mpos Mneg = true ↔
        IsNodeSatisfiable.{0, _} ⟨Δ.toFinset, buildIntervalL Lpos.toFinset Lneg.toFinset,
          buildIntervalM Mpos.toFinset Mneg.toFinset⟩)) :
    ∀ (Γ : List (WeightedModalFormula AP)) (Lpos Lneg Mpos Mneg : List NNRat),
      Γ.toFinset.sup modalDepth ≤ d →
      (satCheckBool modalCont Γ Lpos Lneg Mpos Mneg = true ↔
        IsNodeSatisfiable.{0, _} ⟨Γ.toFinset, buildIntervalL Lpos.toFinset Lneg.toFinset,
          buildIntervalM Mpos.toFinset Mneg.toFinset⟩) := by
  have hwf : ∀ (n : ℕ) (Γ : List (WeightedModalFormula AP))
      (Lpos Lneg Mpos Mneg : List NNRat),
      (Γ.dedup.map formulaSize).sum = n →
      Γ.toFinset.sup modalDepth ≤ d →
      (satCheckBool modalCont Γ Lpos Lneg Mpos Mneg = true ↔
        IsNodeSatisfiable.{0, _} ⟨Γ.toFinset, buildIntervalL Lpos.toFinset Lneg.toFinset,
          buildIntervalM Mpos.toFinset Mneg.toFinset⟩) := by
    intro n
    refine Nat.strong_induction_on n fun n ih Γ Lpos Lneg Mpos Mneg hn hd ↦ ?_
    rw [satCheckBool]
    have hdedup_fin : Γ.dedup.toFinset = Γ.toFinset := by
      ext x; simp
    let curNode : TableauNode AP :=
      ⟨Γ.toFinset, buildIntervalL Lpos.toFinset Lneg.toFinset,
        buildIntervalM Mpos.toFinset Mneg.toFinset⟩
    cases hdec : findDecomp Γ.dedup with
    | some step =>
      rcases step with ⟨step, hmem_d⟩
      cases step with
      | and φ ψ =>
        dsimp only [DecompStep.formula] at hmem_d
        have hmem : .and φ ψ ∈ Γ.toFinset := hdedup_fin ▸ List.mem_toFinset.mpr hmem_d
        have hlt : ((φ :: ψ :: Γ.dedup.erase (.and φ ψ)).dedup.map formulaSize).sum < n :=
          hn ▸ list_sum_erase_and_lt hmem_d
        have hfin_eq : (φ :: ψ :: Γ.dedup.erase (.and φ ψ)).toFinset =
            insert φ (insert ψ (Γ.toFinset.erase (.and φ ψ))) := by
          ext χ
          simp [mem_erase_of_nodup_iff (List.nodup_dedup Γ)]
        have hd' : (φ :: ψ :: Γ.dedup.erase (.and φ ψ)).toFinset.sup modalDepth ≤ d := by
          rw [hfin_eq]
          exact (sup_modalDepth_insert_and_le hmem).trans hd
        rw [ih _ hlt _ Lpos Lneg Mpos Mneg rfl hd', hfin_eq]
        exact (isNodeSatisfiable_andRule_iff (m := curNode) hmem rfl).symm
      | negAnd φ ψ =>
        dsimp only [DecompStep.formula] at hmem_d
        have hmem : .neg (.and φ ψ) ∈ Γ.toFinset :=
          hdedup_fin ▸ List.mem_toFinset.mpr hmem_d
        have hlt1 : ((.neg φ :: Γ.dedup.erase (.neg (.and φ ψ))).dedup.map formulaSize).sum <
            n := hn ▸ list_sum_erase_negAnd_left_lt hmem_d
        have hlt2 : ((.neg ψ :: Γ.dedup.erase (.neg (.and φ ψ))).dedup.map formulaSize).sum <
            n := hn ▸ list_sum_erase_negAnd_right_lt hmem_d
        have hfin1 : (.neg φ :: Γ.dedup.erase (.neg (.and φ ψ))).toFinset =
            insert (.neg φ) (Γ.toFinset.erase (.neg (.and φ ψ))) := by
          ext χ
          simp [mem_erase_of_nodup_iff (List.nodup_dedup Γ)]
        have hfin2 : (.neg ψ :: Γ.dedup.erase (.neg (.and φ ψ))).toFinset =
            insert (.neg ψ) (Γ.toFinset.erase (.neg (.and φ ψ))) := by
          ext χ
          simp [mem_erase_of_nodup_iff (List.nodup_dedup Γ)]
        have hd1 : (.neg φ :: Γ.dedup.erase (.neg (.and φ ψ))).toFinset.sup modalDepth ≤ d := by
          rw [hfin1]
          exact (sup_modalDepth_insert_neg_and_left_le hmem).trans hd
        have hd2 : (.neg ψ :: Γ.dedup.erase (.neg (.and φ ψ))).toFinset.sup modalDepth ≤ d := by
          rw [hfin2]
          exact (sup_modalDepth_insert_neg_and_right_le hmem).trans hd
        rw [Bool.or_eq_true, ih _ hlt1 _ Lpos Lneg Mpos Mneg rfl hd1,
          ih _ hlt2 _ Lpos Lneg Mpos Mneg rfl hd2, hfin1, hfin2]
        exact (isNodeSatisfiable_negAndRule_iff (m := curNode) hmem rfl rfl).symm
      | negNeg φ =>
        dsimp only [DecompStep.formula] at hmem_d
        have hmem : .neg (.neg φ) ∈ Γ.toFinset :=
          hdedup_fin ▸ List.mem_toFinset.mpr hmem_d
        have hlt : ((φ :: Γ.dedup.erase (.neg (.neg φ))).dedup.map formulaSize).sum < n :=
          hn ▸ list_sum_erase_negNeg_lt hmem_d
        have hfin_eq : (φ :: Γ.dedup.erase (.neg (.neg φ))).toFinset =
            insert φ (Γ.toFinset.erase (.neg (.neg φ))) := by
          ext χ
          simp [mem_erase_of_nodup_iff (List.nodup_dedup Γ)]
        have hd' : (φ :: Γ.dedup.erase (.neg (.neg φ))).toFinset.sup modalDepth ≤ d := by
          rw [hfin_eq]
          exact (sup_modalDepth_insert_neg_neg_le hmem).trans hd
        rw [ih _ hlt _ Lpos Lneg Mpos Mneg rfl hd', hfin_eq]
        exact (isNodeSatisfiable_negNegRule_iff (m := curNode) hmem rfl).symm
    | none =>
      have hsat := isBooleanSaturated_of_findDecomp_none hdec
      have hres := hcont Γ.dedup Lpos Lneg Mpos Mneg hsat (hdedup_fin ▸ hd)
      simpa [hdedup_fin] using hres
  intro Γ Lpos Lneg Mpos Mneg hd
  exact hwf _ Γ Lpos Lneg Mpos Mneg rfl hd

private def satCheckByDepth {AP : Type*} [DecidableEq AP] :
    ℕ → List (WeightedModalFormula AP) → List NNRat → List NNRat →
      List NNRat → List NNRat → Bool
  | 0, Γ, Lpos, Lneg, Mpos, Mneg =>
    satCheckBool
      (fun Δ Lpos' Lneg' Mpos' Mneg' ↦
        !(Δ.any fun χ ↦ isPosModalBool χ || isNegModalBool χ) &&
          listNodeConsistent Δ Lpos' Lneg' Mpos' Mneg')
      Γ Lpos Lneg Mpos Mneg
  | d + 1, Γ, Lpos, Lneg, Mpos, Mneg =>
    satCheckBool
      (fun Δ Lpos' Lneg' Mpos' Mneg' ↦
        if Δ.any fun χ ↦ isPosModalBool χ || isNegModalBool χ then
          listNodeConsistent Δ Lpos' Lneg' Mpos' Mneg' &&
            (allValidModalChildrenList Δ).sublists.any fun cover ↦
              isValidModalCoverList Δ cover &&
                cover.all fun c ↦
                  satCheckByDepth d (mintermList Δ c.targets) (listLPos Δ c.targets)
                    (listChildLNeg c) (listMPos Δ c.targets) (listChildMNeg c)
        else
          listNodeConsistent Δ Lpos' Lneg' Mpos' Mneg')
      Γ Lpos Lneg Mpos Mneg

private lemma isConsistent_iff_isNodeSatisfiable_of_literals {AP : Type*}
    {m : TableauNode AP} (hlit_all : ∀ φ ∈ m.formulas, IsLiteral φ) :
    m.IsConsistent ↔ IsNodeSatisfiable.{0, _} m := by
  classical
  constructor
  · intro hcons
    exact isNodeSatisfiable_of_witness (Tableau.IsValidTableauAux.leaf (m := m) hlit_all)
      (TableauWitness.leaf hcons)
  · exact isConsistent_of_isNodeSatisfiable

private lemma isNodeSatisfiable_of_validModalCover {AP : Type*} [DecidableEq AP]
    {d : ℕ} {Δ : List (WeightedModalFormula AP)} {Lpos' Lneg' Mpos' Mneg' : List NNRat}
    (hsat : IsBooleanSaturated Δ.toFinset)
    (hd' : Δ.toFinset.sup modalDepth ≤ d + 1)
    (hcons : (⟨Δ.toFinset, buildIntervalL Lpos'.toFinset Lneg'.toFinset,
      buildIntervalM Mpos'.toFinset Mneg'.toFinset⟩ : TableauNode AP).IsConsistent)
    {coverFin : List (ModalChild AP)} (hcov : IsValidModalCover Δ.toFinset coverFin)
    (hchild_sat : ∀ c ∈ coverFin, IsNodeSatisfiable.{0, _} (modalChildNode Δ.toFinset c)) :
    IsNodeSatisfiable.{0, _} ⟨Δ.toFinset, buildIntervalL Lpos'.toFinset Lneg'.toFinset,
      buildIntervalM Mpos'.toFinset Mneg'.toFinset⟩ := by
  let m : TableauNode AP :=
    ⟨Δ.toFinset, buildIntervalL Lpos'.toFinset Lneg'.toFinset,
      buildIntervalM Mpos'.toFinset Mneg'.toFinset⟩
  let children : List (Tableau AP) :=
    coverFin.attach.map fun ⟨c, hc⟩ ↦
      buildTableauAux d (modalChildNode Δ.toFinset c)
        (by
          rw [modalChildNode_formulas]
          exact sup_modalDepth_minterm_lt (hcov.2.1 c hc).1 hd')
  have hlen : coverFin.length = children.length := by simp [children]
  have hroots_c : ∀ i : Fin children.length,
      children[i].root =
        modalChildNode Δ.toFinset (coverFin[i.1]'(by rw [hlen]; exact i.2)) := by
    intro i
    simp only [children, Fin.getElem_fin, List.getElem_map, List.getElem_attach]
    exact (buildTableauAux_root_and_valid d _ _).1
  have hvalid_tbl : ∀ i : Fin children.length, Tableau.IsValidTableau children[i] := by
    intro i
    simp only [children, Fin.getElem_fin, List.getElem_map, List.getElem_attach]
    exact (buildTableauAux_root_and_valid d _ _).2
  have hval_mod : (Tableau.modRule m coverFin children).IsValidTableauAux false :=
    Tableau.IsValidTableauAux.modRule hsat hcov hlen hroots_c hvalid_tbl
  have hws : ∀ i : Fin children.length, Nonempty (TableauWitness children[i]) := by
    intro i
    rw [← Tableau.isSuccessful_iff, isSuccessful_iff_isNodeSatisfiable.{0} (hvalid_tbl i),
      hroots_c i]
    exact hchild_sat _ (List.getElem_mem _)
  exact isNodeSatisfiable_of_witness hval_mod
    (TableauWitness.modRule hcons fun i ↦ Classical.choice (hws i))

private lemma satCheckByDepth_eq_true_iff {AP : Type*} [DecidableEq AP] :
    ∀ (d : ℕ) (Γ : List (WeightedModalFormula AP)) (Lpos Lneg Mpos Mneg : List NNRat),
      Γ.toFinset.sup modalDepth ≤ d →
      (satCheckByDepth d Γ Lpos Lneg Mpos Mneg = true ↔
        IsNodeSatisfiable.{0, _} ⟨Γ.toFinset, buildIntervalL Lpos.toFinset Lneg.toFinset,
          buildIntervalM Mpos.toFinset Mneg.toFinset⟩)
  | 0, Γ, Lpos, Lneg, Mpos, Mneg, hd => by
    rw [satCheckByDepth]
    refine satCheckBool_eq_true_iff (d := 0) (fun Δ Lpos' Lneg' Mpos' Mneg' hsat hd' ↦ ?_)
      Γ Lpos Lneg Mpos Mneg hd
    have hno : (Δ.any fun χ ↦ isPosModalBool χ || isNegModalBool χ) = false := by
      rw [Bool.eq_false_iff, ne_eq, List.any_eq_true]
      rintro ⟨χ, hχ, hmod⟩
      have hle : modalDepth χ ≤ 0 :=
        (Finset.le_sup (f := modalDepth) (List.mem_toFinset.mpr hχ)).trans hd'
      rw [Bool.or_eq_true, isPosModalBool_eq_true_iff, isNegModalBool_eq_true_iff] at hmod
      have hpos := modalDepth_pos_of_isPosOrNeg hmod
      omega
    have hlit_all : ∀ φ ∈ Δ.toFinset, IsLiteral φ := by
      intro φ hφ
      rcases hsat φ hφ with hlit | hpos | hneg
      · exact hlit
      · have hle := (Finset.le_sup (f := modalDepth) hφ).trans hd'
        have hp := modalDepth_pos_of_isPosOrNeg (Or.inl hpos); omega
      · have hle := (Finset.le_sup (f := modalDepth) hφ).trans hd'
        have hp := modalDepth_pos_of_isPosOrNeg (Or.inr hneg); omega
    rw [hno, Bool.not_false, Bool.true_and, listNodeConsistent_eq_true_iff]
    exact isConsistent_iff_isNodeSatisfiable_of_literals hlit_all
  | d + 1, Γ, Lpos, Lneg, Mpos, Mneg, hd => by
    rw [satCheckByDepth]
    refine satCheckBool_eq_true_iff (d := d + 1) (fun Δ Lpos' Lneg' Mpos' Mneg' hsat hd' ↦ ?_)
      Γ Lpos Lneg Mpos Mneg hd
    let m : TableauNode AP :=
      ⟨Δ.toFinset, buildIntervalL Lpos'.toFinset Lneg'.toFinset,
        buildIntervalM Mpos'.toFinset Mneg'.toFinset⟩
    change (if Δ.any (fun χ ↦ isPosModalBool χ || isNegModalBool χ) then _ else _) = true ↔
      IsNodeSatisfiable.{0, _} m
    split_ifs with hmod
    · rw [Bool.and_eq_true, listNodeConsistent_eq_true_iff, List.any_eq_true]
      constructor
      · rintro ⟨hcons, cover, hcov_subl, hcov_ok⟩
        rw [Bool.and_eq_true, List.all_eq_true] at hcov_ok
        obtain ⟨hcov_valid, hchildren⟩ := hcov_ok
        rw [List.mem_sublists] at hcov_subl
        have hvalid_c : ∀ c ∈ cover, IsValidModalChild Δ.toFinset (toModalChild c) :=
          fun c hc ↦ isValidModalChild_of_mem_allValidModalChildrenList (hcov_subl.subset hc)
        have hcovSet := (isValidModalCoverList_eq_true_iff hvalid_c).mp hcov_valid
        let coverFin : List (ModalChild AP) := (cover.map toModalChild).dedup
        have hcov : IsValidModalCover Δ.toFinset coverFin :=
          isValidModalCover_of_toFinset (List.nodup_dedup _)
            (by simpa [coverFin, List.toFinset_dedup] using hcovSet)
        refine isNodeSatisfiable_of_validModalCover hsat hd' hcons hcov fun c hc ↦ ?_
        simp only [coverFin, List.mem_dedup, List.mem_map] at hc
        obtain ⟨c₀, hc₀, rfl⟩ := hc
        have hd_c : (mintermList Δ c₀.targets).toFinset.sup modalDepth ≤ d := by
          rw [toFinset_mintermList]; exact sup_modalDepth_minterm_lt (hvalid_c c₀ hc₀).1 hd'
        have hsat_c := (satCheckByDepth_eq_true_iff d _ _ _ _ _ hd_c).mp (hchildren c₀ hc₀)
        rwa [toFinset_mintermList, toFinset_listLPos, toFinset_listChildLNeg,
          toFinset_listMPos, toFinset_listChildMNeg] at hsat_c
      · intro hm
        obtain ⟨hcons, S, hcovSet, hchild_sat⟩ := exists_validModalCoverSet_of_isNodeSatisfiable hm
        refine ⟨hcons, ?_⟩
        let cover := (allValidModalChildrenList Δ).filter fun c ↦
          @decide (toModalChild c ∈ S) (Classical.propDecidable _)
        have hcover_map : (cover.map toModalChild).toFinset = S := by
          ext m₀
          simp only [cover, List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
          refine ⟨fun ⟨c, ⟨_, hcS⟩, hcm⟩ ↦ hcm ▸ hcS, fun hm₀ ↦ ?_⟩
          obtain ⟨c, hc_mem, rfl⟩ := exists_mem_allValidModalChildrenList_of_isValid
            (hcovSet.1 m₀ hm₀)
          exact ⟨c, ⟨hc_mem, hm₀⟩, rfl⟩
        have hvalid_c : ∀ c ∈ cover, IsValidModalChild Δ.toFinset (toModalChild c) :=
          fun c hc ↦ isValidModalChild_of_mem_allValidModalChildrenList
            (List.filter_sublist.subset hc)
        refine ⟨cover, List.mem_sublists.mpr List.filter_sublist, ?_⟩
        rw [Bool.and_eq_true, List.all_eq_true]
        refine ⟨(isValidModalCoverList_eq_true_iff hvalid_c).mpr
          (by simpa [hcover_map] using hcovSet), fun c hc ↦ ?_⟩
        have hcS : toModalChild c ∈ S := by
          rw [← hcover_map, List.mem_toFinset]; exact List.mem_map_of_mem hc
        have hd_c : (mintermList Δ c.targets).toFinset.sup modalDepth ≤ d := by
          rw [toFinset_mintermList]; exact sup_modalDepth_minterm_lt (hvalid_c c hc).1 hd'
        refine (satCheckByDepth_eq_true_iff d _ _ _ _ _ hd_c).mpr ?_
        rw [toFinset_mintermList, toFinset_listLPos, toFinset_listChildLNeg,
          toFinset_listMPos, toFinset_listChildMNeg]
        exact hchild_sat _ hcS
    · rw [listNodeConsistent_eq_true_iff]
      refine isConsistent_iff_isNodeSatisfiable_of_literals fun φ hφ ↦ ?_
      rcases hsat φ hφ with hlit | hpos | hneg
      · exact hlit
      · exfalso; apply hmod; rw [List.any_eq_true]
        exact ⟨φ, List.mem_toFinset.mp hφ, by simp [isPosModalBool_eq_true_iff.mpr hpos]⟩
      · exfalso; apply hmod; rw [List.any_eq_true]
        exact ⟨φ, List.mem_toFinset.mp hφ, by simp [isNegModalBool_eq_true_iff.mpr hneg]⟩

private lemma isSatisfiable_of_isSetSatisfiable_singleton.{u, v} {AP : Type v}
    {φ : WeightedModalFormula AP} (h : IsSetSatisfiable.{0, v} {φ}) :
    IsSatisfiable.{u, v} φ := by
  classical
  obtain ⟨S, M, s, hsat⟩ := h
  have hbuild : IsNodeSatisfiable.{0, v} (TableauNode.rootNode φ) := by
    rw [isNodeSatisfiable_iff]
    exact ⟨⟨S, M, s, by simpa using hsat⟩, BoundInterval.isConsistent_zeroClosed,
      BoundInterval.isConsistent_zeroClosed, TableauNode.boundsCompatible_zeroClosed⟩
  have hsuc : (buildTableau φ).IsSuccessful :=
    (isSuccessful_iff_isNodeSatisfiable.{0, v} (buildTableau_isTableauFor φ).2).mpr
      (by rw [(buildTableau_isTableauFor φ).1]; exact hbuild)
  exact (isSatisfiable_iff_exists_successful_tableau.{u, v} φ).mpr
    ⟨buildTableau φ, buildTableau_isTableauFor φ, hsuc⟩

/-- Constructive executable tableau satisfiability decision procedure. -/
def tableauSatCheck {AP : Type*} [DecidableEq AP] (φ : WeightedModalFormula AP) : Bool :=
  satCheckByDepth (modalDepth φ) [φ] [] [] [] []

/-- Correctness of `tableauSatCheck`: `tableauSatCheck φ = true ↔ IsSatisfiable.{u, v} φ`. -/
theorem tableauSatCheck_eq_true_iff.{u, v} {AP : Type v} [DecidableEq AP]
    (φ : WeightedModalFormula AP) :
    tableauSatCheck φ = true ↔ IsSatisfiable.{u, v} φ := by
  have hd : ([φ] : List (WeightedModalFormula AP)).toFinset.sup modalDepth ≤ modalDepth φ := by
    simp
  rw [tableauSatCheck, satCheckByDepth_eq_true_iff (modalDepth φ) [φ] [] [] [] [] hd,
    isNodeSatisfiable_iff]
  have hL : (buildIntervalL (∅ : Finset NNRat) ∅).IsConsistent := by
    rw [isConsistent_buildIntervalL_iff]; simp
  have hM : (buildIntervalM (∅ : Finset NNRat) ∅).IsConsistent := by
    rw [isConsistent_buildIntervalM_iff]; simp
  have hC : TableauNode.BoundsCompatible (buildIntervalL (∅ : Finset NNRat) ∅)
      (buildIntervalM (∅ : Finset NNRat) ∅) := by
    rw [boundsCompatible_buildInterval_iff]; simp
  simp only [List.toFinset_nil, List.toFinset_cons, insert_empty_eq, Finset.coe_singleton,
    hL, hM, hC, and_true]
  constructor
  · exact isSatisfiable_of_isSetSatisfiable_singleton
  · rintro ⟨S, M, s, hsat⟩
    have hbuild : IsNodeSatisfiable.{u, v} (TableauNode.rootNode φ) := by
      rw [isNodeSatisfiable_iff]
      refine ⟨⟨S, M, s, fun ψ hψ ↦ ?_⟩, BoundInterval.isConsistent_zeroClosed,
        BoundInterval.isConsistent_zeroClosed, TableauNode.boundsCompatible_zeroClosed⟩
      simp only [TableauNode.rootNode_formulas, Finset.coe_singleton,
        Set.mem_singleton_iff] at hψ
      rwa [hψ]
    have hsuc : (buildTableau φ).IsSuccessful :=
      (isSuccessful_iff_isNodeSatisfiable.{u, v} (buildTableau_isTableauFor φ).2).mpr
        (by rw [(buildTableau_isTableauFor φ).1]; exact hbuild)
    obtain ⟨W⟩ := hsuc
    have hsat₀ := satisfies_tableauWTS_root (buildTableau_isTableauFor φ) W
    exact isSetSatisfiable_of_finite (tableauWTS W) (WitnessState.rootState W)
      (Φ := {φ}) fun ψ hψ ↦ by rcases Set.mem_singleton_iff.mp hψ with rfl; exact hsat₀

/-- Computable decidability instance for `IsSatisfiable` via `tableauSatCheck`. -/
instance decidableIsSatisfiable.{u, v} {AP : Type v} [DecidableEq AP] :
    DecidablePred (IsSatisfiable.{u, v} (AP := AP)) :=
  fun φ ↦ decidable_of_iff (tableauSatCheck φ = true) (tableauSatCheck_eq_true_iff φ)

private lemma eq_iff_not_isSatisfiable_and_neg.{u, v} {AP : Type v} (p q : AP) :
    p = q ↔ ¬ IsSatisfiable.{u, v} (.and (.atom p) (.neg (.atom q))) := by
  constructor
  · rintro rfl ⟨_, M, s, h⟩
    rw [satisfies_and, satisfies_neg] at h
    exact h.2 h.1
  · intro hnsat
    by_contra hne
    apply hnsat
    let M : WeightedTransitionSystem AP PUnit.{u + 1} :=
      { nonempty := ⟨PUnit.unit⟩
        trans := fun _ _ _ ↦ False
        label := fun _ ↦ {p} }
    refine ⟨PUnit.{u + 1}, M, PUnit.unit, ?_⟩
    rw [satisfies_and, satisfies_neg, satisfies_atom, satisfies_atom]
    exact ⟨Set.mem_singleton p, fun hq ↦ hne (Set.mem_singleton_iff.mp hq).symm⟩

/-- Sharpness of `[DecidableEq AP]` for constructive satisfiability decision: any computable
decision procedure for `IsSatisfiable` yields `DecidableEq AP`, since `p = q` holds if and only if
`p ∧ ¬ q` is unsatisfiable. -/
def decidableEqOfDecidableIsSatisfiable.{u, v} {AP : Type v}
    (hdec : DecidablePred (IsSatisfiable.{u, v} (AP := AP))) : DecidableEq AP :=
  fun p q ↦
    @decidable_of_iff _ _ (eq_iff_not_isSatisfiable_and_neg.{u, v} p q).symm
      (@instDecidableNot _ (hdec (.and (.atom p) (.neg (.atom q)))))

end ComputableTableauDecider

end WeightedModalFormula

end Papers.arxiv_1703_03346
