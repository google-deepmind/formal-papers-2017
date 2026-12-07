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

public import Papers.arxiv_1703_03346.TableauDecider

/-!
# Worked Tableau Examples and Section 5 Statement Discrepancy Witnesses

This module formalizes the three worked tableau examples from Section 5 of *Reasoning About Bounds
in Weighted Transition Systems* (Hansen, Larsen, Mardare, and Pedersen, `arXiv:1703.03346v6`),
together with formal counterexample witnesses documenting the statement discrepancies in the
Section 5 minimality comprehension and the literal Table 2 `(mod)` rule.

## Main declarations

- `WeightedModalFormula.modExFormulas`, `WeightedModalFormula.isBooleanSaturated_modExFormulas`,
  `WeightedModalFormula.mem_modMinimalTargets_modEx_iff`,
  `WeightedModalFormula.modChildNode_modEx_first`,
  `WeightedModalFormula.modChildNode_modEx_second`,
  `WeightedModalFormula.isValidModalCover_modEx`: worked `(mod)` rule example producing child
  intervals `[4, 5), [0, ∞)` and `[0, ∞), (6, ∞)`.
- `WeightedModalFormula.exSatFormula`, `WeightedModalFormula.exSatFigWTS`,
  `WeightedModalFormula.satisfies_exSatFigWTS`, `WeightedModalFormula.exSatTableau`,
  `WeightedModalFormula.exSatTableau_isTableauFor`, `WeightedModalFormula.exSatWitnessLeft`,
  `WeightedModalFormula.exSatWitnessRight`, `WeightedModalFormula.exSatWitnessBoth`,
  `WeightedModalFormula.satisfies_tableauWTS_exSat_witnesses`: worked satisfiable tableau example
  (Example 5.9), Figure 6 model, all three distinct witness subtrees, and Algorithm 1
  model satisfaction.
- `WeightedModalFormula.exUnsatFormula`,
  `WeightedModalFormula.not_isConsistent_interval_four_three`,
  `WeightedModalFormula.not_isSatisfiable_exUnsatFormula`,
  `WeightedModalFormula.tableauSatCheck_exUnsatFormula`: worked unsatisfiable tableau example with
  inconsistent interval `[4, 3)`.
- `WeightedModalFormula.literalPaperMin`, `WeightedModalFormula.literalPaperMin_eq_empty`:
  emptiness of the literal irreflexive comprehension `{φ ∈ Γ | ¬ ∃ ψ ∈ Γ, ψ ≤ φ}` under reflexive
  entailment.
- `WeightedModalFormula.literalModUnsoundFormula`,
  `WeightedModalFormula.literalModUnsound_counterexample`: unsatisfiable formula
  `L_3 p_1 ∧ ¬ L_2 (p_1 ∧ p_2) ∧ ¬ L_2 (p_1 ∧ ¬ p_2)` for which the literal Table 2 `(mod)` rule
  produces a consistent successful tableau whose Algorithm 1 model fails to satisfy the formula,
  while `tableauSatCheck` returns `false`.
- `WeightedModalFormula.literalModIncompleteFormula`,
  `WeightedModalFormula.literalModIncomplete_counterexample`: satisfiable formula
  `L_3 p_1 ∧ L_1 (p_1 ∨ p_2) ∧ ¬ L_2 (p_1 ∨ p_2)` for which `tableauSatCheck` returns `true`,
  while the literal Table 2 `(mod)` rule collapses `{p_1, p_1 ∨ p_2}` to `{p_1}` with inconsistent
  interval `[3, 2)`.

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v6`) (Section 5):
  - Example 5.1 (`paper.tex` lines 1717–1750): `modExFormulas`,
    `modChildNode_modEx_first`, `modChildNode_modEx_second`, `isValidModalCover_modEx`.
  - Example 5.9 and Figure 6 (`paper.tex` lines 2235–2274):
    `exSatFormula`, `exSatFigWTS`, `satisfies_exSatFigWTS`, `exSatTableau`,
    `exSatWitnessLeft`, `exSatWitnessRight`, `exSatWitnessBoth`,
    `satisfies_tableauWTS_exSat_witnesses`.
  - Example 5.10 (`paper.tex` lines 2276–2291): `exUnsatFormula`,
    `not_isConsistent_interval_four_three`, `not_isSatisfiable_exUnsatFormula`,
    `tableauSatCheck_exUnsatFormula`.

## Formalization notes

- Comprehension for `min(Γ)` (`paper.tex` line 1617): since semantic entailment `≤` is reflexive,
  `{φ_i ∈ Γ | ¬ ∃ φ_j ∈ Γ, φ_j ≤ φ_i}` is empty for every `Γ` (`literalPaperMin_eq_empty`);
  `strictMinima` repairs this using `∀ ψ ∈ Δ, ψ ≤ φ → φ ≤ ψ` on `dedupModalEquiv Γ`.
- Table 2 `(mod)` rule (`paper.tex` lines 1688–1695, Lemmas 5.5 and 5.7): branching only
  on minimal positive targets `min(ℒ(Γ'_+))` and triggering negative bounds only via `⊨ ψ_i → φ'_j`
  is neither sound (`literalModUnsound_counterexample`) nor complete
  (`literalModIncomplete_counterexample`). The `ModalChild` cover formulation in `Tableau.lean`
  repairs both directions (`satisfies_tableauWTS_root`,
  `isSatisfiable_iff_exists_successful_tableau`).
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedModalFormula

section Helpers

private def singleStateWTS {AP : Type*} (L : Set AP) : WeightedTransitionSystem AP PUnit where
  nonempty := ⟨PUnit.unit⟩
  trans _ _ _ := False
  label _ := L

private lemma tableauNode_ext {AP : Type*} {m₁ m₂ : TableauNode AP}
    (hf : m₁.formulas = m₂.formulas) (hL : m₁.intervalL = m₂.intervalL)
    (hM : m₁.intervalM = m₂.intervalM) : m₁ = m₂ := by
  cases m₁
  cases m₂
  cases hf
  cases hL
  cases hM
  rfl

private lemma max'_singleton (a : NNRat) (h : ({a} : Finset NNRat).Nonempty) :
    ({a} : Finset NNRat).max' h = a :=
  le_antisymm (Finset.max'_le {a} h a fun _ hx ↦ (Finset.mem_singleton.mp hx).le)
    (Finset.le_max' {a} a (Finset.mem_singleton_self a))

private lemma min'_singleton (a : NNRat) (h : ({a} : Finset NNRat).Nonempty) :
    ({a} : Finset NNRat).min' h = a :=
  le_antisymm (Finset.min'_le {a} a (Finset.mem_singleton_self a))
    (Finset.le_min' {a} h a fun _ hx ↦ (Finset.mem_singleton.mp hx).ge)

private lemma max'_pair {a b : NNRat} (hab : a ≤ b) (h : ({a, b} : Finset NNRat).Nonempty) :
    ({a, b} : Finset NNRat).max' h = b := by
  refine le_antisymm (Finset.max'_le {a, b} h b fun _ hx ↦ ?_)
    (Finset.le_max' {a, b} b (by simp))
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hab
  · exact (Finset.mem_singleton.mp hx').le

end Helpers

/-! ### Worked `(mod)` Rule Example -/

section WorkedModRuleExample

/-- Formula set `Γ ∪ Γ' ∪ Γ'' = {p_1, p_2, L_2 p_1, L_4(p_1 ∧ p_2), L_0 p_3, ¬ L_5 p_2, ¬ M_6 p_3}`
over `Fin 3` (`0` = `p_1`, `1` = `p_2`, `2` = `p_3`). -/
def modExFormulas : Finset (WeightedModalFormula (Fin 3)) :=
  {.atom 0, .atom 1, .L 2 (.atom 0), .L 4 (.and (.atom 0) (.atom 1)),
    .L 0 (.atom 2), .neg (.L 5 (.atom 1)), .neg (.M 6 (.atom 2))}

/-- `modExFormulas` is Boolean-saturated, so no propositional rule applies and `(mod)` is
applicable. -/
theorem isBooleanSaturated_modExFormulas : IsBooleanSaturated modExFormulas := by
  rw [isBooleanSaturated_iff]
  intro φ hφ
  simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton] at hφ
  rcases hφ with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private lemma entails_p12_p1 :
    FormulaEntails (.and (.atom (0 : Fin 3)) (.atom 1)) (.atom 0) :=
  fun _ _ _ ↦ satisfies_imp.mpr fun h ↦ (satisfies_and.mp h).1

private lemma entails_p12_p2 :
    FormulaEntails (.and (.atom (0 : Fin 3)) (.atom 1)) (.atom 1) :=
  fun _ _ _ ↦ satisfies_imp.mpr fun h ↦ (satisfies_and.mp h).2

private lemma not_entails_p1_p12 :
    ¬ FormulaEntails (.atom (0 : Fin 3)) (.and (.atom 0) (.atom 1)) := by
  intro h
  have hv := satisfies_imp.mp (h PUnit (singleStateWTS {0}) PUnit.unit) (by simp [singleStateWTS])
  rw [satisfies_and] at hv
  exact absurd hv.2 (by simp [singleStateWTS])

private lemma not_entails_p1_p2 :
    ¬ FormulaEntails (.atom (0 : Fin 3)) (.atom 1) := by
  intro h
  have hv := satisfies_imp.mp (h PUnit (singleStateWTS {0}) PUnit.unit) (by simp [singleStateWTS])
  exact absurd hv (by simp [singleStateWTS])

private lemma not_entails_p1_p3 :
    ¬ FormulaEntails (.atom (0 : Fin 3)) (.atom 2) := by
  intro h
  have hv := satisfies_imp.mp (h PUnit (singleStateWTS {0}) PUnit.unit) (by simp [singleStateWTS])
  exact absurd hv (by simp [singleStateWTS])

private lemma not_entails_p12_p3 :
    ¬ FormulaEntails (.and (.atom (0 : Fin 3)) (.atom 1)) (.atom 2) := by
  intro h
  have hv := satisfies_imp.mp (h PUnit (singleStateWTS {0, 1}) PUnit.unit)
    (by simp [singleStateWTS])
  exact absurd hv (by simp [singleStateWTS])

private lemma not_entails_p3_p1 :
    ¬ FormulaEntails (.atom (2 : Fin 3)) (.atom 0) := by
  intro h
  have hv := satisfies_imp.mp (h PUnit (singleStateWTS {2}) PUnit.unit) (by simp [singleStateWTS])
  exact absurd hv (by simp [singleStateWTS])

private lemma not_entails_p3_p2 :
    ¬ FormulaEntails (.atom (2 : Fin 3)) (.atom 1) := by
  intro h
  have hv := satisfies_imp.mp (h PUnit (singleStateWTS {2}) PUnit.unit) (by simp [singleStateWTS])
  exact absurd hv (by simp [singleStateWTS])

private lemma not_entails_p3_p12 :
    ¬ FormulaEntails (.atom (2 : Fin 3)) (.and (.atom 0) (.atom 1)) :=
  fun h ↦ not_entails_p3_p1 (formulaEntails_trans h entails_p12_p1)

/-- The minimal positive modal targets of `[p_1, p_1 ∧ p_2, p_3]` are `{p_1 ∧ p_2, p_3}`. -/
theorem mem_modMinimalTargets_modEx_iff (ψ : WeightedModalFormula (Fin 3)) :
    ψ ∈ modMinimalTargets [.atom 0, .and (.atom 0) (.atom 1), .atom 2] ↔
      ψ = .and (.atom 0) (.atom 1) ∨ ψ = .atom 2 := by
  have hd2 : dedupModalEquiv [.atom (2 : Fin 3)] = [.atom 2] := by
    rw [dedupModalEquiv_cons_of_forall]
    · simp
    · simp
  have hd1 : dedupModalEquiv [.and (.atom (0 : Fin 3)) (.atom 1), .atom 2] =
      [.and (.atom 0) (.atom 1), .atom 2] := by
    rw [dedupModalEquiv_cons_of_forall]
    · rw [hd2]
    · rw [hd2]
      intro χ hχ heq
      simp only [List.mem_singleton] at hχ
      subst hχ
      exact not_entails_p12_p3 (formulaEquiv_iff _ _ |>.mp heq).1
  have hd0 : dedupModalEquiv [.atom (0 : Fin 3), .and (.atom 0) (.atom 1), .atom 2] =
      [.atom 0, .and (.atom 0) (.atom 1), .atom 2] := by
    rw [dedupModalEquiv_cons_of_forall]
    · rw [hd1]
    · rw [hd1]
      intro χ hχ heq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hχ
      rcases hχ with rfl | rfl
      · exact not_entails_p1_p12 (formulaEquiv_iff _ _ |>.mp heq).1
      · exact not_entails_p1_p3 (formulaEquiv_iff _ _ |>.mp heq).1
  rw [modMinimalTargets_def, hd0, mem_strictMinima_iff]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro ⟨rfl | rfl | rfl, hmin⟩
    · exact absurd (hmin (.and (.atom 0) (.atom 1)) (Or.inr (Or.inl rfl)) entails_p12_p1)
        not_entails_p1_p12
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rintro χ (rfl | rfl | rfl) hent
      · exact absurd hent not_entails_p1_p12
      · exact formulaEntails_refl _
      · exact absurd hent not_entails_p3_p12
    · refine ⟨Or.inr (Or.inr rfl), ?_⟩
      rintro χ (rfl | rfl | rfl) hent
      · exact absurd hent not_entails_p1_p3
      · exact absurd hent not_entails_p12_p3
      · exact formulaEntails_refl _

/-- First child node of the worked `(mod)` example: `⟨{p_1 ∧ p_2}, [4, 5), [0, ∞)⟩`. -/
theorem modChildNode_modEx_first :
    modChildNode modExFormulas (.and (.atom 0) (.atom 1)) =
      ⟨{.and (.atom 0) (.atom 1)},
        ⟨.finite 4 true, .finite 5 false⟩,
        ⟨.finite 0 true, .posInf⟩⟩ := by
  have hLp : modalLPos modExFormulas (.and (.atom 0) (.atom 1)) = {2, 4} := by
    ext r
    rw [mem_modalLPos_iff]
    simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      or_false, L.injEq]
    constructor
    · rintro ⟨φ, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hent⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hent not_entails_p12_p3
    · rintro (rfl | rfl)
      · exact ⟨.atom 0, Or.inl ⟨rfl, rfl⟩, entails_p12_p1⟩
      · exact ⟨.and (.atom 0) (.atom 1), Or.inr (Or.inl ⟨rfl, rfl⟩), formulaEntails_refl _⟩
  have hMp : modalMPos modExFormulas (.and (.atom 0) (.atom 1)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [mem_modalMPos_iff] at hr
    rcases hr with ⟨φ, hM, -⟩
    simp [modExFormulas] at hM
  have hLn : modalLNeg modExFormulas (.and (.atom 0) (.atom 1)) = {5} := by
    ext r
    rw [mem_modalLNeg_iff]
    simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      or_false, neg.injEq, L.injEq]
    exact ⟨fun ⟨_, ⟨hr, _⟩, _⟩ ↦ hr, fun hr ↦ ⟨.atom 1, ⟨hr, rfl⟩, entails_p12_p2⟩⟩
  have hMn : modalMNeg modExFormulas (.and (.atom 0) (.atom 1)) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [mem_modalMNeg_iff] at hr
    rcases hr with ⟨φ', hM, hent⟩
    simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
      false_or, neg.injEq, M.injEq] at hM
    rcases hM with ⟨_, rfl⟩
    exact not_entails_p12_p3 hent
  refine tableauNode_ext (modChildNode_formulas _ _) ?_ ?_
  · rw [modChildNode_intervalL, hLp, hLn, buildIntervalL_def]
    have hne1 : ({2, 4} : Finset NNRat).Nonempty := by simp
    have hne2 : ({5} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne1), dite_eq_left_of_eq_true (eq_true hne2),
      max'_pair (by norm_num : (2 : NNRat) ≤ 4), min'_singleton]
    norm_num
  · rw [modChildNode_intervalM, hMp, hMn, buildIntervalM_def]
    simp

/-- Second child node of the worked `(mod)` example: `⟨{p_3}, [0, ∞), (6, ∞)⟩`. -/
theorem modChildNode_modEx_second :
    modChildNode modExFormulas (.atom 2) =
      ⟨{.atom 2},
        ⟨.finite 0 true, .posInf⟩,
        ⟨.finite 6 false, .posInf⟩⟩ := by
  have hLp : modalLPos modExFormulas (.atom 2) = {0} := by
    ext r
    rw [mem_modalLPos_iff]
    simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      or_false, L.injEq]
    constructor
    · rintro ⟨φ, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), hent⟩
      · exact absurd hent not_entails_p3_p1
      · exact absurd hent not_entails_p3_p12
      · rfl
    · rintro rfl
      exact ⟨.atom 2, Or.inr (Or.inr ⟨rfl, rfl⟩), formulaEntails_refl _⟩
  have hMp : modalMPos modExFormulas (.atom 2) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [mem_modalMPos_iff] at hr
    rcases hr with ⟨φ, hM, -⟩
    simp [modExFormulas] at hM
  have hLn : modalLNeg modExFormulas (.atom 2) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro r hr
    rw [mem_modalLNeg_iff] at hr
    rcases hr with ⟨φ', hL, hent⟩
    simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      or_false, neg.injEq, L.injEq] at hL
    rcases hL with ⟨_, rfl⟩
    exact not_entails_p3_p2 hent
  have hMn : modalMNeg modExFormulas (.atom 2) = {6} := by
    ext r
    rw [mem_modalMNeg_iff]
    simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
      neg.injEq, M.injEq]
    exact ⟨fun ⟨_, ⟨hr, _⟩, _⟩ ↦ hr, fun hr ↦ ⟨.atom 2, ⟨hr, rfl⟩, formulaEntails_refl _⟩⟩
  refine tableauNode_ext (modChildNode_formulas _ _) ?_ ?_
  · rw [modChildNode_intervalL, hLp, hLn, buildIntervalL_def]
    have hne : ({0} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne), max'_singleton]
    simp
  · rw [modChildNode_intervalM, hMp, hMn, buildIntervalM_def]
    have hne : ({6} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne), max'_singleton]
    norm_num

/-- Corresponding valid `ModalChild` cover in the complete minterm `(mod)` formulation, producing
the same two intervals `[4, 5), [0, ∞)` and `[0, ∞), (6, ∞)`. -/
theorem isValidModalCover_modEx :
    let c₁ : ModalChild (Fin 3) :=
      { targets := {.atom 0, .atom 1, .and (.atom 0) (.atom 1)}
        witnessL := {(5, .atom 1)}
        witnessM := ∅ }
    let c₂ : ModalChild (Fin 3) :=
      { targets := {.atom 2}
        witnessL := ∅
        witnessM := {(6, .atom 2)} }
    IsValidModalCover modExFormulas [c₁, c₂] ∧
      (modalChildNode modExFormulas c₁).intervalL = ⟨.finite 4 true, .finite 5 false⟩ ∧
      (modalChildNode modExFormulas c₁).intervalM = ⟨.finite 0 true, .posInf⟩ ∧
      (modalChildNode modExFormulas c₂).intervalL = ⟨.finite 0 true, .posInf⟩ ∧
      (modalChildNode modExFormulas c₂).intervalM = ⟨.finite 6 false, .posInf⟩ := by
  intro c₁ c₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [isValidModalCover_iff]
    have hne_c : c₁ ≠ c₂ := by
      intro h
      have h0 : WeightedModalFormula.atom (0 : Fin 3) ∈ c₁.targets := by simp [c₁]
      rw [h] at h0
      simp [c₂] at h0
    refine ⟨List.nodup_cons.mpr ⟨by simp [hne_c], List.nodup_singleton c₂⟩, ?_, ?_, ?_, ?_⟩
    · intro c hc
      rw [isValidModalChild_iff]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · refine ⟨fun φ hφ ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ by simp [c₁] at hp⟩
        · simp only [c₁, Finset.mem_insert, Finset.mem_singleton] at hφ
          rw [mem_allModalTargets_iff]
          rcases hφ with rfl | rfl | rfl
          · exact Or.inl (mem_posModalTargets_iff.mpr ⟨2, Or.inl (by simp [modExFormulas])⟩)
          · exact Or.inr (mem_negModalTargets_iff.mpr ⟨5, Or.inl (by simp [modExFormulas])⟩)
          · exact Or.inl (mem_posModalTargets_iff.mpr ⟨4, Or.inl (by simp [modExFormulas])⟩)
        · simp only [c₁, Finset.mem_singleton] at hp
          subst hp
          exact ⟨by simp [modExFormulas], by simp [c₁]⟩
      · refine ⟨fun φ hφ ↦ ?_, fun p hp ↦ by simp [c₂] at hp, fun p hp ↦ ?_⟩
        · simp only [c₂, Finset.mem_singleton] at hφ
          subst hφ
          exact mem_allModalTargets_iff.mpr
            (Or.inl (mem_posModalTargets_iff.mpr ⟨0, Or.inl (by simp [modExFormulas])⟩))
        · simp only [c₂, Finset.mem_singleton] at hp
          subst hp
          exact ⟨by simp [modExFormulas], by simp [c₂]⟩
    · intro φ hφ
      rw [mem_posModalTargets_iff] at hφ
      rcases hφ with ⟨r, hL | hM⟩
      · simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
          false_or, or_false, L.injEq] at hL
        rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
        · exact ⟨c₁, by simp, by simp [c₁]⟩
        · exact ⟨c₁, by simp, by simp [c₁]⟩
        · exact ⟨c₂, by simp, by simp [c₂]⟩
      · simp [modExFormulas] at hM
    · rintro r φ' hneg -
      simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        or_false, neg.injEq, L.injEq] at hneg
      rcases hneg with ⟨rfl, rfl⟩
      exact ⟨c₁, by simp, by simp [c₁]⟩
    · rintro r φ' hneg -
      simp only [modExFormulas, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, false_or,
        neg.injEq, M.injEq] at hneg
      rcases hneg with ⟨rfl, rfl⟩
      exact ⟨c₂, by simp, by simp [c₂]⟩
  · rw [modalChildNode_intervalL]
    have hLp : subsetLPos modExFormulas c₁.targets = {2, 4} := by
      ext r
      rw [mem_subsetLPos_iff]
      simp [modExFormulas, c₁]
    have hLn : modalChildLNeg c₁ = {5} := by decide
    rw [hLp, hLn, buildIntervalL_def]
    have hne1 : ({2, 4} : Finset NNRat).Nonempty := by simp
    have hne2 : ({5} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne1), dite_eq_left_of_eq_true (eq_true hne2),
      max'_pair (by norm_num : (2 : NNRat) ≤ 4), min'_singleton]
    norm_num
  · rw [modalChildNode_intervalM]
    have hMp : subsetMPos modExFormulas c₁.targets = ∅ := by
      ext r
      rw [mem_subsetMPos_iff]
      simp [modExFormulas]
    have hMn : modalChildMNeg c₁ = ∅ := by decide
    rw [hMp, hMn, buildIntervalM_def]
    simp
  · rw [modalChildNode_intervalL]
    have hLp : subsetLPos modExFormulas c₂.targets = {0} := by
      ext r
      rw [mem_subsetLPos_iff]
      simp [modExFormulas, c₂]
    have hLn : modalChildLNeg c₂ = ∅ := by decide
    rw [hLp, hLn, buildIntervalL_def]
    have hne : ({0} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne), max'_singleton]
    simp
  · rw [modalChildNode_intervalM]
    have hMp : subsetMPos modExFormulas c₂.targets = ∅ := by
      ext r
      rw [mem_subsetMPos_iff]
      simp [modExFormulas]
    have hMn : modalChildMNeg c₂ = {6} := by decide
    rw [hMp, hMn, buildIntervalM_def]
    have hne : ({6} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne), max'_singleton]
    norm_num

end WorkedModRuleExample

/-! ### Worked Satisfiable Tableau Example -/

section WorkedSatisfiableExample

/-- Worked satisfiable formula `φ = ¬ (¬ (L_2 p_1 ∧ M_5 L_1 p_1) ∧ ¬ M_2 p_2)` over `Fin 2`
(`0` = `p_1`, `1` = `p_2`). -/
def exSatFormula : WeightedModalFormula (Fin 2) :=
  .neg (.and (.neg (.and (.L 2 (.atom 0)) (.M 5 (.L 1 (.atom 0))))) (.neg (.M 2 (.atom 1))))

/-- Three-state weighted transition system with states `0` (`s_T`, label `∅`), `1` (`s_1`, label
`{p_1}`), and `2` (`s_2`, label `{p_1}`), and transitions `0 →^2 1`, `0 →^5 1`, and `1 →^1 2`. -/
def exSatFigWTS : WeightedTransitionSystem (Fin 2) (Fin 3) where
  nonempty := ⟨0⟩
  trans s w t := (s = 0 ∧ t = 1 ∧ (w = 2 ∨ w = 5)) ∨ (s = 1 ∧ t = 2 ∧ w = 1)
  label s := if s = 0 then ∅ else {0}

/-- State `0` (`s_T`) of `exSatFigWTS` satisfies the left disjunct `L_2 p_1 ∧ M_5 L_1 p_1` and
therefore satisfies `exSatFormula`. -/
theorem satisfies_exSatFigWTS :
    Satisfies exSatFigWTS 0 (.and (.L 2 (.atom 0)) (.M 5 (.L 1 (.atom 0)))) ∧
      Satisfies exSatFigWTS 0 exSatFormula := by
  have hs1_L1 : Satisfies exSatFigWTS 1 (.L 1 (.atom 0)) := by
    rw [satisfies_L_iff]
    refine ⟨⟨1, 2, by simp [exSatFigWTS], Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
    rintro w ⟨t, _, (⟨h0, -⟩ | ⟨-, -, rfl⟩)⟩
    · exact absurd h0 (by decide)
    · norm_num
  have hs0_L2 : Satisfies exSatFigWTS 0 (.L 2 (.atom 0)) := by
    rw [satisfies_L_iff]
    refine ⟨⟨2, 1, by simp [exSatFigWTS], Or.inl ⟨rfl, rfl, Or.inl rfl⟩⟩, ?_⟩
    rintro w ⟨t, _, (⟨-, -, rfl | rfl⟩ | ⟨h0, -⟩)⟩
    · norm_num
    · norm_num
    · exact absurd h0 (by decide)
  have hs0_M5 : Satisfies exSatFigWTS 0 (.M 5 (.L 1 (.atom 0))) := by
    rw [satisfies_M_iff]
    refine ⟨⟨5, 1, hs1_L1, Or.inl ⟨rfl, rfl, Or.inr rfl⟩⟩, ?_⟩
    rintro w ⟨t, _, (⟨-, -, rfl | rfl⟩ | ⟨h0, -⟩)⟩
    · norm_num
    · norm_num
    · exact absurd h0 (by decide)
  have hleft : Satisfies exSatFigWTS 0 (.and (.L 2 (.atom 0)) (.M 5 (.L 1 (.atom 0)))) :=
    satisfies_and.mpr ⟨hs0_L2, hs0_M5⟩
  refine ⟨hleft, ?_⟩
  rw [exSatFormula, satisfies_neg, satisfies_and, satisfies_neg]
  exact fun h ↦ h.1 hleft

private def exSatRightWTS : WeightedTransitionSystem (Fin 2) (Fin 2) where
  nonempty := ⟨0⟩
  trans s w t := s = 0 ∧ t = 1 ∧ w = 2
  label s := if s = 1 then {1} else ∅

private lemma satisfies_exSatRightWTS :
    Satisfies exSatRightWTS 0 (.M 2 (.atom 1)) := by
  rw [satisfies_M_iff]
  refine ⟨⟨2, 1, by simp [exSatRightWTS], ⟨rfl, rfl, rfl⟩⟩, ?_⟩
  rintro w ⟨_, _, ⟨-, -, rfl⟩⟩
  norm_num

private def exSatLeftSubformula : WeightedModalFormula (Fin 2) :=
  .neg (.and (.L 2 (.atom 0)) (.M 5 (.L 1 (.atom 0))))

private def exSatRightSubformula : WeightedModalFormula (Fin 2) :=
  .neg (.M 2 (.atom 1))

private def exSatLeftNode : TableauNode (Fin 2) :=
  ⟨insert (.neg exSatLeftSubformula)
      ((TableauNode.rootNode exSatFormula).formulas.erase exSatFormula),
    BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩

private def exSatRightNode : TableauNode (Fin 2) :=
  ⟨insert (.neg exSatRightSubformula)
      ((TableauNode.rootNode exSatFormula).formulas.erase exSatFormula),
    BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩

/-- Left branch sub-tableau under `(¬∧)` for `exSatFormula`. -/
noncomputable def exSatLeftSubtableau : Tableau (Fin 2) :=
  buildTableauAux 2 exSatLeftNode (by
    refine Finset.sup_le fun χ hχ ↦ ?_
    simp only [exSatLeftNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hχ
    subst hχ
    simp [exSatLeftSubformula])

/-- Right branch sub-tableau under `(¬∧)` for `exSatFormula`. -/
noncomputable def exSatRightSubtableau : Tableau (Fin 2) :=
  buildTableauAux 1 exSatRightNode (by
    refine Finset.sup_le fun χ hχ ↦ ?_
    simp only [exSatRightNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hχ
    subst hχ
    simp [exSatRightSubformula])

/-- Valid tableau for `exSatFormula` branching at the root via `(¬∧)`. -/
noncomputable def exSatTableau : Tableau (Fin 2) :=
  .negAndRule (TableauNode.rootNode exSatFormula) exSatLeftSubformula exSatRightSubformula
    exSatLeftSubtableau exSatRightSubtableau

/-- `exSatTableau` is a valid tableau for `exSatFormula`. -/
theorem exSatTableau_isTableauFor : exSatTableau.IsTableauFor exSatFormula := by
  rw [Tableau.isTableauFor_iff]
  refine ⟨rfl, ?_⟩
  have hL := buildTableauAux_root_and_valid 2 exSatLeftNode (by
    refine Finset.sup_le fun χ hχ ↦ ?_
    simp only [exSatLeftNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hχ
    subst hχ; simp [exSatLeftSubformula])
  have hR := buildTableauAux_root_and_valid 1 exSatRightNode (by
    refine Finset.sup_le fun χ hχ ↦ ?_
    simp only [exSatRightNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hχ
    subst hχ; simp [exSatRightSubformula])
  exact Tableau.IsValidTableauAux.negAndRule
    (by simp [exSatFormula, exSatLeftSubformula, exSatRightSubformula])
    hL.1 hR.1 hL.2 hR.2

private lemma exSatLeftSubtableau_isSuccessful : exSatLeftSubtableau.IsSuccessful := by
  have hL := buildTableauAux_root_and_valid 2 exSatLeftNode (by
    refine Finset.sup_le fun χ hχ ↦ ?_
    simp only [exSatLeftNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hχ
    subst hχ; simp [exSatLeftSubformula])
  rw [exSatLeftSubtableau, isSuccessful_iff_isNodeSatisfiable.{0, 0} hL.2, hL.1,
    isNodeSatisfiable_iff]
  refine ⟨⟨Fin 3, exSatFigWTS, 0, fun ψ hψ ↦ ?_⟩, BoundInterval.isConsistent_zeroClosed,
    BoundInterval.isConsistent_zeroClosed, TableauNode.boundsCompatible_zeroClosed⟩
  simp only [exSatLeftNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
    Finset.mem_coe, Finset.mem_insert, Finset.notMem_empty, or_false] at hψ
  subst hψ
  rw [exSatLeftSubformula, satisfies_neg, satisfies_neg]
  exact not_not_intro satisfies_exSatFigWTS.1

private lemma exSatRightSubtableau_isSuccessful : exSatRightSubtableau.IsSuccessful := by
  have hR := buildTableauAux_root_and_valid 1 exSatRightNode (by
    refine Finset.sup_le fun χ hχ ↦ ?_
    simp only [exSatRightNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
      Finset.mem_insert, Finset.notMem_empty, or_false] at hχ
    subst hχ; simp [exSatRightSubformula])
  rw [exSatRightSubtableau, isSuccessful_iff_isNodeSatisfiable.{0, 0} hR.2, hR.1,
    isNodeSatisfiable_iff]
  refine ⟨⟨Fin 2, exSatRightWTS, 0, fun ψ hψ ↦ ?_⟩, BoundInterval.isConsistent_zeroClosed,
    BoundInterval.isConsistent_zeroClosed, TableauNode.boundsCompatible_zeroClosed⟩
  simp only [exSatRightNode, TableauNode.rootNode_formulas, Finset.erase_singleton,
    Finset.mem_coe, Finset.mem_insert, Finset.notMem_empty, or_false] at hψ
  subst hψ
  rw [exSatRightSubformula, satisfies_neg, satisfies_neg]
  exact not_not_intro satisfies_exSatRightWTS

/-- First witness subtree of `exSatTableau` (choosing the left `(¬∧)` branch). -/
noncomputable def exSatWitnessLeft : TableauWitness exSatTableau :=
  .negAndLeft (Classical.choice exSatLeftSubtableau_isSuccessful)

/-- Second witness subtree of `exSatTableau` (choosing the right `(¬∧)` branch). -/
noncomputable def exSatWitnessRight : TableauWitness exSatTableau :=
  .negAndRight (Classical.choice exSatRightSubtableau_isSuccessful)

/-- Third witness subtree of `exSatTableau` (choosing both `(¬∧)` branches). -/
noncomputable def exSatWitnessBoth : TableauWitness exSatTableau :=
  .negAndBoth (Classical.choice exSatLeftSubtableau_isSuccessful)
    (Classical.choice exSatRightSubtableau_isSuccessful)

/-- The three witness subtrees of `exSatTableau` are pairwise distinct, every one of their
extracted `tableauWTS` models satisfies `exSatFormula` at its root state, and `tableauSatCheck`
accepts `exSatFormula`. -/
theorem satisfies_tableauWTS_exSat_witnesses :
    exSatWitnessLeft ≠ exSatWitnessRight ∧
      exSatWitnessLeft ≠ exSatWitnessBoth ∧
      exSatWitnessRight ≠ exSatWitnessBoth ∧
      Satisfies (tableauWTS exSatWitnessLeft) (WitnessState.rootState exSatWitnessLeft)
        exSatFormula ∧
      Satisfies (tableauWTS exSatWitnessRight) (WitnessState.rootState exSatWitnessRight)
        exSatFormula ∧
      Satisfies (tableauWTS exSatWitnessBoth) (WitnessState.rootState exSatWitnessBoth)
        exSatFormula ∧
      tableauSatCheck exSatFormula = true := by
  refine ⟨(fun h ↦ nomatch h), (fun h ↦ nomatch h), (fun h ↦ nomatch h),
    satisfies_tableauWTS_root exSatTableau_isTableauFor exSatWitnessLeft,
    satisfies_tableauWTS_root exSatTableau_isTableauFor exSatWitnessRight,
    satisfies_tableauWTS_root exSatTableau_isTableauFor exSatWitnessBoth,
    (tableauSatCheck_eq_true_iff.{0, 0} exSatFormula).mpr
      ⟨Fin 3, exSatFigWTS, 0, satisfies_exSatFigWTS.2⟩⟩

end WorkedSatisfiableExample

/-! ### Worked Unsatisfiable Tableau Example -/

section WorkedUnsatisfiableExample

/-- Worked unsatisfiable formula `φ = p_1 ∧ L_4 p_1 ∧ ¬ L_3 p_1 ∧ L_2 p_2` over `Fin 2`
(`0` = `p_1`, `1` = `p_2`). -/
def exUnsatFormula : WeightedModalFormula (Fin 2) :=
  .and (.atom 0) (.and (.L 4 (.atom 0)) (.and (.neg (.L 3 (.atom 0))) (.L 2 (.atom 1))))

/-- The interval `[4, 3)` built from `L^+ = {4}` and `L^- = {3}` is inconsistent. -/
theorem not_isConsistent_interval_four_three :
    buildIntervalL ({4} : Finset NNRat) {3} = ⟨.finite 4 true, .finite 3 false⟩ ∧
      ¬ (buildIntervalL ({4} : Finset NNRat) {3}).IsConsistent := by
  have heq : buildIntervalL ({4} : Finset NNRat) {3} = ⟨.finite 4 true, .finite 3 false⟩ := by
    rw [buildIntervalL_def]
    have h4 : ({4} : Finset NNRat).Nonempty := by simp
    have h3 : ({3} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true h4), dite_eq_left_of_eq_true (eq_true h3),
      max'_singleton, min'_singleton]
    norm_num
  refine ⟨heq, ?_⟩
  rw [heq, BoundInterval.isConsistent_finite]
  norm_num

/-- `exUnsatFormula` is unsatisfiable over every state universe `u`. -/
theorem not_isSatisfiable_exUnsatFormula.{u} : ¬ IsSatisfiable.{u, 0} exUnsatFormula := by
  rintro ⟨S, M, s, hsat⟩
  rw [exUnsatFormula, satisfies_and, satisfies_and, satisfies_and, satisfies_neg] at hsat
  obtain ⟨-, hL4, hnL3, -⟩ := hsat
  rw [satisfies_L_iff] at hL4
  apply hnL3
  rw [satisfies_L_iff]
  exact ⟨hL4.1, fun w hw ↦ (by norm_num : ((3 : NNRat) : NNReal) ≤ (4 : NNRat)).trans (hL4.2 w hw)⟩

/-- Neither `buildTableau exUnsatFormula` is successful nor does `tableauSatCheck` accept
`exUnsatFormula`. -/
theorem tableauSatCheck_exUnsatFormula :
    ¬ (buildTableau exUnsatFormula).IsSuccessful ∧ tableauSatCheck exUnsatFormula = false := by
  refine ⟨fun hs ↦ not_isSatisfiable_exUnsatFormula.{0}
    ((isSatisfiable_iff_buildTableau_isSuccessful.{0, 0} exUnsatFormula).mpr hs), ?_⟩
  rw [Bool.eq_false_iff]
  exact fun ht ↦ not_isSatisfiable_exUnsatFormula.{0}
    ((tableauSatCheck_eq_true_iff.{0, 0} exUnsatFormula).mp ht)

end WorkedUnsatisfiableExample

/-! ### Statement Discrepancy Counterexamples -/

section Section5DiscrepancyWitnesses

/-- Literal irreflexive comprehension `{φ ∈ Γ | ¬ ∃ ψ ∈ Γ, ψ ≤ φ}` under semantic entailment. -/
def literalPaperMin.{v} {AP : Type v} (Γ : Finset (WeightedModalFormula AP)) :
    Set (WeightedModalFormula AP) :=
  {φ ∈ (Γ : Set (WeightedModalFormula AP)) | ¬ ∃ ψ ∈ Γ, FormulaEntails ψ φ}

/-- Because `FormulaEntails` is reflexive (`ψ = φ`), `literalPaperMin Γ` is empty for every finite
formula set `Γ` (even when `Γ` is nonempty, where `strictMinima` retains minimal elements). -/
theorem literalPaperMin_eq_empty.{v} {AP : Type v} (Γ : Finset (WeightedModalFormula AP)) :
    literalPaperMin Γ = ∅ := by
  ext φ
  constructor
  · rintro ⟨hφ, hno⟩
    exact (hno ⟨φ, hφ, formulaEntails_refl φ⟩).elim
  · rintro ⟨⟩

/-- Unsatisfiable formula `L_3 p_1 ∧ ¬ L_2 (p_1 ∧ p_2) ∧ ¬ L_2 (p_1 ∧ ¬ p_2)` witnessing
unsoundness of single-target minimal-element `(mod)` branching without minterm expansion. -/
def literalModUnsoundFormula : WeightedModalFormula (Fin 2) :=
  .and (.L 3 (.atom 0))
    (.and (.neg (.L 2 (.and (.atom 0) (.atom 1))))
      (.neg (.L 2 (.and (.atom 0) (.neg (.atom 1))))))

/-- Boolean-saturated formula set obtained after two `(∧)` steps from `literalModUnsoundFormula`. -/
def literalModUnsoundGamma : Finset (WeightedModalFormula (Fin 2)) :=
  {.L 3 (.atom 0),
    .neg (.L 2 (.and (.atom 0) (.atom 1))),
    .neg (.L 2 (.and (.atom 0) (.neg (.atom 1))))}

private lemma not_isSatisfiable_literalModUnsoundFormula.{u} :
    ¬ IsSatisfiable.{u, 0} literalModUnsoundFormula := by
  rintro ⟨S, M, s, hsat⟩
  rw [literalModUnsoundFormula, satisfies_and, satisfies_and, satisfies_neg, satisfies_neg] at hsat
  obtain ⟨hL3, hn1, hn2⟩ := hsat
  obtain ⟨⟨w₀, t₀, ht₀, htr₀⟩, hall3⟩ := satisfies_L_iff.mp hL3
  rw [mem_truthSet_iff] at ht₀
  by_cases ht1 : Satisfies M t₀ (.atom 1)
  · apply hn1
    rw [satisfies_L_iff]
    refine ⟨⟨w₀, t₀, satisfies_and.mpr ⟨ht₀, ht1⟩, htr₀⟩, fun w hw ↦ ?_⟩
    obtain ⟨t, ht, htr⟩ := M.mem_theta_iff.mp hw
    have hp0 : t ∈ truthSet M (.atom 0) := (satisfies_and.mp ht).1
    have hw_mem : w ∈ M.theta s (truthSet M (.atom 0)) := ⟨t, hp0, htr⟩
    exact (by norm_num : ((2 : NNRat) : NNReal) ≤ (3 : NNRat)).trans (hall3 w hw_mem)
  · apply hn2
    rw [satisfies_L_iff]
    refine ⟨⟨w₀, t₀, satisfies_and.mpr ⟨ht₀, satisfies_neg.mpr ht1⟩, htr₀⟩, fun w hw ↦ ?_⟩
    obtain ⟨t, ht, htr⟩ := M.mem_theta_iff.mp hw
    have hp0 : t ∈ truthSet M (.atom 0) := (satisfies_and.mp ht).1
    have hw_mem : w ∈ M.theta s (truthSet M (.atom 0)) := ⟨t, hp0, htr⟩
    exact (by norm_num : ((2 : NNRat) : NNReal) ≤ (3 : NNRat)).trans (hall3 w hw_mem)

/-- Single-target minimal-element tableau for `literalModUnsoundFormula`, applying `(∧)` twice and
then `(mod)` to `literalModUnsoundGamma` with its sole minimal positive target `ψ_1 = p_1`. -/
noncomputable def literalUnsoundTableau : Tableau (Fin 2) :=
  let m0 := TableauNode.rootNode literalModUnsoundFormula
  let negConj := WeightedModalFormula.and
    (.neg (.L 2 (.and (.atom (0 : Fin 2)) (.atom 1))))
    (.neg (.L 2 (.and (.atom 0) (.neg (.atom 1)))))
  let m1 : TableauNode (Fin 2) :=
    ⟨{.L 3 (.atom 0), negConj}, BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩
  let m2 : TableauNode (Fin 2) :=
    ⟨literalModUnsoundGamma, BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩
  let child := modChildNode literalModUnsoundGamma (.atom 0)
  .andRule m0 (.L 3 (.atom 0)) negConj
    (.andRule m1
      (.neg (.L 2 (.and (.atom 0) (.atom 1))))
      (.neg (.L 2 (.and (.atom 0) (.neg (.atom 1)))))
      (.modRule m2 [⟨{.atom 0}, ∅, ∅⟩] [.leaf child]))

/-- Unsoundness counterexample for single-target minimal-element `(mod)` branching:
1. `literalModUnsoundFormula` is unsatisfiable (and rejected by `tableauSatCheck`);
2. `modChildNode literalModUnsoundGamma (.atom 0)` produces the consistent child node
   `⟨{p_1}, [3, ∞), [0, ∞)⟩`;
3. `literalUnsoundTableau` admits a witness subtree `W` (`literalUnsoundTableau.IsSuccessful`),
   yet the extracted WTS `tableauWTS W` fails to satisfy `literalModUnsoundFormula` at
   `WitnessState.rootState W`. -/
theorem literalModUnsound_counterexample :
    ¬ IsSatisfiable.{0, 0} literalModUnsoundFormula ∧
      tableauSatCheck literalModUnsoundFormula = false ∧
      modChildNode literalModUnsoundGamma (.atom 0) =
        ⟨{.atom 0}, ⟨.finite 3 true, .posInf⟩, ⟨.finite 0 true, .posInf⟩⟩ ∧
      (modChildNode literalModUnsoundGamma (.atom 0)).IsConsistent ∧
      ∃ W : TableauWitness literalUnsoundTableau,
        literalUnsoundTableau.IsSuccessful ∧
          ¬ Satisfies (tableauWTS W) (WitnessState.rootState W) literalModUnsoundFormula := by
  have hnot_ent1 : ¬ FormulaEntails (.atom (0 : Fin 2)) (.and (.atom 0) (.atom 1)) := by
    intro h
    have hv := satisfies_imp.mp (h PUnit (singleStateWTS {0}) PUnit.unit)
      (by simp [singleStateWTS])
    rw [satisfies_and] at hv
    exact absurd hv.2 (by simp [singleStateWTS])
  have hnot_ent2 : ¬ FormulaEntails (.atom (0 : Fin 2)) (.and (.atom 0) (.neg (.atom 1))) := by
    intro h
    have hv := satisfies_imp.mp (h PUnit (singleStateWTS {0, 1}) PUnit.unit)
      (by simp [singleStateWTS])
    rw [satisfies_and, satisfies_neg] at hv
    exact hv.2 (by simp [singleStateWTS])
  have hchild_eq : modChildNode literalModUnsoundGamma (.atom 0) =
      ⟨{.atom 0}, ⟨.finite 3 true, .posInf⟩, ⟨.finite 0 true, .posInf⟩⟩ := by
    have hLp : modalLPos literalModUnsoundGamma (.atom 0) = {3} := by
      ext r
      rw [mem_modalLPos_iff]
      simp only [literalModUnsoundGamma, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_false, L.injEq]
      exact ⟨fun ⟨_, ⟨hr, _⟩, _⟩ ↦ hr, fun hr ↦ ⟨.atom 0, ⟨hr, rfl⟩, formulaEntails_refl _⟩⟩
    have hMp : modalMPos literalModUnsoundGamma (.atom 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [mem_modalMPos_iff] at hr
      rcases hr with ⟨_, hM, -⟩
      simp [literalModUnsoundGamma] at hM
    have hLn : modalLNeg literalModUnsoundGamma (.atom 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [mem_modalLNeg_iff] at hr
      rcases hr with ⟨φ', hL, hent⟩
      simp only [literalModUnsoundGamma, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        false_or, neg.injEq, L.injEq] at hL
      rcases hL with ⟨_, rfl⟩ | ⟨_, rfl⟩
      · exact hnot_ent1 hent
      · exact hnot_ent2 hent
    have hMn : modalMNeg literalModUnsoundGamma (.atom 0) = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro r hr
      rw [mem_modalMNeg_iff] at hr
      rcases hr with ⟨_, hM, -⟩
      simp [literalModUnsoundGamma] at hM
    refine tableauNode_ext (modChildNode_formulas _ _) ?_ ?_
    · rw [modChildNode_intervalL, hLp, hLn, buildIntervalL_def]
      have hne : ({3} : Finset NNRat).Nonempty := by simp
      rw [dite_eq_left_of_eq_true (eq_true hne), max'_singleton]
      norm_num
    · rw [modChildNode_intervalM, hMp, hMn, buildIntervalM_def]
      simp
  have hchild_cons : (modChildNode literalModUnsoundGamma (.atom 0)).IsConsistent := by
    rw [hchild_eq, TableauNode.isConsistent_iff]
    simp
  have hm2_cons : (⟨literalModUnsoundGamma, BoundInterval.zeroClosed,
      BoundInterval.zeroClosed⟩ : TableauNode (Fin 2)).IsConsistent := by
    rw [TableauNode.isConsistent_iff]
    refine ⟨fun p hp ↦ ?_, BoundInterval.isConsistent_zeroClosed,
      BoundInterval.isConsistent_zeroClosed, TableauNode.boundsCompatible_zeroClosed⟩
    simp [literalModUnsoundGamma] at hp
  let W : TableauWitness literalUnsoundTableau :=
    .andRule (.andRule (.modRule hm2_cons fun ⟨i, hi⟩ ↦
      match i, hi with
      | 0, _ => .leaf hchild_cons))
  refine ⟨not_isSatisfiable_literalModUnsoundFormula.{0},
    Bool.eq_false_iff.mpr fun ht ↦ not_isSatisfiable_literalModUnsoundFormula.{0}
      ((tableauSatCheck_eq_true_iff.{0, 0} literalModUnsoundFormula).mp ht),
    hchild_eq, hchild_cons, W, ⟨W⟩,
    fun hsat ↦ not_isSatisfiable_literalModUnsoundFormula.{0}
      ⟨_, tableauWTS W, WitnessState.rootState W, hsat⟩⟩

/-- Satisfiable formula `L_3 p_1 ∧ L_1 (p_1 ∨ p_2) ∧ ¬ L_2 (p_1 ∨ p_2)` witnessing incompleteness
of single-target minimal-element `(mod)` branching. -/
def literalModIncompleteFormula : WeightedModalFormula (Fin 2) :=
  .and (.L 3 (.atom 0))
    (.and (.L 1 (or (.atom 0) (.atom 1)))
      (.neg (.L 2 (or (.atom 0) (.atom 1)))))

/-- Boolean-saturated formula set obtained after two `(∧)` steps from
`literalModIncompleteFormula`. -/
def literalModIncompleteGamma : Finset (WeightedModalFormula (Fin 2)) :=
  {.L 3 (.atom 0), .L 1 (or (.atom 0) (.atom 1)), .neg (.L 2 (or (.atom 0) (.atom 1)))}

/-- Three-state WTS satisfying `literalModIncompleteFormula` at state `0` (`0 →^3 1` labeled
`{p_1}` and `0 →^1 2` labeled `{p_2}`). -/
def literalModIncompleteWTS : WeightedTransitionSystem (Fin 2) (Fin 3) where
  nonempty := ⟨0⟩
  trans s w t := (s = 0 ∧ t = 1 ∧ w = 3) ∨ (s = 0 ∧ t = 2 ∧ w = 1)
  label s := if s = 1 then {0} else if s = 2 then {1} else ∅

/-- Single-target minimal-element tableau for `literalModIncompleteFormula`, applying `(∧)` twice
and then `(mod)` with its sole minimal positive target `ψ_1 = p_1`. -/
noncomputable def literalIncompleteTableau : Tableau (Fin 2) :=
  let m0 := TableauNode.rootNode literalModIncompleteFormula
  let tailConj := WeightedModalFormula.and
    (.L 1 (or (.atom (0 : Fin 2)) (.atom 1)))
    (.neg (.L 2 (or (.atom 0) (.atom 1))))
  let m1 : TableauNode (Fin 2) :=
    ⟨{.L 3 (.atom 0), tailConj}, BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩
  let m2 : TableauNode (Fin 2) :=
    ⟨literalModIncompleteGamma, BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩
  let child := modChildNode literalModIncompleteGamma (.atom 0)
  .andRule m0 (.L 3 (.atom 0)) tailConj
    (.andRule m1
      (.L 1 (or (.atom 0) (.atom 1)))
      (.neg (.L 2 (or (.atom 0) (.atom 1))))
      (.modRule m2 [⟨{.atom 0}, ∅, ∅⟩] [.leaf child]))

/-- Incompleteness counterexample for single-target minimal-element `(mod)` branching:
1. `literalModIncompleteFormula` is satisfied at state `0` of `literalModIncompleteWTS`, hence
   `IsSatisfiable literalModIncompleteFormula` and `tableauSatCheck literalModIncompleteFormula =
   true`;
2. `modMinimalTargets [p_1, p_1 ∨ p_2]` contains only `p_1`, producing the inconsistent interval
   `[3, 2)` on `modChildNode literalModIncompleteGamma (.atom 0)` and making
   `literalIncompleteTableau` unsuccessful (`¬ literalIncompleteTableau.IsSuccessful`). -/
theorem literalModIncomplete_counterexample :
    Satisfies literalModIncompleteWTS 0 literalModIncompleteFormula ∧
      IsSatisfiable.{0, 0} literalModIncompleteFormula ∧
      tableauSatCheck literalModIncompleteFormula = true ∧
      (∀ ψ, ψ ∈ modMinimalTargets [.atom (0 : Fin 2), or (.atom 0) (.atom 1)] ↔ ψ = .atom 0) ∧
      (modChildNode literalModIncompleteGamma (.atom 0)).intervalL =
        ⟨.finite 3 true, .finite 2 false⟩ ∧
      ¬ (modChildNode literalModIncompleteGamma (.atom 0)).IsConsistent ∧
      ¬ literalIncompleteTableau.IsSuccessful := by
  have hsat0 : Satisfies literalModIncompleteWTS 0 literalModIncompleteFormula := by
    rw [literalModIncompleteFormula, satisfies_and, satisfies_and, satisfies_neg]
    refine ⟨?_, ?_, ?_⟩
    · rw [satisfies_L_iff]
      refine ⟨⟨3, 1, by simp [literalModIncompleteWTS], Or.inl ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨t, ht, (⟨-, rfl, rfl⟩ | ⟨-, rfl, -⟩)⟩
      · norm_num
      · rw [mem_truthSet_iff, satisfies_atom] at ht
        simp [literalModIncompleteWTS] at ht
    · rw [satisfies_L_iff]
      refine ⟨⟨1, 2, by simp [literalModIncompleteWTS], Or.inr ⟨rfl, rfl, rfl⟩⟩, ?_⟩
      rintro w ⟨_, _, (⟨-, -, rfl⟩ | ⟨-, -, rfl⟩)⟩ <;> norm_num
    · rw [satisfies_L_iff]
      rintro ⟨_, hall⟩
      have h1_mem : (1 : NNReal) ∈ literalModIncompleteWTS.theta 0
          (truthSet literalModIncompleteWTS (or (.atom 0) (.atom 1))) :=
        ⟨2, by simp [literalModIncompleteWTS], Or.inr ⟨rfl, rfl, rfl⟩⟩
      have h2_le_1 := hall 1 h1_mem
      norm_num at h2_le_1
  have hent_or : FormulaEntails (.atom (0 : Fin 2)) (or (.atom 0) (.atom 1)) :=
    fun _ _ _ ↦ satisfies_imp.mpr fun h ↦ satisfies_or.mpr (Or.inl h)
  have hnot_ent_or : ¬ FormulaEntails (or (.atom (0 : Fin 2)) (.atom 1)) (.atom 0) := by
    intro h
    have hv := satisfies_imp.mp (h PUnit (singleStateWTS {1}) PUnit.unit)
      (satisfies_or.mpr (Or.inr (by simp [singleStateWTS])))
    exact absurd hv (by simp [singleStateWTS])
  have hmin : ∀ ψ, ψ ∈ modMinimalTargets [.atom (0 : Fin 2), or (.atom 0) (.atom 1)] ↔
      ψ = .atom 0 := by
    have hd1 : dedupModalEquiv [or (.atom (0 : Fin 2)) (.atom 1)] =
        [or (.atom 0) (.atom 1)] := by
      rw [dedupModalEquiv_cons_of_forall]
      · simp
      · simp
    have hd0 : dedupModalEquiv [.atom (0 : Fin 2), or (.atom 0) (.atom 1)] =
        [.atom 0, or (.atom 0) (.atom 1)] := by
      rw [dedupModalEquiv_cons_of_forall]
      · rw [hd1]
      · rw [hd1]
        intro χ hχ heq
        simp only [List.mem_singleton] at hχ
        subst hχ
        exact hnot_ent_or (formulaEquiv_iff _ _ |>.mp heq).2
    intro ψ
    rw [modMinimalTargets_def, hd0, mem_strictMinima_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro ⟨rfl | rfl, hmin'⟩
      · rfl
      · exact absurd (hmin' (.atom 0) (Or.inl rfl) hent_or) hnot_ent_or
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rintro χ (rfl | rfl) hent
      · exact formulaEntails_refl _
      · exact absurd hent hnot_ent_or
  have hIL : (modChildNode literalModIncompleteGamma (.atom 0)).intervalL =
      ⟨.finite 3 true, .finite 2 false⟩ := by
    have hLp : modalLPos literalModIncompleteGamma (.atom 0) = {1, 3} := by
      ext r
      rw [mem_modalLPos_iff]
      simp only [literalModIncompleteGamma, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        or_false, L.injEq]
      constructor
      · rintro ⟨_, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩), _⟩
        · exact Or.inr rfl
        · exact Or.inl rfl
      · rintro (rfl | rfl)
        · exact ⟨or (.atom 0) (.atom 1), Or.inr ⟨rfl, rfl⟩, hent_or⟩
        · exact ⟨.atom 0, Or.inl ⟨rfl, rfl⟩, formulaEntails_refl _⟩
    have hLn : modalLNeg literalModIncompleteGamma (.atom 0) = {2} := by
      ext r
      rw [mem_modalLNeg_iff]
      simp only [literalModIncompleteGamma, Finset.mem_insert, Finset.mem_singleton, reduceCtorEq,
        false_or, neg.injEq, L.injEq]
      exact ⟨fun ⟨_, ⟨hr, _⟩, _⟩ ↦ hr,
        fun hr ↦ ⟨or (.atom 0) (.atom 1), ⟨hr, rfl⟩, hent_or⟩⟩
    rw [modChildNode_intervalL, hLp, hLn, buildIntervalL_def]
    have hne1 : ({1, 3} : Finset NNRat).Nonempty := by simp
    have hne2 : ({2} : Finset NNRat).Nonempty := by simp
    rw [dite_eq_left_of_eq_true (eq_true hne1), dite_eq_left_of_eq_true (eq_true hne2),
      max'_pair (by norm_num : (1 : NNRat) ≤ 3), min'_singleton]
    norm_num
  have hncons : ¬ (modChildNode literalModIncompleteGamma (.atom 0)).IsConsistent := by
    rw [TableauNode.isConsistent_iff, hIL, BoundInterval.isConsistent_finite]
    rintro ⟨-, h32 | ⟨h32, -⟩, -⟩ <;> norm_num at h32
  have hnsuc : ¬ literalIncompleteTableau.IsSuccessful := by
    rintro ⟨W⟩
    cases W with
    | andRule W1 =>
      cases W1 with
      | andRule W2 =>
        cases W2 with
        | modRule _ ws =>
          have WC := ws ⟨0, by decide⟩
          cases WC with
          | leaf hc => exact hncons hc
  exact ⟨hsat0, ⟨Fin 3, literalModIncompleteWTS, 0, hsat0⟩,
    (tableauSatCheck_eq_true_iff.{0, 0} literalModIncompleteFormula).mpr
      ⟨Fin 3, literalModIncompleteWTS, 0, hsat0⟩,
    hmin, hIL, hncons, hnsuc⟩

end Section5DiscrepancyWitnesses

end WeightedModalFormula

end Papers.arxiv_1703_03346
