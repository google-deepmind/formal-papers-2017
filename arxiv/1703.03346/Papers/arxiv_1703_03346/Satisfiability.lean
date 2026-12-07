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

public import Papers.arxiv_1703_03346.TableauModel

/-!
# Tableau Equivalence (Lemma 5.6) and Tableau Soundness/Completeness (Lemma 5.7)

This module completes the core tableau metatheory of Section 5 of *Reasoning About Bounds in
Weighted Transition Systems* (Hansen, Larsen, Mardare, and Pedersen, `arXiv:1703.03346v6`). It
proves:

- `WeightedModalFormula.isSuccessful_iff_isNodeSatisfiable`: a valid tableau `T` is successful if
  and only if its root node `T.root` is satisfiable (`IsNodeSatisfiable`),
- `WeightedModalFormula.tableau_isSuccessful_iff_of_isTableauFor` (Lemma 5.6): any
  two tableaux `T₁, T₂` for the same formula `φ` agree on being successful,
- `WeightedModalFormula.buildTableau` and `WeightedModalFormula.buildTableau_isTableauFor`:
  constructive tableau construction for any formula `φ`,
- `WeightedModalFormula.isSatisfiable_iff_exists_successful_tableau` (Lemma 5.7): `φ` is
  satisfiable if and only if there exists a successful tableau for `φ`.

## Main declarations

- `WeightedTransitionSystem.reindex`, `WeightedModalFormula.satisfies_reindex`,
  `WeightedModalFormula.isSetSatisfiable_of_finite`: universe-independent transport of finite WTS
  models.
- `WeightedModalFormula.formulaSize`: syntactic formula size used for termination of Boolean
  tableau expansion.
- `WeightedModalFormula.IsNodeSatisfiable`: joint satisfiability and interval consistency and
  compatibility of a `TableauNode`.
- `WeightedModalFormula.isSuccessful_iff_isNodeSatisfiable`: exact characterization of successful
  valid tableaux.
- `WeightedModalFormula.tableau_isSuccessful_iff_of_isTableauFor`: invariance of tableau success
  across tableaux for `φ` (Lemma 5.6).
- `WeightedModalFormula.buildTableau`, `WeightedModalFormula.buildTableau_isTableauFor`,
  `WeightedModalFormula.isSatisfiable_iff_exists_successful_tableau`: canonical tableau construction
  and tableau soundness/completeness (Lemma 5.7).

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v6`) (Section 5):
  - Lemma 5.6: `tableau_isSuccessful_iff_of_isTableauFor`.
  - Lemma 5.7 (repaired): `isSatisfiable_iff_exists_successful_tableau`.

## Formalization notes

None (all Section 5 statement discrepancies are documented and witnessed in `TableauExamples.lean`).
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedTransitionSystem

/-- Transport a `WeightedTransitionSystem` along a state equivalence `e : S₁ ≃ S₂`. -/
def reindex {AP S₁ S₂ : Type*} (M : WeightedTransitionSystem AP S₁) (e : S₁ ≃ S₂) :
    WeightedTransitionSystem AP S₂ where
  nonempty := ⟨e M.nonempty.some⟩
  trans s r t := M.trans (e.symm s) r (e.symm t)
  label s := M.label (e.symm s)

@[simp, grind =] lemma reindex_theta {AP S₁ S₂ : Type*} (M : WeightedTransitionSystem AP S₁)
    (e : S₁ ≃ S₂) (s : S₂) (T : Set S₂) :
    (M.reindex e).theta s T = M.theta (e.symm s) (e ⁻¹' T) := by
  ext r
  simp only [mem_theta_iff, Set.mem_preimage]
  constructor
  · rintro ⟨t, ht, htr⟩
    exact ⟨e.symm t, by simpa using ht, htr⟩
  · rintro ⟨u, hu, htr⟩
    exact ⟨e u, hu, by simpa [reindex] using htr⟩

end WeightedTransitionSystem

namespace WeightedModalFormula

section ReindexAndSize

/-- Satisfaction is invariant under `WeightedTransitionSystem.reindex`. -/
@[simp, grind =] lemma satisfies_reindex {AP S₁ S₂ : Type*}
    (M : WeightedTransitionSystem AP S₁) (e : S₁ ≃ S₂) (s : S₂)
    (φ : WeightedModalFormula AP) :
    Satisfies (M.reindex e) s φ ↔ Satisfies M (e.symm s) φ := by
  induction φ generalizing s with
  | atom p => rfl
  | neg ψ ih => simp [ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | L r ψ ih =>
    have hpre : e ⁻¹' truthSet (M.reindex e) ψ = truthSet M ψ := by
      ext u
      simp [ih]
    rw [satisfies_L_iff, satisfies_L_iff, M.reindex_theta, hpre]
  | M r ψ ih =>
    have hpre : e ⁻¹' truthSet (M.reindex e) ψ = truthSet M ψ := by
      ext u
      simp [ih]
    rw [satisfies_M_iff, satisfies_M_iff, M.reindex_theta, hpre]

/-- Any set of formulae satisfied in a finite WTS over `Type w` is satisfiable in any universe
`Type u`. -/
theorem isSetSatisfiable_of_finite.{u, v, w} {AP : Type v} {S₁ : Type w} [Finite S₁]
    (M : WeightedTransitionSystem AP S₁) (s : S₁) {Φ : Set (WeightedModalFormula AP)}
    (hsat : ∀ φ ∈ Φ, Satisfies M s φ) :
    IsSetSatisfiable.{u, v} Φ := by
  obtain ⟨n, ⟨e₀⟩⟩ := Finite.exists_equiv_fin S₁
  let e : S₁ ≃ ULift.{u} (Fin n) := e₀.trans Equiv.ulift.symm
  refine ⟨ULift.{u} (Fin n), M.reindex e, e s, fun φ hφ ↦ ?_⟩
  rw [satisfies_reindex]
  simpa [e] using hsat φ hφ

/-- Syntactic size of a formula, strictly decreasing under Boolean tableau rules `(∧)`, `(¬∧)`,
and `(¬¬)`. -/
@[expose] def formulaSize {AP : Type*} : WeightedModalFormula AP → ℕ
  | .atom _ => 1
  | .neg φ => 1 + formulaSize φ
  | .and φ ψ => 1 + formulaSize φ + formulaSize ψ
  | .L _ φ => 1 + formulaSize φ
  | .M _ φ => 1 + formulaSize φ

@[simp, grind =] lemma formulaSize_atom {AP : Type*} (p : AP) :
    formulaSize (.atom p) = 1 := rfl
@[simp, grind =] lemma formulaSize_neg {AP : Type*} (φ : WeightedModalFormula AP) :
    formulaSize (.neg φ) = 1 + formulaSize φ := rfl
@[simp, grind =] lemma formulaSize_and {AP : Type*} (φ ψ : WeightedModalFormula AP) :
    formulaSize (.and φ ψ) = 1 + formulaSize φ + formulaSize ψ := rfl
@[simp, grind =] lemma formulaSize_L {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    formulaSize (.L r φ) = 1 + formulaSize φ := rfl
@[simp, grind =] lemma formulaSize_M {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    formulaSize (.M r φ) = 1 + formulaSize φ := rfl

lemma formulaSize_pos {AP : Type*} (φ : WeightedModalFormula AP) : 0 < formulaSize φ := by
  cases φ <;> dsimp only [formulaSize] <;> omega

private lemma sum_insert_le {α : Type*} [DecidableEq α] (a : α) (s : Finset α) (f : α → ℕ) :
    ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [Finset.insert_eq_of_mem ha]
    exact Nat.le_add_left _ _
  · rw [Finset.sum_insert ha]

private lemma sum_erase_and_lt {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .and φ ψ ∈ Γ) :
    ∑ χ ∈ insert φ (insert ψ (Γ.erase (.and φ ψ))), formulaSize χ < ∑ χ ∈ Γ, formulaSize χ := by
  have h1 := sum_insert_le φ (insert ψ (Γ.erase (.and φ ψ))) formulaSize
  have h2 := sum_insert_le ψ (Γ.erase (.and φ ψ)) formulaSize
  have h3 := Finset.sum_erase_add Γ formulaSize hmem
  simp only [formulaSize_and] at h3
  omega

private lemma sum_erase_neg_and_left_lt {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .neg (.and φ ψ) ∈ Γ) :
    ∑ χ ∈ insert (.neg φ) (Γ.erase (.neg (.and φ ψ))), formulaSize χ <
      ∑ χ ∈ Γ, formulaSize χ := by
  have h1 := sum_insert_le (.neg φ) (Γ.erase (.neg (.and φ ψ))) formulaSize
  have h2 := Finset.sum_erase_add Γ formulaSize hmem
  have hpos : 0 < formulaSize ψ := formulaSize_pos ψ
  simp only [formulaSize_neg, formulaSize_and] at h1 h2
  omega

private lemma sum_erase_neg_and_right_lt {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .neg (.and φ ψ) ∈ Γ) :
    ∑ χ ∈ insert (.neg ψ) (Γ.erase (.neg (.and φ ψ))), formulaSize χ <
      ∑ χ ∈ Γ, formulaSize χ := by
  have h1 := sum_insert_le (.neg ψ) (Γ.erase (.neg (.and φ ψ))) formulaSize
  have h2 := Finset.sum_erase_add Γ formulaSize hmem
  have hpos : 0 < formulaSize φ := formulaSize_pos φ
  simp only [formulaSize_neg, formulaSize_and] at h1 h2
  omega

private lemma sum_erase_neg_neg_lt {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ : WeightedModalFormula AP}
    (hmem : .neg (.neg φ) ∈ Γ) :
    ∑ χ ∈ insert φ (Γ.erase (.neg (.neg φ))), formulaSize χ < ∑ χ ∈ Γ, formulaSize χ := by
  have h1 := sum_insert_le φ (Γ.erase (.neg (.neg φ))) formulaSize
  have h2 := Finset.sum_erase_add Γ formulaSize hmem
  simp only [formulaSize_neg] at h2
  omega

lemma sup_modalDepth_insert_and_le {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .and φ ψ ∈ Γ) :
    (insert φ (insert ψ (Γ.erase (.and φ ψ)))).sup modalDepth ≤ Γ.sup modalDepth := by
  refine Finset.sup_le fun χ hχ ↦ ?_
  have hle_and : modalDepth (.and φ ψ) ≤ Γ.sup modalDepth := Finset.le_sup hmem
  rw [Finset.mem_insert, Finset.mem_insert] at hχ
  rcases hχ with rfl | rfl | hχ'
  · exact le_trans (le_max_left _ _) hle_and
  · exact le_trans (le_max_right _ _) hle_and
  · exact Finset.le_sup (Finset.erase_subset _ _ hχ')

lemma sup_modalDepth_insert_neg_and_left_le {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .neg (.and φ ψ) ∈ Γ) :
    (insert (.neg φ) (Γ.erase (.neg (.and φ ψ)))).sup modalDepth ≤ Γ.sup modalDepth := by
  refine Finset.sup_le fun χ hχ ↦ ?_
  have hle_na : modalDepth (.neg (.and φ ψ)) ≤ Γ.sup modalDepth := Finset.le_sup hmem
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ'
  · exact le_trans (le_max_left _ _) hle_na
  · exact Finset.le_sup (Finset.erase_subset _ _ hχ')

lemma sup_modalDepth_insert_neg_and_right_le {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP}
    (hmem : .neg (.and φ ψ) ∈ Γ) :
    (insert (.neg ψ) (Γ.erase (.neg (.and φ ψ)))).sup modalDepth ≤ Γ.sup modalDepth := by
  refine Finset.sup_le fun χ hχ ↦ ?_
  have hle_na : modalDepth (.neg (.and φ ψ)) ≤ Γ.sup modalDepth := Finset.le_sup hmem
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ'
  · exact le_trans (le_max_right _ _) hle_na
  · exact Finset.le_sup (Finset.erase_subset _ _ hχ')

lemma sup_modalDepth_insert_neg_neg_le {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ : WeightedModalFormula AP}
    (hmem : .neg (.neg φ) ∈ Γ) :
    (insert φ (Γ.erase (.neg (.neg φ)))).sup modalDepth ≤ Γ.sup modalDepth := by
  refine Finset.sup_le fun χ hχ ↦ ?_
  have hle_nn : modalDepth (.neg (.neg φ)) ≤ Γ.sup modalDepth := Finset.le_sup hmem
  rw [Finset.mem_insert] at hχ
  rcases hχ with rfl | hχ'
  · exact hle_nn
  · exact Finset.le_sup (Finset.erase_subset _ _ hχ')

lemma modalDepth_pos_of_isPosOrNeg {AP : Type*} {φ : WeightedModalFormula AP}
    (h : IsPosModal φ ∨ IsNegModal φ) : 0 < modalDepth φ := by
  rcases h with hpos | hneg
  · rcases (isPosModal_iff φ).mp hpos with ⟨r, ψ, rfl⟩ | ⟨r, ψ, rfl⟩ <;> simp
  · rcases (isNegModal_iff φ).mp hneg with ⟨r, ψ, rfl⟩ | ⟨r, ψ, rfl⟩ <;> simp

lemma sup_modalDepth_minterm_lt {AP : Type*} [DecidableEq AP]
    {Γ A : Finset (WeightedModalFormula AP)} (hA : A ⊆ allModalTargets Γ)
    {d : ℕ} (hd : Γ.sup modalDepth ≤ d + 1) :
    (mintermFormulas Γ A).sup modalDepth ≤ d := by
  refine Finset.sup_le fun ψ hψ ↦ ?_
  rw [mem_mintermFormulas_iff] at hψ
  have hall_bound : ∀ θ ∈ allModalTargets Γ, modalDepth θ ≤ d := by
    intro θ hθ
    rw [mem_allModalTargets_iff, mem_posModalTargets_iff, mem_negModalTargets_iff] at hθ
    rcases hθ with ⟨r, hL | hM⟩ | ⟨r, hnL | hnM⟩
    · have hle := Finset.le_sup (f := modalDepth) hL
      rw [modalDepth_L] at hle; omega
    · have hle := Finset.le_sup (f := modalDepth) hM
      rw [modalDepth_M] at hle; omega
    · have hle := Finset.le_sup (f := modalDepth) hnL
      rw [modalDepth_neg, modalDepth_L] at hle; omega
    · have hle := Finset.le_sup (f := modalDepth) hnM
      rw [modalDepth_neg, modalDepth_M] at hle; omega
  rcases hψ with hψA | ⟨θ, hθ, -, rfl⟩
  · exact hall_bound ψ (hA hψA)
  · rw [modalDepth_neg]
    exact hall_bound θ hθ

end ReindexAndSize

/-! ### Node Satisfiability, Tableau Equivalence (Lemma 5.6), and Completeness (Lemma 5.7) -/

section TableauCompleteness

/-- Joint satisfiability and interval consistency/compatibility of a `TableauNode`. -/
def IsNodeSatisfiable.{u, v} {AP : Type v} (m : TableauNode AP) : Prop :=
  IsSetSatisfiable.{u, v} (↑m.formulas : Set (WeightedModalFormula AP)) ∧
  m.intervalL.IsConsistent ∧
  m.intervalM.IsConsistent ∧
  TableauNode.BoundsCompatible m.intervalL m.intervalM

lemma isNodeSatisfiable_iff.{u, v} {AP : Type v} (m : TableauNode AP) :
    IsNodeSatisfiable.{u, v} m ↔
      IsSetSatisfiable.{u, v} (↑m.formulas : Set (WeightedModalFormula AP)) ∧
      m.intervalL.IsConsistent ∧
      m.intervalM.IsConsistent ∧
      TableauNode.BoundsCompatible m.intervalL m.intervalM :=
  Iff.rfl

/-- Every witness subtree of a valid tableau forces `T.root` to be satisfiable in any universe. -/
theorem isNodeSatisfiable_of_witness.{u, v} {AP : Type v} [DecidableEq AP]
    {b : Bool} {T : Tableau AP} (hval : T.IsValidTableauAux b) (W : TableauWitness T) :
    IsNodeSatisfiable.{u, v} T.root := by
  have hsat := satisfies_tableauWTS hval W
  have hint := root_intervals_consistent hval W
  exact ⟨isSetSatisfiable_of_finite (tableauWTS W) (WitnessState.rootState W) hsat, hint⟩

lemma isConsistent_of_isNodeSatisfiable.{u, v} {AP : Type v} {m : TableauNode AP}
    (hm : IsNodeSatisfiable.{u, v} m) : m.IsConsistent := by
  rw [TableauNode.isConsistent_iff]
  refine ⟨fun p ⟨hp, hnp⟩ ↦ ?_, hm.2⟩
  obtain ⟨S, M, s, hsat⟩ := hm.1
  have h1 := hsat (.atom p) hp
  have h2 := hsat (.neg (.atom p)) hnp
  rw [satisfies_neg] at h2
  exact h2 h1

lemma isNodeSatisfiable_andRule_iff.{u, v} {AP : Type v} [DecidableEq AP]
    {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {c : TableauNode AP}
    (hmem : .and φ ψ ∈ m.formulas)
    (hc : c = ⟨insert φ (insert ψ (m.formulas.erase (.and φ ψ))), m.intervalL, m.intervalM⟩) :
    IsNodeSatisfiable.{u, v} m ↔ IsNodeSatisfiable.{u, v} c := by
  subst hc
  simp only [isNodeSatisfiable_iff]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, M, s, hsat⟩
    refine ⟨S, M, s, fun χ hχ ↦ ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hχ
    have hand := hsat (.and φ ψ) hmem
    rw [satisfies_and] at hand
    rcases hχ with rfl | rfl | ⟨-, hχm⟩
    · exact hand.1
    · exact hand.2
    · exact hsat χ hχm
  · rintro ⟨S, M, s, hsat⟩
    refine ⟨S, M, s, fun χ hχ ↦ ?_⟩
    by_cases heq : χ = .and φ ψ
    · subst heq
      rw [satisfies_and]
      exact ⟨hsat φ (by simp), hsat ψ (by simp)⟩
    · exact hsat χ (by simp [heq, hχ])

lemma isNodeSatisfiable_negAndRule_iff.{u, v} {AP : Type v} [DecidableEq AP]
    {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {l r : TableauNode AP}
    (hmem : .neg (.and φ ψ) ∈ m.formulas)
    (hl : l = ⟨insert (.neg φ) (m.formulas.erase (.neg (.and φ ψ))), m.intervalL, m.intervalM⟩)
    (hr : r = ⟨insert (.neg ψ) (m.formulas.erase (.neg (.and φ ψ))), m.intervalL, m.intervalM⟩) :
    IsNodeSatisfiable.{u, v} m ↔ IsNodeSatisfiable.{u, v} l ∨ IsNodeSatisfiable.{u, v} r := by
  subst hl hr
  simp only [isNodeSatisfiable_iff]
  constructor
  · rintro ⟨⟨S, M, s, hsat⟩, hint⟩
    have hna := hsat (.neg (.and φ ψ)) hmem
    rw [satisfies_neg, satisfies_and, not_and_or] at hna
    rcases hna with hnφ | hnψ
    · refine Or.inl ⟨⟨S, M, s, fun χ hχ ↦ ?_⟩, hint⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hχ
      rcases hχ with rfl | ⟨-, hχm⟩
      · exact hnφ
      · exact hsat χ hχm
    · refine Or.inr ⟨⟨S, M, s, fun χ hχ ↦ ?_⟩, hint⟩
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hχ
      rcases hχ with rfl | ⟨-, hχm⟩
      · exact hnψ
      · exact hsat χ hχm
  · rintro (⟨⟨S, M, s, hsat⟩, hint⟩ | ⟨⟨S, M, s, hsat⟩, hint⟩)
    · refine ⟨⟨S, M, s, fun χ hχ ↦ ?_⟩, hint⟩
      by_cases heq : χ = .neg (.and φ ψ)
      · subst heq
        rw [satisfies_neg, satisfies_and]
        have hnφ := hsat (.neg φ) (by simp)
        rw [satisfies_neg] at hnφ
        exact fun h ↦ hnφ h.1
      · exact hsat χ (by simp [heq, hχ])
    · refine ⟨⟨S, M, s, fun χ hχ ↦ ?_⟩, hint⟩
      by_cases heq : χ = .neg (.and φ ψ)
      · subst heq
        rw [satisfies_neg, satisfies_and]
        have hnψ := hsat (.neg ψ) (by simp)
        rw [satisfies_neg] at hnψ
        exact fun h ↦ hnψ h.2
      · exact hsat χ (by simp [heq, hχ])

lemma isNodeSatisfiable_negNegRule_iff.{u, v} {AP : Type v} [DecidableEq AP]
    {m : TableauNode AP} {φ : WeightedModalFormula AP} {c : TableauNode AP}
    (hmem : .neg (.neg φ) ∈ m.formulas)
    (hc : c = ⟨insert φ (m.formulas.erase (.neg (.neg φ))), m.intervalL, m.intervalM⟩) :
    IsNodeSatisfiable.{u, v} m ↔ IsNodeSatisfiable.{u, v} c := by
  subst hc
  simp only [isNodeSatisfiable_iff]
  refine and_congr_left fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨S, M, s, hsat⟩
    refine ⟨S, M, s, fun χ hχ ↦ ?_⟩
    simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe, Finset.mem_erase] at hχ
    have hnn := hsat (.neg (.neg φ)) hmem
    rw [satisfies_neg, satisfies_neg, not_not] at hnn
    rcases hχ with rfl | ⟨-, hχm⟩
    · exact hnn
    · exact hsat χ hχm
  · rintro ⟨S, M, s, hsat⟩
    refine ⟨S, M, s, fun χ hχ ↦ ?_⟩
    by_cases heq : χ = .neg (.neg φ)
    · subst heq
      rw [satisfies_neg, satisfies_neg, not_not]
      exact hsat φ (by simp)
    · exact hsat χ (by simp [heq, hχ])

private noncomputable def modelTargetSet.{u, v} {AP : Type v} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) {State : Type u}
    (M : WeightedTransitionSystem AP State) (t : State) : Finset (WeightedModalFormula AP) :=
  by
    classical
    exact (allModalTargets Γ).filter fun θ ↦ Satisfies M t θ

private noncomputable def modelModalChild.{u, v} {AP : Type v} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) {State : Type u}
    (M : WeightedTransitionSystem AP State) (s : State)
    (A : Finset (WeightedModalFormula AP)) : ModalChild AP :=
  by
    classical
    let negLPairs : Finset (NNRat × WeightedModalFormula AP) :=
      Γ.biUnion fun χ ↦ match χ with | .neg (.L r φ') => {(r, φ')} | _ => ∅
    let negMPairs : Finset (NNRat × WeightedModalFormula AP) :=
      Γ.biUnion fun χ ↦ match χ with | .neg (.M r φ') => {(r, φ')} | _ => ∅
    exact ⟨A,
      negLPairs.filter fun p ↦
        p.2 ∈ A ∧ ∃ w : NNReal, ∃ t : State,
          M.trans s w t ∧ modelTargetSet Γ M t = A ∧ w < (p.1 : NNReal),
      negMPairs.filter fun p ↦
        p.2 ∈ A ∧ ∃ w : NNReal, ∃ t : State,
          M.trans s w t ∧ modelTargetSet Γ M t = A ∧ (p.1 : NNReal) < w⟩

private noncomputable def realizedModalCoverSet.{u, v} {AP : Type v} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) {State : Type u}
    (M : WeightedTransitionSystem AP State) (s : State) : Finset (ModalChild AP) :=
  by
    classical
    exact ((allModalTargets Γ).powerset.filter fun A ↦
      ∃ w : NNReal, ∃ t : State, M.trans s w t ∧ modelTargetSet Γ M t = A).image
      (modelModalChild Γ M s)

private lemma mem_modelModalChild_witnessL_iff.{u, v} {AP : Type v} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {State : Type u}
    {M : WeightedTransitionSystem AP State} {s : State}
    {A : Finset (WeightedModalFormula AP)} {r : NNRat} {φ' : WeightedModalFormula AP} :
    (r, φ') ∈ (modelModalChild Γ M s A).witnessL ↔
      .neg (.L r φ') ∈ Γ ∧ φ' ∈ A ∧
        ∃ w : NNReal, ∃ t : State,
          M.trans s w t ∧ modelTargetSet Γ M t = A ∧ w < (r : NNReal) := by
  classical
  simp only [modelModalChild, Finset.mem_filter, Finset.mem_biUnion]
  refine and_congr_left' ⟨?_, fun h ↦ ⟨.neg (.L r φ'), h, Finset.mem_singleton_self _⟩⟩
  rintro ⟨χ, hχ, hp⟩
  cases χ with
  | neg θ =>
    cases θ with
    | L q ψ =>
      simp only [Finset.mem_singleton] at hp
      rcases hp with ⟨rfl, rfl⟩; exact hχ
    | _ => simp at hp
  | _ => simp at hp

private lemma mem_modelModalChild_witnessM_iff.{u, v} {AP : Type v} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {State : Type u}
    {M : WeightedTransitionSystem AP State} {s : State}
    {A : Finset (WeightedModalFormula AP)} {r : NNRat} {φ' : WeightedModalFormula AP} :
    (r, φ') ∈ (modelModalChild Γ M s A).witnessM ↔
      .neg (.M r φ') ∈ Γ ∧ φ' ∈ A ∧
        ∃ w : NNReal, ∃ t : State,
          M.trans s w t ∧ modelTargetSet Γ M t = A ∧ (r : NNReal) < w := by
  classical
  simp only [modelModalChild, Finset.mem_filter, Finset.mem_biUnion]
  refine and_congr_left' ⟨?_, fun h ↦ ⟨.neg (.M r φ'), h, Finset.mem_singleton_self _⟩⟩
  rintro ⟨χ, hχ, hp⟩
  cases χ with
  | neg θ =>
    cases θ with
    | M q ψ =>
      simp only [Finset.mem_singleton] at hp
      rcases hp with ⟨rfl, rfl⟩; exact hχ
    | _ => simp at hp
  | _ => simp at hp

@[simp] private lemma modelModalChild_targets.{u, v} {AP : Type v} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) {State : Type u}
    (M : WeightedTransitionSystem AP State) (s : State)
    (A : Finset (WeightedModalFormula AP)) :
    (modelModalChild Γ M s A).targets = A := rfl

private lemma isValidModalCoverSet_realized.{u, v} {AP : Type v} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {State : Type u}
    {M : WeightedTransitionSystem AP State} {s : State}
    (hsat : ∀ ψ ∈ (Γ : Set (WeightedModalFormula AP)), Satisfies M s ψ) :
    IsValidModalCoverSet Γ (realizedModalCoverSet Γ M s) := by
  classical
  have hA_sub : ∀ t, modelTargetSet Γ M t ⊆ allModalTargets Γ :=
    fun _ ↦ by simp only [modelTargetSet]; exact Finset.filter_subset _ _
  have hmem_real : ∀ {w t}, M.trans s w t →
      modelModalChild Γ M s (modelTargetSet Γ M t) ∈ realizedModalCoverSet Γ M s := by
    intro w t htr
    simp only [realizedModalCoverSet]
    refine Finset.mem_image_of_mem _ ?_
    rw [Finset.mem_filter, Finset.mem_powerset]
    exact ⟨hA_sub t, w, t, htr, rfl⟩
  rw [isValidModalCoverSet_iff]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro c hc
    simp only [realizedModalCoverSet, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powerset] at hc
    obtain ⟨A, ⟨hA, -⟩, rfl⟩ := hc
    rw [isValidModalChild_iff]
    refine ⟨hA, fun ⟨r, φ'⟩ hp ↦ ?_, fun ⟨r, φ'⟩ hp ↦ ?_⟩
    · have h := mem_modelModalChild_witnessL_iff.mp hp; exact ⟨h.1, h.2.1⟩
    · have h := mem_modelModalChild_witnessM_iff.mp hp; exact ⟨h.1, h.2.1⟩
  · intro φ hφ_pos
    obtain ⟨r, hL | hM⟩ := mem_posModalTargets_iff.mp hφ_pos
    · obtain ⟨⟨w, t, ht_sat, htr⟩, -⟩ := satisfies_L_iff.mp (hsat (.L r φ) hL)
      refine ⟨_, hmem_real htr, ?_⟩
      simp only [modelModalChild_targets, modelTargetSet, Finset.mem_filter,
        mem_allModalTargets_iff, mem_posModalTargets_iff]
      exact ⟨Or.inl ⟨r, Or.inl hL⟩, ht_sat⟩
    · obtain ⟨⟨w, t, ht_sat, htr⟩, -⟩ := satisfies_M_iff.mp (hsat (.M r φ) hM)
      refine ⟨_, hmem_real htr, ?_⟩
      simp only [modelModalChild_targets, modelTargetSet, Finset.mem_filter,
        mem_allModalTargets_iff, mem_negModalTargets_iff, mem_posModalTargets_iff]
      exact ⟨Or.inl ⟨r, Or.inr hM⟩, ht_sat⟩
  · rintro r φ' hnegL ⟨c, hc_cov, hφ'_c⟩
    simp only [realizedModalCoverSet, Finset.mem_image, Finset.mem_filter] at hc_cov
    obtain ⟨A, ⟨-, w₀, t₀, htr₀, hA_eq⟩, rfl⟩ := hc_cov
    have ht₀_sat : Satisfies M t₀ φ' := by
      have hm : φ' ∈ modelTargetSet Γ M t₀ := hA_eq ▸ hφ'_c
      simp only [modelTargetSet, Finset.mem_filter] at hm; exact hm.2
    have hnsat := hsat (.neg (.L r φ')) hnegL
    rw [satisfies_neg, satisfies_L_iff] at hnsat; push Not at hnsat
    obtain ⟨w₁, ⟨t₁, ht₁_sat, htr₁⟩, hw₁_lt⟩ := hnsat ⟨w₀, t₀, ht₀_sat, htr₀⟩
    refine ⟨_, hmem_real htr₁, mem_modelModalChild_witnessL_iff.mpr ⟨hnegL, ?_, w₁, t₁,
      htr₁, rfl, hw₁_lt⟩⟩
    simp only [modelTargetSet, Finset.mem_filter, mem_allModalTargets_iff, mem_negModalTargets_iff]
    exact ⟨Or.inr ⟨r, Or.inl hnegL⟩, ht₁_sat⟩
  · rintro r φ' hnegM ⟨c, hc_cov, hφ'_c⟩
    simp only [realizedModalCoverSet, Finset.mem_image, Finset.mem_filter] at hc_cov
    obtain ⟨A, ⟨-, w₀, t₀, htr₀, hA_eq⟩, rfl⟩ := hc_cov
    have ht₀_sat : Satisfies M t₀ φ' := by
      have hm : φ' ∈ modelTargetSet Γ M t₀ := hA_eq ▸ hφ'_c
      simp only [modelTargetSet, Finset.mem_filter] at hm; exact hm.2
    have hnsat := hsat (.neg (.M r φ')) hnegM
    rw [satisfies_neg, satisfies_M_iff] at hnsat; push Not at hnsat
    obtain ⟨w₁, ⟨t₁, ht₁_sat, htr₁⟩, hw₁_gt⟩ := hnsat ⟨w₀, t₀, ht₀_sat, htr₀⟩
    refine ⟨_, hmem_real htr₁, mem_modelModalChild_witnessM_iff.mpr ⟨hnegM, ?_, w₁, t₁,
      htr₁, rfl, hw₁_gt⟩⟩
    simp only [modelTargetSet, Finset.mem_filter, mem_allModalTargets_iff, mem_negModalTargets_iff]
    exact ⟨Or.inr ⟨r, Or.inr hnegM⟩, ht₁_sat⟩

private lemma isNodeSatisfiable_modalChild_realized.{u, v} {AP : Type v} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {State : Type u}
    {M : WeightedTransitionSystem AP State} {s : State}
    (hsat : ∀ ψ ∈ (Γ : Set (WeightedModalFormula AP)), Satisfies M s ψ)
    {c : ModalChild AP} (hc : c ∈ realizedModalCoverSet Γ M s) :
    IsNodeSatisfiable.{u, v} (modalChildNode Γ c) := by
  classical
  simp only [realizedModalCoverSet, Finset.mem_image, Finset.mem_filter] at hc
  obtain ⟨A, ⟨-, w₀, t₀, htr₀, hA_eq⟩, rfl⟩ := hc
  have hmem_target : ∀ {ψ t}, modelTargetSet Γ M t = A → ψ ∈ A → Satisfies M t ψ := by
    intro ψ t heq hψA
    have hm : ψ ∈ modelTargetSet Γ M t := heq ▸ hψA
    simp only [modelTargetSet, Finset.mem_filter] at hm; exact hm.2
  rw [isNodeSatisfiable_iff, modalChildNode_formulas, modalChildNode_intervalL,
    modalChildNode_intervalM, modelModalChild_targets]
  refine ⟨⟨State, M, t₀, fun ψ hψ ↦ ?_⟩, ?_, ?_, ?_⟩
  · rw [Finset.mem_coe, mem_mintermFormulas_iff] at hψ
    rcases hψ with hA | ⟨θ, hθ_all, hnA, rfl⟩
    · exact hmem_target hA_eq hA
    · rw [satisfies_neg]; intro hsat_θ; apply hnA
      rw [← hA_eq]; simp only [modelTargetSet, Finset.mem_filter]; exact ⟨hθ_all, hsat_θ⟩
  · rw [isConsistent_buildIntervalL_iff]
    intro b hb
    obtain ⟨φ', hmem_w⟩ := mem_modalChildLNeg_iff.mp hb
    obtain ⟨-, _, w₁, t₁, htr₁, hA₁, hw₁_lt⟩ := mem_modelModalChild_witnessL_iff.mp hmem_w
    rw [lowerVal_buildIntervalL_eq]
    split_ifs with hLpos
    · obtain ⟨ψ, hψA, hLψ⟩ := mem_subsetLPos_iff.mp (Finset.max'_mem _ hLpos)
      have hL_sat := satisfies_L_iff.mp (hsat _ hLψ)
      exact lt_of_le_of_lt (hL_sat.2 w₁ ⟨t₁, hmem_target hA₁ hψA, htr₁⟩) hw₁_lt
    · exact lt_of_le_of_lt zero_le hw₁_lt
  · rw [isConsistent_buildIntervalM_iff]
    intro a ha b hb
    obtain ⟨φ', hmem_w⟩ := mem_modalChildMNeg_iff.mp ha
    obtain ⟨-, -, w₂, t₂, htr₂, hA₂, ha_lt_w₂⟩ := mem_modelModalChild_witnessM_iff.mp hmem_w
    obtain ⟨ψ, hψA, hMψ⟩ := mem_subsetMPos_iff.mp hb
    have hM_sat := satisfies_M_iff.mp (hsat _ hMψ)
    exact lt_of_lt_of_le ha_lt_w₂ (hM_sat.2 w₂ ⟨t₂, hmem_target hA₂ hψA, htr₂⟩)
  · rw [boundsCompatible_buildInterval_iff]
    intro b hb
    obtain ⟨ψ, hψA, hMψ⟩ := mem_subsetMPos_iff.mp hb
    have hw₀_le_b := (satisfies_M_iff.mp (hsat _ hMψ)).2 w₀ ⟨t₀, hmem_target hA_eq hψA, htr₀⟩
    rw [lowerVal_buildIntervalL_eq]
    split_ifs with hLpos
    · obtain ⟨χ, hχA, hLχ⟩ := mem_subsetLPos_iff.mp (Finset.max'_mem _ hLpos)
      have hmax_le_w₀ := (satisfies_L_iff.mp (hsat _ hLχ)).2 w₀ ⟨t₀, hmem_target hA_eq hχA, htr₀⟩
      exact hmax_le_w₀.trans hw₀_le_b
    · exact zero_le

lemma exists_validModalCoverSet_of_isNodeSatisfiable.{u, v} {AP : Type v} [DecidableEq AP]
    {m : TableauNode AP} (hm : IsNodeSatisfiable.{u, v} m) :
    m.IsConsistent ∧
      ∃ S : Finset (ModalChild AP), IsValidModalCoverSet m.formulas S ∧
        ∀ c ∈ S, IsNodeSatisfiable.{u, v} (modalChildNode m.formulas c) := by
  refine ⟨isConsistent_of_isNodeSatisfiable hm, ?_⟩
  obtain ⟨State, M, s, hsat⟩ := hm.1
  exact ⟨realizedModalCoverSet m.formulas M s,
    isValidModalCoverSet_realized hsat,
    fun _ hc ↦ isNodeSatisfiable_modalChild_realized hsat hc⟩

private lemma isSuccessful_of_isNodeSatisfiable_aux.{u, v} {AP : Type v} [DecidableEq AP]
    {b : Bool} {T : Tableau AP} (hval : T.IsValidTableauAux b) :
    (b = true → IsNodeSatisfiable.{u, v} T.root → T.IsSuccessful) ∧
    (∀ m cover children, T = .modRule m cover children →
      m.IsConsistent →
      (∀ i : Fin children.length, IsNodeSatisfiable.{u, v} children[i].root) →
      T.IsSuccessful) := by
  induction hval with
  | @leaf m hlit =>
    refine ⟨fun _ hm ↦ ⟨TableauWitness.leaf (isConsistent_of_isNodeSatisfiable hm)⟩,
      fun _ _ _ h _ _ ↦ by cases h⟩
  | @andRule m φ ψ child hmem hroot hchild ih =>
    refine ⟨fun _ hm ↦ ?_, fun _ _ _ h _ _ ↦ by cases h⟩
    have hm_c : IsNodeSatisfiable.{u, v} child.root :=
      (isNodeSatisfiable_andRule_iff hmem hroot).mp hm
    obtain ⟨wc⟩ := ih.1 rfl hm_c
    exact ⟨TableauWitness.andRule wc⟩
  | @negAndRule m φ ψ left right hmem hleft hright hvl hvr ihl ihr =>
    refine ⟨fun _ hm ↦ ?_, fun _ _ _ h _ _ ↦ by cases h⟩
    rcases (isNodeSatisfiable_negAndRule_iff hmem hleft hright).mp hm with hl | hr
    · obtain ⟨wl⟩ := ihl.1 rfl hl
      exact ⟨TableauWitness.negAndLeft wl⟩
    · obtain ⟨wr⟩ := ihr.1 rfl hr
      exact ⟨TableauWitness.negAndRight wr⟩
  | @negNegRule m φ child hmem hroot hchild ih =>
    refine ⟨fun _ hm ↦ ?_, fun _ _ _ h _ _ ↦ by cases h⟩
    have hm_c : IsNodeSatisfiable.{u, v} child.root :=
      (isNodeSatisfiable_negNegRule_iff hmem hroot).mp hm
    obtain ⟨wc⟩ := ih.1 rfl hm_c
    exact ⟨TableauWitness.negNegRule wc⟩
  | @modChoice m branches hsat hhas hcomplete hroots hvalid ih =>
    refine ⟨fun _ hm ↦ ?_, fun _ _ _ h _ _ ↦ by cases h⟩
    obtain ⟨hcons_m, S, hcov, hchild_sat⟩ := exists_validModalCoverSet_of_isNodeSatisfiable hm
    obtain ⟨T', hT'_mem, cover, children, hcov_eq, hT'_eq⟩ := hcomplete S hcov
    have hih := (ih T' hT'_mem).2
    subst hT'_eq
    have hsat_children : ∀ i : Fin children.length,
        IsNodeSatisfiable.{u, v} children[i].root := by
      intro i
      cases hvalid _ hT'_mem with
      | modRule _ _ hlen hroots_c _ =>
        rw [hroots_c i]
        have hmem_cov : cover[i.1]'(by rw [hlen]; exact i.2) ∈ S := by
          rw [← hcov_eq, List.mem_toFinset]
          exact List.getElem_mem _
        exact hchild_sat _ hmem_cov
    obtain ⟨w'⟩ := hih m cover children rfl hcons_m hsat_children
    exact ⟨TableauWitness.modChoice hT'_mem w'⟩
  | @modRule m cover children hsat hcover hlen hroots hvalid ih =>
    refine ⟨fun h ↦ Bool.noConfusion h, fun m' cover' children' heq hcons hsat_c ↦ ?_⟩
    cases heq
    have hws : ∀ i : Fin children.length, Nonempty (TableauWitness children[i]) :=
      fun i ↦ (ih i).1 rfl (hsat_c i)
    exact ⟨TableauWitness.modRule hcons fun i ↦ Classical.choice (hws i)⟩

/-- Main characterization of successful tableaux: a valid tableau `T` is successful if and only if
its root node `T.root` is satisfiable. -/
theorem isSuccessful_iff_isNodeSatisfiable.{u, v} {AP : Type v} [DecidableEq AP]
    {T : Tableau AP} (hval : T.IsValidTableau) :
    T.IsSuccessful ↔ IsNodeSatisfiable.{u, v} T.root :=
  ⟨fun ⟨W⟩ ↦ isNodeSatisfiable_of_witness hval W,
    fun hm ↦ (isSuccessful_of_isNodeSatisfiable_aux hval).1 rfl hm⟩

/-- Equivalence of success across tableaux: if `T₁` and `T₂` are valid tableaux for the same
formula `φ`, then `T₁` is successful if and only if `T₂` is successful. -/
theorem tableau_isSuccessful_iff_of_isTableauFor {AP : Type*} [DecidableEq AP]
    {φ : WeightedModalFormula AP} {T₁ T₂ : Tableau AP}
    (h₁ : T₁.IsTableauFor φ) (h₂ : T₂.IsTableauFor φ) :
    T₁.IsSuccessful ↔ T₂.IsSuccessful := by
  rw [isSuccessful_iff_isNodeSatisfiable.{0} h₁.2,
    isSuccessful_iff_isNodeSatisfiable.{0} h₂.2, h₁.1, h₂.1]

private noncomputable def negLPairsFinset {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (A : Finset (WeightedModalFormula AP)) :
    Finset (NNRat × WeightedModalFormula AP) :=
  Γ.biUnion fun χ ↦
    match χ with
    | .neg (.L r φ') => if φ' ∈ A then {(r, φ')} else ∅
    | _ => ∅

private noncomputable def negMPairsFinset {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (A : Finset (WeightedModalFormula AP)) :
    Finset (NNRat × WeightedModalFormula AP) :=
  Γ.biUnion fun χ ↦
    match χ with
    | .neg (.M r φ') => if φ' ∈ A then {(r, φ')} else ∅
    | _ => ∅

private lemma mem_negLPairsFinset_iff {AP : Type*} [DecidableEq AP]
    {Γ A : Finset (WeightedModalFormula AP)} {p : NNRat × WeightedModalFormula AP} :
    p ∈ negLPairsFinset Γ A ↔ .neg (.L p.1 p.2) ∈ Γ ∧ p.2 ∈ A := by
  simp only [negLPairsFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hp⟩
    cases χ with
    | neg θ =>
      cases θ with
      | L r φ' =>
        dsimp only at hp
        split_ifs at hp with hA
        · simp only [Finset.mem_singleton] at hp
          rcases hp with ⟨rfl⟩
          exact ⟨hχ, hA⟩
        · simp at hp
      | _ => simp at hp
    | _ => simp at hp
  · rintro ⟨hχ, hA⟩
    exact ⟨.neg (.L p.1 p.2), hχ, by simp [hA]⟩

private lemma mem_negMPairsFinset_iff {AP : Type*} [DecidableEq AP]
    {Γ A : Finset (WeightedModalFormula AP)} {p : NNRat × WeightedModalFormula AP} :
    p ∈ negMPairsFinset Γ A ↔ .neg (.M p.1 p.2) ∈ Γ ∧ p.2 ∈ A := by
  simp only [negMPairsFinset, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hp⟩
    cases χ with
    | neg θ =>
      cases θ with
      | M r φ' =>
        dsimp only at hp
        split_ifs at hp with hA
        · simp only [Finset.mem_singleton] at hp
          rcases hp with ⟨rfl⟩
          exact ⟨hχ, hA⟩
        · simp at hp
      | _ => simp at hp
    | _ => simp at hp
  · rintro ⟨hχ, hA⟩
    exact ⟨.neg (.M p.1 p.2), hχ, by simp [hA]⟩

private noncomputable def allValidModalChildren {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) : Finset (ModalChild AP) :=
  (allModalTargets Γ).powerset.biUnion fun A ↦
    (negLPairsFinset Γ A).powerset.biUnion fun wL ↦
      (negMPairsFinset Γ A).powerset.image fun wM ↦ ⟨A, wL, wM⟩

private lemma mem_allValidModalChildren_iff {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {c : ModalChild AP} :
    c ∈ allValidModalChildren Γ ↔ IsValidModalChild Γ c := by
  simp only [allValidModalChildren, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powerset,
    isValidModalChild_iff]
  constructor
  · rintro ⟨A, hA, wL, hwL, wM, hwM, rfl⟩
    exact ⟨hA, fun p hp ↦ mem_negLPairsFinset_iff.mp (hwL hp),
      fun p hp ↦ mem_negMPairsFinset_iff.mp (hwM hp)⟩
  · rintro ⟨hA, hwL, hwM⟩
    refine ⟨c.targets, hA, c.witnessL, fun p hp ↦ mem_negLPairsFinset_iff.mpr (hwL p hp),
      c.witnessM, fun p hp ↦ mem_negMPairsFinset_iff.mpr (hwM p hp), ?_⟩
    cases c; rfl

private noncomputable def buildBoolTableau {AP : Type*} [DecidableEq AP]
    (d : ℕ) (step : (m : TableauNode AP) → IsBooleanSaturated m.formulas →
      m.formulas.sup modalDepth ≤ d → Tableau AP)
    (m : TableauNode AP) (hd : m.formulas.sup modalDepth ≤ d) : Tableau AP :=
  @dite _ (∃ p : WeightedModalFormula AP × WeightedModalFormula AP, .and p.1 p.2 ∈ m.formulas)
    (Classical.propDecidable _)
    (fun hAnd ↦
      let p := Classical.choose hAnd
      have hp : .and p.1 p.2 ∈ m.formulas := Classical.choose_spec hAnd
      .andRule m p.1 p.2
        (buildBoolTableau d step
          ⟨insert p.1 (insert p.2 (m.formulas.erase (.and p.1 p.2))), m.intervalL, m.intervalM⟩
          ((sup_modalDepth_insert_and_le hp).trans hd)))
    (fun hAnd ↦
      @dite _ (∃ p : WeightedModalFormula AP × WeightedModalFormula AP,
          .neg (.and p.1 p.2) ∈ m.formulas)
        (Classical.propDecidable _)
        (fun hNegAnd ↦
          let p := Classical.choose hNegAnd
          have hp : .neg (.and p.1 p.2) ∈ m.formulas := Classical.choose_spec hNegAnd
          .negAndRule m p.1 p.2
            (buildBoolTableau d step
              ⟨insert (.neg p.1) (m.formulas.erase (.neg (.and p.1 p.2))),
                m.intervalL, m.intervalM⟩
              ((sup_modalDepth_insert_neg_and_left_le hp).trans hd))
            (buildBoolTableau d step
              ⟨insert (.neg p.2) (m.formulas.erase (.neg (.and p.1 p.2))),
                m.intervalL, m.intervalM⟩
              ((sup_modalDepth_insert_neg_and_right_le hp).trans hd)))
        (fun hNegAnd ↦
          @dite _ (∃ φ : WeightedModalFormula AP, .neg (.neg φ) ∈ m.formulas)
            (Classical.propDecidable _)
            (fun hNegNeg ↦
              let φ := Classical.choose hNegNeg
              have hφ : .neg (.neg φ) ∈ m.formulas := Classical.choose_spec hNegNeg
              .negNegRule m φ
                (buildBoolTableau d step
                  ⟨insert φ (m.formulas.erase (.neg (.neg φ))), m.intervalL, m.intervalM⟩
                  ((sup_modalDepth_insert_neg_neg_le hφ).trans hd)))
            (fun hNegNeg ↦
              have hsat : IsBooleanSaturated m.formulas := by
                intro χ hχ
                cases χ with
                | atom _ => exact Or.inl trivial
                | and φ ψ => exact (hAnd ⟨(φ, ψ), hχ⟩).elim
                | L _ _ | M _ _ => exact Or.inr (Or.inl trivial)
                | neg θ =>
                  cases θ with
                  | atom _ => exact Or.inl trivial
                  | neg φ => exact (hNegNeg ⟨φ, hχ⟩).elim
                  | and φ ψ => exact (hNegAnd ⟨(φ, ψ), hχ⟩).elim
                  | L _ _ | M _ _ => exact Or.inr (Or.inr trivial)
              step m hsat hd)))
termination_by ∑ χ ∈ m.formulas, formulaSize χ
decreasing_by
  · exact sum_erase_and_lt hp
  · exact sum_erase_neg_and_left_lt hp
  · exact sum_erase_neg_and_right_lt hp
  · exact sum_erase_neg_neg_lt hφ

private lemma buildBoolTableau_root_and_valid {AP : Type*} [DecidableEq AP]
    (d : ℕ) (step : (m : TableauNode AP) → IsBooleanSaturated m.formulas →
      m.formulas.sup modalDepth ≤ d → Tableau AP)
    (hstep_root : ∀ m hsat hd, (step m hsat hd).root = m)
    (hstep_valid : ∀ m hsat hd, (step m hsat hd).IsValidTableau)
    (m : TableauNode AP) (hd : m.formulas.sup modalDepth ≤ d) :
    (buildBoolTableau d step m hd).root = m ∧ (buildBoolTableau d step m hd).IsValidTableau := by
  have hwf : ∀ (n : ℕ) (m : TableauNode AP) (hd : m.formulas.sup modalDepth ≤ d),
      ∑ χ ∈ m.formulas, formulaSize χ = n →
      (buildBoolTableau d step m hd).root = m ∧
        (buildBoolTableau d step m hd).IsValidTableau := by
    intro n
    refine Nat.strong_induction_on n fun n ih m hd hn ↦ ?_
    rw [buildBoolTableau]
    split_ifs with hAnd hNegAnd hNegNeg
    · let p := Classical.choose hAnd
      have hp : .and p.1 p.2 ∈ m.formulas := Classical.choose_spec hAnd
      let childNode : TableauNode AP :=
        ⟨insert p.1 (insert p.2 (m.formulas.erase (.and p.1 p.2))), m.intervalL, m.intervalM⟩
      have hlt : ∑ χ ∈ childNode.formulas, formulaSize χ < n := hn ▸ sum_erase_and_lt hp
      obtain ⟨hcr, hcv⟩ := ih _ hlt childNode ((sup_modalDepth_insert_and_le hp).trans hd) rfl
      exact ⟨rfl, Tableau.IsValidTableauAux.andRule hp hcr hcv⟩
    · let p := Classical.choose hNegAnd
      have hp : .neg (.and p.1 p.2) ∈ m.formulas := Classical.choose_spec hNegAnd
      let leftNode : TableauNode AP :=
        ⟨insert (.neg p.1) (m.formulas.erase (.neg (.and p.1 p.2))), m.intervalL, m.intervalM⟩
      let rightNode : TableauNode AP :=
        ⟨insert (.neg p.2) (m.formulas.erase (.neg (.and p.1 p.2))), m.intervalL, m.intervalM⟩
      have hlt1 : ∑ χ ∈ leftNode.formulas, formulaSize χ < n :=
        hn ▸ sum_erase_neg_and_left_lt hp
      have hlt2 : ∑ χ ∈ rightNode.formulas, formulaSize χ < n :=
        hn ▸ sum_erase_neg_and_right_lt hp
      obtain ⟨hlr, hlv⟩ :=
        ih _ hlt1 leftNode ((sup_modalDepth_insert_neg_and_left_le hp).trans hd) rfl
      obtain ⟨hrr, hrv⟩ :=
        ih _ hlt2 rightNode ((sup_modalDepth_insert_neg_and_right_le hp).trans hd) rfl
      exact ⟨rfl, Tableau.IsValidTableauAux.negAndRule hp hlr hrr hlv hrv⟩
    · let φ := Classical.choose hNegNeg
      have hφ : .neg (.neg φ) ∈ m.formulas := Classical.choose_spec hNegNeg
      let childNode : TableauNode AP :=
        ⟨insert φ (m.formulas.erase (.neg (.neg φ))), m.intervalL, m.intervalM⟩
      have hlt : ∑ χ ∈ childNode.formulas, formulaSize χ < n := hn ▸ sum_erase_neg_neg_lt hφ
      obtain ⟨hcr, hcv⟩ := ih _ hlt childNode ((sup_modalDepth_insert_neg_neg_le hφ).trans hd) rfl
      exact ⟨rfl, Tableau.IsValidTableauAux.negNegRule hφ hcr hcv⟩
    · exact ⟨hstep_root m _ hd, hstep_valid m _ hd⟩
  exact hwf _ m hd rfl

private noncomputable def validCoversFinset {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) : Finset (Finset (ModalChild AP)) :=
  @Finset.filter _ (IsValidModalCoverSet Γ) (fun _ ↦ Classical.propDecidable _)
    (allValidModalChildren Γ).powerset

private lemma mem_validCoversFinset_iff {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {S : Finset (ModalChild AP)} :
    S ∈ validCoversFinset Γ ↔ S ⊆ allValidModalChildren Γ ∧ IsValidModalCoverSet Γ S := by
  simp only [validCoversFinset]
  exact (@Finset.mem_filter _ (IsValidModalCoverSet Γ) (fun _ ↦ Classical.propDecidable _)
    (allValidModalChildren Γ).powerset S).trans (and_congr_left' Finset.mem_powerset)

/-- Depth-bounded recursive tableau builder from any `TableauNode` of modal depth at most `d`. -/
noncomputable def buildTableauAux {AP : Type*} [DecidableEq AP] :
    (d : ℕ) → (m : TableauNode AP) → m.formulas.sup modalDepth ≤ d → Tableau AP
  | 0, m, hd =>
    buildBoolTableau 0 (fun m' _ _ ↦ .leaf m') m hd
  | d + 1, m, hd =>
    buildBoolTableau (d + 1)
      (fun m' _ hd' ↦
        @ite _ (∃ φ ∈ m'.formulas, IsPosModal φ ∨ IsNegModal φ) (Classical.propDecidable _)
          (let branches := (validCoversFinset m'.formulas).toList.attach.map fun ⟨S, hS⟩ ↦
            let cover := S.toList
            let children := cover.attach.map fun ⟨c, hc⟩ ↦
              have hc_all : c ∈ allValidModalChildren m'.formulas := by
                have hmem_f := mem_validCoversFinset_iff.mp (Finset.mem_toList.mp hS)
                exact hmem_f.1 (Finset.mem_toList.mp hc)
              have hA : c.targets ⊆ allModalTargets m'.formulas :=
                (mem_allValidModalChildren_iff.mp hc_all).1
              buildTableauAux d (modalChildNode m'.formulas c)
                (by rw [modalChildNode_formulas]; exact sup_modalDepth_minterm_lt hA hd')
            .modRule m' cover children
          .modChoice m' branches)
          (.leaf m'))
      m hd

lemma buildTableauAux_root_and_valid {AP : Type*} [DecidableEq AP] :
    ∀ (d : ℕ) (m : TableauNode AP) (hd : m.formulas.sup modalDepth ≤ d),
      (buildTableauAux d m hd).root = m ∧ (buildTableauAux d m hd).IsValidTableau
  | 0, m, hd => by
    rw [buildTableauAux]
    refine buildBoolTableau_root_and_valid 0 _ (fun _ _ _ ↦ rfl) (fun m' hsat hd' ↦ ?_) m hd
    refine Tableau.IsValidTableauAux.leaf fun φ hφ ↦ ?_
    rcases hsat φ hφ with hlit | hpos | hneg
    · exact hlit
    · exfalso
      have h0 : modalDepth φ ≤ 0 := (Finset.le_sup (f := modalDepth) hφ).trans hd'
      have hpos' := modalDepth_pos_of_isPosOrNeg (Or.inl hpos)
      omega
    · exfalso
      have h0 : modalDepth φ ≤ 0 := (Finset.le_sup (f := modalDepth) hφ).trans hd'
      have hneg' := modalDepth_pos_of_isPosOrNeg (Or.inr hneg)
      omega
  | d + 1, m, hd => by
    rw [buildTableauAux]
    refine buildBoolTableau_root_and_valid (d + 1) _
      (fun m' _ _ ↦ by split_ifs <;> rfl)
      (fun m' hsat hd' ↦ ?_) m hd
    dsimp only
    split_ifs with hhas
    · refine Tableau.IsValidTableauAux.modChoice hsat hhas ?_ ?_ ?_
      · intro S hS
        have hS_sub : S ⊆ allValidModalChildren m'.formulas := fun c hc ↦
          mem_allValidModalChildren_iff.mpr (hS.1 c hc)
        have hS_mem : S ∈ validCoversFinset m'.formulas :=
          mem_validCoversFinset_iff.mpr ⟨hS_sub, hS⟩
        let hS_list : S ∈ (validCoversFinset m'.formulas).toList :=
          Finset.mem_toList.mpr hS_mem
        refine ⟨_, List.mem_map.mpr ⟨⟨S, hS_list⟩, List.mem_attach _ _, rfl⟩,
          S.toList, _, Finset.toList_toFinset S, rfl⟩
      · intro T' hT'
        rw [List.mem_map] at hT'
        obtain ⟨⟨S, hS⟩, -, rfl⟩ := hT'
        rfl
      · intro T' hT'
        rw [List.mem_map] at hT'
        obtain ⟨⟨S, hS⟩, -, rfl⟩ := hT'
        have hS_mem := mem_validCoversFinset_iff.mp (Finset.mem_toList.mp hS)
        have hcov : IsValidModalCover m'.formulas S.toList :=
          isValidModalCover_of_toFinset (Finset.nodup_toList S)
            (by simpa [Finset.toList_toFinset] using hS_mem.2)
        refine Tableau.IsValidTableauAux.modRule hsat hcov (by simp) ?_ ?_
        · intro i
          simp only [Fin.getElem_fin, List.getElem_map, List.getElem_attach]
          exact (buildTableauAux_root_and_valid d _ _).1
        · intro i
          simp only [Fin.getElem_fin, List.getElem_map, List.getElem_attach]
          exact (buildTableauAux_root_and_valid d _ _).2
    · refine Tableau.IsValidTableauAux.leaf fun φ hφ ↦ ?_
      rcases hsat φ hφ with hlit | hpos | hneg
      · exact hlit
      · exact (hhas ⟨φ, hφ, Or.inl hpos⟩).elim
      · exact (hhas ⟨φ, hφ, Or.inr hneg⟩).elim

/-- Canonical tableau construction for any formula `φ`. -/
noncomputable def buildTableau {AP : Type*} [DecidableEq AP]
    (φ : WeightedModalFormula AP) : Tableau AP :=
  buildTableauAux (modalDepth φ) (TableauNode.rootNode φ) (by simp)

/-- `buildTableau φ` is a valid tableau for `φ`. -/
theorem buildTableau_isTableauFor {AP : Type*} [DecidableEq AP]
    (φ : WeightedModalFormula AP) : (buildTableau φ).IsTableauFor φ := by
  rw [Tableau.isTableauFor_iff, buildTableau]
  exact buildTableauAux_root_and_valid (modalDepth φ) (TableauNode.rootNode φ) (by simp)

/-- Tableau soundness and completeness: a formula `φ` is satisfiable if and only if there exists
a successful tableau for `φ`. -/
theorem isSatisfiable_iff_exists_successful_tableau.{u, v} {AP : Type v} [DecidableEq AP]
    (φ : WeightedModalFormula AP) :
    IsSatisfiable.{u, v} φ ↔ ∃ T : Tableau AP, T.IsTableauFor φ ∧ T.IsSuccessful := by
  constructor
  · rintro ⟨S, M, s, hsat⟩
    refine ⟨buildTableau φ, buildTableau_isTableauFor φ, ?_⟩
    rw [isSuccessful_iff_isNodeSatisfiable.{u, v} (buildTableau_isTableauFor φ).2,
      (buildTableau_isTableauFor φ).1, isNodeSatisfiable_iff]
    refine ⟨⟨S, M, s, fun χ hχ ↦ ?_⟩, BoundInterval.isConsistent_zeroClosed,
      BoundInterval.isConsistent_zeroClosed, TableauNode.boundsCompatible_zeroClosed⟩
    simp only [TableauNode.rootNode_formulas, Finset.coe_singleton,
      Set.mem_singleton_iff] at hχ
    rwa [hχ]
  · rintro ⟨T, hT, ⟨W⟩⟩
    have hm := isNodeSatisfiable_of_witness.{u, v} hT.2 W
    rw [hT.1] at hm
    obtain ⟨S, M, s, hsat⟩ := hm.1
    exact ⟨S, M, s, hsat φ (by simp)⟩

/-- `φ` is satisfiable if and only if the canonical tableau `buildTableau φ` is successful. -/
theorem isSatisfiable_iff_buildTableau_isSuccessful.{u, v} {AP : Type v} [DecidableEq AP]
    (φ : WeightedModalFormula AP) :
    IsSatisfiable.{u, v} φ ↔ (buildTableau φ).IsSuccessful := by
  rw [isSatisfiable_iff_exists_successful_tableau.{u, v} φ]
  exact ⟨fun ⟨_, hT, hs⟩ ↦ (tableau_isSuccessful_iff_of_isTableauFor hT
      (buildTableau_isTableauFor φ)).mp hs,
    fun hs ↦ ⟨buildTableau φ, buildTableau_isTableauFor φ, hs⟩⟩

end TableauCompleteness

end WeightedModalFormula

end Papers.arxiv_1703_03346
