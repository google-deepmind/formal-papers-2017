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

public import Papers.arxiv_1703_03346.Lindenbaum
public import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Canonical Ultrafilter Model, Truth Lemma, Completeness, and Non-Compactness

This module formalizes the canonical filtration model and main metatheorems of Section 4.2 of
*Reasoning About Bounds in Weighted Transition Systems* (Hansen, Larsen, Mardare, and Pedersen,
`arXiv:1703.03346v2`). Using the bounded Lindenbaum Boolean algebras and ultrafilter restriction
developed in `Lindenbaum.lean`, it establishes:

- the lower-depth characteristic formula `charFormulaLower ρ v` (`⟪v⁻⟫`) of an ultrafilter `v` on
  `LindenbaumAlgebra ρ`, keeping `L_r ⟪v⁻⟫` and `M_s ⟪v⁻⟫` inside `ℒ[ρ]`,
- the transition bound sets `filtrationL ρ u v` (`L(u, v)`) and `filtrationM ρ u v` (`M(u, v)`),
  together with `filtrationL_nonempty_of_filtrationM_nonempty` and
  `max_filtrationL_le_min_filtrationM`,
- the canonical finite WTS `filtrationWTS ρ hcons` on `BooleanUltrafilter (LindenbaumAlgebra ρ)`,
- the filtration disjunction equivalence `mem_sup_truthSet_charFormula_iff` (`⋁_{v ∈ ⟦φ⟧} h(⟪v⁻⟫)
  ∈ u ↔ h(φ) ∈ u`),
- the Truth Lemma `truth_lemma` (`ℳ_ρ, u ⊨ φ ↔ h(φ) ∈ u` for all `φ ∈ ℒ[ρ]`),
- the Finite Model Property `finite_model_property` (every consistent formula is satisfied in a
  finite WTS),
- Soundness and Completeness `completeness` and `provable_iff_isValid` (`⊨ φ ↔ ⊢ φ`), including
  universe-polymorphic validity transfer via `WeightedTransitionSystem.ulift`,
- Non-Compactness `non_compact` (exhibiting an infinite set of formulae every finite subset of
  which is satisfiable while the whole set is unsatisfiable).

## Main declarations

- `WeightedModalFormula.charFormulaLower`, `WeightedModalFormula.filtrationL`,
  `WeightedModalFormula.filtrationM`, `WeightedModalFormula.filtrationWTS`: canonical filtration
  model `ℳ_ρ` on `BooleanUltrafilter (LindenbaumAlgebra ρ)`.
- `WeightedModalFormula.filtrationL_nonempty_of_filtrationM_nonempty`: `M(u, v) ≠ ∅ → L(u, v) ≠ ∅`.
- `WeightedModalFormula.max_filtrationL_le_min_filtrationM`: `max L(u, v) ≤ min M(u, v)`.
- `WeightedModalFormula.mem_sup_truthSet_charFormula_iff`: filtration disjunction lemma.
- `WeightedModalFormula.truth_lemma`: Truth Lemma for `ℳ_ρ`.
- `WeightedModalFormula.finite_model_property`: Finite Model Property.
- `WeightedModalFormula.completeness`, `WeightedModalFormula.provable_iff_isValid`: Completeness
  of the Hilbert axiomatization.
- `WeightedModalFormula.non_compact`: Non-compactness of the logic.

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v2`) (Section 4.2):
  - Lemma 4.5: `filtrationL_nonempty_of_filtrationM_nonempty`.
  - Lemma 4.6: `max_filtrationL_le_min_filtrationM`.
  - Lemma 4.7: `mem_sup_truthSet_charFormula_iff`, `provable_iff_disj_charFormulaLower`.
  - Lemma 4.8: `truth_lemma`.
  - Theorem 4.9: `finite_model_property`.
  - Theorem 4.10: `completeness`, `provable_iff_isValid`.
  - Theorem 4.11: `non_compact`.

## Formalization notes

- Characteristic formula depth in `L(u, v)` and `M(u, v)`: `filtrationL` and `filtrationM` apply
  `L_r` and `M_s` to `charFormulaLower ρ v` (the characteristic formula of the restriction of `v`
  to depth `≤ md(ρ) - 1`) rather than the full-depth `charFormula v`; see
  `charFormula_full_depth_witness` in `Lindenbaum.lean`.
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedTransitionSystem

/-- Universe-lifting of a `WeightedTransitionSystem AP S` along `ULift.{w} S`, preserving exact
satisfaction of all modal formulae. -/
@[expose] def ulift.{w, u, v} {AP : Type v} {S : Type u} (M : WeightedTransitionSystem AP S) :
    WeightedTransitionSystem AP (ULift.{w} S) where
  nonempty := ⟨ULift.up M.nonempty.some⟩
  trans s r t := M.trans s.down r t.down
  label s := M.label s.down

@[simp, grind =] lemma ulift_theta.{w, u, v} {AP : Type v} {S : Type u}
    (M : WeightedTransitionSystem AP S) (s : ULift.{w} S) (T : Set (ULift.{w} S)) :
    M.ulift.theta s T = M.theta s.down (ULift.up ⁻¹' T) := by
  ext r
  simp only [mem_theta_iff, ULift.exists]
  rfl

end WeightedTransitionSystem

namespace WeightedModalFormula

section UliftTransfer

/-- Satisfaction is invariant under `WeightedTransitionSystem.ulift`. -/
@[simp, grind =] lemma satisfies_ulift.{w, u, v} {AP : Type v} {S : Type u}
    (M : WeightedTransitionSystem AP S) (s : S) (φ : WeightedModalFormula AP) :
    Satisfies (M.ulift.{w}) (ULift.up s) φ ↔ Satisfies M s φ := by
  induction φ generalizing s with
  | atom p => rfl
  | neg ψ ih => simp [ih]
  | and ψ₁ ψ₂ ih₁ ih₂ => simp [ih₁, ih₂]
  | L r ψ ih =>
    have hpre : ULift.up ⁻¹' truthSet (M.ulift.{w}) ψ = truthSet M ψ := by
      ext t; exact ih t
    rw [satisfies_L_iff, satisfies_L_iff, M.ulift_theta, hpre]
  | M r ψ ih =>
    have hpre : ULift.up ⁻¹' truthSet (M.ulift.{w}) ψ = truthSet M ψ := by
      ext t; exact ih t
    rw [satisfies_M_iff, satisfies_M_iff, M.ulift_theta, hpre]

end UliftTransfer

/-! ### Canonical Ultrafilter Model `ℳ_ρ` -/

section CanonicalModel

variable {AP : Type*} [Nonempty AP] [DecidableEq AP]

/-- `BooleanUltrafilter (BoundLindenbaum R A d)` is finite because `BoundLindenbaum R A d` is
finite and coercion to `Set` is injective. -/
noncomputable instance instFiniteBooleanUltrafilterBoundLindenbaum
    {R : Finset NNRat} {A : Finset AP} {d : ℕ} :
    Finite (BooleanUltrafilter (BoundLindenbaum R A d)) :=
  Finite.of_injective
    (fun u : BooleanUltrafilter (BoundLindenbaum R A d) ↦ (u : Set (BoundLindenbaum R A d)))
    SetLike.coe_injective

variable (ρ : WeightedModalFormula AP)

/-- Lower-depth characteristic formula `⟪v⁻⟫` of an ultrafilter `v : BooleanUltrafilter
(LindenbaumAlgebra ρ)`, obtained by restricting `v` to depth `≤ modalDepth ρ - 1`. -/
@[expose] noncomputable def charFormulaLower (v : BooleanUltrafilter (LindenbaumAlgebra ρ)) :
    BoundFormula (rangeSet ρ) (atomSet ρ) (modalDepth ρ - 1) :=
  charFormula ((restrictUltrafilter (Nat.sub_le (modalDepth ρ) 1) v :
    BooleanUltrafilter (BoundLindenbaum (rangeSet ρ) (atomSet ρ) (modalDepth ρ - 1))) :
    Set (BoundLindenbaum (rangeSet ρ) (atomSet ρ) (modalDepth ρ - 1)))

lemma charFormulaLower_L_mem {v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hmd : 0 < modalDepth ρ) {r : NNRat} (hr : r ∈ rangeSet ρ) :
    modalWeights (.L r (charFormulaLower ρ v).1) ⊆ rangeSet ρ ∧
      modalDepth (.L r (charFormulaLower ρ v).1) ≤ modalDepth ρ ∧
      atomSet (.L r (charFormulaLower ρ v).1) ⊆ allowedAtoms (atomSet ρ) := by
  have h2 := (charFormulaLower ρ v).2
  refine ⟨Finset.insert_subset_iff.mpr ⟨hr, h2.1⟩, ?_, h2.2.2⟩
  rw [modalDepth_L]
  have hd : modalDepth (charFormulaLower ρ v).1 ≤ modalDepth ρ - 1 := h2.2.1
  omega

lemma charFormulaLower_M_mem {v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hmd : 0 < modalDepth ρ) {r : NNRat} (hr : r ∈ rangeSet ρ) :
    modalWeights (.M r (charFormulaLower ρ v).1) ⊆ rangeSet ρ ∧
      modalDepth (.M r (charFormulaLower ρ v).1) ≤ modalDepth ρ ∧
      atomSet (.M r (charFormulaLower ρ v).1) ⊆ allowedAtoms (atomSet ρ) := by
  have h2 := (charFormulaLower ρ v).2
  refine ⟨Finset.insert_subset_iff.mpr ⟨hr, h2.1⟩, ?_, h2.2.2⟩
  rw [modalDepth_M]
  have hd : modalDepth (charFormulaLower ρ v).1 ≤ modalDepth ρ - 1 := h2.2.1
  omega

/-- Lower-bound weight set `L(u, v) ⊆ R_ρ` (`∅` if `modalDepth ρ = 0`). -/
@[expose] noncomputable def filtrationL
    (u v : BooleanUltrafilter (LindenbaumAlgebra ρ)) : Finset NNRat :=
  by
    classical
    exact if hmd : 0 < modalDepth ρ then
      ((rangeSet ρ).attach.filter fun r ↦
        boundQuot ⟨.L r.1 (charFormulaLower ρ v).1,
          charFormulaLower_L_mem ρ hmd r.2⟩ ∈ u).map
        ⟨Subtype.val, Subtype.val_injective⟩
    else ∅

/-- Upper-bound weight set `M(u, v) ⊆ R_ρ` (`∅` if `modalDepth ρ = 0`). -/
@[expose] noncomputable def filtrationM
    (u v : BooleanUltrafilter (LindenbaumAlgebra ρ)) : Finset NNRat :=
  by
    classical
    exact if hmd : 0 < modalDepth ρ then
      ((rangeSet ρ).attach.filter fun r ↦
        boundQuot ⟨.M r.1 (charFormulaLower ρ v).1,
          charFormulaLower_M_mem ρ hmd r.2⟩ ∈ u).map
        ⟨Subtype.val, Subtype.val_injective⟩
    else ∅

lemma filtrationL_subset_rangeSet {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)} :
    filtrationL ρ u v ⊆ rangeSet ρ := by
  classical
  intro r hr
  unfold filtrationL at hr
  split_ifs at hr with hmd
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk] at hr
    obtain ⟨⟨r', hr'⟩, -, rfl⟩ := hr
    exact hr'
  · simp at hr

lemma filtrationM_subset_rangeSet {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)} :
    filtrationM ρ u v ⊆ rangeSet ρ := by
  classical
  intro r hr
  unfold filtrationM at hr
  split_ifs at hr with hmd
  · simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
      Function.Embedding.coeFn_mk] at hr
    obtain ⟨⟨r', hr'⟩, -, rfl⟩ := hr
    exact hr'
  · simp at hr

lemma mem_filtrationL_iff {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hmd : 0 < modalDepth ρ) {r : NNRat} (hr : r ∈ rangeSet ρ) :
    r ∈ filtrationL ρ u v ↔
      boundQuot ⟨.L r (charFormulaLower ρ v).1, charFormulaLower_L_mem ρ hmd hr⟩ ∈ u := by
  classical
  unfold filtrationL
  rw [dite_eq_left_of_eq_true (eq_true hmd)]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩

lemma mem_filtrationM_iff {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hmd : 0 < modalDepth ρ) {r : NNRat} (hr : r ∈ rangeSet ρ) :
    r ∈ filtrationM ρ u v ↔
      boundQuot ⟨.M r (charFormulaLower ρ v).1, charFormulaLower_M_mem ρ hmd hr⟩ ∈ u := by
  classical
  unfold filtrationM
  rw [dite_eq_left_of_eq_true (eq_true hmd)]
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_attach, true_and,
    Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
  exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hr, h⟩⟩

/-- For any ultrafilters `u, v` on `LindenbaumAlgebra ρ`, it cannot be the case that
`filtrationL ρ u v = ∅` and `filtrationM ρ u v ≠ ∅`. -/
theorem filtrationL_nonempty_of_filtrationM_nonempty
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hM : (filtrationM ρ u v).Nonempty) : (filtrationL ρ u v).Nonempty := by
  by_cases hmd : 0 < modalDepth ρ
  · obtain ⟨r, hrM⟩ := hM
    have hrR := filtrationM_subset_rangeSet ρ hrM
    rw [mem_filtrationM_iff ρ hmd hrR] at hrM
    have hle : boundQuot ⟨.M r (charFormulaLower ρ v).1, charFormulaLower_M_mem ρ hmd hrR⟩ ≤
        boundQuot ⟨.L 0 (charFormulaLower ρ v).1,
          charFormulaLower_L_mem ρ hmd (zero_mem_rangeSet ρ)⟩ :=
      (BoundLindenbaum.le_boundQuot_iff _ _).mpr (Provable.A7 r (charFormulaLower ρ v).1)
    exact ⟨0, (mem_filtrationL_iff ρ hmd (zero_mem_rangeSet ρ)).mpr (u.mem_of_le hle hrM)⟩
  · exfalso
    unfold filtrationM at hM
    rw [dite_eq_right_of_eq_false (eq_false hmd)] at hM
    simp at hM

/-- For any ultrafilters `u, v` on `LindenbaumAlgebra ρ`, if `filtrationL ρ u v ≠ ∅` and
`filtrationM ρ u v ≠ ∅`, then `max (filtrationL ρ u v) ≤ min (filtrationM ρ u v)`. -/
theorem max_filtrationL_le_min_filtrationM
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hL : (filtrationL ρ u v).Nonempty) (hM : (filtrationM ρ u v).Nonempty) :
    (filtrationL ρ u v).max' hL ≤ (filtrationM ρ u v).min' hM := by
  by_contra hgt
  rw [not_le] at hgt
  have hmd : 0 < modalDepth ρ := by
    by_contra hn
    unfold filtrationL at hL
    rw [dite_eq_right_of_eq_false (eq_false hn)] at hL
    simp at hL
  let q := (filtrationL ρ u v).max' hL
  let q' := (filtrationM ρ u v).min' hM
  have hqL : q ∈ filtrationL ρ u v := Finset.max'_mem _ hL
  have hq'M : q' ∈ filtrationM ρ u v := Finset.min'_mem _ hM
  have hqR := filtrationL_subset_rangeSet ρ hqL
  have hq'R := filtrationM_subset_rangeSet ρ hq'M
  rw [mem_filtrationL_iff ρ hmd hqR] at hqL
  rw [mem_filtrationM_iff ρ hmd hq'R] at hq'M
  have hdiff_pos : 0 < q - q' := tsub_pos_of_lt hgt
  have hsum : q' + (q - q') = q := add_tsub_cancel_of_le hgt.le
  have hA6 : Provable (imp (.L q (charFormulaLower ρ v).1)
      (.neg (.M q' (charFormulaLower ρ v).1))) := by
    simpa only [hsum] using Provable.A6 q' (q - q') hdiff_pos (charFormulaLower ρ v).1
  have hle : boundQuot ⟨.L q (charFormulaLower ρ v).1, charFormulaLower_L_mem ρ hmd hqR⟩ ≤
      (boundQuot ⟨.M q' (charFormulaLower ρ v).1, charFormulaLower_M_mem ρ hmd hq'R⟩)ᶜ := by
    rw [BoundLindenbaum.compl_boundQuot]
    exact (BoundLindenbaum.le_boundQuot_iff _ _).mpr hA6
  have hnM := u.mem_of_le hle hqL
  exact (u.compl_mem_iff.mp hnM) hq'M

/-- Fallback upper transition weight `max R_ρ + 1 / gr(ρ)`, strictly above `R_ρ`. -/
@[expose] noncomputable def filtrationFallbackUpper {AP : Type*}
    (ρ : WeightedModalFormula AP) : NNReal :=
  ((rangeSet ρ).max' (rangeSet_nonempty ρ) : NNReal) +
    (1 : NNReal) / (granularity ρ : NNReal)

lemma lt_filtrationFallbackUpper {AP : Type*} (ρ : WeightedModalFormula AP) {r : NNRat}
    (hr : r ∈ rangeSet ρ) : (r : NNReal) < filtrationFallbackUpper ρ := by
  have hle : (r : NNReal) ≤ ((rangeSet ρ).max' (rangeSet_nonempty ρ) : NNReal) :=
    NNRat.cast_le.mpr (Finset.le_max' _ _ hr)
  have hpos : (0 : NNReal) < (1 : NNReal) / (granularity ρ : NNReal) :=
    div_pos one_pos (Nat.cast_pos.mpr (granularity_pos ρ))
  exact lt_of_le_of_lt hle (lt_add_of_pos_right _ hpos)

/-- Transition relation `→_ρ` on `BooleanUltrafilter (LindenbaumAlgebra ρ)`. -/
@[expose] noncomputable def filtrationTrans
    (u : BooleanUltrafilter (LindenbaumAlgebra ρ)) (w : NNReal)
    (v : BooleanUltrafilter (LindenbaumAlgebra ρ)) : Prop :=
  if hL : (filtrationL ρ u v).Nonempty then
    if hM : (filtrationM ρ u v).Nonempty then
      w = ((filtrationL ρ u v).max' hL : NNReal) ∨
        w = ((filtrationM ρ u v).min' hM : NNReal)
    else
      w = ((filtrationL ρ u v).max' hL : NNReal) ∨
        w = filtrationFallbackUpper ρ
  else
    False

/-- Atomic proposition labeling `ℓ_ρ(u)` on `BooleanUltrafilter (LindenbaumAlgebra ρ)`. -/
@[expose] def filtrationLabel (u : BooleanUltrafilter (LindenbaumAlgebra ρ)) : Set AP :=
  {p : AP | ∃ hp : p ∈ atomSet ρ,
    boundQuot ⟨.atom p, by simp [hp]⟩ ∈ u}

/-- Canonical finite filtration WTS `ℳ_ρ` for a consistent formula `ρ`. -/
@[expose] noncomputable def filtrationWTS (hcons : IsConsistent ρ) :
    WeightedTransitionSystem AP (BooleanUltrafilter (LindenbaumAlgebra ρ)) where
  nonempty := by
    have := BoundLindenbaum.nontrivial_of_isConsistent hcons
    exact BooleanUltrafilter.nonempty_of_nontrivial
  trans := filtrationTrans ρ
  label := filtrationLabel ρ

lemma filtrationWTS_theta_of_empty {hcons : IsConsistent ρ}
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hL : filtrationL ρ u v = ∅) :
    (filtrationWTS ρ hcons).theta u {v} = ∅ := by
  ext w
  simp only [WeightedTransitionSystem.mem_theta_iff, Set.mem_singleton_iff,
    Set.mem_empty_iff_false, iff_false]
  rintro ⟨w', hw', htr⟩
  rw [hw'] at htr
  change filtrationTrans ρ u w v at htr
  unfold filtrationTrans at htr
  have hne : ¬ (filtrationL ρ u v).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hL
  rw [dite_eq_right_of_eq_false (eq_false hne)] at htr
  exact htr

lemma filtrationWTS_theta_bounds {hcons : IsConsistent ρ}
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hL : (filtrationL ρ u v).Nonempty) :
    ((filtrationL ρ u v).max' hL : NNReal) ∈ (filtrationWTS ρ hcons).theta u {v} ∧
      ∀ w ∈ (filtrationWTS ρ hcons).theta u {v},
        ((filtrationL ρ u v).max' hL : NNReal) ≤ w ∧
          if hM : (filtrationM ρ u v).Nonempty then
            w ≤ ((filtrationM ρ u v).min' hM : NNReal)
          else
            w ≤ filtrationFallbackUpper ρ := by
  refine ⟨⟨v, rfl, ?_⟩, ?_⟩
  · change filtrationTrans ρ u ((filtrationL ρ u v).max' hL : NNReal) v
    unfold filtrationTrans
    rw [dite_eq_left_of_eq_true (eq_true hL)]
    split_ifs <;> exact Or.inl rfl
  · rintro w ⟨w', hw', htr⟩
    rw [hw'] at htr
    change filtrationTrans ρ u w v at htr
    unfold filtrationTrans at htr
    rw [dite_eq_left_of_eq_true (eq_true hL)] at htr
    by_cases hM : (filtrationM ρ u v).Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hM)] at htr ⊢
      rcases htr with rfl | rfl
      · exact ⟨le_rfl, NNRat.cast_le.mpr (max_filtrationL_le_min_filtrationM ρ hL hM)⟩
      · exact ⟨NNRat.cast_le.mpr (max_filtrationL_le_min_filtrationM ρ hL hM), le_rfl⟩
    · rw [dite_eq_right_of_eq_false (eq_false hM)] at htr ⊢
      have hle_fb : ((filtrationL ρ u v).max' hL : NNReal) ≤ filtrationFallbackUpper ρ :=
        (lt_filtrationFallbackUpper ρ (filtrationL_subset_rangeSet ρ (Finset.max'_mem _ hL))).le
      rcases htr with rfl | rfl
      · exact ⟨le_rfl, hle_fb⟩
      · exact ⟨hle_fb, le_rfl⟩

lemma filtrationWTS_upper_mem {hcons : IsConsistent ρ}
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hL : (filtrationL ρ u v).Nonempty) (hM : (filtrationM ρ u v).Nonempty) :
    ((filtrationM ρ u v).min' hM : NNReal) ∈ (filtrationWTS ρ hcons).theta u {v} := by
  refine ⟨v, rfl, ?_⟩
  change filtrationTrans ρ u ((filtrationM ρ u v).min' hM : NNReal) v
  unfold filtrationTrans
  rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_left_of_eq_true (eq_true hM)]
  exact Or.inr rfl

lemma filtrationWTS_fallback_mem {hcons : IsConsistent ρ}
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hL : (filtrationL ρ u v).Nonempty) (hM : filtrationM ρ u v = ∅) :
    filtrationFallbackUpper ρ ∈ (filtrationWTS ρ hcons).theta u {v} := by
  refine ⟨v, rfl, ?_⟩
  change filtrationTrans ρ u (filtrationFallbackUpper ρ) v
  unfold filtrationTrans
  have hnM : ¬ (filtrationM ρ u v).Nonempty := Finset.not_nonempty_iff_eq_empty.mpr hM
  rw [dite_eq_left_of_eq_true (eq_true hL), dite_eq_right_of_eq_false (eq_false hnM)]
  exact Or.inr rfl

end CanonicalModel

/-! ### Filtration Disjunction Lemma and Modal List Helpers -/

section FiltrationAndModalLists

variable {AP : Type*} [Nonempty AP] [DecidableEq AP]

private lemma foldr_boundQuot_map {R : Finset NNRat} {A : Finset AP} {d : ℕ} {α : Type*}
    (f : α → BoundFormula R A d) (l : List α) :
    (l.map f).foldr (fun z acc ↦ boundQuot z ⊔ acc) ⊥ =
      (l.map (fun a ↦ boundQuot (f a))).foldr (· ⊔ ·) ⊥ := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, List.foldr_cons, ih]

/-- Provable equivalence form of the filtration lemma: for any `ψ` of depth at most
`modalDepth ρ - 1` satisfying the induction hypothesis `ℳ_ρ, u ⊨ ψ ↔ h(ψ) ∈ u`, `ψ` is provably
equivalent to the disjunction `⋁_{v ∈ ⟦ψ⟧} ⟪v⁻⟫`. -/
theorem provable_iff_disj_charFormulaLower {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    (ψ : WeightedModalFormula AP)
    (hψ : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH : ∀ u : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) u ψ ↔
        boundQuot ⟨ψ, hψ.1, hψ.2.1.trans (Nat.sub_le _ _), hψ.2.2⟩ ∈ u)
    (L : List (BooleanUltrafilter (LindenbaumAlgebra ρ)))
    (hL : ∀ v, v ∈ L ↔ v ∈ truthSet (filtrationWTS ρ hcons) ψ) :
    Provable (iff (disjBoundList (L.map (charFormulaLower ρ))).1 ψ) := by
  let xDisj : BoundLindenbaum (rangeSet ρ) (atomSet ρ) (modalDepth ρ - 1) :=
    boundQuot (disjBoundList (L.map (charFormulaLower ρ)))
  let xψ : BoundLindenbaum (rangeSet ρ) (atomSet ρ) (modalDepth ρ - 1) :=
    boundQuot ⟨ψ, hψ⟩
  have hxDisj : xDisj =
      (L.map (fun v ↦ boundQuot (charFormulaLower ρ v))).foldr (· ⊔ ·) ⊥ :=
    (boundQuot_disjBoundList (L.map (charFormulaLower ρ))).trans
      (foldr_boundQuot_map (charFormulaLower ρ) L)
  suffices h_eq : xDisj = xψ from Quotient.exact h_eq
  apply le_antisymm
  · rw [le_iff_forall_ultrafilter_mem]
    intro w hw
    rw [hxDisj, foldr_sup_mem_ultrafilter_iff] at hw
    obtain ⟨_, hmem_map, hw_c⟩ := hw
    rw [List.mem_map] at hmem_map
    obtain ⟨v, hvL, rfl⟩ := hmem_map
    have hv_sat : Satisfies (filtrationWTS ρ hcons) v ψ := (hL v).mp hvL
    have hv_sub_mem : xψ ∈ restrictUltrafilter (Nat.sub_le (modalDepth ρ) 1) v := by
      rw [mem_restrictUltrafilter_iff, liftQuot_boundQuot]
      exact (hIH v).mp hv_sat
    have hv_eq : restrictUltrafilter (Nat.sub_le (modalDepth ρ) 1) v = w := by
      refine BooleanUltrafilter.eq_of_subset fun z hz ↦ ?_
      exact w.mem_of_le (boundQuot_charFormula_le_of_mem hz) hw_c
    rw [← hv_eq]
    exact hv_sub_mem
  · rw [le_iff_forall_ultrafilter_mem]
    intro w hw
    obtain ⟨v, hv_eq⟩ := restrictUltrafilter_surjective
      (R := rangeSet ρ) (A := atomSet ρ) (Nat.sub_le (modalDepth ρ) 1) w
    have hv_mem : boundQuot ⟨ψ, hψ.1, hψ.2.1.trans (Nat.sub_le _ _), hψ.2.2⟩ ∈ v := by
      rw [← liftQuot_boundQuot (Nat.sub_le (modalDepth ρ) 1) ⟨ψ, hψ⟩,
        ← mem_restrictUltrafilter_iff, hv_eq]
      exact hw
    have hvL : v ∈ L := (hL v).mpr ((hIH v).mpr hv_mem)
    rw [hxDisj, foldr_sup_mem_ultrafilter_iff]
    refine ⟨boundQuot (charFormulaLower ρ v), List.mem_map_of_mem hvL, ?_⟩
    rw [← hv_eq]
    exact charFormula_mem_ultrafilter _

/-- Filtration disjunction lemma: for any `ψ` of depth `≤ modalDepth ρ - 1` satisfying
`ℳ_ρ, u ⊨ ψ ↔ h(ψ) ∈ u` across `BooleanUltrafilter (LindenbaumAlgebra ρ)`, an ultrafilter `u`
contains `⋁_{v ∈ ⟦ψ⟧} h(⟪v⁻⟫)` if and only if `h(ψ) ∈ u`. -/
theorem mem_sup_truthSet_charFormula_iff {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    (ψ : WeightedModalFormula AP)
    (hψ : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH : ∀ u : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) u ψ ↔
        boundQuot ⟨ψ, hψ.1, hψ.2.1.trans (Nat.sub_le _ _), hψ.2.2⟩ ∈ u)
    (s : Finset (BooleanUltrafilter (LindenbaumAlgebra ρ)))
    (hs : ∀ v, v ∈ s ↔ v ∈ truthSet (filtrationWTS ρ hcons) ψ)
    (u : BooleanUltrafilter (LindenbaumAlgebra ρ)) :
    (s.sup fun v ↦ liftQuot (Nat.sub_le (modalDepth ρ) 1)
      (boundQuot (charFormulaLower ρ v))) ∈ u ↔
      boundQuot ⟨ψ, hψ.1, hψ.2.1.trans (Nat.sub_le _ _), hψ.2.2⟩ ∈ u := by
  classical
  have hiff := provable_iff_disj_charFormulaLower hcons ψ hψ hIH s.toList
    fun v ↦ (Finset.mem_toList).trans (hs v)
  have heq : liftQuot (Nat.sub_le (modalDepth ρ) 1)
      (boundQuot (disjBoundList (s.toList.map (charFormulaLower ρ)))) =
      boundQuot ⟨ψ, hψ.1, hψ.2.1.trans (Nat.sub_le _ _), hψ.2.2⟩ := by
    rw [liftQuot_boundQuot]
    exact Quotient.sound hiff
  have hsup_eq : (s.sup fun v ↦ liftQuot (Nat.sub_le (modalDepth ρ) 1)
      (boundQuot (charFormulaLower ρ v))) =
      liftQuot (Nat.sub_le (modalDepth ρ) 1)
        (boundQuot (disjBoundList (s.toList.map (charFormulaLower ρ)))) := by
    rw [← liftBoundedLatticeHom_apply, boundQuot_disjBoundList]
    have hfold : ∀ l : List (BooleanUltrafilter (LindenbaumAlgebra ρ)),
        liftBoundedLatticeHom (Nat.sub_le (modalDepth ρ) 1)
          ((l.map (charFormulaLower ρ)).foldr (fun x acc ↦ boundQuot x ⊔ acc) ⊥) =
          l.toFinset.sup fun v ↦
            liftQuot (Nat.sub_le (modalDepth ρ) 1) (boundQuot (charFormulaLower ρ v)) := by
      intro l
      induction l with
      | nil => simp [map_bot]
      | cons a t ih =>
        rw [List.map_cons, List.foldr_cons, map_sup, liftBoundedLatticeHom_apply, ih,
          List.toFinset_cons, Finset.sup_insert]
    rw [hfold s.toList, Finset.toList_toFinset]
  rw [hsup_eq, heq]

private lemma provable_mp_of_mem {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    {φ ψ : BoundFormula (rangeSet ρ) (atomSet ρ) (modalDepth ρ)}
    (himp : Provable (imp φ.1 ψ.1)) (hφ : boundQuot φ ∈ u) :
    boundQuot ψ ∈ u :=
  u.mem_of_le ((BoundLindenbaum.le_boundQuot_iff φ ψ).mpr himp) hφ

private lemma provable_mp2_of_mem {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    {φ₁ φ₂ ψ : BoundFormula (rangeSet ρ) (atomSet ρ) (modalDepth ρ)}
    (himp : Provable (imp (.and φ₁.1 φ₂.1) ψ.1))
    (h₁ : boundQuot φ₁ ∈ u) (h₂ : boundQuot φ₂ ∈ u) :
    boundQuot ψ ∈ u := by
  have hboth := u.inf_mem h₁ h₂
  rw [BoundLindenbaum.inf_boundQuot] at hboth
  exact provable_mp_of_mem himp hboth

private lemma mem_L_disj_of_nonempty {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)} (hmd : 0 < modalDepth ρ)
    {r : NNRat} (hr : r ∈ rangeSet ρ)
    {N : List (BooleanUltrafilter (LindenbaumAlgebra ρ))} (hN : N ≠ [])
    (hall : ∀ v ∈ N, boundQuot ⟨.L r (charFormulaLower ρ v).1,
      charFormulaLower_L_mem ρ hmd hr⟩ ∈ u) :
    boundQuot ⟨.L r (disjBoundList (N.map (charFormulaLower ρ))).1, by
      have hd := (disjBoundList (N.map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_L]; have := hd.2.1; omega⟩ ∈ u := by
  induction N with
  | nil => exact absurd rfl hN
  | cons v rest ih =>
    cases rest with
    | nil =>
      exact hall v (List.mem_singleton_self v)
    | cons v₂ rest' =>
      have hv_u := hall v List.mem_cons_self
      have htail_u := ih (List.cons_ne_nil _ _) fun w hw ↦
        hall w (List.mem_cons_of_mem v hw)
      have hA3 := Provable.A3 r r (charFormulaLower ρ v).1
        (disjBoundList ((v₂ :: rest').map (charFormulaLower ρ))).1
      rw [min_self] at hA3
      exact provable_mp2_of_mem hA3 hv_u htail_u

private lemma mem_M_disj_of_nonempty {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)} (hmd : 0 < modalDepth ρ)
    {r : NNRat} (hr : r ∈ rangeSet ρ)
    {N : List (BooleanUltrafilter (LindenbaumAlgebra ρ))} (hN : N ≠ [])
    (hall : ∀ v ∈ N, boundQuot ⟨.M r (charFormulaLower ρ v).1,
      charFormulaLower_M_mem ρ hmd hr⟩ ∈ u) :
    boundQuot ⟨.M r (disjBoundList (N.map (charFormulaLower ρ))).1, by
      have hd := (disjBoundList (N.map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_M]; have := hd.2.1; omega⟩ ∈ u := by
  induction N with
  | nil => exact absurd rfl hN
  | cons v rest ih =>
    cases rest with
    | nil =>
      exact hall v (List.mem_singleton_self v)
    | cons v₂ rest' =>
      have hv_u := hall v List.mem_cons_self
      have htail_u := ih (List.cons_ne_nil _ _) fun w hw ↦
        hall w (List.mem_cons_of_mem v hw)
      have hA3' := Provable.A3' r r (charFormulaLower ρ v).1
        (disjBoundList ((v₂ :: rest').map (charFormulaLower ρ))).1
      rw [max_self] at hA3'
      exact provable_mp2_of_mem hA3' hv_u htail_u

private lemma mem_L_append_zero_of_mem {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)} (hmd : 0 < modalDepth ρ)
    {r : NNRat} (hr : r ∈ rangeSet ρ)
    {E N : List (BooleanUltrafilter (LindenbaumAlgebra ρ))}
    (hE : ∀ v ∈ E, boundQuot ⟨.neg (.L 0 (charFormulaLower ρ v).1),
      charFormulaLower_L_mem ρ hmd (zero_mem_rangeSet ρ)⟩ ∈ u)
    (hN : boundQuot ⟨.L r (disjBoundList (N.map (charFormulaLower ρ))).1, by
      have hd := (disjBoundList (N.map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_L]; have := hd.2.1; omega⟩ ∈ u) :
    boundQuot ⟨.L r (disjBoundList ((E ++ N).map (charFormulaLower ρ))).1, by
      have hd := (disjBoundList ((E ++ N).map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_L]; have := hd.2.1; omega⟩ ∈ u := by
  induction E with
  | nil => exact hN
  | cons v rest ih =>
    have htail := ih (fun w hw ↦ hE w (List.mem_cons_of_mem v hw))
    have hv0 := hE v List.mem_cons_self
    let dRN := (disjBoundList ((rest ++ N).map (charFormulaLower ρ))).1
    let dAll := (disjBoundList (((v :: rest) ++ N).map (charFormulaLower ρ))).1
    have hcongr : Provable (iff (or dRN (charFormulaLower ρ v).1) dAll) := by
      cases hRN : rest ++ N with
      | nil =>
        simp only [dRN, dAll, List.cons_append, hRN, List.map_cons, List.map_nil,
          val_disjBoundList_nil, val_disjBoundList_singleton]
        exact provable_of_propTaut _ fun val ↦ by simp
      | cons w ws =>
        simp only [dRN, dAll, List.cons_append, hRN, List.map_cons,
          val_disjBoundList_cons_cons]
        exact provable_of_propTaut _ fun val ↦ by
          simp only [propEval_iff, propEval_or, beq_iff_eq]
          exact Bool.or_comm _ _
    have hA5 : Provable (imp (.and (.neg (.L 0 (charFormulaLower ρ v).1)) (.L r dRN))
        (.L r (or dRN (charFormulaLower ρ v).1))) :=
      provable_of_propImp _ _ (Provable.A5 r dRN (charFormulaLower ρ v).1) fun val ha ↦ by
        simp only [propEval_imp, propEval_and, Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
        cases h0 : propEval val (.neg (.L 0 (charFormulaLower ρ v).1))
        · exact Or.inl rfl
        · cases hrN : propEval val (.L r dRN)
          · exact Or.inl rfl
          · exact Or.inr ((ha.resolve_left (by simp [h0])).resolve_left (by simp [hrN]))
    have hstep : boundQuot ⟨.L r (or dRN (charFormulaLower ρ v).1), by
        have hd := (disjBoundList ((rest ++ N).map (charFormulaLower ρ))).2
        have hv2 := (charFormulaLower ρ v).2
        refine ⟨Finset.insert_subset_iff.mpr ⟨hr, Finset.union_subset hd.1 hv2.1⟩, ?_,
          Finset.union_subset hd.2.2 hv2.2.2⟩
        dsimp only [dRN]
        rw [modalDepth_L, modalDepth_or]
        have := hd.2.1; have := hv2.2.1; omega⟩ ∈ u :=
      provable_mp2_of_mem hA5 hv0 htail
    exact provable_mp_of_mem (provable_L_imp_of_iff r hcongr) hstep

private lemma mem_M_append_zero_of_mem {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)} (hmd : 0 < modalDepth ρ)
    {r : NNRat} (hr : r ∈ rangeSet ρ)
    {E N : List (BooleanUltrafilter (LindenbaumAlgebra ρ))}
    (hE : ∀ v ∈ E, boundQuot ⟨.neg (.L 0 (charFormulaLower ρ v).1),
      charFormulaLower_L_mem ρ hmd (zero_mem_rangeSet ρ)⟩ ∈ u)
    (hN : boundQuot ⟨.M r (disjBoundList (N.map (charFormulaLower ρ))).1, by
      have hd := (disjBoundList (N.map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_M]; have := hd.2.1; omega⟩ ∈ u) :
    boundQuot ⟨.M r (disjBoundList ((E ++ N).map (charFormulaLower ρ))).1, by
      have hd := (disjBoundList ((E ++ N).map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_M]; have := hd.2.1; omega⟩ ∈ u := by
  induction E with
  | nil => exact hN
  | cons v rest ih =>
    have htail := ih (fun w hw ↦ hE w (List.mem_cons_of_mem v hw))
    have hv0 := hE v List.mem_cons_self
    let dRN := (disjBoundList ((rest ++ N).map (charFormulaLower ρ))).1
    let dAll := (disjBoundList (((v :: rest) ++ N).map (charFormulaLower ρ))).1
    have hcongr : Provable (iff (or dRN (charFormulaLower ρ v).1) dAll) := by
      cases hRN : rest ++ N with
      | nil =>
        simp only [dRN, dAll, List.cons_append, hRN, List.map_cons, List.map_nil,
          val_disjBoundList_nil, val_disjBoundList_singleton]
        exact provable_of_propTaut _ fun val ↦ by simp
      | cons w ws =>
        simp only [dRN, dAll, List.cons_append, hRN, List.map_cons,
          val_disjBoundList_cons_cons]
        exact provable_of_propTaut _ fun val ↦ by
          simp only [propEval_iff, propEval_or, beq_iff_eq]
          exact Bool.or_comm _ _
    have hA5' : Provable (imp (.and (.neg (.L 0 (charFormulaLower ρ v).1)) (.M r dRN))
        (.M r (or dRN (charFormulaLower ρ v).1))) :=
      provable_of_propImp _ _ (Provable.A5' r dRN (charFormulaLower ρ v).1) fun val ha ↦ by
        simp only [propEval_imp, propEval_and, Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
        cases h0 : propEval val (.neg (.L 0 (charFormulaLower ρ v).1))
        · exact Or.inl rfl
        · cases hrN : propEval val (.M r dRN)
          · exact Or.inl rfl
          · exact Or.inr ((ha.resolve_left (by simp [h0])).resolve_left (by simp [hrN]))
    have hstep : boundQuot ⟨.M r (or dRN (charFormulaLower ρ v).1), by
        have hd := (disjBoundList ((rest ++ N).map (charFormulaLower ρ))).2
        have hv2 := (charFormulaLower ρ v).2
        refine ⟨Finset.insert_subset_iff.mpr ⟨hr, Finset.union_subset hd.1 hv2.1⟩, ?_,
          Finset.union_subset hd.2.2 hv2.2.2⟩
        dsimp only [dRN]
        rw [modalDepth_M, modalDepth_or]
        have := hd.2.1; have := hv2.2.1; omega⟩ ∈ u :=
      provable_mp2_of_mem hA5' hv0 htail
    exact provable_mp_of_mem (provable_M_imp_of_iff r hcongr) hstep

private lemma mem_not_L_disj_of_all {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)} (hmd : 0 < modalDepth ρ)
    {r : NNRat} (hr : r ∈ rangeSet ρ)
    {L : List (BooleanUltrafilter (LindenbaumAlgebra ρ))}
    (hall : ∀ v ∈ L, boundQuot ⟨.neg (.L r (charFormulaLower ρ v).1),
      charFormulaLower_L_mem ρ hmd hr⟩ ∈ u) :
    boundQuot ⟨.neg (.L r (disjBoundList (L.map (charFormulaLower ρ))).1), by
      have hd := (disjBoundList (L.map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_neg, modalDepth_L]; have := hd.2.1; omega⟩ ∈ u := by
  induction L with
  | nil =>
    have htop := u.top_mem
    rw [BoundLindenbaum.top_eq_boundQuot] at htop
    have hbot_iff : Provable (iff (botFor (atomSet ρ)) bot) :=
      provable_of_propTaut _ fun val ↦ by simp
    have himp : Provable (imp (topFor (atomSet ρ))
        (.neg (.L r (botFor (atomSet ρ))))) :=
      provable_of_propImp2 _ _ _ (provable_T3 (AP := AP) r)
        (provable_L_imp_of_iff r hbot_iff) fun val h1 h2 ↦ by
          simp only [propEval_imp, propEval_topFor, propEval_neg, propEval_L,
            Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
          rcases h2 with h2 | h2
          · exact h2
          · rw [h1] at h2; cases h2
    exact provable_mp_of_mem himp htop
  | cons v rest ih =>
    cases rest with
    | nil =>
      exact hall v (List.mem_singleton_self v)
    | cons v₂ rest' =>
      have hv_u := hall v List.mem_cons_self
      have htail_u := ih fun w hw ↦ hall w (List.mem_cons_of_mem v hw)
      let dTail := (disjBoundList ((v₂ :: rest').map (charFormulaLower ρ))).1
      have hA4_contra : Provable (imp
          (.and (.neg (.L r (charFormulaLower ρ v).1)) (.neg (.L r dTail)))
          (.neg (.L r (or (charFormulaLower ρ v).1 dTail)))) :=
        provable_of_propImp _ _ (Provable.A4 r (charFormulaLower ρ v).1 dTail) fun val ha ↦ by
          simp only [propEval_imp, propEval_and, propEval_neg, propEval_or, propEval_L,
            Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
          cases h1 : val (.L r (charFormulaLower ρ v).1)
          · cases h2 : val (.L r dTail)
            · rcases ha with hLor | (hv | ht)
              · exact Or.inr (by simp [hLor])
              · simp [h1] at hv
              · simp [h2] at ht
            · exact Or.inl rfl
          · exact Or.inl rfl
      exact provable_mp2_of_mem hA4_contra hv_u htail_u

private lemma mem_not_M_disj_of_all {ρ : WeightedModalFormula AP}
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)} (hmd : 0 < modalDepth ρ)
    {r : NNRat} (hr : r ∈ rangeSet ρ)
    {L : List (BooleanUltrafilter (LindenbaumAlgebra ρ))}
    (hall : ∀ v ∈ L, boundQuot ⟨.neg (.M r (charFormulaLower ρ v).1),
      charFormulaLower_M_mem ρ hmd hr⟩ ∈ u) :
    boundQuot ⟨.neg (.M r (disjBoundList (L.map (charFormulaLower ρ))).1), by
      have hd := (disjBoundList (L.map (charFormulaLower ρ))).2
      refine ⟨Finset.insert_subset_iff.mpr ⟨hr, hd.1⟩, ?_, hd.2.2⟩
      rw [modalDepth_neg, modalDepth_M]; have := hd.2.1; omega⟩ ∈ u := by
  induction L with
  | nil =>
    have htop := u.top_mem
    rw [BoundLindenbaum.top_eq_boundQuot] at htop
    have hbot_iff : Provable (iff (botFor (atomSet ρ)) bot) :=
      provable_of_propTaut _ fun val ↦ by simp
    have himp : Provable (imp (topFor (atomSet ρ))
        (.neg (.M r (botFor (atomSet ρ))))) :=
      provable_of_propImp2 _ _ _ (provable_not_M_bot (AP := AP) r)
        (provable_M_imp_of_iff r hbot_iff) fun val h1 h2 ↦ by
          simp only [propEval_imp, propEval_topFor, propEval_neg, propEval_M,
            Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.not_eq_true'] at h1 h2 ⊢
          rcases h2 with h2 | h2
          · exact h2
          · rw [h1] at h2; cases h2
    exact provable_mp_of_mem himp htop
  | cons v rest ih =>
    cases rest with
    | nil =>
      exact hall v (List.mem_singleton_self v)
    | cons v₂ rest' =>
      have hv_u := hall v List.mem_cons_self
      have htail_u := ih fun w hw ↦ hall w (List.mem_cons_of_mem v hw)
      let dTail := (disjBoundList ((v₂ :: rest').map (charFormulaLower ρ))).1
      have hT5_contra : Provable (imp
          (.and (.neg (.M r (charFormulaLower ρ v).1)) (.neg (.M r dTail)))
          (.neg (.M r (or (charFormulaLower ρ v).1 dTail)))) :=
        provable_of_propImp _ _ (provable_T5 r (charFormulaLower ρ v).1 dTail) fun val ha ↦ by
          simp only [propEval_imp, propEval_and, propEval_neg, propEval_or, propEval_M,
            Bool.or_eq_true, Bool.not_eq_true'] at ha ⊢
          cases h1 : val (.M r (charFormulaLower ρ v).1)
          · cases h2 : val (.M r dTail)
            · rcases ha with hMor | (hv | ht)
              · exact Or.inr (by simp [hMor])
              · simp [h1] at hv
              · simp [h2] at ht
            · exact Or.inl rfl
          · exact Or.inl rfl
      exact provable_mp2_of_mem hT5_contra hv_u htail_u

end FiltrationAndModalLists

/-! ### Truth Lemma, Finite Model Property, Completeness, and Non-Compactness -/

section MainTheorems

variable {AP : Type*} [Nonempty AP] [DecidableEq AP]

private lemma filtrationL_nonempty_of_trans {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)} {w : NNReal}
    (htr : (filtrationWTS ρ hcons).trans u w v) : (filtrationL ρ u v).Nonempty := by
  by_contra hemp
  have hth0 := filtrationWTS_theta_of_empty ρ (hcons := hcons)
    (Finset.not_nonempty_iff_eq_empty.mp hemp)
  have hm : w ∈ (filtrationWTS ρ hcons).theta u {v} := ⟨v, rfl, htr⟩
  rw [hth0] at hm; exact hm

private lemma mem_L0_and_charFormulaLower_imp {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    (hmd : 0 < modalDepth ρ) {ψ : WeightedModalFormula AP}
    (hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH_ψ : ∀ w : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) w ψ ↔
        boundQuot ⟨ψ, hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ ∈ w)
    {u v : BooleanUltrafilter (LindenbaumAlgebra ρ)} {w : NNReal}
    (hv_sat : v ∈ truthSet (filtrationWTS ρ hcons) ψ)
    (htr : (filtrationWTS ρ hcons).trans u w v) :
    (filtrationL ρ u v).Nonempty ∧
      boundQuot ⟨.L 0 (charFormulaLower ρ v).1,
        charFormulaLower_L_mem ρ hmd (zero_mem_rangeSet ρ)⟩ ∈ u ∧
      Provable (imp (charFormulaLower ρ v).1 ψ) := by
  have hv_Lne := filtrationL_nonempty_of_trans hcons htr
  obtain ⟨q, hqL⟩ := hv_Lne
  have hqR := filtrationL_subset_rangeSet ρ hqL
  have hq_u := (mem_filtrationL_iff ρ hmd hqR).mp hqL
  have h0_u : boundQuot ⟨.L 0 (charFormulaLower ρ v).1,
      charFormulaLower_L_mem ρ hmd (zero_mem_rangeSet ρ)⟩ ∈ u :=
    provable_mp_of_mem (provable_L_imp_L0 q (charFormulaLower ρ v).1) hq_u
  have hv_mem_low : boundQuot ⟨ψ, hψ_low⟩ ∈
      restrictUltrafilter (Nat.sub_le (modalDepth ρ) 1) v := by
    rw [mem_restrictUltrafilter_iff, liftQuot_boundQuot]
    exact (hIH_ψ v).mp hv_sat
  exact ⟨⟨q, hqL⟩, h0_u,
    (BoundLindenbaum.le_boundQuot_iff _ _).mp (boundQuot_charFormula_le_of_mem hv_mem_low)⟩

private lemma filtration_split_lists {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    (hmd : 0 < modalDepth ρ) (ψ : WeightedModalFormula AP)
    (hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH_ψ : ∀ w : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) w ψ ↔
        boundQuot ⟨ψ, hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ ∈ w)
    (u : BooleanUltrafilter (LindenbaumAlgebra ρ))
    {v₀ : BooleanUltrafilter (LindenbaumAlgebra ρ)} {w₀ : NNReal}
    (hv₀_sat : v₀ ∈ truthSet (filtrationWTS ρ hcons) ψ)
    (huv₀_tr : (filtrationWTS ρ hcons).trans u w₀ v₀) :
    ∃ (E N : List (BooleanUltrafilter (LindenbaumAlgebra ρ))),
      Provable (iff (disjBoundList ((E ++ N).map (charFormulaLower ρ))).1 ψ) ∧
      N ≠ [] ∧
      (∀ v ∈ E, boundQuot ⟨.neg (.L 0 (charFormulaLower ρ v).1),
        charFormulaLower_L_mem ρ hmd (zero_mem_rangeSet ρ)⟩ ∈ u) ∧
      (∀ v ∈ N, v ∈ truthSet (filtrationWTS ρ hcons) ψ ∧ (filtrationL ρ u v).Nonempty) := by
  classical
  let satFin : Finset (BooleanUltrafilter (LindenbaumAlgebra ρ)) :=
    Set.Finite.toFinset (Set.toFinite (truthSet (filtrationWTS ρ hcons) ψ))
  let E : List (BooleanUltrafilter (LindenbaumAlgebra ρ)) :=
    (satFin.filter fun v ↦ filtrationL ρ u v = ∅).toList
  let N : List (BooleanUltrafilter (LindenbaumAlgebra ρ)) :=
    (satFin.filter fun v ↦ (filtrationL ρ u v).Nonempty).toList
  have hEN_mem : ∀ v, v ∈ E ++ N ↔ v ∈ truthSet (filtrationWTS ρ hcons) ψ := by
    intro v
    simp only [E, N, satFin, List.mem_append, Finset.mem_toList, Finset.mem_filter,
      Set.Finite.mem_toFinset]
    exact ⟨fun h ↦ h.elim And.left And.left, fun hv ↦
      if hLv : (filtrationL ρ u v).Nonempty then Or.inr ⟨hv, hLv⟩
      else Or.inl ⟨hv, Finset.not_nonempty_iff_eq_empty.mp hLv⟩⟩
  have hv₀_Lne := filtrationL_nonempty_of_trans hcons huv₀_tr
  have hN_ne : N ≠ [] := by
    intro hnil
    have hv₀N : v₀ ∈ N := by
      simp only [N, satFin, Finset.mem_toList, Finset.mem_filter, Set.Finite.mem_toFinset]
      exact ⟨hv₀_sat, hv₀_Lne⟩
    rw [hnil] at hv₀N; exact List.not_mem_nil hv₀N
  refine ⟨E, N, provable_iff_disj_charFormulaLower hcons ψ hψ_low hIH_ψ (E ++ N) hEN_mem,
    hN_ne, fun v hvE ↦ ?_, fun v hvN ↦ ?_⟩
  · simp only [E, Finset.mem_toList, Finset.mem_filter] at hvE
    have hnot0 : (0 : NNRat) ∉ filtrationL ρ u v := by simp [hvE.2]
    rw [mem_filtrationL_iff ρ hmd (zero_mem_rangeSet ρ),
      ← BooleanUltrafilter.compl_mem_iff] at hnot0
    exact hnot0
  · simpa only [N, satFin, Finset.mem_toList, Finset.mem_filter, Set.Finite.mem_toFinset] using hvN

private lemma truth_lemma_bound_L_mp {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    {r : NNRat} {ψ : WeightedModalFormula AP}
    (hφ : modalWeights (.L r ψ) ⊆ rangeSet ρ ∧ modalDepth (.L r ψ) ≤ modalDepth ρ ∧
      atomSet (.L r ψ) ⊆ allowedAtoms (atomSet ρ))
    (hr : r ∈ rangeSet ρ) (hmd : 0 < modalDepth ρ)
    (hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH_ψ : ∀ w : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) w ψ ↔
        boundQuot ⟨ψ, hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ ∈ w)
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hsat : Satisfies (filtrationWTS ρ hcons) u (.L r ψ)) :
    boundQuot ⟨.L r ψ, hφ⟩ ∈ u := by
  rw [satisfies_L_iff] at hsat
  obtain ⟨⟨w₀, v₀, hv₀_sat, huv₀_tr⟩, hbound⟩ := hsat
  obtain ⟨E, N, hiff_disj, hN_ne, he_mem, hN_prop⟩ :=
    filtration_split_lists hcons hmd ψ hψ_low hIH_ψ u hv₀_sat huv₀_tr
  have hn_mem : ∀ v ∈ N, boundQuot ⟨.L r (charFormulaLower ρ v).1,
      charFormulaLower_L_mem ρ hmd hr⟩ ∈ u := by
    intro v hvN
    obtain ⟨hv_sat, hv_Lne⟩ := hN_prop v hvN
    have hmax_th : ((filtrationL ρ u v).max' hv_Lne : NNReal) ∈
        (filtrationWTS ρ hcons).theta u (truthSet (filtrationWTS ρ hcons) ψ) :=
      (filtrationWTS ρ hcons).theta_mono (Set.singleton_subset_iff.mpr hv_sat)
        (filtrationWTS_theta_bounds ρ (hcons := hcons) hv_Lne).1
    have hr_le_max : r ≤ (filtrationL ρ u v).max' hv_Lne := NNRat.cast_le.mp (hbound _ hmax_th)
    let q := (filtrationL ρ u v).max' hv_Lne
    have hqR := filtrationL_subset_rangeSet ρ (Finset.max'_mem _ hv_Lne)
    have hq_mem := (mem_filtrationL_iff ρ hmd hqR).mp (Finset.max'_mem _ hv_Lne)
    exact provable_mp_of_mem (provable_L_mono hr_le_max (charFormulaLower ρ v).1) hq_mem
  have hdisjN := mem_L_disj_of_nonempty hmd hr hN_ne hn_mem
  have hdisjEN := mem_L_append_zero_of_mem hmd hr he_mem hdisjN
  exact provable_mp_of_mem (provable_L_imp_of_iff r hiff_disj) hdisjEN

private lemma truth_lemma_bound_L_mpr {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    {r : NNRat} {ψ : WeightedModalFormula AP}
    (hφ : modalWeights (.L r ψ) ⊆ rangeSet ρ ∧ modalDepth (.L r ψ) ≤ modalDepth ρ ∧
      atomSet (.L r ψ) ⊆ allowedAtoms (atomSet ρ))
    (hr : r ∈ rangeSet ρ) (hmd : 0 < modalDepth ρ)
    (hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH_ψ : ∀ w : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) w ψ ↔
        boundQuot ⟨ψ, hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ ∈ w)
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hLr_u : boundQuot ⟨.L r ψ, hφ⟩ ∈ u) :
    Satisfies (filtrationWTS ρ hcons) u (.L r ψ) := by
  classical
  let satFin : Finset (BooleanUltrafilter (LindenbaumAlgebra ρ)) :=
    Set.Finite.toFinset (Set.toFinite (truthSet (filtrationWTS ρ hcons) ψ))
  rw [satisfies_L_iff]
  have htheta_ne : ((filtrationWTS ρ hcons).theta u
      (truthSet (filtrationWTS ρ hcons) ψ)).Nonempty := by
    by_contra hemp
    have hemp_eq : (filtrationWTS ρ hcons).theta u
        (truthSet (filtrationWTS ρ hcons) ψ) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hemp
    let allList : List (BooleanUltrafilter (LindenbaumAlgebra ρ)) := satFin.toList
    have hall_mem : ∀ v, v ∈ allList ↔ v ∈ truthSet (filtrationWTS ρ hcons) ψ := by
      intro v; simp [allList, satFin]
    have hiff_all := provable_iff_disj_charFormulaLower hcons ψ hψ_low hIH_ψ allList hall_mem
    have hneg_all : ∀ v ∈ allList, boundQuot ⟨.neg (.L r (charFormulaLower ρ v).1),
        charFormulaLower_L_mem ρ hmd hr⟩ ∈ u := by
      intro v hvAll
      have hv_sat : v ∈ truthSet (filtrationWTS ρ hcons) ψ := (hall_mem v).mp hvAll
      have hv_Lemp : filtrationL ρ u v = ∅ := by
        by_contra hne_v
        have hv_ne := Finset.nonempty_iff_ne_empty.mpr hne_v
        have hmem_th := (filtrationWTS ρ hcons).theta_mono
          (Set.singleton_subset_iff.mpr hv_sat)
          (filtrationWTS_theta_bounds ρ (hcons := hcons) hv_ne).1
        rw [hemp_eq] at hmem_th; exact hmem_th
      have hnot0 : (0 : NNRat) ∉ filtrationL ρ u v := by simp [hv_Lemp]
      rw [mem_filtrationL_iff ρ hmd (zero_mem_rangeSet ρ),
        ← BooleanUltrafilter.compl_mem_iff, BoundLindenbaum.compl_boundQuot] at hnot0
      exact provable_mp_of_mem (provable_not_L0_imp_not_L r (charFormulaLower ρ v).1) hnot0
    have hnot_disj := mem_not_L_disj_of_all hmd hr hneg_all
    have hsym_iff : Provable (iff ψ (disjBoundList (allList.map (charFormulaLower ρ))).1) :=
      provable_of_propImp _ _ hiff_all fun val hv ↦ by
        simp only [propEval_iff, beq_iff_eq] at hv ⊢; exact hv.symm
    have himp_neg : Provable (imp
        (.neg (.L r (disjBoundList (allList.map (charFormulaLower ρ))).1))
        (.neg (.L r ψ))) :=
      provable_of_propImp _ _ (provable_L_imp_of_iff r hsym_iff) fun val ha ↦ by
        simp only [propEval_imp, propEval_neg, propEval_L, Bool.or_eq_true,
          Bool.not_eq_true'] at ha ⊢
        cases hLψ : val (.L r ψ)
        · exact Or.inr rfl
        · rcases ha with hf | hd
          · simp [hLψ] at hf
          · exact Or.inl (by simpa using hd)
    have hnLr_u : (boundQuot ⟨.L r ψ, hφ⟩)ᶜ ∈ u := by
      rw [BoundLindenbaum.compl_boundQuot]
      exact provable_mp_of_mem himp_neg hnot_disj
    exact (u.compl_mem_iff.mp hnLr_u) hLr_u
  refine ⟨htheta_ne, fun w ⟨v, hv_sat, huv_tr⟩ ↦ ?_⟩
  obtain ⟨hv_Lne', h0_u, hchar_imp_ψ⟩ :=
    mem_L0_and_charFormulaLower_imp hcons hmd hψ_low hIH_ψ hv_sat huv_tr
  have hr_u : boundQuot ⟨.L r (charFormulaLower ρ v).1, charFormulaLower_L_mem ρ hmd hr⟩ ∈ u :=
    provable_mp2_of_mem (Provable.R1 r hchar_imp_ψ) hLr_u h0_u
  have hr_L : r ∈ filtrationL ρ u v := (mem_filtrationL_iff ρ hmd hr).mpr hr_u
  have hr_le_max : (r : NNReal) ≤ ((filtrationL ρ u v).max' hv_Lne' : NNReal) :=
    NNRat.cast_le.mpr (Finset.le_max' _ _ hr_L)
  have hmax_le_w : ((filtrationL ρ u v).max' hv_Lne' : NNReal) ≤ w :=
    ((filtrationWTS_theta_bounds ρ (hcons := hcons) hv_Lne').2 w ⟨v, rfl, huv_tr⟩).1
  exact hr_le_max.trans hmax_le_w

private lemma truth_lemma_bound_M_mp {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    {r : NNRat} {ψ : WeightedModalFormula AP}
    (hφ : modalWeights (.M r ψ) ⊆ rangeSet ρ ∧ modalDepth (.M r ψ) ≤ modalDepth ρ ∧
      atomSet (.M r ψ) ⊆ allowedAtoms (atomSet ρ))
    (hr : r ∈ rangeSet ρ) (hmd : 0 < modalDepth ρ)
    (hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH_ψ : ∀ w : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) w ψ ↔
        boundQuot ⟨ψ, hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ ∈ w)
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hsat : Satisfies (filtrationWTS ρ hcons) u (.M r ψ)) :
    boundQuot ⟨.M r ψ, hφ⟩ ∈ u := by
  rw [satisfies_M_iff] at hsat
  obtain ⟨⟨w₀, v₀, hv₀_sat, huv₀_tr⟩, hbound⟩ := hsat
  obtain ⟨E, N, hiff_disj, hN_ne, he_mem, hN_prop⟩ :=
    filtration_split_lists hcons hmd ψ hψ_low hIH_ψ u hv₀_sat huv₀_tr
  have hn_mem : ∀ v ∈ N, boundQuot ⟨.M r (charFormulaLower ρ v).1,
      charFormulaLower_M_mem ρ hmd hr⟩ ∈ u := by
    intro v hvN
    obtain ⟨hv_sat, hv_Lne⟩ := hN_prop v hvN
    have hv_Mne : (filtrationM ρ u v).Nonempty := by
      by_contra hMemp
      have hfb_mem := filtrationWTS_fallback_mem ρ (hcons := hcons) hv_Lne
        (Finset.not_nonempty_iff_eq_empty.mp hMemp)
      have hfb_th := (filtrationWTS ρ hcons).theta_mono
        (Set.singleton_subset_iff.mpr hv_sat) hfb_mem
      exact not_lt_of_ge (hbound _ hfb_th) (lt_filtrationFallbackUpper ρ hr)
    have hmin_th := (filtrationWTS ρ hcons).theta_mono
      (Set.singleton_subset_iff.mpr hv_sat)
      (filtrationWTS_upper_mem ρ (hcons := hcons) hv_Lne hv_Mne)
    have hmin_le_r : (filtrationM ρ u v).min' hv_Mne ≤ r := NNRat.cast_le.mp (hbound _ hmin_th)
    let q := (filtrationM ρ u v).min' hv_Mne
    have hqR := filtrationM_subset_rangeSet ρ (Finset.min'_mem _ hv_Mne)
    have hq_mem := (mem_filtrationM_iff ρ hmd hqR).mp (Finset.min'_mem _ hv_Mne)
    exact provable_mp_of_mem (provable_M_mono hmin_le_r (charFormulaLower ρ v).1) hq_mem
  have hdisjN := mem_M_disj_of_nonempty hmd hr hN_ne hn_mem
  have hdisjEN := mem_M_append_zero_of_mem hmd hr he_mem hdisjN
  exact provable_mp_of_mem (provable_M_imp_of_iff r hiff_disj) hdisjEN

private lemma truth_lemma_bound_M_mpr {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    {r : NNRat} {ψ : WeightedModalFormula AP}
    (hφ : modalWeights (.M r ψ) ⊆ rangeSet ρ ∧ modalDepth (.M r ψ) ≤ modalDepth ρ ∧
      atomSet (.M r ψ) ⊆ allowedAtoms (atomSet ρ))
    (hr : r ∈ rangeSet ρ) (hmd : 0 < modalDepth ρ)
    (hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
      atomSet ψ ⊆ allowedAtoms (atomSet ρ))
    (hIH_ψ : ∀ w : BooleanUltrafilter (LindenbaumAlgebra ρ),
      Satisfies (filtrationWTS ρ hcons) w ψ ↔
        boundQuot ⟨ψ, hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ ∈ w)
    {u : BooleanUltrafilter (LindenbaumAlgebra ρ)}
    (hMr_u : boundQuot ⟨.M r ψ, hφ⟩ ∈ u) :
    Satisfies (filtrationWTS ρ hcons) u (.M r ψ) := by
  classical
  let satFin : Finset (BooleanUltrafilter (LindenbaumAlgebra ρ)) :=
    Set.Finite.toFinset (Set.toFinite (truthSet (filtrationWTS ρ hcons) ψ))
  rw [satisfies_M_iff]
  have htheta_ne : ((filtrationWTS ρ hcons).theta u
      (truthSet (filtrationWTS ρ hcons) ψ)).Nonempty := by
    by_contra hemp
    have hemp_eq : (filtrationWTS ρ hcons).theta u
        (truthSet (filtrationWTS ρ hcons) ψ) = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hemp
    let allList : List (BooleanUltrafilter (LindenbaumAlgebra ρ)) := satFin.toList
    have hall_mem : ∀ v, v ∈ allList ↔ v ∈ truthSet (filtrationWTS ρ hcons) ψ := by
      intro v; simp [allList, satFin]
    have hiff_all := provable_iff_disj_charFormulaLower hcons ψ hψ_low hIH_ψ allList hall_mem
    have hneg_all : ∀ v ∈ allList, boundQuot ⟨.neg (.M r (charFormulaLower ρ v).1),
        charFormulaLower_M_mem ρ hmd hr⟩ ∈ u := by
      intro v hvAll
      have hv_sat : v ∈ truthSet (filtrationWTS ρ hcons) ψ := (hall_mem v).mp hvAll
      have hv_Lemp : filtrationL ρ u v = ∅ := by
        by_contra hne_v
        have hv_ne := Finset.nonempty_iff_ne_empty.mpr hne_v
        have hmem_th := (filtrationWTS ρ hcons).theta_mono
          (Set.singleton_subset_iff.mpr hv_sat)
          (filtrationWTS_theta_bounds ρ (hcons := hcons) hv_ne).1
        rw [hemp_eq] at hmem_th; exact hmem_th
      have hnot0 : (0 : NNRat) ∉ filtrationL ρ u v := by simp [hv_Lemp]
      rw [mem_filtrationL_iff ρ hmd (zero_mem_rangeSet ρ),
        ← BooleanUltrafilter.compl_mem_iff, BoundLindenbaum.compl_boundQuot] at hnot0
      exact provable_mp_of_mem (provable_not_L0_imp_not_M r (charFormulaLower ρ v).1) hnot0
    have hnot_disj := mem_not_M_disj_of_all hmd hr hneg_all
    have hsym_iff : Provable (iff ψ (disjBoundList (allList.map (charFormulaLower ρ))).1) :=
      provable_of_propImp _ _ hiff_all fun val hv ↦ by
        simp only [propEval_iff, beq_iff_eq] at hv ⊢; exact hv.symm
    have himp_neg : Provable (imp
        (.neg (.M r (disjBoundList (allList.map (charFormulaLower ρ))).1))
        (.neg (.M r ψ))) :=
      provable_of_propImp _ _ (provable_M_imp_of_iff r hsym_iff) fun val ha ↦ by
        simp only [propEval_imp, propEval_neg, propEval_M, Bool.or_eq_true,
          Bool.not_eq_true'] at ha ⊢
        cases hMψ : val (.M r ψ)
        · exact Or.inr rfl
        · rcases ha with hf | hd
          · simp [hMψ] at hf
          · exact Or.inl (by simpa using hd)
    have hnMr_u : (boundQuot ⟨.M r ψ, hφ⟩)ᶜ ∈ u := by
      rw [BoundLindenbaum.compl_boundQuot]
      exact provable_mp_of_mem himp_neg hnot_disj
    exact (u.compl_mem_iff.mp hnMr_u) hMr_u
  refine ⟨htheta_ne, fun w ⟨v, hv_sat, huv_tr⟩ ↦ ?_⟩
  obtain ⟨hv_Lne', h0_u, hchar_imp_ψ⟩ :=
    mem_L0_and_charFormulaLower_imp hcons hmd hψ_low hIH_ψ hv_sat huv_tr
  have hr_u : boundQuot ⟨.M r (charFormulaLower ρ v).1, charFormulaLower_M_mem ρ hmd hr⟩ ∈ u :=
    provable_mp2_of_mem (Provable.R1' r hchar_imp_ψ) hMr_u h0_u
  have hr_M : r ∈ filtrationM ρ u v := (mem_filtrationM_iff ρ hmd hr).mpr hr_u
  have hv_Mne : (filtrationM ρ u v).Nonempty := ⟨r, hr_M⟩
  have hw_le := ((filtrationWTS_theta_bounds ρ (hcons := hcons) hv_Lne').2 w ⟨v, rfl, huv_tr⟩).2
  rw [dite_eq_left_of_eq_true (eq_true hv_Mne)] at hw_le
  have hmin_le_r : ((filtrationM ρ u v).min' hv_Mne : NNReal) ≤ (r : NNReal) :=
    NNRat.cast_le.mpr (Finset.min'_le _ _ hr_M)
  exact hw_le.trans hmin_le_r

/-- Truth Lemma on bounded Lindenbaum formulae: for any consistent formula `ρ`, any formula `φ`
in the bounded language of `LindenbaumAlgebra ρ`, and any ultrafilter `u : BooleanUltrafilter
(LindenbaumAlgebra ρ)`, `ℳ_ρ, u ⊨ φ ↔ h(φ) ∈ u`. -/
theorem truth_lemma_bound {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    (φ : WeightedModalFormula AP)
    (hφ : modalWeights φ ⊆ rangeSet ρ ∧ modalDepth φ ≤ modalDepth ρ ∧
      atomSet φ ⊆ allowedAtoms (atomSet ρ))
    (u : BooleanUltrafilter (LindenbaumAlgebra ρ)) :
    Satisfies (filtrationWTS ρ hcons) u φ ↔ boundQuot ⟨φ, hφ⟩ ∈ u := by
  induction φ generalizing u with
  | atom p =>
    have hp : p ∈ atomSet ρ := by
      have hsub := hφ.2.2
      rw [allowedAtoms_atomSet] at hsub
      exact hsub (Finset.mem_singleton_self p)
    simp only [satisfies_atom, filtrationWTS, filtrationLabel, Set.mem_ofPred_eq]
    exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hp, h⟩⟩
  | neg ψ ih =>
    have h1 := ih hφ u
    have h2 : boundQuot ⟨.neg ψ, hφ⟩ = (boundQuot ⟨ψ, hφ⟩)ᶜ :=
      (BoundLindenbaum.compl_boundQuot ⟨ψ, hφ⟩).symm
    rw [satisfies_neg, h1, h2, BooleanUltrafilter.compl_mem_iff]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    have h1 : modalWeights ψ₁ ⊆ rangeSet ρ ∧ modalDepth ψ₁ ≤ modalDepth ρ ∧
        atomSet ψ₁ ⊆ allowedAtoms (atomSet ρ) :=
      ⟨(Finset.union_subset_iff.mp hφ.1).1, (max_le_iff.mp hφ.2.1).1,
        (Finset.union_subset_iff.mp hφ.2.2).1⟩
    have h2 : modalWeights ψ₂ ⊆ rangeSet ρ ∧ modalDepth ψ₂ ≤ modalDepth ρ ∧
        atomSet ψ₂ ⊆ allowedAtoms (atomSet ρ) :=
      ⟨(Finset.union_subset_iff.mp hφ.1).2, (max_le_iff.mp hφ.2.1).2,
        (Finset.union_subset_iff.mp hφ.2.2).2⟩
    have heq : boundQuot ⟨.and ψ₁ ψ₂, hφ⟩ = boundQuot ⟨ψ₁, h1⟩ ⊓ boundQuot ⟨ψ₂, h2⟩ :=
      (BoundLindenbaum.inf_boundQuot ⟨ψ₁, h1⟩ ⟨ψ₂, h2⟩).symm
    rw [satisfies_and, ih₁ h1 u, ih₂ h2 u, heq, BooleanUltrafilter.inf_mem_iff]
  | L r ψ ih =>
    have hr : r ∈ rangeSet ρ := (Finset.insert_subset_iff.mp hφ.1).1
    have hmd : 0 < modalDepth ρ := by have := hφ.2.1; rw [modalDepth_L] at this; omega
    have hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
        atomSet ψ ⊆ allowedAtoms (atomSet ρ) :=
      ⟨(Finset.insert_subset_iff.mp hφ.1).2,
        by have := hφ.2.1; rw [modalDepth_L] at this; omega, hφ.2.2⟩
    have hIH_ψ := fun w ↦ ih ⟨hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ w
    exact ⟨truth_lemma_bound_L_mp hcons hφ hr hmd hψ_low hIH_ψ,
      truth_lemma_bound_L_mpr hcons hφ hr hmd hψ_low hIH_ψ⟩
  | M r ψ ih =>
    have hr : r ∈ rangeSet ρ := (Finset.insert_subset_iff.mp hφ.1).1
    have hmd : 0 < modalDepth ρ := by have := hφ.2.1; rw [modalDepth_M] at this; omega
    have hψ_low : modalWeights ψ ⊆ rangeSet ρ ∧ modalDepth ψ ≤ modalDepth ρ - 1 ∧
        atomSet ψ ⊆ allowedAtoms (atomSet ρ) :=
      ⟨(Finset.insert_subset_iff.mp hφ.1).2,
        by have := hφ.2.1; rw [modalDepth_M] at this; omega, hφ.2.2⟩
    have hIH_ψ := fun w ↦ ih ⟨hψ_low.1, hψ_low.2.1.trans (Nat.sub_le _ _), hψ_low.2.2⟩ w
    exact ⟨truth_lemma_bound_M_mp hcons hφ hr hmd hψ_low hIH_ψ,
      truth_lemma_bound_M_mpr hcons hφ hr hmd hψ_low hIH_ψ⟩

/-- Truth Lemma: for any consistent formula `ρ`, any `φ ∈ ℒ[ρ]`, and any ultrafilter `u` on
`LindenbaumAlgebra ρ`, `ℳ_ρ, u ⊨ φ ↔ h(φ) ∈ u`. -/
theorem truth_lemma {ρ : WeightedModalFormula AP} (hcons : IsConsistent ρ)
    {φ : WeightedModalFormula AP} (hφ : inLanguage ρ φ)
    (u : BooleanUltrafilter (LindenbaumAlgebra ρ)) :
    Satisfies (filtrationWTS ρ hcons) u φ ↔ boundQuot (toBoundFormula φ hφ) ∈ u :=
  truth_lemma_bound hcons φ ((boundFormula_mem_iff_inLanguage ρ φ).mpr hφ) u

end MainTheorems

section CompletenessAndNonCompactness

/-- Finite Model Property: every consistent formula `φ` is satisfied at some state of a finite
weighted transition system (without any `DecidableEq AP` requirement). -/
theorem finite_model_property.{u, v} {AP : Type v} [Nonempty AP] {φ : WeightedModalFormula AP}
    (hcons : IsConsistent φ) :
    ∃ (S : Type (max u v)) (_ : Fintype S) (M : WeightedTransitionSystem AP S) (s : S),
      Satisfies M s φ := by
  classical
  have hne : boundQuot (toBoundFormula φ (inLanguage_self φ)) ≠ (⊥ : LindenbaumAlgebra φ) :=
    fun hbot ↦ hcons ((BoundLindenbaum.boundQuot_eq_bot_iff _).mp hbot)
  obtain ⟨u₀, hu₀⟩ := exists_ultrafilter_mem_of_ne_bot hne
  let ftype₀ : Fintype (BooleanUltrafilter (LindenbaumAlgebra φ)) := Fintype.ofFinite _
  let ftype : Fintype (ULift.{u} (BooleanUltrafilter (LindenbaumAlgebra φ))) := inferInstance
  exact ⟨ULift.{u} (BooleanUltrafilter (LindenbaumAlgebra φ)), ftype,
    (filtrationWTS φ hcons).ulift.{u}, ULift.up u₀,
    (satisfies_ulift (filtrationWTS φ hcons) u₀ φ).mpr
      ((truth_lemma hcons (inLanguage_self φ) u₀).mpr hu₀)⟩

/-- Completeness Theorem: every formula valid over WTSs in universe `max u v` (in particular,
over all WTSs in `Type v` when `u = 0`) is provable in the Hilbert calculus. -/
theorem completeness.{u, v} {AP : Type v} [Nonempty AP] {φ : WeightedModalFormula AP}
    (hvalid : IsValid.{max u v, v} φ) : Provable φ := by
  by_contra hnprov
  have hcons_neg : IsConsistent (.neg φ) := by
    intro hnn
    apply hnprov
    exact provable_of_propImp _ _ hnn fun val hv ↦ by
      simp only [propEval_neg, Bool.not_eq_true'] at hv
      cases hφv : propEval val φ
      · simp [hφv] at hv
      · rfl
  obtain ⟨S, _, M, s, hsat_neg⟩ := finite_model_property.{u, v} hcons_neg
  exact hsat_neg (hvalid S M s)

/-- Soundness and Completeness equivalence: `⊢ φ ↔ ⊨ φ`. -/
theorem provable_iff_isValid.{u, v} {AP : Type v} [Nonempty AP] (φ : WeightedModalFormula AP) :
    Provable φ ↔ IsValid.{max u v, v} φ :=
  ⟨soundness.{max u v, v}, completeness.{u, v}⟩

/-- Non-Compactness Theorem: for any atomic proposition type `AP` with `[Nonempty AP]`, there
exists an infinite set of formulae `Φ` such that every finite subset of `Φ` is satisfiable in a
WTS, whereas `Φ` itself admits no model. -/
theorem non_compact.{u, v} (AP : Type v) [Nonempty AP] :
    ∃ Φ : Set (WeightedModalFormula AP),
      Φ.Infinite ∧
      (∀ Δ : Finset (WeightedModalFormula AP), (↑Δ : Set (WeightedModalFormula AP)) ⊆ Φ →
        IsSetSatisfiable.{u, v} (↑Δ : Set (WeightedModalFormula AP))) ∧
      ¬ IsSetSatisfiable.{u, v} Φ := by
  let p₀ : AP := Classical.arbitrary AP
  let φ₀ : WeightedModalFormula AP := .atom p₀
  let Φ : Set (WeightedModalFormula AP) :=
    {ψ | ∃ q : NNRat, q < 1 ∧ ψ = .L q φ₀} ∪ {.neg (.L 1 φ₀)}
  refine ⟨Φ, ?_, ?_, ?_⟩
  · let f : ℕ → WeightedModalFormula AP := fun n ↦
      .L ((1 : NNRat) / ((n + 2 : ℕ) : NNRat)) φ₀
    have hf_inj : Function.Injective f := by
      intro m n hmn
      injection hmn with hq _
      have hq' : ((1 : ℚ) / ((m + 2 : ℕ) : ℚ)) = ((1 : ℚ) / ((n + 2 : ℕ) : ℚ)) := by
        simpa [NNRat.coe_div] using congrArg (fun x : NNRat ↦ (x : ℚ)) hq
      have hm_pos : ((m + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have hn_pos : ((n + 2 : ℕ) : ℚ) ≠ 0 := by positivity
      have heq_q : ((m + 2 : ℕ) : ℚ) = ((n + 2 : ℕ) : ℚ) := by
        field_simp at hq'
        linarith
      have heq_nat : m + 2 = n + 2 := Nat.cast_injective heq_q
      omega
    have hf_mem : Set.range f ⊆ Φ := by
      rintro _ ⟨n, rfl⟩
      refine Or.inl ⟨(1 : NNRat) / ((n + 2 : ℕ) : NNRat), ?_, rfl⟩
      have hlt_q : ((1 : ℚ) / ((n + 2 : ℕ) : ℚ)) < 1 := by
        rw [div_lt_one (by positivity)]
        exact_mod_cast (by omega : 1 < n + 2)
      exact_mod_cast hlt_q
    exact (Set.infinite_range_of_injective hf_inj).mono hf_mem
  · classical
    intro Δ hΔ
    let extractWeight : WeightedModalFormula AP → Finset NNRat
      | .L q _ => if q < 1 then {q} else ∅
      | _ => ∅
    let qs : Finset NNRat := Δ.biUnion extractWeight
    have hqs_lt : ∀ q ∈ qs, q < 1 := by
      intro q hq
      simp only [qs, Finset.mem_biUnion] at hq
      obtain ⟨ψ, -, hmem_q⟩ := hq
      cases ψ with
      | L q' χ =>
        dsimp only [extractWeight] at hmem_q
        split_ifs at hmem_q with hq'
        · simp only [Finset.mem_singleton] at hmem_q
          rwa [hmem_q]
        · simp at hmem_q
      | _ => simp [extractWeight] at hmem_q
    let w : NNRat :=
      if hne : qs.Nonempty then (qs.max' hne + 1) / 2 else (1 : NNRat) / 2
    have hw_lt : w < 1 := by
      dsimp only [w]
      split_ifs with hne
      · have hmr : (qs.max' hne : ℚ) < 1 := hqs_lt _ (Finset.max'_mem _ hne)
        have hlt_rat : (((qs.max' hne + 1) / 2 : NNRat) : ℚ) < 1 := by
          push_cast; linarith
        exact hlt_rat
      · norm_num
    have hq_le_w : ∀ q ∈ qs, q ≤ w := by
      intro q hq
      have hne : qs.Nonempty := ⟨q, hq⟩
      dsimp only [w]
      rw [dite_eq_left_of_eq_true (eq_true hne)]
      have hq_le_max : (q : ℚ) ≤ (qs.max' hne : ℚ) := Finset.le_max' _ _ hq
      have hmr : (qs.max' hne : ℚ) < 1 := hqs_lt _ (Finset.max'_mem _ hne)
      have hle_rat : (q : ℚ) ≤ (((qs.max' hne + 1) / 2 : NNRat) : ℚ) := by
        push_cast; linarith
      exact hle_rat
    let M : WeightedTransitionSystem AP (ULift.{u} PUnit) :=
      { nonempty := ⟨ULift.up PUnit.unit⟩
        trans := fun _ wt _ ↦ wt = (w : NNReal)
        label := fun _ ↦ {p₀} }
    refine ⟨ULift.{u} PUnit, M, ULift.up PUnit.unit, fun ψ hψΔ ↦ ?_⟩
    rcases hΔ hψΔ with ⟨q, hq1, rfl⟩ | hneg1
    · rw [satisfies_L_iff]
      have hq_mem : q ∈ qs := by
        refine Finset.mem_biUnion.mpr ⟨.L q φ₀, hψΔ, ?_⟩
        simp [extractWeight, hq1]
      refine ⟨⟨(w : NNReal), ULift.up PUnit.unit, by simp [M, φ₀], rfl⟩, fun wt hwt ↦ ?_⟩
      rcases hwt with ⟨_, -, rfl⟩
      exact NNRat.cast_le.mpr (hq_le_w q hq_mem)
    · rw [Set.mem_singleton_iff] at hneg1
      subst hneg1
      rw [satisfies_neg, satisfies_L_iff]
      rintro ⟨-, hbound⟩
      have hle1 := hbound (w : NNReal) ⟨ULift.up PUnit.unit, by simp [M, φ₀], rfl⟩
      have hlt1 : (w : NNReal) < ((1 : NNRat) : NNReal) := NNRat.cast_lt.mpr hw_lt
      exact not_lt_of_ge hle1 hlt1
  · rintro ⟨S, M, s, hsat_all⟩
    have hneg1 : ¬ Satisfies M s (.L 1 φ₀) := by
      have h := hsat_all (.neg (.L 1 φ₀)) (Or.inr (Set.mem_singleton _))
      rwa [satisfies_neg] at h
    have h0 : Satisfies M s (.L 0 φ₀) :=
      hsat_all (.L 0 φ₀) (Or.inl ⟨0, by norm_num, rfl⟩)
    rw [satisfies_L_iff] at h0
    refine hneg1 (satisfies_L_iff.mpr ⟨h0.1, fun wt hwt ↦ ?_⟩)
    by_contra hlt1
    rw [not_le] at hlt1
    have hlt_real : (wt : ℝ) < (1 : ℝ) := by exact_mod_cast hlt1
    obtain ⟨q_rat, hwt_lt_q, hq_lt_1⟩ := exists_rat_btwn hlt_real
    have hq_nonneg : (0 : ℚ) ≤ q_rat := by
      have h0_lt : (0 : ℝ) < (q_rat : ℝ) := lt_of_le_of_lt wt.2 hwt_lt_q
      exact Rat.cast_nonneg.mp h0_lt.le
    let q : NNRat := ⟨q_rat, hq_nonneg⟩
    have hq_lt_one : q < 1 := by
      change (q_rat : ℚ) < 1
      exact Rat.cast_lt.mp (by simpa using hq_lt_1)
    have hsat_q : Satisfies M s (.L q φ₀) :=
      hsat_all (.L q φ₀) (Or.inl ⟨q, hq_lt_one, rfl⟩)
    have hq_le_wt : (q : NNReal) ≤ wt := (satisfies_L_iff.mp hsat_q).2 wt hwt
    have hq_le_real : (q_rat : ℝ) ≤ (wt : ℝ) := by exact_mod_cast hq_le_wt
    exact not_lt_of_ge hq_le_real hwt_lt_q

end CompletenessAndNonCompactness

end WeightedModalFormula

end Papers.arxiv_1703_03346
