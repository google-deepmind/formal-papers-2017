module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Droste, Werner Kuich, "Weighted
   omega-Restricted One Counter Automata", arXiv:1701.08703, https://arxiv.org/abs/1701.08703,
   DOI: https://doi.org/10.23638/LMCS-14(1:21)2018. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1701_08703.RocAutomata

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Reduction of 1-Symbol Weighted ω-Pushdown Automata to ω-Roc Automata

This module formalizes the Remark in Section 3 (`main.tex:710-717`) of Manfred Droste and
Werner Kuich, *Weighted omega-Restricted One Counter Automata* (`arXiv:1701.08703`, LMCS
14(1:21), 2018): for any 1-symbol `S'`-`ω`-pushdown automaton `A` (with `0, 1 ∈ S'`), there
exists an `S'`-`ω`-roc automaton `C` with the same behavior `‖C‖ = ‖A‖` (following the state-
doubling push-splitting construction of Kuich–Salomaa [88, Thm. 13.28]).

## Main results

- `exists_equiv_omegaRocAutomaton_of_unitPushdown`: Section 3 Remark (`main.tex:710-717`) for
  pushdown alphabet `Unit`.
- `exists_equiv_omegaRocAutomaton_of_uniquePushdown`: Section 3 Remark (`main.tex:710-717`) for
  any one-element pushdown alphabet `Γ` (`[Unique Γ]`).
-/

public section

namespace Papers.arxiv_1701_08703

universe u v w

/-! ### 1-symbol pushdown blocks and elementary step-reduction combinatorics -/

section StepReduceBasics

variable {S : Type w} [Semiring S]

/-- Transition family `r ↦ M_{[()], [()]^r}` of a 1-symbol pushdown matrix. -/
private def unitPushStep {n : ℕ} (M : PushdownMatrix S n Unit) (r : ℕ) :
    Matrix (Fin n) (Fin n) S :=
  M.toFun [()] (List.replicate r ())

/-- Counter-indexed block matrix induced by a 1-symbol pushdown transition family `step`. -/
private def unitBlock {n : ℕ} (step : ℕ → Matrix (Fin n) (Fin n) S) :
    ℕ → ℕ → Matrix (Fin n) (Fin n) S
  | 0, _ => 0
  | ℓ + 1, j => if ℓ ≤ j then step (j - ℓ) else 0

private theorem pushdown_unit_toFun_eq {n : ℕ} (M : PushdownMatrix S n Unit)
    (π₁ π₂ : List Unit) :
    M.toFun π₁ π₂ = unitBlock (unitPushStep M) π₁.length π₂.length := by
  cases π₁ with
  | nil =>
    rw [M.toFun_nil]
    rfl
  | cons p π' =>
    cases p
    simp only [List.length_cons, unitBlock]
    by_cases hle : π'.length ≤ π₂.length
    · simp only [hle, ↓reduceIte]
      have hπ₂ : π₂ = List.replicate (π₂.length - π'.length) () ++ π' := by
        apply listUnitEquivNat.injective
        simp only [listUnitEquivNat_apply, List.length_append, List.length_replicate]
        omega
      conv_lhs => rw [hπ₂]
      exact M.toFun_cons_append () (List.replicate (π₂.length - π'.length) ()) π'
    · simp only [hle, ↓reduceIte]
      rw [M.pushdown_rule]
      dsimp only
      have hnot : ¬ ∃ π : List Unit, π₂ = π ++ π' := by
        rintro ⟨π, hπ⟩
        have := congrArg List.length hπ
        rw [List.length_append] at this
        omega
      simp only [hnot, ↓reduceDIte]

private theorem exists_maxPush_of_unitPushdown {n : ℕ} (M : PushdownMatrix S n Unit) :
    ∃ R : ℕ, ∀ r > R, unitPushStep M r = 0 := by
  classical
  have hfin := M.finite_support ()
  let R := (hfin.toFinset.image List.length).sup id
  refine ⟨R, fun r hr ↦ ?_⟩
  by_contra hne
  have hmem : List.replicate r () ∈ hfin.toFinset := by
    rw [Set.Finite.mem_toFinset]
    exact hne
  have hle : r ≤ R := by
    have himg : r ∈ hfin.toFinset.image List.length :=
      Finset.mem_image.mpr ⟨List.replicate r (), hmem, List.length_replicate⟩
    exact Finset.le_sup (f := id) himg
  omega

/-- Weight of a finite state-height path encoded as a list of intermediate vertices. -/
private def listPathWeight {n : ℕ} (M : ℕ → ℕ → Matrix (Fin n) (Fin n) S)
    (src dst : ℕ × Fin n) : List (ℕ × Fin n) → S
  | [] => M src.1 dst.1 src.2 dst.2
  | x :: xs => M src.1 x.1 src.2 x.2 * listPathWeight M x dst xs

/-- State-doubling 1-step reduction eliminating transitions of push length `R + 1` (`R ≥ 2`). -/
private def stepReduce {n : ℕ} (R : ℕ) (step : ℕ → Matrix (Fin n) (Fin n) S) (r : ℕ) :
    Matrix (Fin (n + n)) (Fin (n + n)) S :=
  Matrix.of fun i j ↦
    if hi : i.1 < n then
      if hj : j.1 < n then
        if r = R + 1 then 0 else step r ⟨i.1, hi⟩ ⟨j.1, hj⟩
      else
        if r = R then step (R + 1) ⟨i.1, hi⟩ ⟨j.1 - n, by omega⟩ else 0
    else
      if hj : j.1 < n then
        if r = 2 ∧ i.1 - n = j.1 then 1 else 0
      else 0

private theorem stepReduce_eq_zero_of_gt {n : ℕ} {R : ℕ} (hR : 2 ≤ R)
    {step : ℕ → Matrix (Fin n) (Fin n) S} (hstep : ∀ r > R + 1, step r = 0)
    {r : ℕ} (hr : r > R) :
    stepReduce R step r = 0 := by
  ext i j
  dsimp only [stepReduce, Matrix.of_apply, Matrix.zero_apply]
  by_cases hi : i.1 < n
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < n
    · simp only [hj, ↓reduceDIte]
      by_cases h1 : r = R + 1
      · simp [h1]
      · simp only [h1, ↓reduceIte]
        rw [hstep r (by omega)]; rfl
    · have hne : r ≠ R := by omega
      simp [hj, hne]
  · simp only [hi, ↓reduceDIte]
    by_cases hj : j.1 < n
    · have hne : r ≠ 2 := by omega
      simp [hj, hne]
    · simp [hj]

private theorem stepReduce_mem {n : ℕ} {S' : Set S} (h0 : (0 : S) ∈ S') (h1 : (1 : S) ∈ S')
    (R : ℕ) {step : ℕ → Matrix (Fin n) (Fin n) S} (hmem : ∀ r i j, step r i j ∈ S')
    (r : ℕ) (i j : Fin (n + n)) :
    stepReduce R step r i j ∈ S' := by
  dsimp only [stepReduce, Matrix.of_apply]
  split_ifs
  · exact h0
  · exact hmem r _ _
  · exact hmem (R + 1) _ _
  · exact h0
  · exact h1
  · exact h0
  · exact h0

private def embedV {n : ℕ} (v : ℕ × Fin n) : ℕ × Fin (n + n) :=
  (v.1, ⟨v.2.1, by omega⟩)

private theorem embedV_mk {n : ℕ} (v : ℕ × Fin (n + n)) (hv : v.2.1 < n) :
    embedV (v.1, ⟨v.2.1, hv⟩) = v :=
  Prod.ext rfl (Fin.ext rfl)

/-- Atomic predicate for a maximal push jump of height increment `R` (push length `R + 1`). -/
private def isJump {n : ℕ} (R : ℕ) (a b : ℕ × Fin n) : Prop :=
  1 ≤ a.1 ∧ b.1 = a.1 + R

private instance {n : ℕ} (R : ℕ) (a b : ℕ × Fin n) : Decidable (isJump R a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- A step `(a, b)` in the state-doubled automaton is reduced (may carry a nonzero weight). -/
private def IsReducedStep {n : ℕ} (R : ℕ) (a b : ℕ × Fin (n + n)) : Prop :=
  if a.2.1 < n then
    if b.2.1 < n then ¬ (1 ≤ a.1 ∧ b.1 = a.1 + R)
    else 1 ≤ a.1 ∧ b.1 = a.1 + R - 1
  else
    1 ≤ a.1 ∧ b.1 = a.1 + 1 ∧ b.2.1 + n = a.2.1

private theorem unitBlock_stepReduce_eq_zero_of_not_reduced {n : ℕ} {R : ℕ}
    (step : ℕ → Matrix (Fin n) (Fin n) S) {a b : ℕ × Fin (n + n)}
    (h : ¬ IsReducedStep R a b) :
    unitBlock (stepReduce R step) a.1 b.1 a.2 b.2 = 0 := by
  unfold IsReducedStep at h
  rcases a with ⟨ℓ₁, i⟩
  rcases b with ⟨ℓ₂, j⟩
  dsimp only at h ⊢
  cases ℓ₁ with
  | zero => rfl
  | succ ℓ =>
    unfold unitBlock
    by_cases hle : ℓ ≤ ℓ₂
    · simp only [hle, ↓reduceIte, stepReduce, Matrix.of_apply]
      by_cases hi : i.1 < n
      · simp only [hi, ↓reduceIte, ↓reduceDIte] at h ⊢
        by_cases hj : j.1 < n
        · simp only [hj, ↓reduceIte, ↓reduceDIte] at h ⊢
          push Not at h
          have hsub : ℓ₂ - ℓ = R + 1 := by omega
          simp [hsub]
        · simp only [hj, ↓reduceIte, ↓reduceDIte] at h ⊢
          have hne : ℓ₂ - ℓ ≠ R := by omega
          simp [hne]
      · simp only [hi, ↓reduceIte, ↓reduceDIte] at h ⊢
        by_cases hj : j.1 < n
        · simp only [hj, ↓reduceDIte]
          have hnot : ¬ (ℓ₂ - ℓ = 2 ∧ i.1 - n = j.1) := by omega
          simp [hnot]
        · simp [hj]
    · simp [hle]

private theorem unitBlock_stepReduce_normal {n : ℕ} {R : ℕ}
    (step : ℕ → Matrix (Fin n) (Fin n) S) (a b : ℕ × Fin n)
    (hnot : ¬ isJump R a b) :
    unitBlock (stepReduce R step) (embedV a).1 (embedV b).1 (embedV a).2 (embedV b).2 =
      unitBlock step a.1 b.1 a.2 b.2 := by
  unfold isJump at hnot
  rcases a with ⟨ℓ₁, i⟩
  rcases b with ⟨ℓ₂, j⟩
  cases ℓ₁ with
  | zero => rfl
  | succ ℓ =>
    unfold unitBlock
    by_cases hle : ℓ ≤ ℓ₂
    · have hne : ℓ₂ - ℓ ≠ R + 1 := by omega
      simp [embedV, hle, stepReduce, i.2, j.2, hne]
    · simp [embedV, hle]

private theorem unitBlock_stepReduce_jump_first {n : ℕ} {R : ℕ} (hR : 2 ≤ R)
    (step : ℕ → Matrix (Fin n) (Fin n) S) (a b : ℕ × Fin n)
    (hj : isJump R a b) :
    unitBlock (stepReduce R step) (embedV a).1 (a.1 + R - 1) (embedV a).2 ⟨n + b.2.1, by omega⟩ =
      unitBlock step a.1 b.1 a.2 b.2 := by
  rcases hj with ⟨ha, hb⟩
  rcases a with ⟨ℓ₁, i⟩
  rcases b with ⟨ℓ₂, j⟩
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ℓ₁ ≠ 0)
  dsimp only at hb ⊢
  subst hb
  unfold unitBlock
  have h1 : ℓ ≤ ℓ + 1 + R - 1 := by omega
  have h2 : ℓ ≤ ℓ + 1 + R := by omega
  have hsub1 : ℓ + 1 + R - 1 - ℓ = R := by omega
  have hsub2 : ℓ + 1 + R - ℓ = R + 1 := by omega
  have hnotj : ¬ (n + j.1 < n) := by omega
  simp only [embedV, h1, h2, hsub1, hsub2, ↓reduceIte, stepReduce, Matrix.of_apply,
    i.2, hnotj, ↓reduceDIte, Nat.add_sub_cancel_left]

private theorem unitBlock_stepReduce_jump_second {n : ℕ} {R : ℕ} (hR : 2 ≤ R)
    (step : ℕ → Matrix (Fin n) (Fin n) S) (ℓ : ℕ) (hℓ : 1 ≤ ℓ) (j : Fin n) :
    unitBlock (stepReduce R step) (ℓ + R - 1) (ℓ + R) ⟨n + j.1, by omega⟩ ⟨j.1, by omega⟩ = 1 := by
  obtain ⟨k, hk⟩ : ∃ k, ℓ + R - 1 = k + 1 := ⟨ℓ + R - 2, by omega⟩
  rw [hk]
  unfold unitBlock
  have hle : k ≤ ℓ + R := by omega
  have hsub : ℓ + R - k = 2 := by omega
  have hnoti : ¬ (n + j.1 < n) := by omega
  simp [hle, hsub, stepReduce, hnoti, j.2]

private def IsReducedChain {n : ℕ} (R : ℕ) (src dst : ℕ × Fin (n + n)) :
    List (ℕ × Fin (n + n)) → Prop
  | [] => IsReducedStep R src dst
  | x :: xs => IsReducedStep R src x ∧ IsReducedChain R x dst xs

private theorem listPathWeight_eq_zero_of_not_reduced {n : ℕ} {R : ℕ}
    (step : ℕ → Matrix (Fin n) (Fin n) S) :
    ∀ (src dst : ℕ × Fin (n + n)) (l : List (ℕ × Fin (n + n))),
      ¬ IsReducedChain R src dst l →
      listPathWeight (unitBlock (stepReduce R step)) src dst l = 0
  | src, dst, [], h => unitBlock_stepReduce_eq_zero_of_not_reduced step h
  | src, dst, x :: xs, h => by
    unfold IsReducedChain at h
    unfold listPathWeight
    by_cases hs : IsReducedStep R src x
    · have hxs : ¬ IsReducedChain R x dst xs := fun hx ↦ h ⟨hs, hx⟩
      rw [listPathWeight_eq_zero_of_not_reduced step x dst xs hxs, mul_zero]
    · rw [unitBlock_stepReduce_eq_zero_of_not_reduced step hs, zero_mul]

private def expandList {n : ℕ} (R : ℕ) (src dst : ℕ × Fin n) :
    List (ℕ × Fin n) → List (ℕ × Fin (n + n))
  | [] =>
    if isJump R src dst then [(src.1 + R - 1, ⟨n + dst.2.1, by omega⟩)] else []
  | x :: xs =>
    (if isJump R src x then [(src.1 + R - 1, ⟨n + x.2.1, by omega⟩)] else []) ++
      embedV x :: expandList R x dst xs

private def contractList {n : ℕ} : List (ℕ × Fin (n + n)) → List (ℕ × Fin n)
  | [] => []
  | x :: xs => if hx : x.2.1 < n then (x.1, ⟨x.2.1, hx⟩) :: contractList xs else contractList xs

private theorem expandList_isReduced {n : ℕ} {R : ℕ} (hR : 2 ≤ R) :
    ∀ (src dst : ℕ × Fin n) (l : List (ℕ × Fin n)),
      IsReducedChain R (embedV src) (embedV dst) (expandList R src dst l)
  | src, dst, [] => by
    unfold expandList
    by_cases h : isJump R src dst
    · simp only [h, ↓reduceIte, IsReducedChain, IsReducedStep, embedV]
      have hnot : ¬ (n + dst.2.1 < n) := by omega
      have h1 : 1 ≤ src.1 := h.1
      have h2 : dst.1 = src.1 + R := h.2
      simp only [src.2.2, hnot, ↓reduceIte]
      refine ⟨⟨h1, trivial⟩, ⟨by omega, by omega, by omega⟩⟩
    · simp only [h, ↓reduceIte, IsReducedChain, IsReducedStep, embedV, src.2.2, dst.2.2]
      exact h
  | src, dst, x :: xs => by
    unfold expandList
    have ih := expandList_isReduced hR x dst xs
    by_cases h : isJump R src x
    · simp only [h, ↓reduceIte, List.singleton_append, IsReducedChain]
      have hnot : ¬ (n + x.2.1 < n) := by omega
      have h1 : 1 ≤ src.1 := h.1
      have h2 : x.1 = src.1 + R := h.2
      refine ⟨?_, ?_, ih⟩
      · unfold IsReducedStep embedV
        simp only [src.2.2, hnot, ↓reduceIte]
        exact ⟨h1, trivial⟩
      · unfold IsReducedStep embedV
        simp only [hnot, ↓reduceIte]
        exact ⟨by omega, by omega, by omega⟩
    · simp only [h, ↓reduceIte, List.nil_append, IsReducedChain]
      refine ⟨?_, ih⟩
      unfold IsReducedStep embedV
      simp only [src.2.2, x.2.2, ↓reduceIte]
      exact h

private theorem contractList_expandList {n : ℕ} (R : ℕ) :
    ∀ (src dst : ℕ × Fin n) (l : List (ℕ × Fin n)),
      contractList (expandList R src dst l) = l
  | src, dst, [] => by
    unfold expandList
    by_cases h : isJump R src dst
    · have hnot : ¬ (n + dst.2.1 < n) := by omega
      simp [h, contractList, hnot]
    · simp [h, contractList]
  | src, dst, x :: xs => by
    unfold expandList
    have ih := contractList_expandList R x dst xs
    by_cases h : isJump R src x
    · have hnot : ¬ (n + x.2.1 < n) := by omega
      simp [h, contractList, hnot, embedV, x.2.2, ih]
    · simp [h, contractList, embedV, x.2.2, ih]

private theorem expandList_contractList {n : ℕ} {R : ℕ} (hR : 2 ≤ R) :
    ∀ (k : ℕ) (src dst : ℕ × Fin n) (l' : List (ℕ × Fin (n + n))),
      l'.length ≤ k →
      IsReducedChain R (embedV src) (embedV dst) l' →
      expandList R src dst (contractList l') = l'
  | 0, src, dst, l', hlen, hred => by
    have hnil : l' = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    unfold IsReducedChain IsReducedStep at hred
    simp only [embedV, src.2.2, dst.2.2, ↓reduceIte] at hred
    have hnot : ¬ isJump R src dst := hred
    simp [contractList, expandList, hnot]
  | k + 1, src, dst, [], _, hred => by
    unfold IsReducedChain IsReducedStep at hred
    simp only [embedV, src.2.2, dst.2.2, ↓reduceIte] at hred
    have hnot : ¬ isJump R src dst := hred
    simp [contractList, expandList, hnot]
  | k + 1, src, dst, x :: xs, hlen, hred => by
    rcases hred with ⟨hx_step, hxs_red⟩
    by_cases hx : x.2.1 < n
    · set x₀ : ℕ × Fin n := (x.1, ⟨x.2.1, hx⟩)
      have hxe : embedV x₀ = x := embedV_mk x hx
      unfold IsReducedStep at hx_step
      simp only [embedV, src.2.2, hx, ↓reduceIte] at hx_step
      have hnot : ¬ isJump R src x₀ := hx_step
      have ih := expandList_contractList hR k x₀ dst xs (by simp at hlen; omega)
        (hxe.symm ▸ hxs_red)
      simp only [contractList, hx, ↓reduceDIte]
      change expandList R src dst (x₀ :: contractList xs) = x :: xs
      simp only [expandList, hnot, ↓reduceIte, List.nil_append, hxe, ih]
    · unfold IsReducedStep at hx_step
      simp only [embedV, src.2.2, hx, ↓reduceIte] at hx_step
      cases xs with
      | nil =>
        unfold IsReducedChain IsReducedStep at hxs_red
        simp only [hx, ↓reduceIte, embedV] at hxs_red
        have hcond : isJump R src dst := ⟨hx_step.1, by omega⟩
        have hxeq : x = (src.1 + R - 1, ⟨n + dst.2.1, by omega⟩) :=
          Prod.ext hx_step.2 (Fin.ext (by dsimp only; omega))
        simp [contractList, expandList, hcond, hxeq]
      | cons y ys =>
        rcases hxs_red with ⟨hxy_step, hys_red⟩
        unfold IsReducedStep at hxy_step
        simp only [hx, ↓reduceIte] at hxy_step
        have hy : y.2.1 < n := by omega
        set y₀ : ℕ × Fin n := (y.1, ⟨y.2.1, hy⟩)
        have hye : embedV y₀ = y := embedV_mk y hy
        have hcond : isJump R src y₀ := ⟨hx_step.1, by dsimp only [y₀]; omega⟩
        have hxeq : x = (src.1 + R - 1, ⟨n + y₀.2.1, by omega⟩) :=
          Prod.ext hx_step.2 (Fin.ext (by dsimp only [y₀]; omega))
        have ih := expandList_contractList hR k y₀ dst ys (by simp at hlen; omega)
          (hye.symm ▸ hys_red)
        simp only [contractList, hx, hy, ↓reduceDIte]
        change expandList R src dst (y₀ :: contractList ys) = x :: y :: ys
        simp only [expandList, hcond, ↓reduceIte, List.singleton_append, hye, ih]
        rw [hxeq]

private theorem listPathWeight_expandList {n : ℕ} {R : ℕ} (hR : 2 ≤ R)
    (step : ℕ → Matrix (Fin n) (Fin n) S) :
    ∀ (src dst : ℕ × Fin n) (l : List (ℕ × Fin n)),
      listPathWeight (unitBlock (stepReduce R step)) (embedV src) (embedV dst)
        (expandList R src dst l) =
      listPathWeight (unitBlock step) src dst l
  | src, dst, [] => by
    unfold expandList
    by_cases h : isJump R src dst
    · simp only [h, ↓reduceIte, listPathWeight]
      rw [unitBlock_stepReduce_jump_first hR step src dst h]
      have h2 := unitBlock_stepReduce_jump_second hR step src.1 h.1 dst.2
      have hdst_eq : embedV dst = (src.1 + R, ⟨dst.2.1, by omega⟩) := Prod.ext h.2 rfl
      rw [hdst_eq, h2, mul_one]
    · simp only [h, ↓reduceIte, listPathWeight]
      exact unitBlock_stepReduce_normal step src dst h
  | src, dst, x :: xs => by
    unfold expandList
    have ih := listPathWeight_expandList hR step x dst xs
    by_cases h : isJump R src x
    · simp only [h, ↓reduceIte, List.singleton_append, listPathWeight]
      rw [unitBlock_stepReduce_jump_first hR step src x h, ih]
      have h2 := unitBlock_stepReduce_jump_second hR step src.1 h.1 x.2
      have hx_eq : embedV x = (src.1 + R, ⟨x.2.1, by omega⟩) := Prod.ext h.2 rfl
      rw [hx_eq, h2, one_mul]
    · simp only [h, ↓reduceIte, List.nil_append, listPathWeight]
      rw [unitBlock_stepReduce_normal step src x h, ih]

private def IsReducedInf {n : ℕ} (R : ℕ) (src' : ℕ × Fin (n + n))
    (p' : ℕ → ℕ × Fin (n + n)) : Prop :=
  ∀ s : ℕ, IsReducedStep R (seqCons src' p' s) (p' s)

private def jumpAt {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (t : ℕ) : Prop :=
  isJump R (seqCons src p t) (p t)

private instance {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (t : ℕ) :
    Decidable (jumpAt R src p t) :=
  inferInstanceAs (Decidable (isJump R _ _))

private def blockLen {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (t : ℕ) : ℕ :=
  if jumpAt R src p t then 2 else 1

private def blockStart {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) : ℕ → ℕ
  | 0 => 0
  | t + 1 => blockStart R src p t + blockLen R src p t

private theorem blockStart_strictMono {n : ℕ} (R : ℕ) (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) : StrictMono (blockStart R src p) := by
  refine strictMono_nat_of_lt_succ (fun t ↦ ?_)
  dsimp only [blockStart, blockLen]
  split_ifs <;> omega

private theorem le_blockStart {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (t : ℕ) :
    t ≤ blockStart R src p t := by
  induction t with
  | zero => exact Nat.zero_le _
  | succ t ih =>
    dsimp only [blockStart, blockLen]
    split_ifs <;> omega

private def expandState {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) : ℕ → ℕ × Bool
  | 0 => (0, false)
  | s + 1 =>
    match expandState R src p s with
    | (t, false) => if jumpAt R src p t then (t, true) else (t + 1, false)
    | (t, true) => (t + 1, false)

private theorem expandState_spec {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (s : ℕ) :
    let st := expandState R src p s
    (st.2 = false ∧ s = blockStart R src p st.1) ∨
    (st.2 = true ∧ jumpAt R src p st.1 ∧ s = blockStart R src p st.1 + 1) := by
  induction s with
  | zero => exact Or.inl ⟨rfl, rfl⟩
  | succ s ih =>
    dsimp only at ih ⊢
    rcases hst : expandState R src p s with ⟨t, b⟩
    rw [hst] at ih
    dsimp only at ih
    cases b with
    | false =>
      rcases ih with ⟨_, hs⟩ | ⟨hfalse, _, _⟩
      · dsimp only [expandState]
        rw [hst]
        dsimp only
        split_ifs with hj
        · exact Or.inr ⟨rfl, hj, by dsimp only; omega⟩
        · exact Or.inl ⟨rfl, by simp [blockStart, blockLen, hj, hs]⟩
      · exact Bool.noConfusion hfalse
    | true =>
      rcases ih with ⟨htrue, _⟩ | ⟨_, hj, hs⟩
      · exact Bool.noConfusion htrue
      · dsimp only [expandState]
        rw [hst]
        refine Or.inl ⟨rfl, ?_⟩
        dsimp only [blockStart, blockLen]
        simp only [hj, ↓reduceIte]
        omega

private theorem expandState_blockStart {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n)
    (t : ℕ) : expandState R src p (blockStart R src p t) = (t, false) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [blockStart, blockLen]
    split_ifs with hj
    · change expandState R src p ((blockStart R src p t + 1) + 1) = (t + 1, false)
      dsimp only [expandState]
      rw [ih]
      simp [hj]
    · dsimp only [expandState]
      rw [ih]
      simp [hj]

private def expandInf {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (s : ℕ) :
    ℕ × Fin (n + n) :=
  let st := expandState R src p s
  if st.2 = false ∧ jumpAt R src p st.1 then
    ((seqCons src p st.1).1 + R - 1, ⟨n + (p st.1).2.1, by omega⟩)
  else
    embedV (p st.1)

private theorem expandInf_blockStart_of_not_jump {n : ℕ} (R : ℕ) (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) {t : ℕ} (hj : ¬ jumpAt R src p t) :
    expandInf R src p (blockStart R src p t) = embedV (p t) := by
  simp [expandInf, expandState_blockStart, hj]

private theorem expandInf_blockStart_of_jump {n : ℕ} (R : ℕ) (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) {t : ℕ} (hj : jumpAt R src p t) :
    expandInf R src p (blockStart R src p t) =
      ((seqCons src p t).1 + R - 1, ⟨n + (p t).2.1, by omega⟩) := by
  simp [expandInf, expandState_blockStart, hj]

private theorem expandInf_blockStart_succ_of_jump {n : ℕ} (R : ℕ) (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) {t : ℕ} (hj : jumpAt R src p t) :
    expandInf R src p (blockStart R src p t + 1) = embedV (p t) := by
  have hst : expandState R src p (blockStart R src p t + 1) = (t, true) := by
    dsimp only [expandState]
    rw [expandState_blockStart]
    simp [hj]
  simp [expandInf, hst]

private theorem expandInf_blockEnd {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (t : ℕ) :
    expandInf R src p (blockStart R src p (t + 1) - 1) = embedV (p t) := by
  dsimp only [blockStart, blockLen]
  split_ifs with hj
  · have hsub : blockStart R src p t + 2 - 1 = blockStart R src p t + 1 := by omega
    rw [hsub]
    exact expandInf_blockStart_succ_of_jump R src p hj
  · rw [Nat.add_sub_cancel]
    exact expandInf_blockStart_of_not_jump R src p hj

private theorem seqCons_expandInf_blockStart {n : ℕ} (R : ℕ) (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) (t : ℕ) :
    seqCons (embedV src) (expandInf R src p) (blockStart R src p t) = embedV (seqCons src p t) := by
  cases t with
  | zero =>
    rw [blockStart, seqCons_zero, seqCons_zero]
  | succ t =>
    have hpos : 0 < blockStart R src p (t + 1) := by
      have := blockStart_strictMono R src p (Nat.zero_lt_succ t)
      simpa [blockStart] using this
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : blockStart R src p (t + 1) ≠ 0)
    rw [hm, seqCons_succ, seqCons_succ]
    have hm' : m = blockStart R src p (t + 1) - 1 := by omega
    rw [hm']
    exact expandInf_blockEnd R src p t

private theorem expandInf_isReduced {n : ℕ} {R : ℕ} (hR : 2 ≤ R) (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) : IsReducedInf R (embedV src) (expandInf R src p) := by
  intro s
  have hsp := expandState_spec R src p s
  dsimp only at hsp
  rcases hst : expandState R src p s with ⟨t, b⟩
  rw [hst] at hsp
  rcases hsp with ⟨hb, hs⟩ | ⟨hb, hj, hs⟩
  · subst hb; subst hs
    rw [seqCons_expandInf_blockStart]
    by_cases hj : jumpAt R src p t
    · rw [expandInf_blockStart_of_jump R src p hj]
      unfold IsReducedStep embedV
      have hnot : ¬ (n + (p t).2.1 < n) := by omega
      simp [(seqCons src p t).2.2, hnot, hj.1]
    · rw [expandInf_blockStart_of_not_jump R src p hj]
      unfold IsReducedStep embedV
      simp only [(seqCons src p t).2.2, (p t).2.2, ↓reduceIte]
      exact hj
  · subst hb; subst hs
    rw [seqCons_succ, expandInf_blockStart_of_jump R src p hj,
      expandInf_blockStart_succ_of_jump R src p hj]
    unfold IsReducedStep embedV
    have hnot : ¬ (n + (p t).2.1 < n) := by omega
    simp only [hnot, ↓reduceIte]
    have h1 : 1 ≤ (seqCons src p t).1 := hj.1
    have h2 : (p t).1 = (seqCons src p t).1 + R := hj.2
    refine ⟨by omega, by omega, by omega⟩

private def origIdx {n : ℕ} (p' : ℕ → ℕ × Fin (n + n)) : ℕ → ℕ
  | 0 => if (p' 0).2.1 < n then 0 else 1
  | t + 1 =>
    let s := origIdx p' t
    if (p' (s + 1)).2.1 < n then s + 1 else s + 2

private def contractInf {n : ℕ} (src : ℕ × Fin n) (p' : ℕ → ℕ × Fin (n + n)) (t : ℕ) :
    ℕ × Fin n :=
  let v := p' (origIdx p' t)
  if hv : v.2.1 < n then (v.1, ⟨v.2.1, hv⟩) else src

private theorem origIdx_expandInf {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) (t : ℕ) :
    origIdx (expandInf R src p) t = blockStart R src p (t + 1) - 1 := by
  induction t with
  | zero =>
    dsimp only [origIdx]
    by_cases hj : jumpAt R src p 0
    · have h0 := expandInf_blockStart_of_jump R src p hj
      dsimp only [blockStart] at h0
      have hnot : ¬ (expandInf R src p 0).2.1 < n := by rw [h0]; dsimp only; omega
      simp only [hnot, ↓reduceIte, blockStart, blockLen, hj]
    · have h0 := expandInf_blockStart_of_not_jump R src p hj
      dsimp only [blockStart] at h0
      have hlt : (expandInf R src p 0).2.1 < n := by rw [h0]; exact (p 0).2.2
      simp only [hlt, ↓reduceIte, blockStart, blockLen, hj]
  | succ t ih =>
    dsimp only [origIdx]
    rw [ih]
    have hpos : 0 < blockStart R src p (t + 1) := by
      have := blockStart_strictMono R src p (Nat.zero_lt_succ t)
      simpa [blockStart] using this
    set s := blockStart R src p (t + 1)
    have hsucc : s - 1 + 1 = s := by omega
    rw [hsucc]
    by_cases hj : jumpAt R src p (t + 1)
    · have h1 := expandInf_blockStart_of_jump R src p hj
      have hnot : ¬ (expandInf R src p s).2.1 < n := by rw [h1]; dsimp only; omega
      simp only [hnot, ↓reduceIte]
      have hbs : blockStart R src p (t + 1 + 1) = s + 2 := by
        dsimp only [blockStart, blockLen, s]
        simp [hj]
      omega
    · have h1 := expandInf_blockStart_of_not_jump R src p hj
      have hlt : (expandInf R src p s).2.1 < n := by rw [h1]; exact (p (t + 1)).2.2
      simp only [hlt, ↓reduceIte]
      have hbs : blockStart R src p (t + 1 + 1) = s + 1 := by
        dsimp only [blockStart, blockLen, s]
        simp [hj]
      omega

private theorem contractInf_expandInf {n : ℕ} (R : ℕ) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) :
    contractInf src (expandInf R src p) = p := by
  funext t
  dsimp only [contractInf]
  rw [origIdx_expandInf, expandInf_blockEnd]
  simp [embedV, (p t).2.2]

private theorem expandInf_contractInf_prefix {n : ℕ} {R : ℕ} (src : ℕ × Fin n)
    {p' : ℕ → ℕ × Fin (n + n)} (hred : IsReducedInf R (embedV src) p') (t : ℕ) :
    blockStart R src (contractInf src p') (t + 1) = origIdx p' t + 1 ∧
      (∀ s < origIdx p' t + 1, expandInf R src (contractInf src p') s = p' s) ∧
      (p' (origIdx p' t)).2.1 < n := by
  set p := contractInf src p'
  induction t with
  | zero =>
    have hstep0 : IsReducedStep R (embedV src) (p' 0) := by
      simpa [seqCons_zero] using hred 0
    by_cases h0 : (p' 0).2.1 < n
    · have horig : origIdx p' 0 = 0 := by simp [origIdx, h0]
      have hp0 : p 0 = ((p' 0).1, ⟨(p' 0).2.1, h0⟩) := by simp [p, contractInf, horig, h0]
      have hp0_emb : embedV (p 0) = p' 0 := by rw [hp0]; exact embedV_mk (p' 0) h0
      have hnj : ¬ jumpAt R src p 0 := by
        unfold IsReducedStep embedV at hstep0
        simp only [src.2.2, h0, ↓reduceIte] at hstep0
        simpa [jumpAt, isJump, seqCons_zero, hp0] using hstep0
      refine ⟨by simp [blockStart, blockLen, hnj, horig], fun s hs ↦ ?_, by rw [horig]; exact h0⟩
      have hs0 : s = 0 := by omega
      subst hs0
      have := expandInf_blockStart_of_not_jump R src p hnj
      simpa [blockStart, hp0_emb] using this
    · have horig : origIdx p' 0 = 1 := by simp [origIdx, h0]
      have hstep1 : IsReducedStep R (p' 0) (p' 1) := by
        simpa [seqCons_succ] using hred 1
      unfold IsReducedStep embedV at hstep0
      unfold IsReducedStep at hstep1
      simp only [src.2.2, h0, ↓reduceIte] at hstep0 hstep1
      have h1lt : (p' 1).2.1 < n := by omega
      have hp0 : p 0 = ((p' 1).1, ⟨(p' 1).2.1, h1lt⟩) := by simp [p, contractInf, horig, h1lt]
      have hp0_emb : embedV (p 0) = p' 1 := by rw [hp0]; exact embedV_mk (p' 1) h1lt
      have hj : jumpAt R src p 0 := by
        unfold jumpAt isJump
        rw [seqCons_zero, hp0]
        exact ⟨hstep0.1, by omega⟩
      have hp'0_eq : ((seqCons src p 0).1 + R - 1, ⟨n + (p 0).2.1, by omega⟩) = p' 0 := by
        have hp0_val : (p 0).2.1 = (p' 1).2.1 := by rw [hp0]
        exact Prod.ext (by rw [seqCons_zero]; exact hstep0.2.symm)
          (Fin.ext (by dsimp only; omega))
      refine ⟨by simp [blockStart, blockLen, hj, horig], fun s hs ↦ ?_, by rw [horig]; exact h1lt⟩
      rw [horig] at hs
      have hcases : s = 0 ∨ s = 1 := by omega
      rcases hcases with rfl | rfl
      · have := expandInf_blockStart_of_jump R src p hj
        rw [blockStart] at this
        exact this.trans hp'0_eq
      · have := expandInf_blockStart_succ_of_jump R src p hj
        simpa [blockStart, hp0_emb] using this
  | succ t ih =>
    rcases ih with ⟨hbs, hpref, hlt_prev⟩
    let prev := origIdx p' t + 1
    have hpt_emb : embedV (p t) = p' (origIdx p' t) := by
      dsimp only [p, contractInf]
      simp only [hlt_prev, ↓reduceDIte]
      exact embedV_mk (p' (origIdx p' t)) hlt_prev
    have hstep_prev : IsReducedStep R (embedV (p t)) (p' prev) := by
      have h := hred prev
      rw [show prev = origIdx p' t + 1 from rfl, seqCons_succ] at h
      rwa [← hpt_emb] at h
    by_cases h0 : (p' prev).2.1 < n
    · have horig : origIdx p' (t + 1) = prev := by simp [origIdx, prev, h0]
      have hp1 : p (t + 1) = ((p' prev).1, ⟨(p' prev).2.1, h0⟩) := by
        simp [p, contractInf, horig, h0]
      have hp1_emb : embedV (p (t + 1)) = p' prev := by rw [hp1]; exact embedV_mk (p' prev) h0
      have hnj : ¬ jumpAt R src p (t + 1) := by
        unfold IsReducedStep embedV at hstep_prev
        simp only [(p t).2.2, h0, ↓reduceIte] at hstep_prev
        simpa [jumpAt, isJump, seqCons_succ, hp1] using hstep_prev
      have hbs' : blockStart R src p (t + 2) = origIdx p' (t + 1) + 1 := by
        change blockStart R src p (t + 1) + blockLen R src p (t + 1) = origIdx p' (t + 1) + 1
        rw [hbs, horig]
        simp [blockLen, hnj, prev]
      refine ⟨hbs', fun s hs ↦ ?_, by rw [horig]; exact h0⟩
      rw [horig] at hs
      by_cases hslt : s < prev
      · exact hpref s hslt
      · have hseq : s = prev := by omega
        subst hseq
        have := expandInf_blockStart_of_not_jump R src p hnj
        rwa [hbs, hp1_emb] at this
    · have horig : origIdx p' (t + 1) = prev + 1 := by simp [origIdx, prev, h0]
      have hstep_next : IsReducedStep R (p' prev) (p' (prev + 1)) := by
        simpa [seqCons_succ] using hred (prev + 1)
      unfold IsReducedStep embedV at hstep_prev
      unfold IsReducedStep at hstep_next
      simp only [(p t).2.2, h0, ↓reduceIte] at hstep_prev hstep_next
      have h1lt : (p' (prev + 1)).2.1 < n := by omega
      have hp1 : p (t + 1) = ((p' (prev + 1)).1, ⟨(p' (prev + 1)).2.1, h1lt⟩) := by
        simp [p, contractInf, horig, h1lt]
      have hp1_emb : embedV (p (t + 1)) = p' (prev + 1) := by
        rw [hp1]; exact embedV_mk (p' (prev + 1)) h1lt
      have hj : jumpAt R src p (t + 1) := by
        unfold jumpAt isJump
        rw [seqCons_succ, hp1]
        exact ⟨hstep_prev.1, by omega⟩
      have hp'prev_eq :
          ((seqCons src p (t + 1)).1 + R - 1, ⟨n + (p (t + 1)).2.1, by omega⟩) = p' prev := by
        have hp1_val : (p (t + 1)).2.1 = (p' (prev + 1)).2.1 := by rw [hp1]
        exact Prod.ext (by rw [seqCons_succ]; exact hstep_prev.2.symm)
          (Fin.ext (by dsimp only; omega))
      have hbs' : blockStart R src p (t + 2) = origIdx p' (t + 1) + 1 := by
        change blockStart R src p (t + 1) + blockLen R src p (t + 1) = origIdx p' (t + 1) + 1
        rw [hbs, horig]
        simp only [blockLen, hj, ↓reduceIte, prev]
      refine ⟨hbs', fun s hs ↦ ?_, by rw [horig]; exact h1lt⟩
      rw [horig] at hs
      by_cases hslt : s < prev
      · exact hpref s hslt
      · have hcases : s = prev ∨ s = prev + 1 := by omega
        rcases hcases with rfl | rfl
        · have := expandInf_blockStart_of_jump R src p hj
          rw [hbs] at this
          exact this.trans hp'prev_eq
        · have := expandInf_blockStart_succ_of_jump R src p hj
          rwa [hbs, hp1_emb] at this

private theorem expandInf_contractInf {n : ℕ} {R : ℕ} (src : ℕ × Fin n)
    {p' : ℕ → ℕ × Fin (n + n)} (hred : IsReducedInf R (embedV src) p') :
    expandInf R src (contractInf src p') = p' := by
  funext s
  have hpre := expandInf_contractInf_prefix src hred s
  have hle : s + 1 ≤ blockStart R src (contractInf src p') (s + 1) :=
    le_blockStart R src (contractInf src p') (s + 1)
  rw [hpre.1] at hle
  exact hpre.2.1 s (by omega)

private theorem infOftenLt_expandInf_iff {n : ℕ} {R k : ℕ} (src : ℕ × Fin n)
    (p : ℕ → ℕ × Fin n) :
    InfOftenLt k (fun s ↦ (expandInf R src p s).2) ↔ InfOftenLt k (fun t ↦ (p t).2) := by
  simp only [infOftenLt_iff_frequently, Filter.frequently_atTop]
  constructor
  · intro h N
    rcases h (blockStart R src p N) with ⟨s, hs, hlt⟩
    have hsp := expandState_spec R src p s
    dsimp only at hsp
    rcases hst : expandState R src p s with ⟨t, b⟩
    rw [hst] at hsp
    dsimp only at hsp
    have hpt : (p t).2.1 < k := by
      rcases hsp with ⟨_, rfl⟩ | ⟨_, hj, rfl⟩
      · by_cases hj : jumpAt R src p t
        · rw [expandInf_blockStart_of_jump R src p hj] at hlt
          dsimp only at hlt
          omega
        · rw [expandInf_blockStart_of_not_jump R src p hj] at hlt
          exact hlt
      · rw [expandInf_blockStart_succ_of_jump R src p hj] at hlt
        exact hlt
    have hslt : s < blockStart R src p (t + 1) := by
      rcases hsp with ⟨_, rfl⟩ | ⟨_, hj, rfl⟩
      · exact blockStart_strictMono R src p (Nat.lt_succ_self t)
      · dsimp only [blockStart, blockLen]; simp [hj]
    have hNt : N ≤ t := by
      by_contra hltN
      have h1 : t + 1 ≤ N := by omega
      have h2 : blockStart R src p (t + 1) ≤ blockStart R src p N :=
        (blockStart_strictMono R src p).monotone h1
      omega
    exact ⟨t, hNt, hpt⟩
  · intro h N
    rcases h N with ⟨t, ht, hlt⟩
    refine ⟨blockStart R src p (t + 1) - 1, ?_, ?_⟩
    · have h1 := le_blockStart R src p (t + 1)
      omega
    · rw [expandInf_blockEnd]
      exact hlt

private def extVec {n : ℕ} (v : Fin n → S) : Fin (n + n) → S :=
  fun i ↦ if hi : i.1 < n then v ⟨i.1, hi⟩ else 0

private theorem rowMulMatCol_extVec {n : ℕ} (I P : Fin n → S)
    (A : Matrix (Fin (n + n)) (Fin (n + n)) S) (B : Matrix (Fin n) (Fin n) S)
    (hAB : ∀ i j : Fin n, A ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ = B i j) :
    rowMulMatCol (extVec I) A (extVec P) = rowMulMatCol I B P := by
  rw [rowMulMatCol_eq_sum, rowMulMatCol_eq_sum]
  rw [Fin.sum_univ_add]
  have h2 : ∑ i : Fin n, ∑ j : Fin (n + n),
      extVec I (Fin.natAdd n i) * A (Fin.natAdd n i) j * extVec P j = 0 := by
    refine Finset.sum_eq_zero (fun i _ ↦ Finset.sum_eq_zero (fun j _ ↦ ?_))
    have hnot : ¬ (n + i.1 < n) := by omega
    simp [extVec, Fin.natAdd, hnot]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  rw [Fin.sum_univ_add]
  have h3 : ∑ j : Fin n, extVec I (Fin.castAdd n i) *
      A (Fin.castAdd n i) (Fin.natAdd n j) * extVec P (Fin.natAdd n j) = 0 := by
    refine Finset.sum_eq_zero (fun j _ ↦ ?_)
    have hnot : ¬ (n + j.1 < n) := by omega
    simp [extVec, Fin.natAdd, hnot]
  rw [h3, add_zero]
  refine Finset.sum_congr rfl (fun j _ ↦ ?_)
  have hi : (Fin.castAdd n i).1 = i.1 := rfl
  have hj : (Fin.castAdd n j).1 = j.1 := rfl
  simp only [extVec, hi, hj, i.2, j.2, ↓reduceDIte]
  rw [show A (Fin.castAdd n i) (Fin.castAdd n j) = B i j from hAB i j]

private theorem rowMulColVec_extVec {V : Type v} [AddCommMonoid V] [Module S V]
    {n : ℕ} (I : Fin n → S) (u : ColVec (n + n) V) (v : ColVec n V)
    (huv : ∀ i : Fin n, u ⟨i.1, by omega⟩ = v i) :
    rowMulColVec (extVec I) u = rowMulColVec I v := by
  rw [rowMulColVec_eq_sum, rowMulColVec_eq_sum]
  rw [Fin.sum_univ_add]
  have h2 : ∑ i : Fin n, extVec I (Fin.natAdd n i) • u (Fin.natAdd n i) = 0 := by
    refine Finset.sum_eq_zero (fun i _ ↦ ?_)
    have hnot : ¬ (n + i.1 < n) := by omega
    simp [extVec, Fin.natAdd, hnot]
  rw [h2, add_zero]
  refine Finset.sum_congr rfl (fun i _ ↦ ?_)
  have hi : (Fin.castAdd n i).1 = i.1 := rfl
  simp only [extVec, hi, i.2, ↓reduceDIte]
  rw [show u (Fin.castAdd n i) = v i from huv i]

end StepReduceBasics

/-! ### Complete-semiring star and omega-product preservation -/

section UnitPushdown

variable {S : Type w} {V : Type v}
  [Semiring S] [AddCommMonoid V] [Module S V]
  [CompleteSemiring.{u} S] [CompleteAddCommMonoid.{u} V]
  [CompleteSemiringSemimodulePair.{u} S V]

/-- Büchi infinite product on `ℕ`-indexed 1-symbol pushdown blocks. -/
private noncomputable def unitOmegaK {n : ℕ} (step : ℕ → Matrix (Fin n) (Fin n) S)
    (k r : ℕ) : ColVec n V :=
  ⟨fun j ↦
    csum.{u} (fun c : ℕ → ℕ ↦
      csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ unitBlock step (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t))))⟩

private theorem unitOmegaK_apply {n : ℕ} (step : ℕ → Matrix (Fin n) (Fin n) S)
    (k r : ℕ) (j : Fin n) :
    (unitOmegaK.{u} (V := V) step k r) j =
      csum.{u} (fun c : ℕ → ℕ ↦
        csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
          CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
            (fun t ↦ unitBlock step (seqCons r c t) (c t) (seqCons j q.1 t) (q.1 t)))) := by rfl

private theorem unitPushdown_star_eq {n : ℕ} (M : PushdownMatrix S n Unit) :
    infMatStar.{u} M.toFun [()] [] = infMatStar.{u} (unitBlock (unitPushStep M)) 1 0 := by
  have hpow : ∀ m : ℕ, ∀ π₁ π₂ : List Unit,
      infMatPow.{u} M.toFun m π₁ π₂ =
        infMatPow.{u} (unitBlock (unitPushStep M)) m π₁.length π₂.length := by
    intro m
    induction m with
    | zero =>
      intro π₁ π₂
      simp only [infMatPow_zero]
      by_cases h : π₁ = π₂
      · subst h; simp
      · have hne : π₁.length ≠ π₂.length :=
          fun hl ↦ h (listUnitEquivNat.injective (by simpa [listUnitEquivNat_apply] using hl))
        rw [infMatOne_of_ne h, infMatOne_of_ne hne]
    | succ m ih =>
      intro π₁ π₂
      rw [infMatPow_succ, infMatPow_succ]
      simp_rw [ih]
      rw [← csum_equiv.{u} listUnitEquivNat]
      refine csum_congr (fun π ↦ ?_)
      rw [pushdown_unit_toFun_eq, listUnitEquivNat_apply]
  rw [infMatStar_eq_csum, infMatStar_eq_csum]
  refine csum_congr (fun m ↦ ?_)
  simpa using hpow m [()] []

private theorem unitPushdown_omegaK_eq {n : ℕ} (M : PushdownMatrix S n Unit) (k : ℕ) :
    pushdownOmegaK.{u} (V := V) M k [()] = unitOmegaK.{u} (V := V) (unitPushStep M) k 1 := by
  apply ColVec.ext; funext j
  change (pushdownOmegaK.{u} (V := V) M k [()]) j =
    (unitOmegaK.{u} (V := V) (unitPushStep M) k 1) j
  rw [pushdownOmegaK_apply.{u}, unitOmegaK_apply.{u}]
  let e : (ℕ → List Unit) ≃ (ℕ → ℕ) :=
    Equiv.arrowCongr (Equiv.refl ℕ) listUnitEquivNat
  rw [← csum_equiv.{u} e]
  refine csum_congr (fun c ↦ csum_congr (fun q ↦ ?_))
  congr 1
  funext t
  have hlen : (seqCons [()] c t).length = seqCons 1 (e c) t := by
    cases t with
    | zero => simp [seqCons_zero]
    | succ t' => simp [seqCons_succ, e, listUnitEquivNat_apply]
  have hct : (c t).length = e c t := by simp [e, listUnitEquivNat_apply]
  rw [pushdown_unit_toFun_eq, hlen, hct]

private theorem infMatPow_succ_apply_eq_csum_ofFn {n : ℕ}
    (M : ℕ → ℕ → Matrix (Fin n) (Fin n) S) (m : ℕ) :
    ∀ (ℓ₀ ℓ₁ : ℕ) (i j : Fin n),
      infMatPow.{u} M (m + 1) ℓ₀ ℓ₁ i j =
        csum.{u} (fun p : Fin m → ℕ × Fin n ↦ listPathWeight M (ℓ₀, i) (ℓ₁, j) (List.ofFn p)) := by
  induction m with
  | zero =>
    intro ℓ₀ ℓ₁ i j
    rw [infMatPow_one]
    let _ : Unique (Fin 0 → ℕ × Fin n) :=
      { default := Fin.elim0
        uniq := fun f ↦ funext (fun x ↦ x.elim0) }
    rw [csum_unique]
    simp [listPathWeight]
  | succ m ih =>
    intro ℓ₀ ℓ₁ i j
    rw [infMatPow_succ, matrix_csum_apply]
    have hmul : ∀ t : ℕ, (M ℓ₀ t * infMatPow.{u} M (m + 1) t ℓ₁) i j =
        csum.{u} (fun q : Fin n ↦ M ℓ₀ t i q * infMatPow.{u} M (m + 1) t ℓ₁ q j) := by
      intro t
      rw [Matrix.mul_apply, ← csum_fintype.{u}]
    simp_rw [hmul, ih, mul_csum]
    have h1 : csum.{u} (fun t : ℕ ↦ csum.{u} (fun q : Fin n ↦
          csum.{u} (fun p : Fin m → ℕ × Fin n ↦
            M ℓ₀ t i q * listPathWeight M (t, q) (ℓ₁, j) (List.ofFn p)))) =
        csum.{u} (fun x : ℕ × Fin n ↦
          csum.{u} (fun p : Fin m → ℕ × Fin n ↦
            M ℓ₀ x.1 i x.2 * listPathWeight M x (ℓ₁, j) (List.ofFn p))) :=
      (csum_prod (fun x : ℕ × Fin n ↦
        csum.{u} (fun p : Fin m → ℕ × Fin n ↦
          M ℓ₀ x.1 i x.2 * listPathWeight M x (ℓ₁, j) (List.ofFn p)))).symm
    rw [h1]
    let e : (Σ _ : ℕ × Fin n, Fin m → ℕ × Fin n) ≃ (Fin (m + 1) → ℕ × Fin n) :=
      { toFun := fun ⟨x, p⟩ ↦ Fin.cons (α := fun _ ↦ ℕ × Fin n) x p
        invFun := fun p ↦ ⟨p 0, fun t ↦ p t.succ⟩
        left_inv := fun ⟨x, p⟩ ↦ by
          refine Sigma.ext rfl (heq_of_eq ?_)
          funext t; rfl
        right_inv := fun p ↦ by
          funext t
          cases t using Fin.cases with
          | zero => rfl
          | succ k => rfl }
    rw [← csum_sigma_equiv.{u} e
      (fun p : Fin (m + 1) → ℕ × Fin n ↦ listPathWeight M (ℓ₀, i) (ℓ₁, j) (List.ofFn p))]
    refine csum_congr (fun x ↦ csum_congr (fun p ↦ ?_))
    dsimp only [e, Equiv.coe_fn_mk]
    rw [List.ofFn_succ, Fin.cons_zero]
    have htail : (fun t : Fin m ↦ Fin.cons (α := fun _ ↦ ℕ × Fin n) x p t.succ) = p := by
      funext t; rfl
    rw [htail]
    rfl

private theorem infMatPlus_apply_eq_csum_list {n : ℕ}
    (M : ℕ → ℕ → Matrix (Fin n) (Fin n) S) (ℓ₀ ℓ₁ : ℕ) (i j : Fin n) :
    infMatPlus.{u} M ℓ₀ ℓ₁ i j =
      csum.{u} (fun l : List (ℕ × Fin n) ↦ listPathWeight M (ℓ₀, i) (ℓ₁, j) l) := by
  rw [infMatPlus_eq_csum, matrix_csum_apply]
  simp_rw [infMatPow_succ_apply_eq_csum_ofFn]
  let e : (Σ m : ℕ, Fin m → ℕ × Fin n) ≃ List (ℕ × Fin n) :=
    { toFun := fun ⟨_, p⟩ ↦ List.ofFn p
      invFun := fun l ↦ ⟨l.length, fun k ↦ l[k.1]⟩
      left_inv := fun ⟨m, p⟩ ↦ by
        refine sigma_fin_ext List.length_ofFn (fun k hk₁ hk₂ ↦ ?_)
        simp
      right_inv := fun l ↦ by
        apply List.ext_getElem
        · simp
        · intro k hk₁ hk₂; simp }
  exact csum_sigma_equiv e (fun l ↦ listPathWeight M (ℓ₀, i) (ℓ₁, j) l)

private theorem unitBlock_stepReduce_star_eq {n : ℕ} {R : ℕ} (hR : 2 ≤ R)
    (step : ℕ → Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    infMatStar.{u} (unitBlock (stepReduce R step)) 1 0 ⟨i.1, by omega⟩ ⟨j.1, by omega⟩ =
      infMatStar.{u} (unitBlock step) 1 0 i j := by
  have h10 : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
  rw [infMatStar_eq_one_add_plus, infMatStar_eq_one_add_plus,
    infMatOne_of_ne h10, infMatOne_of_ne h10, zero_add, zero_add]
  rw [infMatPlus_apply_eq_csum_list, infMatPlus_apply_eq_csum_list]
  change csum.{u} (fun l' : List (ℕ × Fin (n + n)) ↦
      listPathWeight (unitBlock (stepReduce R step)) (embedV (1, i)) (embedV (0, j)) l') = _
  rw [← csum_subtype_eq_of_support (M := S)
      (fun l' : List (ℕ × Fin (n + n)) ↦ IsReducedChain R (embedV (1, i)) (embedV (0, j)) l')
      (fun l' ↦ listPathWeight (unitBlock (stepReduce R step)) (embedV (1, i)) (embedV (0, j)) l')
      (fun l' hl' ↦ listPathWeight_eq_zero_of_not_reduced step _ _ l' hl')]
  let e : List (ℕ × Fin n) ≃
      {l' : List (ℕ × Fin (n + n)) // IsReducedChain R (embedV (1, i)) (embedV (0, j)) l'} :=
    { toFun := fun l ↦ ⟨expandList R (1, i) (0, j) l, expandList_isReduced hR (1, i) (0, j) l⟩
      invFun := fun l' ↦ contractList l'.1
      left_inv := fun l ↦ contractList_expandList R (1, i) (0, j) l
      right_inv := fun ⟨l', hl'⟩ ↦ Subtype.ext (expandList_contractList hR l'.length (1, i) (0, j)
        l' (le_refl _) hl') }
  rw [← csum_equiv.{u} e]
  refine csum_congr (fun l ↦ ?_)
  exact listPathWeight_expandList hR step (1, i) (0, j) l

private theorem infProd_expandInf {n : ℕ} {R : ℕ} (hR : 2 ≤ R)
    (step : ℕ → Matrix (Fin n) (Fin n) S) (src : ℕ × Fin n) (p : ℕ → ℕ × Fin n) :
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun s ↦ unitBlock (stepReduce R step)
        (seqCons (embedV src) (expandInf R src p) s).1 (expandInf R src p s).1
        (seqCons (embedV src) (expandInf R src p) s).2 (expandInf R src p s).2) =
    CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
      (fun t ↦ unitBlock step (seqCons src p t).1 (p t).1 (seqCons src p t).2 (p t).2) := by
  let f' : ℕ → S := fun s ↦ unitBlock (stepReduce R step)
    (seqCons (embedV src) (expandInf R src p) s).1 (expandInf R src p s).1
    (seqCons (embedV src) (expandInf R src p) s).2 (expandInf R src p s).2
  have hgrp := CompleteSemiringSemimodulePair.infProd_group (S := S) (V := V) f'
    (blockStart R src p) rfl (blockStart_strictMono R src p).monotone
    (fun m ↦ ⟨m, le_blockStart R src p m⟩)
  rw [← hgrp]
  congr 1
  funext t
  dsimp only [blockStart, blockLen]
  split_ifs with hj
  · have hlt0 : blockStart R src p t < blockStart R src p t + 2 := by omega
    rw [listProdRange_succ_left f' hlt0,
      listProdRange_succ_left f' (by omega : blockStart R src p t + 1 < blockStart R src p t + 2),
      listProdRange_self, mul_one]
    have h1 : f' (blockStart R src p t) =
        unitBlock step (seqCons src p t).1 (p t).1 (seqCons src p t).2 (p t).2 := by
      dsimp only [f']
      rw [seqCons_expandInf_blockStart, expandInf_blockStart_of_jump R src p hj]
      exact unitBlock_stepReduce_jump_first hR step (seqCons src p t) (p t) hj
    have h2 : f' (blockStart R src p t + 1) = 1 := by
      dsimp only [f']
      rw [seqCons_succ, expandInf_blockStart_of_jump R src p hj,
        expandInf_blockStart_succ_of_jump R src p hj]
      have hp_eq : embedV (p t) = ((seqCons src p t).1 + R, ⟨(p t).2.1, by omega⟩) :=
        Prod.ext hj.2 rfl
      rw [hp_eq]
      exact unitBlock_stepReduce_jump_second hR step (seqCons src p t).1 hj.1 (p t).2
    rw [h1, h2, mul_one]
  · rw [listProdRange_succ_left f' (Nat.lt_succ_self _), listProdRange_self, mul_one]
    dsimp only [f']
    rw [seqCons_expandInf_blockStart, expandInf_blockStart_of_not_jump R src p hj]
    exact unitBlock_stepReduce_normal step (seqCons src p t) (p t) hj

private theorem unitBlock_stepReduce_omegaK_eq {n : ℕ} {R k : ℕ} (hR : 2 ≤ R)
    (step : ℕ → Matrix (Fin n) (Fin n) S) (i : Fin n) :
    (unitOmegaK.{u} (V := V) (stepReduce R step) k 1) ⟨i.1, by omega⟩ =
      (unitOmegaK.{u} (V := V) step k 1) i := by
  rw [unitOmegaK_apply.{u}, unitOmegaK_apply.{u}]
  let toPair : ∀ {m : ℕ}, (ℕ → ℕ) × {q : ℕ → Fin m // InfOftenLt k q} ≃
      {p : ℕ → ℕ × Fin m // InfOftenLt k (fun t ↦ (p t).2)} := fun {m} ↦
    { toFun := fun ⟨c, ⟨q, hq⟩⟩ ↦ ⟨fun t ↦ (c t, q t), hq⟩
      invFun := fun ⟨p, hp⟩ ↦ (fun t ↦ (p t).1, ⟨fun t ↦ (p t).2, hp⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hLHS : csum.{u} (fun c : ℕ → ℕ ↦
      csum.{u} (fun q : {q : ℕ → Fin (n + n) // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ unitBlock (stepReduce R step) (seqCons 1 c t) (c t)
            (seqCons ⟨i.1, by omega⟩ q.1 t) (q.1 t)))) =
    csum.{u} (fun p' : {p' : ℕ → ℕ × Fin (n + n) // InfOftenLt k (fun s ↦ (p' s).2)} ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun s ↦ unitBlock (stepReduce R step)
          (seqCons (embedV (1, i)) p'.1 s).1 (p'.1 s).1
          (seqCons (embedV (1, i)) p'.1 s).2 (p'.1 s).2)) := by
    let g₁ : (ℕ → ℕ) × {q : ℕ → Fin (n + n) // InfOftenLt k q} → V := fun x ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun t ↦ unitBlock (stepReduce R step) (seqCons 1 x.1 t) (x.1 t)
          (seqCons ⟨i.1, by omega⟩ x.2.1 t) (x.2.1 t))
    calc csum.{u} (fun c ↦ csum.{u} (fun q ↦ g₁ (c, q)))
        = csum.{u} g₁ := (csum_prod.{u} g₁).symm
      _ = _ := by
          rw [← csum_equiv.{u} toPair]
          refine csum_congr (fun ⟨c, ⟨q, hq⟩⟩ ↦ ?_)
          dsimp only [g₁]
          congr 1; funext s
          cases s with
          | zero => simp [toPair, seqCons_zero, embedV]
          | succ s' => simp [toPair, seqCons_succ]
  have hRHS : csum.{u} (fun c : ℕ → ℕ ↦
      csum.{u} (fun q : {q : ℕ → Fin n // InfOftenLt k q} ↦
        CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
          (fun t ↦ unitBlock step (seqCons 1 c t) (c t) (seqCons i q.1 t) (q.1 t)))) =
    csum.{u} (fun p : {p : ℕ → ℕ × Fin n // InfOftenLt k (fun t ↦ (p t).2)} ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun t ↦ unitBlock step (seqCons (1, i) p.1 t).1 (p.1 t).1
          (seqCons (1, i) p.1 t).2 (p.1 t).2)) := by
    let g₂ : (ℕ → ℕ) × {q : ℕ → Fin n // InfOftenLt k q} → V := fun x ↦
      CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun t ↦ unitBlock step (seqCons 1 x.1 t) (x.1 t) (seqCons i x.2.1 t) (x.2.1 t))
    calc csum.{u} (fun c ↦ csum.{u} (fun q ↦ g₂ (c, q)))
        = csum.{u} g₂ := (csum_prod.{u} g₂).symm
      _ = _ := by
          rw [← csum_equiv.{u} toPair]
          refine csum_congr (fun ⟨c, ⟨q, hq⟩⟩ ↦ ?_)
          dsimp only [g₂]
          congr 1; funext t
          cases t with
          | zero => simp [toPair, seqCons_zero]
          | succ t' => simp [toPair, seqCons_succ]
  rw [hLHS, hRHS]
  rw [← csum_subtype_eq_of_support (M := V)
      (fun p' : {p' : ℕ → ℕ × Fin (n + n) // InfOftenLt k (fun s ↦ (p' s).2)} ↦
        IsReducedInf R (embedV (1, i)) p'.1)
      (fun p' ↦ CompleteSemiringSemimodulePair.infProd (S := S) (V := V)
        (fun s ↦ unitBlock (stepReduce R step)
          (seqCons (embedV (1, i)) p'.1 s).1 (p'.1 s).1
          (seqCons (embedV (1, i)) p'.1 s).2 (p'.1 s).2))
      (fun p' hp' ↦ by
        unfold IsReducedInf at hp'
        push Not at hp'
        rcases hp' with ⟨s, hs⟩
        exact infProd_eq_zero_of_exists_zero
          ⟨s, unitBlock_stepReduce_eq_zero_of_not_reduced step hs⟩)]
  let e : {p : ℕ → ℕ × Fin n // InfOftenLt k (fun t ↦ (p t).2)} ≃
      {p' : {p' : ℕ → ℕ × Fin (n + n) // InfOftenLt k (fun s ↦ (p' s).2)} //
        IsReducedInf R (embedV (1, i)) p'.1} :=
    { toFun := fun ⟨p, hp⟩ ↦
        ⟨⟨expandInf R (1, i) p, (infOftenLt_expandInf_iff (1, i) p).mpr hp⟩,
          expandInf_isReduced hR (1, i) p⟩
      invFun := fun ⟨⟨p', hp'⟩, hred⟩ ↦
        ⟨contractInf (1, i) p',
          (infOftenLt_expandInf_iff (1, i) (contractInf (1, i) p')).mp
            (by rwa [expandInf_contractInf (1, i) hred])⟩
      left_inv := fun ⟨p, _⟩ ↦ Subtype.ext (contractInf_expandInf R (1, i) p)
      right_inv := fun ⟨⟨p', _⟩, hred⟩ ↦
        Subtype.ext (Subtype.ext (expandInf_contractInf (1, i) hred)) }
  rw [← csum_equiv.{u} e]
  refine csum_congr (fun ⟨p, _⟩ ↦ ?_)
  exact infProd_expandInf hR step (1, i) p

/-! ### Induction on max push length and Section 3 Remark -/

private theorem exists_roc_of_bounded_step {S' : Set S} (h0 : (0 : S) ∈ S') (h1 : (1 : S) ∈ S') :
    ∀ (d : ℕ) {n : ℕ}, 1 ≤ n → ∀ (k : ℕ), k ≤ n → ∀ (I P : Fin n → S)
      (step : ℕ → Matrix (Fin n) (Fin n) S),
      (∀ i, I i ∈ S') → (∀ i, P i ∈ S') → (∀ r i j, step r i j ∈ S') →
      (∀ r > d + 2, step r = 0) →
      ∃ (m : ℕ) (C : OmegaRocAutomaton S S' m),
        C.behavior.{u} (V := V) =
          (rowMulMatCol I (infMatStar.{u} (unitBlock step) 1 0) P,
           rowMulColVec I (unitOmegaK.{u} (V := V) step k 1))
  | 0, n, hn, k, hk, I, P, step, hI, hP, hstep_mem, hbound => by
    let M : RocMatrix S n := { pushA := step 2, keepC := step 1, popB := step 0 }
    have hblock : M.toBlock = unitBlock step := by
      funext ℓ₁ ℓ₂
      cases ℓ₁ with
      | zero => simp [unitBlock]
      | succ ℓ =>
        dsimp only [unitBlock]
        by_cases hle : ℓ ≤ ℓ₂
        · simp only [hle, ↓reduceIte]
          by_cases h0' : ℓ₂ = ℓ
          · subst h0'; rw [RocMatrix.toBlock_pop]; simp [M]
          · by_cases h1' : ℓ₂ = ℓ + 1
            · subst h1'; rw [RocMatrix.toBlock_keep]; simp [M]
            · by_cases h2' : ℓ₂ = ℓ + 2
              · subst h2'; rw [RocMatrix.toBlock_push]; simp [M]
              · have hgt : ℓ₂ - ℓ > 0 + 2 := by omega
                rw [M.toBlock_eq_zero_of_gt (by omega), hbound (ℓ₂ - ℓ) hgt]
        · simp only [hle, ↓reduceIte]
          exact M.toBlock_eq_zero_of_lt (by omega)
    let C : OmegaRocAutomaton S S' n :=
      { hn := hn
        initVec := I
        trans := M
        finalVec := P
        repeatedCount := k
        repeatedCount_le := hk
        init_mem := hI
        push_mem := hstep_mem 2
        keep_mem := hstep_mem 1
        pop_mem := hstep_mem 0
        final_mem := hP }
    refine ⟨n, C, ?_⟩
    apply Prod.ext
    · rw [OmegaRocAutomaton.behavior_fst]
      change rowMulMatCol I (infMatStar.{u} M.toBlock 1 0) P =
        rowMulMatCol I (infMatStar.{u} (unitBlock step) 1 0) P
      rw [hblock]
    · rw [OmegaRocAutomaton.behavior_snd]
      change rowMulColVec I (rocOmegaK.{u} (V := V) M k 1) =
        rowMulColVec I (unitOmegaK.{u} (V := V) step k 1)
      have hω : rocOmegaK.{u} (V := V) M k 1 = unitOmegaK.{u} (V := V) step k 1 := by
        apply ColVec.ext; funext j
        change (rocOmegaK.{u} (V := V) M k 1) j = (unitOmegaK.{u} (V := V) step k 1) j
        rw [rocOmegaK_apply.{u}, unitOmegaK_apply.{u}, hblock]
      rw [hω]
  | d + 1, n, hn, k, hk, I, P, step, hI, hP, hstep_mem, hbound => by
    let R := d + 2
    have hR : 2 ≤ R := by omega
    have hI' : ∀ i : Fin (n + n), extVec I i ∈ S' := fun i ↦ by
      dsimp only [extVec]; split_ifs
      · exact hI _
      · exact h0
    have hP' : ∀ i : Fin (n + n), extVec P i ∈ S' := fun i ↦ by
      dsimp only [extVec]; split_ifs
      · exact hP _
      · exact h0
    have hstep' : ∀ r i j, stepReduce R step r i j ∈ S' := stepReduce_mem h0 h1 R hstep_mem
    have hbound' : ∀ r > d + 2, stepReduce R step r = 0 :=
      fun r hr ↦ stepReduce_eq_zero_of_gt hR hbound hr
    rcases exists_roc_of_bounded_step h0 h1 d (by omega : 1 ≤ n + n) k (by omega : k ≤ n + n)
        (extVec I) (extVec P) (stepReduce R step) hI' hP' hstep' hbound' with ⟨m, C, hC⟩
    refine ⟨m, C, hC.trans (Prod.ext ?_ ?_)⟩
    · exact rowMulMatCol_extVec I P _ _ (unitBlock_stepReduce_star_eq hR step)
    · exact rowMulColVec_extVec I _ _ (unitBlock_stepReduce_omegaK_eq hR step)

/-- Section 3 Remark (`main.tex:710-717`): every 1-symbol `S'`-`ω`-pushdown automaton (where
`0, 1 ∈ S'`) admits an `S'`-`ω`-roc automaton with the exact same behavior (via the state-doubling
push-length reduction of Kuich–Salomaa [88, Thm. 13.28]). -/
theorem exists_equiv_omegaRocAutomaton_of_unitPushdown
    {S' : Set S} (h0 : (0 : S) ∈ S') (h1 : (1 : S) ∈ S')
    {n : ℕ} (A : OmegaPushdownAutomaton S S' n Unit) :
    ∃ (m : ℕ) (C : OmegaRocAutomaton S S' m),
      C.behavior.{u} (V := V) = A.behavior.{u} (V := V) := by
  rcases exists_maxPush_of_unitPushdown A.trans with ⟨R, hR⟩
  have hstep_mem : ∀ r i j, unitPushStep A.trans r i j ∈ S' :=
    fun r i j ↦ A.trans_mem [()] (List.replicate r ()) i j
  have hbound : ∀ r > (R - 2) + 2, unitPushStep A.trans r = 0 :=
    fun r hr ↦ hR r (by omega)
  rcases exists_roc_of_bounded_step (V := V) h0 h1 (R - 2) A.hn A.repeatedCount
      A.repeatedCount_le A.initVec A.finalVec (unitPushStep A.trans)
      A.init_mem A.final_mem hstep_mem hbound with ⟨m, C, hC⟩
  refine ⟨m, C, hC.trans ?_⟩
  have hp0 : A.initSym = () := Subsingleton.elim _ _
  apply Prod.ext
  · rw [OmegaPushdownAutomaton.behavior_fst.{u}, hp0]
    exact congrArg (fun X ↦ rowMulMatCol A.initVec X A.finalVec) (unitPushdown_star_eq A.trans).symm
  · rw [OmegaPushdownAutomaton.behavior_snd.{u}, hp0]
    exact congrArg (fun X ↦ rowMulColVec A.initVec X)
      (unitPushdown_omegaK_eq (V := V) A.trans A.repeatedCount).symm

/-- General singleton-alphabet version of the Section 3 Remark (`main.tex:710-717`): for any
one-element pushdown alphabet `Γ` (`[Unique Γ]`), every `S'`-`ω`-pushdown automaton over `Γ`
admits an `S'`-`ω`-roc automaton with the exact same behavior. -/
theorem exists_equiv_omegaRocAutomaton_of_uniquePushdown
    {Γ : Type*} [Unique Γ] [Small.{u} (List Γ)]
    {S' : Set S} (h0 : (0 : S) ∈ S') (h1 : (1 : S) ∈ S')
    {n : ℕ} (A : OmegaPushdownAutomaton S S' n Γ) :
    ∃ (m : ℕ) (C : OmegaRocAutomaton S S' m),
      C.behavior.{u} (V := V) = A.behavior.{u} (V := V) := by
  let toU : List Γ → List Unit := List.map (fun _ ↦ ())
  let ofU : List Unit → List Γ := List.map (fun _ ↦ default)
  have hto_of : ∀ l : List Unit, toU (ofU l) = l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih =>
      cases a
      change () :: toU (ofU l) = () :: l
      rw [ih]
  have hof_to : ∀ l : List Γ, ofU (toU l) = l := fun l ↦ by
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha : a = default := Subsingleton.elim a default
      subst ha
      change (default : Γ) :: ofU (toU l) = default :: l
      rw [ih]
  let eL : List Γ ≃ List Unit := ⟨toU, ofU, hof_to, hto_of⟩
  let M' : PushdownMatrix S n Unit :=
    { toFun := fun π₁ π₂ ↦ A.trans.toFun (ofU π₁) (ofU π₂)
      finite_support := fun p ↦ by
        cases p
        refine ((A.trans.finite_support (default : Γ)).image toU).subset (fun π hπ ↦ ?_)
        refine ⟨ofU π, ?_, hto_of π⟩
        exact hπ
      pushdown_rule := fun π₁ π₂ ↦ by
        cases π₁ with
        | nil => exact A.trans.toFun_nil (ofU π₂)
        | cons p π' =>
          cases p
          have hrule := A.trans.pushdown_rule ((default : Γ) :: ofU π') (ofU π₂)
          change A.trans.toFun ((default : Γ) :: ofU π') (ofU π₂) = _
          rw [hrule]
          dsimp only
          by_cases h1' : ∃ π : List Unit, π₂ = π ++ π'
          · have h2' : ∃ π : List Γ, ofU π₂ = π ++ ofU π' := by
              rcases h1' with ⟨π, rfl⟩; exact ⟨ofU π, by simp [ofU]⟩
            simp only [h1', h2', ↓reduceDIte]
            have hchoose : h2'.choose = ofU h1'.choose := by
              have hspec1 : π₂ = h1'.choose ++ π' := h1'.choose_spec
              have hspec2 : ofU π₂ = h2'.choose ++ ofU π' := h2'.choose_spec
              have happ : h2'.choose ++ ofU π' = ofU h1'.choose ++ ofU π' := by
                rw [← hspec2]
                exact (congrArg ofU hspec1).trans List.map_append
              exact List.append_cancel_right happ
            exact congrArg (A.trans.toFun [default]) hchoose
          · have h2' : ¬ ∃ π : List Γ, ofU π₂ = π ++ ofU π' := by
              rintro ⟨π, hπ⟩
              refine h1' ⟨toU π, ?_⟩
              have := congrArg toU hπ
              rw [hto_of] at this
              simpa only [toU, List.map_append, hto_of] using this
            simp only [h1', h2', ↓reduceDIte] }
  let A' : OmegaPushdownAutomaton S S' n Unit :=
    { hn := A.hn
      initVec := A.initVec
      trans := M'
      finalVec := A.finalVec
      initSym := ()
      repeatedCount := A.repeatedCount
      repeatedCount_le := A.repeatedCount_le
      init_mem := A.init_mem
      trans_mem := fun π₁ π₂ i j ↦ A.trans_mem (ofU π₁) (ofU π₂) i j
      final_mem := A.final_mem }
  rcases exists_equiv_omegaRocAutomaton_of_unitPushdown (V := V) h0 h1 A' with ⟨m, C, hC⟩
  refine ⟨m, C, hC.trans ?_⟩
  have hp0 : A.initSym = default := Subsingleton.elim A.initSym default
  have hpow : ∀ k : ℕ, ∀ π₁ π₂ : List Unit,
      infMatPow.{u} M'.toFun k π₁ π₂ = infMatPow.{u} A.trans.toFun k (ofU π₁) (ofU π₂) := by
    intro k
    induction k with
    | zero =>
      intro π₁ π₂
      simp only [infMatPow_zero]
      by_cases h : π₁ = π₂
      · subst h; simp
      · have hne : ofU π₁ ≠ ofU π₂ := fun heq ↦ h (eL.symm.injective heq)
        rw [infMatOne_of_ne h, infMatOne_of_ne hne]
    | succ k ih =>
      intro π₁ π₂
      rw [infMatPow_succ, infMatPow_succ]
      simp_rw [ih]
      rw [← csum_equiv.{u} eL]
      refine csum_congr (fun π ↦ ?_)
      change A.trans.toFun (ofU π₁) (ofU (toU π)) *
          infMatPow.{u} A.trans.toFun k (ofU (toU π)) (ofU π₂) = _
      rw [hof_to]
  apply Prod.ext
  · rw [OmegaPushdownAutomaton.behavior_fst, OmegaPushdownAutomaton.behavior_fst]
    congr 1
    rw [infMatStar_eq_csum, infMatStar_eq_csum]
    refine csum_congr (fun k ↦ ?_)
    simpa [ofU, hp0] using hpow k [()] []
  · rw [OmegaPushdownAutomaton.behavior_snd, OmegaPushdownAutomaton.behavior_snd]
    congr 1
    apply ColVec.ext; funext j
    change (pushdownOmegaK.{u} (V := V) M' A.repeatedCount [()]) j =
      (pushdownOmegaK.{u} (V := V) A.trans A.repeatedCount [A.initSym]) j
    rw [pushdownOmegaK_apply.{u}, pushdownOmegaK_apply.{u}]
    let eSeq : (ℕ → List Γ) ≃ (ℕ → List Unit) := Equiv.arrowCongr (Equiv.refl ℕ) eL
    rw [← csum_equiv.{u} eSeq]
    refine csum_congr (fun c ↦ csum_congr (fun q ↦ ?_))
    congr 1; funext t
    have h1' : ofU (seqCons [()] (eSeq c) t) = seqCons [A.initSym] c t := by
      cases t with
      | zero => simp [seqCons_zero, ofU, hp0]
      | succ t' => simp [seqCons_succ, eSeq, eL, hof_to]
    have h2' : ofU (eSeq c t) = c t := hof_to (c t)
    change A.trans.toFun (ofU (seqCons [()] (eSeq c) t)) (ofU (eSeq c t)) _ _ = _
    rw [h1', h2']

end UnitPushdown

end Papers.arxiv_1701_08703
