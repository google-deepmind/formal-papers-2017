module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tick-Accounted List Combinators and Bitmask Bipartite Matching (`arXiv:1709.09152`, Section 4)

Provides computable `Cslib.Algorithms.Lean.TimeM ℕ` list combinators (`mapListM`, `anyListM`,
`allListM`, `filterListM`) and an exact `2 ^ m` bitmask bipartite matching DP (`bitmaskMatchM`)
used as the child-matching subroutine of `TreeEmbedDP.rootedTreeEmbedM`.

## Main definitions

- `mapListM`, `anyListM`, `allListM`, `filterListM`: tick-accounted list combinators.
- `bitmaskMatchM`: exact bipartite matching DP over a `2 ^ m` bitmask array in `TimeM ℕ`.

## Main results

- `mapListM_ret`, `mapListM_time_le`, `anyListM_ret`, `anyListM_time_le`,
  `allListM_ret`, `allListM_time_le`, `filterListM_ret`, `filterListM_time_le`.
- `bitmaskMatchM_ret`, `bitmaskMatchM_time_le`: exact soundness/completeness and
  `O((ws.length + 1) * 2 ^ m * (m + 1))` runtime bound.
-/

public section

open Cslib.Algorithms.Lean

namespace Papers.arxiv_1709_09152

/-! ### 1. Tick-Accounted `TimeM ℕ` Combinators -/

section TimeMHelpers

/-- Map a `TimeM ℕ` computation over a list, ticking `1` per list element. -/
def mapListM {α β : Type*} (f : α → TimeM ℕ β) : List α → TimeM ℕ (List β)
  | [] => TimeM.tick 1 *> pure []
  | a :: l => do
    let b ← f a
    let bs ← mapListM f l
    TimeM.tick 1
    pure (b :: bs)

theorem mapListM_ret {α β : Type*} (f : α → TimeM ℕ β) (l : List α) :
    (mapListM f l).ret = l.map (fun a ↦ (f a).ret) := by
  induction l with
  | nil => simp [mapListM]
  | cons a l ih => simp [mapListM, ih]

theorem mapListM_time_le {α β : Type*} (f : α → TimeM ℕ β) (l : List α) {B : ℕ}
    (hB : ∀ a ∈ l, (f a).time ≤ B) :
    (mapListM f l).time ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [mapListM]
  | cons a l ih =>
    have ha := hB a (by simp)
    have hl := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
    simp only [mapListM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons,
      add_zero]
    linarith

/-- Existential check over a list in `TimeM ℕ`, ticking `1` per element. -/
def anyListM {α : Type*} (f : α → TimeM ℕ Bool) : List α → TimeM ℕ Bool
  | [] => TimeM.tick 1 *> pure false
  | a :: l => do
    TimeM.tick 1
    let b ← f a
    if b then pure true else anyListM f l

theorem anyListM_ret {α : Type*} (f : α → TimeM ℕ Bool) (l : List α) :
    (anyListM f l).ret = true ↔ ∃ a ∈ l, (f a).ret = true := by
  induction l with
  | nil => simp [anyListM]
  | cons a l ih =>
    simp only [anyListM, TimeM.ret_bind]
    cases hb : (f a).ret
    · simp only [Bool.false_eq_true, ↓reduceIte, ih, List.mem_cons, exists_eq_or_imp, hb,
        false_or]
    · simp [hb]

theorem anyListM_time_le {α : Type*} (f : α → TimeM ℕ Bool) (l : List α) {B : ℕ}
    (hB : ∀ a ∈ l, (f a).time ≤ B) :
    (anyListM f l).time ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [anyListM]
  | cons a l ih =>
    have ha := hB a (by simp)
    have hl := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
    simp only [anyListM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · simp only [TimeM.time_pure]; nlinarith
    · nlinarith

/-- Universal check over a list in `TimeM ℕ`, ticking `1` per element. -/
def allListM {α : Type*} (f : α → TimeM ℕ Bool) : List α → TimeM ℕ Bool
  | [] => TimeM.tick 1 *> pure true
  | a :: l => do
    TimeM.tick 1
    let b ← f a
    if b then allListM f l else pure false

theorem allListM_ret {α : Type*} (f : α → TimeM ℕ Bool) (l : List α) :
    (allListM f l).ret = true ↔ ∀ a ∈ l, (f a).ret = true := by
  induction l with
  | nil => simp [allListM]
  | cons a l ih =>
    simp only [allListM, TimeM.ret_bind]
    cases hb : (f a).ret
    · simp [hb]
    · simp [ih, hb]

theorem allListM_time_le {α : Type*} (f : α → TimeM ℕ Bool) (l : List α) {B : ℕ}
    (hB : ∀ a ∈ l, (f a).time ≤ B) :
    (allListM f l).time ≤ l.length * (B + 1) + 1 := by
  induction l with
  | nil => simp [allListM]
  | cons a l ih =>
    have ha := hB a (by simp)
    have hl := ih (fun x hx ↦ hB x (List.mem_cons_of_mem a hx))
    simp only [allListM, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    split_ifs
    · nlinarith
    · simp only [TimeM.time_pure]; nlinarith

/-- Filter a list in `TimeM ℕ`, ticking `1` per element. -/
def filterListM {α : Type*} (p : α → Bool) : List α → TimeM ℕ (List α)
  | [] => TimeM.tick 1 *> pure []
  | a :: l => do
    TimeM.tick 1
    let rest ← filterListM p l
    pure (if p a then a :: rest else rest)

theorem filterListM_ret {α : Type*} (p : α → Bool) (l : List α) :
    (filterListM p l).ret = l.filter p := by
  induction l with
  | nil => simp [filterListM]
  | cons a l ih =>
    simp only [filterListM, TimeM.ret_bind, TimeM.ret_pure, ih, List.filter_cons]

theorem filterListM_time_le {α : Type*} (p : α → Bool) (l : List α) :
    (filterListM p l).time ≤ l.length + 1 := by
  induction l with
  | nil => simp [filterListM]
  | cons a l ih =>
    simp only [filterListM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, List.length_cons]
    omega

end TimeMHelpers

/-! ### 2. Exact `2^m` Bitmask Bipartite Matching DP -/

section BitmaskMatching

private def bitmaskCheckMaskM (m : ℕ) (okW : Fin m → Bool) (prev : Array Bool)
    (mask : Fin (2 ^ m)) : TimeM ℕ Bool := do
  TimeM.tick 1
  if prev.getD mask.val false then
    pure true
  else
    anyListM (fun i : Fin m ↦ do
      TimeM.tick 1
      pure (mask.val.testBit i.val && okW i && prev.getD (mask.val ^^^ (2 ^ i.val)) false))
      (List.finRange m)

private lemma bitmaskCheckMaskM_ret (m : ℕ) (okW : Fin m → Bool) (prev : Array Bool)
    (mask : Fin (2 ^ m)) :
    (bitmaskCheckMaskM m okW prev mask).ret = true ↔
      prev.getD mask.val false = true ∨
      ∃ i : Fin m, mask.val.testBit i.val = true ∧ okW i = true ∧
        prev.getD (mask.val ^^^ (2 ^ i.val)) false = true := by
  simp only [bitmaskCheckMaskM, TimeM.ret_bind]
  cases hp : prev.getD mask.val false
  · simp only [Bool.false_eq_true, ↓reduceIte, false_or, anyListM_ret, List.mem_finRange, true_and,
      TimeM.ret_bind, TimeM.ret_pure, Bool.and_eq_true, and_assoc]
  · simp

private lemma bitmaskCheckMaskM_time_le (m : ℕ) (okW : Fin m → Bool) (prev : Array Bool)
    (mask : Fin (2 ^ m)) :
    (bitmaskCheckMaskM m okW prev mask).time ≤ 2 * m + 2 := by
  simp only [bitmaskCheckMaskM, TimeM.time_bind, TimeM.time_tick]
  split_ifs
  · simp only [TimeM.time_pure]; omega
  · have h := anyListM_time_le (B := 1)
      (fun i : Fin m ↦ do
        TimeM.tick 1
        pure (mask.val.testBit i.val && okW i && prev.getD (mask.val ^^^ (2 ^ i.val)) false))
      (List.finRange m) (fun _ _ ↦ by simp)
    rw [List.length_finRange] at h
    omega

private def bitmaskStepM (m : ℕ) (okW : Fin m → Bool) (prev : Array Bool) :
    TimeM ℕ (Array Bool) := do
  let res ← mapListM (bitmaskCheckMaskM m okW prev) (List.finRange (2 ^ m))
  TimeM.tick 1
  pure res.toArray

private lemma bitmaskStepM_getD (m : ℕ) (okW : Fin m → Bool) (prev : Array Bool)
    (mask : Fin (2 ^ m)) :
    (bitmaskStepM m okW prev).ret.getD mask.val false = true ↔
      prev.getD mask.val false = true ∨
      ∃ i : Fin m, mask.val.testBit i.val = true ∧ okW i = true ∧
        prev.getD (mask.val ^^^ (2 ^ i.val)) false = true := by
  simp only [bitmaskStepM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret]
  have hlt : mask.val < ((List.finRange (2 ^ m)).map
      (fun x ↦ (bitmaskCheckMaskM m okW prev x).ret)).toArray.size := by
    simp [mask.isLt]
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
  simp [bitmaskCheckMaskM_ret]

private lemma bitmaskStepM_time_le (m : ℕ) (okW : Fin m → Bool) (prev : Array Bool) :
    (bitmaskStepM m okW prev).time ≤ 2 ^ m * (2 * m + 3) + 2 := by
  simp only [bitmaskStepM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have h := mapListM_time_le (bitmaskCheckMaskM m okW prev) (List.finRange (2 ^ m))
    (fun mask _ ↦ bitmaskCheckMaskM_time_le m okW prev mask)
  rw [List.length_finRange] at h
  nlinarith

private def bitmaskLoopM {β : Type*} (m : ℕ) (ok : Fin m → β → Bool) :
    List β → Array Bool → TimeM ℕ (Array Bool)
  | [], prev => TimeM.tick 1 *> pure prev
  | w :: ws, prev => do
    let next ← bitmaskStepM m (fun i ↦ ok i w) prev
    bitmaskLoopM m ok ws next

/-- Exact bipartite matching DP in `TimeM ℕ`: decides whether `Fin m` can be injected into
`Fin ws.length` along relation `ok`. -/
def bitmaskMatchM {β : Type*} (m : ℕ) (ok : Fin m → β → Bool) (ws : List β) : TimeM ℕ Bool := do
  let initList ← mapListM (fun mask : Fin (2 ^ m) ↦ TimeM.tick 1 *> pure (decide (mask.val = 0)))
    (List.finRange (2 ^ m))
  let final ← bitmaskLoopM m ok ws initList.toArray
  TimeM.tick 1
  pure (final.getD (2 ^ m - 1) false)

private lemma bitmaskLoopM_inv {β : Type*} (m : ℕ) (ok : Fin m → β → Bool) :
    ∀ (ws : List β) (prev : Array Bool)
      (P : Fin (2 ^ m) → Prop),
      (∀ mask : Fin (2 ^ m), prev.getD mask.val false = true ↔ P mask) →
      ∀ mask : Fin (2 ^ m),
        (bitmaskLoopM m ok ws prev).ret.getD mask.val false = true ↔
          ∃ (s₀ : Fin (2 ^ m)), P s₀ ∧
            (∀ i : Fin m, s₀.val.testBit i.val = true → mask.val.testBit i.val = true) ∧
            ∃ (f : {i : Fin m // mask.val.testBit i.val = true ∧
                s₀.val.testBit i.val = false} ↪ Fin ws.length),
              ∀ i, ok i.1 ws[f i] = true := by
  intro ws
  induction ws with
  | nil =>
    intro prev P hP mask
    simp only [bitmaskLoopM, TimeM.ret_seqRight, TimeM.ret_pure, hP]
    constructor
    · intro hPm
      refine ⟨mask, hPm, fun _ h ↦ h, ⟨fun i ↦ absurd i.2.1 (by simp [i.2.2]), ?_⟩,
        fun i ↦ absurd i.2.1 (by simp [i.2.2])⟩
      intro a; exact absurd a.2.1 (by simp [a.2.2])
    · rintro ⟨s₀, hs₀, hsub, ⟨f, _⟩, _⟩
      have heq : s₀ = mask := by
        apply Fin.ext
        apply Nat.eq_of_testBit_eq
        intro j
        by_cases hj : j < m
        · cases hb : s₀.val.testBit j
          · cases hm : mask.val.testBit j
            · rfl
            · exact absurd (f ⟨⟨j, hj⟩, hm, hb⟩).isLt (by simp)
          · exact (hsub ⟨j, hj⟩ hb).symm
        · have h1 : s₀.val.testBit j = false := Nat.testBit_lt_two_pow
            (lt_of_lt_of_le s₀.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
          have h2 : mask.val.testBit j = false := Nat.testBit_lt_two_pow
            (lt_of_lt_of_le mask.isLt (Nat.pow_le_pow_right (by omega) (by omega)))
          rw [h1, h2]
      exact heq ▸ hs₀
  | cons w ws ih =>
    intro prev P hP mask
    simp only [bitmaskLoopM, TimeM.ret_bind]
    let next := (bitmaskStepM m (fun i ↦ ok i w) prev).ret
    let Q (s : Fin (2 ^ m)) : Prop :=
      P s ∨ ∃ i : Fin m, s.val.testBit i.val = true ∧ ok i w = true ∧
        P ⟨s.val ^^^ (2 ^ i.val),
          Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right (by omega) i.isLt)⟩
    have hQ : ∀ s : Fin (2 ^ m), next.getD s.val false = true ↔ Q s := by
      intro s
      rw [bitmaskStepM_getD, hP s]
      constructor
      · rintro (h | ⟨i, htb, hok, hp⟩)
        · exact Or.inl h
        · right; refine ⟨i, htb, hok, ?_⟩
          exact (hP ⟨s.val ^^^ 2 ^ i.val,
            Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right (by omega) i.isLt)⟩).mp hp
      · rintro (h | ⟨i, htb, hok, hp⟩)
        · exact Or.inl h
        · right; refine ⟨i, htb, hok, ?_⟩
          exact (hP ⟨s.val ^^^ 2 ^ i.val,
            Nat.xor_lt_two_pow s.isLt (Nat.pow_lt_pow_right (by omega) i.isLt)⟩).mpr hp
    rw [ih next Q hQ mask]
    constructor
    · rintro ⟨s₁, hQs₁, hsub₁, f, hf⟩
      rcases hQs₁ with hPs₁ | ⟨i₀, hi₀_bit, hi₀_ok, hPs₀⟩
      · refine ⟨s₁, hPs₁, hsub₁,
          ⟨fun x ↦ (f x).succ, fun a b h ↦ f.injective (Fin.succ_inj.mp h)⟩,
          fun x ↦ ?_⟩
        change ok x.1 (w :: ws)[(f x).val + 1] = true
        simpa using hf x
      · let s₀ : Fin (2 ^ m) :=
          ⟨s₁.val ^^^ 2 ^ i₀.val,
            Nat.xor_lt_two_pow s₁.isLt (Nat.pow_lt_pow_right (by omega) i₀.isLt)⟩
        have hs₀_bit : ∀ j : Fin m,
            s₀.val.testBit j.val = (if j = i₀ then false else s₁.val.testBit j.val) := by
          intro j
          simp only [s₀, Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hji : j = i₀
          · subst hji; simp [hi₀_bit]
          · have hne : i₀.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
            simp [hji, hne]
        have hsub₀ : ∀ j : Fin m, s₀.val.testBit j.val = true → mask.val.testBit j.val = true := by
          intro j hj
          rw [hs₀_bit j] at hj
          by_cases hji : j = i₀
          · simp [hji] at hj
          · simp only [hji, ↓reduceIte] at hj; exact hsub₁ j hj
        let dropX (x : {j : Fin m // mask.val.testBit j.val = true ∧ s₀.val.testBit j.val = false})
            (h : x.1 ≠ i₀) :
            {j : Fin m // mask.val.testBit j.val = true ∧ s₁.val.testBit j.val = false} :=
          ⟨x.1, x.2.1, by
            have h2 := x.2.2; rw [hs₀_bit x.1] at h2; simp only [h, ↓reduceIte] at h2; exact h2⟩
        let gFun : {j : Fin m // mask.val.testBit j.val = true ∧ s₀.val.testBit j.val = false} →
            Fin (w :: ws).length := fun x ↦
          if h : x.1 = i₀ then ⟨0, by simp⟩
          else (f (dropX x h)).succ
        have hg_inj : Function.Injective gFun := by
          intro a b heq
          dsimp only [gFun] at heq
          by_cases ha : a.1 = i₀ <;> by_cases hb : b.1 = i₀
          · exact Subtype.ext (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceDIte] at heq
            exact absurd (congrArg Fin.val heq) (by simp)
          · simp only [ha, hb, ↓reduceDIte] at heq
            exact absurd (congrArg Fin.val heq) (by simp)
          · simp only [ha, hb, ↓reduceDIte] at heq
            have h1 : dropX a ha = dropX b hb := f.injective (Fin.succ_inj.mp heq)
            have hval : (dropX a ha).1 = (dropX b hb).1 := congrArg Subtype.val h1
            exact Subtype.ext hval
        refine ⟨s₀, hPs₀, hsub₀, ⟨gFun, hg_inj⟩, fun x ↦ ?_⟩
        change ok x.1 (w :: ws)[(gFun x).val] = true
        dsimp only [gFun]
        by_cases hx : x.1 = i₀
        · simp only [hx, ↓reduceDIte, List.getElem_cons_zero]; exact hi₀_ok
        · simp only [hx, ↓reduceDIte, Fin.val_succ, List.getElem_cons_succ]
          simpa [dropX] using hf (dropX x hx)
    · rintro ⟨s₀, hPs₀, hsub₀, g, hg⟩
      by_cases hhit : ∃ x : {j : Fin m // mask.val.testBit j.val = true ∧
          s₀.val.testBit j.val = false}, (g x).val = 0
      · obtain ⟨x₀, hx₀_zero⟩ := hhit
        let i₀ : Fin m := x₀.1
        let s₁ : Fin (2 ^ m) :=
          ⟨s₀.val ^^^ 2 ^ i₀.val,
            Nat.xor_lt_two_pow s₀.isLt (Nat.pow_lt_pow_right (by omega) i₀.isLt)⟩
        have hs₁_bit : ∀ j : Fin m,
            s₁.val.testBit j.val = (if j = i₀ then true else s₀.val.testBit j.val) := by
          intro j
          simp only [s₁, Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hji : j = i₀
          · subst hji; have := x₀.2.2; simp [i₀, this]
          · have hne : i₀.val ≠ j.val := fun h ↦ hji (Fin.ext h.symm)
            simp [hji, hne]
        have hs₁_xor : s₁.val ^^^ 2 ^ i₀.val = s₀.val := by
          simp only [s₁, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero]
        have hQs₁ : Q s₁ := by
          right
          refine ⟨i₀, by rw [hs₁_bit i₀]; simp, ?_, ?_⟩
          · have hok := hg x₀
            have hgx : g x₀ = ⟨0, by simp⟩ := Fin.ext hx₀_zero
            simpa [hgx] using hok
          · convert hPs₀ using 1; exact Fin.ext hs₁_xor
        have hsub₁ : ∀ j : Fin m, s₁.val.testBit j.val = true → mask.val.testBit j.val = true := by
          intro j hj
          rw [hs₁_bit j] at hj
          by_cases hji : j = i₀
          · subst hji; exact x₀.2.1
          · simp only [hji, ↓reduceIte] at hj; exact hsub₀ j hj
        let liftX (y : {j : Fin m // mask.val.testBit j.val = true ∧
            s₁.val.testBit j.val = false}) :
            {j : Fin m // mask.val.testBit j.val = true ∧ s₀.val.testBit j.val = false} :=
          ⟨y.1, y.2.1, by
            have hne : y.1 ≠ i₀ := fun h ↦ by
              have h2 := y.2.2; rw [hs₁_bit y.1] at h2; simp [h] at h2
            have h2 := y.2.2; rw [hs₁_bit y.1] at h2; simp only [hne, ↓reduceIte] at h2; exact h2⟩
        have hgy_pos : ∀ y, 0 < (g (liftX y)).val := by
          intro y
          by_contra h0
          have hval0 : (g (liftX y)).val = 0 := by omega
          have heq : liftX y = x₀ := g.injective (Fin.ext (hval0.trans hx₀_zero.symm))
          have hne : y.1 ≠ i₀ := fun h ↦ by
            have h2 := y.2.2; rw [hs₁_bit y.1] at h2; simp [h] at h2
          exact hne (congrArg Subtype.val heq)
        let fFun (y : {j : Fin m // mask.val.testBit j.val = true ∧
            s₁.val.testBit j.val = false}) : Fin ws.length :=
          ⟨(g (liftX y)).val - 1, by
            have hlt := (g (liftX y)).isLt; simp only [List.length_cons] at hlt
            have hpos := hgy_pos y; omega⟩
        have hf_inj : Function.Injective fFun := by
          intro a b heq
          have ha_pos := hgy_pos a; have hb_pos := hgy_pos b
          have hval : (g (liftX a)).val = (g (liftX b)).val := by
            have := congrArg Fin.val heq; dsimp only [fFun] at this; omega
          have h1 : liftX a = liftX b := g.injective (Fin.ext hval)
          have hval' : (liftX a).1 = (liftX b).1 := congrArg Subtype.val h1
          exact Subtype.ext hval'
        refine ⟨s₁, hQs₁, hsub₁, ⟨fFun, hf_inj⟩, fun y ↦ ?_⟩
        have hok := hg (liftX y)
        have hpos := hgy_pos y
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : (g (liftX y)).val ≠ 0)
        have hidx : (w :: ws)[(g (liftX y)).val] = ws[(fFun y).val] := by
          simp [fFun, hk]
        simpa [hidx] using hok
      · push Not at hhit
        let fFun (y : {j : Fin m // mask.val.testBit j.val = true ∧
            s₀.val.testBit j.val = false}) : Fin ws.length :=
          ⟨(g y).val - 1, by
            have hlt := (g y).isLt; simp only [List.length_cons] at hlt
            have hne := hhit y; omega⟩
        have hf_inj : Function.Injective fFun := by
          intro a b heq
          have ha := hhit a; have hb := hhit b
          have hval : (g a).val = (g b).val := by
            have := congrArg Fin.val heq; dsimp only [fFun] at this; omega
          exact g.injective (Fin.ext hval)
        refine ⟨s₀, Or.inl hPs₀, hsub₀, ⟨fFun, hf_inj⟩, fun y ↦ ?_⟩
        have hok := hg y
        have hne := hhit y
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hne
        have hidx : (w :: ws)[(g y).val] = ws[(fFun y).val] := by
          simp [fFun, hk]
        simpa [hidx] using hok

/-- Exact correctness of `bitmaskMatchM`: returns `true` iff there exists an injection
`f : Fin m ↪ Fin ws.length` such that `ok i ws[f i] = true` for all `i`. -/
theorem bitmaskMatchM_ret {β : Type*} (m : ℕ) (ok : Fin m → β → Bool) (ws : List β) :
    (bitmaskMatchM m ok ws).ret = true ↔
      ∃ f : Fin m ↪ Fin ws.length, ∀ i : Fin m, ok i ws[f i] = true := by
  simp only [bitmaskMatchM, TimeM.ret_bind, TimeM.ret_pure, mapListM_ret,
    TimeM.ret_seqRight]
  let initArr :=
    ((List.finRange (2 ^ m)).map fun mask : Fin (2 ^ m) ↦ decide (mask.val = 0)).toArray
  have hinit : ∀ mask : Fin (2 ^ m), initArr.getD mask.val false = true ↔ mask.val = 0 := by
    intro mask
    have hlt : mask.val < initArr.size := by simp [initArr, mask.isLt]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlt]
    simp [initArr]
  have hfull_lt : 2 ^ m - 1 < 2 ^ m := Nat.sub_lt (Nat.two_pow_pos m) Nat.one_pos
  have hinv := bitmaskLoopM_inv m ok ws initArr (fun s ↦ s.val = 0) hinit ⟨2 ^ m - 1, hfull_lt⟩
  change (bitmaskLoopM m ok ws initArr).ret.getD (2 ^ m - 1) false = true ↔ _
  rw [hinv]
  have hfull_bit : ∀ i : Fin m, (2 ^ m - 1).testBit i.val = true := fun i ↦ by
    rw [Nat.testBit_two_pow_sub_one]; exact decide_eq_true i.isLt
  constructor
  · rintro ⟨s₀, hs₀, _, f, hf⟩
    have hs₀_bit : ∀ i : Fin m, s₀.val.testBit i.val = false := fun i ↦ by rw [hs₀]; simp
    let e : Fin m ≃
        {i : Fin m // (2 ^ m - 1).testBit i.val = true ∧ s₀.val.testBit i.val = false} :=
      { toFun := fun i ↦ ⟨i, hfull_bit i, hs₀_bit i⟩
        invFun := Subtype.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    exact ⟨e.toEmbedding.trans f, fun i ↦ hf (e i)⟩
  · rintro ⟨f, hf⟩
    let s₀ : Fin (2 ^ m) := ⟨0, Nat.two_pow_pos m⟩
    have hs₀_bit : ∀ i : Fin m, s₀.val.testBit i.val = false := fun i ↦ by simp [s₀]
    refine ⟨s₀, rfl, fun i h ↦ by simp [s₀] at h,
      ⟨fun x ↦ f x.1, fun a b h ↦ Subtype.ext (f.injective h)⟩, fun x ↦ hf x.1⟩

/-- Time bound for `bitmaskMatchM`. -/
theorem bitmaskMatchM_time_le {β : Type*} (m : ℕ) (ok : Fin m → β → Bool) (ws : List β) :
    (bitmaskMatchM m ok ws).time ≤ 6 * (ws.length + 1) * 2 ^ m * (m + 1) + 4 := by
  have hloop : ∀ (l : List β) (prev : Array Bool),
      (bitmaskLoopM m ok l prev).time ≤ l.length * (2 ^ m * (2 * m + 3) + 2) + 1 := by
    intro l
    induction l with
    | nil => intro _; simp [bitmaskLoopM]
    | cons w l ih =>
      intro prev
      simp only [bitmaskLoopM, TimeM.time_bind, List.length_cons]
      have h1 := bitmaskStepM_time_le m (fun i ↦ ok i w) prev
      have h2 := ih (bitmaskStepM m (fun i ↦ ok i w) prev).ret
      nlinarith
  simp only [bitmaskMatchM, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
  have hinit := mapListM_time_le (B := 1)
    (fun mask : Fin (2 ^ m) ↦ TimeM.tick 1 *> pure (decide (mask.val = 0)))
    (List.finRange (2 ^ m)) (fun _ _ ↦ by simp)
  rw [List.length_finRange] at hinit
  have hl := hloop ws
    ((mapListM (fun mask : Fin (2 ^ m) ↦ TimeM.tick 1 *> pure (decide (mask.val = 0)))
      (List.finRange (2 ^ m))).ret.toArray)
  have h2pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hterm : ws.length * (2 ^ m * (2 * m + 3) + 2) ≤
      ws.length * (6 * 2 ^ m * (m + 1)) := by
    refine Nat.mul_le_mul_left ws.length ?_
    nlinarith
  have hinit_le : 2 ^ m * (1 + 1) + 1 ≤ 6 * 2 ^ m * (m + 1) := by nlinarith
  have hexp : 6 * (ws.length + 1) * 2 ^ m * (m + 1) =
      ws.length * (6 * 2 ^ m * (m + 1)) + 6 * 2 ^ m * (m + 1) := by ring
  omega

end BitmaskMatching

end Papers.arxiv_1709_09152
