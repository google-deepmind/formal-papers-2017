module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prajeet Bajpai, Peter G. Doyle,
   "Equivariant division", arXiv:1704.04089v1, https://arxiv.org/abs/1704.04089. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Basic.Finite.Defs
public import Papers.arxiv_1704_04089.Defs

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Find
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Function.Iterate
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Finitely Cancelling Subgroups and the Feldman–Propp Method

This module formalizes Section 2 (and the finite division method claim in Section 6.2) of
Bajpai and Doyle, *Equivariant division* (`arXiv:1704.04089v1`): bijection subtraction via
path-chasing, the recursive Feldman–Propp quotient `fpQuotient` with full equivariance,
finite cancellation for subgroups fixing a basepoint, the Feldman–Propp parallelization
`fpParallel` with full equivariance and reduction of finite cancellation to parallel
bijections, and the concrete witness `fpFiniteDivisionMethod`.

All results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1704_04089.subBijection`, `Papers.arxiv_1704_04089.subBijection_equiv`:
  subtraction of a partial bijection `g : ↥s ≃ ↥t` (with `s` finite) from `f : α ≃ β`
  and its equivariance under arbitrary bijections.
- `Papers.arxiv_1704_04089.fpQuotient`, `Papers.arxiv_1704_04089.fpQuotient_equivAction`:
  the Feldman–Propp quotient bijection and its full equivariance under `α`, `β`, `γ`.
- `Papers.arxiv_1704_04089.isFinitelyCancelling_of_mem_fixedPoints`:
  any subgroup with a global fixed point on finite `C` is finitely cancelling.
- `Papers.arxiv_1704_04089.fpParallel`, `Papers.arxiv_1704_04089.fpParallel_equivAction`,
  `Papers.arxiv_1704_04089.isFinitelyCancelling_iff_parallel`:
  Feldman–Propp parallelization, full equivariance, and reduction of finite cancellation to
  parallel bijections.
- `Papers.arxiv_1704_04089.fpFiniteDivisionMethod`:
  finite division method induced by choosing a basepoint `bp : C`.

## Source correspondence

- Section 2, Proposition 1 (`equi.tex:188-230`): `subBijection`, `fpQuotient`,
  `isFinitelyCancelling_of_mem_fixedPoints`, `isFinitelyCancelling_of_forall_eq`.
- Section 2, Proposition 2 (`equi.tex:232-269`): `fpParallel`, `fpParallel_isParallel`,
  `rowEquiv_fpParallel`, `fpParallel_equivAction`, `isFinitelyCancelling_iff_parallel`.
- Section 6.2 (`equi.tex:864-865`): `fpFiniteDivisionMethod`, `smul_fpFiniteDivisionMethod`.

## Formalization notes

Throughout Sections 1–2, `equi.tex:118` fixes `C` to be finite; `[Finite C]` is accordingly
required by `fpQuotient`, `isFinitelyCancelling_of_mem_fixedPoints`, `fpParallel`, and
`fpFiniteDivisionMethod`.
-/

public section

namespace Papers.arxiv_1704_04089

/-! ### Bijection subtraction -/

section SubBijection

/-- Path-chasing sequence used to subtract `g : ↥s ≃ ↥t` from `f : α ≃ β`:
starting at `f a`, repeatedly apply `f ∘ g.symm` while the current value lies in `t`. -/
noncomputable def subIter {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (g : ↥s ≃ ↥t) (a : α) : ℕ → β
  | 0 => f a
  | n + 1 =>
    @dite _ (subIter f g a n ∈ t) (Classical.propDecidable _)
      (fun h ↦ f (g.symm ⟨subIter f g a n, h⟩))
      (fun _ ↦ subIter f g a n)

/-- Base case of `subIter`. -/
@[simp]
theorem subIter_zero {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (g : ↥s ≃ ↥t) (a : α) :
    subIter f g a 0 = f a := by
  rfl

/-- Inductive step of `subIter`. -/
theorem subIter_succ {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (g : ↥s ≃ ↥t) (a : α) (n : ℕ) :
    subIter f g a (n + 1) =
      @dite _ (subIter f g a n ∈ t) (Classical.propDecidable _)
        (fun h ↦ f (g.symm ⟨subIter f g a n, h⟩))
        (fun _ ↦ subIter f g a n) := by
  rfl

private theorem subIter_succ_of_mem {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (g : ↥s ≃ ↥t) (a : α) (n : ℕ) (h : subIter f g a n ∈ t) :
    subIter f g a (n + 1) = f (g.symm ⟨subIter f g a n, h⟩) := by
  rw [subIter_succ]
  exact dite_eq_left h

private theorem subIter_succ_of_notMem {α β : Type*} {s : Set α} {t : Set β}
    (f : α → β) (g : ↥s ≃ ↥t) (a : α) (n : ℕ) (h : subIter f g a n ∉ t) :
    subIter f g a (n + 1) = subIter f g a n := by
  rw [subIter_succ]
  exact dite_eq_right h

private theorem subIter_ne_of_lt {α β : Type*} {s : Set α} {t : Set β}
    (f : α ≃ β) (g : ↥s ≃ ↥t) {a : α} (ha : a ∉ s) :
    ∀ {m n : ℕ}, m < n → (∀ k < n, subIter f g a k ∈ t) →
      subIter f g a m ≠ subIter f g a n := by
  intro m
  induction m with
  | zero =>
    intro n hmn ht heq
    cases n with
    | zero => omega
    | succ n' =>
      have hk : subIter f g a n' ∈ t := ht n' (Nat.lt_succ_self n')
      rw [subIter_zero, subIter_succ_of_mem f g a n' hk] at heq
      have ha_eq : a = (g.symm ⟨subIter f g a n', hk⟩).1 := f.injective heq
      exact ha (ha_eq ▸ (g.symm ⟨subIter f g a n', hk⟩).2)
  | succ m' ih =>
    intro n hmn ht heq
    cases n with
    | zero => omega
    | succ n' =>
      have hmn' : m' < n' := Nat.succ_lt_succ_iff.mp hmn
      have hm' : subIter f g a m' ∈ t := ht m' (Nat.lt_trans hmn' (Nat.lt_succ_self n'))
      have hn' : subIter f g a n' ∈ t := ht n' (Nat.lt_succ_self n')
      rw [subIter_succ_of_mem f g a m' hm', subIter_succ_of_mem f g a n' hn'] at heq
      have hinj := g.symm.injective (Subtype.ext (f.injective heq))
      exact ih hmn' (fun k hk ↦ ht k (Nat.lt_trans hk (Nat.lt_succ_self n')))
        (congr_arg Subtype.val hinj)

/-- For any `a ∉ s`, the path-chasing sequence eventually leaves `t` when `s` is finite. -/
theorem subIter_exits {α β : Type*} {s : Set α} {t : Set β} [Finite s]
    (f : α ≃ β) (g : ↥s ≃ ↥t) {a : α} (ha : a ∉ s) :
    ∃ n : ℕ, subIter f g a n ∉ t := by
  classical
  by_contra h
  push Not at h
  have : Finite t := Finite.of_equiv ↥s g
  obtain ⟨m, n, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n ↦ (⟨subIter f g a n, h n⟩ : ↥t))
  have heq' : subIter f g a m = subIter f g a n := congr_arg Subtype.val heq
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · exact subIter_ne_of_lt f g ha hmn (fun k _ ↦ h k) heq'
  · exact subIter_ne_of_lt f g ha hnm (fun k _ ↦ h k) heq'.symm

private noncomputable def subBijectionToFun {α β : Type*} {s : Set α} {t : Set β} [Finite s]
    (f : α ≃ β) (g : ↥s ≃ ↥t) (a : ↥sᶜ) : ↥tᶜ :=
  ⟨subIter f g a.1 (@Nat.find _ (Classical.decPred _) (subIter_exits f g a.2)),
    @Nat.find_spec _ (Classical.decPred _) (subIter_exits f g a.2)⟩

private theorem subIter_symm_eq {α β : Type*} {s : Set α} {t : Set β}
    (f : α ≃ β) (g : ↥s ≃ ↥t) (a : α) {N : ℕ}
    (hmin : ∀ k < N, subIter f g a k ∈ t) :
    ∀ j ≤ N, subIter f.symm g.symm (subIter f g a N) j = f.symm (subIter f g a (N - j)) := by
  intro j
  induction j with
  | zero =>
    intro _
    simp
  | succ j ih =>
    intro hj
    have hjN : j < N := hj
    let k := N - (j + 1)
    have hkN : k < N := by omega
    have hNj : N - j = k + 1 := by omega
    have hkt : subIter f g a k ∈ t := hmin k hkN
    have hstep : subIter f g a (k + 1) = f (g.symm ⟨subIter f g a k, hkt⟩) :=
      subIter_succ_of_mem f g a k hkt
    have ihj : subIter f.symm g.symm (subIter f g a N) j =
        (g.symm ⟨subIter f g a k, hkt⟩).1 := by
      rw [ih (Nat.le_of_lt hjN), hNj, hstep, f.symm_apply_apply]
    have hsj : subIter f.symm g.symm (subIter f g a N) j ∈ s := by
      rw [ihj]
      exact (g.symm ⟨subIter f g a k, hkt⟩).2
    rw [subIter_succ_of_mem f.symm g.symm (subIter f g a N) j hsj]
    have hsub : (⟨subIter f.symm g.symm (subIter f g a N) j, hsj⟩ : ↥s) =
        g.symm ⟨subIter f g a k, hkt⟩ := Subtype.ext ihj
    rw [hsub, Equiv.symm_symm, g.apply_symm_apply]

private theorem subBijectionToFun_left_inv {α β : Type*} {s : Set α} {t : Set β}
    [Finite s] [Finite t] (f : α ≃ β) (g : ↥s ≃ ↥t) (a : ↥sᶜ) :
    subBijectionToFun f.symm g.symm (subBijectionToFun f g a) = a := by
  classical
  ext
  dsimp only [subBijectionToFun]
  let N := @Nat.find _ (Classical.decPred _) (subIter_exits f g a.2)
  have hmin : ∀ k < N, subIter f g a.1 k ∈ t := fun k hk ↦ by
    by_contra hnt
    exact @Nat.find_min _ (Classical.decPred _) (subIter_exits f g a.2) k hk hnt
  have hfind :
      @Nat.find _ (Classical.decPred _)
        (subIter_exits f.symm g.symm
          (@Nat.find_spec _ (Classical.decPred _) (subIter_exits f g a.2))) = N := by
    refine (@Nat.find_eq_iff N _ (Classical.decPred _) _).mpr ⟨?_, ?_⟩
    · rw [subIter_symm_eq f g a.1 hmin N le_rfl, Nat.sub_self, subIter_zero,
        f.symm_apply_apply]
      exact a.2
    · intro j hj
      push Not
      have hNj : N - j = N - (j + 1) + 1 := by omega
      have hkt : subIter f g a.1 (N - (j + 1)) ∈ t := hmin (N - (j + 1)) (by omega)
      rw [subIter_symm_eq f g a.1 hmin j (Nat.le_of_lt hj), hNj,
        subIter_succ_of_mem f g a.1 (N - (j + 1)) hkt, f.symm_apply_apply]
      exact (g.symm ⟨subIter f g a.1 (N - (j + 1)), hkt⟩).2
  change subIter f.symm g.symm (subIter f g a.1 N)
    (@Nat.find _ (Classical.decPred _)
      (subIter_exits f.symm g.symm
        (@Nat.find_spec _ (Classical.decPred _) (subIter_exits f g a.2)))) = a.1
  rw [hfind, subIter_symm_eq f g a.1 hmin N le_rfl, Nat.sub_self, subIter_zero,
    f.symm_apply_apply]

/-- Bijection subtraction `f - g : ↥sᶜ ≃ ↥tᶜ` defined by path-chasing for `[Finite s]`. -/
noncomputable def subBijection {α β : Type*} {s : Set α} {t : Set β} [Finite s]
    (f : α ≃ β) (g : ↥s ≃ ↥t) : ↥sᶜ ≃ ↥tᶜ where
  toFun := subBijectionToFun f g
  invFun :=
    have : Finite t := Finite.of_equiv ↥s g
    subBijectionToFun f.symm g.symm
  left_inv a :=
    have : Finite t := Finite.of_equiv ↥s g
    subBijectionToFun_left_inv f g a
  right_inv b :=
    have : Finite t := Finite.of_equiv ↥s g
    subBijectionToFun_left_inv f.symm g.symm b

/-- Coordinate evaluation of `subBijection`. -/
theorem subBijection_apply_val {α β : Type*} {s : Set α} {t : Set β} [Finite s]
    (f : α ≃ β) (g : ↥s ≃ ↥t) (a : ↥sᶜ) :
    (subBijection f g a).1 =
      subIter f g a.1 (@Nat.find _ (Classical.decPred _) (subIter_exits f g a.2)) := by
  rfl

/-- Inverse of `subBijection f g` is `subBijection f.symm g.symm`. -/
theorem subBijection_symm {α β : Type*} {s : Set α} {t : Set β}
    [Finite s] [Finite t] (f : α ≃ β) (g : ↥s ≃ ↥t) :
    (subBijection f g).symm = subBijection f.symm g.symm := by
  rfl

private theorem subIter_equiv {α α' β β' : Type*}
    {s : Set α} {t : Set β} {s' : Set α'} {t' : Set β'}
    (e₁ : α ≃ α') (e₂ : β ≃ β')
    (hs : ∀ a, a ∈ s ↔ e₁ a ∈ s') (ht : ∀ b, b ∈ t ↔ e₂ b ∈ t')
    (f : α ≃ β) (f' : α' ≃ β') (g : ↥s ≃ ↥t) (g' : ↥s' ≃ ↥t')
    (hf' : ∀ a, f' (e₁ a) = e₂ (f a))
    (hg' : ∀ x : ↥s, (g' (e₁.subtypeEquiv hs x)).1 = e₂ (g x).1)
    (a : α) (n : ℕ) :
    subIter f' g' (e₁ a) n = e₂ (subIter f g a n) := by
  have hg'_symm : ∀ y : ↥t, (g'.symm (e₂.subtypeEquiv ht y)).1 = e₁ (g.symm y).1 := by
    intro y
    have hinv := congr_arg (fun z : ↥t' ↦ (g'.symm z).1)
      (Subtype.ext (hg' (g.symm y)) :
        g' (e₁.subtypeEquiv hs (g.symm y)) = e₂.subtypeEquiv ht (g (g.symm y)))
    simpa using hinv.symm
  induction n with
  | zero =>
    simp [hf']
  | succ n ih =>
    by_cases hmem : subIter f g a n ∈ t
    · have hmem' : subIter f' g' (e₁ a) n ∈ t' := by
        rw [ih]
        exact (ht _).mp hmem
      rw [subIter_succ_of_mem f' g' (e₁ a) n hmem', subIter_succ_of_mem f g a n hmem]
      have hsymm : (g'.symm ⟨subIter f' g' (e₁ a) n, hmem'⟩).1 =
          e₁ (g.symm ⟨subIter f g a n, hmem⟩).1 := by
        have hsub : (⟨subIter f' g' (e₁ a) n, hmem'⟩ : ↥t') =
            e₂.subtypeEquiv ht ⟨subIter f g a n, hmem⟩ := Subtype.ext ih
        rw [hsub]
        exact hg'_symm ⟨subIter f g a n, hmem⟩
      rw [hsymm, hf']
    · have hmem' : subIter f' g' (e₁ a) n ∉ t' := by
        rw [ih]
        exact fun hc ↦ hmem ((ht _).mpr hc)
      rw [subIter_succ_of_notMem f' g' (e₁ a) n hmem', subIter_succ_of_notMem f g a n hmem, ih]

/-- Pointwise equivariance of `subBijection` under arbitrary bijections `e₁`, `e₂`. -/
theorem subBijection_equiv_apply {α α' β β' : Type*}
    {s : Set α} {t : Set β} {s' : Set α'} {t' : Set β'}
    [Finite s] [Finite s']
    (e₁ : α ≃ α') (e₂ : β ≃ β')
    (hs : ∀ a, a ∈ s ↔ e₁ a ∈ s') (ht : ∀ b, b ∈ t ↔ e₂ b ∈ t')
    (f : α ≃ β) (f' : α' ≃ β') (g : ↥s ≃ ↥t) (g' : ↥s' ≃ ↥t')
    (hf' : ∀ a, f' (e₁ a) = e₂ (f a))
    (hg' : ∀ x : ↥s, (g' (e₁.subtypeEquiv hs x)).1 = e₂ (g x).1)
    (a : ↥sᶜ) (a' : ↥s'ᶜ) (ha' : a'.1 = e₁ a.1) :
    (subBijection f' g' a').1 = e₂ (subBijection f g a).1 := by
  rw [subBijection_apply_val, subBijection_apply_val]
  have hiter : ∀ n, subIter f' g' a'.1 n = e₂ (subIter f g a.1 n) := by
    intro n
    rw [ha']
    exact subIter_equiv e₁ e₂ hs ht f f' g g' hf' hg' a.1 n
  have hfind :
      @Nat.find _ (Classical.decPred _) (subIter_exits f' g' a'.2) =
        @Nat.find _ (Classical.decPred _) (subIter_exits f g a.2) := by
    refine @Nat.find_congr' _ _ (Classical.decPred _) (Classical.decPred _) _ _ ?_
    intro n
    rw [hiter n]
    exact (ht (subIter f g a.1 n)).not.symm
  rw [hfind, hiter]

/-- Full equivariance of `subBijection` under bijections `e₁ : α ≃ α'`, `e₂ : β ≃ β'`. -/
theorem subBijection_equiv {α α' β β' : Type*}
    {s : Set α} {t : Set β} {s' : Set α'} {t' : Set β'}
    [Finite s] [Finite s']
    (e₁ : α ≃ α') (e₂ : β ≃ β')
    (hs : ∀ a, a ∈ s ↔ e₁ a ∈ s') (ht : ∀ b, b ∈ t ↔ e₂ b ∈ t')
    (f : α ≃ β) (g : ↥s ≃ ↥t) :
    subBijection ((e₁.symm.trans f).trans e₂)
      (((e₁.subtypeEquiv hs).symm.trans g).trans (e₂.subtypeEquiv ht)) =
      ((e₁.subtypeEquiv (fun a ↦ (hs a).not)).symm.trans (subBijection f g)).trans
        (e₂.subtypeEquiv (fun b ↦ (ht b).not)) := by
  ext a'
  obtain ⟨a, ha⟩ := (e₁.subtypeEquiv (fun x ↦ (hs x).not)).surjective a'
  have hval := subBijection_equiv_apply e₁ e₂ hs ht f ((e₁.symm.trans f).trans e₂) g
    (((e₁.subtypeEquiv hs).symm.trans g).trans (e₂.subtypeEquiv ht))
    (fun x ↦ by simp) (fun x ↦ by simp) a a' (by rw [← ha]; rfl)
  rw [hval, ← ha]
  simp

end SubBijection

/-! ### The Feldman–Propp quotient -/

section FeldmanPropp

/-- The back-and-forth map `q ∘ p : A → A` at basepoint `bp : C`,
where `p = rowMap f bp` and `q = rowMap f.symm bp`. -/
def fpCycleMap {A B C : Type*} (f : A × C ≃ B × C) (bp : C) (a : A) : A :=
  rowMap f.symm bp (rowMap f bp a)

/-- Evaluation rule for `fpCycleMap`. -/
@[simp]
theorem fpCycleMap_apply {A B C : Type*} (f : A × C ≃ B × C) (bp : C) (a : A) :
    fpCycleMap f bp a = rowMap f.symm bp (rowMap f bp a) := by
  rfl

/-- The union `X ⊆ A` of all cycles of `fpCycleMap f bp`. -/
def fpCycleSet {A B C : Type*} (f : A × C ≃ B × C) (bp : C) : Set A :=
  { a : A | ∃ k : ℕ, 1 ≤ k ∧ (fpCycleMap f bp)^[k] a = a }

/-- Membership characterization for `fpCycleSet`. -/
@[simp]
theorem mem_fpCycleSet_iff {A B C : Type*} (f : A × C ≃ B × C) (bp : C) (a : A) :
    a ∈ fpCycleSet f bp ↔ ∃ k : ℕ, 1 ≤ k ∧ (fpCycleMap f bp)^[k] a = a :=
  Iff.rfl

/-- When `A` is finite and nonempty, `fpCycleSet f bp` is nonempty. -/
theorem fpCycleSet_nonempty {A B C : Type*} [Finite A] [Nonempty A]
    (f : A × C ≃ B × C) (bp : C) : (fpCycleSet f bp).Nonempty := by
  let a₀ : A := Classical.arbitrary A
  obtain ⟨m, n, hne, heq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ ↦ (fpCycleMap f bp)^[n] a₀)
  rcases lt_or_gt_of_ne hne with hmn | hnm
  · refine ⟨(fpCycleMap f bp)^[m] a₀, n - m, Nat.sub_pos_of_lt hmn, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hmn), heq]
  · refine ⟨(fpCycleMap f bp)^[n] a₀, m - n, Nat.sub_pos_of_lt hnm, ?_⟩
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hnm), heq]

/-- `rowMap f bp` is injective on `fpCycleSet f bp`. -/
theorem fpCycleSet_injOn_rowMap {A B C : Type*} (f : A × C ≃ B × C) (bp : C) :
    (fpCycleSet f bp).InjOn (rowMap f bp) := by
  rintro a₁ ⟨k₁, hk₁, ha₁⟩ a₂ ⟨k₂, hk₂, ha₂⟩ hp
  let k := k₁ * k₂
  have hk : 1 ≤ k := Nat.mul_pos hk₁ hk₂
  have h1 : (fpCycleMap f bp)^[k] a₁ = a₁ := by
    change (fpCycleMap f bp)^[k₁ * k₂] a₁ = a₁
    rw [Function.iterate_mul]
    exact Function.iterate_fixed ha₁ k₂
  have h2 : (fpCycleMap f bp)^[k] a₂ = a₂ := by
    rw [show k = k₂ * k₁ from Nat.mul_comm k₁ k₂, Function.iterate_mul]
    exact Function.iterate_fixed ha₂ k₁
  have hsub : k - 1 + 1 = k := Nat.sub_add_cancel hk
  have hT : fpCycleMap f bp a₁ = fpCycleMap f bp a₂ := by
    simp only [fpCycleMap_apply, hp]
  calc
    a₁ = (fpCycleMap f bp)^[k] a₁ := h1.symm
    _ = (fpCycleMap f bp)^[k - 1] (fpCycleMap f bp a₁) := by
      conv_lhs => rw [← hsub, Function.iterate_succ_apply]
    _ = (fpCycleMap f bp)^[k - 1] (fpCycleMap f bp a₂) := by rw [hT]
    _ = (fpCycleMap f bp)^[k] a₂ := by
      conv_rhs => rw [← hsub, Function.iterate_succ_apply]
    _ = a₂ := h2

private theorem card_compl_fpCycleSet_lt {A B C : Type*} [Finite A]
    (f : A × C ≃ B × C) (bp : C) (hX : (fpCycleSet f bp).Nonempty) :
    Nat.card ↥((fpCycleSet f bp)ᶜ) < Nat.card A := by
  classical
  have hsum : Nat.card A = Nat.card ↥(fpCycleSet f bp) + Nat.card ↥((fpCycleSet f bp)ᶜ) := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.Set.sumCompl (fpCycleSet f bp)).symm
  have hpos : 0 < Nat.card ↥(fpCycleSet f bp) := by
    have : Nonempty ↥(fpCycleSet f bp) := hX.to_subtype
    exact Nat.card_pos
  omega

private theorem isEmpty_codomain_of_isEmpty {A B C : Type*} [IsEmpty A]
    (f : A × C ≃ B × C) (bp : C) : IsEmpty B :=
  ⟨fun b ↦ IsEmpty.false (f.symm (b, bp)).1⟩

private theorem isEmpty_of_card_le_zero {A : Type*} [Finite A] (h : Nat.card A ≤ 0) :
    IsEmpty A := by
  have h0 : Nat.card A = 0 := Nat.eq_zero_of_le_zero h
  rcases Nat.card_eq_zero.mp h0 with hem | hinf
  · exact hem
  · exact False.elim hinf.false

private def setProdUnivEquiv {α : Type*} (s : Set α) (C : Type*) :
    ↥(s ×ˢ (Set.univ : Set C)) ≃ ↥s × C where
  toFun x := (⟨x.1.1, x.2.1⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), y.1.2, trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def complProdUnivEquiv {α : Type*} (s : Set α) (C : Type*) :
    ↥((s ×ˢ (Set.univ : Set C))ᶜ) ≃ ↥(sᶜ) × C where
  toFun x := (⟨x.1.1, fun ha ↦ x.2 ⟨ha, trivial⟩⟩, x.1.2)
  invFun y := ⟨(y.1.1, y.2), fun h ↦ y.1.2 h.1⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def fpCycleImageEquiv {A B C : Type*}
    (f : A × C ≃ B × C) (bp : C) :
    ↥(fpCycleSet f bp) ≃ ↥(rowMap f bp '' fpCycleSet f bp) :=
  Equiv.Set.imageOfInjOn (rowMap f bp) (fpCycleSet f bp) (fpCycleSet_injOn_rowMap f bp)

private noncomputable def fpSubPairEquiv {A B C : Type*}
    (f : A × C ≃ B × C) (bp : C) :
    ↥(fpCycleSet f bp ×ˢ (Set.univ : Set C)) ≃
      ↥((rowMap f bp '' fpCycleSet f bp) ×ˢ (Set.univ : Set C)) :=
  ((setProdUnivEquiv (fpCycleSet f bp) C).trans
    ((fpCycleImageEquiv f bp).prodCongr (Equiv.refl C))).trans
    (setProdUnivEquiv (rowMap f bp '' fpCycleSet f bp) C).symm

private noncomputable def fpReduced {A B C : Type*} [Finite A] [Finite C]
    (f : A × C ≃ B × C) (bp : C) :
    ↥((fpCycleSet f bp)ᶜ) × C ≃ ↥((rowMap f bp '' fpCycleSet f bp)ᶜ) × C :=
  have : Finite ↥(fpCycleSet f bp ×ˢ (Set.univ : Set C)) :=
    Finite.of_equiv (↥(fpCycleSet f bp) × C) (setProdUnivEquiv (fpCycleSet f bp) C).symm
  ((complProdUnivEquiv (fpCycleSet f bp) C).symm.trans
    (subBijection f (fpSubPairEquiv f bp))).trans
    (complProdUnivEquiv (rowMap f bp '' fpCycleSet f bp) C)

private noncomputable def fpGlue {A B : Type*} (X : Set A) (Y : Set B)
    (e₁ : ↥X ≃ ↥Y) (e₂ : ↥Xᶜ ≃ ↥Yᶜ) : A ≃ B :=
  ((@Equiv.Set.sumCompl _ X (Classical.decPred _)).symm.trans (e₁.sumCongr e₂)).trans
    (@Equiv.Set.sumCompl _ Y (Classical.decPred _))

private theorem fpGlue_apply_mem {A B : Type*} {X : Set A} {Y : Set B}
    (e₁ : ↥X ≃ ↥Y) (e₂ : ↥Xᶜ ≃ ↥Yᶜ) {a : A} (ha : a ∈ X) :
    fpGlue X Y e₁ e₂ a = (e₁ ⟨a, ha⟩).1 := by
  simp [fpGlue, @Equiv.Set.sumCompl_symm_apply_of_mem _ X (Classical.decPred _) _ ha]

private theorem fpGlue_apply_notMem {A B : Type*} {X : Set A} {Y : Set B}
    (e₁ : ↥X ≃ ↥Y) (e₂ : ↥Xᶜ ≃ ↥Yᶜ) {a : A} (ha : a ∉ X) :
    fpGlue X Y e₁ e₂ a = (e₂ ⟨a, ha⟩).1 := by
  simp [fpGlue, @Equiv.Set.sumCompl_symm_apply_of_notMem _ X (Classical.decPred _) _ ha]

private noncomputable def fpQuotientAux :
    ∀ (n : ℕ) {A B C : Type*} [Finite A] [Finite B] [Finite C],
      Nat.card A ≤ n → (A × C ≃ B × C) → C → A ≃ B
  | 0, A, B, _, _, _, _, hle, f, bp =>
    let _ := isEmpty_of_card_le_zero hle
    let _ := isEmpty_codomain_of_isEmpty f bp
    Equiv.equivOfIsEmpty A B
  | n + 1, A, B, _, _, _, _, hle, f, bp =>
    @dite _ (IsEmpty A) (Classical.propDecidable _)
      (fun hA ↦
        let _ := hA
        let _ := isEmpty_codomain_of_isEmpty f bp
        Equiv.equivOfIsEmpty A B)
      (fun hA ↦
        let _ : Nonempty A := not_isEmpty_iff.mp hA
        let X := fpCycleSet f bp
        let Y := rowMap f bp '' X
        have hX : X.Nonempty := fpCycleSet_nonempty f bp
        have hcard : Nat.card ↥Xᶜ ≤ n :=
          Nat.lt_succ_iff.mp (lt_of_lt_of_le (card_compl_fpCycleSet_lt f bp hX) hle)
        fpGlue X Y (fpCycleImageEquiv f bp) (fpQuotientAux n hcard (fpReduced f bp) bp))

private theorem fpQuotientAux_congr_bound :
    ∀ {n m : ℕ} {A B C : Type*} [Finite A] [Finite B] [Finite C]
      (hn : Nat.card A ≤ n) (hm : Nat.card A ≤ m)
      (f : A × C ≃ B × C) (bp : C),
      fpQuotientAux n hn f bp = fpQuotientAux m hm f bp
  | 0, 0, A, B, _, _, _, _, hn, hm, f, bp => by
    let _ := isEmpty_of_card_le_zero hn
    exact Subsingleton.elim _ _
  | 0, m + 1, A, B, _, _, _, _, hn, hm, f, bp => by
    have hA : IsEmpty A := isEmpty_of_card_le_zero hn
    exact Subsingleton.elim _ _
  | n + 1, 0, A, B, _, _, _, _, hn, hm, f, bp => by
    have hA : IsEmpty A := isEmpty_of_card_le_zero hm
    exact Subsingleton.elim _ _
  | n + 1, m + 1, A, B, _, _, _, _, hn, hm, f, bp => by
    by_cases hA : IsEmpty A
    · exact Subsingleton.elim _ _
    · rw [fpQuotientAux, fpQuotientAux, dite_eq_right hA, dite_eq_right hA]
      dsimp only
      congr 1
      exact fpQuotientAux_congr_bound _ _ (fpReduced f bp) bp

/-- The Feldman–Propp quotient bijection `FP(f, bp) : A ≃ B` associated to a finite
bijection `f : A × C ≃ B × C` and a basepoint `bp : C`. -/
noncomputable def fpQuotient {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A × C ≃ B × C) (bp : C) : A ≃ B :=
  fpQuotientAux (Nat.card A) le_rfl f bp

/-- Any two quotients agree when `A` is empty; in particular `fpQuotient f bp` is unique. -/
theorem fpQuotient_of_isEmpty {A B C : Type*} [Finite A] [Finite B] [Finite C]
    [IsEmpty A] (f : A × C ≃ B × C) (bp : C) (h : A ≃ B) :
    fpQuotient f bp = h :=
  Subsingleton.elim _ _

private theorem rowMap_equivAction_apply {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) (bp : C) (a : A) :
    rowMap (equivAction α β γ f) (γ bp) (α a) = β (rowMap f bp a) := by
  simp

private theorem fpCycleMap_equivAction_apply {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) (bp : C) (a : A) :
    fpCycleMap (equivAction α β γ f) (γ bp) (α a) = α (fpCycleMap f bp a) := by
  simp [fpCycleMap_apply]

private theorem mem_fpCycleSet_equivAction {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) (bp : C) (a : A) :
    a ∈ fpCycleSet f bp ↔ α a ∈ fpCycleSet (equivAction α β γ f) (γ bp) := by
  have hsemi : Function.Semiconj α (fpCycleMap f bp) (fpCycleMap (equivAction α β γ f) (γ bp)) :=
    fun x ↦ (fpCycleMap_equivAction_apply α β γ f bp x).symm
  refine exists_congr fun k ↦ and_congr_right fun _ ↦ ?_
  rw [← (hsemi.iterate_right k).eq]
  exact α.injective.eq_iff.symm

private theorem mem_image_fpCycleSet_equivAction {A A' B B' C C' : Type*}
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) (bp : C) (b : B) :
    b ∈ rowMap f bp '' fpCycleSet f bp ↔
      β b ∈ rowMap (equivAction α β γ f) (γ bp) '' fpCycleSet (equivAction α β γ f) (γ bp) := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨α a, (mem_fpCycleSet_equivAction α β γ f bp a).mp ha,
      rowMap_equivAction_apply α β γ f bp a⟩
  · rintro ⟨a', ha', hfa'⟩
    obtain ⟨a, rfl⟩ := α.surjective a'
    rw [rowMap_equivAction_apply] at hfa'
    exact ⟨a, (mem_fpCycleSet_equivAction α β γ f bp a).mpr ha', β.injective hfa'⟩

private theorem fpReduced_equivAction {A A' B B' C C' : Type*}
    [Finite A] [Finite C] [Finite A'] [Finite C']
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) (bp : C) :
    let X := fpCycleSet f bp
    let X' := fpCycleSet (equivAction α β γ f) (γ bp)
    let Y := rowMap f bp '' X
    let Y' := rowMap (equivAction α β γ f) (γ bp) '' X'
    let αC : ↥Xᶜ ≃ ↥X'ᶜ := α.subtypeEquiv (fun a ↦ (mem_fpCycleSet_equivAction α β γ f bp a).not)
    let βC : ↥Yᶜ ≃ ↥Y'ᶜ :=
      β.subtypeEquiv (fun b ↦ (mem_image_fpCycleSet_equivAction α β γ f bp b).not)
    fpReduced (equivAction α β γ f) (γ bp) = equivAction αC βC γ (fpReduced f bp) := by
  intro X X' Y Y' αC βC
  let e₁ : A × C ≃ A' × C' := α.prodCongr γ
  let e₂ : B × C ≃ B' × C' := β.prodCongr γ
  let s : Set (A × C) := X ×ˢ (Set.univ : Set C)
  let t : Set (B × C) := Y ×ˢ (Set.univ : Set C)
  let s' : Set (A' × C') := X' ×ˢ (Set.univ : Set C')
  let t' : Set (B' × C') := Y' ×ˢ (Set.univ : Set C')
  have hs : ∀ p : A × C, p ∈ s ↔ e₁ p ∈ s' := by
    intro ⟨a, c⟩
    simp only [s, s', e₁, Set.mem_prod, Set.mem_univ, and_true, Equiv.prodCongr_apply]
    exact mem_fpCycleSet_equivAction α β γ f bp a
  have ht : ∀ q : B × C, q ∈ t ↔ e₂ q ∈ t' := by
    intro ⟨b, c⟩
    simp only [t, t', e₂, Set.mem_prod, Set.mem_univ, and_true, Equiv.prodCongr_apply]
    exact mem_image_fpCycleSet_equivAction α β γ f bp b
  have : Finite s := Finite.of_equiv (↥X × C) (setProdUnivEquiv X C).symm
  have : Finite s' := Finite.of_equiv (↥X' × C') (setProdUnivEquiv X' C').symm
  have hsub_eq : ∀ (ac : ↥Xᶜ) (c : C),
      (subBijection (equivAction α β γ f) (fpSubPairEquiv (equivAction α β γ f) (γ bp))
        ((complProdUnivEquiv X' C').symm (αC ac, γ c))).1 =
      e₂ (subBijection f (fpSubPairEquiv f bp)
        ((complProdUnivEquiv X C).symm (ac, c))).1 := by
    intro ac c
    exact subBijection_equiv_apply e₁ e₂ hs ht f (equivAction α β γ f)
      (fpSubPairEquiv f bp) (fpSubPairEquiv (equivAction α β γ f) (γ bp))
      (fun ⟨x, z⟩ ↦ by simp [e₁, e₂]; rfl)
      (fun ⟨⟨x, z⟩, hx, _⟩ ↦ by
        ext
        · change rowMap (equivAction α β γ f) (γ bp) (α x) = β (rowMap f bp x)
          exact rowMap_equivAction_apply α β γ f bp x
        · rfl)
      ((complProdUnivEquiv X C).symm (ac, c))
      ((complProdUnivEquiv X' C').symm (αC ac, γ c))
      rfl
  ext ⟨a'c, c'⟩
  · obtain ⟨ac, rfl⟩ := αC.surjective a'c
    obtain ⟨c, rfl⟩ := γ.surjective c'
    simpa [fpReduced, complProdUnivEquiv, αC, βC, e₂] using
      congr_arg Prod.fst (hsub_eq ac c)
  · obtain ⟨ac, rfl⟩ := αC.surjective a'c
    obtain ⟨c, rfl⟩ := γ.surjective c'
    simpa [fpReduced, complProdUnivEquiv, αC, βC, e₂] using
      congr_arg Prod.snd (hsub_eq ac c)

private theorem fpQuotientAux_equivAction :
    ∀ (n : ℕ) {A A' B B' C C' : Type*}
      [Finite A] [Finite B] [Finite C] [Finite A'] [Finite B'] [Finite C']
      (hle : Nat.card A ≤ n) (hle' : Nat.card A' ≤ n)
      (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C')
      (f : A × C ≃ B × C) (bp : C),
      fpQuotientAux n hle' (equivAction α β γ f) (γ bp) =
        quotientAction α β (fpQuotientAux n hle f bp)
  | 0, A, A', B, B', C, C', _, _, _, _, _, _, hle, hle', α, β, γ, f, bp => by
    let _ := isEmpty_of_card_le_zero hle
    let _ := isEmpty_of_card_le_zero hle'
    exact Subsingleton.elim _ _
  | n + 1, A, A', B, B', C, C', _, _, _, _, _, _, hle, hle', α, β, γ, f, bp => by
    by_cases hA : IsEmpty A
    · have hA' : IsEmpty A' := Function.isEmpty α.symm
      rw [fpQuotientAux, fpQuotientAux, dite_eq_left hA, dite_eq_left hA']
      exact Subsingleton.elim _ _
    · have hA' : ¬ IsEmpty A' := fun h ↦ hA (Function.isEmpty α)
      rw [fpQuotientAux, fpQuotientAux, dite_eq_right hA, dite_eq_right hA']
      let X := fpCycleSet f bp
      let X' := fpCycleSet (equivAction α β γ f) (γ bp)
      let Y := rowMap f bp '' X
      let Y' := rowMap (equivAction α β γ f) (γ bp) '' X'
      let αC : ↥Xᶜ ≃ ↥X'ᶜ :=
        α.subtypeEquiv (fun a ↦ (mem_fpCycleSet_equivAction α β γ f bp a).not)
      let βC : ↥Yᶜ ≃ ↥Y'ᶜ :=
        β.subtypeEquiv (fun b ↦ (mem_image_fpCycleSet_equivAction α β γ f bp b).not)
      have ih := fpQuotientAux_equivAction n
        (Nat.lt_succ_iff.mp
          (lt_of_lt_of_le (card_compl_fpCycleSet_lt f bp
            (have : Nonempty A := not_isEmpty_iff.mp hA; fpCycleSet_nonempty f bp)) hle))
        (Nat.lt_succ_iff.mp
          (lt_of_lt_of_le (card_compl_fpCycleSet_lt (equivAction α β γ f) (γ bp)
            (have : Nonempty A' := not_isEmpty_iff.mp hA'; fpCycleSet_nonempty _ _)) hle'))
        αC βC γ (fpReduced f bp) bp
      rw [← fpReduced_equivAction α β γ f bp] at ih
      ext a'
      obtain ⟨a, rfl⟩ := α.surjective a'
      by_cases ha : a ∈ X
      · have ha' : α a ∈ X' := (mem_fpCycleSet_equivAction α β γ f bp a).mp ha
        rw [fpGlue_apply_mem _ _ ha', quotientAction_apply, α.symm_apply_apply,
          fpGlue_apply_mem _ _ ha]
        exact rowMap_equivAction_apply α β γ f bp a
      · have ha' : α a ∉ X' := fun hc ↦ ha ((mem_fpCycleSet_equivAction α β γ f bp a).mpr hc)
        rw [fpGlue_apply_notMem _ _ ha', quotientAction_apply, α.symm_apply_apply,
          fpGlue_apply_notMem _ _ ha]
        have hstep := congr_arg (fun e ↦ (e (αC ⟨a, ha⟩)).1) ih
        simpa [αC, βC] using hstep

/-- Full equivariance of the Feldman–Propp quotient under arbitrary bijections `α`, `β`, `γ`. -/
theorem fpQuotient_equivAction {A A' B B' C C' : Type*}
    [Finite A] [Finite B] [Finite C] [Finite A'] [Finite B'] [Finite C']
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C')
    (f : A × C ≃ B × C) (bp : C) :
    fpQuotient (equivAction α β γ f) (γ bp) = quotientAction α β (fpQuotient f bp) := by
  have hcard : Nat.card A' ≤ Nat.card A := (Nat.card_congr α).symm.le
  rw [fpQuotient, fpQuotient,
    fpQuotientAux_congr_bound le_rfl hcard (equivAction α β γ f) (γ bp)]
  exact fpQuotientAux_equivAction (Nat.card A) le_rfl hcard α β γ f bp

end FeldmanPropp

/-! ### Basepoint-fixing subgroups are finitely cancelling -/

section BasepointCancelling

/-- If `bp : C` is fixed by every `g ∈ Γ` (for finite `C`), then `Γ` is finitely
cancelling. -/
theorem isFinitelyCancelling_of_forall_eq.{u, v} {C : Type*} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} {bp : C} (hbp : ∀ g ∈ Γ, g bp = bp) :
    IsFinitelyCancelling.{u, v} Γ := by
  rw [isFinitelyCancelling_iff]
  intro A B _ _ f
  refine ⟨fpQuotient f bp, ?_⟩
  rw [isEquivariantQuotient_iff]
  intro α β γ hγ hsym
  have hq := fpQuotient_equivAction α β γ f bp
  rw [hsym, hbp γ hγ] at hq
  exact hq.symm

/-- If `bp ∈ MulAction.fixedPoints Γ C` (for finite `C`), then `Γ` is finitely
cancelling. -/
theorem isFinitelyCancelling_of_mem_fixedPoints.{u, v} {C : Type*} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} {bp : C} (hbp : bp ∈ MulAction.fixedPoints Γ C) :
    IsFinitelyCancelling.{u, v} Γ :=
  isFinitelyCancelling_of_forall_eq fun g hg ↦
    (MulAction.mem_fixedPoints.mp hbp) ⟨g, hg⟩

/-- If `Γ ≤ Perm C` (for finite `C`) has a nonempty fixed-point set in `C`,
then `Γ` is finitely cancelling. -/
theorem isFinitelyCancelling_of_fixedPoints_nonempty.{u, v} {C : Type*} [Finite C]
    {Γ : Subgroup (Equiv.Perm C)} (h : (MulAction.fixedPoints Γ C).Nonempty) :
    IsFinitelyCancelling.{u, v} Γ :=
  let ⟨_, hbp⟩ := h
  isFinitelyCancelling_of_mem_fixedPoints hbp

/-- The point stabilizer `S(C, bp)` of any basepoint `bp : C` (for finite `C`)
is finitely cancelling. -/
theorem isFinitelyCancelling_stabilizer.{u, v} {C : Type*} [Finite C] (bp : C) :
    IsFinitelyCancelling.{u, v} (MulAction.stabilizer (Equiv.Perm C) bp) :=
  isFinitelyCancelling_of_forall_eq fun _ hg ↦ hg

end BasepointCancelling

/-! ### Feldman–Propp parallelization -/

section Parallelization

/-- The Feldman–Propp parallelization `f̄ : A × C ≃ B × C` given by
`f̄ (a, c) = (FP(f, c) a, c)`. -/
noncomputable def fpParallel {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A × C ≃ B × C) : A × C ≃ B × C where
  toFun x := (fpQuotient f x.2 x.1, x.2)
  invFun y := ((fpQuotient f y.2).symm y.1, y.2)
  left_inv x := by simp
  right_inv y := by simp

/-- Evaluation rule for `fpParallel`. -/
@[simp]
theorem fpParallel_apply {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A × C ≃ B × C) (a : A) (c : C) :
    fpParallel f (a, c) = (fpQuotient f c a, c) := by
  rfl

/-- Inverse evaluation rule for `fpParallel`. -/
@[simp]
theorem fpParallel_symm_apply {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A × C ≃ B × C) (b : B) (c : C) :
    (fpParallel f).symm (b, c) = ((fpQuotient f c).symm b, c) := by
  rfl

/-- The Feldman–Propp parallelization `fpParallel f` is a parallel bijection. -/
theorem fpParallel_isParallel {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A × C ≃ B × C) : IsParallel (fpParallel f) :=
  (isParallel_iff _).mpr fun _ _ ↦ rfl

/-- Each row slice of `fpParallel f` at `c : C` equals `fpQuotient f c`. -/
theorem rowEquiv_fpParallel {A B C : Type*} [Finite A] [Finite B] [Finite C]
    (f : A × C ≃ B × C) (c : C) :
    rowEquiv (fpParallel f) (fpParallel_isParallel f) c = fpQuotient f c := by
  ext a
  rfl

/-- The Feldman–Propp parallelization `fpParallel` commutes with `equivAction` under
arbitrary bijections `α`, `β`, and `γ`. -/
theorem fpParallel_equivAction {A A' B B' C C' : Type*}
    [Finite A] [Finite B] [Finite C] [Finite A'] [Finite B'] [Finite C']
    (α : A ≃ A') (β : B ≃ B') (γ : C ≃ C') (f : A × C ≃ B × C) :
    fpParallel (equivAction α β γ f) = equivAction α β γ (fpParallel f) := by
  ext ⟨a', c'⟩
  · simp only [fpParallel_apply, equivAction_apply]
    have h := fpQuotient_equivAction α β γ f (γ.symm c')
    rw [γ.apply_symm_apply] at h
    simpa using congr_arg (fun e ↦ e a') h
  · simp

/-- Reduction to parallel bijections: `Γ ≤ Perm C` (for finite `C`) is finitely cancelling
if and only if every finite parallel bijection `f : A × C ≃ B × C` has a
`Γ`-equivariant quotient. -/
theorem isFinitelyCancelling_iff_parallel.{u, v} {C : Type*} [Finite C]
    (Γ : Subgroup (Equiv.Perm C)) :
    IsFinitelyCancelling.{u, v} Γ ↔
      ∀ {A : Type u} {B : Type v} [Finite A] [Finite B] (f : A × C ≃ B × C),
        IsParallel f → ∃ h : A ≃ B, IsEquivariantQuotient Γ f h := by
  constructor
  · intro h A B _ _ f _
    rw [isFinitelyCancelling_iff] at h
    exact h f
  · intro h
    rw [isFinitelyCancelling_iff]
    intro A B _ _ f
    obtain ⟨q, hq⟩ := h (fpParallel f) (fpParallel_isParallel f)
    refine ⟨q, ?_⟩
    rw [isEquivariantQuotient_iff]
    rw [isEquivariantQuotient_iff] at hq
    intro α β γ hγ hsym
    refine hq α β γ hγ ?_
    rw [← fpParallel_equivAction α β γ f, hsym]

end Parallelization

/-! ### Concrete `FiniteDivisionMethod` witness -/

section DivisionMethodWitness

universe u

/-- The finite division method on `C` (for finite `C`) induced by Feldman–Propp division
at basepoint `bp : C`. -/
noncomputable def fpFiniteDivisionMethod {C : Type*} [Finite C] (bp : C) :
    FiniteDivisionMethod.{u} C where
  toFun {_ _ _ _} f := fpQuotient f bp
  equivariant' {_ _ _ _ _ _ _ _} f α β := by
    have h := fpQuotient_equivAction α β (Equiv.refl C) f bp
    simpa using h

/-- Evaluation rule for `fpFiniteDivisionMethod`. -/
@[simp]
theorem fpFiniteDivisionMethod_toFun {C : Type*} [Finite C] (bp : C)
    {A B : Type u} [Finite A] [Finite B] (f : A × C ≃ B × C) :
    (fpFiniteDivisionMethod.{u} bp).toFun f = fpQuotient f bp := by
  rfl

/-- `Equiv.Perm C` acts on `fpFiniteDivisionMethod` by moving the basepoint `bp`. -/
theorem smul_fpFiniteDivisionMethod {C : Type*} [Finite C]
    (γ : Equiv.Perm C) (bp : C) :
    γ • fpFiniteDivisionMethod.{u} bp = fpFiniteDivisionMethod.{u} (γ bp) := by
  ext A B _ _ f a
  simp only [FiniteDivisionMethod.smul_toFun, fpFiniteDivisionMethod_toFun]
  have h := fpQuotient_equivAction (Equiv.refl A) (Equiv.refl B) γ⁻¹ f (γ bp)
  have hbp : γ⁻¹ (γ bp) = bp := γ.symm_apply_apply bp
  rw [hbp, quotientAction_refl] at h
  exact congr_arg (fun e ↦ e a) h

end DivisionMethodWitness

end Papers.arxiv_1704_04089
