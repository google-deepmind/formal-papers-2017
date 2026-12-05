/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import «Papers».arxiv_1711_03463.RigidConjugateRows
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Classical Lusztig–Shou Symbols, Right-Aligned Addition, and Shift Identities

This module formalizes Definition 1 and the symbol arithmetic (right-aligned addition, leading-zero
normalization, Lusztig shift equivalence, $\beta$-numbers, and fundamental shift identities) from
Sections 2.2 and 3.1 of Chuanzhong Li and Bao Shou, *Rigid Surface Operator and Symbol Invariant of
Partitions* (`arXiv:1711.03463v3`).

## Main declarations

- `Papers.arxiv_1711_03463.addRight`, `Papers.arxiv_1711_03463.stripLeadingZeros`
- `Papers.arxiv_1711_03463.ClassicalSymbol`,
  `Papers.arxiv_1711_03463.ClassicalSymbol.normalize`,
  `Papers.arxiv_1711_03463.ClassicalSymbol.Equiv`,
  `Papers.arxiv_1711_03463.ClassicalSymbol.equiv_iff_shift_of_same_defect`
- `Papers.arxiv_1711_03463.betaNumbers`, `Papers.arxiv_1711_03463.rawSymbolB`,
  `Papers.arxiv_1711_03463.rawSymbolB_append_zero`,
  `Papers.arxiv_1711_03463.rawSymbolB_map_succ`
- `Papers.arxiv_1711_03463.symbolB`, `Papers.arxiv_1711_03463.symbolC`,
  `Papers.arxiv_1711_03463.symbolD`, `Papers.arxiv_1711_03463.symbolDStd`

## Source correspondence

- `arXiv:1711.03463v3` (`Rigid_surface_operators_and_Symbol_Invariant_of_Partitions.tex`):
  - Section 2.2 (Eqs. (2.12)–(2.13), L423–431) ↔ `ClassicalSymbol`, `addRight`
  - Section 3.1 (Definition 1, Eq. (3.14), L462–486) ↔ `betaNumbers`, `rawSymbolB`,
    `symbolB`, `symbolC`, `symbolD`, `symbolDStd`
-/

public section

open Nat.Partition

namespace Papers.arxiv_1711_03463

/-! ### 1. Right-aligned list addition, leading-zero normalization, and `ClassicalSymbol` -/

/-- Right-aligned entrywise addition of two lists of natural numbers, padding the shorter list
on the left with zeros. -/
@[expose] def addRight (a b : List ℕ) : List ℕ :=
  let m := max a.length b.length
  List.zipWith (· + ·) (List.replicate (m - a.length) 0 ++ a)
    (List.replicate (m - b.length) 0 ++ b)

theorem addRight_def (a b : List ℕ) :
    addRight a b =
      let m := max a.length b.length
      List.zipWith (· + ·) (List.replicate (m - a.length) 0 ++ a)
        (List.replicate (m - b.length) 0 ++ b) := rfl

/-- Strip all leading zeros from a list of natural numbers. -/
@[expose] def stripLeadingZeros (l : List ℕ) : List ℕ :=
  l.dropWhile (· == 0)

theorem stripLeadingZeros_def (l : List ℕ) :
    stripLeadingZeros l = l.dropWhile (· == 0) := rfl

@[simp] theorem stripLeadingZeros_nil : stripLeadingZeros [] = [] := rfl
@[simp] theorem stripLeadingZeros_zero_cons (l : List ℕ) :
    stripLeadingZeros (0 :: l) = stripLeadingZeros l := by simp [stripLeadingZeros]
@[simp] theorem stripLeadingZeros_cons_of_ne_zero {x : ℕ} (hx : x ≠ 0) (l : List ℕ) :
    stripLeadingZeros (x :: l) = x :: l := by simp [stripLeadingZeros, hx]
@[simp] theorem stripLeadingZeros_replicate_zero_append (k : ℕ) (l : List ℕ) :
    stripLeadingZeros (List.replicate k 0 ++ l) = stripLeadingZeros l := by
  induction k with
  | zero => simp
  | succ k ih => simpa [List.replicate_succ] using ih
@[simp] theorem stripLeadingZeros_idem (l : List ℕ) :
    stripLeadingZeros (stripLeadingZeros l) = stripLeadingZeros l := by
  induction l with
  | nil => simp
  | cons x t ih =>
    by_cases hx : x = 0
    · subst hx; simpa using ih
    · simp [hx]

/-- The head of a nonempty list after stripping leading zeros is nonzero. -/
theorem head_ne_zero_of_stripLeadingZeros {l : List ℕ} {x : ℕ} {t : List ℕ}
    (h : stripLeadingZeros l = x :: t) : x ≠ 0 := by
  induction l with
  | nil => simp at h
  | cons y ys ih =>
    by_cases hy : y = 0
    · subst hy; exact ih (by simpa using h)
    · rw [stripLeadingZeros_cons_of_ne_zero hy] at h
      cases h
      exact hy

/-- Every list of natural numbers equals a prefix of zeros followed by `stripLeadingZeros l`. -/
theorem eq_replicate_zero_append_stripLeadingZeros (l : List ℕ) :
    ∃ k : ℕ, l = List.replicate k 0 ++ stripLeadingZeros l := by
  induction l with
  | nil => exact ⟨0, by simp⟩
  | cons x t ih =>
    by_cases hx : x = 0
    · subst hx
      obtain ⟨k, hk⟩ := ih
      refine ⟨k + 1, ?_⟩
      rw [List.replicate_succ, List.cons_append, stripLeadingZeros_zero_cons, ← hk]
    · exact ⟨0, by simp [hx]⟩

/-- Stripping leading zeros does not increase list length. -/
theorem length_stripLeadingZeros_le (l : List ℕ) : (stripLeadingZeros l).length ≤ l.length := by
  obtain ⟨k, hk⟩ := eq_replicate_zero_append_stripLeadingZeros l
  conv_rhs => rw [hk]
  simp

/-- Lists with the same leading-zero normalization differ by prepending zeros to one of them. -/
theorem eq_or_shift_of_stripLeadingZeros_eq {a b : List ℕ}
    (h : stripLeadingZeros a = stripLeadingZeros b) :
    (∃ k, a = List.replicate k 0 ++ b) ∨ (∃ k, b = List.replicate k 0 ++ a) := by
  obtain ⟨ka, hka⟩ := eq_replicate_zero_append_stripLeadingZeros a
  obtain ⟨kb, hkb⟩ := eq_replicate_zero_append_stripLeadingZeros b
  rw [h] at hka
  rcases le_total kb ka with hle | hle
  · left
    refine ⟨ka - kb, ?_⟩
    rw [hkb, ← List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel hle, ← hka]
  · right
    refine ⟨kb - ka, ?_⟩
    rw [hka, ← List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel hle, ← hkb]

/-- The length of `addRight a b` is `max a.length b.length`. -/
theorem length_addRight (a b : List ℕ) : (addRight a b).length = max a.length b.length := by
  simp only [addRight, List.length_zipWith, List.length_append, List.length_replicate]
  omega

/-- The right-aligned `r`-th entry from the right (`0`-indexed from the last element) of a list
`l`, returning `0` when `r ≥ l.length`. -/
def getFromRight (l : List ℕ) (r : ℕ) : ℕ :=
  if h : r < l.length then l[l.length - 1 - r] else 0

/-- Right-aligned indexing past the length of `l` returns `0`. -/
theorem getFromRight_eq_zero_of_le {l : List ℕ} {r : ℕ} (hr : l.length ≤ r) :
    getFromRight l r = 0 := by
  simp [getFromRight, Nat.not_lt.mpr hr]

@[simp] theorem getFromRight_nil (r : ℕ) : getFromRight [] r = 0 := by simp [getFromRight]

@[simp] theorem getFromRight_replicate_zero_append (k : ℕ) (l : List ℕ) (r : ℕ) :
    getFromRight (List.replicate k 0 ++ l) r = getFromRight l r := by
  unfold getFromRight
  simp only [List.length_append, List.length_replicate]
  by_cases hrl : r < l.length
  · have hr2 : r < k + l.length := by omega
    rw [dite_eq_left hr2, dite_eq_left hrl, List.getElem_append_right (by simp; omega)]
    congr 1; simp; omega
  · rw [dite_eq_right hrl]
    by_cases hr2 : r < k + l.length
    · rw [dite_eq_left hr2, List.getElem_append_left (by simp; omega), List.getElem_replicate]
    · rw [dite_eq_right hr2]

@[simp] theorem getFromRight_stripLeadingZeros (l : List ℕ) (r : ℕ) :
    getFromRight (stripLeadingZeros l) r = getFromRight l r := by
  obtain ⟨k, hk⟩ := eq_replicate_zero_append_stripLeadingZeros l
  conv_rhs => rw [hk]
  rw [getFromRight_replicate_zero_append]

/-- Right-aligned indexing of `addRight a b` adds the corresponding entries from the right. -/
theorem getFromRight_addRight (a b : List ℕ) (r : ℕ) :
    getFromRight (addRight a b) r = getFromRight a r + getFromRight b r := by
  set m := max a.length b.length
  set pa := List.replicate (m - a.length) 0 ++ a
  set pb := List.replicate (m - b.length) 0 ++ b
  have hpa : pa.length = m := by simp [pa, m]
  have hpb : pb.length = m := by simp [pb, m]
  have hab : (addRight a b).length = m := length_addRight a b
  have hga : getFromRight a r = getFromRight pa r :=
    (getFromRight_replicate_zero_append _ _ _).symm
  have hgb : getFromRight b r = getFromRight pb r :=
    (getFromRight_replicate_zero_append _ _ _).symm
  rw [hga, hgb]
  unfold getFromRight
  by_cases hr : r < m
  · have hr1 : r < (addRight a b).length := by omega
    have hr2 : r < pa.length := by omega
    have hr3 : r < pb.length := by omega
    rw [dite_eq_left hr1, dite_eq_left hr2, dite_eq_left hr3]
    have hidx : (addRight a b).length - 1 - r = m - 1 - r := by omega
    have hidxa : pa.length - 1 - r = m - 1 - r := by omega
    have hidxb : pb.length - 1 - r = m - 1 - r := by omega
    rw [show (addRight a b)[(addRight a b).length - 1 - r] =
        (addRight a b)[m - 1 - r]'(by omega) by congr 1]
    simp only [hidxa, hidxb, addRight, List.getElem_zipWith]
    rfl
  · rw [dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

private lemma stripLeadingZeros_length_le_of_getFromRight {a b : List ℕ}
    (h : ∀ r, getFromRight (stripLeadingZeros a) r = getFromRight (stripLeadingZeros b) r) :
    (stripLeadingZeros a).length ≤ (stripLeadingZeros b).length := by
  by_contra hgt
  have hlt : (stripLeadingZeros b).length < (stripLeadingZeros a).length := Nat.lt_of_not_le hgt
  have hpos : 0 < (stripLeadingZeros a).length := by omega
  obtain ⟨x, t, hsa⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_length_pos hpos)
  have h1 := h ((stripLeadingZeros a).length - 1)
  have h0 : getFromRight (stripLeadingZeros b) ((stripLeadingZeros a).length - 1) = 0 :=
    getFromRight_eq_zero_of_le (by omega)
  have h2 : getFromRight (stripLeadingZeros a) ((stripLeadingZeros a).length - 1) = x := by
    simp [getFromRight, hsa]
  exact head_ne_zero_of_stripLeadingZeros hsa (by rw [← h2, h1, h0])

/-- Two lists have the same leading-zero normalization iff all right-aligned entries agree. -/
theorem stripLeadingZeros_eq_iff_getFromRight {a b : List ℕ} :
    stripLeadingZeros a = stripLeadingZeros b ↔ ∀ r, getFromRight a r = getFromRight b r := by
  refine ⟨fun h r ↦ by rw [← getFromRight_stripLeadingZeros a r,
      ← getFromRight_stripLeadingZeros b r, h], fun h ↦ ?_⟩
  set sa := stripLeadingZeros a; set sb := stripLeadingZeros b
  have hget : ∀ r, getFromRight sa r = getFromRight sb r :=
    fun r ↦ by rw [getFromRight_stripLeadingZeros, getFromRight_stripLeadingZeros, h r]
  have hlen : sa.length = sb.length :=
    le_antisymm (stripLeadingZeros_length_le_of_getFromRight hget)
      (stripLeadingZeros_length_le_of_getFromRight fun r ↦ (hget r).symm)
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have h1 := hget (sa.length - 1 - i)
  simp only [getFromRight, show sa.length - 1 - i < sa.length by omega,
    show sa.length - 1 - i < sb.length by omega, ↓reduceDIte] at h1
  simpa [show sa.length - 1 - (sa.length - 1 - i) = i by omega,
    show sb.length - 1 - (sa.length - 1 - i) = i by omega] using h1

/-- Right-aligned list addition is commutative. -/
theorem addRight_comm (a b : List ℕ) : addRight a b = addRight b a := by
  apply List.ext_getElem
  · rw [length_addRight, length_addRight, max_comm]
  · intro i hi1 hi2
    simp only [addRight, List.getElem_zipWith]
    rw [Nat.add_comm]
    congr 2 <;> simp [max_comm]

@[simp] theorem addRight_nil_left (a : List ℕ) : addRight [] a = a := by
  apply List.ext_getElem (by simp [length_addRight])
  intro i hi1 hi2; simp [addRight]

@[simp] theorem addRight_nil_right (a : List ℕ) : addRight a [] = a := by
  rw [addRight_comm, addRight_nil_left]

private lemma getElem_eq_getFromRight {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l[i] = getFromRight l (l.length - 1 - i) := by
  have hr : l.length - 1 - i < l.length := by omega
  have hsub : l.length - 1 - (l.length - 1 - i) = i := by omega
  simp only [getFromRight, hr, ↓reduceDIte, hsub]

/-- Right-aligned list addition is associative. -/
theorem addRight_assoc (a b c : List ℕ) :
    addRight (addRight a b) c = addRight a (addRight b c) := by
  have hlen : (addRight (addRight a b) c).length = (addRight a (addRight b c)).length := by
    simp [length_addRight, max_assoc]
  apply List.ext_getElem hlen
  intro i hi1 hi2
  rw [getElem_eq_getFromRight hi1, getElem_eq_getFromRight hi2, ← hlen,
    getFromRight_addRight, getFromRight_addRight, getFromRight_addRight,
    getFromRight_addRight, Nat.add_assoc]

/-- Leading-zero normalization respects right-aligned list addition. -/
theorem stripLeadingZeros_addRight (a b : List ℕ) :
    stripLeadingZeros (addRight a b) =
      stripLeadingZeros (addRight (stripLeadingZeros a) (stripLeadingZeros b)) := by
  rw [stripLeadingZeros_eq_iff_getFromRight]
  intro r
  simp [getFromRight_addRight]

/-- Right-aligned addition with `k ≥ l.length` ones pads `l` with zeros to length `k` and adds `1`
to every entry. -/
theorem addRight_replicate_one_eq_map_succ {l : List ℕ} {k : ℕ} (hk : l.length ≤ k) :
    addRight l (List.replicate k 1) = (List.replicate (k - l.length) 0 ++ l).map (· + 1) := by
  apply List.ext_getElem
  · simp [length_addRight]; omega
  · intro i hi1 hi2
    have hmax : max l.length k = k := max_eq_right hk
    simp only [addRight, List.length_replicate, hmax, Nat.sub_self, List.replicate_zero,
      List.nil_append, List.getElem_zipWith, List.getElem_replicate, List.getElem_map]

/-- A classical Lusztig–Shou symbol, represented by its top row `top` ($\alpha$-entries) and
bottom row `bot` ($\beta$-entries). -/
@[ext]
structure ClassicalSymbol where
  /-- Top row entries $\alpha_1, \alpha_2, \ldots$ of the symbol. -/
  top : List ℕ
  /-- Bottom row entries $\beta_1, \beta_2, \ldots$ of the symbol. -/
  bot : List ℕ
deriving DecidableEq, Repr

namespace ClassicalSymbol

/-- The empty classical symbol with both rows empty. -/
instance : Zero ClassicalSymbol := ⟨⟨[], []⟩⟩

/-- Componentwise right-aligned addition of classical symbols. -/
instance : Add ClassicalSymbol := ⟨fun s₁ s₂ ↦ ⟨addRight s₁.top s₂.top, addRight s₁.bot s₂.bot⟩⟩

@[simp] theorem zero_top : (0 : ClassicalSymbol).top = [] := rfl
@[simp] theorem zero_bot : (0 : ClassicalSymbol).bot = [] := rfl
@[simp] theorem add_top (s₁ s₂ : ClassicalSymbol) : (s₁ + s₂).top = addRight s₁.top s₂.top := rfl
@[simp] theorem add_bot (s₁ s₂ : ClassicalSymbol) : (s₁ + s₂).bot = addRight s₁.bot s₂.bot := rfl

/-- Symbol addition is commutative. -/
theorem add_comm (s₁ s₂ : ClassicalSymbol) : s₁ + s₂ = s₂ + s₁ := by
  ext <;> simp [addRight_comm]

/-- Symbol addition is associative. -/
theorem add_assoc (s₁ s₂ s₃ : ClassicalSymbol) : s₁ + s₂ + s₃ = s₁ + (s₂ + s₃) := by
  ext <;> simp [addRight_assoc]

@[simp] theorem zero_add (s : ClassicalSymbol) : 0 + s = s := by ext <;> simp
@[simp] theorem add_zero (s : ClassicalSymbol) : s + 0 = s := by ext <;> simp

/-- Canonical representative of a classical symbol obtained by stripping leading zeros from each
row. -/
@[expose] def normalize (s : ClassicalSymbol) : ClassicalSymbol :=
  ⟨stripLeadingZeros s.top, stripLeadingZeros s.bot⟩

theorem normalize_def (s : ClassicalSymbol) :
    s.normalize = ⟨stripLeadingZeros s.top, stripLeadingZeros s.bot⟩ := rfl

@[simp] theorem normalize_top (s : ClassicalSymbol) :
    s.normalize.top = stripLeadingZeros s.top := rfl
@[simp] theorem normalize_bot (s : ClassicalSymbol) :
    s.normalize.bot = stripLeadingZeros s.bot := rfl
@[simp] theorem normalize_zero : (0 : ClassicalSymbol).normalize = 0 := rfl
@[simp] theorem normalize_idem (s : ClassicalSymbol) : s.normalize.normalize = s.normalize := by
  ext <;> simp

/-- Equivalence of classical symbols modulo leading zeros. On symbols of the same defect
(`top.length - bot.length`), this coincides identically with Lusztig's shift equivalence
`(α, β) ∼ (0 :: α, 0 :: β)` (`equiv_iff_shift_of_same_defect`). -/
@[expose] def Equiv (s₁ s₂ : ClassicalSymbol) : Prop :=
  s₁.normalize = s₂.normalize

theorem equiv_def (s₁ s₂ : ClassicalSymbol) :
    s₁.Equiv s₂ ↔ s₁.normalize = s₂.normalize := Iff.rfl

/-- Decidability of leading-zero symbol equivalence. -/
instance instDecidableRelEquiv : DecidableRel Equiv :=
  fun s₁ s₂ ↦ inferInstanceAs (Decidable (s₁.normalize = s₂.normalize))

/-- Symbol equivalence is reflexive. -/
@[refl] theorem equiv_refl (s : ClassicalSymbol) : s.Equiv s := rfl
/-- Symbol equivalence is symmetric. -/
@[symm] theorem equiv_symm {s₁ s₂ : ClassicalSymbol} (h : s₁.Equiv s₂) : s₂.Equiv s₁ := h.symm
/-- Symbol equivalence is transitive. -/
@[trans] theorem equiv_trans {s₁ s₂ s₃ : ClassicalSymbol} (h₁ : s₁.Equiv s₂) (h₂ : s₂.Equiv s₃) :
    s₁.Equiv s₃ := h₁.trans h₂
/-- `ClassicalSymbol.Equiv` is an equivalence relation. -/
theorem equivalence_equiv : Equivalence Equiv := ⟨equiv_refl, equiv_symm, equiv_trans⟩
/-- Equal classical symbols are equivalent. -/
theorem equiv_of_eq {s₁ s₂ : ClassicalSymbol} (h : s₁ = s₂) : s₁.Equiv s₂ := congrArg normalize h

/-- Symbol equivalence is compatible with right-aligned addition. -/
theorem equiv_add {s₁ s₂ t₁ t₂ : ClassicalSymbol} (h₁ : s₁.Equiv t₁) (h₂ : s₂.Equiv t₂) :
    (s₁ + s₂).Equiv (t₁ + t₂) := by
  have h1t : stripLeadingZeros s₁.top = stripLeadingZeros t₁.top := congrArg top h₁
  have h1b : stripLeadingZeros s₁.bot = stripLeadingZeros t₁.bot := congrArg bot h₁
  have h2t : stripLeadingZeros s₂.top = stripLeadingZeros t₂.top := congrArg top h₂
  have h2b : stripLeadingZeros s₂.bot = stripLeadingZeros t₂.bot := congrArg bot h₂
  ext
  · simp [stripLeadingZeros_addRight, h1t, h2t]
  · simp [stripLeadingZeros_addRight, h1b, h2b]

/-- Two classical symbols are equivalent iff all right-aligned entries of both rows agree. -/
theorem equiv_iff_getFromRight (s₁ s₂ : ClassicalSymbol) :
    s₁.Equiv s₂ ↔
      (∀ r, getFromRight s₁.top r = getFromRight s₂.top r) ∧
      (∀ r, getFromRight s₁.bot r = getFromRight s₂.bot r) := by
  simp only [Equiv, ClassicalSymbol.ext_iff, normalize_top, normalize_bot,
    stripLeadingZeros_eq_iff_getFromRight]

/-- **Lusztig defect-preserving shift equivalence**: for two classical symbols of the same defect
(`s₁.top.length + s₂.bot.length = s₂.top.length + s₁.bot.length`), `s₁.Equiv s₂` holds if and
only if one is obtained from the other by prepending the same number `k` of leading zeros to both
rows. -/
theorem equiv_iff_shift_of_same_defect {s₁ s₂ : ClassicalSymbol}
    (hdef : s₁.top.length + s₂.bot.length = s₂.top.length + s₁.bot.length) :
    s₁.Equiv s₂ ↔
      ∃ k : ℕ,
        (s₁ = ⟨List.replicate k 0 ++ s₂.top, List.replicate k 0 ++ s₂.bot⟩) ∨
        (s₂ = ⟨List.replicate k 0 ++ s₁.top, List.replicate k 0 ++ s₁.bot⟩) := by
  constructor
  · intro heq
    have ht : stripLeadingZeros s₁.top = stripLeadingZeros s₂.top := congrArg top heq
    have hb : stripLeadingZeros s₁.bot = stripLeadingZeros s₂.bot := congrArg bot heq
    obtain ⟨k₁t, hk₁t⟩ := eq_replicate_zero_append_stripLeadingZeros s₁.top
    obtain ⟨k₂t, hk₂t⟩ := eq_replicate_zero_append_stripLeadingZeros s₂.top
    obtain ⟨k₁b, hk₁b⟩ := eq_replicate_zero_append_stripLeadingZeros s₁.bot
    obtain ⟨k₂b, hk₂b⟩ := eq_replicate_zero_append_stripLeadingZeros s₂.bot
    have hlt1 : s₁.top.length = k₁t + (stripLeadingZeros s₁.top).length := by
      conv_lhs => rw [hk₁t]; simp
    have hlt2 : s₂.top.length = k₂t + (stripLeadingZeros s₁.top).length := by
      conv_lhs => rw [hk₂t, ← ht]; simp
    have hlb1 : s₁.bot.length = k₁b + (stripLeadingZeros s₁.bot).length := by
      conv_lhs => rw [hk₁b]; simp
    have hlb2 : s₂.bot.length = k₂b + (stripLeadingZeros s₁.bot).length := by
      conv_lhs => rw [hk₂b, ← hb]; simp
    rcases le_total k₂t k₁t with hle | hle
    · refine ⟨k₁t - k₂t, Or.inl ?_⟩
      ext
      · rw [hk₂t, ← ht, ← List.append_assoc, ← List.replicate_add,
          show k₁t - k₂t + k₂t = k₁t by omega, ← hk₁t]
      · rw [hk₂b, ← hb, ← List.append_assoc, ← List.replicate_add,
          show k₁t - k₂t + k₂b = k₁b by omega, ← hk₁b]
    · refine ⟨k₂t - k₁t, Or.inr ?_⟩
      ext
      · rw [hk₁t, ht, ← List.append_assoc, ← List.replicate_add,
          show k₂t - k₁t + k₁t = k₂t by omega, ← hk₂t]
      · rw [hk₁b, hb, ← List.append_assoc, ← List.replicate_add,
          show k₂t - k₁t + k₁b = k₂b by omega, ← hk₂b]
  · rintro ⟨k, rfl | rfl⟩ <;> (ext <;> simp)

end ClassicalSymbol

/-! ### 2. Beta-numbers, raw $B$-symbol, and fundamental shift identities -/

/-- The $\beta$-number sequence of a list `l` of parts: the `k`-th entry (`0`-indexed) is
`(l.length - 1 - k) + l[k]`. -/
def betaNumbers (l : List ℕ) : List ℕ :=
  List.ofFn fun k : Fin l.length ↦ (l.length - 1 - (k : ℕ)) + l[k]

@[simp] theorem betaNumbers_nil : betaNumbers [] = [] := by simp [betaNumbers]
@[simp] theorem length_betaNumbers (l : List ℕ) : (betaNumbers l).length = l.length := by
  simp [betaNumbers]

/-- Beta-numbers of a cons list prepend `t.length + x` to `betaNumbers t`. -/
theorem betaNumbers_cons (x : ℕ) (t : List ℕ) :
    betaNumbers (x :: t) = (t.length + x) :: betaNumbers t := by
  apply List.ext_getElem
  · simp [betaNumbers]
  · intro i hi1 hi2
    cases i with
    | zero => simp [betaNumbers]
    | succ i =>
      simp only [betaNumbers, List.length_cons, List.getElem_ofFn, List.getElem_cons_succ]
      congr 1; omega

/-- Appending a trailing zero increments all existing $\beta$-numbers by `1` and appends `0`. -/
theorem betaNumbers_append_zero (l : List ℕ) :
    betaNumbers (l ++ [0]) = (betaNumbers l).map (· + 1) ++ [0] := by
  induction l with
  | nil => simp [betaNumbers]
  | cons x t ih =>
    rw [List.cons_append, betaNumbers_cons, betaNumbers_cons, ih]
    simp [Nat.add_assoc, Nat.add_comm]

/-- Incrementing every part by `1` increments every $\beta$-number by `1`. -/
theorem betaNumbers_map_succ (l : List ℕ) :
    betaNumbers (l.map (· + 1)) = (betaNumbers l).map (· + 1) := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.map_cons, betaNumbers_cons, betaNumbers_cons, ih]
    simp [Nat.add_assoc]

/-- The $\beta$-numbers of a nonincreasing list are strictly decreasing. -/
theorem betaNumbers_strictly_decreasing {l : List ℕ} (hl : l.SortedGE) :
    (betaNumbers l).Pairwise (· > ·) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have hi' : i < l.length := by simpa [betaNumbers] using hi
  have hj' : j < l.length := by simpa [betaNumbers] using hj
  have hge : l[j] ≤ l[i] := (List.pairwise_iff_getElem.mp hl.pairwise) i j hi' hj' hij
  simp only [betaNumbers, List.getElem_ofFn]
  change (l.length - 1 - j) + l[j] < (l.length - 1 - i) + l[i]
  omega

/-- Auxiliary helper forming the Lusztig–Shou symbol from an already increasing list `seq` of
$\beta$-numbers. -/
def symbolOfSeq (seq : List ℕ) : ClassicalSymbol :=
  let odds := seq.filter (fun x ↦ x % 2 == 1)
  let evens := seq.filter (fun x ↦ x % 2 == 0)
  ⟨List.ofFn fun i : Fin odds.length ↦ (odds[i] - 1) / 2 - (i : ℕ),
   List.ofFn fun i : Fin evens.length ↦ evens[i] / 2 - (i : ℕ)⟩

/-- The raw Lusztig–Shou $B$-symbol of a list `l` of parts: sort the odd entries of `betaNumbers l`
as $2 f_i + 1$ and the even entries as $2 g_i$ in increasing order (`0`-indexed), and set
$\alpha_i = f_i - i$ and $\beta_i = g_i - i$. -/
def rawSymbolB (l : List ℕ) : ClassicalSymbol :=
  symbolOfSeq ((betaNumbers l).mergeSort (· ≤ ·))

private lemma mergeSort_eq_reverse_of_pairwise_gt {s : List ℕ} (h : s.Pairwise (· > ·)) :
    s.mergeSort (· ≤ ·) = s.reverse := by
  have hsorted_rev : s.reverse.Pairwise (· ≤ ·) := by
    rw [List.pairwise_reverse]
    exact h.imp fun {a b} hab ↦ Nat.le_of_lt hab
  have hperm : List.Perm (s.mergeSort (· ≤ ·)) s.reverse :=
    (List.mergeSort_perm s (· ≤ ·)).trans (List.reverse_perm s).symm
  exact hperm.eq_of_pairwise'
    ((List.pairwise_mergeSort' (· ≤ ·) s).imp (by simp))
    hsorted_rev

private lemma rawSymbolB_eq_symbolOfSeq_reverse {l : List ℕ} (hl : l.SortedGE) :
    rawSymbolB l = symbolOfSeq (betaNumbers l).reverse := by
  rw [rawSymbolB, mergeSort_eq_reverse_of_pairwise_gt (betaNumbers_strictly_decreasing hl)]

@[simp]
theorem rawSymbolB_nil : rawSymbolB [] = 0 := by
  simp [rawSymbolB, symbolOfSeq]
  rfl

private lemma filter_mod_two_map_succ_eq_odd (s : List ℕ) :
    (s.map (· + 1)).filter (fun x ↦ x % 2 == 1) =
      (s.filter (fun x ↦ x % 2 == 0)).map (· + 1) := by
  induction s with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.filter_cons]
    have hpar : ((x + 1) % 2 == 1) = (x % 2 == 0) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.add_mod, h]
    rw [hpar]
    cases h : (x % 2 == 0) <;> simp [ih]

private lemma filter_mod_two_map_succ_eq_even (s : List ℕ) :
    (s.map (· + 1)).filter (fun x ↦ x % 2 == 0) =
      (s.filter (fun x ↦ x % 2 == 1)).map (· + 1) := by
  induction s with
  | nil => simp
  | cons x t ih =>
    simp only [List.map_cons, List.filter_cons]
    have hpar : ((x + 1) % 2 == 0) = (x % 2 == 1) := by
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.add_mod, h]
    rw [hpar]
    cases h : (x % 2 == 1) <;> simp [ih]

private lemma odd_ge_two_mul_add_one_of_strictly_inc {s : List ℕ}
    (hs : s.Pairwise (· < ·)) (hodd : ∀ x ∈ s, x % 2 = 1) :
    ∀ (i : ℕ) (hi : i < s.length), 2 * i + 1 ≤ s[i] := by
  intro i
  induction i with
  | zero =>
    intro hi
    have := hodd s[0] (List.getElem_mem hi)
    omega
  | succ i ih =>
    intro hi
    have hi0 : i < s.length := by omega
    have hprev := ih hi0
    have hlt : s[i] < s[i + 1] :=
      (List.pairwise_iff_getElem.mp hs) i (i + 1) hi0 hi (Nat.lt_succ_self i)
    have ho1 := hodd s[i] (List.getElem_mem hi0)
    have ho2 := hodd s[i + 1] (List.getElem_mem hi)
    omega

private lemma ofFn_congr_list {f : ℕ → ℕ → ℕ} {l₁ l₂ : List ℕ} (h : l₁ = l₂) :
    (List.ofFn fun i : Fin l₁.length ↦ f l₁[i] i) =
      (List.ofFn fun i : Fin l₂.length ↦ f l₂[i] i) := by
  subst h; rfl

private lemma symbolOfSeq_map_succ_top {s : List ℕ} :
    (symbolOfSeq (s.map (· + 1))).top = (symbolOfSeq s).bot := by
  set evens := s.filter (fun x ↦ x % 2 == 0)
  change (List.ofFn fun i : Fin _ ↦ _) = List.ofFn fun i : Fin evens.length ↦ evens[i] / 2 - i
  rw [ofFn_congr_list (f := fun x i ↦ (x - 1) / 2 - i) (filter_mod_two_map_succ_eq_odd s)]
  apply List.ext_getElem (by simp [evens])
  intro i hi1 hi2
  simp only [List.getElem_ofFn]
  have h1 : (evens.map (· + 1))[i]'(by simpa using hi1) = evens[i]'(by simpa using hi2) + 1 := by
    simp
  change ((evens.map (· + 1))[i]'(by simpa using hi1) - 1) / 2 - i =
    evens[i]'(by simpa using hi2) / 2 - i
  rw [h1]; omega

private lemma symbolOfSeq_zero_cons_map_succ {s : List ℕ} (hs : s.Pairwise (· < ·)) :
    symbolOfSeq (0 :: s.map (· + 1)) = ⟨(symbolOfSeq s).bot, 0 :: (symbolOfSeq s).top⟩ := by
  have hfilt_odd :
      (0 :: s.map (· + 1)).filter (fun x ↦ x % 2 == 1) =
        (s.map (· + 1)).filter (fun x ↦ x % 2 == 1) := by simp
  have hfilt_even :
      (0 :: s.map (· + 1)).filter (fun x ↦ x % 2 == 0) =
        0 :: (s.filter (fun x ↦ x % 2 == 1)).map (· + 1) := by
    simp [filter_mod_two_map_succ_eq_even]
  set odds := s.filter (fun x ↦ x % 2 == 1)
  have hodds_inc : odds.Pairwise (· < ·) := hs.filter _
  have hodds_mod : ∀ x ∈ odds, x % 2 = 1 := fun x hx ↦ by
    simpa using (List.mem_filter.mp hx).2
  ext : 1
  · have htop : (symbolOfSeq (0 :: s.map (· + 1))).top = (symbolOfSeq (s.map (· + 1))).top :=
      ofFn_congr_list (f := fun x i ↦ (x - 1) / 2 - i) hfilt_odd
    rw [htop, symbolOfSeq_map_succ_top]
  · change (List.ofFn fun i : Fin _ ↦ _) =
        0 :: List.ofFn fun i : Fin odds.length ↦ (odds[i] - 1) / 2 - i
    rw [ofFn_congr_list (f := fun x i ↦ x / 2 - i) hfilt_even]
    apply List.ext_getElem (by simp [odds])
    intro i hi1 hi2
    cases i with
    | zero => simp
    | succ i =>
      simp only [List.getElem_ofFn, List.getElem_cons_succ]
      have hi' : i < odds.length := by simpa [odds] using hi2
      have hmod := hodds_mod odds[i] (List.getElem_mem hi')
      have hge := odd_ge_two_mul_add_one_of_strictly_inc hodds_inc hodds_mod i hi'
      have h1 : (0 :: odds.map (· + 1))[i + 1]'(by simpa using hi1) = odds[i] + 1 := by simp
      change (0 :: odds.map (· + 1))[i + 1]'(by simpa using hi1) / 2 - (i + 1) =
        (odds[i] - 1) / 2 - i
      rw [h1]; omega

private lemma symbolOfSeq_map_succ {s : List ℕ} (hs : s.Pairwise (· < ·)) :
    symbolOfSeq (s.map (· + 1)) = ⟨(symbolOfSeq s).bot, (symbolOfSeq s).top.map (· + 1)⟩ := by
  set odds := s.filter (fun x ↦ x % 2 == 1)
  have hodds_inc : odds.Pairwise (· < ·) := hs.filter _
  have hodds_mod : ∀ x ∈ odds, x % 2 = 1 := fun x hx ↦ by
    simpa using (List.mem_filter.mp hx).2
  ext : 1
  · exact symbolOfSeq_map_succ_top
  · change (List.ofFn fun i : Fin _ ↦ _) =
        (List.ofFn fun i : Fin odds.length ↦ (odds[i] - 1) / 2 - i).map (· + 1)
    rw [ofFn_congr_list (f := fun x i ↦ x / 2 - i) (filter_mod_two_map_succ_eq_even s)]
    apply List.ext_getElem (by simp [odds])
    intro i hi1 hi2
    simp only [List.getElem_ofFn, List.getElem_map]
    have hi' : i < odds.length := by simpa [odds] using hi2
    have hmod := hodds_mod odds[i] (List.getElem_mem hi')
    have hge := odd_ge_two_mul_add_one_of_strictly_inc hodds_inc hodds_mod i hi'
    have h1 : (odds.map (· + 1))[i]'(by simpa using hi1) = odds[i] + 1 := by simp
    change (odds.map (· + 1))[i]'(by simpa using hi1) / 2 - i = (odds[i] - 1) / 2 - i + 1
    rw [h1]; omega

/-- **First fundamental shift identity**: appending a trailing zero to any nonincreasing list `l`
swaps the top and bottom rows of `rawSymbolB l` and prepends a `0` to the new bottom row. -/
theorem rawSymbolB_append_zero {l : List ℕ} (hl : l.SortedGE) :
    rawSymbolB (l ++ [0]) = ⟨(rawSymbolB l).bot, 0 :: (rawSymbolB l).top⟩ := by
  have hl0 : (l ++ [0]).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_append]
    refine ⟨hl.pairwise, by simp, fun a _ b hb ↦ ?_⟩
    simp only [List.mem_singleton] at hb; subst hb; exact Nat.zero_le a
  rw [rawSymbolB_eq_symbolOfSeq_reverse hl0, rawSymbolB_eq_symbolOfSeq_reverse hl,
    betaNumbers_append_zero, List.reverse_append, List.reverse_singleton, List.singleton_append,
    ← List.map_reverse]
  exact symbolOfSeq_zero_cons_map_succ (by
    rw [List.pairwise_reverse]; exact betaNumbers_strictly_decreasing hl)

/-- **Second fundamental shift identity**: incrementing every entry of a nonincreasing list `l`
by `1` swaps the top and bottom rows of `rawSymbolB l` and increments every entry of the new bottom
row by `1`. -/
theorem rawSymbolB_map_succ {l : List ℕ} (hl : l.SortedGE) :
    rawSymbolB (l.map (· + 1)) = ⟨(rawSymbolB l).bot, (rawSymbolB l).top.map (· + 1)⟩ := by
  have hl1 : (l.map (· + 1)).SortedGE := by
    rw [List.sortedGE_iff_pairwise, List.pairwise_map]
    exact hl.pairwise.imp fun {a b} hab ↦ Nat.add_le_add_right hab 1
  rw [rawSymbolB_eq_symbolOfSeq_reverse hl1, rawSymbolB_eq_symbolOfSeq_reverse hl,
    betaNumbers_map_succ, ← List.map_reverse]
  exact symbolOfSeq_map_succ (by
    rw [List.pairwise_reverse]; exact betaNumbers_strictly_decreasing hl)

private lemma sortedGE_append_replicate_zero {l : List ℕ} (hl : l.SortedGE) (k : ℕ) :
    (l ++ List.replicate k 0).SortedGE := by
  rw [List.sortedGE_iff_pairwise, List.pairwise_append]
  refine ⟨hl.pairwise, ?_, fun a _ b hb ↦ ?_⟩
  · rw [List.pairwise_replicate]; exact Or.inr le_rfl
  · rw [List.mem_replicate] at hb; rw [hb.2]; exact Nat.zero_le a

/-- Effect of appending `2 * q` trailing zeros to a nonincreasing list `l`: prepends `q` zeros to
both rows of `rawSymbolB l`. -/
theorem rawSymbolB_append_replicate_two_mul_zero {l : List ℕ} (hl : l.SortedGE) (q : ℕ) :
    rawSymbolB (l ++ List.replicate (2 * q) 0) =
      ⟨List.replicate q 0 ++ (rawSymbolB l).top, List.replicate q 0 ++ (rawSymbolB l).bot⟩ := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h1 : l ++ List.replicate (2 * (q + 1)) 0 =
        ((l ++ List.replicate (2 * q) 0) ++ [0]) ++ [0] := by
      rw [show 2 * (q + 1) = 2 * q + 1 + 1 by omega, List.replicate_add, List.replicate_add]
      simp [List.append_assoc]
    have hs1 : ((l ++ List.replicate (2 * q) 0) ++ [0]).SortedGE := by
      have := sortedGE_append_replicate_zero hl (2 * q + 1)
      rwa [List.replicate_add, ← List.append_assoc] at this
    rw [h1, rawSymbolB_append_zero hs1,
      rawSymbolB_append_zero (sortedGE_append_replicate_zero hl (2 * q)), ih]
    ext <;> simp [List.replicate_succ]

/-- Effect of appending `2 * q + 1` trailing zeros to a nonincreasing list `l`: swaps the two rows
of `rawSymbolB l`, prepends `q` zeros to the new top row, and prepends `q + 1` zeros to the new
bottom row. -/
theorem rawSymbolB_append_replicate_two_mul_add_one_zero {l : List ℕ} (hl : l.SortedGE) (q : ℕ) :
    rawSymbolB (l ++ List.replicate (2 * q + 1) 0) =
      ⟨List.replicate q 0 ++ (rawSymbolB l).bot,
       List.replicate (q + 1) 0 ++ (rawSymbolB l).top⟩ := by
  have h1 : l ++ List.replicate (2 * q + 1) 0 = (l ++ List.replicate (2 * q) 0) ++ [0] := by
    rw [List.replicate_add, List.append_assoc]; rfl
  rw [h1, rawSymbolB_append_zero (sortedGE_append_replicate_zero hl (2 * q)),
    rawSymbolB_append_replicate_two_mul_zero hl q]
  ext <;> simp [List.replicate_succ]

/-- The total number of entries in `rawSymbolB l` equals `l.length`. -/
theorem rawSymbolB_length_sum (l : List ℕ) :
    (rawSymbolB l).top.length + (rawSymbolB l).bot.length = l.length := by
  simp only [rawSymbolB, symbolOfSeq, List.length_ofFn]
  set seq := (betaNumbers l).mergeSort (· ≤ ·)
  have hpart :
      (seq.filter (fun x ↦ x % 2 == 1)).length +
        (seq.filter (fun x ↦ x % 2 == 0)).length = seq.length := by
    induction seq with
    | nil => simp
    | cons x t ih =>
      simp only [List.filter_cons, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h] <;> omega
  rw [hpart, List.length_mergeSort, length_betaNumbers]

/-! ### 3. Classical symbols (`symbolB`, `symbolC`, `symbolD`, `symbolDStd`) and defects -/

/-- Type-$B_n$ Lusztig–Shou symbol of a partition `ν` of `2 * n + 1`. -/
def symbolB {n : ℕ} (ν : (2 * n + 1).Partition) : ClassicalSymbol :=
  rawSymbolB (ν.parts.sort (· ≥ ·))

/-- Type-$C_n$ Lusztig–Shou symbol of a partition `μ` of `2 * n`. -/
def symbolC {n : ℕ} (μ : (2 * n).Partition) : ClassicalSymbol :=
  let l := μ.parts.sort (· ≥ ·)
  if l.length % 2 = 0 then
    let s := rawSymbolB l
    ⟨0 :: s.top, s.bot⟩
  else
    let s := rawSymbolB (l ++ [0])
    ⟨s.top, s.bot.tail⟩

/-- Type-$D_n$ Lusztig–Shou symbol of a partition `μ` of `2 * n`, obtained by appending `0`,
computing the raw $B$-symbol, and dropping two entries from the bottom row when `μ` is nonempty. -/
def symbolD {n : ℕ} (μ : (2 * n).Partition) : ClassicalSymbol :=
  let l := μ.parts.sort (· ≥ ·)
  if l = [] then 0
  else
    let s := rawSymbolB (l ++ [0])
    ⟨s.top, s.bot.drop 2⟩

/-- Standard defect-$0$ type-$D_n$ Lusztig symbol of a partition `μ` of `2 * n`, defined by
swapping the rows of `rawSymbolB (μ.parts.sort (· ≥ ·))`. This agrees with the conjugate-row
contribution formula on all type-$D_n$ partitions and is equivalent to `symbolD μ` whenever `μ` is
empty or contains part `1` (in particular for all rigid type-$D_n$ partitions). -/
def symbolDStd {n : ℕ} (μ : (2 * n).Partition) : ClassicalSymbol :=
  let s := rawSymbolB (μ.parts.sort (· ≥ ·))
  ⟨s.bot, s.top⟩

/-- Evaluation of `symbolC μ` when the sorted parts list of `μ` has even length. -/
theorem symbolC_eq_of_even_len {n : ℕ} {μ : (2 * n).Partition}
    (hlen : (μ.parts.sort (· ≥ ·)).length % 2 = 0) :
    symbolC μ = ⟨0 :: (rawSymbolB (μ.parts.sort (· ≥ ·))).top,
      (rawSymbolB (μ.parts.sort (· ≥ ·))).bot⟩ := by
  unfold symbolC
  rw [ite_eq_left hlen]

/-- Evaluation of `symbolC μ` when the sorted parts list of `μ` has odd length. -/
theorem symbolC_eq_of_odd_len {n : ℕ} {μ : (2 * n).Partition}
    (hlen : (μ.parts.sort (· ≥ ·)).length % 2 = 1) :
    symbolC μ = ⟨(rawSymbolB (μ.parts.sort (· ≥ ·))).bot,
      (rawSymbolB (μ.parts.sort (· ≥ ·))).top⟩ := by
  have hsort : (μ.parts.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  unfold symbolC
  rw [ite_eq_right (by omega), rawSymbolB_append_zero hsort]
  rfl

/-- Evaluation of `symbolD μ` on a nonempty partition in terms of `rawSymbolB`. -/
theorem symbolD_eq_tail_top_of_nonempty {n : ℕ} {μ : (2 * n).Partition}
    (hne : μ.parts.sort (· ≥ ·) ≠ []) :
    symbolD μ = ⟨(rawSymbolB (μ.parts.sort (· ≥ ·))).bot,
      (rawSymbolB (μ.parts.sort (· ≥ ·))).top.tail⟩ := by
  have hsort : (μ.parts.sort (· ≥ ·)).SortedGE := (Multiset.pairwise_sort _ _).sortedGE
  unfold symbolD
  rw [ite_eq_right hne, rawSymbolB_append_zero hsort]
  simp only [List.drop_succ_cons, List.drop_one]


theorem symbolB_def {n : ℕ} (ν : (2 * n + 1).Partition) :
    symbolB ν = rawSymbolB (ν.parts.sort (· ≥ ·)) := by rfl

theorem symbolDStd_def {n : ℕ} (μ : (2 * n).Partition) :
    symbolDStd μ =
      let s := rawSymbolB (μ.parts.sort (· ≥ ·))
      ⟨s.bot, s.top⟩ := by rfl

/-- Evaluation of `symbolD μ` on the empty partition. -/
theorem symbolD_eq_zero_of_empty {n : ℕ} {μ : (2 * n).Partition}
    (hnil : μ.parts.sort (· ≥ ·) = []) : symbolD μ = 0 := by
  unfold symbolD
  simp [hnil]

/-- Evaluation of `rawSymbolB` on the two-row list `[2, 2]`. -/
theorem rawSymbolB_two_two : rawSymbolB [2, 2] = ⟨[1], [1]⟩ := by
  have hs : ([2, 2] : List ℕ).SortedGE := by simp [List.sortedGE_iff_pairwise]
  rw [rawSymbolB_eq_symbolOfSeq_reverse hs]
  decide

end Papers.arxiv_1711_03463
