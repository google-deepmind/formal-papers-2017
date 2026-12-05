module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arlen Cox, Jason Leasure, "Model Checking
   Regular Language Constraints", arXiv:1708.09073, https://arxiv.org/abs/1708.09073. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_09073.Defs
public import Mathlib.Computability.RegularExpressions
public import Cslib.Computability.Automata.EpsilonNA.ToNA
import Cslib.Computability.Automata.EpsilonNA.OfRegularExpression
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# Computable Thompson Construction and Epsilon Elimination

This module implements the computable `Re-to-NFA` pipeline used in Section 3 of Cox and Leasure,
*Model Checking Regular Language Constraints* (`arXiv:1708.09073`, `main.tex:226–234, 274`):
Thompson's construction from `RegularExpression α` to a finite ε-NFA (`reToFinEpsNFA`),
proved isomorphic to `Cslib`'s `RegularExpression.toEpsilonNA`, followed by computable
$O(n^3)$ Warshall reflexive-transitive closure and ε-elimination (`elimEps`), proved equal to
`Cslib.Automata.εNA.FinAcc.toNAFinAcc`.

## Main definitions

* `Papers.arxiv_1708_09073.regexSize`: syntax-tree size of a `RegularExpression`.
* `Papers.arxiv_1708_09073.reToFinEpsNFA`: computable Thompson ε-NFA on `Fin n`.
* `Papers.arxiv_1708_09073.warshallClosure`: $O(n^3)$ Boolean reflexive-transitive closure.
* `Papers.arxiv_1708_09073.elimEps`: computable ε-elimination `FinEpsNFA α → FinNFA α`.
* `Papers.arxiv_1708_09073.reToFinNFA`: composed `Re-to-NFA` translation.

## Main results

* `Papers.arxiv_1708_09073.warshallClosure_eq_true_iff`: Warshall closure computes
  `Relation.ReflTransGen`.
* `Papers.arxiv_1708_09073.elimEps_language`: `elimEps` preserves the accepted language.
* `Papers.arxiv_1708_09073.reToFinNFA_stateCount_le`:
  `(reToFinNFA r).stateCount ≤ 2 * regexSize r`.
* `Papers.arxiv_1708_09073.language_reToFinNFA`: `(reToFinNFA r).language = r.matches'`.
-/

public section

namespace Papers.arxiv_1708_09073

open Cslib Cslib.Automata Cslib.Automata.Acceptor
open scoped Computability

/-! ### Regular Expression Size -/

/-- Syntax-tree size (number of nodes) of a `RegularExpression`. -/
@[expose] def regexSize {α : Type*} : RegularExpression α → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 1
  | .plus P Q => 1 + regexSize P + regexSize Q
  | .comp P Q => 1 + regexSize P + regexSize Q
  | .star P => 1 + regexSize P

/-- Size of `.zero` is `1`. -/
theorem regexSize_zero {α : Type*} : regexSize (.zero : RegularExpression α) = 1 := rfl
/-- Size of `.epsilon` is `1`. -/
theorem regexSize_epsilon {α : Type*} :
    regexSize (.epsilon : RegularExpression α) = 1 := rfl
/-- Size of `.char a` is `1`. -/
@[simp] theorem regexSize_char {α : Type*} (a : α) :
    regexSize (.char a : RegularExpression α) = 1 := rfl
/-- Size of `.plus P Q`. -/
theorem regexSize_plus {α : Type*} (P Q : RegularExpression α) :
    regexSize (.plus P Q) = 1 + regexSize P + regexSize Q := rfl
/-- Size of `.comp P Q`. -/
theorem regexSize_comp {α : Type*} (P Q : RegularExpression α) :
    regexSize (.comp P Q) = 1 + regexSize P + regexSize Q := rfl
/-- Size of `.star P`. -/
@[simp] theorem regexSize_star {α : Type*} (P : RegularExpression α) :
    regexSize (.star P) = 1 + regexSize P := rfl

/-- Every regular expression has size at least `1`. -/
theorem regexSize_pos {α : Type*} (r : RegularExpression α) : 1 ≤ regexSize r := by
  cases r <;> simp only [regexSize] <;> omega

/-! ### Computable $O(n^3)$ Warshall Reflexive-Transitive Closure and ε-Elimination -/

/-- Single Warshall pivot update for intermediate vertex `k`. -/
@[expose] def warshallPivot {n : ℕ} (R : Fin n → Fin n → Bool) (k : Fin n) :
    Fin n → Fin n → Bool :=
  fun i j => R i j || (R i k && R k j)

/-- Entrywise characterization of `warshallPivot`. -/
theorem warshallPivot_apply {n : ℕ} (R : Fin n → Fin n → Bool) (k i j : Fin n) :
    warshallPivot R k i j = (R i j || (R i k && R k j)) := rfl

/-- Compute the reflexive-transitive closure of a Boolean adjacency matrix on `Fin n` via
Warshall's $O(n^3)$ dynamic programming algorithm (`main.tex:274`). -/
@[expose] def warshallClosure (n : ℕ) (adj : Fin n → Fin n → Bool) : Fin n → Fin n → Bool :=
  (List.finRange n).foldl warshallPivot (fun i j => (i == j) || adj i j)

/-- Fold expansion of `warshallClosure`. -/
theorem warshallClosure_eq_foldl (n : ℕ) (adj : Fin n → Fin n → Bool) :
    warshallClosure n adj =
      (List.finRange n).foldl warshallPivot (fun i j => (i == j) || adj i j) := rfl

/-- Reachability using only intermediate vertices strictly below bound `m`. -/
private inductive BoundedPath {n : ℕ} (adj : Fin n → Fin n → Bool) (m : ℕ) :
    Fin n → Fin n → Prop
  | refl (i : Fin n) : BoundedPath adj m i i
  | edge {i j : Fin n} (h : adj i j = true) : BoundedPath adj m i j
  | trans {i k j : Fin n} (hk : k.val < m)
      (h₁ : BoundedPath adj m i k) (h₂ : BoundedPath adj m k j) : BoundedPath adj m i j

private theorem boundedPath_mono {n : ℕ} {adj : Fin n → Fin n → Bool} {m₁ m₂ : ℕ}
    (hm : m₁ ≤ m₂) {i j : Fin n} (h : BoundedPath adj m₁ i j) : BoundedPath adj m₂ i j := by
  induction h with
  | refl i => exact .refl i
  | edge h => exact .edge h
  | trans hk _ _ ih₁ ih₂ => exact .trans (lt_of_lt_of_le hk hm) ih₁ ih₂

private theorem boundedPath_succ_iff {n : ℕ} {adj : Fin n → Fin n → Bool} {k : Fin n}
    {i j : Fin n} :
    BoundedPath adj (k.val + 1) i j ↔
      BoundedPath adj k.val i j ∨ (BoundedPath adj k.val i k ∧ BoundedPath adj k.val k j) := by
  constructor
  · intro h
    induction h with
    | refl u => exact .inl (.refl u)
    | edge he => exact .inl (.edge he)
    | @trans u v w hv _ _ ih₁ ih₂ =>
      have hvle : v.val < k.val ∨ v = k := by
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hv) with hlt | heq
        · exact .inl hlt
        · exact .inr (Fin.ext heq)
      rcases hvle with hlt | rfl
      · rcases ih₁ with h₁ | ⟨h₁a, h₁b⟩
        · rcases ih₂ with h₂ | ⟨h₂a, h₂b⟩
          · exact .inl (.trans hlt h₁ h₂)
          · exact .inr ⟨.trans hlt h₁ h₂a, h₂b⟩
        · rcases ih₂ with h₂ | ⟨_, h₂b⟩
          · exact .inr ⟨h₁a, .trans hlt h₁b h₂⟩
          · exact .inr ⟨h₁a, h₂b⟩
      · rcases ih₁ with h₁ | ⟨h₁a, _⟩
        · rcases ih₂ with h₂ | ⟨_, h₂b⟩
          · exact .inr ⟨h₁, h₂⟩
          · exact .inr ⟨h₁, h₂b⟩
        · rcases ih₂ with h₂ | ⟨_, h₂b⟩
          · exact .inr ⟨h₁a, h₂⟩
          · exact .inr ⟨h₁a, h₂b⟩
  · rintro (h | ⟨h₁, h₂⟩)
    · exact boundedPath_mono (Nat.le_succ _) h
    · exact .trans (Nat.lt_succ_self _)
        (boundedPath_mono (Nat.le_succ _) h₁) (boundedPath_mono (Nat.le_succ _) h₂)

private theorem boundedPath_zero_iff {n : ℕ} {adj : Fin n → Fin n → Bool} {i j : Fin n} :
    BoundedPath adj 0 i j ↔ i = j ∨ adj i j = true := by
  constructor
  · intro h
    cases h with
    | refl => exact .inl rfl
    | edge he => exact .inr he
    | trans hk => exact (Nat.not_lt_zero _ hk).elim
  · rintro (rfl | he)
    · exact .refl _
    · exact .edge he

private theorem boundedPath_n_iff_reflTransGen {n : ℕ} {adj : Fin n → Fin n → Bool} {i j : Fin n} :
    BoundedPath adj n i j ↔ Relation.ReflTransGen (fun u v => adj u v = true) i j := by
  constructor
  · intro h
    induction h with
    | refl => exact .refl
    | edge he => exact .single he
    | trans _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    induction h with
    | refl => exact .refl _
    | @tail b c _ hbc ih => exact .trans b.isLt ih (.edge hbc)

private theorem foldl_warshall_take {n : ℕ} (adj : Fin n → Fin n → Bool) :
    ∀ m, m ≤ n → ∀ i j : Fin n,
      (((List.finRange n).take m).foldl warshallPivot
          (fun u v => (u == v) || adj u v)) i j = true ↔
        BoundedPath adj m i j := by
  intro m
  induction m with
  | zero =>
    intro _ i j
    simp only [List.take_zero, List.foldl_nil, Bool.or_eq_true, beq_iff_eq, boundedPath_zero_iff]
  | succ m ih =>
    intro hm i j
    have hlt : m < n := Nat.lt_of_succ_le hm
    have htake : (List.finRange n).take (m + 1) = (List.finRange n).take m ++ [⟨m, hlt⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp [hlt])]
      simp
    rw [htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
    simp only [warshallPivot, Bool.or_eq_true, Bool.and_eq_true, ih (Nat.le_of_succ_le hm)]
    exact (@boundedPath_succ_iff n adj ⟨m, hlt⟩ i j).symm

/-- `warshallClosure n adj` decides the reflexive-transitive closure of `adj`. -/
theorem warshallClosure_eq_true_iff {n : ℕ} (adj : Fin n → Fin n → Bool) (i j : Fin n) :
    warshallClosure n adj i j = true ↔
      Relation.ReflTransGen (fun u v => adj u v = true) i j := by
  have h := foldl_warshall_take adj n le_rfl i j
  have htake : (List.finRange n).take n = List.finRange n := by
    simp
  rw [htake] at h
  exact h.trans boundedPath_n_iff_reflTransGen

/-- Eliminate ε-transitions from a `FinEpsNFA` via Warshall closure (`main.tex:274`). -/
@[expose] def elimEps {α : Type*} (E : FinEpsNFA α) : FinNFA α :=
  let reach := warshallClosure E.stateCount E.eps
  { stateCount := E.stateCount
    start := fun q => (List.finRange E.stateCount).any fun s => E.start s && reach s q
    accept := E.accept
    step := fun q a q' => (List.finRange E.stateCount).any fun q₁ =>
      reach q q₁ && (List.finRange E.stateCount).any fun q₂ =>
        E.step q₁ a q₂ && reach q₂ q' }

/-- State count of `elimEps E`. -/
@[simp] theorem elimEps_stateCount {α : Type*} (E : FinEpsNFA α) :
    (elimEps E).stateCount = E.stateCount := rfl

/-- Start indicator of `elimEps E`. -/
theorem elimEps_start {α : Type*} (E : FinEpsNFA α) (q : Fin E.stateCount) :
    (elimEps E).start q =
      (List.finRange E.stateCount).any
        (fun s => E.start s && warshallClosure E.stateCount E.eps s q) :=
  rfl

/-- Accept indicator of `elimEps E`. -/
@[simp] theorem elimEps_accept {α : Type*} (E : FinEpsNFA α) (q : Fin E.stateCount) :
    (elimEps E).accept q = E.accept q := rfl

/-- Transition indicator of `elimEps E`. -/
theorem elimEps_step {α : Type*} (E : FinEpsNFA α) (q : Fin E.stateCount) (a : α)
    (q' : Fin E.stateCount) :
    (elimEps E).step q a q' =
      (List.finRange E.stateCount).any fun q₁ =>
        warshallClosure E.stateCount E.eps q q₁ &&
          (List.finRange E.stateCount).any fun q₂ =>
            E.step q₁ a q₂ && warshallClosure E.stateCount E.eps q₂ q' := rfl

private theorem finEpsNFA_τSTr_iff {α : Type*} (E : FinEpsNFA α) (u v : Fin E.stateCount) :
    E.toCslib.τSTr u v ↔ warshallClosure E.stateCount E.eps u v = true := by
  rw [warshallClosure_eq_true_iff]
  rfl

/-- `elimEps E` has the exact same `Cslib.Automata.NA.FinAcc` semantics as `E.toCslib.toNAFinAcc`.
-/
theorem elimEps_toCslib_eq {α : Type*} (E : FinEpsNFA α) :
    (elimEps E).toCslib = E.toCslib.toNAFinAcc := by
  cases E with
  | mk n start accept eps step =>
    let E : FinEpsNFA α := ⟨n, start, accept, eps, step⟩
    change NA.FinAcc.mk (NA.mk _ _) _ = NA.FinAcc.mk (NA.mk _ _) _
    congr 1
    · congr 1
      · ext (q : Fin n) a (q' : Fin n)
        change (elimEps E).step q a q' = true ↔
          (E.toCslib.saturate.mapLabel some).Tr q a q'
        rw [LTS.mapLabel_tr, LTS.saturate_tr_sTr]
        simp only [elimEps, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true]
        constructor
        · rintro ⟨q₁, h₁, q₂, hstep, h₂⟩
          exact LTS.STr.tr ((finEpsNFA_τSTr_iff E q q₁).mpr h₁) hstep
            ((finEpsNFA_τSTr_iff E q₂ q').mpr h₂)
        · intro hstr
          cases hstr with
          | tr h₁ hstep h₂ =>
            exact ⟨_, (finEpsNFA_τSTr_iff E _ _).mp h₁, _, hstep,
              (finEpsNFA_τSTr_iff E _ _).mp h₂⟩
      · ext (q : Fin n)
        change (elimEps E).start q = true ↔ q ∈ E.toCslib.toLTS.τClosure E.toCslib.start
        rw [LTS.τClosure, LTS.mem_setImage]
        simp only [elimEps, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
          LTS.saturate_tr_sTr, LTS.sTr_τSTr_iff]
        constructor
        · rintro ⟨s, hs, hr⟩
          exact ⟨s, hs, (finEpsNFA_τSTr_iff E s q).mpr hr⟩
        · rintro ⟨s, hs, hr⟩
          exact ⟨s, hs, (finEpsNFA_τSTr_iff E s q).mp hr⟩

/-- `elimEps` preserves the accepted language (`Cslib.Automata.εNA.FinAcc.toNAFinAcc_language_eq`).
-/
theorem elimEps_language {α : Type*} (E : FinEpsNFA α) :
    (elimEps E).language = language E.toCslib := by
  rw [FinNFA.language_eq_cslib]
  have h := elimEps_toCslib_eq E
  change language (A := NA.FinAcc (Fin E.stateCount) α) (elimEps E).toCslib = language E.toCslib
  rw [h, εNA.FinAcc.toNAFinAcc_language_eq]

/-! ### Computable Thompson Construction (`reToFinEpsNFA`) -/

/-- State count of Thompson's ε-NFA for a regular expression `r`, matching
`RegularExpression.State`. -/
@[expose] def reStateCount {α : Type*} : RegularExpression α → ℕ
  | .zero => 1
  | .epsilon => 1
  | .char _ => 2
  | .plus P Q => reStateCount P + reStateCount Q + 2
  | .comp P Q => reStateCount P + reStateCount Q
  | .star P => reStateCount P + 1

/-- State count for `.zero` is `1`. -/
theorem reStateCount_zero {α : Type*} :
    reStateCount (.zero : RegularExpression α) = 1 := rfl
/-- State count for `.epsilon` is `1`. -/
theorem reStateCount_epsilon {α : Type*} :
    reStateCount (.epsilon : RegularExpression α) = 1 := rfl
/-- State count for `.char a` is `2`. -/
@[simp] theorem reStateCount_char {α : Type*} (a : α) :
    reStateCount (.char a : RegularExpression α) = 2 := rfl
/-- State count for `.plus P Q`. -/
theorem reStateCount_plus {α : Type*} (P Q : RegularExpression α) :
    reStateCount (.plus P Q) = reStateCount P + reStateCount Q + 2 := rfl
/-- State count for `.comp P Q`. -/
theorem reStateCount_comp {α : Type*} (P Q : RegularExpression α) :
    reStateCount (.comp P Q) = reStateCount P + reStateCount Q := rfl
/-- State count for `.star P`. -/
@[simp] theorem reStateCount_star {α : Type*} (P : RegularExpression α) :
    reStateCount (.star P) = reStateCount P + 1 := rfl

/-- Thompson's construction produces at most `2 * regexSize r` states. -/
theorem reStateCount_le {α : Type*} (r : RegularExpression α) :
    reStateCount r ≤ 2 * regexSize r := by
  induction r with
  | zero => simp [reStateCount, regexSize]
  | epsilon => simp [reStateCount, regexSize]
  | char _ => simp [reStateCount, regexSize]
  | plus P Q ihP ihQ => simp only [reStateCount, regexSize]; omega
  | comp P Q ihP ihQ => simp only [reStateCount, regexSize]; omega
  | star P ih => simp only [reStateCount, regexSize]; omega

/-- Computable equivalence `Fin m ⊕ Fin n ≃ Fin (m + n)`. -/
@[expose] def finSumEquiv (m n : ℕ) : Fin m ⊕ Fin n ≃ Fin (m + n) where
  toFun
    | .inl i => ⟨i.val, by omega⟩
    | .inr j => ⟨m + j.val, by omega⟩
  invFun q :=
    if h : q.val < m then .inl ⟨q.val, h⟩
    else .inr ⟨q.val - m, by omega⟩
  left_inv x := by
    cases x with
    | inl i => simp [i.isLt]
    | inr j =>
      have h : ¬ (m + j.val < m) := by omega
      simp [h]
  right_inv q := by
    by_cases h : q.val < m
    · simp [h]
    · simp only [h, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

/-- Piecewise formula for `(finSumEquiv m n).symm q`. -/
theorem finSumEquiv_symm_apply {m n : ℕ} (q : Fin (m + n)) :
    (finSumEquiv m n).symm q =
      if h : q.val < m then .inl ⟨q.val, h⟩ else .inr ⟨q.val - m, by omega⟩ := rfl

/-- Inverse action of `finSumEquiv` on a left-block index `q < m`. -/
theorem finSumEquiv_symm_of_lt {m n : ℕ} (q : Fin (m + n)) (h : q.val < m) :
    (finSumEquiv m n).symm q = .inl ⟨q.val, h⟩ := by
  simp [finSumEquiv, h]

/-- Inverse action of `finSumEquiv` on a right-block index `m ≤ q`. -/
theorem finSumEquiv_symm_of_ge {m n : ℕ} (q : Fin (m + n)) (h : m ≤ q.val) :
    (finSumEquiv m n).symm q = .inr ⟨q.val - m, by omega⟩ := by
  have hlt : ¬ (q.val < m) := by omega
  simp [finSumEquiv, hlt]

/-- Computable equivalence `Unit ⊕ Fin n ≃ Fin (n + 1)` placing the fresh state at index `n`. -/
@[expose] def unitSumEquiv (n : ℕ) : Unit ⊕ Fin n ≃ Fin (n + 1) where
  toFun
    | .inl () => ⟨n, by omega⟩
    | .inr i => ⟨i.val, by omega⟩
  invFun q :=
    if hlt : q.val < n then .inr ⟨q.val, hlt⟩
    else .inl ()
  left_inv x := by
    rcases x with ⟨⟩ | i
    · simp
    · simp [i.isLt]
  right_inv q := by
    by_cases hlt : q.val < n
    · simp [hlt]
    · simp only [hlt, ↓reduceDIte]
      apply Fin.ext; dsimp only; omega

/-- Piecewise formula for `(unitSumEquiv n).symm q`. -/
theorem unitSumEquiv_symm_apply {n : ℕ} (q : Fin (n + 1)) :
    (unitSumEquiv n).symm q =
      if hlt : q.val < n then .inr ⟨q.val, hlt⟩ else .inl () := rfl

/-- Inverse action of `unitSumEquiv` on an inner index `q < n`. -/
theorem unitSumEquiv_symm_of_lt {n : ℕ} (q : Fin (n + 1)) (h : q.val < n) :
    (unitSumEquiv n).symm q = .inr ⟨q.val, h⟩ := by
  simp [unitSumEquiv, h]

/-- Inverse action of `unitSumEquiv` on the fresh state index `n`. -/
theorem unitSumEquiv_symm_fresh {n : ℕ} (q : Fin (n + 1)) (h : q.val = n) :
    (unitSumEquiv n).symm q = .inl () := by
  have hlt : ¬ (q.val < n) := by omega
  simp [unitSumEquiv, hlt]

/-- Computable equivalence `Bool ⊕ (Fin m ⊕ Fin n) ≃ Fin (m + n + 2)` placing the two fresh
states at indices `m + n` (`false`, start) and `m + n + 1` (`true`, accept). -/
@[expose] def unionEquiv (m n : ℕ) : Bool ⊕ (Fin m ⊕ Fin n) ≃ Fin (m + n + 2) where
  toFun
    | .inl false => ⟨m + n, by omega⟩
    | .inl true => ⟨m + n + 1, by omega⟩
    | .inr (.inl i) => ⟨i.val, by omega⟩
    | .inr (.inr j) => ⟨m + j.val, by omega⟩
  invFun q :=
    if h1 : q.val < m then .inr (.inl ⟨q.val, h1⟩)
    else if h2 : q.val < m + n then .inr (.inr ⟨q.val - m, by omega⟩)
    else if h3 : q.val = m + n then .inl false
    else .inl true
  left_inv x := by
    rcases x with (_ | _) | (i | j)
    · have h1 : ¬ (m + n < m) := by omega
      simp [h1]
    · have h1 : ¬ (m + n + 1 < m) := by omega
      have h2 : ¬ (m + n + 1 < m + n) := by omega
      simp [h1, h2]
    · simp [i.isLt]
    · have h1 : ¬ (m + j.val < m) := by omega
      have h2 : m + j.val < m + n := by omega
      simp [h1, h2]
  right_inv q := by
    by_cases h1 : q.val < m
    · simp [h1]
    · by_cases h2 : q.val < m + n
      · simp only [h1, h2, ↓reduceDIte]; apply Fin.ext; dsimp only; omega
      · by_cases h3 : q.val = m + n
        · dsimp only; simp only [h1, h2, ↓reduceDIte]; simp only [h3, ↓reduceDIte]
          apply Fin.ext; exact h3.symm
        · dsimp only; simp only [h1, h2, h3, ↓reduceDIte]; apply Fin.ext; dsimp only; omega

/-- Piecewise formula for `(unionEquiv m n).symm q`. -/
theorem unionEquiv_symm_apply {m n : ℕ} (q : Fin (m + n + 2)) :
    (unionEquiv m n).symm q =
      if h1 : q.val < m then .inr (.inl ⟨q.val, h1⟩)
      else if h2 : q.val < m + n then .inr (.inr ⟨q.val - m, by omega⟩)
      else if q.val = m + n then .inl false
      else .inl true := rfl

/-- Inverse action of `unionEquiv` on left-branch index `q < m`. -/
theorem unionEquiv_symm_left {m n : ℕ} (q : Fin (m + n + 2)) (h : q.val < m) :
    (unionEquiv m n).symm q = .inr (.inl ⟨q.val, h⟩) := by
  simp [unionEquiv, h]

/-- Inverse action of `unionEquiv` on right-branch index `m ≤ q < m + n`. -/
theorem unionEquiv_symm_right {m n : ℕ} (q : Fin (m + n + 2))
    (h1 : m ≤ q.val) (h2 : q.val < m + n) :
    (unionEquiv m n).symm q = .inr (.inr ⟨q.val - m, by omega⟩) := by
  have h1' : ¬ (q.val < m) := by omega
  simp [unionEquiv, h1', h2]

/-- Inverse action of `unionEquiv` on fresh start index `m + n`. -/
theorem unionEquiv_symm_start {m n : ℕ} (q : Fin (m + n + 2)) (h : q.val = m + n) :
    (unionEquiv m n).symm q = .inl false := by
  simp [unionEquiv, h]

/-- Inverse action of `unionEquiv` on fresh accept index `m + n + 1`. -/
theorem unionEquiv_symm_accept {m n : ℕ} (q : Fin (m + n + 2)) (h : q.val = m + n + 1) :
    (unionEquiv m n).symm q = .inl true := by
  have h1 : ¬ (q.val < m) := by omega
  have h2 : ¬ (q.val < m + n) := by omega
  have h3 : q.val ≠ m + n := by omega
  simp [unionEquiv, h1, h2, h3]

/-- Computable Thompson union of two `FinEpsNFA`s, matching `Cslib`'s `εNA.FinAcc.union`. -/
@[expose] def finEpsUnion {α : Type*} (E₁ E₂ : FinEpsNFA α) : FinEpsNFA α where
  stateCount := E₁.stateCount + E₂.stateCount + 2
  start q := match (unionEquiv E₁.stateCount E₂.stateCount).symm q with
    | .inl false => true
    | _ => false
  accept q := match (unionEquiv E₁.stateCount E₂.stateCount).symm q with
    | .inl true => true
    | _ => false
  eps q q' :=
    match (unionEquiv E₁.stateCount E₂.stateCount).symm q,
      (unionEquiv E₁.stateCount E₂.stateCount).symm q' with
    | .inl false, .inr (.inl i) => E₁.start i
    | .inl false, .inr (.inr j) => E₂.start j
    | .inr (.inl i), .inl true => E₁.accept i
    | .inr (.inr j), .inl true => E₂.accept j
    | .inr (.inl i), .inr (.inl i') => E₁.eps i i'
    | .inr (.inr j), .inr (.inr j') => E₂.eps j j'
    | _, _ => false
  step q a q' :=
    match (unionEquiv E₁.stateCount E₂.stateCount).symm q,
      (unionEquiv E₁.stateCount E₂.stateCount).symm q' with
    | .inr (.inl i), .inr (.inl i') => E₁.step i a i'
    | .inr (.inr j), .inr (.inr j') => E₂.step j a j'
    | _, _ => false

/-- State count of `finEpsUnion E₁ E₂`. -/
@[simp] theorem finEpsUnion_stateCount {α : Type*} (E₁ E₂ : FinEpsNFA α) :
    (finEpsUnion E₁ E₂).stateCount = E₁.stateCount + E₂.stateCount + 2 := rfl

/-- Start indicator of `finEpsUnion E₁ E₂`. -/
theorem finEpsUnion_start {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q : Fin (finEpsUnion E₁ E₂).stateCount) :
    (finEpsUnion E₁ E₂).start q =
      match (unionEquiv E₁.stateCount E₂.stateCount).symm
          (q.cast (finEpsUnion_stateCount E₁ E₂)) with
      | .inl false => true
      | _ => false := rfl

/-- Accept indicator of `finEpsUnion E₁ E₂`. -/
theorem finEpsUnion_accept {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q : Fin (finEpsUnion E₁ E₂).stateCount) :
    (finEpsUnion E₁ E₂).accept q =
      match (unionEquiv E₁.stateCount E₂.stateCount).symm
          (q.cast (finEpsUnion_stateCount E₁ E₂)) with
      | .inl true => true
      | _ => false := rfl

/-- ε-transition indicator of `finEpsUnion E₁ E₂`. -/
theorem finEpsUnion_eps {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q q' : Fin (finEpsUnion E₁ E₂).stateCount) :
    (finEpsUnion E₁ E₂).eps q q' =
      match (unionEquiv E₁.stateCount E₂.stateCount).symm
            (q.cast (finEpsUnion_stateCount E₁ E₂)),
          (unionEquiv E₁.stateCount E₂.stateCount).symm
            (q'.cast (finEpsUnion_stateCount E₁ E₂)) with
      | .inl false, .inr (.inl i) => E₁.start i
      | .inl false, .inr (.inr j) => E₂.start j
      | .inr (.inl i), .inl true => E₁.accept i
      | .inr (.inr j), .inl true => E₂.accept j
      | .inr (.inl i), .inr (.inl i') => E₁.eps i i'
      | .inr (.inr j), .inr (.inr j') => E₂.eps j j'
      | _, _ => false := rfl

/-- Symbol-transition indicator of `finEpsUnion E₁ E₂`. -/
theorem finEpsUnion_step {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q : Fin (finEpsUnion E₁ E₂).stateCount) (a : α)
    (q' : Fin (finEpsUnion E₁ E₂).stateCount) :
    (finEpsUnion E₁ E₂).step q a q' =
      match (unionEquiv E₁.stateCount E₂.stateCount).symm
            (q.cast (finEpsUnion_stateCount E₁ E₂)),
          (unionEquiv E₁.stateCount E₂.stateCount).symm
            (q'.cast (finEpsUnion_stateCount E₁ E₂)) with
      | .inr (.inl i), .inr (.inl i') => E₁.step i a i'
      | .inr (.inr j), .inr (.inr j') => E₂.step j a j'
      | _, _ => false := rfl

/-- Computable Thompson concatenation of two `FinEpsNFA`s, matching `Cslib`'s
`εNA.FinAcc.concat`. -/
@[expose] def finEpsConcat {α : Type*} (E₁ E₂ : FinEpsNFA α) : FinEpsNFA α where
  stateCount := E₁.stateCount + E₂.stateCount
  start q := match (finSumEquiv E₁.stateCount E₂.stateCount).symm q with
    | .inl i => E₁.start i
    | .inr _ => false
  accept q := match (finSumEquiv E₁.stateCount E₂.stateCount).symm q with
    | .inl _ => false
    | .inr j => E₂.accept j
  eps q q' :=
    match (finSumEquiv E₁.stateCount E₂.stateCount).symm q,
      (finSumEquiv E₁.stateCount E₂.stateCount).symm q' with
    | .inl i, .inl i' => E₁.eps i i'
    | .inl i, .inr j => E₁.accept i && E₂.start j
    | .inr _, .inl _ => false
    | .inr j, .inr j' => E₂.eps j j'
  step q a q' :=
    match (finSumEquiv E₁.stateCount E₂.stateCount).symm q,
      (finSumEquiv E₁.stateCount E₂.stateCount).symm q' with
    | .inl i, .inl i' => E₁.step i a i'
    | .inr j, .inr j' => E₂.step j a j'
    | _, _ => false

/-- State count of `finEpsConcat E₁ E₂`. -/
@[simp] theorem finEpsConcat_stateCount {α : Type*} (E₁ E₂ : FinEpsNFA α) :
    (finEpsConcat E₁ E₂).stateCount = E₁.stateCount + E₂.stateCount := rfl

/-- Start indicator of `finEpsConcat E₁ E₂`. -/
theorem finEpsConcat_start {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q : Fin (finEpsConcat E₁ E₂).stateCount) :
    (finEpsConcat E₁ E₂).start q =
      match (finSumEquiv E₁.stateCount E₂.stateCount).symm
          (q.cast (finEpsConcat_stateCount E₁ E₂)) with
      | .inl i => E₁.start i
      | .inr _ => false := rfl

/-- Accept indicator of `finEpsConcat E₁ E₂`. -/
theorem finEpsConcat_accept {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q : Fin (finEpsConcat E₁ E₂).stateCount) :
    (finEpsConcat E₁ E₂).accept q =
      match (finSumEquiv E₁.stateCount E₂.stateCount).symm
          (q.cast (finEpsConcat_stateCount E₁ E₂)) with
      | .inl _ => false
      | .inr j => E₂.accept j := rfl

/-- ε-transition indicator of `finEpsConcat E₁ E₂`. -/
theorem finEpsConcat_eps {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q q' : Fin (finEpsConcat E₁ E₂).stateCount) :
    (finEpsConcat E₁ E₂).eps q q' =
      match (finSumEquiv E₁.stateCount E₂.stateCount).symm
            (q.cast (finEpsConcat_stateCount E₁ E₂)),
          (finSumEquiv E₁.stateCount E₂.stateCount).symm
            (q'.cast (finEpsConcat_stateCount E₁ E₂)) with
      | .inl i, .inl i' => E₁.eps i i'
      | .inl i, .inr j => E₁.accept i && E₂.start j
      | .inr _, .inl _ => false
      | .inr j, .inr j' => E₂.eps j j' := rfl

/-- Symbol-transition indicator of `finEpsConcat E₁ E₂`. -/
theorem finEpsConcat_step {α : Type*} (E₁ E₂ : FinEpsNFA α)
    (q : Fin (finEpsConcat E₁ E₂).stateCount) (a : α)
    (q' : Fin (finEpsConcat E₁ E₂).stateCount) :
    (finEpsConcat E₁ E₂).step q a q' =
      match (finSumEquiv E₁.stateCount E₂.stateCount).symm
            (q.cast (finEpsConcat_stateCount E₁ E₂)),
          (finSumEquiv E₁.stateCount E₂.stateCount).symm
            (q'.cast (finEpsConcat_stateCount E₁ E₂)) with
      | .inl i, .inl i' => E₁.step i a i'
      | .inr j, .inr j' => E₂.step j a j'
      | _, _ => false := rfl

/-- Computable Thompson Kleene star of a `FinEpsNFA`, matching `Cslib`'s `εNA.FinAcc.star`. -/
@[expose] def finEpsStar {α : Type*} (E : FinEpsNFA α) : FinEpsNFA α where
  stateCount := E.stateCount + 1
  start q := match (unitSumEquiv E.stateCount).symm q with
    | .inl () => true
    | .inr _ => false
  accept q := match (unitSumEquiv E.stateCount).symm q with
    | .inl () => true
    | .inr _ => false
  eps q q' :=
    match (unitSumEquiv E.stateCount).symm q, (unitSumEquiv E.stateCount).symm q' with
    | .inl (), .inr i => E.start i
    | .inr i, .inl () => E.accept i
    | .inr i, .inr i' => E.eps i i'
    | .inl (), .inl () => false
  step q a q' :=
    match (unitSumEquiv E.stateCount).symm q, (unitSumEquiv E.stateCount).symm q' with
    | .inr i, .inr i' => E.step i a i'
    | _, _ => false

/-- State count of `finEpsStar E`. -/
@[simp] theorem finEpsStar_stateCount {α : Type*} (E : FinEpsNFA α) :
    (finEpsStar E).stateCount = E.stateCount + 1 := rfl

/-- Start indicator of `finEpsStar E`. -/
theorem finEpsStar_start {α : Type*} (E : FinEpsNFA α) (q : Fin (finEpsStar E).stateCount) :
    (finEpsStar E).start q =
      match (unitSumEquiv E.stateCount).symm (q.cast (finEpsStar_stateCount E)) with
      | .inl () => true
      | .inr _ => false := rfl

/-- Accept indicator of `finEpsStar E`. -/
theorem finEpsStar_accept {α : Type*} (E : FinEpsNFA α) (q : Fin (finEpsStar E).stateCount) :
    (finEpsStar E).accept q =
      match (unitSumEquiv E.stateCount).symm (q.cast (finEpsStar_stateCount E)) with
      | .inl () => true
      | .inr _ => false := rfl

/-- ε-transition indicator of `finEpsStar E`. -/
theorem finEpsStar_eps {α : Type*} (E : FinEpsNFA α) (q q' : Fin (finEpsStar E).stateCount) :
    (finEpsStar E).eps q q' =
      match (unitSumEquiv E.stateCount).symm (q.cast (finEpsStar_stateCount E)),
          (unitSumEquiv E.stateCount).symm (q'.cast (finEpsStar_stateCount E)) with
      | .inl (), .inr i => E.start i
      | .inr i, .inl () => E.accept i
      | .inr i, .inr i' => E.eps i i'
      | .inl (), .inl () => false := rfl

/-- Symbol-transition indicator of `finEpsStar E`. -/
theorem finEpsStar_step {α : Type*} (E : FinEpsNFA α) (q : Fin (finEpsStar E).stateCount) (a : α)
    (q' : Fin (finEpsStar E).stateCount) :
    (finEpsStar E).step q a q' =
      match (unitSumEquiv E.stateCount).symm (q.cast (finEpsStar_stateCount E)),
          (unitSumEquiv E.stateCount).symm (q'.cast (finEpsStar_stateCount E)) with
      | .inr i, .inr i' => E.step i a i'
      | _, _ => false := rfl

/-- Computable Thompson ε-NFA for a regular expression `r` (`main.tex:231–233`). -/
@[expose] def reToFinEpsNFA {α : Type*} [DecidableEq α] : RegularExpression α → FinEpsNFA α
  | .zero =>
    { stateCount := 1, start := fun _ => true, accept := fun _ => false,
      eps := fun _ _ => false, step := fun _ _ _ => false }
  | .epsilon =>
    { stateCount := 1, start := fun _ => true, accept := fun _ => true,
      eps := fun _ _ => false, step := fun _ _ _ => false }
  | .char a =>
    { stateCount := 2, start := fun q => q.val == 0, accept := fun q => q.val == 1,
      eps := fun _ _ => false,
      step := fun q b q' => (q.val == 0) && decide (b = a) && (q'.val == 1) }
  | .plus P Q => finEpsUnion (reToFinEpsNFA P) (reToFinEpsNFA Q)
  | .comp P Q => finEpsConcat (reToFinEpsNFA P) (reToFinEpsNFA Q)
  | .star P => finEpsStar (reToFinEpsNFA P)

/-- State count of `reToFinEpsNFA r` equals `reStateCount r`. -/
@[simp] theorem reToFinEpsNFA_stateCount {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    (reToFinEpsNFA r).stateCount = reStateCount r := by
  induction r with
  | zero => rfl
  | epsilon => rfl
  | char _ => rfl
  | plus P Q ihP ihQ => simp only [reToFinEpsNFA, finEpsUnion, reStateCount, ihP, ihQ]
  | comp P Q ihP ihQ => simp only [reToFinEpsNFA, finEpsConcat, reStateCount, ihP, ihQ]
  | star P ih => simp only [reToFinEpsNFA, finEpsStar, reStateCount, ih]

/-- Bijection between two `εNA.FinAcc` preserving start, accept, and transitions yields the same
language. -/
private theorem εNA_language_eq_of_equiv {S₁ S₂ α : Type*}
    {A₁ : εNA.FinAcc S₁ α} {A₂ : εNA.FinAcc S₂ α}
    (e : S₁ ≃ S₂)
    (hstart : ∀ s, s ∈ A₁.start ↔ e s ∈ A₂.start)
    (hacc : ∀ s, s ∈ A₁.accept ↔ e s ∈ A₂.accept)
    (htr : ∀ s μ s', A₁.Tr s μ s' ↔ A₂.Tr (e s) μ (e s')) :
    language A₁ = language A₂ := by
  have hmTr : ∀ {s t μs}, A₁.MTr s μs t ↔ A₂.MTr (e s) μs (e t) := by
    intro s t μs
    constructor
    · intro h
      induction h with
      | refl => exact .refl
      | stepL hstep _ ih => exact .stepL ((htr _ _ _).mp hstep) ih
    · intro h
      generalize ha : e s = a at h
      generalize hb : e t = b at h
      induction h generalizing s t with
      | refl =>
        have hst : s = t := e.injective (ha.trans hb.symm)
        subst hst
        exact .refl
      | @stepL x μ y μs z hxy _ ih =>
        subst ha
        have htr' : A₁.Tr s μ (e.symm y) := (htr s μ (e.symm y)).mpr (by simpa using hxy)
        exact .stepL htr' (ih (e.apply_symm_apply y) hb)
  ext w
  rw [εNA.FinAcc.mem_language_iff, εNA.FinAcc.mem_language_iff]
  constructor
  · rintro ⟨s, hs, t, ht, μs, rfl, hrun⟩
    exact ⟨e s, (hstart s).mp hs, e t, (hacc t).mp ht, μs, rfl, hmTr.mp hrun⟩
  · rintro ⟨s, hs, t, ht, μs, rfl, hrun⟩
    refine ⟨e.symm s, (hstart _).mpr (by simpa using hs), e.symm t,
      (hacc _).mpr (by simpa using ht), μs, rfl, hmTr.mpr (by simpa using hrun)⟩

private theorem language_finEpsUnion {α : Type*} (E₁ E₂ : FinEpsNFA α) :
    language (finEpsUnion E₁ E₂).toCslib = language E₁.toCslib + language E₂.toCslib := by
  rw [← εNA.FinAcc.language_union E₁.toCslib E₂.toCslib]
  symm
  let e := unionEquiv E₁.stateCount E₂.stateCount
  refine εNA_language_eq_of_equiv e ?_ ?_ ?_
  · intro s
    change s ∈ (εNA.FinAcc.union E₁.toCslib E₂.toCslib).start ↔
      (finEpsUnion E₁ E₂).start (e s) = true
    simp only [finEpsUnion, e, Equiv.symm_apply_apply]
    rcases s with (_ | _) | (i | j) <;>
      simp [εNA.FinAcc.union, εNA.FinAcc.toSingleStartAccept]
  · intro s
    change s ∈ (εNA.FinAcc.union E₁.toCslib E₂.toCslib).accept ↔
      (finEpsUnion E₁ E₂).accept (e s) = true
    simp only [finEpsUnion, e, Equiv.symm_apply_apply]
    rcases s with (_ | _) | (i | j) <;>
      simp [εNA.FinAcc.union, εNA.FinAcc.toSingleStartAccept]
  · intro s μ s'
    cases μ with
    | none =>
      change (εNA.FinAcc.union E₁.toCslib E₂.toCslib).Tr s none s' ↔
        (finEpsUnion E₁ E₂).eps (e s) (e s') = true
      simp only [finEpsUnion, e, Equiv.symm_apply_apply]
      rcases s with (_ | _) | (i | j) <;> rcases s' with (_ | _) | (i' | j') <;>
        simp [εNA.FinAcc.union, εNA.FinAcc.sum, εNA.FinAcc.toSingleStartAccept, LTS.unionSum,
          LTS.unionSubtype, LTS.inl, LTS.inr]
    | some a =>
      change (εNA.FinAcc.union E₁.toCslib E₂.toCslib).Tr s (some a) s' ↔
        (finEpsUnion E₁ E₂).step (e s) a (e s') = true
      simp only [finEpsUnion, e, Equiv.symm_apply_apply]
      rcases s with (_ | _) | (i | j) <;> rcases s' with (_ | _) | (i' | j') <;>
        simp [εNA.FinAcc.union, εNA.FinAcc.sum, εNA.FinAcc.toSingleStartAccept, LTS.unionSum,
          LTS.unionSubtype, LTS.inl, LTS.inr]

private theorem language_finEpsConcat {α : Type*} (E₁ E₂ : FinEpsNFA α) :
    language (finEpsConcat E₁ E₂).toCslib = language E₁.toCslib * language E₂.toCslib := by
  rw [← εNA.FinAcc.language_concat E₁.toCslib E₂.toCslib]
  symm
  let e := finSumEquiv E₁.stateCount E₂.stateCount
  refine εNA_language_eq_of_equiv e ?_ ?_ ?_
  · intro s
    change s ∈ (εNA.FinAcc.concat E₁.toCslib E₂.toCslib).start ↔
      (finEpsConcat E₁ E₂).start (e s) = true
    simp only [finEpsConcat, e, Equiv.symm_apply_apply]
    rcases s with i | j <;> simp [εNA.FinAcc.concat]
  · intro s
    change s ∈ (εNA.FinAcc.concat E₁.toCslib E₂.toCslib).accept ↔
      (finEpsConcat E₁ E₂).accept (e s) = true
    simp only [finEpsConcat, e, Equiv.symm_apply_apply]
    rcases s with i | j <;> simp [εNA.FinAcc.concat]
  · intro s μ s'
    cases μ with
    | none =>
      change (εNA.FinAcc.concat E₁.toCslib E₂.toCslib).Tr s none s' ↔
        (finEpsConcat E₁ E₂).eps (e s) (e s') = true
      simp only [finEpsConcat, e, Equiv.symm_apply_apply]
      rcases s with i | j <;> rcases s' with i' | j'
      · exact ⟨fun h => by cases h; assumption, fun h => .left h⟩
      · simp only [Bool.and_eq_true]
        exact ⟨fun h => by cases h; exact ⟨‹_›, ‹_›⟩, fun ⟨h₁, h₂⟩ => .bridge h₁ h₂⟩
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · exact ⟨fun h => by cases h; assumption, fun h => .right h⟩
    | some a =>
      change (εNA.FinAcc.concat E₁.toCslib E₂.toCslib).Tr s (some a) s' ↔
        (finEpsConcat E₁ E₂).step (e s) a (e s') = true
      simp only [finEpsConcat, e, Equiv.symm_apply_apply]
      rcases s with i | j <;> rcases s' with i' | j'
      · exact ⟨fun h => by cases h; assumption, fun h => .left h⟩
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · exact ⟨fun h => by cases h; assumption, fun h => .right h⟩

private theorem language_finEpsStar {α : Type*} (E : FinEpsNFA α) :
    language (finEpsStar E).toCslib = (language E.toCslib)∗ := by
  rw [← εNA.FinAcc.language_star E.toCslib]
  symm
  let e := unitSumEquiv E.stateCount
  refine εNA_language_eq_of_equiv e ?_ ?_ ?_
  · intro s
    change s ∈ (εNA.FinAcc.star E.toCslib).start ↔ (finEpsStar E).start (e s) = true
    simp only [finEpsStar, e, Equiv.symm_apply_apply]
    rcases s with ⟨⟩ | i <;> simp [εNA.FinAcc.star]
  · intro s
    change s ∈ (εNA.FinAcc.star E.toCslib).accept ↔ (finEpsStar E).accept (e s) = true
    simp only [finEpsStar, e, Equiv.symm_apply_apply]
    rcases s with ⟨⟩ | i <;> simp [εNA.FinAcc.star]
  · intro s μ s'
    cases μ with
    | none =>
      change (εNA.FinAcc.star E.toCslib).Tr s none s' ↔ (finEpsStar E).eps (e s) (e s') = true
      simp only [finEpsStar, e, Equiv.symm_apply_apply]
      rcases s with ⟨⟩ | i <;> rcases s' with ⟨⟩ | i'
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · exact ⟨fun h => by cases h; assumption, fun h => .enter h⟩
      · exact ⟨fun h => by cases h; assumption, fun h => .exit h⟩
      · exact ⟨fun h => by cases h; assumption, fun h => .inner h⟩
    | some a =>
      change (εNA.FinAcc.star E.toCslib).Tr s (some a) s' ↔
        (finEpsStar E).step (e s) a (e s') = true
      simp only [finEpsStar, e, Equiv.symm_apply_apply]
      rcases s with ⟨⟩ | i <;> rcases s' with ⟨⟩ | i'
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · simp only [Bool.false_eq_true, iff_false]; intro h; cases h
      · exact ⟨fun h => by cases h; assumption, fun h => .inner h⟩

/-- `reToFinEpsNFA r` accepts the exact language `r.matches'`. -/
theorem language_reToFinEpsNFA {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    language (reToFinEpsNFA r).toCslib = r.matches' := by
  induction r with
  | zero =>
    rw [RegularExpression.zero_def, RegularExpression.matches'_zero,
      ← εNA.FinAcc.language_zero (Symbol := α)]
    symm
    let e : Unit ≃ Fin 1 :=
      { toFun := fun _ => 0, invFun := fun _ => (), left_inv := fun _ => rfl,
        right_inv := fun i => Fin.ext (by omega) }
    exact εNA_language_eq_of_equiv e
      (fun _ => by
        change _ ↔ (reToFinEpsNFA (.zero : RegularExpression α)).start (e _) = true
        simp [εNA.FinAcc.zero, reToFinEpsNFA])
      (fun _ => by
        change _ ↔ (reToFinEpsNFA (.zero : RegularExpression α)).accept (e _) = true
        simp [εNA.FinAcc.zero, reToFinEpsNFA])
      (fun _ μ _ => by
        cases μ <;>
          simp [εNA.FinAcc.zero, reToFinEpsNFA, FinEpsNFA.toCslib_tr_none,
            FinEpsNFA.toCslib_tr_some])
  | epsilon =>
    rw [RegularExpression.one_def, RegularExpression.matches'_epsilon,
      ← εNA.FinAcc.language_epsilon (Symbol := α)]
    symm
    let e : Unit ≃ Fin 1 :=
      { toFun := fun _ => 0, invFun := fun _ => (), left_inv := fun _ => rfl,
        right_inv := fun i => Fin.ext (by omega) }
    exact εNA_language_eq_of_equiv e
      (fun _ => by
        change _ ↔ (reToFinEpsNFA (.epsilon : RegularExpression α)).start (e _) = true
        simp [εNA.FinAcc.epsilon, reToFinEpsNFA])
      (fun _ => by
        change _ ↔ (reToFinEpsNFA (.epsilon : RegularExpression α)).accept (e _) = true
        simp [εNA.FinAcc.epsilon, reToFinEpsNFA])
      (fun _ μ _ => by
        cases μ <;>
          simp [εNA.FinAcc.epsilon, reToFinEpsNFA, FinEpsNFA.toCslib_tr_none,
            FinEpsNFA.toCslib_tr_some])
  | char a =>
    rw [RegularExpression.matches'_char, ← εNA.FinAcc.language_char a]
    symm
    let e : Bool ≃ Fin 2 :=
      { toFun := fun b => if b then 1 else 0
        invFun := fun i => i.val == 1
        left_inv := fun b => by cases b <;> rfl
        right_inv := fun i => by fin_cases i <;> rfl }
    refine εNA_language_eq_of_equiv e ?_ ?_ ?_
    · intro b
      change b ∈ (εNA.FinAcc.char a).start ↔ (reToFinEpsNFA (.char a)).start (e b) = true
      cases b <;> simp [e, εNA.FinAcc.char, reToFinEpsNFA]
    · intro b
      change b ∈ (εNA.FinAcc.char a).accept ↔ (reToFinEpsNFA (.char a)).accept (e b) = true
      cases b <;> simp [e, εNA.FinAcc.char, reToFinEpsNFA]
    · intro b μ b'
      cases μ with
      | none =>
        change (εNA.FinAcc.char a).Tr b none b' ↔
          (reToFinEpsNFA (.char a)).eps (e b) (e b') = true
        cases b <;> cases b' <;> simp [εNA.FinAcc.char, reToFinEpsNFA]
      | some c =>
        change (εNA.FinAcc.char a).Tr b (some c) b' ↔
          (reToFinEpsNFA (.char a)).step (e b) c (e b') = true
        cases b <;> cases b' <;> simp [e, εNA.FinAcc.char, reToFinEpsNFA]
  | plus P Q ihP ihQ =>
    rw [reToFinEpsNFA, language_finEpsUnion, ihP, ihQ, RegularExpression.plus_def,
      RegularExpression.matches'_add]
  | comp P Q ihP ihQ =>
    rw [reToFinEpsNFA, language_finEpsConcat, ihP, ihQ, RegularExpression.comp_def,
      RegularExpression.matches'_mul]
  | star P ih =>
    rw [reToFinEpsNFA, language_finEpsStar, ih]
    rfl

/-- Full `Re-to-NFA` conversion: Thompson construction followed by $O(n^3)$ ε-elimination
(`main.tex:231–234, 274`). -/
@[expose] def reToFinNFA {α : Type*} [DecidableEq α] (r : RegularExpression α) : FinNFA α :=
  elimEps (reToFinEpsNFA r)

/-- Decomposition of `reToFinNFA` as `elimEps (reToFinEpsNFA r)`. -/
theorem reToFinNFA_eq_elimEps {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    reToFinNFA r = elimEps (reToFinEpsNFA r) := rfl

/-- Start indicator of `reToFinEpsNFA .zero`. -/
theorem reToFinEpsNFA_zero_start {α : Type*} [DecidableEq α]
    (q : Fin (reToFinEpsNFA (.zero : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.zero : RegularExpression α)).start q = true := rfl
/-- Accept indicator of `reToFinEpsNFA .zero`. -/
theorem reToFinEpsNFA_zero_accept {α : Type*} [DecidableEq α]
    (q : Fin (reToFinEpsNFA (.zero : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.zero : RegularExpression α)).accept q = false := rfl
/-- ε-transition indicator of `reToFinEpsNFA .zero`. -/
theorem reToFinEpsNFA_zero_eps {α : Type*} [DecidableEq α]
    (q q' : Fin (reToFinEpsNFA (.zero : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.zero : RegularExpression α)).eps q q' = false := rfl
/-- Symbol-transition indicator of `reToFinEpsNFA .zero`. -/
theorem reToFinEpsNFA_zero_step {α : Type*} [DecidableEq α]
    (q : Fin (reToFinEpsNFA (.zero : RegularExpression α)).stateCount) (a : α)
    (q' : Fin (reToFinEpsNFA (.zero : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.zero : RegularExpression α)).step q a q' = false := rfl

/-- Start indicator of `reToFinEpsNFA .epsilon`. -/
theorem reToFinEpsNFA_epsilon_start {α : Type*} [DecidableEq α]
    (q : Fin (reToFinEpsNFA (.epsilon : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.epsilon : RegularExpression α)).start q = true := rfl
/-- Accept indicator of `reToFinEpsNFA .epsilon`. -/
theorem reToFinEpsNFA_epsilon_accept {α : Type*} [DecidableEq α]
    (q : Fin (reToFinEpsNFA (.epsilon : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.epsilon : RegularExpression α)).accept q = true := rfl
/-- ε-transition indicator of `reToFinEpsNFA .epsilon`. -/
theorem reToFinEpsNFA_epsilon_eps {α : Type*} [DecidableEq α]
    (q q' : Fin (reToFinEpsNFA (.epsilon : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.epsilon : RegularExpression α)).eps q q' = false := rfl
/-- Symbol-transition indicator of `reToFinEpsNFA .epsilon`. -/
theorem reToFinEpsNFA_epsilon_step {α : Type*} [DecidableEq α]
    (q : Fin (reToFinEpsNFA (.epsilon : RegularExpression α)).stateCount) (a : α)
    (q' : Fin (reToFinEpsNFA (.epsilon : RegularExpression α)).stateCount) :
    (reToFinEpsNFA (.epsilon : RegularExpression α)).step q a q' = false := rfl

/-- Start indicator of `reToFinEpsNFA (.char a)`. -/
theorem reToFinEpsNFA_char_start {α : Type*} [DecidableEq α] (a : α)
    (q : Fin (reToFinEpsNFA (.char a)).stateCount) :
    (reToFinEpsNFA (.char a)).start q = (q.val == 0) := rfl
/-- Accept indicator of `reToFinEpsNFA (.char a)`. -/
theorem reToFinEpsNFA_char_accept {α : Type*} [DecidableEq α] (a : α)
    (q : Fin (reToFinEpsNFA (.char a)).stateCount) :
    (reToFinEpsNFA (.char a)).accept q = (q.val == 1) := rfl
/-- ε-transition indicator of `reToFinEpsNFA (.char a)`. -/
theorem reToFinEpsNFA_char_eps {α : Type*} [DecidableEq α] (a : α)
    (q q' : Fin (reToFinEpsNFA (.char a)).stateCount) :
    (reToFinEpsNFA (.char a)).eps q q' = false := rfl
/-- Symbol-transition indicator of `reToFinEpsNFA (.char a)`. -/
theorem reToFinEpsNFA_char_step {α : Type*} [DecidableEq α] (a : α)
    (q : Fin (reToFinEpsNFA (.char a)).stateCount) (b : α)
    (q' : Fin (reToFinEpsNFA (.char a)).stateCount) :
    (reToFinEpsNFA (.char a)).step q b q' =
      (q.val == 0 && decide (b = a) && q'.val == 1) := rfl

/-- `reToFinEpsNFA` on `.plus P Q`. -/
theorem reToFinEpsNFA_plus {α : Type*} [DecidableEq α] (P Q : RegularExpression α) :
    reToFinEpsNFA (.plus P Q) = finEpsUnion (reToFinEpsNFA P) (reToFinEpsNFA Q) := rfl
/-- `reToFinEpsNFA` on `.comp P Q`. -/
theorem reToFinEpsNFA_comp {α : Type*} [DecidableEq α] (P Q : RegularExpression α) :
    reToFinEpsNFA (.comp P Q) = finEpsConcat (reToFinEpsNFA P) (reToFinEpsNFA Q) := rfl
/-- `reToFinEpsNFA` on `.star P`. -/
theorem reToFinEpsNFA_star {α : Type*} [DecidableEq α] (P : RegularExpression α) :
    reToFinEpsNFA (.star P) = finEpsStar (reToFinEpsNFA P) := rfl

/-- The NFA produced by `reToFinNFA r` has at most `2 * regexSize r` states. -/
theorem reToFinNFA_stateCount_le {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    (reToFinNFA r).stateCount ≤ 2 * regexSize r := by
  change (reToFinEpsNFA r).stateCount ≤ 2 * regexSize r
  rw [reToFinEpsNFA_stateCount]
  exact reStateCount_le r

/-- `reToFinNFA r` accepts the exact language of regular expression `r`. -/
theorem language_reToFinNFA {α : Type*} [DecidableEq α] (r : RegularExpression α) :
    (reToFinNFA r).language = r.matches' := by
  rw [reToFinNFA, elimEps_language, language_reToFinEpsNFA]

end Papers.arxiv_1708_09073
