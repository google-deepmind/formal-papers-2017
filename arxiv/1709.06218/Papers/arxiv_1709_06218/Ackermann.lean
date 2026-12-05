module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Naomi H. Nickerson,
   "Almost-linear time decoding algorithm for topological codes", arXiv:1709.06218,
   https://arxiv.org/abs/1709.06218, DOI: https://doi.org/10.22331/q-2021-12-02-595. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Nat.InverseAckermann
public import CslibFrontier.Foundations.Data.Nat.LogStar
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Tactic.NormNum

/-!
# Tarjan's Ackermann Function and Inverse Ackermann Bounds

This module formalizes Appendix A ("Ackermann's function", `main.tex:817-863`) of
Nicolas Delfosse and Naomi H. Nickerson, *"Almost-linear time decoding algorithm for topological
codes"* (`arXiv:1709.06218`), and bridges the paper's inverse Ackermann function `tarjanAlpha` to
`CslibFrontier`'s `Nat.inverseAckermann` used in Tarjan's union-find step bound.

## Main definitions

* `Papers.arxiv_1709_06218.tarjanAckermann`: Tarjan's two-parameter Ackermann function `A(i, j)`
  with `A(0, j) = 2j`, `A(i, 0) = 0`, `A(i, 1) = 2`, and `A(i, j) = A(i - 1, A(i, j - 1))`.
* `Papers.arxiv_1709_06218.tarjanAlpha`: the inverse Ackermann function
  `α(n) = min { i | A(i, 4) ≥ ⌈log₂ n⌉ }`.

## Main results

* `tarjanAckermann_one_left`: `A(1, j) = 2 ^ j` for all `j ≥ 1`.
* `tarjanAckermann_two_left`: `A(2, j) = Nat.twoTower j` (a power tower of `j` twos) for `j ≥ 1`.
* `tarjanAckermann_one_four`, `tarjanAckermann_two_four`, `tarjanAckermann_three_two`,
  `tarjanAckermann_three_three`, `tarjanAckermann_three_four`: exact concrete values from
  Appendix A (`A(1, 4) = 16`, `A(2, 4) = 65536`, `A(3, 2) = 4`, `A(3, 4) = twoTower 65536`).
* `tarjanAlpha_le_iff`, `tarjanAlpha_le_iff_realLogb`: exact characterization of `tarjanAlpha`.
* `tarjanAlpha_le_two_of_le`, `tarjanAlpha_le_three_of_le`: practical bounds showing `α(n) ≤ 2`
  for `n ≤ 2 ^ 65536` (covering `10 ^ 80`, the number of atoms in the observable universe) and
  `α(n) ≤ 3` for all `n ≤ 2 ^ (twoTower 65536)`.
* `inverseAckermann_le_tarjanAlpha_add_three`: bridge relating `CslibFrontier`'s
  `Nat.inverseAckermann n` to `tarjanAlpha n`.
-/

public section

namespace Papers.arxiv_1709_06218

/-! ### Tarjan's Ackermann Function `A(i, j)` (Appendix A) -/

/-- Tarjan's two-parameter Ackermann function `A(i, j)` as defined in Appendix A of
`arXiv:1709.06218` (`main.tex:825-830`), written structurally via `Function.iterate`:
* `A(0, j) = 2 * j`,
* `A(i, 0) = 0`,
* `A(i, 1) = 2`,
* `A(i, j) = A(i - 1, A(i, j - 1))` for `i ≥ 1, j ≥ 2`. -/
@[expose] def tarjanAckermann : ℕ → ℕ → ℕ
  | 0, j => 2 * j
  | _ + 1, 0 => 0
  | i + 1, j + 1 => (tarjanAckermann i)^[j] 2

/-- Base row `A(0, j) = 2 * j`. -/
@[simp] theorem tarjanAckermann_zero_left (j : ℕ) : tarjanAckermann 0 j = 2 * j := rfl

/-- Base column `A(i, 0) = 0`. -/
@[simp] theorem tarjanAckermann_zero_right (i : ℕ) : tarjanAckermann i 0 = 0 := by
  cases i <;> rfl

/-- Base column `A(i, 1) = 2`. -/
@[simp] theorem tarjanAckermann_one_right (i : ℕ) : tarjanAckermann i 1 = 2 := by
  cases i <;> rfl

/-- Iterated form of row `i + 1`: `A(i + 1, j + 1) = (A i)^[j] 2`. -/
theorem tarjanAckermann_succ_eq_iterate (i j : ℕ) :
    tarjanAckermann (i + 1) (j + 1) = (tarjanAckermann i)^[j] 2 :=
  rfl

/-- Recursive equation `A(i + 1, j + 2) = A(i, A(i + 1, j + 1))` (`main.tex:829`). -/
theorem tarjanAckermann_succ_succ (i j : ℕ) :
    tarjanAckermann (i + 1) (j + 2) = tarjanAckermann i (tarjanAckermann (i + 1) (j + 1)) := by
  simp only [tarjanAckermann_succ_eq_iterate, Function.iterate_succ_apply']

/-- Row `1` closed form (`main.tex:833`): `A(1, j) = 2 ^ j` for all `j ≥ 1`. -/
theorem tarjanAckermann_one_left {j : ℕ} (hj : 1 ≤ j) : tarjanAckermann 1 j = 2 ^ j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 1 = k + 2 from rfl, tarjanAckermann_succ_succ,
      tarjanAckermann_zero_left, ih (Nat.le_add_left 1 k), show k + 2 = (k + 1) + 1 from rfl,
      ← Nat.pow_succ']

/-- Row `2` concrete value `A(2, 1) = 2` (`main.tex:835`). -/
theorem tarjanAckermann_two_one : tarjanAckermann 2 1 = 2 := rfl

/-- Row `2` concrete value `A(2, 2) = 4` (`main.tex:835`). -/
theorem tarjanAckermann_two_two : tarjanAckermann 2 2 = 4 := by decide

/-- Row `2` closed form (`main.tex:837`): `A(2, j) = Nat.twoTower j` (a power tower of `j` twos)
for all `j ≥ 1`. -/
theorem tarjanAckermann_two_left {j : ℕ} (hj : 1 ≤ j) :
    tarjanAckermann 2 j = Nat.twoTower j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero => decide
  | succ k ih =>
    have hge : 1 ≤ tarjanAckermann 2 (k + 1) := by
      rw [ih (Nat.le_add_left 1 k)]
      exact Nat.twoTower_pos (k + 1)
    rw [show k + 1 + 1 = k + 2 from rfl, tarjanAckermann_succ_succ,
      tarjanAckermann_one_left hge, ih (Nat.le_add_left 1 k), ← Nat.twoTower_succ]

/-- Concrete value `A(0, 4) = 8`. -/
theorem tarjanAckermann_zero_four : tarjanAckermann 0 4 = 8 := rfl

/-- Concrete value `A(1, 4) = 2 ^ 4 = 16` (`main.tex:850`). -/
theorem tarjanAckermann_one_four : tarjanAckermann 1 4 = 16 := by decide

/-- Concrete value `A(2, 4) = 2 ^ 16 = 65536` (`main.tex:854`). -/
theorem tarjanAckermann_two_four : tarjanAckermann 2 4 = 65536 := by
  rw [tarjanAckermann_two_left (by decide)]
  decide

/-- Concrete value `A(3, 2) = 4` (`main.tex:857`). -/
theorem tarjanAckermann_three_two : tarjanAckermann 3 2 = 4 := by decide

/-- Concrete value `A(3, 3) = A(2, 4) = 65536` (`main.tex:856`). -/
theorem tarjanAckermann_three_three : tarjanAckermann 3 3 = 65536 := by
  rw [tarjanAckermann_succ_succ, tarjanAckermann_three_two, tarjanAckermann_two_four]

/-- Concrete value `A(3, 4) = A(2, 65536) = Nat.twoTower 65536`, a power tower of `65536` twos
(`main.tex:856-859`). -/
theorem tarjanAckermann_three_four : tarjanAckermann 3 4 = Nat.twoTower 65536 := by
  rw [tarjanAckermann_succ_succ, tarjanAckermann_three_three,
    tarjanAckermann_two_left (by decide)]

/-! ### Monotonicity and Growth of `tarjanAckermann` -/

/-- For every `i` and `j ≥ 1`, `j < A(i, j)`. -/
theorem lt_tarjanAckermann : ∀ (i : ℕ) {j : ℕ}, 1 ≤ j → j < tarjanAckermann i j
  | 0, j, hj => by rw [tarjanAckermann_zero_left]; omega
  | i + 1, 0, hj => by omega
  | i + 1, 1, _ => by rw [tarjanAckermann_one_right]; omega
  | i + 1, j + 2, _ => by
    rw [tarjanAckermann_succ_succ]
    have h1 : j + 1 < tarjanAckermann (i + 1) (j + 1) :=
      lt_tarjanAckermann (i + 1) (Nat.succ_pos j)
    have h2 : tarjanAckermann (i + 1) (j + 1) <
        tarjanAckermann i (tarjanAckermann (i + 1) (j + 1)) :=
      lt_tarjanAckermann i (by omega)
    omega

/-- For fixed `i`, `j ↦ A(i, j)` is strictly increasing. -/
theorem tarjanAckermann_strictMono_right : ∀ i : ℕ, StrictMono (tarjanAckermann i)
  | 0 => fun _ _ h => by simp only [tarjanAckermann_zero_left]; omega
  | i + 1 => strictMono_nat_of_lt_succ fun j => by
    rcases j with _ | j
    · simp
    · change tarjanAckermann (i + 1) (j + 1) < tarjanAckermann (i + 1) (j + 2)
      rw [tarjanAckermann_succ_succ]
      have h1 : j + 1 < tarjanAckermann (i + 1) (j + 1) :=
        lt_tarjanAckermann (i + 1) (Nat.succ_pos j)
      exact lt_tarjanAckermann i (by omega)

/-- For fixed `i`, `j ↦ A(i, j)` is monotone. -/
theorem tarjanAckermann_monotone_right (i : ℕ) : Monotone (tarjanAckermann i) :=
  (tarjanAckermann_strictMono_right i).monotone

/-- For all `i` and `j`, `A(i, j) ≤ A(i + 1, j)`. -/
theorem tarjanAckermann_le_succ_left (i : ℕ) :
    ∀ j : ℕ, tarjanAckermann i j ≤ tarjanAckermann (i + 1) j
  | 0 => by simp
  | 1 => by simp
  | j + 2 => by
    rw [tarjanAckermann_succ_succ]
    have h1 : j + 1 < tarjanAckermann (i + 1) (j + 1) :=
      lt_tarjanAckermann (i + 1) (Nat.succ_pos j)
    exact tarjanAckermann_monotone_right i (Nat.succ_le_of_lt h1)

/-- For fixed `j`, `i ↦ A(i, j)` is monotone. -/
theorem tarjanAckermann_monotone_left (j : ℕ) : Monotone (fun i => tarjanAckermann i j) :=
  monotone_nat_of_le_succ fun i => tarjanAckermann_le_succ_left i j

/-- For every `i`, `4 ≤ A(i, 2)`. -/
private theorem four_le_tarjanAckermann_two (i : ℕ) : 4 ≤ tarjanAckermann i 2 :=
  tarjanAckermann_monotone_left 2 (Nat.zero_le i)

/-- For every `i` and `m`, `m + 4 ≤ A(i, m + 2)`. -/
private theorem add_four_le_tarjanAckermann_add_two (i m : ℕ) :
    m + 4 ≤ tarjanAckermann i (m + 2) := by
  induction m with
  | zero => exact four_le_tarjanAckermann_two i
  | succ m ih =>
    have hlt : tarjanAckermann i (m + 2) < tarjanAckermann i (m + 3) :=
      tarjanAckermann_strictMono_right i (Nat.lt_succ_self (m + 2))
    rw [show m + 1 + 2 = m + 3 from by omega]
    omega

/-- For `j ≥ 3`, advancing the level strictly increases `A(i, j)`. -/
theorem tarjanAckermann_lt_succ_left (i : ℕ) {j : ℕ} (hj : 3 ≤ j) :
    tarjanAckermann i j < tarjanAckermann (i + 1) j := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  rw [show k + 3 = (k + 1) + 2 from by omega, tarjanAckermann_succ_succ]
  have hlt : k + 3 < tarjanAckermann (i + 1) (k + 2) := by
    have h4 := add_four_le_tarjanAckermann_add_two (i + 1) k
    omega
  exact tarjanAckermann_strictMono_right i hlt

/-- At `j = 4`, `i + 8 ≤ A(i, 4)` for all `i`. -/
theorem add_eight_le_tarjanAckermann_four : ∀ i : ℕ, i + 8 ≤ tarjanAckermann i 4
  | 0 => by decide
  | i + 1 => by
    have h1 := add_eight_le_tarjanAckermann_four i
    have h2 := tarjanAckermann_lt_succ_left i (j := 4) (by decide)
    omega

/-! ### Inverse Ackermann Function `α(n)` (Appendix A) -/

/-- Bounded upward search computing the least `k ≥ i` with `target ≤ A(k, 4)`. -/
@[expose] def tarjanAlphaAux (target : ℕ) : ℕ → ℕ → ℕ
  | 0, i => i
  | fuel + 1, i =>
    if target ≤ tarjanAckermann i 4 then i else tarjanAlphaAux target fuel (i + 1)

/-- The inverse Ackermann function `α(n) = min { i | A(i, 4) ≥ ⌈log₂ n⌉ }` from Appendix A of
`arXiv:1709.06218` (`main.tex:845`), using `Nat.clog 2 n` so that `Nat.clog 2 n ≤ A(i, 4)` matches
the exact real inequality `Real.logb 2 n ≤ A(i, 4)` for all `n ≥ 1`. -/
@[expose] def tarjanAlpha (n : ℕ) : ℕ :=
  tarjanAlphaAux (Nat.clog 2 n) (Nat.clog 2 n) 0

private theorem tarjanAlphaAux_spec (target : ℕ) :
    ∀ (fuel i : ℕ), target ≤ tarjanAckermann (i + fuel) 4 →
      i ≤ tarjanAlphaAux target fuel i ∧
      target ≤ tarjanAckermann (tarjanAlphaAux target fuel i) 4 ∧
      ∀ m, i ≤ m → target ≤ tarjanAckermann m 4 → tarjanAlphaAux target fuel i ≤ m
  | 0, i, h => ⟨Nat.le_refl i, h, fun _ hm _ => hm⟩
  | fuel + 1, i, h => by
    rw [tarjanAlphaAux]
    split_ifs with hle
    · exact ⟨Nat.le_refl i, hle, fun _ hm _ => hm⟩
    · obtain ⟨hi1, ht, hmin⟩ :=
        tarjanAlphaAux_spec target fuel (i + 1) (Nat.add_right_comm i 1 fuel ▸ h)
      refine ⟨(Nat.le_succ i).trans hi1, ht, fun m hm htm => ?_⟩
      rcases Nat.eq_or_lt_of_le hm with rfl | him
      · exact absurd htm hle
      · exact hmin m him htm

private theorem tarjanAlpha_spec (n : ℕ) :
    Nat.clog 2 n ≤ tarjanAckermann (tarjanAlpha n) 4 ∧
    ∀ m, Nat.clog 2 n ≤ tarjanAckermann m 4 → tarjanAlpha n ≤ m := by
  have h := tarjanAlphaAux_spec (Nat.clog 2 n) (Nat.clog 2 n) 0 (by
    rw [Nat.zero_add]
    have h8 := add_eight_le_tarjanAckermann_four (Nat.clog 2 n)
    omega)
  exact ⟨h.2.1, fun m hm => h.2.2 m (Nat.zero_le m) hm⟩

/-- Defining inequality for `tarjanAlpha`: `⌈log₂ n⌉ ≤ A(α(n), 4)`. -/
theorem clog_le_tarjanAckermann_tarjanAlpha (n : ℕ) :
    Nat.clog 2 n ≤ tarjanAckermann (tarjanAlpha n) 4 :=
  (tarjanAlpha_spec n).1

/-- Exact Galois characterization of `tarjanAlpha n ≤ i`. -/
theorem tarjanAlpha_le_iff (n i : ℕ) :
    tarjanAlpha n ≤ i ↔ Nat.clog 2 n ≤ tarjanAckermann i 4 :=
  ⟨fun h => (clog_le_tarjanAckermann_tarjanAlpha n).trans (tarjanAckermann_monotone_left 4 h),
    (tarjanAlpha_spec n).2 i⟩

/-- Equivalent power-of-two characterization: `α(n) ≤ i ↔ n ≤ 2 ^ A(i, 4)`. -/
theorem tarjanAlpha_le_iff_le_two_pow (n i : ℕ) :
    tarjanAlpha n ≤ i ↔ n ≤ 2 ^ tarjanAckermann i 4 := by
  rw [tarjanAlpha_le_iff, Nat.clog_le_iff_le_pow (by decide)]

/-- Exact equivalence with the real base-2 logarithm `Real.logb 2 n ≤ A(i, 4)` for `1 ≤ n`. -/
theorem tarjanAlpha_le_iff_realLogb {n : ℕ} (hn : 1 ≤ n) (i : ℕ) :
    tarjanAlpha n ≤ i ↔ Real.logb 2 (n : ℝ) ≤ (tarjanAckermann i 4 : ℝ) := by
  rw [tarjanAlpha_le_iff_le_two_pow]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have h2_gt : (1 : ℝ) < 2 := by norm_num
  rw [Real.logb_le_iff_le_rpow h2_gt hn_pos, Real.rpow_natCast]
  exact_mod_cast Iff.rfl

/-- `tarjanAlpha` is monotone. -/
theorem tarjanAlpha_mono : Monotone tarjanAlpha := fun _ n₂ hn =>
  (tarjanAlpha_le_iff _ _).2 <|
    (Nat.clog_mono_right 2 hn).trans (clog_le_tarjanAckermann_tarjanAlpha n₂)

/-- Practical bound: for all `n ≤ 2 ^ 65536`, `tarjanAlpha n ≤ 2`. -/
theorem tarjanAlpha_le_two_of_le {n : ℕ} (hn : n ≤ 2 ^ 65536) : tarjanAlpha n ≤ 2 := by
  rw [tarjanAlpha_le_iff_le_two_pow, tarjanAckermann_two_four]
  exact hn

/-- For any number of qubits up to `10 ^ 80` (exceeding the number of atoms in the observable
universe, `main.tex:212-213`), `tarjanAlpha n ≤ 3` (in fact `≤ 2`). -/
theorem tarjanAlpha_le_three_of_le_ten_pow_eighty {n : ℕ} (hn : n ≤ 10 ^ 80) :
    tarjanAlpha n ≤ 3 := by
  have hpow : ∀ a b c : ℕ, a * b ≤ c → (2 ^ a) ^ b ≤ 2 ^ c := fun a b c h => by
    rw [← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) h
  have h10 : (10 : ℕ) ^ 80 ≤ 2 ^ 65536 :=
    (Nat.pow_le_pow_left (by decide : (10 : ℕ) ≤ 2 ^ 4) 80).trans
      (hpow 4 80 65536 (by decide))
  exact (tarjanAlpha_le_two_of_le (hn.trans h10)).trans (by decide)

/-- Practical bound from Appendix A (`main.tex:861-862`): for all `n ≤ 2 ^ (Nat.twoTower 65536)`,
`tarjanAlpha n ≤ 3`. -/
theorem tarjanAlpha_le_three_of_le {n : ℕ} (hn : n ≤ 2 ^ Nat.twoTower 65536) :
    tarjanAlpha n ≤ 3 := by
  rw [tarjanAlpha_le_iff_le_two_pow, tarjanAckermann_three_four]
  exact hn

/-! ### Bridge to `CslibFrontier`'s `Nat.inverseAckermann` -/

/-- Tarjan's `A(i, j)` is dominated by `CslibFrontier`'s `Nat.ackermann (i + 1) j` for `j ≥ 1`. -/
theorem tarjanAckermann_le_ackermann_succ :
    ∀ (i : ℕ) {j : ℕ}, 1 ≤ j → tarjanAckermann i j ≤ Nat.ackermann (i + 1) j
  | 0, j, _ => by
    rw [tarjanAckermann_zero_left, Nat.ackermann_one]
    omega
  | i + 1, 0, hj => by omega
  | i + 1, 1, _ => by
    rw [tarjanAckermann_one_right]
    have h := Nat.add_lt_ackermann (i + 1 + 1) (j := 1) (Nat.le_refl 1)
    omega
  | i + 1, j + 2, _ => by
    rw [tarjanAckermann_succ_eq_iterate, Nat.ackermann_succ]
    have hstep : ∀ m x, 1 ≤ x →
        (tarjanAckermann i)^[m] x ≤ (Nat.ackermann (i + 1))^[m] x := by
      intro m
      induction m with
      | zero => intro x _; exact Nat.le_refl x
      | succ m ihm =>
        intro x hx
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        have h1 : 1 ≤ (tarjanAckermann i)^[m] x := by
          have hmono := Function.id_le_iterate_of_id_le
            (fun y => by
              rcases Nat.eq_zero_or_pos y with rfl | hy
              · simp
              · exact Nat.le_of_lt (lt_tarjanAckermann i hy)) m x
          exact hx.trans hmono
        exact (tarjanAckermann_le_ackermann_succ i h1).trans
          (Nat.ackermann_monotone_right (i + 1) (ihm x hx))
    have hle1 : (tarjanAckermann i)^[j + 1] 2 ≤ (Nat.ackermann (i + 1))^[j + 1] 2 :=
      hstep (j + 1) 2 (by decide)
    have hle2 : (Nat.ackermann (i + 1))^[j + 1] 2 ≤ (Nat.ackermann (i + 1))^[j + 1] (j + 2) :=
      (Nat.ackermann_monotone_right (i + 1)).iterate (j + 1) (by omega)
    have hle3 : (Nat.ackermann (i + 1))^[j + 1] (j + 2) ≤
        (Nat.ackermann (i + 1))^[j + 3] (j + 2) := by
      have hadd : (Nat.ackermann (i + 1))^[j + 3] (j + 2) =
          (Nat.ackermann (i + 1))^[2] ((Nat.ackermann (i + 1))^[j + 1] (j + 2)) := by
        rw [show j + 3 = 2 + (j + 1) from by omega, Function.iterate_add_apply]
      rw [hadd]
      exact Function.id_le_iterate_of_id_le
        (fun y => Nat.le_of_lt (Nat.lt_ackermann (i + 1) y)) 2
        ((Nat.ackermann (i + 1))^[j + 1] (j + 2))
    exact hle1.trans (hle2.trans hle3)

/-- For every `n : ℕ`, `CslibFrontier`'s `Nat.inverseAckermann n` is bounded above by
`tarjanAlpha n + 3`. -/
theorem inverseAckermann_le_tarjanAlpha_add_three (n : ℕ) :
    Nat.inverseAckermann n ≤ tarjanAlpha n + 3 := by
  have hlog : Nat.log 2 n ≤ Nat.clog 2 n := Nat.log_le_clog 2 n
  have hclog := clog_le_tarjanAckermann_tarjanAlpha n
  rcases hα : tarjanAlpha n with _ | k
  · rw [hα, tarjanAckermann_zero_four] at hclog
    rw [Nat.inverseAckermann_le_iff (by decide), Nat.ackermann_three_one]
    omega
  · rw [hα] at hclog
    rw [Nat.inverseAckermann_le_iff (by omega)]
    have hdom : tarjanAckermann (k + 1) 4 ≤ Nat.ackermann (k + 2) 4 :=
      tarjanAckermann_le_ackermann_succ (k + 1) (by decide)
    have hack_ge7 : 7 ≤ Nat.ackermann (k + 2) 1 := by
      have hm : Nat.ackermann 2 1 ≤ Nat.ackermann (k + 2) 1 :=
        Nat.ackermann_monotone_left 1 (show 2 ≤ k + 2 by omega)
      have h21 : Nat.ackermann 2 1 = 7 := by decide
      omega
    have hlt5 : Nat.ackermann (k + 2) 4 + 1 < Nat.ackermann (k + 2) 7 := by
      have h5 := Nat.ackermann_strictMono_right (k + 2) (show 4 < 5 by decide)
      have h6 := Nat.ackermann_strictMono_right (k + 2) (show 5 < 6 by decide)
      have h7 := Nat.ackermann_strictMono_right (k + 2) (show 6 < 7 by decide)
      omega
    have h7_le : Nat.ackermann (k + 2) 7 ≤ Nat.ackermann (k + 3) 1 := by
      have hstep : Nat.ackermann (k + 3) 1 =
          Nat.ackermann (k + 2) (Nat.ackermann (k + 2) 1) := by
        rw [Nat.ackermann_succ, Function.iterate_succ_apply', Function.iterate_one]
      rw [hstep]
      exact Nat.ackermann_monotone_right (k + 2) hack_ge7
    have hmono : Nat.ackermann (k + 3) 1 ≤ Nat.ackermann (k + 1 + 3) 1 :=
      Nat.ackermann_monotone_left 1 (by omega)
    omega

end Papers.arxiv_1709_06218
