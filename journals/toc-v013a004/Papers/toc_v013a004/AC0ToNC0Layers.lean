module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.AC0GateDepths
public import Papers.toc_v013a004.AC0PartitionTrees
public import Papers.toc_v013a004.AC0PartitionPolyTime
public import Papers.toc_v013a004.AC0ToNC0Compile
public import Papers.toc_v013a004.Defs
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derandomized `P`-Uniform `AC0` to `NC0` Collapse for `PARITY` (Section 4.2)

Iterates the deterministic polynomial-time restriction finder and partition-tree collapse layer by
layer over a `P`-uniform `AC0` reduction from `PARITY` to any target language `(encB, B)`, fixing
one surviving variable to match the parity of the accumulated restriction so that `PARITY` is
preserved without input negations, and compiles the resulting constant-depth partition trees into
a `P`-uniform `NC0` (fan-in-at-most-2, constant-depth) reduction from `PARITY` to `(encB, B)`.

## Main definitions

* `Papers.«toc-v013a004».layerK`, `layerK1`, `layerE0`, `layerQExp`, `layerB`: non-circular
  pure-`ℕ` Ajtai–Wigderson parameter schedule for depth `d` and size exponent `c_S`.
* `Papers.«toc-v013a004».collapseLayer`, `collapseAllLayers`: `d`-layer derandomized collapse of
  an encoded unbounded fan-in circuit into `PartitionTree Bool`s.
* `Papers.«toc-v013a004».fixedParity`, `parityFinalRest`: parity-preserving final restriction from
  `M_final ≥ n + 1` surviving variables down to `n` inputs.

## Main results

* `Papers.«toc-v013a004».pUniformNC0Reducible_parity_of_pUniformAC0Reducible`: if `PARITY` is
  `P`-uniform `AC0`-reducible to `(encB, B)`, then `PARITY` is `P`-uniform `NC0`-reducible to
  `(encB, B)`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Polynomial

/-! ### Part 1: Elementary `ℕ` Inequalities and Non-Circular Parameter Schedule -/

private theorem two_mul_pow_le_succ_pow (a : ℕ) (ha : 1 ≤ a) :
    2 * a ^ a ≤ (a + 1) ^ a := by
  have hbin := add_pow a 1 a
  have hha : a ∈ Finset.range (a + 1) := Finset.mem_range.2 (by omega)
  have hha1 : a - 1 ∈ Finset.range (a + 1) := Finset.mem_range.2 (by omega)
  have hne : a - 1 ≠ a := by omega
  have hpair : ({a - 1, a} : Finset ℕ) ⊆ Finset.range (a + 1) := by
    intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> assumption
  have hle := Finset.sum_le_sum_of_subset (f := fun m => a ^ m * 1 ^ (a - m) * a.choose m) hpair
  rw [Finset.sum_pair hne] at hle
  have ht1 : a ^ (a - 1) * 1 ^ (a - (a - 1)) * a.choose (a - 1) = a ^ a := by
    have hch : a.choose (a - 1) = a := by
      rw [Nat.choose_symm (by omega), Nat.choose_one_right]
    rw [one_pow, mul_one, hch, mul_comm, ← pow_succ', Nat.sub_add_cancel ha]
  have ht2 : a ^ a * 1 ^ (a - a) * a.choose a = a ^ a := by
    rw [one_pow, mul_one, Nat.choose_self, mul_one]
  rw [ht1, ht2] at hle
  linarith

private theorem exists_pow_le_const_mul_two_pow (t : ℕ) :
    ∃ C : ℕ, 1 ≤ C ∧ ∀ s : ℕ, (s + 1) ^ t ≤ C * 2 ^ s := by
  rcases eq_or_ne t 0 with rfl | ht0
  · exact ⟨1, le_rfl, fun s => by simp [Nat.one_le_two_pow]⟩
  have hstep : ∀ a : ℕ, 2 * t ≤ a → (a + 1) ^ t ≤ 2 * a ^ t := by
    intro a ha
    have haux : ∀ k ≤ t, (a + 1) ^ k * (2 * t - k) ≤ 2 * t * a ^ k := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hih := ih (by omega)
        have hlin : (a + 1) * (2 * t - (k + 1)) ≤ a * (2 * t - k) := by
          have hsub : 2 * t - k = (2 * t - (k + 1)) + 1 := by omega
          rw [hsub]
          have : a * ((2 * t - (k + 1)) + 1) = a * (2 * t - (k + 1)) + a := by ring
          have : (a + 1) * (2 * t - (k + 1)) = a * (2 * t - (k + 1)) + (2 * t - (k + 1)) := by ring
          omega
        calc (a + 1) ^ (k + 1) * (2 * t - (k + 1))
            = (a + 1) ^ k * ((a + 1) * (2 * t - (k + 1))) := by rw [pow_succ]; ring
          _ ≤ (a + 1) ^ k * (a * (2 * t - k)) := Nat.mul_le_mul_left _ hlin
          _ = a * ((a + 1) ^ k * (2 * t - k)) := by ring
          _ ≤ a * (2 * t * a ^ k) := Nat.mul_le_mul_left a hih
          _ = 2 * t * a ^ (k + 1) := by rw [pow_succ]; ring
    have hfinal := haux t le_rfl
    have hsub : 2 * t - t = t := by omega
    rw [hsub] at hfinal
    have hmul : t * (a + 1) ^ t ≤ t * (2 * a ^ t) := by linarith
    exact Nat.le_of_mul_le_mul_left hmul (by omega)
  refine ⟨(2 * t + 1) ^ t + 1, by omega, fun s => ?_⟩
  induction s with
  | zero =>
    have h1 : 1 ^ t ≤ (2 * t + 1) ^ t := Nat.pow_le_pow_left (by omega) t
    simp only [zero_add, pow_zero, mul_one]; omega
  | succ s ih =>
    by_cases hs : s + 1 < 2 * t
    · have h1 : (s + 1 + 1) ^ t ≤ (2 * t + 1) ^ t := Nat.pow_le_pow_left (by omega) t
      have h2 : 1 ≤ 2 ^ (s + 1) := Nat.one_le_two_pow
      calc (s + 1 + 1) ^ t ≤ (2 * t + 1) ^ t := h1
        _ ≤ ((2 * t + 1) ^ t + 1) * 1 := by omega
        _ ≤ ((2 * t + 1) ^ t + 1) * 2 ^ (s + 1) := Nat.mul_le_mul_left _ h2
    · calc (s + 1 + 1) ^ t ≤ 2 * (s + 1) ^ t := hstep (s + 1) (by omega)
        _ ≤ 2 * (((2 * t + 1) ^ t + 1) * 2 ^ s) := Nat.mul_le_mul_left 2 ih
        _ = ((2 * t + 1) ^ t + 1) * 2 ^ (s + 1) := by rw [pow_succ]; ring

private theorem two_pow_size_le_two_mul {m : ℕ} (hm : 1 ≤ m) : 2 ^ m.size ≤ 2 * m := by
  have h1 : 1 ≤ m.size := Nat.size_pos.2 (by omega)
  have h2 : 2 ^ (m.size - 1) ≤ m := by
    by_contra h
    push Not at h
    have := Nat.size_le.2 h
    omega
  calc 2 ^ m.size = 2 ^ (m.size - 1 + 1) := by rw [Nat.sub_add_cancel h1]
    _ = 2 * 2 ^ (m.size - 1) := by rw [pow_succ']
    _ ≤ 2 * m := Nat.mul_le_mul_left 2 h2

/-- Layer width schedule `K(ℓ)` for size exponent `c_S`: `K(0) = 1`,
`K(ℓ + 1) = K(ℓ) * K1(c_S, ℓ)`. -/
@[expose] def layerK (c_S : ℕ) : ℕ → ℕ
  | 0 => 1
  | ℓ + 1 => layerK c_S ℓ * (2 ^ (ℓ + 2) * layerK c_S ℓ * (c_S + 2) + 4)

/-- Layer branching-cap schedule `K1(c_S, ℓ)`. -/
@[expose] def layerK1 (c_S ℓ : ℕ) : ℕ :=
  2 ^ (ℓ + 2) * layerK c_S ℓ * (c_S + 2) + 4

/-- Product of `layerK c_S ℓ` over `ℓ = 0 .. d - 1`. -/
@[expose] def prodLayerK (c_S : ℕ) : ℕ → ℕ
  | 0 => 1
  | d + 1 => prodLayerK c_S d * layerK c_S d

/-- Sum of `layerK c_S ℓ` over `ℓ = 0 .. d - 1` (total number of restriction rounds). -/
@[expose] def sumLayerK (c_S : ℕ) : ℕ → ℕ
  | 0 => 0
  | d + 1 => sumLayerK c_S d + layerK c_S d

/-- Input-blowup exponent `e₀ = 2 ^ (d + 1) * ∏_{ℓ < d} K(ℓ)`. -/
@[expose] def layerE0 (c_S d : ℕ) : ℕ :=
  2 ^ (d + 1) * prodLayerK c_S d

/-- Restriction-parameter exponent `q_ℓ = e₀ / (2 ^ (ℓ + 1) * K(ℓ))` at layer `ℓ`. -/
@[expose] def layerQExp (c_S d ℓ : ℕ) : ℕ :=
  layerE0 c_S d / (2 ^ (ℓ + 1) * layerK c_S ℓ)

/-- Disjoint-clause threshold `B_ℓ(m)` at layer `ℓ` (unary `O(log m)`). -/
@[expose] def layerB (c_S d ℓ m : ℕ) : ℕ :=
  let K := layerK c_S ℓ
  let K1 := layerK1 c_S ℓ
  let E := layerE0 c_S d
  (3 ^ K - 1) * (((c_S + 1) * E + 1) * m.size + (K * K1 + 4))

private theorem layerK_pos (c_S ℓ : ℕ) : 1 ≤ layerK c_S ℓ := by
  induction ℓ with
  | zero => exact le_rfl
  | succ ℓ ih =>
    unfold layerK
    exact Nat.mul_pos ih (by omega)

private theorem layerK_le_succ (c_S ℓ : ℕ) : layerK c_S ℓ ≤ layerK c_S (ℓ + 1) := by
  rw [layerK]
  exact Nat.le_mul_of_pos_right _ (by omega)

theorem prodLayerK_pos (c_S d : ℕ) : 1 ≤ prodLayerK c_S d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih => exact Nat.mul_pos ih (layerK_pos c_S d)

private theorem layerK_dvd_prodLayerK {c_S d ℓ : ℕ} (hℓ : ℓ < d) :
    layerK c_S ℓ ∣ prodLayerK c_S d := by
  induction d with
  | zero => omega
  | succ d ih =>
    unfold prodLayerK
    rcases Nat.lt_succ_iff_lt_or_eq.1 hℓ with hlt | rfl
    · exact dvd_mul_of_dvd_left (ih hlt) _
    · exact dvd_mul_left _ _

private theorem layerQExp_mul_eq {c_S d ℓ : ℕ} (hℓ : ℓ < d) :
    2 ^ (ℓ + 1) * layerK c_S ℓ * layerQExp c_S d ℓ = layerE0 c_S d := by
  unfold layerQExp layerE0
  have hdvd1 : 2 ^ (ℓ + 1) ∣ 2 ^ (d + 1) := Nat.pow_dvd_pow 2 (by omega)
  have hdvd2 : layerK c_S ℓ ∣ prodLayerK c_S d := layerK_dvd_prodLayerK hℓ
  have hdvd : 2 ^ (ℓ + 1) * layerK c_S ℓ ∣ 2 ^ (d + 1) * prodLayerK c_S d :=
    mul_dvd_mul hdvd1 hdvd2
  exact Nat.mul_div_cancel' hdvd

private theorem layerQExp_pos {c_S d ℓ : ℕ} (hℓ : ℓ < d) : 1 ≤ layerQExp c_S d ℓ := by
  have heq := layerQExp_mul_eq (c_S := c_S) hℓ
  have hE : 1 ≤ layerE0 c_S d := by
    unfold layerE0; exact Nat.mul_pos (Nat.one_le_two_pow) (prodLayerK_pos c_S d)
  by_contra h0
  have hq0 : layerQExp c_S d ℓ = 0 := by omega
  rw [hq0, mul_zero] at heq
  omega

private theorem layerK_mul_qExp_eq {c_S d ℓ : ℕ} (hℓ : ℓ < d) :
    layerK c_S ℓ * layerQExp c_S d ℓ = 2 ^ (d - ℓ) * prodLayerK c_S d := by
  have heq := layerQExp_mul_eq (c_S := c_S) hℓ
  unfold layerE0 at heq
  have hpow : 2 ^ (d + 1) = 2 ^ (ℓ + 1) * 2 ^ (d - ℓ) := by
    rw [← pow_add, show ℓ + 1 + (d - ℓ) = d + 1 by omega]
  rw [hpow, mul_assoc] at heq
  have hmul : 2 ^ (ℓ + 1) * (layerK c_S ℓ * layerQExp c_S d ℓ) =
      2 ^ (ℓ + 1) * (2 ^ (d - ℓ) * prodLayerK c_S d) := by linarith
  exact Nat.eq_of_mul_eq_mul_left (by positivity) hmul

/-- Sum of `K(ℓ) * q_ℓ` over the first `r ≤ d` layers. -/
@[expose] def sumKQExp (c_S d : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sumKQExp c_S d r + layerK c_S r * layerQExp c_S d r

theorem sumKQExp_eq (c_S d r : ℕ) (hr : r ≤ d) :
    sumKQExp c_S d r + 2 ^ (d + 1 - r) * prodLayerK c_S d = layerE0 c_S d := by
  induction r with
  | zero => simp [sumKQExp, layerE0]
  | succ r ih =>
    have hih := ih (by omega)
    unfold sumKQExp
    rw [layerK_mul_qExp_eq (by omega)]
    have hstep : 2 ^ (d + 1 - r) = 2 ^ (d - r) + 2 ^ (d + 1 - (r + 1)) := by
      have h1 : d + 1 - r = (d - r) + 1 := by omega
      have h2 : d + 1 - (r + 1) = d - r := by omega
      rw [h1, h2, pow_succ]; ring
    rw [hstep, add_mul] at hih
    omega

private theorem layer_hbig (c_S d ℓ m L : ℕ) (hℓ : ℓ < d) (hm : 1 ≤ m)
    (hL : L ≤ m ^ (c_S * layerE0 c_S d)) :
    let K := layerK c_S ℓ
    let K1 := layerK1 c_S ℓ
    let Q := m ^ layerQExp c_S d ℓ
    let B := layerB c_S d ℓ m
    8 * Q * (L * 2 ^ (K * K1)) * (3 ^ K - 1) ^ B < (3 ^ K) ^ B := by
  intro K K1 Q B
  set E := layerE0 c_S d
  set A := ((c_S + 1) * E + 1) * m.size + (K * K1 + 4)
  have hKpos : 1 ≤ K := layerK_pos c_S ℓ
  have h3K : 3 ≤ 3 ^ K := by
    calc 3 = 3 ^ 1 := by simp
      _ ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hKpos
  set a := 3 ^ K - 1
  have ha1 : 1 ≤ a := by omega
  have ha_succ : a + 1 = 3 ^ K := by omega
  have hB_eq : B = a * A := rfl
  have hpow_step : 2 ^ A * a ^ B ≤ (3 ^ K) ^ B := by
    rw [hB_eq, ← ha_succ, pow_mul, pow_mul, ← mul_pow]
    exact Nat.pow_le_pow_left (two_mul_pow_le_succ_pow a ha1) A
  have hq_le_E : layerQExp c_S d ℓ ≤ E := by
    have heq := layerQExp_mul_eq (c_S := c_S) hℓ
    have hfac : 1 ≤ 2 ^ (ℓ + 1) * K := Nat.mul_pos Nat.one_le_two_pow hKpos
    calc layerQExp c_S d ℓ = 1 * layerQExp c_S d ℓ := by ring
      _ ≤ (2 ^ (ℓ + 1) * K) * layerQExp c_S d ℓ := Nat.mul_le_mul_right _ hfac
      _ = E := heq
  have hm_lt : m < 2 ^ m.size := Nat.lt_size_self m
  have hQ_le : Q ≤ 2 ^ (E * m.size) := by
    calc Q = m ^ layerQExp c_S d ℓ := rfl
      _ ≤ m ^ E := Nat.pow_le_pow_right hm hq_le_E
      _ ≤ (2 ^ m.size) ^ E := Nat.pow_le_pow_left hm_lt.le E
      _ = 2 ^ (E * m.size) := by rw [← pow_mul, mul_comm]
  have hL_le : L ≤ 2 ^ (c_S * E * m.size) := by
    calc L ≤ m ^ (c_S * E) := hL
      _ ≤ (2 ^ m.size) ^ (c_S * E) := Nat.pow_le_pow_left hm_lt.le _
      _ = 2 ^ (c_S * E * m.size) := by rw [← pow_mul, mul_comm]
  have hpre_lt : 8 * Q * (L * 2 ^ (K * K1)) < 2 ^ A := by
    have hle : 8 * Q * (L * 2 ^ (K * K1)) ≤ 2 ^ ((c_S + 1) * E * m.size + K * K1 + 3) := by
      calc 8 * Q * (L * 2 ^ (K * K1))
          ≤ 2 ^ 3 * 2 ^ (E * m.size) * (2 ^ (c_S * E * m.size) * 2 ^ (K * K1)) := by
            have h1 := Nat.mul_le_mul_left 8 hQ_le
            have h2 := Nat.mul_le_mul_right (2 ^ (K * K1)) hL_le
            exact Nat.mul_le_mul h1 h2
        _ = 2 ^ (3 + E * m.size + (c_S * E * m.size + K * K1)) := by
            simp only [pow_add]
        _ = 2 ^ ((c_S + 1) * E * m.size + K * K1 + 3) := by congr 1; ring
    have hexp_lt : (c_S + 1) * E * m.size + K * K1 + 3 < A := by
      dsimp only [A]
      have : ((c_S + 1) * E + 1) * m.size = (c_S + 1) * E * m.size + m.size := by ring
      omega
    exact lt_of_le_of_lt hle (Nat.pow_lt_pow_right (by norm_num) hexp_lt)
  have hapos : 0 < a ^ B := Nat.pow_pos (by omega)
  exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hpre_lt hapos) hpow_step

theorem exists_layer_hsmall_bound (c_S d ℓ : ℕ) (hℓ : ℓ < d) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ m L : ℕ, M₀ ≤ m → L ≤ m ^ (c_S * layerE0 c_S d) →
      let K := layerK c_S ℓ
      let K1 := layerK1 c_S ℓ
      let Q := m ^ layerQExp c_S d ℓ
      let B := layerB c_S d ℓ m
      8 * Q * (L * 2 ^ (K * K1)) * (B * K) ^ K1 < Q ^ K1 := by
  set K := layerK c_S ℓ
  set K1 := layerK1 c_S ℓ
  set E := layerE0 c_S d
  set q := layerQExp c_S d ℓ
  set C1 := (3 ^ K - 1) * (((c_S + 1) * E + 1) + (K * K1 + 4))
  obtain ⟨Cp, _, hCp⟩ := exists_pow_le_const_mul_two_pow K1
  set C_tot := 8 * 2 ^ (K * K1) * (C1 * K) ^ K1 * (2 * Cp)
  refine ⟨max 3 (C_tot + 1), le_max_left _ _, fun m L hm hL => ?_⟩
  have hm3 : 3 ≤ m := (le_max_left _ _).trans hm
  have hmC : C_tot < m := by have := (le_max_right 3 (C_tot + 1)).trans hm; omega
  have hB_le : layerB c_S d ℓ m ≤ C1 * (m.size + 1) := by
    unfold layerB
    dsimp only [C1, K, K1, E]
    have h1 : ((c_S + 1) * E + 1) * m.size + (K * K1 + 4) ≤
        (((c_S + 1) * E + 1) + (K * K1 + 4)) * (m.size + 1) := by
      have hexp : (((c_S + 1) * E + 1) + (K * K1 + 4)) * (m.size + 1) =
          ((c_S + 1) * E + 1) * m.size + (K * K1 + 4) +
            (((c_S + 1) * E + 1) + (K * K1 + 4) * m.size) := by ring
      omega
    calc (3 ^ K - 1) * (((c_S + 1) * E + 1) * m.size + (K * K1 + 4))
        ≤ (3 ^ K - 1) * ((((c_S + 1) * E + 1) + (K * K1 + 4)) * (m.size + 1)) :=
          Nat.mul_le_mul_left _ h1
      _ = C1 * (m.size + 1) := by ring
  have hBK_pow : (layerB c_S d ℓ m * K) ^ K1 ≤ (C1 * K) ^ K1 * (2 * Cp * m) := by
    have h1 : layerB c_S d ℓ m * K ≤ (C1 * K) * (m.size + 1) := by
      calc layerB c_S d ℓ m * K ≤ C1 * (m.size + 1) * K := Nat.mul_le_mul_right K hB_le
        _ = (C1 * K) * (m.size + 1) := by ring
    have h2 : (m.size + 1) ^ K1 ≤ 2 * Cp * m := by
      calc (m.size + 1) ^ K1 ≤ Cp * 2 ^ m.size := hCp m.size
        _ ≤ Cp * (2 * m) := Nat.mul_le_mul_left Cp (two_pow_size_le_two_mul (by omega))
        _ = 2 * Cp * m := by ring
    calc (layerB c_S d ℓ m * K) ^ K1
        ≤ ((C1 * K) * (m.size + 1)) ^ K1 := Nat.pow_le_pow_left h1 K1
      _ = (C1 * K) ^ K1 * (m.size + 1) ^ K1 := mul_pow _ _ _
      _ ≤ (C1 * K) ^ K1 * (2 * Cp * m) := Nat.mul_le_mul_left _ h2
  have hexp : q + c_S * E + 2 ≤ q * K1 := by
    have hmul := layerQExp_mul_eq (c_S := c_S) hℓ
    have hqK1 : q * K1 = 2 * E * (c_S + 2) + 4 * q := by
      have hK1_def : K1 = 2 * (2 ^ (ℓ + 1) * K) * (c_S + 2) + 4 := by
        dsimp only [K1, layerK1, K]; rw [pow_succ]; ring
      rw [hK1_def, mul_add]
      have h1 : q * (2 * (2 ^ (ℓ + 1) * K) * (c_S + 2)) =
          2 * (2 ^ (ℓ + 1) * K * q) * (c_S + 2) := by ring
      rw [h1, hmul]; ring
    have hE_ge : 2 ≤ E := by
      dsimp only [E, layerE0]
      have h1 : 2 ≤ 2 ^ (d + 1) := by
        calc 2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h2 := prodLayerK_pos c_S d
      nlinarith
    have hq_ge := layerQExp_pos (c_S := c_S) hℓ
    nlinarith
  have hm_pow_pos : 0 < m ^ (q + c_S * E + 1) := Nat.pow_pos (by omega)
  calc 8 * m ^ q * (L * 2 ^ (K * K1)) * (layerB c_S d ℓ m * K) ^ K1
      ≤ 8 * m ^ q * (m ^ (c_S * E) * 2 ^ (K * K1)) * ((C1 * K) ^ K1 * (2 * Cp * m)) := by
        exact Nat.mul_le_mul
          (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hL)) hBK_pow
    _ = C_tot * (m ^ q * m ^ (c_S * E) * m) := by dsimp only [C_tot]; ring
    _ = C_tot * m ^ (q + c_S * E + 1) := by rw [← pow_add, ← pow_succ]
    _ < m * m ^ (q + c_S * E + 1) := Nat.mul_lt_mul_of_pos_right hmC hm_pow_pos
    _ = m ^ (q + c_S * E + 2) := by rw [← pow_succ']
    _ ≤ m ^ (q * K1) := Nat.pow_le_pow_right (by omega) hexp
    _ = (m ^ q) ^ K1 := pow_mul m q K1

/-! ### Part 2: Parity-Preserving Final Restriction -/

/-- Parity (XOR) of all bits fixed to `some true` by partial restriction `ρ`. -/
@[expose] def fixedParity (ρ : List (Option Bool)) : Bool :=
  ρ.foldl (fun p o => match o with | some true => !p | _ => p) false

/-- Final restriction on `M_final ≥ n + 1` surviving variables keeping `0 .. n - 1` free, setting
variable `n` to `par`, and setting all remaining variables `> n` to `false`. -/
@[expose] def parityFinalRest (n M_final : ℕ) (par : Bool) : List (Option Bool) :=
  (List.range M_final).map fun j =>
    if j < n then none
    else if j == n then some par
    else some false

private theorem foldl_bne_acc (l : List Bool) (init : Bool) :
    l.foldl bne init = bne init (l.foldl bne false) := by
  induction l generalizing init with
  | nil => cases init <;> rfl
  | cons b bs ih =>
    simp only [List.foldl_cons]
    rw [ih (bne init b), ih (bne false b)]
    cases init <;> cases b <;> cases bs.foldl bne false <;> rfl

private theorem fixedParity_append_singleton (ρ : List (Option Bool)) (o : Option Bool) :
    fixedParity (ρ ++ [o]) =
      match o with
      | some true => !(fixedParity ρ)
      | _ => fixedParity ρ := by
  simp only [fixedParity, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rfl

private theorem freeVars_append_some (ρ : List (Option Bool)) (b : Bool) :
    freeVars (ρ ++ [some b]) = freeVars ρ := by
  simp only [freeVars_eq]
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.filter_cons, List.filter_nil]
  have hlast : ((ρ ++ [some b]).getD ρ.length (some false)).isNone = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  rw [hlast]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  refine List.filter_congr fun v hv => ?_
  simp only [List.mem_range] at hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hv, List.getD_eq_getElem?_getD]

private theorem freeVars_append_none (ρ : List (Option Bool)) :
    freeVars (ρ ++ [none]) = freeVars ρ ++ [ρ.length] := by
  simp only [freeVars_eq]
  rw [List.length_append, List.length_singleton, List.range_succ, List.filter_append,
    List.filter_cons, List.filter_nil]
  have hlast : ((ρ ++ [none]).getD ρ.length (some false)).isNone = true := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
    simp
  rw [hlast]
  simp only [↓reduceIte]
  congr 1
  refine List.filter_congr fun v hv => ?_
  simp only [List.mem_range] at hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hv, List.getD_eq_getElem?_getD]

private theorem idxOf_append_of_mem {α : Type*} [DecidableEq α] {l₁ l₂ : List α} {a : α}
    (ha : a ∈ l₁) : (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  induction l₁ with
  | nil => simp at ha
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons]
    by_cases hxa : x = a
    · simp [hxa]
    · simp only [beq_false_of_ne hxa, Bool.false_eq_true, ↓reduceIte]
      simp only [List.mem_cons] at ha
      rw [ih (ha.resolve_left (Ne.symm hxa))]

private theorem idxOf_append_self_of_notMem {α : Type*} [DecidableEq α] {l : List α} {a : α}
    (ha : a ∉ l) : (l ++ [a]).idxOf a = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, List.idxOf_cons, List.length_cons]
    simp only [List.mem_cons, not_or] at ha
    have hne : (x == a) = false := beq_false_of_ne (Ne.symm ha.1)
    simp only [hne, Bool.false_eq_true, ↓reduceIte, ih ha.2]

/-- The parity of an assignment extended by a partial restriction `ρ` equals the XOR of
`fixedParity ρ` and the parity of the surviving free variables. -/
theorem foldl_bne_restrictAssign (ρ : List (Option Bool)) (y : ℕ → Bool) :
    ((List.range ρ.length).map (restrictAssign ρ y)).foldl bne false =
      bne (fixedParity ρ) (((List.range (freeVars ρ).length).map y).foldl bne false) := by
  induction ρ using List.reverseRecOn with
  | nil => simp [fixedParity, freeVars_eq]
  | append_singleton ρ o ih =>
    rw [List.length_append, List.length_singleton, List.range_succ, List.map_append,
      List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
    cases o with
    | some b =>
      have hmap : (List.range ρ.length).map (restrictAssign (ρ ++ [some b]) y) =
          (List.range ρ.length).map (restrictAssign ρ y) := by
        refine List.map_congr_left fun v hv => ?_
        simp only [List.mem_range] at hv
        simp only [restrictAssign_eq, extendAssign_eq, reindexAssign_eq, freeVars_append_some]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hv, List.getD_eq_getElem?_getD]
      have hlast : restrictAssign (ρ ++ [some b]) y ρ.length = b := by
        simp only [restrictAssign_eq, extendAssign_eq]
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]
        simp
      rw [hmap, hlast, ih, freeVars_append_some, fixedParity_append_singleton]
      cases b <;> cases fixedParity ρ <;>
        cases ((List.range (freeVars ρ).length).map y).foldl bne false <;> rfl
    | none =>
      have hmap : (List.range ρ.length).map (restrictAssign (ρ ++ [none]) y) =
          (List.range ρ.length).map (restrictAssign ρ y) := by
        refine List.map_congr_left fun v hv => ?_
        simp only [List.mem_range] at hv
        simp only [restrictAssign_eq, extendAssign_eq, reindexAssign_eq, freeVars_append_none]
        have hget : (ρ ++ [none]).getD v none = ρ.getD v none := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hv, List.getD_eq_getElem?_getD]
        rw [hget]
        cases h1 : ρ.getD v none with
        | some b => rfl
        | none =>
          have hmem : v ∈ freeVars ρ := (mem_freeVars_iff ρ v).2 ⟨hv, h1⟩
          rw [idxOf_append_of_mem hmem]
      have hlast : restrictAssign (ρ ++ [none]) y ρ.length = y (freeVars ρ).length := by
        simp only [restrictAssign_eq, extendAssign_eq, reindexAssign_eq, freeVars_append_none]
        have hget : (ρ ++ [none]).getD ρ.length none = none := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_append_right le_rfl]; simp
        rw [hget]
        have hnot : ρ.length ∉ freeVars ρ := fun h => by
          have := ((mem_freeVars_iff ρ ρ.length).1 h).1; omega
        rw [idxOf_append_self_of_notMem hnot]
      rw [hmap, hlast, ih, freeVars_append_none, fixedParity_append_singleton,
        List.length_append, List.length_singleton, List.range_succ, List.map_append,
        List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]
      cases fixedParity ρ <;>
        cases ((List.range (freeVars ρ).length).map y).foldl bne false <;>
        cases y (freeVars ρ).length <;> rfl

theorem length_parityFinalRest (n M_final : ℕ) (par : Bool) :
    (parityFinalRest n M_final par).length = M_final := by
  simp [parityFinalRest]

theorem freeVars_parityFinalRest {n M_final : ℕ} (hM : n + 1 ≤ M_final) (par : Bool) :
    freeVars (parityFinalRest n M_final par) = List.range n := by
  simp only [freeVars_eq]
  rw [length_parityFinalRest]
  have hsplit : List.range M_final = List.range n ++ (List.range (M_final - n)).map (· + n) := by
    have : M_final = n + (M_final - n) := by omega
    conv_lhs => rw [this]
    rw [List.range_add]
    simp [Nat.add_comm]
  rw [hsplit, List.filter_append]
  have h1 : (List.range n).filter (fun v =>
      ((parityFinalRest n M_final par).getD v (some false)).isNone) = List.range n := by
    rw [List.filter_eq_self]
    intro v hv
    simp only [List.mem_range] at hv
    unfold parityFinalRest
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    simp [hv]
  have h2 : ((List.range (M_final - n)).map (· + n)).filter (fun v =>
      ((parityFinalRest n M_final par).getD v (some false)).isNone) = [] := by
    rw [List.filter_eq_nil_iff]
    intro v hv
    simp only [List.mem_map, List.mem_range] at hv
    rcases hv with ⟨j, hj, rfl⟩
    unfold parityFinalRest
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
    have hnotlt : ¬ j + n < n := by omega
    simp only [Option.map_some, Option.getD_some, hnotlt, ↓reduceIte]
    split_ifs <;> simp
  rw [h1, h2, List.append_nil]

theorem fixedParity_parityFinalRest {n M_final : ℕ} (hM : n + 1 ≤ M_final) (par : Bool) :
    fixedParity (parityFinalRest n M_final par) = par := by
  unfold fixedParity parityFinalRest
  let step : Bool → Option Bool → Bool := fun p o => match o with | some true => !p | _ => p
  change (((List.range M_final).map fun j =>
      if j < n then none else if j == n then some par else some false).foldl step false) = par
  have hnoop : ∀ (l : List (Option Bool)) (acc : Bool),
      (∀ o ∈ l, o ≠ some true) → l.foldl step acc = acc := by
    intro l
    induction l with
    | nil => intro acc _; rfl
    | cons o os ih =>
      intro acc hne
      simp only [List.foldl_cons]
      have ho : step acc o = acc := by
        cases o with
        | none => rfl
        | some b =>
          cases b with
          | false => rfl
          | true => exact absurd rfl (hne _ (List.mem_cons_self ..))
      rw [ho]
      exact ih acc (fun x hx => hne x (List.mem_cons_of_mem _ hx))
  have hsplit : List.range M_final =
      List.range n ++ [n] ++ (List.range (M_final - (n + 1))).map (· + (n + 1)) := by
    have h1 : M_final = (n + 1) + (M_final - (n + 1)) := by omega
    conv_lhs => rw [h1, List.range_add, List.range_succ]
    simp [List.append_assoc, Nat.add_comm]
  rw [hsplit, List.map_append, List.map_append, List.foldl_append, List.foldl_append]
  have hpref : ((List.range n).map fun j =>
      if j < n then none else if j == n then some par else some false).foldl step false =
        false := by
    refine hnoop _ false fun o ho => ?_
    simp only [List.mem_map, List.mem_range] at ho
    rcases ho with ⟨j, hj, rfl⟩
    simp [hj]
  rw [hpref]
  have hmid : (([n].map fun j =>
      if j < n then none else if j == n then some par else some false).foldl step false) = par := by
    simp only [List.map_singleton, lt_irrefl, ↓reduceIte, beq_self_eq_true, List.foldl_cons,
      List.foldl_nil]
    cases par <;> rfl
  rw [hmid]
  refine hnoop _ par fun o ho => ?_
  simp only [List.mem_map, List.mem_range] at ho
  rcases ho with ⟨_, ⟨j, _, rfl⟩, rfl⟩
  have h1 : ¬ j + (n + 1) < n := by omega
  have h2 : (j + (n + 1) == n) = false := beq_false_of_ne (by omega)
  simp [h1, h2]

/-! ### Part 3: Gate-to-CNF Conversion and Layer Collapse -/

/-- Convert a single gate `(op, args)` whose inputs already have `PartitionTree Bool`s in
`wireTrees` into a `K`-CNF (computing the gate output for `.not`/`.and`, or its negation for
`.or`). -/
@[expose] def gateToCNF (wireTrees : List (PartitionTree Bool))
    (g : Unbounded.Op × List ℕ) : CNF :=
  match g.1 with
  | .not   => g.2.flatMap fun w => ptreeToCNF (negPTree (wireTrees.getD w [([], false)]))
  | .and _ => g.2.flatMap fun w => ptreeToCNF (wireTrees.getD w [([], false)])
  | .or _  => g.2.flatMap fun w => ptreeToCNF (negPTree (wireTrees.getD w [([], false)]))

/-- Initial state before layer `0`: empty restriction on `N` inputs, trivial 1-variable partition
trees for the `N` input wires, and constant-`false` placeholders for the `S` gate wires. -/
@[expose] def initLayerState (N S : ℕ) : List (Option Bool) × List (PartitionTree Bool) :=
  (List.replicate N none,
   ((List.range N).map fun v => [([(v, false)], false), ([(v, true)], true)]) ++
     List.replicate S [([], false)])

/-- One layer of the derandomized Ajtai–Wigderson circuit collapse at depth `ℓ + 1`. -/
@[expose] def collapseLayer (c_S _d ℓ : ℕ) (Q B N : ℕ)
    (gates : List (Unbounded.Op × List ℕ)) (depths : List ℕ)
    (st : List (Option Bool) × List (PartitionTree Bool)) :
    List (Option Bool) × List (PartitionTree Bool) :=
  let ρ_acc := st.1
  let wireTrees := st.2
  let M := (freeVars ρ_acc).length
  let S := gates.length
  let layerCnfs := (List.range S).map fun k =>
    if depths.getD k 0 == ℓ + 1 then gateToCNF wireTrees (gates.getD k (.or 0, []))
    else []
  let res := collapseCNFs (layerK c_S ℓ) (layerK1 c_S ℓ) M Q B layerCnfs
  let ρ_step := res.1
  let collapsed := res.2
  let newInTrees := (List.range N).map fun w =>
    restrictReindexPTree ρ_step (wireTrees.getD w [([], false)])
  let newGateTrees := (List.range S).map fun k =>
    if depths.getD k 0 == ℓ + 1 then
      let T := collapsed.getD k [([], false)]
      match (gates.getD k (.or 0, [])).1 with
      | .or _ => negPTree T
      | _ => T
    else
      restrictReindexPTree ρ_step (wireTrees.getD (N + k) [([], false)])
  (composeRest ρ_acc ρ_step, newInTrees ++ newGateTrees)

/-- Run all `d` layers of `collapseLayer` on an encoded circuit `encC = ((N, outLen), (gates,
outs))` for base size `m = n + m₀`. -/
@[expose] def collapseAllLayers (c_S d : ℕ) :
    ℕ → ℕ → ℕ → List (Unbounded.Op × List ℕ) → List ℕ →
    List (Option Bool) × List (PartitionTree Bool)
  | 0, _, N, gates, _ => initLayerState N gates.length
  | ℓ + 1, m, N, gates, depths =>
    let prev := collapseAllLayers c_S d ℓ m N gates depths
    let Q := m ^ layerQExp c_S d ℓ
    let B := layerB c_S d ℓ m
    collapseLayer c_S d ℓ Q B N gates depths prev

/-- Full `P`-uniform `AC0`-to-`NC0` compilation of an encoded depth-`d` circuit `encC` on
`N = (n + m₀) ^ layerE0 c_S d` inputs into a fan-in-2 `NC0` circuit on `n` inputs preserving
`PARITY`. -/
@[expose] def ac0ToNC0Code (c_S d m₀ : ℕ) (n : ℕ) (encC : EncodedAC0Circuit) : EncodedAC0Circuit :=
  let N := encC.1.1
  let gates := encC.2.1
  let outs := encC.2.2
  let depths := gateDepths N gates
  let final := collapseAllLayers c_S d d (n + m₀) N gates depths
  let ρ_all := final.1
  let wireTrees := final.2
  let M_final := (freeVars ρ_all).length
  let ρ_fin := parityFinalRest n M_final (fixedParity ρ_all)
  let outTrees := outs.map fun w => restrictReindexPTree ρ_fin (wireTrees.getD w [([], false)])
  compilePTreesCode n (layerK c_S d) outTrees

theorem layerE0_eq (c_S d : ℕ) : layerE0 c_S d = 2 ^ (d + 1) * prodLayerK c_S d := rfl

theorem layerB_eq (c_S d ℓ m : ℕ) :
    layerB c_S d ℓ m =
      (3 ^ layerK c_S ℓ - 1) *
        (((c_S + 1) * layerE0 c_S d + 1) * m.size + (layerK c_S ℓ * layerK1 c_S ℓ + 4)) := rfl

theorem fixedParity_eq (ρ : List (Option Bool)) :
    fixedParity ρ =
      ρ.foldl (fun p o => match o with | some true => !p | _ => p) false := rfl

theorem parityFinalRest_eq (n M_final : ℕ) (par : Bool) :
    parityFinalRest n M_final par = (List.range M_final).map fun j =>
      if j < n then none else if j == n then some par else some false := rfl

theorem gateToCNF_eq (wireTrees : List (PartitionTree Bool)) (g : Unbounded.Op × List ℕ) :
    gateToCNF wireTrees g =
      match g.1 with
      | .not   => g.2.flatMap fun w => ptreeToCNF (negPTree (wireTrees.getD w [([], false)]))
      | .and _ => g.2.flatMap fun w => ptreeToCNF (wireTrees.getD w [([], false)])
      | .or _  => g.2.flatMap fun w => ptreeToCNF (negPTree (wireTrees.getD w [([], false)])) :=
  rfl

theorem initLayerState_eq (N S : ℕ) :
    initLayerState N S =
      (List.replicate N none,
        ((List.range N).map fun v => [([(v, false)], false), ([(v, true)], true)]) ++
          List.replicate S [([], false)]) := rfl

theorem collapseLayer_eq (c_S d ℓ Q B N : ℕ) (gates : List (Unbounded.Op × List ℕ))
    (depths : List ℕ) (st : List (Option Bool) × List (PartitionTree Bool)) :
    collapseLayer c_S d ℓ Q B N gates depths st =
      let ρ_acc := st.1; let wireTrees := st.2
      let M := (freeVars ρ_acc).length; let S := gates.length
      let layerCnfs := (List.range S).map fun k =>
        if depths.getD k 0 == ℓ + 1 then gateToCNF wireTrees (gates.getD k (.or 0, [])) else []
      let res := collapseCNFs (layerK c_S ℓ) (layerK1 c_S ℓ) M Q B layerCnfs
      let newInTrees := (List.range N).map fun w =>
        restrictReindexPTree res.1 (wireTrees.getD w [([], false)])
      let newGateTrees := (List.range S).map fun k =>
        if depths.getD k 0 == ℓ + 1 then
          let T := res.2.getD k [([], false)]
          match (gates.getD k (.or 0, [])).1 with | .or _ => negPTree T | _ => T
        else restrictReindexPTree res.1 (wireTrees.getD (N + k) [([], false)])
      (composeRest ρ_acc res.1, newInTrees ++ newGateTrees) := rfl

theorem ac0ToNC0Code_eq (c_S d m₀ n : ℕ) (encC : EncodedAC0Circuit) :
    ac0ToNC0Code c_S d m₀ n encC =
      let final := collapseAllLayers c_S d d (n + m₀) encC.1.1 encC.2.1
        (gateDepths encC.1.1 encC.2.1)
      let ρ_fin := parityFinalRest n (freeVars final.1).length (fixedParity final.1)
      let outTrees := encC.2.2.map fun w =>
        restrictReindexPTree ρ_fin (final.2.getD w [([], false)])
      compilePTreesCode n (layerK c_S d) outTrees := rfl

/-! ### Part 4: Soundness of Multi-Layer Collapse -/

private theorem evalCNF_flatMap {α : Type*} (y : ℕ → Bool) (l : List α) (f : α → CNF) :
    evalCNF y (l.flatMap f) = l.all fun a => evalCNF y (f a) := by
  induction l with
  | nil => rfl
  | cons a ls ih =>
    simp only [List.flatMap_cons, List.all_cons, evalCNF_eq, List.all_append]
    exact congrArg (evalCNF y (f a) && ·) ih

private theorem ptreeValid_mono_depth {M D₁ D₂ : ℕ} {T : PartitionTree Bool}
    (hD : D₁ ≤ D₂) (hT : PTreeValid M D₁ T) : PTreeValid M D₂ T :=
  ⟨hT.1, hT.2.1.trans (Nat.pow_le_pow_right (by omega) hD), fun p hp =>
    let hc := hT.2.2 p hp
    ⟨hc.1, hc.2.1.trans hD, hc.2.2⟩⟩

private theorem ptreeValid_constFalse (M D : ℕ) : PTreeValid M D [([], false)] :=
  ⟨fun _ => by simp [evalCube_eq, List.filter_cons], Nat.one_le_two_pow, fun p hp => by
    simp only [List.mem_singleton] at hp; subst hp
    exact ⟨List.nodup_nil, Nat.zero_le D, fun _ h => by simp at h⟩⟩

private theorem wireEval_eq_of_eq_lt {N m : ℕ} (C : Circuit Unbounded.signature N m)
    {x₁ x₂ : BitString N} (h : ∀ v : Fin N, x₁ v = x₂ v) (w : Wire N C.size) :
    C.program.trace Unbounded.interpretation x₁ w =
      C.program.trace Unbounded.interpretation x₂ w := by
  have hx : x₁ = x₂ := funext h
  rw [hx]

private theorem gateToCNF_valid_and_eval {N m M K : ℕ} (C : Circuit Unbounded.signature N m)
    (ρ_acc : List (Option Bool)) (wireTrees : List (PartitionTree Bool))
    (k : ℕ) (hk : k < C.size)
    (hw_ok : ∀ w ∈ (C.code.1[k]'((Circuit.length_code_fst C).symm ▸ hk)).2,
      ∃ hw : w < N + C.size,
        PTreeValid M K (wireTrees.getD w [([], false)]) ∧
        ∀ y : ℕ → Bool,
          evalPTree y (wireTrees.getD w [([], false)]) =
            C.program.trace Unbounded.interpretation
              (fun v : Fin N => restrictAssign ρ_acc y v.val) (Wire.ofNat w hw)) :
    let g := C.code.1[k]'((Circuit.length_code_fst C).symm ▸ hk)
    CNFValid M K (gateToCNF wireTrees g) ∧
    ∀ y : ℕ → Bool,
      evalCNF y (gateToCNF wireTrees g) =
        match g.1 with
        | .or _ => !(C.program.trace Unbounded.interpretation
            (fun v : Fin N => restrictAssign ρ_acc y v.val) (.gate ⟨k, hk⟩))
        | _ => C.program.trace Unbounded.interpretation
            (fun v : Fin N => restrictAssign ρ_acc y v.val) (.gate ⟨k, hk⟩) := by
  have hcode_len : C.code.1.length = C.size := Circuit.length_code_fst C
  have hline_eq : C.code.1[k]'(hcode_len.symm ▸ hk) = (C.program.lines ⟨k, hk⟩).code := by
    have h1 : C.program.code[k]? = some (C.program.lines ⟨k, hk⟩).code := by
      simp [Program.code_eq_ofFn_lines, hk]
    have h2 : C.code.1[k]? = some (C.code.1[k]'(hcode_len.symm ▸ hk)) :=
      List.getElem?_eq_getElem (hcode_len.symm ▸ hk)
    change C.program.code[k]? = _ at h2
    exact Option.some.inj (h2.symm.trans h1)
  refine ⟨?_, fun y => ?_⟩
  · intro c hc
    unfold gateToCNF at hc
    cases hop : (C.code.1[k]'(hcode_len.symm ▸ hk)).1 with
    | not =>
      rw [hop] at hc
      simp only [List.mem_flatMap] at hc
      rcases hc with ⟨w, hw, hc⟩
      obtain ⟨_, hTw, _⟩ := hw_ok w hw
      exact cnfValid_ptreeToCNF (ptreeValid_negPTree hTw) c hc
    | and _ =>
      rw [hop] at hc
      simp only [List.mem_flatMap] at hc
      rcases hc with ⟨w, hw, hc⟩
      obtain ⟨_, hTw, _⟩ := hw_ok w hw
      exact cnfValid_ptreeToCNF hTw c hc
    | or _ =>
      rw [hop] at hc
      simp only [List.mem_flatMap] at hc
      rcases hc with ⟨w, hw, hc⟩
      obtain ⟨_, hTw, _⟩ := hw_ok w hw
      exact cnfValid_ptreeToCNF (ptreeValid_negPTree hTw) c hc
  · set x : BitString N := fun v : Fin N => restrictAssign ρ_acc y v.val
    rw [Program.trace_gate]
    generalize hL : C.program.lines ⟨k, hk⟩ = line' at hline_eq ⊢
    rcases line' with ⟨op, wires⟩
    have hmem_a (a : Fin (Unbounded.signature.Arity op)) :
        (wires a).toNat ∈ (C.code.1[k]'(hcode_len.symm ▸ hk)).2 := by
      rw [hline_eq, Line.code]
      exact List.mem_ofFn.2 ⟨a, rfl⟩
    have hev_a (a : Fin (Unbounded.signature.Arity op)) :
        evalPTree y (wireTrees.getD (wires a).toNat [([], false)]) =
          C.program.trace Unbounded.interpretation x (wires a) := by
      obtain ⟨hw, _, hev⟩ := hw_ok _ (hmem_a a)
      rw [hev y]
      congr 1
      apply Wire.toNat_injective
      simp
    have hpart_a (a : Fin (Unbounded.signature.Arity op)) :
        PTreePartition (wireTrees.getD (wires a).toNat [([], false)]) :=
      (hw_ok _ (hmem_a a)).2.1.1
    have hg1 : (C.code.1[k]'(hcode_len.symm ▸ hk)).1 = op := congrArg Prod.fst hline_eq
    have hg2 : (C.code.1[k]'(hcode_len.symm ▸ hk)).2 =
        List.ofFn fun a => (wires a).toNat := congrArg Prod.snd hline_eq
    unfold gateToCNF
    rw [hg1, hg2]
    cases op with
    | not =>
      have h0 : 0 < Unbounded.signature.Arity Unbounded.Op.not := by decide
      have hof : (List.ofFn fun a => (wires a).toNat) = [(wires ⟨0, h0⟩).toNat] := by
        apply List.ext_getElem
        · simp [Unbounded.signature, Unbounded.Op.arity]
        · intro j hj1 hj2
          have hj0 : j = 0 := by simp at hj2; omega
          subst hj0; simp
      rw [hof, evalCNF_flatMap, List.all_cons, List.all_nil, Bool.and_true,
        evalCNF_ptreeToCNF (ptreePartition_negPTree (hpart_a ⟨0, h0⟩)),
        evalPTree_negPTree (hpart_a ⟨0, h0⟩), hev_a ⟨0, h0⟩]
      rfl
    | and r =>
      rw [evalCNF_flatMap, Bool.eq_iff_iff, List.all_eq_true,
        Unbounded.interpretation_and, decide_eq_true_eq]
      constructor
      · intro hall a
        have h1 := hall _ (List.mem_ofFn.2 ⟨a, rfl⟩)
        rw [evalCNF_ptreeToCNF (hpart_a a), hev_a a] at h1
        exact h1
      · intro hall w hw
        simp only [List.mem_ofFn] at hw
        rcases hw with ⟨a, rfl⟩
        rw [evalCNF_ptreeToCNF (hpart_a a), hev_a a]
        exact hall a
    | or r =>
      rw [evalCNF_flatMap, Bool.eq_iff_iff, List.all_eq_true, Bool.not_eq_true',
        Bool.eq_false_iff, Unbounded.interpretation_or]
      simp only [ne_eq, decide_eq_true_eq]
      push Not
      constructor
      · intro hall a
        have h1 := hall _ (List.mem_ofFn.2 ⟨a, rfl⟩)
        rw [evalCNF_ptreeToCNF (ptreePartition_negPTree (hpart_a a)),
          evalPTree_negPTree (hpart_a a), hev_a a] at h1
        simpa using h1
      · intro hall w hw
        simp only [List.mem_ofFn] at hw
        rcases hw with ⟨a, rfl⟩
        rw [evalCNF_ptreeToCNF (ptreePartition_negPTree (hpart_a a)),
          evalPTree_negPTree (hpart_a a), hev_a a]
        simpa using hall a

/-- Soundness invariant across all `r ≤ d` layers of `collapseAllLayers`. -/
theorem collapseAllLayers_spec {c_S d m N outLen : ℕ}
    (C : Circuit Unbounded.signature N outLen)
    (hN_eq : N = m ^ layerE0 c_S d)
    (hsize : C.size ≤ m ^ (c_S * layerE0 c_S d))
    (hsmall_all : ∀ ℓ < d, ∀ L ≤ m ^ (c_S * layerE0 c_S d),
      8 * (m ^ layerQExp c_S d ℓ) * (L * 2 ^ (layerK c_S ℓ * layerK1 c_S ℓ)) *
        (layerB c_S d ℓ m * layerK c_S ℓ) ^ layerK1 c_S ℓ <
      (m ^ layerQExp c_S d ℓ) ^ layerK1 c_S ℓ)
    (hm : 3 ≤ m) :
    ∀ r ≤ d,
      let st := collapseAllLayers c_S d r m N C.code.1 (gateDepths N C.code.1)
      st.1.length = N ∧
      1 ≤ (freeVars st.1).length ∧
      N ≤ 2 ^ sumLayerK c_S r * m ^ sumKQExp c_S d r * (freeVars st.1).length ∧
      st.2.length = N + C.size ∧
      (∀ w < N,
        PTreeValid (freeVars st.1).length (layerK c_S r) (st.2.getD w [([], false)]) ∧
        ∀ y : ℕ → Bool,
          evalPTree y (st.2.getD w [([], false)]) = restrictAssign st.1 y w) ∧
      (∀ k (hk : k < C.size),
        (gateDepths N C.code.1).getD k 0 ≤ r →
        PTreeValid (freeVars st.1).length (layerK c_S r) (st.2.getD (N + k) [([], false)]) ∧
        ∀ y : ℕ → Bool,
          evalPTree y (st.2.getD (N + k) [([], false)]) =
            C.program.trace Unbounded.interpretation
              (fun v : Fin N => restrictAssign st.1 y v.val) (.gate ⟨k, hk⟩)) := by
  have hcode_len : C.code.1.length = C.size := Circuit.length_code_fst C
  have hN_pos : 1 ≤ N := by rw [hN_eq]; exact Nat.one_le_pow _ _ (by omega)
  intro r
  induction r with
  | zero =>
    intro _
    dsimp only [collapseAllLayers, initLayerState, sumLayerK, sumKQExp]
    have hfv : freeVars (List.replicate N none) = List.range N := by
      simp only [freeVars_eq]; rw [List.length_replicate, List.filter_eq_self]
      intro v hv; simp only [List.mem_range] at hv
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hv]; rfl
    refine ⟨List.length_replicate, by rw [hfv, List.length_range]; exact hN_pos,
      by rw [hfv, List.length_range]; simp, by simp [hcode_len], fun w hw => ?_,
        fun k hk hdep => ?_⟩
    · rw [hfv, List.length_range]
      have hget : (((List.range N).map fun v => [([(v, false)], false), ([(v, true)], true)]) ++
          List.replicate C.code.1.length [([], false)]).getD w [([], false)] =
          [([(w, false)], false), ([(w, true)], true)] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hw]),
          List.getElem?_map, List.getElem?_range hw]
        rfl
      rw [hget]
      refine ⟨ptreeValid_inputVar hw, fun y => ?_⟩
      rw [evalPTree_inputVar]
      simp only [restrictAssign_eq, extendAssign_eq, reindexAssign_eq, hfv]
      rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hw, Option.getD_some]
      have hidx : (List.range N).idxOf w = w := by
        have := List.Nodup.idxOf_getElem List.nodup_range w (by rw [List.length_range]; exact hw)
        simpa [List.getElem_range] using this
      rw [hidx]
    · rw [gateDepths_getD_eq_depths C k hk] at hdep
      have hpos := Program.depths_pos C.program ⟨k, hk⟩
      omega
  | succ ℓ ih =>
    intro hℓ_le
    have hℓ : ℓ < d := by omega
    obtain ⟨hρ_len, hM_pos, hN_bound, hwt_len, hin_ok, hgate_ok⟩ := ih (by omega)
    dsimp only [collapseAllLayers, collapseLayer]
    set prev := collapseAllLayers c_S d ℓ m N C.code.1 (gateDepths N C.code.1)
    set M := (freeVars prev.1).length
    set K := layerK c_S ℓ
    set K1 := layerK1 c_S ℓ
    set Q := m ^ layerQExp c_S d ℓ
    set B := layerB c_S d ℓ m
    set layerCnfs := (List.range C.code.1.length).map fun k =>
      if (gateDepths N C.code.1).getD k 0 == ℓ + 1 then
        gateToCNF prev.2 (C.code.1.getD k (.or 0, []))
      else []
    have hQ3 : 3 ≤ Q := by
      have hqp := layerQExp_pos (c_S := c_S) hℓ
      calc 3 ≤ m := hm
        _ = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ layerQExp c_S d ℓ := Nat.pow_le_pow_right (by omega) hqp
    have hcnfs_len : layerCnfs.length = C.size := by simp [layerCnfs, hcode_len]
    have hgate_ok_step : ∀ k (hk : k < C.size), (gateDepths N C.code.1).getD k 0 = ℓ + 1 →
        CNFValid M K (gateToCNF prev.2 (C.code.1[k]'(hcode_len.symm ▸ hk))) ∧
        ∀ y : ℕ → Bool,
          evalCNF y (gateToCNF prev.2 (C.code.1[k]'(hcode_len.symm ▸ hk))) =
            match (C.code.1[k]'(hcode_len.symm ▸ hk)).1 with
            | .or _ => !(C.program.trace Unbounded.interpretation
                (fun v : Fin N => restrictAssign prev.1 y v.val) (.gate ⟨k, hk⟩))
            | _ => C.program.trace Unbounded.interpretation
                (fun v : Fin N => restrictAssign prev.1 y v.val) (.gate ⟨k, hk⟩) := by
      intro k hk hdep
      refine gateToCNF_valid_and_eval C prev.1 prev.2 k hk fun w hw => ?_
      rcases gateDepths_wire_lt C hk hw with ⟨hwN, _⟩ | ⟨k', hk', rfl, hlt_d⟩
      · refine ⟨by omega, (hin_ok w hwN).1, fun y => ?_⟩
        rw [(hin_ok w hwN).2 y]
        have hweq : Wire.ofNat w (show w < N + C.size by omega) = .input ⟨w, hwN⟩ :=
          Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_input])
        rw [hweq, Program.trace_input]
      · have hle_ℓ : (gateDepths N C.code.1).getD k' 0 ≤ ℓ := by omega
        refine ⟨by omega, (hgate_ok k' (hk'.trans hk) hle_ℓ).1, fun y => ?_⟩
        rw [(hgate_ok k' (hk'.trans hk) hle_ℓ).2 y]
        have hweq : Wire.ofNat (N + k') (show N + k' < N + C.size by omega) =
            .gate ⟨k', hk'.trans hk⟩ :=
          Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate])
        rw [hweq]
    have hcnfs_valid : ∀ φ ∈ layerCnfs, CNFValid M K φ := by
      intro φ hφ
      simp only [layerCnfs, List.mem_map, List.mem_range] at hφ
      rcases hφ with ⟨k, hk_c, rfl⟩
      have hk : k < C.size := hcode_len ▸ hk_c
      by_cases hd : (gateDepths N C.code.1).getD k 0 = ℓ + 1
      · simp only [hd, beq_self_eq_true, ↓reduceIte]
        have hget : C.code.1.getD k (.or 0, []) = C.code.1[k]'hk_c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_c, Option.getD_some]
        rw [hget]
        exact (hgate_ok_step k hk hd).1
      · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
        intro c hc; simp at hc
    have hbig : 8 * Q * (layerCnfs.length * 2 ^ (K * K1)) * (3 ^ K - 1) ^ B < (3 ^ K) ^ B := by
      rw [hcnfs_len]
      exact layer_hbig c_S d ℓ m C.size hℓ (by omega) hsize
    have hsmall : 8 * Q * (layerCnfs.length * 2 ^ (K * K1)) * (B * K) ^ K1 < Q ^ K1 := by
      rw [hcnfs_len]
      exact hsmall_all ℓ hℓ C.size hsize
    obtain ⟨hρs_len, hMs_pos, hM_bound, hcol_len, hcol_ok⟩ :=
      collapseCNFs_spec K K1 M Q B layerCnfs hM_pos hQ3 hcnfs_valid hbig hsmall
    set res := collapseCNFs K K1 M Q B layerCnfs
    have hf_eq : (freeVars (composeRest prev.1 res.1)).length = (freeVars res.1).length :=
      length_freeVars_composeRest hρs_len
    have hK_eq : K * K1 = layerK c_S (ℓ + 1) := rfl
    have hK_le : K ≤ layerK c_S (ℓ + 1) := layerK_le_succ c_S ℓ
    refine ⟨(length_composeRest prev.1 res.1).trans hρ_len, by rw [hf_eq]; exact hMs_pos, ?_,
      by simp [hcode_len], fun w hw => ?_, fun k hk hdep => ?_⟩
    · rw [hf_eq]
      unfold sumLayerK sumKQExp
      calc N ≤ 2 ^ sumLayerK c_S ℓ * m ^ sumKQExp c_S d ℓ * M := hN_bound
        _ ≤ 2 ^ sumLayerK c_S ℓ * m ^ sumKQExp c_S d ℓ * ((2 * Q) ^ K * (freeVars res.1).length) :=
          Nat.mul_le_mul_left _ hM_bound
        _ = 2 ^ (sumLayerK c_S ℓ + K) * m ^ (sumKQExp c_S d ℓ + K * layerQExp c_S d ℓ) *
            (freeVars res.1).length := by
          dsimp only [Q]
          rw [mul_pow, ← pow_mul, pow_add, pow_add, mul_comm (layerQExp c_S d ℓ) K]; ring
    · rw [hf_eq]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hw]),
        List.getElem?_map, List.getElem?_range hw, Option.map_some, Option.getD_some]
      refine ⟨ptreeValid_mono_depth hK_le (ptreeValid_restrictReindex hρs_len (hin_ok w hw).1),
        fun y => ?_⟩
      rw [evalPTree_restrictReindex, (hin_ok w hw).2,
        restrictAssign_composeRest hρs_len y (hρ_len.symm ▸ hw)]
    · rw [hf_eq]
      have hk_c : k < C.code.1.length := hcode_len.symm ▸ hk
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp), List.length_map,
        List.length_range, Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_range hk_c,
        Option.map_some, Option.getD_some]
      by_cases hd : (gateDepths N C.code.1).getD k 0 = ℓ + 1
      · simp only [hd, beq_self_eq_true, ↓reduceIte]
        have hk_lc : k < layerCnfs.length := hcnfs_len.symm ▸ hk
        have hk_res : k < res.2.length := hcol_len.symm ▸ hk_lc
        have hget_res : res.2.getD k [([], false)] = res.2[k]'hk_res := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_res, Option.getD_some]
        have hget_c : C.code.1.getD k (.or 0, []) = C.code.1[k]'hk_c := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk_c, Option.getD_some]
        have hget_lc : layerCnfs[k]'hk_lc = gateToCNF prev.2 (C.code.1[k]'hk_c) := by
          simp only [layerCnfs, List.getElem_map, List.getElem_range, hd, beq_self_eq_true,
            ↓reduceIte, hget_c]
        obtain ⟨hTk_val, hTk_ev⟩ := hcol_ok k hk_lc hk_res
        rw [hget_res, hget_c]
        rw [hK_eq] at hTk_val
        have hcomp_trace (y : ℕ → Bool) :
            C.program.trace Unbounded.interpretation
              (fun v : Fin N => restrictAssign prev.1 (restrictAssign res.1 y) v.val)
              (.gate ⟨k, hk⟩) =
            C.program.trace Unbounded.interpretation
              (fun v : Fin N => restrictAssign (composeRest prev.1 res.1) y v.val)
              (.gate ⟨k, hk⟩) :=
          wireEval_eq_of_eq_lt C (fun v => (restrictAssign_composeRest hρs_len y
            (hρ_len.symm ▸ v.isLt)).symm) _
        cases hop : (C.code.1[k]'hk_c).1 with
        | or r =>
          refine ⟨ptreeValid_negPTree hTk_val, fun y => ?_⟩
          rw [evalPTree_negPTree hTk_val.1, hTk_ev y, hget_lc, (hgate_ok_step k hk hd).2, hop,
            Bool.not_not, hcomp_trace y]
        | not =>
          refine ⟨hTk_val, fun y => ?_⟩
          rw [hTk_ev y, hget_lc, (hgate_ok_step k hk hd).2, hop, hcomp_trace y]
        | and r =>
          refine ⟨hTk_val, fun y => ?_⟩
          rw [hTk_ev y, hget_lc, (hgate_ok_step k hk hd).2, hop, hcomp_trace y]
      · simp only [beq_false_of_ne hd, Bool.false_eq_true, ↓reduceIte]
        have hle_ℓ : (gateDepths N C.code.1).getD k 0 ≤ ℓ := by omega
        refine ⟨ptreeValid_mono_depth hK_le (ptreeValid_restrictReindex hρs_len
          (hgate_ok k hk hle_ℓ).1), fun y => ?_⟩
        rw [evalPTree_restrictReindex, (hgate_ok k hk hle_ℓ).2]
        exact wireEval_eq_of_eq_lt C (fun v => (restrictAssign_composeRest hρs_len y
          (hρ_len.symm ▸ v.isLt)).symm) _

end Papers.toc_v013a004
