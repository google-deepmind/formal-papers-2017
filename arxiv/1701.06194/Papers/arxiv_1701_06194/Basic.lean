module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Ring

/-!
# `I`-Prime, Weakly Prime, and Almost Prime Ideals

This module introduces `I`-prime ideals (`Papers.arxiv_1701_06194.IsIPrime`), weakly prime ideals
(`Papers.arxiv_1701_06194.IsWeaklyPrime`), almost prime ideals
(`Papers.arxiv_1701_06194.IsAlmostPrime`), and `n`-almost prime ideals
(`Papers.arxiv_1701_06194.IsNAlmostPrime`) of a commutative ring `R`, together with their
foundational API, the quotient characterization (`isIPrime_iff_isWeaklyPrime_map_mk`), monotonicity
in `I`, the `P ^ 2 ≤ I * P` criterion for non-prime `I`-prime ideals, the countable-power
intersection corollary, the radical comparison and equality corollaries, and the separating examples
in `ZMod 12` and `(ZMod 12)[X]`.

## Main declarations

* `IsIPrime`, `isIPrime_def`, `isIPrime_iff`, `IsWeaklyPrime`, `isWeaklyPrime_def`,
  `isWeaklyPrime_iff`, `isWeaklyPrime_iff_isIPrime_bot`, `IsAlmostPrime`, `isAlmostPrime_def`,
  `isAlmostPrime_iff`, `isAlmostPrime_iff_isIPrime_self`, `IsNAlmostPrime`, `isNAlmostPrime_def`,
  `isNAlmostPrime_iff`, `isNAlmostPrime_iff_isIPrime_pow_sub_one`: core definitions and
  equivalences.
* `isIPrime_of_isPrime`, `isWeaklyPrime_of_isPrime`, `IsWeaklyPrime.isAlmostPrime`,
  `isIPrime_top_of_ne_top`, `isAlmostPrime_of_isIdempotentElem`, `IsIPrime.map_ringEquiv`,
  `isIPrime_map_ringEquiv_iff`, `IsWeaklyPrime.map_ringEquiv`, `isWeaklyPrime_map_ringEquiv_iff`:
  basic closure, special cases, and ring-equivalence invariance.
* `isIPrime_iff_isWeaklyPrime_map_mk`: `P` is `I`-prime iff `P / (I * P)` is weakly prime in
  `R / (I * P)`.
* `IsIPrime.mono`: monotonicity of `IsIPrime` in the parameter ideal `I`.
* `IsIPrime.sq_le_mul_of_not_isPrime`, `IsIPrime.isPrime_of_not_sq_le_mul`,
  `IsIPrime.sq_eq_mul_of_not_isPrime_of_mul_le_sq`, `IsWeaklyPrime.sq_eq_bot_of_not_isPrime`,
  `IsIPrime.sq_eq_cube_of_not_isPrime_of_mul_le_cube`,
  `IsIPrime.isIdempotentElem_sq_of_not_isPrime_of_mul_le_cube`: structural consequences of
  non-primality.
* `IsIPrime.isIPrime_iInf_pow_of_mul_le_cube`: if `P` is `I`-prime with `I * P ≤ P ^ 3`,
  then `P` is `(⨅ n : ℕ, P ^ (n + 1))`-prime.
* `IsIPrime.le_radical_mul_or_radical_mul_le`, `not_isPrime_of_lt_radical_mul`,
  `IsIPrime.isPrime_of_radical_mul_lt`, `IsIPrime.radical_eq_radical_mul_of_not_isPrime`:
  radical dichotomy and equality.
* `isIPrime_span_four_zmod12`, `not_isPrime_span_four_zmod12`,
  `not_isWeaklyPrime_span_four_zmod12`, `isIPrime_span_four_X_zmod12_poly`,
  `not_isIPrime_bot_span_four_X_zmod12_poly`, `not_isWeaklyPrime_span_four_X_zmod12_poly`:
  concrete examples in `ZMod 12` and `(ZMod 12)[X]`.

## Source correspondence

* `I-prime_ideal.tex` (`arXiv:1701.06194v1`):
  * Section 1 (Introduction, lines 72–73): `IsIPrime`, `IsWeaklyPrime`, `IsAlmostPrime`,
    `IsNAlmostPrime`, `isWeaklyPrime_of_isPrime`, `IsWeaklyPrime.isAlmostPrime`,
    `isAlmostPrime_of_isIdempotentElem`, `isAlmostPrime_iff_isWeaklyPrime_map_mk`,
    `isWeaklyPrime_iff_isIPrime_bot`, `isNAlmostPrime_iff_isIPrime_pow_sub_one`,
    `isIPrime_top_of_ne_top`.
  * Section 1, Example 1.1 (lines 82–85): `isIPrime_span_four_zmod12`,
    `not_isPrime_span_four_zmod12`, `not_isWeaklyPrime_span_four_zmod12`.
  * Section 2, Lemma 2.1 (lines 94–101): `isIPrime_iff_isWeaklyPrime_map_mk`.
  * Section 2, Theorem 2.2 (lines 106–114): `IsIPrime.mono`,
    `IsIPrime.sq_le_mul_of_not_isPrime`, `IsIPrime.isPrime_of_not_sq_le_mul`.
  * Section 2, Example 2.3 (lines 116–120): `isIPrime_span_four_X_zmod12_poly`,
    `not_isIPrime_bot_span_four_X_zmod12_poly`, `not_isWeaklyPrime_span_four_X_zmod12_poly`.
  * Section 2, Corollary 2.4 (lines 122–127): `IsIPrime.isIPrime_iInf_pow_of_mul_le_cube`.
  * Section 2, Remark 2.5 (lines 130–132): `IsIPrime.le_radical_mul_or_radical_mul_le`,
    `not_isPrime_of_lt_radical_mul`, `IsIPrime.isPrime_of_radical_mul_lt`.
  * Section 2, Corollary 2.6 (lines 134–142):
    `IsIPrime.radical_eq_radical_mul_of_not_isPrime`.
  * Section 2, Remark 2.7 (lines 147–149):
    `IsIPrime.sq_eq_mul_of_not_isPrime_of_mul_le_sq`,
    `IsWeaklyPrime.sq_eq_bot_of_not_isPrime`,
    `IsIPrime.sq_eq_cube_of_not_isPrime_of_mul_le_cube`,
    `IsIPrime.isIdempotentElem_sq_of_not_isPrime_of_mul_le_cube`.
-/

namespace Papers.arxiv_1701_06194

open Ideal

public section

section Basic

variable {R : Type*} [CommRing R]

/-- A proper ideal `P` of a commutative ring `R` is `I`-prime if for all `a, b ∈ R`,
`a * b ∈ P` and `a * b ∉ I * P` imply `a ∈ P` or `b ∈ P`. -/
@[expose] def IsIPrime (P I : Ideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ I * P → a ∈ P ∨ b ∈ P

/-- Definitional unfolding of `IsIPrime`. -/
theorem isIPrime_def (P I : Ideal R) :
    IsIPrime P I ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ I * P → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- Characterization of `IsIPrime`. -/
theorem isIPrime_iff {P I : Ideal R} :
    IsIPrime P I ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ I * P → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- An `I`-prime ideal is proper. -/
theorem IsIPrime.ne_top {P I : Ideal R} (hP : IsIPrime P I) : P ≠ ⊤ :=
  hP.1

/-- The defining multiplicative property of an `I`-prime ideal. -/
theorem IsIPrime.mem_or_mem {P I : Ideal R} (hP : IsIPrime P I) {a b : R}
    (hab : a * b ∈ P) (hnot : a * b ∉ I * P) : a ∈ P ∨ b ∈ P :=
  hP.2 hab hnot

/-- A proper ideal `P` of a commutative ring `R` is weakly prime if for all `a, b ∈ R`,
`a * b ∈ P` and `a * b ≠ 0` imply `a ∈ P` or `b ∈ P`. -/
@[expose] def IsWeaklyPrime (P : Ideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ≠ 0 → a ∈ P ∨ b ∈ P

/-- Definitional unfolding of `IsWeaklyPrime`. -/
theorem isWeaklyPrime_def (P : Ideal R) :
    IsWeaklyPrime P ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ≠ 0 → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- Characterization of `IsWeaklyPrime`. -/
theorem isWeaklyPrime_iff {P : Ideal R} :
    IsWeaklyPrime P ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ≠ 0 → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- A weakly prime ideal is proper. -/
theorem IsWeaklyPrime.ne_top {P : Ideal R} (hP : IsWeaklyPrime P) : P ≠ ⊤ :=
  hP.1

/-- The defining multiplicative property of a weakly prime ideal. -/
theorem IsWeaklyPrime.mem_or_mem {P : Ideal R} (hP : IsWeaklyPrime P) {a b : R}
    (hab : a * b ∈ P) (hne : a * b ≠ 0) : a ∈ P ∨ b ∈ P :=
  hP.2 hab hne

/-- An ideal is weakly prime if and only if it is `⊥`-prime (`0`-prime). -/
theorem isWeaklyPrime_iff_isIPrime_bot {P : Ideal R} :
    IsWeaklyPrime P ↔ IsIPrime P ⊥ := by
  simp [IsWeaklyPrime, IsIPrime]

/-- A proper ideal `P` of a commutative ring `R` is almost prime if for all `a, b ∈ R`,
`a * b ∈ P` and `a * b ∉ P ^ 2` imply `a ∈ P` or `b ∈ P`. -/
@[expose] def IsAlmostPrime (P : Ideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ P ^ 2 → a ∈ P ∨ b ∈ P

/-- Definitional unfolding of `IsAlmostPrime`. -/
theorem isAlmostPrime_def (P : Ideal R) :
    IsAlmostPrime P ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ P ^ 2 → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- Characterization of `IsAlmostPrime`. -/
theorem isAlmostPrime_iff {P : Ideal R} :
    IsAlmostPrime P ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ P ^ 2 → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- An ideal is almost prime if and only if it is `P`-prime. -/
theorem isAlmostPrime_iff_isIPrime_self {P : Ideal R} :
    IsAlmostPrime P ↔ IsIPrime P P := by
  simp [IsAlmostPrime, IsIPrime, pow_two]

/-- A proper ideal `P` of a commutative ring `R` is `n`-almost prime if for all `a, b ∈ R`,
`a * b ∈ P` and `a * b ∉ P ^ n` imply `a ∈ P` or `b ∈ P`. -/
@[expose] def IsNAlmostPrime (P : Ideal R) (n : ℕ) : Prop :=
  P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ P ^ n → a ∈ P ∨ b ∈ P

/-- Definitional unfolding of `IsNAlmostPrime`. -/
theorem isNAlmostPrime_def (P : Ideal R) (n : ℕ) :
    IsNAlmostPrime P n ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ P ^ n → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- Characterization of `IsNAlmostPrime`. -/
theorem isNAlmostPrime_iff {P : Ideal R} {n : ℕ} :
    IsNAlmostPrime P n ↔ P ≠ ⊤ ∧ ∀ ⦃a b : R⦄, a * b ∈ P → a * b ∉ P ^ n → a ∈ P ∨ b ∈ P :=
  Iff.rfl

/-- For `n ≥ 1`, an ideal `P` is `n`-almost prime if and only if it is `P ^ (n - 1)`-prime. -/
theorem isNAlmostPrime_iff_isIPrime_pow_sub_one {P : Ideal R} {n : ℕ} (hn : 1 ≤ n) :
    IsNAlmostPrime P n ↔ IsIPrime P (P ^ (n - 1)) := by
  have hpow : P ^ (n - 1) * P = P ^ n := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  simp [IsNAlmostPrime, IsIPrime, hpow]

/-- Every prime ideal is `I`-prime for every ideal `I`. -/
theorem isIPrime_of_isPrime {P : Ideal R} (hP : P.IsPrime) (I : Ideal R) : IsIPrime P I :=
  ⟨hP.ne_top, fun _ _ hab _ ↦ hP.mem_or_mem hab⟩

/-- Every prime ideal is weakly prime. -/
theorem isWeaklyPrime_of_isPrime {P : Ideal R} (hP : P.IsPrime) : IsWeaklyPrime P :=
  isWeaklyPrime_iff_isIPrime_bot.mpr (isIPrime_of_isPrime hP ⊥)

/-- If `I * P = P`, then `P` (when proper) is vacuously `I`-prime. -/
theorem isIPrime_of_mul_eq {I P : Ideal R} (hP : P ≠ ⊤) (hIP : I * P = P) : IsIPrime P I :=
  ⟨hP, fun _ _ hab hnot ↦ absurd (hIP.symm ▸ hab) hnot⟩

/-- Every proper ideal is `⊤`-prime. -/
theorem isIPrime_top_of_ne_top {P : Ideal R} (hP : P ≠ ⊤) : IsIPrime P ⊤ :=
  isIPrime_of_mul_eq hP (top_mul P)

/-- Every proper idempotent ideal (`IsIdempotentElem P`, i.e. `P * P = P`) is almost prime. -/
theorem isAlmostPrime_of_isIdempotentElem {P : Ideal R} (hP : P ≠ ⊤) (hidem : IsIdempotentElem P) :
    IsAlmostPrime P :=
  isAlmostPrime_iff_isIPrime_self.mpr (isIPrime_of_mul_eq hP hidem.eq)

/-- If `I * P ≤ J * P` and `P` is `I`-prime, then `P` is `J`-prime. -/
theorem IsIPrime.of_mul_le {P I J : Ideal R} (hP : IsIPrime P I) (hIJ : I * P ≤ J * P) :
    IsIPrime P J :=
  ⟨hP.1, fun _ _ hab hnot ↦ hP.2 hab fun hmem ↦ hnot (hIJ hmem)⟩

/-- Monotonicity of `I`-primality: if `I ≤ J` and `P` is `I`-prime, then `P` is `J`-prime. -/
theorem IsIPrime.mono {P I J : Ideal R} (hP : IsIPrime P I) (hIJ : I ≤ J) : IsIPrime P J :=
  hP.of_mul_le (Ideal.mul_le.mpr fun _ hr _ hs ↦ Ideal.mul_mem_mul (hIJ hr) hs)

/-- Every weakly prime ideal is `I`-prime for every ideal `I`. -/
theorem IsWeaklyPrime.isIPrime {P : Ideal R} (hP : IsWeaklyPrime P) (I : Ideal R) :
    IsIPrime P I :=
  (isWeaklyPrime_iff_isIPrime_bot.mp hP).mono bot_le

/-- Every weakly prime ideal is almost prime. -/
theorem IsWeaklyPrime.isAlmostPrime {P : Ideal R} (hP : IsWeaklyPrime P) : IsAlmostPrime P :=
  isAlmostPrime_iff_isIPrime_self.mpr (hP.isIPrime P)

/-- `IsIPrime` is preserved by ring equivalences. -/
theorem IsIPrime.map_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S) {P I : Ideal R}
    (hP : IsIPrime P I) : IsIPrime (P.map (e : R →+* S)) (I.map (e : R →+* S)) := by
  have hmem : ∀ r : R, e r ∈ P.map (e : R →+* S) ↔ r ∈ P := by
    intro r
    have hs : Function.Surjective ((e : R →+* S) : R → S) := e.surjective
    rw [mem_map_iff_of_surjective (e : R →+* S) hs]
    exact ⟨fun ⟨z, hz, hze⟩ ↦ e.injective hze ▸ hz, fun hr ↦ ⟨r, hr, rfl⟩⟩
  refine ⟨?_, fun a b hab hnot ↦ ?_⟩
  · intro htop
    apply hP.1
    rw [eq_top_iff_one, ← hmem, map_one, htop]
    exact Submodule.mem_top
  · obtain ⟨x, rfl⟩ := e.surjective a
    obtain ⟨y, rfl⟩ := e.surjective b
    have hxy : x * y ∈ P := by
      rw [← map_mul, hmem] at hab
      exact hab
    have hnot' : x * y ∉ I * P := by
      intro hmem'
      apply hnot
      rw [← Ideal.map_mul, ← map_mul]
      exact mem_map_of_mem _ hmem'
    rcases hP.2 hxy hnot' with hx | hy
    · exact Or.inl (mem_map_of_mem _ hx)
    · exact Or.inr (mem_map_of_mem _ hy)

/-- `IsIPrime` is invariant under ring equivalences. -/
theorem isIPrime_map_ringEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {P I : Ideal R} :
    IsIPrime (P.map (e : R →+* S)) (I.map (e : R →+* S)) ↔ IsIPrime P I := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_ringEquiv e⟩
  have h' := h.map_ringEquiv e.symm
  have hP : (P.map (e : R →+* S)).map (e.symm : S →+* R) = P := by
    rw [map_map]
    convert Ideal.map_id P
    ext x
    simp
  have hI : (I.map (e : R →+* S)).map (e.symm : S →+* R) = I := by
    rw [map_map]
    convert Ideal.map_id I
    ext x
    simp
  simpa [hP, hI] using h'

/-- `IsWeaklyPrime` is preserved by ring equivalences. -/
theorem IsWeaklyPrime.map_ringEquiv {S : Type*} [CommRing S] (e : R ≃+* S) {P : Ideal R}
    (hP : IsWeaklyPrime P) : IsWeaklyPrime (P.map (e : R →+* S)) := by
  rw [isWeaklyPrime_iff_isIPrime_bot] at hP ⊢
  simpa using hP.map_ringEquiv e

/-- `IsWeaklyPrime` is invariant under ring equivalences. -/
theorem isWeaklyPrime_map_ringEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {P : Ideal R} :
    IsWeaklyPrime (P.map (e : R →+* S)) ↔ IsWeaklyPrime P := by
  rw [isWeaklyPrime_iff_isIPrime_bot, isWeaklyPrime_iff_isIPrime_bot]
  simpa using isIPrime_map_ringEquiv_iff e (I := ⊥) (P := P)

/-- An ideal `P` is `I`-prime in `R` if and only if `P / (I * P)` is weakly prime in `R / (I * P)`.
-/
theorem isIPrime_iff_isWeaklyPrime_map_mk (P I : Ideal R) :
    IsIPrime P I ↔ IsWeaklyPrime (P.map (Ideal.Quotient.mk (I * P))) := by
  have hle : I * P ≤ P := mul_le_right
  have hmem_iff :
      ∀ r : R, Ideal.Quotient.mk (I * P) r ∈ P.map (Ideal.Quotient.mk (I * P)) ↔ r ∈ P := by
    intro r
    rw [mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
    constructor
    · rintro ⟨x, hxP, hxr⟩
      have hsub : x - r ∈ I * P := Ideal.Quotient.eq.mp hxr
      have hr : r = x - (x - r) := by ring
      rw [hr]
      exact P.sub_mem hxP (hle hsub)
    · intro hr
      exact ⟨r, hr, rfl⟩
  have hne_top_iff : P.map (Ideal.Quotient.mk (I * P)) ≠ ⊤ ↔ P ≠ ⊤ := by
    simp only [ne_eq, eq_top_iff_one, ← map_one (Ideal.Quotient.mk (I * P)), hmem_iff]
  constructor
  · intro hP
    refine ⟨hne_top_iff.mpr hP.1, fun a b hab hne ↦ ?_⟩
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective a
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective b
    rw [← map_mul, hmem_iff] at hab
    rw [← map_mul, ne_eq, Ideal.Quotient.eq_zero_iff_mem] at hne
    rcases hP.2 hab hne with hx | hy
    · exact Or.inl ((hmem_iff x).mpr hx)
    · exact Or.inr ((hmem_iff y).mpr hy)
  · intro hQ
    refine ⟨hne_top_iff.mp hQ.1, fun x y hxy hnot ↦ ?_⟩
    have hxy' :
        Ideal.Quotient.mk (I * P) x * Ideal.Quotient.mk (I * P) y ∈
          P.map (Ideal.Quotient.mk (I * P)) := by
      rw [← map_mul, hmem_iff]
      exact hxy
    have hne' : Ideal.Quotient.mk (I * P) x * Ideal.Quotient.mk (I * P) y ≠ 0 := by
      rw [← map_mul, ne_eq, Ideal.Quotient.eq_zero_iff_mem]
      exact hnot
    rcases hQ.2 hxy' hne' with hx | hy
    · exact Or.inl ((hmem_iff x).mp hx)
    · exact Or.inr ((hmem_iff y).mp hy)

/-- An ideal `P` is almost prime in `R` if and only if `P / P ^ 2` is weakly prime in `R / P ^ 2`.
-/
theorem isAlmostPrime_iff_isWeaklyPrime_map_mk (P : Ideal R) :
    IsAlmostPrime P ↔ IsWeaklyPrime (P.map (Ideal.Quotient.mk (P ^ 2))) := by
  rw [isAlmostPrime_iff_isIPrime_self, isIPrime_iff_isWeaklyPrime_map_mk, pow_two]

/-- If `P` is an `I`-prime ideal that is not prime, then `P ^ 2 ≤ I * P`. -/
theorem IsIPrime.sq_le_mul_of_not_isPrime {P I : Ideal R} (hP : IsIPrime P I)
    (hnot : ¬ P.IsPrime) : P ^ 2 ≤ I * P := by
  by_contra hnsq
  apply hnot
  refine ⟨hP.1, fun {a b} hab ↦ ?_⟩
  by_cases habIP : a * b ∈ I * P
  · by_cases haP : ∃ x ∈ P, a * x ∉ I * P
    · rcases haP with ⟨x, hxP, hax⟩
      have h1 : a * (x + b) ∈ P := by
        rw [mul_add]
        exact P.add_mem (P.mul_mem_left a hxP) hab
      have h2 : a * (x + b) ∉ I * P := by
        intro hmem
        apply hax
        have hsub : a * (x + b) - a * b ∈ I * P := (I * P).sub_mem hmem habIP
        simpa [mul_add] using hsub
      rcases hP.2 h1 h2 with ha | hxb
      · exact Or.inl ha
      · exact Or.inr (by simpa using P.sub_mem hxb hxP)
    · push Not at haP
      by_cases hbP : ∃ x ∈ P, b * x ∉ I * P
      · rcases hbP with ⟨x, hxP, hbx⟩
        have h1 : (a + x) * b ∈ P := by
          rw [add_mul]
          exact P.add_mem hab (P.mul_mem_right b hxP)
        have h2 : (a + x) * b ∉ I * P := by
          intro hmem
          apply hbx
          have hsub : (a + x) * b - a * b ∈ I * P := (I * P).sub_mem hmem habIP
          have heq : (a + x) * b - a * b = b * x := by ring
          exact heq ▸ hsub
        rcases hP.2 h1 h2 with hax | hb
        · exact Or.inl (by simpa using P.sub_mem hax hxP)
        · exact Or.inr hb
      · push Not at hbP
        have hex : ∃ y ∈ P, ∃ z ∈ P, y * z ∉ I * P := by
          by_contra hall
          push Not at hall
          apply hnsq
          rw [pow_two, mul_le]
          exact fun y hy z hz ↦ hall y hy z hz
        rcases hex with ⟨y, hyP, z, hzP, hyz⟩
        have h1 : (a + y) * (b + z) ∈ P := by
          have heq : (a + y) * (b + z) = a * b + a * z + y * b + y * z := by ring
          rw [heq]
          exact P.add_mem (P.add_mem (P.add_mem hab (P.mul_mem_left a hzP))
            (P.mul_mem_right b hyP)) (P.mul_mem_left y hzP)
        have h2 : (a + y) * (b + z) ∉ I * P := by
          intro hmem
          apply hyz
          have hsum : a * b + a * z + b * y ∈ I * P :=
            (I * P).add_mem ((I * P).add_mem habIP (haP z hzP)) (hbP y hyP)
          have heq : y * z = (a + y) * (b + z) - (a * b + a * z + b * y) := by ring
          rw [heq]
          exact (I * P).sub_mem hmem hsum
        rcases hP.2 h1 h2 with hay | hbz
        · exact Or.inl (by simpa using P.sub_mem hay hyP)
        · exact Or.inr (by simpa using P.sub_mem hbz hzP)
  · exact hP.2 hab habIP

/-- Contrapositive form: an `I`-prime ideal `P` satisfying `¬ (P ^ 2 ≤ I * P)` is prime. -/
theorem IsIPrime.isPrime_of_not_sq_le_mul {P I : Ideal R} (hP : IsIPrime P I)
    (hnsq : ¬ P ^ 2 ≤ I * P) : P.IsPrime := by
  by_contra hnot
  exact hnsq (hP.sq_le_mul_of_not_isPrime hnot)

/-- If `P` is `I`-prime, not prime, and `I * P ≤ P ^ 2`, then `P ^ 2 = I * P`. -/
theorem IsIPrime.sq_eq_mul_of_not_isPrime_of_mul_le_sq {P I : Ideal R} (hP : IsIPrime P I)
    (hnot : ¬ P.IsPrime) (hIP : I * P ≤ P ^ 2) : P ^ 2 = I * P :=
  le_antisymm (hP.sq_le_mul_of_not_isPrime hnot) hIP

/-- If `P` is weakly prime (`0`-prime) and not prime, then `P ^ 2 = ⊥`. -/
theorem IsWeaklyPrime.sq_eq_bot_of_not_isPrime {P : Ideal R} (hP : IsWeaklyPrime P)
    (hnot : ¬ P.IsPrime) : P ^ 2 = ⊥ := by
  have h := (isWeaklyPrime_iff_isIPrime_bot.mp hP).sq_le_mul_of_not_isPrime hnot
  rw [bot_mul] at h
  exact le_bot_iff.mp h

/-- If `P` is `I`-prime, not prime, and `I * P ≤ P ^ 3`, then `P ^ 2 = P ^ 3`. -/
theorem IsIPrime.sq_eq_cube_of_not_isPrime_of_mul_le_cube {P I : Ideal R} (hP : IsIPrime P I)
    (hnot : ¬ P.IsPrime) (hIP : I * P ≤ P ^ 3) : P ^ 2 = P ^ 3 := by
  have h1 : P ^ 2 ≤ P ^ 3 := (hP.sq_le_mul_of_not_isPrime hnot).trans hIP
  have h2 : P ^ 3 ≤ P ^ 2 := Ideal.pow_le_pow_right (by omega)
  exact le_antisymm h1 h2

/-- If `P` is `I`-prime, not prime, and `I * P ≤ P ^ 3`, then `P ^ 2` is idempotent
(`P ^ 2 * P ^ 2 = P ^ 2`). -/
theorem IsIPrime.isIdempotentElem_sq_of_not_isPrime_of_mul_le_cube {P I : Ideal R}
    (hP : IsIPrime P I) (hnot : ¬ P.IsPrime) (hIP : I * P ≤ P ^ 3) :
    IsIdempotentElem (P ^ 2) := by
  have h23 : P ^ 2 = P ^ 3 := hP.sq_eq_cube_of_not_isPrime_of_mul_le_cube hnot hIP
  change P ^ 2 * P ^ 2 = P ^ 2
  calc
    P ^ 2 * P ^ 2 = P ^ 2 * (P * P) := by rw [pow_two P]
    _ = P ^ 2 * P * P := by rw [mul_assoc]
    _ = P ^ 3 * P := by rw [← pow_succ P 2]
    _ = P ^ 2 * P := by rw [← h23]
    _ = P ^ 3 := (pow_succ P 2).symm
    _ = P ^ 2 := h23.symm

/-- If `P` is `I`-prime with `I * P ≤ P ^ 3`, then `P` is `(⨅ n : ℕ, P ^ (n + 1))`-prime. -/
theorem IsIPrime.isIPrime_iInf_pow_of_mul_le_cube {P I : Ideal R} (hP : IsIPrime P I)
    (hIP : I * P ≤ P ^ 3) : IsIPrime P (⨅ n : ℕ, P ^ (n + 1)) := by
  by_cases hprime : P.IsPrime
  · exact isIPrime_of_isPrime hprime _
  · have h23 : P ^ 2 = P ^ 3 := hP.sq_eq_cube_of_not_isPrime_of_mul_le_cube hprime hIP
    have hpow : ∀ n : ℕ, 2 ≤ n → P ^ n = P ^ 2 := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base => rfl
      | succ k hk ih =>
        rw [pow_succ, ih, ← pow_succ, ← h23]
    have hiInf : (⨅ n : ℕ, P ^ (n + 1)) = P ^ 2 := by
      refine le_antisymm (iInf_le (fun n : ℕ ↦ P ^ (n + 1)) 1) (le_iInf fun n ↦ ?_)
      rcases n with _ | m
      · simpa using (Ideal.pow_le_pow_right (I := P) (by omega : 1 ≤ 2))
      · rw [hpow (m + 2) (by omega)]
    have hmul_eq : (⨅ n : ℕ, P ^ (n + 1)) * P = I * P := by
      rw [hiInf, ← pow_succ]
      exact le_antisymm (h23.symm.le.trans (hP.sq_le_mul_of_not_isPrime hprime)) hIP
    exact hP.of_mul_le hmul_eq.symm.le

/-- For any `I`-prime ideal `P`, either `P ≤ radical (I * P)` or `radical (I * P) ≤ P`. -/
theorem IsIPrime.le_radical_mul_or_radical_mul_le {P I : Ideal R} (hP : IsIPrime P I) :
    P ≤ (I * P).radical ∨ (I * P).radical ≤ P := by
  by_cases hprime : P.IsPrime
  · right
    calc
      (I * P).radical ≤ P.radical := radical_mono mul_le_right
      _ = P := hprime.radical
  · left
    calc
      P ≤ (P ^ 2).radical := by
        intro x hx
        exact ⟨2, pow_mem_pow hx 2⟩
      _ ≤ (I * P).radical := radical_mono (hP.sq_le_mul_of_not_isPrime hprime)

/-- If `P < radical (I * P)`, then `P` is not prime (in particular this holds for any `I`-prime
ideal `P` with `P < radical (I * P)`). -/
theorem not_isPrime_of_lt_radical_mul {P I : Ideal R} (hlt : P < (I * P).radical) :
    ¬ P.IsPrime := by
  intro hprime
  have hle : (I * P).radical ≤ P := by
    calc
      (I * P).radical ≤ P.radical := radical_mono mul_le_right
      _ = P := hprime.radical
  exact not_lt_of_ge hle hlt

/-- If `P` is `I`-prime and `radical (I * P) < P`, then `P` is prime. -/
theorem IsIPrime.isPrime_of_radical_mul_lt {P I : Ideal R} (hP : IsIPrime P I)
    (hlt : (I * P).radical < P) : P.IsPrime := by
  by_contra hnot
  have hle : P ≤ (I * P).radical := by
    calc
      P ≤ (P ^ 2).radical := fun x hx ↦ ⟨2, pow_mem_pow hx 2⟩
      _ ≤ (I * P).radical := radical_mono (hP.sq_le_mul_of_not_isPrime hnot)
  exact not_lt_of_ge hle hlt

/-- If `P` is `I`-prime and not prime, then `radical P = radical (I * P)`. -/
theorem IsIPrime.radical_eq_radical_mul_of_not_isPrime {P I : Ideal R} (hP : IsIPrime P I)
    (hnot : ¬ P.IsPrime) : P.radical = (I * P).radical := by
  refine le_antisymm ?_ (radical_mono mul_le_right)
  calc
    P.radical = (P ^ 2).radical := (radical_pow P (by omega : 2 ≠ 0)).symm
    _ ≤ (I * P).radical := radical_mono (hP.sq_le_mul_of_not_isPrime hnot)

end Basic

section Examples

/-- In `ZMod 12`, the principal ideal `P = I = (4)` is `I`-prime. -/
theorem isIPrime_span_four_zmod12 :
    IsIPrime (span ({(4 : ZMod 12)} : Set (ZMod 12))) (span {(4 : ZMod 12)}) := by
  have hne : span ({(4 : ZMod 12)} : Set (ZMod 12)) ≠ ⊤ := by
    intro htop
    have h1 : (1 : ZMod 12) ∈ span ({(4 : ZMod 12)} : Set (ZMod 12)) := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_span_singleton] at h1
    rcases h1 with ⟨c, hc⟩
    exact (by decide : ∀ x : ZMod 12, (1 : ZMod 12) ≠ 4 * x) c hc
  have hmul :
      span ({(4 : ZMod 12)} : Set (ZMod 12)) * span ({(4 : ZMod 12)} : Set (ZMod 12)) =
        span ({(4 : ZMod 12)} : Set (ZMod 12)) := by
    rw [span_singleton_mul_span_singleton]
    have h44 : ((4 : ZMod 12) * 4) = 4 := by decide
    rw [h44]
  exact isIPrime_of_mul_eq hne hmul

/-- In `ZMod 12`, the principal ideal `(4)` is not prime (`2 * 2 = 4 ∈ (4)` while `2 ∉ (4)`). -/
theorem not_isPrime_span_four_zmod12 :
    ¬ (span ({(4 : ZMod 12)} : Set (ZMod 12))).IsPrime := by
  intro hprime
  have h22 : (2 : ZMod 12) * 2 ∈ span ({(4 : ZMod 12)} : Set (ZMod 12)) := by
    have : (2 : ZMod 12) * 2 = 4 := by decide
    rw [this]
    exact subset_span rfl
  have h2 : (2 : ZMod 12) ∈ span ({(4 : ZMod 12)} : Set (ZMod 12)) :=
    (hprime.mem_or_mem h22).elim id id
  rw [mem_span_singleton] at h2
  rcases h2 with ⟨c, hc⟩
  exact (by decide : ∀ x : ZMod 12, (2 : ZMod 12) ≠ 4 * x) c hc

/-- In `ZMod 12`, the principal ideal `(4)` is not weakly prime (`2 * 2 = 4 ≠ 0`). -/
theorem not_isWeaklyPrime_span_four_zmod12 :
    ¬ IsWeaklyPrime (span ({(4 : ZMod 12)} : Set (ZMod 12))) := by
  intro hw
  have h22 : (2 : ZMod 12) * 2 ∈ span ({(4 : ZMod 12)} : Set (ZMod 12)) := by
    have : (2 : ZMod 12) * 2 = 4 := by decide
    rw [this]
    exact subset_span rfl
  have hne : (2 : ZMod 12) * 2 ≠ 0 := by decide
  have h2 : (2 : ZMod 12) ∈ span ({(4 : ZMod 12)} : Set (ZMod 12)) :=
    (hw.mem_or_mem h22 hne).elim id id
  rw [mem_span_singleton] at h2
  rcases h2 with ⟨c, hc⟩
  exact (by decide : ∀ x : ZMod 12, (2 : ZMod 12) ≠ 4 * x) c hc

/-- In `(ZMod 12)[X]`, the principal ideal `P = (4 * X)` is `(4)`-prime. -/
theorem isIPrime_span_four_X_zmod12_poly :
    IsIPrime (span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} : Set (Polynomial (ZMod 12))))
      (span ({(4 : Polynomial (ZMod 12))} : Set (Polynomial (ZMod 12)))) := by
  have hne :
      span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} : Set (Polynomial (ZMod 12))) ≠ ⊤ := by
    intro htop
    have h1 : (1 : Polynomial (ZMod 12)) ∈
        span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} : Set (Polynomial (ZMod 12))) := by
      rw [htop]
      exact Submodule.mem_top
    rw [mem_span_singleton] at h1
    rcases h1 with ⟨q, hq⟩
    have h0 := congrArg (fun p : Polynomial (ZMod 12) ↦ p.coeff 0) hq
    simp only [Polynomial.coeff_one, ↓reduceIte, mul_assoc, Polynomial.coeff_ofNat_mul,
      Polynomial.coeff_X_mul_zero, mul_zero] at h0
    exact absurd h0 (by decide)
  have hmul :
      span ({(4 : Polynomial (ZMod 12))} : Set (Polynomial (ZMod 12))) *
          span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} : Set (Polynomial (ZMod 12))) =
        span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} : Set (Polynomial (ZMod 12))) := by
    rw [span_singleton_mul_span_singleton]
    have h44 :
        (4 : Polynomial (ZMod 12)) * ((4 : Polynomial (ZMod 12)) * Polynomial.X) =
          (4 : Polynomial (ZMod 12)) * Polynomial.X := by
      have hc : (4 : Polynomial (ZMod 12)) * 4 = 4 := by
        simpa [Polynomial.C_ofNat] using
          congrArg (Polynomial.C (R := ZMod 12)) (show (4 : ZMod 12) * 4 = 4 by decide)
      rw [← mul_assoc, hc]
    rw [h44]
  exact isIPrime_of_mul_eq hne hmul

/-- In `(ZMod 12)[X]`, the principal ideal `P = (4 * X)` is not weakly prime, showing that the
converse of `IsIPrime.mono` fails for `⊥ ≤ (4)`. -/
theorem not_isWeaklyPrime_span_four_X_zmod12_poly :
    ¬ IsWeaklyPrime (span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} :
      Set (Polynomial (ZMod 12)))) := by
  intro hw
  have hmem : (2 : Polynomial (ZMod 12)) * ((2 : Polynomial (ZMod 12)) * Polynomial.X) ∈
      span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} : Set (Polynomial (ZMod 12))) := by
    have heq : (2 : Polynomial (ZMod 12)) * ((2 : Polynomial (ZMod 12)) * Polynomial.X) =
        (4 : Polynomial (ZMod 12)) * Polynomial.X := by ring
    rw [heq]
    exact subset_span rfl
  have hne : (2 : Polynomial (ZMod 12)) * ((2 : Polynomial (ZMod 12)) * Polynomial.X) ≠ 0 := by
    intro h0
    have hc1 := congrArg (fun p : Polynomial (ZMod 12) ↦ p.coeff 1) h0
    have heq : (2 : Polynomial (ZMod 12)) * ((2 : Polynomial (ZMod 12)) * Polynomial.X) =
        Polynomial.C (4 : ZMod 12) * Polynomial.X := by
      have h4 : (4 : Polynomial (ZMod 12)) = Polynomial.C (4 : ZMod 12) := by
        rw [Polynomial.C_ofNat]
      rw [← h4]
      ring
    rw [heq, Polynomial.coeff_C_mul_X, Polynomial.coeff_zero] at hc1
    exact absurd hc1 (by decide)
  rcases hw.mem_or_mem hmem hne with h2 | h2X
  · rw [mem_span_singleton] at h2
    rcases h2 with ⟨q, hq⟩
    have hc0 := congrArg (fun p : Polynomial (ZMod 12) ↦ p.coeff 0) hq
    have h20 : ((2 : Polynomial (ZMod 12))).coeff 0 = 2 := by
      rw [← Polynomial.C_ofNat, Polynomial.coeff_C_zero]
    rw [h20] at hc0
    have hr0 : ((4 : Polynomial (ZMod 12)) * Polynomial.X * q).coeff 0 = 0 := by
      rw [mul_assoc, mul_left_comm, Polynomial.coeff_X_mul_zero]
    rw [hr0] at hc0
    exact absurd hc0 (by decide)
  · rw [mem_span_singleton] at h2X
    rcases h2X with ⟨q, hq⟩
    have hc1 := congrArg (fun p : Polynomial (ZMod 12) ↦ p.coeff 1) hq
    have h2Xeq : (2 : Polynomial (ZMod 12)) * Polynomial.X =
        Polynomial.C (2 : ZMod 12) * Polynomial.X := by rw [Polynomial.C_ofNat]
    have h4Xeq : (4 : Polynomial (ZMod 12)) * Polynomial.X * q =
        Polynomial.X * (Polynomial.C (4 : ZMod 12) * q) := by
      rw [← Polynomial.C_ofNat]
      ring
    rw [h2Xeq, h4Xeq, Polynomial.coeff_C_mul_X, Polynomial.coeff_X_mul,
      Polynomial.coeff_C_mul] at hc1
    simp only [↓reduceIte] at hc1
    exact (by decide : ∀ x : ZMod 12, (2 : ZMod 12) ≠ 4 * x) (q.coeff 0) hc1

/-- In `(ZMod 12)[X]`, the principal ideal `P = (4 * X)` is not `⊥`-prime (`0`-prime). -/
theorem not_isIPrime_bot_span_four_X_zmod12_poly :
    ¬ IsIPrime (span ({(4 : Polynomial (ZMod 12)) * Polynomial.X} :
      Set (Polynomial (ZMod 12)))) ⊥ := by
  rw [← isWeaklyPrime_iff_isIPrime_bot]
  exact not_isWeaklyPrime_span_four_X_zmod12_poly

end Examples

end

end Papers.arxiv_1701_06194
