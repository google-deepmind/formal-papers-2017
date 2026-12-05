module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Sheikh, Alexandre Graell i Amat,
   Gianluigi Liva, "Achievable Information Rates for Coded Modulation with Hard Decision
   Decoding for Coherent Fiber-Optic Systems", arXiv:1705.07011 (v1),
   https://arxiv.org/abs/1705.07011, DOI: https://doi.org/10.1109/JLT.2017.2766978. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.ChannelCapacity.Defs
public import PaperLib.InformationTheory.ChannelCoding.Basic
public import PaperLib.InformationTheory.Coding.SingletonBound
public import PaperLib.InformationTheory.Coding.WeightShell

import TauCeti.InformationTheory.Hamming

/-!
# Bounded Distance Decoding and Error/Miscorrection Probabilities over the $q$-ary Symmetric Channel

This module formalizes the $q$-ary symmetric channel (QSC), radius-$t$ bounded distance decoding
(BDD), and the exact combinatorial post-BDD symbol error and miscorrection probabilities
$P_n(i)$ and $\bar{P}_n(i)$ from Appendix A of `arXiv:1705.07011v1`:

1. **$q$-ary Symmetric Channel (`qarySymmetricChannel`)**: discrete memoryless channel on a finite
   alphabet of cardinality `q ≥ 2` with crossover probability `p ∈ [0, 1]`, diagonal transition
   mass `1 - p`, and uniform off-diagonal mass `p / (q - 1)`.
2. **Bounded Distance Decoding (`IsBoundedDistanceDecoder`)**: radius-`t` Hamming-ball decoder
   predicate and its uniqueness theorem whenever `2 * t + 1 ≤ C.hammingMinDist`.
3. **Combinatorial BDD Error and Miscorrection Probabilities (`bddErrSymbolProb`,
   `bddMiscorrSymbolProb`)**: exact combinatorial expressions for post-BDD symbol error and
   miscorrection probabilities $P_n(i)$ and $\bar{P}_n(i)$ (Equations (6) and (7)), together with
   their finite-field counting proof on coordinate-symmetric linear codes.

## Main declarations

* `Papers.arxiv_1705_07011.qarySymmetricChannel`,
  `Papers.arxiv_1705_07011.qarySymmetricChannel_apply_self`,
  `Papers.arxiv_1705_07011.qarySymmetricChannel_apply_ne`.
* `Papers.arxiv_1705_07011.IsBoundedDistanceDecoder`,
  `Papers.arxiv_1705_07011.IsBoundedDistanceDecoder.unique_of_two_mul_add_one_le_hammingMinDist`.
* `Papers.arxiv_1705_07011.deAlpha`, `Papers.arxiv_1705_07011.deAlphaIndicator`,
  `Papers.arxiv_1705_07011.deCombinatorialFactor`,
  `Papers.arxiv_1705_07011.bddErrSymbolProb`,
  `Papers.arxiv_1705_07011.bddMiscorrSymbolProb`,
  `Papers.arxiv_1705_07011.card_bddErrDecodedWords_div_eq_bddErrSymbolProb`,
  `Papers.arxiv_1705_07011.card_bddMiscorrDecodedWords_div_eq_bddMiscorrSymbolProb`.

## Source correspondence

Corresponds to Appendix A of `CMH_finalversion_v02_arxive.tex` (`arXiv:1705.07011v1`, compiled
under `\mathtoolsset{showonlyrefs}`):
* Fig. 8 (lines 544–553): `qarySymmetricChannel`.
* Section II-C / Appendix A (lines 226, 542): `IsBoundedDistanceDecoder`.
* Equations (6)–(7) and unnumbered displays for $\mathds{1}_\alpha$ and $F_\alpha$
  (lines 571–627): `deAlpha`, `deAlphaIndicator`, `deCombinatorialFactor`, `bddErrSymbolProb`,
  `bddMiscorrSymbolProb`, `card_bddErrDecodedWords_div_eq_bddErrSymbolProb`,
  `card_bddMiscorrDecodedWords_div_eq_bddMiscorrSymbolProb`.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open Finset

namespace Papers.arxiv_1705_07011

/-! ### 1. $q$-ary Symmetric Channel -/

section QarySymmetricChannel

/-- The **$q$-ary symmetric channel** on a finite alphabet `F` with `2 ≤ Fintype.card F` and total
crossover probability `p ∈ [0, 1]`, preserving each symbol with probability `1 - p` and mapping to
every distinct symbol with probability `p / (Fintype.card F - 1)`. -/
def qarySymmetricChannel (F : Type*) [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) :
    InformationTheory.DiscreteChannel F F :=
  InformationTheory.symChannel F hq p hp0 hp1

/-- Definitional unfolding of `qarySymmetricChannel`. -/
theorem qarySymmetricChannel_def (F : Type*) [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) :
    qarySymmetricChannel F p hp0 hp1 hq = InformationTheory.symChannel F hq p hp0 hp1 :=
  rfl

/-- Diagonal transition probability mass of `qarySymmetricChannel`. -/
@[simp]
theorem qarySymmetricChannel_apply_self (F : Type*) [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) (x : F) :
    qarySymmetricChannel F p hp0 hp1 hq x x = ENNReal.ofReal (1 - p) :=
  InformationTheory.symChannel_apply_self hq p hp0 hp1 x

/-- Off-diagonal transition probability mass of `qarySymmetricChannel` for `y ≠ x`. -/
@[simp]
theorem qarySymmetricChannel_apply_ne (F : Type*) [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) {x y : F} (hyx : y ≠ x) :
    qarySymmetricChannel F p hp0 hp1 hq x y =
      ENNReal.ofReal (p / ((Fintype.card F - 1 : ℕ) : ℝ)) :=
  InformationTheory.symChannel_apply_ne hq p hp0 hp1 hyx

/-- Real diagonal transition probability of `qarySymmetricChannel`. -/
theorem toReal_qarySymmetricChannel_apply_self (F : Type*) [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) (x : F) :
    (qarySymmetricChannel F p hp0 hp1 hq x x).toReal = 1 - p :=
  InformationTheory.toReal_symChannel_apply_self hq p hp0 hp1 x

/-- Real off-diagonal transition probability of `qarySymmetricChannel` for `y ≠ x`. -/
theorem toReal_qarySymmetricChannel_apply_ne (F : Type*) [Fintype F] [DecidableEq F]
    (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq : 2 ≤ Fintype.card F) {x y : F} (hyx : y ≠ x) :
    (qarySymmetricChannel F p hp0 hp1 hq x y).toReal = p / ((Fintype.card F - 1 : ℕ) : ℝ) :=
  InformationTheory.toReal_symChannel_apply_ne hq p hp0 hp1 hyx

end QarySymmetricChannel

/-! ### 2. Bounded Distance Decoding -/

section BoundedDistanceDecoding

/-- A **bounded distance decoder** (`IsBoundedDistanceDecoder C t dec`) up to Hamming radius `t`
for a code `C : Set (Fin n → F)`: `dec r = some c` if and only if `c ∈ C` and
`hammingDist r c ≤ t`. -/
def IsBoundedDistanceDecoder {n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (t : ℕ) (dec : (Fin n → F) → Option (Fin n → F)) : Prop :=
  ∀ (r c : Fin n → F), dec r = some c ↔ c ∈ C ∧ hammingDist r c ≤ t

/-- Definitional unfolding of `IsBoundedDistanceDecoder`. -/
theorem isBoundedDistanceDecoder_def {n : ℕ} {F : Type*} [DecidableEq F]
    (C : Set (Fin n → F)) (t : ℕ) (dec : (Fin n → F) → Option (Fin n → F)) :
    IsBoundedDistanceDecoder C t dec ↔
      ∀ (r c : Fin n → F), dec r = some c ↔ c ∈ C ∧ hammingDist r c ≤ t :=
  Iff.rfl

/-- Characterization of `IsBoundedDistanceDecoder.eq_some_iff`. -/
theorem IsBoundedDistanceDecoder.eq_some_iff {n : ℕ} {F : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {t : ℕ} {dec : (Fin n → F) → Option (Fin n → F)}
    (hdec : IsBoundedDistanceDecoder C t dec) (r c : Fin n → F) :
    dec r = some c ↔ c ∈ C ∧ hammingDist r c ≤ t :=
  hdec r c

/-- Characterization of decoding failure (`dec r = none`) for a bounded distance decoder. -/
theorem IsBoundedDistanceDecoder.eq_none_iff {n : ℕ} {F : Type*} [DecidableEq F]
    {C : Set (Fin n → F)} {t : ℕ} {dec : (Fin n → F) → Option (Fin n → F)}
    (hdec : IsBoundedDistanceDecoder C t dec) (r : Fin n → F) :
    dec r = none ↔ ∀ c ∈ C, t < hammingDist r c := by
  match h : dec r with
  | none =>
    simp only [true_iff]; intro c hc; by_contra hle
    have hsome : dec r = some c := (hdec r c).mpr ⟨hc, not_lt.mp hle⟩
    rw [h] at hsome; cases hsome
  | some c₀ =>
    simp only [reduceCtorEq, false_iff, not_forall, not_lt]
    obtain ⟨hc₀, hd₀⟩ := (hdec r c₀).mp h; exact ⟨c₀, hc₀, hd₀⟩

/-- When `2 * t + 1 ≤ C.hammingMinDist`, at most one codeword lies within Hamming distance `t` of
any received word `r`, so any two radius-`t` bounded distance decoders for `C` are equal. -/
theorem IsBoundedDistanceDecoder.unique_of_two_mul_add_one_le_hammingMinDist
    {n : ℕ} {F : Type*} [DecidableEq F] {C : Set (Fin n → F)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist)
    {dec₁ dec₂ : (Fin n → F) → Option (Fin n → F)}
    (h1 : IsBoundedDistanceDecoder C t dec₁) (h2 : IsBoundedDistanceDecoder C t dec₂) :
    dec₁ = dec₂ := by
  funext r
  match h_one : dec₁ r with
  | none => rw [(h2.eq_none_iff r).mpr ((h1.eq_none_iff r).mp h_one)]
  | some c₁ =>
    obtain ⟨hc₁, hd₁⟩ := (h1 r c₁).mp h_one
    match h_two : dec₂ r with
    | none => exfalso; exact not_lt.mpr hd₁ ((h2.eq_none_iff r).mp h_two c₁ hc₁)
    | some c₂ =>
      obtain ⟨hc₂, hd₂⟩ := (h2 r c₂).mp h_two
      congr 1; by_contra hne
      have hmin := Set.hammingMinDist_le hc₁ hc₂ hne
      have htri := hammingDist_triangle c₁ r c₂
      rw [hammingDist_comm c₁ r] at htri; omega

/-- Existence of a radius-`t` bounded distance decoder over a finite alphabet whenever
`2 * t + 1 ≤ C.hammingMinDist`. -/
theorem exists_isBoundedDistanceDecoder_of_two_mul_add_one_le_hammingMinDist
    {n : ℕ} {F : Type*} [Finite F] [DecidableEq F] {C : Set (Fin n → F)} {t : ℕ}
    (hd : 2 * t + 1 ≤ C.hammingMinDist) :
    ∃ dec : (Fin n → F) → Option (Fin n → F), IsBoundedDistanceDecoder C t dec := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let ballCw (r : Fin n → F) : Finset (Fin n → F) :=
    Finset.univ.filter fun c ↦ c ∈ C ∧ hammingDist r c ≤ t
  refine ⟨fun r ↦ (ballCw r).toList.head?, fun r c ↦ ?_⟩
  constructor
  · intro h; have hmem := List.mem_of_head? h
    rw [Finset.mem_toList, Finset.mem_filter] at hmem; exact hmem.2
  · rintro ⟨hc, hdc⟩
    have hsub : (ballCw r : Set (Fin n → F)).Subsingleton := by
      intro c₁ hc₁ c₂ hc₂; rw [Finset.mem_coe, Finset.mem_filter] at hc₁ hc₂
      by_contra hne
      have hmin := Set.hammingMinDist_le hc₁.2.1 hc₂.2.1 hne
      have htri := hammingDist_triangle c₁ r c₂
      rw [hammingDist_comm c₁ r] at htri; omega
    have hc_mem : c ∈ ballCw r := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hdc⟩
    have heq : ballCw r = {c} :=
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hc_mem, fun x hx ↦ hsub hx hc_mem⟩
    simp [heq]

end BoundedDistanceDecoding

/-! ### 3. Combinatorial BDD Error and Miscorrection Probabilities -/

section CombinatorialBDD

/-- Candidate codeword weight `α = i - δ + 2j - z + 1` in the combinatorial BDD error and
miscorrection expansion. -/
def deAlpha (i : ℕ) (delta j z : ℤ) : ℤ :=
  (i : ℤ) - delta + 2 * j - z + 1

/-- Definitional unfolding of `deAlpha`. -/
theorem deAlpha_def (i : ℕ) (delta j z : ℤ) :
    deAlpha i delta j z = (i : ℤ) - delta + 2 * j - z + 1 :=
  rfl

/-- Indicator `1` if `n - α - 1 ≥ δ - j - 1` and `0` otherwise. -/
def deAlphaIndicator (n i : ℕ) (delta j z : ℤ) : ℝ :=
  if (n : ℤ) - deAlpha i delta j z - 1 ≥ delta - j - 1 then 1 else 0

/-- Definitional unfolding of `deAlphaIndicator`. -/
theorem deAlphaIndicator_def (n i : ℕ) (delta j z : ℤ) :
    deAlphaIndicator n i delta j z =
      if (n : ℤ) - deAlpha i delta j z - 1 ≥ delta - j - 1 then 1 else 0 :=
  rfl

/-- Characterization of when `deAlphaIndicator` equals `1`. -/
@[simp]
theorem deAlphaIndicator_eq_one_iff (n i : ℕ) (delta j z : ℤ) :
    deAlphaIndicator n i delta j z = 1 ↔ (n : ℤ) - deAlpha i delta j z - 1 ≥ delta - j - 1 := by
  rw [deAlphaIndicator_def]; split_ifs with h <;> simp [h]

/-- Characterization of when `deAlphaIndicator` equals `0`. -/
@[simp]
theorem deAlphaIndicator_eq_zero_iff (n i : ℕ) (delta j z : ℤ) :
    deAlphaIndicator n i delta j z = 0 ↔ ¬ ((n : ℤ) - deAlpha i delta j z - 1 ≥ delta - j - 1) := by
  rw [deAlphaIndicator_def]; split_ifs with h <;> simp [h]

/-- Combinatorial weight factor `F_α` in the BDD symbol error and miscorrection probabilities,
guarded on nonnegativity and binomial range bounds so integer casts never truncate. -/
def deCombinatorialFactor (q n i : ℕ) (delta j z : ℤ) : ℝ :=
  let alpha := deAlpha i delta j z
  if 0 ≤ j ∧ j ≤ alpha ∧ 0 ≤ z ∧ z ≤ j ∧
      0 ≤ delta - j - 1 ∧ delta - j - 1 ≤ (n : ℤ) - alpha - 1 then
    ((alpha.toNat.choose (alpha - j).toNat * j.toNat.choose z.toNat *
        (n - alpha.toNat - 1).choose (delta - j - 1).toNat : ℕ) : ℝ) *
      ((q : ℝ) - 2) ^ z.toNat * ((q : ℝ) - 1) ^ (delta - j - 1).toNat /
      (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i)
  else 0

/-- Definitional unfolding of `deCombinatorialFactor`. -/
theorem deCombinatorialFactor_def (q n i : ℕ) (delta j z : ℤ) :
    deCombinatorialFactor q n i delta j z =
      let alpha := deAlpha i delta j z
      if 0 ≤ j ∧ j ≤ alpha ∧ 0 ≤ z ∧ z ≤ j ∧
          0 ≤ delta - j - 1 ∧ delta - j - 1 ≤ (n : ℤ) - alpha - 1 then
        ((alpha.toNat.choose (alpha - j).toNat * j.toNat.choose z.toNat *
            (n - alpha.toNat - 1).choose (delta - j - 1).toNat : ℕ) : ℝ) *
          ((q : ℝ) - 2) ^ z.toNat * ((q : ℝ) - 1) ^ (delta - j - 1).toNat /
          (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i)
      else 0 :=
  rfl

/-- Evaluation of `deCombinatorialFactor` on natural-number indices within the valid combinatorial
support range. -/
theorem deCombinatorialFactor_of_valid (q n i delta j z : ℕ)
    (hj : (j : ℤ) ≤ deAlpha i delta j z) (hz : z ≤ j)
    (hdj : j + 1 ≤ delta)
    (hind : (delta : ℤ) - j - 1 ≤ (n : ℤ) - deAlpha i delta j z - 1) :
    deCombinatorialFactor q n i delta j z =
      (((deAlpha i delta j z).toNat.choose ((deAlpha i delta j z).toNat - j) *
          j.choose z * (n - (deAlpha i delta j z).toNat - 1).choose (delta - j - 1) : ℕ) : ℝ) *
        ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1) /
        (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) := by
  have hcond : (0 : ℤ) ≤ j ∧ (j : ℤ) ≤ deAlpha i delta j z ∧ (0 : ℤ) ≤ z ∧ (z : ℤ) ≤ j ∧
      0 ≤ (delta : ℤ) - j - 1 ∧ (delta : ℤ) - j - 1 ≤ (n : ℤ) - deAlpha i delta j z - 1 :=
    ⟨Int.natCast_nonneg j, hj, Int.natCast_nonneg z, Int.ofNat_le.mpr hz, by omega, hind⟩
  have ha0 : 0 ≤ deAlpha i delta j z := (Int.natCast_nonneg j).trans hj
  rw [deCombinatorialFactor_def, ite_eq_left hcond,
    show (deAlpha i delta j z - (j : ℤ)).toNat = (deAlpha i delta j z).toNat - j by omega,
    Int.toNat_natCast, Int.toNat_natCast,
    show ((delta : ℤ) - (j : ℤ) - 1).toNat = delta - j - 1 by omega]

/-- Post-BDD symbol error probability `P_n(i)` when the selected symbol was initially in error
and `i` other symbols among the remaining `n - 1` positions are in error. -/
def bddErrSymbolProb (q n t : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  if t ≤ i then
    1 - ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
      let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
      deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
        (((n : ℝ) - (alpha : ℝ)) / (n : ℝ)) * A alpha.toNat *
        deCombinatorialFactor q n i (delta : ℤ) (j : ℤ) (z : ℤ)
  else 0

/-- Definitional unfolding of `bddErrSymbolProb`. -/
theorem bddErrSymbolProb_def (q n t : ℕ) (A : ℕ → ℝ) (i : ℕ) :
    bddErrSymbolProb q n t A i =
      if t ≤ i then
        1 - ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
          let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
          deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
            (((n : ℝ) - (alpha : ℝ)) / (n : ℝ)) * A alpha.toNat *
            deCombinatorialFactor q n i (delta : ℤ) (j : ℤ) (z : ℤ)
      else 0 :=
  rfl

/-- When `i < t`, `i + 1 ≤ t` errors are always corrected by radius-`t` BDD, so
`bddErrSymbolProb q n t A i = 0`. -/
@[simp]
theorem bddErrSymbolProb_of_lt (q n t : ℕ) (A : ℕ → ℝ) {i : ℕ} (hi : i < t) :
    bddErrSymbolProb q n t A i = 0 := by
  rw [bddErrSymbolProb_def, ite_eq_right (not_le.mpr hi)]

/-- Post-BDD symbol miscorrection probability `\bar{P}_n(i)` when the selected symbol was
initially error-free and `i` symbols among the remaining `n - 1` positions are in error. -/
def bddMiscorrSymbolProb (q n t : ℕ) (A : ℕ → ℝ) (i : ℕ) : ℝ :=
  if t + 1 ≤ i then
    ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
      let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
      deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
        (((alpha : ℝ) + 1) / (n : ℝ)) * A (alpha.toNat + 1) *
        deCombinatorialFactor q n i (delta : ℤ) (j : ℤ) (z : ℤ)
  else 0

/-- Definitional unfolding of `bddMiscorrSymbolProb`. -/
theorem bddMiscorrSymbolProb_def (q n t : ℕ) (A : ℕ → ℝ) (i : ℕ) :
    bddMiscorrSymbolProb q n t A i =
      if t + 1 ≤ i then
        ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
          let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
          deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
            (((alpha : ℝ) + 1) / (n : ℝ)) * A (alpha.toNat + 1) *
            deCombinatorialFactor q n i (delta : ℤ) (j : ℤ) (z : ℤ)
      else 0 :=
  rfl

/-- When `i ≤ t`, `i` errors are always corrected by radius-`t` BDD, so
`bddMiscorrSymbolProb q n t A i = 0`. -/
@[simp]
theorem bddMiscorrSymbolProb_of_le (q n t : ℕ) (A : ℕ → ℝ) {i : ℕ} (hi : i ≤ t) :
    bddMiscorrSymbolProb q n t A i = 0 := by
  rw [bddMiscorrSymbolProb_def, ite_eq_right (by omega)]

/-!
#### Finite-field combinatorial counting proof for `bddErrSymbolProb` and `bddMiscorrSymbolProb`
-/

/-- Number of nonzero coordinates of `r : Fin n → F` away from coordinate `0`. -/
def offZeroWeight {n : ℕ} [NeZero n] {F : Type*} [Zero F] [DecidableEq F] (r : Fin n → F) : ℕ :=
  ((Finset.univ.erase (0 : Fin n)).filter fun k ↦ r k ≠ 0).card

/-- Conditioned received words in `Fin n → F` where coordinate `0` is nonzero and `i` of the
remaining `n - 1` coordinates are nonzero. -/
def bddErrCondWords (n : ℕ) [NeZero n] (F : Type*) [Fintype F] [Zero F] [DecidableEq F] (i : ℕ) :
    Finset (Fin n → F) :=
  Finset.univ.filter fun r ↦ r 0 ≠ 0 ∧ offZeroWeight r = i

/-- Conditioned received words in `Fin n → F` where coordinate `0` is zero and `i` of the
remaining `n - 1` coordinates are nonzero. -/
def bddMiscorrCondWords (n : ℕ) [NeZero n] (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (i : ℕ) : Finset (Fin n → F) :=
  Finset.univ.filter fun r ↦ r 0 = 0 ∧ offZeroWeight r = i

/-- Words in `bddErrCondWords n F i` whose coordinate `0` is decoded erroneously (not to `0`). -/
def bddErrDecodedWords (n : ℕ) [NeZero n] (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (dec : (Fin n → F) → Option (Fin n → F)) (i : ℕ) : Finset (Fin n → F) :=
  (bddErrCondWords n F i).filter fun r ↦ (dec r).map (· 0) ≠ some 0

/-- Words in `bddMiscorrCondWords n F i` whose coordinate `0` is decoded erroneously (miscorrected
to a nonzero symbol). -/
def bddMiscorrDecodedWords (n : ℕ) [NeZero n] (F : Type*) [Fintype F] [Zero F] [DecidableEq F]
    (dec : (Fin n → F) → Option (Fin n → F)) (i : ℕ) : Finset (Fin n → F) :=
  (bddMiscorrCondWords n F i).filter fun r ↦ ∃ c, dec r = some c ∧ c 0 ≠ 0

private def finHeadTailEquiv (n : ℕ) [NeZero n] (F : Type*) :
    (Fin n → F) ≃ F × ({k : Fin n // k ≠ 0} → F) where
  toFun r := (r 0, fun k ↦ r k.1)
  invFun p k := if hk : k = 0 then p.1 else p.2 ⟨k, hk⟩
  left_inv r := by ext k; by_cases hk : k = 0 <;> simp [hk]
  right_inv p := by
    ext
    · simp
    · rename_i k
      simp [k.2]

private lemma card_fin_ne_zero (n : ℕ) [NeZero n] :
    Fintype.card {k : Fin n // k ≠ 0} = n - 1 := by
  have h : (Finset.univ.filter fun k : Fin n ↦ k ≠ 0) = Finset.univ.erase 0 := by
    ext k; simp [and_comm]
  rw [Fintype.card_subtype, h, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin]

private lemma offZeroWeight_eq_hammingNorm_snd {n : ℕ} [NeZero n] {F : Type*}
    [Zero F] [DecidableEq F] (r : Fin n → F) :
    offZeroWeight r = hammingNorm ((finHeadTailEquiv n F r).2) := by
  rw [offZeroWeight, hammingNorm]
  refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_erase.mp (Finset.mem_filter.mp hk).1).1⟩)
    (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩)
    (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
  intro k hk
  exact ⟨k.1, Finset.mem_filter.mpr
    ⟨Finset.mem_erase.mpr ⟨k.2, Finset.mem_univ _⟩, (Finset.mem_filter.mp hk).2⟩,
    Subtype.ext rfl⟩

private lemma hammingDist_eq_one_add_snd {n : ℕ} [NeZero n] {F : Type*} [DecidableEq F]
    {r c : Fin n → F} (h0 : r 0 ≠ c 0) :
    hammingDist r c =
      1 + hammingDist ((finHeadTailEquiv n F r).2) ((finHeadTailEquiv n F c).2) := by
  rw [hammingDist, hammingDist, ← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin n ↦ r k ≠ c k) (fun k ↦ k = 0)]
  congr 1
  · have hsing : ((Finset.univ.filter fun k : Fin n ↦ r k ≠ c k).filter fun k ↦ k = 0) = {0} := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨h0, rfl⟩⟩
    simp [hsing]
  · refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
      (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
    intro k hk
    exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, k.2⟩, Subtype.ext rfl⟩

private lemma hammingNorm_eq_ite_add_offZeroWeight {n : ℕ} [NeZero n] {F : Type*}
    [Zero F] [DecidableEq F] (r : Fin n → F) :
    hammingNorm r = (if r 0 = 0 then 0 else 1) + offZeroWeight r := by
  rw [hammingNorm, ← Finset.card_filter_add_card_filter_not
    (s := Finset.univ.filter fun k : Fin n ↦ r k ≠ 0) (fun k ↦ k = 0)]
  congr 1
  · by_cases hr0 : r 0 = 0
    · have hemp : ((Finset.univ.filter fun k : Fin n ↦ r k ≠ 0).filter fun k ↦ k = 0) = ∅ := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; rintro hne rfl; exact hne hr0
      simp [hr0, hemp]
    · have hsing : ((Finset.univ.filter fun k : Fin n ↦ r k ≠ 0).filter fun k ↦ k = 0) = {0} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ h.2, by rintro rfl; exact ⟨hr0, rfl⟩⟩
      simp [hr0, hsing]
  · simp only [offZeroWeight, Finset.filter_filter, ne_eq]
    congr 1; ext k; simp [and_comm]

private lemma card_bddErrCondWords {n q : ℕ} [NeZero n] {F : Type*} [Fintype F]
    [Zero F] [DecidableEq F] (hq : Fintype.card F = q) (i : ℕ) :
    (bddErrCondWords n F i).card = (q - 1) * ((n - 1).choose i * (q - 1) ^ i) := by
  let ι := {k : Fin n // k ≠ 0}
  have hbij : (bddErrCondWords n F i).card =
      ((Finset.univ.erase (0 : F)) ×ˢ TauCeti.weightShell ι F i).card := by
    refine Finset.card_bij (fun r _ ↦ finHeadTailEquiv n F r) ?_
      (fun _ _ _ _ h ↦ (finHeadTailEquiv n F).injective h) ?_
    · intro r hr; simp only [bddErrCondWords, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [Finset.mem_product, Finset.mem_erase, TauCeti.mem_weightShell,
        ← offZeroWeight_eq_hammingNorm_snd]; exact ⟨⟨hr.1, Finset.mem_univ _⟩, hr.2⟩
    · intro p hp; rw [Finset.mem_product, Finset.mem_erase, TauCeti.mem_weightShell] at hp
      refine ⟨(finHeadTailEquiv n F).symm p, ?_, (finHeadTailEquiv n F).apply_symm_apply p⟩
      simp only [bddErrCondWords, Finset.mem_filter, Finset.mem_univ, true_and,
        offZeroWeight_eq_hammingNorm_snd, Equiv.apply_symm_apply]
      exact ⟨by simpa [finHeadTailEquiv] using hp.1.1, hp.2⟩
  rw [hbij, Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    TauCeti.card_weightShell, card_fin_ne_zero n, hq]

private lemma card_bddMiscorrCondWords {n q : ℕ} [NeZero n] {F : Type*} [Fintype F]
    [Zero F] [DecidableEq F] (hq : Fintype.card F = q) (i : ℕ) :
    (bddMiscorrCondWords n F i).card = (n - 1).choose i * (q - 1) ^ i := by
  let ι := {k : Fin n // k ≠ 0}
  have hbij : (bddMiscorrCondWords n F i).card = (TauCeti.weightShell ι F i).card := by
    refine Finset.card_bij (fun r _ ↦ (finHeadTailEquiv n F r).2) ?_ ?_ ?_
    · intro r hr
      simp only [bddMiscorrCondWords, Finset.mem_filter, Finset.mem_univ, true_and] at hr
      rw [TauCeti.mem_weightShell, ← offZeroWeight_eq_hammingNorm_snd]; exact hr.2
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [bddMiscorrCondWords, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      apply (finHeadTailEquiv n F).injective; ext
      · change r₁ 0 = r₂ 0; rw [hr₁.1, hr₂.1]
      · exact congrFun h _
    · intro v hv; rw [TauCeti.mem_weightShell] at hv
      refine ⟨(finHeadTailEquiv n F).symm (0, v), ?_, by ext k; simp [finHeadTailEquiv, k.2]⟩
      simp only [bddMiscorrCondWords, Finset.mem_filter, Finset.mem_univ, true_and,
        offZeroWeight_eq_hammingNorm_snd, Equiv.apply_symm_apply]
      exact ⟨by simp [finHeadTailEquiv], hv⟩
  rw [hbij, TauCeti.card_weightShell, card_fin_ne_zero n, hq]

private lemma pairwiseDisjoint_bddFiberC {n t : ℕ} {F : Type*} [Finite F] [DecidableEq F]
    {C : Set (Fin n → F)} (hd : 2 * t + 1 ≤ C.hammingMinDist)
    (base : Finset (Fin n → F)) (S : Set (Fin n → F)) (hSC : S ⊆ C) :
    S.PairwiseDisjoint fun c ↦
      (Finset.Icc 1 t).biUnion fun delta ↦ base.filter fun r ↦ hammingDist r c = delta := by
  let _ := Fintype.ofFinite F
  intro c₁ hc₁ c₂ hc₂ hne; rw [Function.onFun, Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨d₁, hd₁, hr₁'⟩ := Finset.mem_biUnion.mp hr₁
  obtain ⟨d₂, hd₂, hr₂'⟩ := Finset.mem_biUnion.mp hr₂
  simp only [Finset.mem_filter] at hr₁' hr₂'
  exact hne (TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
    (C := C) hd (hSC hc₁) (hSC hc₂)
    (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c₁ ▸ hr₁'.2 ▸ (Finset.mem_Icc.mp hd₁).2))
    (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c₂ ▸ hr₂'.2 ▸ (Finset.mem_Icc.mp hd₂).2)))

private lemma pairwiseDisjoint_weightPartition {n t : ℕ} {F : Type*} [Finite F]
    [Zero F] [DecidableEq F] {C : Set (Fin n → F)} (hd : 2 * t + 1 ≤ C.hammingMinDist)
    (base : Finset (Fin n → F)) (Cw : ℕ → Finset (Fin n → F))
    (hCw : ∀ w c, c ∈ Cw w → c ∈ C ∧ hammingNorm c = w) (W : Set ℕ) :
    W.PairwiseDisjoint fun w ↦
      (Cw w).biUnion fun c ↦ (Finset.Icc 1 t).biUnion fun delta ↦
        base.filter fun r ↦ hammingDist r c = delta := by
  let _ := Fintype.ofFinite F
  intro w₁ _ w₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
  intro r hr₁ hr₂
  obtain ⟨c₁, hc₁, hr₁'⟩ := Finset.mem_biUnion.mp hr₁
  obtain ⟨c₂, hc₂, hr₂'⟩ := Finset.mem_biUnion.mp hr₂
  obtain ⟨d₁, hd₁, hr₁''⟩ := Finset.mem_biUnion.mp hr₁'
  obtain ⟨d₂, hd₂, hr₂''⟩ := Finset.mem_biUnion.mp hr₂'
  simp only [Finset.mem_filter] at hr₁'' hr₂''
  have heq : c₁ = c₂ :=
    TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
      (C := C) hd (hCw w₁ c₁ hc₁).1 (hCw w₂ c₂ hc₂).1
      (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c₁ ▸ hr₁''.2 ▸ (Finset.mem_Icc.mp hd₁).2))
      (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c₂ ▸ hr₂''.2 ▸ (Finset.mem_Icc.mp hd₂).2))
  subst heq; exact hne ((hCw w₁ c₁ hc₁).2.symm.trans (hCw w₂ c₁ hc₂).2)

/-- Fiber count on `{k : Fin n // k ≠ 0}` around a fixed reference word `c₀` with support size
`hammingNorm c₀`, counting `v` with `hammingDist v c₀ = d'` and `hammingNorm v = i`. -/
private lemma card_fiber_on_tail {n q : ℕ} [NeZero n] {F : Type*} [Fintype F]
    [Zero F] [DecidableEq F] (hq : Fintype.card F = q)
    (c₀ : {k : Fin n // k ≠ 0} → F) (d' i : ℕ) (hdi : d' ≤ i) :
    ((Finset.univ.filter fun v : {k : Fin n // k ≠ 0} → F ↦
        hammingDist v c₀ = d' ∧ hammingNorm v = i).card : ℝ) =
      ∑ j ∈ Finset.range (d' + 1), ∑ z ∈ Finset.range (j + 1),
        let alpha : ℤ := (i : ℤ) - ((d' : ℤ) + 1) + 2 * (j : ℤ) - (z : ℤ) + 1
        (if (n : ℤ) - alpha - 1 ≥ (d' : ℤ) - (j : ℤ) then 1 else 0) *
          (if (hammingNorm c₀ : ℤ) = alpha then 1 else 0) *
          (((hammingNorm c₀).choose (hammingNorm c₀ - j) * j.choose z *
            (n - hammingNorm c₀ - 1).choose (d' - j) : ℕ) : ℝ) *
          ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (d' - j) := by
  classical
  let ι := {k : Fin n // k ≠ 0}
  let S : Finset ι := Finset.univ.filter fun k ↦ c₀ k ≠ 0
  let T : Finset ι := Finset.univ.filter fun k ↦ c₀ k = 0
  have hS_card : S.card = hammingNorm c₀ := rfl
  have hST_disj : Disjoint S T := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h1 h2
  have hST_union : S ∪ T = Finset.univ := by
    ext k; simp only [S, T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]; exact ne_or_eq (c₀ k) 0
  have hT_card : T.card = n - hammingNorm c₀ - 1 := by
    have hsum := Finset.card_union_of_disjoint hST_disj
    rw [hST_union, Finset.card_univ, card_fin_ne_zero n, hS_card] at hsum; omega
  let splitEquiv : (ι → F) ≃ (S → F) × (T → F) :=
    { toFun := fun v ↦ (fun k ↦ v k.1, fun k ↦ v k.1)
      invFun := fun p k ↦
        if hk : k ∈ S then p.1 ⟨k, hk⟩
        else p.2 ⟨k, (Finset.mem_union.mp (hST_union ▸ Finset.mem_univ k)).resolve_left hk⟩
      left_inv := fun v ↦ by ext k; by_cases hk : k ∈ S <;> simp [hk]
      right_inv := fun p ↦ by
        ext
        · rename_i k; simp [k.2]
        · rename_i k
          have hk : k.1 ∉ S := fun h ↦ Finset.disjoint_left.mp hST_disj h k.2
          simp [hk] }
  have hsplit_filter (P : ι → F → Prop) [∀ k x, Decidable (P k x)] (v : ι → F) :
      (Finset.univ.filter fun k : ι ↦ P k (v k)).card =
        (Finset.univ.filter fun k : S ↦ P k.1 (v k.1)).card +
        (Finset.univ.filter fun k : T ↦ P k.1 (v k.1)).card := by
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun k : ι ↦ P k (v k)) (fun k ↦ k ∈ S)]
    congr 1
    · refine Finset.card_bij (fun k hk ↦ ⟨k, (Finset.mem_filter.mp hk).2⟩)
        (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
      intro k hk; exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, k.2⟩, Subtype.ext rfl⟩
    · refine Finset.card_bij (fun k hk ↦ ⟨k,
        (Finset.mem_union.mp (hST_union ▸ Finset.mem_univ k)).resolve_left
          (Finset.mem_filter.mp hk).2⟩)
        (fun _ hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp (Finset.mem_filter.mp hk).1).2⟩)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h) ?_
      intro k hk
      have hkS : k.1 ∉ S := fun h ↦ Finset.disjoint_left.mp hST_disj h k.2
      exact ⟨k.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2⟩, hkS⟩, Subtype.ext rfl⟩
  have hdist_split (v : ι → F) :
      hammingDist v c₀ =
        (Finset.univ.filter fun k : S ↦ v k.1 ≠ c₀ k.1).card +
        (Finset.univ.filter fun k : T ↦ v k.1 ≠ 0).card := by
    rw [hammingDist, hsplit_filter (fun k x ↦ x ≠ c₀ k) v]; congr 2
    ext k; have hkT : c₀ k.1 = 0 := (Finset.mem_filter.mp k.2).2; simp [hkT]
  have hnorm_split (v : ι → F) :
      hammingNorm v =
        (Finset.univ.filter fun k : S ↦ v k.1 ≠ 0).card +
        (Finset.univ.filter fun k : T ↦ v k.1 ≠ 0).card := by
    rw [hammingNorm, hsplit_filter (fun _ x ↦ x ≠ 0) v]
  have hcount_S (j z : ℕ) (hj : j ≤ hammingNorm c₀) :
      ((Finset.univ.filter fun u : S → F ↦
        (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1).card = j ∧
        (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0).card = z).card : ℝ) =
        ((hammingNorm c₀).choose (hammingNorm c₀ - j) * j.choose z : ℕ) *
          ((q : ℝ) - 2) ^ z := by
    rw [Nat.choose_symm hj]
    by_cases hz : z ≤ j
    · let box (M Z : Finset S) : Finset (S → F) :=
        Fintype.piFinset fun k : S ↦
          if k ∈ Z then (Finset.univ.erase (0 : F)).erase (c₀ k.1)
          else if k ∈ M then {0} else {c₀ k.1}
      have hbox_card {M Z : Finset S} (hZ : Z.card = z) :
          (box M Z).card = (q - 2) ^ z := by
        rw [Fintype.card_piFinset]
        have hterm (k : S) :
            (if k ∈ Z then (Finset.univ.erase (0 : F)).erase (c₀ k.1)
             else if k ∈ M then {0} else {c₀ k.1}).card = if k ∈ Z then q - 2 else 1 := by
          split_ifs with hkZ hkM
          · have hc0 : c₀ k.1 ≠ 0 := (Finset.mem_filter.mp k.2).2
            rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hc0, Finset.mem_univ _⟩),
              Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq]
            omega
          · simp
          · simp
        simp_rw [hterm, Finset.prod_ite, Finset.prod_const, one_pow, mul_one]
        have hfilt : (Finset.univ.filter fun k : S ↦ k ∈ Z) = Z := by ext k; simp
        rw [hfilt, hZ]
      have hbox_mem_M {M Z : Finset S} (hZM : Z ⊆ M) {u : S → F} (hu : u ∈ box M Z) (k : S) :
          u k ≠ c₀ k.1 ↔ k ∈ M := by
        have huk := Fintype.mem_piFinset.mp hu k
        have hc0 : c₀ k.1 ≠ 0 := (Finset.mem_filter.mp k.2).2
        split_ifs at huk with hkZ hkM
        · exact ⟨fun _ ↦ hZM hkZ, fun _ ↦ (Finset.mem_erase.mp huk).1⟩
        · rw [Finset.mem_singleton] at huk
          exact ⟨fun _ ↦ hkM, fun _ ↦ huk.symm ▸ hc0.symm⟩
        · rw [Finset.mem_singleton] at huk
          exact ⟨fun h ↦ absurd huk h, fun h ↦ absurd h hkM⟩
      have hbox_mem_Z {M Z : Finset S} {u : S → F} (hu : u ∈ box M Z) (k : S) :
          (u k ≠ c₀ k.1 ∧ u k ≠ 0) ↔ k ∈ Z := by
        have huk := Fintype.mem_piFinset.mp hu k
        split_ifs at huk with hkZ hkM
        · have h1 := Finset.mem_erase.mp huk; have h0 := Finset.mem_erase.mp h1.2
          exact ⟨fun _ ↦ hkZ, fun _ ↦ ⟨h1.1, h0.1⟩⟩
        · rw [Finset.mem_singleton] at huk
          exact ⟨fun h ↦ absurd huk h.2, fun h ↦ absurd h hkZ⟩
        · rw [Finset.mem_singleton] at huk
          exact ⟨fun h ↦ absurd huk h.1, fun h ↦ absurd h hkZ⟩
      have hpart_S :
          (Finset.univ.filter fun u : S → F ↦
            (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1).card = j ∧
            (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0).card = z) =
          ((Finset.univ : Finset S).powersetCard j).biUnion fun M ↦
            (M.powersetCard z).biUnion fun Z ↦ box M Z := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_powersetCard, Finset.subset_univ]
        constructor
        · rintro ⟨huM, huZ⟩
          refine ⟨Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1, huM,
            Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0,
            ⟨fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              (Finset.mem_filter.mp hk).2.1⟩, huZ⟩, ?_⟩
          rw [Fintype.mem_piFinset]; intro k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          split_ifs with hk1 hk2
          · exact Finset.mem_erase.mpr ⟨hk1.1, Finset.mem_erase.mpr ⟨hk1.2, Finset.mem_univ _⟩⟩
          · simp only [Finset.mem_singleton]; by_contra hu0; exact hk1 ⟨hk2, hu0⟩
          · simp only [Finset.mem_singleton]; by_contra huc; exact hk2 huc
        · rintro ⟨M, hM, Z, ⟨hZM, hZ⟩, hu⟩
          have hMeq : (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1) = M := by
            ext k; simp [hbox_mem_M hZM hu k]
          have hZeq : (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0) = Z := by
            ext k; simp [hbox_mem_Z hu k]
          rw [hMeq, hZeq]; exact ⟨hM, hZ⟩
      have hdisj_M :
          (((Finset.univ : Finset S).powersetCard j : Set (Finset S))).PairwiseDisjoint fun M ↦
            (M.powersetCard z).biUnion fun Z ↦ box M Z := by
        intro M₁ _ M₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂
        obtain ⟨Z₁, hZ₁, hu₁'⟩ := Finset.mem_biUnion.mp hu₁
        obtain ⟨Z₂, hZ₂, hu₂'⟩ := Finset.mem_biUnion.mp hu₂
        apply hne; ext k
        rw [← hbox_mem_M (Finset.mem_powersetCard.mp hZ₁).1 hu₁' k,
          ← hbox_mem_M (Finset.mem_powersetCard.mp hZ₂).1 hu₂' k]
      have hdisj_Z (M : Finset S) :
          ((M.powersetCard z : Set (Finset S))).PairwiseDisjoint (box M) := by
        intro Z₁ _ Z₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
        intro u hu₁ hu₂; apply hne; ext k
        rw [← hbox_mem_Z hu₁ k, ← hbox_mem_Z hu₂ k]
      rw [hpart_S, Finset.card_biUnion hdisj_M]
      simp_rw [Finset.card_biUnion (hdisj_Z _)]
      have hM_term (M : Finset S) (hM : M ∈ (Finset.univ : Finset S).powersetCard j) :
          (∑ Z ∈ M.powersetCard z, (box M Z).card) = j.choose z * (q - 2) ^ z := by
        have hZ_term (Z : Finset S) (hZ : Z ∈ M.powersetCard z) :
            (box M Z).card = (q - 2) ^ z := hbox_card (Finset.mem_powersetCard.mp hZ).2
        rw [Finset.sum_congr rfl hZ_term, Finset.sum_const, Finset.card_powersetCard,
          (Finset.mem_powersetCard.mp hM).2, smul_eq_mul]
      rw [Finset.sum_congr rfl hM_term, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_coe, hS_card, smul_eq_mul, ← mul_assoc]
      simp only [Nat.cast_mul, Nat.cast_pow]
      by_cases hq2 : 2 ≤ q
      · rw [Nat.cast_sub hq2, Nat.cast_ofNat]
      · have hS_emp : S = ∅ := by
          ext k; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            iff_false, not_ne_iff]
          have hsub : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp (by omega)
          exact Subsingleton.elim _ _
        have hj0 : j = 0 := by rw [← hS_card, hS_emp, Finset.card_empty] at hj; omega
        have hz0 : z = 0 := by omega
        subst hj0; subst hz0; simp
    · have hemp : (Finset.univ.filter fun u : S → F ↦
          (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1).card = j ∧
          (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0).card = z) = ∅ := by
        ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and]; rintro rfl _
        have hle : (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0).card ≤
            (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1).card :=
          Finset.card_le_card fun k hk ↦ Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
        omega
      rw [hemp, Nat.choose_eq_zero_of_lt (not_le.mp hz)]; simp
  let stepSet (j z : ℕ) : Finset (ι → F) :=
    Finset.univ.filter fun v : ι → F ↦
      hammingDist v c₀ = d' ∧ hammingNorm v = i ∧
      (Finset.univ.filter fun k : S ↦ v k.1 ≠ c₀ k.1).card = j ∧
      (Finset.univ.filter fun k : S ↦ v k.1 ≠ c₀ k.1 ∧ v k.1 ≠ 0).card = z
  have hpart_j :
      (Finset.univ.filter fun v : ι → F ↦ hammingDist v c₀ = d' ∧ hammingNorm v = i) =
        (Finset.range (d' + 1)).biUnion fun j ↦
          (Finset.range (j + 1)).biUnion fun z ↦ stepSet j z := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_range, stepSet]
    constructor
    · rintro ⟨hdv, hiv⟩
      let j₀ := (Finset.univ.filter fun k : S ↦ v k.1 ≠ c₀ k.1).card
      let z₀ := (Finset.univ.filter fun k : S ↦ v k.1 ≠ c₀ k.1 ∧ v k.1 ≠ 0).card
      have hj₀ : j₀ < d' + 1 := by have hle := hdist_split v; omega
      have hz₀ : z₀ < j₀ + 1 := by
        have hle : z₀ ≤ j₀ := Finset.card_le_card fun k hk ↦
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hk).2.1⟩
        omega
      exact ⟨j₀, hj₀, z₀, hz₀, hdv, hiv, rfl, rfl⟩
    · rintro ⟨j, _, z, _, hdv, hiv, _, _⟩; exact ⟨hdv, hiv⟩
  have hdisj_j :
      ((Finset.range (d' + 1) : Set ℕ)).PairwiseDisjoint fun j ↦
        (Finset.range (j + 1)).biUnion fun z ↦ stepSet j z := by
    intro j₁ _ j₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨_, _, hv₁'⟩ := Finset.mem_biUnion.mp hv₁
    obtain ⟨_, _, hv₂'⟩ := Finset.mem_biUnion.mp hv₂
    simp only [stepSet, Finset.mem_filter] at hv₁' hv₂'
    exact hne (hv₁'.2.2.2.1.symm.trans hv₂'.2.2.2.1)
  have hdisj_z (j : ℕ) : ((Finset.range (j + 1) : Set ℕ)).PairwiseDisjoint (stepSet j) := by
    intro z₁ _ z₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
    intro v hv₁ hv₂; simp only [stepSet, Finset.mem_filter] at hv₁ hv₂
    exact hne (hv₁.2.2.2.2.symm.trans hv₂.2.2.2.2)
  rw [hpart_j, Finset.card_biUnion hdisj_j, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j hj_mem ↦ ?_
  rw [Finset.card_biUnion (hdisj_z j), Nat.cast_sum]
  refine Finset.sum_congr rfl fun z hz_mem ↦ ?_
  have hj_le_d' : j ≤ d' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj_mem)
  have hz_le_j : z ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz_mem)
  have hS_norm_of_hj (u : S → F)
      (hju : (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1).card = j)
      (hzu : (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0).card = z) :
      (Finset.univ.filter fun k : S ↦ u k ≠ 0).card = (hammingNorm c₀ - j) + z := by
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset S)) (fun k : S ↦ u k ≠ c₀ k.1)
    have h1 : (Finset.univ.filter fun k : S ↦ ¬ u k ≠ c₀ k.1).card = hammingNorm c₀ - j := by
      rw [Finset.card_univ, Fintype.card_coe, hS_card, hju] at hpart; omega
    have h2 : (Finset.univ.filter fun k : S ↦ ¬ u k ≠ c₀ k.1) =
        (Finset.univ.filter fun k : S ↦ ¬ u k ≠ c₀ k.1 ∧ u k ≠ 0) := by
      ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_ne_iff]
      exact ⟨fun h ↦ ⟨h, h ▸ (Finset.mem_filter.mp k.2).2⟩, fun h ↦ h.1⟩
    have hpart2 := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun k : S ↦ u k ≠ 0) (fun k : S ↦ u k ≠ c₀ k.1)
    rw [← hpart2]
    have hleft : ((Finset.univ.filter fun k : S ↦ u k ≠ 0).filter
        fun k : S ↦ u k ≠ c₀ k.1).card = z := by
      rw [← hzu]; congr 1; ext k; simp [and_comm]
    have hright : ((Finset.univ.filter fun k : S ↦ u k ≠ 0).filter
        fun k : S ↦ ¬ u k ≠ c₀ k.1).card = hammingNorm c₀ - j := by
      rw [← h1, h2]; congr 1; ext k; simp [and_comm]
    omega
  have hstep_card : (stepSet j z).card =
      ((Finset.univ.filter fun u : S → F ↦
          (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1).card = j ∧
          (Finset.univ.filter fun k : S ↦ u k ≠ c₀ k.1 ∧ u k ≠ 0).card = z) ×ˢ
        (if (hammingNorm c₀ : ℤ) =
            (i : ℤ) - ((d' : ℤ) + 1) + 2 * (j : ℤ) - (z : ℤ) + 1 then
          TauCeti.weightShell T F (d' - j)
         else ∅)).card := by
    refine Finset.card_bij (fun v _ ↦ splitEquiv v) ?_
      (fun _ _ _ _ h ↦ splitEquiv.injective h) ?_
    · intro v hv; simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and] at hv
      obtain ⟨hdv, hiv, hjv, hzv⟩ := hv
      rw [hdist_split v] at hdv; rw [hnorm_split v] at hiv
      have hwT : (Finset.univ.filter fun k : T ↦ v k.1 ≠ 0).card = d' - j := by omega
      have hSn := hS_norm_of_hj (fun k : S ↦ v k.1) hjv hzv
      have hj_le_c : j ≤ hammingNorm c₀ := by
        have hle := Finset.card_filter_le (Finset.univ : Finset S) (fun k : S ↦ v k.1 ≠ c₀ k.1)
        rw [Finset.card_univ, Fintype.card_coe, hS_card, hjv] at hle; exact hle
      have halpha : (hammingNorm c₀ : ℤ) =
          (i : ℤ) - ((d' : ℤ) + 1) + 2 * (j : ℤ) - (z : ℤ) + 1 := by omega
      rw [Finset.mem_product, ite_eq_left halpha, TauCeti.mem_weightShell]
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjv, hzv⟩, hwT⟩
    · intro p hp; rw [Finset.mem_product] at hp; split_ifs at hp with halpha
      · rw [Finset.mem_filter, TauCeti.mem_weightShell] at hp
        refine ⟨splitEquiv.symm p, ?_, splitEquiv.apply_symm_apply p⟩
        simp only [stepSet, Finset.mem_filter, Finset.mem_univ, true_and]
        have hp1 : ∀ k : S, splitEquiv.symm p k.1 = p.1 k := fun k ↦ by simp [splitEquiv, k.2]
        have hp2 : ∀ k : T, splitEquiv.symm p k.1 = p.2 k := fun k ↦ by
          have hkS : k.1 ∉ S := fun h ↦ Finset.disjoint_left.mp hST_disj h k.2
          simp [splitEquiv, hkS]
        have hjv : (Finset.univ.filter fun k : S ↦ splitEquiv.symm p k.1 ≠ c₀ k.1).card = j := by
          simp_rw [hp1]; exact hp.1.2.1
        have hzv : (Finset.univ.filter fun k : S ↦
            splitEquiv.symm p k.1 ≠ c₀ k.1 ∧ splitEquiv.symm p k.1 ≠ 0).card = z := by
          simp_rw [hp1]; exact hp.1.2.2
        have hwT : (Finset.univ.filter fun k : T ↦ splitEquiv.symm p k.1 ≠ 0).card = d' - j := by
          simp_rw [hp2]; exact hp.2
        have hj_le_c : j ≤ hammingNorm c₀ := by omega
        have hSn : (Finset.univ.filter fun k : S ↦ splitEquiv.symm p k.1 ≠ 0).card =
            (hammingNorm c₀ - j) + z := by simp_rw [hp1]; exact hS_norm_of_hj p.1 hp.1.2.1 hp.1.2.2
        refine ⟨?_, ?_, hjv, hzv⟩
        · rw [hdist_split, hjv, hwT]; omega
        · rw [hnorm_split, hSn, hwT]; omega
      · simp at hp
  rw [hstep_card, Finset.card_product]
  have hn_pos : 1 ≤ n := NeZero.one_le
  have hq1 : 1 ≤ q := hq ▸ (@Fintype.card_pos F _ ⟨0⟩)
  split_ifs with halpha
  · have hj_le_c : j ≤ hammingNorm c₀ := by omega
    rw [Nat.cast_mul, hcount_S j z hj_le_c, TauCeti.card_weightShell, Fintype.card_coe, hT_card,
      hq]
    simp only [Nat.cast_mul, Nat.cast_pow]
    have hc₀_le : hammingNorm c₀ ≤ n - 1 := by
      simpa [card_fin_ne_zero n] using hammingNorm_le_card_fintype (x := c₀)
    rw [Nat.cast_sub hq1, Nat.cast_one]
    by_cases hT_le : d' - j ≤ n - hammingNorm c₀ - 1
    · have hind : (n : ℤ) - ((i : ℤ) - ((d' : ℤ) + 1) + 2 * (j : ℤ) - (z : ℤ) + 1) - 1 ≥
          (d' : ℤ) - (j : ℤ) := by
        rw [← halpha]; omega
      rw [ite_eq_left hind, ite_eq_left halpha]; ring
    · have hind : ¬ ((n : ℤ) - ((i : ℤ) - ((d' : ℤ) + 1) + 2 * (j : ℤ) - (z : ℤ) + 1) - 1 ≥
          (d' : ℤ) - (j : ℤ)) := by
        rw [← halpha]; omega
      rw [ite_eq_right hind, Nat.choose_eq_zero_of_lt (not_le.mp hT_le)]; simp
  · simp [halpha]

/-- Shared fiber cardinality around a codeword `c` for conditioned received words with
`r 0 ≠ c 0`. -/
private lemma card_bddFiberC_general {n q : ℕ} [NeZero n] {F : Type*} [Fintype F]
    [Zero F] [DecidableEq F] (hq : Fintype.card F = q) (i delta : ℕ)
    (base : Finset (Fin n → F)) (c : Fin n → F) (hd1 : 1 ≤ delta) (hdi : delta - 1 ≤ i)
    (hbase : ∀ r : Fin n → F, r ∈ base ↔
      r 0 ≠ c 0 ∧ (r 0 = 0 ↔ c 0 ≠ 0) ∧ offZeroWeight r = i) :
    ((base.filter fun r ↦ hammingDist r c = delta).card : ℝ) =
      (if c 0 = 0 then (q : ℝ) - 1 else 1) *
        ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
          let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
          deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
            (if (hammingNorm ((finHeadTailEquiv n F c).2) : ℤ) = alpha then 1 else 0) *
            (((hammingNorm ((finHeadTailEquiv n F c).2)).choose
                (hammingNorm ((finHeadTailEquiv n F c).2) - j) * j.choose z *
              (n - hammingNorm ((finHeadTailEquiv n F c).2) - 1).choose
                (delta - j - 1) : ℕ) : ℝ) *
            ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1) := by
  let c₀ := (finHeadTailEquiv n F c).2
  let headSet : Finset F := if c 0 = 0 then Finset.univ.erase (0 : F) else {0}
  let tailSet := Finset.univ.filter fun v : {k : Fin n // k ≠ 0} → F ↦
    hammingDist v c₀ = delta - 1 ∧ hammingNorm v = i
  have hbij : (base.filter fun r ↦ hammingDist r c = delta).card = (headSet ×ˢ tailSet).card := by
    refine Finset.card_bij (fun r _ ↦ finHeadTailEquiv n F r) ?_
      (fun _ _ _ _ h ↦ (finHeadTailEquiv n F).injective h) ?_
    · intro r hr
      rw [Finset.mem_filter, hbase] at hr
      rw [Finset.mem_product, Finset.mem_filter, ← offZeroWeight_eq_hammingNorm_snd]
      have hhead : r 0 ∈ headSet := by
        dsimp [headSet]; split_ifs with hc0
        · rw [Finset.mem_erase]; exact ⟨by rw [hc0] at hr; exact hr.1.1, Finset.mem_univ _⟩
        · rw [Finset.mem_singleton]; exact hr.1.2.1.mpr hc0
      have hdist : hammingDist r c = 1 + hammingDist ((finHeadTailEquiv n F r).2) c₀ :=
        hammingDist_eq_one_add_snd hr.1.1
      refine ⟨hhead, Finset.mem_univ _, ?_, hr.1.2.2⟩
      omega
    · intro p hp
      rw [Finset.mem_product, Finset.mem_filter] at hp
      refine ⟨(finHeadTailEquiv n F).symm p, ?_, (finHeadTailEquiv n F).apply_symm_apply p⟩
      rw [Finset.mem_filter, hbase, offZeroWeight_eq_hammingNorm_snd, Equiv.apply_symm_apply]
      have hr0 : (finHeadTailEquiv n F).symm p 0 = p.1 := by simp [finHeadTailEquiv]
      have hp1 : p.1 ≠ c 0 ∧ (p.1 = 0 ↔ c 0 ≠ 0) := by
        dsimp [headSet] at hp; split_ifs at hp with hc0
        · rw [Finset.mem_erase] at hp; rw [hc0]; exact ⟨hp.1.1, by simp [hp.1.1]⟩
        · rw [Finset.mem_singleton] at hp; rw [hp.1]; exact ⟨Ne.symm hc0, by simp [hc0]⟩
      have hdist : hammingDist ((finHeadTailEquiv n F).symm p) c =
          1 + hammingDist p.2 c₀ := by
        simpa [Equiv.apply_symm_apply] using
          hammingDist_eq_one_add_snd (r := (finHeadTailEquiv n F).symm p) (c := c)
            (by rw [hr0]; exact hp1.1)
      refine ⟨⟨by rw [hr0]; exact hp1.1, by rw [hr0]; exact hp1.2, hp.2.2.2⟩, ?_⟩
      omega
  rw [hbij, Finset.card_product, Nat.cast_mul]
  have hq1 : 1 ≤ q := hq ▸ (@Fintype.card_pos F _ ⟨0⟩)
  have hhead_card : (headSet.card : ℝ) = if c 0 = 0 then (q : ℝ) - 1 else 1 := by
    dsimp [headSet]; split_ifs with hc0
    · rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hq,
        Nat.cast_sub hq1, Nat.cast_one]
    · simp
  rw [hhead_card]; congr 1
  have htail := card_fiber_on_tail hq c₀ (delta - 1) i hdi
  rw [Nat.sub_add_cancel hd1] at htail; rw [htail]
  have hd_cast : ((delta - 1 : ℕ) : ℤ) = (delta : ℤ) - 1 := Int.ofNat_sub hd1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
  have hsub_nat : delta - 1 - j = delta - j - 1 := by omega
  have halpha_eq :
      (i : ℤ) - (((delta - 1 : ℕ) : ℤ) + 1) + 2 * (j : ℤ) - (z : ℤ) + 1 =
        deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ) := by rw [deAlpha_def, hd_cast]; ring
  rw [halpha_eq, hd_cast, deAlphaIndicator_def,
    show (delta : ℤ) - 1 - (j : ℤ) = (delta : ℤ) - (j : ℤ) - 1 by ring, hsub_nat]

/-- Exact combinatorial identity equating `bddErrSymbolProb q n t A i` to the fraction of
conditioned received words in `bddErrCondWords n F i` whose coordinate `0` is decoded erroneously
by a radius-`t` bounded distance decoder on a coordinate-symmetric linear code `C`. -/
theorem card_bddErrDecodedWords_div_eq_bddErrSymbolProb
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)}
    {dec : (Fin n → F) → Option (Fin n → F)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdec : IsBoundedDistanceDecoder (C : Set (Fin n → F)) t dec)
    [DecidablePred (· ∈ C)]
    (A : ℕ → ℝ)
    (hA0 : ∀ w ≤ n,
      ((Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ hammingNorm c = w ∧ c 0 = 0).card : ℝ) =
        (((n : ℝ) - (w : ℝ)) / (n : ℝ)) * A w) :
    ((bddErrDecodedWords n F dec i).card : ℝ) / ((bddErrCondWords n F i).card : ℝ) =
      bddErrSymbolProb q n t A i := by
  classical
  have hq2 : 2 ≤ q := hq ▸ Fintype.one_lt_card
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq2; linarith
  have hch_ne : (((n - 1).choose i : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
  have hcond_card : ((bddErrCondWords n F i).card : ℝ) =
      ((q : ℝ) - 1) * (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) := by
    rw [card_bddErrCondWords hq i, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hcond_pos : 0 < ((bddErrCondWords n F i).card : ℝ) := by
    rw [hcond_card]
    have hch : (0 : ℝ) < ((n - 1).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
    positivity
  by_cases hit : t ≤ i
  · let goodSet : Finset (Fin n → F) :=
      (bddErrCondWords n F i).filter fun r ↦ (dec r).map (· 0) = some 0
    have hcomp : (bddErrDecodedWords n F dec i).card + goodSet.card =
        (bddErrCondWords n F i).card := by
      simpa [bddErrDecodedWords, goodSet] using
        Finset.card_filter_add_card_filter_not (s := bddErrCondWords n F i)
          (fun r ↦ (dec r).map (· 0) ≠ some 0)
    have hgood_mem (r : Fin n → F) :
        r ∈ goodSet ↔ r ∈ bddErrCondWords n F i ∧
          ∃ c ∈ C, c 0 = 0 ∧ hammingDist r c ≤ t := by
      simp only [goodSet, Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      match h : dec r with
      | none =>
        simp only [Option.map_none, reduceCtorEq, false_iff, not_exists, not_and]
        intro c hc _ hdc; have hsome := (hdec r c).mpr ⟨hc, hdc⟩; rw [h] at hsome; cases hsome
      | some c =>
        obtain ⟨hc, hdc⟩ := (hdec r c).mp h
        simp only [Option.map_some, Option.some.injEq]
        refine ⟨fun hc0 ↦ ⟨c, hc, hc0, hdc⟩, ?_⟩
        rintro ⟨c', hc', hc'0, hdc'⟩
        have heq := TauCeti.eq_of_mem_hammingBall_of_two_mul_add_one_le_hammingMinDist
          (C := (C : Set (Fin n → F))) hd hc hc'
          (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c ▸ hdc))
          (TauCeti.mem_hammingBall.mpr (hammingDist_comm r c' ▸ hdc'))
        rwa [heq]
    let C0 (w : ℕ) : Finset (Fin n → F) :=
      Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingNorm c = w ∧ c 0 = 0
    let fiberC (c : Fin n → F) (delta : ℕ) : Finset (Fin n → F) :=
      (bddErrCondWords n F i).filter fun r ↦ hammingDist r c = delta
    have hgood_eq :
        goodSet = (Finset.range n).biUnion fun w ↦
          (C0 w).biUnion fun c ↦ (Finset.Icc 1 t).biUnion fun delta ↦ fiberC c delta := by
      ext r; rw [hgood_mem]
      simp only [Finset.mem_biUnion, Finset.mem_range, C0, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_Icc, fiberC]
      constructor
      · rintro ⟨hr, c, hc, hc0, hdc⟩
        have hn := NeZero.pos n
        have hw_lt : hammingNorm c < n := by
          rw [hammingNorm_eq_ite_add_offZeroWeight c, ite_eq_left hc0, zero_add,
            offZeroWeight_eq_hammingNorm_snd]
          have hle := hammingNorm_le_card_fintype (x := (finHeadTailEquiv n F c).2)
          rw [card_fin_ne_zero n] at hle; omega
        have hd_pos : 1 ≤ hammingDist r c := by
          have hr0 : r 0 ≠ 0 := (Finset.mem_filter.mp hr).2.1
          exact hammingDist_pos.mpr fun h ↦ hr0 (by rw [h, hc0])
        exact ⟨hammingNorm c, hw_lt, c, ⟨hc, rfl, hc0⟩, hammingDist r c, ⟨hd_pos, hdc⟩, hr, rfl⟩
      · rintro ⟨w, _, c, ⟨hc, _, hc0⟩, delta, ⟨_, hdt⟩, hr, hdist⟩
        exact ⟨hr, c, hc, hc0, hdist ▸ hdt⟩
    have hdisj_w := pairwiseDisjoint_weightPartition hd (bddErrCondWords n F i) C0
      (fun _ c hc ↦ ⟨(Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2.1⟩)
      (Finset.range n : Set ℕ)
    have hdisj_c (w : ℕ) := pairwiseDisjoint_bddFiberC hd (bddErrCondWords n F i) (C0 w)
      fun _ hc ↦ (Finset.mem_filter.mp hc).2.1
    have hdisj_d (c : Fin n → F) : ((Finset.Icc 1 t : Set ℕ)).PairwiseDisjoint (fiberC c) := by
      intro d₁ _ d₂ _ hne; change Disjoint (fiberC c d₁) (fiberC c d₂); rw [Finset.disjoint_left]
      intro r hr₁ hr₂; simp only [fiberC, Finset.mem_filter] at hr₁ hr₂
      exact hne (hr₁.2.symm.trans hr₂.2)
    have hgood_card :
        (goodSet.card : ℝ) =
          ∑ w ∈ Finset.range n, ∑ c ∈ C0 w, ∑ delta ∈ Finset.Icc 1 t,
            ((fiberC c delta).card : ℝ) := by
      rw [hgood_eq, Finset.card_biUnion hdisj_w, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.card_biUnion (hdisj_c w), Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.card_biUnion (hdisj_d c), Nat.cast_sum]
    have hinner (w : ℕ) (hw : w ∈ Finset.range n) :
        (∑ c ∈ C0 w, ∑ delta ∈ Finset.Icc 1 t, ((fiberC c delta).card : ℝ)) =
          (((n : ℝ) - (w : ℝ)) / (n : ℝ)) * A w * ((q : ℝ) - 1) *
            ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
              let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
              deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
                (if (w : ℤ) = alpha then 1 else 0) *
                ((w.choose (w - j) * j.choose z *
                  (n - w - 1).choose (delta - j - 1) : ℕ) : ℝ) *
                ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1) := by
      have hterm (c : Fin n → F) (hc : c ∈ C0 w) :
          (∑ delta ∈ Finset.Icc 1 t, ((fiberC c delta).card : ℝ)) =
            ((q : ℝ) - 1) *
              ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
                let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
                deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
                  (if (w : ℤ) = alpha then 1 else 0) *
                  ((w.choose (w - j) * j.choose z *
                    (n - w - 1).choose (delta - j - 1) : ℕ) : ℝ) *
                  ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1) := by
        simp only [C0, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hc₀_norm : hammingNorm ((finHeadTailEquiv n F c).2) = w := by
          have h := hammingNorm_eq_ite_add_offZeroWeight c
          rw [ite_eq_left hc.2.2, zero_add, offZeroWeight_eq_hammingNorm_snd, hc.2.1] at h
          exact h.symm
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun delta hdelta ↦ ?_
        have hd_mem := Finset.mem_Icc.mp hdelta
        dsimp only [fiberC]
        rw [card_bddFiberC_general hq i delta (bddErrCondWords n F i) c hd_mem.1 (by omega)
          (fun r ↦ by
            simp only [bddErrCondWords, Finset.mem_filter, Finset.mem_univ, true_and, hc.2.2]
            tauto),
          ite_eq_left hc.2.2, hc₀_norm]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        hA0 w (Nat.le_of_lt (Finset.mem_range.mp hw))]; ring
    have hgood_real :
        (goodSet.card : ℝ) =
          ((q : ℝ) - 1) * (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) *
            ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
              let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
              deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
                (((n : ℝ) - (alpha : ℝ)) / (n : ℝ)) * A alpha.toNat *
                deCombinatorialFactor q n i (delta : ℤ) (j : ℤ) (z : ℤ) := by
      rw [hgood_card, Finset.sum_congr rfl hinner]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun delta hdelta ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hd1 := (Finset.mem_Icc.mp hdelta).1; have hdt := (Finset.mem_Icc.mp hdelta).2
      have hj_lt := Finset.mem_range.mp hj
      have hz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
      let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
      have ha_pos : 1 ≤ alpha := by simp only [alpha, deAlpha_def]; omega
      have hja : (j : ℤ) ≤ alpha := by simp only [alpha, deAlpha_def]; omega
      have ha_toNat_cast : ((alpha.toNat : ℕ) : ℤ) = alpha := Int.toNat_of_nonneg (by omega)
      have ha_toNat_real : (alpha.toNat : ℝ) = (alpha : ℝ) := by exact_mod_cast ha_toNat_cast
      by_cases hind : (n : ℤ) - alpha - 1 ≥ (delta : ℤ) - (j : ℤ) - 1
      · have ha_lt_n : alpha.toNat < n := by omega
        rw [Finset.sum_eq_single alpha.toNat]
        · rw [ite_eq_left ha_toNat_cast, ha_toNat_real,
            deCombinatorialFactor_of_valid q n i delta j z hja hz_le (by omega) hind]
          have hden_ne : (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) ≠ 0 := by positivity
          field_simp [hden_ne, hch_ne]; ring
        · intro w _ hne; rw [ite_eq_right (fun h ↦ hne (by omega))]; ring
        · intro hnot; exact absurd (Finset.mem_range.mpr ha_lt_n) hnot
      · have hind0 : deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) = 0 :=
          (deAlphaIndicator_eq_zero_iff n i delta j z).mpr hind
        simp [hind0]
    have hcomp_real : ((bddErrDecodedWords n F dec i).card : ℝ) + (goodSet.card : ℝ) =
        ((bddErrCondWords n F i).card : ℝ) := by exact_mod_cast hcomp
    rw [bddErrSymbolProb_def, ite_eq_left hit]
    have hsub : ((bddErrDecodedWords n F dec i).card : ℝ) =
        ((bddErrCondWords n F i).card : ℝ) - (goodSet.card : ℝ) := by linarith
    have hcond_ne : ((q : ℝ) - 1) * (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) ≠ 0 := by
      rw [← hcond_card]; exact hcond_pos.ne'
    rw [hsub, hgood_real, hcond_card, ← mul_one_sub, mul_div_cancel_left₀ _ hcond_ne]
  · have hemp : bddErrDecodedWords n F dec i = ∅ := by
      ext r; simp only [bddErrDecodedWords, bddErrCondWords, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hr0, hoff⟩
      have hnorm : hammingNorm r ≤ t := by
        rw [hammingNorm_eq_ite_add_offZeroWeight r, ite_eq_right hr0, hoff]; omega
      have hsome : dec r = some 0 := (hdec r 0).mpr ⟨C.zero_mem, by simpa using hnorm⟩
      simp [hsome]
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div,
      bddErrSymbolProb_of_lt q n t A (not_le.mp hit)]

/-- Exact combinatorial identity equating `bddMiscorrSymbolProb q n t A i` to the fraction of
conditioned received words in `bddMiscorrCondWords n F i` whose coordinate `0` is decoded
erroneously (miscorrected to a nonzero symbol) by a radius-`t` bounded distance decoder on a
coordinate-symmetric linear code `C`. -/
theorem card_bddMiscorrDecodedWords_div_eq_bddMiscorrSymbolProb
    {n q t i : ℕ} [NeZero n] {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {C : TauCeti.LinearCode F (Fin n)}
    {dec : (Fin n → F) → Option (Fin n → F)}
    (hq : Fintype.card F = q) (hi : i ≤ n - 1)
    (hd : 2 * t + 1 ≤ (C : Set (Fin n → F)).hammingMinDist)
    (hdec : IsBoundedDistanceDecoder (C : Set (Fin n → F)) t dec)
    [DecidablePred (· ∈ C)]
    (A : ℕ → ℝ)
    (hA1 : ∀ w ≤ n,
      ((Finset.univ.filter fun c : Fin n → F ↦
        c ∈ C ∧ hammingNorm c = w ∧ c 0 ≠ 0).card : ℝ) =
        ((w : ℝ) / (n : ℝ)) * A w) :
    ((bddMiscorrDecodedWords n F dec i).card : ℝ) / ((bddMiscorrCondWords n F i).card : ℝ) =
      bddMiscorrSymbolProb q n t A i := by
  classical
  have hq2 : 2 ≤ q := hq ▸ Fintype.one_lt_card
  have hq1_pos : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (q : ℝ) := Nat.ofNat_le_cast.mpr hq2; linarith
  have hch_ne : (((n - 1).choose i : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hi).ne'
  have hcond_card : ((bddMiscorrCondWords n F i).card : ℝ) =
      ((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i := by
    rw [card_bddMiscorrCondWords hq i, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hcond_pos : 0 < ((bddMiscorrCondWords n F i).card : ℝ) := by
    rw [hcond_card]
    have hch : (0 : ℝ) < ((n - 1).choose i : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hi)
    positivity
  by_cases hit : t + 1 ≤ i
  · have hmis_mem (r : Fin n → F) :
        r ∈ bddMiscorrDecodedWords n F dec i ↔ r ∈ bddMiscorrCondWords n F i ∧
          ∃ c ∈ C, c 0 ≠ 0 ∧ hammingDist r c ≤ t := by
      simp only [bddMiscorrDecodedWords, Finset.mem_filter]; refine and_congr_right fun _ ↦ ?_
      constructor
      · rintro ⟨c, hsome, hc0⟩; obtain ⟨hc, hdc⟩ := (hdec r c).mp hsome; exact ⟨c, hc, hc0, hdc⟩
      · rintro ⟨c, hc, hc0, hdc⟩; exact ⟨c, (hdec r c).mpr ⟨hc, hdc⟩, hc0⟩
    let C1 (w : ℕ) : Finset (Fin n → F) :=
      Finset.univ.filter fun c : Fin n → F ↦ c ∈ C ∧ hammingNorm c = w ∧ c 0 ≠ 0
    let fiberC (c : Fin n → F) (delta : ℕ) : Finset (Fin n → F) :=
      (bddMiscorrCondWords n F i).filter fun r ↦ hammingDist r c = delta
    have hmis_eq :
        bddMiscorrDecodedWords n F dec i = (Finset.Icc 1 n).biUnion fun w ↦
          (C1 w).biUnion fun c ↦ (Finset.Icc 1 t).biUnion fun delta ↦ fiberC c delta := by
      ext r; rw [hmis_mem]
      simp only [Finset.mem_biUnion, Finset.mem_Icc, C1, Finset.mem_filter, Finset.mem_univ,
        true_and, fiberC]
      constructor
      · rintro ⟨hr, c, hc, hc0, hdc⟩
        have hw_pos : 1 ≤ hammingNorm c :=
          Nat.succ_le_of_lt (hammingNorm_pos_iff.mpr fun h ↦ hc0 (by rw [h]; rfl))
        have hw_le : hammingNorm c ≤ n := by simpa using hammingNorm_le_card_fintype (x := c)
        have hd_pos : 1 ≤ hammingDist r c := by
          have hr0 : r 0 = 0 := (Finset.mem_filter.mp hr).2.1
          exact hammingDist_pos.mpr fun h ↦ hc0 (by rw [← h, hr0])
        exact ⟨hammingNorm c, ⟨hw_pos, hw_le⟩, c, ⟨hc, rfl, hc0⟩,
          hammingDist r c, ⟨hd_pos, hdc⟩, hr, rfl⟩
      · rintro ⟨w, _, c, ⟨hc, _, hc0⟩, delta, ⟨_, hdt⟩, hr, hdist⟩
        exact ⟨hr, c, hc, hc0, hdist ▸ hdt⟩
    have hdisj_w := pairwiseDisjoint_weightPartition hd (bddMiscorrCondWords n F i) C1
      (fun _ c hc ↦ ⟨(Finset.mem_filter.mp hc).2.1, (Finset.mem_filter.mp hc).2.2.1⟩)
      (Finset.Icc 1 n : Set ℕ)
    have hdisj_c (w : ℕ) := pairwiseDisjoint_bddFiberC hd (bddMiscorrCondWords n F i) (C1 w)
      fun _ hc ↦ (Finset.mem_filter.mp hc).2.1
    have hdisj_d (c : Fin n → F) : ((Finset.Icc 1 t : Set ℕ)).PairwiseDisjoint (fiberC c) := by
      intro d₁ _ d₂ _ hne; change Disjoint (fiberC c d₁) (fiberC c d₂); rw [Finset.disjoint_left]
      intro r hr₁ hr₂; simp only [fiberC, Finset.mem_filter] at hr₁ hr₂
      exact hne (hr₁.2.symm.trans hr₂.2)
    have hnum :
        ((bddMiscorrDecodedWords n F dec i).card : ℝ) =
          ∑ w ∈ Finset.Icc 1 n, ∑ c ∈ C1 w, ∑ delta ∈ Finset.Icc 1 t,
            ((fiberC c delta).card : ℝ) := by
      rw [hmis_eq, Finset.card_biUnion hdisj_w, Nat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Finset.card_biUnion (hdisj_c w), Nat.cast_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Finset.card_biUnion (hdisj_d c), Nat.cast_sum]
    rw [hnum]
    have hinner (w : ℕ) (hw : w ∈ Finset.Icc 1 n) :
        (∑ c ∈ C1 w, ∑ delta ∈ Finset.Icc 1 t, ((fiberC c delta).card : ℝ)) =
          ((w : ℝ) / (n : ℝ)) * A w *
            ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
              let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
              deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
                (if (w : ℤ) = alpha + 1 then 1 else 0) *
                (((w - 1).choose (w - 1 - j) * j.choose z *
                  (n - (w - 1) - 1).choose (delta - j - 1) : ℕ) : ℝ) *
                ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1) := by
      have hterm (c : Fin n → F) (hc : c ∈ C1 w) :
          (∑ delta ∈ Finset.Icc 1 t, ((fiberC c delta).card : ℝ)) =
            ∑ delta ∈ Finset.Icc 1 t, ∑ j ∈ Finset.range delta, ∑ z ∈ Finset.range (j + 1),
              let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
              deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
                (if (w : ℤ) = alpha + 1 then 1 else 0) *
                (((w - 1).choose (w - 1 - j) * j.choose z *
                  (n - (w - 1) - 1).choose (delta - j - 1) : ℕ) : ℝ) *
                ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1) := by
        simp only [C1, Finset.mem_filter, Finset.mem_univ, true_and] at hc
        have hc₀_norm : hammingNorm ((finHeadTailEquiv n F c).2) = w - 1 := by
          have h := hammingNorm_eq_ite_add_offZeroWeight c
          rw [ite_eq_right hc.2.2, offZeroWeight_eq_hammingNorm_snd, hc.2.1] at h; omega
        have hw_pos : 1 ≤ w := (Finset.mem_Icc.mp hw).1
        have hw_cast : ((w - 1 : ℕ) : ℤ) = (w : ℤ) - 1 := Int.ofNat_sub hw_pos
        refine Finset.sum_congr rfl fun delta hdelta ↦ ?_
        have hd_mem := Finset.mem_Icc.mp hdelta
        dsimp only [fiberC]
        rw [card_bddFiberC_general hq i delta (bddMiscorrCondWords n F i) c hd_mem.1 (by omega)
          (fun r ↦ by
            simp only [bddMiscorrCondWords, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨fun ⟨hr0, hi⟩ ↦ ⟨hr0.symm ▸ hc.2.2.symm, ⟨fun _ ↦ hc.2.2, fun _ ↦ hr0⟩, hi⟩,
              fun ⟨_, h0, hi⟩ ↦ ⟨h0.mpr hc.2.2, hi⟩⟩),
          ite_eq_right hc.2.2, hc₀_norm, one_mul]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun z _ ↦ ?_
        have hcond_eq :
            (if ((w - 1 : ℕ) : ℤ) = deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ) then (1 : ℝ) else 0) =
              if (w : ℤ) = deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ) + 1 then (1 : ℝ) else 0 := by
          congr 1; exact propext ⟨fun h ↦ by omega, fun h ↦ by omega⟩
        dsimp only
        rw [hcond_eq]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
        hA1 w (Finset.mem_Icc.mp hw).2]
    rw [Finset.sum_congr rfl hinner]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    have hmain_sum :
        (∑ delta ∈ Finset.Icc 1 t, ∑ w ∈ Finset.Icc 1 n, ∑ j ∈ Finset.range delta,
          ∑ z ∈ Finset.range (j + 1),
            ((w : ℝ) / (n : ℝ)) * A w *
              (deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) *
                (if (w : ℤ) = deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ) + 1 then 1 else 0) *
                (((w - 1).choose (w - 1 - j) * j.choose z *
                  (n - (w - 1) - 1).choose (delta - j - 1) : ℕ) : ℝ) *
                ((q : ℝ) - 2) ^ z * ((q : ℝ) - 1) ^ (delta - j - 1))) =
        (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) *
          bddMiscorrSymbolProb q n t A i := by
      rw [bddMiscorrSymbolProb_def, ite_eq_left hit, Finset.mul_sum]
      refine Finset.sum_congr rfl fun delta hdelta ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hd1 := (Finset.mem_Icc.mp hdelta).1; have hdt := (Finset.mem_Icc.mp hdelta).2
      have hj_lt := Finset.mem_range.mp hj
      have hz_le := Nat.lt_succ_iff.mp (Finset.mem_range.mp hz)
      let alpha := deAlpha i (delta : ℤ) (j : ℤ) (z : ℤ)
      have ha_pos : 1 ≤ alpha := by simp only [alpha, deAlpha_def]; omega
      have hja : (j : ℤ) ≤ alpha := by simp only [alpha, deAlpha_def]; omega
      have ha_toNat_cast : ((alpha.toNat : ℕ) : ℤ) = alpha := Int.toNat_of_nonneg (by omega)
      have ha_toNat_real : (alpha.toNat : ℝ) = (alpha : ℝ) := by exact_mod_cast ha_toNat_cast
      by_cases hind : (n : ℤ) - alpha - 1 ≥ (delta : ℤ) - (j : ℤ) - 1
      · have hw_mem : alpha.toNat + 1 ∈ Finset.Icc 1 n := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        rw [Finset.sum_eq_single (alpha.toNat + 1)]
        · have hsub1 : alpha.toNat + 1 - 1 = alpha.toNat := Nat.add_sub_cancel _ 1
          rw [ite_eq_left (by push_cast; rw [ha_toNat_cast]), hsub1,
            deCombinatorialFactor_of_valid q n i delta j z hja hz_le (by omega) hind]
          push_cast; rw [ha_toNat_real]
          have hden_ne : (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) ≠ 0 := by positivity
          dsimp only [alpha]
          field_simp [hden_ne, hch_ne]
        · intro w _ hne; rw [ite_eq_right (fun h ↦ hne (by omega))]; ring
        · intro hnot; exact absurd hw_mem hnot
      · have hind0 : deAlphaIndicator n i (delta : ℤ) (j : ℤ) (z : ℤ) = 0 :=
          (deAlphaIndicator_eq_zero_iff n i delta j z).mpr hind
        simp [hind0]
    have hcond_ne : (((n - 1).choose i : ℝ) * ((q : ℝ) - 1) ^ i) ≠ 0 := by
      rw [← hcond_card]; exact hcond_pos.ne'
    rw [hmain_sum, hcond_card, mul_div_cancel_left₀ _ hcond_ne]
  · have hemp : bddMiscorrDecodedWords n F dec i = ∅ := by
      ext r
      simp only [bddMiscorrDecodedWords, bddMiscorrCondWords, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.notMem_empty, iff_false, not_and, not_exists]
      rintro ⟨hr0, hoff⟩ c hsome hc0
      have hnorm : hammingNorm r ≤ t := by
        rw [hammingNorm_eq_ite_add_offZeroWeight r, ite_eq_left hr0, zero_add, hoff]; omega
      have hsome0 : dec r = some 0 := (hdec r 0).mpr ⟨C.zero_mem, by simpa using hnorm⟩
      rw [hsome0] at hsome; cases hsome; exact hc0 rfl
    rw [hemp, Finset.card_empty, Nat.cast_zero, zero_div,
      bddMiscorrSymbolProb_of_le q n t A (not_lt.mp hit)]

end CombinatorialBDD

end Papers.arxiv_1705_07011
