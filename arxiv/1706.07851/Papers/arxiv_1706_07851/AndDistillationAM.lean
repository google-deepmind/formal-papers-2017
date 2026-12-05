module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.Amplification
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import CslibFrontier.Computability.Machines.Turing.MultiTape.PolyTime
public import CslibFrontier.Foundations.Data.BitString.List
public import CslibFrontier.Probability.BitString
public import CslibFrontier.Probability.PMF.Uniform
public import Papers.arxiv_1706_07851.AndDistillationCover

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.SetLowerBound
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import Mathlib.Data.List.GetD

/-!
# Two-Level Arthur–Merlin Statistical-Distance Distinguisher for AND-Distillation

This module builds the single-template Arthur–Merlin statistical-distance distinguisher needed
for Drucker's AND-distillation theorem (Proposition 9, [Drucker2015]) using two nested
applications of Goldwasser–Sipser's perfectly complete set lower bound protocol
(`Cslib.Complexity.exists_perfectlyComplete_verifier_of_card_certifiedSet`) and parallel
amplification (`Cslib.Complexity.arthurMerlinRepeat`):

* **Level 1 (fiber-size protocol)**: estimates the fiber count `#{(c₁, …, c_K) | ∀ i, f_{b_i}(c_i)
  = w_i}` with perfect completeness and union-bounded soundness error `≤ 1 / 32` simultaneously
  over all dyadic thresholds `j_b ≤ K * t` and all `(w, b)`.
* **Level 2 (bucket-size protocol)**: estimates the number of `K`-tuples `w` admitting a branch
  vector `b` accepted by Level 1, achieving perfect completeness (`1`) when `dist = 1` and
  overall soundness error `≤ 1 / 16` when `dist ≤ 1 / 8`.

## Main definitions

* `padWord`, `padBitString`: fixed-length injective delimiter padding of short bit strings.
* `barEncode`, `barDecode`: fixed-width unary bar encoding for dyadic levels `j_b ≤ K * t`.
* `TemplateQuery`, `encTemplateQuery`, `templateTuple`, `evalBranch`: template-query sampling.
* `OuterQuery`, `encOuterQuery`, `innerLen`, `outerLen`: query types and fixed encoding lengths.

## Main results

* `amplify_perfectlyComplete`: parallel `arthurMerlinRepeat` preserves perfect completeness and
  gives soundness error `≤ 2 ^ (-e(m))` per input.
* `exists_templateDistinguisher`: polynomial-time Arthur–Merlin distinguisher with perfect
  completeness on `dist = 1` and soundness error `≤ 1 / 16` on `dist ≤ 1 / 8`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib Cslib.Complexity Cslib.Probability Cslib.Probability.PMF
  Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### Fixed-length injective word padding and unary bar encoding -/

/-- Self-delimiting fixed-length padding `w ++ true :: replicate (s - 1 - w.length) false`. -/
@[expose] def padWord (s : ℕ) (w : List Bool) : List Bool :=
  w ++ true :: List.replicate (s - 1 - w.length) false

lemma padWord_length {s : ℕ} {w : List Bool} (hw : w.length < s) :
    (padWord s w).length = s := by
  simp only [padWord, List.length_append, List.length_cons, List.length_replicate]
  omega

lemma padWord_inj {s : ℕ} {w₁ w₂ : List Bool} (h₁ : w₁.length < s) (h₂ : w₂.length < s)
    (heq : padWord s w₁ = padWord s w₂) : w₁ = w₂ := by
  have hlen : w₁.length = w₂.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 := congrArg (fun l => l[w₂.length]?) heq
      have hl1 : w₂.length < (padWord s w₁).length := by rw [padWord_length h₁]; exact h₂
      have hl2 : w₂.length < (padWord s w₂).length := by rw [padWord_length h₂]; exact h₂
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at h1
      simp only [Option.some.injEq, padWord, List.getElem_append_right (Nat.le_of_lt hlt),
        List.getElem_append_right (le_refl w₂.length), Nat.sub_self, List.getElem_cons_zero] at h1
      have hpos : 0 < w₂.length - w₁.length := Nat.sub_pos_of_lt hlt
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      simp only [hd, List.getElem_cons_succ, List.getElem_replicate] at h1
      exact Bool.false_ne_true h1
    · have h1 := congrArg (fun l => l[w₁.length]?) heq
      have hl1 : w₁.length < (padWord s w₁).length := by rw [padWord_length h₁]; exact h₁
      have hl2 : w₁.length < (padWord s w₂).length := by rw [padWord_length h₂]; exact h₁
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at h1
      simp only [Option.some.injEq, padWord, List.getElem_append_right (le_refl w₁.length),
        List.getElem_append_right (Nat.le_of_lt hgt), Nat.sub_self, List.getElem_cons_zero] at h1
      have hpos : 0 < w₁.length - w₂.length := Nat.sub_pos_of_lt hgt
      obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
      simp only [hd, List.getElem_cons_succ, List.getElem_replicate] at h1
      exact Bool.false_ne_true h1.symm
  have htake := congrArg (List.take w₁.length) heq
  rw [padWord, padWord, List.take_left, hlen, List.take_left] at htake
  exact htake

/-- View `padWord s w` as an element of `BitString s`. -/
@[expose] def padBitString (s : ℕ) (w : List Bool) : BitString s :=
  BitString.ofList s (padWord s w)

lemma ofFn_padBitString {s : ℕ} {w : List Bool} (hw : w.length < s) :
    List.ofFn (padBitString s w) = padWord s w :=
  BitString.ofFn_ofList (padWord_length hw)

lemma padBitString_inj {s : ℕ} {w₁ w₂ : List Bool} (h₁ : w₁.length < s) (h₂ : w₂.length < s)
    (heq : padBitString s w₁ = padBitString s w₂) : w₁ = w₂ := by
  have h := congrArg List.ofFn heq
  rw [ofFn_padBitString h₁, ofFn_padBitString h₂] at h
  exact padWord_inj h₁ h₂ h

/-- Fixed-width unary bar encoding of `j ≤ M` as `M` bits (`j` `true`s then `M - j` `false`s). -/
@[expose] def barEncode (M j : ℕ) : List Bool :=
  List.replicate j true ++ List.replicate (M - j) false

/-- Decode a bar-encoded natural by counting `true` bits. -/
@[expose] def barDecode (u : List Bool) : ℕ :=
  u.countP id

lemma barEncode_length {M j : ℕ} (hj : j ≤ M) : (barEncode M j).length = M := by
  simp only [barEncode, List.length_append, List.length_replicate]
  omega

lemma barDecode_barEncode {M j : ℕ} : barDecode (barEncode M j) = j := by
  simp [barDecode, barEncode, List.countP_append, List.countP_replicate]

lemma barDecode_le (u : List Bool) : barDecode u ≤ u.length :=
  List.countP_le_length

/-! ### Template queries and branch evaluation -/

/-- A single pair-coin template query `((s, t), ((y, z, j), a))`. -/
abbrev TemplateQuery (α : Type) := (ℕ × ℕ) × (((List α × List α) × ℕ) × α)

/-- Encoding of `TemplateQuery α` with `s, t, j` in unary. -/
abbrev encTemplateQuery {α : Type} (enc : α ↪ List Bool) :
    TemplateQuery α ↪ List Bool :=
  encPair (encPair encUnary encUnary)
    (encPair (encPair (encPair (encList enc) (encList enc)) encUnary) enc)

/-- Outer query `((q, j_bar), r₁')` passed to the Level-2 set lower bound verifier. -/
abbrev OuterQuery (α : Type) := (TemplateQuery α × List Bool) × List Bool

/-- Encoding of `OuterQuery α`. -/
abbrev encOuterQuery {α : Type} (enc : α ↪ List Bool) : OuterQuery α ↪ List Bool :=
  encPair (encPair (encTemplateQuery enc) encBits) encBits

/-- Inner query `((q, j_bar), (w_bits, b_bits))` passed to the Level-1 set lower bound verifier. -/
private abbrev InnerQuery (α : Type) := (TemplateQuery α × List Bool) × (List Bool × List Bool)

private abbrev encInnerQuery {α : Type} (enc : α ↪ List Bool) : InnerQuery α ↪ List Bool :=
  encPair (encPair (encTemplateQuery enc) encBits) (encPair encBits encBits)

/-- Fixed encoded length of `InnerQuery α` when `j_bar` has length `K * t`, `w_bits` has length
`K * s`, and `b_bits` has length `K`, where `K = 4 * t + 16`. -/
@[expose] def innerLen {α : Type} (enc : α ↪ List Bool) (q : TemplateQuery α) : ℕ :=
  let s := q.1.1
  let t := q.1.2
  let K := 4 * t + 16
  let Lq := (encTemplateQuery enc q).length
  2 * (2 * Lq + 1 + K * t) + 1 + (2 * (K * s) + 1 + K)

theorem innerLen_eq {α : Type} (enc : α ↪ List Bool) (q : TemplateQuery α) :
    innerLen enc q =
      2 * (2 * (encTemplateQuery enc q).length + 1 + (4 * q.1.2 + 16) * q.1.2) + 1 +
        (2 * ((4 * q.1.2 + 16) * q.1.1) + 1 + (4 * q.1.2 + 16)) := rfl

/-- Fixed encoded length of `OuterQuery α` when `j_bar` has length `K * t` and `r₁'` has length
`p₁'.eval (innerLen enc q)`. -/
@[expose] def outerLen {α : Type} (enc : α ↪ List Bool) (p₁' : Polynomial ℕ)
    (q : TemplateQuery α) : ℕ :=
  let t := q.1.2
  let K := 4 * t + 16
  let Lq := (encTemplateQuery enc q).length
  2 * (2 * Lq + 1 + K * t) + 1 + p₁'.eval (innerLen enc q)

theorem outerLen_eq {α : Type} (enc : α ↪ List Bool) (p₁' : Polynomial ℕ) (q : TemplateQuery α) :
    outerLen enc p₁' q =
      2 * (2 * (encTemplateQuery enc q).length + 1 + (4 * q.1.2 + 16) * q.1.2) + 1 +
        p₁'.eval (innerLen enc q) := rfl

private lemma length_encInnerQuery_eq {α : Type} (enc : α ↪ List Bool) (q : TemplateQuery α)
    {j_bar w_bits b_bits : List Bool}
    (hj : j_bar.length = (4 * q.1.2 + 16) * q.1.2)
    (hw : w_bits.length = (4 * q.1.2 + 16) * q.1.1)
    (hb : b_bits.length = 4 * q.1.2 + 16) :
    (encInnerQuery enc ((q, j_bar), (w_bits, b_bits))).length = innerLen enc q := by
  simp only [encInnerQuery, innerLen, length_encPair, encBits_apply, hj, hw, hb]

lemma length_encOuterQuery_eq {α : Type} (enc : α ↪ List Bool) (p₁' : Polynomial ℕ)
    (q : TemplateQuery α) {j_bar r₁ : List Bool}
    (hj : j_bar.length = (4 * q.1.2 + 16) * q.1.2)
    (hr : r₁.length = p₁'.eval (innerLen enc q)) :
    (encOuterQuery enc ((q, j_bar), r₁)).length = outerLen enc p₁' q := by
  simp only [encOuterQuery, outerLen, length_encPair, encBits_apply, hj, hr]

/-- Build the `t`-tuple of instances for template query `q`, branch bit `b`, and coin bits `c`. -/
@[expose] def templateTuple {α : Type} (q : TemplateQuery α) (b : Bool) (c : List Bool) : List α :=
  let y := q.2.1.1.1
  let z := q.2.1.1.2
  let j := q.2.1.2
  let a := q.2.2
  let t := q.1.2
  (List.range t).map fun i =>
    if i == j then (if b then a else (z[i]?).elim a id)
    else if (c[i]?).elim false id then (y[i]?).elim a id else (z[i]?).elim a id

theorem templateTuple_length {α : Type} (q : TemplateQuery α) (b : Bool) (c : List Bool) :
    (templateTuple q b c).length = q.1.2 := by
  simp [templateTuple]

/-- Evaluate branch `b` of template query `q` on coin string `c`, returning a padded bit string. -/
@[expose] def evalBranch {α β : Type} (encB : β ↪ List Bool) (f : List α → β)
    (q : TemplateQuery α) (b : Bool) (c : List Bool) : List Bool :=
  padWord q.1.1 (encB (f (templateTuple q b c)))

lemma templateTuple_ofFn {α : Type} {s t : ℕ} {y z : List α} {j : ℕ} {a : α}
    (hy : y.length = t) (hz : z.length = t) (hj : j < t)
    (b : Bool) (c : BitString t) :
    templateTuple ((s, t), (((y, z), j), a)) b (List.ofFn c) =
      List.ofFn (Function.update
        (mixTuple (fun i : Fin t => y[i.val]'(hy ▸ i.isLt))
          (fun i : Fin t => z[i.val]'(hz ▸ i.isLt)) c)
        ⟨j, hj⟩ (if b then a else z[j]'(hz ▸ hj))) := by
  refine List.ext_getElem (by simp [templateTuple]) fun i hi1 hi2 => ?_
  have hit : i < t := by simpa [templateTuple] using hi1
  simp only [templateTuple, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    List.getElem?_eq_getElem (by omega : i < y.length),
    List.getElem?_eq_getElem (by omega : i < z.length),
    List.getElem?_eq_getElem (by simp [hit] : i < (List.ofFn c).length),
    Option.elim_some, id_eq]
  by_cases hij : i = j
  · subst hij
    simp [Function.update]
  · have hne : (⟨i, hit⟩ : Fin t) ≠ ⟨j, hj⟩ := by intro h; exact hij (congrArg Fin.val h)
    have hbeq : (i == j) = false := beq_false_of_ne hij
    simp only [hbeq, Bool.false_eq_true, ↓reduceIte, Function.update_of_ne hne, mixTuple_apply]

/-! ### Polynomial-time computability of the query primitives -/

private lemma cpoly_beq' {α β : Type} [BEq β] [LawfulBEq β]
    {encIn : α ↪ List Bool} {encOut : β ↪ List Bool} {f g : α → β}
    (hf : ComputableInPolyTime f encIn encOut) (hg : ComputableInPolyTime g encIn encOut) :
    ComputableInPolyTime (fun x => f x == g x) encIn encBool := by
  classical
  exact (decide_eq' hf hg).of_enc_eq fun x =>
    congrArg encBool (by by_cases h : f x = g x <;> simp [h])

private lemma cpoly_padWord :
    ComputableInPolyTime (fun p : ℕ × List Bool => padWord p.1 p.2)
      (encPair encUnary encBits) encBits := by
  unfold padWord
  let encIn := encPair encUnary encBits
  have hs : ComputableInPolyTime (fun p : ℕ × List Bool => p.1) encIn encUnary :=
    fst encUnary encBits
  have hw : ComputableInPolyTime (fun p : ℕ × List Bool => p.2) encIn encBits :=
    snd encUnary encBits
  have hlen : ComputableInPolyTime (fun p : ℕ × List Bool => p.2.length) encIn encUnary :=
    (encoding_length encBits).comp hw
  have hrep : ComputableInPolyTime (fun p : ℕ × List Bool => List.replicate (p.1 - 1 - p.2.length)
      false) encIn encBits :=
    (bitsReplicate false).comp (unary_sub' (unary_sub' hs (const 1)) hlen)
  exact bitsAppend hw (bitsCons (const true) hrep)

lemma cpoly_barEncode :
    ComputableInPolyTime (fun p : ℕ × ℕ => barEncode p.1 p.2)
      (encPair encUnary encUnary) encBits := by
  unfold barEncode
  let encIn := encPair encUnary encUnary
  have hM : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) encIn encUnary := fst encUnary encUnary
  have hj : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) encIn encUnary := snd encUnary encUnary
  exact bitsAppend ((bitsReplicate true).comp hj) ((bitsReplicate false).comp (unary_sub' hM hj))

lemma cpoly_barDecode :
    ComputableInPolyTime barDecode encBits encUnary := by
  unfold barDecode
  exact bitsCountPWithInput (list := id) (test := fun _ b => b) id' (snd encBits encBool)

private lemma cpoly_templateTuple {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime
      (fun p : (TemplateQuery α × Bool) × List Bool => templateTuple p.1.1 p.1.2 p.2)
      (encPair (encPair (encTemplateQuery enc) encBool) encBits) (encList enc) := by
  unfold templateTuple
  let encT := encTemplateQuery enc
  let encP := encPair encT encBool
  let encIn := encPair encP encBits
  let encQ := encPair encIn encUnary
  have hq : ComputableInPolyTime (fun p : (TemplateQuery α × Bool) × List Bool => p.1.1)
      encIn encT := (fst encP encBits).fst'
  have hb : ComputableInPolyTime (fun p : (TemplateQuery α × Bool) × List Bool => p.1.2)
      encIn encBool := (fst encP encBits).snd'
  have hc : ComputableInPolyTime (fun p : (TemplateQuery α × Bool) × List Bool => p.2)
      encIn encBits := snd encP encBits
  have ht : ComputableInPolyTime (fun p : (TemplateQuery α × Bool) × List Bool => p.1.1.1.2)
      encIn encUnary := hq.fst'.snd'
  have hrange : ComputableInPolyTime
      (fun p : (TemplateQuery α × Bool) × List Bool => List.range p.1.1.1.2)
      encIn (encList encUnary) := range.comp ht
  have hq' := hq.comp (fst encIn encUnary)
  have hb' := hb.comp (fst encIn encUnary)
  have hc' := hc.comp (fst encIn encUnary)
  have hi : ComputableInPolyTime
      (fun r : ((TemplateQuery α × Bool) × List Bool) × ℕ => r.2) encQ encUnary :=
    snd encIn encUnary
  have hy' := hq'.snd'.fst'.fst'.fst'
  have hz' := hq'.snd'.fst'.fst'.snd'
  have hj' := hq'.snd'.fst'.snd'
  have ha' := hq'.snd'.snd'
  have hzi : ComputableInPolyTime
      (fun r : ((TemplateQuery α × Bool) × List Bool) × ℕ => (r.1.1.1.2.1.1.2[r.2]?).elim
        r.1.1.1.2.2 id) encQ enc :=
    optionElimWithInput (body := fun _ x => x) (getElem? hz' hi) ha' (snd encQ enc)
  have hyi : ComputableInPolyTime
      (fun r : ((TemplateQuery α × Bool) × List Bool) × ℕ => (r.1.1.1.2.1.1.1[r.2]?).elim
        r.1.1.1.2.2 id) encQ enc :=
    optionElimWithInput (body := fun _ x => x) (getElem? hy' hi) ha' (snd encQ enc)
  have hci : ComputableInPolyTime
      (fun r : ((TemplateQuery α × Bool) × List Bool) × ℕ => (r.1.2[r.2]?).elim false id)
      encQ encBool :=
    optionElimWithInput (body := fun _ x => x) (bitsGetElem? hc' hi) (const false)
      (snd encQ encBool)
  have hifeq : ComputableInPolyTime
      (fun r : ((TemplateQuery α × Bool) × List Bool) × ℕ => r.2 == r.1.1.1.2.1.2)
      encQ encBool := cpoly_beq' hi hj'
  have hstep : ComputableInPolyTime
      (fun r : ((TemplateQuery α × Bool) × List Bool) × ℕ =>
        if r.2 == r.1.1.1.2.1.2 then (if r.1.1.2 then r.1.1.1.2.2 else
          (r.1.1.1.2.1.1.2[r.2]?).elim r.1.1.1.2.2 id)
        else if (r.1.2[r.2]?).elim false id then (r.1.1.1.2.1.1.1[r.2]?).elim r.1.1.1.2.2 id
        else (r.1.1.1.2.1.1.2[r.2]?).elim r.1.1.1.2.2 id) encQ enc :=
    hifeq.ite (hb'.ite ha' hzi) (hci.ite hyi hzi)
  exact mapWithInput
    (f := fun p i =>
      if i == p.1.1.2.1.2 then (if p.1.2 then p.1.1.2.2 else (p.1.1.2.1.1.2[i]?).elim p.1.1.2.2 id)
      else if (p.2[i]?).elim false id then (p.1.1.2.1.1.1[i]?).elim p.1.1.2.2 id
      else (p.1.1.2.1.1.2[i]?).elim p.1.1.2.2 id)
    hrange hstep

private lemma cpoly_evalBranch {α β : Type} (enc : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB) :
    ComputableInPolyTime
      (fun p : (TemplateQuery α × Bool) × List Bool => evalBranch encB f p.1.1 p.1.2 p.2)
      (encPair (encPair (encTemplateQuery enc) encBool) encBits) encBits := by
  unfold evalBranch
  let encP := encPair (encTemplateQuery enc) encBool
  let encIn := encPair encP encBits
  have hs : ComputableInPolyTime (fun p : (TemplateQuery α × Bool) × List Bool => p.1.1.1.1)
      encIn encUnary := (fst encP encBits).fst'.fst'.fst'
  have hword : ComputableInPolyTime
      (fun p : (TemplateQuery α × Bool) × List Bool => encB (f (templateTuple p.1.1 p.1.2 p.2)))
      encIn encBits :=
    encoding_comp (hf.comp (cpoly_templateTuple enc))
  exact cpoly_padWord.comp (hs.prod hword)

/-! ### Parallel amplification preserving perfect completeness -/

/-- Parallel majority repetition (`arthurMerlinRepeat`) of a per-input `(1, 1/3)` Arthur–Merlin
verifier preserves perfect completeness (`1`) and reduces soundness error to `2 ^ (-e(m))`. -/
theorem amplify_perfectlyComplete {α : Type} {enc : α ↪ List Bool}
    {p q e : Polynomial ℕ} {V : α × List Bool → Bool}
    (hV : ComputableInPolyTime V (encPair enc encBits) encBool)
    (he : ∀ n, 1 ≤ e.eval n) :
    let p' := 12 * e * p
    let q' := 12 * e * q
    let V' := arthurMerlinRepeat enc (6 * e) p q V
    ComputableInPolyTime V' (encPair enc encBits) encBool ∧
    (∀ a, (∀ r : BitString (p.eval (enc a).length),
        ∃ y : BitString (q.eval (enc a).length), V (a, List.ofFn r ++ List.ofFn y) = true) →
      ∀ r' : BitString (p'.eval (enc a).length),
        ∃ y' : BitString (q'.eval (enc a).length),
          V' (a, List.ofFn r' ++ List.ofFn y') = true) ∧
    (∀ a, (2 * 2 ^ p.eval (enc a).length ≤
        3 * #{r : BitString (p.eval (enc a).length) |
          ∀ y : BitString (q.eval (enc a).length),
            V (a, List.ofFn r ++ List.ofFn y) = false}) →
      2 ^ e.eval (enc a).length *
        #{r' : BitString (p'.eval (enc a).length) |
          ∃ y' : BitString (q'.eval (enc a).length),
            V' (a, List.ofFn r' ++ List.ofFn y') = true} ≤
        2 ^ p'.eval (enc a).length) := by
  intro p' q' V'
  refine ⟨computableInPolyTime_arthurMerlinRepeat hV _ _ _,
    fun a hcomp r' => ?_, fun a hsound => ?_⟩
  · have hp_eq : p'.eval (enc a).length =
        2 * (6 * e).eval (enc a).length * p.eval (enc a).length := by
      simp only [p', Polynomial.eval_mul, Polynomial.eval_ofNat]; ring
    have hq_eq : q'.eval (enc a).length =
        2 * (6 * e).eval (enc a).length * q.eval (enc a).length := by
      simp only [q', Polynomial.eval_mul, Polynomial.eval_ofNat]; ring
    let r'' : BitString (2 * (6 * e).eval (enc a).length * p.eval (enc a).length) :=
      r' ∘ Fin.cast hp_eq.symm
    have hr'' : List.ofFn r'' = List.ofFn r' := by
      refine List.ext_getElem (by simp [r'', hp_eq]) fun i hi _ => ?_
      simp [r'']
    have hex : ∃ y'' : BitString (2 * (6 * e).eval (enc a).length * q.eval (enc a).length),
        V' (a, List.ofFn r'' ++ List.ofFn y'') = true := by
      rw [exists_arthurMerlinRepeat_ofFn_append_ofFn_iff]
      have hcard : #{i : Fin (2 * (6 * e).eval (enc a).length) |
          ∃ z : BitString (q.eval (enc a).length),
            V (a, List.ofFn (BitString.block r'' i) ++ List.ofFn z) = true} =
          2 * (6 * e).eval (enc a).length := by
        rw [Finset.filter_true_of_mem fun i _ => hcomp (BitString.block r'' i),
          Finset.card_univ, Fintype.card_fin]
      rw [hcard]
      have he1 := he (enc a).length
      simp only [Polynomial.eval_mul, Polynomial.eval_ofNat]
      omega
    obtain ⟨y'', hy''⟩ := hex
    refine ⟨y'' ∘ Fin.cast hq_eq, ?_⟩
    have hy' : List.ofFn (y'' ∘ Fin.cast hq_eq) = List.ofFn y'' := by
      refine List.ext_getElem (by simp [hq_eq]) fun i hi _ => ?_
      simp
    rwa [hy', ← hr'']
  · let β := {x : α // x = a}
    let encβ : β ↪ List Bool := (Function.Embedding.subtype _).trans enc
    have hAM : IsArthurMerlinVerifier encβ p q (fun z => V (z.1.1, z.2)) (∅ : Set β) := by
      rintro ⟨x, rfl⟩
      refine ⟨fun h => False.elim h, fun _ => hsound⟩
    exact (hAM.repeatMajority e ⟨a, rfl⟩).2 (Set.notMem_empty _)

/-! ### Level-1 fiber-count protocol and Level-2 bucket-size protocol -/

private def level1Test {α β : Type} (enc : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : List α → β) (N₁ : Polynomial ℕ) : InnerQuery α × List Bool → Bool :=
  fun x =>
    let q := x.1.1.1
    let s := q.1.1
    let t := q.1.2
    let K := 4 * t + 16
    let w_bits := x.1.2.1
    let b_bits := x.1.2.2
    let m := (encInnerQuery enc x.1).length
    let c_bits := x.2.take (N₁.eval m)
    decide (c_bits.drop (K * t) = List.replicate (N₁.eval m - K * t) false) &&
      (List.range K).all fun i =>
        decide (evalBranch encB f q ((b_bits[i]?).elim false id) (BitString.listRow t i c_bits) =
          BitString.listRow s i w_bits)

private lemma cpoly_level1_tail {α : Type} (enc : α ↪ List Bool) (nFn : InnerQuery α → ℕ)
    (hnFn : ComputableInPolyTime nFn (encInnerQuery enc) encUnary) :
    ComputableInPolyTime
      (fun x : InnerQuery α × List Bool =>
        decide ((x.2.take (nFn x.1)).drop ((4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.2) =
          List.replicate (nFn x.1 - (4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.2) false))
      (encPair (encInnerQuery enc) encBits) encBool := by
  let encIn := encPair (encInnerQuery enc) encBits
  have hx1 : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.1) encIn
      (encInnerQuery enc) := fst (encInnerQuery enc) encBits
  have hx2 : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.2) encIn encBits :=
    snd (encInnerQuery enc) encBits
  have ht : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.1.1.1.1.2) encIn encUnary :=
    hx1.fst'.fst'.fst'.snd'
  have hK : ComputableInPolyTime (fun x : InnerQuery α × List Bool => 4 * x.1.1.1.1.2 + 16)
      encIn encUnary := unary_add' (unary_mul' (const 4) ht) (const 16)
  have hKt : ComputableInPolyTime
      (fun x : InnerQuery α × List Bool => (4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.2) encIn encUnary :=
    unary_mul' hK ht
  have hN : ComputableInPolyTime (fun x : InnerQuery α × List Bool => nFn x.1) encIn encUnary :=
    hnFn.comp hx1
  have hc : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.2.take (nFn x.1))
      encIn encBits := bitsTakeWithInput hx2 hN
  exact decide_eq' (bitsDropWithInput hc hKt) ((bitsReplicate false).comp (unary_sub' hN hKt))

private lemma cpoly_level1_all {α β : Type} (enc : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB) (nFn : InnerQuery α → ℕ)
    (hnFn : ComputableInPolyTime nFn (encInnerQuery enc) encUnary) :
    ComputableInPolyTime
      (fun x : InnerQuery α × List Bool =>
        (List.range (4 * x.1.1.1.1.2 + 16)).all fun i =>
          decide (evalBranch encB f x.1.1.1 ((x.1.2.2[i]?).elim false id)
            (BitString.listRow x.1.1.1.1.2 i (x.2.take (nFn x.1))) =
          BitString.listRow x.1.1.1.1.1 i x.1.2.1))
      (encPair (encInnerQuery enc) encBits) encBool := by
  let encIn := encPair (encInnerQuery enc) encBits
  let encQ := encPair encIn encUnary
  have hx1 : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.1) encIn
      (encInnerQuery enc) := fst (encInnerQuery enc) encBits
  have hx2 : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.2) encIn encBits :=
    snd (encInnerQuery enc) encBits
  have ht : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.1.1.1.1.2) encIn encUnary :=
    hx1.fst'.fst'.fst'.snd'
  have hK : ComputableInPolyTime (fun x : InnerQuery α × List Bool => 4 * x.1.1.1.1.2 + 16)
      encIn encUnary := unary_add' (unary_mul' (const 4) ht) (const 16)
  have hN : ComputableInPolyTime (fun x : InnerQuery α × List Bool => nFn x.1) encIn encUnary :=
    hnFn.comp hx1
  have hc : ComputableInPolyTime (fun x : InnerQuery α × List Bool => x.2.take (nFn x.1))
      encIn encBits := bitsTakeWithInput hx2 hN
  have hr1 : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.1) encQ encIn :=
    fst encIn encUnary
  have hq' : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.1.1.1.1) encQ
      (encTemplateQuery enc) := hr1.fst'.fst'.fst'
  have hs' : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.1.1.1.1.1.1)
      encQ encUnary := hq'.fst'.fst'
  have ht' : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.1.1.1.1.1.2)
      encQ encUnary := hq'.fst'.snd'
  have hw' : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.1.1.2.1)
      encQ encBits := hr1.fst'.snd'.fst'
  have hb' : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.1.1.2.2)
      encQ encBits := hr1.fst'.snd'.snd'
  have hc' : ComputableInPolyTime
      (fun r : (InnerQuery α × List Bool) × ℕ => r.1.2.take (nFn r.1.1)) encQ encBits := hc.comp hr1
  have hi : ComputableInPolyTime (fun r : (InnerQuery α × List Bool) × ℕ => r.2) encQ encUnary :=
    snd encIn encUnary
  have hbi : ComputableInPolyTime
      (fun r : (InnerQuery α × List Bool) × ℕ => (r.1.1.2.2[r.2]?).elim false id) encQ encBool :=
    optionElimWithInput (body := fun _ b => b) (bitsGetElem? hb' hi) (const false)
      (snd encQ encBool)
  have hci : ComputableInPolyTime
      (fun r : (InnerQuery α × List Bool) × ℕ =>
        BitString.listRow r.1.1.1.1.1.2 r.2 (r.1.2.take (nFn r.1.1))) encQ encBits :=
    bitsRowWithInput ht' hi hc'
  have hwi : ComputableInPolyTime
      (fun r : (InnerQuery α × List Bool) × ℕ => BitString.listRow r.1.1.1.1.1.1 r.2 r.1.1.2.1)
      encQ encBits := bitsRowWithInput hs' hi hw'
  have heval : ComputableInPolyTime
      (fun r : (InnerQuery α × List Bool) × ℕ =>
        evalBranch encB f r.1.1.1.1 ((r.1.1.2.2[r.2]?).elim false id)
          (BitString.listRow r.1.1.1.1.1.2 r.2 (r.1.2.take (nFn r.1.1)))) encQ encBits :=
    (cpoly_evalBranch enc encB hf).comp ((hq'.prod hbi).prod hci)
  have hrow_eq : ComputableInPolyTime
      (fun r : (InnerQuery α × List Bool) × ℕ =>
        decide (evalBranch encB f r.1.1.1.1 ((r.1.1.2.2[r.2]?).elim false id)
          (BitString.listRow r.1.1.1.1.1.2 r.2 (r.1.2.take (nFn r.1.1))) =
        BitString.listRow r.1.1.1.1.1.1 r.2 r.1.1.2.1)) encQ encBool :=
    decide_eq' heval hwi
  exact allWithInput
    (test := fun x i =>
      decide (evalBranch encB f x.1.1.1 ((x.1.2.2[i]?).elim false id)
        (BitString.listRow x.1.1.1.1.2 i (x.2.take (nFn x.1))) =
      BitString.listRow x.1.1.1.1.1 i x.1.2.1))
    (range.comp hK) hrow_eq

private lemma cpoly_level1Test {α β : Type} (enc : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB) (N₁ : Polynomial ℕ) :
    ComputableInPolyTime (level1Test enc encB f N₁)
      (encPair (encInnerQuery enc) encBits) encBool := by
  have hnFn : ComputableInPolyTime
      (fun iq : InnerQuery α => N₁.eval (encInnerQuery enc iq).length)
      (encInnerQuery enc) encUnary :=
    ((unary_eval N₁).comp (encoding_length (encInnerQuery enc))).of_enc_eq fun _ => rfl
  exact (bool_and' (cpoly_level1_tail enc _ hnFn) (cpoly_level1_all enc encB hf _ hnFn)).of_enc_eq
    fun _ => rfl

private lemma card_filter_zero_tail {k N : ℕ} (hkN : k ≤ N) (P : BitString k → Prop)
    [DecidablePred P] :
    #{c : BitString N |
      ((List.ofFn c).drop k == List.replicate (N - k) false) = true ∧
      P (BitString.ofList k (List.ofFn c))} =
    #{c : BitString k | P c} := by
  refine Finset.card_bij (fun c _ => BitString.ofList k (List.ofFn c)) ?_ ?_ ?_
  · intro c hc
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hc).2.2⟩
  · intro c₁ hc₁ c₂ hc₂ hEq
    have hd1 : (List.ofFn c₁).drop k = List.replicate (N - k) false := by
      simpa [beq_iff_eq] using (Finset.mem_filter.1 hc₁).2.1
    have hd2 : (List.ofFn c₂).drop k = List.replicate (N - k) false := by
      simpa [beq_iff_eq] using (Finset.mem_filter.1 hc₂).2.1
    have htake : (List.ofFn c₁).take k = (List.ofFn c₂).take k := by
      have h1 : (List.ofFn c₁).take k = List.ofFn (BitString.ofList k (List.ofFn c₁)) := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by simp [hkN])]
      have h2 : (List.ofFn c₂).take k = List.ofFn (BitString.ofList k (List.ofFn c₂)) := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by simp [hkN])]
      rw [h1, h2, hEq]
    have hof : List.ofFn c₁ = List.ofFn c₂ := by
      rw [← List.take_append_drop k (List.ofFn c₁), ← List.take_append_drop k (List.ofFn c₂),
        htake, hd1, hd2]
    funext i
    have := congrArg (fun l => l[i.val]?) hof
    simpa using this
  · intro c hc
    let cN : BitString N := BitString.ofList N (List.ofFn c)
    have hofN : List.ofFn cN = List.ofFn c ++ List.replicate (N - k) false := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append,
        List.take_of_length_le (by simp [hkN]), List.take_replicate]
      simp
    refine ⟨cN, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · rw [hofN, List.drop_left' List.length_ofFn, beq_self_eq_true]
    · have hback : BitString.ofList k (List.ofFn cN) = c := by
        rw [hofN, BitString.ofList_ofFn_append]
      rw [hback]
      exact (Finset.mem_filter.1 hc).2
    · rw [hofN, BitString.ofList_ofFn_append]

private lemma card_certifiedSet_level1 {α β : Type} (enc : α ↪ List Bool) (encB : β ↪ List Bool)
    (f : List α → β) (N₁ : Polynomial ℕ)
    (q : TemplateQuery α) (j_bar : List Bool)
    (w : BitString ((4 * q.1.2 + 16) * q.1.1)) (b : BitString (4 * q.1.2 + 16))
    (hshort : ∀ (b : Bool) (c : BitString q.1.2),
      (encB (f (templateTuple q b (List.ofFn c)))).length < q.1.1)
    (hN : (4 * q.1.2 + 16) * q.1.2 ≤
      N₁.eval (encInnerQuery enc ((q, j_bar), (List.ofFn w, List.ofFn b))).length) :
    let s := q.1.1
    let t := q.1.2
    let K := 4 * t + 16
    let f₀ : BitString t → BitString s := fun c =>
      padBitString s (encB (f (templateTuple q false (List.ofFn c))))
    let f₁ : BitString t → BitString s := fun c =>
      padBitString s (encB (f (templateTuple q true (List.ofFn c))))
    #(certifiedSet (encInnerQuery enc) N₁ 0 (level1Test enc encB f N₁)
      ((q, j_bar), (List.ofFn w, List.ofFn b))) =
      fiberCount f₀ f₁ K (BitString.block w) b := by
  classical
  intro s t K f₀ f₁
  set iq : InnerQuery α := ((q, j_bar), (List.ofFn w, List.ofFn b))
  have hKt_le : K * t ≤ N₁.eval (encInnerQuery enc iq).length := hN
  have hcert : certifiedSet (encInnerQuery enc) N₁ 0 (level1Test enc encB f N₁) iq =
      univ.filter fun c : BitString (N₁.eval (encInnerQuery enc iq).length) =>
        ((List.ofFn c).drop (K * t) ==
          List.replicate (N₁.eval (encInnerQuery enc iq).length - K * t) false) = true ∧
        ∀ i : Fin K, (if b i then f₁ else f₀)
          (BitString.block (BitString.ofList (K * t) (List.ofFn c)) i) = BitString.block w i := by
    ext c
    rw [certifiedSet, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, level1Test, iq]
    constructor
    · rintro ⟨z, hz⟩
      rw [List.take_left' List.length_ofFn] at hz
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hz
      refine ⟨by simpa only [beq_iff_eq] using hz.1, fun i => ?_⟩
      have hi := hz.2 i.val i.isLt
      have hbi : ((List.ofFn b)[i.val]?).elim false id = b i := by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact i.isLt),
          List.getElem_ofFn, Option.elim_some, id_eq]
      have hrowc : BitString.listRow t i.val (List.ofFn c) =
          List.ofFn (BitString.block (BitString.ofList (K * t) (List.ofFn c)) i) := by
        rw [BitString.listRow_eq_ofFn t i]
      have hroww : BitString.listRow s i.val (List.ofFn w) = List.ofFn (BitString.block w i) := by
        rw [BitString.listRow_eq_ofFn s i, BitString.ofList_ofFn]
      rw [hbi, hrowc, hroww] at hi
      have hof : List.ofFn ((if b i then f₁ else f₀)
          (BitString.block (BitString.ofList (K * t) (List.ofFn c)) i)) =
          List.ofFn (BitString.block w i) := by
        cases hbv : b i
        · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hi ⊢
          rw [ofFn_padBitString (hshort false _)]
          exact hi
        · simp only [hbv, ↓reduceIte] at hi ⊢
          rw [ofFn_padBitString (hshort true _)]
          exact hi
      funext r
      have hr := congrArg (fun l => l[r.val]?) hof
      simp only [List.getElem?_ofFn, r.isLt, s, ↓reduceDIte, Option.some.injEq] at hr
      exact hr
    · rintro ⟨htail, hall⟩
      refine ⟨fun _ => false, ?_⟩
      rw [List.take_left' List.length_ofFn]
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq]
      refine ⟨by simpa only [beq_iff_eq] using htail, fun i hi => ?_⟩
      let fi : Fin K := ⟨i, hi⟩
      have hbi : ((List.ofFn b)[i]?).elim false id = b fi := by
        rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hi),
          List.getElem_ofFn, Option.elim_some, id_eq]
      have hrowc : BitString.listRow t i (List.ofFn c) =
          List.ofFn (BitString.block (BitString.ofList (K * t) (List.ofFn c)) fi) :=
        BitString.listRow_eq_ofFn t fi (List.ofFn c)
      have hroww : BitString.listRow s i (List.ofFn w) = List.ofFn (BitString.block w fi) := by
        rw [BitString.listRow_eq_ofFn s fi, BitString.ofList_ofFn]
      rw [hbi, hrowc, hroww]
      have hstep := congrArg List.ofFn (hall fi)
      cases hbv : b fi
      · simp only [hbv, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        rwa [ofFn_padBitString (hshort false _)] at hstep
      · simp only [hbv, ↓reduceIte] at hstep ⊢
        rwa [ofFn_padBitString (hshort true _)] at hstep
  rw [hcert]
  have hdrop := card_filter_zero_tail hKt_le
    (P := fun c : BitString (K * t) =>
      ∀ i : Fin K, (if b i then f₁ else f₀) (BitString.block c i) = BitString.block w i)
  rw [hdrop, fiberCount_eq_card]
  refine Finset.card_bij (fun c _ => BitString.block c) ?_ ?_ ?_
  · intro c hc
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
    exact hc
  · intro c₁ _ c₂ _ hEq
    exact BitString.blocksEquiv.injective hEq
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    refine ⟨BitString.blocksEquiv.symm g, ?_, BitString.blocksEquiv.apply_symm_apply g⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitString.block_blocksEquiv_symm]
    exact hg

/-- Binary-valued outer threshold `⌈(2 * 2 ^ t) ^ K / ((K * t + 1) * 2 ^ j_b)⌉`. -/
private def outerThreshold (t j_b : ℕ) : ℕ :=
  let K := 4 * t + 16
  let num := 2 ^ ((t + 1) * K)
  let den := (K * t + 1) * 2 ^ j_b
  (num + den - 1) / den

private lemma outerThreshold_pos (t j_b : ℕ) : 0 < outerThreshold t j_b := by
  unfold outerThreshold
  dsimp only
  have hnum : 1 ≤ 2 ^ ((t + 1) * (4 * t + 16)) := Nat.one_le_two_pow
  have hden : 1 ≤ ((4 * t + 16) * t + 1) * 2 ^ j_b :=
    Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  exact Nat.div_pos (by omega) hden

private lemma outerThreshold_le_of_mul_le {t j_b L : ℕ}
    (h : (2 * 2 ^ t) ^ (4 * t + 16) ≤ ((4 * t + 16) * t + 1) * (2 ^ j_b * L)) :
    outerThreshold t j_b ≤ L := by
  unfold outerThreshold
  dsimp only
  set den := ((4 * t + 16) * t + 1) * 2 ^ j_b
  set num := (2 * 2 ^ t) ^ (4 * t + 16)
  have hnum : 2 ^ ((t + 1) * (4 * t + 16)) = num := by
    rw [pow_mul]; congr 1; exact pow_succ' 2 t
  have hden : 1 ≤ den := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  rw [hnum]
  have hmul : num ≤ den * L := by rwa [mul_assoc]
  exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hden).2 (by
    rw [Nat.succ_mul, mul_comm L den]; omega))

private lemma two_mul_le_outerThreshold_of_small {t j_b L : ℕ}
    (h : 8 ^ (4 * t + 16) * (2 ^ j_b * L) ≤ 2 * (9 * 2 ^ t) ^ (4 * t + 16)) :
    2 * L ≤ outerThreshold t j_b := by
  set K := 4 * t + 16
  set den := (K * t + 1) * 2 ^ j_b
  set num := 2 ^ ((t + 1) * K)
  have hnum : num = (2 * 2 ^ t) ^ K := by
    simp only [num, pow_mul]; congr 1; exact pow_succ' 2 t
  have hden_pos : 0 < den := Nat.mul_pos (Nat.succ_pos _) (Nat.two_pow_pos _)
  have h16 := sixteen_mul_bucket_nine_pow_le t
  have h8 : 8 ^ K * (8 * (den * L)) ≤ 8 ^ K * num := by
    calc 8 ^ K * (8 * (den * L))
        = 8 * (K * t + 1) * (8 ^ K * (2 ^ j_b * L)) := by simp only [den]; ring
      _ ≤ 8 * (K * t + 1) * (2 * (9 * 2 ^ t) ^ K) := Nat.mul_le_mul_left _ h
      _ = (16 * (K * t + 1) * 9 ^ K) * (2 ^ t) ^ K := by rw [mul_pow]; ring
      _ ≤ 16 ^ K * (2 ^ t) ^ K := Nat.mul_le_mul_right _ h16
      _ = 8 ^ K * (2 * 2 ^ t) ^ K := by
          rw [show (16 : ℕ) = 8 * 2 by rfl, mul_pow, mul_assoc, ← mul_pow]
      _ = 8 ^ K * num := by rw [hnum]
  have h8pos : 0 < 8 ^ K := by positivity
  have hle_num : 8 * (den * L) ≤ num := Nat.le_of_mul_le_mul_left h8 h8pos
  have hceil : num ≤ den * outerThreshold t j_b := by
    unfold outerThreshold
    dsimp only
    change num ≤ den * ((num + den - 1) / den)
    have hmod := Nat.div_add_mod (num + den - 1) den
    have hlt := Nat.mod_lt (num + den - 1) hden_pos
    omega
  have h2den : den * (2 * L) ≤ den * outerThreshold t j_b := by nlinarith
  exact Nat.le_of_mul_le_mul_left h2den hden_pos

private lemma cpoly_outerThreshold {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (fun oq : OuterQuery α => outerThreshold oq.1.1.1.2 (barDecode oq.1.2))
      (encOuterQuery enc) encNat := by
  unfold outerThreshold
  let encOQ := encOuterQuery enc
  have ht : ComputableInPolyTime (fun oq : OuterQuery α => oq.1.1.1.2) encOQ encUnary :=
    (fst _ _).fst'.fst'.snd'
  have hj : ComputableInPolyTime (fun oq : OuterQuery α => barDecode oq.1.2) encOQ encUnary :=
    cpoly_barDecode.comp (fst _ _).snd'
  have hK : ComputableInPolyTime (fun oq : OuterQuery α => 4 * oq.1.1.1.2 + 16) encOQ encUnary :=
    unary_add' (unary_mul' (const 4) ht) (const 16)
  have hnum : ComputableInPolyTime
      (fun oq : OuterQuery α => 2 ^ ((oq.1.1.1.2 + 1) * (4 * oq.1.1.1.2 + 16))) encOQ encNat :=
    binary_two_pow.comp (unary_mul' (unary_add' ht (const 1)) hK)
  have hden : ComputableInPolyTime
      (fun oq : OuterQuery α => ((4 * oq.1.1.1.2 + 16) * oq.1.1.1.2 + 1) * 2 ^ barDecode oq.1.2)
      encOQ encNat :=
    binary_mul' (unary_to_binary.comp (unary_add' (unary_mul' hK ht) (const 1)))
      (binary_two_pow.comp hj)
  exact binary_div' (binary_sub' (binary_add' hnum hden) (const 1)) hden

private def level2Test {α : Type} (enc : α ↪ List Bool) (N₂ q₁' : Polynomial ℕ)
    (V₁' : InnerQuery α × List Bool → Bool) : OuterQuery α × List Bool → Bool :=
  fun x =>
    let q := x.1.1.1
    let j_bar := x.1.1.2
    let r₁' := x.1.2
    let s := q.1.1
    let t := q.1.2
    let K := 4 * t + 16
    let m₂ := (encOuterQuery enc x.1).length
    let w_full := x.2.take (N₂.eval m₂)
    let cert := x.2.drop (N₂.eval m₂)
    let b_bits := cert.take K
    let y₁'_bits := (cert.drop K).take (q₁'.eval (innerLen enc q))
    decide (w_full.drop (K * s) = List.replicate (N₂.eval m₂ - K * s) false) &&
      V₁' (((q, j_bar), (w_full.take (K * s), b_bits)), r₁' ++ y₁'_bits)

lemma cpoly_innerLen {α : Type} (enc : α ↪ List Bool) :
    ComputableInPolyTime (innerLen enc) (encTemplateQuery enc) encUnary := by
  unfold innerLen
  let encT := encTemplateQuery enc
  have hs : ComputableInPolyTime (fun q : TemplateQuery α => q.1.1) encT encUnary :=
    (fst _ _).fst'
  have ht : ComputableInPolyTime (fun q : TemplateQuery α => q.1.2) encT encUnary :=
    (fst _ _).snd'
  have hK : ComputableInPolyTime (fun q : TemplateQuery α => 4 * q.1.2 + 16) encT encUnary :=
    unary_add' (unary_mul' (const 4) ht) (const 16)
  have hLq : ComputableInPolyTime (fun q : TemplateQuery α => (encT q).length) encT encUnary :=
    encoding_length encT
  exact unary_add'
    (unary_add' (unary_mul' (const 2)
      (unary_add' (unary_add' (unary_mul' (const 2) hLq) (const 1)) (unary_mul' hK ht)))
      (const 1))
    (unary_add' (unary_add' (unary_mul' (const 2) (unary_mul' hK hs)) (const 1)) hK)

lemma cpoly_outerLen {α : Type} (enc : α ↪ List Bool) (p₁' : Polynomial ℕ) :
    ComputableInPolyTime (outerLen enc p₁') (encTemplateQuery enc) encUnary := by
  unfold outerLen
  let encT := encTemplateQuery enc
  have ht : ComputableInPolyTime (fun q : TemplateQuery α => q.1.2) encT encUnary :=
    (fst _ _).snd'
  have hK : ComputableInPolyTime (fun q : TemplateQuery α => 4 * q.1.2 + 16) encT encUnary :=
    unary_add' (unary_mul' (const 4) ht) (const 16)
  have hLq : ComputableInPolyTime (fun q : TemplateQuery α => (encT q).length) encT encUnary :=
    encoding_length encT
  exact unary_add'
    (unary_add' (unary_mul' (const 2)
      (unary_add' (unary_add' (unary_mul' (const 2) hLq) (const 1)) (unary_mul' hK ht)))
      (const 1))
    ((unary_eval p₁').comp (cpoly_innerLen enc))

private lemma cpoly_level2_tail {α : Type} (enc : α ↪ List Bool) (nFn : OuterQuery α → ℕ)
    (hnFn : ComputableInPolyTime nFn (encOuterQuery enc) encUnary) :
    ComputableInPolyTime
      (fun x : OuterQuery α × List Bool =>
        decide ((x.2.take (nFn x.1)).drop ((4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.1) =
          List.replicate (nFn x.1 - (4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.1) false))
      (encPair (encOuterQuery enc) encBits) encBool := by
  let encIn := encPair (encOuterQuery enc) encBits
  have hx1 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1) encIn
      (encOuterQuery enc) := fst (encOuterQuery enc) encBits
  have hx2 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.2) encIn encBits :=
    snd (encOuterQuery enc) encBits
  have hs : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.1.1.1.1) encIn encUnary :=
    hx1.fst'.fst'.fst'.fst'
  have ht : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.1.1.1.2) encIn encUnary :=
    hx1.fst'.fst'.fst'.snd'
  have hK : ComputableInPolyTime (fun x : OuterQuery α × List Bool => 4 * x.1.1.1.1.2 + 16)
      encIn encUnary := unary_add' (unary_mul' (const 4) ht) (const 16)
  have hKs : ComputableInPolyTime
      (fun x : OuterQuery α × List Bool => (4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.1) encIn encUnary :=
    unary_mul' hK hs
  have hN2 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => nFn x.1) encIn encUnary :=
    hnFn.comp hx1
  have hwfull : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.2.take (nFn x.1))
      encIn encBits := bitsTakeWithInput hx2 hN2
  exact decide_eq' (bitsDropWithInput hwfull hKs) ((bitsReplicate false).comp (unary_sub' hN2 hKs))

private lemma cpoly_level2_call {α : Type} (enc : α ↪ List Bool) (nFn : OuterQuery α → ℕ)
    (hnFn : ComputableInPolyTime nFn (encOuterQuery enc) encUnary) (q₁' : Polynomial ℕ)
    {V₁' : InnerQuery α × List Bool → Bool}
    (hV₁' : ComputableInPolyTime V₁' (encPair (encInnerQuery enc) encBits) encBool) :
    ComputableInPolyTime
      (fun x : OuterQuery α × List Bool =>
        V₁' (((x.1.1.1, x.1.1.2),
            ((x.2.take (nFn x.1)).take ((4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.1),
             (x.2.drop (nFn x.1)).take (4 * x.1.1.1.1.2 + 16))),
          x.1.2 ++ ((x.2.drop (nFn x.1)).drop
            (4 * x.1.1.1.1.2 + 16)).take (q₁'.eval (innerLen enc x.1.1.1))))
      (encPair (encOuterQuery enc) encBits) encBool := by
  let encIn := encPair (encOuterQuery enc) encBits
  have hx1 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1) encIn
      (encOuterQuery enc) := fst (encOuterQuery enc) encBits
  have hx2 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.2) encIn encBits :=
    snd (encOuterQuery enc) encBits
  have hq : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.1.1) encIn
      (encTemplateQuery enc) := hx1.fst'.fst'
  have hjbar : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.1.2) encIn encBits :=
    hx1.fst'.snd'
  have hr1 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.2) encIn encBits :=
    hx1.snd'
  have hs : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.1.1.1.1) encIn encUnary :=
    hq.fst'.fst'
  have ht : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.1.1.1.1.2) encIn encUnary :=
    hq.fst'.snd'
  have hK : ComputableInPolyTime (fun x : OuterQuery α × List Bool => 4 * x.1.1.1.1.2 + 16)
      encIn encUnary := unary_add' (unary_mul' (const 4) ht) (const 16)
  have hKs : ComputableInPolyTime
      (fun x : OuterQuery α × List Bool => (4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.1) encIn encUnary :=
    unary_mul' hK hs
  have hN2 : ComputableInPolyTime (fun x : OuterQuery α × List Bool => nFn x.1) encIn encUnary :=
    hnFn.comp hx1
  have hwfull : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.2.take (nFn x.1))
      encIn encBits := bitsTakeWithInput hx2 hN2
  have hcert : ComputableInPolyTime (fun x : OuterQuery α × List Bool => x.2.drop (nFn x.1))
      encIn encBits := bitsDropWithInput hx2 hN2
  have hwtake : ComputableInPolyTime
      (fun x : OuterQuery α × List Bool =>
        (x.2.take (nFn x.1)).take ((4 * x.1.1.1.1.2 + 16) * x.1.1.1.1.1)) encIn encBits :=
    bitsTakeWithInput hwfull hKs
  have hbbits : ComputableInPolyTime
      (fun x : OuterQuery α × List Bool => (x.2.drop (nFn x.1)).take (4 * x.1.1.1.1.2 + 16))
      encIn encBits := bitsTakeWithInput hcert hK
  have hy1len : ComputableInPolyTime
      (fun x : OuterQuery α × List Bool => q₁'.eval (innerLen enc x.1.1.1)) encIn encUnary :=
    (unary_eval q₁').comp ((cpoly_innerLen enc).comp hq)
  have hy1bits : ComputableInPolyTime
      (fun x : OuterQuery α × List Bool =>
        ((x.2.drop (nFn x.1)).drop (4 * x.1.1.1.1.2 + 16)).take (q₁'.eval (innerLen enc x.1.1.1)))
      encIn encBits :=
    bitsTakeWithInput (bitsDropWithInput hcert hK) hy1len
  exact hV₁'.comp (((hq.prod hjbar).prod (hwtake.prod hbbits)).prod (bitsAppend hr1 hy1bits))

private lemma cpoly_level2Test {α : Type} (enc : α ↪ List Bool) (N₂ q₁' : Polynomial ℕ)
    {V₁' : InnerQuery α × List Bool → Bool}
    (hV₁' : ComputableInPolyTime V₁' (encPair (encInnerQuery enc) encBits) encBool) :
    ComputableInPolyTime (level2Test enc N₂ q₁' V₁')
      (encPair (encOuterQuery enc) encBits) encBool := by
  have hnFn : ComputableInPolyTime
      (fun oq : OuterQuery α => N₂.eval (encOuterQuery enc oq).length)
      (encOuterQuery enc) encUnary :=
    ((unary_eval N₂).comp (encoding_length (encOuterQuery enc))).of_enc_eq fun _ => rfl
  exact (bool_and' (cpoly_level2_tail enc _ hnFn) (cpoly_level2_call enc _ hnFn q₁' hV₁')).of_enc_eq
    fun _ => rfl

private lemma innerLen_le_poly_outerLen {α : Type} (enc : α ↪ List Bool) (oq : OuterQuery α) :
    let m₂ := (encOuterQuery enc oq).length
    innerLen enc oq.1.1 ≤ (16 * Polynomial.X ^ 2 + 76 * Polynomial.X + 36).eval m₂ := by
  intro m₂
  set q := oq.1.1
  set s := q.1.1
  set t := q.1.2
  set Lq := (encTemplateQuery enc q).length
  have hLq_le : Lq ≤ m₂ := by
    have h1 := length_le_encPair_left (encTemplateQuery enc) encBits oq.1
    have h2 := length_le_encPair_left (encPair (encTemplateQuery enc) encBits) encBits oq
    exact h1.trans h2
  have hs_le : s ≤ Lq := by
    have h1 := length_le_encPair_left encUnary encUnary q.1
    have h2 := length_le_encPair_left (encPair encUnary encUnary)
      (encPair (encPair (encPair (encList enc) (encList enc)) encUnary) enc) q
    have h3 : (encUnary s).length ≤ Lq := h1.trans h2
    simpa [encUnary_apply] using h3
  have ht_le : t ≤ Lq := by
    have h1 := length_le_encPair_right encUnary encUnary q.1
    have h2 := length_le_encPair_left (encPair encUnary encUnary)
      (encPair (encPair (encPair (encList enc) (encList enc)) encUnary) enc) q
    have h3 : (encUnary t).length ≤ Lq := h1.trans h2
    simpa [encUnary_apply] using h3
  have hs_m : s ≤ m₂ := hs_le.trans hLq_le
  have ht_m : t ≤ m₂ := ht_le.trans hLq_le
  simp only [innerLen, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
    Polynomial.eval_X, Polynomial.eval_ofNat]
  nlinarith

private lemma card_certifiedSet_level2 {α : Type} (enc : α ↪ List Bool) (N₂ q₁' c₂ : Polynomial ℕ)
    (V₁' : InnerQuery α × List Bool → Bool) (oq : OuterQuery α)
    (hKs_le : (4 * oq.1.1.1.2 + 16) * oq.1.1.1.1 ≤ N₂.eval (encOuterQuery enc oq).length)
    (hc2_le : (4 * oq.1.1.1.2 + 16) + q₁'.eval (innerLen enc oq.1.1) ≤
      c₂.eval (encOuterQuery enc oq).length) :
    let q := oq.1.1
    let K := 4 * q.1.2 + 16
    #(certifiedSet (encOuterQuery enc) N₂ c₂ (level2Test enc N₂ q₁' V₁') oq) =
      #{w : BitString (K * q.1.1) |
        ∃ (b : BitString K) (y₁' : BitString (q₁'.eval (innerLen enc q))),
          V₁' (((q, oq.1.2), (List.ofFn w, List.ofFn b)), oq.2 ++ List.ofFn y₁') = true} := by
  classical
  intro q K
  set m₂ := (encOuterQuery enc oq).length
  set s := q.1.1
  have hKs' : K * s ≤ N₂.eval m₂ := hKs_le
  have hc2' : K + q₁'.eval (innerLen enc q) ≤ c₂.eval m₂ := hc2_le
  have hcert : certifiedSet (encOuterQuery enc) N₂ c₂ (level2Test enc N₂ q₁' V₁') oq =
      univ.filter fun w_full : BitString (N₂.eval m₂) =>
        ((List.ofFn w_full).drop (K * s) == List.replicate (N₂.eval m₂ - K * s) false) = true ∧
        ∃ (b : BitString K) (y₁' : BitString (q₁'.eval (innerLen enc q))),
          V₁' (((q, oq.1.2),
            (List.ofFn (BitString.ofList (K * s) (List.ofFn w_full)), List.ofFn b)),
            oq.2 ++ List.ofFn y₁') = true := by
    ext w_full
    rw [certifiedSet, Finset.mem_filter, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, level2Test]
    have htake_w : (List.ofFn w_full).take (K * s) =
        List.ofFn (BitString.ofList (K * s) (List.ofFn w_full)) := by
      rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length
        (by rw [List.length_ofFn]; exact hKs')]
    constructor
    · rintro ⟨z, hz⟩
      rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn] at hz
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      refine ⟨by simpa only [beq_iff_eq] using hz.1, BitString.ofList K ((List.ofFn z).take K),
        BitString.ofList (q₁'.eval (innerLen enc q))
          (((List.ofFn z).drop K).take (q₁'.eval (innerLen enc q))), ?_⟩
      have hb_eq : List.ofFn (BitString.ofList K ((List.ofFn z).take K)) = (List.ofFn z).take K :=
        BitString.ofFn_ofList (by
          rw [List.length_take, List.length_ofFn, Nat.min_eq_left]
          have : K ≤ c₂.eval m₂ := by omega
          exact this)
      have hy_eq : List.ofFn (BitString.ofList (q₁'.eval (innerLen enc q))
          (((List.ofFn z).drop K).take (q₁'.eval (innerLen enc q)))) =
          ((List.ofFn z).drop K).take (q₁'.eval (innerLen enc q)) :=
        BitString.ofFn_ofList (by
          rw [List.length_take, List.length_drop, List.length_ofFn, Nat.min_eq_left]
          have : q₁'.eval (innerLen enc q) ≤ c₂.eval m₂ - K := by omega
          exact this)
      rw [hb_eq, hy_eq, ← htake_w]
      exact hz.2
    · rintro ⟨htail, b, y₁', hv⟩
      let z : BitString (c₂.eval m₂) := BitString.ofList (c₂.eval m₂) (List.ofFn b ++ List.ofFn y₁')
      have hlen_by : (List.ofFn b ++ List.ofFn y₁').length = K + q₁'.eval (innerLen enc q) := by
        rw [List.length_append, List.length_ofFn, List.length_ofFn]
      have hofz : List.ofFn z =
          (List.ofFn b ++ List.ofFn y₁') ++
            List.replicate (c₂.eval m₂ - (K + q₁'.eval (innerLen enc q))) false := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append,
          List.take_of_length_le (hlen_by ▸ hc2'), hlen_by, List.take_replicate,
          Nat.min_eq_left (Nat.sub_le _ _)]
      have hztake : (List.ofFn z).take K = List.ofFn b := by
        rw [hofz, List.append_assoc, List.take_left' List.length_ofFn]
      have hzdrop : ((List.ofFn z).drop K).take (q₁'.eval (innerLen enc q)) = List.ofFn y₁' := by
        rw [hofz, List.append_assoc, List.drop_left' List.length_ofFn,
          List.take_left' List.length_ofFn]
      refine ⟨z, ?_⟩
      rw [List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn, hztake, hzdrop,
        htake_w]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by simpa only [beq_iff_eq] using htail, hv⟩
  rw [hcert]
  exact card_filter_zero_tail hKs' (P := fun w : BitString (K * s) =>
    ∃ (b : BitString K) (y₁' : BitString (q₁'.eval (innerLen enc q))),
      V₁' (((q, oq.1.2), (List.ofFn w, List.ofFn b)), oq.2 ++ List.ofFn y₁') = true)

private lemma combine_soundness_sixteen {n₁ n₂ : ℕ}
    (P : BitString n₁ × BitString n₂ → Prop) [DecidablePred P]
    (badR₁ : Finset (BitString n₁))
    (hbad : 32 * #badR₁ ≤ 2 ^ n₁)
    (hgood : ∀ r₁ ∉ badR₁, 32 * #{r₂ : BitString n₂ | P (r₁, r₂)} ≤ 2 ^ n₂) :
    16 * #{p : BitString n₁ × BitString n₂ | P p} ≤ 2 ^ n₁ * 2 ^ n₂ := by
  have hS_eq : #{p : BitString n₁ × BitString n₂ | P p} =
      ∑ r₁ : BitString n₁, #{r₂ : BitString n₂ | P (r₁, r₂)} := by
    simp only [Finset.card_filter, Fintype.sum_prod_type]
  have h32S : 32 * #{p : BitString n₁ × BitString n₂ | P p} ≤ 2 * (2 ^ n₁ * 2 ^ n₂) := by
    rw [hS_eq, Finset.mul_sum, ← Finset.sum_filter_add_sum_filter_not univ (· ∈ badR₁)]
    have hpart1 : ∑ r₁ ∈ univ.filter (· ∈ badR₁), 32 * #{r₂ : BitString n₂ | P (r₁, r₂)} ≤
        2 ^ n₁ * 2 ^ n₂ := by
      calc _ ≤ ∑ _r₁ ∈ univ.filter (· ∈ badR₁), 32 * 2 ^ n₂ := by
              refine Finset.sum_le_sum fun r₁ _ => Nat.mul_le_mul_left 32 ?_
              calc _ ≤ Fintype.card (BitString n₂) := Finset.card_le_univ _
                _ = 2 ^ n₂ := by simp [BitString, Fintype.card_bool, Fintype.card_fin]
        _ = (32 * #badR₁) * 2 ^ n₂ := by
              simp only [Finset.sum_const, smul_eq_mul, Finset.filter_mem_eq_inter,
                Finset.univ_inter]
              ring
        _ ≤ 2 ^ n₁ * 2 ^ n₂ := Nat.mul_le_mul_right _ hbad
    have hpart2 : ∑ r₁ ∈ univ.filter (· ∉ badR₁), 32 * #{r₂ : BitString n₂ | P (r₁, r₂)} ≤
        2 ^ n₁ * 2 ^ n₂ := by
      calc _ ≤ ∑ _r₁ ∈ univ.filter (· ∉ badR₁), 2 ^ n₂ :=
              Finset.sum_le_sum fun r₁ hr₁ => hgood r₁ (Finset.mem_filter.1 hr₁).2
        _ = #(univ.filter (· ∉ badR₁)) * 2 ^ n₂ := by simp
        _ ≤ Fintype.card (BitString n₁) * 2 ^ n₂ := Nat.mul_le_mul_right _ (Finset.card_le_univ _)
        _ = 2 ^ n₁ * 2 ^ n₂ := by simp [BitString, Fintype.card_bool, Fintype.card_fin]
    omega
  omega

private lemma union_bound_pow {ι : Type*} {n e : ℕ} (idx : Finset ι)
    (P : ι → BitString n → Prop) [DecidablePred fun r => ∃ u ∈ idx, P u r]
    [∀ u, DecidablePred (P u)]
    (hterm : ∀ u ∈ idx, 2 ^ e * #{r : BitString n | P u r} ≤ 2 ^ n)
    (hidx : 32 * #idx ≤ 2 ^ e) :
    32 * #{r : BitString n | ∃ u ∈ idx, P u r} ≤ 2 ^ n := by
  have hsub : (univ.filter fun r : BitString n => ∃ u ∈ idx, P u r) ⊆
      idx.biUnion fun u => univ.filter (P u) := by
    intro r hr
    obtain ⟨u, hu, hPu⟩ := (Finset.mem_filter.1 hr).2
    exact Finset.mem_biUnion.2 ⟨u, hu, Finset.mem_filter.2 ⟨Finset.mem_univ _, hPu⟩⟩
  have hsum : 2 ^ e * #{r : BitString n | ∃ u ∈ idx, P u r} ≤ #idx * 2 ^ n := by
    calc 2 ^ e * #{r : BitString n | ∃ u ∈ idx, P u r}
        ≤ 2 ^ e * ∑ u ∈ idx, #{r : BitString n | P u r} :=
          Nat.mul_le_mul_left _ ((Finset.card_le_card hsub).trans Finset.card_biUnion_le)
      _ = ∑ u ∈ idx, 2 ^ e * #{r : BitString n | P u r} := Finset.mul_sum _ _ _
      _ ≤ ∑ _u ∈ idx, 2 ^ n := Finset.sum_le_sum fun u hu => hterm u hu
      _ = #idx * 2 ^ n := by simp
  have hmul : 2 ^ e * (32 * #{r : BitString n | ∃ u ∈ idx, P u r}) ≤ 2 ^ e * 2 ^ n := by
    calc 2 ^ e * (32 * _) = 32 * (2 ^ e * _) := by ring
      _ ≤ 32 * (#idx * 2 ^ n) := Nat.mul_le_mul_left 32 hsum
      _ = (32 * #idx) * 2 ^ n := by ring
      _ ≤ 2 ^ e * 2 ^ n := Nat.mul_le_mul_right _ hidx
  exact Nat.le_of_mul_le_mul_left hmul (Nat.two_pow_pos _)

/-! ### Completeness and soundness halves of the two-level distinguisher -/

private def branchPadFn {α β : Type} (encB : β ↪ List Bool) (f : List α → β)
    (q : TemplateQuery α) (b : Bool) : BitString q.1.2 → BitString q.1.1 :=
  fun c => padBitString q.1.1 (encB (f (templateTuple q b (List.ofFn c))))

private lemma templateDistinguisher_complete {α β : Type} (enc : α ↪ List Bool)
    (encB : β ↪ List Bool) (f : List α → β) (N₁ N₂ c₂ p₁' q₁' p₂' q₂' : Polynomial ℕ)
    (V₁' : InnerQuery α × List Bool → Bool) (V₂' : OuterQuery α × List Bool → Bool)
    (hC₁ : ∀ iq : InnerQuery α,
      2 ^ barDecode iq.1.2 ≤
        #(certifiedSet (encInnerQuery enc) N₁ 0 (level1Test enc encB f N₁) iq) →
      ∀ r' : BitString (p₁'.eval (encInnerQuery enc iq).length),
        ∃ y' : BitString (q₁'.eval (encInnerQuery enc iq).length),
          V₁' (iq, List.ofFn r' ++ List.ofFn y') = true)
    (hC₂ : ∀ oq : OuterQuery α,
      outerThreshold oq.1.1.1.2 (barDecode oq.1.2) ≤
        #(certifiedSet (encOuterQuery enc) N₂ c₂ (level2Test enc N₂ q₁' V₁') oq) →
      ∀ r' : BitString (p₂'.eval (encOuterQuery enc oq).length),
        ∃ y' : BitString (q₂'.eval (encOuterQuery enc oq).length),
          V₂' (oq, List.ofFn r' ++ List.ofFn y') = true)
    (q : TemplateQuery α)
    (hshort : ∀ (b : Bool) (c : BitString q.1.2),
      (encB (f (templateTuple q b (List.ofFn c)))).length < q.1.1)
    (hN₁_ge : (4 * q.1.2 + 16) * q.1.2 ≤ N₁.eval (innerLen enc q))
    (hN₂_ge : ∀ j_b ≤ (4 * q.1.2 + 16) * q.1.2,
      ∀ r₁' : BitString (p₁'.eval (innerLen enc q)),
        (4 * q.1.2 + 16) * q.1.1 ≤
          N₂.eval (encOuterQuery enc ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b),
            List.ofFn r₁')).length)
    (hc₂_ge : ∀ j_b ≤ (4 * q.1.2 + 16) * q.1.2,
      ∀ r₁' : BitString (p₁'.eval (innerLen enc q)),
        (4 * q.1.2 + 16) + q₁'.eval (innerLen enc q) ≤
          c₂.eval (encOuterQuery enc ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b),
            List.ofFn r₁')).length)
    (hdist1 :
      dist ((PMF.uniformOfFintype (BitString q.1.2)).map fun c =>
            padBitString q.1.1 (encB (f (templateTuple q false (List.ofFn c)))))
          ((PMF.uniformOfFintype (BitString q.1.2)).map fun c =>
            padBitString q.1.1 (encB (f (templateTuple q true (List.ofFn c))))) = 1) :
    let K := 4 * q.1.2 + 16
    ∃ j_b ≤ K * q.1.2,
      ∀ (r₁' : BitString (p₁'.eval (innerLen enc q)))
        (r₂' : BitString (p₂'.eval (outerLen enc p₁' q))),
        ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
          V₂' (((q, barEncode (K * q.1.2) j_b), List.ofFn r₁'),
            List.ofFn r₂' ++ List.ofFn y₂') = true := by
  classical
  let s := q.1.1
  let t := q.1.2
  let K := 4 * t + 16
  let f₀ := branchPadFn encB f q false
  let f₁ := branchPadFn encB f q true
  obtain ⟨⟨j_b, hj_lt⟩, hbucket⟩ := exists_bucket_large_of_dist_eq_one f₀ f₁ K hdist1
  have hj_le : j_b ≤ K * t := Nat.lt_succ_iff.1 hj_lt
  refine ⟨j_b, hj_le, fun r₁' r₂' => ?_⟩
  let oq : OuterQuery α := ((q, barEncode (K * t) j_b), List.ofFn r₁')
  have hoq_len : (encOuterQuery enc oq).length = outerLen enc p₁' q :=
    length_encOuterQuery_eq enc p₁' q (barEncode_length hj_le) List.length_ofFn
  have hS₂_ge : outerThreshold t (barDecode oq.1.2) ≤
      #(certifiedSet (encOuterQuery enc) N₂ c₂ (level2Test enc N₂ q₁' V₁') oq) := by
    rw [card_certifiedSet_level2 enc N₂ q₁' c₂ V₁' oq (hN₂_ge j_b hj_le r₁')
      (hc₂_ge j_b hj_le r₁')]
    have hK₂_le : outerThreshold t (barDecode oq.1.2) ≤ #{w : Fin K → BitString s |
        ∃ b : Fin K → Bool, 2 ^ j_b ≤ fiberCount f₀ f₁ K w b} := by
      simp only [oq, barDecode_barEncode]
      exact outerThreshold_le_of_mul_le hbucket
    refine hK₂_le.trans ?_
    refine Finset.card_le_card_of_injOn (fun w => BitString.blocksEquiv.symm w)
      (fun w hw => ?_) (fun _ _ _ _ h => BitString.blocksEquiv.symm.injective h)
    obtain ⟨b, hb⟩ := (Finset.mem_filter.1 hw).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, b, ?_⟩
    let wFlat := BitString.blocksEquiv.symm w
    let iq : InnerQuery α := ((q, barEncode (K * t) j_b), (List.ofFn wFlat, List.ofFn b))
    have hiq_len : (encInnerQuery enc iq).length = innerLen enc q :=
      length_encInnerQuery_eq enc q (barEncode_length hj_le) List.length_ofFn List.length_ofFn
    have hK₁_le : 2 ^ barDecode iq.1.2 ≤
        #(certifiedSet (encInnerQuery enc) N₁ 0 (level1Test enc encB f N₁) iq) := by
      have hN_iq : K * t ≤ N₁.eval (encInnerQuery enc iq).length := by rw [hiq_len]; exact hN₁_ge
      rw [card_certifiedSet_level1 enc encB f N₁ q (barEncode (K * t) j_b) wFlat b hshort hN_iq]
      simp only [iq, barDecode_barEncode, wFlat, BitString.block_blocksEquiv_symm]
      convert hb <;> rfl
    have hcomp_iq := hC₁ iq hK₁_le
    have hr₁_eq : List.ofFn (r₁' ∘ Fin.cast (congrArg p₁'.eval hiq_len)) = List.ofFn r₁' :=
      List.ext_getElem (by simp only [List.length_ofFn, hiq_len]) fun i _ _ => by
        simp only [List.getElem_ofFn, Function.comp_apply]; rfl
    obtain ⟨y₁', hy₁'⟩ := hcomp_iq (r₁' ∘ Fin.cast (congrArg p₁'.eval hiq_len))
    refine ⟨y₁' ∘ Fin.cast (congrArg q₁'.eval hiq_len.symm), ?_⟩
    have hy_eq : List.ofFn (y₁' ∘ Fin.cast (congrArg q₁'.eval hiq_len.symm)) = List.ofFn y₁' :=
      List.ext_getElem (by simp only [List.length_ofFn, hiq_len]) fun i _ _ => by
        simp only [List.getElem_ofFn, Function.comp_apply]; rfl
    simpa only [iq, oq, hr₁_eq, hy_eq] using hy₁'
  have hcomp_oq := hC₂ oq hS₂_ge
  obtain ⟨y₂', hy₂'⟩ := hcomp_oq (r₂' ∘ Fin.cast (congrArg p₂'.eval hoq_len))
  refine ⟨y₂' ∘ Fin.cast (congrArg q₂'.eval hoq_len.symm), ?_⟩
  have hr₂_eq : List.ofFn (r₂' ∘ Fin.cast (congrArg p₂'.eval hoq_len)) = List.ofFn r₂' :=
    List.ext_getElem (by simp only [List.length_ofFn, hoq_len]) fun i _ _ => by
      simp only [List.getElem_ofFn, Function.comp_apply]; rfl
  have hy₂_eq : List.ofFn (y₂' ∘ Fin.cast (congrArg q₂'.eval hoq_len.symm)) = List.ofFn y₂' :=
    List.ext_getElem (by simp only [List.length_ofFn, hoq_len]) fun i _ _ => by
      simp only [List.getElem_ofFn, Function.comp_apply]; rfl
  simpa only [oq, hr₂_eq, hy₂_eq] using hy₂'

private lemma templateDistinguisher_sound {α β : Type} (enc : α ↪ List Bool)
    (encB : β ↪ List Bool) (f : List α → β) (N₁ N₂ c₂ e₁ e₂ p₁' q₁' p₂' q₂' : Polynomial ℕ)
    (V₁' : InnerQuery α × List Bool → Bool) (V₂' : OuterQuery α × List Bool → Bool)
    (hS₁ : ∀ iq : InnerQuery α,
      2 * #(certifiedSet (encInnerQuery enc) N₁ 0 (level1Test enc encB f N₁) iq) ≤
        2 ^ barDecode iq.1.2 →
      2 ^ e₁.eval (encInnerQuery enc iq).length *
        #{r' : BitString (p₁'.eval (encInnerQuery enc iq).length) |
          ∃ y' : BitString (q₁'.eval (encInnerQuery enc iq).length),
            V₁' (iq, List.ofFn r' ++ List.ofFn y') = true} ≤
        2 ^ p₁'.eval (encInnerQuery enc iq).length)
    (hS₂ : ∀ oq : OuterQuery α,
      2 * #(certifiedSet (encOuterQuery enc) N₂ c₂ (level2Test enc N₂ q₁' V₁') oq) ≤
        outerThreshold oq.1.1.1.2 (barDecode oq.1.2) →
      2 ^ e₂.eval (encOuterQuery enc oq).length *
        #{r' : BitString (p₂'.eval (encOuterQuery enc oq).length) |
          ∃ y' : BitString (q₂'.eval (encOuterQuery enc oq).length),
            V₂' (oq, List.ofFn r' ++ List.ofFn y') = true} ≤
        2 ^ p₂'.eval (encOuterQuery enc oq).length)
    (q : TemplateQuery α)
    (hshort : ∀ (b : Bool) (c : BitString q.1.2),
      (encB (f (templateTuple q b (List.ofFn c)))).length < q.1.1)
    (hN₁_ge : (4 * q.1.2 + 16) * q.1.2 ≤ N₁.eval (innerLen enc q))
    (he₁_ge : (4 * q.1.2 + 16) * q.1.2 + 1 + (4 * q.1.2 + 16) * q.1.1 + (4 * q.1.2 + 16) + 5 ≤
      e₁.eval (innerLen enc q))
    (he₂_ge : 5 + outerLen enc p₁' q ≤ e₂.eval (outerLen enc p₁' q))
    (hN₂_ge : ∀ j_b ≤ (4 * q.1.2 + 16) * q.1.2,
      ∀ r₁' : BitString (p₁'.eval (innerLen enc q)),
        (4 * q.1.2 + 16) * q.1.1 ≤
          N₂.eval (encOuterQuery enc ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b),
            List.ofFn r₁')).length)
    (hc₂_ge : ∀ j_b ≤ (4 * q.1.2 + 16) * q.1.2,
      ∀ r₁' : BitString (p₁'.eval (innerLen enc q)),
        (4 * q.1.2 + 16) + q₁'.eval (innerLen enc q) ≤
          c₂.eval (encOuterQuery enc ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b),
            List.ofFn r₁')).length)
    (hdist_le :
      dist ((PMF.uniformOfFintype (BitString q.1.2)).map fun c =>
            padBitString q.1.1 (encB (f (templateTuple q false (List.ofFn c)))))
          ((PMF.uniformOfFintype (BitString q.1.2)).map fun c =>
            padBitString q.1.1 (encB (f (templateTuple q true (List.ofFn c))))) ≤ 1 / 8) :
    let K := 4 * q.1.2 + 16
    16 * #{p : BitString (p₁'.eval (innerLen enc q)) × BitString (p₂'.eval (outerLen enc p₁' q)) |
      ∃ j_b ≤ K * q.1.2, ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
        V₂' (((q, barEncode (K * q.1.2) j_b), List.ofFn p.1),
          List.ofFn p.2 ++ List.ofFn y₂') = true} ≤
      2 ^ (p₁'.eval (innerLen enc q)) * 2 ^ (p₂'.eval (outerLen enc p₁' q)) := by
  classical
  let s := q.1.1
  let t := q.1.2
  let K := 4 * t + 16
  let f₀ := branchPadFn encB f q false
  let f₁ := branchPadFn encB f q true
  let idx : Finset (Fin (K * t + 1) × BitString (K * s) × BitString K) :=
    univ.filter fun u => 2 * fiberCount f₀ f₁ K (BitString.block u.2.1) u.2.2 ≤ 2 ^ u.1.val
  let P₁ : (Fin (K * t + 1) × BitString (K * s) × BitString K) →
      BitString (p₁'.eval (innerLen enc q)) → Prop := fun u r₁' =>
    ∃ y₁' : BitString (q₁'.eval (innerLen enc q)),
      V₁' (((q, barEncode (K * t) u.1.val), (List.ofFn u.2.1, List.ofFn u.2.2)),
        List.ofFn r₁' ++ List.ofFn y₁') = true
  let badR₁ : Finset (BitString (p₁'.eval (innerLen enc q))) :=
    univ.filter fun r₁' => ∃ u ∈ idx, P₁ u r₁'
  have hbadR₁ : 32 * #badR₁ ≤ 2 ^ (p₁'.eval (innerLen enc q)) := by
    refine union_bound_pow (e := e₁.eval (innerLen enc q)) idx P₁ (fun u hu => ?_) ?_
    · have hj_le : u.1.val ≤ K * t := Nat.lt_succ_iff.1 u.1.isLt
      let iq : InnerQuery α := ((q, barEncode (K * t) u.1.val), (List.ofFn u.2.1, List.ofFn u.2.2))
      have hiq_len : (encInnerQuery enc iq).length = innerLen enc q :=
        length_encInnerQuery_eq enc q (barEncode_length hj_le) List.length_ofFn List.length_ofFn
      have hN_iq : K * t ≤ N₁.eval (encInnerQuery enc iq).length := by rw [hiq_len]; exact hN₁_ge
      have h2le : 2 * #(certifiedSet (encInnerQuery enc) N₁ 0 (level1Test enc encB f N₁) iq) ≤
          2 ^ barDecode iq.1.2 := by
        rw [card_certifiedSet_level1 enc encB f N₁ q (barEncode (K * t) u.1.val) u.2.1 u.2.2
          hshort hN_iq]
        simp only [idx, Finset.mem_filter, Finset.mem_univ, true_and] at hu
        simp only [iq, barDecode_barEncode]
        convert hu <;> rfl
      have hsnd := hS₁ iq h2le
      rw [hiq_len] at hsnd
      exact hsnd
    · have hcard_u : #idx ≤ (K * t + 1) * (2 ^ (K * s) * 2 ^ K) := by
        calc #idx
            ≤ Fintype.card (Fin (K * t + 1) × BitString (K * s) × BitString K) :=
              Finset.card_le_univ _
          _ = (K * t + 1) * (2 ^ (K * s) * 2 ^ K) := by
              simp [BitString, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
      have hKt1 : K * t + 1 ≤ 2 ^ (K * t + 1) := Nat.le_of_lt Nat.lt_two_pow_self
      have h32 : (32 : ℕ) = 2 ^ 5 := by norm_num
      calc 32 * #idx
          ≤ 32 * ((K * t + 1) * (2 ^ (K * s) * 2 ^ K)) := Nat.mul_le_mul_left 32 hcard_u
        _ ≤ 32 * (2 ^ (K * t + 1) * (2 ^ (K * s) * 2 ^ K)) :=
            Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right _ hKt1)
        _ = 2 ^ (K * t + 1 + K * s + K + 5) := by
            rw [h32, ← pow_add, ← pow_add, ← pow_add]; ring_nf
        _ ≤ 2 ^ (e₁.eval (innerLen enc q)) := Nat.pow_le_pow_right (by norm_num) he₁_ge
  refine combine_soundness_sixteen
    (fun p => ∃ j_b ≤ K * t, ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
      V₂' (((q, barEncode (K * t) j_b), List.ofFn p.1), List.ofFn p.2 ++ List.ofFn y₂') = true)
    badR₁ hbadR₁ fun r₁' hr₁' => ?_
  let P₂ : Fin (K * t + 1) → BitString (p₂'.eval (outerLen enc p₁' q)) → Prop := fun j_b r₂' =>
    ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
      V₂' (((q, barEncode (K * t) j_b.val), List.ofFn r₁'),
        List.ofFn r₂' ++ List.ofFn y₂') = true
  have heq_filt : #{r₂' : BitString (p₂'.eval (outerLen enc p₁' q)) |
        ∃ j_b ≤ K * t, ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
          V₂' (((q, barEncode (K * t) j_b), List.ofFn r₁'),
            List.ofFn r₂' ++ List.ofFn y₂') = true} =
      #{r₂' : BitString (p₂'.eval (outerLen enc p₁' q)) |
        ∃ j_b ∈ (univ : Finset (Fin (K * t + 1))), P₂ j_b r₂'} := by
    congr 1; ext r₂'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P₂]
    exact ⟨fun ⟨j, hj, y, hy⟩ => ⟨⟨j, Nat.lt_succ_of_le hj⟩, y, hy⟩,
      fun ⟨j, y, hy⟩ => ⟨j.val, Nat.lt_succ_iff.1 j.isLt, y, hy⟩⟩
  rw [heq_filt]
  refine union_bound_pow (e := e₂.eval (outerLen enc p₁' q))
    (univ : Finset (Fin (K * t + 1))) P₂ (fun j_b _ => ?_) ?_
  · have hj_le : j_b.val ≤ K * t := Nat.lt_succ_iff.1 j_b.isLt
    let oq : OuterQuery α := ((q, barEncode (K * t) j_b.val), List.ofFn r₁')
    have hoq_len : (encOuterQuery enc oq).length = outerLen enc p₁' q :=
      length_encOuterQuery_eq enc p₁' q (barEncode_length hj_le) List.length_ofFn
    have hS₂_le : #{w : BitString (K * s) |
          ∃ (b : BitString K) (y₁' : BitString (q₁'.eval (innerLen enc q))),
            V₁' (((q, barEncode (K * t) j_b.val), (List.ofFn w, List.ofFn b)),
              List.ofFn r₁' ++ List.ofFn y₁') = true} ≤
        #{w : Fin K → BitString s |
          ∃ b : Fin K → Bool, 2 ^ j_b.val ≤ 2 * fiberCount f₀ f₁ K w b} := by
      refine Finset.card_le_card_of_injOn BitString.block (fun w hw => ?_)
        (fun _ _ _ _ h => BitString.blocksEquiv.injective h)
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      obtain ⟨b, y₁', hy₁'⟩ := hw
      refine ⟨b, ?_⟩
      by_contra hlt
      have hle : 2 * fiberCount f₀ f₁ K (BitString.block w) b ≤ 2 ^ j_b.val := by omega
      apply hr₁'
      simp only [badR₁, idx, P₁, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨(j_b, w, b), hle, y₁', hy₁'⟩
    have h2S₂_le : 2 * #(certifiedSet (encOuterQuery enc) N₂ c₂
        (level2Test enc N₂ q₁' V₁') oq) ≤ outerThreshold t (barDecode oq.1.2) := by
      rw [card_certifiedSet_level2 enc N₂ q₁' c₂ V₁' oq (hN₂_ge j_b.val hj_le r₁')
        (hc₂_ge j_b.val hj_le r₁')]
      refine (Nat.mul_le_mul_left 2 hS₂_le).trans ?_
      simp only [oq, barDecode_barEncode]
      exact two_mul_le_outerThreshold_of_small (card_bucket_small_of_dist_le f₀ f₁ K hdist_le j_b)
    have hsnd := hS₂ oq h2S₂_le
    rw [hoq_len] at hsnd
    exact hsnd
  · have hKt_le_out : K * t + 1 ≤ 2 ^ (outerLen enc p₁' q) := by
      have h1 : K * t + 1 ≤ outerLen enc p₁' q := by simp only [outerLen, K, t]; omega
      exact h1.trans (Nat.le_of_lt Nat.lt_two_pow_self)
    calc 32 * #(univ : Finset (Fin (K * t + 1)))
        = 2 ^ 5 * (K * t + 1) := by simp
      _ ≤ 2 ^ 5 * 2 ^ (outerLen enc p₁' q) := Nat.mul_le_mul_left _ hKt_le_out
      _ = 2 ^ (5 + outerLen enc p₁' q) := (pow_add 2 5 _).symm
      _ ≤ 2 ^ (e₂.eval (outerLen enc p₁' q)) := Nat.pow_le_pow_right (by norm_num) he₂_ge

/-! ### Main theorem: single-template Arthur–Merlin statistical-distance distinguisher -/

/-- **Two-level Arthur–Merlin statistical-distance distinguisher**: given a polynomial-time map
`f : List α → β`, there is a single polynomial-time Arthur–Merlin verifier `(p₁', p₂', q₂', V₂')`
such that for any valid template query `q = ((s, t), ((y, z, j), a))` whose compressed outputs
have length `< s`:
* if the two branch distributions have statistical distance `1`, some dyadic level `j_b ≤ K * t`
  is accepted with **perfect completeness** (for every random pair `(r₁', r₂')`);
* if their statistical distance is `≤ 1 / 8`, at most `1 / 16` of random pairs `(r₁', r₂')` admit
  an accepted `(j_b, y₂')` for any `j_b ≤ K * t`. -/
theorem exists_templateDistinguisher {α β : Type} (enc : α ↪ List Bool) (encB : β ↪ List Bool)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB) :
    ∃ (p₁' p₂' q₂' : Polynomial ℕ) (V₂' : OuterQuery α × List Bool → Bool),
      ComputableInPolyTime V₂' (encPair (encOuterQuery enc) encBits) encBool ∧
      ∀ (q : TemplateQuery α),
        (∀ (b : Bool) (c : BitString q.1.2),
          (encB (f (templateTuple q b (List.ofFn c)))).length < q.1.1) →
        let s := q.1.1
        let t := q.1.2
        let K := 4 * t + 16
        let f₀ : BitString t → BitString s := fun c =>
          padBitString s (encB (f (templateTuple q false (List.ofFn c))))
        let f₁ : BitString t → BitString s := fun c =>
          padBitString s (encB (f (templateTuple q true (List.ofFn c))))
        let D₀ := (PMF.uniformOfFintype (BitString t)).map f₀
        let D₁ := (PMF.uniformOfFintype (BitString t)).map f₁
        (dist D₀ D₁ = 1 →
          ∃ j_b ≤ K * t,
            ∀ (r₁' : BitString (p₁'.eval (innerLen enc q)))
              (r₂' : BitString (p₂'.eval (outerLen enc p₁' q))),
              ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
                V₂' (((q, barEncode (K * t) j_b), List.ofFn r₁'),
                  List.ofFn r₂' ++ List.ofFn y₂') = true) ∧
        (dist D₀ D₁ ≤ 1 / 8 →
          16 * #{p : BitString (p₁'.eval (innerLen enc q)) ×
              BitString (p₂'.eval (outerLen enc p₁' q)) |
            ∃ j_b ≤ K * t, ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
              V₂' (((q, barEncode (K * t) j_b), List.ofFn p.1),
                List.ofFn p.2 ++ List.ofFn y₂') = true} ≤
          2 ^ (p₁'.eval (innerLen enc q)) * 2 ^ (p₂'.eval (outerLen enc p₁' q))) := by
  classical
  let N₁ : Polynomial ℕ := (4 * Polynomial.X + 16) * Polynomial.X
  let K₁ : InnerQuery α → ℕ := fun iq => 2 ^ barDecode iq.1.2
  have hK₁ : ComputableInPolyTime K₁ (encInnerQuery enc) encNat :=
    binary_two_pow.comp (cpoly_barDecode.comp (fst _ _).snd')
  have hK₁pos : ∀ iq, 0 < K₁ iq := fun _ => Nat.two_pow_pos _
  obtain ⟨p₁, q₁, V₁, hV₁, hSLB₁⟩ := exists_perfectlyComplete_verifier_of_card_certifiedSet
    (enc := encInnerQuery enc) (N := N₁) (c := 0) (cpoly_level1Test enc encB hf N₁) hK₁ hK₁pos
  let e₁ : Polynomial ℕ :=
    (4 * Polynomial.X + 16) * Polynomial.X + (4 * Polynomial.X + 16) * Polynomial.X +
      (4 * Polynomial.X + 16) + 6
  have he₁ : ∀ n, 1 ≤ e₁.eval n := fun n => by
    simp only [e₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]; omega
  obtain ⟨hV₁', hcomp₁', hsound₁'⟩ :=
    amplify_perfectlyComplete (p := p₁) (q := q₁) (e := e₁) hV₁ he₁
  let p₁' := 12 * e₁ * p₁
  let q₁' := 12 * e₁ * q₁
  let V₁' := arthurMerlinRepeat (encInnerQuery enc) (6 * e₁) p₁ q₁ V₁
  let N₂ : Polynomial ℕ := (4 * Polynomial.X + 16) * Polynomial.X
  let P_in : Polynomial ℕ := 16 * Polynomial.X ^ 2 + 76 * Polynomial.X + 36
  let c₂ : Polynomial ℕ := (4 * Polynomial.X + 16) + q₁'.comp P_in
  let K₂ : OuterQuery α → ℕ := fun oq => outerThreshold oq.1.1.1.2 (barDecode oq.1.2)
  have hK₂ : ComputableInPolyTime K₂ (encOuterQuery enc) encNat := cpoly_outerThreshold enc
  have hK₂pos : ∀ oq, 0 < K₂ oq := fun oq => outerThreshold_pos _ _
  obtain ⟨p₂, q₂, V₂, hV₂, hSLB₂⟩ := exists_perfectlyComplete_verifier_of_card_certifiedSet
    (enc := encOuterQuery enc) (N := N₂) (c := c₂) (cpoly_level2Test enc N₂ q₁' hV₁') hK₂ hK₂pos
  let e₂ : Polynomial ℕ := Polynomial.X + 5
  have he₂ : ∀ n, 1 ≤ e₂.eval n := fun n => by
    simp only [e₂, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]; omega
  obtain ⟨hV₂', hcomp₂', hsound₂'⟩ :=
    amplify_perfectlyComplete (p := p₂) (q := q₂) (e := e₂) hV₂ he₂
  let p₂' := 12 * e₂ * p₂
  let q₂' := 12 * e₂ * q₂
  let V₂' := arthurMerlinRepeat (encOuterQuery enc) (6 * e₂) p₂ q₂ V₂
  refine ⟨p₁', p₂', q₂', V₂', hV₂', fun q hshort => ?_⟩
  have hs_le_q : q.1.1 ≤ (encTemplateQuery enc q).length := by
    have h1 := length_le_encPair_left encUnary encUnary q.1
    have h2 := length_le_encPair_left (encPair encUnary encUnary)
      (encPair (encPair (encPair (encList enc) (encList enc)) encUnary) enc) q
    simpa [encUnary_apply] using h1.trans h2
  have ht_le_q : q.1.2 ≤ (encTemplateQuery enc q).length := by
    have h1 := length_le_encPair_right encUnary encUnary q.1
    have h2 := length_le_encPair_left (encPair encUnary encUnary)
      (encPair (encPair (encPair (encList enc) (encList enc)) encUnary) enc) q
    simpa [encUnary_apply] using h1.trans h2
  have hs_le_in : q.1.1 ≤ innerLen enc q := by simp only [innerLen]; omega
  have ht_le_in : q.1.2 ≤ innerLen enc q := by simp only [innerLen]; omega
  have hs_le_out : q.1.1 ≤ outerLen enc p₁' q := by simp only [outerLen]; omega
  have ht_le_out : q.1.2 ≤ outerLen enc p₁' q := by simp only [outerLen]; omega
  have hN₁_ge : (4 * q.1.2 + 16) * q.1.2 ≤ N₁.eval (innerLen enc q) := by
    simp only [N₁, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]; nlinarith
  have he₁_ge : (4 * q.1.2 + 16) * q.1.2 + 1 + (4 * q.1.2 + 16) * q.1.1 + (4 * q.1.2 + 16) + 5 ≤
      e₁.eval (innerLen enc q) := by
    simp only [e₁, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat]; nlinarith
  have he₂_ge : 5 + outerLen enc p₁' q ≤ e₂.eval (outerLen enc p₁' q) := by
    simp only [e₂, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat]; omega
  have hN₂_ge (j_b : ℕ) (hj : j_b ≤ (4 * q.1.2 + 16) * q.1.2)
      (r₁' : BitString (p₁'.eval (innerLen enc q))) :
      (4 * q.1.2 + 16) * q.1.1 ≤ N₂.eval (encOuterQuery enc
        ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b), List.ofFn r₁')).length := by
    rw [length_encOuterQuery_eq enc p₁' q (barEncode_length hj) List.length_ofFn]
    simp only [N₂, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_ofNat]; nlinarith
  have hc₂_ge (j_b : ℕ) (hj : j_b ≤ (4 * q.1.2 + 16) * q.1.2)
      (r₁' : BitString (p₁'.eval (innerLen enc q))) :
      (4 * q.1.2 + 16) + q₁'.eval (innerLen enc q) ≤ c₂.eval (encOuterQuery enc
        ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b), List.ofFn r₁')).length := by
    let oq := ((q, barEncode ((4 * q.1.2 + 16) * q.1.2) j_b), List.ofFn r₁')
    have hP := innerLen_le_poly_outerLen enc oq
    have hqmono : q₁'.eval (innerLen enc q) ≤ q₁'.eval (P_in.eval (encOuterQuery enc oq).length) :=
      Polynomial.eval_mono q₁' hP
    have htm : q.1.2 ≤ (encOuterQuery enc oq).length := by
      rw [length_encOuterQuery_eq enc p₁' q (barEncode_length hj) List.length_ofFn]; exact ht_le_out
    dsimp only [oq] at hqmono htm
    simp only [c₂, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_comp]
    omega
  exact ⟨templateDistinguisher_complete enc encB f N₁ N₂ c₂ p₁' q₁' p₂' q₂' V₁' V₂'
      (fun iq h => hcomp₁' iq ((hSLB₁ iq).1 h)) (fun oq h => hcomp₂' oq ((hSLB₂ oq).1 h))
      q hshort hN₁_ge hN₂_ge hc₂_ge,
    templateDistinguisher_sound enc encB f N₁ N₂ c₂ e₁ e₂ p₁' q₁' p₂' q₂' V₁' V₂'
      (fun iq h => hsound₁' iq ((hSLB₁ iq).2 h)) (fun oq h => hsound₂' oq ((hSLB₂ oq).2 h))
      q hshort hN₁_ge he₁_ge he₂_ge hN₂_ge hc₂_ge⟩

end Papers.arxiv_1706_07851
