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

public import CslibFrontier.Computability.Complexity.Classes.NP.Advice
public import CslibFrontier.Computability.Complexity.Classes.PH.Yap
public import CslibFrontier.Computability.Complexity.Parameterized.Distillation
public import Papers.arxiv_1706_07851.AndDistillationAM

import Cslib.Foundations.Data.Polynomial.Monotone
import CslibFrontier.Computability.Complexity.Classes.NP.Witness
import CslibFrontier.Computability.Complexity.CookLevin.Completeness
import CslibFrontier.Computability.Complexity.Problems.SAT.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Foundations.Combinatorics.FiniteCover.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Finset.Preimage

/-!
# Drucker's AND-Distillation Theorem (`coNP ⊆ NP/poly` and `PH = Σ₃`)

This module proves the class-wise AND-distillation theorem of Drucker [Drucker2015] in the
polynomial-equivalence-relation form underlying Proposition 9 of arXiv:1706.07851:

* If a problem `A` has a polynomial-time AND-compression `f : List α → β` with respect to a
  polynomial equivalence relation `r`, mapping every list of `t n` equivalent length-`n`
  instances to a word shorter than `s n` where `256 * s n ≤ t n` and `0 < t n`, then
  `Aᶜ ∈ NP/poly` (`compl_mem_NPPoly_of_andCompression`).
* If `A` is `NP`-hard, then `coNP ⊆ NP/poly` (`coNP_subset_NPPoly_of_andCompression`),
  equivalently `NP ⊆ coNP/poly` (`NP_subset_coNPPoly_of_andCompression`), and hence `PH = Σ₃`
  by Yap's theorem (`PH_eq_SigmaP_three_of_andCompression`).

The proof combines `exists_pair_templates_cover` (`AndDistillationCover.lean`), the two-level
Arthur–Merlin statistical-distance distinguisher `exists_templateDistinguisher`
(`AndDistillationAM.lean`), parallel error amplification preserving perfect completeness
(`amplify_perfectlyComplete`), and Adleman's fixed-coins lemma
(`Cslib.exists_cover_of_scaled_card_lt`).

## Main results

* `compl_mem_NPPoly_of_andCompression`: class-wise AND-compression puts `Aᶜ` in `NP/poly`.
* `coNP_subset_NPPoly_of_andCompression`: **Drucker's AND-distillation theorem** (`coNP ⊆ NP/poly`).
* `NP_subset_coNPPoly_of_andCompression`: equivalent `NP ⊆ coNP/poly` form.
* `PH_eq_SigmaP_three_of_andCompression`: polynomial-hierarchy collapse `PH = Σ₃` via Yap's theorem.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib Cslib.Complexity Cslib.Probability Cslib.Probability.PMF
  Turing.MultiTapeTM ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

/-! ### Advice layout and decoder -/

/-- One advice entry: a class representative `z` paired with pair-coin templates `((y, z'), j)`. -/
private abbrev AdviceEntry (α : Type) := α × List ((List α × List α) × ℕ)

/-- Full non-uniform advice for length `n`: `((s n, t n), entries)`. -/
private abbrev AdviceData (α : Type) := (ℕ × ℕ) × List (AdviceEntry α)

private abbrev encTemplate {α : Type} (enc : α ↪ List Bool) :
    ((List α × List α) × ℕ) ↪ List Bool :=
  encPair (encPair (encList enc) (encList enc)) encUnary

private abbrev encAdviceEntry {α : Type} (enc : α ↪ List Bool) : AdviceEntry α ↪ List Bool :=
  encPair enc (encList (encTemplate enc))

private abbrev encAdviceData {α : Type} (enc : α ↪ List Bool) : AdviceData α ↪ List Bool :=
  encPair (encPair encUnary encUnary) (encList (encAdviceEntry enc))

private def decAdviceData {α : Type} {enc : α ↪ List Bool} (D : Decoder enc) :
    Decoder (encAdviceData enc) :=
  Decoder.pair (Decoder.pair Decoder.unary Decoder.unary)
    (Decoder.list (Decoder.pair D
      (Decoder.list (Decoder.pair (Decoder.pair (Decoder.list D) (Decoder.list D)) Decoder.unary))))

/-! ### Prefix-projection counting lemma for Arthur's split coins -/

private lemma card_filter_split_prefix {l₁ l₂ L₁ L₂ : ℕ} (h₁ : l₁ ≤ L₁) (h₂ : l₂ ≤ L₂)
    (P : BitString l₁ × BitString l₂ → Prop) [DecidablePred P] :
    #{r : BitString (L₁ + L₂) |
      P (BitString.ofList l₁ ((List.ofFn r).take L₁),
         BitString.ofList l₂ ((List.ofFn r).drop L₁))} =
    2 ^ ((L₁ - l₁) + (L₂ - l₂)) * #{p : BitString l₁ × BitString l₂ | P p} := by
  let fwd : BitString (L₁ + L₂) →
      (BitString l₁ × BitString l₂) × (BitString (L₁ - l₁) × BitString (L₂ - l₂)) := fun r =>
    ((BitString.ofList l₁ ((List.ofFn r).take L₁),
      BitString.ofList l₂ ((List.ofFn r).drop L₁)),
     (BitString.ofList (L₁ - l₁) (((List.ofFn r).take L₁).drop l₁),
      BitString.ofList (L₂ - l₂) (((List.ofFn r).drop L₁).drop l₂)))
  have hbij : #{r : BitString (L₁ + L₂) |
        P (BitString.ofList l₁ ((List.ofFn r).take L₁),
           BitString.ofList l₂ ((List.ofFn r).drop L₁))} =
      #((univ.filter P) ×ˢ (univ : Finset (BitString (L₁ - l₁) × BitString (L₂ - l₂)))) := by
    refine Finset.card_bij (fun r _ => fwd r) ?_ ?_ ?_
    · intro r hr
      exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hr).2⟩, Finset.mem_univ _⟩
    · intro r₁ _ r₂ _ hEq
      have h1 := congrArg (fun x => List.ofFn x.1.1) hEq
      have h2 := congrArg (fun x => List.ofFn x.2.1) hEq
      have h3 := congrArg (fun x => List.ofFn x.1.2) hEq
      have h4 := congrArg (fun x => List.ofFn x.2.2) hEq
      have htake_eq {k n : ℕ} (hk : k ≤ n) (u : List Bool) (hu : u.length = n) :
          List.ofFn (BitString.ofList k u) = u.take k := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by omega)]
      have hdrop_eq {k n : ℕ} (hk : k ≤ n) (u : List Bool) (hu : u.length = n) :
          List.ofFn (BitString.ofList (n - k) (u.drop k)) = u.drop k :=
        BitString.ofFn_ofList (by rw [List.length_drop, hu])
      have hL1 (r : BitString (L₁ + L₂)) : ((List.ofFn r).take L₁).length = L₁ := by
        rw [List.length_take, List.length_ofFn, Nat.min_eq_left (Nat.le_add_right _ _)]
      have hL2 (r : BitString (L₁ + L₂)) : ((List.ofFn r).drop L₁).length = L₂ := by
        rw [List.length_drop, List.length_ofFn, Nat.add_sub_cancel_left]
      have ht1 : (List.ofFn r₁).take L₁ = (List.ofFn r₂).take L₁ := by
        rw [← List.take_append_drop l₁ ((List.ofFn r₁).take L₁),
          ← List.take_append_drop l₁ ((List.ofFn r₂).take L₁),
          ← htake_eq h₁ _ (hL1 r₁), ← htake_eq h₁ _ (hL1 r₂),
          ← hdrop_eq h₁ _ (hL1 r₁), ← hdrop_eq h₁ _ (hL1 r₂)]
        exact congrArg₂ (· ++ ·) h1 h2
      have hd1 : (List.ofFn r₁).drop L₁ = (List.ofFn r₂).drop L₁ := by
        rw [← List.take_append_drop l₂ ((List.ofFn r₁).drop L₁),
          ← List.take_append_drop l₂ ((List.ofFn r₂).drop L₁),
          ← htake_eq h₂ _ (hL2 r₁), ← htake_eq h₂ _ (hL2 r₂),
          ← hdrop_eq h₂ _ (hL2 r₁), ← hdrop_eq h₂ _ (hL2 r₂)]
        exact congrArg₂ (· ++ ·) h3 h4
      have hof : List.ofFn r₁ = List.ofFn r₂ := by
        rw [← List.take_append_drop L₁ (List.ofFn r₁), ← List.take_append_drop L₁ (List.ofFn r₂),
          ht1, hd1]
      funext i
      have hi := congrArg (fun l => l[i.val]?) hof
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, Option.some.injEq] at hi
      exact hi
    · rintro ⟨⟨p₁, p₂⟩, ⟨t₁, t₂⟩⟩ hmem
      have hp : P (p₁, p₂) := (Finset.mem_filter.1 (Finset.mem_product.1 hmem).1).2
      let u₁ := List.ofFn p₁ ++ List.ofFn t₁
      let u₂ := List.ofFn p₂ ++ List.ofFn t₂
      have hu₁ : u₁.length = L₁ := by
        simp only [u₁, List.length_append, List.length_ofFn]; omega
      have hu₂ : u₂.length = L₂ := by
        simp only [u₂, List.length_append, List.length_ofFn]; omega
      let r : BitString (L₁ + L₂) := BitString.ofList (L₁ + L₂) (u₁ ++ u₂)
      have hofr : List.ofFn r = u₁ ++ u₂ :=
        BitString.ofFn_ofList (by rw [List.length_append, hu₁, hu₂])
      have hrtake : (List.ofFn r).take L₁ = u₁ := by rw [hofr, List.take_left' hu₁]
      have hrdrop : (List.ofFn r).drop L₁ = u₂ := by rw [hofr, List.drop_left' hu₁]
      have hfwd : fwd r = ((p₁, p₂), (t₁, t₂)) := by
        simp only [fwd, hrtake, hrdrop, u₁, u₂, BitString.ofList_ofFn_append,
          List.drop_left' List.length_ofFn, BitString.ofList_ofFn]
      refine ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩, hfwd⟩
      have hfst := congrArg Prod.fst hfwd
      dsimp only [fwd] at hfst
      rwa [hfst]
  rw [hbij, Finset.card_product, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fun, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin,
    ← pow_add, mul_comm]

/-! ### Top-level Arthur–Merlin verifier combining all templates for a class -/

private noncomputable def pInTop : Polynomial ℕ := 16 * Polynomial.X ^ 2 + 88 * Polynomial.X + 28

private noncomputable def pOutTop (p₁' : Polynomial ℕ) : Polynomial ℕ :=
  (8 * Polynomial.X ^ 2 + 52 * Polynomial.X + 11) + p₁'.comp pInTop

private noncomputable def wReplyTop (p₁' q₂' : Polynomial ℕ) : Polynomial ℕ :=
  (4 * Polynomial.X + 16) * Polynomial.X + q₂'.comp (pOutTop p₁')

private noncomputable def pRandTop (p₁' p₂' : Polynomial ℕ) : Polynomial ℕ :=
  p₁'.comp pInTop + p₂'.comp (pOutTop p₁')

private noncomputable def qReplyTop (p₁' q₂' : Polynomial ℕ) : Polynomial ℕ :=
  Polynomial.X * wReplyTop p₁' q₂'

/-- Single-template check inside the top-level verifier. -/
private noncomputable def topSlotCheck {α : Type} (enc : α ↪ List Bool)
    (p₁' p₂' q₂' : Polynomial ℕ)
    (V₂' : OuterQuery α × List Bool → Bool)
    (m s t : ℕ) (a : α) (r₁_full r₂_full y_all : List Bool)
    (templates : List ((List α × List α) × ℕ)) (idx : ℕ) : Bool :=
  (templates[idx]?).elim false fun τ =>
    let K := 4 * t + 16
    let q : TemplateQuery α := ((s, t), (τ, a))
    let slot := BitString.listRow ((wReplyTop p₁' q₂').eval m) idx y_all
    let j_b := barDecode (slot.take (K * t))
    let j_bar := barEncode (K * t) j_b
    let y₂' := (slot.drop (K * t)).take (q₂'.eval (outerLen enc p₁' q))
    let r₁' := r₁_full.take (p₁'.eval (innerLen enc q))
    let r₂' := r₂_full.take (p₂'.eval (outerLen enc p₁' q))
    V₂' (((q, j_bar), r₁'), r₂' ++ y₂')

/-- Top-level Arthur–Merlin verifier checking every template in the advice entry matching `a`. -/
private noncomputable def topVerifier {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    (r : α × α → Bool) (p₁' p₂' q₂' : Polynomial ℕ)
    (V₂' : OuterQuery α × List Bool → Bool) : (List Bool × α) × List Bool → Bool :=
  fun x =>
    let m := (encPair encBits enc x.1).length
    let adv := (decAdviceData D).decode x.1.1
    let s := adv.1.1
    let t := adv.1.2
    let r_all := x.2.take ((pRandTop p₁' p₂').eval m)
    let y_all := x.2.drop ((pRandTop p₁' p₂').eval m)
    let r₁_full := r_all.take ((p₁'.comp pInTop).eval m)
    let r₂_full := r_all.drop ((p₁'.comp pInTop).eval m)
    (adv.2.find? fun e => r (e.1, x.1.2)).elim false fun e =>
      (List.range e.2.length).all fun idx =>
        topSlotCheck enc p₁' p₂' q₂' V₂' m s t x.1.2 r₁_full r₂_full y_all e.2 idx

private lemma cpoly_topSlotCheck {α : Type} (enc : α ↪ List Bool) (p₁' p₂' q₂' : Polynomial ℕ)
    {V₂' : OuterQuery α × List Bool → Bool}
    (hV₂' : ComputableInPolyTime V₂' (encPair (encOuterQuery enc) encBits) encBool) :
    ComputableInPolyTime
      (fun u : (((((((ℕ × ℕ) × ℕ) × α) × List Bool) × List Bool) × List Bool) ×
          List ((List α × List α) × ℕ)) × ℕ =>
        topSlotCheck enc p₁' p₂' q₂' V₂'
          u.1.1.1.1.1.1.1.1 u.1.1.1.1.1.1.1.2 u.1.1.1.1.1.1.2 u.1.1.1.1.1.2
          u.1.1.1.1.2 u.1.1.1.2 u.1.1.2 u.1.2 u.2)
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        encUnary) enc) encBits) encBits) encBits) (encList (encTemplate enc))) encUnary)
      encBool := by
  unfold topSlotCheck
  let encL := encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
    encUnary) enc) encBits) encBits) encBits) (encList (encTemplate enc))
  let encIn := encPair encL encUnary
  let encQ := encPair encIn (encTemplate enc)
  have hm := (fst encL encUnary).fst'.fst'.fst'.fst'.fst'.fst'.fst'
  have hs := (fst encL encUnary).fst'.fst'.fst'.fst'.fst'.fst'.snd'
  have ht := (fst encL encUnary).fst'.fst'.fst'.fst'.fst'.snd'
  have ha := (fst encL encUnary).fst'.fst'.fst'.fst'.snd'
  have hr1 := (fst encL encUnary).fst'.fst'.fst'.snd'
  have hr2 := (fst encL encUnary).fst'.fst'.snd'
  have hy := (fst encL encUnary).fst'.snd'
  have hts := (fst encL encUnary).snd'
  have hidx := snd encL encUnary
  have hm' := hm.comp (fst encIn (encTemplate enc))
  have hs' := hs.comp (fst encIn (encTemplate enc))
  have ht' := ht.comp (fst encIn (encTemplate enc))
  have ha' := ha.comp (fst encIn (encTemplate enc))
  have hr1' := hr1.comp (fst encIn (encTemplate enc))
  have hr2' := hr2.comp (fst encIn (encTemplate enc))
  have hy' := hy.comp (fst encIn (encTemplate enc))
  have hidx' := hidx.comp (fst encIn (encTemplate enc))
  have hτ := snd encIn (encTemplate enc)
  have hK' := unary_add' (unary_mul' (const 4) ht') (const 16)
  have hKt' := unary_mul' hK' ht'
  have hq : ComputableInPolyTime
      (fun v : ((((((((ℕ × ℕ) × ℕ) × α) × List Bool) × List Bool) × List Bool) ×
          List ((List α × List α) × ℕ)) × ℕ) × ((List α × List α) × ℕ) =>
        ((v.1.1.1.1.1.1.1.1.2, v.1.1.1.1.1.1.1.2), (v.2, v.1.1.1.1.1.1.2)))
      encQ (encTemplateQuery enc) :=
    (hs'.prod ht').prod (hτ.prod ha')
  have hslot := bitsRowWithInput ((unary_eval (wReplyTop p₁' q₂')).comp hm') hidx' hy'
  have hjb := cpoly_barDecode.comp (bitsTakeWithInput hslot hKt')
  have hjbar := cpoly_barEncode.comp (hKt'.prod hjb)
  have hin := (cpoly_innerLen enc).comp hq
  have hout := (cpoly_outerLen enc p₁').comp hq
  have hy2 := bitsTakeWithInput (bitsDropWithInput hslot hKt') ((unary_eval q₂').comp hout)
  have hr1t := bitsTakeWithInput hr1' ((unary_eval p₁').comp hin)
  have hr2t := bitsTakeWithInput hr2' ((unary_eval p₂').comp hout)
  have hbody : ComputableInPolyTime
      (fun v : ((((((((ℕ × ℕ) × ℕ) × α) × List Bool) × List Bool) × List Bool) ×
          List ((List α × List α) × ℕ)) × ℕ) × ((List α × List α) × ℕ) =>
        let K := 4 * v.1.1.1.1.1.1.1.2 + 16
        let q : TemplateQuery α :=
          ((v.1.1.1.1.1.1.1.1.2, v.1.1.1.1.1.1.1.2), (v.2, v.1.1.1.1.1.1.2))
        let slot := BitString.listRow ((wReplyTop p₁' q₂').eval v.1.1.1.1.1.1.1.1.1)
          v.1.2 v.1.1.1.2
        let j_b := barDecode (slot.take (K * v.1.1.1.1.1.1.1.2))
        let j_bar := barEncode (K * v.1.1.1.1.1.1.1.2) j_b
        let y₂' := (slot.drop (K * v.1.1.1.1.1.1.1.2)).take (q₂'.eval (outerLen enc p₁' q))
        let r₁' := v.1.1.1.1.1.2.take (p₁'.eval (innerLen enc q))
        let r₂' := v.1.1.1.1.2.take (p₂'.eval (outerLen enc p₁' q))
        V₂' (((q, j_bar), r₁'), r₂' ++ y₂')) encQ encBool :=
    hV₂'.comp (((hq.prod hjbar).prod hr1t).prod (bitsAppend hr2t hy2))
  exact optionElimWithInput
    (body := fun u τ =>
      let K := 4 * u.1.1.1.1.1.1.2 + 16
      let q : TemplateQuery α := ((u.1.1.1.1.1.1.1.2, u.1.1.1.1.1.1.2), (τ, u.1.1.1.1.1.2))
      let slot := BitString.listRow ((wReplyTop p₁' q₂').eval u.1.1.1.1.1.1.1.1) u.2 u.1.1.2
      let j_b := barDecode (slot.take (K * u.1.1.1.1.1.1.2))
      let j_bar := barEncode (K * u.1.1.1.1.1.1.2) j_b
      let y₂' := (slot.drop (K * u.1.1.1.1.1.1.2)).take (q₂'.eval (outerLen enc p₁' q))
      let r₁' := u.1.1.1.1.2.take (p₁'.eval (innerLen enc q))
      let r₂' := u.1.1.1.2.take (p₂'.eval (outerLen enc p₁' q))
      V₂' (((q, j_bar), r₁'), r₂' ++ y₂'))
    (getElem? hts hidx) (const false) hbody

private lemma cpoly_topVerifier {α : Type} {enc : α ↪ List Bool} (D : Decoder enc)
    {r : α × α → Bool} (hr : ComputableInPolyTime r (encPair enc enc) encBool)
    (p₁' p₂' q₂' : Polynomial ℕ) {V₂' : OuterQuery α × List Bool → Bool}
    (hV₂' : ComputableInPolyTime V₂' (encPair (encOuterQuery enc) encBits) encBool) :
    ComputableInPolyTime (topVerifier D r p₁' p₂' q₂' V₂')
      (encPair (encPair encBits enc) encBits) encBool := by
  unfold topVerifier
  let encWA := encPair encBits enc
  let encIn := encPair encWA encBits
  have hx1 : ComputableInPolyTime (fun x : (List Bool × α) × List Bool => x.1) encIn encWA :=
    fst encWA encBits
  have hx2 : ComputableInPolyTime (fun x : (List Bool × α) × List Bool => x.2) encIn encBits :=
    snd encWA encBits
  have hw := hx1.fst'
  have ha := hx1.snd'
  have hm : ComputableInPolyTime (fun x : (List Bool × α) × List Bool => (encWA x.1).length)
      encIn encUnary := (encoding_length encWA).comp hx1
  have hadv : ComputableInPolyTime
      (fun x : (List Bool × α) × List Bool => (decAdviceData D).decode x.1.1)
      encIn (encAdviceData enc) := (decAdviceData D).computableInPolyTime.comp hw
  have hs := hadv.fst'.fst'
  have ht := hadv.fst'.snd'
  have hentries := hadv.snd'
  have hr_all := bitsTakeWithInput hx2 ((unary_eval (pRandTop p₁' p₂')).comp hm)
  have hy_all := bitsDropWithInput hx2 ((unary_eval (pRandTop p₁' p₂')).comp hm)
  have hr1_full := bitsTakeWithInput hr_all ((unary_eval (p₁'.comp pInTop)).comp hm)
  have hr2_full := bitsDropWithInput hr_all ((unary_eval (p₁'.comp pInTop)).comp hm)
  have hfind : ComputableInPolyTime
      (fun x : (List Bool × α) × List Bool =>
        ((decAdviceData D).decode x.1.1).2.find? fun e => r (e.1, x.1.2))
      encIn (encOption (encAdviceEntry enc)) :=
    findWithInput hentries
      (hr.comp ((snd encIn (encAdviceEntry enc)).fst'.prod
        (ha.comp (fst encIn (encAdviceEntry enc)))))
  let encQ := encPair encIn (encAdviceEntry enc)
  have hm' := hm.comp (fst encIn (encAdviceEntry enc))
  have hs' := hs.comp (fst encIn (encAdviceEntry enc))
  have ht' := ht.comp (fst encIn (encAdviceEntry enc))
  have ha' := ha.comp (fst encIn (encAdviceEntry enc))
  have hr1' := hr1_full.comp (fst encIn (encAdviceEntry enc))
  have hr2' := hr2_full.comp (fst encIn (encAdviceEntry enc))
  have hy' := hy_all.comp (fst encIn (encAdviceEntry enc))
  have hets := (snd encIn (encAdviceEntry enc)).snd'
  have hpack : ComputableInPolyTime
      (fun v : ((List Bool × α) × List Bool) × AdviceEntry α =>
        ((((((((encWA v.1.1).length, ((decAdviceData D).decode v.1.1.1).1.1),
          ((decAdviceData D).decode v.1.1.1).1.2), v.1.1.2),
          (v.1.2.take ((pRandTop p₁' p₂').eval (encWA v.1.1).length)).take
            ((p₁'.comp pInTop).eval (encWA v.1.1).length)),
          (v.1.2.take ((pRandTop p₁' p₂').eval (encWA v.1.1).length)).drop
            ((p₁'.comp pInTop).eval (encWA v.1.1).length)),
          v.1.2.drop ((pRandTop p₁' p₂').eval (encWA v.1.1).length)), v.2.2))
      encQ
      (encPair (encPair (encPair (encPair (encPair (encPair (encPair encUnary encUnary)
        encUnary) enc) encBits) encBits) encBits) (encList (encTemplate enc))) :=
    ((((((hm'.prod hs').prod ht').prod ha').prod hr1').prod hr2').prod hy').prod hets
  have hslot_poly : ComputableInPolyTime
      (fun p : (((List Bool × α) × List Bool) × AdviceEntry α) × ℕ =>
        topSlotCheck enc p₁' p₂' q₂' V₂' (encWA p.1.1.1).length
          ((decAdviceData D).decode p.1.1.1.1).1.1 ((decAdviceData D).decode p.1.1.1.1).1.2
          p.1.1.1.2
          ((p.1.1.2.take ((pRandTop p₁' p₂').eval (encWA p.1.1.1).length)).take
            ((p₁'.comp pInTop).eval (encWA p.1.1.1).length))
          ((p.1.1.2.take ((pRandTop p₁' p₂').eval (encWA p.1.1.1).length)).drop
            ((p₁'.comp pInTop).eval (encWA p.1.1.1).length))
          (p.1.1.2.drop ((pRandTop p₁' p₂').eval (encWA p.1.1.1).length))
          p.1.2.2 p.2) (encPair encQ encUnary) encBool :=
    ((cpoly_topSlotCheck enc p₁' p₂' q₂' hV₂').comp
      ((hpack.comp (fst encQ encUnary)).prod (snd encQ encUnary))).of_enc_eq fun _ => rfl
  have hrange : ComputableInPolyTime
      (fun v : ((List Bool × α) × List Bool) × AdviceEntry α => List.range v.2.2.length)
      encQ (encList encUnary) :=
    (range.comp ((length_list (encTemplate enc)).comp hets)).of_enc_eq fun _ => rfl
  have hall : ComputableInPolyTime
      (fun v : ((List Bool × α) × List Bool) × AdviceEntry α =>
        (List.range v.2.2.length).all fun idx =>
          topSlotCheck enc p₁' p₂' q₂' V₂' (encWA v.1.1).length
            ((decAdviceData D).decode v.1.1.1).1.1 ((decAdviceData D).decode v.1.1.1).1.2
            v.1.1.2
            ((v.1.2.take ((pRandTop p₁' p₂').eval (encWA v.1.1).length)).take
              ((p₁'.comp pInTop).eval (encWA v.1.1).length))
            ((v.1.2.take ((pRandTop p₁' p₂').eval (encWA v.1.1).length)).drop
              ((p₁'.comp pInTop).eval (encWA v.1.1).length))
            (v.1.2.drop ((pRandTop p₁' p₂').eval (encWA v.1.1).length))
            v.2.2 idx) encQ encBool :=
    allWithInput
      (test := fun v idx =>
        topSlotCheck enc p₁' p₂' q₂' V₂' (encWA v.1.1).length
          ((decAdviceData D).decode v.1.1.1).1.1 ((decAdviceData D).decode v.1.1.1).1.2
          v.1.1.2
          ((v.1.2.take ((pRandTop p₁' p₂').eval (encWA v.1.1).length)).take
            ((p₁'.comp pInTop).eval (encWA v.1.1).length))
          ((v.1.2.take ((pRandTop p₁' p₂').eval (encWA v.1.1).length)).drop
            ((p₁'.comp pInTop).eval (encWA v.1.1).length))
          (v.1.2.drop ((pRandTop p₁' p₂').eval (encWA v.1.1).length))
          v.2.2 idx)
      hrange hslot_poly
  exact optionElimWithInput
    (body := fun x e =>
      (List.range e.2.length).all fun idx =>
        topSlotCheck enc p₁' p₂' q₂' V₂' (encWA x.1).length
          ((decAdviceData D).decode x.1.1).1.1 ((decAdviceData D).decode x.1.1).1.2
          x.1.2
          ((x.2.take ((pRandTop p₁' p₂').eval (encWA x.1).length)).take
            ((p₁'.comp pInTop).eval (encWA x.1).length))
          ((x.2.take ((pRandTop p₁' p₂').eval (encWA x.1).length)).drop
            ((p₁'.comp pInTop).eval (encWA x.1).length))
          (x.2.drop ((pRandTop p₁' p₂').eval (encWA x.1).length))
          e.2 idx)
    hfind (const false) hall

/-! ### Constructing polynomial-size covering advice for each input length `n` -/

private lemma exists_andCompression_advice {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    {r : α × α → Bool} (hr : Equivalence fun a b => r (a, b) = true)
    (f : List α → β)
    (hAND : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∀ a ∈ l, a ∈ A))
    (s t : ℕ → ℕ) (n : ℕ) (htpos : 0 < t n) (hts : 256 * s n ≤ t n)
    (hshort : ∀ l : List α, l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < s n)
    (T : Finset α) (hT : ∀ a, (enc a).length ≤ n → ∃ z ∈ T, r (z, a) = true) :
    ∃ entries : List (AdviceEntry α),
      entries.length ≤ #T ∧
      (∀ e ∈ entries, (enc e.1).length = n ∧ e.2.length ≤ n + 1 ∧
        ∀ τ ∈ e.2, τ.1.1.length = t n ∧ τ.1.2.length = t n ∧ τ.2 < t n ∧
          (∀ x ∈ τ.1.1, (enc x).length = n ∧ x ∈ A ∧ r (e.1, x) = true) ∧
          (∀ x ∈ τ.1.2, (enc x).length = n ∧ x ∈ A ∧ r (e.1, x) = true)) ∧
      (∀ a, (enc a).length = n → ∃ e ∈ entries, r (e.1, a) = true) ∧
      (∀ e ∈ entries, ∀ a, (enc a).length = n → r (e.1, a) = true → a ∈ A →
        ∃ τ ∈ e.2,
          let q : TemplateQuery α := ((s n, t n), (τ, a))
          let f₀ : BitString (t n) → BitString (s n) := fun c =>
            padBitString (s n) (encB (f (templateTuple q false (List.ofFn c))))
          let f₁ : BitString (t n) → BitString (s n) := fun c =>
            padBitString (s n) (encB (f (templateTuple q true (List.ofFn c))))
          dist ((PMF.uniformOfFintype (BitString (t n))).map f₀)
            ((PMF.uniformOfFintype (BitString (t n))).map f₁) ≤ 1 / 8) ∧
      (∀ e ∈ entries, ∀ a, (enc a).length = n → r (e.1, a) = true → a ∉ A →
        ∀ τ ∈ e.2,
          let q : TemplateQuery α := ((s n, t n), (τ, a))
          let f₀ : BitString (t n) → BitString (s n) := fun c =>
            padBitString (s n) (encB (f (templateTuple q false (List.ofFn c))))
          let f₁ : BitString (t n) → BitString (s n) := fun c =>
            padBitString (s n) (encB (f (templateTuple q true (List.ofFn c))))
          dist ((PMF.uniformOfFintype (BitString (t n))).map f₀)
            ((PMF.uniformOfFintype (BitString (t n))).map f₁) = 1) := by
  classical
  let allN : Finset α :=
    ((univ : Finset (BitString n)).image List.ofFn).preimage enc enc.injective.injOn
  have hallN (a : α) : a ∈ allN ↔ (enc a).length = n := by
    simp only [allN, Finset.mem_preimage, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨b, hb⟩ => hb ▸ List.length_ofFn,
      fun h => ⟨BitString.ofList n (enc a), BitString.ofFn_ofList h⟩⟩
  have hallN_card : #allN ≤ 2 ^ n := by
    calc #allN
        ≤ #((univ : Finset (BitString n)).image List.ofFn) :=
          Finset.card_le_card_of_injOn enc (fun a ha => Finset.mem_preimage.1 ha)
            enc.injective.injOn
      _ ≤ Fintype.card (BitString n) := Finset.card_image_le
      _ = 2 ^ n := by simp [BitString, Fintype.card_bool, Fintype.card_fin]
  -- Replace each occupied class representative `z ∈ T` by a length-`n` representative `rep z`.
  let reps : List α := T.toList.filterMap fun z =>
    if hne : (allN.filter fun a => r (z, a) = true).Nonempty then some hne.choose else none
  have hreps_len : reps.length ≤ #T := by
    simpa [Finset.length_toList] using List.length_filterMap_le _ T.toList
  have hreps_enc : ∀ z' ∈ reps, (enc z').length = n := by
    intro z' hz'
    simp only [reps, List.mem_filterMap, Finset.mem_toList] at hz'
    obtain ⟨z, _, hz''⟩ := hz'
    split_ifs at hz'' with hne
    simp only [Option.some.injEq] at hz''
    subst hz''
    exact (hallN _).1 (Finset.mem_filter.1 hne.choose_spec).1
  have hreps_cov : ∀ a, (enc a).length = n → ∃ z' ∈ reps, r (z', a) = true := by
    intro a ha
    obtain ⟨z, hzT, hza⟩ := hT a ha.le
    have hne : (allN.filter fun x => r (z, x) = true).Nonempty :=
      ⟨a, Finset.mem_filter.2 ⟨(hallN a).2 ha, hza⟩⟩
    refine ⟨hne.choose, ?_, ?_⟩
    · simp only [reps, List.mem_filterMap, Finset.mem_toList]
      exact ⟨z, hzT, by simp [hne]⟩
    · exact hr.trans (hr.symm (Finset.mem_filter.1 hne.choose_spec).2) hza
  let F : (Fin (t n) → α) → BitString (s n) := fun x =>
    padBitString (s n) (encB (f (List.ofFn x)))
  have hW : Fintype.card (BitString (s n)) ≤ 2 ^ (s n) := by
    simp [BitString, Fintype.card_bool, Fintype.card_fin]
  let Yz (z : α) : Finset α := allN.filter fun a => a ∈ A ∧ r (z, a) = true
  have hcover (z : α) : ∃ L : List ((Fin (t n) → α) × (Fin (t n) → α) × Fin (t n)),
      L.length ≤ n + 1 ∧
      (∀ τ ∈ L, (∀ i, τ.1 i ∈ Yz z) ∧ (∀ i, τ.2.1 i ∈ Yz z)) ∧
      ∀ a ∈ Yz z, ∃ τ ∈ L,
        dist (pairDist0 F τ.1 τ.2.1 τ.2.2) (pairDist1 F τ.1 τ.2.1 τ.2.2 a) ≤ 1 / 8 :=
    exists_pair_templates_cover htpos hts hW F n (Yz z)
      ((Finset.card_filter_le _ _).trans hallN_card)
  choose L hLlen hLmem hLcov using hcover
  let entries : List (AdviceEntry α) := reps.map fun z =>
    (z, (L z).map fun τ => ((List.ofFn τ.1, List.ofFn τ.2.1), τ.2.2.val))
  refine ⟨entries, by simpa [entries] using hreps_len, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [entries, List.mem_map] at he
    obtain ⟨z, hzR, rfl⟩ := he
    refine ⟨hreps_enc z hzR, by simp [hLlen z], ?_⟩
    intro τ hτ
    simp only [List.mem_map] at hτ
    obtain ⟨⟨y, z', j⟩, hmem, rfl⟩ := hτ
    obtain ⟨hy, hz'⟩ := hLmem z (y, z', j) hmem
    refine ⟨by simp, by simp, j.isLt, fun x hx => ?_, fun x hx => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      have hi := Finset.mem_filter.1 (hy i)
      exact ⟨(hallN _).1 hi.1, hi.2.1, hi.2.2⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      have hi := Finset.mem_filter.1 (hz' i)
      exact ⟨(hallN _).1 hi.1, hi.2.1, hi.2.2⟩
  · intro a ha
    obtain ⟨z, hzR, hza⟩ := hreps_cov a ha
    exact ⟨(z, (L z).map fun τ => ((List.ofFn τ.1, List.ofFn τ.2.1), τ.2.2.val)),
      List.mem_map.2 ⟨z, hzR, rfl⟩, hza⟩
  · intro e he a ha hza haA
    simp only [entries, List.mem_map] at he
    obtain ⟨z, _, rfl⟩ := he
    obtain ⟨⟨y, z', j⟩, hmem, hdist⟩ :=
      hLcov z a (Finset.mem_filter.2 ⟨(hallN a).2 ha, haA, hza⟩)
    refine ⟨((List.ofFn y, List.ofFn z'), j.val),
      List.mem_map.2 ⟨(y, z', j), hmem, rfl⟩, ?_⟩
    have hf0 : (fun c : BitString (t n) =>
          padBitString (s n) (encB (f (templateTuple ((s n, t n),
            (((List.ofFn y, List.ofFn z'), j.val), a)) false (List.ofFn c))))) =
        fun c => F (Function.update (mixTuple y z' c) j (z' j)) := by
      funext c
      rw [templateTuple_ofFn List.length_ofFn List.length_ofFn j.isLt false c]
      simp [F]
    have hf1 : (fun c : BitString (t n) =>
          padBitString (s n) (encB (f (templateTuple ((s n, t n),
            (((List.ofFn y, List.ofFn z'), j.val), a)) true (List.ofFn c))))) =
        fun c => F (Function.update (mixTuple y z' c) j a) := by
      funext c
      rw [templateTuple_ofFn List.length_ofFn List.length_ofFn j.isLt true c]
      simp [F]
    simpa only [hf0, hf1, pairDist0_eq_map, pairDist1_eq_map] using hdist
  · intro e he a ha hza haA τ hτ
    simp only [entries, List.mem_map] at he
    obtain ⟨z, _, rfl⟩ := he
    simp only [List.mem_map] at hτ
    obtain ⟨⟨y, z', j⟩, hmem, rfl⟩ := hτ
    obtain ⟨hy, hz'⟩ := hLmem z (y, z', j) hmem
    let q : TemplateQuery α := ((s n, t n), (((List.ofFn y, List.ofFn z'), j.val), a))
    let f₀ : BitString (t n) → BitString (s n) := fun c =>
      padBitString (s n) (encB (f (templateTuple q false (List.ofFn c))))
    let f₁ : BitString (t n) → BitString (s n) := fun c =>
      padBitString (s n) (encB (f (templateTuple q true (List.ofFn c))))
    refine dist_eq_one_of_disjoint_support fun w hw0 => ?_
    have hw0_supp : w ∈ ((PMF.uniformOfFintype (BitString (t n))).map f₀).support :=
      (PMF.mem_support_iff _ _).2 hw0
    obtain ⟨c₀, _, hc₀⟩ := (PMF.mem_support_map_iff _ _ _).1 hw0_supp
    by_contra hw1
    obtain ⟨c₁, _, hc₁⟩ := (PMF.mem_support_map_iff _ _ _).1 ((PMF.mem_support_iff _ _).2 hw1)
    have htup_len (b : Bool) (c : BitString (t n)) :
        (templateTuple q b (List.ofFn c)).length = t n := templateTuple_length q b (List.ofFn c)
    have htup_ne (b : Bool) (c : BitString (t n)) : templateTuple q b (List.ofFn c) ≠ [] :=
      List.ne_nil_of_length_pos ((htup_len b c).symm ▸ htpos)
    have htup_mem (b : Bool) (c : BitString (t n)) :
        ∀ x ∈ templateTuple q b (List.ofFn c), (enc x).length = n ∧ r (z, x) = true := by
      intro x hx
      rw [templateTuple_ofFn List.length_ofFn List.length_ofFn j.isLt b c] at hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      by_cases hij : i = j
      · subst hij
        simp only [Function.update_self]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, List.getElem_ofFn]
          have hi := Finset.mem_filter.1 (hz' i)
          exact ⟨(hallN _).1 hi.1, hi.2.2⟩
        · simp only [↓reduceIte]
          exact ⟨ha, hza⟩
      · simp only [Function.update_of_ne hij, mixTuple_apply, List.getElem_ofFn]
        cases c i
        · have hi := Finset.mem_filter.1 (hz' i)
          exact ⟨(hallN _).1 hi.1, hi.2.2⟩
        · have hi := Finset.mem_filter.1 (hy i)
          exact ⟨(hallN _).1 hi.1, hi.2.2⟩
    have htup_rel (b : Bool) (c : BitString (t n)) :
        ∀ x ∈ templateTuple q b (List.ofFn c), ∀ x' ∈ templateTuple q b (List.ofFn c),
          r (x, x') = true := fun x hx x' hx' =>
      hr.trans (hr.symm (htup_mem b c x hx).2) (htup_mem b c x' hx').2
    have hsh0 : (encB (f (templateTuple q false (List.ofFn c₀)))).length < s n :=
      hshort _ (htup_len false c₀) (fun x hx => (htup_mem false c₀ x hx).1) (htup_rel false c₀)
    have hsh1 : (encB (f (templateTuple q true (List.ofFn c₁)))).length < s n :=
      hshort _ (htup_len true c₁) (fun x hx => (htup_mem true c₁ x hx).1) (htup_rel true c₁)
    have hfeq : f (templateTuple q false (List.ofFn c₀)) =
        f (templateTuple q true (List.ofFn c₁)) :=
      encB.injective (padBitString_inj hsh0 hsh1 (hc₀.trans hc₁.symm))
    have h0inB : f (templateTuple q false (List.ofFn c₀)) ∈ B := by
      rw [hAND _ (htup_ne false c₀) (htup_rel false c₀)]
      intro x hx
      rw [templateTuple_ofFn List.length_ofFn List.length_ofFn j.isLt false c₀] at hx
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
      by_cases hij : i = j
      · subst hij; simp only [Function.update_self, Bool.false_eq_true, ↓reduceIte,
          List.getElem_ofFn]; exact (Finset.mem_filter.1 (hz' i)).2.1
      · simp only [Function.update_of_ne hij, mixTuple_apply, List.getElem_ofFn]
        cases c₀ i
        · exact (Finset.mem_filter.1 (hz' i)).2.1
        · exact (Finset.mem_filter.1 (hy i)).2.1
    have h1notB : f (templateTuple q true (List.ofFn c₁)) ∉ B := by
      rw [hAND _ (htup_ne true c₁) (htup_rel true c₁)]
      intro hall
      apply haA
      apply hall
      rw [templateTuple_ofFn List.length_ofFn List.length_ofFn j.isLt true c₁]
      refine List.mem_ofFn.2 ⟨j, ?_⟩
      simp
    exact h1notB (hfeq ▸ h0inB)

/-! ### Encoding-length bounds for constructed advice -/

private lemma templateQuery_bounds_of_mem_advice {α : Type} (enc : α ↪ List Bool)
    (adv : AdviceData α) (e : AdviceEntry α) (he : e ∈ adv.2)
    (τ : (List α × List α) × ℕ) (hτ : τ ∈ e.2) (a : α) (p₁' q₂' : Polynomial ℕ) :
    let m := (encPair encBits enc (encAdviceData enc adv, a)).length
    let q : TemplateQuery α := ((adv.1.1, adv.1.2), (τ, a))
    let K := 4 * adv.1.2 + 16
    innerLen enc q ≤ pInTop.eval m ∧
    outerLen enc p₁' q ≤ (pOutTop p₁').eval m ∧
    K * adv.1.2 + q₂'.eval (outerLen enc p₁' q) ≤ (wReplyTop p₁' q₂').eval m ∧
    e.2.length ≤ m := by
  intro m q K
  set w := encAdviceData enc adv
  have hw_le : w.length ≤ m := by
    have := length_le_encPair_left encBits enc (w, a)
    simpa only [encBits_apply] using this
  have ha_le : (enc a).length ≤ m := length_le_encPair_right encBits enc (w, a)
  have hst_le : (encPair encUnary encUnary adv.1).length ≤ m :=
    (length_le_encPair_left (encPair encUnary encUnary) (encList (encAdviceEntry enc)) adv).trans
      hw_le
  have hs_le : adv.1.1 ≤ m := by
    have h := (length_le_encPair_left encUnary encUnary adv.1).trans hst_le
    simpa [encUnary_apply] using h
  have ht_le : adv.1.2 ≤ m := by
    have h := (length_le_encPair_right encUnary encUnary adv.1).trans hst_le
    simpa [encUnary_apply] using h
  have hent_le : (encAdviceEntry enc e).length ≤ m :=
    ((length_le_encList_of_mem (encAdviceEntry enc) he).trans
      (length_le_encPair_right (encPair encUnary encUnary) (encList (encAdviceEntry enc))
        adv)).trans hw_le
  have hts_le : (encList (encTemplate enc) e.2).length ≤ m :=
    (length_le_encPair_right enc (encList (encTemplate enc)) e).trans hent_le
  have hτ_le : (encTemplate enc τ).length ≤ m :=
    (length_le_encList_of_mem (encTemplate enc) hτ).trans hts_le
  have hLq_le : (encTemplateQuery enc q).length ≤ 5 * m + 2 := by
    change (encPair (encPair encUnary encUnary)
      (encPair (encTemplate enc) enc) (adv.1, (τ, a))).length ≤ 5 * m + 2
    have h1 := length_encPair (enc₁ := encPair encUnary encUnary)
      (enc₂ := encPair (encTemplate enc) enc) (adv.1, (τ, a))
    have h2 := length_encPair (enc₁ := encTemplate enc) (enc₂ := enc) (τ, a)
    dsimp only at h1 h2
    omega
  have hin : innerLen enc q ≤ pInTop.eval m := by
    simp only [innerLen_eq, pInTop, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, q]
    nlinarith
  have hout : outerLen enc p₁' q ≤ (pOutTop p₁').eval m := by
    have hp1 := Polynomial.eval_mono p₁' hin
    simp only [outerLen_eq, pOutTop, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_comp, q]
    nlinarith
  have hwr : K * adv.1.2 + q₂'.eval (outerLen enc p₁' q) ≤ (wReplyTop p₁' q₂').eval m := by
    have hq2 := Polynomial.eval_mono q₂' hout
    simp only [wReplyTop, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_comp, K]
    nlinarith
  have helen : e.2.length ≤ m :=
    (length_le_length_encList (encTemplate enc) e.2).trans hts_le
  exact ⟨hin, hout, hwr, helen⟩

/-! ### Main theorems: Drucker's AND-distillation (`coNP ⊆ NP/poly` and `PH = Σ₃`) -/

/-- **Class-wise AND-compression puts the complement in `NP/poly`** (Drucker [Drucker2015]):
let `r` be a polynomial equivalence relation, and let `f : List α → β` be computable in
polynomial time with the AND property on nonempty lists of pairwise related instances. If, for
polynomially bounded `s, t` with `0 < t n` and `256 * s n ≤ t n`, every list of `t n` pairwise
related length-`n` instances maps to a word shorter than `s n`, then `Aᶜ ∈ NP/poly`. -/
theorem compl_mem_NPPoly_of_andCompression {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (D : Decoder enc) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB)
    (hAND : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∀ a ∈ l, a ∈ A))
    {s t : ℕ → ℕ} (hs : PolynomiallyBounded s) (ht : PolynomiallyBounded t)
    (htpos : ∀ n, 0 < t n) (hts : ∀ n, 256 * s n ≤ t n)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length = n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < s n) :
    Aᶜ ∈ NPPoly enc := by
  classical
  obtain ⟨c, hc, hT⟩ := hr.classes
  choose T hTc hT using hT
  choose entries hent_len hent_spec hent_cov hent_yes hent_no using fun n =>
    exists_andCompression_advice (A := A) (B := B) hr.equivalence f hAND s t n
      (htpos n) (hts n) (hshort n) (T n) (hT n)
  let advData : ℕ → AdviceData α := fun n => ((s n, t n), entries n)
  let adv : ℕ → List Bool := fun n => encAdviceData enc (advData n)
  -- Polynomial size bound on `adv n`.
  have hadv_poly : PolynomiallyBounded fun n => (adv n).length := by
    let B_t (n : ℕ) := 2 * (2 * (t n * (2 * n + 1)) + 1 + t n * (2 * n + 1)) + 1 + t n
    let B_e (n : ℕ) := 2 * n + 1 + (n + 1) * (2 * B_t n + 1)
    let B_all (n : ℕ) := 2 * (2 * s n + 1 + t n) + 1 + c n * (2 * B_e n + 1)
    refine PolynomiallyBounded.mono_of_le (g := B_all) (by fun_prop) fun n => ?_
    simp only [adv, encAdviceData, length_encPair, encUnary_apply, List.length_replicate,
      B_all]
    refine Nat.add_le_add_left ?_ _
    rw [length_encList]
    have hsum_e : ((entries n).map fun e => 2 * (encAdviceEntry enc e).length + 1).sum ≤
        (entries n).length * (2 * B_e n + 1) := by
      have h1 := List.sum_le_length_nsmul
        ((entries n).map fun e => 2 * (encAdviceEntry enc e).length + 1) (2 * B_e n + 1) (by
          simp only [List.mem_map]
          rintro _ ⟨e, he, rfl⟩
          obtain ⟨he1, he2, hτs⟩ := hent_spec n e he
          have he_le : (encAdviceEntry enc e).length ≤ B_e n := by
            simp only [encAdviceEntry, length_encPair, he1, B_e]
            refine Nat.add_le_add_left ?_ _
            rw [length_encList]
            have hsum_τ := List.sum_le_length_nsmul
              (e.2.map fun τ => 2 * (encTemplate enc τ).length + 1) (2 * B_t n + 1) (by
                simp only [List.mem_map]
                rintro _ ⟨τ, hτ, rfl⟩
                obtain ⟨hyL, hzL, hjL, hyM, hzM⟩ := hτs τ hτ
                have hlenList (l : List α) (hl : l.length = t n)
                    (hm : ∀ x ∈ l, (enc x).length = n) :
                    (encList enc l).length ≤ t n * (2 * n + 1) := by
                  rw [length_encList]
                  have := List.sum_le_length_nsmul (l.map fun x => 2 * (enc x).length + 1)
                    (2 * n + 1) (by
                      simp only [List.mem_map]; rintro _ ⟨x, hx, rfl⟩; rw [hm x hx])
                  simpa [hl] using this
                have hτ_le : (encTemplate enc τ).length ≤ B_t n := by
                  simp only [encTemplate, length_encPair, encUnary_apply,
                    List.length_replicate, B_t]
                  have h1 := hlenList τ.1.1 hyL fun x hx => (hyM x hx).1
                  have h2 := hlenList τ.1.2 hzL fun x hx => (hzM x hx).1
                  omega
                omega)
            simp only [List.length_map, smul_eq_mul] at hsum_τ
            exact hsum_τ.trans (Nat.mul_le_mul_right _ he2)
          omega)
      simpa only [List.length_map, smul_eq_mul] using h1
    exact hsum_e.trans (Nat.mul_le_mul_right _ ((hent_len n).trans (hTc n)))
  -- Instantiate the two-level AM statistical-distance distinguisher.
  obtain ⟨p₁', p₂', q₂', V₂', hV₂', hdist⟩ := exists_templateDistinguisher enc encB hf
  let Vtop := topVerifier D r p₁' p₂' q₂' V₂'
  let Prand := pRandTop p₁' p₂'
  let Qreply := qReplyTop p₁' q₂'
  have hVtop : ComputableInPolyTime Vtop (encPair (encPair encBits enc) encBits) encBool :=
    cpoly_topVerifier D hr.polyTime p₁' p₂' q₂' hV₂'
  -- Amplify `Vtop` with error exponent `X + 1` while preserving perfect completeness.
  let eTop : Polynomial ℕ := Polynomial.X + 1
  have heTop : ∀ m, 1 ≤ eTop.eval m := fun m => by
    simp only [eTop, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]; omega
  obtain ⟨hVfin, hcompFin, hsoundFin⟩ :=
    amplify_perfectlyComplete (p := Prand) (q := Qreply) (e := eTop) hVtop heTop
  set Pfin := 12 * eTop * Prand
  set Qfin := 12 * eTop * Qreply
  set Vfin := arthurMerlinRepeat (encPair encBits enc) (6 * eTop) Prand Qreply Vtop
  -- Per-instance `(1, 1/3)` guarantees for `Vtop` on `(adv n, a)` when `(enc a).length = n`.
  have htop_yes (n : ℕ) (a : α) (ha : (enc a).length = n) (haA : a ∉ A)
      (r_all : BitString (Prand.eval (encPair encBits enc (adv n, a)).length)) :
      ∃ y_all : BitString (Qreply.eval (encPair encBits enc (adv n, a)).length),
        Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = true := by
    let m := (encPair encBits enc (adv n, a)).length
    have hdec : (decAdviceData D).decode (adv n) = advData n :=
      (decAdviceData D).decode_enc (advData n)
    obtain ⟨e0, he0_mem, he0_r⟩ := hent_cov n a ha
    have hfind_ne : ((entries n).find? fun e => r (e.1, a)) ≠ none := by
      intro hnone
      exact List.find?_eq_none.1 hnone e0 he0_mem he0_r
    obtain ⟨e, hfind⟩ := Option.ne_none_iff_exists'.1 hfind_ne
    have he_mem : e ∈ entries n := List.mem_of_find?_eq_some hfind
    have he_r : r (e.1, a) = true :=
      List.find?_some (p := fun e : AdviceEntry α => r (e.1, a)) hfind
    obtain ⟨_, _, hτs⟩ := hent_spec n e he_mem
    have hlen_r : Prand.eval m = (p₁'.comp pInTop).eval m + (p₂'.comp (pOutTop p₁')).eval m := by
      simp [Prand, pRandTop]
    let L₁ := (p₁'.comp pInTop).eval m
    let L₂ := (p₂'.comp (pOutTop p₁')).eval m
    let r₁_full := (List.ofFn r_all).take L₁
    let r₂_full := (List.ofFn r_all).drop L₁
    have hL₁_le : L₁ ≤ Prand.eval m := by omega
    have hr₁_len : r₁_full.length = L₁ := by
      rw [List.length_take, List.length_ofFn, Nat.min_eq_left hL₁_le]
    have hr₂_len : r₂_full.length = L₂ := by
      rw [List.length_drop, List.length_ofFn]
      change Prand.eval m - L₁ = L₂
      omega
    -- For each template `idx < e.2.length`, choose an accepted `(j_b, y₂')` slot.
    have hslot_ex (idx : Fin e.2.length) :
        ∃ slot : BitString ((wReplyTop p₁' q₂').eval m),
          let τ := e.2[idx.val]
          let K := 4 * t n + 16
          let q : TemplateQuery α := ((s n, t n), (τ, a))
          let j_b := barDecode ((List.ofFn slot).take (K * t n))
          let j_bar := barEncode (K * t n) j_b
          let y₂' := ((List.ofFn slot).drop (K * t n)).take (q₂'.eval (outerLen enc p₁' q))
          let r₁' := r₁_full.take (p₁'.eval (innerLen enc q))
          let r₂' := r₂_full.take (p₂'.eval (outerLen enc p₁' q))
          V₂' (((q, j_bar), r₁'), r₂' ++ y₂') = true := by
      let τ := e.2[idx.val]
      have hτ_mem : τ ∈ e.2 := List.getElem_mem idx.isLt
      obtain ⟨hyL, hzL, hjL, hyM, hzM⟩ := hτs τ hτ_mem
      obtain ⟨hin, hout, hwr, _⟩ :=
        templateQuery_bounds_of_mem_advice enc (advData n) e he_mem τ hτ_mem a p₁' q₂'
      let q : TemplateQuery α := ((s n, t n), (τ, a))
      have hq_short : ∀ (b : Bool) (c : BitString (t n)),
          (encB (f (templateTuple q b (List.ofFn c)))).length < s n := by
        intro b c
        have htup_len : (templateTuple q b (List.ofFn c)).length = t n :=
          templateTuple_length q b (List.ofFn c)
        have htup_mem : ∀ x ∈ templateTuple q b (List.ofFn c),
            (enc x).length = n ∧ r (e.1, x) = true := by
          intro x hx
          rw [templateTuple_ofFn hyL hzL hjL b c] at hx
          obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
          by_cases hij : i = ⟨τ.2, hjL⟩
          · subst hij
            simp only [Function.update_self]
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hz_m := hzM _ (List.getElem_mem (hzL.symm ▸ hjL))
              exact ⟨hz_m.1, hz_m.2.2⟩
            · simp only [↓reduceIte]
              exact ⟨ha, he_r⟩
          · simp only [Function.update_of_ne hij, mixTuple_apply]
            cases c i
            · simp only [Bool.false_eq_true, ↓reduceIte]
              have hz_m := hzM _ (List.getElem_mem (by rw [hzL]; exact i.isLt))
              exact ⟨hz_m.1, hz_m.2.2⟩
            · simp only [↓reduceIte]
              have hy_m := hyM _ (List.getElem_mem (by rw [hyL]; exact i.isLt))
              exact ⟨hy_m.1, hy_m.2.2⟩
        exact hshort n _ htup_len (fun x hx => (htup_mem x hx).1)
          (fun x hx x' hx' => hr.equivalence.trans
            (hr.equivalence.symm (htup_mem x hx).2) (htup_mem x' hx').2)
      have hdist1 := hent_no n e he_mem a ha he_r haA τ hτ_mem
      obtain ⟨j_b, hj_le, hcomp_q⟩ := (hdist q hq_short).1 hdist1
      have hl₁_le : p₁'.eval (innerLen enc q) ≤ L₁ := by
        simpa only [L₁, Polynomial.eval_comp] using Polynomial.eval_mono p₁' hin
      have hl₂_le : p₂'.eval (outerLen enc p₁' q) ≤ L₂ := by
        simpa only [L₂, Polynomial.eval_comp] using Polynomial.eval_mono p₂' hout
      let r₁_p : BitString (p₁'.eval (innerLen enc q)) := BitString.ofList _ r₁_full
      let r₂_p : BitString (p₂'.eval (outerLen enc p₁' q)) := BitString.ofList _ r₂_full
      have hr₁_of : List.ofFn r₁_p = r₁_full.take (p₁'.eval (innerLen enc q)) := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by omega)]
      have hr₂_of : List.ofFn r₂_p = r₂_full.take (p₂'.eval (outerLen enc p₁' q)) := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append_of_le_length (by omega)]
      obtain ⟨y₂', hy₂'⟩ := hcomp_q r₁_p r₂_p
      set K := 4 * t n + 16
      set W := (wReplyTop p₁' q₂').eval m
      let raw : List Bool := barEncode (K * t n) j_b ++ List.ofFn y₂'
      have hraw_len : raw.length = K * t n + q₂'.eval (outerLen enc p₁' q) := by
        rw [List.length_append, barEncode_length hj_le, List.length_ofFn]
      let slot : BitString W := BitString.ofList W raw
      have hslot_of : List.ofFn slot = raw ++ List.replicate (W - raw.length) false := by
        rw [BitString.ofFn_ofList_eq_take, List.take_append,
          List.take_of_length_le (hraw_len ▸ hwr), List.take_replicate,
          Nat.min_eq_left (Nat.sub_le _ _)]
      have htake_j : (List.ofFn slot).take (K * t n) = barEncode (K * t n) j_b := by
        rw [hslot_of, List.append_assoc, List.take_left' (barEncode_length hj_le)]
      have hdrop_y : ((List.ofFn slot).drop (K * t n)).take (q₂'.eval (outerLen enc p₁' q)) =
          List.ofFn y₂' := by
        rw [hslot_of, List.append_assoc, List.drop_left' (barEncode_length hj_le),
          List.take_left' List.length_ofFn]
      refine ⟨slot, ?_⟩
      dsimp only
      rw [htake_j, barDecode_barEncode, hdrop_y, ← hr₁_of, ← hr₂_of]
      exact hy₂'
    choose slotFn hslotFn using hslot_ex
    have helen : e.2.length ≤ m := by
      have hw_le : (adv n).length ≤ m := by
        have := length_le_encPair_left encBits enc (adv n, a)
        simpa only [encBits_apply] using this
      have hent_le := ((length_le_encList_of_mem (encAdviceEntry enc) he_mem).trans
        (length_le_encPair_right (encPair encUnary encUnary) (encList (encAdviceEntry enc))
          (advData n))).trans hw_le
      exact (length_le_length_encList (encTemplate enc) e.2).trans
        ((length_le_encPair_right enc (encList (encTemplate enc)) e).trans hent_le)
    have hq_eq : Qreply.eval m = m * (wReplyTop p₁' q₂').eval m := by
      simp [Qreply, qReplyTop]
    let y_blocks : Fin m → BitString ((wReplyTop p₁' q₂').eval m) := fun j =>
      if hj : j.val < e.2.length then slotFn ⟨j.val, hj⟩ else fun _ => false
    let y_flat : BitString (m * (wReplyTop p₁' q₂').eval m) := BitString.blocksEquiv.symm y_blocks
    let y_all : BitString (Qreply.eval m) := y_flat ∘ Fin.cast hq_eq
    have hy_of : List.ofFn y_all = List.ofFn y_flat :=
      List.ext_getElem (by simp [hq_eq]) fun i _ _ => by
        simp only [List.getElem_ofFn, Function.comp_apply, y_all]; rfl
    refine ⟨y_all, ?_⟩
    simp only [Vtop, topVerifier, hdec, advData, hfind, Option.elim_some,
      List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
      List.all_eq_true, List.mem_range]
    intro idx hidx
    simp only [topSlotCheck, List.getElem?_eq_getElem hidx, Option.elim_some]
    have hrow : BitString.listRow ((wReplyTop p₁' q₂').eval m) idx (List.ofFn y_all) =
        List.ofFn (slotFn ⟨idx, hidx⟩) := by
      have hlt_m : idx < m := lt_of_lt_of_le hidx helen
      rw [hy_of, BitString.listRow_eq_ofFn _ ⟨idx, hlt_m⟩, BitString.ofList_ofFn,
        BitString.block_blocksEquiv_symm]
      simp [y_blocks, hidx]
    rw [hrow]
    simpa only [r₁_full, r₂_full, L₁, L₂, m] using hslotFn ⟨idx, hidx⟩
  have htop_no (n : ℕ) (a : α) (ha : (enc a).length = n) (haA : a ∈ A) :
      2 * 2 ^ (Prand.eval (encPair encBits enc (adv n, a)).length) ≤
        3 * #{r_all : BitString (Prand.eval (encPair encBits enc (adv n, a)).length) |
          ∀ y_all : BitString (Qreply.eval (encPair encBits enc (adv n, a)).length),
            Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = false} := by
    set m := (encPair encBits enc (adv n, a)).length
    have hdec : (decAdviceData D).decode (adv n) = advData n :=
      (decAdviceData D).decode_enc (advData n)
    obtain ⟨e0, he0_mem, he0_r⟩ := hent_cov n a ha
    have hfind_ne : ((entries n).find? fun e => r (e.1, a)) ≠ none := by
      intro hnone
      exact List.find?_eq_none.1 hnone e0 he0_mem he0_r
    obtain ⟨e, hfind⟩ := Option.ne_none_iff_exists'.1 hfind_ne
    have he_mem : e ∈ entries n := List.mem_of_find?_eq_some hfind
    have he_r : r (e.1, a) = true :=
      List.find?_some (p := fun e : AdviceEntry α => r (e.1, a)) hfind
    obtain ⟨_, _, hτs⟩ := hent_spec n e he_mem
    obtain ⟨τ, hτ_mem, hdist_le⟩ := hent_yes n e he_mem a ha he_r haA
    obtain ⟨idx, hidx_lt, hτ_eq⟩ := List.getElem_of_mem hτ_mem
    obtain ⟨hyL, hzL, hjL, hyM, hzM⟩ := hτs τ hτ_mem
    obtain ⟨hin, hout, hwr, _⟩ :=
      templateQuery_bounds_of_mem_advice enc (advData n) e he_mem τ hτ_mem a p₁' q₂'
    let q : TemplateQuery α := ((s n, t n), (τ, a))
    have hq_short : ∀ (b : Bool) (c : BitString (t n)),
        (encB (f (templateTuple q b (List.ofFn c)))).length < s n := by
      intro b c
      have htup_len : (templateTuple q b (List.ofFn c)).length = t n :=
        templateTuple_length q b (List.ofFn c)
      have htup_mem : ∀ x ∈ templateTuple q b (List.ofFn c),
          (enc x).length = n ∧ r (e.1, x) = true := by
        intro x hx
        rw [templateTuple_ofFn hyL hzL hjL b c] at hx
        obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hx
        by_cases hij : i = ⟨τ.2, hjL⟩
        · subst hij
          simp only [Function.update_self]
          cases b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hz_m := hzM _ (List.getElem_mem (hzL.symm ▸ hjL))
            exact ⟨hz_m.1, hz_m.2.2⟩
          · simp only [↓reduceIte]
            exact ⟨ha, he_r⟩
        · simp only [Function.update_of_ne hij, mixTuple_apply]
          cases c i
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hz_m := hzM _ (List.getElem_mem (by rw [hzL]; exact i.isLt))
            exact ⟨hz_m.1, hz_m.2.2⟩
          · simp only [↓reduceIte]
            have hy_m := hyM _ (List.getElem_mem (by rw [hyL]; exact i.isLt))
            exact ⟨hy_m.1, hy_m.2.2⟩
      exact hshort n _ htup_len (fun x hx => (htup_mem x hx).1)
        (fun x hx x' hx' => hr.equivalence.trans
          (hr.equivalence.symm (htup_mem x hx).2) (htup_mem x' hx').2)
    have hsnd_q := (hdist q hq_short).2 hdist_le
    let L₁ := (p₁'.comp pInTop).eval m
    let L₂ := (p₂'.comp (pOutTop p₁')).eval m
    let l₁ := p₁'.eval (innerLen enc q)
    let l₂ := p₂'.eval (outerLen enc p₁' q)
    have hPrand_eq : Prand.eval m = L₁ + L₂ := by simp [Prand, pRandTop, L₁, L₂]
    have hl₁_le : l₁ ≤ L₁ := by
      simpa only [l₁, L₁, Polynomial.eval_comp] using Polynomial.eval_mono p₁' hin
    have hl₂_le : l₂ ≤ L₂ := by
      simpa only [l₂, L₂, Polynomial.eval_comp] using Polynomial.eval_mono p₂' hout
    set K := 4 * t n + 16
    let P_q : BitString l₁ × BitString l₂ → Prop := fun p =>
      ∃ j_b ≤ K * t n, ∃ y₂' : BitString (q₂'.eval (outerLen enc p₁' q)),
        V₂' (((q, barEncode (K * t n) j_b), List.ofFn p.1), List.ofFn p.2 ++ List.ofFn y₂') = true
    -- Any accepted `r_all` yields a projected pair satisfying `P_q`.
    have hacc_le : #{r_all : BitString (Prand.eval m) |
          ∃ y_all : BitString (Qreply.eval m),
            Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = true} ≤
        #{r : BitString (L₁ + L₂) |
          P_q (BitString.ofList l₁ ((List.ofFn r).take L₁),
               BitString.ofList l₂ ((List.ofFn r).drop L₁))} := by
      refine Finset.card_le_card_of_injOn (fun r_all => r_all ∘ Fin.cast hPrand_eq.symm)
        (fun r_all hr_all => ?_)
        (fun r₁ _ r₂ _ hEq => by
          funext i; have := congrFun hEq (i.cast hPrand_eq); simpa using this)
      obtain ⟨y_all, hy_all⟩ := (Finset.mem_filter.1 hr_all).2
      simp only [Vtop, topVerifier, hdec, advData, hfind, Option.elim_some,
        List.take_left' List.length_ofFn, List.drop_left' List.length_ofFn,
        List.all_eq_true, List.mem_range] at hy_all
      have hslot := hy_all idx hidx_lt
      simp only [topSlotCheck, List.getElem?_eq_getElem hidx_lt, Option.elim_some, hτ_eq] at hslot
      let r : BitString (L₁ + L₂) := r_all ∘ Fin.cast hPrand_eq.symm
      have hr_of : List.ofFn r = List.ofFn r_all :=
        List.ext_getElem (by simp [r, hPrand_eq]) fun i _ _ => by
          simp only [List.getElem_ofFn, Function.comp_apply, r]; rfl
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      set slot := BitString.listRow ((wReplyTop p₁' q₂').eval m) idx (List.ofFn y_all)
      have hjb_le : barDecode (slot.take (K * t n)) ≤ K * t n :=
        (barDecode_le _).trans (List.length_take_le _ _)
      have hslot_len : slot.length = (wReplyTop p₁' q₂').eval m := BitString.length_listRow _ _ _
      have hy2_len : ((slot.drop (K * t n)).take (q₂'.eval (outerLen enc p₁' q))).length =
          q₂'.eval (outerLen enc p₁' q) := by
        rw [List.length_take, List.length_drop, hslot_len, Nat.min_eq_left]
        have hwr' : K * t n + q₂'.eval (outerLen enc p₁' q) ≤ (wReplyTop p₁' q₂').eval m := hwr
        omega
      let y₂' : BitString (q₂'.eval (outerLen enc p₁' q)) :=
        BitString.ofList _ ((slot.drop (K * t n)).take (q₂'.eval (outerLen enc p₁' q)))
      have hy₂'_of : List.ofFn y₂' = (slot.drop (K * t n)).take (q₂'.eval (outerLen enc p₁' q)) :=
        BitString.ofFn_ofList hy2_len
      have hr₁_of : List.ofFn (BitString.ofList l₁ ((List.ofFn r).take L₁)) =
          ((List.ofFn r_all).take L₁).take l₁ := by
        rw [hr_of, BitString.ofFn_ofList_eq_take, List.take_append_of_le_length]
        rw [List.length_take, List.length_ofFn, hPrand_eq, Nat.min_eq_left (Nat.le_add_right _ _)]
        exact hl₁_le
      have hr₂_of : List.ofFn (BitString.ofList l₂ ((List.ofFn r).drop L₁)) =
          ((List.ofFn r_all).drop L₁).take l₂ := by
        rw [hr_of, BitString.ofFn_ofList_eq_take, List.take_append_of_le_length]
        rw [List.length_drop, List.length_ofFn, hPrand_eq, Nat.add_sub_cancel_left]
        exact hl₂_le
      refine ⟨barDecode (slot.take (K * t n)), hjb_le, y₂', ?_⟩
      rw [hr₁_of, hr₂_of, hy₂'_of]
      exact hslot
    have h16_le : 16 * #{r_all : BitString (Prand.eval m) |
          ∃ y_all : BitString (Qreply.eval m),
            Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = true} ≤
        2 ^ (Prand.eval m) := by
      calc 16 * _
          ≤ 16 * (2 ^ ((L₁ - l₁) + (L₂ - l₂)) * #{p : BitString l₁ × BitString l₂ | P_q p}) :=
            Nat.mul_le_mul_left 16 (hacc_le.trans_eq (card_filter_split_prefix hl₁_le hl₂_le P_q))
        _ = 2 ^ ((L₁ - l₁) + (L₂ - l₂)) * (16 * #{p : BitString l₁ × BitString l₂ | P_q p}) := by
            ring
        _ ≤ 2 ^ ((L₁ - l₁) + (L₂ - l₂)) * (2 ^ l₁ * 2 ^ l₂) :=
            Nat.mul_le_mul_left _ hsnd_q
        _ = 2 ^ ((L₁ - l₁) + l₁ + ((L₂ - l₂) + l₂)) := by
            rw [pow_add, pow_add, pow_add, pow_add]; ring
        _ = 2 ^ (Prand.eval m) := by
            rw [Nat.sub_add_cancel hl₁_le, Nat.sub_add_cancel hl₂_le, hPrand_eq]
    have hpart := Finset.card_filter_add_card_filter_not
      (s := (univ : Finset (BitString (Prand.eval m))))
      (fun r_all => ∃ y_all : BitString (Qreply.eval m),
        Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = true)
    have hcard_all : #(univ : Finset (BitString (Prand.eval m))) = 2 ^ (Prand.eval m) := by
      simp [BitString, Fintype.card_bool, Fintype.card_fin]
    have hcompl_eq : #{r_all : BitString (Prand.eval m) |
          ¬ ∃ y_all : BitString (Qreply.eval m),
            Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = true} =
        #{r_all : BitString (Prand.eval m) |
          ∀ y_all : BitString (Qreply.eval m),
            Vtop ((adv n, a), List.ofFn r_all ++ List.ofFn y_all) = false} := by
      congr 1; ext r_all; simp [Bool.not_eq_true]
    rw [hcard_all, hcompl_eq] at hpart
    omega
  -- Adleman coin-fixing for each length `n`: find ONE `rStar n` deciding all length-`n` inputs.
  have hcoins (n : ℕ) :
      let m := 2 * (adv n).length + 1 + n
      ∃ rStar : BitString (Pfin.eval m), ∀ a, (enc a).length = n →
        (a ∉ A ↔ ∃ y : BitString (Qfin.eval m),
          Vfin ((adv n, a), List.ofFn rStar ++ List.ofFn y) = true) := by
    intro m
    let good : BitString (Pfin.eval m) → BitString n → Prop := fun r_fin x =>
      ∀ a, enc a = List.ofFn x →
        (a ∉ A ↔ ∃ y : BitString (Qfin.eval m),
          Vfin ((adv n, a), List.ofFn r_fin ++ List.ofFn y) = true)
    have hloc (x : BitString n) :
        2 ^ (n + 1) * Fintype.card {r_fin : BitString (Pfin.eval m) // ¬ good r_fin x} ≤
          1 * Fintype.card (BitString (Pfin.eval m)) := by
      rw [one_mul, Fintype.card_subtype]
      have hcardP : Fintype.card (BitString (Pfin.eval m)) = 2 ^ (Pfin.eval m) := by
        simp [BitString, Fintype.card_bool, Fintype.card_fin]
      rw [hcardP]
      by_cases hx : ∃ a, enc a = List.ofFn x
      · obtain ⟨a, ha_enc⟩ := hx
        have ha : (enc a).length = n := by rw [ha_enc, List.length_ofFn]
        have hm_eq : (encPair encBits enc (adv n, a)).length = m := by
          simp [encBits_apply, ha, m]
        have hfilt : (univ.filter fun r_fin => ¬ good r_fin x) =
            univ.filter fun r_fin : BitString (Pfin.eval m) =>
              ¬ (a ∉ A ↔ ∃ y : BitString (Qfin.eval m),
                Vfin ((adv n, a), List.ofFn r_fin ++ List.ofFn y) = true) := by
          refine Finset.filter_congr fun r_fin _ =>
            ⟨fun h h' => h fun b hb => ?_, fun h h' => h (h' a ha_enc)⟩
          rwa [enc.injective (hb.trans ha_enc.symm)]
        rw [hfilt]
        by_cases haA : a ∈ A
        · have hsnd := hsoundFin (adv n, a) (htop_no n a ha haA)
          rw [hm_eq] at hsnd
          have he_ge : n + 1 ≤ eTop.eval m := by
            simp only [eTop, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, m]
            omega
          refine le_trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right two_pos he_ge)) ?_
          refine le_trans (Nat.mul_le_mul_left _ (Finset.card_le_card fun r_fin hr_fin => ?_)) hsnd
          simpa only [Finset.mem_filter, Finset.mem_univ, true_and, haA, not_true_eq_false,
            false_iff, not_not] using hr_fin
        · have hcomp := hcompFin (adv n, a) (htop_yes n a ha haA)
          rw [hm_eq] at hcomp
          rw [Finset.filter_false_of_mem fun r_fin _ h => h (iff_of_true haA (hcomp r_fin)),
            Finset.card_empty, mul_zero]
          exact Nat.zero_le _
      · rw [Finset.filter_false_of_mem fun r_fin _ h => h fun a ha => (hx ⟨a, ha⟩).elim,
          Finset.card_empty, mul_zero]
        exact Nat.zero_le _
    obtain ⟨r_cov, hr_cov⟩ := exists_cover_of_scaled_card_lt good 1 (2 ^ (n + 1)) 1 hloc
      (by simp [BitString, Fintype.card_bool, Fintype.card_fin, pow_succ])
    refine ⟨r_cov 0, fun a ha => ?_⟩
    obtain ⟨i, hi⟩ := hr_cov (BitString.ofList n (enc a))
    rw [Subsingleton.elim i 0] at hi
    exact hi a (BitString.ofFn_ofList ha).symm
  choose rStar hrStar using hcoins
  -- Pack `(adv n, List.ofFn (rStar n))` as the single advice string `adv' n` and finish via `NP`.
  let adv' : ℕ → List Bool := fun n => encPair encBits encBits (adv n, List.ofFn (rStar n))
  let G : List Bool × α → (List Bool × α) × List Bool := fun p =>
    ((unframe p.1, p.2), dropFrame p.1)
  have hG : ComputableInPolyTime G (encPair encBits enc) (encPair (encPair encBits enc) encBits) :=
    ((unframe.comp (fst encBits enc)).prod (snd encBits enc)).prod
      (dropFrame.comp (fst encBits enc))
  let S : Set ((List Bool × α) × List Bool) :=
    {y | ∃ v : List Bool, v.length = Qfin.eval (encPair encBits enc y.1).length ∧
      Vfin (y.1, y.2 ++ v) = true}
  have hS_NP : S ∈ NP (encPair (encPair encBits enc) encBits) :=
    mem_NP_setOf_exists_append hVfin Qfin
  have hGS_NP : G ⁻¹' S ∈ NP (encPair encBits enc) :=
    PolyTimeReducible.mem_NP ⟨G, hG, fun _ => Iff.rfl⟩ hS_NP
  refine ⟨adv', ?_, G ⁻¹' S, hGS_NP, fun a => ?_⟩
  · have hPfin_poly : PolynomiallyBounded fun n => Pfin.eval (2 * (adv n).length + 1 + n) :=
      (PolynomiallyBounded.polynomial_eval Pfin).comp (by fun_prop)
    refine PolynomiallyBounded.mono_of_le
      (g := fun n => 2 * (adv n).length + 1 + Pfin.eval (2 * (adv n).length + 1 + n))
      (by fun_prop) fun n => ?_
    simp [adv', encBits_apply]
  · set n := (enc a).length
    have hunf : unframe (adv' n) = adv n := by
      simp [adv', encPair_apply, encBits_apply, unframe_frame_append]
    have hdrop : dropFrame (adv' n) = List.ofFn (rStar n) := by
      simp [adv', encPair_apply, encBits_apply, dropFrame_frame_append]
    have hm_eq : (encPair encBits enc (adv n, a)).length = 2 * (adv n).length + 1 + n := by
      simp [encBits_apply, n]
    simp only [Set.mem_compl_iff, Set.mem_preimage, Set.mem_ofPred_eq, G, hunf, hdrop, S, hm_eq]
    rw [hrStar n a rfl]
    exact ⟨fun ⟨y, hy⟩ => ⟨List.ofFn y, List.length_ofFn, hy⟩,
      fun ⟨v, hv, hVv⟩ => ⟨BitString.ofList _ v, by rwa [BitString.ofFn_ofList hv]⟩⟩

/-- **Drucker's AND-distillation theorem** (`coNP ⊆ NP/poly`) [Drucker2015]: if an `NP`-hard
problem `A` has a polynomial-time AND-compression `f` with respect to a polynomial equivalence
relation `r` mapping `t n`-tuples of length-`≤ n` equivalent instances to words shorter than `s n`
with `0 < t n` and `256 * s n ≤ t n`, then `coNP ⊆ NP/poly` for every encoding. -/
theorem coNP_subset_NPPoly_of_andCompression {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB)
    (hAND : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∀ a ∈ l, a ∈ A))
    {s t : ℕ → ℕ} (hs : PolynomiallyBounded s) (ht : PolynomiallyBounded t)
    (htpos : ∀ n, 0 < t n) (hts : ∀ n, 256 * s n ≤ t n)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < s n)
    {γ : Type} (encC : γ ↪ List Bool) : coNP encC ⊆ NPPoly encC := by
  obtain ⟨red, hred, hSAT⟩ := hA encCNF SAT CookLevin.SAT_npComplete.1
  obtain ⟨q, hq⟩ := hred.polyBounded_length.exists_polynomial
  have hUNSAT : SATᶜ ∈ NPPoly encCNF := by
    refine compl_mem_NPPoly_of_andCompression (B := B) cnfDecoder (hr.comap hred)
      (hf.comp (ComputableInPolyTime.map hred)) (fun l hl hrel => ?_)
      (s := fun n => s (q.eval n)) (t := fun n => t (q.eval n))
      (hs.comp (PolynomiallyBounded.polynomial_eval q))
      (ht.comp (PolynomiallyBounded.polynomial_eval q))
      (fun n => htpos (q.eval n)) (fun n => hts (q.eval n))
      fun n l hlen hl hrel => ?_
    · rw [Function.comp_apply, hAND (l.map red) (by simpa using hl) (by simpa using hrel)]
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, hSAT]
    · exact hshort (q.eval n) (l.map red) (by simpa using hlen)
        (by
          simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
          exact fun a ha => (hq a).trans (q.eval_mono (hl a ha).le))
        (by simpa using hrel)
  intro C hC
  have hred' : PolyTimeReducible encC encCNF Cᶜ SAT := CookLevin.SAT_npComplete.2 encC Cᶜ hC
  simpa using hred'.compl.mem_NPPoly hUNSAT

/-- Equivalent `NP ⊆ coNP/poly` form of Drucker's AND-distillation theorem. -/
theorem NP_subset_coNPPoly_of_andCompression {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB)
    (hAND : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∀ a ∈ l, a ∈ A))
    {s t : ℕ → ℕ} (hs : PolynomiallyBounded s) (ht : PolynomiallyBounded t)
    (htpos : ∀ n, 0 < t n) (hts : ∀ n, 256 * s n ≤ t n)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < s n)
    {γ : Type} (encC : γ ↪ List Bool) : NP encC ⊆ coNPPoly encC :=
  coNP_subset_NPPoly_iff.1
    (coNP_subset_NPPoly_of_andCompression hA hr hf hAND hs ht htpos hts hshort encC)

/-- **Drucker and Yap**: an AND-compression of an `NP`-hard problem collapses the polynomial
hierarchy to its third level, `PH = Σ₃`. -/
theorem PH_eq_SigmaP_three_of_andCompression {α β : Type} {enc : α ↪ List Bool}
    {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (hA : NPHard enc A) {r : α × α → Bool} (hr : IsPolyEquivalence enc r)
    {f : List α → β} (hf : ComputableInPolyTime f (encList enc) encB)
    (hAND : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
      (f l ∈ B ↔ ∀ a ∈ l, a ∈ A))
    {s t : ℕ → ℕ} (hs : PolynomiallyBounded s) (ht : PolynomiallyBounded t)
    (htpos : ∀ n, 0 < t n) (hts : ∀ n, 256 * s n ≤ t n)
    (hshort : ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
      (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < s n)
    {γ : Type} (encC : γ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly
    (coNP_subset_NPPoly_of_andCompression hA hr hf hAND hs ht htpos hts hshort)

end Papers.arxiv_1706_07851

