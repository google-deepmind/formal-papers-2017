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

public import CslibFrontier.Computability.Complexity.Parameterized.Compression
public import Papers.arxiv_1706_07851.AndDistillation

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import CslibFrontier.Foundations.Data.BitString.ShortWords
import CslibFrontier.Foundations.Data.List.EraseDupsBy

/-!
# AND-Cross-Composition and Kernelization Lower Bounds (Definitions 8–9, Proposition 9)

This module formalizes Definitions 8–9 and Proposition 9 (`thm:no-poly-kernel`,
`main.tex:954-984`) of arXiv:1706.07851, following Bodlaender, Jansen, and Kratsch
[BodlaenderJansenKratsch2014] and Drucker [Drucker2015]:

* **Definition 8** (`IsPolyEquivalence`): polynomial equivalence relation (reusing
  `Cslib.Complexity.IsPolyEquivalence`).
* **Definition 9** (`IsANDCrossComposition`, `ANDCrossComposes`): an AND-cross-composition maps
  a nonempty list of pairwise equivalent instances of `A` in polynomial time to an instance of a
  parameterized problem `(Q, κ)` whose parameter is polynomially bounded in
  `max |x_i| + ⌊log₂ |l|⌋` and which is a yes-instance iff **every** entry of `l` is in `A`.
* **Proposition 9** (`not_hasPolyKernel_of_andCrossComposes`,
  `not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three`): if an `NP`-hard problem
  AND-cross-composes into `(Q, κ)`, then `(Q, κ)` admits no polynomial compression and no
  polynomial kernel unless `coNP ⊆ NP/poly` (equivalently `NP ⊆ coNP/poly`) and `PH = Σ₃`.

## Main definitions

* `IsPolyEquivalence`: alias for `Cslib.Complexity.IsPolyEquivalence` (Definition 8).
* `IsANDCrossComposition`, `ANDCrossComposes`: AND-cross-composition (Definition 9).

## Main results

* `compl_mem_NPPoly_of_andCrossComposes`: AND-cross-composition + polynomial compression puts
  `Aᶜ ∈ NP/poly`.
* `coNP_subset_NPPoly_of_andCrossComposes`, `NP_subset_coNPPoly_of_andCrossComposes`,
  `PH_eq_SigmaP_three_of_andCrossComposes`: Proposition 9 (`thm:no-poly-kernel`) in implication
  form.
* `not_hasPolyCompression_of_andCrossComposes`, `not_hasPolyKernel_of_andCrossComposes`,
  `not_hasPolyCompression_of_andCrossComposes_of_PH_ne_SigmaP_three`,
  `not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three`: Proposition 9 in contrapositive
  kernelization-lower-bound form.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Definitions 8 and 9: polynomial equivalence relation and AND-cross-composition -/

/-- **Definition 8** (`main.tex:954-961`): polynomial equivalence relation on instances of `α`
under encoding `enc`, reusing `Cslib.Complexity.IsPolyEquivalence`. -/
abbrev IsPolyEquivalence {α : Type} (enc : α ↪ List Bool) (r : α × α → Bool) : Prop :=
  Cslib.Complexity.IsPolyEquivalence enc r

section Defs

variable {α β : Type}

/-- **Definition 9 (`def:and-cross-comp`, `main.tex:963-974`)**: `C` is an *AND-cross-composition*
of `A` into the parameterized problem `(Q, κ)` with respect to equivalence relation `r` and
parameter bound `g` if `C` runs in polynomial time, `C l ∈ Q ↔ ∀ a ∈ l, a ∈ A` on nonempty lists
of pairwise `r`-equivalent instances, and `κ (C l) ≤ g (n + ⌊log₂ |l|⌋)` whenever every entry has
encoded length at most `n`. -/
structure IsANDCrossComposition (enc : α ↪ List Bool) (r : α × α → Bool) (A : Set α)
    (encQ : β ↪ List Bool) (κ : β → ℕ) (Q : Set β) (C : List α → β) (g : ℕ → ℕ) : Prop where
  /-- The cross-composition is computable in polynomial time. -/
  polyTime : ComputableInPolyTime C (encList enc) encQ
  /-- On a nonempty list of pairwise related instances, the output is a yes-instance iff **all**
  entries are yes-instances. -/
  mem_iff : ∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
    (C l ∈ Q ↔ ∀ a ∈ l, a ∈ A)
  /-- On a nonempty list of pairwise related instances of length at most `n`, the output parameter
  is at most `g (n + ⌊log₂ |l|⌋)`. -/
  parameter_le : ∀ n (l : List α), l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
    (∀ a ∈ l, (enc a).length ≤ n) → κ (C l) ≤ g (n + Nat.log 2 l.length)

/-- `A` *AND-cross-composes* into `(Q, κ)` (Definition 9, `main.tex:963-974`): there exist a
polynomial equivalence relation `r`, an AND-cross-composition `C`, and a polynomially bounded
parameter bound `g`. -/
@[expose] def ANDCrossComposes (enc : α ↪ List Bool) (A : Set α)
    (encQ : β ↪ List Bool) (κ : β → ℕ) (Q : Set β) : Prop :=
  ∃ (r : α × α → Bool) (C : List α → β) (g : ℕ → ℕ),
    IsPolyEquivalence enc r ∧ PolynomiallyBounded g ∧
      IsANDCrossComposition enc r A encQ κ Q C g

end Defs

/-! ### Selecting related entries without repeats -/

variable {α β γ : Type} {enc : α ↪ List Bool} {A : Set α} {encQ : β ↪ List Bool} {κ : β → ℕ}
  {Q : Set β}

private def selectAnd [DecidableEq α] (r : α × α → Bool) (l : List α) : List α :=
  (l.filter fun a => l.all fun b => r (a, b)).eraseDupsBy fun a b => decide (a = b)

private lemma mem_selectAnd [DecidableEq α] {r : α × α → Bool} {l : List α} {a : α} :
    a ∈ selectAnd r l ↔ a ∈ l ∧ ∀ b ∈ l, r (a, b) = true := by
  simp only [selectAnd, List.mem_eraseDupsBy_eq, List.mem_filter, List.all_eq_true]

private lemma selectAnd_pairwise [DecidableEq α] {r : α × α → Bool} (l : List α) :
    ∀ a ∈ selectAnd r l, ∀ b ∈ selectAnd r l, r (a, b) = true :=
  fun _ ha _ hb => (mem_selectAnd.1 ha).2 _ (mem_selectAnd.1 hb).1

private lemma mem_selectAnd_of_pairwise [DecidableEq α] {r : α × α → Bool} {l : List α}
    (hl : ∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) {a : α} : a ∈ selectAnd r l ↔ a ∈ l :=
  mem_selectAnd.trans ⟨And.left, fun ha => ⟨ha, hl a ha⟩⟩

private lemma log_length_selectAnd_le [DecidableEq α] (r : α × α → Bool) {l : List α} {n : ℕ}
    (hl : ∀ a ∈ l, (enc a).length ≤ n) : Nat.log 2 (selectAnd r l).length ≤ n := by
  have hnodup : ((selectAnd r l).map enc).Nodup :=
    (List.nodup_eraseDupsBy_eq _).map enc.injective
  have hlt : (selectAnd r l).length < 2 ^ (n + 1) := by
    have := (card_le_card (t := BitString.shortWords n) fun w hw => by
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hw)
      exact BitString.mem_shortWords.2 (hl a (mem_selectAnd (r := r).1 ha).1)).trans_lt
      (BitString.card_shortWords_lt n)
    rwa [List.toFinset_card_of_nodup hnodup, List.length_map] at this
  rcases Nat.eq_zero_or_pos (selectAnd r l).length with h0 | hpos
  · simp [h0]
  · exact Nat.lt_succ_iff.1 (Nat.log_lt_of_lt_pow hpos.ne' hlt)

private lemma cpoly_selectAnd [DecidableEq α] {r : α × α → Bool}
    (hr : ComputableInPolyTime r (encPair enc enc) encBool) :
    ComputableInPolyTime (selectAnd r) (encList enc) (encList enc) :=
  eraseDupsByWithInput
    (filterWithInput id' (allWithInput (fst _ _) (hr.comp ((fst _ _).snd'.prod (snd _ _)))))
    (decide_eq' ((fst _ _).snd') (snd _ _))

/-! ### From an AND-cross-composition and a polynomial compression to an AND-compression -/

private lemma exists_andCompression_of_andCrossComposition {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {C : List α → β} {g : ℕ → ℕ} (hg : PolynomiallyBounded g)
    (hC : IsANDCrossComposition enc r A encQ κ Q C g) {encB : γ ↪ List Bool} {B : Set γ}
    {K : β → γ} {h : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hK : IsCompression encQ κ Q encB B K h) :
    ∃ (f : List α → γ) (s t : ℕ → ℕ),
      ComputableInPolyTime f (encList enc) encB ∧
      (∀ l : List α, l ≠ [] → (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) →
        (f l ∈ B ↔ ∀ a ∈ l, a ∈ A)) ∧
      PolynomiallyBounded s ∧ PolynomiallyBounded t ∧
      (∀ n, 0 < t n) ∧ (∀ n, 256 * s n ≤ t n) ∧
      ∀ n (l : List α), l.length = t n → (∀ a ∈ l, (enc a).length ≤ n) →
        (∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) → (encB (f l)).length < s n := by
  classical
  obtain ⟨cg, dg, hcg⟩ := polynomiallyBounded_iff_le.mp hg
  obtain ⟨ch, dh, hch⟩ := polynomiallyBounded_iff_le.mp hh
  have hsel_ne {l : List α} (hl : l ≠ []) (hrel : ∀ a ∈ l, ∀ b ∈ l, r (a, b) = true) :
      selectAnd r l ≠ [] :=
    let ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl
    List.ne_nil_of_mem ((mem_selectAnd_of_pairwise hrel).2 ha)
  have hpar {n : ℕ} {l : List α} (hne : selectAnd r l ≠ []) (hl : ∀ a ∈ l, (enc a).length ≤ n) :
      κ (C (selectAnd r l)) ≤ cg * (2 * n + 1) ^ dg := by
    refine (hC.parameter_le n _ hne (selectAnd_pairwise l)
      fun a ha => hl a (mem_selectAnd.1 ha).1).trans ((hcg _).trans ?_)
    have := log_length_selectAnd_le (enc := enc) r hl
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  let s : ℕ → ℕ := fun n => ch * (cg * (2 * n + 1) ^ dg + 1) ^ dh + 1
  let t : ℕ → ℕ := fun n => 256 * s n
  refine ⟨fun l => K (C (selectAnd r l)), s, t,
    hK.computableInPolyTime_comp (hC.polyTime.comp (cpoly_selectAnd hr.polyTime)) ?_,
    fun l hl hrel => ?_, by fun_prop, by fun_prop, fun n => by simp [t, s],
    fun n => le_rfl, fun n l hlen hl hrel => ?_⟩
  · have hbound : PolyBounded (fun l : List α => (encList enc l).length)
        fun l => κ (C []) + cg * (2 * (encList enc l).length + 1) ^ dg := by growth_poly
    refine hbound.mono fun l => ?_
    by_cases hne : selectAnd r l = []
    · simpa only [hne] using Nat.le_add_right _ _
    · exact (hpar hne fun a ha =>
        SizedListEncoding.length_elem_le (encL := encList enc) l a ha).trans
        (Nat.le_add_left _ _)
  · rw [hK.mem_iff, hC.mem_iff _ (hsel_ne hl hrel) (selectAnd_pairwise l)]
    simp only [mem_selectAnd_of_pairwise hrel]
  · refine Nat.lt_succ_of_le ((hK.length_le _).trans ((hch _).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ _))))
    have htpos : 0 < t n := by simp [t, s]
    have := hpar (hsel_ne (List.ne_nil_of_length_pos (hlen ▸ htpos)) hrel) hl
    omega

/-! ### Proposition 9 (`thm:no-poly-kernel`, `main.tex:980-984`) -/

/-- An AND-cross-composition into a parameterized problem with a polynomial compression places
`Aᶜ` in `NP/poly`. -/
theorem IsANDCrossComposition.compl_mem_NPPoly (D : Decoder enc) {r : α × α → Bool}
    (hr : IsPolyEquivalence enc r) {C : List α → β} {g : ℕ → ℕ} (hg : PolynomiallyBounded g)
    (hC : IsANDCrossComposition enc r A encQ κ Q C g) {encB : γ ↪ List Bool} {B : Set γ}
    {K : β → γ} {h : ℕ → ℕ} (hh : PolynomiallyBounded h)
    (hK : IsCompression encQ κ Q encB B K h) : Aᶜ ∈ NPPoly enc :=
  let ⟨_, _, _, hf, hAND, hs, ht, htpos, hts, hshort⟩ :=
    exists_andCompression_of_andCrossComposition hr hg hC hh hK
  compl_mem_NPPoly_of_andCompression D hr hf hAND hs ht htpos hts
    fun n l hlen hl hrel => hshort n l hlen (fun a ha => (hl a ha).le) hrel

/-- If `A` AND-cross-composes into a parameterized problem with a polynomial compression, then
`Aᶜ ∈ NP/poly`. -/
theorem compl_mem_NPPoly_of_andCrossComposes (D : Decoder enc)
    (hA : ANDCrossComposes enc A encQ κ Q) (hQ : HasPolyCompression encQ κ Q) :
    Aᶜ ∈ NPPoly enc :=
  let ⟨_, _, _, hr, hg, hC⟩ := hA
  let ⟨_, _, _, hh, hK⟩ := hQ
  hC.compl_mem_NPPoly D hr hg hh hK

/-- **Proposition 9 (`thm:no-poly-kernel`, `main.tex:980-984`)**, `coNP ⊆ NP/poly` form: if an
`NP`-hard problem AND-cross-composes into `(Q, κ)` and `(Q, κ)` has a polynomial compression,
then `coNP ⊆ NP/poly` for every encoding. -/
theorem coNP_subset_NPPoly_of_andCrossComposes (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) (hQ : HasPolyCompression encQ κ Q)
    {δ : Type} (encC : δ ↪ List Bool) : coNP encC ⊆ NPPoly encC :=
  let ⟨_, _, _, hr, hg, hC⟩ := hAQ
  let ⟨_, _, _, hh, hK⟩ := hQ
  let ⟨_, _, _, hf, hAND, hs, ht, htpos, hts, hshort⟩ :=
    exists_andCompression_of_andCrossComposition hr hg hC hh hK
  coNP_subset_NPPoly_of_andCompression hA hr hf hAND hs ht htpos hts hshort encC

/-- **Proposition 9 (`thm:no-poly-kernel`, `main.tex:980-984`)**, `NP ⊆ coNP/poly` form. -/
theorem NP_subset_coNPPoly_of_andCrossComposes (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) (hQ : HasPolyCompression encQ κ Q)
    {δ : Type} (encC : δ ↪ List Bool) : NP encC ⊆ coNPPoly encC :=
  coNP_subset_NPPoly_iff.1 (coNP_subset_NPPoly_of_andCrossComposes hA hAQ hQ encC)

/-- **Proposition 9 (`thm:no-poly-kernel`, `main.tex:980-984`)**, polynomial-hierarchy collapse
form (`PH = Σ₃` via Yap's theorem). -/
theorem PH_eq_SigmaP_three_of_andCrossComposes (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) (hQ : HasPolyCompression encQ κ Q)
    {δ : Type} (encC : δ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_coNP_subset_NPPoly (coNP_subset_NPPoly_of_andCrossComposes hA hAQ hQ)

/-- **Proposition 9 (`thm:no-poly-kernel`)**, compression lower bound under `NP ⊄ coNP/poly`. -/
theorem not_hasPolyCompression_of_andCrossComposes (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) {δ : Type} {encC : δ ↪ List Bool}
    (hNP : ¬ NP encC ⊆ coNPPoly encC) : ¬ HasPolyCompression encQ κ Q :=
  fun hQ => hNP (NP_subset_coNPPoly_of_andCrossComposes hA hAQ hQ encC)

/-- **Proposition 9 (`thm:no-poly-kernel`)**, kernel lower bound under `NP ⊄ coNP/poly`. -/
theorem not_hasPolyKernel_of_andCrossComposes (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) {δ : Type} {encC : δ ↪ List Bool}
    (hNP : ¬ NP encC ⊆ coNPPoly encC) : ¬ HasPolyKernel encQ κ Q :=
  fun hQ => not_hasPolyCompression_of_andCrossComposes hA hAQ hNP hQ.hasPolyCompression

/-- **Proposition 9 (`thm:no-poly-kernel`)**, compression lower bound under `PH ≠ Σ₃`. -/
theorem not_hasPolyCompression_of_andCrossComposes_of_PH_ne_SigmaP_three (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) : ¬ HasPolyCompression encQ κ Q :=
  fun hQ => hPH (PH_eq_SigmaP_three_of_andCrossComposes hA hAQ hQ encC)

/-- **Proposition 9 (`thm:no-poly-kernel`)**, kernel lower bound under `PH ≠ Σ₃`. -/
theorem not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three (hA : NPHard enc A)
    (hAQ : ANDCrossComposes enc A encQ κ Q) {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) : ¬ HasPolyKernel encQ κ Q :=
  fun hQ =>
    not_hasPolyCompression_of_andCrossComposes_of_PH_ne_SigmaP_three hA hAQ hPH
      hQ.hasPolyCompression

end Papers.arxiv_1706_07851
