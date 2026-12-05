/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Pritish Kamath, Toniann Pitassi,
   Thomas Watson, "Query-to-Communication Lifting for P^{NP}", lipics-ccc-2017-12, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.12. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2017_12.Defs
public import Papers.lipics_ccc_2017_12.DecisionLists
import CslibFrontier.Foundations.Data.BitString.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Product-Method Upper Bound for `∀·US` and Bitstring Padding Decoders

This module formalizes the upper-bound half of Section 4 and the padding/decoder machinery for
Theorem 3 from Göös, Kamath, Pitassi, and Watson (CCC 2017), under standard Lean axioms:

1. **Lemma 19 (`lemma19_dldt_uniqueRowOne`)**: `DL^dt(uniqueRowOne s) ≥ s` for all `s ≥ 1`.
2. **Yannakakis [40, Lemma 1] (`yannakakis_unambiguous_det`)**: deterministic simulation of an
   unambiguous (`1`-disjoint) rectangle cover of size `r` in depth
   `(⌊log₂ r⌋ + 1) · (⌈log₂ r⌉ + 3)`, together with `protocol_zero_cover` extracting a
   `0`-monochromatic cover of size `≤ 2 ^ P.depth` from any deterministic protocol `P`.
3. **Section 4.2 Upper Bound (`product_method_upper_uniqueRowOne`)**: every product distribution
   `μ` admits a monochromatic rectangle for `uniqueRowOne s ∘ IND_{(s^2)^4}^{s^2}` of weight
   at least `2 ^ (-O(log² s))`.
4. **Padding & Decoder Lemmas**: `pnpcc_le_pnpcc_comap`, `ProductDist.pushforward`,
   `ProductDist.rectWeight_preimage_eq_pushforward`, `isMonochromaticRectangle_preimage`, and
   `exists_bitstring_decoders` for embedding `(Fin n → Fin m) × (Fin n → Fin m → Bool)` into
   `{0, 1}^N × {0, 1}^N`.

## Main results

* `Papers.«lipics-ccc-2017-12».lemma19_dldt_uniqueRowOne`
* `Papers.«lipics-ccc-2017-12».yannakakis_unambiguous_det`
* `Papers.«lipics-ccc-2017-12».protocol_zero_cover`
* `Papers.«lipics-ccc-2017-12».product_method_upper_uniqueRowOne`
* `Papers.«lipics-ccc-2017-12».pnpcc_le_pnpcc_comap`
* `Papers.«lipics-ccc-2017-12».ProductDist.pushforward`
* `Papers.«lipics-ccc-2017-12».exists_bitstring_decoders`
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open PaperLib

/-! ### Section 4.1: Lemma 19 (`DL^dt(uniqueRowOne s) ≥ s`) -/

private theorem uniqueRowOne_eq_true_iff {s : ℕ} {x : Fin (s * s) → Bool} :
    uniqueRowOne s x = true ↔ ∀ i : Fin s, ∃! j : Fin s, x (finProdFinEquiv (i, j)) = true :=
  uniqueRowOneMatrix_eq_true_iff

/-- Lemma 19 (Section 4.1): for every `s ≥ 1`, `DL^dt(uniqueRowOne s) ≥ s`. -/
theorem lemma19_dldt_uniqueRowOne (s : ℕ) (hs : 1 ≤ s) : s ≤ dldt (uniqueRowOne s) := by
  classical
  by_contra hlt
  have hle : dldt (uniqueRowOne s) ≤ s - 1 := by omega
  let Z : Finset (Fin (s * s) → Bool) :=
    Finset.univ.filter fun x =>
      ∀ i : Fin s, (Finset.univ.filter fun j : Fin s => x (finProdFinEquiv (i, j)) = true).card ≤ 1
  have hZne : Z.Nonempty := by
    refine ⟨fun _ => false, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩⟩
    simp
  obtain ⟨ℓ, C, hCw, ⟨x, hxZ, _hxval, hxC⟩, hnoOpp⟩ :=
    (lemma11_dldt_le_iff (uniqueRowOne s) (s - 1)).1 hle Z hZne
  have hxZ' : ∀ i : Fin s,
      (Finset.univ.filter fun j : Fin s => x (finProdFinEquiv (i, j)) = true).card ≤ 1 :=
    (Finset.mem_filter.mp hxZ).2
  have hCcard : C.lits.card ≤ s - 1 := by
    rw [← Conjunction.width_eq_card]
    exact hCw
  cases hℓ : ℓ
  · have hcol : ∀ i : Fin s, ∃ j : Fin s,
        j ∉ (C.lits.filter fun l => (finProdFinEquiv.symm l.var).1 = i).image
          (fun l => (finProdFinEquiv.symm l.var).2) := by
      intro i
      let Q := (C.lits.filter fun l => (finProdFinEquiv.symm l.var).1 = i).image
        (fun l => (finProdFinEquiv.symm l.var).2)
      have hQlt : Q.card < (Finset.univ : Finset (Fin s)).card := by
        calc
          Q.card ≤ (C.lits.filter fun l => (finProdFinEquiv.symm l.var).1 = i).card :=
            Finset.card_image_le
          _ ≤ C.lits.card := Finset.card_filter_le _ _
          _ ≤ s - 1 := hCcard
          _ < s := by omega
          _ = (Finset.univ : Finset (Fin s)).card := (Finset.card_fin s).symm
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin s)) ⊆ Q := fun j _ => hall j
      have := Finset.card_le_card hsub
      omega
    choose j hj using hcol
    let rowHasOne : Fin s → Bool := fun i =>
      decide (∃ c : Fin s, x (finProdFinEquiv (i, c)) = true)
    let x' : Fin (s * s) → Bool := fun p =>
      let ij := finProdFinEquiv.symm p
      if rowHasOne ij.1 then x p else if ij.2 = j ij.1 then true else false
    have hx'Z : x' ∈ Z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      by_cases hr : rowHasOne i = true
      · have hfilt : (Finset.univ.filter fun c : Fin s => x' (finProdFinEquiv (i, c)) = true) =
            Finset.univ.filter fun c : Fin s => x (finProdFinEquiv (i, c)) = true := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x',
            finProdFinEquiv.symm_apply_apply, hr, ↓reduceIte]
        rw [hfilt]
        exact hxZ' i
      · have hrf : rowHasOne i = false := Bool.eq_false_iff.mpr hr
        have hfilt :
            (Finset.univ.filter fun c : Fin s => x' (finProdFinEquiv (i, c)) = true) = {j i} := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, x',
            finProdFinEquiv.symm_apply_apply, hrf, Bool.false_eq_true, ↓reduceIte]
          by_cases hc : c = j i <;> simp [hc]
        rw [hfilt, Finset.card_singleton]
    have hx'C : C.eval x' = true := by
      rw [Conjunction.eval_eq_true]
      intro l hl
      have hxl : x l.var = l.val := (Conjunction.eval_eq_true C x).1 hxC l hl
      set ij := finProdFinEquiv.symm l.var
      have hij : finProdFinEquiv ij = l.var := finProdFinEquiv.apply_symm_apply l.var
      by_cases hr : rowHasOne ij.1 = true
      · simp only [x', ij, hr, ↓reduceIte]
        exact hxl
      · have hrf : rowHasOne ij.1 = false := Bool.eq_false_iff.mpr hr
        have hne : ij.2 ≠ j ij.1 := by
          intro heq
          apply hj ij.1
          rw [← heq]
          refine Finset.mem_image.mpr ⟨l, Finset.mem_filter.mpr ⟨hl, rfl⟩, rfl⟩
        have hxf : x l.var = false := by
          rw [← hij]
          by_contra hxt
          have hxt' : x (finProdFinEquiv (ij.1, ij.2)) = true := by
            cases hx : x (finProdFinEquiv ij) <;> simp_all
          have hrt : rowHasOne ij.1 = true := by
            simp only [rowHasOne, decide_eq_true_eq]
            exact ⟨ij.2, hxt'⟩
          exact hr hrt
        have hlval : l.val = false := by rw [← hxl, hxf]
        simp only [x', ij, hrf, Bool.false_eq_true, ↓reduceIte, hne, hlval]
    have hx'val : uniqueRowOne s x' = !ℓ := by
      rw [hℓ, Bool.not_false, uniqueRowOne_eq_true_iff]
      intro i
      by_cases hr : rowHasOne i = true
      · obtain ⟨c, hc⟩ := by simpa [rowHasOne] using hr
        refine ⟨c, ?_, fun c' hc' => ?_⟩
        · simp only [x', finProdFinEquiv.symm_apply_apply, hr, ↓reduceIte, hc]
        simp only [x', finProdFinEquiv.symm_apply_apply, hr, ↓reduceIte] at hc'
        let S := Finset.univ.filter fun k : Fin s => x (finProdFinEquiv (i, k)) = true
        have hle1 : S.card ≤ 1 := hxZ' i
        have hcS : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩
        have hc'S : c' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩
        by_contra hne
        have h2 : ({c', c} : Finset (Fin s)).card ≤ S.card := by
          refine Finset.card_le_card ?_
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        rw [Finset.card_pair hne] at h2
        omega
      · have hrf : rowHasOne i = false := Bool.eq_false_iff.mpr hr
        refine ⟨j i, ?_, fun c' hc' => ?_⟩
        · simp only [x', finProdFinEquiv.symm_apply_apply, hrf, Bool.false_eq_true, ↓reduceIte]
        simp only [x', finProdFinEquiv.symm_apply_apply, hrf, Bool.false_eq_true, ↓reduceIte] at hc'
        by_contra hne
        simp [hne] at hc'
    have hf := hnoOpp x' hx'Z hx'val
    rw [hx'C] at hf
    exact absurd hf (by decide)
  · let Q := C.lits.image fun l => (finProdFinEquiv.symm l.var).1
    have hQlt : Q.card < (Finset.univ : Finset (Fin s)).card := by
      calc
        Q.card ≤ C.lits.card := Finset.card_image_le
        _ ≤ s - 1 := hCcard
        _ < s := by omega
        _ = (Finset.univ : Finset (Fin s)).card := (Finset.card_fin s).symm
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin s, i₀ ∉ Q := by
      by_contra hall
      push Not at hall
      have hsub : (Finset.univ : Finset (Fin s)) ⊆ Q := fun i _ => hall i
      have := Finset.card_le_card hsub
      omega
    let x' : Fin (s * s) → Bool := fun p =>
      if (finProdFinEquiv.symm p).1 = i₀ then false else x p
    have hx'Z : x' ∈ Z := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
      by_cases hi : i = i₀
      · subst hi
        have hfilt :
            (Finset.univ.filter fun c : Fin s => x' (finProdFinEquiv (i, c)) = true) = ∅ := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
            x', finProdFinEquiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true]
        rw [hfilt, Finset.card_empty]
        exact Nat.zero_le _
      · have hfilt : (Finset.univ.filter fun c : Fin s => x' (finProdFinEquiv (i, c)) = true) =
            Finset.univ.filter fun c : Fin s => x (finProdFinEquiv (i, c)) = true := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, x',
            finProdFinEquiv.symm_apply_apply, hi, ↓reduceIte]
        rw [hfilt]
        exact hxZ' i
    have hx'C : C.eval x' = true := by
      rw [Conjunction.eval_eq_true]
      intro l hl
      have hne : (finProdFinEquiv.symm l.var).1 ≠ i₀ := by
        intro heq
        apply hi₀
        rw [← heq]
        exact Finset.mem_image.mpr ⟨l, hl, rfl⟩
      simp only [x', hne, ↓reduceIte]
      exact (Conjunction.eval_eq_true C x).1 hxC l hl
    have hx'val : uniqueRowOne s x' = !ℓ := by
      rw [hℓ, Bool.not_true, Bool.eq_false_iff]
      intro htrue
      rw [uniqueRowOne_eq_true_iff] at htrue
      obtain ⟨j, hj, -⟩ := htrue i₀
      simp only [x', finProdFinEquiv.symm_apply_apply, ↓reduceIte, Bool.false_eq_true] at hj
    have hf := hnoOpp x' hx'Z hx'val
    rw [hx'C] at hf
    exact absurd hf (by decide)

/-! ### Section 4.2: Yannakakis' Unambiguous-to-Deterministic Protocol and Zero-Covers -/

private noncomputable def rowOverlap {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (S : Finset (Fin r)) (i : Fin r) : Finset (Fin r) := by
  classical
  exact (S.erase i).filter fun j => ∃ x : X, x ∈ (R i).alice ∧ x ∈ (R j).alice

private noncomputable def colOverlap {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (S : Finset (Fin r)) (i : Fin r) : Finset (Fin r) := by
  classical
  exact (S.erase i).filter fun j => ∃ y : Y, y ∈ (R i).bob ∧ y ∈ (R j).bob

private def IsAliceGood {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (S : Finset (Fin r)) (i : Fin r) : Prop :=
  (rowOverlap R S i).card ≤ (S.card - 1) / 2

private def IsBobGood {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (S : Finset (Fin r)) (i : Fin r) : Prop :=
  (colOverlap R S i).card ≤ (S.card - 1) / 2

private theorem rowOverlap_disjoint_colOverlap {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (hdisj : ∀ i j : Fin r, i ≠ j → ∀ x y, ¬((R i).Mem x y ∧ (R j).Mem x y))
    (S : Finset (Fin r)) (i : Fin r) :
    Disjoint (rowOverlap R S i) (colOverlap R S i) := by
  classical
  rw [Finset.disjoint_left]
  intro j hjR hjC
  simp only [rowOverlap, colOverlap, Finset.mem_filter, Finset.mem_erase] at hjR hjC
  obtain ⟨⟨hji, _⟩, x, hxi, hxj⟩ := hjR
  obtain ⟨_, y, hyi, hyj⟩ := hjC
  exact hdisj i j hji.symm x y ⟨(R i).mem_iff x y |>.2 ⟨hxi, hyi⟩,
    (R j).mem_iff x y |>.2 ⟨hxj, hyj⟩⟩

private theorem isAliceGood_or_isBobGood {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (hdisj : ∀ i j : Fin r, i ≠ j → ∀ x y, ¬((R i).Mem x y ∧ (R j).Mem x y))
    {S : Finset (Fin r)} {i : Fin r} (hi : i ∈ S) :
    IsAliceGood R S i ∨ IsBobGood R S i := by
  classical
  have hsub : rowOverlap R S i ∪ colOverlap R S i ⊆ S.erase i := by
    intro j hj
    rcases Finset.mem_union.mp hj with h1 | h2
    · exact (Finset.mem_filter.mp h1).1
    · exact (Finset.mem_filter.mp h2).1
  have hsum : (rowOverlap R S i).card + (colOverlap R S i).card ≤ S.card - 1 := by
    rw [← Finset.card_union_of_disjoint (rowOverlap_disjoint_colOverlap R hdisj S i)]
    calc
      (rowOverlap R S i ∪ colOverlap R S i).card ≤ (S.erase i).card := Finset.card_le_card hsub
      _ = S.card - 1 := Finset.card_erase_of_mem hi
  by_contra hboth
  push Not at hboth
  unfold IsAliceGood IsBobGood at hboth
  omega

private noncomputable def decodeFinIndex {r : ℕ} (w : Cslib.BitString (Nat.clog 2 r)) :
    Option (Fin r) := by
  classical
  exact if h : ∃ i : Fin r, Cslib.BitString.indexBits i = w then some h.choose else none

private theorem decodeFinIndex_indexBits {r : ℕ} (i : Fin r) :
    decodeFinIndex (Cslib.BitString.indexBits i) = some i := by
  classical
  have hex : ∃ j : Fin r, Cslib.BitString.indexBits j = Cslib.BitString.indexBits i := ⟨i, rfl⟩
  simp only [decodeFinIndex, hex, ↓reduceDIte]
  congr 1
  exact Cslib.BitString.indexBits_injective hex.choose_spec

private noncomputable def yannakakisProt {X Y : Type*} {r : ℕ}
    (R : Fin r → Rect X Y) : ℕ → Finset (Fin r) → Cslib.Communication.Protocol X Y Bool
  | 0, _ => .output false
  | fuel + 1, S => by
      classical
      exact if hne : S.Nonempty then
        let b := Nat.clog 2 r
        let pickA : X → Fin r := fun x =>
          if h : ∃ i ∈ S, IsAliceGood R S i ∧ x ∈ (R i).alice then h.choose else hne.choose
        let pickB : Y → Fin r := fun y =>
          if h : ∃ i ∈ S, IsBobGood R S i ∧ y ∈ (R i).bob then h.choose else hne.choose
        let onAliceTrue := Cslib.Communication.Protocol.aliceSend b
          (fun x => Cslib.BitString.indexBits (pickA x)) fun w =>
          match decodeFinIndex w with
          | none => .output false
          | some i =>
              if i ∈ S ∧ IsAliceGood R S i then
                .bob (fun y => decide (y ∈ (R i).bob))
                  (yannakakisProt R fuel (rowOverlap R S i))
                  (.output true)
              else .output false
        let onBobTrue := Cslib.Communication.Protocol.bobSend b
          (fun y => Cslib.BitString.indexBits (pickB y)) fun w =>
          match decodeFinIndex w with
          | none => .output false
          | some i =>
              if i ∈ S ∧ IsBobGood R S i then
                .alice (fun x => decide (x ∈ (R i).alice))
                  (yannakakisProt R fuel (colOverlap R S i))
                  (.output true)
              else .output false
        .alice (fun x => decide (∃ i ∈ S, IsAliceGood R S i ∧ x ∈ (R i).alice))
          (.bob (fun y => decide (∃ i ∈ S, IsBobGood R S i ∧ y ∈ (R i).bob))
            (.output false) onBobTrue)
          onAliceTrue
      else .output false

private theorem yannakakisProt_run {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y)
    (hdisj : ∀ i j : Fin r, i ≠ j → ∀ x y, ¬((R i).Mem x y ∧ (R j).Mem x y)) :
    ∀ (fuel : ℕ) (S : Finset (Fin r)), S.card ≤ fuel →
      ∀ x y, (yannakakisProt R fuel S).run x y = true ↔ ∃ j ∈ S, (R j).Mem x y := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hcard x y
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [yannakakisProt, hS]
  | succ fuel ih =>
    intro S hcard x y
    classical
    unfold yannakakisProt
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne), Cslib.Communication.Protocol.run_alice]
      by_cases hA : ∃ i ∈ S, IsAliceGood R S i ∧ x ∈ (R i).alice
      · have hAd : decide (∃ i ∈ S, IsAliceGood R S i ∧ x ∈ (R i).alice) = true :=
          decide_eq_true hA
        rw [hAd]
        simp only [Bool.cond_true, Cslib.Communication.Protocol.run_aliceSend]
        set i := hA.choose
        have hi_mem : i ∈ S := hA.choose_spec.1
        have hi_good : IsAliceGood R S i := hA.choose_spec.2.1
        have hi_x : x ∈ (R i).alice := hA.choose_spec.2.2
        have hpick : (if h : ∃ i ∈ S, IsAliceGood R S i ∧ x ∈ (R i).alice then
            h.choose else hne.choose) = i := dite_eq_left_of_eq_true (eq_true hA)
        rw [hpick, decodeFinIndex_indexBits]
        simp only [hi_mem, hi_good, and_self, ↓reduceIte, Cslib.Communication.Protocol.run_bob]
        by_cases hy : y ∈ (R i).bob
        · simp only [decide_eq_true hy, Bool.cond_true, Cslib.Communication.Protocol.run_output,
            true_iff]
          exact ⟨i, hi_mem, (R i).mem_iff x y |>.2 ⟨hi_x, hy⟩⟩
        · have hyf : decide (y ∈ (R i).bob) = false := decide_eq_false hy
          rw [hyf]
          simp only [Bool.cond_false]
          have hcard' : (rowOverlap R S i).card ≤ fuel := by
            have h1 := hi_good
            unfold IsAliceGood at h1
            omega
          rw [ih (rowOverlap R S i) hcard' x y]
          constructor
          · rintro ⟨j, hj, hmem⟩
            simp only [rowOverlap, Finset.mem_filter, Finset.mem_erase] at hj
            exact ⟨j, hj.1.2, hmem⟩
          · rintro ⟨j, hj, hmem⟩
            have hjne : j ≠ i := by
              rintro rfl
              exact hy ((R i).mem_iff x y |>.1 hmem).2
            refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjne, hj⟩,
              ⟨x, hi_x, ((R j).mem_iff x y |>.1 hmem).1⟩⟩, hmem⟩
      · have hAf : decide (∃ i ∈ S, IsAliceGood R S i ∧ x ∈ (R i).alice) = false :=
          decide_eq_false hA
        rw [hAf]
        simp only [Bool.cond_false, Cslib.Communication.Protocol.run_bob]
        by_cases hB : ∃ i ∈ S, IsBobGood R S i ∧ y ∈ (R i).bob
        · have hBd : decide (∃ i ∈ S, IsBobGood R S i ∧ y ∈ (R i).bob) = true :=
            decide_eq_true hB
          rw [hBd]
          simp only [Bool.cond_true, Cslib.Communication.Protocol.run_bobSend]
          set i := hB.choose
          have hi_mem : i ∈ S := hB.choose_spec.1
          have hi_good : IsBobGood R S i := hB.choose_spec.2.1
          have hi_y : y ∈ (R i).bob := hB.choose_spec.2.2
          have hpick : (if h : ∃ i ∈ S, IsBobGood R S i ∧ y ∈ (R i).bob then
              h.choose else hne.choose) = i := dite_eq_left_of_eq_true (eq_true hB)
          rw [hpick, decodeFinIndex_indexBits]
          simp only [hi_mem, hi_good, and_self, ↓reduceIte, Cslib.Communication.Protocol.run_alice]
          by_cases hx : x ∈ (R i).alice
          · simp only [decide_eq_true hx, Bool.cond_true, Cslib.Communication.Protocol.run_output,
              true_iff]
            exact ⟨i, hi_mem, (R i).mem_iff x y |>.2 ⟨hx, hi_y⟩⟩
          · have hxf : decide (x ∈ (R i).alice) = false := decide_eq_false hx
            rw [hxf]
            simp only [Bool.cond_false]
            have hcard' : (colOverlap R S i).card ≤ fuel := by
              have h1 := hi_good
              unfold IsBobGood at h1
              omega
            rw [ih (colOverlap R S i) hcard' x y]
            constructor
            · rintro ⟨j, hj, hmem⟩
              simp only [colOverlap, Finset.mem_filter, Finset.mem_erase] at hj
              exact ⟨j, hj.1.2, hmem⟩
            · rintro ⟨j, hj, hmem⟩
              have hjne : j ≠ i := by
                rintro rfl
                exact hx ((R i).mem_iff x y |>.1 hmem).1
              refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hjne, hj⟩,
                ⟨y, hi_y, ((R j).mem_iff x y |>.1 hmem).2⟩⟩, hmem⟩
        · have hBf : decide (∃ i ∈ S, IsBobGood R S i ∧ y ∈ (R i).bob) = false :=
            decide_eq_false hB
          rw [hBf]
          simp only [Bool.cond_false, Cslib.Communication.Protocol.run_output, Bool.false_eq_true,
            false_iff]
          rintro ⟨j, hj, hmem⟩
          rw [Rect.mem_iff] at hmem
          rcases isAliceGood_or_isBobGood R hdisj hj with hgA | hgB
          · exact hA ⟨j, hj, hgA, hmem.1⟩
          · exact hB ⟨j, hj, hgB, hmem.2⟩
    · rw [dite_eq_right_of_eq_false (eq_false hne), Cslib.Communication.Protocol.run_output]
      have hS : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      simp [hS]

private theorem log_halving_bound {m : ℕ} (hm : 1 ≤ m) :
    (if 1 ≤ (m - 1) / 2 then Nat.log 2 ((m - 1) / 2) + 1 else 0) ≤ Nat.log 2 m := by
  split_ifs with h
  · have h2m : 2 * ((m - 1) / 2) ≤ m := by omega
    have hpow : 2 ^ (Nat.log 2 ((m - 1) / 2) + 1) ≤ m := by
      rw [pow_succ']
      exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega))) h2m
    exact Nat.le_log_of_pow_le Nat.one_lt_two hpow
  · exact Nat.zero_le _

private theorem yannakakisProt_depth {X Y : Type*} {r : ℕ} (R : Fin r → Rect X Y) :
    ∀ (fuel : ℕ) (S : Finset (Fin r)), S.card ≤ fuel →
      (yannakakisProt R fuel S).depth ≤
        if S.Nonempty then (Nat.log 2 S.card + 1) * (Nat.clog 2 r + 3) else 0 := by
  intro fuel
  induction fuel with
  | zero =>
    intro S hcard
    have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    simp [yannakakisProt, hS]
  | succ fuel ih =>
    intro S hcard
    classical
    unfold yannakakisProt
    by_cases hne : S.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hne), ite_eq_left_iff.mpr fun h => absurd hne h]
      set b := Nat.clog 2 r
      have hS1 : 1 ≤ S.card := hne.card_pos
      have hchildA : ∀ i ∈ S, IsAliceGood R S i →
          (yannakakisProt R fuel (rowOverlap R S i)).depth ≤ Nat.log 2 S.card * (b + 3) := by
        intro i _ hiA
        have hle : (rowOverlap R S i).card ≤ (S.card - 1) / 2 := hiA
        have hle_fuel : (rowOverlap R S i).card ≤ fuel := by omega
        refine (ih _ hle_fuel).trans ?_
        split_ifs with hne'
        · have hpos' : 1 ≤ (rowOverlap R S i).card := hne'.card_pos
          have hlog1 : Nat.log 2 (rowOverlap R S i).card ≤ Nat.log 2 ((S.card - 1) / 2) :=
            Nat.log_mono_right hle
          have hlog2 : Nat.log 2 ((S.card - 1) / 2) + 1 ≤ Nat.log 2 S.card := by
            have := log_halving_bound hS1
            rwa [ite_eq_left_iff.mpr fun h => absurd (by omega : 1 ≤ (S.card - 1) / 2) h] at this
          exact Nat.mul_le_mul_right _ (by omega)
        · exact Nat.zero_le _
      have hchildB : ∀ i ∈ S, IsBobGood R S i →
          (yannakakisProt R fuel (colOverlap R S i)).depth ≤ Nat.log 2 S.card * (b + 3) := by
        intro i _ hiB
        have hle : (colOverlap R S i).card ≤ (S.card - 1) / 2 := hiB
        have hle_fuel : (colOverlap R S i).card ≤ fuel := by omega
        refine (ih _ hle_fuel).trans ?_
        split_ifs with hne'
        · have hpos' : 1 ≤ (colOverlap R S i).card := hne'.card_pos
          have hlog1 : Nat.log 2 (colOverlap R S i).card ≤ Nat.log 2 ((S.card - 1) / 2) :=
            Nat.log_mono_right hle
          have hlog2 : Nat.log 2 ((S.card - 1) / 2) + 1 ≤ Nat.log 2 S.card := by
            have := log_halving_bound hS1
            rwa [ite_eq_left_iff.mpr fun h => absurd (by omega : 1 ≤ (S.card - 1) / 2) h] at this
          exact Nat.mul_le_mul_right _ (by omega)
        · exact Nat.zero_le _
      simp only [Cslib.Communication.Protocol.depth_alice, Cslib.Communication.Protocol.depth_bob,
        Cslib.Communication.Protocol.depth_output]
      have hcombine : ∀ dB dA : ℕ,
          dB ≤ b + (Nat.log 2 S.card * (b + 3) + 1) →
          dA ≤ b + (Nat.log 2 S.card * (b + 3) + 1) →
          max (max 0 dB + 1) dA + 1 ≤ (Nat.log 2 S.card + 1) * (b + 3) := by
        intro dB dA hdB hdA
        have hmul : (Nat.log 2 S.card + 1) * (b + 3) = Nat.log 2 S.card * (b + 3) + (b + 3) := by
          ring
        omega
      refine hcombine _ _ ?_ ?_
      · refine Cslib.Communication.Protocol.depth_bobSend_le fun w => ?_
        cases decodeFinIndex w with
        | none => simp
        | some i =>
          dsimp only
          split_ifs with hi
          · simp only [Cslib.Communication.Protocol.depth_alice,
              Cslib.Communication.Protocol.depth_output, Nat.max_zero]
            exact Nat.add_le_add_right (hchildB i hi.1 hi.2) 1
          · simp
      · refine Cslib.Communication.Protocol.depth_aliceSend_le fun w => ?_
        cases decodeFinIndex w with
        | none => simp
        | some i =>
          dsimp only
          split_ifs with hi
          · simp only [Cslib.Communication.Protocol.depth_bob,
              Cslib.Communication.Protocol.depth_output, Nat.max_zero]
            exact Nat.add_le_add_right (hchildA i hi.1 hi.2) 1
          · simp
    · rw [dite_eq_right_of_eq_false (eq_false hne), ite_eq_right_iff.mpr fun h => absurd h hne]
      simp

/-- Yannakakis [40, Lemma 1] (Section 4.2): any pairwise-disjoint `1`-cover of `F⁻¹(true)` of size
`r` yields a deterministic communication protocol computing `F` of depth at most
`(⌊log₂ r⌋ + 1) · (⌈log₂ r⌉ + 3)`. -/
theorem yannakakis_unambiguous_det {X Y : Type*} {r : ℕ} (F : X → Y → Bool)
    (R : Fin r → Rect X Y)
    (hcover : ∀ x y, F x y = true ↔ ∃ i : Fin r, (R i).Mem x y)
    (hdisj : ∀ i j : Fin r, i ≠ j → ∀ x y, ¬((R i).Mem x y ∧ (R j).Mem x y)) :
    ∃ P : Cslib.Communication.Protocol X Y Bool,
      (∀ x y, P.run x y = F x y) ∧
      P.depth ≤ (Nat.log 2 r + 1) * (Nat.clog 2 r + 3) := by
  refine ⟨yannakakisProt R r Finset.univ, fun x y => ?_, ?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [yannakakisProt_run R hdisj r Finset.univ (by simp) x y, hcover x y]
    simp
  · refine (yannakakisProt_depth R r Finset.univ (by simp)).trans ?_
    split_ifs
    · simp [Finset.card_univ, Fintype.card_fin]
    · exact Nat.zero_le _

/-- Converting any deterministic protocol `P : Protocol X Y Bool` into a `0`-monochromatic cover of
`P⁻¹(false)` of size `≤ 2 ^ P.depth`. -/
theorem protocol_zero_cover {X Y : Type*} (P : Cslib.Communication.Protocol X Y Bool) :
    ∃ C : Fin (2 ^ P.depth) → Rect X Y,
      (∀ i x y, (C i).Mem x y → P.run x y = false) ∧
      (∀ x y, P.run x y = false → ∃ i, (C i).Mem x y) := by
  have hsol : P.Solves (fun x y b => P.run x y = b) Set.univ Set.univ := fun _ _ _ _ => rfl
  obtain ⟨C, hmem, hcov⟩ := hsol.hasCover false
  let e := (Cslib.BitString.equivFin P.depth).symm
  refine ⟨fun i => ⟨(C (e i)).1, (C (e i)).2⟩, fun i x y hxy => ?_, fun x y hf => ?_⟩
  · rw [Rect.mem_iff] at hxy
    exact hmem (e i) x (Set.mem_univ x) hxy.1 y (Set.mem_univ y) hxy.2
  · obtain ⟨w, hw1, hw2⟩ := hcov x (Set.mem_univ x) y (Set.mem_univ y) (by simp [hf])
    refine ⟨Cslib.BitString.equivFin P.depth w, (Rect.mem_iff _ x y).2 ?_⟩
    simpa [e] using ⟨hw1, hw2⟩

/-! ### Section 4.2: Product-Method Upper Bound for `uniqueRowOne s ∘ IND_{(s^2)^4}^{s^2}` -/

private def heavyRect (s m : ℕ) (idx : Fin s × Fin s × Fin s × Fin m × Fin m) :
    Rect (Fin (s * s) → Fin m) (Fin (s * s) → Fin m → Bool) :=
  let i := idx.1
  let j₁ := idx.2.1
  let j₂ := idx.2.2.1
  let a₁ := idx.2.2.2.1
  let a₂ := idx.2.2.2.2
  if j₁ = j₂ then ⟨∅, ∅⟩
  else
    ⟨{x | x (finProdFinEquiv (i, j₁)) = a₁ ∧ x (finProdFinEquiv (i, j₂)) = a₂},
     {y | y (finProdFinEquiv (i, j₁)) a₁ = true ∧ y (finProdFinEquiv (i, j₂)) a₂ = true}⟩

private theorem heavyRect_isMonochromatic {s m : ℕ}
    (idx : Fin s × Fin s × Fin s × Fin m × Fin m) :
    PaperLib.Communication.IsMonochromaticRectangle
      (liftedFun (m := m) (uniqueRowOne s)) (heavyRect s m idx).alice (heavyRect s m idx).bob := by
  rw [PaperLib.Communication.isMonochromaticRectangle_iff_exists]
  refine ⟨false, fun x hx y hy => ?_⟩
  rcases idx with ⟨i, j₁, j₂, a₁, a₂⟩
  by_cases hjj : j₁ = j₂
  · simp [heavyRect, hjj] at hx
  · simp only [heavyRect, hjj, ↓reduceIte, Set.mem_ofPred_eq] at hx hy
    rw [liftedFun_apply, Bool.eq_false_iff]
    intro htrue
    rw [uniqueRowOne_eq_true_iff] at htrue
    obtain ⟨j₀, -, huniq⟩ := htrue i
    have h1 : Cslib.Communication.Lifting.ind x y (finProdFinEquiv (i, j₁)) = true := by
      simp [Cslib.Communication.Lifting.ind_apply, hx.1, hy.1]
    have h2 : Cslib.Communication.Lifting.ind x y (finProdFinEquiv (i, j₂)) = true := by
      simp [Cslib.Communication.Lifting.ind_apply, hx.2, hy.2]
    exact hjj ((huniq j₁ h1).trans (huniq j₂ h2).symm)

private theorem heavyRect_covers_heavy {s m : ℕ}
    {x : Fin (s * s) → Fin m} {y : Fin (s * s) → Fin m → Bool}
    (i j₁ j₂ : Fin s) (hne : j₁ ≠ j₂)
    (h1 : Cslib.Communication.Lifting.ind x y (finProdFinEquiv (i, j₁)) = true)
    (h2 : Cslib.Communication.Lifting.ind x y (finProdFinEquiv (i, j₂)) = true) :
    (heavyRect s m (i, j₁, j₂, x (finProdFinEquiv (i, j₁)),
      x (finProdFinEquiv (i, j₂)))).Mem x y := by
  rw [Rect.mem_iff]
  simp only [heavyRect, hne, ↓reduceIte, Set.mem_ofPred_eq]
  exact ⟨⟨trivial, trivial⟩, ⟨h1, h2⟩⟩

private theorem productDist_prune_heavy {s m : ℕ}
    (μ : ProductDist (Fin (s * s) → Fin m) (Fin (s * s) → Fin m → Bool))
    {ε : ℝ} (hεpos : 0 < ε)
    (hsmall : ∀ idx : Fin s × Fin s × Fin s × Fin m × Fin m,
      μ.rectWeight (heavyRect s m idx).alice (heavyRect s m idx).bob < ε * ε) :
    ∃ (SA : Set (Fin (s * s) → Fin m)) (SB : Set (Fin (s * s) → Fin m → Bool)),
      (∀ idx : Fin s × Fin s × Fin s × Fin m × Fin m,
        ∀ x ∈ SA, ∀ y ∈ SB, ¬(heavyRect s m idx).Mem x y) ∧
      1 - ((s ^ 3 * m ^ 2 : ℕ) : ℝ) * ε ≤ μ.leftWeight SA ∧
      1 - ((s ^ 3 * m ^ 2 : ℕ) : ℝ) * ε ≤ μ.rightWeight SB := by
  classical
  let HIdx := Fin s × Fin s × Fin s × Fin m × Fin m
  let N := Fintype.card HIdx
  have hN : N = s ^ 3 * m ^ 2 := by
    simp [HIdx, N, Fintype.card_prod, Fintype.card_fin]
    ring
  let e : Fin N ≃ HIdx := (Fintype.equivFin HIdx).symm
  have hstep : ∀ (t : ℕ), t ≤ N →
      ∃ (SA : Set (Fin (s * s) → Fin m)) (SB : Set (Fin (s * s) → Fin m → Bool)),
        (∀ j : Fin N, j.val < t → ∀ x ∈ SA, ∀ y ∈ SB, ¬(heavyRect s m (e j)).Mem x y) ∧
        1 - (t : ℝ) * ε ≤ μ.leftWeight SA ∧
        1 - (t : ℝ) * ε ≤ μ.rightWeight SB := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Set.univ, Set.univ, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩
      · simp [μ.leftWeight_univ]
      · simp [μ.rightWeight_univ]
    | succ t ih =>
      intro htle
      obtain ⟨SA, SB, hdisj, hLA, hRB⟩ := ih (Nat.le_of_succ_le htle)
      let j₀ : Fin N := ⟨t, htle⟩
      let Ai : Set (Fin (s * s) → Fin m) := SA ∩ (heavyRect s m (e j₀)).alice
      let Bi : Set (Fin (s * s) → Fin m → Bool) := SB ∩ (heavyRect s m (e j₀)).bob
      have hprod : μ.leftWeight Ai * μ.rightWeight Bi < ε * ε := by
        calc
          μ.leftWeight Ai * μ.rightWeight Bi
              ≤ μ.leftWeight (heavyRect s m (e j₀)).alice *
                  μ.rightWeight (heavyRect s m (e j₀)).bob := by
                refine mul_le_mul (μ.leftWeight_mono Set.inter_subset_right)
                  (μ.rightWeight_mono Set.inter_subset_right)
                  (μ.rightWeight_nonneg _) (μ.leftWeight_nonneg _)
          _ = μ.rectWeight (heavyRect s m (e j₀)).alice (heavyRect s m (e j₀)).bob :=
                (μ.rectWeight_eq_mul _ _).symm
          _ < ε * ε := hsmall (e j₀)
      have hsplit : μ.leftWeight Ai < ε ∨ μ.rightWeight Bi < ε := by
        by_contra hboth
        push Not at hboth
        have := mul_le_mul hboth.1 hboth.2 (le_of_lt hεpos) (μ.leftWeight_nonneg _)
        linarith
      rcases hsplit with hL | hR
      · refine ⟨SA \ Ai, SB, ?_, ?_, ?_⟩
        · intro j hj x hx y hy hmem
          by_cases hjt : j.val < t
          · exact hdisj j hjt x hx.1 y hy hmem
          · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
            rw [hjeq] at hmem
            exact hx.2 ⟨hx.1, ((heavyRect s m (e j₀)).mem_iff x y).1 hmem |>.1⟩
        · rw [μ.leftWeight_sdiff Set.inter_subset_left]
          push_cast
          linarith
        · push_cast
          linarith
      · refine ⟨SA, SB \ Bi, ?_, ?_, ?_⟩
        · intro j hj x hx y hy hmem
          by_cases hjt : j.val < t
          · exact hdisj j hjt x hx y hy.1 hmem
          · have hjeq : j = j₀ := Fin.ext (by dsimp [j₀]; omega)
            rw [hjeq] at hmem
            exact hy.2 ⟨hy.1, ((heavyRect s m (e j₀)).mem_iff x y).1 hmem |>.2⟩
        · push_cast
          linarith
        · rw [μ.rightWeight_sdiff Set.inter_subset_left]
          push_cast
          linarith
  obtain ⟨SA, SB, hdisj, hLA, hRB⟩ := hstep N le_rfl
  rw [hN] at hLA hRB
  refine ⟨SA, SB, fun idx x hx y hy => ?_, hLA, hRB⟩
  simpa using hdisj (e.symm idx) (e.symm idx).isLt x hx y hy

private noncomputable def condProductDist {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (SA : Set X) (SB : Set Y)
    [DecidablePred (· ∈ SA)] [DecidablePred (· ∈ SB)]
    (hSA : 0 < μ.leftWeight SA) (hSB : 0 < μ.rightWeight SB) :
    ProductDist {x : X // x ∈ SA} {y : Y // y ∈ SB} where
  left x := μ.left x.1 / μ.leftWeight SA
  right y := μ.right y.1 / μ.rightWeight SB
  left_nonneg x := div_nonneg (μ.left_nonneg x.1) (le_of_lt hSA)
  right_nonneg y := div_nonneg (μ.right_nonneg y.1) (le_of_lt hSB)
  left_sum := by
    classical
    rw [← Finset.sum_div]
    have hsum : ∑ x : {x : X // x ∈ SA}, μ.left x.1 = μ.leftWeight SA := by
      rw [μ.leftWeight_eq_sum SA, ← Finset.sum_filter (p := fun x : X => x ∈ SA)]
      exact (Finset.sum_subtype (Finset.univ.filter fun x => x ∈ SA)
        (by simp) (fun x => μ.left x)).symm
    rw [hsum, div_self (ne_of_gt hSA)]
  right_sum := by
    classical
    rw [← Finset.sum_div]
    have hsum : ∑ y : {y : Y // y ∈ SB}, μ.right y.1 = μ.rightWeight SB := by
      rw [μ.rightWeight_eq_sum SB, ← Finset.sum_filter (p := fun y : Y => y ∈ SB)]
      exact (Finset.sum_subtype (Finset.univ.filter fun y => y ∈ SB)
        (by simp) (fun y => μ.right y)).symm
    rw [hsum, div_self (ne_of_gt hSB)]

private theorem condProductDist_rectWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (SA : Set X) (SB : Set Y)
    [DecidablePred (· ∈ SA)] [DecidablePred (· ∈ SB)]
    (hSA : 0 < μ.leftWeight SA) (hSB : 0 < μ.rightWeight SB)
    (A' : Set {x : X // x ∈ SA}) (B' : Set {y : Y // y ∈ SB}) :
    μ.rectWeight (Subtype.val '' A') (Subtype.val '' B') =
      μ.rectWeight SA SB * (condProductDist μ SA SB hSA hSB).rectWeight A' B' := by
  classical
  have hL : μ.leftWeight (Subtype.val '' A') =
      μ.leftWeight SA * (condProductDist μ SA SB hSA hSB).leftWeight A' := by
    rw [μ.leftWeight_eq_sum, (condProductDist μ SA SB hSA hSB).leftWeight_eq_sum]
    simp only [condProductDist]
    rw [Finset.mul_sum]
    have h1 : ∀ x : {x : X // x ∈ SA},
        μ.leftWeight SA * (if x ∈ A' then μ.left x.1 / μ.leftWeight SA else 0) =
          if x ∈ A' then μ.left x.1 else 0 := by
      intro x
      split_ifs <;> simp [mul_div_cancel₀ _ (ne_of_gt hSA)]
    simp_rw [h1]
    have hbi : ∑ x : {x : X // x ∈ SA}, (if x ∈ A' then μ.left x.1 else 0) =
        ∑ x : X, if hx : x ∈ SA then if (⟨x, hx⟩ : {x : X // x ∈ SA}) ∈ A' then
          μ.left x else 0 else 0 := by
      have hsub1 : (∑ x : {x : X // x ∈ SA}, if x ∈ A' then μ.left x.1 else 0) =
          ∑ x : {x : X // x ∈ SA},
            if hx : x.1 ∈ SA then if (⟨x.1, hx⟩ : {x : X // x ∈ SA}) ∈ A' then
              μ.left x.1 else 0 else 0 := by
        refine Finset.sum_congr rfl fun x _ => ?_
        simp [x.2]
      rw [hsub1, ← Finset.sum_subtype (Finset.univ.filter fun x => x ∈ SA) (by simp)
        (fun x => if hx : x ∈ SA then if (⟨x, hx⟩ : {x : X // x ∈ SA}) ∈ A' then
          μ.left x else 0 else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun x _ => ?_
      split_ifs with hx <;> simp
    rw [hbi]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : x ∈ SA
    · by_cases hx' : (⟨x, hx⟩ : {x : X // x ∈ SA}) ∈ A'
      · have himg : x ∈ Subtype.val '' A' := ⟨⟨x, hx⟩, hx', rfl⟩
        simp [hx, hx', himg]
      · have himg : x ∉ Subtype.val '' A' := by
          rintro ⟨⟨y, hy⟩, hy', rfl⟩
          exact hx' hy'
        simp [hx, hx', himg]
    · have himg : x ∉ Subtype.val '' A' := by
        rintro ⟨⟨y, hy⟩, _, rfl⟩
        exact hx hy
      simp [hx, himg]
  have hR : μ.rightWeight (Subtype.val '' B') =
      μ.rightWeight SB * (condProductDist μ SA SB hSA hSB).rightWeight B' := by
    rw [μ.rightWeight_eq_sum, (condProductDist μ SA SB hSA hSB).rightWeight_eq_sum]
    simp only [condProductDist]
    rw [Finset.mul_sum]
    have h1 : ∀ y : {y : Y // y ∈ SB},
        μ.rightWeight SB * (if y ∈ B' then μ.right y.1 / μ.rightWeight SB else 0) =
          if y ∈ B' then μ.right y.1 else 0 := by
      intro y
      split_ifs <;> simp [mul_div_cancel₀ _ (ne_of_gt hSB)]
    simp_rw [h1]
    have hbi : ∑ y : {y : Y // y ∈ SB}, (if y ∈ B' then μ.right y.1 else 0) =
        ∑ y : Y, if hy : y ∈ SB then if (⟨y, hy⟩ : {y : Y // y ∈ SB}) ∈ B' then
          μ.right y else 0 else 0 := by
      have hsub1 : (∑ y : {y : Y // y ∈ SB}, if y ∈ B' then μ.right y.1 else 0) =
          ∑ y : {y : Y // y ∈ SB},
            if hy : y.1 ∈ SB then if (⟨y.1, hy⟩ : {y : Y // y ∈ SB}) ∈ B' then
              μ.right y.1 else 0 else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        simp [y.2]
      rw [hsub1, ← Finset.sum_subtype (Finset.univ.filter fun y => y ∈ SB) (by simp)
        (fun y => if hy : y ∈ SB then if (⟨y, hy⟩ : {y : Y // y ∈ SB}) ∈ B' then
          μ.right y else 0 else 0), Finset.sum_filter]
      refine Finset.sum_congr rfl fun y _ => ?_
      split_ifs with hy <;> simp
    rw [hbi]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hy : y ∈ SB
    · by_cases hy' : (⟨y, hy⟩ : {y : Y // y ∈ SB}) ∈ B'
      · have himg : y ∈ Subtype.val '' B' := ⟨⟨y, hy⟩, hy', rfl⟩
        simp [hy, hy', himg]
      · have himg : y ∉ Subtype.val '' B' := by
          rintro ⟨⟨z, hz⟩, hz', rfl⟩
          exact hy' hz'
        simp [hy, hy', himg]
    · have himg : y ∉ Subtype.val '' B' := by
        rintro ⟨⟨z, hz⟩, _, rfl⟩
        exact hy hz
      simp [hy, himg]
  rw [μ.rectWeight_eq_mul, μ.rectWeight_eq_mul,
    (condProductDist μ SA SB hSA hSB).rectWeight_eq_mul, hL, hR]
  ring

private theorem dlcc_nonheavy_bound {s m : ℕ}
    {SA : Set (Fin (s * s) → Fin m)} {SB : Set (Fin (s * s) → Fin m → Bool)}
    (hnonheavy : ∀ idx : Fin s × Fin s × Fin s × Fin m × Fin m,
      ∀ x ∈ SA, ∀ y ∈ SB, ¬(heavyRect s m idx).Mem x y) :
    dlcc (fun (x : {x // x ∈ SA}) (y : {y // y ∈ SB}) =>
      liftedFun (m := m) (uniqueRowOne s) x.1 y.1) ≤
      Nat.clog 2 s + (Nat.log 2 (s * m) + 1) * (Nat.clog 2 (s * m) + 3) + 1 := by
  classical
  let XA := {x : Fin (s * s) → Fin m // x ∈ SA}
  let YB := {y : Fin (s * s) → Fin m → Bool // y ∈ SB}
  let FS : XA → YB → Bool := fun x y => liftedFun (m := m) (uniqueRowOne s) x.1 y.1
  let M : XA → YB → Fin s → Fin s → Bool := fun x y i j =>
    Cslib.Communication.Lifting.ind x.1 y.1 (finProdFinEquiv (i, j))
  have hrow_le1 : ∀ (x : XA) (y : YB) (i j₁ j₂ : Fin s),
      M x y i j₁ = true → M x y i j₂ = true → j₁ = j₂ := by
    intro x y i j₁ j₂ h1 h2
    by_contra hne
    exact hnonheavy (i, j₁, j₂, x.1 (finProdFinEquiv (i, j₁)),
      x.1 (finProdFinEquiv (i, j₂))) x.1 x.2 y.1 y.2
      (heavyRect_covers_heavy i j₁ j₂ hne h1 h2)
  let rowHasOne : Fin s → XA → YB → Bool := fun i x y =>
    decide (∃ j : Fin s, M x y i j = true)
  have hFS_iff : ∀ x y, FS x y = true ↔ ∀ i : Fin s, rowHasOne i x y = true := by
    intro x y
    simp only [FS, liftedFun_apply, uniqueRowOne_eq_true_iff, rowHasOne,
      decide_eq_true_eq]
    constructor
    · intro h i
      obtain ⟨j, hj, -⟩ := h i
      exact ⟨j, hj⟩
    · intro h i
      obtain ⟨j, hj⟩ := h i
      exact ⟨j, hj, fun j' hj' => hrow_le1 x y i j' j hj' hj⟩
  let rowRect : Fin s → Fin (s * m) → Rect XA YB := fun i idx =>
    let ja := finProdFinEquiv.symm idx
    ⟨{x | x.1 (finProdFinEquiv (i, ja.1)) = ja.2},
     {y | y.1 (finProdFinEquiv (i, ja.1)) ja.2 = true}⟩
  have hprot : ∀ i : Fin s, ∃ P : Cslib.Communication.Protocol XA YB Bool,
      (∀ x y, P.run x y = rowHasOne i x y) ∧
      P.depth ≤ (Nat.log 2 (s * m) + 1) * (Nat.clog 2 (s * m) + 3) := by
    intro i
    refine yannakakis_unambiguous_det (rowHasOne i) (rowRect i) ?_ ?_
    · intro x y
      simp only [rowHasOne, decide_eq_true_eq, Rect.mem_iff, rowRect, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨j, hj⟩
        refine ⟨finProdFinEquiv (j, x.1 (finProdFinEquiv (i, j))), ?_⟩
        simp only [finProdFinEquiv.symm_apply_apply, true_and]
        exact hj
      · rintro ⟨idx, hx, hy⟩
        refine ⟨(finProdFinEquiv.symm idx).1, ?_⟩
        dsimp only [M]
        rw [Cslib.Communication.Lifting.ind_apply, hx]
        exact hy
    · intro idx₁ idx₂ hne x y ⟨hm1, hm2⟩
      rw [Rect.mem_iff] at hm1 hm2
      simp only [rowRect, Set.mem_ofPred_eq] at hm1 hm2
      set p₁ := finProdFinEquiv.symm idx₁
      set p₂ := finProdFinEquiv.symm idx₂
      have hpne : p₁ ≠ p₂ := fun h => hne (finProdFinEquiv.symm.injective h)
      by_cases hj : p₁.1 = p₂.1
      · have ha : p₁.2 = p₂.2 := by
          rw [← hm1.1, ← hm2.1, hj]
        exact hpne (Prod.ext hj ha)
      · exact hj (hrow_le1 x y i p₁.1 p₂.1
          (by simpa [M, Cslib.Communication.Lifting.ind_apply, hm1.1] using hm1.2)
          (by simpa [M, Cslib.Communication.Lifting.ind_apply, hm2.1] using hm2.2))
  choose P hPrun hPdepth using hprot
  have hcov : ∀ i : Fin s, ∃ C : Fin (2 ^ (P i).depth) → Rect XA YB,
      (∀ u x y, (C u).Mem x y → rowHasOne i x y = false) ∧
      (∀ x y, rowHasOne i x y = false → ∃ u, (C u).Mem x y) := by
    intro i
    obtain ⟨C, h1, h2⟩ := protocol_zero_cover (P i)
    refine ⟨C, fun u x y hxy => ?_, fun x y hf => ?_⟩
    · rw [← hPrun i x y]; exact h1 u x y hxy
    · rw [← hPrun i x y] at hf; exact h2 x y hf
  choose C hCmono hCcov using hcov
  let D := (Nat.log 2 (s * m) + 1) * (Nat.clog 2 (s * m) + 3)
  let K := Nat.clog 2 s + D + 1
  have hKbound : s * 2 ^ D < 2 ^ K := by
    have hs_le : s ≤ 2 ^ Nat.clog 2 s := Nat.le_pow_clog Nat.one_lt_two s
    have hmul : s * 2 ^ D ≤ 2 ^ (Nat.clog 2 s + D) := by
      rw [pow_add]
      exact Nat.mul_le_mul_right _ hs_le
    have hpos : 1 ≤ 2 ^ (Nat.clog 2 s + D) := Nat.one_le_two_pow
    have hpow : 2 ^ K = 2 ^ (Nat.clog 2 s + D) + 2 ^ (Nat.clog 2 s + D) := by
      dsimp [K]
      rw [pow_succ']
      omega
    omega
  let rects : Fin (2 ^ K) → Rect XA YB := fun idx =>
    if hlt : idx.val < s * 2 ^ D then
      let iu := finProdFinEquiv.symm ⟨idx.val, hlt⟩
      if hu : iu.2.val < 2 ^ (P iu.1).depth then C iu.1 ⟨iu.2.val, hu⟩ else ⟨∅, ∅⟩
    else Rect.univ XA YB
  let labels : Fin (2 ^ K) → Bool := fun idx => !(decide (idx.val < s * 2 ^ D))
  have hlast : ∀ x y,
      (rects ⟨2 ^ K - 1, Nat.sub_lt (Nat.two_pow_pos K) Nat.one_pos⟩).Mem x y := by
    intro x y
    have hnot : ¬(2 ^ K - 1 < s * 2 ^ D) := by omega
    simp [rects, hnot]
  let L : RectangleDL XA YB K := ⟨rects, labels, hlast⟩
  rw [dlcc_eq_dlccPartial]
  apply dlccPartial_le_of_hasRectangleDLOn
  rw [hasRectangleDLOn_iff]
  refine ⟨L, fun x y _ => ?_⟩
  have hfalse_rect : ∀ idx : Fin (2 ^ K), idx.val < s * 2 ^ D →
      (L.rect idx).Mem x y → FS x y = false := by
    intro idx hlt hmem
    simp only [L, rects, hlt, ↓reduceDIte] at hmem
    set iu := finProdFinEquiv.symm ⟨idx.val, hlt⟩
    by_cases hu : iu.2.val < 2 ^ (P iu.1).depth
    · simp only [hu, ↓reduceDIte] at hmem
      have hr0 := hCmono iu.1 ⟨iu.2.val, hu⟩ x y hmem
      rw [Bool.eq_false_iff]
      intro htrue
      have := (hFS_iff x y).1 htrue iu.1
      rw [hr0] at this
      exact Bool.false_ne_true this
    · simp only [hu, ↓reduceDIte, Rect.mem_iff, Set.mem_empty_iff_false, false_and] at hmem
  by_cases hFS : FS x y = true
  · have hfirst_ge : s * 2 ^ D ≤ (L.firstIdx x y).val := by
      by_contra hlt
      push Not at hlt
      have hfalse := hfalse_rect (L.firstIdx x y) hlt (L.mem_firstIdx x y)
      rw [hFS] at hfalse
      exact absurd hfalse (by decide)
    rw [RectangleDL.eval_eq_label_firstIdx]
    change L.label (L.firstIdx x y) = FS x y
    rw [hFS]
    have hnot : ¬((L.firstIdx x y).val < s * 2 ^ D) := by omega
    simp [L, labels, hnot]
  · have hFSf : FS x y = false := Bool.eq_false_iff.mpr hFS
    have hnotall : ¬∀ i : Fin s, rowHasOne i x y = true := mt (hFS_iff x y).2 hFS
    push Not at hnotall
    obtain ⟨i, hi⟩ := hnotall
    have hif : rowHasOne i x y = false := Bool.eq_false_iff.mpr hi
    obtain ⟨u, hu⟩ := hCcov i x y hif
    have huD : u.val < 2 ^ D :=
      lt_of_lt_of_le u.isLt (Nat.pow_le_pow_right Nat.zero_lt_two (hPdepth i))
    let idxVal := finProdFinEquiv (i, ⟨u.val, huD⟩)
    let idx : Fin (2 ^ K) := ⟨idxVal.val, lt_trans idxVal.isLt hKbound⟩
    have hidx_mem : (L.rect idx).Mem x y := by
      simp only [L, rects, idx, idxVal.isLt, ↓reduceDIte, Fin.eta]
      have hiu : finProdFinEquiv.symm idxVal = (i, ⟨u.val, huD⟩) :=
        finProdFinEquiv.symm_apply_apply _
      rw [hiu]
      simp only [u.isLt, ↓reduceDIte, Fin.eta]
      exact hu
    have hfirst_le : L.firstIdx x y ≤ idx := L.firstIdx_le_of_mem hidx_mem
    have hfirst_lt : (L.firstIdx x y).val < s * 2 ^ D :=
      lt_of_le_of_lt hfirst_le idxVal.isLt
    rw [RectangleDL.eval_eq_label_firstIdx]
    change L.label (L.firstIdx x y) = FS x y
    rw [hFSf]
    simp [L, labels, hfirst_lt]

/-- Section 4.2 Upper Bound: there exists `C > 0` such that for all `s ≥ 2` and every product
distribution `μ` on `[m]^n × ({0, 1}^m)^n` (`n = s²`, `m = n⁴`), there is a monochromatic
rectangle `A × B` for `uniqueRowOne s ∘ IND_m^n` with `μ(A × B) ≥ 2 ^ (-C · log₂² s)`. -/
theorem product_method_upper_uniqueRowOne :
    ∃ C : ℝ, 0 < C ∧ ∀ (s : ℕ), 2 ≤ s →
      let n := s * s
      let m := n ^ 4
      let F := liftedFun (m := m) (uniqueRowOne s)
      ∀ μ : ProductDist (Fin n → Fin m) (Fin n → Fin m → Bool),
        ∃ (A : Set (Fin n → Fin m)) (B : Set (Fin n → Fin m → Bool)),
          PaperLib.Communication.IsMonochromaticRectangle F A B ∧
          0 < μ.rectWeight A B ∧
          Real.logb 2 (1 / μ.rectWeight A B) ≤ C * (Real.logb 2 s) ^ 2 := by
  classical
  refine ⟨300, by norm_num, fun s hs => ?_⟩
  intro n m F μ
  have hm_eq : m = s ^ 8 := by dsimp [m, n]; ring
  have hNH_eq : s ^ 3 * m ^ 2 = s ^ 19 := by rw [hm_eq]; ring
  have hsm_eq : s * m = s ^ 9 := by rw [hm_eq]; ring
  have hs1 : 1 ≤ s := by omega
  let k := Nat.clog 2 (s ^ 3 * m ^ 2 + 1)
  have hk_ge2 : 2 ≤ k := by
    have h16 : 4 < s ^ 3 * m ^ 2 + 1 := by
      rw [hNH_eq]
      have : 2 ^ 19 ≤ s ^ 19 := Nat.pow_le_pow_left hs 19
      omega
    by_contra hlt
    have hk1 : k ≤ 1 := by omega
    have hpow : s ^ 3 * m ^ 2 + 1 ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two (s ^ 3 * m ^ 2 + 1)
    have h2 : 2 ^ k ≤ 2 := by
      calc
        2 ^ k ≤ 2 ^ 1 := Nat.pow_le_pow_right Nat.zero_lt_two hk1
        _ = 2 := by norm_num
    omega
  have hk_log : (k : ℝ) ≤ 21 * Real.logb 2 s := by
    have hle : s ^ 3 * m ^ 2 + 1 ≤ s ^ 20 := by
      rw [hNH_eq]
      have h1 : 1 ≤ s ^ 19 := Nat.one_le_pow 19 s hs1
      calc
        s ^ 19 + 1 ≤ s ^ 19 + s ^ 19 := Nat.add_le_add_left h1 _
        _ = 2 * s ^ 19 := by ring
        _ ≤ s * s ^ 19 := Nat.mul_le_mul_right _ hs
        _ = s ^ 20 := by ring
    have h2 : 2 ≤ s ^ 3 * m ^ 2 + 1 := by
      rw [hNH_eq]
      have : 2 ^ 19 ≤ s ^ 19 := Nat.pow_le_pow_left hs 19
      omega
    simpa [show (20 : ℝ) + 1 = 21 by norm_num] using clog_le_mul_logb_of_le_pow hs h2 hle
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (s : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
    exact_mod_cast hs
  let ε : ℝ := (2 : ℝ) ^ (-(2 * (k : ℝ)))
  have hεpos : 0 < ε := by positivity
  by_cases hbig : ∃ idx : Fin s × Fin s × Fin s × Fin m × Fin m,
      ε * ε ≤ μ.rectWeight (heavyRect s m idx).alice (heavyRect s m idx).bob
  · obtain ⟨idx, hidx⟩ := hbig
    have hpos : 0 < μ.rectWeight (heavyRect s m idx).alice (heavyRect s m idx).bob :=
      lt_of_lt_of_le (mul_pos hεpos hεpos) hidx
    refine ⟨(heavyRect s m idx).alice, (heavyRect s m idx).bob,
      heavyRect_isMonochromatic idx, hpos, ?_⟩
    have hεsq : ε * ε = (2 : ℝ) ^ (-(4 * (k : ℝ))) := by
      dsimp only [ε]
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      ring_nf
    rw [hεsq] at hidx
    have hlog_le : Real.logb 2 (1 / μ.rectWeight (heavyRect s m idx).alice
        (heavyRect s m idx).bob) ≤ 4 * (k : ℝ) := by
      rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
      calc
        1 / μ.rectWeight (heavyRect s m idx).alice (heavyRect s m idx).bob
            ≤ 1 / (2 : ℝ) ^ (-(4 * (k : ℝ))) :=
              one_div_le_one_div_of_le (by positivity) hidx
        _ = (2 : ℝ) ^ (4 * (k : ℝ)) := by
              rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_inv]
    nlinarith
  · push Not at hbig
    obtain ⟨SA, SB, hnonheavy, hLA, hRB⟩ := productDist_prune_heavy μ hεpos hbig
    have hNH_pow : s ^ 3 * m ^ 2 ≤ 2 ^ k :=
      le_trans (Nat.le_succ _) (Nat.le_pow_clog Nat.one_lt_two _)
    have hprod_le : ((s ^ 3 * m ^ 2 : ℕ) : ℝ) * ε ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
      have h1 : ((s ^ 3 * m ^ 2 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast hNH_pow
      calc
        ((s ^ 3 * m ^ 2 : ℕ) : ℝ) * ε ≤ (2 : ℝ) ^ (k : ℝ) * (2 : ℝ) ^ (-(2 * (k : ℝ))) :=
          mul_le_mul_of_nonneg_right h1 (le_of_lt hεpos)
        _ = (2 : ℝ) ^ (-(k : ℝ)) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
          ring_nf
    have h2k_le : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 / 4 := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
      have hpow : (4 : ℝ) ≤ (2 : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        have : 4 ≤ 2 ^ k := by
          calc
            4 = 2 ^ 2 := by norm_num
            _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk_ge2
        exact_mod_cast this
      rw [← one_div]
      exact one_div_le_one_div_of_le (by norm_num) hpow
    have _ : (3 / 4 : ℝ) ≤ μ.leftWeight SA := by linarith
    have _ : (3 / 4 : ℝ) ≤ μ.rightWeight SB := by linarith
    have hSA_pos : 0 < μ.leftWeight SA := by linarith
    have hSB_pos : 0 < μ.rightWeight SB := by linarith
    have hS_ge : (1 / 2 : ℝ) ≤ μ.rectWeight SA SB := by
      rw [μ.rectWeight_eq_mul]
      nlinarith
    let μS := condProductDist μ SA SB hSA_pos hSB_pos
    let FS : {x : Fin n → Fin m // x ∈ SA} →
        {y : Fin n → Fin m → Bool // y ∈ SB} → Bool := fun x y => F x.1 y.1
    obtain ⟨A', B', hmono', hpos', hlog'⟩ := lemma10_product_method_logb FS μS
    refine ⟨Subtype.val '' A', Subtype.val '' B', ?_, ?_, ?_⟩
    · rw [PaperLib.Communication.isMonochromaticRectangle_iff_exists] at hmono' ⊢
      obtain ⟨z, hz⟩ := hmono'
      refine ⟨z, fun x hx y hy => ?_⟩
      rcases hx with ⟨x', hx', rfl⟩
      rcases hy with ⟨y', hy', rfl⟩
      exact hz x' hx' y' hy'
    · rw [condProductDist_rectWeight μ SA SB hSA_pos hSB_pos A' B']
      exact mul_pos (by linarith) hpos'
    · have hwt_ge : (1 / 2 : ℝ) * μS.rectWeight A' B' ≤
          μ.rectWeight (Subtype.val '' A') (Subtype.val '' B') := by
        rw [condProductDist_rectWeight μ SA SB hSA_pos hSB_pos A' B']
        exact mul_le_mul_of_nonneg_right hS_ge (μS.rectWeight_nonneg A' B')
      have hdiv_le : 1 / μ.rectWeight (Subtype.val '' A') (Subtype.val '' B') ≤
          2 * (1 / μS.rectWeight A' B') := by
        have hpos_wt : 0 < (1 / 2 : ℝ) * μS.rectWeight A' B' := by positivity
        calc
          1 / μ.rectWeight (Subtype.val '' A') (Subtype.val '' B')
              ≤ 1 / ((1 / 2 : ℝ) * μS.rectWeight A' B') :=
                one_div_le_one_div_of_le hpos_wt hwt_ge
          _ = 2 * (1 / μS.rectWeight A' B') := by ring
      have hlog_step : Real.logb 2 (1 / μ.rectWeight (Subtype.val '' A') (Subtype.val '' B')) ≤
          1 + Real.logb 2 (1 / μS.rectWeight A' B') := by
        calc
          Real.logb 2 (1 / μ.rectWeight (Subtype.val '' A') (Subtype.val '' B'))
              ≤ Real.logb 2 (2 * (1 / μS.rectWeight A' B')) := by
                refine Real.logb_le_logb_of_le one_lt_two ?_ hdiv_le
                have hpos_wt : 0 < μ.rectWeight (Subtype.val '' A') (Subtype.val '' B') := by
                  rw [condProductDist_rectWeight μ SA SB hSA_pos hSB_pos A' B']
                  exact mul_pos (by linarith) hpos'
                positivity
          _ = Real.logb 2 2 + Real.logb 2 (1 / μS.rectWeight A' B') :=
                Real.logb_mul (by norm_num) (by positivity)
          _ = 1 + Real.logb 2 (1 / μS.rectWeight A' B') := by
                rw [Real.logb_self_eq_one one_lt_two]
      have hdl : (dlcc FS : ℝ) ≤
          (Nat.clog 2 s : ℝ) +
            ((Nat.log 2 (s * m) : ℝ) + 1) * ((Nat.clog 2 (s * m) : ℝ) + 3) + 1 := by
        exact_mod_cast dlcc_nonheavy_bound hnonheavy
      have hsm2 : 2 ≤ s * m := by
        rw [hsm_eq]
        calc
          2 ≤ 2 ^ 9 := by norm_num
          _ ≤ s ^ 9 := Nat.pow_le_pow_left hs 9
      have hclog_sm : (Nat.clog 2 (s * m) : ℝ) ≤ 10 * Real.logb 2 s := by
        have hle : s * m ≤ s ^ 9 := by rw [hsm_eq]
        simpa [show (9 : ℝ) + 1 = 10 by norm_num] using
          clog_le_mul_logb_of_le_pow hs hsm2 hle
      have hlog_sm : (Nat.log 2 (s * m) : ℝ) ≤ 10 * Real.logb 2 s := by
        have hle : (Nat.log 2 (s * m) : ℝ) ≤ (Nat.clog 2 (s * m) : ℝ) := by
          exact_mod_cast Nat.log_le_clog 2 (s * m)
        linarith
      have hclog_s : (Nat.clog 2 s : ℝ) ≤ 2 * Real.logb 2 s := by
        simpa [show (1 : ℝ) + 1 = 2 by norm_num] using
          clog_le_mul_logb_of_le_pow hs hs (by simp : s ≤ s ^ 1)
      set L := Real.logb 2 (s : ℝ)
      have hD_le : ((Nat.log 2 (s * m) : ℝ) + 1) * ((Nat.clog 2 (s * m) : ℝ) + 3) ≤
          143 * L ^ 2 := by
        have h1 : (Nat.log 2 (s * m) : ℝ) + 1 ≤ 11 * L := by linarith
        have h2 : (Nat.clog 2 (s * m) : ℝ) + 3 ≤ 13 * L := by linarith
        have _ : 0 ≤ (Nat.log 2 (s * m) : ℝ) + 1 := by positivity
        have h2pos : 0 ≤ (Nat.clog 2 (s * m) : ℝ) + 3 := by positivity
        calc
          ((Nat.log 2 (s * m) : ℝ) + 1) * ((Nat.clog 2 (s * m) : ℝ) + 3)
              ≤ (11 * L) * (13 * L) := mul_le_mul h1 h2 h2pos (by linarith)
          _ = 143 * L ^ 2 := by ring
      have hL_sq : L ≤ L ^ 2 := by nlinarith
      have _ : (1 : ℝ) ≤ L ^ 2 := by nlinarith
      linarith

/-! ### Bitstring Padding and Surjective Decoder Lemmas for Theorem 3 -/

private def rectComap {X Y X' Y' : Type*} (σA : X → X') (σB : Y → Y') (R : Rect X' Y') :
    Rect X Y :=
  ⟨σA ⁻¹' R.alice, σB ⁻¹' R.bob⟩

private def rectUnionComap {X Y X' Y' : Type*} {k : ℕ} (σA : X → X') (σB : Y → Y')
    (U : RectUnion X' Y' k) : RectUnion X Y k :=
  ⟨fun i => rectComap σA σB (U.rects i)⟩

private theorem rectUnionComap_mem_iff {X Y X' Y' : Type*} {k : ℕ} (σA : X → X') (σB : Y → Y')
    (U : RectUnion X' Y' k) (x : X) (y : Y) :
    (rectUnionComap σA σB U).Mem x y ↔ U.Mem (σA x) (σB y) := by
  simp only [RectUnion.mem_iff, rectUnionComap, rectComap, Rect.mem_iff, Set.mem_preimage]

private noncomputable def pnpProtocolComap {X Y X' Y' : Type*} (σA : X → X') (σB : Y → Y') :
    PNPProtocol X' Y' → PNPProtocol X Y
  | .leaf b => .leaf b
  | .node k hk U p₀ p₁ =>
      .node k hk (rectUnionComap σA σB U) (pnpProtocolComap σA σB p₀) (pnpProtocolComap σA σB p₁)

private theorem pnpProtocolComap_eval {X Y X' Y' : Type*} (σA : X → X') (σB : Y → Y')
    (P : PNPProtocol X' Y') (x : X) (y : Y) :
    (pnpProtocolComap σA σB P).eval x y = P.eval (σA x) (σB y) := by
  classical
  induction P with
  | leaf b => simp [pnpProtocolComap]
  | node k hk U p₀ p₁ ih₀ ih₁ =>
    simp only [pnpProtocolComap]
    rw [PNPProtocol.eval_node, PNPProtocol.eval_node]
    simp only [rectUnionComap_mem_iff]
    by_cases h : U.Mem (σA x) (σB y) <;> simp [h, ih₀, ih₁]

private theorem pnpProtocolComap_costOn {X Y X' Y' : Type*} (σA : X → X') (σB : Y → Y')
    (P : PNPProtocol X' Y') (x : X) (y : Y) :
    (pnpProtocolComap σA σB P).costOn x y = P.costOn (σA x) (σB y) := by
  classical
  induction P with
  | leaf b => simp [pnpProtocolComap]
  | node k hk U p₀ p₁ ih₀ ih₁ =>
    simp only [pnpProtocolComap]
    rw [PNPProtocol.costOn_node, PNPProtocol.costOn_node]
    simp only [rectUnionComap_mem_iff]
    by_cases h : U.Mem (σA x) (σB y) <;> simp [h, ih₀, ih₁]

/-- Surjective pullback preserves or increases `P^{NPcc}`: if `πA` and `πB` are surjective, then
`P^{NPcc}(F) ≤ P^{NPcc}((x', y') ↦ F (πA x') (πB y'))`. -/
theorem pnpcc_le_pnpcc_comap {X Y X' Y' : Type*} [Fintype X] [Fintype Y] [Fintype X']
    [Fintype Y'] (F : X → Y → Bool) {πA : X' → X} {πB : Y' → Y}
    (hA : Function.Surjective πA) (hB : Function.Surjective πB) :
    pnpcc F ≤ pnpcc (fun x' y' => F (πA x') (πB y')) := by
  let σA : X → X' := fun x => (hA x).choose
  let σB : Y → Y' := fun y => (hB y).choose
  let Fpad : X' → Y' → Bool := fun x' y' => F (πA x') (πB y')
  obtain ⟨P, hPe, hPc⟩ := hasPNPProtocolOn_pnpcc Fpad
  rw [pnpcc_eq_pnpccPartial]
  apply pnpccPartial_le_of_hasPNPProtocolOn
  refine ⟨pnpProtocolComap σA σB P, fun x y _ => ?_, ?_⟩
  · rw [pnpProtocolComap_eval, hPe (σA x) (σB y) (Set.mem_univ _)]
    simp [Fpad, σA, σB, (hA x).choose_spec, (hB y).choose_spec]
  · rw [PNPProtocol.cost_le_iff]
    intro x y
    rw [pnpProtocolComap_costOn]
    exact le_trans (P.costOn_le_cost (σA x) (σB y)) hPc

/-- Pushforward of a product distribution `μ : ProductDist X' Y'` along `(πA, πB)` to
`ProductDist X Y`. -/
noncomputable def ProductDist.pushforward {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (μ : ProductDist X' Y') (πA : X' → X) (πB : Y' → Y) : ProductDist X Y where
  left x := by classical exact ∑ x' : X', if πA x' = x then μ.left x' else 0
  right y := by classical exact ∑ y' : Y', if πB y' = y then μ.right y' else 0
  left_nonneg x := by
    classical
    exact Finset.sum_nonneg fun x' _ => by split_ifs <;> [exact μ.left_nonneg x'; exact le_rfl]
  right_nonneg y := by
    classical
    exact Finset.sum_nonneg fun y' _ => by split_ifs <;> [exact μ.right_nonneg y'; exact le_rfl]
  left_sum := by
    classical
    rw [Finset.sum_comm]
    have hinner : ∀ x' : X', (∑ x : X, if πA x' = x then μ.left x' else 0) = μ.left x' := by
      intro x'
      simp
    simp_rw [hinner]
    exact μ.left_sum
  right_sum := by
    classical
    rw [Finset.sum_comm]
    have hinner : ∀ y' : Y', (∑ y : Y, if πB y' = y then μ.right y' else 0) = μ.right y' := by
      intro y'
      simp
    simp_rw [hinner]
    exact μ.right_sum

/-- Left marginal weight of a preimage equals the pushforward left marginal weight. -/
theorem ProductDist.leftWeight_preimage_eq_pushforward {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (μ : ProductDist X' Y') (πA : X' → X) (πB : Y' → Y) (A : Set X) :
    μ.leftWeight (πA ⁻¹' A) = (μ.pushforward πA πB).leftWeight A := by
  classical
  rw [μ.leftWeight_eq_sum, (μ.pushforward πA πB).leftWeight_eq_sum]
  dsimp [ProductDist.pushforward]
  have h1 : ∀ x : X, (if x ∈ A then ∑ x' : X', if πA x' = x then μ.left x' else 0 else 0) =
      ∑ x' : X', if x ∈ A ∧ πA x' = x then μ.left x' else 0 := by
    intro x
    by_cases hx : x ∈ A <;> simp [hx]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' _ => ?_
  by_cases hx' : πA x' ∈ A
  · have hmem : (x' ∈ πA ⁻¹' A) := hx'
    simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (πA x')]
    · simp [hx']
    · intro x _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_univ (πA x')) hnot
  · have hnot : x' ∉ πA ⁻¹' A := hx'
    simp only [hnot, ↓reduceIte]
    refine (Finset.sum_eq_zero fun x _ => ?_).symm
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hx'
    · rfl

/-- Right marginal weight of a preimage equals the pushforward right marginal weight. -/
theorem ProductDist.rightWeight_preimage_eq_pushforward {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (μ : ProductDist X' Y') (πA : X' → X) (πB : Y' → Y) (B : Set Y) :
    μ.rightWeight (πB ⁻¹' B) = (μ.pushforward πA πB).rightWeight B := by
  classical
  rw [μ.rightWeight_eq_sum, (μ.pushforward πA πB).rightWeight_eq_sum]
  dsimp [ProductDist.pushforward]
  have h1 : ∀ y : Y, (if y ∈ B then ∑ y' : Y', if πB y' = y then μ.right y' else 0 else 0) =
      ∑ y' : Y', if y ∈ B ∧ πB y' = y then μ.right y' else 0 := by
    intro y
    by_cases hy : y ∈ B <;> simp [hy]
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' _ => ?_
  by_cases hy' : πB y' ∈ B
  · have hmem : (y' ∈ πB ⁻¹' B) := hy'
    simp only [hmem, ↓reduceIte]
    rw [Finset.sum_eq_single (πB y')]
    · simp [hy']
    · intro y _ hne
      simp [hne.symm]
    · intro hnot
      exact absurd (Finset.mem_univ (πB y')) hnot
  · have hnot : y' ∉ πB ⁻¹' B := hy'
    simp only [hnot, ↓reduceIte]
    refine (Finset.sum_eq_zero fun y _ => ?_).symm
    split_ifs with h
    · exact absurd (h.2 ▸ h.1) hy'
    · rfl

/-- Rectangle weight is preserved under preimage / pushforward of a product distribution. -/
theorem ProductDist.rectWeight_preimage_eq_pushforward {X Y X' Y' : Type*}
    [Fintype X] [Fintype Y] [Fintype X'] [Fintype Y']
    (μ : ProductDist X' Y') (πA : X' → X) (πB : Y' → Y) (A : Set X) (B : Set Y) :
    μ.rectWeight (πA ⁻¹' A) (πB ⁻¹' B) = (μ.pushforward πA πB).rectWeight A B := by
  rw [ProductDist.rectWeight_eq_mul, ProductDist.rectWeight_eq_mul,
    μ.leftWeight_preimage_eq_pushforward πA πB A,
    μ.rightWeight_preimage_eq_pushforward πA πB B]

/-- Monochromaticity of rectangles is preserved under preimage along input decoders. -/
theorem isMonochromaticRectangle_preimage {X Y X' Y' Z : Type*} {F : X → Y → Z}
    {A : Set X} {B : Set Y} (h : PaperLib.Communication.IsMonochromaticRectangle F A B)
    (πA : X' → X) (πB : Y' → Y) :
    PaperLib.Communication.IsMonochromaticRectangle (fun x' y' => F (πA x') (πB y'))
      (πA ⁻¹' A) (πB ⁻¹' B) :=
  h.preimage πA πB

/-- Explicit surjective bitstring decoders from `{0, 1}^N` onto `[m]^n` and `({0, 1}^m)^n`
whenever `1 ≤ m` and `n * m ≤ N`. -/
theorem exists_bitstring_decoders {n m N : ℕ} (hm : 1 ≤ m) (hN : n * m ≤ N) :
    ∃ (πA : (Fin N → Bool) → (Fin n → Fin m))
      (πB : (Fin N → Bool) → (Fin n → Fin m → Bool)),
      Function.Surjective πA ∧ Function.Surjective πB := by
  have hclog_le : Nat.clog 2 m ≤ m :=
    (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 (le_of_lt m.lt_two_pow_self)
  have hidx_lt : ∀ (i : Fin n) (j : Fin m), i.val * m + j.val < N := by
    intro i j
    have h1 : i.val * m + j.val < (i.val + 1) * m := by
      rw [Nat.succ_mul]
      exact Nat.add_lt_add_left j.isLt _
    have h2 : (i.val + 1) * m ≤ n * m := Nat.mul_le_mul_right m i.isLt
    omega
  let c := Nat.clog 2 m
  let πA : (Fin N → Bool) → (Fin n → Fin m) := fun a i =>
    let bits : Cslib.BitString c := fun k =>
      a ⟨i.val * m + k.val, hidx_lt i ⟨k.val, lt_of_lt_of_le k.isLt hclog_le⟩⟩
    ⟨min (Cslib.BitString.equivFin c bits).val (m - 1), by omega⟩
  let πB : (Fin N → Bool) → (Fin n → Fin m → Bool) := fun b i j =>
    b ⟨i.val * m + j.val, hidx_lt i j⟩
  refine ⟨πA, πB, ?_, ?_⟩
  · intro x
    let a : Fin N → Bool := fun k =>
      if hk : k.val < n * m then
        if hmod : k.val % m < c then
          Cslib.BitString.indexBits
            (x ⟨k.val / m, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hk)⟩)
            ⟨k.val % m, hmod⟩
        else false
      else false
    refine ⟨a, funext fun i => ?_⟩
    have hbits : (fun k : Fin c =>
        a ⟨i.val * m + k.val, hidx_lt i ⟨k.val, lt_of_lt_of_le k.isLt hclog_le⟩⟩) =
        Cslib.BitString.indexBits (x i) := by
      funext k
      have hk_lt : i.val * m + k.val < n * m := by
        have h1 : i.val * m + k.val < (i.val + 1) * m := by
          rw [Nat.succ_mul]
          exact Nat.add_lt_add_left (lt_of_lt_of_le k.isLt hclog_le) _
        exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m i.isLt)
      have hdiv : (i.val * m + k.val) / m = i.val := by
        rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt (lt_of_lt_of_le k.isLt hclog_le),
          add_zero]
      have hmod : (i.val * m + k.val) % m = k.val := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (lt_of_lt_of_le k.isLt hclog_le)]
      have hfin : (⟨(i.val * m + k.val) / m,
          Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hk_lt)⟩ : Fin n) = i :=
        Fin.ext hdiv
      simp only [a, hk_lt, ↓reduceDIte, hmod, k.isLt, hfin, Fin.eta]
    apply Fin.ext
    dsimp [πA]
    rw [hbits]
    have hval : (Cslib.BitString.equivFin c (Cslib.BitString.indexBits (x i))).val = (x i).val := by
      simp [c, Cslib.BitString.indexBits]
    rw [hval]
    exact min_eq_left (Nat.le_sub_one_of_lt (x i).isLt)
  · intro y
    let b : Fin N → Bool := fun k =>
      if hk : k.val < n * m then
        y ⟨k.val / m, Nat.div_lt_of_lt_mul (by simpa [mul_comm] using hk)⟩
          ⟨k.val % m, Nat.mod_lt _ hm⟩
      else false
    refine ⟨b, funext fun i => funext fun j => ?_⟩
    have hk_lt : i.val * m + j.val < n * m := by
      have h1 : i.val * m + j.val < (i.val + 1) * m := by
        rw [Nat.succ_mul]
        exact Nat.add_lt_add_left j.isLt _
      exact lt_of_lt_of_le h1 (Nat.mul_le_mul_right m i.isLt)
    have hdiv : (i.val * m + j.val) / m = i.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hm, Nat.div_eq_of_lt j.isLt, add_zero]
    have hmod : (i.val * m + j.val) % m = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
    simp only [πB, b, hk_lt, ↓reduceDIte]
    congr 1
    · exact Fin.ext hdiv
    · exact Fin.ext hmod

end Papers.lipics_ccc_2017_12
