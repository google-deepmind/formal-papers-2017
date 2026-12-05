module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Shared Partition-Enumeration and Rectangular Color-Matching Engine

This module provides two reusable FPT building blocks shared by the vertex-cover (Theorem 2) and
clique-modulator (Theorem 3) algorithms of Misra–Reddy (`arXiv:1708.03853`):

1. **Base-`d` partition codes** (`partOf`, `exists_code_partOf`, `computableInPolyTime_partOf`):
   enumerating all color partitions of a modulator `X` of size `d` via integers `code < d ^ d`.
2. **Rectangular color-assignment matching** (`maxMatchingRect`, `optPartColors_upper`,
   `optPartColors_attain`, `computableInPolyTime_maxMatchingRect`): given `numFixed` already-fixed
   parts, `freeCount` unforced parts, and `availCount` available precolors in a palette of size `ℓ`
   (which may be exponentially large in binary), computes in polynomial time the exact maximum
   weight of an injective assignment of the `freeCount` free parts into the `ℓ - numFixed`
   remaining palette colors via `maxWeightMatchingFlat` on a matrix of dimension
   `availCount + min freeCount (ℓ - numFixed - availCount)`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### Base-`d` partition decoding -/

section PartitionCodes

/-- The `i`-th base-`d` digit of `code`, used to represent a partition of a `d`-element set. -/
def partOf (d code i : ℕ) : ℕ :=
  (code / d ^ i) % d

theorem partOf_lt {d : ℕ} (hd : 0 < d) (code i : ℕ) : partOf d code i < d :=
  Nat.mod_lt _ hd

/-- Every function `f : ℕ → ℕ` mapping `{0, ..., d - 1}` into `{0, ..., d - 1}` is represented by
some base-`d` code `< d ^ d`. -/
theorem exists_code_partOf {d : ℕ} (hd : 0 < d) (f : ℕ → ℕ) (hf : ∀ i < d, f i < d) :
    ∃ code < d ^ d, ∀ i < d, partOf d code i = f i := by
  suffices h : ∀ k ≤ d, ∃ code < d ^ k, ∀ i < k, partOf d code i = f i from h d le_rfl
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨0, by simp, fun i hi => by omega⟩
  | succ k ih =>
    intro hk
    obtain ⟨c₀, hc₀, hpart⟩ := ih (Nat.le_of_succ_le hk)
    let code := c₀ + f k * d ^ k
    have hfk : f k < d := hf k hk
    have hpow_pos : 0 < d ^ k := Nat.pow_pos hd
    have hlt : code < d ^ (k + 1) := by
      rw [Nat.pow_succ']
      have h1 : (f k + 1) * d ^ k ≤ d * d ^ k := Nat.mul_le_mul_right _ hfk
      rw [Nat.succ_mul] at h1
      dsimp only [code]
      omega
    refine ⟨code, hlt, fun i hi => ?_⟩
    unfold partOf
    by_cases hik : i < k
    · have hksub : d ^ k = d ^ (k - i) * d ^ i := by
        rw [← Nat.pow_add, Nat.sub_add_cancel hik.le]
      have hpow_i : 0 < d ^ i := Nat.pow_pos hd
      have hdiv : code / d ^ i = c₀ / d ^ i + f k * d ^ (k - i) := by
        dsimp only [code]
        rw [hksub, ← mul_assoc, Nat.add_mul_div_right _ _ hpow_i]
      have hdvd : d ∣ f k * d ^ (k - i) := by
        have hpos : 0 < k - i := by omega
        obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
        rw [hm, Nat.pow_succ]
        exact dvd_mul_of_dvd_right (dvd_mul_left d _) _
      rw [hdiv, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, add_zero, Nat.mod_mod]
      exact hpart i hik
    · have hieq : i = k := by omega
      rw [hieq]
      have hdiv : code / d ^ k = f k := by
        dsimp only [code]
        rw [Nat.add_mul_div_right _ _ hpow_pos, Nat.div_eq_of_lt hc₀, zero_add]
      rw [hdiv, Nat.mod_eq_of_lt hfk]

/-- Every coloring `c` of a list `X` of length `d > 0` induces a base-`d` code `< d ^ d` whose
equality relation matches `c` on `X`. -/
theorem exists_code_for_coloring {α : Type*} {X : List ℕ} (hd : 0 < X.length)
    (c : ℕ → α) :
    ∃ code < X.length ^ X.length,
      ∀ i < X.length, ∀ j < X.length,
        partOf X.length code i = partOf X.length code j ↔ c (X.getD i 0) = c (X.getD j 0) := by
  classical
  let d := X.length
  let f : ℕ → ℕ := fun i =>
    ((List.range d).filter fun j => decide (c (X.getD j 0) = c (X.getD i 0))).headD 0
  have hf_lt : ∀ i < d, f i < d := by
    intro i hi
    have hmem : i ∈ (List.range d).filter fun j => decide (c (X.getD j 0) = c (X.getD i 0)) :=
      List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true rfl⟩
    dsimp only [f]
    cases h : (List.range d).filter (fun j => decide (c (X.getD j 0) = c (X.getD i 0))) with
    | nil => rw [h] at hmem; cases hmem
    | cons a t =>
      have ha : a ∈ (List.range d).filter fun j => decide (c (X.getD j 0) = c (X.getD i 0)) := by
        rw [h]; exact List.mem_cons_self
      rw [List.headD_cons]
      exact List.mem_range.mp (List.mem_filter.mp ha).1
  have hf_iff : ∀ i < d, ∀ j < d, f i = f j ↔ c (X.getD i 0) = c (X.getD j 0) := by
    intro i hi j hj
    constructor
    · intro hfeq
      have hmem_i : i ∈ (List.range d).filter fun r =>
          decide (c (X.getD r 0) = c (X.getD i 0)) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hi, decide_eq_true rfl⟩
      have hmem_j : j ∈ (List.range d).filter fun r =>
          decide (c (X.getD r 0) = c (X.getD j 0)) :=
        List.mem_filter.mpr ⟨List.mem_range.mpr hj, decide_eq_true rfl⟩
      have hci : c (X.getD (f i) 0) = c (X.getD i 0) := by
        dsimp only [f]
        cases h : (List.range d).filter (fun r => decide (c (X.getD r 0) = c (X.getD i 0))) with
        | nil => rw [h] at hmem_i; cases hmem_i
        | cons a t =>
          have ha : a ∈ (List.range d).filter fun r =>
              decide (c (X.getD r 0) = c (X.getD i 0)) := by rw [h]; exact List.mem_cons_self
          simpa using of_decide_eq_true (List.mem_filter.mp ha).2
      have hcj : c (X.getD (f j) 0) = c (X.getD j 0) := by
        dsimp only [f]
        cases h : (List.range d).filter (fun r => decide (c (X.getD r 0) = c (X.getD j 0))) with
        | nil => rw [h] at hmem_j; cases hmem_j
        | cons a t =>
          have ha : a ∈ (List.range d).filter fun r =>
              decide (c (X.getD r 0) = c (X.getD j 0)) := by rw [h]; exact List.mem_cons_self
          simpa using of_decide_eq_true (List.mem_filter.mp ha).2
      rw [← hci, hfeq, hcj]
    · intro hceq
      dsimp only [f]
      congr 1
      refine List.filter_congr fun r _ => by rw [hceq]
  obtain ⟨code, hcode, hpart⟩ := exists_code_partOf hd f hf_lt
  refine ⟨code, hcode, fun i hi j hj => ?_⟩
  rw [hpart i hi, hpart j hj]
  exact hf_iff i hi j hj

/-- `partOf d code i` is computable in polynomial time with `d` and `i` in unary and `code` in
binary. -/
theorem computableInPolyTime_partOf :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => partOf p.1.1 p.1.2 p.2)
      (encPair (encPair encUnary encNat) encUnary) encNat := by
  unfold partOf
  let encP := encPair (encPair encUnary encNat) encUnary
  have hdU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hdB : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1) encP encNat :=
    ComputableInPolyTime.unary_to_binary.comp hdU
  have hcode : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2) encP encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hiU : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2) encP encUnary :=
    ComputableInPolyTime.snd _ _
  have hpow : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1 ^ p.2) encP encNat :=
    ComputableInPolyTime.binary_pow' hdB hiU
  have hdiv : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2 / p.1.1 ^ p.2) encP encNat :=
    ComputableInPolyTime.binary_div' hcode hpow
  exact ComputableInPolyTime.binary_mod' hdiv hdB

end PartitionCodes

/-! ### Rectangular color-assignment matching engine -/

section RectangularMatching

/-- Maximum weight of an injective assignment from `freeCount` free parts into `ℓ - numFixed`
available palette colors, given an explicit weight table `rectWeights` (flattened row-major of
size `freeCount × availCount`) for the `availCount` active colors and zero weight on all
remaining `ℓ - numFixed - availCount` inactive colors. -/
def maxMatchingRect (ℓ numFixed freeCount availCount M : ℕ) (rectWeights : List ℕ) : ℕ :=
  let rem := ℓ - numFixed - availCount
  let N := availCount + min freeCount rem
  let flat := (List.range (N * N)).map fun idx =>
    let r := idx / N
    let j := idx % N
    if decide (r < freeCount) && decide (j < availCount) then
      rectWeights.getD (r * availCount + j) 0
    else 0
  maxWeightMatchingFlat N M flat

private theorem list_getD_eq_getElem' {α : Type*} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d = l[i] := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  rfl

/-- **Upper bound (`optPartColors_upper`)**: for any injective assignment `φ : ℕ → Fin ℓ` on
`Fixed ++ Free` that matches `forced` on `Fixed`, the total weight of `Free` on colors in `avail`
is at most `maxMatchingRect ℓ Fixed.length Free.length avail.length M rectWeights`. -/
theorem optPartColors_upper {ℓ M : ℕ} {Fixed Free avail : List ℕ}
    {forced : ℕ → Option ℕ} {W : ℕ → ℕ → ℕ} {rectWeights : List ℕ}
    (hFix_nodup : Fixed.Nodup) (hFree_nodup : Free.Nodup) (hAvail_nodup : avail.Nodup)
    (hdisj_FF : ∀ p ∈ Fixed, p ∉ Free)
    (hFix_forced : ∀ p ∈ Fixed, ∃ col < ℓ, forced p = some col)
    (hAvail_lt : ∀ c ∈ avail, c < ℓ)
    (hAvail_disj : ∀ p ∈ Fixed, ∀ col, forced p = some col → col ∉ avail)
    (hW_le : ∀ r < Free.length, ∀ j < avail.length,
      W (Free.getD r 0) (avail.getD j 0) ≤ M)
    (hrect : ∀ r < Free.length, ∀ j < avail.length,
      rectWeights.getD (r * avail.length + j) 0 = W (Free.getD r 0) (avail.getD j 0))
    {φ : ℕ → Fin ℓ}
    (hφ_inj : ∀ p₁ ∈ Fixed ++ Free, ∀ p₂ ∈ Fixed ++ Free, φ p₁ = φ p₂ → p₁ = p₂)
    (hφ_fix : ∀ p ∈ Fixed, ∀ col, forced p = some col → (φ p).1 = col) :
    (∑ p ∈ Free.toFinset, if (φ p).1 ∈ avail then W p (φ p).1 else 0) ≤
      maxMatchingRect ℓ Fixed.length Free.length avail.length M rectWeights := by
  classical
  set a := avail.length
  set m := Free.length
  set f := Fixed.length
  set rem := ℓ - f - a
  set N := a + min m rem
  let flat := (List.range (N * N)).map fun idx =>
    let r := idx / N
    let j := idx % N
    if decide (r < m) && decide (j < a) then rectWeights.getD (r * a + j) 0 else 0
  have hflat_at : ∀ r < N, ∀ j < N,
      flat.getD (r * N + j) 0 =
        if r < m ∧ j < a then rectWeights.getD (r * a + j) 0 else 0 := by
    intro r hr j hj
    have hNpos : 0 < N := by omega
    have hidx : r * N + j < N * N := by
      have hmul : (r + 1) * N ≤ N * N := Nat.mul_le_mul_right N hr
      rw [Nat.succ_mul] at hmul
      omega
    have hlen : flat.length = N * N := by simp [flat]
    rw [list_getD_eq_getElem' _ _ _ (hlen ▸ hidx)]
    simp only [flat, List.getElem_map, List.getElem_range]
    have hdiv : (r * N + j) / N = r := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt hj, zero_add]
    have hmod : (r * N + j) % N = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
    by_cases hrm : r < m <;> by_cases hja : j < a <;> simp [hrm, hja]
  have hle_M : ∀ u v : Fin N, flat.getD (u.1 * N + v.1) 0 ≤ M := by
    intro u v
    rw [hflat_at u.1 u.2 v.1 v.2]
    split_ifs with h
    · rw [hrect u.1 h.1 v.1 h.2]; exact hW_le u.1 h.1 v.1 h.2
    · exact Nat.zero_le M
  -- Count colors in `Fin ℓ` used by Fixed and outside `avail`.
  let fixedCols : Finset ℕ := Fixed.toFinset.image fun p => (φ p).1
  have hfixed_card : fixedCols.card = f := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hFix_nodup]
    intro p₁ hp₁ p₂ hp₂ heq
    exact hφ_inj p₁ (List.mem_append_left _ (List.mem_toFinset.mp hp₁))
      p₂ (List.mem_append_left _ (List.mem_toFinset.mp hp₂)) (Fin.ext heq)
  have hfixed_sub : fixedCols ⊆ Finset.range ℓ := by
    intro c hc
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_range.mpr (φ p).2
  have havail_sub : avail.toFinset ⊆ Finset.range ℓ := fun c hc =>
    Finset.mem_range.mpr (hAvail_lt c (List.mem_toFinset.mp hc))
  have hdisj_FA : Disjoint fixedCols avail.toFinset := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc1
    have hpF : p ∈ Fixed := List.mem_toFinset.mp hp
    obtain ⟨col, _, hpc⟩ := hFix_forced p hpF
    have heq := hφ_fix p hpF col hpc
    exact hAvail_disj p hpF col hpc (heq ▸ List.mem_toFinset.mp hc2)
  have hfa_le : f + a ≤ ℓ := by
    have hcard : (fixedCols ∪ avail.toFinset).card = f + a := by
      rw [Finset.card_union_of_disjoint hdisj_FA, hfixed_card,
        List.toFinset_card_of_nodup hAvail_nodup]
    have hsub : fixedCols ∪ avail.toFinset ⊆ Finset.range ℓ :=
      Finset.union_subset hfixed_sub havail_sub
    have hle := Finset.card_le_card hsub
    rw [hcard, Finset.card_range] at hle
    exact hle
  -- Indices `r : Fin m` whose `φ (Free[r])` falls outside `avail` map injectively into
  -- `(Finset.range ℓ) \ (fixedCols ∪ avail.toFinset)` of size `rem`, hence there are `≤ min m rem`.
  let outsideIdx : Finset (Fin m) := Finset.univ.filter fun r => (φ (Free.getD r.1 0)).1 ∉ avail
  have houtside_le_rem : outsideIdx.card ≤ rem := by
    let restCols : Finset ℕ := (Finset.range ℓ) \ (fixedCols ∪ avail.toFinset)
    have hrest_card : restCols.card = rem := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hfixed_sub havail_sub),
        Finset.card_range, Finset.card_union_of_disjoint hdisj_FA, hfixed_card,
        List.toFinset_card_of_nodup hAvail_nodup]
      omega
    rw [← hrest_card]
    refine Finset.card_le_card_of_injOn (fun r : Fin m => (φ (Free.getD r.1 0)).1) ?_ ?_
    · intro r hr
      have hr' := Finset.mem_filter.mp hr
      have hmemFree : Free.getD r.1 0 ∈ Free := by
        rw [list_getD_eq_getElem' _ _ _ r.2]; exact List.getElem_mem r.2
      dsimp only
      rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_range, Finset.mem_union]
      refine ⟨(φ _).2, ?_⟩
      rintro (hfix | hav)
      · obtain ⟨p, hp, heq⟩ := Finset.mem_image.mp hfix
        have hpF : p ∈ Fixed := List.mem_toFinset.mp hp
        have hpeq := hφ_inj p (List.mem_append_left _ hpF)
          (Free.getD r.1 0) (List.mem_append_right _ hmemFree) (Fin.ext heq)
        exact hdisj_FF p hpF (hpeq ▸ hmemFree)
      · exact hr'.2 (List.mem_toFinset.mp hav)
    · intro r₁ _ r₂ _ heq
      have h1 : Free.getD r₁.1 0 ∈ Free := by
        rw [list_getD_eq_getElem' _ _ _ r₁.2]; exact List.getElem_mem r₁.2
      have h2 : Free.getD r₂.1 0 ∈ Free := by
        rw [list_getD_eq_getElem' _ _ _ r₂.2]; exact List.getElem_mem r₂.2
      have hval := hφ_inj _ (List.mem_append_right _ h1) _ (List.mem_append_right _ h2)
        (Fin.ext heq)
      rw [list_getD_eq_getElem' _ _ _ r₁.2, list_getD_eq_getElem' _ _ _ r₂.2] at hval
      exact Fin.ext ((List.Nodup.getElem_inj_iff hFree_nodup).mp hval)
  have houtside_le_min : outsideIdx.card ≤ min m rem :=
    le_min ((Finset.card_le_univ _).trans (by simp)) houtside_le_rem
  have hm_le_N : m ≤ N := by
    have hsplit : m = (Finset.univ.filter fun r : Fin m => (φ (Free.getD r.1 0)).1 ∈ avail).card +
        outsideIdx.card := by
      rw [← Finset.card_union_of_disjoint]
      · have huniv : (Finset.univ.filter fun r : Fin m => (φ (Free.getD r.1 0)).1 ∈ avail) ∪
            outsideIdx = Finset.univ := by
          ext r; simp [outsideIdx, em]
        rw [huniv]; simp
      · rw [Finset.disjoint_left]
        intro r h1 h2
        exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
    have hin_le_a : (Finset.univ.filter fun r : Fin m =>
        (φ (Free.getD r.1 0)).1 ∈ avail).card ≤ a := by
      change _ ≤ avail.length
      rw [← List.toFinset_card_of_nodup hAvail_nodup]
      refine Finset.card_le_card_of_injOn (fun r : Fin m => (φ (Free.getD r.1 0)).1) ?_ ?_
      · intro r hr; exact List.mem_toFinset.mpr (Finset.mem_filter.mp hr).2
      · intro r₁ _ r₂ _ heq
        have h1 : Free.getD r₁.1 0 ∈ Free := by
          rw [list_getD_eq_getElem' _ _ _ r₁.2]; exact List.getElem_mem r₁.2
        have h2 : Free.getD r₂.1 0 ∈ Free := by
          rw [list_getD_eq_getElem' _ _ _ r₂.2]; exact List.getElem_mem r₂.2
        have hval := hφ_inj _ (List.mem_append_right _ h1) _ (List.mem_append_right _ h2)
          (Fin.ext heq)
        rw [list_getD_eq_getElem' _ _ _ r₁.2, list_getD_eq_getElem' _ _ _ r₂.2] at hval
        exact Fin.ext ((List.Nodup.getElem_inj_iff hFree_nodup).mp hval)
    omega
  -- Construct an injection `emb : Fin m ↪ Fin N`.
  let eOut : outsideIdx ≃ Fin outsideIdx.card := Fintype.equivFinOfCardEq (Fintype.card_coe _)
  let embFun : Fin m → Fin N := fun r =>
    if h : (φ (Free.getD r.1 0)).1 ∈ avail then
      ⟨avail.idxOf (φ (Free.getD r.1 0)).1,
        lt_of_lt_of_le (List.idxOf_lt_length_of_mem h) (Nat.le_add_right a _)⟩
    else
      ⟨a + (eOut ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩).1,
        by
          have hlt := (eOut ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ r, h⟩⟩).2
          omega⟩
  have hemb_inj : Function.Injective embFun := by
    intro r₁ r₂ heq
    by_cases h1 : (φ (Free.getD r₁.1 0)).1 ∈ avail <;>
      by_cases h2 : (φ (Free.getD r₂.1 0)).1 ∈ avail
    · simp only [embFun, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have hcol : (φ (Free.getD r₁.1 0)).1 = (φ (Free.getD r₂.1 0)).1 := by
        have hlt1 := List.idxOf_lt_length_of_mem h1
        have hlt2 := List.idxOf_lt_length_of_mem h2
        have hg1 := List.getElem_idxOf hlt1
        have hg2 := List.getElem_idxOf hlt2
        rw [← hg1, ← hg2]
        congr 1
      have hm1 : Free.getD r₁.1 0 ∈ Free := by
        rw [list_getD_eq_getElem' _ _ _ r₁.2]; exact List.getElem_mem r₁.2
      have hm2 : Free.getD r₂.1 0 ∈ Free := by
        rw [list_getD_eq_getElem' _ _ _ r₂.2]; exact List.getElem_mem r₂.2
      have hpeq := hφ_inj _ (List.mem_append_right _ hm1) _ (List.mem_append_right _ hm2)
        (Fin.ext hcol)
      rw [list_getD_eq_getElem' _ _ _ r₁.2, list_getD_eq_getElem' _ _ _ r₂.2] at hpeq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hFree_nodup).mp hpeq)
    · simp only [embFun, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have hlt1 := List.idxOf_lt_length_of_mem h1
      omega
    · simp only [embFun, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have hlt2 := List.idxOf_lt_length_of_mem h2
      omega
    · simp only [embFun, h1, h2, ↓reduceDIte, Fin.mk.injEq, add_right_inj] at heq
      have hsub := eOut.injective (Fin.ext heq)
      exact congrArg Subtype.val hsub
  let emb : Fin m ↪ Fin N := ⟨embFun, hemb_inj⟩
  have hsum_eq : (∑ p ∈ Free.toFinset, if (φ p).1 ∈ avail then W p (φ p).1 else 0) =
      ∑ r : Fin m, flat.getD (r.1 * N + (emb r).1) 0 := by
    symm
    refine Finset.sum_bij (fun r _ => Free.getD r.1 0) ?_ ?_ ?_ ?_
    · intro r _
      rw [List.mem_toFinset, list_getD_eq_getElem' _ _ _ r.2]
      exact List.getElem_mem r.2
    · intro r₁ _ r₂ _ heq
      rw [list_getD_eq_getElem' _ _ _ r₁.2, list_getD_eq_getElem' _ _ _ r₂.2] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hFree_nodup).mp heq)
    · intro p hp
      obtain ⟨r, hr, hp_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      exact ⟨⟨r, hr⟩, Finset.mem_univ _, by rw [list_getD_eq_getElem' _ _ _ hr, hp_eq]⟩
    · intro r _
      rw [hflat_at r.1 (lt_of_lt_of_le r.2 hm_le_N) (emb r).1 (emb r).2]
      by_cases hmem : (φ (Free.getD r.1 0)).1 ∈ avail
      · have hidx : avail.idxOf (φ (Free.getD r.1 0)).1 < a := List.idxOf_lt_length_of_mem hmem
        have hemb_val : (emb r).1 = avail.idxOf (φ (Free.getD r.1 0)).1 := by
          change (embFun r).1 = _
          simp only [embFun, hmem, ↓reduceDIte]
        rw [hemb_val]
        simp only [r.2, hidx, and_self, ↓reduceIte, hmem]
        rw [hrect r.1 r.2 _ hidx, list_getD_eq_getElem' _ _ _ hidx, List.getElem_idxOf hidx]
      · have hemb_ge : ¬ (emb r).1 < a := by
          change ¬ (embFun r).1 < a
          simp only [embFun, hmem, ↓reduceDIte]
          omega
        simp only [r.2, hemb_ge, and_false, ↓reduceIte, hmem]
  rw [hsum_eq]
  exact sum_emb_le_maxWeightMatchingFlat hm_le_N hle_M emb

/-- **Attainment (`optPartColors_attain`)**: under the same validity conditions, there exists an
assignment `φ : ℕ → Fin ℓ` that is injective on `Fixed ++ Free`, matches `forced` on `Fixed`, and
achieves total weight equal to `maxMatchingRect`. -/
theorem optPartColors_attain {ℓ M : ℕ} {Fixed Free avail : List ℕ}
    {forced : ℕ → Option ℕ} {W : ℕ → ℕ → ℕ} {rectWeights : List ℕ}
    (hℓpos : 0 < ℓ)
    (hFix_nodup : Fixed.Nodup) (hFree_nodup : Free.Nodup) (hAvail_nodup : avail.Nodup)
    (hdisj_FF : ∀ p ∈ Fixed, p ∉ Free)
    (hlen_le : Fixed.length + Free.length ≤ ℓ)
    (hFix_forced : ∀ p ∈ Fixed, ∃ col < ℓ, forced p = some col)
    (hFix_inj : ∀ p₁ ∈ Fixed, ∀ p₂ ∈ Fixed, ∀ col,
      forced p₁ = some col → forced p₂ = some col → p₁ = p₂)
    (hAvail_lt : ∀ c ∈ avail, c < ℓ)
    (hAvail_disj : ∀ p ∈ Fixed, ∀ col, forced p = some col → col ∉ avail)
    (hW_le : ∀ r < Free.length, ∀ j < avail.length,
      W (Free.getD r 0) (avail.getD j 0) ≤ M)
    (hrect : ∀ r < Free.length, ∀ j < avail.length,
      rectWeights.getD (r * avail.length + j) 0 = W (Free.getD r 0) (avail.getD j 0)) :
    ∃ φ : ℕ → Fin ℓ,
      (∀ p₁ ∈ Fixed ++ Free, ∀ p₂ ∈ Fixed ++ Free, φ p₁ = φ p₂ → p₁ = p₂) ∧
      (∀ p ∈ Fixed, ∀ col, forced p = some col → (φ p).1 = col) ∧
      (∑ p ∈ Free.toFinset, if (φ p).1 ∈ avail then W p (φ p).1 else 0) =
        maxMatchingRect ℓ Fixed.length Free.length avail.length M rectWeights := by
  classical
  set a := avail.length
  set m := Free.length
  set f := Fixed.length
  set rem := ℓ - f - a
  set N := a + min m rem
  let flat := (List.range (N * N)).map fun idx =>
    let r := idx / N
    let j := idx % N
    if decide (r < m) && decide (j < a) then rectWeights.getD (r * a + j) 0 else 0
  have hflat_at : ∀ r < N, ∀ j < N,
      flat.getD (r * N + j) 0 =
        if r < m ∧ j < a then rectWeights.getD (r * a + j) 0 else 0 := by
    intro r hr j hj
    have hNpos : 0 < N := by omega
    have hidx : r * N + j < N * N := by
      have hmul : (r + 1) * N ≤ N * N := Nat.mul_le_mul_right N hr
      rw [Nat.succ_mul] at hmul
      omega
    have hlen : flat.length = N * N := by simp [flat]
    rw [list_getD_eq_getElem' _ _ _ (hlen ▸ hidx)]
    simp only [flat, List.getElem_map, List.getElem_range]
    have hdiv : (r * N + j) / N = r := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hNpos, Nat.div_eq_of_lt hj, zero_add]
    have hmod : (r * N + j) % N = j := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [hdiv, hmod]
    by_cases hrm : r < m <;> by_cases hja : j < a <;> simp [hrm, hja]
  have hle_M : ∀ u v : Fin N, flat.getD (u.1 * N + v.1) 0 ≤ M := by
    intro u v
    rw [hflat_at u.1 u.2 v.1 v.2]
    split_ifs with h
    · rw [hrect u.1 h.1 v.1 h.2]; exact hW_le u.1 h.1 v.1 h.2
    · exact Nat.zero_le M
  have hzero : ∀ u v : Fin N, m ≤ u.1 → flat.getD (u.1 * N + v.1) 0 = 0 := by
    intro u v hmu
    rw [hflat_at u.1 u.2 v.1 v.2]
    have : ¬ u.1 < m := by omega
    simp [this]
  have hm_le_N : m ≤ N := by
    by_cases hmr : m ≤ rem
    · simp only [N, Nat.min_eq_left hmr]; omega
    · simp only [N, Nat.min_eq_right (Nat.le_of_not_le hmr)]
      omega
  obtain ⟨emb, hemb⟩ := exists_emb_sum_eq_maxWeightMatchingFlat hm_le_N hle_M hzero
  -- Build the fixed-color set and remaining unused palette colors.
  let fixedCols : Finset ℕ := Fixed.toFinset.image fun p => (forced p).getD 0
  have hfixed_card : fixedCols.card = f := by
    rw [Finset.card_image_of_injOn, List.toFinset_card_of_nodup hFix_nodup]
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨c₁, _, hc₁⟩ := hFix_forced p₁ (List.mem_toFinset.mp hp₁)
    obtain ⟨c₂, _, hc₂⟩ := hFix_forced p₂ (List.mem_toFinset.mp hp₂)
    simp only [hc₁, hc₂, Option.getD_some] at heq
    subst heq
    exact hFix_inj p₁ (List.mem_toFinset.mp hp₁) p₂ (List.mem_toFinset.mp hp₂) c₁ hc₁ hc₂
  have hfixed_sub : fixedCols ⊆ Finset.range ℓ := by
    intro c hc
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨col, hlt, hpc⟩ := hFix_forced p (List.mem_toFinset.mp hp)
    simpa [hpc] using hlt
  have havail_sub : avail.toFinset ⊆ Finset.range ℓ := fun c hc =>
    Finset.mem_range.mpr (hAvail_lt c (List.mem_toFinset.mp hc))
  have hdisj_FA : Disjoint fixedCols avail.toFinset := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hc1
    obtain ⟨col, _, hpc⟩ := hFix_forced p (List.mem_toFinset.mp hp)
    rw [hpc, Option.getD_some] at hc2
    exact hAvail_disj p (List.mem_toFinset.mp hp) col hpc (List.mem_toFinset.mp hc2)
  let restCols : Finset ℕ := (Finset.range ℓ) \ (fixedCols ∪ avail.toFinset)
  have hrest_card : restCols.card = rem := by
    rw [Finset.card_sdiff_of_subset (Finset.union_subset hfixed_sub havail_sub),
      Finset.card_range, Finset.card_union_of_disjoint hdisj_FA, hfixed_card,
      List.toFinset_card_of_nodup hAvail_nodup]
    omega
  let eRest : Fin rem ≃ restCols := (Fintype.equivFinOfCardEq (by simp [hrest_card])).symm
  -- Map each column `j : Fin N` injectively into `Fin ℓ \ fixedCols`.
  let colOfCol : Fin N → Fin ℓ := fun j =>
    if hj : j.1 < a then
      ⟨avail.getD j.1 0,
        hAvail_lt _ (by rw [list_getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj)⟩
    else
      let k : Fin rem := ⟨j.1 - a, by have := j.2; omega⟩
      ⟨(eRest k).1, Finset.mem_range.mp (Finset.mem_sdiff.mp (eRest k).2).1⟩
  have hcol_not_fixed : ∀ j : Fin N, (colOfCol j).1 ∉ fixedCols := by
    intro j
    by_cases hj : j.1 < a
    · simp only [colOfCol, hj, ↓reduceDIte]
      have hmem : avail.getD j.1 0 ∈ avail.toFinset := by
        rw [List.mem_toFinset, list_getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj
      exact Finset.disjoint_right.mp hdisj_FA hmem
    · simp only [colOfCol, hj, ↓reduceDIte]
      intro hmem
      exact (Finset.mem_sdiff.mp (eRest _).2).2 (Finset.mem_union_left _ hmem)
  have hcol_mem_avail : ∀ j : Fin N, (colOfCol j).1 ∈ avail ↔ j.1 < a := by
    intro j
    by_cases hj : j.1 < a
    · simp only [colOfCol, hj, ↓reduceDIte, iff_true]
      rw [list_getD_eq_getElem' _ _ _ hj]; exact List.getElem_mem hj
    · simp only [colOfCol, hj, ↓reduceDIte, iff_false]
      intro hmem
      exact (Finset.mem_sdiff.mp (eRest _).2).2
        (Finset.mem_union_right _ (List.mem_toFinset.mpr hmem))
  have hcol_inj : Function.Injective colOfCol := by
    intro j₁ j₂ heq
    by_cases h1 : j₁.1 < a <;> by_cases h2 : j₂.1 < a
    · simp only [colOfCol, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      rw [list_getD_eq_getElem' _ _ _ h1, list_getD_eq_getElem' _ _ _ h2] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hAvail_nodup).mp heq)
    · have hm1 : (colOfCol j₁).1 ∈ avail := (hcol_mem_avail j₁).mpr h1
      have hm2 : (colOfCol j₂).1 ∉ avail := fun h => h2 ((hcol_mem_avail j₂).mp h)
      exact absurd (congrArg Fin.val heq ▸ hm1) hm2
    · have hm2 : (colOfCol j₂).1 ∈ avail := (hcol_mem_avail j₂).mpr h2
      have hm1 : (colOfCol j₁).1 ∉ avail := fun h => h1 ((hcol_mem_avail j₁).mp h)
      exact absurd (congrArg Fin.val heq.symm ▸ hm2) hm1
    · simp only [colOfCol, h1, h2, ↓reduceDIte, Fin.mk.injEq] at heq
      have hsub := eRest.injective (Subtype.ext heq)
      have hval := congrArg Fin.val hsub
      dsimp only at hval
      exact Fin.ext (by omega)
  let φ : ℕ → Fin ℓ := fun p =>
    if hpF : p ∈ Fixed then
      ⟨(hFix_forced p hpF).choose, (hFix_forced p hpF).choose_spec.1⟩
    else if hpR : p ∈ Free then
      colOfCol (emb ⟨Free.idxOf p, List.idxOf_lt_length_of_mem hpR⟩)
    else ⟨0, hℓpos⟩
  have hφ_fix : ∀ p ∈ Fixed, ∀ col, forced p = some col → (φ p).1 = col := by
    intro p hpF col hpc
    simp only [φ, hpF, ↓reduceDIte]
    have hch := (hFix_forced p hpF).choose_spec.2
    exact Option.some.inj (hch.symm.trans hpc)
  have hφ_free : ∀ p (hpR : p ∈ Free),
      φ p = colOfCol (emb ⟨Free.idxOf p, List.idxOf_lt_length_of_mem hpR⟩) := by
    intro p hpR
    have hpNF : p ∉ Fixed := fun hF => hdisj_FF p hF hpR
    simp only [φ, hpNF, hpR, ↓reduceDIte]
  refine ⟨φ, ?_, hφ_fix, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases List.mem_append.mp hp₁ with h1F | h1R <;>
      rcases List.mem_append.mp hp₂ with h2F | h2R
    · obtain ⟨c₁, _, hc₁⟩ := hFix_forced p₁ h1F
      obtain ⟨c₂, _, hc₂⟩ := hFix_forced p₂ h2F
      have h1 := hφ_fix p₁ h1F c₁ hc₁
      have h2 := hφ_fix p₂ h2F c₂ hc₂
      have hc12 : c₁ = c₂ := by rw [← h1, heq, h2]
      exact hFix_inj p₁ h1F p₂ h2F c₁ hc₁ (hc12 ▸ hc₂)
    · obtain ⟨c₁, _, hc₁⟩ := hFix_forced p₁ h1F
      have h1 : (φ p₁).1 ∈ fixedCols := by
        rw [hφ_fix p₁ h1F c₁ hc₁]
        refine Finset.mem_image.mpr ⟨p₁, List.mem_toFinset.mpr h1F, ?_⟩
        simp [hc₁]
      rw [heq, hφ_free p₂ h2R] at h1
      exact absurd h1 (hcol_not_fixed _)
    · obtain ⟨c₂, _, hc₂⟩ := hFix_forced p₂ h2F
      have h2 : (φ p₂).1 ∈ fixedCols := by
        rw [hφ_fix p₂ h2F c₂ hc₂]
        refine Finset.mem_image.mpr ⟨p₂, List.mem_toFinset.mpr h2F, ?_⟩
        simp [hc₂]
      rw [← heq, hφ_free p₁ h1R] at h2
      exact absurd h2 (hcol_not_fixed _)
    · rw [hφ_free p₁ h1R, hφ_free p₂ h2R] at heq
      have hidx := congrArg Fin.val (emb.injective (hcol_inj heq))
      dsimp only at hidx
      have hg1 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h1R)
      have hg2 := List.getElem_idxOf (List.idxOf_lt_length_of_mem h2R)
      rw [← hg1, ← hg2]
      congr 1
  · change _ = maxWeightMatchingFlat N M flat
    rw [← hemb]
    symm
    refine Finset.sum_bij (fun r _ => Free.getD r.1 0) ?_ ?_ ?_ ?_
    · intro r _
      rw [List.mem_toFinset, list_getD_eq_getElem' _ _ _ r.2]
      exact List.getElem_mem r.2
    · intro r₁ _ r₂ _ heq
      rw [list_getD_eq_getElem' _ _ _ r₁.2, list_getD_eq_getElem' _ _ _ r₂.2] at heq
      exact Fin.ext ((List.Nodup.getElem_inj_iff hFree_nodup).mp heq)
    · intro p hp
      obtain ⟨r, hr, hp_eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hp)
      exact ⟨⟨r, hr⟩, Finset.mem_univ _, by rw [list_getD_eq_getElem' _ _ _ hr, hp_eq]⟩
    · intro r _
      have hpR : Free.getD r.1 0 ∈ Free := by
        rw [list_getD_eq_getElem' _ _ _ r.2]; exact List.getElem_mem r.2
      have hidx_eq : Free.idxOf (Free.getD r.1 0) = r.1 := by
        rw [list_getD_eq_getElem' _ _ _ r.2]
        exact List.Nodup.idxOf_getElem hFree_nodup r.1 r.2
      have hφ_r : φ (Free.getD r.1 0) = colOfCol (emb r) := by
        rw [hφ_free _ hpR]
        exact congrArg (fun k => colOfCol (emb k)) (Fin.ext hidx_eq)
      rw [hflat_at r.1 (lt_of_lt_of_le r.2 hm_le_N) (emb r).1 (emb r).2, hφ_r]
      by_cases hj : (emb r).1 < a
      · have hmemA : (colOfCol (emb r)).1 ∈ avail := (hcol_mem_avail (emb r)).mpr hj
        have hval : (colOfCol (emb r)).1 = avail.getD (emb r).1 0 := by
          simp [colOfCol, hj]
        rw [hval] at hmemA
        simp only [r.2, hj, and_self, ↓reduceIte, hval, hmemA]
        exact hrect r.1 r.2 (emb r).1 hj
      · have hnotA : (colOfCol (emb r)).1 ∉ avail := fun h => hj ((hcol_mem_avail _).mp h)
        simp [hj, hnotA]

/-- **`maxMatchingRect` is computable in polynomial time** when `numFixed`, `freeCount`, and
`availCount` are in unary and `ℓ`, `M`, and `rectWeights` are in binary. -/
theorem computableInPolyTime_maxMatchingRect :
    ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
        maxMatchingRect q.1.1.1 q.1.1.2 q.1.2.1 q.1.2.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
        (encPair encNat (encList encNat)))
      encNat := by
  unfold maxMatchingRect
  let encQ := encPair (encPair (encPair encNat encUnary) (encPair encUnary encUnary))
    (encPair encNat (encList encNat))
  have hℓ : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.1.1.1)
      encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hfixU : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.1.1.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hfreeU : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.1.2.1)
      encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have havU : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.1.2.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  have hM : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.2.1)
      encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hW : ComputableInPolyTime (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.2.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hrem : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) => q.1.1.1 - q.1.1.2 - q.1.2.2)
      encQ encNat :=
    ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_sub' hℓ (ComputableInPolyTime.unary_to_binary.comp hfixU))
      (ComputableInPolyTime.unary_to_binary.comp havU)
  have hminU : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
        min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2)) encQ encUnary :=
    ComputableInPolyTime.binary_min_unary' hfreeU hrem
  have hNU : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
        q.1.2.2 + min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2)) encQ encUnary :=
    ComputableInPolyTime.unary_add' havU hminU
  have hrngU : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
        List.range ((q.1.2.2 + min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2)) *
          (q.1.2.2 + min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2))))
      encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_mul' hNU hNU)
  have hflat : ComputableInPolyTime
      (fun q : ((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ) =>
        (List.range ((q.1.2.2 + min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2)) *
          (q.1.2.2 + min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2)))).map fun idx =>
          let N := q.1.2.2 + min q.1.2.1 (q.1.1.1 - q.1.1.2 - q.1.2.2)
          let r := idx / N
          let j := idx % N
          if decide (r < q.1.2.1) && decide (j < q.1.2.2) then
            q.2.2.getD (r * q.1.2.2 + j) 0
          else 0)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput hrngU ?_
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ)) × ℕ => p.1)
        encR encQ := ComputableInPolyTime.fst _ _
    have hidxU : ComputableInPolyTime (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ)) × ℕ => p.2)
        encR encUnary := ComputableInPolyTime.snd _ _
    have hNU' := hNU.comp hq
    have hrU := ComputableInPolyTime.unary_div' hidxU hNU'
    have hjU := ComputableInPolyTime.unary_mod' hidxU hNU'
    have hrB := ComputableInPolyTime.unary_to_binary.comp hrU
    have hjB := ComputableInPolyTime.unary_to_binary.comp hjU
    have hfreeB := ComputableInPolyTime.unary_to_binary.comp (hfreeU.comp hq)
    have havB := ComputableInPolyTime.unary_to_binary.comp (havU.comp hq)
    have hcond := ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.binary_lt.comp (hrB.prod hfreeB))
      (ComputableInPolyTime.binary_lt.comp (hjB.prod havB))
    have hpos := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_mul.comp (hrB.prod havB)) hjB
    have hget : ComputableInPolyTime
        (fun p : (((ℕ × ℕ) × (ℕ × ℕ)) × (ℕ × List ℕ)) × ℕ =>
          p.1.2.2.getD (p.2 / (p.1.1.2.2 + min p.1.1.2.1 (p.1.1.1.1 - p.1.1.1.2 - p.1.1.2.2)) *
            p.1.1.2.2 + p.2 % (p.1.1.2.2 + min p.1.1.2.1 (p.1.1.1.1 - p.1.1.1.2 - p.1.1.2.2))) 0)
        encR encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hW.comp hq) hpos
    exact ComputableInPolyTime.ite hcond hget (ComputableInPolyTime.const 0)
  exact computableInPolyTime_maxWeightMatchingFlat.comp ((hNU.prod hM).prod hflat)

end RectangularMatching

end

end Papers.arxiv_1708_03853
