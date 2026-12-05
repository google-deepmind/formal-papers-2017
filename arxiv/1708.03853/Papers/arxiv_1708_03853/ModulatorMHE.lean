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
public import Papers.arxiv_1708_03853.PartMatching
public import Papers.arxiv_1708_03853.Cographs
public import Papers.arxiv_1708_03853.NPCompleteness

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Shared Modulator Partition and Precolored Cross-Edge Matching Engine

This module provides the shared modulator-partition and precolored cross-edge `MHE` scoring engine
reused by both the vertex-cover algorithms (`VertexCoverMHE.lean`, `VertexCoverMHV.lean`,
Theorem 2) and the clique-modulator algorithms (`CliqueModulatorMHE.lean`,
`CliqueModulatorMHV.lean`, Theorem 3) of Misra–Reddy (`arXiv:1708.03853`).

## Main definitions

* `Papers.arxiv_1708_03853.activeParts`: active color-class indices of a base-`d` partition code.
* `Papers.arxiv_1708_03853.partDeg`: number of neighbors of a vertex in a given modulator part.
* `Papers.arxiv_1708_03853.mheForced`, `mheCodeValid`, `mheXXScore`, `mhePreCrossScore`:
  reusable `MHE` validity and matching-based score on a modulator `X` and precolored complement `R`.

## Main results

* `Papers.arxiv_1708_03853.mheCodeValid_of_coloring`, `mheXXScore_eq_card`,
  `card_edgeCross_eq_sum`, `mhePreCrossScore_upper`, `mhePreCrossScore_attain`.
* Polynomial-time computability of all exported routines.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorems 2 and 3.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Definitions -/

/-- Active part indices `< d` that appear as `partOf d code i` for some `i < d`. -/
def activeParts (d code : ℕ) : List ℕ :=
  (List.range d).filter fun p => (List.range d).any fun i => decide (partOf d code i = p)

theorem nodup_activeParts (d code : ℕ) : (activeParts d code).Nodup :=
  List.nodup_range.filter _

theorem mem_activeParts_iff {d code p : ℕ} (hd : 0 < d) :
    p ∈ activeParts d code ↔ ∃ i < d, partOf d code i = p := by
  unfold activeParts
  simp only [List.mem_filter, List.mem_range, List.any_eq_true, decide_eq_true_eq]
  exact ⟨fun h => h.2, fun ⟨i, hi, heq⟩ => ⟨heq ▸ partOf_lt hd code i, ⟨i, hi, heq⟩⟩⟩

theorem length_activeParts_pos {d : ℕ} (hd : 0 < d) (code : ℕ) :
    0 < (activeParts d code).length := by
  have hmem : partOf d code 0 ∈ activeParts d code :=
    (mem_activeParts_iff hd).mpr ⟨0, hd, rfl⟩
  exact List.length_pos_of_mem hmem

/-- Number of neighbors of `w` in `X` belonging to part `p` under `code`. -/
def partDeg (G : Graph) (X : List ℕ) (code w p : ℕ) : ℕ :=
  ((List.range X.length).filter fun i =>
    decide (partOf X.length code i = p) && G.adjBool w (X.getD i 0)).length

theorem partDeg_le_length (G : Graph) (X : List ℕ) (code w p : ℕ) :
    partDeg G X code w p ≤ X.length := by
  unfold partDeg
  exact (List.length_filter_le _ _).trans (by simp)

theorem partDeg_pos_iff {G : Graph} {X : List ℕ} {code w p : ℕ} :
    0 < partDeg G X code w p ↔
      ∃ i < X.length, partOf X.length code i = p ∧ G.adjBool w (X.getD i 0) = true := by
  unfold partDeg
  simp only [List.length_pos_iff_exists_mem, List.mem_filter, List.mem_range, Bool.and_eq_true,
    decide_eq_true_eq]

/-- Forced color of part `p` from precolored vertices of `X` in part `p`, if any. -/
def mheForced (x : HappyColoringInstance) (X : List ℕ) (code p : ℕ) : Option ℕ :=
  let hits := (List.range X.length).filter fun i =>
    decide (partOf X.length code i = p) && (x.precolorAt (X.getD i 0)).isSome
  if hits.isEmpty then none else x.precolorAt (X.getD (hits.headD 0) 0)

/-- Validity predicate for a partition `code` on modulator `X` with respect to `x`'s precoloring
and palette size `x.numColors`. -/
def mheCodeValid (x : HappyColoringInstance) (X : List ℕ) (code : ℕ) : Bool :=
  let d := X.length
  let parts := activeParts d code
  decide (parts.length ≤ x.numColors) &&
  ((List.range d).all fun i =>
    match x.precolorAt (X.getD i 0) with
    | none => true
    | some col => decide (mheForced x X code (min d (partOf d code i)) = some col)) &&
  (parts.all fun p₁ => parts.all fun p₂ =>
    decide (p₁ = p₂) ||
    match mheForced x X code p₁, mheForced x X code p₂ with
    | some c₁, some c₂ => decide (c₁ ≠ c₂)
    | _, _ => true)

/-- Number of happy edges with both endpoints inside `X` determined by partition `code`. -/
def mheXXScore (G : Graph) (X : List ℕ) (code : ℕ) : ℕ :=
  let d := X.length
  ((List.range d).map fun i =>
    ((List.range d).filter fun j =>
      decide (i < j) && decide (partOf d code i = partOf d code j) &&
      G.adjBool (X.getD i 0) (X.getD j 0)).length).sum

/-- Number of edges between part `p` of `X` and vertices in `R` precolored with `col`. -/
def mhePreWeight (x : HappyColoringInstance) (X R : List ℕ) (code p col : ℕ) : ℕ :=
  ((R.filter fun w => decide (x.precolorAt w = some col)).map fun w =>
    partDeg x.graph X code w p).sum

/-- Active parts forced by precolored vertices of `X`. -/
def mheFixedParts (x : HappyColoringInstance) (X : List ℕ) (code : ℕ) : List ℕ :=
  (activeParts X.length code).filter fun p => (mheForced x X code p).isSome

/-- Active parts not forced by any precolored vertex of `X`. -/
def mheFreeParts (x : HappyColoringInstance) (X : List ℕ) (code : ℕ) : List ℕ :=
  (activeParts X.length code).filter fun p => !(mheForced x X code p).isSome

/-- Deduplicated precolors occurring on `R` that are not already forced on `X`. -/
def mheAvailColors (x : HappyColoringInstance) (X R : List ℕ) (code : ℕ) : List ℕ :=
  let Fixed := mheFixedParts x X code
  let preR := dedupNat (R.map fun w => (x.precolorAt w).getD 0)
  preR.filter fun col => Fixed.all fun p => decide (mheForced x X code p ≠ some col)

/-- Flattened `Free × avail` weight table for `mhePreCrossScore`. -/
def mheRectWeights (x : HappyColoringInstance) (X R : List ℕ) (code : ℕ) : List ℕ :=
  let Free := mheFreeParts x X code
  let avail := mheAvailColors x X R code
  Free.flatMap fun p => avail.map fun col => mhePreWeight x X R code p col

/-- Maximum number of happy edges between modulator `X` (partitioned by `code`) and a list `R` of
precolored vertices disjoint from `X`. -/
def mhePreCrossScore (x : HappyColoringInstance) (X R : List ℕ) (code : ℕ) : ℕ :=
  let Fixed := mheFixedParts x X code
  let Free := mheFreeParts x X code
  let avail := mheAvailColors x X R code
  let baseFixed := (Fixed.map fun p =>
    mhePreWeight x X R code p ((mheForced x X code p).getD 0)).sum
  baseFixed + maxMatchingRect x.numColors Fixed.length Free.length avail.length
    (X.length * R.length) (mheRectWeights x X R code)

/-- Edge predicate: both endpoints belong to `X`. -/
@[expose]
def edgeBothIn {V : List ℕ} (X : List ℕ) : Sym2 {v // v ∈ V} → Prop :=
  Sym2.lift ⟨fun u v => u.1 ∈ X ∧ v.1 ∈ X, fun _ _ => propext and_comm⟩

/-- Edge predicate: one endpoint belongs to `X` and the other to `R`. -/
@[expose]
def edgeCross {V : List ℕ} (X R : List ℕ) : Sym2 {v // v ∈ V} → Prop :=
  Sym2.lift ⟨fun u v => (u.1 ∈ X ∧ v.1 ∈ R) ∨ (u.1 ∈ R ∧ v.1 ∈ X), fun _ _ =>
    propext ⟨fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩,
    fun h => by
      rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inr ⟨h2, h1⟩
      · exact Or.inl ⟨h2, h1⟩⟩⟩

instance instDecidablePredEdgeBothIn {V : List ℕ} (X : List ℕ) :
    DecidablePred (edgeBothIn (V := V) X) :=
  fun e => Quot.recOnSubsingleton e fun p =>
    inferInstanceAs (Decidable (p.1.1 ∈ X ∧ p.2.1 ∈ X))

instance instDecidablePredEdgeCross {V : List ℕ} (X R : List ℕ) :
    DecidablePred (edgeCross (V := V) X R) :=
  fun e => Quot.recOnSubsingleton e fun p =>
    inferInstanceAs (Decidable ((p.1.1 ∈ X ∧ p.2.1 ∈ R) ∨ (p.1.1 ∈ R ∧ p.2.1 ∈ X)))

/-! ### 2. Mathematical correctness lemmas -/

theorem sum_map_eq_sum_toFinset_nodup {α : Type*} [DecidableEq α] {l : List α}
    (hl : l.Nodup) (f : α → ℕ) : (l.map f).sum = ∑ a ∈ l.toFinset, f a := by
  induction l with
  | nil => simp
  | cons a t ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, List.toFinset_cons,
      Finset.sum_insert (by simp [hl.1]), ih hl.2]

theorem getD_flatMap_map {α β : Type*} (L₁ : List α) (L₂ : List β) (f : α → β → ℕ)
    (r j : ℕ) (hr : r < L₁.length) (hj : j < L₂.length) (d₁ : α) (d₂ : β) :
    (L₁.flatMap fun a => L₂.map fun b => f a b).getD (r * L₂.length + j) 0 =
      f (L₁.getD r d₁) (L₂.getD j d₂) := by
  rw [List.getD_eq_getElem?_getD]
  induction L₁ generalizing r with
  | nil => simp at hr
  | cons a t ih =>
    cases r with
    | zero =>
      simp only [zero_mul, zero_add, List.flatMap_cons, List.getD_cons_zero]
      rw [List.getElem?_append_left (by simp only [List.length_map]; exact hj), List.getElem?_map,
        List.getElem?_eq_getElem hj]
      simp only [Option.map_some, Option.getD_some, list_getD_eq_getElem _ _ _ hj]
    | succ r' =>
      have hr' : r' < t.length := Nat.lt_of_succ_lt_succ hr
      simp only [List.flatMap_cons, List.getD_cons_succ]
      have hge : (L₂.map fun b => f a b).length ≤ (r' + 1) * L₂.length + j := by
        rw [List.length_map, Nat.succ_mul]; omega
      rw [List.getElem?_append_right hge, List.length_map]
      have hsub : (r' + 1) * L₂.length + j - L₂.length = r' * L₂.length + j := by
        rw [Nat.succ_mul]; omega
      rw [hsub]
      exact ih r' hr'

theorem mheForced_of_mem {x : HappyColoringInstance} {X : List ℕ} {code p col : ℕ}
    (h : mheForced x X code p = some col) :
    ∃ i < X.length, partOf X.length code i = p ∧ x.precolorAt (X.getD i 0) = some col := by
  unfold mheForced at h
  dsimp only at h
  set hits := (List.range X.length).filter fun i =>
    decide (partOf X.length code i = p) && (x.precolorAt (X.getD i 0)).isSome
  cases hh : hits.isEmpty with
  | true => rw [hh] at h; simp at h
  | false =>
    rw [hh] at h
    have h1 : x.precolorAt (X.getD (hits.headD 0) 0) = some col := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using h
    have hmem : hits.headD 0 ∈ hits := by
      cases hc : hits with
      | nil => simp [hc] at hh
      | cons a t => simp
    have hf := List.mem_filter.mp hmem
    have hpart : partOf X.length code (hits.headD 0) = p :=
      of_decide_eq_true (Bool.and_eq_true_iff.mp hf.2).1
    exact ⟨hits.headD 0, List.mem_range.mp hf.1, hpart, h1⟩

theorem mheForced_isSome_iff {x : HappyColoringInstance} {X : List ℕ} {code p : ℕ} :
    (mheForced x X code p).isSome = true ↔
      ∃ i < X.length, partOf X.length code i = p ∧ (x.precolorAt (X.getD i 0)).isSome = true := by
  constructor
  · intro h
    obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨i, hi, hp, hpc⟩ := mheForced_of_mem hcol
    exact ⟨i, hi, hp, by simp only [hpc, Option.isSome_some]⟩
  · rintro ⟨i, hi, hp, hpc⟩
    unfold mheForced
    dsimp only
    set hits := (List.range X.length).filter fun j =>
      decide (partOf X.length code j = p) && (x.precolorAt (X.getD j 0)).isSome
    have himem : i ∈ hits := by
      rw [List.mem_filter, List.mem_range]
      exact ⟨hi, by simp only [hp, decide_true, hpc, Bool.and_self]⟩
    have hne : hits.isEmpty = false := List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem himem)
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have hhead : hits.headD 0 ∈ hits := by
      cases hc : hits with
      | nil => simp [hc] at hne
      | cons a t => simp
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hhead).2).2

/-- For any valid coloring `c` of `x` whose partition on `X` is represented by `code`,
`mheCodeValid x X code = true`, and there is an injective map `φ : ℕ → Fin x.numColors` on
`activeParts X.length code` realizing `c` on `X`. -/
theorem mheCodeValid_of_coloring {x : HappyColoringInstance} {X : List ℕ} {code : ℕ}
    (hd : 0 < X.length) (hXV : ∀ u ∈ X, u ∈ x.graph.vertices)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors)
    (hext : x.ExtendsPrecoloring c)
    (hcode : ∀ i (hi : i < X.length) j (hj : j < X.length),
      partOf X.length code i = partOf X.length code j ↔
        c ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
        c ⟨X.getD j 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩) :
    mheCodeValid x X code = true ∧
    ∃ φ : ℕ → Fin x.numColors,
      (∀ i (hi : i < X.length),
        φ (partOf X.length code i) =
          c ⟨X.getD i 0, hXV _ (by
            rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩) ∧
      (∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
        φ p₁ = φ p₂ → p₁ = p₂) ∧
      (∀ p ∈ activeParts X.length code, ∀ col,
        mheForced x X code p = some col → (φ p).1 = col) := by
  classical
  set d := X.length
  set parts := activeParts d code
  have hpos : 0 < x.numColors := by
    have h0 : X.getD 0 0 ∈ x.graph.vertices :=
      hXV _ (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
    exact Fin.pos (c ⟨X.getD 0 0, h0⟩)
  let φ : ℕ → Fin x.numColors := fun p =>
    if h : ∃ i < d, partOf d code i = p then
      let i := Classical.choose h
      have hi : i < d := (Classical.choose_spec h).1
      c ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩
    else ⟨0, hpos⟩
  have hφ_at : ∀ i (hi : i < d),
      φ (partOf d code i) =
        c ⟨X.getD i 0, hXV _ (by
          rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ := by
    intro i hi
    have hex : ∃ j < d, partOf d code j = partOf d code i := ⟨i, hi, rfl⟩
    simp only [φ, hex, ↓reduceDIte]
    have hspec := Classical.choose_spec hex
    exact (hcode _ hspec.1 i hi).mp hspec.2
  have hφ_inj : ∀ p₁ ∈ parts, ∀ p₂ ∈ parts, φ p₁ = φ p₂ → p₁ = p₂ := by
    intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨i₁, hi₁, rfl⟩ := (mem_activeParts_iff hd).mp hp₁
    obtain ⟨i₂, hi₂, rfl⟩ := (mem_activeParts_iff hd).mp hp₂
    rw [hφ_at i₁ hi₁, hφ_at i₂ hi₂] at heq
    exact (hcode i₁ hi₁ i₂ hi₂).mpr heq
  have hφ_fix : ∀ p ∈ parts, ∀ col, mheForced x X code p = some col → (φ p).1 = col := by
    intro p _ col hforc
    obtain ⟨i, hi, rfl, hpc⟩ := mheForced_of_mem hforc
    rw [hφ_at i hi]
    exact hext _ col hpc
  have hlen : parts.length ≤ x.numColors := by
    have hcard : parts.toFinset.card ≤ Fintype.card (Fin x.numColors) := by
      have hinj : Set.InjOn φ (parts.toFinset : Set ℕ) := fun p₁ hp₁ p₂ hp₂ heq =>
        hφ_inj p₁ (List.mem_toFinset.mp hp₁) p₂ (List.mem_toFinset.mp hp₂) heq
      calc parts.toFinset.card
          = (parts.toFinset.image φ).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ Finset.univ.card := Finset.card_le_univ _
        _ = Fintype.card (Fin x.numColors) := rfl
    rwa [List.toFinset_card_of_nodup (nodup_activeParts d code), Fintype.card_fin] at hcard
  refine ⟨?_, φ, hφ_at, hφ_inj, hφ_fix⟩
  unfold mheCodeValid
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  refine ⟨⟨hlen, fun i hi => ?_⟩, fun p₁ hp₁ p₂ hp₂ => ?_⟩
  · cases hpc : x.precolorAt (X.getD i 0) with
    | none => rfl
    | some col =>
      have hsome : (mheForced x X code (partOf d code i)).isSome = true :=
        mheForced_isSome_iff.mpr ⟨i, hi, rfl, by simp only [hpc, Option.isSome_some]⟩
      obtain ⟨col', hcol'⟩ := Option.isSome_iff_exists.mp hsome
      have heq1 : (φ (partOf d code i)).1 = col' :=
        hφ_fix _ ((mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩) col' hcol'
      have heq2 : (φ (partOf d code i)).1 = col := by
        rw [hφ_at i hi]; exact hext _ col hpc
      rw [Nat.min_eq_right (partOf_lt hd code i).le, hcol', decide_eq_true_eq]
      exact congrArg some (heq1.symm.trans heq2)
  · by_cases heqp : p₁ = p₂
    · simp [heqp]
    · simp only [Bool.or_eq_true, decide_eq_true_eq, heqp, false_or]
      cases hf1 : mheForced x X code p₁ with
      | none => rfl
      | some c₁ =>
        cases hf2 : mheForced x X code p₂ with
        | none => rfl
        | some c₂ =>
          simp only [decide_eq_true_eq]
          intro hceq
          have h1 := hφ_fix p₁ hp₁ c₁ hf1
          have h2 := hφ_fix p₂ hp₂ c₂ hf2
          exact heqp (hφ_inj p₁ hp₁ p₂ hp₂ (Fin.ext (by omega)))

private theorem sum_map_range_eq_sum_finset_mhe (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

/-- Exact formula for happy edges with both endpoints inside `X`. -/
theorem mheXXScore_eq_card {G : Graph} {X : List ℕ} {code : ℕ}
    (hX_nodup : X.Nodup) (hXV : ∀ u ∈ X, u ∈ G.vertices) {α : Type*}
    (c : {v // v ∈ G.vertices} → α)
    (hcode : ∀ i (hi : i < X.length) j (hj : j < X.length),
      partOf X.length code i = partOf X.length code j ↔
        c ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
        c ⟨X.getD j 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩) :
    mheXXScore G X code = ((happyEdges G.induced c).filter (edgeBothIn X)).card := by
  classical
  set d := X.length
  have hsum : mheXXScore G X code =
      ((Finset.range d ×ˢ Finset.range d).filter fun p =>
        p.1 < p.2 ∧ partOf d code p.1 = partOf d code p.2 ∧
        G.adjBool (X.getD p.1 0) (X.getD p.2 0) = true).card := by
    unfold mheXXScore
    rw [Finset.card_filter, Finset.sum_product, sum_map_range_eq_sum_finset_mhe]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_eq_sum_ones,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext j
    simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
    tauto
  rw [hsum]
  refine Finset.card_bij
    (fun p hp =>
      let h1 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      let h2 := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2
      s(⟨X.getD p.1 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ h1]; exact List.getElem_mem h1)⟩,
        ⟨X.getD p.2 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ h2]; exact List.getElem_mem h2)⟩))
    ?_ ?_ ?_
  · intro p hp
    have hfilt := Finset.mem_filter.mp hp
    have h1 := Finset.mem_range.mp (Finset.mem_product.mp hfilt.1).1
    have h2 := Finset.mem_range.mp (Finset.mem_product.mp hfilt.1).2
    rw [Finset.mem_filter, mem_happyEdges, isHappyEdge_mk_iff]
    have h1m : X.getD p.1 0 ∈ X := by
      rw [list_getD_eq_getElem _ _ _ h1]; exact List.getElem_mem h1
    have h2m : X.getD p.2 0 ∈ X := by
      rw [list_getD_eq_getElem _ _ _ h2]; exact List.getElem_mem h2
    exact ⟨⟨Graph.induced_adj.mpr ((G.adjBool_eq_true_iff _ _).mp hfilt.2.2.2),
      (hcode p.1 h1 p.2 h2).mp hfilt.2.2.1⟩, h1m, h2m⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have hf1 := Finset.mem_filter.mp hp₁
    have hf2 := Finset.mem_filter.mp hp₂
    have h1a := Finset.mem_range.mp (Finset.mem_product.mp hf1.1).1
    have h1b := Finset.mem_range.mp (Finset.mem_product.mp hf1.1).2
    have h2a := Finset.mem_range.mp (Finset.mem_product.mp hf2.1).1
    have h2b := Finset.mem_range.mp (Finset.mem_product.mp hf2.1).2
    rw [Sym2.eq_iff] at heq
    have hinj := fun {a b : ℕ} (ha : a < d) (hb : b < d) (h : X.getD a 0 = X.getD b 0) => by
      rw [list_getD_eq_getElem _ _ _ ha, list_getD_eq_getElem _ _ _ hb] at h
      exact (List.Nodup.getElem_inj_iff hX_nodup).mp h
    rcases heq with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exact Prod.ext (hinj h1a h2a (congrArg Subtype.val ha))
        (hinj h1b h2b (congrArg Subtype.val hb))
    · have := hinj h1a h2b (congrArg Subtype.val ha)
      have := hinj h1b h2a (congrArg Subtype.val hb)
      omega
  · intro s hs
    rw [Finset.mem_filter, mem_happyEdges] at hs
    induction s using Sym2.ind with
    | _ u v =>
      rw [isHappyEdge_mk_iff] at hs
      have huX : u.1 ∈ X := hs.2.1
      have hvX : v.1 ∈ X := hs.2.2
      obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp huX
      obtain ⟨j, hj, hXj⟩ := List.mem_iff_getElem.mp hvX
      have hgetI : X.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
      have hgetJ : X.getD j 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hj, hXj]
      have hiX : X.getD i 0 ∈ G.vertices :=
        hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
      have hjX : X.getD j 0 ∈ G.vertices :=
        hXV _ (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
      have hu' : (⟨X.getD i 0, hiX⟩ : {v // v ∈ G.vertices}) = u := Subtype.ext hgetI
      have hv' : (⟨X.getD j 0, hjX⟩ : {v // v ∈ G.vertices}) = v := Subtype.ext hgetJ
      have hne : i ≠ j := fun h => hs.1.1.ne (Subtype.ext (by rw [← hgetI, ← hgetJ, h]))
      have hadj : G.toSimpleGraph.Adj u.1 v.1 := Graph.induced_adj.mp hs.1.1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩, hlt, ?_, ?_⟩, ?_⟩
        · exact (hcode i hi j hj).mpr (by rw [hu', hv']; exact hs.1.2)
        · exact (G.adjBool_eq_true_iff _ _).mpr (by rw [hgetI, hgetJ]; exact hadj)
        · dsimp only; rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext hgetI, Subtype.ext hgetJ⟩
      · refine ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_range.mpr hj, Finset.mem_range.mpr hi⟩, hgt, ?_, ?_⟩, ?_⟩
        · exact (hcode j hj i hi).mpr (by rw [hu', hv']; exact hs.1.2.symm)
        · exact (G.adjBool_eq_true_iff _ _).mpr (by rw [hgetI, hgetJ]; exact hadj.symm)
        · dsimp only; rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext hgetJ, Subtype.ext hgetI⟩

/-- Exact count of happy edges crossing between `X` (partitioned by `code` with class colors `φ`)
and a disjoint vertex list `R`. -/
theorem card_edgeCross_eq_sum {G : Graph} {X R : List ℕ} {code : ℕ}
    (hd : 0 < X.length) (hX_nodup : X.Nodup) (_hR_nodup : R.Nodup)
    (hXV : ∀ u ∈ X, u ∈ G.vertices) (hRV : ∀ w ∈ R, w ∈ G.vertices)
    (hdisj : ∀ u ∈ X, u ∉ R) {α : Type*} [DecidableEq α]
    (c : {v // v ∈ G.vertices} → α) (fc : ℕ → α)
    (hfc : ∀ v (hv : v ∈ G.vertices), fc v = c ⟨v, hv⟩)
    (φ : ℕ → α)
    (hφ_at : ∀ i, i < X.length → φ (partOf X.length code i) = fc (X.getD i 0)) :
    ((happyEdges G.induced c).filter (edgeCross X R)).card =
      ∑ w ∈ R.toFinset, ∑ p ∈ (activeParts X.length code).toFinset,
        if φ p = fc w then partDeg G X code w p else 0 := by
  classical
  set d := X.length
  set parts := activeParts d code
  have hrhs : (∑ w ∈ R.toFinset, ∑ p ∈ parts.toFinset,
      if φ p = fc w then partDeg G X code w p else 0) =
      ((R.toFinset ×ˢ Finset.range d).filter fun q =>
        G.adjBool q.1 (X.getD q.2 0) = true ∧ fc (X.getD q.2 0) = fc q.1).card := by
    rw [Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hpart_sum : ∀ p ∈ parts.toFinset,
        (if φ p = fc w then partDeg G X code w p else 0) =
          ∑ i ∈ Finset.range d,
            if partOf d code i = p ∧ G.adjBool w (X.getD i 0) = true ∧
              fc (X.getD i 0) = fc w then 1 else 0 := by
      intro p _
      by_cases hφw : φ p = fc w
      · simp only [hφw, ↓reduceIte]
        unfold partDeg
        rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _), Finset.card_eq_sum_ones,
          ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
          decide_eq_true_eq, Finset.mem_filter, Finset.mem_range]
        constructor
        · rintro ⟨hi, hp, hadj⟩
          exact ⟨hi, hp, hadj, by rw [← hφ_at i hi, hp, hφw]⟩
        · rintro ⟨hi, hp, hadj, _⟩
          exact ⟨hi, hp, hadj⟩
      · simp only [hφw, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi' : i < d := Finset.mem_range.mp hi
        split_ifs with hcond
        · exfalso; exact hφw (by rw [← hcond.1, hφ_at i hi', hcond.2.2])
        · rfl
    rw [Finset.sum_congr rfl hpart_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < d := Finset.mem_range.mp hi
    have hpmem : partOf d code i ∈ parts.toFinset :=
      List.mem_toFinset.mpr ((mem_activeParts_iff hd).mpr ⟨i, hi', rfl⟩)
    rw [Finset.sum_eq_single (partOf d code i)]
    · simp only [true_and]
    · intro p _ hne
      simp only [Ne.symm hne, false_and, ↓reduceIte]
    · intro hnot; exact absurd hpmem hnot
  rw [hrhs]
  symm
  refine Finset.card_bij
    (fun q hq =>
      let hw := List.mem_toFinset.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).1
      let hi := Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2
      s(⟨q.1, hRV q.1 hw⟩,
        ⟨X.getD q.2 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩))
    ?_ ?_ ?_
  · intro q hq
    have hf := Finset.mem_filter.mp hq
    have hw := List.mem_toFinset.mp (Finset.mem_product.mp hf.1).1
    have hi := Finset.mem_range.mp (Finset.mem_product.mp hf.1).2
    have hXi : X.getD q.2 0 ∈ X := by
      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
    rw [Finset.mem_filter, mem_happyEdges, isHappyEdge_mk_iff]
    refine ⟨⟨Graph.induced_adj.mpr ((G.adjBool_eq_true_iff _ _).mp hf.2.1), ?_⟩,
      Or.inr ⟨hw, hXi⟩⟩
    rw [← hfc q.1 (hRV q.1 hw), ← hfc _ (hXV _ hXi)]
    exact hf.2.2.symm
  · intro q₁ hq₁ q₂ hq₂ heq
    have hf1 := Finset.mem_filter.mp hq₁
    have hf2 := Finset.mem_filter.mp hq₂
    have hw1 := List.mem_toFinset.mp (Finset.mem_product.mp hf1.1).1
    have hi1 := Finset.mem_range.mp (Finset.mem_product.mp hf1.1).2
    have hi2 := Finset.mem_range.mp (Finset.mem_product.mp hf2.1).2
    have hXi2 : X.getD q₂.2 0 ∈ X := by
      rw [list_getD_eq_getElem _ _ _ hi2]; exact List.getElem_mem hi2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨ha, hb⟩ | ⟨ha, _⟩
    · have h1 : q₁.1 = q₂.1 := congrArg Subtype.val ha
      have h2 : X.getD q₁.2 0 = X.getD q₂.2 0 := congrArg Subtype.val hb
      rw [list_getD_eq_getElem _ _ _ hi1, list_getD_eq_getElem _ _ _ hi2] at h2
      exact Prod.ext h1 ((List.Nodup.getElem_inj_iff hX_nodup).mp h2)
    · have h1 : q₁.1 = X.getD q₂.2 0 := congrArg Subtype.val ha
      exact absurd (h1 ▸ hw1) (hdisj _ hXi2)
  · intro s hs
    rw [Finset.mem_filter, mem_happyEdges] at hs
    induction s using Sym2.ind with
    | _ u v =>
      rw [isHappyEdge_mk_iff] at hs
      rcases hs.2 with ⟨huX, hvR⟩ | ⟨huR, hvX⟩
      · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp huX
        have hget : X.getD i 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
        refine ⟨(v.1, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr hvR, Finset.mem_range.mpr hi⟩,
          (G.adjBool_eq_true_iff _ _).mpr (by rw [hget]; exact Graph.induced_adj.mp hs.1.1.symm),
          by rw [hget, hfc u.1 u.2, hfc v.1 v.2, hs.1.2]⟩, ?_⟩
        dsimp only
        rw [Sym2.eq_iff]; right
        exact ⟨Subtype.ext rfl, Subtype.ext hget⟩
      · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp hvX
        have hget : X.getD i 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
        refine ⟨(u.1, i), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨List.mem_toFinset.mpr huR, Finset.mem_range.mpr hi⟩,
          (G.adjBool_eq_true_iff _ _).mpr (by rw [hget]; exact Graph.induced_adj.mp hs.1.1),
          by rw [hget, hfc v.1 v.2, hfc u.1 u.2, hs.1.2]⟩, ?_⟩
        dsimp only
        rw [Sym2.eq_iff]; left
        exact ⟨Subtype.ext rfl, Subtype.ext hget⟩

private theorem mhePreWeight_eq_sum {x : HappyColoringInstance} {X R : List ℕ} {code p col : ℕ}
    (hR_nodup : R.Nodup) :
    mhePreWeight x X R code p col =
      ∑ w ∈ R.toFinset, if x.precolorAt w = some col then partDeg x.graph X code w p else 0 := by
  unfold mhePreWeight
  rw [sum_map_eq_sum_toFinset_nodup (hR_nodup.filter _), ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext w
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]

private theorem mhePreWeight_le {x : HappyColoringInstance} {X R : List ℕ} {code p col : ℕ} :
    mhePreWeight x X R code p col ≤ X.length * R.length := by
  unfold mhePreWeight
  calc ((R.filter fun w => decide (x.precolorAt w = some col)).map fun w =>
          partDeg x.graph X code w p).sum
      ≤ ((R.filter fun w => decide (x.precolorAt w = some col)).map fun _ => X.length).sum :=
        List.sum_le_sum fun w _ => partDeg_le_length _ _ _ _ _
    _ = (R.filter fun w => decide (x.precolorAt w = some col)).length * X.length := by
        simp [List.sum_replicate]
    _ ≤ R.length * X.length := Nat.mul_le_mul_right _ (List.length_filter_le _ _)
    _ = X.length * R.length := Nat.mul_comm _ _

theorem mhePreCrossScore_eq_sum_parts {x : HappyColoringInstance} {X R : List ℕ}
    {code : ℕ} (hd : 0 < X.length) (hX_nodup : X.Nodup) (hR_nodup : R.Nodup)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hRV : ∀ w ∈ R, w ∈ x.graph.vertices)
    (hdisj : ∀ u ∈ X, u ∉ R)
    (hR_pre : ∀ w ∈ R, (x.precolorAt w).isSome = true)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors)
    (hext : x.ExtendsPrecoloring c)
    (φ : ℕ → Fin x.numColors)
    (hφ_at : ∀ i (hi : i < X.length),
      φ (partOf X.length code i) =
        c ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩) :
    ((happyEdges x.graph.induced c).filter (edgeCross X R)).card =
      ∑ p ∈ (activeParts X.length code).toFinset, mhePreWeight x X R code p (φ p).1 := by
  classical
  have hpos : 0 < x.numColors := by
    have h0 : X.getD 0 0 ∈ x.graph.vertices :=
      hXV _ (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
    exact Fin.pos (c ⟨X.getD 0 0, h0⟩)
  let fc : ℕ → Fin x.numColors := fun v =>
    if hv : v ∈ x.graph.vertices then c ⟨v, hv⟩ else ⟨0, hpos⟩
  have hfc : ∀ v (hv : v ∈ x.graph.vertices), fc v = c ⟨v, hv⟩ := fun v hv => by
    simp only [fc, hv, ↓reduceDIte]
  rw [card_edgeCross_eq_sum hd hX_nodup hR_nodup hXV hRV hdisj c fc hfc φ
    (fun i hi => by rw [hφ_at i hi, hfc])]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [mhePreWeight_eq_sum hR_nodup]
  refine Finset.sum_congr rfl fun w hw => ?_
  have hwR : w ∈ R := List.mem_toFinset.mp hw
  obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp (hR_pre w hwR)
  have hfcw : (fc w).1 = col := by
    rw [hfc w (hRV w hwR)]
    exact hext ⟨w, hRV w hwR⟩ col hpc
  have hiff : φ p = fc w ↔ x.precolorAt w = some (φ p).1 := by
    rw [hpc, Option.some.injEq]
    constructor
    · intro h; rw [← hfcw, ← h]
    · intro h; exact Fin.ext (by rw [hfcw, h])
  simp only [hiff]

/-- **Upper bound (`mhePreCrossScore_upper`)**: for any valid coloring `c` respecting `code` on
`X` with injective part-color map `φ`, the happy edges crossing between `X` and a precolored list
`R` disjoint from `X` number at most `mhePreCrossScore x X R code`. -/
theorem mhePreCrossScore_upper {x : HappyColoringInstance} {X R : List ℕ} {code : ℕ}
    (hd : 0 < X.length) (hX_nodup : X.Nodup) (hR_nodup : R.Nodup)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hRV : ∀ w ∈ R, w ∈ x.graph.vertices)
    (hdisj : ∀ u ∈ X, u ∉ R)
    (hvalid : validPrecolors x = true)
    (hR_pre : ∀ w ∈ R, (x.precolorAt w).isSome = true)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors)
    (hext : x.ExtendsPrecoloring c)
    (φ : ℕ → Fin x.numColors)
    (hφ_at : ∀ i (hi : i < X.length),
      φ (partOf X.length code i) =
        c ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩)
    (hφ_inj : ∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
      φ p₁ = φ p₂ → p₁ = p₂)
    (hφ_fix : ∀ p ∈ activeParts X.length code, ∀ col,
      mheForced x X code p = some col → (φ p).1 = col) :
    ((happyEdges x.graph.induced c).filter (edgeCross X R)).card ≤
      mhePreCrossScore x X R code := by
  classical
  rw [mhePreCrossScore_eq_sum_parts hd hX_nodup hR_nodup hXV hRV hdisj hR_pre c hext φ hφ_at]
  unfold mhePreCrossScore
  set parts := activeParts X.length code
  set Fixed := mheFixedParts x X code
  set Free := mheFreeParts x X code
  set avail := mheAvailColors x X R code
  have hFix_nodup : Fixed.Nodup := (nodup_activeParts _ _).filter _
  have hFree_nodup : Free.Nodup := (nodup_activeParts _ _).filter _
  have hAvail_nodup : avail.Nodup := (nodup_dedupNat _).filter _
  have hsplit : parts.toFinset = Fixed.toFinset ∪ Free.toFinset := by
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, parts, Fixed, Free, mheFixedParts, mheFreeParts,
      List.mem_filter, Bool.not_eq_true']
    cases (mheForced x X code p).isSome <;> simp
  have hdisj_FF' : Disjoint Fixed.toFinset Free.toFinset := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
    have hb := (List.mem_filter.mp (List.mem_toFinset.mp h2)).2
    simp [ha] at hb
  rw [hsplit, Finset.sum_union hdisj_FF']
  have hbase : (∑ p ∈ Fixed.toFinset, mhePreWeight x X R code p (φ p).1) =
      (Fixed.map fun p => mhePreWeight x X R code p ((mheForced x X code p).getD 0)).sum := by
    rw [sum_map_eq_sum_toFinset_nodup hFix_nodup]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hf := List.mem_filter.mp (List.mem_toFinset.mp hp)
    obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hf.2
    rw [hφ_fix p hf.1 col hcol, hcol, Option.getD_some]
  rw [hbase]
  refine Nat.add_le_add_left ?_ _
  have hfree_eq : (∑ p ∈ Free.toFinset, mhePreWeight x X R code p (φ p).1) =
      ∑ p ∈ Free.toFinset,
        if (φ p).1 ∈ avail then mhePreWeight x X R code p (φ p).1 else 0 := by
    refine Finset.sum_congr rfl fun p hp => ?_
    by_cases hav : (φ p).1 ∈ avail
    · simp only [hav, ↓reduceIte]
    · simp only [hav, ↓reduceIte]
      rw [mhePreWeight_eq_sum hR_nodup]
      refine Finset.sum_eq_zero fun w hw => ?_
      split_ifs with hpc
      · exfalso
        have hwR : w ∈ R := List.mem_toFinset.mp hw
        have hmem_preR : (φ p).1 ∈ dedupNat (R.map fun w => (x.precolorAt w).getD 0) := by
          rw [mem_dedupNat, List.mem_map]
          exact ⟨w, hwR, by rw [hpc, Option.getD_some]⟩
        apply hav
        unfold avail mheAvailColors
        rw [List.mem_filter, List.all_eq_true]
        refine ⟨hmem_preR, fun q hq => ?_⟩
        simp only [decide_eq_true_eq]
        intro hfq
        have hq_parts : q ∈ parts := (List.mem_filter.mp hq).1
        have hp_parts : p ∈ parts := (List.mem_filter.mp (List.mem_toFinset.mp hp)).1
        have hφq : (φ q).1 = (φ p).1 := hφ_fix q hq_parts (φ p).1 hfq
        have hqp : q = p := hφ_inj q hq_parts p hp_parts (Fin.ext hφq)
        exact Finset.disjoint_left.mp hdisj_FF' (List.mem_toFinset.mpr hq) (hqp ▸ hp)
      · rfl
  rw [hfree_eq]
  have hvp := (validPrecolors_eq_true_iff x).mp hvalid
  refine optPartColors_upper (forced := mheForced x X code)
    (W := mhePreWeight x X R code) (rectWeights := mheRectWeights x X R code)
    hFix_nodup hFree_nodup hAvail_nodup
    (fun p hp hfree => Finset.disjoint_left.mp hdisj_FF'
      (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hfree))
    (fun p hp => by
      obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hp).2
      obtain ⟨i, hi, _, hpc⟩ := mheForced_of_mem hcol
      have hXi : X.getD i 0 ∈ x.graph.vertices :=
        hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
      exact ⟨col, hvp.2 _ hXi col hpc, hcol⟩)
    (fun c hc => by
      have hc' := mem_dedupNat.mp (List.mem_filter.mp hc).1
      obtain ⟨w, hwR, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp (hR_pre w hwR)
      rw [hpc, Option.getD_some]
      exact hvp.2 w (hRV w hwR) col hpc)
    (fun p hp col hforc hmem => by
      have hall := List.all_eq_true.mp (List.mem_filter.mp hmem).2 p hp
      exact absurd hforc (of_decide_eq_true hall))
    (fun _ _ _ _ => mhePreWeight_le)
    (fun r hr j hj => getD_flatMap_map Free avail (mhePreWeight x X R code) r j hr hj 0 0)
    (fun p₁ hp₁ p₂ hp₂ heq => by
      have hp1 : p₁ ∈ parts := by
        rcases List.mem_append.mp hp₁ with h | h <;> exact (List.mem_filter.mp h).1
      have hp2 : p₂ ∈ parts := by
        rcases List.mem_append.mp hp₂ with h | h <;> exact (List.mem_filter.mp h).1
      exact hφ_inj p₁ hp1 p₂ hp2 heq)
    (fun p hp col hforc => hφ_fix p (List.mem_filter.mp hp).1 col hforc)

/-- **Attainment (`mhePreCrossScore_attain`)**: when `mheCodeValid x X code = true`, there exists
an injective part-color assignment `φ : ℕ → Fin x.numColors` on `activeParts X.length code`
matching all forced colors on `X` and attaining `mhePreCrossScore x X R code`. -/
theorem mhePreCrossScore_attain {x : HappyColoringInstance} {X R : List ℕ} {code : ℕ}
    (hd : 0 < X.length) (hR_nodup : R.Nodup)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hRV : ∀ w ∈ R, w ∈ x.graph.vertices)
    (hvalid : validPrecolors x = true)
    (hR_pre : ∀ w ∈ R, (x.precolorAt w).isSome = true)
    (hcode_ok : mheCodeValid x X code = true) :
    ∃ φ : ℕ → Fin x.numColors,
      (∀ p₁ ∈ activeParts X.length code, ∀ p₂ ∈ activeParts X.length code,
        φ p₁ = φ p₂ → p₁ = p₂) ∧
      (∀ i < X.length, ∀ col,
        x.precolorAt (X.getD i 0) = some col → (φ (partOf X.length code i)).1 = col) ∧
      (∑ p ∈ (activeParts X.length code).toFinset, mhePreWeight x X R code p (φ p).1) =
        mhePreCrossScore x X R code := by
  classical
  have hvp := (validPrecolors_eq_true_iff x).mp hvalid
  have hℓpos : 0 < x.numColors := by
    apply hvp.1
    intro hnil
    have h0 : X.getD 0 0 ∈ x.graph.vertices :=
      hXV _ (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
    rw [hnil] at h0; cases h0
  unfold mheCodeValid at hcode_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hcode_ok
  obtain ⟨⟨hlen_le, hpre_ok⟩, hpair_ok⟩ := hcode_ok
  unfold mhePreCrossScore
  set parts := activeParts X.length code
  set Fixed := mheFixedParts x X code
  set Free := mheFreeParts x X code
  set avail := mheAvailColors x X R code
  have hFix_nodup : Fixed.Nodup := (nodup_activeParts _ _).filter _
  have hFree_nodup : Free.Nodup := (nodup_activeParts _ _).filter _
  have hAvail_nodup : avail.Nodup := (nodup_dedupNat _).filter _
  have hsplit : parts.toFinset = Fixed.toFinset ∪ Free.toFinset := by
    ext p
    simp only [Finset.mem_union, List.mem_toFinset, parts, Fixed, Free, mheFixedParts, mheFreeParts,
      List.mem_filter, Bool.not_eq_true']
    cases (mheForced x X code p).isSome <;> simp
  have hdisj_FF' : Disjoint Fixed.toFinset Free.toFinset := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have ha := (List.mem_filter.mp (List.mem_toFinset.mp h1)).2
    have hb := (List.mem_filter.mp (List.mem_toFinset.mp h2)).2
    simp [ha] at hb
  have hlen_FF : Fixed.length + Free.length ≤ x.numColors := by
    have hcard : Fixed.length + Free.length = parts.length := by
      rw [← List.toFinset_card_of_nodup hFix_nodup, ← List.toFinset_card_of_nodup hFree_nodup,
        ← Finset.card_union_of_disjoint hdisj_FF', ← hsplit,
        List.toFinset_card_of_nodup (nodup_activeParts _ _)]
    omega
  obtain ⟨φ, hφ_inj', hφ_fix, hφ_sum⟩ := optPartColors_attain (forced := mheForced x X code)
    (W := mhePreWeight x X R code) (rectWeights := mheRectWeights x X R code)
    hℓpos hFix_nodup hFree_nodup hAvail_nodup
    (fun p hp hfree => Finset.disjoint_left.mp hdisj_FF'
      (List.mem_toFinset.mpr hp) (List.mem_toFinset.mpr hfree))
    hlen_FF
    (fun p hp => by
      obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp (List.mem_filter.mp hp).2
      obtain ⟨i, hi, _, hpc⟩ := mheForced_of_mem hcol
      have hXi : X.getD i 0 ∈ x.graph.vertices :=
        hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
      exact ⟨col, hvp.2 _ hXi col hpc, hcol⟩)
    (fun p₁ hp₁ p₂ hp₂ col hc1 hc2 => by
      by_contra hne
      have hp1 := (List.mem_filter.mp hp₁).1
      have hp2 := (List.mem_filter.mp hp₂).1
      have h := hpair_ok p₁ hp1 p₂ hp2
      simp only [Bool.or_eq_true, decide_eq_true_eq, hne, false_or, hc1, hc2] at h
      exact h rfl)
    (fun c hc => by
      have hc' := mem_dedupNat.mp (List.mem_filter.mp hc).1
      obtain ⟨w, hwR, rfl⟩ := List.mem_map.mp hc'
      obtain ⟨col, hpc⟩ := Option.isSome_iff_exists.mp (hR_pre w hwR)
      rw [hpc, Option.getD_some]
      exact hvp.2 w (hRV w hwR) col hpc)
    (fun p hp col hforc hmem => by
      have hall := List.all_eq_true.mp (List.mem_filter.mp hmem).2 p hp
      exact absurd hforc (of_decide_eq_true hall))
    (fun _ _ _ _ => mhePreWeight_le)
    (fun r hr j hj => getD_flatMap_map Free avail (mhePreWeight x X R code) r j hr hj 0 0)
  have hmem_FF : ∀ p ∈ parts, p ∈ Fixed ++ Free := fun p hp => by
    have : p ∈ Fixed.toFinset ∪ Free.toFinset := hsplit ▸ List.mem_toFinset.mpr hp
    rcases Finset.mem_union.mp this with h | h
    · exact List.mem_append_left _ (List.mem_toFinset.mp h)
    · exact List.mem_append_right _ (List.mem_toFinset.mp h)
  refine ⟨φ, fun p₁ hp₁ p₂ hp₂ heq => hφ_inj' p₁ (hmem_FF p₁ hp₁) p₂ (hmem_FF p₂ hp₂) heq,
    fun i hi col hpc => ?_, ?_⟩
  · have hok := hpre_ok i hi
    rw [hpc, Nat.min_eq_right (partOf_lt hd code i).le] at hok
    have hforc : mheForced x X code (partOf X.length code i) = some col := of_decide_eq_true hok
    have hpF : partOf X.length code i ∈ Fixed :=
      List.mem_filter.mpr ⟨(mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩, by simp [hforc]⟩
    exact hφ_fix _ hpF col hforc
  · rw [hsplit, Finset.sum_union hdisj_FF']
    have hbase : (∑ p ∈ Fixed.toFinset, mhePreWeight x X R code p (φ p).1) =
        (Fixed.map fun p => mhePreWeight x X R code p ((mheForced x X code p).getD 0)).sum := by
      rw [sum_map_eq_sum_toFinset_nodup hFix_nodup]
      refine Finset.sum_congr rfl fun p hp => ?_
      have hf := List.mem_filter.mp (List.mem_toFinset.mp hp)
      obtain ⟨col, hcol⟩ := Option.isSome_iff_exists.mp hf.2
      rw [hφ_fix p (List.mem_toFinset.mp hp) col hcol, hcol, Option.getD_some]
    have hfree_eq : (∑ p ∈ Free.toFinset, mhePreWeight x X R code p (φ p).1) =
        ∑ p ∈ Free.toFinset,
          if (φ p).1 ∈ avail then mhePreWeight x X R code p (φ p).1 else 0 := by
      refine Finset.sum_congr rfl fun p hp => ?_
      by_cases hav : (φ p).1 ∈ avail
      · simp only [hav, ↓reduceIte]
      · simp only [hav, ↓reduceIte]
        rw [mhePreWeight_eq_sum hR_nodup]
        refine Finset.sum_eq_zero fun w hw => ?_
        split_ifs with hpc
        · exfalso
          have hwR : w ∈ R := List.mem_toFinset.mp hw
          have hmem_preR : (φ p).1 ∈ dedupNat (R.map fun w => (x.precolorAt w).getD 0) := by
            rw [mem_dedupNat, List.mem_map]
            exact ⟨w, hwR, by rw [hpc, Option.getD_some]⟩
          apply hav
          unfold avail mheAvailColors
          rw [List.mem_filter, List.all_eq_true]
          refine ⟨hmem_preR, fun q hq => ?_⟩
          simp only [decide_eq_true_eq]
          intro hfq
          have hφq : (φ q).1 = (φ p).1 := hφ_fix q hq (φ p).1 hfq
          have hqp : q = p := hφ_inj' q (List.mem_append_left _ hq)
            p (List.mem_append_right _ (List.mem_toFinset.mp hp)) (Fin.ext hφq)
          exact Finset.disjoint_left.mp hdisj_FF' (List.mem_toFinset.mpr hq) (hqp ▸ hp)
        · rfl
    rw [hbase, hfree_eq, hφ_sum]

/-! ### 3. Polynomial-time computability of shared modulator `MHE` routines -/

theorem computableInPolyTime_activeParts :
    ComputableInPolyTime (fun p : ℕ × ℕ => activeParts p.1 p.2)
      (encPair encUnary encNat) (encList encUnary) := by
  unfold activeParts
  let encP := encPair encUnary encNat
  have hrng : ComputableInPolyTime (fun p : ℕ × ℕ => List.range p.1) encP (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.filterWithInput hrng ?_
  refine ComputableInPolyTime.anyWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_
  let encR := encPair (encPair encP encUnary) encUnary
  have harg : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => (r.1.1, r.2)) encR (encPair encP encUnary) :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _)
  have hpart : ComputableInPolyTime
      (fun r : ((ℕ × ℕ) × ℕ) × ℕ => partOf r.1.1.1 r.1.1.2 r.2) encR encNat :=
    computableInPolyTime_partOf.comp harg
  have hpB : ComputableInPolyTime (fun r : ((ℕ × ℕ) × ℕ) × ℕ => r.1.2) encR encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.decide_eq' hpart hpB

theorem computableInPolyTime_partDeg :
    ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => partDeg q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encGraph (encList encNat)) encNat) (encPair encNat encUnary))
      encUnary := by
  unfold partDeg
  let encQ := encPair (encPair (encPair encGraph (encList encNat)) encNat) (encPair encNat encUnary)
  have hG : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1)
      encQ encGraph :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hw : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
      encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hpU : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
      encQ encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hdU : ComputableInPolyTime (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2.length)
      encQ encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hX
  have hrng : ComputableInPolyTime
      (fun q : ((Graph × List ℕ) × ℕ) × (ℕ × ℕ) => List.range q.1.1.2.length)
      encQ (encList encUnary) :=
    ComputableInPolyTime.range.comp hdU
  refine (ComputableInPolyTime.length_list encUnary).comp
    (ComputableInPolyTime.filterWithInput hrng ?_)
  let encR := encPair encQ encUnary
  have hq : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hiU : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => r.2) encR encUnary :=
    ComputableInPolyTime.snd _ _
  have hpart := computableInPolyTime_partOf.comp
    (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
  have hpB := ComputableInPolyTime.unary_to_binary.comp (hpU.comp hq)
  have hXi : ComputableInPolyTime
      (fun r : (((Graph × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => r.1.1.1.2.getD r.2 0) encR encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
  have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hq) (hw.comp hq) hXi
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hpart hpB) hadj

theorem computableInPolyTime_mheForced :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        mheForced q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encUnary)
      (encOption encNat) := by
  unfold mheForced
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encUnary
  have hx : ComputableInPolyTime (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => q.1.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpU : ComputableInPolyTime (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => q.2)
      encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hrng := ComputableInPolyTime.range.comp hdU
  have hhits : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.2.length).filter fun i =>
          decide (partOf q.1.1.2.length q.1.2 i = q.2) &&
            (q.1.1.1.precolorAt (q.1.1.2.getD i 0)).isSome)
      encQ (encList encUnary) := by
    refine ComputableInPolyTime.filterWithInput hrng ?_
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.1) encR encQ :=
      ComputableInPolyTime.fst _ _
    have hiU : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.2) encR encUnary :=
      ComputableInPolyTime.snd _ _
    have hpart := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
    have hpB := ComputableInPolyTime.unary_to_binary.comp (hpU.comp hq)
    have hXi : ComputableInPolyTime
        (fun r : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => r.1.1.1.2.getD r.2 0)
        encR encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
        (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hpc := computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hXi)
    exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.decide_eq' hpart hpB)
      (ComputableInPolyTime.optionIsSome (encB := encNat) hpc)
  have hemp := (ComputableInPolyTime.listIsEmpty (encA := encUnary) (encL := encList encUnary)).comp
    hhits
  have hhead : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        ((List.range q.1.1.2.length).filter fun i =>
          decide (partOf q.1.1.2.length q.1.2 i = q.2) &&
            (q.1.1.1.precolorAt (q.1.1.2.getD i 0)).isSome).headD 0)
      encQ encUnary :=
    (ComputableInPolyTime.headD (encA := encUnary) (encL := encList encUnary) 0).comp hhits
  have hXhead : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
        q.1.1.2.getD (((List.range q.1.1.2.length).filter fun i =>
          decide (partOf q.1.1.2.length q.1.2 i = q.2) &&
            (q.1.1.1.precolorAt (q.1.1.2.getD i 0)).isSome).headD 0) 0)
      encQ encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hX
      (ComputableInPolyTime.unary_to_binary.comp hhead)
  exact ComputableInPolyTime.ite hemp (ComputableInPolyTime.const none)
    (computableInPolyTime_precolorAt.comp (hx.prod hXhead))

theorem computableInPolyTime_mheCodeValid :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => mheCodeValid q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) encBool := by
  unfold mheCodeValid
  let encQ := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hx : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hX : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.2)
      encQ encNat :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hparts : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => activeParts q.1.2.length q.2)
      encQ (encList encUnary) :=
    computableInPolyTime_activeParts.comp (hdU.prod hcode)
  have h1 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        decide ((activeParts q.1.2.length q.2).length ≤ q.1.1.numColors)) encQ encBool :=
    ComputableInPolyTime.binary_le.comp
      ((ComputableInPolyTime.unary_to_binary.comp
        ((ComputableInPolyTime.length_list encUnary).comp hparts)).prod
        (computableInPolyTime_numColors.comp hx))
  have h2 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        (List.range q.1.2.length).all fun i =>
          match q.1.1.precolorAt (q.1.2.getD i 0) with
          | none => true
          | some col =>
            decide (mheForced q.1.1 q.1.2 q.2 (min q.1.2.length (partOf q.1.2.length q.2 i)) =
              some col))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hdU) ?_
    let encR := encPair encQ encUnary
    have hq : ComputableInPolyTime (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1)
        encR encQ := ComputableInPolyTime.fst _ _
    have hiU : ComputableInPolyTime (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.2)
        encR encUnary := ComputableInPolyTime.snd _ _
    have hXi : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ => r.1.1.2.getD r.2 0) encR encNat :=
      ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
        (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hpc : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          r.1.1.1.precolorAt (r.1.1.2.getD r.2 0)) encR (encOption encNat) :=
      computableInPolyTime_precolorAt.comp ((hx.comp hq).prod hXi)
    have hpartU : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          min r.1.1.2.length (partOf r.1.1.2.length r.1.2 r.2)) encR encUnary :=
      ComputableInPolyTime.binary_min_unary' (hdU.comp hq)
        (computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU))
    have hforc : ComputableInPolyTime
        (fun r : ((HappyColoringInstance × List ℕ) × ℕ) × ℕ =>
          mheForced r.1.1.1 r.1.1.2 r.1.2
            (min r.1.1.2.length (partOf r.1.1.2.length r.1.2 r.2)))
        encR (encOption encNat) :=
      computableInPolyTime_mheForced.comp (hq.prod hpartU)
    exact (ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.optionIsSome (encB := encNat) hpc))
      (ComputableInPolyTime.decide_eq' hforc hpc)).of_enc_eq fun r => by
        dsimp only [Function.comp_apply]
        generalize r.1.1.1.precolorAt (r.1.1.2.getD r.2 0) = o
        cases o <;> simp
  have h3 : ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ =>
        (activeParts q.1.2.length q.2).all fun p₁ =>
          (activeParts q.1.2.length q.2).all fun p₂ =>
            decide (p₁ = p₂) ||
            match mheForced q.1.1 q.1.2 q.2 p₁, mheForced q.1.1 q.1.2 q.2 p₂ with
            | some c₁, some c₂ => decide (c₁ ≠ c₂)
            | _, _ => true)
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hparts ?_
    refine ComputableInPolyTime.allWithInput (hparts.comp (ComputableInPolyTime.fst _ _)) ?_
    let encS := encPair (encPair encQ encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1) encS encQ :=
      (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hp1 : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2) encS encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hp2 : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ => s.2) encS encUnary :=
      ComputableInPolyTime.snd _ _
    have hf1 : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          mheForced s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2) encS (encOption encNat) :=
      computableInPolyTime_mheForced.comp (hq.prod hp1)
    have hf2 : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          mheForced s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2) encS (encOption encNat) :=
      computableInPolyTime_mheForced.comp (hq.prod hp2)
    have hmatch : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × ℕ) × ℕ) × ℕ =>
          match mheForced s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2,
              mheForced s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2 with
          | some c₁, some c₂ => decide (c₁ ≠ c₂)
          | _, _ => true) encS encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.optionIsSome (encB := encNat) hf1)
            (ComputableInPolyTime.optionIsSome (encB := encNat) hf2))
          (ComputableInPolyTime.decide_eq' hf1 hf2))).of_enc_eq fun s => by
            dsimp only [Function.comp_apply]
            generalize mheForced s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.1.2 = o₁
            generalize mheForced s.1.1.1.1 s.1.1.1.2 s.1.1.2 s.2 = o₂
            cases o₁ <;> cases o₂ <;> simp
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.decide_eq' hp1 hp2) hmatch
  exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' h1 h2) h3

theorem computableInPolyTime_mheXXScore :
    ComputableInPolyTime
      (fun q : (Graph × List ℕ) × ℕ => mheXXScore q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph (encList encNat)) encNat) encNat := by
  unfold mheXXScore
  let encQ := encPair (encPair encGraph (encList encNat)) encNat
  have hG : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.1) encQ encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hX : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.1.2) encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime (fun q : (Graph × List ℕ) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hrng := ComputableInPolyTime.range.comp hdU
  refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hrng ?_)
  refine ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_))
  let encS := encPair (encPair encQ encUnary) encUnary
  have hq : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1) encS encQ :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hiU : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.2)
      encS encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hjU : ComputableInPolyTime (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.2)
      encS encUnary :=
    ComputableInPolyTime.snd _ _
  have hlt := ComputableInPolyTime.binary_lt.comp
    ((ComputableInPolyTime.unary_to_binary.comp hiU).prod
      (ComputableInPolyTime.unary_to_binary.comp hjU))
  have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
  have hpj := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hjU)
  have hXi : ComputableInPolyTime
      (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2.getD s.1.2 0) encS encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
  have hXj : ComputableInPolyTime
      (fun s : (((Graph × List ℕ) × ℕ) × ℕ) × ℕ => s.1.1.1.2.getD s.2 0) encS encNat :=
    ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hjU)
  have hadj := Graph.computableInPolyTime_adjBool_comp (hG.comp hq) hXi hXj
  exact ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and' hlt (ComputableInPolyTime.decide_eq' hpi hpj)) hadj

theorem computableInPolyTime_mhePreWeight :
    ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        mhePreWeight q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
        (encList encNat)) encNat) (encPair encUnary encNat)) encNat := by
  unfold mhePreWeight
  let encQ := encPair (encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encNat) (encPair encUnary encNat)
  have hx : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hX : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
  have hR : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hcode : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.1.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hpU : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.1)
      encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hcol : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) => q.2.2)
      encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hfilt : ComputableInPolyTime
      (fun q : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ) =>
        q.1.1.2.filter fun w => decide (q.1.1.1.1.precolorAt w = some q.2.2))
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hR ?_
    have hpc := computableInPolyTime_precolorAt.comp
      ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    exact ComputableInPolyTime.decide_eq' hpc
      ((ComputableInPolyTime.optionSome _).comp (hcol.comp (ComputableInPolyTime.fst _ _)))
  refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hfilt ?_)
  let encS := encPair encQ encNat
  have hq : ComputableInPolyTime
      (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => s.1)
      encS encQ := ComputableInPolyTime.fst _ _
  have hw : ComputableInPolyTime
      (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × (ℕ × ℕ)) × ℕ => s.2)
      encS encNat := ComputableInPolyTime.snd _ _
  have hG := computableInPolyTime_graph.comp (hx.comp hq)
  exact ComputableInPolyTime.unary_to_binary.comp
    (computableInPolyTime_partDeg.comp
      (((hG.prod (hX.comp hq)).prod (hcode.comp hq)).prod (hw.prod (hpU.comp hq))))

private theorem computableInPolyTime_mheFixedParts :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => mheFixedParts q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) (encList encUnary) := by
  unfold mheFixedParts
  let encQ := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hX : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hparts := computableInPolyTime_activeParts.comp
    (((ComputableInPolyTime.length_list encNat).comp hX).prod (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.filterWithInput hparts
    (ComputableInPolyTime.optionIsSome (encB := encNat) computableInPolyTime_mheForced)

private theorem computableInPolyTime_mheFreeParts :
    ComputableInPolyTime
      (fun q : (HappyColoringInstance × List ℕ) × ℕ => mheFreeParts q.1.1 q.1.2 q.2)
      (encPair (encPair encHappyColoringInstance (encList encNat)) encNat) (encList encUnary) := by
  unfold mheFreeParts
  let encQ := encPair (encPair encHappyColoringInstance (encList encNat)) encNat
  have hX : ComputableInPolyTime (fun q : (HappyColoringInstance × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hparts := computableInPolyTime_activeParts.comp
    (((ComputableInPolyTime.length_list encNat).comp hX).prod (ComputableInPolyTime.snd _ _))
  exact ComputableInPolyTime.filterWithInput hparts
    (ComputableInPolyTime.bool_not.comp
      (ComputableInPolyTime.optionIsSome (encB := encNat) computableInPolyTime_mheForced))

private theorem computableInPolyTime_mheAvailColors :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheAvailColors q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        encNat)
      (encList encNat) := by
  unfold mheAvailColors
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encNat
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hR : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd _ _
  have hFixed : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheFixedParts q.1.1.1 q.1.1.2 q.2) encQ (encList encUnary) :=
    (computableInPolyTime_mheFixedParts.comp ((hx.prod hX).prod hcode)).of_enc_eq fun _ => rfl
  have hpreR : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        dedupNat (q.1.2.map fun w => (q.1.1.1.precolorAt w).getD 0)) encQ (encList encNat) := by
    refine computableInPolyTime_dedupNat.comp (ComputableInPolyTime.mapWithInput hR ?_)
    exact ComputableInPolyTime.optionGetDWithInput
      (computableInPolyTime_precolorAt.comp
        ((hx.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _)))
      (ComputableInPolyTime.const 0)
  refine ComputableInPolyTime.filterWithInput hpreR ?_
  refine ComputableInPolyTime.allWithInput (hFixed.comp (ComputableInPolyTime.fst _ _)) ?_
  let encT := encPair (encPair encQ encNat) encUnary
  have hq : ComputableInPolyTime
      (fun t : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => t.1.1)
      encT encQ :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hcol : ComputableInPolyTime
      (fun t : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => t.1.2)
      encT encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hp : ComputableInPolyTime
      (fun t : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ => t.2)
      encT encUnary :=
    ComputableInPolyTime.snd _ _
  have hft : ComputableInPolyTime
      (fun t : ((((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ) × ℕ =>
        mheForced t.1.1.1.1.1 t.1.1.1.1.2 t.1.1.2 t.2) encT (encOption encNat) :=
    (computableInPolyTime_mheForced.comp
      ((((hx.comp hq).prod (hX.comp hq)).prod (hcode.comp hq)).prod hp)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.bool_not.comp
    (ComputableInPolyTime.decide_eq' hft ((ComputableInPolyTime.optionSome _).comp hcol))

private theorem computableInPolyTime_mheRectWeights :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheRectWeights q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        encNat)
      (encList encNat) := by
  unfold mheRectWeights
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encNat
  have hFree : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheFreeParts q.1.1.1 q.1.1.2 q.2) encQ (encList encUnary) :=
    (computableInPolyTime_mheFreeParts.comp
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _))).of_enc_eq fun _ => rfl
  refine ComputableInPolyTime.flatMapWithInput hFree ?_
  refine ComputableInPolyTime.mapWithInput
    (computableInPolyTime_mheAvailColors.comp (ComputableInPolyTime.fst _ _)) ?_
  exact (computableInPolyTime_mhePreWeight.comp
    (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)))).of_enc_eq fun _ => rfl

theorem computableInPolyTime_mhePreCrossScore :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mhePreCrossScore q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        encNat)
      encNat := by
  unfold mhePreCrossScore
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encNat
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hR : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.2) encQ encNat :=
    ComputableInPolyTime.snd _ _
  have hFixed : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheFixedParts q.1.1.1 q.1.1.2 q.2) encQ (encList encUnary) :=
    (computableInPolyTime_mheFixedParts.comp ((hx.prod hX).prod hcode)).of_enc_eq fun _ => rfl
  have hFree : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheFreeParts q.1.1.1 q.1.1.2 q.2) encQ (encList encUnary) :=
    (computableInPolyTime_mheFreeParts.comp ((hx.prod hX).prod hcode)).of_enc_eq fun _ => rfl
  have havail : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mheAvailColors q.1.1.1 q.1.1.2 q.1.2 q.2) encQ (encList encNat) :=
    computableInPolyTime_mheAvailColors
  have hbaseFixed : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        ((mheFixedParts q.1.1.1 q.1.1.2 q.2).map fun p =>
          mhePreWeight q.1.1.1 q.1.1.2 q.1.2 q.2 p
            ((mheForced q.1.1.1 q.1.1.2 q.2 p).getD 0)).sum) encQ encNat := by
    refine ComputableInPolyTime.binary_sum.comp (ComputableInPolyTime.mapWithInput hFixed ?_)
    have hq : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ => s.1)
        (encPair encQ encUnary) encQ := ComputableInPolyTime.fst _ _
    have hp : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ => s.2)
        (encPair encQ encUnary) encUnary := ComputableInPolyTime.snd _ _
    have hforc : ComputableInPolyTime
        (fun s : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ =>
          mheForced s.1.1.1.1 s.1.1.1.2 s.1.2 s.2)
        (encPair encQ encUnary) (encOption encNat) :=
      (computableInPolyTime_mheForced.comp
        ((((hx.comp hq).prod (hX.comp hq)).prod (hcode.comp hq)).prod hp)).of_enc_eq fun _ => rfl
    have hfcol := ComputableInPolyTime.optionGetDWithInput hforc (ComputableInPolyTime.const 0)
    exact (computableInPolyTime_mhePreWeight.comp (hq.prod (hp.prod hfcol))).of_enc_eq fun _ => rfl
  have hM : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.1.2.length * q.1.2.length)
      encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp
      (ComputableInPolyTime.unary_mul' ((ComputableInPolyTime.length_list encNat).comp hX)
        ((ComputableInPolyTime.length_list encNat).comp hR))
  have hmatch : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        maxMatchingRect q.1.1.1.numColors (mheFixedParts q.1.1.1 q.1.1.2 q.2).length
          (mheFreeParts q.1.1.1 q.1.1.2 q.2).length
          (mheAvailColors q.1.1.1 q.1.1.2 q.1.2 q.2).length
          (q.1.1.2.length * q.1.2.length) (mheRectWeights q.1.1.1 q.1.1.2 q.1.2 q.2))
      encQ encNat :=
    (computableInPolyTime_maxMatchingRect.comp
      ((((computableInPolyTime_numColors.comp hx).prod
        ((ComputableInPolyTime.length_list encUnary).comp hFixed)).prod
        (((ComputableInPolyTime.length_list encUnary).comp hFree).prod
          ((ComputableInPolyTime.length_list encNat).comp havail))).prod
        (hM.prod computableInPolyTime_mheRectWeights))).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.binary_add' hbaseFixed hmatch).of_enc_eq fun _ => rfl

end

end Papers.arxiv_1708_03853
