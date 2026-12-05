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
public import Papers.arxiv_1708_03853.ModulatorMHE
public import Papers.arxiv_1708_03853.VertexCoverMHVHelpers

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option

/-!
# Case-A Subroutine for Theorem 3 (MHV by Clique Modulator)

This module encapsulates Case A of the clique-modulator `MHV` algorithm (`CliqueModulatorMHV.lean`,
Theorem 3 of Misra–Reddy `arXiv:1708.03853`): searching behaviors `(code, mask)` on a clique
modulator `X` when no vertex in the clique complement `C = V \ X` is happy.

## Main definitions

* `Papers.arxiv_1708_03853.mhvCliqueTryA`: budgeted Case-A behavior search on `(x, X, C, B)`.

## Main results

* `Papers.arxiv_1708_03853.mhvCliqueTryA_sound`: any accepted Case-A behavior yields a valid
  coloring with at least `x.target` happy vertices.
* `Papers.arxiv_1708_03853.mhvCliqueTryA_complete_of_no_clique_happy`: any valid coloring with
  at least `x.target` happy vertices and no happy vertex in `C` is detected by `mhvCliqueTryA`.
* `Papers.arxiv_1708_03853.computableInPolyTime_mhvCliqueTryA`.

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017), Theorem 3.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 1. Case-A validity, score, and budgeted search -/

private def mhvCliqueValidA (x : HappyColoringInstance) (X C : List ℕ)
    (code mask : ℕ) : Bool :=
  let d := X.length
  let parts := activeParts d code
  decide (parts.length ≤ x.numColors) &&
  ((List.range d).all fun i =>
    !bitAt mask i ||
    (List.range d).all fun j =>
      !x.graph.adjBool (X.getD i 0) (X.getD j 0) ||
      decide (partOf d code j = partOf d code i)) &&
  (C.all fun w =>
    (List.range d).all fun i =>
      (List.range d).all fun j =>
        !(bitAt mask i && bitAt mask j &&
          x.graph.adjBool w (X.getD i 0) && x.graph.adjBool w (X.getD j 0)) ||
        decide (partOf d code i = partOf d code j)) &&
  (parts.all fun p =>
    (mhvPartPrecolors x X C code mask p).all fun col =>
      decide (mhvForced x X C code mask p = some col)) &&
  (parts.all fun p₁ => parts.all fun p₂ =>
    decide (p₁ = p₂) ||
    match mhvForced x X C code mask p₁, mhvForced x X C code mask p₂ with
    | some c₁, some c₂ => decide (c₁ ≠ c₂)
    | _, _ => true)

private def mhvCliqueScoreA (X : List ℕ) (mask : ℕ) : ℕ :=
  ((List.range X.length).filter fun i => bitAt mask i).length

/-- Case-A search over all `(code, mask)` behaviors on modulator `X` within budget `B`. -/
def mhvCliqueTryA (x : HappyColoringInstance) (X C : List ℕ) (B : ℕ) : Bool :=
  let d := X.length
  let pow2 := 2 ^ d
  (List.range (min B (d ^ d * pow2))).any fun idx =>
    let code := idx / pow2
    let mask := idx % pow2
    mhvCliqueValidA x X C code mask && decide (x.target ≤ mhvCliqueScoreA X mask)

/-! ### 2. Soundness and completeness of `mhvCliqueTryA` -/

theorem mhvCliqueTryA_sound {x : HappyColoringInstance} {X C : List ℕ} {B : ℕ}
    (hd : 0 < X.length) (hvp : validPrecolors x = true)
    (hX_nodup : X.Nodup) (hXV : ∀ u ∈ X, u ∈ x.graph.vertices)
    (hCV : ∀ w ∈ C, w ∈ x.graph.vertices)
    (hmemC : ∀ v ∈ x.graph.vertices, v ∉ X → v ∈ C)
    (hB : X.length ^ X.length * 2 ^ X.length ≤ B)
    (hok : mhvCliqueTryA x X C B = true) :
    x ∈ MaxHappyVertices := by
  classical
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  have hℓpos : 0 < x.numColors := by
    apply hvp'.1
    intro hnil
    have h0 := hXV (X.getD 0 0)
      (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
    rw [hnil] at h0; cases h0
  unfold mhvCliqueTryA at hok
  dsimp only at hok
  rw [Nat.min_eq_right hB, List.any_eq_true] at hok
  obtain ⟨idx, _, hpair⟩ := hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpair
  set code := idx / 2 ^ X.length
  set mask := idx % 2 ^ X.length
  obtain ⟨hval, htarget⟩ := hpair
  unfold mhvCliqueValidA at hval
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_true_eq, List.all_eq_true, List.mem_range] at hval
  obtain ⟨⟨⟨⟨hlen_le, hX_int⟩, hY_disj⟩, hforc_ok⟩, hpair_ok⟩ := hval
  set parts := activeParts X.length code
  obtain ⟨φ, _, hφ_fix, _⟩ := mhvIpScore_attain (x := x) (X := X) (I := C) (Ip := [])
    (code := code) (mask := mask) hℓpos hvp'.2 hXV hCV (fun _ h => by cases h)
    (fun _ h => by cases h) hlen_le
    (fun p₁ hp₁ p₂ hp₂ hne c₁ c₂ hc₁ hc₂ => by
      have h := hpair_ok p₁ hp₁ p₂ hp₂
      simp only [hne, false_or, hc₁, hc₂, decide_eq_true_eq] at h
      exact h)
  let fc : ℕ → Fin x.numColors := fun v =>
    if v ∈ X then φ (partOf X.length code (X.idxOf v))
    else
      match x.precolorAt v with
      | some col => if hlt : col < x.numColors then ⟨col, hlt⟩ else ⟨0, hℓpos⟩
      | none =>
        let yHits := (List.range X.length).filter fun i =>
          bitAt mask i && x.graph.adjBool v (X.getD i 0)
        if !yHits.isEmpty then φ (partOf X.length code (yHits.headD 0)) else ⟨0, hℓpos⟩
  let c : {v // v ∈ x.graph.vertices} → Fin x.numColors := fun v => fc v.1
  have hfc_X : ∀ i (hi : i < X.length), fc (X.getD i 0) = φ (partOf X.length code i) := by
    intro i hi
    have hmem : X.getD i 0 ∈ X := by
      rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi
    have hidx : X.idxOf (X.getD i 0) = i := by
      rw [list_getD_eq_getElem _ _ _ hi]
      exact List.Nodup.idxOf_getElem hX_nodup i hi
    simp only [fc, hmem, ↓reduceIte, hidx]
  have hext : x.ExtendsPrecoloring c := by
    intro v col hpc
    change (fc v.1).1 = col
    by_cases hvX : v.1 ∈ X
    · obtain ⟨i, hi, hXi⟩ := List.mem_iff_getElem.mp hvX
      have hget : X.getD i 0 = v.1 := by rw [list_getD_eq_getElem _ _ _ hi, hXi]
      rw [← hget, hfc_X i hi]
      have hpmem : partOf X.length code i ∈ parts :=
        (mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩
      have hcol_mem : col ∈ mhvPartPrecolors x X C code mask (partOf X.length code i) :=
        mem_mhvPartPrecolors_iff.mpr (Or.inl ⟨i, hi, rfl, hget ▸ hpc⟩)
      have hforc : mhvForced x X C code mask (partOf X.length code i) = some col :=
        hforc_ok _ hpmem col hcol_mem
      exact hφ_fix _ hpmem col hforc
    · have hlt : col < x.numColors := hvp'.2 v.1 v.2 col hpc
      simp only [fc, hvX, ↓reduceIte, hpc, hlt, ↓reduceDIte]
  refine ⟨c, hext, ?_⟩
  let setY : Finset {v // v ∈ x.graph.vertices} :=
    Finset.univ.filter fun v => ∃ i < X.length, bitAt mask i = true ∧ X.getD i 0 = v.1
  have hY_hap : setY ⊆ happyVertices x.graph.induced c := by
    intro v hv
    obtain ⟨i, hi, hbi, hXi⟩ := (Finset.mem_filter.mp hv).2
    rw [mem_happyVertices]
    intro u hadj
    have hadjG : x.graph.toSimpleGraph.Adj v.1 u.1 := Graph.induced_adj.mp hadj
    have hcv : c v = φ (partOf X.length code i) := by
      change fc v.1 = _; rw [← hXi, hfc_X i hi]
    rw [hcv]
    change fc u.1 = φ (partOf X.length code i)
    by_cases huX : u.1 ∈ X
    · obtain ⟨j, hj, hXj⟩ := List.mem_iff_getElem.mp huX
      have hgetJ : X.getD j 0 = u.1 := by rw [list_getD_eq_getElem _ _ _ hj, hXj]
      rw [← hgetJ, hfc_X j hj]
      have hadjB : x.graph.adjBool (X.getD i 0) (X.getD j 0) = true :=
        (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hXi, hgetJ]; exact hadjG)
      rcases hX_int i hi with hnot | hall
      · exact absurd hbi (by simp [hnot])
      · rcases hall j hj with hna | hpeq
        · exact absurd hadjB (by rw [hna]; decide)
        · exact congrArg φ hpeq
    · have huC : u.1 ∈ C := hmemC u.1 u.2 huX
      have hadjB : x.graph.adjBool u.1 (X.getD i 0) = true :=
        (x.graph.adjBool_eq_true_iff _ _).mpr (by rw [hXi]; exact hadjG.symm)
      cases hpc : x.precolorAt u.1 with
      | some col =>
        have hlt : col < x.numColors := hvp'.2 u.1 u.2 col hpc
        simp only [fc, huX, ↓reduceIte, hpc, hlt, ↓reduceDIte]
        have hpmem : partOf X.length code i ∈ parts :=
          (mem_activeParts_iff hd).mpr ⟨i, hi, rfl⟩
        have hcol_mem : col ∈ mhvPartPrecolors x X C code mask (partOf X.length code i) :=
          mem_mhvPartPrecolors_iff.mpr (Or.inr ⟨u.1, huC, hpc, i, hi, hbi, rfl, hadjB⟩)
        have hforc : mhvForced x X C code mask (partOf X.length code i) = some col :=
          hforc_ok _ hpmem col hcol_mem
        exact Fin.ext (hφ_fix _ hpmem col hforc).symm
      | none =>
        set yHits := (List.range X.length).filter fun j =>
          bitAt mask j && x.graph.adjBool u.1 (X.getD j 0)
        have hi_hit : i ∈ yHits := by
          rw [List.mem_filter, List.mem_range]
          exact ⟨hi, by simp only [hbi, hadjB, Bool.and_self]⟩
        have hne : yHits.isEmpty = false :=
          List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hi_hit)
        have hhead_mem : yHits.headD 0 ∈ yHits := by
          cases hy : yHits with
          | nil => simp [hy] at hne
          | cons a t => simp
        have hf := List.mem_filter.mp hhead_mem
        have hj : yHits.headD 0 < X.length := List.mem_range.mp hf.1
        have hbj : bitAt mask (yHits.headD 0) = true := (Bool.and_eq_true_iff.mp hf.2).1
        have hadjJ : x.graph.adjBool u.1 (X.getD (yHits.headD 0) 0) = true :=
          (Bool.and_eq_true_iff.mp hf.2).2
        have hpeq : partOf X.length code (yHits.headD 0) = partOf X.length code i := by
          rcases hY_disj u.1 huC (yHits.headD 0) hj i hi with hnot | hpeq
          · exfalso
            have ht : (bitAt mask (yHits.headD 0) && bitAt mask i &&
                x.graph.adjBool u.1 (X.getD (yHits.headD 0) 0) &&
                x.graph.adjBool u.1 (X.getD i 0)) = true := by
              simp only [hbj, hbi, hadjJ, hadjB, Bool.and_self]
            rw [ht] at hnot; cases hnot
          · exact hpeq
        simp only [fc, huX, ↓reduceIte, hpc]
        change (if !yHits.isEmpty then φ (partOf X.length code (yHits.headD 0)) else _) = _
        simp only [hne, Bool.not_false, ↓reduceIte, hpeq]
  have hcardY : setY.card = mhvCliqueScoreA X mask := by
    unfold mhvCliqueScoreA
    rw [← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
    symm
    refine Finset.card_bij
      (fun i hi =>
        let hlt := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hi)).1
        ⟨X.getD i 0, hXV _ (by
          rw [list_getD_eq_getElem _ _ _ hlt]; exact List.getElem_mem hlt)⟩) ?_ ?_ ?_
    · intro i hi
      have hf := List.mem_filter.mp (List.mem_toFinset.mp hi)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, i, List.mem_range.mp hf.1, hf.2, rfl⟩
    · intro i₁ h₁ i₂ h₂ heq
      have hlt1 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h₁)).1
      have hlt2 := List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp h₂)).1
      have hv : X.getD i₁ 0 = X.getD i₂ 0 := congrArg Subtype.val heq
      rw [list_getD_eq_getElem _ _ _ hlt1, list_getD_eq_getElem _ _ _ hlt2] at hv
      exact (List.Nodup.getElem_inj_iff hX_nodup).mp hv
    · intro v hv
      obtain ⟨i, hi, hbi, hXi⟩ := (Finset.mem_filter.mp hv).2
      exact ⟨i, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hbi⟩),
        Subtype.ext hXi⟩
  have hle := Finset.card_le_card hY_hap
  rw [card_happyVertices, hcardY] at hle
  omega

theorem mhvCliqueTryA_complete_of_no_clique_happy {x : HappyColoringInstance} {X C : List ℕ}
    {B : ℕ} (hd : 0 < X.length) (hvp : validPrecolors x = true)
    (hXV : ∀ u ∈ X, u ∈ x.graph.vertices) (hCV : ∀ w ∈ C, w ∈ x.graph.vertices)
    (hmemC : ∀ v ∈ x.graph.vertices, v ∉ X → v ∈ C)
    (hB : X.length ^ X.length * 2 ^ X.length ≤ B)
    (c : {v // v ∈ x.graph.vertices} → Fin x.numColors) (hext : x.ExtendsPrecoloring c)
    (hcnt : x.target ≤ happyVertexCount x.graph.induced c)
    (hnoC : ∀ v : {v // v ∈ x.graph.vertices}, v.1 ∈ C → ¬ IsHappyVertex x.graph.induced c v) :
    mhvCliqueTryA x X C B = true := by
  classical
  have hvp' := (validPrecolors_eq_true_iff x).mp hvp
  have hℓpos : 0 < x.numColors := by
    apply hvp'.1
    intro hnil
    have h0 := hXV (X.getD 0 0)
      (by rw [list_getD_eq_getElem _ _ _ hd]; exact List.getElem_mem hd)
    rw [hnil] at h0; cases h0
  let fc : ℕ → Fin x.numColors := fun v =>
    if hv : v ∈ x.graph.vertices then c ⟨v, hv⟩ else ⟨0, hℓpos⟩
  obtain ⟨code, hcode_lt, hcode_eq⟩ := exists_code_for_coloring hd fc
  obtain ⟨mask, hmask_lt, hmask_iff⟩ := exists_mask_for_pred X.length fun i =>
    ∃ hi : i < X.length,
      IsHappyVertex x.graph.induced c
        ⟨X.getD i 0, hXV _ (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩
  have hcode_c : ∀ i (hi : i < X.length) j (hj : j < X.length),
      partOf X.length code i = partOf X.length code j ↔
        c ⟨X.getD i 0, hXV _ (by
          rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ =
        c ⟨X.getD j 0, hXV _ (by
          rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)⟩ := by
    intro i hi j hj
    have h1 := hXV (X.getD i 0)
      (by rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)
    have h2 := hXV (X.getD j 0)
      (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
    simpa only [fc, h1, h2, ↓reduceDIte] using hcode_eq i hi j hj
  obtain ⟨_, φ, hφ_at, hφ_inj, _⟩ := mheCodeValid_of_coloring hd hXV c hext hcode_c
  set parts := activeParts X.length code
  have hpre_eq : ∀ p ∈ parts, ∀ col ∈ mhvPartPrecolors x X C code mask p, col = (φ p).1 := by
    intro p _ col hcol
    rcases mem_mhvPartPrecolors_iff.mp hcol with
      ⟨i, hi, rfl, hpc⟩ | ⟨w, hwC, hpc, i, hi, hbi, rfl, hadjB⟩
    · rw [hφ_at i hi]; exact (hext _ col hpc).symm
    · obtain ⟨_, hYhap⟩ := (hmask_iff i hi).mp hbi
      have hadjG : x.graph.toSimpleGraph.Adj (X.getD i 0) w :=
        ((x.graph.adjBool_eq_true_iff _ _).mp hadjB).symm
      have hce := hYhap ⟨w, hCV w hwC⟩ (Graph.induced_adj.mpr hadjG)
      rw [hφ_at i hi, ← hce]
      exact (hext ⟨w, hCV w hwC⟩ col hpc).symm
  have hφ_fix : ∀ p ∈ parts, ∀ col, mhvForced x X C code mask p = some col → (φ p).1 = col :=
    fun p hp col hforc => (hpre_eq p hp col (mhvForced_of_mem hforc)).symm
  have hlen_parts : parts.length ≤ x.numColors := by
    have hinj : Set.InjOn φ (parts.toFinset : Set ℕ) := fun p₁ h₁ p₂ h₂ heq =>
      hφ_inj p₁ (List.mem_toFinset.mp h₁) p₂ (List.mem_toFinset.mp h₂) heq
    calc parts.length = parts.toFinset.card :=
          (List.toFinset_card_of_nodup (nodup_activeParts _ _)).symm
      _ = (parts.toFinset.image φ).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ Finset.univ.card := Finset.card_le_univ _
      _ = x.numColors := Fintype.card_fin _
  have hvalA : mhvCliqueValidA x X C code mask = true := by
    unfold mhvCliqueValidA
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      decide_eq_true_eq, List.all_eq_true, List.mem_range]
    refine ⟨⟨⟨⟨hlen_parts, fun i hi => ?_⟩, fun w hwC i hi j hj => ?_⟩,
      fun p hp col hcol => ?_⟩, fun p₁ hp₁ p₂ hp₂ => ?_⟩
    · by_cases hbi : bitAt mask i = true
      · right
        intro j hj
        by_cases hadj : x.graph.adjBool (X.getD i 0) (X.getD j 0) = true
        · right
          obtain ⟨_, hYhap⟩ := (hmask_iff i hi).mp hbi
          have hjX := hXV (X.getD j 0)
            (by rw [list_getD_eq_getElem _ _ _ hj]; exact List.getElem_mem hj)
          have hce := hYhap ⟨X.getD j 0, hjX⟩
            (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hadj))
          exact (hcode_c j hj i hi).mpr hce
        · exact Or.inl (Bool.eq_false_iff.mpr hadj)
      · exact Or.inl (Bool.eq_false_iff.mpr hbi)
    · by_cases hall : (bitAt mask i && bitAt mask j &&
          x.graph.adjBool w (X.getD i 0) && x.graph.adjBool w (X.getD j 0)) = true
      · right
        simp only [Bool.and_eq_true] at hall
        obtain ⟨_, hYi⟩ := (hmask_iff i hi).mp hall.1.1.1
        obtain ⟨_, hYj⟩ := (hmask_iff j hj).mp hall.1.1.2
        have hci := hYi ⟨w, hCV w hwC⟩
          (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hall.1.2).symm)
        have hcj := hYj ⟨w, hCV w hwC⟩
          (Graph.induced_adj.mpr ((x.graph.adjBool_eq_true_iff _ _).mp hall.2).symm)
        exact (hcode_c i hi j hj).mpr (hci.symm.trans hcj)
      · exact Or.inl (Bool.eq_false_iff.mpr hall)
    · have hsome : (mhvForced x X C code mask p).isSome = true :=
        mhvForced_isSome_iff.mpr ⟨col, hcol⟩
      obtain ⟨c₀, hc₀⟩ := Option.isSome_iff_exists.mp hsome
      rw [hc₀]
      exact congrArg some ((hφ_fix p hp c₀ hc₀).symm.trans (hpre_eq p hp col hcol).symm)
    · by_cases heqp : p₁ = p₂
      · exact Or.inl heqp
      · right
        cases hf1 : mhvForced x X C code mask p₁ with
        | none => rfl
        | some c₁ =>
          cases hf2 : mhvForced x X C code mask p₂ with
          | none => rfl
          | some c₂ =>
            simp only [decide_eq_true_eq]
            intro hceq
            have h1 := hφ_fix p₁ hp₁ c₁ hf1
            have h2 := hφ_fix p₂ hp₂ c₂ hf2
            exact heqp (hφ_inj p₁ hp₁ p₂ hp₂ (Fin.ext (by omega)))
  have hscore_ge : x.target ≤ mhvCliqueScoreA X mask := by
    unfold mhvCliqueScoreA
    have hle : happyVertexCount x.graph.induced c ≤
        ((List.range X.length).filter fun i => bitAt mask i).length := by
      rw [← card_happyVertices, ← List.toFinset_card_of_nodup (List.nodup_range.filter _)]
      refine Finset.card_le_card_of_injOn (fun v => X.idxOf v.1) ?_ ?_
      · intro v hv
        have hv_hap := mem_happyVertices.mp hv
        have hvX : v.1 ∈ X := by
          by_contra hnot
          exact hnoC v (hmemC v.1 v.2 hnot) hv_hap
        have hi : X.idxOf v.1 < X.length := List.idxOf_lt_length_of_mem hvX
        have hget : X.getD (X.idxOf v.1) 0 = v.1 := by
          rw [list_getD_eq_getElem _ _ _ hi, List.getElem_idxOf hi]
        have hbi : bitAt mask (X.idxOf v.1) = true := (hmask_iff _ hi).mpr
          ⟨hi, by
            have hsub : (⟨X.getD (X.idxOf v.1) 0, hXV _ (by
              rw [list_getD_eq_getElem _ _ _ hi]; exact List.getElem_mem hi)⟩ :
              {v // v ∈ x.graph.vertices}) = v := Subtype.ext hget
            rw [hsub]; exact hv_hap⟩
        exact Finset.mem_coe.mpr (List.mem_toFinset.mpr
          (List.mem_filter.mpr ⟨List.mem_range.mpr hi, hbi⟩))
      · intro v₁ h₁ v₂ h₂ heq
        have hv1 : v₁.1 ∈ X := by
          by_contra hnot; exact hnoC v₁ (hmemC v₁.1 v₁.2 hnot) (mem_happyVertices.mp h₁)
        have hv2 : v₂.1 ∈ X := by
          by_contra hnot; exact hnoC v₂ (hmemC v₂.1 v₂.2 hnot) (mem_happyVertices.mp h₂)
        have hi1 := List.idxOf_lt_length_of_mem hv1
        have hi2 := List.idxOf_lt_length_of_mem hv2
        have h1' : X[X.idxOf v₁.1]'hi1 = v₁.1 := List.getElem_idxOf hi1
        have h2' : X[X.idxOf v₂.1]'hi2 = v₂.1 := List.getElem_idxOf hi2
        exact Subtype.ext (by rw [← h1', ← h2']; simp only [heq])
    omega
  unfold mhvCliqueTryA
  dsimp only
  rw [Nat.min_eq_right hB, List.any_eq_true]
  have hpow2 : 0 < 2 ^ X.length := Nat.two_pow_pos _
  have hdiv : (code * 2 ^ X.length + mask) / 2 ^ X.length = code := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hpow2,
      Nat.div_eq_of_lt hmask_lt, zero_add]
  have hmod : (code * 2 ^ X.length + mask) % 2 ^ X.length = mask := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmask_lt]
  refine ⟨code * 2 ^ X.length + mask, List.mem_range.mpr ?_, ?_⟩
  · have hmul : (code + 1) * 2 ^ X.length ≤ X.length ^ X.length * 2 ^ X.length :=
      Nat.mul_le_mul_right _ hcode_lt
    rw [Nat.succ_mul] at hmul; omega
  · simp only [hdiv, hmod, hvalA, Bool.true_and, decide_eq_true_eq]
    exact hscore_ge

/-! ### 3. Polynomial-time computability of `mhvCliqueTryA` -/

private theorem computableInPolyTime_mhvCliqueValidA :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        mhvCliqueValidA q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        (encPair encNat encNat)) encBool := by
  unfold mhvCliqueValidA
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) (encPair encNat encNat)
  have hx : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.1)
      encQ encHappyColoringInstance :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hX : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
  have hC : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hcode : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.1) encQ encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hmask : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) => q.2.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hrng := ComputableInPolyTime.range.comp hdU
  have hparts := computableInPolyTime_activeParts.comp (hdU.prod hcode)
  have hc1 := ComputableInPolyTime.binary_le.comp
    ((ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encUnary).comp hparts)).prod
      (computableInPolyTime_numColors.comp hx))
  have hc2 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        (List.range q.1.1.2.length).all fun i =>
          !bitAt q.2.2 i ||
          (List.range q.1.1.2.length).all fun j =>
            !q.1.1.1.graph.adjBool (q.1.1.2.getD i 0) (q.1.1.2.getD j 0) ||
            decide (partOf q.1.1.2.length q.2.1 j = partOf q.1.1.2.length q.2.1 i))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hrng ?_
    have hbit := computableInPolyTime_bitAt.comp
      ((hmask.comp (ComputableInPolyTime.fst _ _)).prod (ComputableInPolyTime.snd _ _))
    refine ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hbit)
      (ComputableInPolyTime.allWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_)
    let encS := encPair (encPair encQ encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.1)
        encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hiU : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.2)
        encS encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hjU : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.2)
        encS encUnary := ComputableInPolyTime.snd _ _
    have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hXj := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hjU)
    have hadj := Graph.computableInPolyTime_adjBool_comp
      (computableInPolyTime_graph.comp (hx.comp hq)) hXi hXj
    have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
    have hpj := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hjU)
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.bool_not.comp hadj)
      (ComputableInPolyTime.decide_eq' hpj hpi)
  have hc3 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        q.1.2.all fun w =>
          (List.range q.1.1.2.length).all fun i =>
            (List.range q.1.1.2.length).all fun j =>
              !(bitAt q.2.2 i && bitAt q.2.2 j &&
                q.1.1.1.graph.adjBool w (q.1.1.2.getD i 0) &&
                q.1.1.1.graph.adjBool w (q.1.1.2.getD j 0)) ||
              decide (partOf q.1.1.2.length q.2.1 i = partOf q.1.1.2.length q.2.1 j))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hC ?_
    refine ComputableInPolyTime.allWithInput (hrng.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.allWithInput
      (hrng.comp ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))) ?_
    let encT := encPair (encPair (encPair encQ encNat) encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.1.1) encT encQ :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hw : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.1.2) encT encNat :=
      (ComputableInPolyTime.snd _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _))
    have hiU : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.1.2) encT encUnary :=
      (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hjU : ComputableInPolyTime
        (fun t : (((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) × ℕ =>
          t.2) encT encUnary := ComputableInPolyTime.snd _ _
    have hbi := computableInPolyTime_bitAt.comp ((hmask.comp hq).prod hiU)
    have hbj := computableInPolyTime_bitAt.comp ((hmask.comp hq).prod hjU)
    have hXi := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hiU)
    have hXj := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hX.comp hq)
      (ComputableInPolyTime.unary_to_binary.comp hjU)
    have hG := computableInPolyTime_graph.comp (hx.comp hq)
    have hadji := Graph.computableInPolyTime_adjBool_comp hG hw hXi
    have hadjj := Graph.computableInPolyTime_adjBool_comp hG hw hXj
    have hpi := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hiU)
    have hpj := computableInPolyTime_partOf.comp (((hdU.comp hq).prod (hcode.comp hq)).prod hjU)
    exact ComputableInPolyTime.bool_or'
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hbi hbj) hadji) hadjj))
      (ComputableInPolyTime.decide_eq' hpi hpj)
  have hc4 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        (activeParts q.1.1.2.length q.2.1).all fun p =>
          (mhvPartPrecolors q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p).all fun col =>
            decide (mhvForced q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p = some col))
      encQ encBool := by
    refine ComputableInPolyTime.allWithInput hparts ?_
    refine ComputableInPolyTime.allWithInput computableInPolyTime_mhvPartPrecolors ?_
    exact ComputableInPolyTime.decide_eq'
      (computableInPolyTime_mhvForced.comp (ComputableInPolyTime.fst _ _))
      ((ComputableInPolyTime.optionSome _).comp (ComputableInPolyTime.snd _ _))
  have hc5 : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ) =>
        (activeParts q.1.1.2.length q.2.1).all fun p₁ =>
          (activeParts q.1.1.2.length q.2.1).all fun p₂ =>
            decide (p₁ = p₂) ||
            match mhvForced q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p₁,
                mhvForced q.1.1.1 q.1.1.2 q.1.2 q.2.1 q.2.2 p₂ with
            | some c₁, some c₂ => decide (c₁ ≠ c₂)
            | _, _ => true) encQ encBool := by
    refine ComputableInPolyTime.allWithInput hparts ?_
    refine ComputableInPolyTime.allWithInput (hparts.comp (ComputableInPolyTime.fst _ _)) ?_
    let encS := encPair (encPair encQ encUnary) encUnary
    have hq : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.1)
        encS encQ := (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
    have hp1 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.1.2)
        encS encUnary := (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
    have hp2 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ => s.2)
        encS encUnary := ComputableInPolyTime.snd _ _
    have hf1 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2)
        encS (encOption encNat) :=
      computableInPolyTime_mhvForced.comp (hq.prod hp1)
    have hf2 : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.2)
        encS (encOption encNat) :=
      computableInPolyTime_mhvForced.comp (hq.prod hp2)
    have hmatch : ComputableInPolyTime
        (fun s : ((((HappyColoringInstance × List ℕ) × List ℕ) × (ℕ × ℕ)) × ℕ) × ℕ =>
          match mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2,
              mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.2 with
          | some c₁, some c₂ => decide (c₁ ≠ c₂)
          | _, _ => true) encS encBool :=
      (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.bool_and'
          (ComputableInPolyTime.bool_and'
            (ComputableInPolyTime.optionIsSome (encB := encNat) hf1)
            (ComputableInPolyTime.optionIsSome (encB := encNat) hf2))
          (ComputableInPolyTime.decide_eq' hf1 hf2))).of_enc_eq fun s => by
            dsimp only [Function.comp_apply]
            set o₁ := mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.1.2
            set o₂ := mhvForced s.1.1.1.1.1 s.1.1.1.1.2 s.1.1.1.2 s.1.1.2.1 s.1.1.2.2 s.2
            cases o₁ <;> cases o₂ <;> simp
    exact ComputableInPolyTime.bool_or' (ComputableInPolyTime.decide_eq' hp1 hp2) hmatch
  exact (ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hc1 hc2) hc3) hc4)
    hc5).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_mhvCliqueScoreA :
    ComputableInPolyTime (fun q : List ℕ × ℕ => mhvCliqueScoreA q.1 q.2)
      (encPair (encList encNat) encNat) encNat := by
  unfold mhvCliqueScoreA
  refine ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encUnary).comp
      (ComputableInPolyTime.filterWithInput
        (ComputableInPolyTime.range.comp
          ((ComputableInPolyTime.length_list encNat).comp (ComputableInPolyTime.fst _ _))) ?_))
  exact computableInPolyTime_bitAt.comp
    (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)).prod
      (ComputableInPolyTime.snd _ _))

theorem computableInPolyTime_mhvCliqueTryA :
    ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        mhvCliqueTryA q.1.1.1 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encHappyColoringInstance (encList encNat)) (encList encNat))
        encUnary) encBool := by
  unfold mhvCliqueTryA
  let encQ := encPair (encPair (encPair encHappyColoringInstance (encList encNat))
    (encList encNat)) encUnary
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
  have hC : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ => q.2) encQ encUnary :=
    ComputableInPolyTime.snd _ _
  have hdU := (ComputableInPolyTime.length_list encNat).comp hX
  have hdB := ComputableInPolyTime.unary_to_binary.comp hdU
  have hpow2 := ComputableInPolyTime.binary_two_pow.comp hdU
  have hdd2 := ComputableInPolyTime.binary_mul.comp
    ((ComputableInPolyTime.binary_pow' hdB hdU).prod hpow2)
  have hrng : ComputableInPolyTime
      (fun q : ((HappyColoringInstance × List ℕ) × List ℕ) × ℕ =>
        List.range (min q.2 (q.1.1.2.length ^ q.1.1.2.length * 2 ^ q.1.1.2.length)))
      encQ (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp
        (ComputableInPolyTime.binary_min_unary' hB hdd2))).of_enc_eq fun _ => by simp
  refine ComputableInPolyTime.anyWithInput hrng ?_
  let encR := encPair encQ encNat
  have hq : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ => r.1) encR encQ :=
    ComputableInPolyTime.fst _ _
  have hidx : ComputableInPolyTime
      (fun r : (((HappyColoringInstance × List ℕ) × List ℕ) × ℕ) × ℕ => r.2) encR encNat :=
    ComputableInPolyTime.snd _ _
  have hcode := ComputableInPolyTime.binary_div' hidx (hpow2.comp hq)
  have hmask := ComputableInPolyTime.binary_mod' hidx (hpow2.comp hq)
  have hval := (computableInPolyTime_mhvCliqueValidA.comp
    ((((hx.comp hq).prod (hX.comp hq)).prod (hC.comp hq)).prod
      (hcode.prod hmask))).of_enc_eq fun _ => rfl
  have hsc := (computableInPolyTime_mhvCliqueScoreA.comp
    ((hX.comp hq).prod hmask)).of_enc_eq fun _ => rfl
  exact ComputableInPolyTime.bool_and' hval
    (ComputableInPolyTime.binary_le.comp
      ((computableInPolyTime_target.comp (hx.comp hq)).prod hsc))

end

end Papers.arxiv_1708_03853
