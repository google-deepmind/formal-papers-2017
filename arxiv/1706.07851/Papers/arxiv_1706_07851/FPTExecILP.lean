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

public import Papers.arxiv_1706_07851.BinaryILP
public import Papers.arxiv_1706_07851.FPTExecDP
public import Papers.arxiv_1706_07851.SteinitzRuntime

import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Executable Pure-`ℕ` Positive Binary ILP Solver and Padded `KFD` Decider

This module implements the pure-`ℕ` Cramer + Tube-BFS solver `solvePosILP` and the full padded
decision procedure `kfdPadDecide` for `KFD`, proving exact soundness and completeness against
`KFD` at padding `2 ^ ((min x.k x.dag.arcs.length + 1) ^ 2)`.

## Main definitions

* `replaceCol`, `matVecMul`, `inTubeGridBool`, `tubeBFS`, `solvePosILP`.
* `kfdPadDecide`: padded decision procedure for `KFD`.

## Main results

* `solvePosILP_iff`: exact soundness and completeness of `solvePosILP` on full-row-rank binary
  linear systems.
* `kfdPadDecide_iff`: exact soundness and completeness of `kfdPadDecide` at padding
  `2 ^ ((min x.k x.dag.arcs.length + 1) ^ 2)`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset
open scoped Matrix

/-- Replace column `t` of matrix `M` with vector `col`. -/
@[expose] def replaceCol (M : List (List ℕ)) (t : ℕ) (col : List ℕ) : List (List ℕ) :=
  (List.range M.length).map fun i =>
    let row := M.getD i []
    (List.range row.length).map fun c => if c == t then col.getD i 0 else row.getD c 0

/-- Matrix-vector product `A *ᵥ x` in pure `ℕ`. -/
@[expose] def matVecMul (A : List (List ℕ)) (x : List ℕ) : List ℕ :=
  A.map fun row => ((List.range row.length).map fun j => row.getD j 0 * x.getD j 0).sum

/-- Pure-`ℕ` membership test for `InTubeGrid b' M s`. -/
@[expose] def inTubeGridBool (b' : List ℕ) (M : ℕ) (s : List ℕ) : Bool :=
  let r := b'.length
  ((List.range r).all fun i => decide (s.getD i 0 ≤ b'.getD i 0)) &&
    (List.range (M + 1)).any fun t =>
      (List.range r).all fun i =>
        decide (absDiff (M * s.getD i 0) (t * b'.getD i 0) ≤ (r + 1) * M)

theorem inTubeGridBool_le_of_true {b' s : List ℕ} {M : ℕ} (h : inTubeGridBool b' M s = true)
    {i : ℕ} (hi : i < b'.length) : s.getD i 0 ≤ b'.getD i 0 := by
  simp only [inTubeGridBool, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h
  exact h.1 i hi

/-- Pure-`ℕ` Tube-BFS: expands from `0` for `steps` rounds inside `inTubeGridBool b' M`,
capping the visited list at `maxStates`, and tests whether `b'` is reached. -/
@[expose] def tubeBFS (A : List (List ℕ)) (k : ℕ) (b' : List ℕ)
    (M steps maxStates : ℕ) : Bool :=
  let r := b'.length
  let init : List (List ℕ) := [List.replicate r 0]
  let vis := (List.range steps).foldl
    (fun cur _ =>
      let expanded := cur.flatMap fun s =>
        (List.range k).map fun j =>
          (List.range r).map fun i => s.getD i 0 + (A.getD i []).getD j 0
      let filtered := expanded.filter (inTubeGridBool b' M)
      ((cur ++ filtered).eraseDupsBy fun u v => decide (u = v)).take maxStates)
    init
  vis.contains b'

/-- Pure-`ℕ` solver testing whether full-row-rank binary system `L` has a positive integer solution
`w ∈ ℕ_{≥ 1}^k`. -/
@[expose] def solvePosILP (k cap : ℕ) (L : List (ℕ × ℕ)) : Bool :=
  if !(L.all fun e => decide (popcount k e.1 ≤ e.2)) then false
  else
    let r := L.length
    let A := L.map (coeffRow k)
    let b := L.map fun e => e.2 - popcount k e.1
    let perms := allPerms r cap
    let rFact := perms.length
    let B_bound := 2 * k * k * rFact
    (masksOfSize k r cap).any fun cols =>
      let subA := extractCols A cols
      let pD := detPair subA perms
      if pD.1 == pD.2 then false
      else
        let D := absDiff pD.1 pD.2
        let pairs := (List.range k).map fun j =>
          if cols.contains j then
            detPair (replaceCol subA (cols.idxOf j) b) perms
          else (0, 0)
        let signsOk := pairs.all fun p =>
          (decide (pD.2 < pD.1) && decide (p.2 ≤ p.1)) ||
          (decide (pD.1 < pD.2) && decide (p.1 ≤ p.2))
        let num := pairs.map fun p => absDiff p.1 p.2
        let cramerOk := matVecMul A num == b.map (D * ·)
        if !(signsOk && cramerOk) then false
        else
          let ell := num.map fun x => x / D - k * rFact
          let Aell := matVecMul A ell
          let leOk := (List.range r).all fun i => decide (Aell.getD i 0 ≤ b.getD i 0)
          if !leOk then false
          else
            let b' := (List.range r).map fun i => b.getD i 0 - Aell.getD i 0
            let bddOk := b'.all fun x => decide (x ≤ B_bound)
            if !bddOk then false
            else
              let M := min cap (max 1 (b'.foldl max 0))
              tubeBFS A k b' M (min cap B_bound) (cap * cap)

private lemma matVecMul_eq {r k : ℕ} (A : List (List ℕ)) (hAlen : A.length = r)
    (hArow : ∀ i (hi : i < r), (A[i]'(by omega)).length = k)
    (x : List ℕ) (hxlen : x.length = k) (i : Fin r) :
    (matVecMul A x)[i.val]'(by simp [matVecMul, hAlen]) =
      ∑ j : Fin k, (A[i.val]'(by omega))[j.val]'(by rw [hArow i.val i.isLt]; exact j.isLt) *
        x[j.val]'(by omega) := by
  simp only [matVecMul, List.getElem_map, hArow i.val i.isLt]
  have hperm : (Finset.univ : Finset (Fin k)).toList.Perm (List.finRange k) :=
    (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange k)).2 fun _ => by simp
  have hmap_eq : ((List.range k).map fun j => (A[i.val]'(by omega)).getD j 0 * x.getD j 0) =
      (List.finRange k).map fun j : Fin k =>
        (A[i.val]'(by omega))[j.val]'(by rw [hArow i.val i.isLt]; exact j.isLt) *
          x[j.val]'(by omega) := by
    refine List.ext_getElem (by simp) fun j hj1 hj2 => ?_
    have hjlt : j < k := by simpa using hj1
    simp only [List.getElem_map, List.getElem_range, List.getElem_finRange, Fin.val_cast]
    rw [List.getD_eq_getElem _ _ (by rw [hArow i.val i.isLt]; exact hjlt),
      List.getD_eq_getElem _ _ (by omega)]
  rw [hmap_eq, ← (hperm.map _).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma inTubeGridBool_iff {r : ℕ} (b' : List ℕ) (hb'len : b'.length = r) (M : ℕ)
    (s : List ℕ) (hslen : s.length = r) :
    inTubeGridBool b' M s = true ↔
      InTubeGrid (fun i : Fin r => b'[i.val]'(by omega)) M
        (fun i : Fin r => s[i.val]'(by omega)) := by
  simp only [inTubeGridBool, hb'len, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    List.mem_range, decide_eq_true_eq, inTubeGrid_iff]
  constructor
  · rintro ⟨hle, t, ht, hdist⟩
    refine ⟨fun i => ?_, t, by omega, fun i => ?_⟩
    · have hl := hle i.val i.isLt
      rw [List.getD_eq_getElem s 0 (by omega), List.getD_eq_getElem b' 0 (by omega)] at hl
      exact hl
    · have hd := hdist i.val i.isLt
      rw [List.getD_eq_getElem s 0 (by omega), List.getD_eq_getElem b' 0 (by omega),
        absDiff_eq_natAbs] at hd
      exact hd
  · rintro ⟨hle, t, ht, hdist⟩
    refine ⟨fun i hi => ?_, t, by omega, fun i hi => ?_⟩
    · rw [List.getD_eq_getElem s 0 (by omega), List.getD_eq_getElem b' 0 (by omega)]
      exact hle ⟨i, hi⟩
    · rw [List.getD_eq_getElem s 0 (by omega), List.getD_eq_getElem b' 0 (by omega),
        absDiff_eq_natAbs]
      exact hdist ⟨i, hi⟩

private lemma tubeBFS_sound {r k : ℕ} (A : List (List ℕ)) (hAlen : A.length = r)
    (hArow : ∀ i (hi : i < r), (A[i]'(by omega)).length = k)
    (b' : List ℕ) (hb'len : b'.length = r) (M steps maxStates : ℕ)
    (h : tubeBFS A k b' M steps maxStates = true) :
    let AM : Matrix (Fin r) (Fin k) ℕ := fun i j =>
      (A[i.val]'(by omega))[j.val]'(by rw [hArow i.val i.isLt]; exact j.isLt)
    ∃ y : Fin k → ℕ, ∀ i : Fin r, ∑ j : Fin k, AM i j * y j = b'[i.val]'(by omega) := by
  intro AM
  let bf : Fin r → ℕ := fun i => b'[i.val]'(by omega)
  let stepFn : List (List ℕ) → ℕ → List (List ℕ) := fun cur _ =>
    let expanded := cur.flatMap fun s =>
      (List.range k).map fun j =>
        (List.range r).map fun i => s.getD i 0 + (A.getD i []).getD j 0
    let filtered := expanded.filter (inTubeGridBool b' M)
    ((cur ++ filtered).eraseDupsBy fun u v => decide (u = v)).take maxStates
  have hinv : ∀ d, ∀ s ∈ (List.range d).foldl stepFn [List.replicate r 0],
      ∃ hsl : s.length = r, TubeReachable AM bf M d (fun i => s[i.val]'(by omega)) := by
    intro d
    induction d with
    | zero =>
      intro s hs
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hs
      subst hs
      refine ⟨by simp, ?_⟩
      change (fun i : Fin r => (List.replicate r 0)[i.val]) = 0
      ext i; simp
    | succ d ih =>
      intro s hs
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, stepFn] at hs
      have hs1 := (List.eraseDupsBy_sublist _).subset (List.mem_of_mem_take hs)
      rcases List.mem_append.1 hs1 with hprev | hfilt
      · obtain ⟨hsl, htr⟩ := ih s hprev
        exact ⟨hsl, Or.inl htr⟩
      · obtain ⟨hexp, hgrid⟩ := List.mem_filter.1 hfilt
        obtain ⟨s', hs', j, hj, rfl⟩ := by
          simpa only [List.mem_flatMap, List.mem_map, List.mem_range] using hexp
        obtain ⟨hs'l, hs'tr⟩ := ih s' hs'
        have hsl : ((List.range r).map fun i =>
            s'.getD i 0 + (A.getD i []).getD j 0).length = r := by
          simp
        refine ⟨hsl, Or.inr ⟨(inTubeGridBool_iff b' hb'len M _ hsl).1 hgrid,
          fun i => s'[i.val]'(by omega), ⟨j, hj⟩, hs'tr, fun i => ?_⟩⟩
        simp only [List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem s' 0 (by omega), List.getD_eq_getElem A [] (by omega),
          List.getD_eq_getElem _ 0 (by rw [hArow i.val i.isLt]; exact hj)]
  simp only [tubeBFS, hb'len, List.contains_eq_mem, decide_eq_true_eq] at h
  obtain ⟨_, htr⟩ := hinv steps b' h
  exact tubeReachable_sound AM bf M steps htr

private lemma tubeBFS_complete {r k : ℕ} (A : List (List ℕ)) (hAlen : A.length = r)
    (hArow : ∀ i (hi : i < r), (A[i]'(by omega)).length = k)
    (b' : List ℕ) (hb'len : b'.length = r) {M steps maxStates : ℕ}
    (hM : 1 ≤ M) (hmax : (M + 1) * (2 * r + 3) ^ r + 1 ≤ maxStates) :
    let AM : Matrix (Fin r) (Fin k) ℕ := fun i j =>
      (A[i.val]'(by omega))[j.val]'(by rw [hArow i.val i.isLt]; exact j.isLt)
    let bf : Fin r → ℕ := fun i => b'[i.val]'(by omega)
    TubeReachable AM bf M steps bf → tubeBFS A k b' M steps maxStates = true := by
  intro AM bf hreach
  let stepFn : List (List ℕ) → ℕ → List (List ℕ) := fun cur _ =>
    let expanded := cur.flatMap fun s =>
      (List.range k).map fun j =>
        (List.range r).map fun i => s.getD i 0 + (A.getD i []).getD j 0
    let filtered := expanded.filter (inTubeGridBool b' M)
    ((cur ++ filtered).eraseDupsBy fun u v => decide (u = v)).take maxStates
  have hinv : ∀ d,
      (∀ s ∈ (List.range d).foldl stepFn [List.replicate r 0],
        ∃ hsl : s.length = r, s = List.replicate r 0 ∨
          InTubeGrid bf M (fun i : Fin r => s[i.val]'(by omega))) ∧
      (∀ s : Fin r → ℕ, TubeReachable AM bf M d s →
        (List.ofFn s) ∈ (List.range d).foldl stepFn [List.replicate r 0]) := by
    intro d
    induction d with
    | zero =>
      refine ⟨fun s hs => by
        simp only [List.range_zero, List.foldl_nil, List.mem_singleton] at hs
        subst hs
        exact ⟨by simp, Or.inl rfl⟩, fun s hs => ?_⟩
      change s = 0 at hs; subst hs
      simp only [List.range_zero, List.foldl_nil, List.mem_singleton]
      refine List.ext_getElem (by simp) fun i hi1 hi2 => by simp
    | succ d ih =>
      obtain ⟨ih_grid, ih_comp⟩ := ih
      set cur := (List.range d).foldl stepFn [List.replicate r 0]
      let expanded := cur.flatMap fun s =>
        (List.range k).map fun j =>
          (List.range r).map fun i => s.getD i 0 + (A.getD i []).getD j 0
      let filtered := expanded.filter (inTubeGridBool b' M)
      have hall_grid : ∀ s ∈ cur ++ filtered,
          ∃ hsl : s.length = r, s = List.replicate r 0 ∨
            InTubeGrid bf M (fun i : Fin r => s[i.val]'(by omega)) := by
        intro s hs
        rcases List.mem_append.1 hs with h1 | h2
        · exact ih_grid s h1
        · obtain ⟨hexp, hgr⟩ := List.mem_filter.1 h2
          obtain ⟨s', _, j, _, rfl⟩ := by
            simpa only [expanded, List.mem_flatMap, List.mem_map, List.mem_range] using hexp
          have hsl : ((List.range r).map fun i =>
              s'.getD i 0 + (A.getD i []).getD j 0).length = r := by
            simp
          exact ⟨hsl, Or.inr ((inTubeGridBool_iff b' hb'len M _ hsl).1 hgr)⟩
      have hlen_le :
          ((cur ++ filtered).eraseDupsBy fun u v => decide (u = v)).length ≤ maxStates := by
        let ded := (cur ++ filtered).eraseDupsBy fun u v => decide (u = v)
        have hnd : ded.Nodup := List.nodup_eraseDupsBy_eq _
        have hsub : ded.toFinset ⊆
            insert (List.replicate r 0) ((tubeGridFinset bf M).image List.ofFn) := by
          intro s hs
          have hs' := (List.eraseDupsBy_sublist _).subset (List.mem_toFinset.1 hs)
          obtain ⟨hsl, h0 | hgr⟩ := hall_grid s hs'
          · rw [h0]; exact Finset.mem_insert_self _ _
          · refine Finset.mem_insert_of_mem (Finset.mem_image.2
              ⟨fun i : Fin r => s[i.val]'(by omega),
                mem_tubeGridFinset_of_inTubeGrid hM hgr, ?_⟩)
            refine List.ext_getElem (by simp [hsl]) fun i hi1 hi2 => by simp
        calc ded.length
            = ded.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
          _ ≤ (insert (List.replicate r 0) ((tubeGridFinset bf M).image List.ofFn)).card :=
              Finset.card_le_card hsub
          _ ≤ ((tubeGridFinset bf M).image List.ofFn).card + 1 := Finset.card_insert_le _ _
          _ ≤ (tubeGridFinset bf M).card + 1 := Nat.add_le_add_right Finset.card_image_le 1
          _ ≤ (M + 1) * (2 * r + 3) ^ r + 1 :=
              Nat.add_le_add_right (card_tubeGridFinset_le bf M) 1
          _ ≤ maxStates := hmax
      have hfold_eq : (List.range (d + 1)).foldl stepFn [List.replicate r 0] =
          (cur ++ filtered).eraseDupsBy fun u v => decide (u = v) := by
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, stepFn]
        exact List.take_of_length_le hlen_le
      rw [hfold_eq]
      refine ⟨fun s hs => hall_grid s ((List.eraseDupsBy_sublist _).subset hs), fun s hs => ?_⟩
      rw [List.mem_eraseDupsBy_eq]
      rcases hs with hprev | ⟨hgrid, s', j, hs'tr, hstep⟩
      · exact List.mem_append_left _ (ih_comp s hprev)
      · refine List.mem_append_right _ ?_
        refine List.mem_filter.2 ⟨?_, (inTubeGridBool_iff b' hb'len M _ (by simp)).2 (by
          convert hgrid using 1; ext i; simp)⟩
        simp only [expanded, List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨List.ofFn s', ih_comp s' hs'tr, j.val, j.isLt, ?_⟩
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
        have hilt : i < r := by simpa using hi1
        simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
        rw [List.getD_eq_getElem _ 0 (by rw [List.length_ofFn]; exact hilt), List.getElem_ofFn,
          List.getD_eq_getElem A [] (by omega),
          List.getD_eq_getElem _ 0 (by rw [hArow i hilt]; exact j.isLt)]
        exact (hstep ⟨i, hilt⟩).symm
  have hmem := (hinv steps).2 bf hreach
  have hof : List.ofFn bf = b' :=
    List.ext_getElem (by simp [hb'len]) fun i hi1 hi2 => by simp [bf]
  rw [hof] at hmem
  simpa [tubeBFS, hb'len, stepFn, List.contains_eq_mem] using hmem

/-- **Exact soundness and completeness of `solvePosILP`**: for any full-row-rank binary system `L`
with `k ≥ 1` and `cap ≥ 2 ^ ((k + 1) ^ 2)`, `solvePosILP k cap L = true` iff `L` admits a positive
integer solution `w : Fin k → ℕ` (`∀ j, 1 ≤ w j`). -/
theorem solvePosILP_iff {k cap : ℕ} (hk : 1 ≤ k) (hcap : 2 ^ ((k + 1) ^ 2) ≤ cap)
    {L : List (ℕ × ℕ)} (hL : HasFullRowRank k L) :
    solvePosILP k cap L = true ↔
      ∃ w : Fin k → ℕ, (∀ j, 1 ≤ w j) ∧
        (fun j => (w j : ℚ)) ∈ BinSystem.solSet (L.map (toBinEq k)) := by
  classical
  set r := L.length
  have hr_le : r ≤ k := by
    have := LinearIndependent.fintype_card_le_finrank hL
    simpa [Module.finrank_fin_fun, r] using this
  have hcap1 : 2 ^ k ≤ cap :=
    (Nat.pow_le_pow_right (by omega) (by nlinarith)).trans hcap
  have hcap_f : r.factorial ≤ cap :=
    (Nat.factorial_le (by omega)).trans ((factorial_le_two_pow_sq (k + 1)).trans hcap)
  set A := L.map (coeffRow k)
  set b := L.map fun e => e.2 - popcount k e.1
  set perms := allPerms r cap
  have hperms_len : perms.length = r.factorial := allPerms_length hcap_f
  have hAlen : A.length = r := by simp [A, r]
  have hArow : ∀ i (hi : i < r), (A[i]'(by omega)).length = k := fun i hi => by
    simp [A, coeffRow_eq_map]
  have hblen : b.length = r := by simp [b, r]
  let AM : Matrix (Fin r) (Fin k) ℕ := fun i j =>
    (A[i.val]'(by omega))[j.val]'(by rw [hArow i.val i.isLt]; exact j.isLt)
  let AZ : Matrix (Fin r) (Fin k) ℤ := fun i j => (AM i j : ℤ)
  have hAM_eq : ∀ (i : Fin r) (j : Fin k),
      AM i j = if (L[i.val].1).testBit j.val then 1 else 0 := fun i j => by
    simp [AM, A, coeffRow_eq_map]
  have hAM_le1 : ∀ i j, AM i j ≤ 1 := fun i j => by rw [hAM_eq]; split_ifs <;> omega
  have hAZ_le1 : ∀ i j, |AZ i j| ≤ 1 := fun i j => by
    simp only [AZ, hAM_eq]; split_ifs <;> norm_num
  have hpop_eq : ∀ i : Fin r, popcount k L[i.val].1 = ∑ j : Fin k, AM i j := fun i => by
    simp only [popcount_eq_length, hAM_eq]
    have hperm : (Finset.univ : Finset (Fin k)).toList.Perm (List.finRange k) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange k)).2
        fun _ => by simp
    have hrange_fin : List.range k = (List.finRange k).map Fin.val :=
      List.ext_getElem (by simp) fun j hj1 hj2 => by simp
    have h1 : ((List.range k).filter fun j => L[i.val].1.testBit j).length =
        ((List.finRange k).map fun j : Fin k => if L[i.val].1.testBit j.val then 1 else 0).sum := by
      have hgen : ∀ l : List ℕ, ∀ p : ℕ → Bool,
          (l.filter p).length = (l.map fun x => if p x then 1 else 0).sum := by
        intro l p; induction l with
        | nil => simp
        | cons x xs ih => cases hp : p x <;> simp [hp, ih]; omega
      rw [hgen, hrange_fin, List.map_map]
      rfl
    rw [h1, ← (hperm.map _).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  have hshift_iff :
      (∃ w : Fin k → ℕ, (∀ j, 1 ≤ w j) ∧
        (fun j => (w j : ℚ)) ∈ BinSystem.solSet (L.map (toBinEq k))) ↔
      ((∀ e ∈ L, popcount k e.1 ≤ e.2) ∧
        ∃ z : Fin k → ℕ, ∀ i : Fin r, ∑ j : Fin k, AM i j * z j = b[i.val]'(by omega)) := by
    constructor
    · rintro ⟨w, hw1, hwsol⟩
      have hsat : ∀ i : Fin r, ∑ j : Fin k, AM i j * w j = L[i.val].2 := fun i => by
        have h := hwsol (toBinEq k L[i.val]) (List.mem_map.2 ⟨L[i.val], List.getElem_mem _, rfl⟩)
        rw [BinEq.satisfies_iff_sum] at h
        change (∑ j : Fin k, if (toBinEq k L[i.val]).mask j = true then (w j : ℚ) else 0) =
          (L[i.val].2 : ℚ) at h
        have hq : (∑ j : Fin k, (AM i j : ℚ) * (w j : ℚ)) = (L[i.val].2 : ℚ) := by
          rw [← h]; refine Finset.sum_congr rfl fun j _ => ?_
          by_cases hb : L[i.val].1.testBit j.val = true <;> simp [toBinEq_mask, hAM_eq, hb]
        exact_mod_cast hq
      have hpop_le : ∀ e ∈ L, popcount k e.1 ≤ e.2 := by
        intro e he
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
        rw [hpop_eq ⟨i, hi⟩, ← hsat ⟨i, hi⟩]
        exact Finset.sum_le_sum fun j _ => Nat.le_mul_of_pos_right _ (hw1 j)
      refine ⟨hpop_le, fun j => w j - 1, fun i => ?_⟩
      have hsum : ∑ j : Fin k, AM i j * (w j - 1) + ∑ j : Fin k, AM i j = L[i.val].2 := by
        rw [← Finset.sum_add_distrib, ← hsat i]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj1 := hw1 j
        cases hwj : w j with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel, mul_add, mul_one]
      simp only [b, List.getElem_map]
      rw [hpop_eq i]
      omega
    · rintro ⟨hpop_le, z, hz⟩
      refine ⟨fun j => z j + 1, fun j => Nat.succ_pos (z j), fun eq heq => ?_⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 heq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      rw [BinEq.satisfies_iff_sum]
      have hnat : ∑ j : Fin k, AM ⟨i, hi⟩ j * (z j + 1) = L[i].2 := by
        have h1 := hz ⟨i, hi⟩
        simp only [b, List.getElem_map] at h1
        have h2 := hpop_le L[i] (List.getElem_mem hi)
        rw [hpop_eq ⟨i, hi⟩] at h1 h2
        simp only [mul_add, mul_one, Finset.sum_add_distrib, h1]
        omega
      have hq : ((∑ j : Fin k, AM ⟨i, hi⟩ j * (z j + 1) : ℕ) : ℚ) = (L[i].2 : ℚ) := by
        exact_mod_cast hnat
      change (∑ j : Fin k, if (toBinEq k L[i]).mask j = true then ((z j + 1 : ℕ) : ℚ) else 0) =
        (L[i].2 : ℚ)
      rw [← hq, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hb : L[i].1.testBit j.val = true <;> simp [toBinEq_mask, hAM_eq, hb]
  rw [hshift_iff]
  unfold solvePosILP
  by_cases hpop : (L.all fun e => decide (popcount k e.1 ≤ e.2)) = true
  · simp only [hpop, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hpop_all : ∀ e ∈ L, popcount k e.1 ≤ e.2 := by
      simpa only [List.all_eq_true, decide_eq_true_eq] using hpop
    rw [and_iff_right hpop_all]
    change (masksOfSize k r cap).any _ = true ↔ _
    simp only [List.any_eq_true]
    constructor
    · rintro ⟨cols, _, hbody⟩
      split_ifs at hbody with hdet0 hok hle hbdd
      set pD := detPair (extractCols A cols) perms
      set D := absDiff pD.1 pD.2
      set pairs := (List.range k).map fun j =>
        if cols.contains j then detPair (replaceCol (extractCols A cols) (cols.idxOf j) b) perms
        else (0, 0)
      set num := pairs.map fun p => absDiff p.1 p.2
      set ell := num.map fun x => x / D - k * perms.length
      set Aell := matVecMul A ell
      set b' := (List.range r).map fun i => b.getD i 0 - Aell.getD i 0
      have hb'len : b'.length = r := by simp [b']
      have hell_len : ell.length = k := by simp [ell, num, pairs]
      obtain ⟨y, hy⟩ := tubeBFS_sound A hAlen hArow b' hb'len _ _ _ hbody
      refine ⟨fun j => y j + ell[j.val]'(by omega), fun i => ?_⟩
      have hle_i : Aell.getD i.val 0 ≤ b.getD i.val 0 := by
        have hle' : ((List.range r).all fun i => decide (Aell.getD i 0 ≤ b.getD i 0)) = true := by
          by_contra hne
          apply hle
          change (!((List.range r).all fun i => decide (Aell.getD i 0 ≤ b.getD i 0))) = true
          rw [Bool.eq_false_iff.2 hne]
          rfl
        have := (List.all_eq_true.1 hle') i.val (List.mem_range.2 i.isLt)
        simpa using this
      have hAell_i : Aell.getD i.val 0 = ∑ j : Fin k, AM i j * ell[j.val]'(by omega) := by
        rw [List.getD_eq_getElem _ _ (by simp [Aell, matVecMul, hAlen])]
        exact matVecMul_eq A hAlen hArow ell hell_len i
      have hb'_i : b'[i.val]'(by omega) = b[i.val]'(by omega) - Aell.getD i.val 0 := by
        simp only [b', List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem b 0 (by omega)]
      rw [List.getD_eq_getElem b 0 (by omega)] at hle_i
      have hsum_i := hy i
      rw [hb'_i, hAell_i] at hsum_i
      simp only [mul_add, Finset.sum_add_distrib]
      rw [hsum_i]
      rw [hAell_i] at hle_i
      omega
    · rintro ⟨z, hz⟩
      let bZ : Fin r → ℤ := fun i => (b[i.val]'(by omega) : ℤ)
      let Aq : Matrix (Fin r) (Fin k) ℚ := AZ.map (Int.cast : ℤ → ℚ)
      let bq : Fin r → ℚ := fun i => (bZ i : ℚ)
      have hz_Z : AZ *ᵥ (fun j => (z j : ℤ)) = bZ := by
        ext i; simp only [Matrix.mulVec, dotProduct, AZ, bZ]; exact_mod_cast hz i
      have hAZ_q : Aq *ᵥ (fun j => (z j : ℚ)) = bq := by
        ext i
        change (∑ j : Fin k, (AZ i j : ℚ) * (z j : ℚ)) = (bZ i : ℚ)
        simp only [AZ, bZ]; exact_mod_cast hz i
      have hAZ_rows_li : LinearIndependent ℚ (fun i : Fin r => Aq i) := by
        have hfun : (fun i : Fin r => Aq i) =
            (fun i : Fin L.length => binVec (toBinEq k L[i.val]).mask) := by
          ext i j
          change (AZ i j : ℚ) = binVec (toBinEq k L[i.val]).mask j
          by_cases hb : L[i.val].1.testBit j.val = true <;>
            simp [AZ, hAM_eq, binVec_apply, toBinEq_mask, hb]
        rw [hfun]; exact hL
      obtain ⟨x₀, hx₀_nn, hx₀_eq, hx₀_li⟩ :=
        exists_basic_nonneg_sol Aq bq ⟨fun j => (z j : ℚ), fun _ => Nat.cast_nonneg _, hAZ_q⟩
      have hAT_rank : Aqᵀ.rank = r := by
        rw [Matrix.rank, Matrix.range_mulVecLin]
        have hspan : Submodule.span ℚ (Set.range fun i : Fin r => Aq i) =
            Submodule.span ℚ (Set.range Aqᵀ.col) := rfl
        rw [← hspan, finrank_span_eq_card hAZ_rows_li, Fintype.card_fin]
      have hcol_span : Submodule.span ℚ (Set.range Aq.col) = ⊤ := by
        rw [← Matrix.range_mulVecLin]
        exact Submodule.eq_top_of_finrank_eq
          (by rw [← Matrix.rank, ← Matrix.rank_transpose, hAT_rank, Module.finrank_fin_fun])
      have hsupp_li : LinearIndepOn ℚ Aq.col {j : Fin k | x₀ j ≠ 0} := hx₀_li
      obtain ⟨bSet, _, hsupp_sub, hspan_sub, hb_li⟩ :=
        exists_linearIndepOn_extension hsupp_li (Set.subset_univ _)
      let J : Finset (Fin k) := bSet.toFinset
      have hb_span_top : Submodule.span ℚ (Set.range fun j : J => Aq.col j.val) = ⊤ := by
        rw [eq_top_iff, ← hcol_span, Submodule.span_le]
        refine Set.Subset.trans (by rw [Set.image_univ]) (Set.Subset.trans hspan_sub ?_)
        have heq : Aq.col '' bSet = Set.range (fun j : J => Aq.col j.val) := by
          ext v; simp [J]
        rw [heq]
      have hJ_li : LinearIndependent ℚ (fun j : J => Aq.col j.val) :=
        hb_li.comp (fun j : J => ⟨j.val, Set.mem_toFinset.1 j.2⟩)
          (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
      have hJcard : J.card = r := by
        have h1 := finrank_span_eq_card hJ_li
        rw [hb_span_top, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at h1
        exact h1.symm
      let emb : Fin r ↪o Fin k := J.orderEmbOfFin hJcard
      let mask : ℕ := maskOfList (J.toList.map Fin.val)
      have hmask_lt : mask < 2 ^ k := maskOfList_lt_two_pow fun j hj => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 hj; exact x.isLt
      have hmask_bit : ∀ j : ℕ, mask.testBit j = true ↔ ∃ x ∈ J, x.val = j := fun j => by
        rw [testBit_maskOfList _ j, decide_eq_true_eq, List.mem_map]; simp
      let cols := (List.range k).filter fun j => mask.testBit j
      have hcols_eq : cols = (List.finRange r).map fun t => (emb t).val := by
        have hnd1 : cols.Nodup := List.nodup_range.filter _
        have hnd2 : ((List.finRange r).map fun t => (emb t).val).Nodup :=
          (List.nodup_finRange r).map fun a b h => emb.injective (Fin.ext h)
        have hsort1 : cols.Pairwise (· < ·) := List.pairwise_lt_range.filter _
        have hsort2 : ((List.finRange r).map fun t => (emb t).val).Pairwise (· < ·) := by
          rw [List.pairwise_map]; exact (List.pairwise_lt_finRange r).imp fun h => emb.strictMono h
        have hmem : ∀ x, x ∈ cols ↔ x ∈ (List.finRange r).map fun t => (emb t).val := by
          intro x
          simp only [cols, List.mem_filter, List.mem_range, hmask_bit, List.mem_map,
            List.mem_finRange, true_and]
          constructor
          · rintro ⟨_, ⟨y, hyJ, rfl⟩⟩
            have hy' : y ∈ Set.range (J.orderEmbOfFin hJcard) := by
              rw [Finset.range_orderEmbOfFin]; exact hyJ
            obtain ⟨t, ht⟩ := hy'
            exact ⟨t, congrArg Fin.val ht⟩
          · rintro ⟨t, rfl⟩
            exact ⟨(emb t).isLt, ⟨emb t, J.orderEmbOfFin_mem hJcard t, rfl⟩⟩
        exact ((List.perm_ext_iff_of_nodup hnd1 hnd2).2 hmem).eq_of_pairwise
          (fun _ _ _ _ h1 h2 => (lt_asymm h1 h2).elim) hsort1 hsort2
      have hcols_len : cols.length = r := by rw [hcols_eq]; simp
      have hcols_mem : cols ∈ masksOfSize k r cap := by
        have hmin : min cap (2 ^ k) = 2 ^ k := Nat.min_eq_right hcap1
        simp only [masksOfSize_eq_map, hmin, List.mem_map, List.mem_filter, List.mem_range,
          beq_iff_eq]
        exact ⟨mask, ⟨hmask_lt, hcols_len⟩, rfl⟩
      refine ⟨cols, hcols_mem, ?_⟩
      let M_emb : Matrix (Fin r) (Fin r) ℤ := AZ.submatrix id emb
      have hsub_len : (extractCols A cols).length = r := by rw [extractCols_length, hAlen]
      have hsub_row : ∀ i (hi : i < r), ((extractCols A cols)[i]'(by omega)).length = r :=
        fun i hi => by rw [extractCols_getElem, List.length_map, hcols_len]
      have hdpD := detPair_eq_det hcap_f (extractCols A cols) hsub_len hsub_row
      have hM_emb_eq : (fun i t : Fin r =>
          (((extractCols A cols)[i.val]'(by omega))[t.val]'(by
            rw [hsub_row i.val i.isLt]; exact t.isLt) : ℤ)) = M_emb := by
        ext i t
        simp only [extractCols_getElem, List.getElem_map, M_emb, AZ, AM]
        have hct : cols[t.val]'(by omega) = (emb t).val := by
          simp only [hcols_eq, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
        rw [hct, List.getD_eq_getElem _ _ (by rw [hArow i.val i.isLt]; exact (emb t).isLt)]
        rfl
      rw [hM_emb_eq] at hdpD
      have hM_emb_col_li : LinearIndependent ℚ (M_emb.map (Int.cast : ℤ → ℚ)).col := by
        have hfun : (M_emb.map (Int.cast : ℤ → ℚ)).col =
            (fun j : J => Aq.col j.val) ∘
              fun t : Fin r => ⟨emb t, J.orderEmbOfFin_mem hJcard t⟩ := by
          ext t i; rfl
        rw [hfun]
        exact hJ_li.comp _ fun t₁ t₂ h => emb.injective (congrArg Subtype.val h)
      have hdet_emb_q_ne : (M_emb.map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
        have hinj : Function.Injective (Matrix.mulVecLin (M_emb.map (Int.cast : ℤ → ℚ))) := by
          rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
          intro x hx
          have hsum : ∑ t : Fin r, x t • (M_emb.map (Int.cast : ℤ → ℚ)).col t = 0 := by
            ext i
            have := congrFun (LinearMap.mem_ker.1 hx) i
            simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using this
          exact funext (Fintype.linearIndependent_iff.1 hM_emb_col_li x hsum)
        have hunit : IsUnit (Matrix.mulVecLin (M_emb.map (Int.cast : ℤ → ℚ))) :=
          (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
        have hdet_ne : LinearMap.det (Matrix.mulVecLin (M_emb.map (Int.cast : ℤ → ℚ))) ≠ 0 :=
          (LinearMap.isUnit_iff_isUnit_det _).1 hunit |>.ne_zero
        change LinearMap.det (Matrix.toLin' (M_emb.map (Int.cast : ℤ → ℚ))) ≠ 0 at hdet_ne
        rwa [LinearMap.det_toLin'] at hdet_ne
      have hdet_emb_ne : M_emb.det ≠ 0 := by
        intro h0
        apply hdet_emb_q_ne
        have hmap : (Int.castRingHom ℚ).mapMatrix M_emb = M_emb.map (Int.cast : ℤ → ℚ) := rfl
        rw [← hmap, ← RingHom.map_det, h0, map_zero]
      set pD := detPair (extractCols A cols) perms
      have hpD_ne : (pD.1 == pD.2) = false := by
        simp only [beq_eq_false_iff_ne]
        intro heq; apply hdet_emb_ne; rw [← hdpD, heq, sub_self]
      have hJ_eq_image : J = Finset.univ.image (fun t : Fin r => emb t) := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · intro hx
          have hx' : x ∈ Set.range (J.orderEmbOfFin hJcard) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          exact hx'
        · rintro ⟨t, rfl⟩
          exact J.orderEmbOfFin_mem hJcard t
      let x_emb : Fin r → ℚ := fun t => x₀ (emb t)
      have hx_emb_nn : ∀ t : Fin r, 0 ≤ x_emb t := fun t => hx₀_nn (emb t)
      have hM_mul_x : M_emb.map (Int.cast : ℤ → ℚ) *ᵥ x_emb = fun i => (bZ i : ℚ) := by
        ext i
        change (M_emb.map (Int.cast : ℤ → ℚ) *ᵥ x_emb) i = bq i
        have hi := congrFun hx₀_eq i
        rw [← hi]
        simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Aq, M_emb,
          Matrix.submatrix_apply, id_eq, x_emb]
        symm
        calc ∑ j : Fin k, (AZ i j : ℚ) * x₀ j
            = ∑ j ∈ J, (AZ i j : ℚ) * x₀ j := by
              symm
              refine Finset.sum_subset (Finset.subset_univ J) fun j _ hjJ => ?_
              have h0 : x₀ j = 0 := by
                by_contra hne
                exact hjJ (Set.mem_toFinset.2 (hsupp_sub hne))
              simp [h0]
          _ = ∑ t : Fin r, (AZ i (emb t) : ℚ) * x₀ (emb t) := by
              rw [hJ_eq_image, Finset.sum_image fun _ _ _ _ h => emb.injective h]
      have hcramer_t : ∀ t : Fin r,
          ((M_emb.updateCol t bZ).det : ℚ) = (M_emb.det : ℚ) * x_emb t := by
        intro t
        have hcr := Matrix.mulVec_cramer (M_emb.map (Int.cast : ℤ → ℚ)) (fun i => (bZ i : ℚ))
        have hdet_q : (M_emb.map (Int.cast : ℤ → ℚ)).det = (M_emb.det : ℚ) := by
          have hmap : (Int.castRingHom ℚ).mapMatrix M_emb = M_emb.map (Int.cast : ℤ → ℚ) := rfl
          rw [← hmap, ← RingHom.map_det]; rfl
        have huniq : (M_emb.map (Int.cast : ℤ → ℚ)).cramer (fun i => (bZ i : ℚ)) =
            (M_emb.det : ℚ) • x_emb := by
          have hmul_eq : M_emb.map (Int.cast : ℤ → ℚ) *ᵥ
              ((M_emb.map (Int.cast : ℤ → ℚ)).cramer (fun i => (bZ i : ℚ)) -
                (M_emb.det : ℚ) • x_emb) = 0 := by
            rw [Matrix.mulVec_sub, hcr, Matrix.mulVec_smul, hM_mul_x, hdet_q, sub_self]
          have hadj := congrArg (fun v => (M_emb.map (Int.cast : ℤ → ℚ)).adjugate *ᵥ v) hmul_eq
          rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
            Matrix.one_mulVec, Matrix.mulVec_zero, hdet_q] at hadj
          ext u
          have hu := congrFun hadj u
          simp only [Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.zero_apply, mul_eq_zero] at hu
          have hdet_q_ne : (M_emb.det : ℚ) ≠ 0 := by exact_mod_cast hdet_emb_ne
          exact sub_eq_zero.1 (hu.resolve_left hdet_q_ne)
        have ht := congrFun huniq t
        rw [Matrix.cramer_apply, Pi.smul_apply, smul_eq_mul] at ht
        have hupd : (M_emb.map (Int.cast : ℤ → ℚ)).updateCol t (fun i => (bZ i : ℚ)) =
            (Int.castRingHom ℚ).mapMatrix (M_emb.updateCol t bZ) := by
          ext i c; by_cases hc : c = t <;> simp [hc]
        rw [hupd, ← RingHom.map_det] at ht
        exact ht
      have hreplace_det : ∀ t : Fin r,
          let pr := detPair (replaceCol (extractCols A cols) t.val b) perms
          (pr.1 : ℤ) - (pr.2 : ℤ) = (M_emb.updateCol t bZ).det := by
        intro t
        have hrl : (replaceCol (extractCols A cols) t.val b).length = r := by
          simp [replaceCol, hsub_len]
        have hrr : ∀ i (hi : i < r),
            ((replaceCol (extractCols A cols) t.val b)[i]'(by omega)).length = r := fun i hi => by
          simp only [replaceCol, List.getElem_map, List.getElem_range, List.length_map,
            List.length_range]
          rw [List.getD_eq_getElem _ _ (by omega)]; exact hsub_row i hi
        have hdp := detPair_eq_det hcap_f _ hrl hrr
        dsimp only at hdp ⊢
        rw [hdp]
        congr 1
        ext i c
        simp only [replaceCol, List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem (extractCols A cols) [] (by omega)]
        by_cases hct : c = t
        · subst hct
          simp only [beq_self_eq_true, ↓reduceIte, Matrix.updateCol_self, bZ]
          rw [List.getD_eq_getElem b 0 (by omega)]
        · have hne : (c.val == t.val) = false := beq_false_of_ne (Fin.val_ne_of_ne hct)
          simp only [hne, Bool.false_eq_true, ↓reduceIte, Matrix.updateCol_ne hct]
          rw [List.getD_eq_getElem _ 0 (by rw [hsub_row i.val i.isLt]; exact c.isLt)]
          have hct_val : cols[c.val]'(by omega) = (emb c).val := by
            simp only [hcols_eq, List.getElem_map, List.getElem_finRange, Fin.cast_mk, Fin.eta]
          simp only [extractCols_getElem, List.getElem_map, M_emb, AZ, AM, hct_val]
          rw [List.getD_eq_getElem _ 0 (by rw [hArow i.val i.isLt]; exact (emb c).isLt)]
          rfl
      set D' := absDiff pD.1 pD.2
      have hD'_eq : D' = M_emb.det.natAbs := by
        dsimp only [D', hdpD]
        rw [absDiff_eq_natAbs, hdpD]
      have hD'_pos : 1 ≤ D' := by rw [hD'_eq]; exact Int.natAbs_pos.2 hdet_emb_ne
      set pairs := (List.range k).map fun j =>
        if cols.contains j then detPair (replaceCol (extractCols A cols) (cols.idxOf j) b) perms
        else (0, 0)
      set num' := pairs.map fun p => absDiff p.1 p.2
      have hsignsOk : (pairs.all fun p =>
          (decide (pD.2 < pD.1) && decide (p.2 ≤ p.1)) ||
          (decide (pD.1 < pD.2) && decide (p.1 ≤ p.2))) = true := by
        simp only [List.all_eq_true, pairs, List.mem_map, List.mem_range, forall_exists_index,
          and_imp, forall_apply_eq_imp_iff₂, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        intro j hj
        by_cases hcj : cols.contains j = true
        · simp only [hcj, ↓reduceIte]
          have hmem_c : j ∈ cols := by simpa [List.contains_eq_mem] using hcj
          have hidx_lt : cols.idxOf j < r := by
            rw [← hcols_len]; exact List.idxOf_lt_length_of_mem hmem_c
          let t : Fin r := ⟨cols.idxOf j, hidx_lt⟩
          have hrep := hreplace_det t
          dsimp only [t] at hrep
          have hcr := hcramer_t t
          have hx_nn : 0 ≤ x_emb t := hx_emb_nn t
          rcases lt_or_gt_of_ne (show pD.1 ≠ pD.2 from beq_eq_false_iff_ne.1 hpD_ne) with hlt | hgt
          · right
            have hdet_neg : (M_emb.det : ℚ) < 0 := by
              have : (M_emb.det : ℤ) < 0 := by omega
              exact_mod_cast this
            have hupd_le : ((M_emb.updateCol t bZ).det : ℚ) ≤ 0 :=
              hcr ▸ mul_nonpos_of_nonpos_of_nonneg hdet_neg.le hx_nn
            have hupd_leZ : (M_emb.updateCol t bZ).det ≤ 0 := by exact_mod_cast hupd_le
            dsimp only [t] at hupd_leZ
            exact ⟨hlt, by omega⟩
          · left
            have hdet_pos : (0 : ℚ) < (M_emb.det : ℚ) := by
              have : (0 : ℤ) < M_emb.det := by omega
              exact_mod_cast this
            have hupd_ge : 0 ≤ ((M_emb.updateCol t bZ).det : ℚ) :=
              hcr ▸ mul_nonneg hdet_pos.le hx_nn
            have hupd_geZ : 0 ≤ (M_emb.updateCol t bZ).det := by exact_mod_cast hupd_ge
            dsimp only [t] at hupd_geZ
            exact ⟨hgt, by omega⟩
        · simp only [hcj, Bool.false_eq_true, ↓reduceIte]
          rcases lt_or_gt_of_ne (show pD.1 ≠ pD.2 from beq_eq_false_iff_ne.1 hpD_ne) with hlt | hgt
          · right; exact ⟨hlt, le_rfl⟩
          · left; exact ⟨hgt, le_rfl⟩
      have hnum'_len : num'.length = k := by simp [num', pairs]
      have hnum'_emb : ∀ t : Fin r,
          (num'[(emb t).val]'(by rw [hnum'_len]; exact (emb t).isLt) : ℚ) =
            (D' : ℚ) * x_emb t := by
        intro t
        have hmem_c : (emb t).val ∈ cols := by
          rw [hcols_eq]; exact List.mem_map.2 ⟨t, List.mem_finRange t, rfl⟩
        have hnd_c : cols.Nodup := List.nodup_range.filter _
        have hidx_c : cols.idxOf (emb t).val = t.val := by
          have hget : cols[t.val]'(by omega) = (emb t).val := by simp [hcols_eq]
          rw [← hget]; exact list_idxOf_getElem hnd_c t.val (by omega)
        have hcont : cols.contains (emb t).val = true := by
          simpa [List.contains_eq_mem] using hmem_c
        simp only [num', pairs, List.getElem_map, List.getElem_range, hcont, ↓reduceIte, hidx_c]
        rw [absDiff_eq_natAbs, hreplace_det t]
        have h1 : (((M_emb.updateCol t bZ).det.natAbs : ℕ) : ℚ) =
            |((M_emb.updateCol t bZ).det : ℚ)| := by
          rw [← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
        have h2 : (D' : ℚ) = |(M_emb.det : ℚ)| := by
          rw [hD'_eq, ← Int.cast_natCast (R := ℚ), Int.natCast_natAbs, Int.cast_abs]
        rw [h1, hcramer_t t, abs_mul, abs_of_nonneg (hx_emb_nn t), h2]
      have hnum'_zero : ∀ j : Fin k, j ∉ J →
          num'[j.val]'(by rw [hnum'_len]; exact j.isLt) = 0 := by
        intro j hj
        have hnot_c : j.val ∉ cols := by
          rw [hcols_eq]; simp only [List.mem_map, List.mem_finRange, true_and, not_exists]
          intro t ht; exact hj (Fin.ext ht ▸ J.orderEmbOfFin_mem hJcard t)
        have hcont : cols.contains j.val = false := by
          rw [List.contains_eq_mem, decide_eq_false_iff_not]; exact hnot_c
        simp only [num', pairs, List.getElem_map, List.getElem_range, hcont, Bool.false_eq_true,
          ↓reduceIte, absDiff_eq_ite]
        rfl
      have hnum'_eq_Z : AZ *ᵥ (fun j : Fin k =>
          (num'[j.val]'(by rw [hnum'_len]; exact j.isLt) : ℤ)) = (D' : ℤ) • bZ := by
        ext i
        have hq : ((AZ *ᵥ fun j : Fin k =>
            (num'[j.val]'(by rw [hnum'_len]; exact j.isLt) : ℤ)) i : ℚ) =
            (((D' : ℤ) • bZ) i : ℚ) := by
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, zsmul_eq_mul, Int.cast_sum,
            Int.cast_mul, Int.cast_natCast]
          calc ∑ j : Fin k, (AZ i j : ℚ) * (num'[j.val]'(by rw [hnum'_len]; exact j.isLt) : ℚ)
              = ∑ j ∈ J, (AZ i j : ℚ) * (num'[j.val]'(by rw [hnum'_len]; exact j.isLt) : ℚ) := by
                symm; refine Finset.sum_subset (Finset.subset_univ J) fun j _ hjJ => ?_
                simp [hnum'_zero j hjJ]
            _ = ∑ t : Fin r, (M_emb i t : ℚ) * ((D' : ℚ) * x_emb t) := by
                rw [hJ_eq_image, Finset.sum_image fun _ _ _ _ h => emb.injective h]
                refine Finset.sum_congr rfl fun t _ => by
                  rw [hnum'_emb t]; rfl
            _ = (D' : ℚ) * (M_emb.map (Int.cast : ℤ → ℚ) *ᵥ x_emb) i := by
                simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
            _ = (D' : ℚ) * (bZ i : ℚ) := by rw [hM_mul_x]
        exact_mod_cast hq
      have hcramerOk : (matVecMul A num' == b.map (D' * ·)) = true := by
        rw [beq_iff_eq]
        refine List.ext_getElem (by simp [matVecMul, hAlen, hblen]) fun i hi1 hi2 => ?_
        have hilt : i < r := by simp only [matVecMul, List.length_map, hAlen] at hi1; exact hi1
        rw [matVecMul_eq A hAlen hArow num' hnum'_len ⟨i, hilt⟩]
        simp only [List.getElem_map]
        have hzi := congrFun hnum'_eq_Z ⟨i, hilt⟩
        change (∑ j : Fin k, ((A[i]'(by omega))[j.val]'(by rw [hArow i hilt]; exact j.isLt) : ℤ) *
            (num'[j.val]'(by rw [hnum'_len]; exact j.isLt) : ℤ)) =
          (D' : ℤ) * (b[i]'(by omega) : ℤ) at hzi
        exact_mod_cast hzi
      obtain ⟨y, hy_eq, hy_bd⟩ := exists_shifted_nat_sol AZ hAZ_le1 bZ hD'_pos hnum'_eq_Z ⟨z, hz_Z⟩
      set ell := num'.map fun x => x / D' - k * perms.length
      have hell_eq : ∀ j : Fin k, ell[j.val]'(by simp [ell, hnum'_len]) =
          baseShift k r D' (fun j => num'[j.val]'(by rw [hnum'_len]; exact j.isLt)) j := fun j => by
        simp [ell, baseShift_apply, hperms_len]
      have hy_nat : ∀ i : Fin r,
          ∑ j : Fin k, AM i j * (y j + ell[j.val]'(by simp [ell, hnum'_len])) =
            b[i.val]'(by omega) := by
        intro i
        have hzi := congrFun hy_eq i
        simp only [Matrix.mulVec, dotProduct, AZ, bZ] at hzi
        have hnat : ∑ j : Fin k, AM i j * (y j + baseShift k r D'
            (fun j => num'[j.val]'(by rw [hnum'_len]; exact j.isLt)) j) = b[i.val]'(by omega) := by
          exact_mod_cast hzi
        simpa [hell_eq] using hnat
      set Aell := matVecMul A ell
      have hAell_eq : ∀ i : Fin r, Aell.getD i.val 0 =
          ∑ j : Fin k, AM i j * ell[j.val]'(by simp [ell, hnum'_len]) := fun i => by
        rw [List.getD_eq_getElem _ _ (by simp [Aell, matVecMul, hAlen])]
        exact matVecMul_eq A hAlen hArow ell (by simp [ell, hnum'_len]) i
      have hleOk : ((List.range r).all fun i => decide (Aell.getD i 0 ≤ b.getD i 0)) = true := by
        simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq]
        intro i hi
        rw [List.getD_eq_getElem b 0 (by omega), hAell_eq ⟨i, hi⟩, ← hy_nat ⟨i, hi⟩]
        exact Finset.sum_le_sum fun j _ => Nat.mul_le_mul_left _ (Nat.le_add_left _ _)
      set b' := (List.range r).map fun i => b.getD i 0 - Aell.getD i 0
      have hb'len : b'.length = r := by simp [b']
      have hb'_eq : ∀ i : Fin r, b'[i.val]'(by omega) = ∑ j : Fin k, AM i j * y j := fun i => by
        simp only [b', List.getElem_map, List.getElem_range]
        rw [List.getD_eq_getElem b 0 (by omega), hAell_eq i, ← hy_nat i]
        simp only [mul_add, Finset.sum_add_distrib]
        omega
      have hB_eq : 2 * k * k * perms.length = 2 * k ^ 2 * r.factorial := by
        rw [hperms_len]; ring
      have hysum_le : ∑ j : Fin k, y j ≤ 2 * k * k * perms.length := by
        calc ∑ j : Fin k, y j
            ≤ ∑ _j : Fin k, 2 * k * r.factorial := Finset.sum_le_sum fun j _ => hy_bd j
          _ = k * (2 * k * r.factorial) := by simp
          _ = 2 * k * k * perms.length := by rw [hperms_len]; ring
      have hb'_le_B : ∀ x ∈ b', x ≤ 2 * k * k * perms.length := by
        intro x hx
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
        rw [hb'_eq ⟨i, by omega⟩]
        calc ∑ j : Fin k, AM ⟨i, by omega⟩ j * y j
            ≤ ∑ j : Fin k, 1 * y j :=
              Finset.sum_le_sum fun j _ => Nat.mul_le_mul_right _ (hAM_le1 _ _)
          _ = ∑ j : Fin k, y j := by simp
          _ ≤ 2 * k * k * perms.length := hysum_le
      have hbddOk : (b'.all fun x => decide (x ≤ 2 * k * k * perms.length)) = true := by
        simp only [List.all_eq_true, decide_eq_true_eq]; exact hb'_le_B
      have hB_le_cap : 2 * k * k * perms.length + 2 ≤ cap := by
        rw [hB_eq]
        have hr_fact : r.factorial ≤ k.factorial := Nat.factorial_le hr_le
        calc 2 * k ^ 2 * r.factorial + 2
            ≤ 2 * k ^ 2 * k.factorial + 2 := by
              have := Nat.mul_le_mul_left (2 * k ^ 2) hr_fact; omega
          _ ≤ 2 ^ ((k + 1) ^ 2) := two_mul_sq_mul_fact_add_two_le_cap hk
          _ ≤ cap := hcap
      have hfold_max : b'.foldl max 0 =
          Finset.univ.sup (fun i : Fin r => b'[i.val]'(by omega)) := by
        apply le_antisymm
        · have h1 : ∀ (l : List ℕ) (acc m : ℕ),
              acc ≤ m → (∀ x ∈ l, x ≤ m) → l.foldl max acc ≤ m := by
            intro l; induction l with
            | nil => intro acc m h _; simpa using h
            | cons a as ih =>
              intro acc m h1 h2
              exact ih (max acc a) m (max_le h1 (h2 a (List.mem_cons_self ..)))
                fun x hx => h2 x (List.mem_cons_of_mem _ hx)
          refine h1 b' 0 _ (Nat.zero_le _) fun x hx => ?_
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hx
          exact Finset.le_sup (f := fun i : Fin r => b'[i.val]'(by omega))
            (Finset.mem_univ ⟨i, by omega⟩)
        · refine Finset.sup_le fun i _ => ?_
          have hmem : ∀ (l : List ℕ) (acc : ℕ), ∀ x ∈ l, x ≤ l.foldl max acc := by
            intro l; induction l with
            | nil => intro _ _ hx; cases hx
            | cons a as ih =>
              intro acc x hx
              rcases List.mem_cons.1 hx with rfl | hxs
              · have hacc_le : ∀ (ys : List ℕ) (z : ℕ), z ≤ ys.foldl max z := by
                  intro ys; induction ys with
                  | nil => intro z; exact le_rfl
                  | cons y ys' ih' => intro z; exact (le_max_left z y).trans (ih' (max z y))
                exact (le_max_right acc x).trans (hacc_le as (max acc x))
              · exact ih (max acc a) x hxs
          exact hmem b' 0 _ (List.getElem_mem _)
      let bf : Fin r → ℕ := fun i => b'[i.val]'(by omega)
      set M_abs := max 1 (Finset.univ.sup bf)
      have hM_le_B : M_abs ≤ 2 * k * k * perms.length := by
        have hsup_le : Finset.univ.sup bf ≤ 2 * k * k * perms.length :=
          Finset.sup_le fun i _ => hb'_le_B _ (List.getElem_mem _)
        have h1_le : 1 ≤ 2 * k * k * perms.length := by
          have : 1 ≤ perms.length := by rw [hperms_len]; exact Nat.factorial_pos r
          nlinarith
        exact max_le h1_le hsup_le
      have hM_eq : min cap (max 1 (b'.foldl max 0)) = M_abs := by
        rw [hfold_max]
        exact Nat.min_eq_right (hM_le_B.trans (by omega))
      have hsteps_eq : min cap (2 * k * k * perms.length) = 2 * k * k * perms.length :=
        Nat.min_eq_right (by omega)
      have hreach_mono : ∀ d₁ d₂ (s : Fin r → ℕ), d₁ ≤ d₂ →
          TubeReachable AM bf M_abs d₁ s → TubeReachable AM bf M_abs d₂ s := by
        intro d₁ d₂ s hle hr
        induction hle with
        | refl => exact hr
        | step _ ih => exact Or.inl ih
      have hreach := tubeReachable_complete AM hAM_le1 bf (fun i => (hb'_eq i).symm)
      have hreach_B : TubeReachable AM bf M_abs (2 * k * k * perms.length) bf :=
        hreach_mono _ _ bf hysum_le hreach
      have hmax_le : (M_abs + 1) * (2 * r + 3) ^ r + 1 ≤ cap * cap := by
        have h1 : (2 * r + 3) ^ r ≤ cap := (tube_width_pow_le_cap hr_le hk).trans hcap
        have hpos : 1 ≤ (2 * r + 3) ^ r := Nat.one_le_pow _ _ (by omega)
        calc (M_abs + 1) * (2 * r + 3) ^ r + 1
            ≤ (M_abs + 1) * (2 * r + 3) ^ r + (2 * r + 3) ^ r := by omega
          _ = (M_abs + 2) * (2 * r + 3) ^ r := by ring
          _ ≤ cap * cap := Nat.mul_le_mul (by omega) h1
      have hbfs := tubeBFS_complete A hAlen hArow b' hb'len (le_max_left 1 _) hmax_le hreach_B
      change (if pD.1 == pD.2 then false
        else if !((pairs.all fun p =>
            (decide (pD.2 < pD.1) && decide (p.2 ≤ p.1)) ||
            (decide (pD.1 < pD.2) && decide (p.1 ≤ p.2))) &&
            (matVecMul A num' == b.map (D' * ·))) then false
        else if !((List.range r).all fun i => decide (Aell.getD i 0 ≤ b.getD i 0)) then false
        else if !(b'.all fun x => decide (x ≤ 2 * k * k * perms.length)) then false
        else tubeBFS A k b' (min cap (max 1 (b'.foldl max 0)))
          (min cap (2 * k * k * perms.length)) (cap * cap)) = true
      rw [hpD_ne, hsignsOk, hcramerOk, hleOk, hbddOk, hM_eq, hsteps_eq]
      exact hbfs
  · simp only [hpop, Bool.not_false, ↓reduceIte, Bool.false_eq_true, false_iff, not_and]
    intro hall _
    have htrue : (L.all fun e => decide (popcount k e.1 ≤ e.2)) = true := by
      simp only [List.all_eq_true, decide_eq_true_eq]; exact hall
    exact hpop htrue

/-! ### Padded FPT decider `kfdPadDecide` and exact correctness (`kfdPadDecide_iff`) -/

/-- Padded decision procedure for `KFD`: takes `(x, cap)` and decides `x ∈ KFD` when
`cap = 2 ^ ((min x.k x.dag.arcs.length + 1) ^ 2)`. -/
@[expose] def kfdPadDecide (p : KFDInstance × ℕ) : Bool :=
  let x := p.1
  let cap := p.2
  if !x.dag.isValidBool then false
  else if x.k == 0 then false
  else if x.dag.arcs.length ≤ x.k then true
  else
    let kEff := min x.k x.dag.arcs.length
    let ord := kahnOrder x.dag
    (List.range kEff).any fun idx =>
      let k₀ := idx + 1
      (dpTableExec x.dag ord k₀ cap (x.dag.numVerts - 2)).any fun st =>
        solvePosILP k₀ cap st.2

/-- **Exact soundness and completeness of `kfdPadDecide`** at padding
`cap = 2 ^ ((min x.k x.dag.arcs.length + 1) ^ 2)`. -/
theorem kfdPadDecide_iff (x : KFDInstance) :
    x ∈ KFD ↔ kfdPadDecide (x, 2 ^ ((min x.k x.dag.arcs.length + 1) ^ 2)) = true := by
  unfold kfdPadDecide
  dsimp only
  by_cases hvalB : x.dag.isValidBool = true
  · simp only [hvalB, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    have hval : x.dag.IsValid := (FlowDAG.isValidBool_eq_true_iff x.dag).1 hvalB
    let G := x.dag.toStDAG hval
    let f := x.dag.toStFlow hval
    have hx_iff : x ∈ KFD ↔ 0 < x.k ∧ HasFlowDecompLe G f x.k := by
      rw [mem_KFD_iff]
      exact ⟨fun ⟨_, hd⟩ => hd, fun hd => ⟨hval, hd⟩⟩
    rw [hx_iff]
    by_cases hk0 : x.k = 0
    · simp only [hk0, beq_self_eq_true, ↓reduceIte, Bool.false_eq_true, iff_false]
      omega
    · have hkpos : 0 < x.k := Nat.pos_of_ne_zero hk0
      have hkeq : (x.k == 0) = false := beq_false_of_ne hk0
      simp only [hkeq, Bool.false_eq_true, ↓reduceIte, hkpos, true_and]
      by_cases hle : x.dag.arcs.length ≤ x.k
      · simp only [hle, ↓reduceIte, iff_true]
        obtain ⟨k₀, hk₀, hdec⟩ := f.exists_flowDecomp_card_arcs
        exact ⟨k₀, hk₀.trans (by simpa using hle), hdec⟩
      · simp only [hle, ↓reduceIte]
        have hmin_eq : min x.k x.dag.arcs.length = x.k := Nat.min_eq_left (by omega)
        rw [hmin_eq]
        set cap := 2 ^ ((x.k + 1) ^ 2)
        let ord := kahnTopOrder x.dag hval
        have hn2 : 2 ≤ x.dag.numVerts := by
          have := hval.source_lt; have := hval.sink_lt; have := hval.source_ne_sink; omega
        have hsteps_lt : (x.dag.numVerts - 2) + 1 < x.dag.numVerts := by omega
        have hsteps_eq : (x.dag.numVerts - 2) + 1 = Fintype.card (Fin x.dag.numVerts) - 1 := by
          simp; omega
        simp only [List.any_eq_true, List.mem_range]
        constructor
        · rintro ⟨k₀, hk₀_le, hdec⟩
          have hk₀_pos : 1 ≤ k₀ := by
            by_contra h0
            have hk₀0 : k₀ = 0 := by omega
            subst hk₀0
            rcases hdec with ⟨P, w, _, hdec'⟩
            have harcs_pos : 0 < x.dag.arcs.length := by omega
            have h1 := hdec' ⟨0, harcs_pos⟩
            simp only [Finset.univ_eq_empty, Finset.sum_empty] at h1
            have hpos := f.pos ⟨0, harcs_pos⟩
            omega
          have hcap_k₀ : 2 ^ ((k₀ + 1) ^ 2) ≤ cap :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
          obtain ⟨S, hS_fin, w, hw1, hwS⟩ :=
            (hasExactFlowDecomp_iff_dpFinalTable G ord f k₀).1 hdec
          obtain ⟨g, hmem_tab⟩ := (mem_dpFinalTable_iff ord f k₀ S).1 hS_fin
          have hcorr := dpTableExec_correct hval hk₀_pos hcap_k₀ (x.dag.numVerts - 2) hsteps_lt
          rw [hsteps_eq] at hcorr
          obtain ⟨st, hst_mem, _, hst_sol⟩ := hcorr.2 g S hmem_tab
          have hst_fr := (hcorr.1 st hst_mem).1
          refine ⟨k₀ - 1, by omega, st, ?_, ?_⟩
          · simpa [show k₀ - 1 + 1 = k₀ by omega] using hst_mem
          · have hsol : solvePosILP k₀ cap st.2 = true :=
              (solvePosILP_iff hk₀_pos hcap_k₀ hst_fr).2 ⟨w, hw1, hst_sol.symm ▸ hwS⟩
            simpa [show k₀ - 1 + 1 = k₀ by omega] using hsol
        · rintro ⟨idx, hidx, st, hst_mem, hsol⟩
          set k₀ := idx + 1
          have hk₀_pos : 1 ≤ k₀ := by omega
          have hk₀_le : k₀ ≤ x.k := by omega
          have hcap_k₀ : 2 ^ ((k₀ + 1) ^ 2) ≤ cap :=
            Nat.pow_le_pow_right (by omega) (by nlinarith)
          have hcorr := dpTableExec_correct hval hk₀_pos hcap_k₀ (x.dag.numVerts - 2) hsteps_lt
          rw [hsteps_eq] at hcorr
          obtain ⟨hfr, _, g, _, hg_tab⟩ := hcorr.1 st hst_mem
          obtain ⟨w, hw1, hw_sol⟩ := (solvePosILP_iff hk₀_pos hcap_k₀ hfr).1 hsol
          refine ⟨k₀, hk₀_le, (hasExactFlowDecomp_iff_dpFinalTable G ord f k₀).2
            ⟨BinSystem.solSet (st.2.map (toBinEq k₀)),
              (mem_dpFinalTable_iff ord f k₀ _).2 ⟨g, hg_tab⟩, w, hw1, hw_sol⟩⟩
  · simp only [hvalB, Bool.not_false, ↓reduceIte, Bool.false_eq_true, iff_false]
    rintro ⟨hval, _⟩
    exact hvalB ((FlowDAG.isValidBool_eq_true_iff x.dag).2 hval)

end Papers.arxiv_1706_07851
