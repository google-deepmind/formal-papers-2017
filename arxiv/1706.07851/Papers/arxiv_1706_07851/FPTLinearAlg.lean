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

public import Papers.arxiv_1706_07851.DPAlgorithm
public import Papers.arxiv_1706_07851.FPTDetKahn

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.GetD
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Pure-`ℕ` Full-Row-Rank Binary Linear System Maintenance

This module implements pure-`ℕ` rank testing (`hasFullRowRank`), incremental consistency-preserving
equation insertion (`addEq`, `addEqs`), and affine solution-set equivalence testing (`sameSolSet`)
using `detPair` from `FPTDetKahn`.

## Main definitions

* `toBinEq`, `coeffRow`, `augRow`, `extractCols`, `hasFullRowRank`, `addEq`, `addEqs`,
  `sameSolSet`, `HasFullRowRank`.

## Main results

* `hasFullRowRank_iff`, `solSet_nonempty_of_fullRowRank`, `addEq_correct`, `addEqs_correct`,
  `sameSolSet_iff`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset
open scoped Matrix

/-- Interpret a concrete `(mask, rhs)` equation as a `BinEq k`. -/
@[expose] def toBinEq (k : ℕ) (e : ℕ × ℕ) : BinEq k :=
  ⟨fun j => e.1.testBit j.val, e.2⟩

theorem toBinEq_mask (k : ℕ) (e : ℕ × ℕ) (j : Fin k) :
    (toBinEq k e).mask j = e.1.testBit j.val := rfl

theorem toBinEq_rhs (k : ℕ) (e : ℕ × ℕ) : (toBinEq k e).rhs = e.2 := rfl

/-- Binary coefficient row `[bit 0, ..., bit (k-1)]` of `e`. -/
@[expose] def coeffRow (k : ℕ) (e : ℕ × ℕ) : List ℕ :=
  (List.range k).map fun j => if e.1.testBit j then 1 else 0

theorem coeffRow_eq_map (k : ℕ) (e : ℕ × ℕ) :
    coeffRow k e = (List.range k).map fun j => if e.1.testBit j then 1 else 0 := rfl

/-- Augmented row `[bit 0, ..., bit (k-1), rhs]` of `e`. -/
@[expose] def augRow (k : ℕ) (e : ℕ × ℕ) : List ℕ :=
  coeffRow k e ++ [e.2]

/-- Extract the submatrix given by column indices `cols`. -/
@[expose] def extractCols (rows : List (List ℕ)) (cols : List ℕ) : List (List ℕ) :=
  rows.map fun row => cols.map fun c => row.getD c 0

theorem extractCols_length (rows : List (List ℕ)) (cols : List ℕ) :
    (extractCols rows cols).length = rows.length := List.length_map _

theorem extractCols_getElem (rows : List (List ℕ)) (cols : List ℕ)
    {i : ℕ} (hi : i < (extractCols rows cols).length) :
    (extractCols rows cols)[i] =
      cols.map fun c => (rows[i]'(by simpa [extractCols] using hi)).getD c 0 := by
  simp [extractCols]

/-- Pure-`ℕ` check whether `rows` (`r × numCols`) has full row rank `r`. -/
@[expose] def hasFullRowRank (rows : List (List ℕ)) (numCols cap : ℕ) : Bool :=
  let r := rows.length
  let perms := allPerms r cap
  (masksOfSize numCols r cap).any fun cols =>
    let p := detPair (extractCols rows cols) perms
    !(p.1 == p.2)

theorem hasFullRowRank_eq_any (rows : List (List ℕ)) (numCols cap : ℕ) :
    hasFullRowRank rows numCols cap =
      (masksOfSize numCols rows.length cap).any fun cols =>
        let p := detPair (extractCols rows cols) (allPerms rows.length cap)
        !(p.1 == p.2) := rfl

/-- Add equation `e` to full-row-rank system `L`, returning `none` if inconsistent, `some L` if
redundant, or `some (L ++ [e])` if linearly independent. -/
@[expose] def addEq (k cap : ℕ) (L : List (ℕ × ℕ)) (e : ℕ × ℕ) : Option (List (ℕ × ℕ)) :=
  let L' := L ++ [e]
  if hasFullRowRank (L'.map (coeffRow k)) k cap then some L'
  else if !hasFullRowRank (L'.map (augRow k)) (k + 1) cap then some L
  else none

theorem addEq_eq_ite (k cap : ℕ) (L : List (ℕ × ℕ)) (e : ℕ × ℕ) :
    addEq k cap L e =
      if hasFullRowRank ((L ++ [e]).map (coeffRow k)) k cap then some (L ++ [e])
      else if !hasFullRowRank ((L ++ [e]).map (augRow k)) (k + 1) cap then some L
      else none := rfl

/-- Sequentially add a list of equations `eqs` to `L`. -/
@[expose] def addEqs (k cap : ℕ) (L : List (ℕ × ℕ)) (eqs : List (ℕ × ℕ)) :
    Option (List (ℕ × ℕ)) :=
  eqs.foldl (fun acc e => match acc with | none => none | some cur => addEq k cap cur e) (some L)

theorem addEqs_nil (k cap : ℕ) (L : List (ℕ × ℕ)) : addEqs k cap L [] = some L := rfl

theorem addEqs_cons (k cap : ℕ) (L : List (ℕ × ℕ)) (e : ℕ × ℕ) (rest : List (ℕ × ℕ)) :
    addEqs k cap L (e :: rest) =
      match addEq k cap L e with
      | none => none
      | some L' => addEqs k cap L' rest := by
  simp only [addEqs, List.foldl_cons]
  cases addEq k cap L e with
  | none =>
    induction rest with
    | nil => rfl
    | cons _ _ ih => exact ih
  | some _ => rfl

/-- Check whether two full-row-rank systems `L₁, L₂` define the same affine solution set. -/
@[expose] def sameSolSet (k cap : ℕ) (L₁ L₂ : List (ℕ × ℕ)) : Bool :=
  L₁.length == L₂.length &&
    L₂.all fun e => !hasFullRowRank ((L₁ ++ [e]).map (augRow k)) (k + 1) cap

/-- Predicate that a concrete system `L` has full row rank over `ℚ`. -/
@[expose] def HasFullRowRank (k : ℕ) (L : List (ℕ × ℕ)) : Prop :=
  LinearIndependent ℚ fun i : Fin L.length => binVec (toBinEq k L[i.val]).mask

theorem hasFullRowRank_iff_linearIndependent (k : ℕ) (L : List (ℕ × ℕ)) :
    HasFullRowRank k L ↔
      LinearIndependent ℚ fun i : Fin L.length => binVec (toBinEq k L[i.val]).mask := Iff.rfl

private lemma augRow_length (k : ℕ) (e : ℕ × ℕ) : (augRow k e).length = k + 1 := by
  simp [augRow, coeffRow]

theorem hasFullRowRank_iff {numCols cap : ℕ} (rows : List (List ℕ))
    (hrow : ∀ row ∈ rows, row.length = numCols)
    (hcap1 : 2 ^ numCols ≤ cap) (hcap2 : rows.length.factorial ≤ cap) :
    hasFullRowRank rows numCols cap = true ↔
      LinearIndependent ℚ (fun i : Fin rows.length => fun j : Fin numCols =>
        ((rows[i.val][j.val]'(by rw [hrow _ (List.getElem_mem _)]; exact j.isLt) : ℕ) : ℚ)) := by
  classical
  set r := rows.length
  let A : Matrix (Fin r) (Fin numCols) ℚ := fun i j =>
    ((rows[i.val][j.val]'(by rw [hrow _ (List.getElem_mem _)]; exact j.isLt) : ℕ) : ℚ)
  let AZ : Matrix (Fin r) (Fin numCols) ℤ := fun i j =>
    ((rows[i.val][j.val]'(by rw [hrow _ (List.getElem_mem _)]; exact j.isLt) : ℕ) : ℤ)
  have hmin : min cap (2 ^ numCols) = 2 ^ numCols := Nat.min_eq_right hcap1
  have hdet_cols : ∀ (cols : List ℕ) (hcl : cols.length = r) (hclt : ∀ c ∈ cols, c < numCols),
      ((detPair (extractCols rows cols) (allPerms r cap)).1 ≠
        (detPair (extractCols rows cols) (allPerms r cap)).2) ↔
      (Matrix.det fun i t : Fin r =>
        A i ⟨cols[t.val]'(by omega), hclt _ (List.getElem_mem _)⟩) ≠ 0 := by
    intro cols hcl hclt
    let sub : Matrix (Fin r) (Fin r) ℚ :=
      fun i t => A i ⟨cols[t.val]'(by omega), hclt _ (List.getElem_mem _)⟩
    have hMlen : (extractCols rows cols).length = r := by simp [extractCols, r]
    have hMrow : ∀ i (hi : i < r), ((extractCols rows cols)[i]'(by omega)).length = r :=
      fun i hi => by simp [extractCols, hcl]
    have hdp := detPair_eq_det hcap2 (extractCols rows cols) hMlen hMrow
    let subZ : Matrix (Fin r) (Fin r) ℤ := fun i t =>
      AZ i ⟨cols[t.val]'(by omega), hclt _ (List.getElem_mem _)⟩
    have hsubZ_eq : (fun i t : Fin r =>
        (((extractCols rows cols)[i.val]'(by omega))[t.val]'(by
          rw [hMrow i.val i.isLt]; exact t.isLt) : ℤ)) = subZ := by
      ext i t
      simp only [extractCols, List.getElem_map, subZ, AZ]
      have hlen_i : rows[i.val].length = numCols := hrow _ (List.getElem_mem _)
      rw [List.getD_eq_getElem _ _ (by rw [hlen_i]; exact hclt _ (List.getElem_mem _))]
    rw [hsubZ_eq] at hdp
    have hdet_q : sub.det = (subZ.det : ℚ) := by
      have hmap : (Int.castRingHom ℚ).mapMatrix subZ = sub := by
        ext i t
        change ((Int.castRingHom ℚ) (subZ i t)) = sub i t
        simp [sub, subZ, A, AZ]
      rw [← hmap, ← RingHom.map_det]
      rfl
    change _ ↔ sub.det ≠ 0
    rw [hdet_q, Int.cast_ne_zero, ← hdp]
    omega
  constructor
  · intro h
    simp only [hasFullRowRank, masksOfSize_eq_map, hmin, List.any_eq_true, List.mem_map,
      List.mem_filter,
      List.mem_range, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne] at h
    obtain ⟨cols, ⟨mask, ⟨_, hpop⟩, rfl⟩, hne⟩ := h
    have hcl : ((List.range numCols).filter fun j => mask.testBit j).length = r := hpop
    have hclt : ∀ c ∈ (List.range numCols).filter fun j => mask.testBit j, c < numCols :=
      fun c hc => List.mem_range.1 (List.mem_filter.1 hc).1
    have hdet := (hdet_cols _ hcl hclt).1 hne
    rw [Fintype.linearIndependent_iff]
    intro g hg
    let sub : Matrix (Fin r) (Fin r) ℚ := fun i t =>
      A i ⟨((List.range numCols).filter fun j => mask.testBit j)[t.val]'(by omega),
        hclt _ (List.getElem_mem _)⟩
    have hmul : subᵀ *ᵥ g = 0 := by
      ext t
      have ht := congrFun hg
        ⟨((List.range numCols).filter fun j => mask.testBit j)[t.val]'(by omega),
          hclt _ (List.getElem_mem _)⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at ht
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
      rw [← ht]
      refine Finset.sum_congr rfl fun i _ => by
        rw [Matrix.transpose_apply]
        dsimp only [sub, A]
        ring
    have hadj : subᵀ.adjugate *ᵥ (subᵀ *ᵥ g) = 0 := by rw [hmul, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.det_transpose] at hadj
    intro i
    have hi := congrFun hadj i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
    exact hi.resolve_left hdet
  · intro hli
    have hAT_rank : Aᵀ.rank = r := by
      rw [Matrix.rank, Matrix.range_mulVecLin]
      have hspan : Submodule.span ℚ (Set.range fun i : Fin r => A i) =
          Submodule.span ℚ (Set.range Aᵀ.col) := rfl
      rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
    have hA_rank : A.rank = r := by rw [← Matrix.rank_transpose, hAT_rank]
    have hrange_top : LinearMap.range (Matrix.mulVecLin A) = ⊤ :=
      Submodule.eq_top_of_finrank_eq (by rw [← Matrix.rank, hA_rank, Module.finrank_fin_fun])
    have hcol_span : Submodule.span ℚ (Set.range A.col) = ⊤ := by
      rwa [← Matrix.range_mulVecLin]
    obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range A.col)
    have hs_top : Submodule.span ℚ s = ⊤ := hs_span.trans hcol_span
    have hs_fin : s.Finite := Set.Finite.subset (Set.finite_range _) hs_sub
    have hs_li' : LinearIndependent ℚ (fun u : hs_fin.toFinset => u.val) :=
      hs_li.comp (fun u : hs_fin.toFinset => ⟨u.val, hs_fin.mem_toFinset.1 u.2⟩)
        (fun _ _ h => Subtype.ext (by simpa using congrArg Subtype.val h))
    have hs_card : hs_fin.toFinset.card = r := by
      have h1 := finrank_span_eq_card hs_li'
      have hrng : Set.range (fun u : hs_fin.toFinset => u.val) = s := by
        ext x; simp [Set.Finite.mem_toFinset]
      rw [hrng, hs_top, finrank_top, Module.finrank_fin_fun, Fintype.card_coe] at h1
      exact h1.symm
    have hex_col : ∀ u : hs_fin.toFinset, ∃ j : Fin numCols, A.col j = u.val := fun u =>
      hs_sub (hs_fin.mem_toFinset.1 u.2)
    choose colIdx hcolIdx using hex_col
    have hcolIdx_inj : Function.Injective colIdx := fun u₁ u₂ h =>
      Subtype.ext (by rw [← hcolIdx u₁, ← hcolIdx u₂, h])
    let J : Finset (Fin numCols) := Finset.univ.image colIdx
    have hJcard : J.card = r := by
      rw [Finset.card_image_of_injective _ hcolIdx_inj, Finset.card_univ, Fintype.card_coe, hs_card]
    let emb : Fin r ↪o Fin numCols := J.orderEmbOfFin hJcard
    let mask : ℕ := maskOfList (J.toList.map Fin.val)
    have hmask_lt : mask < 2 ^ numCols :=
      maskOfList_lt_two_pow fun j hj => by
        obtain ⟨x, _, rfl⟩ := List.mem_map.1 hj; exact x.isLt
    have hmask_bit : ∀ j : ℕ, mask.testBit j = true ↔ ∃ x ∈ J, x.val = j := fun j => by
      rw [testBit_maskOfList _ j, decide_eq_true_eq, List.mem_map]
      simp
    let cols := (List.range numCols).filter fun j => mask.testBit j
    have hcols_eq : cols = (List.finRange r).map fun t => (emb t).val := by
      have hnd1 : cols.Nodup := List.nodup_range.filter _
      have hnd2 : ((List.finRange r).map fun t => (emb t).val).Nodup :=
        (List.nodup_finRange r).map fun a b h => emb.injective (Fin.ext h)
      have hsort1 : cols.Pairwise (· < ·) := (List.pairwise_lt_range).filter _
      have hsort2 : ((List.finRange r).map fun t => (emb t).val).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        exact (List.pairwise_lt_finRange r).imp fun h => emb.strictMono h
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
    have hcols_lt : ∀ c ∈ cols, c < numCols := fun c hc =>
      List.mem_range.1 (List.mem_filter.1 hc).1
    let sub : Matrix (Fin r) (Fin r) ℚ := fun i t =>
      A i ⟨cols[t.val]'(by omega), hcols_lt _ (List.getElem_mem _)⟩
    have hsub_col : ∀ t : Fin r, sub.col t = A.col (emb t) := fun t => by
      ext i
      change A i ⟨cols[t.val]'(by omega), _⟩ = A i (emb t)
      congr 1; apply Fin.ext
      simp [hcols_eq]
    have hsub_li : LinearIndependent ℚ sub.col := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hmem_s : ∀ t : Fin r, A.col (emb t) ∈ hs_fin.toFinset := fun t => by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.1 (J.orderEmbOfFin_mem hJcard t)
        rw [← hu, hcolIdx u]
        exact u.2
      have hinj_col : Function.Injective (fun t : Fin r =>
          (⟨A.col (emb t), hmem_s t⟩ : hs_fin.toFinset)) := by
        intro t₁ t₂ h
        have h1 : A.col (emb t₁) = A.col (emb t₂) := congrArg Subtype.val h
        obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.1 (J.orderEmbOfFin_mem hJcard t₁)
        obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.1 (J.orderEmbOfFin_mem hJcard t₂)
        have hu : u₁ = u₂ := Subtype.ext (by rw [← hcolIdx u₁, ← hcolIdx u₂, hu₁, hu₂, h1])
        exact emb.injective (by rw [← hu₁, ← hu₂, hu])
      have hli' : LinearIndependent ℚ (fun t : Fin r => A.col (emb t)) :=
        hs_li'.comp (fun t : Fin r => (⟨A.col (emb t), hmem_s t⟩ : hs_fin.toFinset)) hinj_col
      have hg' : ∑ t : Fin r, g t • A.col (emb t) = 0 := by simpa [hsub_col] using hg
      exact Fintype.linearIndependent_iff.1 hli' g hg'
    have hsub_det : sub.det ≠ 0 := by
      have hinj : Function.Injective (Matrix.mulVecLin sub) := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro x hx
        have hsum : ∑ t : Fin r, x t • sub.col t = 0 := by
          ext i
          have := congrFun (LinearMap.mem_ker.1 hx) i
          simpa [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, mul_comm] using this
        exact funext (Fintype.linearIndependent_iff.1 hsub_li x hsum)
      have hunit : IsUnit (Matrix.mulVecLin sub) :=
        (Module.End.isUnit_iff _).2 ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
      have hdet_ne : LinearMap.det (Matrix.mulVecLin sub) ≠ 0 :=
        (LinearMap.isUnit_iff_isUnit_det _).1 hunit |>.ne_zero
      change LinearMap.det (Matrix.toLin' sub) ≠ 0 at hdet_ne
      rwa [LinearMap.det_toLin'] at hdet_ne
    simp only [hasFullRowRank, masksOfSize_eq_map, hmin, List.any_eq_true, List.mem_map,
      List.mem_filter,
      List.mem_range, beq_iff_eq, Bool.not_eq_true', beq_eq_false_iff_ne]
    exact ⟨cols, ⟨mask, ⟨hmask_lt, hcols_len⟩, rfl⟩, (hdet_cols cols hcols_len hcols_lt).2 hsub_det⟩

theorem solSet_nonempty_of_fullRowRank {k : ℕ} {L : List (ℕ × ℕ)}
    (hL : HasFullRowRank k L) : (BinSystem.solSet (L.map (toBinEq k))).Nonempty := by
  classical
  let A : Matrix (Fin L.length) (Fin k) ℚ := fun i j => binVec (toBinEq k L[i.val]).mask j
  have hAT_rank : Aᵀ.rank = L.length := by
    rw [Matrix.rank, Matrix.range_mulVecLin]
    have hspan : Submodule.span ℚ (Set.range fun i : Fin L.length => A i) =
        Submodule.span ℚ (Set.range Aᵀ.col) := rfl
    rw [← hspan, finrank_span_eq_card hL, Fintype.card_fin]
  have hA_rank : A.rank = L.length := by rw [← Matrix.rank_transpose, hAT_rank]
  have hsurj : Function.Surjective (Matrix.mulVecLin A) :=
    LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
      (by rw [← Matrix.rank, hA_rank, Module.finrank_fin_fun]))
  obtain ⟨w, hw⟩ := hsurj fun i => ((L[i.val].2 : ℕ) : ℚ)
  refine ⟨w, fun eq heq => ?_⟩
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 heq
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
  have hwi := congrFun hw ⟨i, hi⟩
  change (A *ᵥ w) ⟨i, hi⟩ = (L[i].2 : ℚ) at hwi
  simpa [BinEq.satisfies_iff_dotProduct, toBinEq, Matrix.mulVec, dotProduct, A] using hwi

private lemma aug_dependent_iff_subset {k : ℕ} {L : List (ℕ × ℕ)}
    (hL : HasFullRowRank k L) (e : ℕ × ℕ) :
    (¬ LinearIndependent ℚ (fun i : Fin ((L ++ [e]).map (augRow k)).length =>
      fun j : Fin (k + 1) =>
        (((L ++ [e]).map (augRow k))[i.val][j.val]'(by
          rw [List.getElem_map, augRow_length]; exact j.isLt) : ℚ))) ↔
      ∀ w ∈ BinSystem.solSet (L.map (toBinEq k)), (toBinEq k e).Satisfies w := by
  classical
  let r := L.length
  have hlen_m : ((L ++ [e]).map (augRow k)).length = r + 1 := by simp [r]
  let augMat : Fin (r + 1) → Fin (k + 1) → ℚ := fun i j =>
    (((L ++ [e]).map (augRow k))[i.val]'(by omega) |>.get ⟨j.val, by
      rw [List.getElem_map, augRow_length]; exact j.isLt⟩ : ℚ)
  have haug_lt : ∀ (i : Fin r) (j : Fin k),
      augMat i.castSucc j.castSucc = binVec (toBinEq k L[i.val]).mask j := fun i j => by
    have hget : ((L ++ [e]).map (augRow k))[i.val]'(by omega) = augRow k L[i.val] := by
      rw [List.getElem_map, List.getElem_append_left i.isLt]
    dsimp only [augMat]
    rw [List.get_eq_getElem]
    simp only [Fin.val_castSucc, hget, augRow, coeffRow, binVec_apply, toBinEq]
    rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
    by_cases hb : L[i.val].1.testBit j.val = true <;> simp [hb]
  have haug_rhs : ∀ i : Fin r, augMat i.castSucc (Fin.last k) = (L[i.val].2 : ℚ) := fun i => by
    have hget : ((L ++ [e]).map (augRow k))[i.val]'(by omega) = augRow k L[i.val] := by
      rw [List.getElem_map, List.getElem_append_left i.isLt]
    dsimp only [augMat]
    rw [List.get_eq_getElem]
    simp only [Fin.val_castSucc, Fin.val_last, hget, augRow, coeffRow]
    rw [List.getElem_append_right (by simp)]
    simp
  have haug_last_lt : ∀ j : Fin k,
      augMat (Fin.last r) j.castSucc = binVec (toBinEq k e).mask j := fun j => by
    have hget : ((L ++ [e]).map (augRow k))[r]'(by omega) = augRow k e := by
      rw [List.getElem_map, List.getElem_append_right (by omega)]
      simp [r]
    dsimp only [augMat]
    rw [List.get_eq_getElem]
    simp only [Fin.val_last, Fin.val_castSucc, hget, augRow, coeffRow, binVec_apply, toBinEq]
    rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
    by_cases hb : e.1.testBit j.val = true <;> simp [hb]
  have haug_last_rhs : augMat (Fin.last r) (Fin.last k) = (e.2 : ℚ) := by
    have hget : ((L ++ [e]).map (augRow k))[r]'(by omega) = augRow k e := by
      rw [List.getElem_map, List.getElem_append_right (by omega)]
      simp [r]
    dsimp only [augMat]
    rw [List.get_eq_getElem]
    simp only [Fin.val_last, hget, augRow, coeffRow]
    rw [List.getElem_append_right (by simp)]
    simp
  have hli_equiv :
      LinearIndependent ℚ (fun i : Fin ((L ++ [e]).map (augRow k)).length =>
        fun j : Fin (k + 1) =>
          (((L ++ [e]).map (augRow k))[i.val][j.val]'(by
            rw [List.getElem_map, augRow_length]; exact j.isLt) : ℚ)) ↔
      LinearIndependent ℚ augMat := by
    have heq : (fun i : Fin ((L ++ [e]).map (augRow k)).length => fun j : Fin (k + 1) =>
        (((L ++ [e]).map (augRow k))[i.val][j.val]'(by
          rw [List.getElem_map, augRow_length]; exact j.isLt) : ℚ)) =
        augMat ∘ finCongr hlen_m := by
      ext i j; simp [augMat]
    rw [heq]
    exact linearIndependent_equiv (finCongr hlen_m)
  rw [hli_equiv]
  have hinit_li : LinearIndependent ℚ (fun i : Fin r => augMat i.castSucc) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine Fintype.linearIndependent_iff.1 hL c (funext fun j => ?_)
    have := congrFun hc j.castSucc
    simpa [Finset.sum_apply, haug_lt] using this
  constructor
  · intro hnot w hw
    rw [Fintype.linearIndependent_iff] at hnot
    push Not at hnot
    obtain ⟨c, hc0, i₀, hi₀⟩ := hnot
    have hclast : c (Fin.last r) ≠ 0 := by
      intro h0
      rw [Fin.sum_univ_castSucc, h0, zero_smul, add_zero] at hc0
      have hc_zero := Fintype.linearIndependent_iff.1 hinit_li (fun i => c i.castSucc) hc0
      exact Fin.lastCases (motive := fun i => c i ≠ 0 → False) (fun h => h h0)
        (fun i h => h (hc_zero i)) i₀ hi₀
    have hcomb : augMat (Fin.last r) =
        ∑ i : Fin r, (-(c i.castSucc / c (Fin.last r))) • augMat i.castSucc := by
      rw [Fin.sum_univ_castSucc] at hc0
      ext j
      have hj := congrFun hc0 j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
      have h1 : c (Fin.last r) * augMat (Fin.last r) j =
          -(∑ i : Fin r, c i.castSucc * augMat i.castSucc j) := by linarith
      calc augMat (Fin.last r) j
          = (c (Fin.last r) * augMat (Fin.last r) j) / c (Fin.last r) :=
            (mul_div_cancel_left₀ _ hclast).symm
        _ = -(∑ i : Fin r, c i.castSucc * augMat i.castSucc j) / c (Fin.last r) := by rw [h1]
        _ = ∑ i : Fin r, -(c i.castSucc / c (Fin.last r)) * augMat i.castSucc j := by
            rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
    change binVec (toBinEq k e).mask ⬝ᵥ w = (e.2 : ℚ)
    have hdot : binVec (toBinEq k e).mask ⬝ᵥ w =
        ∑ i : Fin r, (-(c i.castSucc / c (Fin.last r))) *
          (binVec (toBinEq k L[i.val]).mask ⬝ᵥ w) := by
      simp only [dotProduct]
      calc ∑ j : Fin k, binVec (toBinEq k e).mask j * w j
          = ∑ j : Fin k, (∑ i : Fin r, -(c i.castSucc / c (Fin.last r)) *
              binVec (toBinEq k L[i.val]).mask j) * w j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hcj := congrFun hcomb j.castSucc
            simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, haug_last_lt, haug_lt] at hcj
            rw [hcj]
        _ = ∑ i : Fin r, -(c i.castSucc / c (Fin.last r)) *
              ∑ j : Fin k, binVec (toBinEq k L[i.val]).mask j * w j := by
            simp_rw [Finset.sum_mul, mul_assoc, Finset.mul_sum]
            exact Finset.sum_comm
    rw [hdot]
    have hwi : ∀ i : Fin r, binVec (toBinEq k L[i.val]).mask ⬝ᵥ w = (L[i.val].2 : ℚ) := fun i =>
      hw (toBinEq k L[i.val]) (List.mem_map.2 ⟨L[i.val], List.getElem_mem _, rfl⟩)
    simp_rw [hwi]
    have hlast := congrFun hcomb (Fin.last k)
    simpa [Finset.sum_apply, haug_last_rhs, haug_rhs] using hlast.symm
  · intro hsub
    obtain ⟨w₀, hw₀⟩ := solSet_nonempty_of_fullRowRank hL
    have he_w₀ : (toBinEq k e).Satisfies w₀ := hsub w₀ hw₀
    let A : Matrix (Fin r) (Fin k) ℚ := fun i j => binVec (toBinEq k L[i.val]).mask j
    let f_e : (Fin k → ℚ) →ₗ[ℚ] ℚ :=
      { toFun := fun v => binVec (toBinEq k e).mask ⬝ᵥ v
        map_add' := fun u v => dotProduct_add _ _ _
        map_smul' := fun a v => by simp [dotProduct_smul] }
    have hker_sub : LinearMap.ker (Matrix.mulVecLin A) ≤ LinearMap.ker f_e := by
      intro v hv
      have hAv : A *ᵥ v = 0 := LinearMap.mem_ker.1 hv
      have hw1 : w₀ + v ∈ BinSystem.solSet (L.map (toBinEq k)) := by
        intro eq heq
        obtain ⟨e', he', rfl⟩ := List.mem_map.1 heq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he'
        have h1 : binVec (toBinEq k L[i]).mask ⬝ᵥ w₀ = (L[i].2 : ℚ) :=
          hw₀ _ (List.mem_map.2 ⟨L[i], List.getElem_mem _, rfl⟩)
        have h2 : binVec (toBinEq k L[i]).mask ⬝ᵥ v = 0 := congrFun hAv ⟨i, hi⟩
        change binVec (toBinEq k L[i]).mask ⬝ᵥ (w₀ + v) = (L[i].2 : ℚ)
        rw [dotProduct_add, h1, h2, add_zero]
      have h1 : binVec (toBinEq k e).mask ⬝ᵥ (w₀ + v) = (e.2 : ℚ) := hsub (w₀ + v) hw1
      have h2 : binVec (toBinEq k e).mask ⬝ᵥ w₀ = (e.2 : ℚ) := he_w₀
      rw [dotProduct_add] at h1
      exact LinearMap.mem_ker.2 (by dsimp [f_e]; linarith)
    have hAT_rank : Aᵀ.rank = r := by
      rw [Matrix.rank, Matrix.range_mulVecLin]
      have hspan : Submodule.span ℚ (Set.range fun i : Fin r => A i) =
          Submodule.span ℚ (Set.range Aᵀ.col) := rfl
      rw [← hspan, finrank_span_eq_card hL, Fintype.card_fin]
    have hsurj : Function.Surjective (Matrix.mulVecLin A) :=
      LinearMap.range_eq_top.1 (Submodule.eq_top_of_finrank_eq
        (by rw [← Matrix.rank, ← Matrix.rank_transpose, hAT_rank, Module.finrank_fin_fun]))
    let g_e : (Fin r → ℚ) →ₗ[ℚ] ℚ :=
      (Submodule.liftQ (LinearMap.ker (Matrix.mulVecLin A)) f_e hker_sub).comp
        ((Matrix.mulVecLin A).quotKerEquivOfSurjective hsurj).symm.toLinearMap
    have hg_comp : ∀ v, g_e (A *ᵥ v) = binVec (toBinEq k e).mask ⬝ᵥ v := fun v => by
      have hq : (Matrix.mulVecLin A).quotKerEquivOfSurjective hsurj (Submodule.Quotient.mk v) =
          A *ᵥ v := rfl
      rw [← hq]
      simp only [g_e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.symm_apply_apply]
      exact Submodule.liftQ_apply _ _ _
    let c : Fin r → ℚ := fun i => g_e (Pi.single i 1)
    have hrow_comb : ∀ j : Fin k, binVec (toBinEq k e).mask j = ∑ i : Fin r, c i * A i j := by
      intro j
      have hv := hg_comp (Pi.single j 1)
      have hcol : A *ᵥ Pi.single j 1 = ∑ i : Fin r, A i j • Pi.single i 1 := by
        ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol, map_sum] at hv
      simp only [map_smul, smul_eq_mul, dotProduct_single, mul_one] at hv
      rw [← hv]; refine Finset.sum_congr rfl fun i _ => by ring
    have hrhs_comb : (e.2 : ℚ) = ∑ i : Fin r, c i * (L[i.val].2 : ℚ) := by
      have hv := hg_comp w₀
      have hAw₀ : A *ᵥ w₀ = ∑ i : Fin r, (L[i.val].2 : ℚ) • Pi.single i 1 := by
        ext i
        have hwi : binVec (toBinEq k L[i.val]).mask ⬝ᵥ w₀ = (L[i.val].2 : ℚ) :=
          hw₀ _ (List.mem_map.2 ⟨L[i.val], List.getElem_mem _, rfl⟩)
        simpa [Matrix.mulVec, A, Pi.single_apply] using hwi
      rw [hAw₀, map_sum] at hv
      simp only [map_smul, smul_eq_mul] at hv
      have he2 : binVec (toBinEq k e).mask ⬝ᵥ w₀ = (e.2 : ℚ) := he_w₀
      rw [he2] at hv
      rw [← hv]; refine Finset.sum_congr rfl fun i _ => by ring
    intro hli
    have hcomb : ∑ i : Fin (r + 1),
        (Fin.lastCases (motive := fun _ => ℚ) (-1 : ℚ) c i) • augMat i = 0 := by
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
      ext j
      refine Fin.lastCases ?_ (fun j' => ?_) j
      · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          haug_rhs, haug_last_rhs, ← hrhs_comb]
        ring
      · simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          haug_lt, haug_last_lt, hrow_comb j', A]
        ring
    have hzero := Fintype.linearIndependent_iff.1 hli _ hcomb (Fin.last r)
    simp at hzero

theorem addEq_correct {k cap : ℕ} {L : List (ℕ × ℕ)} (hL : HasFullRowRank k L) (e : ℕ × ℕ)
    (hcap1 : 2 ^ (k + 1) ≤ cap) (hcap2 : (k + 1).factorial ≤ cap) :
    match addEq k cap L e with
    | none => (BinSystem.solSet (L.map (toBinEq k)) ∩ {w | (toBinEq k e).Satisfies w}) = ∅
    | some L' =>
        HasFullRowRank k L' ∧ L'.length ≤ k ∧
        BinSystem.solSet (L'.map (toBinEq k)) =
          BinSystem.solSet (L.map (toBinEq k)) ∩ {w | (toBinEq k e).Satisfies w} := by
  have hLlen : L.length ≤ k := by
    have := LinearIndependent.fintype_card_le_finrank hL
    simpa [Module.finrank_fin_fun] using this
  have hcap_k : 2 ^ k ≤ cap := (Nat.pow_le_pow_right (by omega) (Nat.le_succ k)).trans hcap1
  have hcap_f : (L ++ [e]).length.factorial ≤ cap :=
    (Nat.factorial_le (by simp; omega)).trans hcap2
  have hcoeff_rows : ∀ row ∈ (L ++ [e]).map (coeffRow k), row.length = k := by
    intro row hr; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr; simp [coeffRow]
  have haug_rows : ∀ row ∈ (L ++ [e]).map (augRow k), row.length = k + 1 := by
    intro row hr; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr; exact augRow_length k x
  have hhr1 := hasFullRowRank_iff ((L ++ [e]).map (coeffRow k)) hcoeff_rows hcap_k
    (by simpa using hcap_f)
  have hhr2 := hasFullRowRank_iff ((L ++ [e]).map (augRow k)) haug_rows hcap1
    (by simpa using hcap_f)
  have heq_len : ((L ++ [e]).map (coeffRow k)).length = (L ++ [e]).length := by simp
  have hcoeff_equiv :
      LinearIndependent ℚ (fun i : Fin ((L ++ [e]).map (coeffRow k)).length => fun j : Fin k =>
        (((L ++ [e]).map (coeffRow k))[i.val][j.val]'(by
          rw [List.getElem_map]; simp [coeffRow]) : ℚ)) ↔
      HasFullRowRank k (L ++ [e]) := by
    have hfun : (fun i : Fin ((L ++ [e]).map (coeffRow k)).length => fun j : Fin k =>
        (((L ++ [e]).map (coeffRow k))[i.val][j.val]'(by
          rw [List.getElem_map]; simp [coeffRow]) : ℚ)) =
        (fun i : Fin (L ++ [e]).length => binVec (toBinEq k (L ++ [e])[i.val]).mask) ∘
          finCongr heq_len := by
      ext i j
      simp only [Function.comp_apply, List.getElem_map, coeffRow, List.getElem_range, binVec_apply,
        toBinEq, finCongr_apply, Fin.val_cast]
      split_ifs <;> simp
    rw [hfun]
    exact linearIndependent_equiv (finCongr heq_len)
  unfold addEq
  by_cases h1 : hasFullRowRank ((L ++ [e]).map (coeffRow k)) k cap = true
  · simp only [h1, ↓reduceIte]
    have hli : HasFullRowRank k (L ++ [e]) := hcoeff_equiv.1 (hhr1.1 h1)
    have hlen' : (L ++ [e]).length ≤ k := by
      have := LinearIndependent.fintype_card_le_finrank hli
      simpa [Module.finrank_fin_fun] using this
    refine ⟨hli, hlen', ?_⟩
    ext w
    simp only [BinSystem.mem_solSet, List.map_append, List.map_cons, List.map_nil,
      Set.mem_inter_iff,
      Set.mem_ofPred_eq, List.mem_append, List.mem_singleton]
    constructor
    · intro h
      exact ⟨fun eq heq => h eq (Or.inl heq), h _ (Or.inr rfl)⟩
    · rintro ⟨hL', he'⟩ eq (heq | rfl)
      · exact hL' eq heq
      · exact he'
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : hasFullRowRank ((L ++ [e]).map (augRow k)) (k + 1) cap = true
    · simp only [h2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hdep_coeff : ¬ HasFullRowRank k (L ++ [e]) := fun hli => h1 (hhr1.2 (hcoeff_equiv.2 hli))
      have hli_aug := hhr2.1 h2
      rw [Set.eq_empty_iff_forall_notMem]
      rintro w ⟨hwL, hwe⟩
      rw [HasFullRowRank, Fintype.linearIndependent_iff] at hdep_coeff
      push Not at hdep_coeff
      obtain ⟨c, hc0, i₀, hi₀⟩ := hdep_coeff
      have hlen_a : ((L ++ [e]).map (augRow k)).length = (L ++ [e]).length := by simp
      have haug_zero : ∑ i : Fin ((L ++ [e]).map (augRow k)).length,
          c (finCongr hlen_a i) • (fun j : Fin (k + 1) =>
            (((L ++ [e]).map (augRow k))[i.val][j.val]'(by
              rw [List.getElem_map, augRow_length]; exact j.isLt) : ℚ)) = 0 := by
        ext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hrhs : ∀ i : Fin ((L ++ [e]).map (augRow k)).length,
              (((L ++ [e]).map (augRow k))[i.val][k]'(by
                rw [List.getElem_map, augRow_length]; omega) : ℚ) =
              binVec (toBinEq k ((L ++ [e])[i.val]'(by omega))).mask ⬝ᵥ w := by
            intro i
            have hget : ((L ++ [e]).map (augRow k))[i.val] =
                augRow k ((L ++ [e])[i.val]'(by omega)) := List.getElem_map _
            simp only [hget, augRow, coeffRow]
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_map, List.length_range, Nat.sub_self, List.getElem_singleton]
            by_cases hi : i.val < L.length
            · rw [List.getElem_append_left hi]
              exact (hwL _ (List.mem_map.2 ⟨L[i.val], List.getElem_mem _, rfl⟩)).symm
            · have hieq : i.val = L.length := by
                have hi' := i.isLt
                simp only [List.length_map, List.length_append, List.length_singleton] at hi'
                omega
              have hge : (L ++ [e])[i.val]'(by omega) = e := by
                rw [List.getElem_append_right (by omega)]; simp [hieq]
              rw [hge]
              exact hwe.symm
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fin.val_last, Pi.zero_apply]
          simp_rw [hrhs, dotProduct, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_eq_zero fun j' _ => ?_
          have hj' := congrFun hc0 j'
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj'
          have h1 : ∑ i : Fin ((L ++ [e]).map (augRow k)).length,
              c (finCongr hlen_a i) *
                (binVec (toBinEq k ((L ++ [e])[i.val]'(by omega))).mask j' * w j') =
              (∑ i : Fin (L ++ [e]).length,
                c i * binVec (toBinEq k (L ++ [e])[i.val]).mask j') * w j' := by
            rw [Finset.sum_mul]
            refine Fintype.sum_equiv (finCongr hlen_a) _ _ fun i => by
              simp only [finCongr_apply, Fin.val_cast]; ring
          rw [h1, hj', zero_mul]
        · have hj' := congrFun hc0 j'
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj' ⊢
          rw [← hj']
          refine Fintype.sum_equiv (finCongr hlen_a) _ _ fun i => ?_
          have hget : ((L ++ [e]).map (augRow k))[i.val] =
              augRow k ((L ++ [e])[i.val]'(by omega)) := List.getElem_map _
          simp only [hget, augRow, coeffRow, Fin.val_castSucc, binVec_apply, toBinEq,
            finCongr_apply,
            Fin.val_cast]
          rw [List.getElem_append_left (by simp), List.getElem_map, List.getElem_range]
          by_cases hb : ((L ++ [e])[i.val]'(by omega)).1.testBit j'.val = true <;> simp [hb]
      have h0 := Fintype.linearIndependent_iff.1 hli_aug _ haug_zero (finCongr hlen_a.symm i₀)
      exact hi₀ (by simpa using h0)
    · simp only [Bool.eq_false_iff.2 h2, Bool.not_false, ↓reduceIte]
      have hsub : ∀ w ∈ BinSystem.solSet (L.map (toBinEq k)), (toBinEq k e).Satisfies w :=
        (aug_dependent_iff_subset hL e).1 (fun hli => h2 (hhr2.2 hli))
      refine ⟨hL, hLlen, ?_⟩
      ext w
      simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, iff_self_and]
      exact hsub w

theorem addEqs_correct {k cap : ℕ} (hcap1 : 2 ^ (k + 1) ≤ cap) (hcap2 : (k + 1).factorial ≤ cap)
    (L : List (ℕ × ℕ)) (hL : HasFullRowRank k L) (eqs : List (ℕ × ℕ)) :
    match addEqs k cap L eqs with
    | none => (BinSystem.solSet (L.map (toBinEq k)) ∩
        {w | ∀ e ∈ eqs, (toBinEq k e).Satisfies w}) = ∅
    | some L' =>
        HasFullRowRank k L' ∧ L'.length ≤ k ∧
        BinSystem.solSet (L'.map (toBinEq k)) =
          BinSystem.solSet (L.map (toBinEq k)) ∩ {w | ∀ e ∈ eqs, (toBinEq k e).Satisfies w} := by
  induction eqs generalizing L with
  | nil =>
    have hLlen : L.length ≤ k := by
      have := LinearIndependent.fintype_card_le_finrank hL
      simpa [Module.finrank_fin_fun] using this
    simp only [addEqs, List.foldl_nil]
    exact ⟨hL, hLlen, by simp⟩
  | cons e rest ih =>
    simp only [addEqs, List.foldl_cons]
    have h1 := addEq_correct hL e hcap1 hcap2
    cases hadd : addEq k cap L e with
    | none =>
      rw [hadd] at h1
      have hfold_none : rest.foldl (fun acc e =>
          match acc with | none => none | some cur => addEq k cap cur e) none = none := by
        clear h1 ih hadd
        induction rest with
        | nil => rfl
        | cons _ _ ihr => simpa using ihr
      rw [hfold_none]
      rw [Set.eq_empty_iff_forall_notMem] at h1 ⊢
      rintro w ⟨hwL, hwAll⟩
      exact h1 w ⟨hwL, hwAll e (List.mem_cons_self ..)⟩
    | some L1 =>
      rw [hadd] at h1
      obtain ⟨hL1, _, hsol1⟩ := h1
      have hih := ih L1 hL1
      change match addEqs k cap L1 rest with
        | none => (BinSystem.solSet (L.map (toBinEq k)) ∩
            {w | ∀ e_1 ∈ e :: rest, (toBinEq k e_1).Satisfies w}) = ∅
        | some L' => HasFullRowRank k L' ∧ L'.length ≤ k ∧
            BinSystem.solSet (L'.map (toBinEq k)) = BinSystem.solSet (L.map (toBinEq k)) ∩
              {w | ∀ e_1 ∈ e :: rest, (toBinEq k e_1).Satisfies w}
      cases hres : addEqs k cap L1 rest with
      | none =>
        rw [hres] at hih
        rw [Set.eq_empty_iff_forall_notMem] at hih ⊢
        rintro w ⟨hwL, hwAll⟩
        refine hih w ⟨?_, fun e' he' => hwAll e' (List.mem_cons_of_mem _ he')⟩
        rw [hsol1]
        exact ⟨hwL, hwAll e (List.mem_cons_self ..)⟩
      | some L2 =>
        rw [hres] at hih
        obtain ⟨hL2, hL2len, hsol2⟩ := hih
        refine ⟨hL2, hL2len, ?_⟩
        rw [hsol2, hsol1]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, List.mem_cons, forall_eq_or_imp]
        tauto

theorem sameSolSet_iff {k cap : ℕ} {L₁ L₂ : List (ℕ × ℕ)}
    (hL₁ : HasFullRowRank k L₁) (hL₂ : HasFullRowRank k L₂)
    (hcap1 : 2 ^ (k + 1) ≤ cap) (hcap2 : (k + 1).factorial ≤ cap) :
    sameSolSet k cap L₁ L₂ = true ↔
      BinSystem.solSet (L₁.map (toBinEq k)) = BinSystem.solSet (L₂.map (toBinEq k)) := by
  have hL₁len : L₁.length ≤ k := by
    have := LinearIndependent.fintype_card_le_finrank hL₁
    simpa [Module.finrank_fin_fun] using this
  have hcap_f : (L₁.length + 1).factorial ≤ cap :=
    (Nat.factorial_le (by omega)).trans hcap2
  have hall_iff :
      (L₂.all fun e => !hasFullRowRank ((L₁ ++ [e]).map (augRow k)) (k + 1) cap) = true ↔
      BinSystem.solSet (L₁.map (toBinEq k)) ⊆ BinSystem.solSet (L₂.map (toBinEq k)) := by
    simp only [List.all_eq_true, Bool.not_eq_true', Bool.eq_false_iff]
    constructor
    · intro h w hw eq heq
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 heq
      have haug_rows : ∀ row ∈ (L₁ ++ [e]).map (augRow k), row.length = k + 1 := by
        intro row hr; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr; exact augRow_length k x
      have hhr := hasFullRowRank_iff ((L₁ ++ [e]).map (augRow k)) haug_rows hcap1
        (by simpa using hcap_f)
      exact (aug_dependent_iff_subset hL₁ e).1 (fun hli => h e he (hhr.2 hli)) w hw
    · intro hsub e he hhr_true
      have haug_rows : ∀ row ∈ (L₁ ++ [e]).map (augRow k), row.length = k + 1 := by
        intro row hr; obtain ⟨x, _, rfl⟩ := List.mem_map.1 hr; exact augRow_length k x
      have hhr := hasFullRowRank_iff ((L₁ ++ [e]).map (augRow k)) haug_rows hcap1
        (by simpa using hcap_f)
      exact ((aug_dependent_iff_subset hL₁ e).2 fun w hw =>
        hsub hw (toBinEq k e) (List.mem_map.2 ⟨e, he, rfl⟩)) (hhr.1 hhr_true)
  have hker_dim : ∀ (L : List (ℕ × ℕ)), HasFullRowRank k L →
      let A : Matrix (Fin L.length) (Fin k) ℚ := fun i j => binVec (toBinEq k L[i.val]).mask j
      Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin A)) + L.length = k := by
    intro L hL A
    have hAT_rank : Aᵀ.rank = L.length := by
      rw [Matrix.rank, Matrix.range_mulVecLin]
      have hspan : Submodule.span ℚ (Set.range fun i : Fin L.length => A i) =
          Submodule.span ℚ (Set.range Aᵀ.col) := rfl
      rw [← hspan, finrank_span_eq_card hL, Fintype.card_fin]
    have hA_rank : A.rank = L.length := by rw [← Matrix.rank_transpose, hAT_rank]
    have hrn := LinearMap.finrank_range_add_finrank_ker (Matrix.mulVecLin A)
    rw [Module.finrank_fin_fun] at hrn
    change Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin A)) + L.length = k
    rw [← Matrix.rank, hA_rank] at hrn
    omega
  have hmem_ker : ∀ (w₀ : Fin k → ℚ) (L : List (ℕ × ℕ)) (A : Matrix (Fin L.length) (Fin k) ℚ),
      (∀ i j, A i j = binVec (toBinEq k L[i.val]).mask j) →
      w₀ ∈ BinSystem.solSet (L.map (toBinEq k)) →
      ∀ v, v ∈ LinearMap.ker (Matrix.mulVecLin A) ↔
        w₀ + v ∈ BinSystem.solSet (L.map (toBinEq k)) := by
    intro w₀ L A hA hw₀L v
    constructor
    · intro hv eq heq
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 heq
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 he
      have h1 : binVec (toBinEq k L[i]).mask ⬝ᵥ w₀ = (L[i].2 : ℚ) :=
        hw₀L _ (List.mem_map.2 ⟨L[i], List.getElem_mem _, rfl⟩)
      have h2 : binVec (toBinEq k L[i]).mask ⬝ᵥ v = 0 := by
        have := congrFun (LinearMap.mem_ker.1 hv) ⟨i, hi⟩
        simpa [Matrix.mulVecLin_apply, Matrix.mulVec, hA] using this
      change binVec (toBinEq k L[i]).mask ⬝ᵥ (w₀ + v) = (L[i].2 : ℚ)
      rw [dotProduct_add, h1, h2, add_zero]
    · intro hv
      rw [LinearMap.mem_ker]
      ext i
      have h1 : binVec (toBinEq k L[i.val]).mask ⬝ᵥ w₀ = (L[i.val].2 : ℚ) :=
        hw₀L _ (List.mem_map.2 ⟨L[i.val], List.getElem_mem _, rfl⟩)
      have h2 : binVec (toBinEq k L[i.val]).mask ⬝ᵥ (w₀ + v) = (L[i.val].2 : ℚ) :=
        hv _ (List.mem_map.2 ⟨L[i.val], List.getElem_mem _, rfl⟩)
      rw [dotProduct_add] at h2
      change (A *ᵥ v) i = 0
      simp only [Matrix.mulVec, hA]
      change binVec (toBinEq k L[i.val]).mask ⬝ᵥ v = 0
      linarith
  simp only [sameSolSet, Bool.and_eq_true, beq_iff_eq, hall_iff]
  constructor
  · rintro ⟨hlen_eq, hsub⟩
    obtain ⟨w₀, hw₀⟩ := solSet_nonempty_of_fullRowRank hL₁
    let A₁ : Matrix (Fin L₁.length) (Fin k) ℚ := fun i j => binVec (toBinEq k L₁[i.val]).mask j
    let A₂ : Matrix (Fin L₂.length) (Fin k) ℚ := fun i j => binVec (toBinEq k L₂[i.val]).mask j
    have hker_le : LinearMap.ker (Matrix.mulVecLin A₁) ≤ LinearMap.ker (Matrix.mulVecLin A₂) :=
      fun v hv => (hmem_ker w₀ L₂ A₂ (fun _ _ => rfl) (hsub hw₀) v).2
        (hsub ((hmem_ker w₀ L₁ A₁ (fun _ _ => rfl) hw₀ v).1 hv))
    have hdim1 : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin A₁)) + L₁.length = k :=
      hker_dim L₁ hL₁
    have hdim2 : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin A₂)) + L₂.length = k :=
      hker_dim L₂ hL₂
    have hker_eq : LinearMap.ker (Matrix.mulVecLin A₁) = LinearMap.ker (Matrix.mulVecLin A₂) :=
      Submodule.eq_of_le_of_finrank_eq hker_le (by omega)
    ext w
    have hw_eq : w = w₀ + (w - w₀) := by abel
    rw [hw_eq, ← hmem_ker w₀ L₁ A₁ (fun _ _ => rfl) hw₀,
      ← hmem_ker w₀ L₂ A₂ (fun _ _ => rfl) (hsub hw₀), hker_eq]
  · intro heq
    refine ⟨?_, heq.subset⟩
    obtain ⟨w₀, hw₀⟩ := solSet_nonempty_of_fullRowRank hL₁
    let A₁ : Matrix (Fin L₁.length) (Fin k) ℚ := fun i j => binVec (toBinEq k L₁[i.val]).mask j
    let A₂ : Matrix (Fin L₂.length) (Fin k) ℚ := fun i j => binVec (toBinEq k L₂[i.val]).mask j
    have hker_eq : LinearMap.ker (Matrix.mulVecLin A₁) = LinearMap.ker (Matrix.mulVecLin A₂) := by
      ext v
      rw [hmem_ker w₀ L₁ A₁ (fun _ _ => rfl) hw₀,
        hmem_ker w₀ L₂ A₂ (fun _ _ => rfl) (heq ▸ hw₀), heq]
    have hdim1 : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin A₁)) + L₁.length = k :=
      hker_dim L₁ hL₁
    have hdim2 : Module.finrank ℚ (LinearMap.ker (Matrix.mulVecLin A₂)) + L₂.length = k :=
      hker_dim L₂ hL₂
    rw [hker_eq] at hdim1
    omega

end Papers.arxiv_1706_07851
