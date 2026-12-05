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

public import Papers.arxiv_1706_07851.Instances

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pure-`ℕ` Determinants, Permutations, Bitmasks, and Kahn Topological Ordering

This module provides the pure-`ℕ` executable primitives underlying our padded FPT decider:

## Main definitions

* `absDiff`, `maskOfList`, `popcount`, `masksOfSize`, `allTuples`: pure-`ℕ` bitmask and tuple
  utilities with explicit unary truncation caps.
* `kahnNext`, `kahnOrder`, `kahnTopOrder`: executable Kahn topological ordering of a valid
  `FlowDAG`.
* `insertAt`, `allPerms`, `permProd`, `detPair`: pure-`ℕ` parity-split determinant evaluator.

## Main results

* `kahnOrder_length`, `kahnOrder_nodup`, `kahnTopOrder_vertex_val`, `kahnTopOrder_ord_val`.
* `allPerms_length`, `detPair_eq_det`: exact agreement of `detPair` with `Matrix.det`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset
open scoped Matrix

/-! ### Elementary arithmetic, list, and bitmask helpers -/

/-- Absolute difference of two naturals. -/
@[expose] def absDiff (a b : ℕ) : ℕ :=
  if b ≤ a then a - b else b - a

theorem absDiff_eq_ite (a b : ℕ) :
    absDiff a b = if b ≤ a then a - b else b - a := rfl

theorem absDiff_eq_natAbs (a b : ℕ) :
    absDiff a b = Int.natAbs ((a : ℤ) - (b : ℤ)) := by
  unfold absDiff
  split_ifs with h <;> omega

/-- Index of the `i`-th element in a duplicate-free list is `i`. -/
theorem list_idxOf_getElem {α : Type*} [BEq α] [LawfulBEq α] {l : List α} (hnd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.idxOf l[i] = i := by
  induction l generalizing i with
  | nil => cases hi
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    cases i with
    | zero => simp [List.idxOf_cons_self]
    | succ i =>
      have hne : a ≠ as[i]'(by simpa using hi) := fun h => hnd.1 (h ▸ List.getElem_mem _)
      rw [List.getElem_cons_succ, List.idxOf_cons_ne _ hne, ih hnd.2 i (by simpa using hi)]

/-- Bitmask with bits set at positions in `l`. -/
@[expose] def maskOfList (l : List ℕ) : ℕ :=
  l.foldl (fun acc j => acc ||| 2 ^ j) 0

/-- Popcount of the lowest `m` bits of `mask`. -/
@[expose] def popcount (m mask : ℕ) : ℕ :=
  ((List.range m).filter fun j => mask.testBit j).length

theorem popcount_eq_length (m mask : ℕ) :
    popcount m mask = ((List.range m).filter fun j => mask.testBit j).length := rfl

/-- All `r`-element strictly increasing subsets of `{0, ..., m - 1}`, enumerated via bitmasks
below `min cap (2 ^ m)`. -/
@[expose] def masksOfSize (m r cap : ℕ) : List (List ℕ) :=
  ((List.range (min cap (2 ^ m))).filter fun mask => popcount m mask == r).map fun mask =>
    (List.range m).filter fun j => mask.testBit j

theorem masksOfSize_eq_map (m r cap : ℕ) :
    masksOfSize m r cap =
      ((List.range (min cap (2 ^ m))).filter fun mask => popcount m mask == r).map fun mask =>
        (List.range m).filter fun j => mask.testBit j := rfl

/-- All `len`-tuples with entries drawn from `xs`, capped at `cap` tuples at each step. -/
@[expose] def allTuples (xs : List ℕ) (len cap : ℕ) : List (List ℕ) :=
  (List.range len).foldl
    (fun acc _ => (acc.flatMap fun t => xs.map fun a => t ++ [a]).take cap)
    [[]]

theorem allTuples_zero (xs : List ℕ) (cap : ℕ) : allTuples xs 0 cap = [[]] := rfl

theorem allTuples_succ (xs : List ℕ) (len cap : ℕ) :
    allTuples xs (len + 1) cap =
      ((allTuples xs len cap).flatMap fun t => xs.map fun a => t ++ [a]).take cap := by
  simp [allTuples, List.range_succ, List.foldl_append]

theorem factorial_le_two_pow_sq (n : ℕ) : n.factorial ≤ 2 ^ (n ^ 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.factorial_succ]
    have h1 : n + 1 ≤ 2 ^ (2 * n + 1) := by
      have hlt : 2 * n + 1 < 2 ^ (2 * n + 1) := Nat.lt_two_pow_self
      omega
    calc (n + 1) * n.factorial
        ≤ 2 ^ (2 * n + 1) * 2 ^ (n ^ 2) := Nat.mul_le_mul h1 ih
      _ = 2 ^ (2 * n + 1 + n ^ 2) := (pow_add 2 _ _).symm
      _ = 2 ^ ((n + 1) ^ 2) := by congr 1; ring

theorem two_pow_succ_le_cap (k : ℕ) : 2 ^ (k + 1) ≤ 2 ^ ((k + 1) ^ 2) := by
  refine Nat.pow_le_pow_right (by omega) ?_
  have : 1 ≤ k + 1 := by omega
  nlinarith

theorem pow_self_le_cap (k : ℕ) : k ^ k ≤ 2 ^ ((k + 1) ^ 2) := by
  calc k ^ k
      ≤ (2 ^ k) ^ k := Nat.pow_le_pow_left Nat.lt_two_pow_self.le k
    _ = 2 ^ (k * k) := (pow_mul 2 k k).symm
    _ ≤ 2 ^ ((k + 1) ^ 2) := Nat.pow_le_pow_right (by omega) (by nlinarith)

theorem two_mul_sq_mul_fact_add_two_le_cap {k : ℕ} (hk : 1 ≤ k) :
    2 * k ^ 2 * k.factorial + 2 ≤ 2 ^ ((k + 1) ^ 2) := by
  have h1 : ∀ n, 1 ≤ n → 2 * n ^ 2 + 2 ≤ 2 ^ (2 * n + 1) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero => norm_num
      | succ m =>
        have hih := ih (by omega)
        have hpow : 2 ^ (2 * (m + 1 + 1) + 1) = 4 * 2 ^ (2 * (m + 1) + 1) := by
          rw [show 2 * (m + 1 + 1) + 1 = (2 * (m + 1) + 1) + 2 by omega, pow_add]; ring
        rw [hpow]
        nlinarith
  have hfact := factorial_le_two_pow_sq k
  have hfp : 1 ≤ k.factorial := Nat.factorial_pos k
  calc 2 * k ^ 2 * k.factorial + 2
      ≤ (2 * k ^ 2 + 2) * k.factorial := by nlinarith
    _ ≤ 2 ^ (2 * k + 1) * 2 ^ (k ^ 2) := Nat.mul_le_mul (h1 k hk) hfact
    _ = 2 ^ ((k + 1) ^ 2) := by rw [← pow_add]; congr 1; ring

theorem tube_width_pow_le_cap {r k : ℕ} (hr : r ≤ k) (hk : 1 ≤ k) :
    (2 * r + 3) ^ r ≤ 2 ^ ((k + 1) ^ 2) := by
  have hlin : ∀ n, 1 ≤ n → 2 * n + 3 ≤ 2 ^ (n + 2) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ m ih =>
      intro _
      cases m with
      | zero => norm_num
      | succ m =>
        have hih := ih (by omega)
        have hp : 2 ^ (m + 1 + 1 + 2) = 2 * 2 ^ (m + 1 + 2) := by
          rw [show m + 1 + 1 + 2 = (m + 1 + 2) + 1 by omega, pow_succ]; ring
        omega
  have hbase : 2 * r + 3 ≤ 2 ^ (k + 2) := le_trans (by omega) (hlin k hk)
  calc (2 * r + 3) ^ r
      ≤ (2 ^ (k + 2)) ^ r := Nat.pow_le_pow_left hbase r
    _ = 2 ^ ((k + 2) * r) := (pow_mul 2 (k + 2) r).symm
    _ ≤ 2 ^ ((k + 1) ^ 2) := by
        refine Nat.pow_le_pow_right (by omega) ?_
        have : (k + 2) * r ≤ (k + 2) * k := Nat.mul_le_mul_left _ hr
        nlinarith

theorem four_pow_sq_le_cap_sq (k : ℕ) :
    4 ^ (k ^ 2) ≤ 2 ^ ((k + 1) ^ 2) * 2 ^ ((k + 1) ^ 2) := by
  have h4 : (4 : ℕ) ^ (k ^ 2) = 2 ^ (2 * k ^ 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have hexp : (k + 1) ^ 2 + (k + 1) ^ 2 = 2 * k ^ 2 + 4 * k + 2 := by ring
  omega

theorem testBit_maskOfList (l : List ℕ) (j : ℕ) :
    (maskOfList l).testBit j = decide (j ∈ l) := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      (l.foldl (fun a i => a ||| 2 ^ i) acc).testBit j = (acc.testBit j || decide (j ∈ l)) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Nat.testBit_lor, Nat.testBit_two_pow, List.mem_cons]
      by_cases hjx : j = x
      · subst hjx; simp
      · simp [hjx, Ne.symm hjx]
  simpa [maskOfList] using hgen l 0

theorem maskOfList_lt_two_pow {m : ℕ} {l : List ℕ} (hlt : ∀ j ∈ l, j < m) :
    maskOfList l < 2 ^ m := by
  have hgen : ∀ (l : List ℕ) (acc : ℕ), acc < 2 ^ m → (∀ j ∈ l, j < m) →
      l.foldl (fun a i => a ||| 2 ^ i) acc < 2 ^ m := by
    intro l
    induction l with
    | nil => intro acc hacc _; exact hacc
    | cons x xs ih =>
      intro acc hacc hmem
      refine ih (acc ||| 2 ^ x) (Nat.or_lt_two_pow hacc ?_)
        (fun j hj => hmem j (List.mem_cons_of_mem _ hj))
      exact Nat.pow_lt_pow_right (by omega) (hmem x (List.mem_cons_self ..))
  exact hgen l 0 (Nat.two_pow_pos m) hlt

theorem mem_allTuples_iff {xs : List ℕ} {len cap : ℕ} (hcap1 : 1 ≤ cap)
    (hcap : xs.length ^ len ≤ cap) (t : List ℕ) :
    t ∈ allTuples xs len cap ↔ t.length = len ∧ ∀ a ∈ t, a ∈ xs := by
  have hgen : ∀ d, xs.length ^ d ≤ cap →
      (allTuples xs d cap).length = xs.length ^ d ∧
      ∀ t, t ∈ allTuples xs d cap ↔ t.length = d ∧ ∀ a ∈ t, a ∈ xs := by
    intro d
    induction d with
    | zero =>
      intro _
      simp only [allTuples, List.range_zero, List.foldl_nil, List.length_singleton, pow_zero,
        List.mem_singleton, true_and]
      intro t; cases t <;> simp
    | succ d ih =>
      intro hd
      have hprev : xs.length ^ d ≤ cap := by
        rcases Nat.eq_zero_or_pos xs.length with h0 | hpos
        · cases d with
          | zero => simpa using hcap1
          | succ _ => simp [h0]
        · exact (Nat.pow_le_pow_right hpos (Nat.le_succ d)).trans hd
      obtain ⟨hlen, hmem⟩ := ih hprev
      have hstep_eq : allTuples xs (d + 1) cap =
          ((allTuples xs d cap).flatMap fun t => xs.map fun a => t ++ [a]).take cap := by
        simp only [allTuples, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hraw_len : ((allTuples xs d cap).flatMap fun t => xs.map fun a => t ++ [a]).length =
          xs.length ^ (d + 1) := by
        rw [List.length_flatMap]
        have hconst : ((allTuples xs d cap).map fun t => (xs.map fun a => t ++ [a]).length) =
            List.replicate (allTuples xs d cap).length xs.length := by
          refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_; simp
        rw [hconst, List.sum_replicate, smul_eq_mul, hlen, pow_succ]
      have htake : ((allTuples xs d cap).flatMap fun t => xs.map fun a => t ++ [a]).take cap =
          (allTuples xs d cap).flatMap fun t => xs.map fun a => t ++ [a] :=
        List.take_of_length_le (hraw_len.le.trans hd)
      rw [hstep_eq, htake]
      refine ⟨hraw_len, fun t => ?_⟩
      simp only [List.mem_flatMap, List.mem_map, hmem]
      constructor
      · rintro ⟨t', ⟨ht'len, ht'mem⟩, a, ha, rfl⟩
        refine ⟨by simp [ht'len], fun x hx => ?_⟩
        rcases List.mem_append.1 hx with h1 | h2
        · exact ht'mem x h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ha
      · rintro ⟨htlen, htmem⟩
        have hne : t ≠ [] := List.ne_nil_of_length_pos (by omega)
        refine ⟨t.dropLast, ⟨by simp [htlen], fun x hx => htmem x (List.dropLast_subset t hx)⟩,
          t.getLast hne, htmem _ (List.getLast_mem hne), List.dropLast_append_getLast hne⟩
  exact (hgen len hcap).2 t

/-! ### Executable Kahn topological ordering (`kahnOrder`, `kahnTopOrder`) -/

/-- Next vertex to append in Kahn's algorithm: first `v < D.numVerts` other than `D.sink`, not yet
in `ord`, whose incoming arcs all originate in `ord`. -/
@[expose] def kahnNext (D : FlowDAG) (ord : List ℕ) : Option ℕ :=
  (List.range D.numVerts).find? fun v =>
    !(v == D.sink) && !ord.contains v &&
      D.arcs.all fun e => !(e.1.2 == v) || ord.contains e.1.1

/-- Executable topological ordering of `D`: runs `D.numVerts - 1` Kahn selection steps (holding
back `D.sink`) and appends `D.sink` at the end. -/
@[expose] def kahnOrder (D : FlowDAG) : List ℕ :=
  let pref := (List.range (D.numVerts - 1)).foldl
    (fun ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord) []
  pref ++ [D.sink]

private lemma exists_dag_minimal {D : FlowDAG} (hval : D.IsValid)
    (S : Finset ℕ) (hSne : S.Nonempty) :
    ∃ v ∈ S, ∀ u ∈ S, ¬ D.Adj u v := by
  classical
  have hmain : ∀ m, ∀ T : Finset ℕ, T.card ≤ m → T.Nonempty →
      ∃ v ∈ T, ∀ u ∈ T, ¬ D.Adj u v := by
    intro m
    induction m with
    | zero =>
      intro T hcard hne
      have := Finset.card_pos.2 hne
      omega
    | succ m ih =>
      intro T hcard hne
      obtain ⟨v₀, hv₀⟩ := hne
      let pred : Finset ℕ := T.filter fun u => Relation.TransGen D.Adj u v₀
      by_cases hpe : pred.Nonempty
      · have hv₀not : v₀ ∉ pred := by
          simp only [pred, Finset.mem_filter, not_and]
          intro _; exact hval.acyclic v₀
        have hlt : pred.card < T.card := Finset.card_lt_card
          (Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => hv₀not (h ▸ hv₀)⟩)
        obtain ⟨v, hvpred, hvmin⟩ := ih pred (by omega) hpe
        refine ⟨v, (Finset.mem_filter.1 hvpred).1, fun u hu huv => ?_⟩
        have hupred : u ∈ pred := Finset.mem_filter.2
          ⟨hu, Relation.TransGen.head huv (Finset.mem_filter.1 hvpred).2⟩
        exact hvmin u hupred huv
      · refine ⟨v₀, hv₀, fun u hu huv => ?_⟩
        exact hpe ⟨u, Finset.mem_filter.2 ⟨hu, Relation.TransGen.single huv⟩⟩
  exact hmain S.card S le_rfl hSne

private lemma kahnPrefix_props {D : FlowDAG} (hval : D.IsValid) :
    ∀ m ≤ D.numVerts - 1,
      let pref := (List.range m).foldl
        (fun ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord) []
      pref.length = m ∧ pref.Nodup ∧ (∀ v ∈ pref, v < D.numVerts ∧ v ≠ D.sink) ∧
      (∀ i j (hi : i < pref.length) (hj : j < pref.length),
        D.Adj pref[i] pref[j] → i < j) ∧
      (∀ v ∈ pref, ∀ e ∈ D.arcs, e.1.2 = v → e.1.1 ∈ pref) := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    obtain ⟨hlen, hnd, hlt, hord, hclosed⟩ := ih (by omega)
    set pref := (List.range m).foldl
      (fun ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord) []
    have hstep : (List.range (m + 1)).foldl
        (fun ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord) [] =
        match kahnNext D pref with | some v => pref ++ [v] | none => pref := by
      simp [pref, List.range_succ, List.foldl_append]
    rw [hstep]
    let S : Finset ℕ := (Finset.range D.numVerts).filter fun v => v ≠ D.sink ∧ v ∉ pref
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hsub : Finset.range D.numVerts ⊆ insert D.sink pref.toFinset := by
        intro v hv
        by_contra hnot
        simp only [Finset.mem_insert, List.mem_toFinset, not_or] at hnot
        have hvS : v ∈ S := Finset.mem_filter.2 ⟨hv, hnot.1, hnot.2⟩
        rw [hempty] at hvS
        exact Finset.notMem_empty v hvS
      have hcard := Finset.card_le_card hsub
      have hcard2 : (insert D.sink pref.toFinset).card ≤ pref.toFinset.card + 1 :=
        Finset.card_insert_le _ _
      have hcard3 : pref.toFinset.card ≤ m := (List.toFinset_card_le pref).trans hlen.le
      rw [Finset.card_range] at hcard
      omega
    obtain ⟨v₀, hv₀S, hv₀min⟩ := exists_dag_minimal hval S hSne
    have hv₀_mem : v₀ ∈ List.range D.numVerts :=
      List.mem_range.2 (Finset.mem_range.1 (Finset.mem_filter.1 hv₀S).1)
    have hv₀_pred : (!(v₀ == D.sink) && !pref.contains v₀ &&
        D.arcs.all fun e => !(e.1.2 == v₀) || pref.contains e.1.1) = true := by
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.contains_eq_mem,
        decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      refine ⟨⟨(Finset.mem_filter.1 hv₀S).2.1, (Finset.mem_filter.1 hv₀S).2.2⟩, fun e he => ?_⟩
      by_cases htgt : e.1.2 = v₀
      · right
        by_contra hnot
        have hsrc_lt : e.1.1 < D.numVerts := (hval.endpoints_lt e he).1
        have hsrc_nesink : e.1.1 ≠ D.sink := by
          intro hsink
          exact (hval.outArcs_empty_iff D.sink hval.sink_lt).2 rfl e he hsink
        have hsrc_S : e.1.1 ∈ S := Finset.mem_filter.2
          ⟨Finset.mem_range.2 hsrc_lt, hsrc_nesink, hnot⟩
        exact hv₀min e.1.1 hsrc_S ⟨e, he, rfl, htgt⟩
      · left; exact htgt
    rcases hkn : kahnNext D pref with _ | v
    · exfalso
      have hnone := (List.find?_eq_none.1 hkn) v₀ hv₀_mem
      exact hnone hv₀_pred
    · have hv_mem := List.mem_of_find?_eq_some hkn
      have hv_ok := List.find?_some hkn
      simp only [List.mem_range] at hv_mem
      simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, List.contains_eq_mem,
        decide_eq_false_iff_not, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hv_ok
      rcases hv_ok with ⟨⟨hv_nsink, hv_not⟩, hv_all⟩
      refine ⟨by simp [hlen], List.nodup_append.2 ⟨hnd, List.nodup_singleton v, ?_⟩, ?_, ?_, ?_⟩
      · intro a ha b hb heq
        simp only [List.mem_singleton] at hb
        rw [hb] at heq; rw [heq] at ha; exact hv_not ha
      · intro x hx
        rcases List.mem_append.1 hx with h1 | h2
        · exact hlt x h1
        · simp only [List.mem_singleton] at h2; subst h2; exact ⟨hv_mem, hv_nsink⟩
      · intro i j hi hj hadj
        have hi' : i < m + 1 := by simpa [hlen] using hi
        have hj' : j < m + 1 := by simpa [hlen] using hj
        by_cases hjlt : j < m
        · by_cases hilt : i < m
          · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hadj
            exact hord i j (by omega) (by omega) hadj
          · exfalso
            have hieq : i = m := by omega
            have hi_get : (pref ++ [v])[i]'(by simpa [hlen] using hi') = v := by
              rw [List.getElem_append_right (by omega)]; simp [hlen, hieq]
            have hj_get : (pref ++ [v])[j]'(by simpa [hlen] using hj') = pref[j]'(by omega) :=
              List.getElem_append_left (by omega)
            rw [hi_get, hj_get] at hadj
            obtain ⟨e, he, hsrc, htgt⟩ := hadj
            exact hv_not (hsrc ▸ hclosed _ (List.getElem_mem _) e he htgt)
        · by_cases hilt : i < m
          · omega
          · exfalso
            have hieq : i = j := by omega
            have hget_eq : (pref ++ [v])[i]'hi = (pref ++ [v])[j]'hj := by congr 1
            rw [hget_eq] at hadj
            exact hval.acyclic _ (Relation.TransGen.single hadj)
      · intro x hx e he htgt
        rcases List.mem_append.1 hx with h1 | h2
        · exact List.mem_append_left _ (hclosed x h1 e he htgt)
        · simp only [List.mem_singleton] at h2; subst h2
          rcases hv_all e he with hne | hmem
          · exact absurd htgt hne
          · exact List.mem_append_left _ hmem

theorem kahnOrder_length {D : FlowDAG} (hval : D.IsValid) :
    (kahnOrder D).length = D.numVerts := by
  have h1 := (kahnPrefix_props hval (D.numVerts - 1) le_rfl).1
  have h2 : 2 ≤ D.numVerts := by
    have := hval.source_lt; have := hval.sink_lt; have := hval.source_ne_sink; omega
  simp only [kahnOrder, List.length_append, List.length_singleton, h1]
  omega

theorem kahnOrder_nodup {D : FlowDAG} (hval : D.IsValid) : (kahnOrder D).Nodup := by
  obtain ⟨_, hnd, hlt, _, _⟩ := kahnPrefix_props hval (D.numVerts - 1) le_rfl
  refine List.nodup_append.2 ⟨hnd, List.nodup_singleton D.sink, fun a ha b hb heq => ?_⟩
  simp only [List.mem_singleton] at hb
  rw [hb] at heq
  exact (hlt a ha).2 heq

theorem kahnOrder_mem_lt {D : FlowDAG} (hval : D.IsValid) {v : ℕ} (hv : v ∈ kahnOrder D) :
    v < D.numVerts := by
  obtain ⟨_, _, hlt, _, _⟩ := kahnPrefix_props hval (D.numVerts - 1) le_rfl
  rcases List.mem_append.1 hv with h1 | h2
  · exact (hlt v h1).1
  · simp only [List.mem_singleton] at h2; subst h2; exact hval.sink_lt

theorem mem_kahnOrder_iff {D : FlowDAG} (hval : D.IsValid) (v : ℕ) :
    v ∈ kahnOrder D ↔ v < D.numVerts := by
  constructor
  · exact kahnOrder_mem_lt hval
  · intro hv
    have hsub : (kahnOrder D).toFinset ⊆ Finset.range D.numVerts := fun x hx =>
      Finset.mem_range.2 (kahnOrder_mem_lt hval (List.mem_toFinset.1 hx))
    have hcard : (kahnOrder D).toFinset.card = (Finset.range D.numVerts).card := by
      rw [List.toFinset_card_of_nodup (kahnOrder_nodup hval), kahnOrder_length hval,
        Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard.ge
    exact List.mem_toFinset.1 (heq ▸ Finset.mem_range.2 hv)

theorem kahnOrder_lt_of_adj {D : FlowDAG} (hval : D.IsValid)
    {i j : ℕ} (hi : i < (kahnOrder D).length) (hj : j < (kahnOrder D).length)
    (hadj : D.Adj (kahnOrder D)[i] (kahnOrder D)[j]) : i < j := by
  set pref := (List.range (D.numVerts - 1)).foldl
    (fun ord _ => match kahnNext D ord with | some v => ord ++ [v] | none => ord) []
  obtain ⟨hlen, _, _, hord, _⟩ := kahnPrefix_props hval (D.numVerts - 1) le_rfl
  change pref.length = D.numVerts - 1 at hlen
  change ∀ i j (hi : i < pref.length) (hj : j < pref.length),
    D.Adj pref[i] pref[j] → i < j at hord
  have hn2 : 2 ≤ D.numVerts := by
    have := hval.source_lt; have := hval.sink_lt; have := hval.source_ne_sink; omega
  have hkl : (kahnOrder D).length = D.numVerts := kahnOrder_length hval
  have hpl : (pref ++ [D.sink]).length = D.numVerts := by simp [hlen]; omega
  have hadj' :
      D.Adj ((pref ++ [D.sink])[i]'(by omega)) ((pref ++ [D.sink])[j]'(by omega)) := hadj
  by_cases hjlt : j < D.numVerts - 1
  · by_cases hilt : i < D.numVerts - 1
    · rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega)] at hadj'
      exact hord i j (by omega) (by omega) hadj'
    · exfalso
      have hieq : i = D.numVerts - 1 := by omega
      rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)] at hadj'
      have hidx : i - pref.length = 0 := by omega
      simp only [hidx, List.getElem_singleton] at hadj'
      obtain ⟨e, he, hsrc, _⟩ := hadj'
      exact (hval.outArcs_empty_iff D.sink hval.sink_lt).2 rfl e he hsrc
  · by_cases hilt : i < D.numVerts - 1
    · omega
    · exfalso
      have hieq : i = j := by omega
      have hget_eq : (kahnOrder D)[i]'hi = (kahnOrder D)[j]'hj := by congr 1
      rw [hget_eq] at hadj
      exact hval.acyclic _ (Relation.TransGen.single hadj)

/-- Abstract `TopOrder` of `D.toStDAG hval` induced by `kahnOrder D`. -/
noncomputable def kahnTopOrder (D : FlowDAG) (hval : D.IsValid) :
    (D.toStDAG hval).TopOrder := by
  classical
  have hlen : (kahnOrder D).length = D.numVerts := kahnOrder_length hval
  let toV : Fin D.numVerts → Fin D.numVerts := fun i =>
    ⟨(kahnOrder D)[i.val]'(by omega), kahnOrder_mem_lt hval (List.getElem_mem _)⟩
  have htoV_inj : Function.Injective toV := fun a b hab => by
    have hval_eq : (kahnOrder D)[a.val]'(by omega) = (kahnOrder D)[b.val]'(by omega) :=
      congrArg Fin.val hab
    have h1 := (List.nodup_iff_injective_getElem.1 (kahnOrder_nodup hval))
      (a₁ := ⟨a.val, by omega⟩) (a₂ := ⟨b.val, by omega⟩) hval_eq
    exact Fin.ext (by simpa using congrArg Fin.val h1)
  let eFwd : Fin D.numVerts ≃ Fin D.numVerts :=
    Equiv.ofBijective toV (Finite.injective_iff_bijective.1 htoV_inj)
  refine ⟨eFwd.symm.trans (finCongr (Fintype.card_fin D.numVerts).symm), fun a => ?_⟩
  have h1 : toV (eFwd.symm ((D.toStDAG hval).src a)) = (D.toStDAG hval).src a :=
    eFwd.apply_symm_apply _
  have h2 : toV (eFwd.symm ((D.toStDAG hval).tgt a)) = (D.toStDAG hval).tgt a :=
    eFwd.apply_symm_apply _
  have hs : (kahnOrder D)[(eFwd.symm ((D.toStDAG hval).src a)).val]'(by omega) =
      D.arcs[a.val].1.1 := by
    have := congrArg Fin.val h1
    rwa [FlowDAG.toStDAG_src_val] at this
  have ht : (kahnOrder D)[(eFwd.symm ((D.toStDAG hval).tgt a)).val]'(by omega) =
      D.arcs[a.val].1.2 := by
    have := congrArg Fin.val h2
    rwa [FlowDAG.toStDAG_tgt_val] at this
  have hadj : D.Adj (kahnOrder D)[(eFwd.symm ((D.toStDAG hval).src a)).val]
      (kahnOrder D)[(eFwd.symm ((D.toStDAG hval).tgt a)).val] := by
    rw [hs, ht]
    exact ⟨D.arcs[a.val], List.getElem_mem _, rfl, rfl⟩
  have hlt := kahnOrder_lt_of_adj hval (i := (eFwd.symm ((D.toStDAG hval).src a)).val)
    (j := (eFwd.symm ((D.toStDAG hval).tgt a)).val) (by omega) (by omega) hadj
  exact Fin.lt_def.2 hlt

theorem kahnTopOrder_vertex_val {D : FlowDAG} (hval : D.IsValid)
    (i : Fin (Fintype.card (Fin D.numVerts))) :
    ((kahnTopOrder D hval).vertex i).val =
      (kahnOrder D)[i.val]'(by rw [kahnOrder_length hval]; simpa using i.isLt) := by
  change (((kahnTopOrder D hval).ord).symm i).val = _
  simp only [kahnTopOrder, Equiv.symm_trans_apply, Equiv.symm_symm]
  rfl

theorem kahnTopOrder_ord_val {D : FlowDAG} (hval : D.IsValid) (v : Fin D.numVerts) :
    ((kahnTopOrder D hval).ord v).val = (kahnOrder D).idxOf v.val := by
  set i := (kahnTopOrder D hval).ord v
  have hget : (kahnOrder D)[i.val]'(by rw [kahnOrder_length hval]; simpa using i.isLt) = v.val := by
    rw [← kahnTopOrder_vertex_val hval i, (kahnTopOrder D hval).vertex_ord v]
  have hidx := list_idxOf_getElem (kahnOrder_nodup hval) i.val
    (by rw [kahnOrder_length hval]; simpa using i.isLt)
  rw [hget] at hidx
  exact hidx.symm

/-! ### Pure-`ℕ` parity-split determinant (`allPerms`, `detPair`) -/

/-- Insert `x` at index `pos` in `l`. -/
@[expose] def insertAt (l : List ℕ) (pos x : ℕ) : List ℕ :=
  l.take pos ++ [x] ++ l.drop pos

theorem insertAt_length (l : List ℕ) (pos x : ℕ) : (insertAt l pos x).length = l.length + 1 := by
  simp only [insertAt, List.length_append, List.length_take, List.length_drop,
    List.length_singleton]
  omega

theorem mem_insertAt_iff (l : List ℕ) (pos x a : ℕ) :
    a ∈ insertAt l pos x ↔ a = x ∨ a ∈ l := by
  simp only [insertAt, List.mem_append, List.mem_singleton]
  constructor
  · rintro ((h | rfl) | h)
    · exact Or.inr (List.mem_of_mem_take h)
    · exact Or.inl rfl
    · exact Or.inr (List.mem_of_mem_drop h)
  · rintro (rfl | h)
    · exact Or.inl (Or.inr rfl)
    · rw [← List.take_append_drop pos l, List.mem_append] at h
      rcases h with h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h

/-- All permutations of `[0, ..., d - 1]` paired with parity (`true` = even, `false` = odd),
capped at `cap` entries per step. -/
@[expose] def allPerms (d cap : ℕ) : List (List ℕ × Bool) :=
  (List.range d).foldl
    (fun acc i =>
      (acc.flatMap fun p =>
        (List.range (i + 1)).map fun pos =>
          (insertAt p.1 pos i, if (i - pos) % 2 == 0 then p.2 else !p.2)).take cap)
    [([], true)]

/-- Product of matrix entries along permutation `π`. -/
@[expose] def permProd (M : List (List ℕ)) (π : List ℕ) : ℕ :=
  (List.range M.length).foldl (fun acc r => acc * (M.getD r []).getD (π.getD r 0) 0) 1

/-- Pure-`ℕ` parity-split determinant `(posSum, negSum)` of `M` over permutation list `perms`. -/
@[expose] def detPair (M : List (List ℕ)) (perms : List (List ℕ × Bool)) : ℕ × ℕ :=
  let posSum := ((perms.filter Prod.snd).map fun p => permProd M p.1).sum
  let negSum := ((perms.filter fun p => !p.2).map fun p => permProd M p.1).sum
  (posSum, negSum)

private lemma permProd_eq_prod {d : ℕ} (M : List (List ℕ)) (hMlen : M.length = d)
    (hrow : ∀ i (hi : i < d), (M[i]'(by omega)).length = d)
    (π : List ℕ) (hπlen : π.length = d) (hπlt : ∀ i (hi : i < d), π[i]'(by omega) < d) :
    permProd M π = ∏ i : Fin d, (M[i.val]'(by omega))[π[i.val]'(by omega)]'(by
      rw [hrow i.val i.isLt]; exact hπlt i.val i.isLt) := by
  have hfold : ∀ m (hm : m ≤ d) (acc : ℕ),
      (List.range m).foldl (fun a r => a * (M.getD r []).getD (π.getD r 0) 0) acc =
        acc * ∏ i ∈ Finset.univ.filter (fun i : Fin d => i.val < m),
          (M[i.val]'(by omega))[π[i.val]'(by omega)]'(by
            rw [hrow i.val i.isLt]; exact hπlt i.val i.isLt) := by
    intro m
    induction m with
    | zero => intro _ acc; simp
    | succ m ih =>
      intro hm acc
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih (by omega)]
      have hfilt : (Finset.univ.filter fun i : Fin d => i.val < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter fun i : Fin d => i.val < m) := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff]; omega
      have hnot : (⟨m, by omega⟩ : Fin d) ∉
          Finset.univ.filter (fun i : Fin d => i.val < m) := by simp
      rw [hfilt, Finset.prod_insert hnot]
      have hget : (M.getD m []).getD (π.getD m 0) 0 =
          (M[m]'(by omega))[π[m]'(by omega)]'(by
            rw [hrow m (by omega)]; exact hπlt m (by omega)) := by
        have h1 : M.getD m [] = M[m]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        have h2 : π.getD m 0 = π[m]'(by omega) := List.getD_eq_getElem _ _ (by omega)
        rw [h1, h2, List.getD_eq_getElem _ _ (by rw [hrow m (by omega)]; exact hπlt m (by omega))]
      rw [hget]; ring
  have hall : (Finset.univ.filter fun i : Fin d => i.val < d) = Finset.univ :=
    Finset.filter_true_of_mem fun i _ => i.isLt
  simpa [permProd, hMlen, hall] using hfold d le_rfl 1

/-- Convert an `Equiv.Perm (Fin d)` to its list of values `[σ 0, ..., σ (d-1)]`. -/
private def permToList {d : ℕ} (σ : Equiv.Perm (Fin d)) : List ℕ :=
  (List.finRange d).map fun i => (σ i).val

private lemma permToList_injective {d : ℕ} : Function.Injective (@permToList d) := by
  intro σ τ h
  ext i
  have h1 : (permToList σ)[i.val]'(by simp [permToList]) =
      (permToList τ)[i.val]'(by simp [permToList]) := by simp [h]
  simpa [permToList] using h1

/-- Extend `σ : Perm (Fin d)` to `Perm (Fin (d + 1))` fixing the last element `d`. -/
private def liftLast {d : ℕ} (σ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (d + 1)) where
  toFun i := if h : i.val < d then (σ ⟨i.val, h⟩).castSucc else ⟨d, Nat.lt_succ_self d⟩
  invFun i := if h : i.val < d then (σ.symm ⟨i.val, h⟩).castSucc else ⟨d, Nat.lt_succ_self d⟩
  left_inv i := by
    by_cases h : i.val < d
    · simp [h]
    · have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; omega)
      subst hi; simp
  right_inv i := by
    by_cases h : i.val < d
    · simp [h]
    · have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext (by dsimp; omega)
      subst hi; simp

/-- Shift permutation inserting index `d` at position `pos`. -/
private def shiftPerm {d : ℕ} (pos : Fin (d + 1)) : Equiv.Perm (Fin (d + 1)) where
  toFun i :=
    if h1 : i.val < pos.val then i
    else if h2 : i.val = pos.val then ⟨d, Nat.lt_succ_self d⟩
    else ⟨i.val - 1, by omega⟩
  invFun i :=
    if h1 : i.val < pos.val then i
    else if h2 : i.val = d then pos
    else ⟨i.val + 1, by omega⟩
  left_inv i := by
    dsimp only
    by_cases h1 : i.val < pos.val
    · simp [h1]
    · by_cases h2 : i.val = pos.val
      · have hnot : ¬ d < pos.val := by omega
        have hi : i = pos := Fin.ext h2
        simp [hnot, hi]
      · have hnot1 : ¬ i.val - 1 < pos.val := by omega
        have hnot2 : ¬ i.val - 1 = d := by omega
        simp only [h1, h2, ↓reduceDIte, hnot1, hnot2]
        exact Fin.ext (by dsimp; omega)
  right_inv i := by
    dsimp only
    by_cases h1 : i.val < pos.val
    · simp [h1]
    · by_cases h2 : i.val = d
      · have hi : i = ⟨d, Nat.lt_succ_self d⟩ := Fin.ext h2
        have hnot : ¬ d < pos.val := by omega
        simp [hi, hnot]
      · have hnot1 : ¬ i.val + 1 < pos.val := by omega
        have hnot2 : ¬ i.val + 1 = pos.val := by omega
        simp only [h1, h2, ↓reduceDIte, hnot1, hnot2]
        exact Fin.ext (by simp)

private lemma shiftPerm_apply_lt {d : ℕ} (pos : Fin (d + 1)) {i : Fin (d + 1)}
    (h : i.val < pos.val) : shiftPerm pos i = i := by
  change (if h1 : i.val < pos.val then i else _) = i
  rw [dite_eq_left h]

private lemma shiftPerm_apply_eq {d : ℕ} (pos : Fin (d + 1)) {i : Fin (d + 1)}
    (h : i.val = pos.val) : shiftPerm pos i = ⟨d, Nat.lt_succ_self d⟩ := by
  have h1 : ¬ i.val < pos.val := by omega
  change (if h1 : i.val < pos.val then i else if h2 : i.val = pos.val then ⟨d, _⟩ else _) = _
  rw [dite_eq_right h1, dite_eq_left h]

private lemma shiftPerm_apply_gt {d : ℕ} (pos : Fin (d + 1)) {i : Fin (d + 1)}
    (h : pos.val < i.val) : shiftPerm pos i = ⟨i.val - 1, by omega⟩ := by
  have h1 : ¬ i.val < pos.val := by omega
  have h2 : ¬ i.val = pos.val := by omega
  change (if h1 : i.val < pos.val then i else if h2 : i.val = pos.val then ⟨d, _⟩ else _) = _
  rw [dite_eq_right h1, dite_eq_right h2]

private lemma insertAt_getElem_lt {l : List ℕ} {p x i : ℕ} (hp : p ≤ l.length) (hi : i < p) :
    (insertAt l p x)[i]'(by simp [insertAt]; omega) = l[i]'(by omega) := by
  have h1 : (l.take p).length = p := by simp [hp]
  have h2 : (l.take p ++ [x]).length = p + 1 := by simp [h1]
  change (l.take p ++ [x] ++ l.drop p)[i]'(by simp [h1]; omega) = _
  rw [List.getElem_append_left (by omega), List.getElem_append_left (by omega), List.getElem_take]

private lemma insertAt_getElem_eq {l : List ℕ} {p x : ℕ} (hp : p ≤ l.length) :
    (insertAt l p x)[p]'(by simp [insertAt]; omega) = x := by
  have h1 : (l.take p).length = p := by simp [hp]
  have h2 : (l.take p ++ [x]).length = p + 1 := by simp [h1]
  change (l.take p ++ [x] ++ l.drop p)[p]'(by simp [h1]) = x
  rw [List.getElem_append_left (by omega), List.getElem_append_right (by omega)]
  simp [h1]

private lemma insertAt_getElem_gt {l : List ℕ} {p x i : ℕ} (hp : p ≤ l.length)
    (hgt : p < i) (hi : i < l.length + 1) :
    (insertAt l p x)[i]'(by simp [insertAt]; omega) = l[i - 1]'(by omega) := by
  have h1 : (l.take p).length = p := by simp [hp]
  have h2 : (l.take p ++ [x]).length = p + 1 := by simp [h1]
  change (l.take p ++ [x] ++ l.drop p)[i]'(by simp [h1]; omega) = _
  rw [List.getElem_append_right (by omega), List.getElem_drop]
  congr 1; omega

/-- Insert `d` at position `pos` in `σ : Perm (Fin d)`. -/
private def liftPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (pos : Fin (d + 1)) :
    Equiv.Perm (Fin (d + 1)) :=
  (shiftPerm pos).trans (liftLast σ)

private lemma permToList_liftPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (pos : Fin (d + 1)) :
    permToList (liftPerm σ pos) = insertAt (permToList σ) pos.val d := by
  have hpos_le : pos.val ≤ d := Nat.lt_succ_iff.1 pos.isLt
  have hpl : (permToList σ).length = d := by simp [permToList]
  have hlen_rhs : (insertAt (permToList σ) pos.val d).length = d + 1 := by
    simp only [insertAt, List.length_append, List.length_take, List.length_drop,
      List.length_singleton, hpl]; omega
  refine List.ext_getElem (by rw [hlen_rhs]; simp [permToList]) fun i hi1 hi2 => ?_
  have hilt : i < d + 1 := by simpa [permToList] using hi1
  have hget_lhs : (permToList (liftPerm σ pos))[i]'hi1 =
      (liftLast σ (shiftPerm pos ⟨i, hilt⟩)).val := by
    simp [permToList, liftPerm]
  rw [hget_lhs]
  by_cases h1 : i < pos.val
  · have hlt : i < d := by omega
    rw [shiftPerm_apply_lt pos h1, insertAt_getElem_lt (by omega) h1]
    simp [liftLast, hlt, permToList]
  · by_cases h2 : i = pos.val
    · rw [shiftPerm_apply_eq pos h2]
      have hget_r : (insertAt (permToList σ) pos.val d)[i]'hi2 = d := by
        have hpos_eq := insertAt_getElem_eq (l := permToList σ) (p := pos.val) (x := d) (by omega)
        simpa [h2] using hpos_eq
      rw [hget_r]
      simp [liftLast]
    · have hgt : pos.val < i := by omega
      have hsub_lt : i - 1 < d := by omega
      rw [shiftPerm_apply_gt pos hgt, insertAt_getElem_gt (by omega) hgt (by omega)]
      simp [liftLast, hsub_lt, permToList]

private lemma sign_liftLast {d : ℕ} (σ : Equiv.Perm (Fin d)) :
    Equiv.Perm.sign (liftLast σ) = Equiv.Perm.sign σ := by
  have hmul : ∀ σ₁ σ₂ : Equiv.Perm (Fin d), liftLast (σ₁ * σ₂) = liftLast σ₁ * liftLast σ₂ := by
    intro σ₁ σ₂; ext i
    by_cases h : i.val < d <;> simp [liftLast, Equiv.Perm.mul_apply, h]
  have hswap : ∀ a b : Fin d, liftLast (Equiv.swap a b) = Equiv.swap a.castSucc b.castSucc := by
    intro a b; ext i
    by_cases h : i.val < d
    · simp only [liftLast, h, ↓reduceDIte, Equiv.coe_fn_mk]
      by_cases ha : (⟨i.val, h⟩ : Fin d) = a
      · have hi : i = a.castSucc := Fin.ext (by simpa using congrArg Fin.val ha)
        rw [ha, hi, Equiv.swap_apply_left, Equiv.swap_apply_left]
      · by_cases hb : (⟨i.val, h⟩ : Fin d) = b
        · have hi : i = b.castSucc := Fin.ext (by simpa using congrArg Fin.val hb)
          rw [hb, hi, Equiv.swap_apply_right, Equiv.swap_apply_right]
        · have h1 : i ≠ a.castSucc := fun he => ha (Fin.ext (by simpa using congrArg Fin.val he))
          have h2 : i ≠ b.castSucc := fun he => hb (Fin.ext (by simpa using congrArg Fin.val he))
          rw [Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne h1 h2]
          rfl
    · have hi : i.val = d := by omega
      have h1 : i ≠ a.castSucc := fun he => by
        have := congrArg Fin.val he; simp at this; omega
      have h2 : i ≠ b.castSucc := fun he => by
        have := congrArg Fin.val he; simp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      simp [liftLast, hi]
  induction σ using Equiv.Perm.swap_induction_on with
  | one =>
    have h1 : liftLast (1 : Equiv.Perm (Fin d)) = 1 := by
      ext i; by_cases h : i.val < d
      · simp [liftLast, h]
      · have hi : i.val = d := by omega
        simp [liftLast, hi]
    rw [h1, map_one, map_one]
  | swap_mul f x y hxy ih =>
    rw [hmul, map_mul, map_mul, hswap, ih,
      Equiv.Perm.sign_swap hxy,
      Equiv.Perm.sign_swap (fun h => hxy (Fin.castSucc_injective d h))]

private lemma sign_liftPerm {d : ℕ} (σ : Equiv.Perm (Fin d)) (pos : Fin (d + 1)) :
    Equiv.Perm.sign (liftPerm σ pos) =
      (if (d - pos.val) % 2 = 0 then (1 : ℤˣ) else -1) * Equiv.Perm.sign σ := by
  have hcomp : liftPerm σ pos = liftLast σ * shiftPerm pos := rfl
  rw [hcomp, map_mul, sign_liftLast, mul_comm]
  congr 1
  have hlast : shiftPerm (⟨d, Nat.lt_succ_self d⟩ : Fin (d + 1)) = 1 := by
    ext i
    by_cases h : i.val < d
    · rw [shiftPerm_apply_lt _ h]; rfl
    · have hi : i.val = d := by omega
      rw [shiftPerm_apply_eq _ hi]; exact hi.symm
  have hstep : ∀ k (hk : k < d),
      shiftPerm (⟨k, by omega⟩ : Fin (d + 1)) =
        shiftPerm ⟨k + 1, by omega⟩ *
          Equiv.swap (⟨k, by omega⟩ : Fin (d + 1)) ⟨k + 1, by omega⟩ := by
    intro k hk; ext i
    simp only [Equiv.Perm.mul_apply]
    by_cases h1 : i.val < k
    · have h1' : i.val < k + 1 := by omega
      have hne1 : i ≠ ⟨k, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      have hne2 : i ≠ ⟨k + 1, by omega⟩ := fun h => by
        have := congrArg Fin.val h; dsimp at this; omega
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2, shiftPerm_apply_lt _ h1, shiftPerm_apply_lt _ h1']
    · by_cases h2 : i.val = k
      · have hi : i = ⟨k, by omega⟩ := Fin.ext h2
        have hsw : Equiv.swap (⟨k, by omega⟩ : Fin (d + 1)) ⟨k + 1, by omega⟩ i =
            ⟨k + 1, by omega⟩ := by
          simp [hi]
        rw [hsw, shiftPerm_apply_eq _ h2, shiftPerm_apply_eq _ rfl]
      · by_cases h3 : i.val = k + 1
        · have hi : i = ⟨k + 1, by omega⟩ := Fin.ext h3
          have hsw : Equiv.swap (⟨k, by omega⟩ : Fin (d + 1)) ⟨k + 1, by omega⟩ i =
              ⟨k, by omega⟩ := by
            simp [hi]
          rw [hsw, shiftPerm_apply_gt _ (by dsimp; omega), shiftPerm_apply_lt _ (by dsimp; omega)]
          dsimp; omega
        · have hne1 : i ≠ ⟨k, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          have hne2 : i ≠ ⟨k + 1, by omega⟩ := fun h => by
            have := congrArg Fin.val h; dsimp at this; omega
          rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2,
            shiftPerm_apply_gt _ (by dsimp; omega), shiftPerm_apply_gt _ (by dsimp; omega)]
  have hind : ∀ t (ht : t ≤ d),
      Equiv.Perm.sign (shiftPerm (⟨d - t, by omega⟩ : Fin (d + 1))) =
        if t % 2 = 0 then (1 : ℤˣ) else -1 := by
    intro t
    induction t with
    | zero => intro _; simp [hlast]
    | succ t ih =>
      intro ht
      have hst := hstep (d - (t + 1)) (by omega)
      have hidx : (⟨d - (t + 1) + 1, by omega⟩ : Fin (d + 1)) = ⟨d - t, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx] at hst
      rw [hst, map_mul, ih (by omega), Equiv.Perm.sign_swap (by
        intro h; have := congrArg Fin.val h; dsimp at this; omega)]
      by_cases hev : t % 2 = 0
      · have hodd : (t + 1) % 2 ≠ 0 := by omega
        simp [hev, hodd]
      · have hev' : (t + 1) % 2 = 0 := by omega
        simp [hev, hev']
  have hpos_eq : (⟨d - (d - pos.val), by omega⟩ : Fin (d + 1)) = pos := Fin.ext (by dsimp; omega)
  simpa [hpos_eq] using hind (d - pos.val) (Nat.sub_le d pos.val)

private lemma list_perm_flatMap_left {α β : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂)
    (f : α → List β) : (l₁.flatMap f).Perm (l₂.flatMap f) := by
  induction h with
  | nil => exact List.Perm.nil
  | cons x _ ih => simp only [List.flatMap_cons]; exact ih.append_left (f x)
  | swap x y l =>
    simp only [List.flatMap_cons, ← List.append_assoc]
    exact (List.perm_append_comm).append_right _
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma list_range_eq_map_finRange (n : ℕ) :
    List.range n = (List.finRange n).map Fin.val :=
  List.ext_getElem (by simp) fun i hi1 hi2 => by simp

private lemma allPerms_spec (d cap : ℕ) (hcap : d.factorial ≤ cap) :
    (allPerms d cap).Perm
      ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.map fun σ =>
        (permToList σ, decide (Equiv.Perm.sign σ = 1))) := by
  induction d with
  | zero =>
    have huniq : (Finset.univ : Finset (Equiv.Perm (Fin 0))).toList = [1] := by
      have hlen : (Finset.univ : Finset (Equiv.Perm (Fin 0))).toList.length = 1 := by
        rw [Finset.length_toList, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]; rfl
      rcases hl : (Finset.univ : Finset (Equiv.Perm (Fin 0))).toList with _ | ⟨x, xs⟩
      · rw [hl] at hlen; simp at hlen
      · rw [hl] at hlen; simp only [List.length_cons] at hlen
        have hxs : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hxs
        have hx : x = 1 := Subsingleton.elim x 1
        subst hx; rfl
    rw [huniq]
    simp [allPerms, permToList]
  | succ d ih =>
    have hprev_cap : d.factorial ≤ cap := (Nat.factorial_le (Nat.le_succ d)).trans hcap
    have hih := ih hprev_cap
    have hstep_eq : allPerms (d + 1) cap =
        ((allPerms d cap).flatMap fun p =>
          (List.range (d + 1)).map fun pos =>
            (insertAt p.1 pos d, if (d - pos) % 2 == 0 then p.2 else !p.2)).take cap := by
      simp only [allPerms, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    have hraw_len : ((allPerms d cap).flatMap fun p =>
        (List.range (d + 1)).map fun pos =>
          (insertAt p.1 pos d, if (d - pos) % 2 == 0 then p.2 else !p.2)).length =
        (d + 1).factorial := by
      rw [List.length_flatMap]
      have hconst : ((allPerms d cap).map fun p =>
          ((List.range (d + 1)).map fun pos =>
            (insertAt p.1 pos d, if (d - pos) % 2 == 0 then p.2 else !p.2)).length) =
          List.replicate (allPerms d cap).length (d + 1) := by
        refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_; simp
      rw [hconst, List.sum_replicate, smul_eq_mul, hih.length_eq, List.length_map,
        Finset.length_toList, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        Nat.factorial_succ, mul_comm]
    rw [hstep_eq, List.take_of_length_le (hraw_len.le.trans hcap)]
    have hbij : Function.Bijective (fun q : Equiv.Perm (Fin d) × Fin (d + 1) =>
        liftPerm q.1 q.2) := by
      have hcard : Fintype.card (Equiv.Perm (Fin d) × Fin (d + 1)) =
          Fintype.card (Equiv.Perm (Fin (d + 1))) := by
        simp [Fintype.card_perm, Nat.factorial_succ, mul_comm]
      refine (Fintype.bijective_iff_injective_and_card _).2 ⟨?_, hcard⟩
      rintro ⟨σ₁, p₁⟩ ⟨σ₂, p₂⟩ heq
      dsimp only at heq
      have hval_p : ∀ (σ : Equiv.Perm (Fin d)) (p : Fin (d + 1)),
          liftPerm σ p p = ⟨d, Nat.lt_succ_self d⟩ := fun σ p => by
        simp only [liftPerm, Equiv.trans_apply]
        rw [shiftPerm_apply_eq p rfl]
        simp [liftLast]
      have hp : p₁ = p₂ := by
        have h1 : liftPerm σ₂ p₂ p₁ = liftPerm σ₂ p₂ p₂ := by
          have h2 : liftPerm σ₂ p₂ p₁ = liftPerm σ₁ p₁ p₁ := by rw [heq]
          rw [h2, hval_p σ₁ p₁, hval_p σ₂ p₂]
        exact (liftPerm σ₂ p₂).injective h1
      subst hp
      have hlast_eq : liftLast σ₁ = liftLast σ₂ := by
        ext i
        have := congrArg (fun π : Equiv.Perm (Fin (d + 1)) => (π ((shiftPerm p₁).symm i)).val) heq
        simpa [liftPerm] using this
      have hσ : σ₁ = σ₂ := by
        ext i
        have := congrArg (fun π : Equiv.Perm (Fin (d + 1)) => (π i.castSucc).val) hlast_eq
        simpa [liftLast, i.isLt] using this
      exact Prod.ext hσ rfl
    have hperm_lhs : ((allPerms d cap).flatMap fun p =>
          (List.range (d + 1)).map fun pos =>
            (insertAt p.1 pos d, if (d - pos) % 2 == 0 then p.2 else !p.2)).Perm
        (((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.flatMap fun σ =>
          (List.finRange (d + 1)).map fun pos =>
            (permToList (liftPerm σ pos), decide (Equiv.Perm.sign (liftPerm σ pos) = 1)))) := by
      refine (list_perm_flatMap_left hih _).trans ?_
      rw [List.flatMap_map]
      refine List.Perm.of_eq ?_
      congr 1
      funext σ
      rw [list_range_eq_map_finRange (d + 1), List.map_map]
      refine List.map_congr_left fun pos _ => ?_
      simp only [Function.comp_def, permToList_liftPerm, sign_liftPerm]
      congr 1
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        by_cases hev : (d - pos.val) % 2 = 0 <;> simp [hs, hev]
    refine hperm_lhs.trans ?_
    have hnd_rhs : (((Finset.univ : Finset (Equiv.Perm (Fin (d + 1)))).toList.map fun σ =>
        (permToList σ, decide (Equiv.Perm.sign σ = 1)))).Nodup :=
      (Finset.nodup_toList _).map fun a b h => permToList_injective (congrArg Prod.fst h)
    have hnd_mid : ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.flatMap fun σ =>
        (List.finRange (d + 1)).map fun pos =>
          (permToList (liftPerm σ pos), decide (Equiv.Perm.sign (liftPerm σ pos) = 1))).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun σ _ => (List.nodup_finRange _).map fun p₁ p₂ h => ?_, ?_⟩
      · have h1 := hbij.1 (a₁ := (σ, p₁)) (a₂ := (σ, p₂))
          (permToList_injective (congrArg Prod.fst h))
        exact congrArg Prod.snd h1
      · refine (Finset.nodup_toList _).imp_of_mem fun {σ₁ σ₂} _ _ hne x hx1 hx2 => ?_
        obtain ⟨p₁, _, rfl⟩ := List.mem_map.1 hx1
        obtain ⟨p₂, _, hp2⟩ := List.mem_map.1 hx2
        have h1 := hbij.1 (a₁ := (σ₂, p₂)) (a₂ := (σ₁, p₁))
          (permToList_injective (congrArg Prod.fst hp2))
        exact hne (congrArg Prod.fst h1).symm
    refine (List.perm_ext_iff_of_nodup hnd_mid hnd_rhs).2 fun x => ?_
    simp only [List.mem_flatMap, List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and,
      List.mem_finRange]
    constructor
    · rintro ⟨σ, pos, rfl⟩; exact ⟨liftPerm σ pos, rfl⟩
    · rintro ⟨τ, rfl⟩
      obtain ⟨⟨σ, pos⟩, hsp⟩ := hbij.2 τ
      dsimp only at hsp
      exact ⟨σ, pos, by rw [hsp]⟩

theorem allPerms_length {d cap : ℕ} (hcap : d.factorial ≤ cap) :
    (allPerms d cap).length = d.factorial := by
  rw [(allPerms_spec d cap hcap).length_eq, List.length_map, Finset.length_toList,
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]

/-- **Exact correctness of `detPair`**: for any `d × d` matrix `M` and `d! ≤ cap`,
`posSum - negSum = Matrix.det A`. -/
theorem detPair_eq_det {d cap : ℕ} (hcap : d.factorial ≤ cap)
    (M : List (List ℕ)) (hMlen : M.length = d)
    (hrow : ∀ i (hi : i < d), (M[i]'(by omega)).length = d) :
    let A : Matrix (Fin d) (Fin d) ℤ := fun i j =>
      ((M[i.val]'(by omega))[j.val]'(by rw [hrow i.val i.isLt]; exact j.isLt) : ℤ)
    ((detPair M (allPerms d cap)).1 : ℤ) - ((detPair M (allPerms d cap)).2 : ℤ) = A.det := by
  intro A
  have hperm := allPerms_spec d cap hcap
  have hpos_perm : ((allPerms d cap).filter Prod.snd).Perm
      (((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.filter fun σ =>
        decide (Equiv.Perm.sign σ = 1)).map fun σ =>
          (permToList σ, decide (Equiv.Perm.sign σ = 1))) := by
    have h1 := hperm.filter Prod.snd
    rwa [List.filter_map] at h1
  have hneg_perm : ((allPerms d cap).filter fun p => !p.2).Perm
      (((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.filter fun σ =>
        !decide (Equiv.Perm.sign σ = 1)).map fun σ =>
          (permToList σ, decide (Equiv.Perm.sign σ = 1))) := by
    have h1 := hperm.filter (fun p : List ℕ × Bool => !p.2)
    rwa [List.filter_map] at h1
  have hprod_eq : ∀ σ : Equiv.Perm (Fin d),
      (permProd M (permToList σ) : ℤ) = ∏ i : Fin d, A i (σ i) := by
    intro σ
    have h := permProd_eq_prod M hMlen hrow (permToList σ) (by simp [permToList])
      (fun i hi => by simp [permToList])
    rw [h, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [A, permToList]
  have hsum_filter : ∀ (P : Equiv.Perm (Fin d) → Bool),
      ((((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.filter P).map fun σ =>
        permProd M (permToList σ)).sum : ℤ) =
      ∑ σ ∈ Finset.univ.filter (fun σ => P σ = true), ∏ i : Fin d, A i (σ i) := by
    intro P
    have hpf : (Finset.univ.filter fun σ : Equiv.Perm (Fin d) => P σ = true).toList.Perm
        ((Finset.univ : Finset (Equiv.Perm (Fin d))).toList.filter P) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
        ((Finset.nodup_toList _).filter _)).2 fun σ => by simp
    rw [← (hpf.map fun σ => permProd M (permToList σ)).sum_eq]
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    change ((∑ σ ∈ Finset.univ.filter (fun σ => P σ = true),
      permProd M (permToList σ) : ℕ) : ℤ) = _
    rw [Nat.cast_sum]
    exact Finset.sum_congr rfl fun σ _ => hprod_eq σ
  have hpos_val : ((detPair M (allPerms d cap)).1 : ℤ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Equiv.Perm.sign σ = 1),
        ∏ i : Fin d, A i (σ i) := by
    dsimp [detPair]
    rw [(hpos_perm.map fun p => permProd M p.1).sum_eq, List.map_map]
    have h1 := hsum_filter (fun σ => decide (Equiv.Perm.sign σ = 1))
    simp only [decide_eq_true_eq] at h1
    exact h1
  have hneg_val : ((detPair M (allPerms d cap)).2 : ℤ) =
      ∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin d) => Equiv.Perm.sign σ ≠ 1),
        ∏ i : Fin d, A i (σ i) := by
    dsimp [detPair]
    rw [(hneg_perm.map fun p => permProd M p.1).sum_eq, List.map_map]
    have h1 := hsum_filter (fun σ => !decide (Equiv.Perm.sign σ = 1))
    simp only [Bool.not_eq_true', decide_eq_false_iff_not] at h1
    exact h1
  rw [hpos_val, hneg_val, ← Matrix.det_transpose, Matrix.det_apply]
  let S1 := Finset.univ.filter fun σ : Equiv.Perm (Fin d) => Equiv.Perm.sign σ = 1
  let S2 := Finset.univ.filter fun σ : Equiv.Perm (Fin d) => Equiv.Perm.sign σ ≠ 1
  have hdisj : Disjoint S1 S2 := Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1
  have hunion : S1 ∪ S2 = Finset.univ := by ext σ; simp [S1, S2, em]
  conv_rhs => rw [← hunion]
  rw [Finset.sum_union hdisj, sub_eq_add_neg, ← Finset.sum_neg_distrib]
  congr 1
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have h1 := (Finset.mem_filter.1 hσ).2
    simp [h1]
  · refine Finset.sum_congr rfl fun σ hσ => ?_
    have hne := (Finset.mem_filter.1 hσ).2
    have hneg : Equiv.Perm.sign σ = -1 := (Int.units_eq_one_or _).resolve_left hne
    simp [hneg]

end Papers.arxiv_1706_07851
