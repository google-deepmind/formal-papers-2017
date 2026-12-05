module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.toc_v013a004.Defs
public import Papers.toc_v013a004.DetSubpolyReductions
public import Papers.toc_v013a004.EncodingTools
import Papers.toc_v013a004.DepthThreeAndAjtai
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Uniform Zero-Insertion (Proposition 3.4) and Generalized Depth-5 Amplification

This module provides:

1. **Proposition 3.4** (`unifZeroInsert`, `unifZeroInsertMachine`,
   `proposition_3_4_uniform_zero_insertion`): an `O(log n + log p)`-time 4-tape `RATM` for uniform
   zero-insertion padding preserving `PARITY`.
2. **Generalized Ajtai depth-5 amplification** (`exists_depth_five_circuit_of_any_gap`): for any
   error bound `0 ≤ p < 1 / 2`, converts any finite family of depth-3 OR-AND-OR formulas with
   `(p, 1 - p)` gap into a single deterministic depth-5 unbounded fan-in circuit with polynomial
   size overhead.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter Finset

/-! ### Part 1: Uniform zero-insertion and Proposition 3.4 -/

/-- The `j`-th bit of `x` padded uniformly with spacing `2 ^ q` and offset `r` (Proposition 3.4).
-/
@[expose] def unifZeroInsertAt (x : List Bool) (q r j : ℕ) : Bool :=
  if j % 2 ^ q == r then x.getD (j / 2 ^ q) false else false

/-- The length-`(x.length * 2 ^ q)` string obtained by placing `x[i]` at position `i * 2 ^ q + r`
and `false` elsewhere (Proposition 3.4). -/
@[expose] def unifZeroInsert (x : List Bool) (q r : ℕ) : List Bool :=
  List.ofFn fun j : Fin (x.length * 2 ^ q) => unifZeroInsertAt x q r j.val

@[simp] theorem length_unifZeroInsert (x : List Bool) (q r : ℕ) :
    (unifZeroInsert x q r).length = x.length * 2 ^ q := by
  simp [unifZeroInsert]

/-- Exact oracle characterization of `unifZeroInsert`: querying at `j` depends only on `j / 2 ^ q`
and `j % 2 ^ q`, without knowing `x.length`. -/
theorem getElem?_unifZeroInsert (x : List Bool) {q r : ℕ} (_hr : r < 2 ^ q) (j : ℕ) :
    (unifZeroInsert x q r)[j]? =
      (x[j / 2 ^ q]?).map (fun b => if j % 2 ^ q = r then b else false) := by
  have hp : 0 < 2 ^ q := Nat.two_pow_pos q
  by_cases hlt : j / 2 ^ q < x.length
  · have hjlt : j < x.length * 2 ^ q := by
      have hdiv := Nat.div_add_mod j (2 ^ q)
      have hmod := Nat.mod_lt j hp
      have hle : j / 2 ^ q + 1 ≤ x.length := hlt
      have hmul : (j / 2 ^ q + 1) * 2 ^ q ≤ x.length * 2 ^ q := Nat.mul_le_mul_right _ hle
      nlinarith
    rw [List.getElem?_eq_getElem (by simp [hjlt]), List.getElem?_eq_getElem hlt]
    simp only [unifZeroInsert, List.getElem_ofFn, unifZeroInsertAt, Option.map_some, beq_iff_eq]
    split_ifs
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    · rfl
  · have hjge : x.length * 2 ^ q ≤ j := (Nat.le_div_iff_mul_le hp).1 (Nat.le_of_not_lt hlt)
    rw [List.getElem?_eq_none (by simp [hjge]), List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
    rfl

/-- Uniform zero-insertion on an all-zero string yields an all-zero string. -/
theorem unifZeroInsert_replicate_false (n q r : ℕ) :
    unifZeroInsert (List.replicate n false) q r = List.replicate (n * 2 ^ q) false := by
  apply List.ext_getElem
  · simp
  · intro j hj1 hj2
    simp only [unifZeroInsert, List.getElem_ofFn, unifZeroInsertAt, List.getElem_replicate]
    split_ifs
    · simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
      split_ifs <;> rfl
    · rfl

/-- Uniform zero-insertion preserves membership in `PARITY` whenever `r < 2 ^ q`. -/
theorem unifZeroInsert_mem_PARITY_iff (x : List Bool) {q r : ℕ} (hr : r < 2 ^ q) :
    unifZeroInsert x q r ∈ PARITY ↔ x ∈ PARITY := by
  rw [mem_PARITY_iff_odd_card, mem_PARITY_iff_odd_card]
  have hp : 0 < 2 ^ q := Nat.two_pow_pos q
  have hcard :
      ((Finset.range (unifZeroInsert x q r).length).filter
          (fun j => (unifZeroInsert x q r).getD j false = true)).card =
        ((Finset.range x.length).filter (fun i => x.getD i false = true)).card := by
    refine Finset.card_bij (fun j _ => j / 2 ^ q) ?_ ?_ ?_
    · intro j hj
      simp only [mem_filter, mem_range, length_unifZeroInsert, List.getD_eq_getElem?_getD,
        getElem?_unifZeroInsert x hr] at hj ⊢
      rcases hj with ⟨hjlt, htr⟩
      have hdiv_lt : j / 2 ^ q < x.length := by
        by_contra hge
        rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at htr
        simp at htr
      rw [List.getElem?_eq_getElem hdiv_lt] at htr ⊢
      simp only [Option.map_some, Option.getD_some] at htr ⊢
      split_ifs at htr with hmod
      exact ⟨hdiv_lt, htr⟩
    · intro j₁ hj₁ j₂ hj₂ hdiv_eq
      simp only [mem_filter, mem_range, length_unifZeroInsert, List.getD_eq_getElem?_getD,
        getElem?_unifZeroInsert x hr] at hj₁ hj₂
      have hm1 : j₁ % 2 ^ q = r := by
        cases hq1 : x[j₁ / 2 ^ q]? with
        | none => simp [hq1] at hj₁
        | some b =>
          simp only [hq1, Option.map_some, Option.getD_some] at hj₁
          by_contra hne; simp [hne] at hj₁
      have hm2 : j₂ % 2 ^ q = r := by
        cases hq2 : x[j₂ / 2 ^ q]? with
        | none => simp [hq2] at hj₂
        | some b =>
          simp only [hq2, Option.map_some, Option.getD_some] at hj₂
          by_contra hne; simp [hne] at hj₂
      have hd1 := Nat.div_add_mod j₁ (2 ^ q)
      have hd2 := Nat.div_add_mod j₂ (2 ^ q)
      nlinarith
    · intro i hi
      simp only [mem_filter, mem_range, List.getD_eq_getElem?_getD] at hi
      rcases hi with ⟨hilt, htr⟩
      refine ⟨i * 2 ^ q + r, ?_, ?_⟩
      · simp only [mem_filter, mem_range, length_unifZeroInsert, List.getD_eq_getElem?_getD,
          getElem?_unifZeroInsert x hr]
        have hlt_tot : i * 2 ^ q + r < x.length * 2 ^ q := by
          have hle : (i + 1) * 2 ^ q ≤ x.length * 2 ^ q := Nat.mul_le_mul_right _ hilt
          nlinarith
        have hdiv : (i * 2 ^ q + r) / 2 ^ q = i := by
          rw [Nat.mul_comm i, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
        have hmod : (i * 2 ^ q + r) % 2 ^ q = r := by
          rw [Nat.mul_add_mod', Nat.mod_eq_of_lt hr]
        rw [hdiv, hmod, List.getElem?_eq_getElem hilt]
        rw [List.getElem?_eq_getElem hilt] at htr
        simpa using ⟨hlt_tot, htr⟩
      · rw [Nat.mul_comm i, Nat.mul_add_div hp, Nat.div_eq_of_lt hr, Nat.add_zero]
  rw [hcard]

/-- Fixed projection corresponding to `unifZeroInsert (List.ofFn x) q r`. -/
@[expose] def unifZeroInsertProj (q r n : ℕ) : ℕ → Option (Fin n ⊕ Bool) :=
  fun a =>
    if a < n * 2 ^ q then
      if a % 2 ^ q = r then
        if h : a / 2 ^ q < n then some (.inl ⟨a / 2 ^ q, h⟩) else some (.inr false)
      else some (.inr false)
    else none

/-- `projOracle (unifZeroInsertProj q r n) x` agrees identically with
`listOracle (unifZeroInsert (List.ofFn x) q r)`. -/
theorem projOracle_unifZeroInsertProj (q r n : ℕ) (hr : r < 2 ^ q) (x : BitString n) :
    projOracle (unifZeroInsertProj q r n) x =
      listOracle (unifZeroInsert (List.ofFn x) q r) := by
  funext a
  simp only [projOracle_eq, unifZeroInsertProj, listOracle_eq_getElem?,
    getElem?_unifZeroInsert _ hr,
    List.getElem?_ofFn]
  have hp : 0 < 2 ^ q := Nat.two_pow_pos q
  by_cases hdiv : a / 2 ^ q < n
  · have hlt : a < n * 2 ^ q := by
      have hd := Nat.div_add_mod a (2 ^ q)
      have hm := Nat.mod_lt a hp
      have hmul : (a / 2 ^ q + 1) * 2 ^ q ≤ n * 2 ^ q := Nat.mul_le_mul_right _ hdiv
      nlinarith
    simp only [hlt, hdiv, ↓reduceIte, ↓reduceDIte, Option.map_some]
    split_ifs <;> rfl
  · have hge : ¬ a < n * 2 ^ q :=
      not_lt.2 ((Nat.le_div_iff_mul_le hp).1 (Nat.le_of_not_lt hdiv))
    simp [hge, hdiv]

/-! #### Explicit `O(log n + log p)` 4-tape `RATM` for Proposition 3.4 -/

/-- Auxiliary input layout `1^q ++ 0 ++ fixedBits q r ++ fixedBits w j` for Proposition 3.4. -/
@[expose] def unifZeroInsertAux (q w r j : ℕ) : List Bool :=
  List.replicate q true ++ [false] ++ fixedBits q r ++ fixedBits w j

/-- Control states for the 4-tape Proposition 3.4 `RATM`. -/
inductive UnifZIState : Type
  | parseQ
  | copyR
  | rewR
  | cmpLow (ok : Bool)
  | scanHi
  | pushHi
  | doQuery
  | halt (b : Bool)
  deriving DecidableEq

instance : Fintype UnifZIState where
  elems := ([.parseQ, .copyR, .rewR, .cmpLow false, .cmpLow true, .scanHi, .pushHi, .doQuery,
    .halt false, .halt true] : List UnifZIState).toFinset
  complete s := by
    simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
    cases s with
    | cmpLow b => cases b <;> simp
    | halt b => cases b <;> simp
    | _ => simp

/-- 4-tape `RATMSub` implementing Proposition 3.4 in `2 * w + 2 * q + 7` steps. -/
@[expose] def unifZeroInsertSub : RATMSub 4 UnifZIState LocalOut where
  start := .parseQ
  done
    | .halt b => some (.bit b)
    | _ => none
  wantsQuery
    | .doQuery => true
    | _ => false
  trans q syms _ qbit :=
    match q with
    | .parseQ =>
      match syms 0 with
      | some true =>
        (.parseQ, Function.update syms 1 (some true),
          fun t => if t = 0 ∨ t = 1 then .right else .stay, .hold)
      | _ =>
        (.copyR, syms,
          fun t => if t = 0 then .right else if t = 1 then .left else .stay, .hold)
    | .copyR =>
      match syms 1 with
      | some true =>
        (.copyR, Function.update syms 2 (syms 0),
          fun t => if t = 0 ∨ t = 2 then .right else if t = 1 then .left else .stay, .hold)
      | _ =>
        (.rewR, syms, fun t => if t = 2 then .left else .stay, .hold)
    | .rewR =>
      match syms 2 with
      | some _ => (.rewR, syms, fun t => if t = 2 then .left else .stay, .hold)
      | none => (.cmpLow true, syms, fun t => if t = 2 then .right else .stay, .hold)
    | .cmpLow ok =>
      match syms 2 with
      | some br =>
        let bj := (syms 0).getD false
        (.cmpLow (ok && (bj == br)), syms,
          fun t => if t = 0 ∨ t = 2 then .right else .stay, .hold)
      | none =>
        if ok then (.scanHi, syms, fun _ => .stay, .hold)
        else (.halt false, syms, fun _ => .stay, .hold)
    | .scanHi =>
      match syms 0 with
      | some b =>
        (.scanHi, Function.update syms 3 (some b),
          fun t => if t = 0 ∨ t = 3 then .right else .stay, .hold)
      | none =>
        (.pushHi, syms, fun t => if t = 3 then .left else .stay, .hold)
    | .pushHi =>
      match syms 3 with
      | some b =>
        (.pushHi, syms, fun t => if t = 3 then .left else .stay, .push b)
      | none =>
        (.doQuery, syms, fun _ => .stay, .hold)
    | .doQuery =>
      (.halt (qbit.getD false), syms, fun _ => .stay, .hold)
    | .halt b =>
      (.halt b, syms, fun _ => .stay, .hold)

/-- The fixed 4-tape `RATM` for Proposition 3.4. -/
@[expose] def unifZeroInsertMachine : RATM 4 UnifZIState :=
  unifZeroInsertSub.toRATM

private theorem unifZI_tapes_upd1 (tapes : Fin 4 → ℤ → Option Bool) (heads : Fin 4 → ℤ)
    (j : Fin 4) (v : Option Bool) :
    (fun i z => if z = heads i then Function.update (fun s => tapes s (heads s)) j v i
      else tapes i z) =
    Function.update tapes j (fun z => if z = heads j then v else tapes j z) := by
  funext i z
  by_cases hi : i = j
  · subst hi; simp
  · simp only [Function.update_of_ne hi]
    split_ifs with hz
    · rw [hz]
    · rfl

private theorem tapeOfList_append_singleton_uzi (l : List Bool) (b : Bool) :
    (fun z => if z = (l.length : ℤ) then some b else tapeOfList l z) =
      tapeOfList (l ++ [b]) := by
  funext z
  by_cases hneg : z < 0
  · have hne : z ≠ (l.length : ℤ) := by omega
    simp only [hne, ↓reduceIte, tapeOfList_of_neg hneg]
  · obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.1 hneg)
    by_cases heq : k = l.length
    · subst heq; simp [tapeOfList_ofNat]
    · have hne : (k : ℤ) ≠ (l.length : ℤ) := by omega
      simp only [hne, ↓reduceIte, tapeOfList_ofNat]
      by_cases hlt : k < l.length
      · rw [List.getElem?_append_left hlt]
      · rw [List.getElem?_eq_none (by omega),
          List.getElem?_eq_none (by simp; omega)]

/-- **Proposition 3.4**: on oracle `listOracle x` and auxiliary input `unifZeroInsertAux q w r j`
with `q ≤ w`, `r < 2 ^ q`, and `j < 2 ^ w`, the fixed 4-tape `RATM` `unifZeroInsertMachine` halts
in `2 * w + 2 * q + 7` steps and outputs `unifZeroInsertAt x q r j`. -/
theorem proposition_3_4_uniform_zero_insertion (x : List Bool) {q w r j : ℕ}
    (hqw : q ≤ w) (hr : r < 2 ^ q) (hj : j < 2 ^ w) :
    unifZeroInsertMachine.halt
      (unifZeroInsertMachine.run (listOracle x) (unifZeroInsertAux q w r j)
        (2 * w + 2 * q + 7)).state =
      some (.bit (unifZeroInsertAt x q r j)) := by
  set inp := listOracle x
  set aux := unifZeroInsertAux q w r j
  set t0 : Fin 4 → ℤ → Option Bool := fun t => if t = 0 then tapeOfList aux else tapeOfList []
  have haux_q : ∀ m < q, aux[m]? = some true := fun m hm => by
    simp only [aux, unifZeroInsertAux, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_left (by simp [hm])]; simp [hm]
  have haux_sep : aux[q]? = some false := by
    simp only [aux, unifZeroInsertAux, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp), List.length_replicate, Nat.sub_self]; rfl
  have haux_r : ∀ m < q, aux[q + 1 + m]? = some (r.testBit m) := fun m hm => by
    simp only [aux, unifZeroInsertAux, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show q + 1 + m - q = m + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_left (by simp [hm]), getElem?_fixedBits]; simp [hm]
  have haux_j : ∀ m < w, aux[2 * q + 1 + m]? = some (j.testBit m) := fun m hm => by
    simp only [aux, unifZeroInsertAux, List.append_assoc, List.cons_append, List.nil_append]
    rw [List.getElem?_append_right (by simp; omega), List.length_replicate,
      show 2 * q + 1 + m - q = (q + m) + 1 by omega, List.getElem?_cons_succ,
      List.getElem?_append_right (by simp), length_fixedBits,
      show q + m - q = m by omega, getElem?_fixedBits]; simp [hm]
  have haux_len : aux.length = 2 * q + 1 + w := by
    simp [aux, unifZeroInsertAux]; omega
  -- Phase 1: `parseQ` (`q + 1` steps)
  let t1 (m : ℕ) : Fin 4 → ℤ → Option Bool :=
    Function.update t0 1 (tapeOfList (List.replicate m true))
  let h1 (m : ℕ) : Fin 4 → ℤ := fun t => if t = 0 ∨ t = 1 then (m : ℤ) else 0
  have hp1 : ∀ m ≤ q, Reaches unifZeroInsertSub inp ⟨.parseQ, t0, fun _ => 0, []⟩
      ⟨.parseQ, t1 m, h1 m, []⟩ m := by
    intro m hm; induction m with
    | zero =>
      have ht : t1 0 = t0 := by funext t z; fin_cases t <;> simp [t1, t0]
      have hh : h1 0 = fun _ => 0 := by funext t; simp [h1]
      rw [ht, hh]; exact Reaches.refl _ _ _
    | succ k ih =>
      have hk : k < q := by omega
      have hr0 : t1 k 0 (h1 k 0) = some true := by simp [t1, h1, t0, tapeOfList_ofNat, haux_q k hk]
      have hupd1 : (fun z => if z = (k : ℤ) then some true
            else tapeOfList (List.replicate k true) z) =
          tapeOfList (List.replicate (k + 1) true) := by
        simpa [List.replicate_succ'] using
          tapeOfList_append_singleton_uzi (List.replicate k true) true
      have hst : unifZeroInsertSub.step inp ⟨.parseQ, t1 k, h1 k, []⟩ =
          ⟨.parseQ, t1 (k + 1), h1 (k + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [unifZeroInsertSub, hr0, applyAddrOp_hold, unifZI_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [t1, h1, hupd1]
        · funext t; fin_cases t <;> simp [h1]
      have hs := Reaches.step unifZeroInsertSub inp ⟨.parseQ, t1 k, h1 k, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  let h2 (m : ℕ) : Fin 4 → ℤ :=
    fun t => if t = 0 then ((q + 1 + m : ℕ) : ℤ)
      else if t = 1 then (q : ℤ) - 1 - (m : ℤ)
      else if t = 2 then (m : ℤ) else 0
  have hp1_end : Reaches unifZeroInsertSub inp ⟨.parseQ, t1 q, h1 q, []⟩
      ⟨.copyR, t1 q, h2 0, []⟩ 1 := by
    have hr0 : t1 q 0 (h1 q 0) = some false := by simp [t1, h1, t0, tapeOfList_ofNat, haux_sep]
    have hst : unifZeroInsertSub.step inp ⟨.parseQ, t1 q, h1 q, []⟩ =
        ⟨.copyR, t1 q, h2 0, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [unifZeroInsertSub, hr0, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [h1, h2]
    have hs := Reaches.step unifZeroInsertSub inp ⟨.parseQ, t1 q, h1 q, []⟩
    rwa [hst] at hs
  -- Phase 2: `copyR` (`q + 1` steps)
  let t2 (m : ℕ) : Fin 4 → ℤ → Option Bool :=
    Function.update (t1 q) 2 (tapeOfList ((fixedBits q r).take m))
  have hp2 : ∀ m ≤ q, Reaches unifZeroInsertSub inp ⟨.copyR, t1 q, h2 0, []⟩
      ⟨.copyR, t2 m, h2 m, []⟩ m := by
    intro m hm; induction m with
    | zero =>
      have ht : t2 0 = t1 q := by funext t z; fin_cases t <;> simp [t2, t1, t0]
      rw [ht]; exact Reaches.refl _ _ _
    | succ k ih =>
      have hk : k < q := by omega
      have hr1 : t2 k 1 (h2 k 1) = some true := by
        have hh1 : h2 k 1 = ((q - 1 - k : ℕ) : ℤ) := by simp [h2]; omega
        rw [hh1]; simp [t2, t1, tapeOfList_ofNat, show q - 1 - k < q by omega]
      have hr0 : t2 k 0 (h2 k 0) = some (r.testBit k) := by
        have hh0 : h2 k 0 = ((q + 1 + k : ℕ) : ℤ) := rfl
        rw [hh0]
        simp only [t2, t1, t0, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), ↓reduceIte, tapeOfList_ofNat,
          haux_r k hk]
      have hupd2 : (fun z => if z = (k : ℤ) then some (r.testBit k)
            else tapeOfList ((fixedBits q r).take k) z) =
          tapeOfList ((fixedBits q r).take (k + 1)) := by
        have hlen : ((fixedBits q r).take k).length = k := by simp; omega
        have htk : (fixedBits q r).take (k + 1) =
            (fixedBits q r).take k ++ [r.testBit k] := by
          rw [list_eq_take_append_singleton (fixedBits q r) (k := k) (by simp; omega)]
          congr 2; simp [fixedBits_eq_ofFn]
        have hu := tapeOfList_append_singleton_uzi ((fixedBits q r).take k) (r.testBit k)
        rw [hlen, ← htk] at hu
        exact hu
      have hst : unifZeroInsertSub.step inp ⟨.copyR, t2 k, h2 k, []⟩ =
          ⟨.copyR, t2 (k + 1), h2 (k + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [unifZeroInsertSub, hr1, hr0, applyAddrOp_hold, unifZI_tapes_upd1]
        refine cfg_mk_eq rfl ?_ ?_ rfl
        · funext t z; fin_cases t <;> simp [t2, h2, hupd2]
        · funext t; fin_cases t <;> simp [h2] <;> omega
      have hs := Reaches.step unifZeroInsertSub inp ⟨.copyR, t2 k, h2 k, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  set T2 : Fin 4 → ℤ → Option Bool := Function.update (t1 q) 2 (tapeOfList (fixedBits q r))
  have ht2q : t2 q = T2 := by
    simp only [t2, T2, List.take_of_length_le (by simp : (fixedBits q r).length ≤ q)]
  let h3 (m : ℕ) : Fin 4 → ℤ :=
    fun t => if t = 0 then ((2 * q + 1 : ℕ) : ℤ)
      else if t = 1 then -1
      else if t = 2 then (m : ℤ) - 1 else 0
  have hp2_end : Reaches unifZeroInsertSub inp ⟨.copyR, T2, h2 q, []⟩
      ⟨.rewR, T2, h3 q, []⟩ 1 := by
    have hr1 : T2 1 (h2 q 1) = none := by
      have hh1 : h2 q 1 = -1 := by simp [h2]
      rw [hh1]; simp only [T2, t1, Function.update_of_ne (by decide : (1 : Fin 4) ≠ 2),
        Function.update_self]; exact tapeOfList_of_neg (by omega)
    have hst : unifZeroInsertSub.step inp ⟨.copyR, T2, h2 q, []⟩ =
        ⟨.rewR, T2, h3 q, []⟩ := by
      rw [RATMSub.step_of_not_done _ _ rfl]
      simp only [unifZeroInsertSub, hr1, applyAddrOp_hold, tape_write_self]
      refine cfg_mk_eq rfl rfl ?_ rfl
      funext t; fin_cases t <;> simp [h2, h3]; omega
    have hs := Reaches.step unifZeroInsertSub inp ⟨.copyR, T2, h2 q, []⟩
    rwa [hst] at hs
  -- Phase 3: `rewR` (`q + 1` steps)
  let h4 (m : ℕ) : Fin 4 → ℤ :=
    fun t => if t = 0 then ((2 * q + 1 + m : ℕ) : ℤ)
      else if t = 1 then -1
      else if t = 2 then (m : ℤ) else 0
  have hp3 : ∀ m ≤ q, Reaches unifZeroInsertSub inp ⟨.rewR, T2, h3 m, []⟩
      ⟨.cmpLow true, T2, h4 0, []⟩ (m + 1) := by
    intro m hm; induction m with
    | zero =>
      have hr2 : T2 2 (h3 0 2) = none := by
        have hh2 : h3 0 2 = -1 := by simp [h3]
        rw [hh2]; simp only [T2, Function.update_self]; exact tapeOfList_of_neg (by omega)
      have hst : unifZeroInsertSub.step inp ⟨.rewR, T2, h3 0, []⟩ =
          ⟨.cmpLow true, T2, h4 0, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [unifZeroInsertSub, hr2, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [h3, h4]
      have hs := Reaches.step unifZeroInsertSub inp ⟨.rewR, T2, h3 0, []⟩
      rwa [hst] at hs
    | succ k ih =>
      have hr2 : T2 2 (h3 (k + 1) 2) = some (r.testBit k) := by
        have hh2 : h3 (k + 1) 2 = (k : ℤ) := by simp [h3]
        rw [hh2]; simp [T2, tapeOfList_ofNat, show k < q by omega]
      have hst : unifZeroInsertSub.step inp ⟨.rewR, T2, h3 (k + 1), []⟩ =
          ⟨.rewR, T2, h3 k, []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [unifZeroInsertSub, hr2, applyAddrOp_hold, tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t; fin_cases t <;> simp [h3]
      have hs := Reaches.step unifZeroInsertSub inp ⟨.rewR, T2, h3 (k + 1), []⟩
      rw [hst] at hs
      exact (hs.trans (ih (by omega))).mono (by omega)
  -- Phase 4: `cmpLow` (`q + 1` steps)
  let eqMod (m : ℕ) : Bool := decide (j % 2 ^ m = r % 2 ^ m)
  have hp4 : ∀ m ≤ q, Reaches unifZeroInsertSub inp ⟨.cmpLow true, T2, h4 0, []⟩
      ⟨.cmpLow (eqMod m), T2, h4 m, []⟩ m := by
    intro m hm; induction m with
    | zero =>
      have he0 : eqMod 0 = true := by simp [eqMod, Nat.mod_one]
      rw [he0]; exact Reaches.refl _ _ _
    | succ k ih =>
      have hk : k < q := by omega
      have hkw : k < w := lt_of_lt_of_le hk hqw
      have hr2 : T2 2 (h4 k 2) = some (r.testBit k) := by
        simp [T2, h4, tapeOfList_ofNat, hk]
      have hr0 : T2 0 (h4 k 0) = some (j.testBit k) := by
        have hh0 : h4 k 0 = ((2 * q + 1 + k : ℕ) : ℤ) := rfl
        rw [hh0]
        simp only [T2, t1, t0, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
          Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), ↓reduceIte, tapeOfList_ofNat,
          haux_j k hkw]
      have heq_step : (eqMod k && (j.testBit k == r.testBit k)) = eqMod (k + 1) := by
        simp only [eqMod, mod_two_pow_succ_eq]
        have hjm := Nat.mod_lt j (Nat.two_pow_pos k)
        have hrm := Nat.mod_lt r (Nat.two_pow_pos k)
        cases j.testBit k <;> cases r.testBit k <;> simp <;> omega
      have hst : unifZeroInsertSub.step inp ⟨.cmpLow (eqMod k), T2, h4 k, []⟩ =
          ⟨.cmpLow (eqMod (k + 1)), T2, h4 (k + 1), []⟩ := by
        rw [RATMSub.step_of_not_done _ _ rfl]
        simp only [unifZeroInsertSub, hr2, hr0, Option.getD_some, heq_step, applyAddrOp_hold,
          tape_write_self]
        refine cfg_mk_eq rfl rfl ?_ rfl
        funext t
        fin_cases t
        · simp [h4]; omega
        · simp [h4]
        · simp [h4]
        · simp [h4]
      have hs := Reaches.step unifZeroInsertSub inp ⟨.cmpLow (eqMod k), T2, h4 k, []⟩
      rw [hst] at hs
      exact (ih (by omega)).trans hs
  have hpre : Reaches unifZeroInsertSub inp ⟨.parseQ, t0, fun _ => 0, []⟩
      ⟨.cmpLow (eqMod q), T2, h4 q, []⟩ (4 * q + 3) := by
    have h12 := (hp1 q le_rfl).trans hp1_end
    have h2' := hp2 q le_rfl; rw [ht2q] at h2'
    exact ((((h12.trans h2').trans hp2_end).trans (hp3 q le_rfl)).trans (hp4 q le_rfl)).mono
      (by omega)
  have heqMod_q : eqMod q = decide (j % 2 ^ q = r) := by
    simp only [eqMod, Nat.mod_eq_of_lt hr]
  have hfin : ∃ t' h' a', Reaches unifZeroInsertSub inp ⟨.parseQ, t0, fun _ => 0, []⟩
      ⟨.halt (unifZeroInsertAt x q r j), t', h', a'⟩ (2 * w + 2 * q + 7) := by
    have hr2_end : T2 2 (h4 q 2) = none := by
      simp only [T2, h4, Function.update_self]; exact tapeOfList_of_ge (by simp)
    by_cases hmod : j % 2 ^ q = r
    · have hok : eqMod q = true := by simp [heqMod_q, hmod]
      rw [hok] at hpre
      have htoScan : Reaches unifZeroInsertSub inp ⟨.cmpLow true, T2, h4 q, []⟩
          ⟨.scanHi, T2, h4 q, []⟩ 1 := by
        have hst : unifZeroInsertSub.step inp ⟨.cmpLow true, T2, h4 q, []⟩ =
            ⟨.scanHi, T2, h4 q, []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [unifZeroInsertSub, hr2_end, ↓reduceIte, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        have hs := Reaches.step unifZeroInsertSub inp ⟨.cmpLow true, T2, h4 q, []⟩
        rwa [hst] at hs
      -- Phase 5: `scanHi` (`w - q + 1` steps), copying `fixedBits (w - q) (j / 2 ^ q)` onto tape 3
      set hiBits := fixedBits (w - q) (j / 2 ^ q)
      let t5 (m : ℕ) : Fin 4 → ℤ → Option Bool :=
        Function.update T2 3 (tapeOfList (hiBits.take m))
      let h5 (m : ℕ) : Fin 4 → ℤ :=
        fun t => if t = 0 then ((3 * q + 1 + m : ℕ) : ℤ)
          else if t = 1 then -1
          else if t = 2 then (q : ℤ) else (m : ℤ)
      have hp5 : ∀ m ≤ w - q, Reaches unifZeroInsertSub inp ⟨.scanHi, T2, h4 q, []⟩
          ⟨.scanHi, t5 m, h5 m, []⟩ m := by
        intro m hm; induction m with
        | zero =>
          have ht : t5 0 = T2 := by funext t z; fin_cases t <;> simp [t5, T2, t1, t0]
          have hh : h5 0 = h4 q := by funext t; fin_cases t <;> simp [h5, h4]; omega
          rw [ht, hh]; exact Reaches.refl _ _ _
        | succ k ih =>
          have hkw : q + k < w := by omega
          have hbit_eq : j.testBit (q + k) = (j / 2 ^ q).testBit k := by
            rw [Nat.testBit_div_two_pow, Nat.add_comm]
          have hr0 : t5 k 0 (h5 k 0) = some ((j / 2 ^ q).testBit k) := by
            have hh0 : h5 k 0 = ((2 * q + 1 + (q + k) : ℕ) : ℤ) := by simp [h5]; omega
            rw [hh0]
            simp only [t5, T2, t1, t0, Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
              Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), ↓reduceIte,
              tapeOfList_ofNat, haux_j (q + k) hkw, hbit_eq]
          have hupd3 : (fun z => if z = (k : ℤ) then some ((j / 2 ^ q).testBit k)
                else tapeOfList (hiBits.take k) z) = tapeOfList (hiBits.take (k + 1)) := by
            have hlen : (hiBits.take k).length = k := by simp [hiBits]; omega
            have htk : hiBits.take (k + 1) = hiBits.take k ++ [(j / 2 ^ q).testBit k] := by
              rw [list_eq_take_append_singleton hiBits (k := k) (by simp [hiBits]; omega)]
              congr 2; simp [hiBits, fixedBits_eq_ofFn]
            have hu := tapeOfList_append_singleton_uzi (hiBits.take k) ((j / 2 ^ q).testBit k)
            rw [hlen, ← htk] at hu; exact hu
          have hst : unifZeroInsertSub.step inp ⟨.scanHi, t5 k, h5 k, []⟩ =
              ⟨.scanHi, t5 (k + 1), h5 (k + 1), []⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [unifZeroInsertSub, hr0, applyAddrOp_hold, unifZI_tapes_upd1]
            refine cfg_mk_eq rfl ?_ ?_ rfl
            · funext t z; fin_cases t <;> simp [t5, h5, hupd3]
            · funext t
              fin_cases t
              · simp [h5]; omega
              · simp [h5]
              · simp [h5]
              · simp [h5]
          have hs := Reaches.step unifZeroInsertSub inp ⟨.scanHi, t5 k, h5 k, []⟩
          rw [hst] at hs
          exact (ih (by omega)).trans hs
      set T5 : Fin 4 → ℤ → Option Bool := Function.update T2 3 (tapeOfList hiBits)
      have ht5_end : t5 (w - q) = T5 := by
        simp only [t5, T5, List.take_of_length_le (by simp [hiBits] : hiBits.length ≤ w - q)]
      let h6 (m : ℕ) : Fin 4 → ℤ :=
        fun t => if t = 0 then ((2 * q + 1 + w : ℕ) : ℤ)
          else if t = 1 then -1
          else if t = 2 then (q : ℤ) else (m : ℤ) - 1
      have hp5_end : Reaches unifZeroInsertSub inp ⟨.scanHi, T5, h5 (w - q), []⟩
          ⟨.pushHi, T5, h6 (w - q), []⟩ 1 := by
        have hr0 : T5 0 (h5 (w - q) 0) = none := by
          have hh0 : h5 (w - q) 0 = ((2 * q + 1 + w : ℕ) : ℤ) := by simp [h5]; omega
          rw [hh0]; simp only [T5, T2, t1, t0,
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 3),
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 2),
            Function.update_of_ne (by decide : (0 : Fin 4) ≠ 1), ↓reduceIte]
          exact tapeOfList_of_ge (by omega)
        have hst : unifZeroInsertSub.step inp ⟨.scanHi, T5, h5 (w - q), []⟩ =
            ⟨.pushHi, T5, h6 (w - q), []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [unifZeroInsertSub, hr0, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; fin_cases t <;> simp [h5, h6]; omega
        have hs := Reaches.step unifZeroInsertSub inp ⟨.scanHi, T5, h5 (w - q), []⟩
        rwa [hst] at hs
      -- Phase 6: `pushHi` (`w - q + 1` steps)
      have hp6 : ∀ m ≤ w - q, Reaches unifZeroInsertSub inp
          ⟨.pushHi, T5, h6 m, hiBits.drop m⟩ ⟨.doQuery, T5, h6 0, hiBits⟩ (m + 1) := by
        intro m hm; induction m with
        | zero =>
          have hr3 : T5 3 (h6 0 3) = none := by
            have hh3 : h6 0 3 = -1 := by simp [h6]
            rw [hh3]; simp only [T5, Function.update_self]; exact tapeOfList_of_neg (by omega)
          have hst : unifZeroInsertSub.step inp ⟨.pushHi, T5, h6 0, hiBits⟩ =
              ⟨.doQuery, T5, h6 0, hiBits⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [unifZeroInsertSub, hr3, applyAddrOp_hold, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; simp
          have hs := Reaches.step unifZeroInsertSub inp ⟨.pushHi, T5, h6 0, hiBits⟩
          simpa using (by rwa [hst] at hs)
        | succ k ih =>
          have hlt : k < hiBits.length := by simp [hiBits]; omega
          have hr3 : T5 3 (h6 (k + 1) 3) = some hiBits[k] := by
            have hh3 : h6 (k + 1) 3 = (k : ℤ) := by simp [h6]
            rw [hh3]; simp [T5, tapeOfList_ofNat, List.getElem?_eq_getElem hlt]
          have hcons : hiBits[k] :: hiBits.drop (k + 1) = hiBits.drop k :=
            (List.drop_eq_getElem_cons hlt).symm
          have hst : unifZeroInsertSub.step inp ⟨.pushHi, T5, h6 (k + 1), hiBits.drop (k + 1)⟩ =
              ⟨.pushHi, T5, h6 k, hiBits.drop k⟩ := by
            rw [RATMSub.step_of_not_done _ _ rfl]
            simp only [unifZeroInsertSub, hr3, applyAddrOp_push,
              hcons, tape_write_self]
            refine cfg_mk_eq rfl rfl ?_ rfl
            funext t; fin_cases t <;> simp [h6]
          have hs := Reaches.step unifZeroInsertSub inp
            ⟨.pushHi, T5, h6 (k + 1), hiBits.drop (k + 1)⟩
          rw [hst] at hs
          exact (hs.trans (ih (by omega))).mono (by omega)
      -- Phase 7: `doQuery` (1 step)
      have haddr : addrVal hiBits = j / 2 ^ q := by
        have hlt : j / 2 ^ q < 2 ^ (w - q) := by
          rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q), ← pow_add, Nat.sub_add_cancel hqw]
          exact hj
        exact addrVal_fixedBits_of_lt hlt
      have hp7 : Reaches unifZeroInsertSub inp ⟨.doQuery, T5, h6 0, hiBits⟩
          ⟨.halt (x.getD (j / 2 ^ q) false), T5, h6 0, hiBits⟩ 1 := by
        have hst : unifZeroInsertSub.step inp ⟨.doQuery, T5, h6 0, hiBits⟩ =
            ⟨.halt (x.getD (j / 2 ^ q) false), T5, h6 0, hiBits⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [unifZeroInsertSub, ↓reduceIte, haddr, inp, listOracle_eq_getElem?,
            List.getD_eq_getElem?_getD, applyAddrOp_hold, tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        have hs := Reaches.step unifZeroInsertSub inp ⟨.doQuery, T5, h6 0, hiBits⟩
        rwa [hst] at hs
      have hp5' := hp5 (w - q) le_rfl; rw [ht5_end] at hp5'
      have hp6' := hp6 (w - q) le_rfl
      rw [List.drop_of_length_le (by simp [hiBits] : hiBits.length ≤ w - q)] at hp6'
      have hall := ((((hpre.trans htoScan).trans hp5').trans hp5_end).trans hp6').trans hp7
      have hres : unifZeroInsertAt x q r j = x.getD (j / 2 ^ q) false := by
        simp [unifZeroInsertAt, hmod]
      rw [hres]
      exact ⟨T5, h6 0, hiBits, hall.mono (by omega)⟩
    · have hok : eqMod q = false := by simp [heqMod_q, hmod]
      rw [hok] at hpre
      have htoHalt : Reaches unifZeroInsertSub inp ⟨.cmpLow false, T2, h4 q, []⟩
          ⟨.halt false, T2, h4 q, []⟩ 1 := by
        have hst : unifZeroInsertSub.step inp ⟨.cmpLow false, T2, h4 q, []⟩ =
            ⟨.halt false, T2, h4 q, []⟩ := by
          rw [RATMSub.step_of_not_done _ _ rfl]
          simp only [unifZeroInsertSub, hr2_end, Bool.false_eq_true, ↓reduceIte, applyAddrOp_hold,
            tape_write_self]
          refine cfg_mk_eq rfl rfl ?_ rfl
          funext t; simp
        have hs := Reaches.step unifZeroInsertSub inp ⟨.cmpLow false, T2, h4 q, []⟩
        rwa [hst] at hs
      have hres : unifZeroInsertAt x q r j = false := by simp [unifZeroInsertAt, hmod]
      rw [hres]
      exact ⟨T2, h4 q, [], (hpre.trans htoHalt).mono (by omega)⟩
  obtain ⟨t', h', a', hreach⟩ := hfin
  have htinit : (unifZeroInsertSub.toRATM.initCfg aux).tapes = t0 := by
    funext t z; fin_cases t <;> simp [t0, tapeOfList_apply_eq]
  have hhinit : (unifZeroInsertSub.toRATM.initCfg aux).heads = fun _ => 0 := rfl
  have hcomp : unifZeroInsertSub.Computes inp (unifZeroInsertSub.toRATM.initCfg aux).tapes
      (unifZeroInsertSub.toRATM.initCfg aux).heads [] (2 * w + 2 * q + 7)
      (.bit (unifZeroInsertAt x q r j)) t' h' a' := by
    rw [htinit, hhinit]
    exact hreach.toComputes rfl
  exact toRATM_halt_of_computes unifZeroInsertSub inp aux le_rfl hcomp

/-! ### Part 2: Generalized Ajtai depth-5 amplification for arbitrary error `0 ≤ p < 1 / 2` -/

private theorem card_pi_all_gen {R : Type*} [Fintype R] (P : R → Bool) (k : ℕ) :
    (#{ω : Fin k → R | ∀ j, P (ω j) = true} : ℝ) =
      (#{r : R | P r = true} : ℝ) ^ k := by
  have hbij : #{ω : Fin k → R | ∀ j, P (ω j) = true} = #{r : R | P r = true} ^ k := by
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    conv_rhs => rw [← Fintype.card_fin k, ← Fintype.card_fun]
    exact Fintype.card_congr
      { toFun := fun ⟨ω, hω⟩ j => ⟨ω j, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (Finset.mem_filter.1 hω).2 j⟩⟩
        invFun := fun f =>
          ⟨fun j => (f j).1, Finset.mem_filter.2 ⟨Finset.mem_univ _,
            fun j => (Finset.mem_filter.1 (f j).2).2⟩⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
  exact_mod_cast hbij

private theorem card_pi_any_gen {R : Type*} [Fintype R] (P : R → Bool) (k : ℕ) :
    (#{ω : Fin k → R | ∃ j, P (ω j) = true} : ℝ) =
      (Fintype.card R : ℝ) ^ k - (#{r : R | P r = false} : ℝ) ^ k := by
  classical
  have hcompl : #{ω : Fin k → R | ∃ j, P (ω j) = true} +
      #{ω : Fin k → R | ∀ j, (!P (ω j)) = true} = Fintype.card R ^ k := by
    have hdisj : Disjoint (univ.filter fun ω : Fin k → R => ∃ j, P (ω j) = true)
        (univ.filter fun ω : Fin k → R => ∀ j, (!P (ω j)) = true) := by
      rw [Finset.disjoint_filter]
      rintro ω _ ⟨j, hj⟩ hall
      have := hall j; rw [hj] at this; exact Bool.noConfusion this
    rw [← Finset.card_union_of_disjoint hdisj]
    have huniv : (univ.filter fun ω : Fin k → R => ∃ j, P (ω j) = true) ∪
        (univ.filter fun ω : Fin k → R => ∀ j, (!P (ω j)) = true) = univ := by
      ext ω; simp only [mem_union, mem_filter, mem_univ, true_and, Bool.not_eq_true', iff_true]
      by_cases h : ∃ j, P (ω j) = true
      · exact Or.inl h
      · right; intro j; push Not at h
        cases hb : P (ω j)
        · rfl
        · exact absurd hb (h j)
    rw [huniv, Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
  have hall := card_pi_all_gen (fun r => !P r) k
  have hneg_eq : #{r : R | (!P r) = true} = #{r : R | P r = false} :=
    congrArg Finset.card (by ext r; simp)
  rw [hneg_eq] at hall
  have hsum_r : (#{ω : Fin k → R | ∃ j, P (ω j) = true} : ℝ) +
      (#{ω : Fin k → R | ∀ j, (!P (ω j)) = true} : ℝ) = (Fintype.card R : ℝ) ^ k := by
    exact_mod_cast hcompl
  linarith

/-- **Generalized Ajtai depth-5 amplification**: for any error parameter `0 ≤ p < 1 / 2`, there
exist constants `k₀ C_p : ℕ` depending only on `p` such that for any finite nonempty coin space
`R` and family `F : R → AltFormula n 3` of size `≤ S` deciding `f : BitString n → Bool` with
error at most `p`, there is a single deterministic depth-5 unbounded fan-in circuit computing `f`
of size at most
`1 + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) * (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S)) + n`. -/
theorem exists_depth_five_circuit_of_any_gap {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 2) :
    ∃ k₀ C_p : ℕ, 1 ≤ k₀ ∧ ∀ {n S : ℕ} {R : Type*} [Fintype R] [Nonempty R]
      (f : BitString n → Bool) (F : R → AltFormula n 3),
      (∀ r, AltFormula.size (F r) ≤ S) →
      (∀ x, f x = true →
        (1 - p) * (Fintype.card R : ℝ) ≤
          (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ)) →
      (∀ x, f x = false →
        (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ) ≤
          p * (Fintype.card R : ℝ)) →
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single f) ∧
        C.depthWith Unbounded.andOrCost ≤ 5 ∧
        C.size ≤
          1 + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
            (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S)) + n := by
  classical
  -- Handle `p = 0` directly using any single coin `r₀`
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · refine ⟨1, 1, le_rfl, fun {n S R} _ _ f F hF_sz hYes hNo => ?_⟩
    obtain ⟨r₀⟩ := ‹Nonempty R›
    have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
    have hcomp : ∀ x : BitString n, AltFormula.eval .or (F r₀) x = f x := by
      intro x
      cases hfx : f x with
      | true =>
        have hge := hYes x hfx
        have hle : (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ) ≤ (Fintype.card R : ℝ) := by
          exact_mod_cast Finset.card_le_univ _
        have hcard_eq : #{r : R | AltFormula.eval .or (F r) x = true} = Fintype.card R := by
          exact_mod_cast le_antisymm hle (by linarith)
        have hmem : r₀ ∈ univ.filter (fun r : R => AltFormula.eval .or (F r) x = true) := by
          rw [Finset.eq_univ_of_card _ hcard_eq]; exact mem_univ r₀
        exact (Finset.mem_filter.1 hmem).2
      | false =>
        have hle := hNo x hfx
        have hzero : #{r : R | AltFormula.eval .or (F r) x = true} = 0 := by
          have : (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ) ≤ 0 := by linarith
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        have hnot : r₀ ∉ univ.filter (fun r : R => AltFormula.eval .or (F r) x = true) := by
          rw [Finset.card_eq_zero.1 hzero]; exact Finset.notMem_empty _
        simp only [mem_filter, mem_univ, true_and, Bool.not_eq_true] at hnot
        exact hnot
    obtain ⟨C, hC_comp, hC_dep, _, hC_sz⟩ := AltFormula.exists_circuit .or (F r₀)
    have hfun : AltFormula.eval .or (F r₀) = f := funext hcomp
    rw [hfun] at hC_comp
    refine ⟨C, hC_comp, hC_dep.trans (by decide), ?_⟩
    rw [hC_sz]
    have h1 : AltFormula.size (F r₀) ≤ S := hF_sz r₀
    have h2 : 1 ≤ (n + 2) * (1 * (n + 2) ^ (1 + 1)) := by
      rw [one_mul]
      exact Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
    have h3 : S ≤ 1 * (Nat.clog 2 (n + 2) + 3) * S := by nlinarith
    nlinarith
  -- General case `0 < p < 1 / 2`: pick `k₀ ≥ 1` with `((1 - p) / p) ^ k₀ ≥ 2`
  set q : ℝ := 1 - p
  have hq_gt_half : (1 / 2 : ℝ) < q := by linarith
  have hq_lt_one : q < 1 := by linarith
  have hratio_gt1 : (1 : ℝ) < q / p := (one_lt_div hp_pos).2 (by linarith)
  have htend : Tendsto (fun m : ℕ => (q / p) ^ m) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hratio_gt1
  obtain ⟨k₀, hk₀_ge, hk₀_pow⟩ :=
    (Filter.eventually_ge_atTop 1 |>.and (htend.eventually (eventually_ge_atTop (2 : ℝ)))).exists
  refine ⟨k₀, 3 * 16 ^ k₀, hk₀_ge, fun {n S R} _ _ f F hF_sz hYes hNo => ?_⟩
  have hR_pos : (0 : ℝ) < (Fintype.card R : ℝ) := by exact_mod_cast Fintype.card_pos (α := R)
  set w : ℕ := k₀ * (Nat.clog 2 (n + 2) + 3)
  set v : ℝ := q ^ w
  set u : ℝ := p ^ w
  have hv_pos : 0 < v := by positivity
  have hu_pos : 0 < u := by positivity
  have hv_le1 : v ≤ 1 := pow_le_one₀ (by linarith) hq_lt_one.le
  have hu_le1 : u ≤ 1 := pow_le_one₀ hp_pos.le (by linarith)
  have hratio : (8 * (n + 2 : ℝ)) ≤ v / u := by
    have hvu : v / u = (q / p) ^ w := by simp only [v, u, ← div_pow]
    rw [hvu]
    have hpow2 : (2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3) ≤ (q / p) ^ w := by
      dsimp only [w]
      rw [pow_mul]
      exact pow_le_pow_left₀ (by norm_num) hk₀_pow _
    have hclog : (n + 2 : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
      exact_mod_cast Nat.le_pow_clog (by norm_num) (n + 2)
    have h8 : (8 * (n + 2 : ℝ)) ≤ (2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3) := by
      rw [pow_add]; norm_num; linarith
    exact h8.trans hpow2
  set t : ℕ := Nat.ceil ((2 * (n + 2 : ℝ)) / v)
  have ht_ge : (2 * (n + 2 : ℝ)) / v ≤ (t : ℝ) := Nat.le_ceil _
  have hvt_ge : 2 * (n + 2 : ℝ) ≤ v * (t : ℝ) := by
    rw [div_le_iff₀ hv_pos] at ht_ge; linarith
  have ht_le_real : (t : ℝ) ≤ 3 * (n + 2 : ℝ) / v := by
    have h1 : (t : ℝ) < (2 * (n + 2 : ℝ)) / v + 1 := Nat.ceil_lt_add_one (by positivity)
    have h2 : (1 : ℝ) ≤ (n + 2 : ℝ) / v := by rw [one_le_div hv_pos]; linarith
    have hsum : (2 * (n + 2 : ℝ)) / v + (n + 2 : ℝ) / v = 3 * (n + 2 : ℝ) / v := by ring
    linarith
  have htu_le : (t : ℝ) * u ≤ 1 / 2 := by
    have h1 : (t : ℝ) * u ≤ (3 * (n + 2 : ℝ) / v) * u :=
      mul_le_mul_of_nonneg_right ht_le_real hu_pos.le
    have h2 : (3 * (n + 2 : ℝ) / v) * u = 3 * (n + 2 : ℝ) / (v / u) := by field_simp
    rw [h2] at h1
    have h3 : 3 * (n + 2 : ℝ) / (v / u) ≤ 3 * (n + 2 : ℝ) / (8 * (n + 2 : ℝ)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hratio
    have h4 : 3 * (n + 2 : ℝ) / (8 * (n + 2 : ℝ)) = 3 / 8 := by
      have hne : (n + 2 : ℝ) ≠ 0 := by positivity
      field_simp
    linarith
  have ht_le_nat : t ≤ 3 * 16 ^ k₀ * (n + 2) ^ (k₀ + 1) := by
    have hq_inv : (1 : ℝ) / q ≤ 2 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    have hv_inv : (1 : ℝ) / v ≤ (16 : ℝ) ^ k₀ * (n + 2 : ℝ) ^ k₀ := by
      have h1v : (1 : ℝ) / v = (1 / q) ^ w := by simp only [v, one_div, ← inv_pow]
      rw [h1v]
      have h2w : (1 / q) ^ w ≤ (2 : ℝ) ^ w := pow_le_pow_left₀ (by positivity) hq_inv w
      have h2c : (2 : ℝ) ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2 : ℝ) := by
        have hpos_c : 1 ≤ Nat.clog 2 (n + 2) :=
          (show 1 ≤ Nat.clog 2 2 by decide).trans (Nat.clog_mono_right 2 (by omega))
        have hlt : 2 ^ (Nat.clog 2 (n + 2) - 1) < n + 2 := by
          by_contra hge
          have hle : Nat.clog 2 (n + 2) ≤ Nat.clog 2 (n + 2) - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_not_lt hge)
          omega
        have hmul : 2 ^ Nat.clog 2 (n + 2) = 2 * 2 ^ (Nat.clog 2 (n + 2) - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel hpos_c]
        have hnat : 2 ^ Nat.clog 2 (n + 2) ≤ 2 * (n + 2) := by omega
        exact_mod_cast hnat
      have hw_eq : (2 : ℝ) ^ w = ((2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3)) ^ k₀ := by
        dsimp only [w]; rw [Nat.mul_comm, pow_mul]
      have hinner : (2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3) ≤ 16 * (n + 2 : ℝ) := by
        rw [pow_add]; norm_num; linarith
      calc (1 / q) ^ w ≤ (2 : ℝ) ^ w := h2w
        _ = ((2 : ℝ) ^ (Nat.clog 2 (n + 2) + 3)) ^ k₀ := hw_eq
        _ ≤ (16 * (n + 2 : ℝ)) ^ k₀ := pow_le_pow_left₀ (by positivity) hinner k₀
        _ = (16 : ℝ) ^ k₀ * (n + 2 : ℝ) ^ k₀ := mul_pow _ _ _
    have htr : (t : ℝ) ≤ (3 * 16 ^ k₀ * (n + 2) ^ (k₀ + 1) : ℕ) := by
      push_cast
      calc (t : ℝ) ≤ 3 * (n + 2 : ℝ) / v := ht_le_real
        _ = 3 * (n + 2 : ℝ) * (1 / v) := by ring
        _ ≤ 3 * (n + 2 : ℝ) * ((16 : ℝ) ^ k₀ * (n + 2 : ℝ) ^ k₀) := by gcongr
        _ = 3 * (16 : ℝ) ^ k₀ * ((n + 2 : ℝ) ^ k₀ * (n + 2 : ℝ)) := by ring
        _ = 3 * (16 : ℝ) ^ k₀ * (n + 2 : ℝ) ^ (k₀ + 1) := by rw [pow_succ]
    exact_mod_cast htr
  set s : ℕ := n + 2
  let Ω := Fin s → Fin t → Fin w → R
  let buildD (ω : Ω) : AltFormula n 5 :=
    AltFormula.gate fun i : Fin s =>
      AltFormula.gate fun j : Fin t =>
        AltFormula.merge fun k : Fin w => F (ω i j k)
  have hΩ_card : Fintype.card Ω = ((Fintype.card R ^ w) ^ t) ^ s := by
    simp only [Ω, Fintype.card_fun, Fintype.card_fin]
  have hΩ_card' : (Fintype.card Ω : ℝ) = (((Fintype.card R : ℝ) ^ w) ^ t) ^ s := by
    exact_mod_cast hΩ_card
  have herr_pt : ∀ x : BitString n,
      (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) <
        ((1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card Ω : ℝ) := by
    intro x
    let PB (σ : Fin w → R) : Bool := decide (∃ k : Fin w, AltFormula.eval .or (F (σ k)) x = true)
    let PA (τ : Fin t → Fin w → R) : Bool := decide (∀ j : Fin t, PB (τ j) = true)
    have hD_iff : ∀ ω : Ω,
        AltFormula.eval .or (buildD ω) x = true ↔ ∃ i : Fin s, PA (ω i) = true := by
      intro ω
      simp only [buildD, AltFormula.eval_gate_or, AltFormula.eval_gate_and,
        AltFormula.eval_merge_or, PA, PB, decide_eq_true_eq]
    have hPB_card : (#{σ : Fin w → R | PB σ = true} : ℝ) =
        (Fintype.card R : ℝ) ^ w - (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ^ w := by
      simpa only [PB,
        decide_eq_true_eq] using card_pi_any_gen (fun r => AltFormula.eval .or (F r) x) w
    have hPA_card : (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) =
        (#{σ : Fin w → R | PB σ = true} : ℝ) ^ t := by
      simpa only [PA, decide_eq_true_eq] using card_pi_all_gen PB t
    have hsum_R : (#{r : R | AltFormula.eval .or (F r) x = true} : ℝ) +
        (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) = (Fintype.card R : ℝ) := by
      have hnat : #{r : R | AltFormula.eval .or (F r) x = true} +
          #{r : R | AltFormula.eval .or (F r) x = false} = Fintype.card R := by
        have hdisj : Disjoint (univ.filter fun r : R => AltFormula.eval .or (F r) x = true)
            (univ.filter fun r : R => AltFormula.eval .or (F r) x = false) := by
          rw [Finset.disjoint_filter]; intro r _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
        rw [← Finset.card_union_of_disjoint hdisj]
        have : (univ.filter fun r : R => AltFormula.eval .or (F r) x = true) ∪
            (univ.filter fun r : R => AltFormula.eval .or (F r) x = false) = univ := by
          ext r; simp
        rw [this, Finset.card_univ]
      exact_mod_cast hnat
    cases hfx : f x with
    | true =>
      have herr_eq : (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ true} : ℝ) =
          (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) ^ s := by
        have hset : (univ.filter fun ω : Ω => AltFormula.eval .or (buildD ω) x ≠ true) =
            (univ.filter fun ω : Ω => ∀ i : Fin s, (!PA (ω i)) = true) := by
          ext ω; simp [hD_iff]
        have hneg_pa : (univ.filter fun τ : Fin t → Fin w → R => (!PA τ) = true) =
            (univ.filter fun τ : Fin t → Fin w → R => PA τ = false) := by ext τ; simp
        rw [hset, card_pi_all_gen (fun τ => !PA τ) s, hneg_pa]
      rw [herr_eq, hΩ_card']
      have hR_false : (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ≤
          p * (Fintype.card R : ℝ) := by
        have := hYes x hfx; linarith
      have hPB_ge : (1 - u) * (Fintype.card R : ℝ) ^ w ≤ (#{σ : Fin w → R | PB σ = true} : ℝ) := by
        rw [hPB_card]
        have hpow : (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ^ w ≤
            u * (Fintype.card R : ℝ) ^ w := by
          rw [show u * (Fintype.card R : ℝ) ^ w = (p * (Fintype.card R : ℝ)) ^ w by
            simp [u, mul_pow]]
          exact pow_le_pow_left₀ (by positivity) hR_false w
        linarith
      have hPA_ge : (1 - u) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t ≤
          (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) := by
        rw [hPA_card, ← mul_pow]
        exact pow_le_pow_left₀ (mul_nonneg (by linarith) (by positivity)) hPB_ge t
      have hbern : (1 / 2 : ℝ) ≤ (1 - u) ^ t := by
        have hbern_ind : ∀ m : ℕ, 1 - (m : ℝ) * u ≤ (1 - u) ^ m := by
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [pow_succ]; push_cast
            have h1 : (1 - (k : ℝ) * u) * (1 - u) ≤ (1 - u) ^ k * (1 - u) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
            have h2 : (0 : ℝ) ≤ (k : ℝ) * u ^ 2 := by positivity
            linarith
        linarith [hbern_ind t]
      have hsum_PA : (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) +
          (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) = ((Fintype.card R : ℝ) ^ w) ^ t := by
        have hnat : #{τ : Fin t → Fin w → R | PA τ = true} +
            #{τ : Fin t → Fin w → R | PA τ = false} = (Fintype.card R ^ w) ^ t := by
          have hdisj : Disjoint (univ.filter fun τ : Fin t → Fin w → R => PA τ = true)
              (univ.filter fun τ : Fin t → Fin w → R => PA τ = false) := by
            rw [Finset.disjoint_filter]; intro τ _ h1 h2; rw [h1] at h2; exact Bool.noConfusion h2
          rw [← Finset.card_union_of_disjoint hdisj]
          have : (univ.filter fun τ : Fin t → Fin w → R => PA τ = true) ∪
              (univ.filter fun τ : Fin t → Fin w → R => PA τ = false) = univ := by
            ext τ; simp
          rw [this, Finset.card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin]
        exact_mod_cast hnat
      have hPA_false_le : (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) ≤
          (1 / 2 : ℝ) * ((Fintype.card R : ℝ) ^ w) ^ t := by
        have : (1 / 2 : ℝ) * ((Fintype.card R : ℝ) ^ w) ^ t ≤
            (1 - u) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t :=
          mul_le_mul_of_nonneg_right hbern (by positivity)
        linarith
      have hpow_s : (#{τ : Fin t → Fin w → R | PA τ = false} : ℝ) ^ s ≤
          (1 / 2 : ℝ) ^ s * (((Fintype.card R : ℝ) ^ w) ^ t) ^ s := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hPA_false_le s
      have hlt_half : (1 / 2 : ℝ) ^ s < (1 / 2 : ℝ) ^ (n + 1) := by
        have hs_eq : (1 / 2 : ℝ) ^ s = (1 / 2 : ℝ) ^ (n + 1) * (1 / 2 : ℝ) :=
          pow_succ (1 / 2 : ℝ) (n + 1)
        have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
        linarith
      exact lt_of_le_of_lt hpow_s (mul_lt_mul_of_pos_right hlt_half (by positivity))
    | false =>
      have hunion : (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} : ℝ) ≤
          (s : ℝ) * (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) *
            (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) := by
        have hsub : (univ.filter fun ω : Ω => AltFormula.eval .or (buildD ω) x ≠ false) ⊆
            Finset.biUnion (univ : Finset (Fin s))
              (fun i => univ.filter fun ω : Ω => PA (ω i) = true) := by
          intro ω hω
          simp only [mem_filter, mem_univ, true_and, ne_eq, Bool.not_eq_false] at hω
          obtain ⟨i, hi⟩ := (hD_iff ω).1 hω
          exact mem_biUnion.2 ⟨i, mem_univ i, by simp [hi]⟩
        have hcard_i : ∀ i : Fin s,
            #{ω : Ω | PA (ω i) = true} =
              #{τ : Fin t → Fin w → R | PA τ = true} *
                ((Fintype.card R ^ w) ^ t) ^ (s - 1) := by
          intro i
          simp only [← Fintype.card_subtype]
          have hcard_eq : Fintype.card {ω : Ω // PA (ω i) = true} =
              Fintype.card ({τ : Fin t → Fin w → R // PA τ = true} ×
                ({j : Fin s // j ≠ i} → Fin t → Fin w → R)) := by
            refine Fintype.card_congr
              { toFun := fun ⟨ω, hω⟩ => (⟨ω i, hω⟩, fun ⟨j, _⟩ => ω j)
                invFun := fun ⟨⟨τ, hτ⟩, rest⟩ =>
                  ⟨fun j => if h : j = i then τ else rest ⟨j, h⟩, by simp [hτ]⟩
                left_inv := fun ⟨ω, _⟩ => Subtype.ext <| funext fun j => by
                  by_cases h : j = i <;> simp [h]
                right_inv := fun ⟨⟨τ, _⟩, rest⟩ =>
                  Prod.ext (Subtype.ext (by simp))
                    (funext fun ⟨j, hj⟩ => by simp [hj]) }
          rw [hcard_eq, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
          congr 2
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
        have hle_nat : #{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} ≤
            s * (#{τ : Fin t → Fin w → R | PA τ = true} *
              ((Fintype.card R ^ w) ^ t) ^ (s - 1)) := by
          calc #{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false}
              ≤ ∑ i : Fin s, #{ω : Ω | PA (ω i) = true} :=
                (Finset.card_le_card hsub).trans Finset.card_biUnion_le
            _ = s * (#{τ : Fin t → Fin w → R | PA τ = true} *
                  ((Fintype.card R ^ w) ^ t) ^ (s - 1)) := by simp [hcard_i]
        have hle_r : (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} : ℝ) ≤
            (s : ℝ) * ((#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) *
              (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1)) := by exact_mod_cast hle_nat
        linarith
      have hR_false : q * (Fintype.card R : ℝ) ≤
          (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) := by
        have := hNo x hfx; linarith
      have hPB_le : (#{σ : Fin w → R | PB σ = true} : ℝ) ≤
          (1 - v) * (Fintype.card R : ℝ) ^ w := by
        rw [hPB_card]
        have hpow : v * (Fintype.card R : ℝ) ^ w ≤
            (#{r : R | AltFormula.eval .or (F r) x = false} : ℝ) ^ w := by
          rw [show v * (Fintype.card R : ℝ) ^ w = (q * (Fintype.card R : ℝ)) ^ w by
            simp [v, mul_pow]]
          exact pow_le_pow_left₀ (by positivity) hR_false w
        linarith
      have hPA_le : (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) ≤
          (1 - v) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t := by
        rw [hPA_card, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) hPB_le t
      have h1v_exp : (1 - v) ^ t ≤ (1 / 4 : ℝ) ^ s := by
        have hstep1 : 1 - v ≤ Real.exp (-v) := by linarith [Real.add_one_le_exp (-v)]
        have hstep2 : (1 - v) ^ t ≤ Real.exp (-(v * (t : ℝ))) := by
          calc (1 - v) ^ t ≤ (Real.exp (-v)) ^ t := pow_le_pow_left₀ (by linarith) hstep1 t
            _ = Real.exp ((t : ℝ) * (-v)) := (Real.exp_nat_mul (-v) t).symm
            _ = Real.exp (-(v * (t : ℝ))) := by ring_nf
        have hstep3 : Real.exp (-(v * (t : ℝ))) ≤ Real.exp (-(2 * (s : ℝ))) :=
          Real.exp_le_exp.2 (by simp only [s]; push_cast; linarith)
        have hstep4 : Real.exp (-(2 * (s : ℝ))) ≤ (1 / 4 : ℝ) ^ s := by
          have he2 : (4 : ℝ) ≤ Real.exp 2 := by
            have h1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have h2 : (2 : ℝ) ^ 2 ≤ (Real.exp 1) ^ 2 := pow_le_pow_left₀ (by norm_num) h1 2
            rw [← Real.exp_nat_mul] at h2; norm_num at h2; exact h2
          have hinv : Real.exp (-2) ≤ 1 / 4 := by
            rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he2
          calc Real.exp (-(2 * (s : ℝ))) = Real.exp ((s : ℝ) * (-2)) := by ring_nf
            _ = (Real.exp (-2)) ^ s := Real.exp_nat_mul (-2) s
            _ ≤ (1 / 4 : ℝ) ^ s := pow_le_pow_left₀ (Real.exp_pos _).le hinv s
        exact hstep2.trans (hstep3.trans hstep4)
      have hs_bound : (s : ℝ) * (1 / 4 : ℝ) ^ s < (1 / 2 : ℝ) ^ (n + 1) := by
        have hs_le : (s : ℝ) ≤ (2 : ℝ) ^ (n + 1) := by
          have hpow_ge : ∀ m : ℕ, m + 2 ≤ 2 ^ (m + 1) := by
            intro m; induction m with
            | zero => decide
            | succ k ih => rw [pow_succ']; omega
          exact_mod_cast hpow_ge n
        calc (s : ℝ) * (1 / 4 : ℝ) ^ s
            ≤ (2 : ℝ) ^ (n + 1) * (1 / 4 : ℝ) ^ (n + 2) := by gcongr
          _ = (1 / 4 : ℝ) * ((2 : ℝ) * (1 / 4 : ℝ)) ^ (n + 1) := by rw [pow_succ, mul_pow]; ring
          _ = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ (n + 1) := by norm_num
          _ < (1 / 2 : ℝ) ^ (n + 1) := by
              have : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1) := by positivity
              linarith
      have hΩ_split : ((Fintype.card R : ℝ) ^ w) ^ t *
          (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) = (Fintype.card Ω : ℝ) := by
        rw [hΩ_card', ← pow_succ', show s - 1 + 1 = s by omega]
      calc (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ false} : ℝ)
          ≤ (s : ℝ) * (#{τ : Fin t → Fin w → R | PA τ = true} : ℝ) *
              (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) := hunion
        _ ≤ (s : ℝ) * ((1 - v) ^ t * ((Fintype.card R : ℝ) ^ w) ^ t) *
              (((Fintype.card R : ℝ) ^ w) ^ t) ^ (s - 1) := by gcongr
        _ = (s : ℝ) * (1 - v) ^ t * (Fintype.card Ω : ℝ) := by rw [← hΩ_split]; ring
        _ ≤ (s : ℝ) * (1 / 4 : ℝ) ^ s * (Fintype.card Ω : ℝ) := by gcongr
        _ < (1 / 2 : ℝ) ^ (n + 1) * (Fintype.card Ω : ℝ) := by gcongr
  have hsum_lt :
      (∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ)) <
        (Fintype.card Ω : ℝ) := by
    have hswap : (∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ)) =
        ∑ x : BitString n, (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) := by
      simp_rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_comm
    rw [hswap]
    have hlt_each : (∑ x : BitString n, (#{ω : Ω | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ)) <
        ∑ _x : BitString n, ((1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card Ω : ℝ) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun x _ => herr_pt x
    have hrhs : (∑ _x : BitString n, ((1 / 2 : ℝ) ^ (n + 1)) * (Fintype.card Ω : ℝ)) =
        (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast; rw [pow_succ]
      have h2 : (2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n = 1 := by rw [← mul_pow]; norm_num
      calc (2 : ℝ) ^ n * ((1 / 2 : ℝ) ^ n * (1 / 2 : ℝ) * (Fintype.card Ω : ℝ))
          = ((2 : ℝ) ^ n * (1 / 2 : ℝ) ^ n) * ((1 / 2 : ℝ) * (Fintype.card Ω : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (Fintype.card Ω : ℝ) := by rw [h2, one_mul]
    have hΩ_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
      have : Nonempty Ω := ⟨fun _ _ _ => Classical.arbitrary R⟩
      exact_mod_cast Fintype.card_pos (α := Ω)
    linarith
  have hex_good : ∃ ω : Ω, ∀ x : BitString n, AltFormula.eval .or (buildD ω) x = f x := by
    by_contra hall_bad; push Not at hall_bad
    have hge1 : ∀ ω : Ω, (1 : ℝ) ≤
        (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) := by
      intro ω; obtain ⟨x, hx⟩ := hall_bad ω
      exact_mod_cast Finset.card_pos.2 ⟨x, by simp [hx]⟩
    have hsum_ge : (Fintype.card Ω : ℝ) ≤
        ∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) := by
      calc (Fintype.card Ω : ℝ) = ∑ _ω : Ω, (1 : ℝ) := by simp
        _ ≤ ∑ ω : Ω, (#{x : BitString n | AltFormula.eval .or (buildD ω) x ≠ f x} : ℝ) :=
            Finset.sum_le_sum fun ω _ => hge1 ω
    linarith
  obtain ⟨ω, hω⟩ := hex_good
  obtain ⟨C, hC_comp, hC_depth, _, hC_size⟩ := AltFormula.exists_circuit .or (buildD ω)
  have hfun_eq : AltFormula.eval .or (buildD ω) = f := funext hω
  rw [hfun_eq] at hC_comp
  refine ⟨C, hC_comp, hC_depth, ?_⟩
  rw [hC_size]
  have hD_sz : AltFormula.size (buildD ω) ≤ 1 + s * (1 + t * (1 + w * S)) := by
    simp only [buildD, AltFormula.size_gate]
    refine Nat.add_le_add_left ?_ 1
    calc ∑ i : Fin s, (1 + ∑ j : Fin t, AltFormula.size (AltFormula.merge fun k => F (ω i j k)))
        ≤ ∑ _i : Fin s, (1 + t * (1 + w * S)) := by
          refine Finset.sum_le_sum fun i _ => Nat.add_le_add_left ?_ 1
          calc ∑ j : Fin t, AltFormula.size (AltFormula.merge fun k => F (ω i j k))
              ≤ ∑ _j : Fin t, (1 + w * S) := by
                refine Finset.sum_le_sum fun j _ =>
                  (AltFormula.size_merge_le _).trans (Nat.add_le_add_left ?_ 1)
                calc ∑ k : Fin w, AltFormula.size (F (ω i j k))
                    ≤ ∑ _k : Fin w, S := Finset.sum_le_sum fun k _ => hF_sz _
                  _ = w * S := by simp
            _ = t * (1 + w * S) := by simp
      _ = s * (1 + t * (1 + w * S)) := by simp
  calc AltFormula.size (buildD ω) + n
      ≤ 1 + s * (1 + t * (1 + w * S)) + n := Nat.add_le_add_right hD_sz n
    _ ≤ 1 + (n + 2) * (1 + (3 * 16 ^ k₀) * (n + 2) ^ (k₀ + 1) * (1 + w * S)) + n := by gcongr


end Papers.toc_v013a004
