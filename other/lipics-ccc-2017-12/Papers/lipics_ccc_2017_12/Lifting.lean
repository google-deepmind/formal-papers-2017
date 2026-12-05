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

public import Papers.lipics_ccc_2017_12.DecisionLists
public import Papers.lipics_ccc_2017_12.Defs
public import Papers.lipics_ccc_2017_12.FullSupport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Query-to-Communication Lifting for `DL` and `P^NP`

This module formalizes Section 3 (Theorem 6) and Section 1.1 / Section 1.3 (Theorem 2 and upper
bounds) of Göös, Kamath, Pitassi, and Watson (CCC 2017):

## Main results

* `Papers.«lipics-ccc-2017-12».dlccPartial_liftedFun_le`, `dlcc_liftedFun_le`:
  explicit upper bound `DL^cc(f ∘ IND_m^n) ≤ DL^dt(f) · ⌈log₂((2n + 1)m)⌉`.
* `Papers.«lipics-ccc-2017-12».pnpccPartial_liftedFun_le`, `pnpcc_liftedFun_le`,
  `pnpcc_liftedFun_upper`:
  explicit and asymptotic upper bounds `P^{NPcc}(f ∘ IND_m^n) ≤ P^{NPdt}(f) · O(log m + log n)`.
* `Papers.«lipics-ccc-2017-12».theorem6_lifting_dl_partial`, `theorem6_lifting_dl`:
  Theorem 6, `DL^cc(f ∘ IND_{n^4}^n) = DL^dt(f) · Θ(log n)` for all `n ≥ 2` (partial and total).
* `Papers.«lipics-ccc-2017-12».theorem2_lifting_pnp_partial`, `theorem2_lifting_pnp`:
  Theorem 2, `P^{NPcc}(f ∘ IND_{n^4}^n) ≥ Ω(√(P^{NPdt}(f) · log n))` for all `n ≥ 2`
  (partial and total).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open Cslib.Communication.Lifting

/-! ### Auxiliary counting, rule-pruning, and lifted-rectangle helpers -/

private def tupleToConjLifted {n k : ℕ} (g : Fin k → Option (Fin n × Bool)) : Conjunction n :=
  ⟨Finset.univ.biUnion fun i =>
    match g i with
    | none => ∅
    | some p => {⟨p.1, p.2⟩}⟩

private theorem card_conjunctions_le_lifted {n k : ℕ} (F : Finset (Conjunction n))
    (hF : ∀ C ∈ F, C.width ≤ k) : F.card ≤ (2 * n + 1) ^ k := by
  classical
  have hsub : F ⊆ Finset.univ.image (tupleToConjLifted (n := n) (k := k)) := by
    intro C hC
    rw [Finset.mem_image]
    let l : List (Literal n) := C.lits.toList
    have hlen : l.length ≤ k := by
      simpa [l, Conjunction.width_eq_card] using hF C hC
    let g : Fin k → Option (Fin n × Bool) := fun i =>
      (l[i.val]?).map fun lit => (lit.var, lit.val)
    refine ⟨g, Finset.mem_univ g, ?_⟩
    apply Conjunction.ext
    ext lit
    simp only [tupleToConjLifted, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      cases hget : l[i.val]? with
      | none => simp [g, hget] at hi
      | some lit' =>
        simp only [g, hget, Option.map_some, Finset.mem_singleton] at hi
        subst hi
        exact Finset.mem_toList.mp (List.mem_of_getElem? hget)
    · intro hmem
      have hlmem : lit ∈ l := Finset.mem_toList.mpr hmem
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hlmem
      refine ⟨⟨j, lt_of_lt_of_le hj hlen⟩, ?_⟩
      have hget? : l[j]? = some lit := by rw [List.getElem?_eq_getElem hj, hget]
      simp [g, hget?]
  calc
    F.card ≤ (Finset.univ.image (tupleToConjLifted (n := n) (k := k))).card :=
      Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k → Option (Fin n × Bool))).card := Finset.card_image_le
    _ = (2 * n + 1) ^ k := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      ring

private theorem pow_le_two_pow_mul_clog_lifted (m k : ℕ) :
    m ^ k ≤ 2 ^ (k * Nat.clog 2 m) := by
  calc
    m ^ k ≤ (2 ^ Nat.clog 2 m) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two m) k
    _ = 2 ^ (k * Nat.clog 2 m) := by rw [← pow_mul, mul_comm]

/-- A single lifted rectangle for a conjunction `C` and pointer tuple `a : Fin k → Fin m`
fixing Alice's pointers on the literals of `C` and Bob's corresponding bits. -/
private noncomputable def conjLiftedRect {n m k : ℕ} (C : Conjunction n)
    (a : Fin k → Fin m) : Rect (Fin n → Fin m) (Fin n → Fin m → Bool) :=
  let l := C.lits.toList
  { alice := {x | ∀ (j : ℕ) (hj : j < l.length) (hjk : j < k), x (l[j]'hj).var = a ⟨j, hjk⟩}
    bob := {y | ∀ (j : ℕ) (hj : j < l.length) (hjk : j < k),
      y (l[j]'hj).var (a ⟨j, hjk⟩) = (l[j]'hj).val} }

private theorem exists_conjLiftedRect_mem_iff {n m k : ℕ} (hm : 1 ≤ m) {C : Conjunction n}
    (hC : C.width ≤ k) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (∃ a : Fin k → Fin m, (conjLiftedRect C a).Mem x y) ↔
      C.eval (ind x y) = true := by
  set l := C.lits.toList
  have hlen : l.length ≤ k := by
    simpa [l, Conjunction.width_eq_card] using hC
  constructor
  · rintro ⟨a, ha⟩
    rw [Rect.mem_iff] at ha
    rw [Conjunction.eval_eq_true]
    intro lit hlit
    have hmem : lit ∈ l := Finset.mem_toList.mpr hlit
    obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hmem
    have hjk : j < k := lt_of_lt_of_le hj hlen
    have hx := ha.1 j hj hjk
    have hy := ha.2 j hj hjk
    rw [hget] at hx hy
    rw [ind_apply, hx, hy]
  · intro hCe
    rw [Conjunction.eval_eq_true] at hCe
    let a : Fin k → Fin m := fun r =>
      if hr : r.val < l.length then x (l[r.val]'hr).var else ⟨0, hm⟩
    refine ⟨a, ?_⟩
    rw [Rect.mem_iff]
    change (∀ (j : ℕ) (hj : j < l.length) (hjk : j < k), x (l[j]'hj).var = a ⟨j, hjk⟩) ∧
      (∀ (j : ℕ) (hj : j < l.length) (hjk : j < k),
        y (l[j]'hj).var (a ⟨j, hjk⟩) = (l[j]'hj).val)
    refine ⟨fun j hj hjk => ?_, fun j hj hjk => ?_⟩
    · simp [a, hj]
    · simp only [a, hj, ↓reduceDIte]
      have hlit : l[j]'hj ∈ C.lits := Finset.mem_toList.mp (List.getElem_mem hj)
      simpa [ind_apply] using hCe (l[j]'hj) hlit

/-- Deduplicate rules of a conjunction decision list by keeping only the first occurrence of each
conjunction. -/
private def dedupRules {n : ℕ} (seen : Finset (Conjunction n)) :
    List (Conjunction n × Bool) → List (Conjunction n × Bool)
  | [] => []
  | r :: rs =>
      if r.1 ∈ seen then dedupRules seen rs
      else r :: dedupRules (insert r.1 seen) rs

private theorem dedupRules_subset {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) :
    ∀ r ∈ dedupRules seen rs, r ∈ rs := by
  induction rs generalizing seen with
  | nil => intro r hr; simp [dedupRules] at hr
  | cons a tl ih =>
    intro r hr
    simp only [dedupRules] at hr
    split_ifs at hr with hmem
    · exact List.mem_cons_of_mem a (ih seen r hr)
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem a (ih (insert a.1 seen) r hr')

private theorem dedupRules_not_mem_seen {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) :
    ∀ r ∈ dedupRules seen rs, r.1 ∉ seen := by
  induction rs generalizing seen with
  | nil => intro r hr; simp [dedupRules] at hr
  | cons a tl ih =>
    intro r hr
    simp only [dedupRules] at hr
    split_ifs at hr with hmem
    · exact ih seen r hr
    · rcases List.mem_cons.mp hr with rfl | hr'
      · exact hmem
      · intro hcontr
        exact ih (insert a.1 seen) r hr' (Finset.mem_insert_of_mem hcontr)

private theorem dedupRules_nodup {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) :
    ((dedupRules seen rs).map Prod.fst).Nodup := by
  induction rs generalizing seen with
  | nil => simp [dedupRules]
  | cons a tl ih =>
    simp only [dedupRules]
    split_ifs with hmem
    · exact ih seen
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (insert a.1 seen)⟩
      intro hcontra
      obtain ⟨r, hr, hr1⟩ := List.mem_map.mp hcontra
      have := dedupRules_not_mem_seen (insert a.1 seen) tl r hr
      rw [hr1] at this
      exact this (Finset.mem_insert_self a.1 seen)

private theorem dedupRules_eval {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) (d : Bool) (x : Fin n → Bool)
    (hseen : ∀ C ∈ seen, C.eval x = false) :
    (ConjunctionDL.mk (dedupRules seen rs) d).eval x = (ConjunctionDL.mk rs d).eval x := by
  induction rs generalizing seen with
  | nil => simp [dedupRules]
  | cons a tl ih =>
    simp only [dedupRules]
    split_ifs with hmem
    · rw [ConjunctionDL.eval_cons, hseen a.1 hmem]
      simpa using ih seen hseen
    · rw [ConjunctionDL.eval_cons, ConjunctionDL.eval_cons]
      cases ha : a.1.eval x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        apply ih (insert a.1 seen)
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · exact ha
        · exact hseen C hC'
      · simp

/-- Truncate a rule list before the first empty conjunction, folding its label into the default. -/
private def truncAtEmpty {n : ℕ} :
    List (Conjunction n × Bool) → Bool → List (Conjunction n × Bool) × Bool
  | [], d => ([], d)
  | r :: rs, d =>
      if r.1.lits = ∅ then ([], r.2)
      else
        let p := truncAtEmpty rs d
        (r :: p.1, p.2)

private theorem truncAtEmpty_sublist {n : ℕ} (rs : List (Conjunction n × Bool)) (d : Bool) :
    List.Sublist (truncAtEmpty rs d).1 rs := by
  induction rs with
  | nil => simp [truncAtEmpty]
  | cons a tl ih =>
    simp only [truncAtEmpty]
    split_ifs
    · exact List.nil_sublist _
    · exact List.Sublist.cons_cons a ih

private theorem truncAtEmpty_ne_empty {n : ℕ} (rs : List (Conjunction n × Bool)) (d : Bool) :
    ∀ r ∈ (truncAtEmpty rs d).1, r.1 ≠ Conjunction.empty n := by
  induction rs with
  | nil => intro r hr; simp [truncAtEmpty] at hr
  | cons a tl ih =>
    intro r hr
    simp only [truncAtEmpty] at hr
    split_ifs at hr with hempty
    · simp at hr
    · rcases List.mem_cons.mp hr with rfl | hr'
      · intro h
        exact hempty (congrArg Conjunction.lits h)
      · exact ih r hr'

private theorem truncAtEmpty_eval {n : ℕ} (rs : List (Conjunction n × Bool)) (d : Bool)
    (x : Fin n → Bool) :
    (ConjunctionDL.mk (truncAtEmpty rs d).1 (truncAtEmpty rs d).2).eval x =
      (ConjunctionDL.mk rs d).eval x := by
  induction rs with
  | nil => simp [truncAtEmpty]
  | cons a tl ih =>
    simp only [truncAtEmpty]
    split_ifs with hempty
    · have ha : a.1.eval x = true := by simp [Conjunction.eval_eq_decide, hempty]
      rw [ConjunctionDL.eval_nil, ConjunctionDL.eval_cons, ha]
      simp
    · rw [ConjunctionDL.eval_cons, ConjunctionDL.eval_cons]
      cases a.1.eval x <;> simp [ih]

/-! ### Section 3 upper bounds for `DL^cc` and `P^{NPcc}` -/

/-- Section 3 upper bound (partial functions):
`DL^cc(f ∘ IND_m^n) ≤ DL^dt(f) · ⌈log₂((2n + 1) · m)⌉`. -/
theorem dlccPartial_liftedFun_le {n m : ℕ} (hm : 1 ≤ m) (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := m) f) ≤
      dldtPartial Dom f * Nat.clog 2 ((2 * n + 1) * m) := by
  classical
  set k := dldtPartial Dom f
  obtain ⟨L, hLw, hLe⟩ := hasConjunctionDLOn_dldtPartial Dom f
  by_cases hk0 : k = 0
  · rw [hk0, zero_mul]
    have hLw0 : L.HasWidth 0 := hk0 ▸ hLw
    apply dlccPartial_le_of_hasRectangleDLOn
    rw [hasRectangleDLOn_iff]
    let b : Bool := L.eval (fun _ => false)
    refine ⟨⟨fun _ => Rect.univ _ _, fun _ => b, fun x y => Rect.mem_univ x y⟩, fun x y hxy => ?_⟩
    rw [RectangleDL.eval_eq_label_firstIdx, liftedFun_apply, ← hLe (ind x y) hxy]
    exact ConjunctionDL.eval_const_of_hasWidth_zero L hLw0 (fun _ => false) (ind x y)
  · set c := k * Nat.clog 2 ((2 * n + 1) * m)
    let rs₁ := dedupRules ∅ L.rules
    let p := truncAtEmpty rs₁ L.default
    let rs := p.1
    let d := p.2
    have hsub₁ : ∀ r ∈ rs₁, r ∈ L.rules := dedupRules_subset ∅ L.rules
    have hsub₂ : List.Sublist rs rs₁ := truncAtEmpty_sublist rs₁ L.default
    have hrs_width : ∀ r ∈ rs, r.1.width ≤ k := fun r hr => hLw r (hsub₁ r (hsub₂.subset hr))
    have hrs_nodup : (rs.map Prod.fst).Nodup :=
      (dedupRules_nodup ∅ L.rules).sublist (hsub₂.map Prod.fst)
    have hrs_ne_empty : Conjunction.empty n ∉ rs.map Prod.fst := by
      intro hmem
      obtain ⟨r, hr, hr1⟩ := List.mem_map.mp hmem
      exact truncAtEmpty_ne_empty rs₁ L.default r hr hr1
    have hrs_eval : ∀ z : Fin n → Bool, (ConjunctionDL.mk rs d).eval z = L.eval z := by
      intro z
      calc (ConjunctionDL.mk rs d).eval z
          = (ConjunctionDL.mk rs₁ L.default).eval z := truncAtEmpty_eval rs₁ L.default z
        _ = L.eval z := dedupRules_eval ∅ L.rules L.default z (by simp)
    have hrs_len : rs.length + 1 ≤ (2 * n + 1) ^ k := by
      set S : Finset (Conjunction n) := insert (Conjunction.empty n) (rs.map Prod.fst).toFinset
      have hScard : S.card = rs.length + 1 := by
        rw [Finset.card_insert_of_notMem (by simpa using hrs_ne_empty),
          List.toFinset_card_of_nodup hrs_nodup, List.length_map]
      have hSwidth : ∀ C ∈ S, C.width ≤ k := by
        intro C hC
        rcases Finset.mem_insert.mp hC with rfl | hC'
        · simp [Conjunction.width_empty]
        · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hC')
          exact hrs_width r hr
      rw [← hScard]
      exact card_conjunctions_le_lifted S hSwidth
    have hmk_pos : 0 < m ^ k := pow_pos (by omega) k
    have hbound : rs.length * m ^ k < 2 ^ c := by
      have h1 : rs.length * m ^ k + 1 ≤ (rs.length + 1) * m ^ k := by
        rw [add_mul, one_mul]
        omega
      have h2 : (rs.length + 1) * m ^ k ≤ ((2 * n + 1) * m) ^ k := by
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ hrs_len
      have h3 : ((2 * n + 1) * m) ^ k ≤ 2 ^ c := pow_le_two_pow_mul_clog_lifted ((2 * n + 1) * m) k
      omega
    let e : (Fin k → Fin m) ≃ Fin (m ^ k) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
    let rects : Fin (2 ^ c) → Rect (Fin n → Fin m) (Fin n → Fin m → Bool) := fun i =>
      if hq : i.val / m ^ k < rs.length then
        conjLiftedRect (rs[i.val / m ^ k]'hq).1 (e.symm ⟨i.val % m ^ k, Nat.mod_lt _ hmk_pos⟩)
      else
        Rect.univ _ _
    let labels : Fin (2 ^ c) → Bool := fun i =>
      if hq : i.val / m ^ k < rs.length then (rs[i.val / m ^ k]'hq).2 else d
    have hlast : ∀ x y,
        (rects ⟨2 ^ c - 1, Nat.sub_lt (Nat.two_pow_pos c) Nat.one_pos⟩).Mem x y := by
      intro x y
      have hnot : ¬((2 ^ c - 1) / m ^ k < rs.length) := by
        intro hlt
        have h1 : 2 ^ c - 1 < rs.length * m ^ k := by
          have hdm : (2 ^ c - 1) / m ^ k * m ^ k + (2 ^ c - 1) % m ^ k = 2 ^ c - 1 := by
            rw [mul_comm]; exact Nat.div_add_mod (2 ^ c - 1) (m ^ k)
          have hmod := Nat.mod_lt (2 ^ c - 1) hmk_pos
          have hle : (2 ^ c - 1) / m ^ k + 1 ≤ rs.length := hlt
          have hmul : ((2 ^ c - 1) / m ^ k + 1) * m ^ k ≤ rs.length * m ^ k :=
            Nat.mul_le_mul_right _ hle
          rw [add_mul, one_mul] at hmul
          omega
        omega
      simp [rects, hnot]
    let RDL : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) c := ⟨rects, labels, hlast⟩
    apply dlccPartial_le_of_hasRectangleDLOn
    rw [hasRectangleDLOn_iff]
    refine ⟨RDL, fun x y hxy => ?_⟩
    rw [liftedFun_apply, ← hLe (ind x y) hxy, ← hrs_eval (ind x y)]
    by_cases hex : ∃ j : ℕ, ∃ hj : j < rs.length, (rs[j]'hj).1.eval (ind x y) = true
    · set j₀ := Nat.find hex
      have hj₀_spec : ∃ hj : j₀ < rs.length, (rs[j₀]'hj).1.eval (ind x y) = true :=
        Nat.find_spec hex
      obtain ⟨hj₀, heval₀⟩ := hj₀_spec
      have hj₀_min : ∀ j' < j₀, ∀ hj' : j' < rs.length, (rs[j']'hj').1.eval (ind x y) = false := by
        intro j' hj'lt hj'
        by_contra hne
        have htrue : (rs[j']'hj').1.eval (ind x y) = true := by
          cases h : (rs[j']'hj').1.eval (ind x y) <;> simp_all
        exact Nat.find_min hex hj'lt ⟨hj', htrue⟩
      have hDL_eq : (ConjunctionDL.mk rs d).eval (ind x y) = (rs[j₀]'hj₀).2 := by
        have hfind : rs.find? (fun r => r.1.eval (ind x y)) = some (rs[j₀]'hj₀) := by
          rw [List.find?_eq_some_iff_getElem]
          exact ⟨heval₀, j₀, hj₀, rfl, fun j' hj' => by simp [hj₀_min j' hj' (lt_trans hj' hj₀)]⟩
        exact ConjunctionDL.eval_of_find?_eq_some hfind
      obtain ⟨a, ha⟩ :=
        (exists_conjLiftedRect_mem_iff hm (hrs_width _ (List.getElem_mem hj₀)) x y).2
        heval₀
      set idxVal := j₀ * m ^ k + (e a).val
      have hidx_lt : idxVal < 2 ^ c := by
        have h1 : (j₀ + 1) * m ^ k ≤ rs.length * m ^ k := Nat.mul_le_mul_right _ hj₀
        have h2 : (e a).val < m ^ k := (e a).isLt
        have h3 : idxVal < (j₀ + 1) * m ^ k := by simp only [idxVal, add_mul, one_mul]; omega
        omega
      let idx : Fin (2 ^ c) := ⟨idxVal, hidx_lt⟩
      have hidx_div : idxVal / m ^ k = j₀ := by
        simp only [idxVal]
        rw [mul_comm j₀ (m ^ k), Nat.mul_add_div hmk_pos, Nat.div_eq_of_lt (e a).isLt, add_zero]
      have hidx_mod : idxVal % m ^ k = (e a).val := by
        simp only [idxVal]
        rw [mul_comm j₀ (m ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt (e a).isLt]
      have hmem_idx : (RDL.rect idx).Mem x y := by
        change (rects idx).Mem x y
        simp only [rects, idx, hidx_div, hj₀, ↓reduceDIte]
        have hfin : (⟨idxVal % m ^ k, Nat.mod_lt _ hmk_pos⟩ : Fin (m ^ k)) = e a :=
          Fin.ext hidx_mod
        simpa [hfin] using ha
      have hfirst_le : RDL.firstIdx x y ≤ idx := RDL.firstIdx_le_of_mem hmem_idx
      set fIdx := RDL.firstIdx x y
      have hdiv_le : fIdx.val / m ^ k ≤ j₀ := by
        calc fIdx.val / m ^ k ≤ idxVal / m ^ k := Nat.div_le_div_right hfirst_le
          _ = j₀ := hidx_div
      have hdiv_lt : fIdx.val / m ^ k < rs.length := lt_of_le_of_lt hdiv_le hj₀
      have hdiv_eq : fIdx.val / m ^ k = j₀ := by
        apply le_antisymm hdiv_le
        by_contra hlt
        push Not at hlt
        have hfmem := RDL.mem_firstIdx x y
        change (rects fIdx).Mem x y at hfmem
        simp only [rects, hdiv_lt, ↓reduceDIte] at hfmem
        have htrue := (exists_conjLiftedRect_mem_iff hm
          (hrs_width _ (List.getElem_mem hdiv_lt)) x y).1 ⟨_, hfmem⟩
        have hfalse := hj₀_min (fIdx.val / m ^ k) hlt hdiv_lt
        rw [htrue] at hfalse
        exact absurd hfalse (by decide)
      rw [RectangleDL.eval_eq_label_firstIdx, hDL_eq]
      change labels fIdx = (rs[j₀]'hj₀).2
      simp [labels, hdiv_eq, hj₀]
    · push Not at hex
      have hall_false : ∀ j (hj : j < rs.length), (rs[j]'hj).1.eval (ind x y) = false := by
        intro j hj
        exact Bool.eq_false_iff.mpr (hex j hj)
      have hDL_eq : (ConjunctionDL.mk rs d).eval (ind x y) = d := by
        have hfind : rs.find? (fun r => r.1.eval (ind x y)) = none := by
          rw [List.find?_eq_none]
          intro r hr
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hr
          simp [hall_false j hj]
        exact ConjunctionDL.eval_of_find?_eq_none hfind
      set fIdx := RDL.firstIdx x y
      have hnot_lt : ¬(fIdx.val / m ^ k < rs.length) := by
        intro hlt
        have hfmem := RDL.mem_firstIdx x y
        change (rects fIdx).Mem x y at hfmem
        simp only [rects, hlt, ↓reduceDIte] at hfmem
        have htrue := (exists_conjLiftedRect_mem_iff hm
          (hrs_width _ (List.getElem_mem hlt)) x y).1 ⟨_, hfmem⟩
        have hfalse := hall_false (fIdx.val / m ^ k) hlt
        rw [htrue] at hfalse
        exact absurd hfalse (by decide)
      rw [RectangleDL.eval_eq_label_firstIdx, hDL_eq]
      change labels fIdx = d
      simp [labels, hnot_lt]

/-- Section 3 upper bound (total functions):
`DL^cc(f ∘ IND_m^n) ≤ DL^dt(f) · ⌈log₂((2n + 1) · m)⌉`. -/
theorem dlcc_liftedFun_le {n m : ℕ} (hm : 1 ≤ m) (f : (Fin n → Bool) → Bool) :
    dlcc (liftedFun (m := m) f) ≤ dldt f * Nat.clog 2 ((2 * n + 1) * m) := by
  rw [dlcc_eq_dlccPartial, dldt_eq_dldtPartial]
  simpa using dlccPartial_liftedFun_le hm Set.univ f

/-- Simulate a width-`k` DNF query on `IND_m^n(x, y)` using `2 ^ (k · ⌈log₂((2n + 1)m)⌉)`
rectangles. -/
private noncomputable def simulateDNFQueryLifted {n m k : ℕ} (hm : 1 ≤ m) (D : DNF n) :
    RectUnion (Fin n → Fin m) (Fin n → Fin m → Bool) (k * Nat.clog 2 ((2 * n + 1) * m)) := by
  classical
  let cList : List (Conjunction n) := D.terms.toFinset.toList
  have hmk_pos : 0 < m ^ k := pow_pos (by omega) k
  let e : (Fin k → Fin m) ≃ Fin (m ^ k) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  exact ⟨fun i =>
    if hq : i.val / m ^ k < cList.length then
      conjLiftedRect (cList[i.val / m ^ k]'hq) (e.symm ⟨i.val % m ^ k, Nat.mod_lt _ hmk_pos⟩)
    else ⟨∅, ∅⟩⟩

private theorem simulateDNFQueryLifted_mem_iff {n m k : ℕ} (hm : 1 ≤ m) (D : DNF n)
    (hD : D.HasWidth k) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (simulateDNFQueryLifted (m := m) (k := k) hm D).Mem x y ↔ D.eval (ind x y) = true := by
  classical
  set cList : List (Conjunction n) := D.terms.toFinset.toList
  have hmk_pos : 0 < m ^ k := pow_pos (by omega) k
  let e : (Fin k → Fin m) ≃ Fin (m ^ k) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_fin])
  have hlen : cList.length ≤ (2 * n + 1) ^ k := by
    rw [show cList.length = D.terms.toFinset.card from Finset.length_toList _]
    exact card_conjunctions_le_lifted D.terms.toFinset (fun C hC => hD C (List.mem_toFinset.mp hC))
  rw [RectUnion.mem_iff, DNF.eval_eq_true_iff]
  constructor
  · rintro ⟨i, hi⟩
    change (if hq : i.val / m ^ k < cList.length then
      conjLiftedRect (cList[i.val / m ^ k]'hq) (e.symm ⟨i.val % m ^ k, Nat.mod_lt _ hmk_pos⟩)
      else ⟨∅, ∅⟩).Mem x y at hi
    split_ifs at hi with hq
    · have hCmem : cList[i.val / m ^ k]'hq ∈ D.terms :=
        List.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem hq))
      have hCe := (exists_conjLiftedRect_mem_iff hm (hD _ hCmem) x y).1 ⟨_, hi⟩
      exact ⟨cList[i.val / m ^ k]'hq, hCmem, hCe⟩
    · rw [Rect.mem_iff] at hi
      exact False.elim hi.1
  · rintro ⟨C, hC, hCe⟩
    have hClist : C ∈ cList := Finset.mem_toList.mpr (List.mem_toFinset.mpr hC)
    obtain ⟨q, hq, hget⟩ := List.mem_iff_getElem.mp hClist
    obtain ⟨a, ha⟩ := (exists_conjLiftedRect_mem_iff hm (hD C hC) x y).2 hCe
    set idxVal := q * m ^ k + (e a).val
    have hidx_lt : idxVal < 2 ^ (k * Nat.clog 2 ((2 * n + 1) * m)) := by
      have h1 : idxVal < (q + 1) * m ^ k := by
        have := (e a).isLt
        simp only [idxVal, add_mul, one_mul]; omega
      have h2 : (q + 1) * m ^ k ≤ (2 * n + 1) ^ k * m ^ k :=
        Nat.mul_le_mul_right _ (le_trans hq hlen)
      have h3 : (2 * n + 1) ^ k * m ^ k ≤ 2 ^ (k * Nat.clog 2 ((2 * n + 1) * m)) := by
        rw [← mul_pow]
        exact pow_le_two_pow_mul_clog_lifted ((2 * n + 1) * m) k
      omega
    refine ⟨⟨idxVal, hidx_lt⟩, ?_⟩
    change (if hq' : idxVal / m ^ k < cList.length then
      conjLiftedRect (cList[idxVal / m ^ k]'hq') (e.symm ⟨idxVal % m ^ k, Nat.mod_lt _ hmk_pos⟩)
      else ⟨∅, ∅⟩).Mem x y
    have hdiv : idxVal / m ^ k = q := by
      simp only [idxVal]
      rw [mul_comm q (m ^ k), Nat.mul_add_div hmk_pos, Nat.div_eq_of_lt (e a).isLt, add_zero]
    have hmod : idxVal % m ^ k = (e a).val := by
      simp only [idxVal]
      rw [mul_comm q (m ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt (e a).isLt]
    have hq' : idxVal / m ^ k < cList.length := hdiv ▸ hq
    rw [dite_eq_left_of_eq_true (eq_true hq')]
    have hfin : (⟨idxVal % m ^ k, Nat.mod_lt _ hmk_pos⟩ : Fin (m ^ k)) = e a := Fin.ext hmod
    have hCeq : cList[idxVal / m ^ k]'hq' = C := by simp [hdiv, hget]
    simpa [hfin, hCeq] using ha

private noncomputable def simulatePNPDTreeLifted {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    PNPDTree n → PNPProtocol (Fin n → Fin m) (Fin n → Fin m → Bool)
  | .leaf b => PNPProtocol.leaf b
  | .node k D _ t₀ t₁ =>
      if hk : 1 ≤ k then
        have hclog : 1 ≤ Nat.clog 2 ((2 * n + 1) * m) := by
          by_contra h
          have hc0 : Nat.clog 2 ((2 * n + 1) * m) = 0 := by omega
          have hle := Nat.le_pow_clog Nat.one_lt_two ((2 * n + 1) * m)
          rw [hc0] at hle
          have hge : 3 ≤ (2 * n + 1) * m := by nlinarith
          omega
        PNPProtocol.node (k * Nat.clog 2 ((2 * n + 1) * m)) (Nat.mul_pos hk hclog)
          (simulateDNFQueryLifted (m := m) (k := k) hm D)
          (simulatePNPDTreeLifted hm hn t₀) (simulatePNPDTreeLifted hm hn t₁)
      else
        if D.terms.isEmpty then simulatePNPDTreeLifted hm hn t₀
        else simulatePNPDTreeLifted hm hn t₁

private theorem simulatePNPDTreeLifted_eval {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : PNPDTree n) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (simulatePNPDTreeLifted hm hn T).eval x y = T.eval (ind x y) := by
  induction T with
  | leaf b => simp [simulatePNPDTreeLifted]
  | node k D hD t₀ t₁ ih₀ ih₁ =>
    classical
    unfold simulatePNPDTreeLifted
    by_cases hk : 1 ≤ k
    · rw [dite_eq_left_of_eq_true (eq_true hk), PNPProtocol.eval_node, PNPDTree.eval_node]
      have hiff := simulateDNFQueryLifted_mem_iff hm D hD x y
      by_cases hmem : (simulateDNFQueryLifted (m := m) (k := k) hm D).Mem x y
      · simp [hmem, hiff.1 hmem, ih₁]
      · have hfalse : D.eval (ind x y) = false := Bool.eq_false_iff.mpr (mt hiff.2 hmem)
        simp [hmem, hfalse, ih₀]
    · rw [dite_eq_right_of_eq_false (eq_false hk), PNPDTree.eval_node]
      have hk0 : k = 0 := by omega
      cases hterms : D.terms with
      | nil =>
        have hDf : D.eval (ind x y) = false := by simp [DNF.eval_eq_any, hterms]
        simp [hDf, ih₀]
      | cons C cs =>
        have hCw : C.width = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ hD C (by simp [hterms]))
        have hCempty : C.lits = ∅ := Finset.card_eq_zero.mp (Conjunction.width_eq_card C ▸ hCw)
        have hDt : D.eval (ind x y) = true := by
          rw [DNF.eval_eq_true_iff]
          exact ⟨C, by simp [hterms], by simp [Conjunction.eval_eq_decide, hCempty]⟩
        simp [hDt, ih₁]

private theorem simulatePNPDTreeLifted_costOn {n m : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (T : PNPDTree n) (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    (simulatePNPDTreeLifted hm hn T).costOn x y ≤
      T.costOn (ind x y) * Nat.clog 2 ((2 * n + 1) * m) := by
  induction T with
  | leaf b => simp [simulatePNPDTreeLifted]
  | node k D hD t₀ t₁ ih₀ ih₁ =>
    classical
    unfold simulatePNPDTreeLifted
    by_cases hk : 1 ≤ k
    · rw [dite_eq_left_of_eq_true (eq_true hk), PNPProtocol.costOn_node, PNPDTree.costOn_node]
      have hiff := simulateDNFQueryLifted_mem_iff hm D hD x y
      by_cases hmem : (simulateDNFQueryLifted (m := m) (k := k) hm D).Mem x y
      · simp only [hmem, ↓reduceIte, hiff.1 hmem]
        calc k * Nat.clog 2 ((2 * n + 1) * m) + (simulatePNPDTreeLifted hm hn t₁).costOn x y
            ≤ k * Nat.clog 2 ((2 * n + 1) * m) +
                t₁.costOn (ind x y) * Nat.clog 2 ((2 * n + 1) * m) :=
              Nat.add_le_add_left ih₁ _
          _ = (k + t₁.costOn (ind x y)) * Nat.clog 2 ((2 * n + 1) * m) := (Nat.add_mul _ _ _).symm
      · have hfalse : D.eval (ind x y) = false := Bool.eq_false_iff.mpr (mt hiff.2 hmem)
        simp only [hmem, ↓reduceIte, hfalse, Bool.false_eq_true]
        calc k * Nat.clog 2 ((2 * n + 1) * m) + (simulatePNPDTreeLifted hm hn t₀).costOn x y
            ≤ k * Nat.clog 2 ((2 * n + 1) * m) +
                t₀.costOn (ind x y) * Nat.clog 2 ((2 * n + 1) * m) :=
              Nat.add_le_add_left ih₀ _
          _ = (k + t₀.costOn (ind x y)) * Nat.clog 2 ((2 * n + 1) * m) := (Nat.add_mul _ _ _).symm
    · rw [dite_eq_right_of_eq_false (eq_false hk), PNPDTree.costOn_node]
      have hk0 : k = 0 := by omega
      cases hterms : D.terms with
      | nil =>
        have hDf : D.eval (ind x y) = false := by simp [DNF.eval_eq_any, hterms]
        simpa [hk0, hDf] using ih₀
      | cons C cs =>
        have hCw : C.width = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ hD C (by simp [hterms]))
        have hCempty : C.lits = ∅ := Finset.card_eq_zero.mp (Conjunction.width_eq_card C ▸ hCw)
        have hDt : D.eval (ind x y) = true := by
          rw [DNF.eval_eq_true_iff]
          exact ⟨C, by simp [hterms], by simp [Conjunction.eval_eq_decide, hCempty]⟩
        simpa [hk0, hDt] using ih₁

/-- Direct simulation upper bound for `P^{NPcc}` on partial functions:
`P^{NPcc}(f ∘ IND_m^n) ≤ P^{NPdt}(f) · ⌈log₂((2n + 1) · m)⌉`. -/
theorem pnpccPartial_liftedFun_le {n m : ℕ} (hm : 1 ≤ m) (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    pnpccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := m) f) ≤
      pnpdtPartial Dom f * Nat.clog 2 ((2 * n + 1) * m) := by
  by_cases hn : 1 ≤ n
  · obtain ⟨T, hTe, hTc⟩ := hasPNPDTreeOn_pnpdtPartial Dom f
    apply pnpccPartial_le_of_hasPNPProtocolOn
    refine ⟨simulatePNPDTreeLifted hm hn T, fun x y hxy => ?_, ?_⟩
    · rw [simulatePNPDTreeLifted_eval hm hn T x y, liftedFun_apply]
      exact hTe (ind x y) hxy
    · rw [PNPProtocol.cost_le_iff]
      intro x y
      calc (simulatePNPDTreeLifted hm hn T).costOn x y
          ≤ T.costOn (ind x y) * Nat.clog 2 ((2 * n + 1) * m) :=
            simulatePNPDTreeLifted_costOn hm hn T x y
        _ ≤ T.cost * Nat.clog 2 ((2 * n + 1) * m) :=
            Nat.mul_le_mul_right _ (T.costOn_le_cost _)
        _ ≤ pnpdtPartial Dom f * Nat.clog 2 ((2 * n + 1) * m) :=
            Nat.mul_le_mul_right _ hTc
  · have hn0 : n = 0 := by omega
    subst hn0
    apply pnpccPartial_le_of_hasPNPProtocolOn
    refine ⟨PNPProtocol.leaf (f Fin.elim0), fun x y _ => ?_, ?_⟩
    · simp only [PNPProtocol.eval_leaf, liftedFun_apply]
      congr 1; funext i; exact Fin.elim0 i
    · rw [PNPProtocol.cost_le_iff]; intro x y; simp

/-- Direct simulation upper bound for `P^{NPcc}` on total functions (Section 1.1):
`P^{NPcc}(f ∘ IND_m^n) ≤ P^{NPdt}(f) · ⌈log₂((2n + 1) · m)⌉`. -/
theorem pnpcc_liftedFun_le {n m : ℕ} (hm : 1 ≤ m) (f : (Fin n → Bool) → Bool) :
    pnpcc (liftedFun (m := m) f) ≤ pnpdt f * Nat.clog 2 ((2 * n + 1) * m) := by
  rw [pnpcc_eq_pnpccPartial, pnpdt_eq_pnpdtPartial]
  simpa using pnpccPartial_liftedFun_le hm Set.univ f

private theorem clog_lifted_le_eight_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 ((2 * n + 1) * n ^ 4) : ℝ) ≤ 8 * Real.logb 2 (n : ℝ) := by
  have hle : (2 * n + 1) * n ^ 4 ≤ n ^ 7 := by
    have h4 : 4 ≤ n * n := by nlinarith
    have h3 : 2 * n + 1 ≤ n ^ 3 := by
      calc 2 * n + 1 ≤ 4 * n := by omega
        _ ≤ (n * n) * n := Nat.mul_le_mul_right n h4
        _ = n ^ 3 := by ring
    calc (2 * n + 1) * n ^ 4 ≤ n ^ 3 * n ^ 4 := Nat.mul_le_mul_right _ h3
      _ = n ^ 7 := by ring
  have hm2 : 2 ≤ (2 * n + 1) * n ^ 4 := by
    have h1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    nlinarith
  simpa [show (7 : ℝ) + 1 = 8 by norm_num] using clog_le_mul_logb_of_le_pow hn hm2 hle

/-- Asymptotic upper bound for `P^{NPcc}` under `IND_{n^4}^n` (Section 1.1):
`P^{NPcc}(f ∘ IND_{n^4}^n) ≤ C · P^{NPdt}(f) · log₂ n` for all `n ≥ 2`. -/
theorem pnpcc_liftedFun_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
      (pnpcc (liftedFun (m := n ^ 4) f) : ℝ) ≤ C * (pnpdt f : ℝ) * Real.logb 2 n := by
  refine ⟨8, by norm_num, fun n hn f => ?_⟩
  have hm1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
  have hnat : (pnpcc (liftedFun (m := n ^ 4) f) : ℝ) ≤
      (pnpdt f : ℝ) * (Nat.clog 2 ((2 * n + 1) * n ^ 4) : ℝ) := by
    exact_mod_cast pnpcc_liftedFun_le hm1 f
  calc (pnpcc (liftedFun (m := n ^ 4) f) : ℝ)
      ≤ (pnpdt f : ℝ) * (Nat.clog 2 ((2 * n + 1) * n ^ 4) : ℝ) := hnat
    _ ≤ (pnpdt f : ℝ) * (8 * Real.logb 2 n) :=
        mul_le_mul_of_nonneg_left (clog_lifted_le_eight_logb hn) (Nat.cast_nonneg _)
    _ = 8 * (pnpdt f : ℝ) * Real.logb 2 n := by ring

/-! ### Section 3.3: Round-by-round elimination (`(‡)`) and lower bound -/

/-- Surjectivity of `IND_m^n` implies `DL^dt(f) = 0 ↔ DL^cc(f ∘ IND_m^n) = 0` for `m ≥ 1`. -/
private theorem dldtPartial_eq_zero_of_dlccPartial_eq_zero {n m : ℕ} (hm : 1 ≤ m)
    (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool)
    (h0 : dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := m) f) = 0) :
    dldtPartial Dom f = 0 := by
  have hhas := hasRectangleDLOn_dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := m) f)
  rw [h0, hasRectangleDLOn_iff] at hhas
  obtain ⟨L, hLe⟩ := hhas
  set b : Bool := L.label ⟨0, by norm_num⟩
  apply Nat.eq_zero_of_le_zero
  apply dldtPartial_le_of_hasConjunctionDLOn
  refine ⟨⟨[], b⟩, fun r hr => by simp at hr, fun z hz => ?_⟩
  let x : Fin n → Fin m := fun _ => ⟨0, hm⟩
  let y : Fin n → Fin m → Bool := fun i _ => z i
  have hxy : ind x y = z := funext fun i => by simp [ind_apply, x, y]
  have hev := hLe x y (by simpa [hxy] using hz)
  rw [RectangleDL.eval_eq_label_firstIdx, liftedFun_apply, hxy] at hev
  have hfi : L.firstIdx x y = ⟨0, by norm_num⟩ :=
    Fin.ext (by have := (L.firstIdx x y).isLt; omega)
  rw [hfi] at hev
  rw [ConjunctionDL.eval_nil]
  exact hev

/-- Numerical bound for `n ≥ 2 ^ 90`: `3 n log₂ (n^4) + |I| ≤ (n^4)^0.3` for any `I ⊆ Fin n`. -/
private theorem deficiency_budget_le_rpow {n m : ℕ} (hn : 2 ^ 90 ≤ n) (hm : m = n ^ 4)
    (I : Finset (Fin n)) :
    3 * (n : ℝ) * Real.logb 2 (m : ℝ) + (I.card : ℝ) ≤ (m : ℝ) ^ (0.3 : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : 1 ≤ n := le_trans (by norm_num) hn
    positivity
  have hn_ge2 : (2 : ℝ) ≤ (n : ℝ) := by
    have : 2 ≤ n := le_trans (by norm_num) hn
    exact_mod_cast this
  have hlog_ge1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hn_pos, Real.rpow_one]
    exact hn_ge2
  have hlogm : Real.logb 2 (m : ℝ) = 4 * Real.logb 2 (n : ℝ) := by
    rw [hm, Nat.cast_pow, Real.logb_pow]; norm_num
  have hI_le : (I.card : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast (show I.card ≤ n by simpa using Finset.card_le_univ I)
  have hlog_n_le : Real.logb 2 (n : ℝ) ≤ 20 * (n : ℝ) ^ (0.1 : ℝ) := by
    have hpos01 : (0 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := Real.rpow_nonneg hn_pos.le _
    have hlog_rpow : Real.log ((n : ℝ) ^ (0.1 : ℝ)) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
      have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (0.1 : ℝ))
      linarith
    rw [Real.log_rpow hn_pos] at hlog_rpow
    have hlog2 : (1 / 2 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  have hn01_ge : (512 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := by
    have hn_r : ((2 : ℝ) ^ (90 : ℝ)) ≤ (n : ℝ) := by
      rw [show (90 : ℝ) = ((90 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      exact_mod_cast hn
    calc (512 : ℝ) = ((2 : ℝ) ^ (90 : ℝ)) ^ (0.1 : ℝ) := by
          rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
      _ ≤ (n : ℝ) ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) hn_r (by norm_num)
  have hm03_eq : (m : ℝ) ^ (0.3 : ℝ) = (n : ℝ) * ((n : ℝ) ^ (0.1 : ℝ) * (n : ℝ) ^ (0.1 : ℝ)) := by
    have hm_r : (m : ℝ) = (n : ℝ) ^ (4 : ℝ) := by
      rw [hm, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Nat.cast_pow]
    calc (m : ℝ) ^ (0.3 : ℝ) = (n : ℝ) ^ ((4 : ℝ) * 0.3) := by
          rw [hm_r, ← Real.rpow_mul hn_pos.le]
      _ = (n : ℝ) ^ ((1 : ℝ) + ((0.1 : ℝ) + 0.1)) := by norm_num
      _ = (n : ℝ) * ((n : ℝ) ^ (0.1 : ℝ) * (n : ℝ) ^ (0.1 : ℝ)) := by
          rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos, Real.rpow_one]
  rw [hlogm, hm03_eq]
  have h13 : 13 * Real.logb 2 (n : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) * (n : ℝ) ^ (0.1 : ℝ) := by
    have hpos01 : (0 : ℝ) ≤ (n : ℝ) ^ (0.1 : ℝ) := Real.rpow_nonneg hn_pos.le _
    calc 13 * Real.logb 2 (n : ℝ) ≤ 13 * (20 * (n : ℝ) ^ (0.1 : ℝ)) := by linarith
      _ = 260 * (n : ℝ) ^ (0.1 : ℝ) := by ring
      _ ≤ 512 * (n : ℝ) ^ (0.1 : ℝ) := by linarith
      _ ≤ (n : ℝ) ^ (0.1 : ℝ) * (n : ℝ) ^ (0.1 : ℝ) := mul_le_mul_of_nonneg_right hn01_ge hpos01
  nlinarith

/-- Helper: `IsDense` is anti-monotone in the density threshold `τ`. -/
private theorem isDense_of_le_threshold {n m : ℕ} {τ₁ τ₂ : ℝ} {F : Finset (Fin n)}
    {X : Finset (Fin n → Fin m)} (hτ₁ : 0 ≤ τ₁) (hle : τ₁ ≤ τ₂) (hX : IsDense τ₂ F X) :
    IsDense τ₁ F X := by
  intro I hIF hIne x₀
  calc ((X.filter fun x => ∀ i ∈ I, x i = x₀ i).card : ℝ) * τ₁ ^ I.card
      ≤ ((X.filter fun x => ∀ i ∈ I, x i = x₀ i).card : ℝ) * τ₂ ^ I.card :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hτ₁ hle I.card) (Nat.cast_nonneg _)
    _ ≤ (X.card : ℝ) := hX I hIF hIne x₀

/-- Slice `Y_x = {y ∈ Y | (x, y) ∈ R_i ∧ IND(x, y) ∈ Z}` in round `i` of `(‡)`. -/
private noncomputable def roundSlice {n m k : ℕ}
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) (Y : Finset (Fin n → Fin m → Bool))
    (i : Fin (2 ^ k)) (x : Fin n → Fin m) : Finset (Fin n → Fin m → Bool) := by
  classical exact Y.filter fun y => (L.rect i).Mem x y ∧ ind x y ∈ Z

/-- Weighty rows `A = {x ∈ X | |Y_x| ≥ 2^(mn - 3 n log₂ m)}` in round `i` of `(‡)`. -/
private noncomputable def roundWeighty {n m k : ℕ}
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) (X : Finset (Fin n → Fin m))
    (Y : Finset (Fin n → Fin m → Bool)) (i : Fin (2 ^ k)) : Finset (Fin n → Fin m) := by
  classical
  exact X.filter fun x =>
    (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) ≤
      ((roundSlice L Z Y i x).card : ℝ)

/-- State `(X_t, Y_t)` of the round-by-round elimination `(‡)` after `t` unsuccessful rounds. -/
private noncomputable def elimState {n m k : ℕ}
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) :
    ℕ → Finset (Fin n → Fin m) × Finset (Fin n → Fin m → Bool)
  | 0 => (Finset.univ, Finset.univ)
  | t + 1 =>
      let st := elimState L Z t
      if ht : t < 2 ^ k then
        let i : Fin (2 ^ k) := ⟨t, ht⟩
        let A := roundWeighty L Z st.1 st.2 i
        let X' := st.1 \ A
        let Y' := st.2 \ X'.biUnion (fun x => roundSlice L Z st.2 i x)
        (X', Y')
      else st

private theorem elimState_subset {n m k : ℕ}
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) (t : ℕ) :
    (elimState L Z (t + 1)).1 ⊆ (elimState L Z t).1 ∧
    (elimState L Z (t + 1)).2 ⊆ (elimState L Z t).2 := by
  simp only [elimState]
  split_ifs
  · exact ⟨Finset.sdiff_subset, Finset.sdiff_subset⟩
  · exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩

/-- Loop invariant of `(‡)`: after `t` rounds, every `j < t` is disjoint from
`(X_t × Y_t) ∩ IND⁻¹(Z)`. -/
private theorem elimState_invariant {n m k : ℕ}
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) (t : ℕ) :
    ∀ j : Fin (2 ^ k), j.val < t →
      ∀ x ∈ (elimState L Z t).1, ∀ y ∈ (elimState L Z t).2,
        ind x y ∈ Z → ¬(L.rect j).Mem x y := by
  induction t with
  | zero => intro j hj; omega
  | succ t ih =>
    intro j hj x hx y hy hz hmem
    by_cases hjt : j.val < t
    · have hsub := elimState_subset L Z t
      exact ih j hjt x (hsub.1 hx) y (hsub.2 hy) hz hmem
    · have hj_eq : j.val = t := by omega
      have ht : t < 2 ^ k := hj_eq ▸ j.isLt
      have hj_fin : j = ⟨t, ht⟩ := Fin.ext hj_eq
      subst hj_fin
      simp only [elimState, ht, ↓reduceDIte] at hx hy
      have hy_orig : y ∈ (elimState L Z t).2 := Finset.sdiff_subset hy
      have hslice : y ∈ roundSlice L Z (elimState L Z t).2 ⟨t, ht⟩ x := by
        classical
        exact Finset.mem_filter.mpr ⟨hy_orig, hmem, hz⟩
      have hrem : y ∈ ((elimState L Z t).1 \
          roundWeighty L Z (elimState L Z t).1 (elimState L Z t).2 ⟨t, ht⟩).biUnion
            (fun x' => roundSlice L Z (elimState L Z t).2 ⟨t, ht⟩ x') :=
        Finset.mem_biUnion.mpr ⟨x, hx, hslice⟩
      exact (Finset.mem_sdiff.mp hy).2 hrem

/-- If all rounds `s < t` are unsuccessful, then `(X_t, Y_t)` retains at least
`1 - t / 2^(k+1)` fraction of rows and columns. -/
private theorem elimState_cards {n m k : ℕ} (hm : 2 ≤ m)
    (hk_ub : (k : ℝ) + 1 ≤ 2 * (n : ℝ) * Real.logb 2 (m : ℝ))
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) (t : ℕ) (ht_le : t ≤ 2 ^ k)
    (hunsucc : ∀ s (hs : s < t),
      ((roundWeighty L Z (elimState L Z s).1 (elimState L Z s).2
        ⟨s, lt_of_lt_of_le hs ht_le⟩).card : ℝ) < (m : ℝ) ^ n / (2 : ℝ) ^ (k + 1)) :
    (m : ℝ) ^ n - (t : ℝ) * ((m : ℝ) ^ n / (2 : ℝ) ^ (k + 1)) ≤ ((elimState L Z t).1.card : ℝ) ∧
    (2 : ℝ) ^ (m * n) - (t : ℝ) * ((2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (k + 1)) ≤
      ((elimState L Z t).2.card : ℝ) := by
  induction t with
  | zero =>
    constructor
    · simp only [elimState, Nat.cast_zero, zero_mul, sub_zero, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, le_refl]
    · simp only [elimState, Nat.cast_zero, zero_mul, sub_zero, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat]
      rw [← pow_mul]
  | succ t ih =>
    have ht : t < 2 ^ k := lt_of_lt_of_le (Nat.lt_succ_self t) ht_le
    obtain ⟨ihX, ihY⟩ := ih (le_of_lt ht) (fun s hs => hunsucc s (Nat.lt_succ_of_lt hs))
    set st := elimState L Z t
    set i : Fin (2 ^ k) := ⟨t, ht⟩
    set A := roundWeighty L Z st.1 st.2 i
    set X' := st.1 \ A
    set RemY := X'.biUnion (fun x => roundSlice L Z st.2 i x)
    have hX'_eq : (elimState L Z (t + 1)).1 = X' := by simp [elimState, ht, st, i, A, X']
    have hY'_eq : (elimState L Z (t + 1)).2 = st.2 \ RemY := by
      simp [elimState, ht, st, i, A, X', RemY]
    have hA_lt : (A.card : ℝ) < (m : ℝ) ^ n / (2 : ℝ) ^ (k + 1) := hunsucc t (Nat.lt_succ_self t)
    have hX'_card : ((st.1.card : ℝ) - (A.card : ℝ)) ≤ (X'.card : ℝ) := by
      have hsub : A ⊆ st.1 := by classical exact Finset.filter_subset _ _
      have hnat : X'.card + A.card = st.1.card := Finset.card_sdiff_add_card_eq_card hsub
      have hr : (X'.card : ℝ) + (A.card : ℝ) = (st.1.card : ℝ) := by exact_mod_cast hnat
      linarith
    have hRemY_le : (RemY.card : ℝ) ≤ (2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (k + 1) := by
      have hcard_bi : RemY.card ≤ ∑ x ∈ X', (roundSlice L Z st.2 i x).card :=
        Finset.card_biUnion_le
      have hcard_bi_r : (RemY.card : ℝ) ≤ ∑ x ∈ X', ((roundSlice L Z st.2 i x).card : ℝ) := by
        exact_mod_cast hcard_bi
      have hterm : ∀ x ∈ X', ((roundSlice L Z st.2 i x).card : ℝ) ≤
          (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) := by
        intro x hx
        have hnotA : x ∉ A := (Finset.mem_sdiff.mp hx).2
        have hx1 : x ∈ st.1 := (Finset.mem_sdiff.mp hx).1
        classical
        have hnot : ¬((2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) ≤
            ((roundSlice L Z st.2 i x).card : ℝ)) :=
          fun h => hnotA (Finset.mem_filter.mpr ⟨hx1, h⟩)
        linarith
      have hsum_le : ∑ x ∈ X', ((roundSlice L Z st.2 i x).card : ℝ) ≤
          (X'.card : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) := by
        calc ∑ x ∈ X', ((roundSlice L Z st.2 i x).card : ℝ)
            ≤ ∑ _x ∈ X', (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) :=
              Finset.sum_le_sum hterm
          _ = (X'.card : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
      have hX'le : (X'.card : ℝ) ≤ (m : ℝ) ^ n := by
        have hnat : X'.card ≤ m ^ n := by
          calc X'.card ≤ (Finset.univ : Finset (Fin n → Fin m)).card :=
                Finset.card_le_univ X'
            _ = m ^ n := by simp [Fintype.card_fin]
        exact_mod_cast hnat
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hmn_eq : (m : ℝ) ^ n = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (m : ℝ)) := by
        calc (m : ℝ) ^ n = (m : ℝ) ^ (n : ℝ) := (Real.rpow_natCast (m : ℝ) n).symm
          _ = ((2 : ℝ) ^ Real.logb 2 (m : ℝ)) ^ (n : ℝ) := by
              rw [Real.rpow_logb two_pos (by norm_num) hm_pos]
          _ = (2 : ℝ) ^ ((n : ℝ) * Real.logb 2 (m : ℝ)) := by
              rw [← Real.rpow_mul two_pos.le, mul_comm]
      calc (RemY.card : ℝ)
          ≤ (X'.card : ℝ) * (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) :=
            hcard_bi_r.trans hsum_le
        _ ≤ (m : ℝ) ^ n * (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) :=
            mul_le_mul_of_nonneg_right hX'le (Real.rpow_nonneg two_pos.le _)
        _ = (2 : ℝ) ^ ((m * n : ℝ) - 2 * (n : ℝ) * Real.logb 2 (m : ℝ)) := by
            rw [hmn_eq, ← Real.rpow_add two_pos]; congr 1; ring
        _ ≤ (2 : ℝ) ^ ((m * n : ℝ) - ((k : ℝ) + 1)) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = (2 : ℝ) ^ (m * n) / (2 : ℝ) ^ (k + 1) := by
            rw [Real.rpow_sub two_pos, ← Real.rpow_natCast (2 : ℝ) (m * n),
              ← Real.rpow_natCast (2 : ℝ) (k + 1)]
            push_cast; rfl
    have hY'_card : (st.2.card : ℝ) - (RemY.card : ℝ) ≤ ((st.2 \ RemY).card : ℝ) := by
      have hnat : st.2.card ≤ (st.2 \ RemY).card + RemY.card := by
        have h1 : st.2 ⊆ (st.2 \ RemY) ∪ RemY := by
          intro y hy
          by_cases h : y ∈ RemY
          · exact Finset.mem_union_right _ h
          · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hy, h⟩)
        exact (Finset.card_le_card h1).trans (Finset.card_union_le _ _)
      have hr : (st.2.card : ℝ) ≤ ((st.2 \ RemY).card : ℝ) + (RemY.card : ℝ) := by
        exact_mod_cast hnat
      linarith
    rw [hX'_eq, hY'_eq]
    push_cast
    constructor <;> linarith

/-- Existence of a successful round in `(‡)` for `n ≥ 2 ^ 90`, `m = n ^ 4`,
`k + 1 ≤ 2 n log₂ m`. -/
private theorem exists_successful_round {n m k : ℕ} (hn : 2 ^ 90 ≤ n) (hm : m = n ^ 4)
    (hk_ub : (k : ℝ) + 1 ≤ 2 * (n : ℝ) * Real.logb 2 (m : ℝ))
    (L : RectangleDL (Fin n → Fin m) (Fin n → Fin m → Bool) k)
    (Z : Finset (Fin n → Bool)) (hZ : Z.Nonempty) :
    ∃ t : ℕ, ∃ ht : t < 2 ^ k,
      (m : ℝ) ^ n / (2 : ℝ) ^ (k + 1) ≤
        ((roundWeighty L Z (elimState L Z t).1 (elimState L Z t).2 ⟨t, ht⟩).card : ℝ) := by
  by_contra hnone
  push Not at hnone
  have hn8 : 8 ≤ n := le_trans (by norm_num) hn
  have hm2 : 2 ≤ m := by
    rw [hm]
    calc 2 ≤ 8 ^ 4 := by norm_num
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hn8 4
  have hm_ge1024 : (1024 : ℝ) ≤ (m : ℝ) := by
    have hnat : 1024 ≤ m := by
      rw [hm]
      calc 1024 ≤ 8 ^ 4 := by norm_num
        _ ≤ n ^ 4 := Nat.pow_le_pow_left hn8 4
    exact_mod_cast hnat
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  obtain ⟨hXend, hYend⟩ := elimState_cards hm2 hk_ub L Z (2 ^ k) le_rfl hnone
  set Xend := (elimState L Z (2 ^ k)).1
  set Yend := (elimState L Z (2 ^ k)).2
  have hXhalf : (m : ℝ) ^ n / 2 ≤ (Xend.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
    have h2k : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    rw [h2k, hpow] at hXend
    have hsimp : (2 : ℝ) ^ k * ((m : ℝ) ^ n / ((2 : ℝ) ^ k * 2)) = (m : ℝ) ^ n / 2 := by
      field_simp
    linarith
  have hYhalf : (2 : ℝ) ^ (m * n) / 2 ≤ (Yend.card : ℝ) := by
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k * 2 := by rw [pow_succ]
    have h2k : ((2 ^ k : ℕ) : ℝ) = (2 : ℝ) ^ k := by push_cast; rfl
    rw [h2k, hpow] at hYend
    have hsimp : (2 : ℝ) ^ k * ((2 : ℝ) ^ (m * n) / ((2 : ℝ) ^ k * 2)) =
        (2 : ℝ) ^ (m * n) / 2 := by field_simp
    linarith
  have hXne : Xend.Nonempty := by
    refine Finset.card_pos.mp ?_
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (m : ℝ) ^ n / 2) hXhalf
  have hYne : Yend.Nonempty := by
    refine Finset.card_pos.mp ?_
    exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (2 : ℝ) ^ (m * n) / 2) hYhalf
  have hXdense : IsBlockwiseDense (0.9 : ℝ) Xend := by
    refine ⟨hXne, ?_⟩
    have huniv : IsDense (m : ℝ) Finset.univ (Finset.univ : Finset (Fin n → Fin m)) :=
      isDense_univ (Nat.cast_nonneg m) le_rfl Finset.univ
    have hcard_univ : ((Finset.univ : Finset (Fin n → Fin m)).card : ℝ) ≤ 2 * (Xend.card : ℝ) := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
      linarith
    have hhalf_dense : IsDense ((m : ℝ) / 2) Finset.univ Xend :=
      IsDense.of_subset huniv (Nat.cast_nonneg m) (by norm_num) (Finset.subset_univ _) hcard_univ
    have htau_le : (m : ℝ) ^ (0.9 : ℝ) ≤ (m : ℝ) / 2 := by
      have hm01 : (2 : ℝ) ≤ (m : ℝ) ^ (0.1 : ℝ) := by
        calc (2 : ℝ) = ((1024 : ℝ)) ^ (0.1 : ℝ) := by
              rw [show (1024 : ℝ) = (2 : ℝ) ^ (10 : ℝ) by norm_num,
                ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
          _ ≤ (m : ℝ) ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) hm_ge1024 (by norm_num)
      rw [le_div_iff₀ two_pos]
      calc (m : ℝ) ^ (0.9 : ℝ) * 2 ≤ (m : ℝ) ^ (0.9 : ℝ) * (m : ℝ) ^ (0.1 : ℝ) :=
            mul_le_mul_of_nonneg_left hm01 (Real.rpow_nonneg hm_pos.le _)
        _ = (m : ℝ) := by rw [← Real.rpow_add hm_pos]; norm_num
    exact isDense_of_le_threshold (Real.rpow_nonneg hm_pos.le _) htau_le hhalf_dense
  have hYdef : deficiency Yend ≤ (m : ℝ) ^ (0.3 : ℝ) := by
    rw [deficiency_le_iff hYne]
    have h1_le : (1 : ℝ) ≤ (m : ℝ) ^ (0.3 : ℝ) :=
      Real.one_le_rpow (by linarith) (by norm_num)
    calc (2 : ℝ) ^ ((m * n : ℝ) - (m : ℝ) ^ (0.3 : ℝ))
        ≤ (2 : ℝ) ^ ((m * n : ℝ) - 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = (2 : ℝ) ^ (m * n) / 2 := by
          rw [Real.rpow_sub two_pos, Real.rpow_one, ← Real.rpow_natCast (2 : ℝ) (m * n)]
          push_cast; rfl
      _ ≤ (Yend.card : ℝ) := hYhalf
  obtain ⟨z₀, hz₀⟩ := hZ
  obtain ⟨x, hx, y, hy, hxy⟩ := lemma14_fullSupport hn8 hm hXdense hYne hYdef z₀
  let lastIdx : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
  have hnotmem := elimState_invariant L Z (2 ^ k) lastIdx lastIdx.isLt x hx y hy (hxy ▸ hz₀)
  exact hnotmem (L.last_covers x y)

/-- Core Section 3.3 lower bound for large `n ≥ 2 ^ 90`:
`(1 / 5) · DL^dt(f) · log₂ n ≤ DL^cc(f ∘ IND_{n^4}^n)`. -/
private theorem dlccPartial_liftedFun_lower_large {n : ℕ} (hn : 2 ^ 90 ≤ n)
    (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    (1 / 5 : ℝ) * (dldtPartial Dom f : ℝ) * Real.logb 2 (n : ℝ) ≤
      (dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f) : ℝ) := by
  classical
  set m := n ^ 4
  set k := dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := m) f)
  have hn8 : 8 ≤ n := le_trans (by norm_num) hn
  have hm1 : 1 ≤ m := Nat.one_le_pow 4 n (by omega)
  have hm2 : 2 ≤ m := by
    calc 2 ≤ 8 ^ 4 := by norm_num
      _ ≤ n ^ 4 := Nat.pow_le_pow_left hn8 4
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_pos : (0 : ℝ) < Real.logb 2 (n : ℝ) :=
    Real.logb_pos one_lt_two (by exact_mod_cast (show 1 < n by omega))
  by_cases hk0 : k = 0
  · have hd0 : dldtPartial Dom f = 0 :=
      dldtPartial_eq_zero_of_dlccPartial_eq_zero hm1 Dom f hk0
    simp [hd0, hk0]
  · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
    by_cases hbig : 4 * (n : ℝ) * Real.logb 2 (n : ℝ) ≤ (k : ℝ)
    · have hd_le : (dldtPartial Dom f : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast dldtPartial_le_of_hasConjunctionDLOn (hasConjunctionDLOn_of_n Dom f)
      nlinarith
    · push Not at hbig
      have hlogm : Real.logb 2 (m : ℝ) = 4 * Real.logb 2 (n : ℝ) := by
        simp only [m, Nat.cast_pow, Real.logb_pow]; norm_num
      have hk_ub : (k : ℝ) + 1 ≤ 2 * (n : ℝ) * Real.logb 2 (m : ℝ) := by
        have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
        rw [hlogm]; linarith
      obtain ⟨L, hLe⟩ := (hasRectangleDLOn_iff _ _ _).1
        (hasRectangleDLOn_dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := m) f))
      set w : ℕ := Nat.floor (5 * (k : ℝ) / Real.logb 2 (n : ℝ))
      have hd_le_w : dldtPartial Dom f ≤ w := by
        rw [lemma11_dldtPartial_le_iff]
        intro Z hZ hZDom
        obtain ⟨t, ht, hAcard⟩ := exists_successful_round hn rfl hk_ub L Z hZ
        set st := elimState L Z t
        set i : Fin (2 ^ k) := ⟨t, ht⟩
        set A := roundWeighty L Z st.1 st.2 i
        have hAcard' : (m : ℝ) ^ n / (2 : ℝ) ^ ((k : ℝ) + 1) ≤ (A.card : ℝ) := by
          have hpow : (2 : ℝ) ^ ((k : ℝ) + 1) = (2 : ℝ) ^ (k + 1) := by
            rw [← Real.rpow_natCast (2 : ℝ) (k + 1)]
            push_cast
            rfl
          rw [hpow]
          exact hAcard
        obtain ⟨I, α, A', hA'ne, hA'sub, hA'fix, hA'dense, hI_bound⟩ :=
          claim15_density_extraction hm2 hAcard'
        obtain ⟨x', hx'A'⟩ := hA'ne
        have hx'A : x' ∈ A := hA'sub hx'A'
        set Yx' := roundSlice L Z st.2 i x'
        have hYx'_card : (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) ≤
            (Yx'.card : ℝ) := (Finset.mem_filter.mp hx'A).2
        let g : (Fin n → Fin m → Bool) → (I → Bool) := fun y j => y j.1 (α j.1)
        have hex_gamma : ∃ γ₀ : I → Bool,
            (Yx'.card : ℝ) ≤ (2 : ℝ) ^ I.card *
              ((Yx'.filter fun y => g y = γ₀).card : ℝ) := by
          by_contra hall
          push Not at hall
          have hsum_eq : ∑ γ₀ : I → Bool, ((Yx'.filter fun y => g y = γ₀).card : ℝ) =
              (Yx'.card : ℝ) := by
            have hnat : ∑ γ₀ ∈ (Finset.univ : Finset (I → Bool)),
                (Yx'.filter fun y => g y = γ₀).card = Yx'.card :=
              Finset.sum_card_fiberwise_eq_card_filter _ _ _ |>.trans (by simp)
            exact_mod_cast hnat
          have hsum_lt : (2 : ℝ) ^ I.card * (Yx'.card : ℝ) <
              (2 : ℝ) ^ I.card * (Yx'.card : ℝ) := by
            calc (2 : ℝ) ^ I.card * (Yx'.card : ℝ)
                = ∑ γ₀ : I → Bool, (2 : ℝ) ^ I.card *
                    ((Yx'.filter fun y => g y = γ₀).card : ℝ) := by
                  rw [← Finset.mul_sum, hsum_eq]
              _ < ∑ _γ₀ : I → Bool, (Yx'.card : ℝ) :=
                  Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun γ₀ _ => hall γ₀)
              _ = (2 : ℝ) ^ I.card * (Yx'.card : ℝ) := by
                  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
                    Fintype.card_coe, Fintype.card_bool, Nat.cast_pow]; norm_num
          exact lt_irrefl _ hsum_lt
        obtain ⟨γ₀, hγ₀⟩ := hex_gamma
        set B := Yx'.filter fun y => g y = γ₀
        let γ : Fin n → Bool := fun j => if h : j ∈ I then γ₀ ⟨j, h⟩ else false
        have hBfix : ∀ y ∈ B, ∀ j ∈ I, y j (α j) = γ j := by
          intro y hy j hj
          have hg := (Finset.mem_filter.mp hy).2
          simpa [γ, hj, g] using congrFun hg ⟨j, hj⟩
        have hBcard : (2 : ℝ) ^ ((m * n : ℝ) - (m : ℝ) ^ (0.3 : ℝ)) ≤ (B.card : ℝ) := by
          have hbudget := deficiency_budget_le_rpow hn rfl I
          have h2I_pos : (0 : ℝ) < (2 : ℝ) ^ I.card := by positivity
          have hdiv : (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) /
              (2 : ℝ) ^ I.card ≤ (B.card : ℝ) := by
            rw [div_le_iff₀ h2I_pos]
            linarith
          have hpow : (2 : ℝ) ^ ((m * n : ℝ) - (m : ℝ) ^ (0.3 : ℝ)) ≤
              (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) /
                (2 : ℝ) ^ I.card := by
            rw [← Real.rpow_natCast (2 : ℝ) I.card, ← Real.rpow_sub two_pos]
            exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
          exact hpow.trans hdiv
        have hBne : B.Nonempty := by
          refine Finset.card_pos.mp ?_
          exact_mod_cast lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hBcard
        have hBdef : deficiency B ≤ (m : ℝ) ^ (0.3 : ℝ) :=
          (deficiency_le_iff hBne).2 hBcard
        -- Every `(x, y) ∈ A' × B` with `ind x y ∈ Z` lies in `R_i ∩ (X_t × Y_t)` and has label
        -- `ℓ_i`
        have hrect_label : ∀ x ∈ A', ∀ y ∈ B, ind x y ∈ Z → f (ind x y) = L.label i := by
          intro x hx y hy hz
          have hxA : x ∈ A := hA'sub hx
          have hxX : x ∈ st.1 := (Finset.mem_filter.mp hxA).1
          have hYx_card : (2 : ℝ) ^ ((m * n : ℝ) - 3 * (n : ℝ) * Real.logb 2 (m : ℝ)) ≤
              ((roundSlice L Z st.2 i x).card : ℝ) := (Finset.mem_filter.mp hxA).2
          have hYx_ne : (roundSlice L Z st.2 i x).Nonempty := by
            refine Finset.card_pos.mp ?_
            exact_mod_cast lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hYx_card
          obtain ⟨y₁, hy₁⟩ := hYx_ne
          have hx_alice : x ∈ (L.rect i).alice :=
            ((Rect.mem_iff _ _ _).1 (Finset.mem_filter.mp hy₁).2.1).1
          have hy_slice : y ∈ Yx' := (Finset.mem_filter.mp hy).1
          have hyY : y ∈ st.2 := (Finset.mem_filter.mp hy_slice).1
          have hy_bob : y ∈ (L.rect i).bob :=
            ((Rect.mem_iff _ _ _).1 (Finset.mem_filter.mp hy_slice).2.1).2
          have hmem_i : (L.rect i).Mem x y := (Rect.mem_iff _ _ _).2 ⟨hx_alice, hy_bob⟩
          have hfirst : L.firstIdx x y = i := by
            rw [L.firstIdx_eq_iff]
            exact ⟨hmem_i, fun j hj => elimState_invariant L Z t j hj x hxX y hyY hz⟩
          have hev := hLe x y (hZDom (Finset.mem_coe.mpr hz))
          rw [RectangleDL.eval_eq_label_firstIdx, hfirst, liftedFun_apply] at hev
          exact hev.symm
        set C := Conjunction.ofSubcube I γ
        have hCw : C.width ≤ w := by
          rw [Conjunction.width_ofSubcube]
          apply Nat.le_floor
          have hk1_r : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          rw [hlogm] at hI_bound
          rw [le_div_iff₀ hlogn_pos]
          linarith
        refine ⟨L.label i, C, hCw, ?_, ?_⟩
        · obtain ⟨y₀, hy₀⟩ := hBne
          have hz₀ : ind x' y₀ ∈ Z := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀).1).2.2
          refine ⟨ind x' y₀, hz₀, hrect_label x' hx'A' y₀ hy₀ hz₀, ?_⟩
          rw [Conjunction.eval_ofSubcube_eq_true]
          intro j hj
          rw [ind_apply, hA'fix x' hx'A' j hj, hBfix y₀ hy₀ j hj]
        · intro z hz hfz
          by_contra hne
          have hCz : C.eval z = true := by cases h : C.eval z <;> simp_all
          rw [Conjunction.eval_ofSubcube_eq_true] at hCz
          obtain ⟨x, hx, y, hy, hxy⟩ :=
            fullSupport_on_compl hn8 rfl ⟨x', hx'A'⟩ hA'fix hA'dense hBne hBdef γ hBfix z hCz
          have hlbl := hrect_label x hx y hy (hxy ▸ hz)
          rw [hxy, hfz] at hlbl
          cases hL : L.label i <;> simp_all
      have hd_r : (dldtPartial Dom f : ℝ) ≤ 5 * (k : ℝ) / Real.logb 2 (n : ℝ) :=
        le_trans (Nat.cast_le.mpr hd_le_w) (Nat.floor_le (by positivity))
      rw [le_div_iff₀ hlogn_pos] at hd_r
      linarith

/-! ### Theorem 6 (Lifting for `DL`) and Theorem 2 (Lifting for `P^NP`) -/

/-- Theorem 6 (Lifting for `DL`, partial functions): there exist constants `c₁, c₂ > 0` such that
for all `n ≥ 2` and every partial boolean function `(Dom, f)` on `{0, 1}^n`,
`c₁ · DL^dt(f) · log₂ n ≤ DL^cc(f ∘ IND_{n^4}^n) ≤ c₂ · DL^dt(f) · log₂ n`. -/
theorem theorem6_lifting_dl_partial :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
        c₁ * (dldtPartial Dom f : ℝ) * Real.logb 2 n ≤
          (dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f) : ℝ) ∧
        (dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f) : ℝ) ≤
          c₂ * (dldtPartial Dom f : ℝ) * Real.logb 2 n := by
  set N₀ : ℕ := 2 ^ 90
  refine ⟨1 / (90 * (N₀ : ℝ)), 8, by positivity, by norm_num, fun n hn Dom f => ⟨?_, ?_⟩⟩
  · have hlogn_nonneg : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
    by_cases hlarge : N₀ ≤ n
    · have hlow := dlccPartial_liftedFun_lower_large hlarge Dom f
      have hc_le : 1 / (90 * (N₀ : ℝ)) ≤ (1 / 5 : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have hN₀ : (1 : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (show 1 ≤ N₀ from Nat.one_le_two_pow)
        linarith
      have _ : (1 / (90 * (N₀ : ℝ))) * ((dldtPartial Dom f : ℝ) * Real.logb 2 n) ≤
          (1 / 5 : ℝ) * ((dldtPartial Dom f : ℝ) * Real.logb 2 n) :=
        mul_le_mul_of_nonneg_right hc_le (mul_nonneg (Nat.cast_nonneg _) hlogn_nonneg)
      linarith
    · push Not at hlarge
      set k := dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f)
      by_cases hk0 : k = 0
      · have hm1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
        have hd0 := dldtPartial_eq_zero_of_dlccPartial_eq_zero hm1 Dom f hk0
        simp [hd0, hk0]
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
        have hd_le : (dldtPartial Dom f : ℝ) ≤ (N₀ : ℝ) := by
          have h1 : dldtPartial Dom f ≤ n :=
            dldtPartial_le_of_hasConjunctionDLOn (hasConjunctionDLOn_of_n Dom f)
          exact_mod_cast le_trans h1 (le_of_lt hlarge)
        have hlog_le : Real.logb 2 (n : ℝ) ≤ 90 := by
          have h1 : Real.logb 2 (n : ℝ) ≤ Real.logb 2 (N₀ : ℝ) :=
            Real.logb_le_logb_of_le one_lt_two (by positivity) (by exact_mod_cast le_of_lt hlarge)
          have h2 : Real.logb 2 (N₀ : ℝ) = 90 := by
            simp only [N₀, Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow,
              Real.logb_self_eq_one one_lt_two, mul_one]
          linarith
        have hprod : (dldtPartial Dom f : ℝ) * Real.logb 2 (n : ℝ) ≤ 90 * (N₀ : ℝ) := by
          calc (dldtPartial Dom f : ℝ) * Real.logb 2 (n : ℝ)
              ≤ (N₀ : ℝ) * 90 :=
                mul_le_mul hd_le hlog_le hlogn_nonneg (Nat.cast_nonneg _)
            _ = 90 * (N₀ : ℝ) := by ring
        calc 1 / (90 * (N₀ : ℝ)) * (dldtPartial Dom f : ℝ) * Real.logb 2 n
            = ((dldtPartial Dom f : ℝ) * Real.logb 2 n) / (90 * (N₀ : ℝ)) := by ring
          _ ≤ (90 * (N₀ : ℝ)) / (90 * (N₀ : ℝ)) :=
              div_le_div_of_nonneg_right hprod (by positivity)
          _ = 1 := div_self (by positivity)
          _ ≤ (k : ℝ) := hk1
  · have hm1 : 1 ≤ n ^ 4 := Nat.one_le_pow 4 n (by omega)
    have hnat : (dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f) : ℝ) ≤
        (dldtPartial Dom f : ℝ) * (Nat.clog 2 ((2 * n + 1) * n ^ 4) : ℝ) := by
      exact_mod_cast dlccPartial_liftedFun_le hm1 Dom f
    calc (dlccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f) : ℝ)
        ≤ (dldtPartial Dom f : ℝ) * (Nat.clog 2 ((2 * n + 1) * n ^ 4) : ℝ) := hnat
      _ ≤ (dldtPartial Dom f : ℝ) * (8 * Real.logb 2 n) :=
          mul_le_mul_of_nonneg_left (clog_lifted_le_eight_logb hn) (Nat.cast_nonneg _)
      _ = 8 * (dldtPartial Dom f : ℝ) * Real.logb 2 n := by ring

/-- Theorem 6 (Lifting for `DL`, total functions): there exist constants `c₁, c₂ > 0` such that
for all `n ≥ 2` and every `f : {0, 1}^n → {0, 1}`,
`c₁ · DL^dt(f) · log₂ n ≤ DL^cc(f ∘ IND_{n^4}^n) ≤ c₂ · DL^dt(f) · log₂ n`. -/
theorem theorem6_lifting_dl :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
        c₁ * (dldt f : ℝ) * Real.logb 2 n ≤ (dlcc (liftedFun (m := n ^ 4) f) : ℝ) ∧
        (dlcc (liftedFun (m := n ^ 4) f) : ℝ) ≤ c₂ * (dldt f : ℝ) * Real.logb 2 n := by
  obtain ⟨c₁, c₂, hc₁, hc₂, h⟩ := theorem6_lifting_dl_partial
  refine ⟨c₁, c₂, hc₁, hc₂, fun n hn f => ?_⟩
  rw [dldt_eq_dldtPartial, dlcc_eq_dlccPartial]
  simpa using h n hn Set.univ f

/-- Theorem 2 (Lifting for `P^NP`, partial functions): there exists `c > 0` such that for all
`n ≥ 2` and every partial boolean function `(Dom, f)` on `{0, 1}^n`,
`√(P^{NPdt}(f) · c · log₂ n) ≤ P^{NPcc}(f ∘ IND_{n^4}^n)`. -/
theorem theorem2_lifting_pnp_partial :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
        Real.sqrt ((pnpdtPartial Dom f : ℝ) * (c * Real.logb 2 n)) ≤
          (pnpccPartial {p | ind p.1 p.2 ∈ Dom} (liftedFun (m := n ^ 4) f) : ℝ) := by
  obtain ⟨C₄, hC₄, hfact4⟩ := fact4_pnpdt_dldt
  obtain ⟨c₁, _, hc₁, _, hthm6⟩ := theorem6_lifting_dl_partial
  refine ⟨c₁ ^ 2 / (4 * C₄), by positivity, fun n hn Dom f => ?_⟩
  set Dom' : Set ((Fin n → Fin (n ^ 4)) × (Fin n → Fin (n ^ 4) → Bool)) :=
    {p | ind p.1 p.2 ∈ Dom}
  set F := liftedFun (m := n ^ 4) f
  have hlog_nonneg : (0 : ℝ) ≤ Real.logb 2 (n : ℝ) :=
    Real.logb_nonneg one_lt_two (by exact_mod_cast (show 1 ≤ n by omega))
  have h5 : (dlccPartial Dom' F : ℝ) ≤ 2 * (pnpccPartial Dom' F : ℝ) := by
    exact_mod_cast dlccPartial_le_two_mul_pnpccPartial Dom' F
  have h6 : c₁ * (dldtPartial Dom f : ℝ) * Real.logb 2 n ≤ (dlccPartial Dom' F : ℝ) :=
    (hthm6 n hn Dom f).1
  have h4 : (pnpdtPartial Dom f : ℝ) ≤ C₄ * (dldtPartial Dom f : ℝ) ^ 2 * Real.logb 2 n :=
    (hfact4 n hn Dom f).2
  have hcomb : c₁ * (dldtPartial Dom f : ℝ) * Real.logb 2 n ≤ 2 * (pnpccPartial Dom' F : ℝ) :=
    h6.trans h5
  have hsq : (c₁ * (dldtPartial Dom f : ℝ) * Real.logb 2 n) ^ 2 ≤
      (2 * (pnpccPartial Dom' F : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hcomb 2
  refine Real.sqrt_le_iff.mpr ⟨Nat.cast_nonneg _, ?_⟩
  have hkey : (pnpdtPartial Dom f : ℝ) * (c₁ ^ 2 / (4 * C₄) * Real.logb 2 n) ≤
      (pnpccPartial Dom' F : ℝ) ^ 2 := by
    have hmul : (pnpdtPartial Dom f : ℝ) * (c₁ ^ 2 * Real.logb 2 n) ≤
        (C₄ * (dldtPartial Dom f : ℝ) ^ 2 * Real.logb 2 n) * (c₁ ^ 2 * Real.logb 2 n) :=
      mul_le_mul_of_nonneg_right h4 (by positivity)
    have hrew : (C₄ * (dldtPartial Dom f : ℝ) ^ 2 * Real.logb 2 n) * (c₁ ^ 2 * Real.logb 2 n) =
        C₄ * (c₁ * (dldtPartial Dom f : ℝ) * Real.logb 2 n) ^ 2 := by ring
    have h4C : (pnpdtPartial Dom f : ℝ) * (c₁ ^ 2 * Real.logb 2 n) ≤
        (4 * C₄) * (pnpccPartial Dom' F : ℝ) ^ 2 := by
      calc (pnpdtPartial Dom f : ℝ) * (c₁ ^ 2 * Real.logb 2 n)
          ≤ C₄ * (c₁ * (dldtPartial Dom f : ℝ) * Real.logb 2 n) ^ 2 := by rw [← hrew]; exact hmul
        _ ≤ C₄ * (2 * (pnpccPartial Dom' F : ℝ)) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq hC₄.le
        _ = (4 * C₄) * (pnpccPartial Dom' F : ℝ) ^ 2 := by ring
    have h4C_pos : (0 : ℝ) < 4 * C₄ := by positivity
    rw [show (pnpdtPartial Dom f : ℝ) * (c₁ ^ 2 / (4 * C₄) * Real.logb 2 n) =
        ((pnpdtPartial Dom f : ℝ) * (c₁ ^ 2 * Real.logb 2 n)) / (4 * C₄) by ring,
      div_le_iff₀ h4C_pos]
    linarith
  exact hkey

/-- Theorem 2 (Lifting for `P^NP`, total functions): there exists `c > 0` such that for all `n ≥ 2`
and every `f : {0, 1}^n → {0, 1}`, `√(P^{NPdt}(f) · c · log₂ n) ≤ P^{NPcc}(f ∘ IND_{n^4}^n)`. -/
theorem theorem2_lifting_pnp :
    ∃ c : ℝ, 0 < c ∧
      ∀ (n : ℕ), 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
        Real.sqrt ((pnpdt f : ℝ) * (c * Real.logb 2 n)) ≤
          (pnpcc (liftedFun (m := n ^ 4) f) : ℝ) := by
  obtain ⟨c, hc, h⟩ := theorem2_lifting_pnp_partial
  refine ⟨c, hc, fun n hn f => ?_⟩
  rw [pnpdt_eq_pnpdtPartial, pnpcc_eq_pnpccPartial]
  simpa using h n hn Set.univ f

end Papers.lipics_ccc_2017_12
