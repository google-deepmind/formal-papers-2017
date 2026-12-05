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
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Derandomized Restriction Step for Width Reduction (Section 4.2)

Pure-`ℕ` method-of-conditional-expectations implementation and soundness proof for one
Ajtai–Wigderson width-reduction round on a polynomial-size family of `K`-CNFs. Polynomial-time
certifiability lives in `Papers.«toc-v013a004».AC0RestrictionPolyTime`.

## Main definitions

* `Papers.«toc-v013a004».Lit`, `Clause`, `CNF`: literals, clauses, and CNFs over `ℕ`-indexed
  Boolean variables, with canonical polynomial-time encodings `encLit`, `encClause`, `encCNF`.
* `Papers.«toc-v013a004».greedyDisjoint`, `hittingVars`: greedy maximal variable-disjoint clause
  extraction and its hitting set of variables.
* `Papers.«toc-v013a004».findRestriction`: deterministic greedy restriction finder using an exact
  pure-`ℕ` martingale over `(none: 2, some false: Q - 1, some true: Q - 1)` weights.

## Main results

* `Papers.«toc-v013a004».findRestriction_spec`: under elementary `ℕ` initial potential bounds,
  `findRestriction` leaves more than `M / (2 * Q)` free variables while falsifying every CNF with
  `B` disjoint clauses and shrinking every remaining CNF's hitting set to fewer than `K1` free
  variables.
-/

public section

namespace Papers.toc_v013a004

open Turing Turing.MultiTapeTM

/-! ### Part 1: Literals, Clauses, CNFs, and Restrictions -/

/-- A Boolean literal `(v, b)`, satisfied when variable `v` evaluates to `b`. -/
abbrev Lit : Type := ℕ × Bool

/-- A disjunctive clause of literals. -/
abbrev Clause : Type := List Lit

/-- A conjunctive normal form (conjunction of clauses). -/
abbrev CNF : Type := List Clause

/-- Canonical encoding of a literal. -/
abbrev encLit : Lit ↪ List Bool := encPair encNat encBool

/-- Canonical encoding of a clause. -/
abbrev encClause : Clause ↪ List Bool := encList encLit

/-- Canonical encoding of a CNF. -/
abbrev encCNF : CNF ↪ List Bool := encList encClause

/-- Evaluation of a clause on an assignment `x : ℕ → Bool`. -/
@[expose] def evalClause (x : ℕ → Bool) (c : Clause) : Bool :=
  c.any fun l => x l.1 == l.2

theorem evalClause_eq (x : ℕ → Bool) (c : Clause) :
    evalClause x c = c.any fun l => x l.1 == l.2 := rfl

/-- Evaluation of a CNF on an assignment `x : ℕ → Bool`. -/
@[expose] def evalCNF (x : ℕ → Bool) (φ : CNF) : Bool :=
  φ.all (evalClause x)

theorem evalCNF_eq (x : ℕ → Bool) (φ : CNF) :
    evalCNF x φ = φ.all (evalClause x) := rfl

/-- Well-formedness of a clause on variables `< M` with distinct variables and width `≤ K`. -/
@[expose] def ClauseValid (M K : ℕ) (c : Clause) : Prop :=
  (c.map Prod.fst).Nodup ∧ c.length ≤ K ∧ ∀ l ∈ c, l.1 < M

/-- Well-formedness of a CNF on variables `< M` with clause width `≤ K`. -/
@[expose] def CNFValid (M K : ℕ) (φ : CNF) : Prop :=
  ∀ c ∈ φ, ClauseValid M K c

/-- Whether literal `l` is satisfied by partial restriction `ρ`. -/
@[expose] def litSat (ρ : List (Option Bool)) (l : Lit) : Bool :=
  match ρ.getD l.1 none with
  | some b => b == l.2
  | none => false

theorem litSat_eq (ρ : List (Option Bool)) (l : Lit) :
    litSat ρ l = match ρ.getD l.1 none with | some b => b == l.2 | none => false := rfl

/-- Whether literal `l` is falsified by partial restriction `ρ`. -/
@[expose] def litFalsified (ρ : List (Option Bool)) (l : Lit) : Bool :=
  match ρ.getD l.1 none with
  | some b => b == !l.2
  | none => false

theorem litFalsified_eq (ρ : List (Option Bool)) (l : Lit) :
    litFalsified ρ l = match ρ.getD l.1 none with | some b => b == !l.2 | none => false := rfl

/-- Whether clause `c` is satisfied by partial restriction `ρ`. -/
@[expose] def clauseSat (ρ : List (Option Bool)) (c : Clause) : Bool :=
  c.any (litSat ρ)

theorem clauseSat_eq (ρ : List (Option Bool)) (c : Clause) :
    clauseSat ρ c = c.any (litSat ρ) := rfl

/-- Whether clause `c` is falsified by partial restriction `ρ`. -/
@[expose] def clauseFalsified (ρ : List (Option Bool)) (c : Clause) : Bool :=
  c.all (litFalsified ρ)

theorem clauseFalsified_eq (ρ : List (Option Bool)) (c : Clause) :
    clauseFalsified ρ c = c.all (litFalsified ρ) := rfl

/-- Remaining free literals of clause `c` under partial restriction `ρ`. -/
@[expose] def applyRestToClause (ρ : List (Option Bool)) (c : Clause) : Clause :=
  c.filter fun l => (ρ.getD l.1 none).isNone

theorem applyRestToClause_eq (ρ : List (Option Bool)) (c : Clause) :
    applyRestToClause ρ c = c.filter fun l => (ρ.getD l.1 none).isNone := rfl

/-- Result of applying partial restriction `ρ` to CNF `φ`. -/
@[expose] def applyRestToCNF (ρ : List (Option Bool)) (φ : CNF) : CNF :=
  if φ.any (clauseFalsified ρ) then [[]]
  else (φ.filter fun c => !clauseSat ρ c).map (applyRestToClause ρ)

theorem applyRestToCNF_eq (ρ : List (Option Bool)) (φ : CNF) :
    applyRestToCNF ρ φ =
      if φ.any (clauseFalsified ρ) then [[]]
      else (φ.filter fun c => !clauseSat ρ c).map (applyRestToClause ρ) := rfl

/-- Assignment obtained by filling the free (`none`) positions of `ρ` from `x`. -/
@[expose] def extendAssign (ρ : List (Option Bool)) (x : ℕ → Bool) (v : ℕ) : Bool :=
  match ρ.getD v none with
  | some b => b
  | none => x v

theorem extendAssign_eq (ρ : List (Option Bool)) (x : ℕ → Bool) (v : ℕ) :
    extendAssign ρ x v = match ρ.getD v none with | some b => b | none => x v := rfl

theorem evalClause_extendAssign_of_sat {ρ : List (Option Bool)} {x : ℕ → Bool} {c : Clause}
    (hsat : clauseSat ρ c = true) :
    evalClause (extendAssign ρ x) c = true := by
  simp only [clauseSat, List.any_eq_true] at hsat
  rcases hsat with ⟨l, hl, hlit⟩
  simp only [evalClause, List.any_eq_true]
  refine ⟨l, hl, ?_⟩
  simp only [extendAssign]
  cases hget : ρ.getD l.1 none with
  | none => simp only [litSat, hget] at hlit; cases hlit
  | some b => simp only [litSat, hget] at hlit; exact hlit

theorem evalClause_extendAssign_of_falsified {ρ : List (Option Bool)} {x : ℕ → Bool} {c : Clause}
    (hfal : clauseFalsified ρ c = true) :
    evalClause (extendAssign ρ x) c = false := by
  simp only [clauseFalsified, List.all_eq_true] at hfal
  simp only [evalClause, List.any_eq_false]
  intro l hl
  have hlit := hfal l hl
  rcases l with ⟨v, b'⟩
  simp only [extendAssign]
  cases hget : ρ.getD v none with
  | none => simp only [litFalsified, hget] at hlit; cases hlit
  | some b =>
    simp only [litFalsified, hget, beq_iff_eq] at hlit
    cases b <;> cases b' <;> simp at hlit ⊢

theorem evalClause_extendAssign_of_not_sat {ρ : List (Option Bool)} {x : ℕ → Bool} {c : Clause}
    (hnsat : clauseSat ρ c = false) :
    evalClause (extendAssign ρ x) c = evalClause x (applyRestToClause ρ c) := by
  simp only [clauseSat, List.any_eq_false] at hnsat
  rw [Bool.eq_iff_iff]
  simp only [evalClause, applyRestToClause, List.any_eq_true, List.mem_filter]
  constructor
  · rintro ⟨l, hl, heq⟩
    have hns := hnsat l hl
    cases hget : ρ.getD l.1 none with
    | none =>
      refine ⟨l, ⟨hl, by simp only [hget, Option.isNone_none]⟩, ?_⟩
      simp only [extendAssign, hget] at heq; exact heq
    | some b =>
      simp only [extendAssign, hget] at heq
      simp only [litSat, hget] at hns
      exact absurd heq hns
  · rintro ⟨l, ⟨hl, hnone⟩, heq⟩
    cases hget : ρ.getD l.1 none with
    | none => exact ⟨l, hl, by simp only [extendAssign, hget]; exact heq⟩
    | some b => simp only [hget, Option.isNone_some] at hnone; cases hnone

theorem evalCNF_extendAssign (ρ : List (Option Bool)) (x : ℕ → Bool) (φ : CNF) :
    evalCNF (extendAssign ρ x) φ = evalCNF x (applyRestToCNF ρ φ) := by
  unfold applyRestToCNF
  split_ifs with hfal
  · simp only [List.any_eq_true] at hfal
    rcases hfal with ⟨c, hc, hcf⟩
    have hfalse : evalCNF (extendAssign ρ x) φ = false := by
      simp only [evalCNF, List.all_eq_false]
      exact ⟨c, hc, by simp [evalClause_extendAssign_of_falsified hcf]⟩
    rw [hfalse]; rfl
  · rw [Bool.eq_iff_iff]
    simp only [evalCNF, List.all_eq_true, List.mem_map, List.mem_filter]
    constructor
    · rintro hall _ ⟨c, ⟨hc, hns⟩, rfl⟩
      simp only [Bool.not_eq_true'] at hns
      rw [← evalClause_extendAssign_of_not_sat hns]
      exact hall c hc
    · intro hall c hc
      cases hsat : clauseSat ρ c with
      | true => exact evalClause_extendAssign_of_sat hsat
      | false =>
        rw [evalClause_extendAssign_of_not_sat hsat]
        exact hall _ ⟨c, ⟨hc, by simp [hsat]⟩, rfl⟩

/-! ### Part 2: Greedy Maximal Disjoint Clause Set and Hitting Variables -/

/-- Whether two clauses share no variable. -/
@[expose] def clausesDisjoint (c₁ c₂ : Clause) : Bool :=
  c₁.all fun l₁ => c₂.all fun l₂ => decide (l₁.1 ≠ l₂.1)

theorem clausesDisjoint_eq_true_iff (c₁ c₂ : Clause) :
    clausesDisjoint c₁ c₂ = true ↔ ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1 := by
  simp [clausesDisjoint]

/-- Greedily extract up to `B` pairwise variable-disjoint clauses from `φ`. -/
@[expose] def greedyDisjoint (B : ℕ) (φ : CNF) : List Clause :=
  φ.foldl (fun D c => if D.length < B && D.all (clausesDisjoint c) then D ++ [c] else D) []

/-- Deduplicated list of all variables occurring in a list of clauses `D`. -/
@[expose] def hittingVars (D : List Clause) : List ℕ :=
  (D.flatMap fun c => c.map Prod.fst).foldl
    (fun U v => if U.any (· == v) then U else U ++ [v]) []

private theorem greedyDisjoint_foldl_inv (B : ℕ) (φ acc : List Clause)
    (hlen : acc.length ≤ B)
    (hdisj : acc.Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1) :
    let res := φ.foldl
      (fun D c => if D.length < B && D.all (clausesDisjoint c) then D ++ [c] else D) acc
    (∀ c ∈ res, c ∈ acc ∨ c ∈ φ) ∧
    acc.length ≤ res.length ∧
    res.length ≤ B ∧
    (res.Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1) ∧
    (res.length < B → ∀ c ∈ φ, c ≠ [] → ∃ d ∈ res, ∃ l₁ ∈ c, ∃ l₂ ∈ d, l₁.1 = l₂.1) ∧
    (∀ d ∈ acc, d ∈ res) := by
  induction φ generalizing acc with
  | nil =>
    refine ⟨fun _ hc => Or.inl hc, le_rfl, hlen, hdisj,
      fun _ _ hc => by simp at hc, fun _ hd => hd⟩
  | cons c tl ih =>
    simp only [List.foldl_cons]
    split_ifs with hcond
    · simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
        clausesDisjoint_eq_true_iff] at hcond
      have hlen' : (acc ++ [c]).length ≤ B := by simp; omega
      have hdisj' : (acc ++ [c]).Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1 := by
        rw [List.pairwise_append]
        refine ⟨hdisj, List.pairwise_singleton _ _, fun c₁ hc₁ c₂ hc₂ => ?_⟩
        simp only [List.mem_singleton] at hc₂
        subst hc₂
        intro l₁ hl₁ l₂ hl₂
        exact (hcond.2 c₁ hc₁ l₂ hl₂ l₁ hl₁).symm
      obtain ⟨hsub, hge_r, hlen_r, hdisj_r, hhit_r, hacc_r⟩ := ih (acc ++ [c]) hlen' hdisj'
      refine ⟨fun d hd => ?_,
        by simp only [List.length_append, List.length_singleton] at hge_r; omega,
        hlen_r, hdisj_r, fun hlt d hd hne => ?_,
        fun d hd => hacc_r d (List.mem_append_left _ hd)⟩
      · rcases hsub d hd with h1 | h2
        · rcases List.mem_append.1 h1 with h1a | h1b
          · exact Or.inl h1a
          · simp only [List.mem_singleton] at h1b; exact Or.inr (by simp [h1b])
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases List.mem_cons.1 hd with rfl | hdtl
        · rcases List.exists_mem_of_ne_nil d hne with ⟨l, hl⟩
          exact ⟨d, hacc_r d (by simp), l, hl, l, hl, rfl⟩
        · exact hhit_r hlt d hdtl hne
    · obtain ⟨hsub, hge_r, hlen_r, hdisj_r, hhit_r, hacc_r⟩ := ih acc hlen hdisj
      refine ⟨fun d hd => ?_, hge_r, hlen_r, hdisj_r, fun hlt d hd hne => ?_, hacc_r⟩
      · rcases hsub d hd with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.mem_cons_of_mem _ h2)
      · rcases List.mem_cons.1 hd with rfl | hdtl
        · have hacc_lt : acc.length < B := lt_of_le_of_lt hge_r hlt
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
            clausesDisjoint_eq_true_iff, not_and, not_forall, not_not] at hcond
          obtain ⟨d₀, hd₀, l₁, hl₁, l₂, hl₂, heq⟩ := hcond hacc_lt
          exact ⟨d₀, hacc_r d₀ hd₀, l₁, hl₁, l₂, hl₂, heq⟩
        · exact hhit_r hlt d hdtl hne

theorem greedyDisjoint_subset (B : ℕ) (φ : CNF) :
    ∀ c ∈ greedyDisjoint B φ, c ∈ φ := by
  have h := (greedyDisjoint_foldl_inv B φ [] (Nat.zero_le B) List.Pairwise.nil).1
  intro c hc
  rcases h c hc with h0 | h1
  · simp at h0
  · exact h1

theorem greedyDisjoint_length_le (B : ℕ) (φ : CNF) : (greedyDisjoint B φ).length ≤ B :=
  (greedyDisjoint_foldl_inv B φ [] (Nat.zero_le B) List.Pairwise.nil).2.2.1

theorem greedyDisjoint_pairwise_disjoint (B : ℕ) (φ : CNF) :
    (greedyDisjoint B φ).Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1 :=
  (greedyDisjoint_foldl_inv B φ [] (Nat.zero_le B) List.Pairwise.nil).2.2.2.1

private theorem hittingVars_foldl_inv (vs acc : List ℕ) (hnodup : acc.Nodup) :
    let res := vs.foldl (fun U v => if U.any (· == v) then U else U ++ [v]) acc
    (∀ v, v ∈ res ↔ v ∈ acc ∨ v ∈ vs) ∧
    res.Nodup ∧
    res.length ≤ acc.length + vs.length := by
  induction vs generalizing acc with
  | nil => simp [hnodup]
  | cons a tl ih =>
    simp only [List.foldl_cons]
    split_ifs with hmem
    · simp only [List.any_eq_true, beq_iff_eq] at hmem
      rcases hmem with ⟨u, hu, rfl⟩
      obtain ⟨hiff, hnd, hlen⟩ := ih acc hnodup
      refine ⟨fun v => ?_, hnd, by simp only [List.length_cons]; omega⟩
      rw [hiff]
      simp only [List.mem_cons]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl h1
        · exact Or.inr (Or.inr h2)
      · rintro (h1 | rfl | h2)
        · exact Or.inl h1
        · exact Or.inl hu
        · exact Or.inr h2
    · simp only [List.any_eq_true, beq_iff_eq, not_exists, not_and] at hmem
      have ha_not : a ∉ acc := fun ha => hmem a ha rfl
      have hnd' : (acc ++ [a]).Nodup := by
        rw [List.nodup_append]
        refine ⟨hnodup, List.nodup_singleton a, fun u hu v hv => ?_⟩
        simp only [List.mem_singleton] at hv; subst hv
        exact fun h => ha_not (h ▸ hu)
      obtain ⟨hiff, hnd, hlen⟩ := ih (acc ++ [a]) hnd'
      refine ⟨fun v => ?_, hnd, by
        simp only [List.length_append, List.length_cons, List.length_nil] at hlen ⊢; omega⟩
      rw [hiff]
      simp only [List.mem_append, List.mem_cons]
      tauto

theorem mem_hittingVars_iff (D : List Clause) (v : ℕ) :
    v ∈ hittingVars D ↔ ∃ c ∈ D, ∃ l ∈ c, l.1 = v := by
  have h := (hittingVars_foldl_inv (D.flatMap fun c => c.map Prod.fst) [] List.nodup_nil).1 v
  simpa [hittingVars] using h

theorem hittingVars_nodup (D : List Clause) : (hittingVars D).Nodup := by
  unfold hittingVars
  exact (hittingVars_foldl_inv (D.flatMap fun c => c.map Prod.fst) [] List.nodup_nil).2.1

theorem hittingVars_length_le (D : List Clause) (K : ℕ) (hK : ∀ c ∈ D, c.length ≤ K) :
    (hittingVars D).length ≤ D.length * K := by
  have h := (hittingVars_foldl_inv (D.flatMap fun c => c.map Prod.fst) [] List.nodup_nil).2.2
  simp only [List.length_nil, zero_add] at h
  have hflat : (D.flatMap fun c => c.map Prod.fst).length ≤ D.length * K := by
    clear h
    induction D with
    | nil => simp
    | cons c tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons]
      have hc := hK c (List.mem_cons_self ..)
      have htl := ih (fun d hd => hK d (List.mem_cons_of_mem _ hd))
      rw [Nat.add_mul, one_mul]
      omega
  exact h.trans hflat

theorem greedyDisjoint_hits_all (B : ℕ) (φ : CNF)
    (hlt : (greedyDisjoint B φ).length < B) :
    ∀ c ∈ φ, c ≠ [] → ∃ l ∈ c, l.1 ∈ hittingVars (greedyDisjoint B φ) := by
  have h := (greedyDisjoint_foldl_inv B φ [] (Nat.zero_le B) List.Pairwise.nil).2.2.2.2.1 hlt
  intro c hc hne
  obtain ⟨d, hd, l₁, hl₁, l₂, hl₂, heq⟩ := h c hc hne
  exact ⟨l₁, hl₁, (mem_hittingVars_iff _ _).2 ⟨d, hd, l₂, hl₂, heq.symm⟩⟩

/-! ### Part 3: Pure-`ℕ` Pascal Rows and Binomial Moment Martingale -/

/-- One row update of Pascal's triangle truncated to length `K1 + 1`. -/
@[expose] def pascalStep (K1 : ℕ) (row : List ℕ) : List ℕ :=
  1 :: (List.range K1).map fun j => row.getD j 0 + row.getD (j + 1) 0

/-- Row `n` of Pascal's triangle truncated to indices `0 .. K1`. -/
@[expose] def pascalRow (K1 n : ℕ) : List ℕ :=
  (pascalStep K1)^[n] (1 :: List.replicate K1 0)

theorem pascalRow_spec (K1 n : ℕ) :
    (pascalRow K1 n).length = K1 + 1 ∧
    (∀ j ≤ K1, (pascalRow K1 n).getD j 0 = n.choose j) ∧
    (∀ x ∈ pascalRow K1 n, x ≤ 2 ^ n) := by
  induction n with
  | zero =>
    refine ⟨by simp [pascalRow], fun j hj => ?_, fun x hx => ?_⟩
    · cases j with
      | zero => simp [pascalRow]
      | succ j' =>
        simp only [pascalRow, Function.iterate_zero_apply, List.getD_cons_succ,
          Nat.choose_zero_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
        split_ifs <;> rfl
    · simp only [pascalRow, Function.iterate_zero_apply, List.mem_cons, List.mem_replicate] at hx
      rcases hx with rfl | ⟨_, rfl⟩ <;> norm_num
  | succ n ih =>
    rcases ih with ⟨hlen, hget, hle⟩
    have hstep : pascalRow K1 (n + 1) = pascalStep K1 (pascalRow K1 n) :=
      Function.iterate_succ_apply' ..
    rw [hstep]
    refine ⟨by simp [pascalStep], fun j hj => ?_, fun x hx => ?_⟩
    · cases j with
      | zero => simp [pascalStep]
      | succ j' =>
        have hj' : j' < K1 := by omega
        simp only [pascalStep, List.getD_cons_succ]
        rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj',
          Option.map_some, Option.getD_some]
        rw [hget j' (by omega), hget (j' + 1) hj, Nat.choose_succ_succ]
    · simp only [pascalStep, List.mem_cons, List.mem_map, List.mem_range] at hx
      rcases hx with rfl | ⟨j, hj, rfl⟩
      · exact Nat.one_le_two_pow
      · have h1 : (pascalRow K1 n).getD j 0 ≤ 2 ^ n := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hle _ (List.getElem_mem _)
        have h2 : (pascalRow K1 n).getD (j + 1) 0 ≤ 2 ^ n := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
          exact hle _ (List.getElem_mem _)
        rw [pow_succ']
        omega

/-- Scaled `K1`-th binomial moment `Q^{K1} · E[C(a + Bin(r, 1/Q), K1)]`. -/
@[expose] def binomMoment (Q K1 a r : ℕ) : ℕ :=
  ((List.range (K1 + 1)).map fun j =>
    (pascalRow K1 a).getD (K1 - j) 0 * (pascalRow K1 r).getD j 0 * Q ^ (K1 - j)).sum

theorem binomMoment_eq_sum (Q K1 a r : ℕ) :
    binomMoment Q K1 a r =
      ∑ j ∈ Finset.range (K1 + 1), a.choose (K1 - j) * r.choose j * Q ^ (K1 - j) := by
  unfold binomMoment
  rw [← List.sum_toFinset _ (List.nodup_range)]
  rw [List.toFinset_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ K1 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  rw [(pascalRow_spec K1 a).2.1 (K1 - j) (by omega), (pascalRow_spec K1 r).2.1 j hjle]

theorem binomMoment_zero_left (Q K1 r : ℕ) : binomMoment Q K1 0 r = r.choose K1 := by
  rw [binomMoment_eq_sum, Finset.sum_range_succ]
  have h0 : ∑ j ∈ Finset.range K1, Nat.choose 0 (K1 - j) * r.choose j * Q ^ (K1 - j) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < K1 := Finset.mem_range.1 hj
    have hpos : 0 < K1 - j := by omega
    rcases Nat.exists_eq_succ_of_ne_zero hpos.ne' with ⟨m, hm⟩
    rw [hm, Nat.choose_zero_succ]; simp
  simp [h0]

theorem binomMoment_zero_right (Q K1 a : ℕ) :
    binomMoment Q K1 a 0 = a.choose K1 * Q ^ K1 := by
  rw [binomMoment_eq_sum, Finset.sum_range_succ']
  simp

/-- Exact pure-`ℕ` 1-step martingale identity for the scaled `K1`-th binomial moment. -/
theorem binomMoment_martingale (Q K1 a r : ℕ) (hQ : 1 ≤ Q) :
    binomMoment Q K1 (a + 1) r + (Q - 1) * binomMoment Q K1 a r =
      Q * binomMoment Q K1 a (r + 1) := by
  rw [binomMoment_eq_sum, binomMoment_eq_sum, binomMoment_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  -- Split off `j = K1` on LHS and `j = 0` on RHS after Pascal expansion
  have hlhs :
      ∑ j ∈ Finset.range (K1 + 1),
        ((a + 1).choose (K1 - j) * r.choose j * Q ^ (K1 - j) +
          (Q - 1) * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j))) =
      (∑ j ∈ Finset.range (K1 + 1), Q * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j))) +
        ∑ j ∈ Finset.range K1, a.choose (K1 - j - 1) * r.choose j * Q ^ (K1 - j) := by
    rw [Finset.sum_range_succ (n := K1), Finset.sum_range_succ (n := K1)]
    have hsplit :
        ∑ j ∈ Finset.range K1,
          ((a + 1).choose (K1 - j) * r.choose j * Q ^ (K1 - j) +
            (Q - 1) * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j))) =
        (∑ j ∈ Finset.range K1, Q * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j))) +
          ∑ j ∈ Finset.range K1, a.choose (K1 - j - 1) * r.choose j * Q ^ (K1 - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < K1 := Finset.mem_range.1 hj
      have hsub : K1 - j = (K1 - j - 1) + 1 := by omega
      have hch : (a + 1).choose (K1 - j) = a.choose (K1 - j - 1) + a.choose (K1 - j) := by
        conv_lhs => rw [hsub]
        rw [Nat.choose_succ_succ]
        congr 1; exact congrArg a.choose (by omega)
      rw [hch]
      have hQ1 : Q - 1 + 1 = Q := Nat.sub_add_cancel hQ
      calc (a.choose (K1 - j - 1) + a.choose (K1 - j)) * r.choose j * Q ^ (K1 - j) +
            (Q - 1) * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j))
          = (Q - 1 + 1) * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j)) +
            a.choose (K1 - j - 1) * r.choose j * Q ^ (K1 - j) := by ring
        _ = Q * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j)) +
            a.choose (K1 - j - 1) * r.choose j * Q ^ (K1 - j) := by rw [hQ1]
    rw [hsplit]
    simp only [Nat.sub_self, Nat.choose_zero_right, one_mul, pow_zero, mul_one]
    have hQ1 : Q - 1 + 1 = Q := Nat.sub_add_cancel hQ
    have hlast : r.choose K1 + (Q - 1) * r.choose K1 = Q * r.choose K1 := by
      calc r.choose K1 + (Q - 1) * r.choose K1 = (Q - 1 + 1) * r.choose K1 := by ring
        _ = Q * r.choose K1 := by rw [hQ1]
    omega
  have hrhs :
      ∑ j ∈ Finset.range (K1 + 1), Q * (a.choose (K1 - j) * (r + 1).choose j * Q ^ (K1 - j)) =
      (∑ j ∈ Finset.range (K1 + 1), Q * (a.choose (K1 - j) * r.choose j * Q ^ (K1 - j))) +
        ∑ j ∈ Finset.range K1, a.choose (K1 - j - 1) * r.choose j * Q ^ (K1 - j) := by
    rw [Finset.sum_range_succ' (n := K1), Finset.sum_range_succ' (n := K1)]
    have hshift :
        ∑ j ∈ Finset.range K1,
          Q * (a.choose (K1 - (j + 1)) * (r + 1).choose (j + 1) * Q ^ (K1 - (j + 1))) =
        (∑ j ∈ Finset.range K1,
          Q * (a.choose (K1 - (j + 1)) * r.choose (j + 1) * Q ^ (K1 - (j + 1)))) +
        ∑ j ∈ Finset.range K1, a.choose (K1 - j - 1) * r.choose j * Q ^ (K1 - j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjlt : j < K1 := Finset.mem_range.1 hj
      have hsub1 : K1 - (j + 1) = K1 - j - 1 := by omega
      have hsub2 : K1 - j = (K1 - (j + 1)) + 1 := by omega
      rw [Nat.choose_succ_succ]
      have hpow : Q ^ (K1 - j) = Q * Q ^ (K1 - (j + 1)) := by rw [hsub2, pow_succ']
      rw [hpow, hsub1]
      ring
    rw [hshift]
    simp only [Nat.sub_zero, Nat.choose_zero_right, mul_one]
    omega
  rw [hlhs, hrhs]

/-! ### Part 4: Clause Survival Martingale, `bigNum`, `smallNum`, and Greedy Finder -/

/-- Whether literal `l` is already decided by `ρ` and is NOT falsified (either free or true). -/
@[expose] def litAliveOrSat (ρ : List (Option Bool)) (l : Lit) : Bool :=
  decide (l.1 < ρ.length) &&
    match ρ.getD l.1 none with
    | none => true
    | some b => b == l.2

/-- Exact pure-`ℕ` scaled survival numerator `(2 * Q)^K · Pr[c not falsified | ρ]`. -/
@[expose] def clauseSurvNum (Q K : ℕ) (ρ : List (Option Bool)) (c : Clause) : ℕ :=
  if c.any (litAliveOrSat ρ) then (2 * Q) ^ K
  else
    let u := c.countP fun l => decide (ρ.length ≤ l.1)
    (2 * Q) ^ K - (Q - 1) ^ u * (2 * Q) ^ (K - u)

/-- Exact pure-`ℕ` scaled survival numerator for a pairwise-disjoint clause list `D`. -/
@[expose] def bigNum (Q K : ℕ) (ρ : List (Option Bool)) (D : List Clause) : ℕ :=
  D.foldl (fun acc c => acc * clauseSurvNum Q K ρ c) 1

/-- Exact pure-`ℕ` scaled `K1`-th binomial moment for a hitting set `U`. -/
@[expose] def smallNum (Q K1 : ℕ) (ρ : List (Option Bool)) (U : List ℕ) : ℕ :=
  let a := U.countP fun v => decide (v < ρ.length) && (ρ.getD v (some false)).isNone
  let r := U.countP fun v => decide (ρ.length ≤ v)
  binomMoment Q K1 a r

private theorem foldl_mul_eq_prod {α : Type*} (l : List α) (f : α → ℕ) (init : ℕ) :
    l.foldl (fun acc x => acc * f x) init = init * (l.map f).prod := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp [ih, mul_assoc]

theorem bigNum_eq_prod (Q K : ℕ) (ρ : List (Option Bool)) (D : List Clause) :
    bigNum Q K ρ D = (D.map (clauseSurvNum Q K ρ)).prod := by
  simpa [bigNum] using foldl_mul_eq_prod D (clauseSurvNum Q K ρ) 1

theorem clauseSurvNum_le (Q K : ℕ) (ρ : List (Option Bool)) (c : Clause) :
    clauseSurvNum Q K ρ c ≤ (2 * Q) ^ K := by
  unfold clauseSurvNum
  split_ifs
  · exact le_rfl
  · exact Nat.sub_le _ _

private theorem getD_append_singleton {α : Type*} (l : List α) (x d : α) (i : ℕ) :
    (l ++ [x]).getD i d =
      if i < l.length then l.getD i d else if i = l.length then x else d := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
  split_ifs with hlt heq
  · rw [List.getElem?_append_left hlt]
  · subst heq
    rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero, Option.getD_some]
  · rw [List.getElem?_eq_none (by simp; omega), Option.getD_none]

private theorem litAliveOrSat_append (ρ : List (Option Bool)) (opt : Option Bool) (l : Lit) :
    litAliveOrSat (ρ ++ [opt]) l =
      if l.1 < ρ.length then litAliveOrSat ρ l
      else if l.1 = ρ.length then
        match opt with
        | none => true
        | some b => b == l.2
      else false := by
  unfold litAliveOrSat
  rw [List.length_append, List.length_singleton, getD_append_singleton]
  split_ifs with hlt heq
  · have h1 : l.1 < ρ.length + 1 := by omega
    simp [hlt, h1]
  · have h1 : l.1 < ρ.length + 1 := by omega
    simp [h1]
  · have h1 : ¬ l.1 < ρ.length + 1 := by omega
    simp [h1]

private theorem countP_ge_append (ρ : List (Option Bool)) (opt : Option Bool) (c : Clause)
    (hnd : (c.map Prod.fst).Nodup) :
    (c.countP fun l => decide ((ρ ++ [opt]).length ≤ l.1)) =
      if c.any (fun l => l.1 == ρ.length) then
        (c.countP fun l => decide (ρ.length ≤ l.1)) - 1
      else c.countP fun l => decide (ρ.length ≤ l.1) := by
  rw [List.length_append, List.length_singleton]
  induction c with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases hnd with ⟨hnotmem, hnd_tl⟩
    have hnot_eq : ∀ l ∈ tl, l.1 ≠ a.1 := fun l hl h => hnotmem ⟨l, hl, h⟩
    by_cases ha : a.1 = ρ.length
    · have htl_none : tl.any (fun l => l.1 == ρ.length) = false := by
        simp only [List.any_eq_false, beq_iff_eq]
        intro l hl heq; exact hnot_eq l hl (heq.trans ha.symm)
      have hih := ih hnd_tl
      simp only [htl_none, Bool.false_eq_true, ↓reduceIte] at hih
      simp only [List.countP_cons, List.any_cons, ha, beq_self_eq_true, Bool.true_or, ↓reduceIte,
        show ¬ ρ.length + 1 ≤ ρ.length by omega, decide_false, Bool.false_eq_true,
        le_refl, decide_true, hih]
      omega
    · have ha_any : (a.1 == ρ.length) = false := beq_false_of_ne ha
      have hih := ih hnd_tl
      have hge_iff : (ρ.length + 1 ≤ a.1) ↔ (ρ.length ≤ a.1) := by omega
      simp only [List.countP_cons, List.any_cons, ha_any, Bool.false_or, hge_iff]
      by_cases htl_any : tl.any (fun l => l.1 == ρ.length) = true
      · simp only [htl_any, ↓reduceIte] at hih ⊢
        have hpos : 0 < tl.countP fun l => decide (ρ.length ≤ l.1) := by
          simp only [List.any_eq_true, beq_iff_eq] at htl_any
          rcases htl_any with ⟨l, hl, hle⟩
          exact List.countP_pos_iff.2 ⟨l, hl, by simp [hle]⟩
        rw [hih]
        by_cases h1 : ρ.length ≤ a.1 <;>
          simp only [h1, decide_true, decide_false, ↓reduceIte] <;> omega
      · simp only [htl_any, Bool.false_eq_true, ↓reduceIte] at hih ⊢
        rw [hih]

/-- Exact 1-step martingale identity for a single valid clause `c`. -/
theorem clauseSurvNum_martingale (Q K M : ℕ) (hQ : 1 ≤ Q) (ρ : List (Option Bool)) (c : Clause)
    (hvalid : ClauseValid M K c) :
    2 * clauseSurvNum Q K (ρ ++ [none]) c +
      (Q - 1) * clauseSurvNum Q K (ρ ++ [some false]) c +
      (Q - 1) * clauseSurvNum Q K (ρ ++ [some true]) c =
    (2 * Q) * clauseSurvNum Q K ρ c := by
  have hQsum : 2 + (Q - 1) + (Q - 1) = 2 * Q := by omega
  by_cases hpres : c.any (fun l => l.1 == ρ.length) = true
  · by_cases halive : c.any (litAliveOrSat ρ) = true
    · have hkeep (opt : Option Bool) : c.any (litAliveOrSat (ρ ++ [opt])) = true := by
        simp only [List.any_eq_true] at halive ⊢
        rcases halive with ⟨l, hl, hlit⟩
        refine ⟨l, hl, ?_⟩
        have hlt : l.1 < ρ.length := by
          simp only [litAliveOrSat, Bool.and_eq_true, decide_eq_true_eq] at hlit; exact hlit.1
        rw [litAliveOrSat_append]; simp only [hlt, ↓reduceIte]; exact hlit
      simp only [clauseSurvNum, halive, hkeep, ↓reduceIte]
      calc 2 * (2 * Q) ^ K + (Q - 1) * (2 * Q) ^ K + (Q - 1) * (2 * Q) ^ K
          = (2 + (Q - 1) + (Q - 1)) * (2 * Q) ^ K := by ring
        _ = 2 * Q * (2 * Q) ^ K := by rw [hQsum]
    · simp only [Bool.not_eq_true] at halive
      have hpres' := hpres
      simp only [List.any_eq_true, beq_iff_eq] at hpres'
      rcases hpres' with ⟨l₀, hl₀, hl₀_eq⟩
      have huniq : ∀ l ∈ c, l.1 = ρ.length → l = l₀ := by
        intro l hl heq
        have hnd := hvalid.1
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hl₀
        have hij : i = j := by
          have hinj := List.nodup_iff_injective_getElem.1 hnd
          have hfin : (⟨i, by simp [hi]⟩ : Fin (c.map Prod.fst).length) = ⟨j, by simp [hj]⟩ :=
            hinj (by simp [heq, hl₀_eq])
          exact Fin.mk.inj hfin
        subst hij; rfl
      have halive_none : c.any (litAliveOrSat (ρ ++ [none])) = true := by
        simp only [List.any_eq_true]
        refine ⟨l₀, hl₀, ?_⟩
        rw [litAliveOrSat_append]; simp only [hl₀_eq, lt_irrefl, ↓reduceIte]
      have halive_sat : c.any (litAliveOrSat (ρ ++ [some l₀.2])) = true := by
        simp only [List.any_eq_true]
        refine ⟨l₀, hl₀, ?_⟩
        rw [litAliveOrSat_append]
        simp only [hl₀_eq, lt_irrefl, ↓reduceIte, beq_self_eq_true]
      have halive_fal : c.any (litAliveOrSat (ρ ++ [some (!l₀.2)])) = false := by
        simp only [List.any_eq_false] at halive ⊢
        intro l hl
        rw [litAliveOrSat_append]
        split_ifs with hlt heq
        · exact halive l hl
        · have heql := huniq l hl heq
          subst heql; cases l.2 <;> simp
        · simp
      set u := c.countP fun l => decide (ρ.length ≤ l.1)
      have hu_pos : 1 ≤ u := by
        have : 0 < u := List.countP_pos_iff.2 ⟨l₀, hl₀, by simp [hl₀_eq]⟩
        omega
      have hu_le : u ≤ K := (List.countP_le_length ..).trans hvalid.2.1
      have hcu_fal : (c.countP fun l => decide ((ρ ++ [some (!l₀.2)]).length ≤ l.1)) = u - 1 := by
        rw [countP_ge_append _ _ _ hvalid.1]; simp only [hpres, ↓reduceIte]; rfl
      have hsurv_none : clauseSurvNum Q K (ρ ++ [none]) c = (2 * Q) ^ K := by
        simp [clauseSurvNum, halive_none]
      have hsurv_sat : clauseSurvNum Q K (ρ ++ [some l₀.2]) c = (2 * Q) ^ K := by
        simp [clauseSurvNum, halive_sat]
      have hsurv_fal : clauseSurvNum Q K (ρ ++ [some (!l₀.2)]) c =
          (2 * Q) ^ K - (Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1)) := by
        simp only [clauseSurvNum, halive_fal, Bool.false_eq_true, ↓reduceIte, hcu_fal]
      have hsurv_cur : clauseSurvNum Q K ρ c =
          (2 * Q) ^ K - (Q - 1) ^ u * (2 * Q) ^ (K - u) := by
        simp [clauseSurvNum, halive, u]
      have hpair :
          (Q - 1) * clauseSurvNum Q K (ρ ++ [some false]) c +
            (Q - 1) * clauseSurvNum Q K (ρ ++ [some true]) c =
          (Q - 1) * clauseSurvNum Q K (ρ ++ [some l₀.2]) c +
            (Q - 1) * clauseSurvNum Q K (ρ ++ [some (!l₀.2)]) c := by
        cases hlb : l₀.2 <;> simp [add_comm]
      rw [add_assoc, hpair, hsurv_none, hsurv_sat, hsurv_fal, hsurv_cur]
      have hle1 : (Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1)) ≤ (2 * Q) ^ K := by
        have hbase : (Q - 1) ^ (u - 1) ≤ (2 * Q) ^ (u - 1) := Nat.pow_le_pow_left (by omega) _
        calc (Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1))
            ≤ (2 * Q) ^ (u - 1) * (2 * Q) ^ (K - (u - 1)) := Nat.mul_le_mul_right _ hbase
          _ = (2 * Q) ^ ((u - 1) + (K - (u - 1))) := (pow_add _ _ _).symm
          _ = (2 * Q) ^ K := by congr 1; omega
      have hle2 : (Q - 1) ^ u * (2 * Q) ^ (K - u) ≤ (2 * Q) ^ K := by
        have hbase : (Q - 1) ^ u ≤ (2 * Q) ^ u := Nat.pow_le_pow_left (by omega) _
        calc (Q - 1) ^ u * (2 * Q) ^ (K - u)
            ≤ (2 * Q) ^ u * (2 * Q) ^ (K - u) := Nat.mul_le_mul_right _ hbase
          _ = (2 * Q) ^ (u + (K - u)) := (pow_add _ _ _).symm
          _ = (2 * Q) ^ K := by congr 1; omega
      have hprod_eq :
          (Q - 1) * ((Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1))) =
            2 * Q * ((Q - 1) ^ u * (2 * Q) ^ (K - u)) := by
        have hu1 : (Q - 1) ^ u = (Q - 1) * (Q - 1) ^ (u - 1) := by
          conv_lhs => rw [show u = (u - 1) + 1 by omega, pow_succ']
        have hk1 : (2 * Q) ^ (K - (u - 1)) = (2 * Q) * (2 * Q) ^ (K - u) := by
          conv_lhs => rw [show K - (u - 1) = (K - u) + 1 by omega, pow_succ']
        rw [hu1, hk1]
        ring
      have hsub_lhs :
          (Q - 1) * ((2 * Q) ^ K - (Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1))) =
            (Q - 1) * (2 * Q) ^ K - (Q - 1) * ((Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1))) :=
        Nat.mul_sub_left_distrib _ _ _
      have hsub_rhs :
          2 * Q * ((2 * Q) ^ K - (Q - 1) ^ u * (2 * Q) ^ (K - u)) =
            2 * Q * (2 * Q) ^ K - 2 * Q * ((Q - 1) ^ u * (2 * Q) ^ (K - u)) :=
        Nat.mul_sub_left_distrib _ _ _
      rw [hsub_lhs, hsub_rhs, hprod_eq]
      have hmul_le1 : (Q - 1) * ((Q - 1) ^ (u - 1) * (2 * Q) ^ (K - (u - 1))) ≤
          (Q - 1) * (2 * Q) ^ K := Nat.mul_le_mul_left _ hle1
      rw [hprod_eq] at hmul_le1
      have htot : 2 * (2 * Q) ^ K + ((Q - 1) * (2 * Q) ^ K + (Q - 1) * (2 * Q) ^ K) =
          2 * Q * (2 * Q) ^ K := by
        calc 2 * (2 * Q) ^ K + ((Q - 1) * (2 * Q) ^ K + (Q - 1) * (2 * Q) ^ K)
            = (2 + (Q - 1) + (Q - 1)) * (2 * Q) ^ K := by ring
          _ = 2 * Q * (2 * Q) ^ K := by rw [hQsum]
      omega
  · simp only [Bool.not_eq_true] at hpres
    have hsame (opt : Option Bool) : clauseSurvNum Q K (ρ ++ [opt]) c = clauseSurvNum Q K ρ c := by
      have hany : c.any (litAliveOrSat (ρ ++ [opt])) = c.any (litAliveOrSat ρ) := by
        rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
        refine ⟨fun ⟨l, hl, hlit⟩ => ?_, fun ⟨l, hl, hlit⟩ => ?_⟩
        · have hne : l.1 ≠ ρ.length := by
            simp only [List.any_eq_false, beq_iff_eq] at hpres; exact hpres l hl
          rw [litAliveOrSat_append] at hlit
          simp only [hne, ↓reduceIte] at hlit
          split_ifs at hlit with hlt
          exact ⟨l, hl, hlit⟩
        · have hlt : l.1 < ρ.length := by
            simp only [litAliveOrSat, Bool.and_eq_true, decide_eq_true_eq] at hlit; exact hlit.1
          refine ⟨l, hl, ?_⟩
          rw [litAliveOrSat_append]; simp only [hlt, ↓reduceIte]; exact hlit
      have hcnt : (c.countP fun l => decide ((ρ ++ [opt]).length ≤ l.1)) =
          c.countP fun l => decide (ρ.length ≤ l.1) := by
        rw [countP_ge_append _ _ _ hvalid.1]; simp only [hpres, Bool.false_eq_true, ↓reduceIte]
      simp only [clauseSurvNum, hany, hcnt]
    rw [hsame, hsame, hsame]
    calc 2 * clauseSurvNum Q K ρ c + (Q - 1) * clauseSurvNum Q K ρ c +
          (Q - 1) * clauseSurvNum Q K ρ c
        = (2 + (Q - 1) + (Q - 1)) * clauseSurvNum Q K ρ c := by ring
      _ = 2 * Q * clauseSurvNum Q K ρ c := by rw [hQsum]

private theorem clauseSurvNum_eq_of_not_mem (Q K M : ℕ) (ρ : List (Option Bool))
    (opt : Option Bool) (c : Clause) (hvalid : ClauseValid M K c)
    (hnot : ∀ l ∈ c, l.1 ≠ ρ.length) :
    clauseSurvNum Q K (ρ ++ [opt]) c = clauseSurvNum Q K ρ c := by
  have hpres : c.any (fun l => l.1 == ρ.length) = false := by
    simp only [List.any_eq_false, beq_iff_eq]; exact hnot
  have hany : c.any (litAliveOrSat (ρ ++ [opt])) = c.any (litAliveOrSat ρ) := by
    rw [Bool.eq_iff_iff]; simp only [List.any_eq_true]
    refine ⟨fun ⟨l, hl, hlit⟩ => ?_, fun ⟨l, hl, hlit⟩ => ?_⟩
    · rw [litAliveOrSat_append] at hlit
      simp only [hnot l hl, ↓reduceIte] at hlit
      split_ifs at hlit with hlt
      exact ⟨l, hl, hlit⟩
    · have hlt : l.1 < ρ.length := by
        simp only [litAliveOrSat, Bool.and_eq_true, decide_eq_true_eq] at hlit; exact hlit.1
      refine ⟨l, hl, ?_⟩
      rw [litAliveOrSat_append]; simp only [hlt, ↓reduceIte]; exact hlit
  have hcnt : (c.countP fun l => decide ((ρ ++ [opt]).length ≤ l.1)) =
      c.countP fun l => decide (ρ.length ≤ l.1) := by
    rw [countP_ge_append _ _ _ hvalid.1]; simp only [hpres, Bool.false_eq_true, ↓reduceIte]
  simp only [clauseSurvNum, hany, hcnt]

/-- Exact 1-step martingale identity for `bigNum` on a pairwise variable-disjoint list `D`. -/
theorem bigNum_martingale (Q K M : ℕ) (hQ : 1 ≤ Q) (ρ : List (Option Bool)) (D : List Clause)
    (hdisj : D.Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1)
    (hvalid : ∀ c ∈ D, ClauseValid M K c) :
    2 * bigNum Q K (ρ ++ [none]) D +
      (Q - 1) * bigNum Q K (ρ ++ [some false]) D +
      (Q - 1) * bigNum Q K (ρ ++ [some true]) D =
    (2 * Q) * bigNum Q K ρ D := by
  rw [bigNum_eq_prod, bigNum_eq_prod, bigNum_eq_prod, bigNum_eq_prod]
  induction D with
  | nil =>
    simp only [List.map_nil, List.prod_nil, mul_one]
    omega
  | cons c tl ih =>
    simp only [List.pairwise_cons] at hdisj
    rcases hdisj with ⟨hhead, hdisj_tl⟩
    have hc_val : ClauseValid M K c := hvalid c (List.mem_cons_self ..)
    have htl_val : ∀ d ∈ tl, ClauseValid M K d := fun d hd => hvalid d (List.mem_cons_of_mem _ hd)
    simp only [List.map_cons, List.prod_cons]
    by_cases hmem : ∃ l ∈ c, l.1 = ρ.length
    · rcases hmem with ⟨l₀, hl₀, hl₀_eq⟩
      have htl_eq (opt : Option Bool) :
          (tl.map (clauseSurvNum Q K (ρ ++ [opt]))).prod = (tl.map (clauseSurvNum Q K ρ)).prod := by
        congr 1
        refine List.map_congr_left fun d hd => ?_
        exact clauseSurvNum_eq_of_not_mem Q K M ρ opt d (htl_val d hd)
          fun l hl h => hhead d hd l₀ hl₀ l hl (hl₀_eq.trans h.symm)
      rw [htl_eq none, htl_eq (some false), htl_eq (some true)]
      have hcm := clauseSurvNum_martingale Q K M hQ ρ c hc_val
      calc 2 * (clauseSurvNum Q K (ρ ++ [none]) c * (tl.map (clauseSurvNum Q K ρ)).prod) +
            (Q - 1) * (clauseSurvNum Q K (ρ ++ [some false]) c *
              (tl.map (clauseSurvNum Q K ρ)).prod) +
            (Q - 1) * (clauseSurvNum Q K (ρ ++ [some true]) c *
              (tl.map (clauseSurvNum Q K ρ)).prod)
          = (2 * clauseSurvNum Q K (ρ ++ [none]) c +
              (Q - 1) * clauseSurvNum Q K (ρ ++ [some false]) c +
              (Q - 1) * clauseSurvNum Q K (ρ ++ [some true]) c) *
              (tl.map (clauseSurvNum Q K ρ)).prod := by ring
        _ = (2 * Q * clauseSurvNum Q K ρ c) * (tl.map (clauseSurvNum Q K ρ)).prod := by rw [hcm]
        _ = 2 * Q * (clauseSurvNum Q K ρ c * (tl.map (clauseSurvNum Q K ρ)).prod) := by ring
    · push Not at hmem
      have hc_eq (opt : Option Bool) :
          clauseSurvNum Q K (ρ ++ [opt]) c = clauseSurvNum Q K ρ c :=
        clauseSurvNum_eq_of_not_mem Q K M ρ opt c hc_val hmem
      rw [hc_eq none, hc_eq (some false), hc_eq (some true)]
      have hih := ih hdisj_tl htl_val
      calc 2 * (clauseSurvNum Q K ρ c * (tl.map (clauseSurvNum Q K (ρ ++ [none]))).prod) +
            (Q - 1) * (clauseSurvNum Q K ρ c *
              (tl.map (clauseSurvNum Q K (ρ ++ [some false]))).prod) +
            (Q - 1) * (clauseSurvNum Q K ρ c *
              (tl.map (clauseSurvNum Q K (ρ ++ [some true]))).prod)
          = clauseSurvNum Q K ρ c *
              (2 * (tl.map (clauseSurvNum Q K (ρ ++ [none]))).prod +
                (Q - 1) * (tl.map (clauseSurvNum Q K (ρ ++ [some false]))).prod +
                (Q - 1) * (tl.map (clauseSurvNum Q K (ρ ++ [some true]))).prod) := by ring
        _ = clauseSurvNum Q K ρ c * (2 * Q * (tl.map (clauseSurvNum Q K ρ)).prod) := by rw [hih]
        _ = 2 * Q * (clauseSurvNum Q K ρ c * (tl.map (clauseSurvNum Q K ρ)).prod) := by ring

private theorem countP_small_append (ρ : List (Option Bool)) (opt : Option Bool) (U : List ℕ)
    (hnd : U.Nodup) :
    (U.countP fun v => decide (v < (ρ ++ [opt]).length) &&
      ((ρ ++ [opt]).getD v (some false)).isNone) =
      (U.countP fun v => decide (v < ρ.length) && (ρ.getD v (some false)).isNone) +
        (if ρ.length ∈ U ∧ opt.isNone then 1 else 0) ∧
    (U.countP fun v => decide ((ρ ++ [opt]).length ≤ v)) =
      (U.countP fun v => decide (ρ.length ≤ v)) - (if ρ.length ∈ U then 1 else 0) := by
  rw [List.length_append, List.length_singleton]
  induction U with
  | nil => simp
  | cons u tl ih =>
    simp only [List.nodup_cons] at hnd
    rcases hnd with ⟨hnotmem, hnd_tl⟩
    obtain ⟨ih1, ih2⟩ := ih hnd_tl
    by_cases hu : u = ρ.length
    · subst hu
      have htl_not : ρ.length ∉ tl := hnotmem
      simp only [htl_not, false_and, ↓reduceIte, add_zero, Nat.sub_zero] at ih1 ih2
      have hget : (ρ ++ [opt]).getD ρ.length (some false) = opt := by
        rw [getD_append_singleton]; simp only [lt_irrefl, ↓reduceIte]
      simp only [List.countP_cons, List.mem_cons, true_or, true_and, hget,
        lt_add_one, decide_true, Bool.true_and, lt_irrefl, decide_false, Bool.false_and,
        show ¬ ρ.length + 1 ≤ ρ.length by omega, le_refl, ih1, ih2]
      cases opt <;> simp
    · have hget_iff :
          (decide (u < ρ.length + 1) && ((ρ ++ [opt]).getD u (some false)).isNone) =
          (decide (u < ρ.length) && (ρ.getD u (some false)).isNone) := by
        rw [getD_append_singleton]
        by_cases hlt : u < ρ.length
        · simp [hlt, show u < ρ.length + 1 by omega]
        · simp [hlt, hu, show ¬ u < ρ.length + 1 by omega]
      have hge_iff : (ρ.length + 1 ≤ u) ↔ (ρ.length ≤ u) := by omega
      have hmem_iff : (ρ.length ∈ u :: tl) ↔ (ρ.length ∈ tl) := by
        simp [Ne.symm hu]
      simp only [List.countP_cons, hget_iff, hge_iff, hmem_iff, ih1, ih2]
      constructor
      · split_ifs <;> omega
      · by_cases hmt : ρ.length ∈ tl
        · have hpos : 0 < tl.countP fun v => decide (ρ.length ≤ v) :=
            List.countP_pos_iff.2 ⟨ρ.length, hmt, by simp⟩
          simp only [hmt, ↓reduceIte]
          split_ifs <;> omega
        · simp [hmt]

/-- Exact 1-step martingale identity for `smallNum` on a nodup hitting set `U`. -/
theorem smallNum_martingale (Q K1 : ℕ) (hQ : 1 ≤ Q) (ρ : List (Option Bool)) (U : List ℕ)
    (hnd : U.Nodup) :
    2 * smallNum Q K1 (ρ ++ [none]) U +
      (Q - 1) * smallNum Q K1 (ρ ++ [some false]) U +
      (Q - 1) * smallNum Q K1 (ρ ++ [some true]) U =
    (2 * Q) * smallNum Q K1 ρ U := by
  unfold smallNum
  obtain ⟨ha_n, hr_n⟩ := countP_small_append ρ none U hnd
  obtain ⟨ha_f, hr_f⟩ := countP_small_append ρ (some false) U hnd
  obtain ⟨ha_t, hr_t⟩ := countP_small_append ρ (some true) U hnd
  rw [ha_n, hr_n, ha_f, hr_f, ha_t, hr_t]
  set a := U.countP fun v => decide (v < ρ.length) && (ρ.getD v (some false)).isNone
  set r := U.countP fun v => decide (ρ.length ≤ v)
  by_cases hmem : ρ.length ∈ U
  · have hr_pos : 1 ≤ r := by
      have : 0 < r := List.countP_pos_iff.2 ⟨ρ.length, hmem, by simp⟩
      omega
    have hr_eq : r = (r - 1) + 1 := by omega
    simp only [hmem, Option.isNone_none, Option.isNone_some, Bool.false_eq_true, and_true,
      and_false, ↓reduceIte, add_zero]
    have hm := binomMoment_martingale Q K1 a (r - 1) hQ
    rw [← hr_eq] at hm
    linarith
  · simp only [hmem, false_and, ↓reduceIte, add_zero, Nat.sub_zero]
    have hQsum : 2 + (Q - 1) + (Q - 1) = 2 * Q := by omega
    calc 2 * binomMoment Q K1 a r + (Q - 1) * binomMoment Q K1 a r +
          (Q - 1) * binomMoment Q K1 a r
        = (2 + (Q - 1) + (Q - 1)) * binomMoment Q K1 a r := by ring
      _ = 2 * Q * binomMoment Q K1 a r := by rw [hQsum]

/-- Potential pair `(Good, Bad)` for the greedy derandomized restriction step. -/
@[expose] def restPotential (K K1 M Q D_big D_small : ℕ)
    (bigs : List (List Clause)) (smalls : List (List ℕ))
    (ρ : List (Option Bool)) : ℕ × ℕ :=
  let good := (Q * ρ.count none + (M - ρ.length)) * D_big * D_small
  let bigSum := (bigs.map (bigNum Q K ρ)).sum
  let smallSum := (smalls.map (smallNum Q K1 ρ)).sum
  let bad := 2 * M * Q * (bigSum * D_small + smallSum * D_big)
  (good, bad)

/-- Choose the best single-variable extension `none`, `some false`, or `some true` maximizing
`Good - Bad` (compared in pure `ℕ` as `g₁ + b₂ ≥ g₂ + b₁`). -/
@[expose] def greedyRestStep (K K1 M Q D_big D_small : ℕ)
    (bigs : List (List Clause)) (smalls : List (List ℕ))
    (ρ : List (Option Bool)) : List (Option Bool) :=
  let r0 := ρ ++ [none]
  let r1 := ρ ++ [some false]
  let r2 := ρ ++ [some true]
  let p0 := restPotential K K1 M Q D_big D_small bigs smalls r0
  let p1 := restPotential K K1 M Q D_big D_small bigs smalls r1
  let p2 := restPotential K K1 M Q D_big D_small bigs smalls r2
  let best01 := if p0.1 + p1.2 ≥ p1.1 + p0.2 then (r0, p0) else (r1, p1)
  if best01.2.1 + p2.2 ≥ p2.1 + best01.2.2 then best01.1 else r2

/-- Deterministic polynomial-time greedy restriction finder on `M` active variables `0 .. M - 1`
with inverse survival rate `Q`, disjoint-clause threshold `B`, CNF width `K`, and target
hitting-set bound `K1`. -/
@[expose] def findRestriction (K K1 M Q B : ℕ) (cnfs : List CNF) : List (Option Bool) :=
  let active := cnfs.filter fun φ => !φ.any List.isEmpty
  let disjs := active.map (greedyDisjoint B)
  let bigs := disjs.filter fun D => decide (D.length = B)
  let smalls := (disjs.filter fun D => decide (D.length < B)).map hittingVars
  let D_big := (2 * Q) ^ (K * B)
  let D_small := Q ^ K1
  (List.replicate M true).foldl
    (fun ρ _ => greedyRestStep K K1 M Q D_big D_small bigs smalls ρ) []

theorem clausesDisjoint_eq (c₁ c₂ : Clause) :
    clausesDisjoint c₁ c₂ = c₁.all fun l₁ => c₂.all fun l₂ => decide (l₁.1 ≠ l₂.1) := rfl

theorem greedyDisjoint_eq (B : ℕ) (φ : CNF) :
    greedyDisjoint B φ = φ.foldl
      (fun D c => if D.length < B && D.all (clausesDisjoint c) then D ++ [c] else D) [] := rfl

theorem hittingVars_eq (D : List Clause) :
    hittingVars D = (D.flatMap fun c => c.map Prod.fst).foldl
      (fun U v => if U.any (· == v) then U else U ++ [v]) [] := rfl

theorem pascalStep_eq (K1 : ℕ) (row : List ℕ) :
    pascalStep K1 row =
      1 :: (List.range K1).map fun j => row.getD j 0 + row.getD (j + 1) 0 := rfl

theorem pascalRow_eq (K1 n : ℕ) :
    pascalRow K1 n = (pascalStep K1)^[n] (1 :: List.replicate K1 0) := rfl

theorem binomMoment_eq (Q K1 a r : ℕ) :
    binomMoment Q K1 a r = ((List.range (K1 + 1)).map fun j =>
      (pascalRow K1 a).getD (K1 - j) 0 * (pascalRow K1 r).getD j 0 * Q ^ (K1 - j)).sum := rfl

theorem litAliveOrSat_eq (ρ : List (Option Bool)) (l : Lit) :
    litAliveOrSat ρ l = (decide (l.1 < ρ.length) &&
      match ρ.getD l.1 none with | none => true | some b => b == l.2) := rfl

theorem clauseSurvNum_eq (Q K : ℕ) (ρ : List (Option Bool)) (c : Clause) :
    clauseSurvNum Q K ρ c =
      if c.any (litAliveOrSat ρ) then (2 * Q) ^ K
      else let u := c.countP fun l => decide (ρ.length ≤ l.1)
        (2 * Q) ^ K - (Q - 1) ^ u * (2 * Q) ^ (K - u) := rfl

theorem bigNum_eq (Q K : ℕ) (ρ : List (Option Bool)) (D : List Clause) :
    bigNum Q K ρ D = D.foldl (fun acc c => acc * clauseSurvNum Q K ρ c) 1 := rfl

theorem restPotential_eq (K K1 M Q D_big D_small : ℕ)
    (bigs : List (List Clause)) (smalls : List (List ℕ)) (ρ : List (Option Bool)) :
    restPotential K K1 M Q D_big D_small bigs smalls ρ =
      ((Q * ρ.count none + (M - ρ.length)) * D_big * D_small,
        2 * M * Q * ((bigs.map (bigNum Q K ρ)).sum * D_small +
          (smalls.map (smallNum Q K1 ρ)).sum * D_big)) := rfl

theorem greedyRestStep_eq (K K1 M Q D_big D_small : ℕ)
    (bigs : List (List Clause)) (smalls : List (List ℕ)) (ρ : List (Option Bool)) :
    greedyRestStep K K1 M Q D_big D_small bigs smalls ρ =
      let r0 := ρ ++ [none]; let r1 := ρ ++ [some false]; let r2 := ρ ++ [some true]
      let p0 := restPotential K K1 M Q D_big D_small bigs smalls r0
      let p1 := restPotential K K1 M Q D_big D_small bigs smalls r1
      let p2 := restPotential K K1 M Q D_big D_small bigs smalls r2
      let best01 := if p0.1 + p1.2 ≥ p1.1 + p0.2 then (r0, p0) else (r1, p1)
      if best01.2.1 + p2.2 ≥ p2.1 + best01.2.2 then best01.1 else r2 := rfl

/-! ### Part 5: Soundness of `findRestriction` -/

private theorem sum_map_martingale {α : Type*} (l : List α)
    (f : List (Option Bool) → α → ℕ) (Q : ℕ) (ρ : List (Option Bool))
    (h : ∀ x ∈ l,
      2 * f (ρ ++ [none]) x + (Q - 1) * f (ρ ++ [some false]) x +
        (Q - 1) * f (ρ ++ [some true]) x = 2 * Q * f ρ x) :
    2 * (l.map (f (ρ ++ [none]))).sum +
      (Q - 1) * (l.map (f (ρ ++ [some false]))).sum +
      (Q - 1) * (l.map (f (ρ ++ [some true]))).sum =
    2 * Q * (l.map (f ρ)).sum := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp only [List.map_cons, List.sum_cons]
    linarith

private theorem greedyRestStep_preserves (K K1 M Q D_big D_small : ℕ) (hQ : 1 ≤ Q)
    (bigs : List (List Clause)) (smalls : List (List ℕ))
    (hbig : ∀ D ∈ bigs,
      (D.Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1) ∧
      ∀ c ∈ D, ClauseValid M K c)
    (hsmall : ∀ U ∈ smalls, U.Nodup)
    (ρ : List (Option Bool)) (hρ : ρ.length < M) :
    let ρ' := greedyRestStep K K1 M Q D_big D_small bigs smalls ρ
    let p := restPotential K K1 M Q D_big D_small bigs smalls ρ
    let p' := restPotential K K1 M Q D_big D_small bigs smalls ρ'
    ρ'.length = ρ.length + 1 ∧ p.1 + p'.2 ≤ p'.1 + p.2 := by
  dsimp only
  set r0 := ρ ++ [none]
  set r1 := ρ ++ [some false]
  set r2 := ρ ++ [some true]
  set p := restPotential K K1 M Q D_big D_small bigs smalls ρ
  set p0 := restPotential K K1 M Q D_big D_small bigs smalls r0
  set p1 := restPotential K K1 M Q D_big D_small bigs smalls r1
  set p2 := restPotential K K1 M Q D_big D_small bigs smalls r2
  have hgood_m : 2 * p0.1 + (Q - 1) * p1.1 + (Q - 1) * p2.1 = 2 * Q * p.1 := by
    simp only [p, p0, p1, p2, restPotential, r0, r1, r2, List.count_append, List.count_singleton,
      List.length_append, List.length_singleton, beq_self_eq_true, ↓reduceIte]
    have hne_f : (some false == (none : Option Bool)) = false := rfl
    have hne_t : (some true == (none : Option Bool)) = false := rfl
    simp only [hne_f, hne_t, Bool.false_eq_true, ↓reduceIte, add_zero]
    have hlin :
        2 * (Q * (ρ.count none + 1) + (M - (ρ.length + 1))) +
          (Q - 1) * (Q * ρ.count none + (M - (ρ.length + 1))) +
          (Q - 1) * (Q * ρ.count none + (M - (ρ.length + 1))) =
        2 * Q * (Q * ρ.count none + (M - ρ.length)) := by
      have hm1 : M - ρ.length = (M - (ρ.length + 1)) + 1 := by omega
      have hq1 : 2 + (Q - 1) + (Q - 1) = 2 * Q := by omega
      rw [hm1]
      calc 2 * (Q * (ρ.count none + 1) + (M - (ρ.length + 1))) +
            (Q - 1) * (Q * ρ.count none + (M - (ρ.length + 1))) +
            (Q - 1) * (Q * ρ.count none + (M - (ρ.length + 1)))
          = (2 + (Q - 1) + (Q - 1)) * (Q * ρ.count none + (M - (ρ.length + 1))) + 2 * Q := by ring
        _ = 2 * Q * (Q * ρ.count none + (M - (ρ.length + 1))) + 2 * Q := by rw [hq1]
        _ = 2 * Q * (Q * ρ.count none + (M - (ρ.length + 1) + 1)) := by ring
    calc 2 * ((Q * (ρ.count none + 1) + (M - (ρ.length + 1))) * D_big * D_small) +
          (Q - 1) * ((Q * ρ.count none + (M - (ρ.length + 1))) * D_big * D_small) +
          (Q - 1) * ((Q * ρ.count none + (M - (ρ.length + 1))) * D_big * D_small)
        = (2 * (Q * (ρ.count none + 1) + (M - (ρ.length + 1))) +
            (Q - 1) * (Q * ρ.count none + (M - (ρ.length + 1))) +
            (Q - 1) * (Q * ρ.count none + (M - (ρ.length + 1)))) * D_big * D_small := by ring
      _ = (2 * Q * (Q * ρ.count none + (M - ρ.length))) * D_big * D_small := by rw [hlin]
      _ = 2 * Q * ((Q * ρ.count none + (M - ρ.length)) * D_big * D_small) := by ring
  have hbad_m : 2 * p0.2 + (Q - 1) * p1.2 + (Q - 1) * p2.2 = 2 * Q * p.2 := by
    have hbm := sum_map_martingale bigs (bigNum Q K) Q ρ fun D hD =>
      bigNum_martingale Q K M hQ ρ D (hbig D hD).1 (hbig D hD).2
    have hsm := sum_map_martingale smalls (smallNum Q K1) Q ρ fun U hU =>
      smallNum_martingale Q K1 hQ ρ U (hsmall U hU)
    calc 2 * p0.2 + (Q - 1) * p1.2 + (Q - 1) * p2.2
        = 2 * M * Q * ((2 * (bigs.map (bigNum Q K r0)).sum +
            (Q - 1) * (bigs.map (bigNum Q K r1)).sum +
            (Q - 1) * (bigs.map (bigNum Q K r2)).sum) * D_small +
          (2 * (smalls.map (smallNum Q K1 r0)).sum +
            (Q - 1) * (smalls.map (smallNum Q K1 r1)).sum +
            (Q - 1) * (smalls.map (smallNum Q K1 r2)).sum) * D_big) := by
          simp only [p0, p1, p2, restPotential]; ring
      _ = 2 * M * Q * ((2 * Q * (bigs.map (bigNum Q K ρ)).sum) * D_small +
          (2 * Q * (smalls.map (smallNum Q K1 ρ)).sum) * D_big) := by
          simp only [r0, r1, r2, hbm, hsm]
      _ = 2 * Q * p.2 := by simp only [p, restPotential]; ring
  have hbest_ge : ∀ (p' : ℕ × ℕ),
      p0.1 + p'.2 ≤ p'.1 + p0.2 →
      p1.1 + p'.2 ≤ p'.1 + p1.2 →
      p2.1 + p'.2 ≤ p'.1 + p2.2 →
      p.1 + p'.2 ≤ p'.1 + p.2 := by
    intro p' h0 h1 h2
    have hsum : 2 * (p0.1 + p'.2) + (Q - 1) * (p1.1 + p'.2) + (Q - 1) * (p2.1 + p'.2) ≤
        2 * (p'.1 + p0.2) + (Q - 1) * (p'.1 + p1.2) + (Q - 1) * (p'.1 + p2.2) := by
      gcongr
    have hQsum : 2 + (Q - 1) + (Q - 1) = 2 * Q := by omega
    have hl : 2 * (p0.1 + p'.2) + (Q - 1) * (p1.1 + p'.2) + (Q - 1) * (p2.1 + p'.2) =
        2 * Q * (p.1 + p'.2) := by
      calc _ = (2 * p0.1 + (Q - 1) * p1.1 + (Q - 1) * p2.1) +
            (2 + (Q - 1) + (Q - 1)) * p'.2 := by ring
        _ = 2 * Q * p.1 + 2 * Q * p'.2 := by rw [hgood_m, hQsum]
        _ = 2 * Q * (p.1 + p'.2) := by ring
    have hr : 2 * (p'.1 + p0.2) + (Q - 1) * (p'.1 + p1.2) + (Q - 1) * (p'.1 + p2.2) =
        2 * Q * (p'.1 + p.2) := by
      calc _ = (2 + (Q - 1) + (Q - 1)) * p'.1 +
            (2 * p0.2 + (Q - 1) * p1.2 + (Q - 1) * p2.2) := by ring
        _ = 2 * Q * p'.1 + 2 * Q * p.2 := by rw [hbad_m, hQsum]
        _ = 2 * Q * (p'.1 + p.2) := by ring
    rw [hl, hr] at hsum
    exact Nat.le_of_mul_le_mul_left hsum (by omega)
  have hstep_eq : greedyRestStep K K1 M Q D_big D_small bigs smalls ρ =
      if (if p0.1 + p1.2 ≥ p1.1 + p0.2 then (r0, p0) else (r1, p1)).2.1 + p2.2 ≥
          p2.1 + (if p0.1 + p1.2 ≥ p1.1 + p0.2 then (r0, p0) else (r1, p1)).2.2
      then (if p0.1 + p1.2 ≥ p1.1 + p0.2 then (r0, p0) else (r1, p1)).1 else r2 := rfl
  rw [hstep_eq]
  by_cases h01 : p0.1 + p1.2 ≥ p1.1 + p0.2
  · simp only [h01, ↓reduceIte]
    by_cases h02 : p0.1 + p2.2 ≥ p2.1 + p0.2
    · simp only [h02, ↓reduceIte]
      exact ⟨by simp [r0], hbest_ge p0 le_rfl (by omega) (by omega)⟩
    · simp only [h02, ↓reduceIte]
      exact ⟨by simp [r2], hbest_ge p2 (by omega) (by omega) le_rfl⟩
  · simp only [h01, ↓reduceIte]
    by_cases h12 : p1.1 + p2.2 ≥ p2.1 + p1.2
    · simp only [h12, ↓reduceIte]
      exact ⟨by simp [r1], hbest_ge p1 (by omega) le_rfl (by omega)⟩
    · simp only [h12, ↓reduceIte]
      exact ⟨by simp [r2], hbest_ge p2 (by omega) (by omega) le_rfl⟩

private theorem clauseSurvNum_nil_bound (Q K : ℕ) (hQ : 3 ≤ Q) (c : Clause)
    (hle : c.length ≤ K) :
    3 ^ K * clauseSurvNum Q K [] c ≤ (3 ^ K - 1) * (2 * Q) ^ K := by
  have halive : c.any (litAliveOrSat []) = false := by
    simp [litAliveOrSat]
  have hcnt : (c.countP fun l => decide (0 ≤ l.1)) = c.length := by simp
  simp only [clauseSurvNum, halive, Bool.false_eq_true, ↓reduceIte, List.length_nil, hcnt]
  set w := c.length
  have h3Q : 2 * Q ≤ 3 * (Q - 1) := by omega
  have hpow1 : (2 * Q) ^ w ≤ 3 ^ w * (Q - 1) ^ w := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left h3Q w
  have hpow2 : (2 * Q) ^ K ≤ 3 ^ K * ((Q - 1) ^ w * (2 * Q) ^ (K - w)) := by
    have h3le : 3 ^ w ≤ 3 ^ K := Nat.pow_le_pow_right (by norm_num) hle
    calc (2 * Q) ^ K = (2 * Q) ^ w * (2 * Q) ^ (K - w) := by
          rw [← pow_add, Nat.add_sub_of_le hle]
      _ ≤ (3 ^ w * (Q - 1) ^ w) * (2 * Q) ^ (K - w) := Nat.mul_le_mul_right _ hpow1
      _ = 3 ^ w * ((Q - 1) ^ w * (2 * Q) ^ (K - w)) := by ring
      _ ≤ 3 ^ K * ((Q - 1) ^ w * (2 * Q) ^ (K - w)) := Nat.mul_le_mul_right _ h3le
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul, one_mul]
  exact Nat.sub_le_sub_left hpow2 _

private theorem bigNum_nil_bound (Q K B : ℕ) (hQ : 3 ≤ Q) (D : List Clause)
    (hDlen : D.length = B) (hDle : ∀ c ∈ D, c.length ≤ K) :
    (3 ^ K) ^ B * bigNum Q K [] D ≤ (3 ^ K - 1) ^ B * (2 * Q) ^ (K * B) := by
  rw [bigNum_eq_prod]
  induction D generalizing B with
  | nil =>
    simp only [List.length_nil] at hDlen
    subst hDlen; simp
  | cons c tl ih =>
    simp only [List.length_cons] at hDlen
    rcases B with _ | B'
    · omega
    · have htl_len : tl.length = B' := by omega
      have h1 := clauseSurvNum_nil_bound Q K hQ c (hDle c (List.mem_cons_self ..))
      have h2 := ih B' htl_len (fun d hd => hDle d (List.mem_cons_of_mem _ hd))
      simp only [List.map_cons, List.prod_cons, pow_succ', Nat.mul_succ, pow_add]
      calc 3 ^ K * (3 ^ K) ^ B' * (clauseSurvNum Q K [] c * (tl.map (clauseSurvNum Q K [])).prod)
          = (3 ^ K * clauseSurvNum Q K [] c) *
              ((3 ^ K) ^ B' * (tl.map (clauseSurvNum Q K [])).prod) := by ring
        _ ≤ ((3 ^ K - 1) * (2 * Q) ^ K) *
              ((3 ^ K - 1) ^ B' * (2 * Q) ^ (K * B')) := Nat.mul_le_mul h1 h2
        _ = (3 ^ K - 1) * (3 ^ K - 1) ^ B' * ((2 * Q) ^ (K * B') * (2 * Q) ^ K) := by ring

private theorem choose_le_pow_nat (n k : ℕ) : n.choose k ≤ n ^ k := by
  rw [Nat.choose_eq_descFactorial_div_factorial]
  exact (Nat.div_le_self _ _).trans (Nat.descFactorial_le_pow n k)

private theorem bigNum_final_eq_or_zero (Q K M : ℕ) (ρ : List (Option Bool)) (hρ : ρ.length = M)
    (D : List Clause) (hDval : ∀ c ∈ D, ∀ l ∈ c, l.1 < M) :
    (∃ c ∈ D, clauseFalsified ρ c = true) ∨ bigNum Q K ρ D = (2 * Q) ^ (K * D.length) := by
  by_cases hf : ∃ c ∈ D, clauseFalsified ρ c = true
  · exact Or.inl hf
  · right
    push Not at hf
    rw [bigNum_eq_prod]
    have hall : ∀ c ∈ D, clauseSurvNum Q K ρ c = (2 * Q) ^ K := by
      intro c hc
      have hnf := hf c hc
      rw [ne_eq, clauseFalsified, List.all_eq_true] at hnf
      push Not at hnf
      rcases hnf with ⟨l, hl, hnl⟩
      have halive : c.any (litAliveOrSat ρ) = true := by
        simp only [List.any_eq_true]
        refine ⟨l, hl, ?_⟩
        have hlt : l.1 < ρ.length := hρ ▸ hDval c hc l hl
        simp only [litAliveOrSat, hlt, decide_true, Bool.true_and]
        cases hget : ρ.getD l.1 none with
        | none => rfl
        | some b =>
          simp only [litFalsified, hget] at hnl
          cases b <;> cases h2 : l.2 <;> simp_all
      simp [clauseSurvNum, halive]
    have hmap : D.map (clauseSurvNum Q K ρ) = List.replicate D.length ((2 * Q) ^ K) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      have hi : i < D.length := by simpa using hi1
      simp only [List.getElem_map, List.getElem_replicate]
      exact hall D[i] (List.getElem_mem hi)
    rw [hmap, List.prod_replicate, ← pow_mul]

/-- Main soundness theorem for the deterministic restriction finder `findRestriction`. -/
theorem findRestriction_spec (K K1 M Q B : ℕ) (cnfs : List CNF)
    (hM : 1 ≤ M) (hQ : 3 ≤ Q)
    (hvalid : ∀ φ ∈ cnfs, CNFValid M K φ)
    (hbig_init : 8 * Q * cnfs.length * (3 ^ K - 1) ^ B < (3 ^ K) ^ B)
    (hsmall_init : 8 * Q * cnfs.length * (B * K) ^ K1 < Q ^ K1) :
    let ρ := findRestriction K K1 M Q B cnfs
    ρ.length = M ∧
    M < 2 * Q * ρ.count none ∧
    ∀ φ ∈ cnfs,
      φ.any (clauseFalsified ρ) = true ∨
      ((greedyDisjoint B φ).length < B ∧
        ((hittingVars (greedyDisjoint B φ)).filter fun v =>
          (ρ.getD v (some false)).isNone).length < K1) := by
  dsimp only [findRestriction]
  set active := cnfs.filter fun φ => !φ.any List.isEmpty
  set disjs := active.map (greedyDisjoint B)
  set bigs := disjs.filter fun D => decide (D.length = B)
  set smalls := (disjs.filter fun D => decide (D.length < B)).map hittingVars
  set D_big := (2 * Q) ^ (K * B)
  set D_small := Q ^ K1
  have hDbig_pos : 0 < D_big := Nat.pow_pos (by omega)
  have hDsmall_pos : 0 < D_small := Nat.pow_pos (by omega)
  have hbig_inv : ∀ D ∈ bigs,
      (D.Pairwise fun c₁ c₂ => ∀ l₁ ∈ c₁, ∀ l₂ ∈ c₂, l₁.1 ≠ l₂.1) ∧
      (∀ c ∈ D, ClauseValid M K c) ∧ D.length = B := by
    intro D hD
    simp only [bigs, disjs, active, List.mem_filter, List.mem_map, decide_eq_true_eq,
      Bool.not_eq_true', List.any_eq_false] at hD
    rcases hD with ⟨⟨φ, ⟨hφ, _⟩, rfl⟩, hlen⟩
    exact ⟨greedyDisjoint_pairwise_disjoint B φ,
      fun c hc => hvalid φ hφ c (greedyDisjoint_subset B φ c hc), hlen⟩
  have hsmall_inv : ∀ U ∈ smalls, U.Nodup ∧ U.length ≤ B * K ∧ ∀ v ∈ U, v < M := by
    intro U hU
    simp only [smalls, disjs, active, List.mem_map, List.mem_filter, decide_eq_true_eq] at hU
    rcases hU with ⟨D, ⟨⟨φ, ⟨hφ, _⟩, rfl⟩, _⟩, rfl⟩
    refine ⟨hittingVars_nodup _, ?_, fun v hv => ?_⟩
    · exact (hittingVars_length_le _ K fun c hc =>
        (hvalid φ hφ c (greedyDisjoint_subset B φ c hc)).2.1).trans
        (Nat.mul_le_mul_right K (greedyDisjoint_length_le B φ))
    · obtain ⟨c, hc, l, hl, rfl⟩ := (mem_hittingVars_iff _ _).1 hv
      exact (hvalid φ hφ c (greedyDisjoint_subset B φ c hc)).2.2 l hl
  -- Initial potential bounds at `ρ = []`
  have hbigs_len : bigs.length ≤ cnfs.length :=
    (List.length_filter_le _ _).trans ((List.length_map ..).trans_le (List.length_filter_le _ _))
  have hsmalls_len : smalls.length ≤ cnfs.length :=
    (List.length_map ..).trans_le ((List.length_filter_le _ _).trans
      ((List.length_map ..).trans_le (List.length_filter_le _ _)))
  have hbigSum0 : 8 * Q * (bigs.map (bigNum Q K [])).sum < D_big := by
    have hsum_le : (3 ^ K) ^ B * (bigs.map (bigNum Q K [])).sum ≤
        bigs.length * ((3 ^ K - 1) ^ B * D_big) := by
      have hmul : (3 ^ K) ^ B * (bigs.map (bigNum Q K [])).sum =
          (bigs.map fun D => (3 ^ K) ^ B * bigNum Q K [] D).sum := by
        rw [List.sum_map_mul_left]
      rw [hmul]
      have hbound : ∀ x ∈ bigs.map (fun D => (3 ^ K) ^ B * bigNum Q K [] D),
          x ≤ (3 ^ K - 1) ^ B * D_big := by
        intro x hx
        simp only [List.mem_map] at hx
        rcases hx with ⟨D, hD, rfl⟩
        obtain ⟨_, hval, hlen⟩ := hbig_inv D hD
        exact bigNum_nil_bound Q K B hQ D hlen fun c hc => (hval c hc).2.1
      have hle_sum := List.sum_le_length_nsmul _ ((3 ^ K - 1) ^ B * D_big) hbound
      simpa [smul_eq_mul] using hle_sum
    have hlt_mul : (3 ^ K) ^ B * (8 * Q * (bigs.map (bigNum Q K [])).sum) <
        (3 ^ K) ^ B * D_big := by
      calc (3 ^ K) ^ B * (8 * Q * (bigs.map (bigNum Q K [])).sum)
          = 8 * Q * ((3 ^ K) ^ B * (bigs.map (bigNum Q K [])).sum) := by ring
        _ ≤ 8 * Q * (bigs.length * ((3 ^ K - 1) ^ B * D_big)) := Nat.mul_le_mul_left _ hsum_le
        _ ≤ 8 * Q * (cnfs.length * ((3 ^ K - 1) ^ B * D_big)) := by gcongr
        _ = (8 * Q * cnfs.length * (3 ^ K - 1) ^ B) * D_big := by ring
        _ < (3 ^ K) ^ B * D_big := Nat.mul_lt_mul_of_pos_right hbig_init hDbig_pos
    exact Nat.lt_of_mul_lt_mul_left hlt_mul
  have hsmallSum0 : 8 * Q * (smalls.map (smallNum Q K1 [])).sum < D_small := by
    have hbound : ∀ x ∈ smalls.map (smallNum Q K1 []), x ≤ (B * K) ^ K1 := by
      intro x hx
      simp only [List.mem_map] at hx
      rcases hx with ⟨U, hU, rfl⟩
      simp only [smallNum, List.length_nil, Nat.not_lt_zero, decide_false, Bool.false_and,
        List.countP_false, Function.const_apply, Nat.zero_le, decide_true, List.countP_true,
        binomMoment_zero_left]
      exact (choose_le_pow_nat U.length K1).trans (Nat.pow_le_pow_left (hsmall_inv U hU).2.1 K1)
    have hsum_le : (smalls.map (smallNum Q K1 [])).sum ≤ smalls.length * (B * K) ^ K1 := by
      simpa [smul_eq_mul] using List.sum_le_length_nsmul _ ((B * K) ^ K1) hbound
    calc 8 * Q * (smalls.map (smallNum Q K1 [])).sum
        ≤ 8 * Q * (smalls.length * (B * K) ^ K1) := Nat.mul_le_mul_left _ hsum_le
      _ ≤ 8 * Q * (cnfs.length * (B * K) ^ K1) := by gcongr
      _ = 8 * Q * cnfs.length * (B * K) ^ K1 := by ring
      _ < D_small := hsmall_init
  -- Potential invariant preserved across all `M` greedy steps
  have hinit_gap :
      let p0 := restPotential K K1 M Q D_big D_small bigs smalls []
      2 * p0.2 + M * D_big * D_small < 2 * p0.1 := by
    simp only [restPotential, List.count_nil, mul_zero, List.length_nil, Nat.sub_zero, zero_add]
    set S := (bigs.map (bigNum Q K [])).sum * D_small + (smalls.map (smallNum Q K1 [])).sum * D_big
    have ha : 8 * Q * (bigs.map (bigNum Q K [])).sum * D_small < D_big * D_small :=
      Nat.mul_lt_mul_of_pos_right hbigSum0 hDsmall_pos
    have hb : 8 * Q * (smalls.map (smallNum Q K1 [])).sum * D_big < D_small * D_big :=
      Nat.mul_lt_mul_of_pos_right hsmallSum0 hDbig_pos
    have hab : 8 * Q * S < 2 * (D_big * D_small) := by
      calc 8 * Q * S = 8 * Q * (bigs.map (bigNum Q K [])).sum * D_small +
            8 * Q * (smalls.map (smallNum Q K1 [])).sum * D_big := by simp only [S]; ring
        _ < D_big * D_small + D_small * D_big := Nat.add_lt_add ha hb
        _ = 2 * (D_big * D_small) := by ring
    have h4 : 4 * Q * S < D_big * D_small := by
      have : 2 * (4 * Q * S) < 2 * (D_big * D_small) := by linarith
      exact Nat.lt_of_mul_lt_mul_left this
    have hMmul := Nat.mul_lt_mul_of_pos_left h4 hM
    have heq1 : 2 * (2 * M * Q * S) = M * (4 * Q * S) := by ring
    have heq2 : M * (D_big * D_small) = M * D_big * D_small := by ring
    linarith
  have hloop : ∀ k ≤ M,
      let ρk := (List.replicate k true).foldl
        (fun ρ _ => greedyRestStep K K1 M Q D_big D_small bigs smalls ρ) []
      let pk := restPotential K K1 M Q D_big D_small bigs smalls ρk
      ρk.length = k ∧ 2 * pk.2 + M * D_big * D_small < 2 * pk.1 := by
    intro k hk
    induction k with
    | zero => exact ⟨rfl, hinit_gap⟩
    | succ k ih =>
      obtain ⟨hlen_k, hgap_k⟩ := ih (by omega)
      rw [List.replicate_succ', List.foldl_append, List.foldl_cons, List.foldl_nil]
      set ρk := (List.replicate k true).foldl
        (fun ρ _ => greedyRestStep K K1 M Q D_big D_small bigs smalls ρ) []
      obtain ⟨hlen', hstep⟩ := greedyRestStep_preserves K K1 M Q D_big D_small (by omega)
        bigs smalls (fun D hD => ⟨(hbig_inv D hD).1, (hbig_inv D hD).2.1⟩)
        (fun U hU => (hsmall_inv U hU).1) ρk (by omega)
      exact ⟨by omega, by omega⟩
  obtain ⟨hρ_len, hρ_gap⟩ := hloop M le_rfl
  set ρ := (List.replicate M true).foldl
    (fun ρ _ => greedyRestStep K K1 M Q D_big D_small bigs smalls ρ) []
  simp only [restPotential, hρ_len, Nat.sub_self, add_zero] at hρ_gap
  have hcnt_le : ρ.count none ≤ M := hρ_len ▸ List.count_le_length ..
  have hfree : M < 2 * Q * ρ.count none := by
    have h1 : M * (D_big * D_small) = M * D_big * D_small := by ring
    have h2 : (2 * Q * ρ.count none) * (D_big * D_small) =
        2 * (Q * ρ.count none * D_big * D_small) := by ring
    have hlt : M * (D_big * D_small) < (2 * Q * ρ.count none) * (D_big * D_small) := by omega
    exact Nat.lt_of_mul_lt_mul_right hlt
  have hgood_le : 2 * (Q * ρ.count none * D_big * D_small) ≤ 2 * M * Q * D_big * D_small := by
    have h1 : Q * ρ.count none ≤ M * Q := by
      rw [Nat.mul_comm M Q]; exact Nat.mul_le_mul_left Q hcnt_le
    have h2 : 2 * (Q * ρ.count none) * (D_big * D_small) ≤ 2 * (M * Q) * (D_big * D_small) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 2 h1)
    have he1 : 2 * (Q * ρ.count none * D_big * D_small) =
        2 * (Q * ρ.count none) * (D_big * D_small) := by ring
    have he2 : 2 * M * Q * D_big * D_small = 2 * (M * Q) * (D_big * D_small) := by ring
    omega
  have hbig_zero : (bigs.map (bigNum Q K ρ)).sum < D_big := by
    have h2lt : (2 * M * Q * D_small) * (2 * (bigs.map (bigNum Q K ρ)).sum) <
        (2 * M * Q * D_small) * D_big := by
      have hexp : 2 * (2 * M * Q * ((bigs.map (bigNum Q K ρ)).sum * D_small +
          (smalls.map (smallNum Q K1 ρ)).sum * D_big)) =
          (2 * M * Q * D_small) * (2 * (bigs.map (bigNum Q K ρ)).sum) +
          (2 * M * Q * D_big) * (2 * (smalls.map (smallNum Q K1 ρ)).sum) := by ring
      have hrhs : (2 * M * Q * D_small) * D_big = 2 * M * Q * D_big * D_small := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h2lt
    omega
  have hsmall_zero : (smalls.map (smallNum Q K1 ρ)).sum < D_small := by
    have h2lt : (2 * M * Q * D_big) * (2 * (smalls.map (smallNum Q K1 ρ)).sum) <
        (2 * M * Q * D_big) * D_small := by
      have hexp : 2 * (2 * M * Q * ((bigs.map (bigNum Q K ρ)).sum * D_small +
          (smalls.map (smallNum Q K1 ρ)).sum * D_big)) =
          (2 * M * Q * D_small) * (2 * (bigs.map (bigNum Q K ρ)).sum) +
          (2 * M * Q * D_big) * (2 * (smalls.map (smallNum Q K1 ρ)).sum) := by ring
      have hrhs : (2 * M * Q * D_big) * D_small = 2 * M * Q * D_big * D_small := by ring
      omega
    have := Nat.lt_of_mul_lt_mul_left h2lt
    omega
  refine ⟨hρ_len, hfree, fun φ hφ => ?_⟩
  by_cases hempty : φ.any List.isEmpty = true
  · left
    simp only [List.any_eq_true] at hempty ⊢
    rcases hempty with ⟨c, hc, hce⟩
    cases c with
    | nil => exact ⟨[], hc, by simp [clauseFalsified]⟩
    | cons _ _ => simp at hce
  · simp only [Bool.not_eq_true] at hempty
    have hφ_act : φ ∈ active := List.mem_filter.2 ⟨hφ, by simp [hempty]⟩
    set D := greedyDisjoint B φ
    have hD_le : D.length ≤ B := greedyDisjoint_length_le B φ
    by_cases hDeq : D.length = B
    · left
      have hD_big : D ∈ bigs :=
        List.mem_filter.2 ⟨List.mem_map.2 ⟨φ, hφ_act, rfl⟩, by simp [hDeq]⟩
      have hbn_lt : bigNum Q K ρ D < D_big :=
        lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.2 ⟨D, hD_big, rfl⟩)) hbig_zero
      rcases bigNum_final_eq_or_zero Q K M ρ hρ_len D
        (fun c hc => (hvalid φ hφ c (greedyDisjoint_subset B φ c hc)).2.2) with hfal | heq
      · rcases hfal with ⟨c, hc, hcf⟩
        exact List.any_eq_true.2 ⟨c, greedyDisjoint_subset B φ c hc, hcf⟩
      · rw [hDeq] at heq; exfalso; exact hbn_lt.ne heq
    · right
      have hDlt : D.length < B := lt_of_le_of_ne hD_le hDeq
      refine ⟨hDlt, ?_⟩
      set U := hittingVars D
      have hU_small : U ∈ smalls :=
        List.mem_map.2 ⟨D, List.mem_filter.2 ⟨List.mem_map.2 ⟨φ, hφ_act, rfl⟩,
          by simp [hDlt]⟩, rfl⟩
      have hsn_lt : smallNum Q K1 ρ U < D_small :=
        lt_of_le_of_lt (List.le_sum_of_mem (List.mem_map.2 ⟨U, hU_small, rfl⟩)) hsmall_zero
      have hU_ltM : ∀ v ∈ U, v < M := (hsmall_inv U hU_small).2.2
      have hr0 : (U.countP fun v => decide (ρ.length ≤ v)) = 0 := by
        rw [List.countP_eq_zero]
        intro v hv; have := hU_ltM v hv; simp; omega
      have ha_eq : (U.countP fun v => decide (v < ρ.length) &&
          (ρ.getD v (some false)).isNone) =
          (U.filter fun v => (ρ.getD v (some false)).isNone).length := by
        rw [← List.countP_eq_length_filter]
        refine List.countP_congr fun v hv => ?_
        have hlt : v < ρ.length := hρ_len ▸ hU_ltM v hv
        simp [hlt]
      simp only [smallNum, hr0, ha_eq, binomMoment_zero_right] at hsn_lt
      by_contra hge; push Not at hge
      have hch_pos : 1 ≤ ((U.filter fun v => (ρ.getD v (some false)).isNone).length).choose K1 :=
        Nat.choose_pos hge
      have : D_small ≤ ((U.filter fun v => (ρ.getD v (some false)).isNone).length).choose K1 *
          D_small := Nat.le_mul_of_pos_left D_small hch_pos
      exact absurd hsn_lt (not_lt.2 this)

end Papers.toc_v013a004
