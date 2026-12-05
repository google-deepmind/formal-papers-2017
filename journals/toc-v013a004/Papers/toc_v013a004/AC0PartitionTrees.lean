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

public import Papers.toc_v013a004.AC0RestrictionStep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partition Trees and Multi-Round Width Reduction (Section 4.2)

Implements exhaustive disjoint cube partitions (`PartitionTree`) and iterates the derandomized
restriction finder `findRestriction` `K` times to collapse a family of `K`-CNFs into
constant-depth `PartitionTree Bool`s in deterministic polynomial time.

## Main definitions

* `Papers.«toc-v013a004».PartitionTree`: flat list of `(cube, leaf)` pairs partitioning `{0,1}^M`.
* `Papers.«toc-v013a004».evalCube`, `evalPTree`, `negPTree`, `ptreeToCNF`: semantics, negation,
  and CNF conversion for partition trees.
* `Papers.«toc-v013a004».freeVars`, `composeRest`, `restrictAssign`: surviving free variables and
  composition of partial restrictions.
* `Papers.«toc-v013a004».collapseCNFs`: `K`-round derandomized collapse of a list of `K`-CNFs
  into constant-depth `PartitionTree Bool`s.

## Main results

* `Papers.«toc-v013a004».evalCNF_ptreeToCNF`, `evalPTree_negPTree`: exact semantics of CNF
  conversion and negation on exhaustive cube partitions.
* `Papers.«toc-v013a004».collapseCNFs_spec`: soundness, depth/size bounds, and surviving-variable
  count of `collapseCNFs`.
-/

public section

namespace Papers.toc_v013a004

open Turing Turing.MultiTapeTM

/-! ### Part 1: Partition Trees, Cubes, Negation, and CNF Conversion -/

/-- A flat cube partition with leaves of type `α`: a list of `(cube, leaf)` pairs whose cubes
are intended to partition `{0,1}^M`. -/
abbrev PartitionTree (α : Type) : Type := List (Clause × α)

/-- Canonical encoding of a `PartitionTree α`. -/
abbrev encPTree {α : Type} (encA : α ↪ List Bool) : PartitionTree α ↪ List Bool :=
  encList (encPair encClause encA)

/-- Evaluation of a conjunctive cube of literals on `x : ℕ → Bool`. -/
@[expose] def evalCube (x : ℕ → Bool) (cube : Clause) : Bool :=
  cube.all fun l => x l.1 == l.2

/-- Evaluation of a Boolean partition tree: `true` iff some matching cube has leaf `true`. -/
@[expose] def evalPTree (x : ℕ → Bool) (T : PartitionTree Bool) : Bool :=
  T.any fun p => evalCube x p.1 && p.2

/-- Negate a Boolean partition tree by flipping every leaf bit. -/
@[expose] def negPTree (T : PartitionTree Bool) : PartitionTree Bool :=
  T.map fun p => (p.1, !p.2)

/-- Convert a Boolean partition tree to an equivalent CNF by negating each `false`-leaf cube. -/
@[expose] def ptreeToCNF (T : PartitionTree Bool) : CNF :=
  (T.filter fun p => !p.2).map fun p => p.1.map fun l => (l.1, !l.2)

/-- `T` is an exhaustive disjoint partition if every assignment matches a unique cube in `T`. -/
@[expose] def PTreePartition {α : Type} (T : PartitionTree α) : Prop :=
  ∀ x : ℕ → Bool, (T.filter fun p => evalCube x p.1).length = 1

/-- Well-formedness of a `PartitionTree Bool` of cube depth `≤ D` on variables `< M`. -/
@[expose] def PTreeValid (M D : ℕ) (T : PartitionTree Bool) : Prop :=
  PTreePartition T ∧ T.length ≤ 2 ^ D ∧ ∀ p ∈ T, ClauseValid M D p.1

private theorem evalClause_negCube (x : ℕ → Bool) (cube : Clause) :
    evalClause x (cube.map fun l => (l.1, !l.2)) = !evalCube x cube := by
  rw [Bool.eq_iff_iff]
  simp only [evalClause_eq, evalCube, List.any_eq_true, List.mem_map, Bool.not_eq_true',
    List.all_eq_false]
  constructor
  · rintro ⟨_, ⟨⟨v, b⟩, hl, rfl⟩, hsat⟩
    refine ⟨(v, b), hl, ?_⟩
    simp only [beq_iff_eq] at hsat ⊢
    cases hx : x v <;> cases b <;> simp_all
  · rintro ⟨⟨v, b⟩, hl, hfal⟩
    refine ⟨(v, !b), ⟨(v, b), hl, rfl⟩, ?_⟩
    simp only [beq_iff_eq] at hfal ⊢
    cases hx : x v <;> cases b <;> simp_all

private theorem exists_unique_of_filter_length_one {α : Type*} {l : List α} {P : α → Bool}
    (h : (l.filter P).length = 1) :
    ∃ a ∈ l, P a = true ∧ ∀ b ∈ l, P b = true → b = a := by
  rcases List.length_eq_one_iff.1 h with ⟨a, ha⟩
  have hamem : a ∈ l.filter P := ha ▸ List.mem_singleton_self a
  obtain ⟨hal, hPa⟩ := List.mem_filter.1 hamem
  refine ⟨a, hal, hPa, fun b hbl hPb => ?_⟩
  have hbmem : b ∈ l.filter P := List.mem_filter.2 ⟨hbl, hPb⟩
  rw [ha, List.mem_singleton] at hbmem
  exact hbmem

theorem ptreePartition_negPTree {T : PartitionTree Bool} (hT : PTreePartition T) :
    PTreePartition (negPTree T) := by
  intro x
  unfold negPTree
  rw [List.filter_map]
  simpa [Function.comp_def] using hT x

theorem evalPTree_negPTree {T : PartitionTree Bool} (hT : PTreePartition T) (x : ℕ → Bool) :
    evalPTree x (negPTree T) = !evalPTree x T := by
  obtain ⟨p, hp, hpc, huniq⟩ := exists_unique_of_filter_length_one (hT x)
  have h1 : evalPTree x T = p.2 := by
    rw [Bool.eq_iff_iff]
    simp only [evalPTree, List.any_eq_true, Bool.and_eq_true]
    exact ⟨fun ⟨q, hq, hqc, hqb⟩ => huniq q hq hqc ▸ hqb, fun h => ⟨p, hp, hpc, h⟩⟩
  have h2 : evalPTree x (negPTree T) = !p.2 := by
    rw [Bool.eq_iff_iff]
    simp only [evalPTree, negPTree, List.any_eq_true, List.mem_map, Bool.and_eq_true]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, hqc, hqb⟩
      exact huniq q hq hqc ▸ hqb
    · intro h
      exact ⟨(p.1, !p.2), ⟨p, hp, rfl⟩, hpc, h⟩
  rw [h1, h2]

theorem evalCNF_ptreeToCNF {T : PartitionTree Bool} (hT : PTreePartition T) (x : ℕ → Bool) :
    evalCNF x (ptreeToCNF T) = evalPTree x T := by
  obtain ⟨p, hp, hpc, huniq⟩ := exists_unique_of_filter_length_one (hT x)
  have h1 : evalPTree x T = p.2 := by
    rw [Bool.eq_iff_iff]
    simp only [evalPTree, List.any_eq_true, Bool.and_eq_true]
    exact ⟨fun ⟨q, hq, hqc, hqb⟩ => huniq q hq hqc ▸ hqb, fun h => ⟨p, hp, hpc, h⟩⟩
  rw [h1, Bool.eq_iff_iff]
  simp only [evalCNF_eq, ptreeToCNF, List.all_eq_true, List.mem_map, List.mem_filter,
    Bool.not_eq_true']
  constructor
  · intro hall
    by_contra hpne
    have hpf : p.2 = false := Bool.eq_false_iff.2 hpne
    have hcl := hall _ ⟨p, ⟨hp, hpf⟩, rfl⟩
    rw [evalClause_negCube, hpc] at hcl
    simp at hcl
  · rintro hp2 _ ⟨q, ⟨hq, hqf⟩, rfl⟩
    rw [evalClause_negCube]
    by_cases hqc : evalCube x q.1 = true
    · have hqp := huniq q hq hqc
      rw [hqp, hp2] at hqf
      cases hqf
    · simp [Bool.eq_false_iff.2 hqc]

theorem cnfValid_ptreeToCNF {M D : ℕ} {T : PartitionTree Bool} (hT : PTreeValid M D T) :
    CNFValid M D (ptreeToCNF T) := by
  intro c hc
  simp only [ptreeToCNF, List.mem_map, List.mem_filter] at hc
  rcases hc with ⟨p, ⟨hp, _⟩, rfl⟩
  obtain ⟨hnd, hlen, hlt⟩ := hT.2.2 p hp
  refine ⟨?_, by simp [hlen], fun l hl => ?_⟩
  · have hmap : (p.1.map fun l => (l.1, !l.2)).map Prod.fst = p.1.map Prod.fst := by
      simp [List.map_map, Function.comp_def]
    rw [hmap]; exact hnd
  · simp only [List.mem_map] at hl
    rcases hl with ⟨l', hl', rfl⟩
    exact hlt l' hl'

theorem ptreeValid_negPTree {M D : ℕ} {T : PartitionTree Bool} (hT : PTreeValid M D T) :
    PTreeValid M D (negPTree T) := by
  refine ⟨ptreePartition_negPTree hT.1, by simp [negPTree, hT.2.1], fun p hp => ?_⟩
  simp only [negPTree, List.mem_map] at hp
  rcases hp with ⟨q, hq, rfl⟩
  exact hT.2.2 q hq

theorem ptreeValid_inputVar {M v : ℕ} (hv : v < M) :
    PTreeValid M 1 [([(v, false)], false), ([(v, true)], true)] := by
  refine ⟨fun x => ?_, by norm_num, fun p hp => ?_⟩
  · cases hx : x v <;> simp [evalCube, hx]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact ⟨by simp, by simp,
      fun l hl => by simp only [List.mem_singleton] at hl; subst hl; exact hv⟩

theorem evalPTree_inputVar (v : ℕ) (x : ℕ → Bool) :
    evalPTree x [([(v, false)], false), ([(v, true)], true)] = x v := by
  cases hx : x v <;> simp [evalPTree, evalCube, hx]

/-! ### Part 2: Surviving Free Variables, Reindexing, and Restriction Composition -/

/-- List of variable indices `< ρ.length` left free (`none`) by partial restriction `ρ`. -/
@[expose] def freeVars (ρ : List (Option Bool)) : List ℕ :=
  (List.range ρ.length).filter fun v => (ρ.getD v (some false)).isNone

/-- Pull back an assignment `y` on `0 .. (freeVars ρ).length - 1` along `freeVars`. -/
@[expose] def reindexAssign (f : List ℕ) (y : ℕ → Bool) (v : ℕ) : Bool :=
  y (f.idxOf v)

/-- Full assignment on original variables obtained from restriction `ρ` and new assignment `y`
on the reindexed surviving variables `0 .. (freeVars ρ).length - 1`. -/
@[expose] def restrictAssign (ρ : List (Option Bool)) (y : ℕ → Bool) (v : ℕ) : Bool :=
  extendAssign ρ (reindexAssign (freeVars ρ) y) v

/-- Reindex all variables in a clause via `f.idxOf`. -/
@[expose] def reindexClause (f : List ℕ) (c : Clause) : Clause :=
  c.map fun l => (f.idxOf l.1, l.2)

/-- Reindex all clauses in a CNF via `f.idxOf`. -/
@[expose] def reindexCNF (f : List ℕ) (φ : CNF) : CNF :=
  φ.map (reindexClause f)

/-- Whether any literal of a conjunctive cube is falsified by `ρ`. -/
@[expose] def cubeFalsified (ρ : List (Option Bool)) (cube : Clause) : Bool :=
  cube.any (litFalsified ρ)

/-- Restrict and reindex a `PartitionTree Bool` under `ρ`. -/
@[expose] def restrictReindexPTree (ρ : List (Option Bool)) (T : PartitionTree Bool) :
    PartitionTree Bool :=
  let f := freeVars ρ
  (T.filter fun p => !cubeFalsified ρ p.1).map fun p =>
    (reindexClause f (applyRestToClause ρ p.1), p.2)

/-- Compose restriction `ρ₁` (on `0 .. M₀ - 1`) with restriction `ρ₂` (on the surviving
reindexed variables `0 .. (freeVars ρ₁).length - 1`). -/
@[expose] def composeRest (ρ₁ ρ₂ : List (Option Bool)) : List (Option Bool) :=
  let f := freeVars ρ₁
  (List.range ρ₁.length).map fun v =>
    match ρ₁.getD v none with
    | some b => some b
    | none => ρ₂.getD (f.idxOf v) none

theorem mem_freeVars_iff (ρ : List (Option Bool)) (v : ℕ) :
    v ∈ freeVars ρ ↔ v < ρ.length ∧ ρ.getD v none = none := by
  simp only [freeVars, List.mem_filter, List.mem_range, Option.isNone_iff_eq_none]
  constructor
  · rintro ⟨hv, hget⟩
    refine ⟨hv, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some] at hget ⊢
    exact hget
  · rintro ⟨hv, hget⟩
    refine ⟨hv, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hv, Option.getD_some] at hget ⊢
    exact hget

theorem freeVars_nodup (ρ : List (Option Bool)) : (freeVars ρ).Nodup :=
  List.Nodup.filter _ List.nodup_range

theorem length_freeVars_eq_count_none (ρ : List (Option Bool)) :
    (freeVars ρ).length = ρ.count none := by
  have h1 : ρ.count none =
    (List.range ρ.length).countP fun v => (ρ.getD v (some false)).isNone := by
    rw [List.count_eq_countP]
    have hmap : ρ = (List.range ρ.length).map fun v => ρ.getD v (some false) := by
      apply List.ext_getElem (by simp)
      intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hi1, Option.getD_some]
    conv_lhs => rw [hmap]
    rw [List.countP_map]
    refine List.countP_congr fun v _ => ?_
    simp only [Function.comp_apply]
    cases ρ.getD v (some false) <;> rfl
  rw [h1, freeVars, List.countP_eq_length_filter]

theorem idxOf_lt_length_freeVars {ρ : List (Option Bool)} {v : ℕ} (hv : v ∈ freeVars ρ) :
    (freeVars ρ).idxOf v < (freeVars ρ).length :=
  List.idxOf_lt_length_of_mem hv

theorem idxOf_injOn_freeVars {ρ : List (Option Bool)} {u v : ℕ}
    (hu : u ∈ freeVars ρ) (hv : v ∈ freeVars ρ)
    (heq : (freeVars ρ).idxOf u = (freeVars ρ).idxOf v) : u = v := by
  have hu' : (freeVars ρ)[(freeVars ρ).idxOf u]'(idxOf_lt_length_freeVars hu) = u :=
    List.getElem_idxOf (idxOf_lt_length_freeVars hu)
  have hv' : (freeVars ρ)[(freeVars ρ).idxOf v]'(idxOf_lt_length_freeVars hv) = v :=
    List.getElem_idxOf (idxOf_lt_length_freeVars hv)
  rw [← hu', ← hv']
  congr 1

theorem evalClause_reindexClause (f : List ℕ) (y : ℕ → Bool) (c : Clause) :
    evalClause y (reindexClause f c) = evalClause (reindexAssign f y) c := by
  simp [evalClause_eq, reindexClause, reindexAssign, Function.comp_def]

theorem evalCNF_restrictAssign (ρ : List (Option Bool)) (y : ℕ → Bool) (φ : CNF) :
    evalCNF (restrictAssign ρ y) φ = evalCNF y (reindexCNF (freeVars ρ) (applyRestToCNF ρ φ)) := by
  unfold restrictAssign
  rw [evalCNF_extendAssign]
  simp [evalCNF_eq, reindexCNF, evalClause_reindexClause, Function.comp_def]

theorem evalCube_restrictAssign (ρ : List (Option Bool)) (y : ℕ → Bool) (cube : Clause) :
    evalCube (restrictAssign ρ y) cube =
      (!cubeFalsified ρ cube && evalCube y (reindexClause (freeVars ρ) (applyRestToClause ρ cube)))
        := by
  rw [Bool.eq_iff_iff]
  simp only [evalCube, Bool.and_eq_true, Bool.not_eq_true', cubeFalsified, List.any_eq_false,
    reindexClause, applyRestToClause_eq, List.all_eq_true, List.mem_map, List.mem_filter]
  constructor
  · intro hall
    refine ⟨fun l hl => ?_, ?_⟩
    · have hl_sat := hall l hl
      simp only [restrictAssign, extendAssign_eq] at hl_sat
      cases hget : ρ.getD l.1 none with
      | none => simp only [litFalsified_eq, hget]; decide
      | some b =>
        simp only [hget, beq_iff_eq] at hl_sat
        simp only [litFalsified_eq, hget, beq_iff_eq, hl_sat]
        cases l.2 <;> decide
    · rintro _ ⟨l, ⟨hl, hnone⟩, rfl⟩
      have hl_sat := hall l hl
      simp only [restrictAssign, extendAssign_eq, reindexAssign] at hl_sat
      cases hget : ρ.getD l.1 none with
      | none => simp only [hget] at hl_sat; exact hl_sat
      | some b => simp only [hget, Option.isNone_some] at hnone; exact Bool.noConfusion hnone
  · rintro ⟨hnf, hfree⟩ l hl
    simp only [restrictAssign, extendAssign_eq]
    cases hget : ρ.getD l.1 none with
    | none =>
      exact hfree _ ⟨l, ⟨hl, by simp only [hget, Option.isNone_none]⟩, rfl⟩
    | some b =>
      have hnl := hnf l hl
      simp only [litFalsified_eq, hget, beq_iff_eq] at hnl
      simp only [beq_iff_eq]
      cases b <;> cases hl2 : l.2 <;> simp only [hl2] at hnl ⊢
      · exact absurd rfl hnl
      · exact absurd rfl hnl

theorem clauseValid_applyRest_reindex {M K : ℕ} {ρ : List (Option Bool)} (hρ : ρ.length = M)
    {c : Clause} (hc : ClauseValid M K c) :
    ClauseValid (freeVars ρ).length K (reindexClause (freeVars ρ) (applyRestToClause ρ c)) := by
  have hmem : ∀ l ∈ applyRestToClause ρ c, l.1 ∈ freeVars ρ := by
    intro l hl
    simp only [applyRestToClause_eq, List.mem_filter, Option.isNone_iff_eq_none] at hl
    exact (mem_freeVars_iff ρ l.1).2 ⟨hρ ▸ hc.2.2 l hl.1, hl.2⟩
  refine ⟨?_, ?_, ?_⟩
  · have hnd_filt : ((applyRestToClause ρ c).map Prod.fst).Nodup := by
      have hsub : (applyRestToClause ρ c).Sublist c := List.filter_sublist
      exact hc.1.sublist (hsub.map Prod.fst)
    have hmap_eq : (reindexClause (freeVars ρ) (applyRestToClause ρ c)).map Prod.fst =
        ((applyRestToClause ρ c).map Prod.fst).map (freeVars ρ).idxOf := by
      simp [reindexClause, List.map_map, Function.comp_def]
    rw [hmap_eq]
    refine List.Nodup.map_on ?_ hnd_filt
    intro u hu v hv heq
    simp only [List.mem_map] at hu hv
    rcases hu with ⟨l₁, hl₁, rfl⟩
    rcases hv with ⟨l₂, hl₂, rfl⟩
    exact idxOf_injOn_freeVars (hmem l₁ hl₁) (hmem l₂ hl₂) heq
  · simp only [reindexClause, List.length_map]
    exact (List.length_filter_le _ _).trans hc.2.1
  · intro l hl
    simp only [reindexClause, List.mem_map] at hl
    rcases hl with ⟨l', hl', rfl⟩
    exact idxOf_lt_length_freeVars (hmem l' hl')

theorem cnfValid_applyRest_reindex {M K : ℕ} {ρ : List (Option Bool)} (hρ : ρ.length = M)
    {φ : CNF} (hφ : CNFValid M K φ) :
    CNFValid (freeVars ρ).length K (reindexCNF (freeVars ρ) (applyRestToCNF ρ φ)) := by
  simp only [applyRestToCNF_eq]
  split_ifs
  · intro c hc
    simp only [reindexCNF, List.map_cons, List.map_nil, reindexClause, List.mem_singleton] at hc
    subst hc
    exact ⟨List.nodup_nil, Nat.zero_le K, fun _ h => by simp at h⟩
  · intro c hc
    simp only [reindexCNF, List.mem_map, List.mem_filter] at hc
    rcases hc with ⟨_, ⟨c', ⟨hc', _⟩, rfl⟩, rfl⟩
    exact clauseValid_applyRest_reindex hρ (hφ c' hc')

theorem ptreeValid_restrictReindex {M D : ℕ} {ρ : List (Option Bool)} (hρ : ρ.length = M)
    {T : PartitionTree Bool} (hT : PTreeValid M D T) :
    PTreeValid (freeVars ρ).length D (restrictReindexPTree ρ T) := by
  refine ⟨fun y => ?_, ?_, ?_⟩
  · unfold restrictReindexPTree
    rw [List.filter_map, List.filter_filter]
    have hpred : (fun p : Clause × Bool =>
        (evalCube y (reindexClause (freeVars ρ) (applyRestToClause ρ p.1))) &&
          !cubeFalsified ρ p.1) =
        (fun p : Clause × Bool => evalCube (restrictAssign ρ y) p.1) := by
      funext p; rw [evalCube_restrictAssign, Bool.and_comm]
    simp only [List.length_map, Function.comp_def]
    rw [hpred]
    exact hT.1 (restrictAssign ρ y)
  · simp only [restrictReindexPTree, List.length_map]
    exact (List.length_filter_le _ _).trans hT.2.1
  · intro p hp
    simp only [restrictReindexPTree, List.mem_map, List.mem_filter] at hp
    rcases hp with ⟨q, ⟨hq, _⟩, rfl⟩
    exact clauseValid_applyRest_reindex hρ (hT.2.2 q hq)

theorem evalPTree_restrictReindex (ρ : List (Option Bool)) (T : PartitionTree Bool) (y : ℕ → Bool) :
    evalPTree y (restrictReindexPTree ρ T) = evalPTree (restrictAssign ρ y) T := by
  rw [Bool.eq_iff_iff]
  simp only [evalPTree, restrictReindexPTree, List.any_eq_true, List.mem_map, List.mem_filter,
    Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨_, ⟨p, ⟨hp, hnf⟩, rfl⟩, hcube, hb⟩
    refine ⟨p, hp, ?_, hb⟩
    rw [evalCube_restrictAssign]; simp [hnf, hcube]
  · rintro ⟨p, hp, hcube, hb⟩
    rw [evalCube_restrictAssign] at hcube
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hcube
    exact ⟨_, ⟨p, ⟨hp, hcube.1⟩, rfl⟩, hcube.2, hb⟩

theorem length_composeRest (ρ₁ ρ₂ : List (Option Bool)) :
    (composeRest ρ₁ ρ₂).length = ρ₁.length := by
  simp [composeRest]

theorem getD_composeRest {ρ₁ ρ₂ : List (Option Bool)} {v : ℕ} (hv : v < ρ₁.length) :
    (composeRest ρ₁ ρ₂).getD v none =
      match ρ₁.getD v none with
      | some b => some b
      | none => ρ₂.getD ((freeVars ρ₁).idxOf v) none := by
  unfold composeRest
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hv,
    Option.map_some, Option.getD_some]

private theorem eq_of_pairwise_lt_of_mem_iff {l₁ l₂ : List ℕ}
    (h1 : l₁.Pairwise (· < ·)) (h2 : l₂.Pairwise (· < ·))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).2 (List.mem_cons_self ..)) List.not_mem_nil
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).1 (List.mem_cons_self ..)) List.not_mem_nil
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha2 := (hmem a).1 (List.mem_cons_self ..)
        have hb1 := (hmem b).2 (List.mem_cons_self ..)
        simp only [List.mem_cons] at ha2 hb1
        rcases ha2 with rfl | ha_bs
        · rfl
        · rcases hb1 with rfl | hb_as
          · rfl
          · have hba := h2.1 a ha_bs
            have hab' := h1.1 b hb_as
            omega
      subst hab
      congr 1
      refine ih h1.2 h2.2 fun x => ?_
      constructor
      · intro hx
        have hlt := h1.1 x hx
        have hx2 := (hmem x).1 (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons] at hx2
        exact hx2.resolve_left (ne_of_gt hlt)
      · intro hx
        have hlt := h2.1 x hx
        have hx1 := (hmem x).2 (List.mem_cons_of_mem _ hx)
        simp only [List.mem_cons] at hx1
        exact hx1.resolve_left (ne_of_gt hlt)

theorem freeVars_composeRest {ρ₁ ρ₂ : List (Option Bool)} (hρ₂ : ρ₂.length = (freeVars ρ₁).length) :
    freeVars (composeRest ρ₁ ρ₂) = (freeVars ρ₂).map fun j => (freeVars ρ₁).getD j 0 := by
  have hsorted_f (ρ : List (Option Bool)) : (freeVars ρ).Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  have hmono : ∀ (i j : ℕ) (hi : i < (freeVars ρ₁).length) (hj : j < (freeVars ρ₁).length),
      i < j → (freeVars ρ₁)[i] < (freeVars ρ₁)[j] := by
    intro i j hi hj hij
    exact List.pairwise_iff_getElem.1 (hsorted_f ρ₁) i j hi hj hij
  have hsorted_r : ((freeVars ρ₂).map fun j => (freeVars ρ₁).getD j 0).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    refine (hsorted_f ρ₂).imp_of_mem fun {i j} hi hj hij => ?_
    have hi' : i < (freeVars ρ₁).length := hρ₂ ▸ ((mem_freeVars_iff ρ₂ i).1 hi).1
    have hj' : j < (freeVars ρ₁).length := hρ₂ ▸ ((mem_freeVars_iff ρ₂ j).1 hj).1
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi', Option.getD_some,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj', Option.getD_some]
    exact hmono i j hi' hj' hij
  have hmem_iff : ∀ v, v ∈ freeVars (composeRest ρ₁ ρ₂) ↔
      v ∈ (freeVars ρ₂).map fun j => (freeVars ρ₁).getD j 0 := by
    intro v
    rw [mem_freeVars_iff, length_composeRest, List.mem_map]
    constructor
    · rintro ⟨hv, hget⟩
      rw [getD_composeRest hv] at hget
      cases h1 : ρ₁.getD v none with
      | some b =>
        simp only [h1] at hget
        cases hget
      | none =>
        simp only [h1] at hget
        have hv1 : v ∈ freeVars ρ₁ := (mem_freeVars_iff ρ₁ v).2 ⟨hv, h1⟩
        have hidx_lt : (freeVars ρ₁).idxOf v < ρ₂.length := hρ₂ ▸ idxOf_lt_length_freeVars hv1
        refine ⟨(freeVars ρ₁).idxOf v, (mem_freeVars_iff ρ₂ _).2 ⟨hidx_lt, hget⟩, ?_⟩
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (idxOf_lt_length_freeVars hv1),
          Option.getD_some]
        exact List.getElem_idxOf (idxOf_lt_length_freeVars hv1)
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hj_lt, hj_none⟩ := (mem_freeVars_iff ρ₂ j).1 hj
      have hj1 : j < (freeVars ρ₁).length := hρ₂ ▸ hj_lt
      have hget_f : (freeVars ρ₁).getD j 0 = (freeVars ρ₁)[j] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
      rw [hget_f]
      have hmem1 : (freeVars ρ₁)[j] ∈ freeVars ρ₁ := List.getElem_mem hj1
      obtain ⟨hv_lt, hv_none⟩ := (mem_freeVars_iff ρ₁ _).1 hmem1
      refine ⟨hv_lt, ?_⟩
      rw [getD_composeRest hv_lt, hv_none]
      have hidx : (freeVars ρ₁).idxOf (freeVars ρ₁)[j] = j :=
        List.Nodup.idxOf_getElem (freeVars_nodup ρ₁) j hj1
      rw [hidx]; exact hj_none
  exact eq_of_pairwise_lt_of_mem_iff (hsorted_f _) hsorted_r hmem_iff

theorem length_freeVars_composeRest {ρ₁ ρ₂ : List (Option Bool)}
    (hρ₂ : ρ₂.length = (freeVars ρ₁).length) :
    (freeVars (composeRest ρ₁ ρ₂)).length = (freeVars ρ₂).length := by
  rw [freeVars_composeRest hρ₂, List.length_map]

theorem restrictAssign_composeRest {ρ₁ ρ₂ : List (Option Bool)}
    (hρ₂ : ρ₂.length = (freeVars ρ₁).length) (y : ℕ → Bool) {v : ℕ} (hv : v < ρ₁.length) :
    restrictAssign (composeRest ρ₁ ρ₂) y v = restrictAssign ρ₁ (restrictAssign ρ₂ y) v := by
  simp only [restrictAssign, extendAssign_eq, reindexAssign]
  rw [getD_composeRest hv]
  cases h1 : ρ₁.getD v none with
  | some b => rfl
  | none =>
    have hv1 : v ∈ freeVars ρ₁ := (mem_freeVars_iff ρ₁ v).2 ⟨hv, h1⟩
    set j := (freeVars ρ₁).idxOf v
    have hj1 : j < (freeVars ρ₁).length := idxOf_lt_length_freeVars hv1
    cases h2 : ρ₂.getD j none with
    | some b => rfl
    | none =>
      have hj2 : j ∈ freeVars ρ₂ := (mem_freeVars_iff ρ₂ j).2 ⟨hρ₂ ▸ hj1, h2⟩
      set k := (freeVars ρ₂).idxOf j
      have hk2 : k < (freeVars ρ₂).length := idxOf_lt_length_freeVars hj2
      have hfc := freeVars_composeRest hρ₂
      have hidx_eq : (freeVars (composeRest ρ₁ ρ₂)).idxOf v = k := by
        rw [hfc]
        have hgetk : ((freeVars ρ₂).map fun j' => (freeVars ρ₁).getD j' 0)[k]'(by simp [hk2]) =
          v := by
          simp only [List.getElem_map]
          have hgk : (freeVars ρ₂)[k] = j := List.getElem_idxOf hk2
          rw [hgk, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
          exact List.getElem_idxOf hj1
        have hnd : ((freeVars ρ₂).map fun j' => (freeVars ρ₁).getD j' 0).Nodup := by
          rw [← hfc]; exact freeVars_nodup _
        have := List.Nodup.idxOf_getElem hnd k (by simp [hk2])
        rwa [hgetk] at this
      rw [hidx_eq]

/-! ### Part 3: Single-Variable Substitution and Branching -/

/-- Whether clause `c` is satisfied by setting variable `u` to `b`. -/
@[expose] def clauseSatVar (u : ℕ) (b : Bool) (c : Clause) : Bool :=
  c.any fun l => (l.1 == u) && (l.2 == b)

/-- Delete all literals on variable `u` from clause `c`. -/
@[expose] def clauseDelVar (u : ℕ) (c : Clause) : Clause :=
  c.filter fun l => decide (l.1 ≠ u)

/-- Substitute `x u := b` into CNF `φ`. -/
@[expose] def substCNFVar (u : ℕ) (b : Bool) (φ : CNF) : CNF :=
  if φ.any fun c => !clauseSatVar u b c && (clauseDelVar u c).isEmpty then [[]]
  else (φ.filter fun c => !clauseSatVar u b c).map (clauseDelVar u)

/-- Branch every `(cube, φ)` in `branches` on variable `u ∈ {false, true}`. -/
@[expose] def branchStep (u : ℕ) (branches : PartitionTree CNF) : PartitionTree CNF :=
  branches.flatMap fun p =>
    [(p.1 ++ [(u, false)], substCNFVar u false p.2),
     (p.1 ++ [(u, true)], substCNFVar u true p.2)]

/-- Branch `(cube, φ)` exhaustively on all variables in `U`. -/
@[expose] def branchOnVars (U : List ℕ) (cube : Clause) (φ : CNF) : PartitionTree CNF :=
  U.foldl (fun br u => branchStep u br) [(cube, φ)]

theorem evalClause_update_eq (x : ℕ → Bool) (u : ℕ) (b : Bool) (c : Clause) :
    evalClause (Function.update x u b) c =
      (clauseSatVar u b c || evalClause x (clauseDelVar u c)) := by
  rw [Bool.eq_iff_iff]
  simp only [evalClause_eq, clauseSatVar, clauseDelVar, Bool.or_eq_true, List.any_eq_true,
    List.mem_filter, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · rintro ⟨l, hl, hsat⟩
    by_cases hlu : l.1 = u
    · left; refine ⟨l, hl, hlu, ?_⟩
      rw [hlu, Function.update_self] at hsat; exact hsat.symm
    · right; refine ⟨l, ⟨hl, hlu⟩, ?_⟩
      rwa [Function.update_of_ne hlu] at hsat
  · rintro (⟨l, hl, hlu, hlb⟩ | ⟨l, ⟨hl, hlu⟩, hsat⟩)
    · refine ⟨l, hl, ?_⟩; rw [hlu, Function.update_self, hlb]
    · refine ⟨l, hl, ?_⟩; rwa [Function.update_of_ne hlu]

theorem evalCNF_substCNFVar (x : ℕ → Bool) (u : ℕ) (b : Bool) (φ : CNF) :
    evalCNF x (substCNFVar u b φ) = evalCNF (Function.update x u b) φ := by
  unfold substCNFVar
  split_ifs with hfal
  · simp only [List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
      List.isEmpty_iff] at hfal
    rcases hfal with ⟨c, hc, hns, hnil⟩
    have hfalse : evalCNF (Function.update x u b) φ = false := by
      simp only [evalCNF_eq, List.all_eq_false]
      refine ⟨c, hc, ?_⟩
      rw [evalClause_update_eq, hns, hnil]; simp [evalClause_eq]
    rw [hfalse]; rfl
  · rw [Bool.eq_iff_iff]
    simp only [evalCNF_eq, List.all_eq_true, List.mem_map, List.mem_filter, Bool.not_eq_true']
    constructor
    · intro hall c hc
      rw [evalClause_update_eq]
      cases hsat : clauseSatVar u b c with
      | true => simp
      | false =>
        simp only [Bool.false_or]
        exact hall _ ⟨c, ⟨hc, hsat⟩, rfl⟩
    · rintro hall _ ⟨c, ⟨hc, hns⟩, rfl⟩
      have hcl := hall c hc
      rw [evalClause_update_eq, hns, Bool.false_or] at hcl
      exact hcl

theorem clauseDelVar_length_lt_of_mem {u : ℕ} {c : Clause} (hmem : ∃ l ∈ c, l.1 = u) :
    (clauseDelVar u c).length < c.length := by
  rcases hmem with ⟨l, hl, hlu⟩
  have h1 : (clauseDelVar u c).length ≤ c.length := List.length_filter_le _ _
  have hne : (clauseDelVar u c).length ≠ c.length := by
    intro heq
    have hall := List.length_filter_eq_length_iff.1 heq l hl
    simp [hlu] at hall
  omega

theorem substCNFVar_preserves_valid {M K u : ℕ} {b : Bool} {φ : CNF} (hφ : CNFValid M K φ) :
    CNFValid M K (substCNFVar u b φ) ∧
    (∀ c ∈ substCNFVar u b φ, ∀ l ∈ c, l.1 ≠ u) ∧
    (∀ c ∈ substCNFVar u b φ, ∃ c' ∈ φ, c = [] ∨ c = clauseDelVar u c') := by
  unfold substCNFVar
  split_ifs with hfal
  · simp only [List.any_eq_true] at hfal
    rcases hfal with ⟨c₀, hc₀, _⟩
    refine ⟨fun c hc => ?_, fun c hc l hl => ?_, fun c hc => ?_⟩
    · simp only [List.mem_singleton] at hc; subst hc
      exact ⟨List.nodup_nil, Nat.zero_le K, fun _ h => by simp at h⟩
    · simp only [List.mem_singleton] at hc; subst hc; simp at hl
    · simp only [List.mem_singleton] at hc; subst hc; exact ⟨c₀, hc₀, Or.inl rfl⟩
  · refine ⟨fun c hc => ?_, fun c hc l hl => ?_, fun c hc => ?_⟩
    · simp only [List.mem_map, List.mem_filter] at hc
      rcases hc with ⟨c', ⟨hc', _⟩, rfl⟩
      obtain ⟨hnd, hlen, hlt⟩ := hφ c' hc'
      refine ⟨hnd.sublist (List.filter_sublist.map Prod.fst),
        (List.length_filter_le _ _).trans hlen,
        fun l hl => hlt l (List.mem_of_mem_filter hl)⟩
    · simp only [List.mem_map, List.mem_filter] at hc
      rcases hc with ⟨c', ⟨_, _⟩, rfl⟩
      exact of_decide_eq_true (List.mem_filter.1 hl).2
    · simp only [List.mem_map, List.mem_filter] at hc
      rcases hc with ⟨c', ⟨hc', _⟩, rfl⟩
      exact ⟨c', hc', Or.inr rfl⟩

/-- Combined invariant for a `PartitionTree CNF` during width reduction rounds. -/
@[expose] def PTreeCNFInv (M D W : ℕ) (f_fn : (ℕ → Bool) → Bool) (T : PartitionTree CNF) : Prop :=
  PTreePartition T ∧
  T.length ≤ 2 ^ D ∧
  (∀ p ∈ T, ClauseValid M D p.1 ∧ CNFValid M W p.2 ∧
    (∀ l₁ ∈ p.1, ∀ c ∈ p.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
    ∀ x : ℕ → Bool, evalCube x p.1 = true → evalCNF x p.2 = f_fn x)

private theorem length_branchStep (u : ℕ) (br : PartitionTree CNF) :
    (branchStep u br).length = br.length * 2 := by
  induction br with
  | nil => simp [branchStep]
  | cons a l ih =>
    simp only [branchStep, List.flatMap_cons, List.length_append, List.length_cons,
      List.length_nil] at ih ⊢
    omega

private theorem length_filter_branchStep (u : ℕ) (br : PartitionTree CNF) (x : ℕ → Bool) :
    ((branchStep u br).filter fun p => evalCube x p.1).length =
      (br.filter fun p => evalCube x p.1).length := by
  induction br with
  | nil => simp [branchStep]
  | cons a l ih =>
    have h1 : evalCube x (a.1 ++ [(u, false)]) = (evalCube x a.1 && (x u == false)) := by
      simp [evalCube]
    have h2 : evalCube x (a.1 ++ [(u, true)]) = (evalCube x a.1 && (x u == true)) := by
      simp [evalCube]
    have hcons : branchStep u (a :: l) =
        [(a.1 ++ [(u, false)], substCNFVar u false a.2),
         (a.1 ++ [(u, true)], substCNFVar u true a.2)] ++ branchStep u l := rfl
    rw [hcons, List.filter_append, List.length_append, ih, List.filter_cons,
      List.filter_cons, List.filter_cons, List.filter_nil, h1, h2]
    cases x u <;> cases evalCube x a.1 <;> simp <;> omega

theorem branchOnVars_spec {M D W : ℕ} {U : List ℕ} {cube : Clause} {φ : CNF}
    {f_fn : (ℕ → Bool) → Bool}
    (hU_nd : U.Nodup) (hU_lt : ∀ u ∈ U, u < M)
    (hU_disj : ∀ u ∈ U, ∀ l ∈ cube, l.1 ≠ u)
    (hcube : ClauseValid M D cube) (hφ : CNFValid M W φ)
    (hdisj : ∀ l₁ ∈ cube, ∀ c ∈ φ, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1)
    (heval : ∀ x : ℕ → Bool, evalCube x cube = true → evalCNF x φ = f_fn x)
    (hhit : W ≥ 1 → ∀ c ∈ φ, c.length = W → ∃ l ∈ c, l.1 ∈ U) :
    let res := branchOnVars U cube φ
    (∀ x : ℕ → Bool,
      (res.filter fun p => evalCube x p.1).length = if evalCube x cube then 1 else 0) ∧
    res.length = 2 ^ U.length ∧
    ∀ p ∈ res,
      ClauseValid M (D + U.length) p.1 ∧
      CNFValid M (W - 1) p.2 ∧
      (∀ l₁ ∈ p.1, ∀ c ∈ p.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
      ∀ x : ℕ → Bool, evalCube x p.1 = true → evalCNF x p.2 = f_fn x := by
  -- Prove a stronger invariant over prefixes of `U` tracking `remaining` variables.
  have hgen : ∀ (Vs : List ℕ) (D₀ : ℕ) (br : PartitionTree CNF),
      Vs.Nodup → (∀ u ∈ Vs, u < M) →
      (∀ p ∈ br, ∀ u ∈ Vs, ∀ l ∈ p.1, l.1 ≠ u) →
      (∀ p ∈ br, ClauseValid M D₀ p.1 ∧ CNFValid M W p.2 ∧
        (∀ l₁ ∈ p.1, ∀ c ∈ p.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
        (∀ x : ℕ → Bool, evalCube x p.1 = true → evalCNF x p.2 = f_fn x) ∧
        (W ≥ 1 → ∀ c ∈ p.2, c.length = W → ∃ l ∈ c, l.1 ∈ Vs)) →
      let res := Vs.foldl (fun b u => branchStep u b) br
      (∀ x : ℕ → Bool, (res.filter fun p => evalCube x p.1).length =
        (br.filter fun p => evalCube x p.1).length) ∧
      res.length = br.length * 2 ^ Vs.length ∧
      ∀ p ∈ res,
        ClauseValid M (D₀ + Vs.length) p.1 ∧
        CNFValid M (W - 1) p.2 ∧
        (∀ l₁ ∈ p.1, ∀ c ∈ p.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
        ∀ x : ℕ → Bool, evalCube x p.1 = true → evalCNF x p.2 = f_fn x := by
    intro Vs
    induction Vs with
    | nil =>
      intro D₀ br _ _ _ hbr
      refine ⟨fun _ => rfl, by simp, fun p hp => ?_⟩
      obtain ⟨hc, hφ', hdj, hev, hhit'⟩ := hbr p hp
      refine ⟨by simpa using hc, fun c hc' => ?_, hdj, hev⟩
      obtain ⟨hnd, hlen, hlt⟩ := hφ' c hc'
      refine ⟨hnd, ?_, hlt⟩
      by_cases hW : W ≥ 1
      · by_cases heq : c.length = W
        · rcases hhit' hW c hc' heq with ⟨l, _, hlmem⟩
          simp at hlmem
        · omega
      · omega
    | cons u tl ih =>
      intro D₀ br hnd hlt hdisj_br hbr
      simp only [List.nodup_cons] at hnd
      rcases hnd with ⟨hu_not, hnd_tl⟩
      have hu_lt : u < M := hlt u (List.mem_cons_self ..)
      have htl_lt : ∀ v ∈ tl, v < M := fun v hv => hlt v (List.mem_cons_of_mem _ hv)
      have hstep_len : (branchStep u br).length = br.length * 2 := length_branchStep u br
      have hstep_filt (x : ℕ → Bool) :
          ((branchStep u br).filter fun p => evalCube x p.1).length =
            (br.filter fun p => evalCube x p.1).length :=
        length_filter_branchStep u br x
      have hstep_disj : ∀ p ∈ branchStep u br, ∀ v ∈ tl, ∀ l ∈ p.1, l.1 ≠ v := by
        intro p hp v hv l hl
        simp only [branchStep, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨q, hq, rfl | rfl⟩ <;>
        · simp only [List.mem_append, List.mem_singleton] at hl
          rcases hl with h1 | rfl
          · exact hdisj_br q hq v (List.mem_cons_of_mem _ hv) l h1
          · intro h; change u = v at h; exact hu_not (h ▸ hv)
      have hstep_br : ∀ p ∈ branchStep u br,
          ClauseValid M (D₀ + 1) p.1 ∧ CNFValid M W p.2 ∧
          (∀ l₁ ∈ p.1, ∀ c ∈ p.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
          (∀ x : ℕ → Bool, evalCube x p.1 = true → evalCNF x p.2 = f_fn x) ∧
          (W ≥ 1 → ∀ c ∈ p.2, c.length = W → ∃ l ∈ c, l.1 ∈ tl) := by
        intro p hp
        simp only [branchStep, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with ⟨q, hq, hp_eq⟩
        obtain ⟨hqc, hqφ, hqdj, hqev, hqhit⟩ := hbr q hq
        have hbranch : ∀ b : Bool,
            ClauseValid M (D₀ + 1) (q.1 ++ [(u, b)]) ∧ CNFValid M W (substCNFVar u b q.2) ∧
            (∀ l₁ ∈ q.1 ++ [(u, b)], ∀ c ∈ substCNFVar u b q.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
            (∀ x : ℕ → Bool, evalCube x (q.1 ++ [(u, b)]) = true →
              evalCNF x (substCNFVar u b q.2) = f_fn x) ∧
            (W ≥ 1 → ∀ c ∈ substCNFVar u b q.2, c.length = W → ∃ l ∈ c, l.1 ∈ tl) := by
          intro b
          obtain ⟨hs_val, hs_nou, hs_orig⟩ := substCNFVar_preserves_valid (u := u) (b := b) hqφ
          refine ⟨⟨?_, by simp; have := hqc.2.1; omega, fun l hl => ?_⟩, hs_val, ?_, ?_, ?_⟩
          · rw [List.map_append, List.nodup_append]
            refine ⟨hqc.1, List.nodup_singleton u, fun v₁ hv₁ v₂ hv₂ => ?_⟩
            simp only [List.mem_map] at hv₁
            simp only [List.mem_map, List.mem_singleton] at hv₂
            rcases hv₁ with ⟨l₁, hl₁, rfl⟩
            rcases hv₂ with ⟨_, rfl, rfl⟩
            exact hdisj_br q hq u (List.mem_cons_self ..) l₁ hl₁
          · simp only [List.mem_append, List.mem_singleton] at hl
            rcases hl with hl | rfl
            · exact hqc.2.2 l hl
            · exact hu_lt
          · intro l₁ hl₁ c hc l₂ hl₂
            simp only [List.mem_append, List.mem_singleton] at hl₁
            rcases hl₁ with hl₁ | rfl
            · rcases hs_orig c hc with ⟨c', hc', rfl | rfl⟩
              · simp at hl₂
              · exact hqdj l₁ hl₁ c' hc' l₂ (List.mem_of_mem_filter hl₂)
            · exact (hs_nou c hc l₂ hl₂).symm
          · intro x hcube_x
            simp only [evalCube, List.all_append, List.all_cons, List.all_nil, Bool.and_true,
              Bool.and_eq_true, beq_iff_eq] at hcube_x
            have hupd : Function.update x u b = x := by
              funext v; by_cases hv : v = u
              · subst hv; simp [hcube_x.2]
              · simp [hv]
            rw [evalCNF_substCNFVar, hupd]
            exact hqev x hcube_x.1
          · intro hW c hc hlenW
            rcases hs_orig c hc with ⟨c', hc', rfl | rfl⟩
            · simp at hlenW; omega
            · have hc'_len : c'.length = W := by
                have h1 := (hqφ c' hc').2.1
                have h2 := List.length_filter_le (fun l : Lit => decide (l.1 ≠ u)) c'
                change (c'.filter fun l => decide (l.1 ≠ u)).length = W at hlenW
                omega
              rcases hqhit hW c' hc' hc'_len with ⟨l, hl, hlmem⟩
              simp only [List.mem_cons] at hlmem
              rcases hlmem with hlu | hltl
              · exfalso
                have hlt := clauseDelVar_length_lt_of_mem (u := u) ⟨l, hl, hlu⟩
                unfold clauseDelVar at hlt
                change (c'.filter fun l => decide (l.1 ≠ u)).length = W at hlenW
                omega
              · refine ⟨l, List.mem_filter.2 ⟨hl, decide_eq_true (fun heq => hu_not (heq ▸ hltl))⟩,
                  hltl⟩
        rcases hp_eq with rfl | rfl
        · exact hbranch false
        · exact hbranch true
      obtain ⟨hfilt_r, hlen_r, hmem_r⟩ := ih (D₀ + 1) (branchStep u br) hnd_tl htl_lt
        hstep_disj hstep_br
      simp only [List.foldl_cons, List.length_cons]
      refine ⟨fun x => (hfilt_r x).trans (hstep_filt x), ?_, fun p hp => ?_⟩
      · rw [hlen_r, hstep_len, pow_succ']; ring
      · obtain ⟨hc, hφ', hdj, hev⟩ := hmem_r p hp
        refine ⟨⟨hc.1, by have := hc.2.1; omega, hc.2.2⟩, hφ', hdj, hev⟩
  have hinit_br : ∀ p ∈ ([(cube, φ)] : PartitionTree CNF),
      ClauseValid M D p.1 ∧ CNFValid M W p.2 ∧
      (∀ l₁ ∈ p.1, ∀ c ∈ p.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
      (∀ x : ℕ → Bool, evalCube x p.1 = true → evalCNF x p.2 = f_fn x) ∧
      (W ≥ 1 → ∀ c ∈ p.2, c.length = W → ∃ l ∈ c, l.1 ∈ U) := by
    intro p hp; simp only [List.mem_singleton] at hp; subst hp
    exact ⟨hcube, hφ, hdisj, heval, hhit⟩
  obtain ⟨hfilt, hlen, hmem⟩ := hgen U D [(cube, φ)] hU_nd hU_lt
    (fun p hp => by simp only [List.mem_singleton] at hp; subst hp; exact hU_disj) hinit_br
  unfold branchOnVars
  refine ⟨fun x => ?_, by simpa using hlen, hmem⟩
  rw [hfilt x]; simp only [List.filter_cons, List.filter_nil]
  cases evalCube x cube <;> simp

/-! ### Part 4: Multi-Round Width Reduction (`collapseOneRound` and `collapseCNFs`) -/

/-- One width-reduction round on a list of `PartitionTree CNF`s under accumulated restriction
`ρ_tot`. -/
@[expose] def collapseOneRound (K K1 Q B : ℕ)
    (st : List (Option Bool) × List (PartitionTree CNF)) :
    List (Option Bool) × List (PartitionTree CNF) :=
  let ρ_tot := st.1
  let trees := st.2
  let M := (freeVars ρ_tot).length
  let allCnfs := trees.flatMap fun T => T.map Prod.snd
  let ρ := findRestriction K K1 M Q B allCnfs
  let f := freeVars ρ
  let newTrees := trees.map fun T =>
    (T.filter fun p => !cubeFalsified ρ p.1).flatMap fun p =>
      let cube' := reindexClause f (applyRestToClause ρ p.1)
      if p.2.any (clauseFalsified ρ) then [(cube', [[]])]
      else
        let U := (((hittingVars (greedyDisjoint B p.2)).filter fun v =>
          (ρ.getD v (some false)).isNone).map f.idxOf).take K1
        branchOnVars U cube' (reindexCNF f (applyRestToCNF ρ p.2))
  (composeRest ρ_tot ρ, newTrees)

/-- Collapse a list of `K`-CNFs on `M` variables into a list of `PartitionTree Bool`s of cube
depth `≤ K * K1` by running `K` rounds of `collapseOneRound`. -/
@[expose] def collapseCNFs (K K1 M Q B : ℕ) (cnfs : List CNF) :
    List (Option Bool) × List (PartitionTree Bool) :=
  let init : List (Option Bool) × List (PartitionTree CNF) :=
    (List.replicate M none, cnfs.map fun φ => [([], φ)])
  let final := (collapseOneRound K K1 Q B)^[K] init
  (final.1, final.2.map fun T => T.map fun p => (p.1, !p.2.any List.isEmpty))

private theorem length_flatMap_le {α β : Type*} (l : List α) (f : α → List β) (C : ℕ)
    (h : ∀ a ∈ l, (f a).length ≤ C) : (l.flatMap f).length ≤ l.length * C := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons]
    have ha := h a (List.mem_cons_self ..)
    have htl := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
    rw [Nat.add_mul, one_mul]; omega

/-- Soundness of a single `collapseOneRound` step. -/
theorem collapseOneRound_spec {K K1 Q B D W : ℕ}
    (hQ : 3 ≤ Q) (hW : W ≤ K)
    {ρ_tot : List (Option Bool)} {trees : List (PartitionTree CNF)}
    {fns : List ((ℕ → Bool) → Bool)}
    (hM_pos : 1 ≤ (freeVars ρ_tot).length)
    (hinv : ∀ i (hi : i < trees.length),
      PTreeCNFInv (freeVars ρ_tot).length D W (fns.getD i fun _ => false) trees[i])
    (hbig_init : 8 * Q * (trees.flatMap fun T => T.map Prod.snd).length * (3 ^ K - 1) ^ B <
      (3 ^ K) ^ B)
    (hsmall_init : 8 * Q * (trees.flatMap fun T => T.map Prod.snd).length * (B * K) ^ K1 <
      Q ^ K1) :
    let res := collapseOneRound K K1 Q B (ρ_tot, trees)
    res.1.length = ρ_tot.length ∧
    (freeVars ρ_tot).length < 2 * Q * (freeVars res.1).length ∧
    res.2.length = trees.length ∧
    (∀ i (hi : i < res.2.length),
      PTreeCNFInv (freeVars res.1).length (D + K1) (W - 1)
        (fun y => (fns.getD i fun _ => false)
          (restrictAssign (findRestriction K K1 (freeVars ρ_tot).length Q B
            (trees.flatMap fun T => T.map Prod.snd)) y))
        res.2[i]) ∧
    ∀ y : ℕ → Bool, ∀ v < ρ_tot.length,
      restrictAssign res.1 y v =
        restrictAssign ρ_tot (restrictAssign
          (findRestriction K K1 (freeVars ρ_tot).length Q B
            (trees.flatMap fun T => T.map Prod.snd)) y) v := by
  dsimp only [collapseOneRound]
  set M := (freeVars ρ_tot).length
  set allCnfs := trees.flatMap fun T => T.map Prod.snd
  set ρ := findRestriction K K1 M Q B allCnfs
  set f := freeVars ρ
  have hall_valid : ∀ φ ∈ allCnfs, CNFValid M K φ := by
    intro φ hφ
    simp only [allCnfs, List.mem_flatMap, List.mem_map] at hφ
    rcases hφ with ⟨T, hT, p, hp, rfl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
    have hW_val := (hinv i hi).2.2 p hp |>.2.1
    intro c hc
    obtain ⟨hnd, hlen, hlt⟩ := hW_val c hc
    exact ⟨hnd, hlen.trans hW, hlt⟩
  obtain ⟨hρ_len, hρ_free, hρ_cnfs⟩ :=
    findRestriction_spec K K1 M Q B allCnfs hM_pos hQ hall_valid hbig_init hsmall_init
  have hf_len : (freeVars (composeRest ρ_tot ρ)).length = f.length :=
    length_freeVars_composeRest hρ_len
  have hfree_bound : M < 2 * Q * f.length := by
    rwa [length_freeVars_eq_count_none]
  refine ⟨length_composeRest ρ_tot ρ, by rw [hf_len]; exact hfree_bound, by simp, ?_,
    fun y v hv => restrictAssign_composeRest hρ_len y hv⟩
  intro i hi_map
  have hi : i < trees.length := by simpa only [List.length_map] using hi_map
  simp only [List.getElem_map]
  set T := trees[i]
  set fn := fns.getD i fun _ => false
  obtain ⟨hT_part, hT_len, hT_mem⟩ := hinv i hi
  rw [hf_len]
  set body : Clause × CNF → PartitionTree CNF := fun p =>
    let cube' := reindexClause f (applyRestToClause ρ p.1)
    if p.2.any (clauseFalsified ρ) then [(cube', [[]])]
    else
      let U := (((hittingVars (greedyDisjoint B p.2)).filter fun v =>
        (ρ.getD v (some false)).isNone).map f.idxOf).take K1
      branchOnVars U cube' (reindexCNF f (applyRestToCNF ρ p.2))
  -- Helper per surviving branch `p ∈ T`
  have hbranch_ok : ∀ p ∈ T, cubeFalsified ρ p.1 = false →
      let cube' := reindexClause f (applyRestToClause ρ p.1)
      (∀ y : ℕ → Bool, ((body p).filter fun q => evalCube y q.1).length =
        if evalCube y cube' then 1 else 0) ∧
      (body p).length ≤ 2 ^ K1 ∧
      ∀ q ∈ body p,
        ClauseValid f.length (D + K1) q.1 ∧
        CNFValid f.length (W - 1) q.2 ∧
        (∀ l₁ ∈ q.1, ∀ c ∈ q.2, ∀ l₂ ∈ c, l₁.1 ≠ l₂.1) ∧
        ∀ y : ℕ → Bool, evalCube y q.1 = true → evalCNF y q.2 = fn (restrictAssign ρ y) := by
    intro p hp hnf
    obtain ⟨hpc, hpφ, hpdj, hpev⟩ := hT_mem p hp
    have hcube'_val : ClauseValid f.length D (reindexClause f (applyRestToClause ρ p.1)) :=
      clauseValid_applyRest_reindex hρ_len hpc
    have hφ_mem : p.2 ∈ allCnfs :=
      List.mem_flatMap.2 ⟨T, List.getElem_mem hi, List.mem_map.2 ⟨p, hp, rfl⟩⟩
    dsimp only [body]
    split_ifs with hfal
    · refine ⟨fun y => ?_, Nat.one_le_two_pow, fun q hq => ?_⟩
      · simp only [List.filter_cons, List.filter_nil]
        cases evalCube y (reindexClause f (applyRestToClause ρ p.1)) <;> simp
      · simp only [List.mem_singleton] at hq; subst hq
        refine ⟨⟨hcube'_val.1, hcube'_val.2.1.trans (Nat.le_add_right D K1), hcube'_val.2.2⟩,
          fun c hc => by
            simp only [List.mem_singleton] at hc; subst hc
            exact ⟨List.nodup_nil, Nat.zero_le _, fun _ h => by simp at h⟩,
          fun _ _ c hc _ hl => by simp only [List.mem_singleton] at hc; subst hc; simp at hl,
          fun y hy => ?_⟩
        have hcube_full : evalCube (restrictAssign ρ y) p.1 = true := by
          rw [evalCube_restrictAssign, hnf]; simpa using hy
        dsimp only [fn]
        rw [← hpev (restrictAssign ρ y) hcube_full, evalCNF_restrictAssign]
        simp [applyRestToCNF_eq, hfal, reindexCNF, reindexClause]
    · have hfal_b : p.2.any (clauseFalsified ρ) = false := Bool.eq_false_iff.2 hfal
      rcases hρ_cnfs p.2 hφ_mem with hfal' | ⟨hD_lt, hU_lt⟩
      · exact absurd hfal' hfal
      · set U_raw := (hittingVars (greedyDisjoint B p.2)).filter fun v =>
          (ρ.getD v (some false)).isNone
        set U := U_raw.map f.idxOf
        have hU_len_le : U.length ≤ K1 := by simp only [U, List.length_map]; omega
        have htake : U.take K1 = U := List.take_of_length_le hU_len_le
        rw [htake]
        have hU_raw_mem_f : ∀ v ∈ U_raw, v ∈ f := by
          intro v hv
          simp only [U_raw, List.mem_filter, Option.isNone_iff_eq_none] at hv
          obtain ⟨c, hc, l, hl, rfl⟩ := (mem_hittingVars_iff _ _).1 hv.1
          have hvlt : l.1 < ρ.length := hρ_len ▸ (hpφ c (greedyDisjoint_subset B p.2 c hc)).2.2 l hl
          refine (mem_freeVars_iff ρ l.1).2 ⟨hvlt, ?_⟩
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hvlt, Option.getD_some] at hv ⊢
          exact hv.2
        have hU_nd : U.Nodup := by
          refine List.Nodup.map_on (fun u hu v hv heq =>
            idxOf_injOn_freeVars (hU_raw_mem_f u hu) (hU_raw_mem_f v hv) heq)
            ((hittingVars_nodup _).filter _)
        have hU_ltM : ∀ u ∈ U, u < f.length := by
          intro u hu
          simp only [U, List.mem_map] at hu
          rcases hu with ⟨v, hv, rfl⟩
          exact idxOf_lt_length_freeVars (hU_raw_mem_f v hv)
        have hU_disj : ∀ u ∈ U, ∀ l ∈ reindexClause f (applyRestToClause ρ p.1), l.1 ≠ u := by
          intro u hu l hl heq
          simp only [U, List.mem_map] at hu
          rcases hu with ⟨v, hv, rfl⟩
          simp only [reindexClause, applyRestToClause_eq, List.mem_map, List.mem_filter,
            Option.isNone_iff_eq_none] at hl
          rcases hl with ⟨l', ⟨hl', hnone⟩, rfl⟩
          have hl'_mem_f : l'.1 ∈ f :=
            (mem_freeVars_iff ρ l'.1).2 ⟨hρ_len ▸ hpc.2.2 l' hl', hnone⟩
          have heqv := idxOf_injOn_freeVars hl'_mem_f (hU_raw_mem_f v hv) heq
          have hv_hit : v ∈ hittingVars (greedyDisjoint B p.2) := (List.mem_filter.1 hv).1
          obtain ⟨c, hc, l₂, hl₂, hlv⟩ := (mem_hittingVars_iff _ _).1 hv_hit
          exact hpdj l' hl' c (greedyDisjoint_subset B p.2 c hc) l₂ hl₂ (heqv.trans hlv.symm)
        have hφ'_val : CNFValid f.length W (reindexCNF f (applyRestToCNF ρ p.2)) :=
          cnfValid_applyRest_reindex hρ_len hpφ
        have hφ'_disj : ∀ l₁ ∈ reindexClause f (applyRestToClause ρ p.1),
            ∀ c ∈ reindexCNF f (applyRestToCNF ρ p.2), ∀ l₂ ∈ c, l₁.1 ≠ l₂.1 := by
          intro l₁ hl₁ c hc l₂ hl₂ heq
          simp only [reindexClause, applyRestToClause_eq, List.mem_map, List.mem_filter,
            Option.isNone_iff_eq_none] at hl₁
          rcases hl₁ with ⟨l₁', ⟨hl₁', hnone1⟩, rfl⟩
          simp only [reindexCNF, applyRestToCNF_eq, hfal_b, Bool.false_eq_true, ↓reduceIte,
            List.mem_map, List.mem_filter] at hc
          rcases hc with ⟨_, ⟨c', ⟨hc', _⟩, rfl⟩, rfl⟩
          simp only [reindexClause, applyRestToClause_eq, List.mem_map, List.mem_filter,
            Option.isNone_iff_eq_none] at hl₂
          rcases hl₂ with ⟨l₂', ⟨hl₂', hnone2⟩, rfl⟩
          have hm1 : l₁'.1 ∈ f := (mem_freeVars_iff ρ l₁'.1).2 ⟨hρ_len ▸ hpc.2.2 l₁' hl₁', hnone1⟩
          have hm2 : l₂'.1 ∈ f :=
            (mem_freeVars_iff ρ l₂'.1).2 ⟨hρ_len ▸ (hpφ c' hc').2.2 l₂' hl₂', hnone2⟩
          exact hpdj l₁' hl₁' c' hc' l₂' hl₂' (idxOf_injOn_freeVars hm1 hm2 heq)
        have hφ'_eval : ∀ y : ℕ → Bool,
            evalCube y (reindexClause f (applyRestToClause ρ p.1)) = true →
            evalCNF y (reindexCNF f (applyRestToCNF ρ p.2)) = fn (restrictAssign ρ y) := by
          intro y hy
          rw [← evalCNF_restrictAssign]
          exact hpev (restrictAssign ρ y) (by rw [evalCube_restrictAssign, hnf]; simpa using hy)
        have hφ'_hit : W ≥ 1 → ∀ c ∈ reindexCNF f (applyRestToCNF ρ p.2), c.length = W →
            ∃ l ∈ c, l.1 ∈ U := by
          intro hW1 c hc hlenW
          simp only [reindexCNF, applyRestToCNF_eq, hfal_b, Bool.false_eq_true, ↓reduceIte,
            List.mem_map, List.mem_filter] at hc
          rcases hc with ⟨_, ⟨c', ⟨hc', _⟩, rfl⟩, rfl⟩
          have hlen_app : (applyRestToClause ρ c').length = W := by
            simpa [reindexClause] using hlenW
          have hc'_len : c'.length = W := by
            have h1 := (hpφ c' hc').2.1
            have h2 := List.length_filter_le (fun l : Lit => (ρ.getD l.1 none).isNone) c'
            change (c'.filter fun l => (ρ.getD l.1 none).isNone).length = W at hlen_app
            omega
          have hc'_ne : c' ≠ [] := by intro h0; subst h0; simp at hc'_len; omega
          obtain ⟨l', hl', hl'_hit⟩ := greedyDisjoint_hits_all B p.2 hD_lt c' hc' hc'_ne
          have hfilt_eq : (c'.filter fun l => (ρ.getD l.1 none).isNone).length = c'.length := by
            change (applyRestToClause ρ c').length = c'.length; omega
          have hl'_none : (ρ.getD l'.1 none).isNone = true :=
            List.length_filter_eq_length_iff.1 hfilt_eq l' hl'
          have hl'_mem_apply : l' ∈ applyRestToClause ρ c' :=
            List.mem_filter.2 ⟨hl', hl'_none⟩
          have hl'_lt : l'.1 < ρ.length := hρ_len ▸ (hpφ c' hc').2.2 l' hl'
          have hl'_none_f : (ρ.getD l'.1 (some false)).isNone = true := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl'_lt,
              Option.getD_some] at hl'_none ⊢
            exact hl'_none
          refine ⟨(f.idxOf l'.1, l'.2),
            List.mem_map.2 ⟨l', hl'_mem_apply, rfl⟩,
            List.mem_map.2 ⟨l'.1, List.mem_filter.2 ⟨hl'_hit, hl'_none_f⟩, rfl⟩⟩
        obtain ⟨hfilt_b, hlen_b, hmem_b⟩ :=
          branchOnVars_spec hU_nd hU_ltM hU_disj hcube'_val hφ'_val hφ'_disj hφ'_eval hφ'_hit
        refine ⟨hfilt_b, hlen_b ▸ Nat.pow_le_pow_right (by omega) hU_len_le, fun q hq => ?_⟩
        obtain ⟨hqc, hqφ, hqdj, hqev⟩ := hmem_b q hq
        exact ⟨⟨hqc.1, hqc.2.1.trans (Nat.add_le_add_left hU_len_le D), hqc.2.2⟩, hqφ, hqdj, hqev⟩
  set T_surv := T.filter fun p => !cubeFalsified ρ p.1
  refine ⟨fun y => ?_, ?_, fun q hq => ?_⟩
  · have hfilt_fm : ∀ (l : PartitionTree CNF),
        (∀ p ∈ l, cubeFalsified ρ p.1 = false →
          ((body p).filter fun q => evalCube y q.1).length =
            if evalCube y (reindexClause f (applyRestToClause ρ p.1)) then 1 else 0) →
        ((l.filter fun p => !cubeFalsified ρ p.1).flatMap body |>.filter
          fun q => evalCube y q.1).length =
        (l.filter fun p => evalCube (restrictAssign ρ y) p.1).length := by
      intro l hl
      induction l with
      | nil => simp
      | cons a tl ih =>
        have htl := ih (fun p hp hnf => hl p (List.mem_cons_of_mem _ hp) hnf)
        simp only [List.filter_cons]
        cases hcf : cubeFalsified ρ a.1 with
        | true =>
          have hev_a : evalCube (restrictAssign ρ y) a.1 = false := by
            rw [evalCube_restrictAssign, hcf]; rfl
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hev_a]
          exact htl
        | false =>
          have hev_a : evalCube (restrictAssign ρ y) a.1 =
              evalCube y (reindexClause f (applyRestToClause ρ a.1)) := by
            rw [evalCube_restrictAssign, hcf]; rfl
          simp only [Bool.not_false, ↓reduceIte, List.flatMap_cons, List.filter_append,
            List.length_append, hev_a, hl a (List.mem_cons_self ..) hcf]
          rw [htl]
          cases evalCube y (reindexClause f (applyRestToClause ρ a.1)) <;> simp [Nat.add_comm]
    rw [hfilt_fm T (fun p hp hnf => (hbranch_ok p hp hnf).1 y)]
    exact hT_part (restrictAssign ρ y)
  · have h1 : (T_surv.flatMap body).length ≤ T_surv.length * 2 ^ K1 :=
      length_flatMap_le T_surv body (2 ^ K1) fun p hp => by
        obtain ⟨hpT, hnf⟩ := List.mem_filter.1 hp
        exact (hbranch_ok p hpT (by simpa using hnf)).2.1
    have h2 : T_surv.length ≤ 2 ^ D := (List.length_filter_le _ _).trans hT_len
    calc (T_surv.flatMap body).length
        ≤ T_surv.length * 2 ^ K1 := h1
      _ ≤ 2 ^ D * 2 ^ K1 := Nat.mul_le_mul_right _ h2
      _ = 2 ^ (D + K1) := (pow_add 2 D K1).symm
  · dsimp only [T_surv] at hq
    simp only [List.mem_flatMap, List.mem_filter, Bool.not_eq_true'] at hq
    rcases hq with ⟨p, ⟨hpT, hnf⟩, hq_body⟩
    exact (hbranch_ok p hpT hnf).2.2 q hq_body

private theorem evalClause_eq_of_eq_lt {M K : ℕ} {c : Clause} (hc : ClauseValid M K c)
    {x₁ x₂ : ℕ → Bool} (heq : ∀ v < M, x₁ v = x₂ v) :
    evalClause x₁ c = evalClause x₂ c := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    simp only [evalClause_eq, List.any_cons]
    have hl : l.1 < M := hc.2.2 l (List.mem_cons_self ..)
    have hls : ClauseValid M K ls :=
      ⟨(List.nodup_cons.1 hc.1).2, by have := hc.2.1; simp at this; omega,
        fun l' hl' => hc.2.2 l' (List.mem_cons_of_mem _ hl')⟩
    exact congrArg₂ (· || ·) (by rw [heq l.1 hl]) (ih hls)

private theorem evalCNF_eq_of_eq_lt {M K : ℕ} {φ : CNF} (hφ : CNFValid M K φ)
    {x₁ x₂ : ℕ → Bool} (heq : ∀ v < M, x₁ v = x₂ v) :
    evalCNF x₁ φ = evalCNF x₂ φ := by
  induction φ with
  | nil => rfl
  | cons c cs ih =>
    simp only [evalCNF_eq, List.all_cons]
    exact congrArg₂ (· && ·) (evalClause_eq_of_eq_lt (hφ c (List.mem_cons_self ..)) heq)
      (ih (fun c' hc' => hφ c' (List.mem_cons_of_mem _ hc')))

private theorem evalCNF_zero_width {M : ℕ} {φ : CNF} (hφ : CNFValid M 0 φ) (y : ℕ → Bool) :
    evalCNF y φ = !φ.any List.isEmpty := by
  cases h : φ.any List.isEmpty with
  | true =>
    simp only [Bool.not_true, evalCNF_eq, List.all_eq_false]
    simp only [List.any_eq_true, List.isEmpty_iff] at h
    rcases h with ⟨c, hc, rfl⟩
    exact ⟨[], hc, by simp [evalClause_eq]⟩
  | false =>
    simp only [Bool.not_false, evalCNF_eq, List.all_eq_true]
    intro c hc
    have hlen0 : c.length ≤ 0 := (hφ c hc).2.1
    have hnil : c = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen0)
    simp only [List.any_eq_false, List.isEmpty_iff] at h
    exact absurd hnil (h c hc)

private theorem freeVars_replicate_none (M : ℕ) :
    freeVars (List.replicate M none) = List.range M := by
  unfold freeVars
  rw [List.length_replicate, List.filter_eq_self]
  intro v hv
  simp only [List.mem_range] at hv
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hv, Option.getD_some]
  rfl

private theorem restrictAssign_replicate_none {M : ℕ} (y : ℕ → Bool) {v : ℕ} (hv : v < M) :
    restrictAssign (List.replicate M none) y v = y v := by
  simp only [restrictAssign, extendAssign_eq, reindexAssign, freeVars_replicate_none]
  rw [List.getD_eq_getElem?_getD, List.getElem?_replicate, ite_eq_left hv, Option.getD_some]
  have hidx : (List.range M).idxOf v = v := by
    have := List.Nodup.idxOf_getElem List.nodup_range v (by rw [List.length_range]; exact hv)
    simpa [List.getElem_range] using this
  rw [hidx]

/-- Soundness of the `K`-round CNF-to-`PartitionTree Bool` collapse `collapseCNFs`. -/
theorem collapseCNFs_spec (K K1 M Q B : ℕ) (cnfs : List CNF)
    (hM : 1 ≤ M) (hQ : 3 ≤ Q)
    (hvalid : ∀ φ ∈ cnfs, CNFValid M K φ)
    (hbig : 8 * Q * (cnfs.length * 2 ^ (K * K1)) * (3 ^ K - 1) ^ B < (3 ^ K) ^ B)
    (hsmall : 8 * Q * (cnfs.length * 2 ^ (K * K1)) * (B * K) ^ K1 < Q ^ K1) :
    let res := collapseCNFs K K1 M Q B cnfs
    res.1.length = M ∧
    1 ≤ (freeVars res.1).length ∧
    M ≤ (2 * Q) ^ K * (freeVars res.1).length ∧
    res.2.length = cnfs.length ∧
    ∀ i (hi : i < cnfs.length) (hi' : i < res.2.length),
      PTreeValid (freeVars res.1).length (K * K1) res.2[i] ∧
      ∀ y : ℕ → Bool,
        evalPTree y res.2[i] = evalCNF (restrictAssign res.1 y) cnfs[i] := by
  dsimp only [collapseCNFs]
  set init : List (Option Bool) × List (PartitionTree CNF) :=
    (List.replicate M none, cnfs.map fun φ => [([], φ)])
  have hiter : ∀ r ≤ K,
      let st := (collapseOneRound K K1 Q B)^[r] init
      st.1.length = M ∧
      1 ≤ (freeVars st.1).length ∧
      M ≤ (2 * Q) ^ r * (freeVars st.1).length ∧
      st.2.length = cnfs.length ∧
      ∀ i (hi : i < st.2.length),
        PTreeCNFInv (freeVars st.1).length (r * K1) (K - r)
          (fun y => evalCNF (restrictAssign st.1 y) (cnfs.getD i [])) st.2[i] := by
    intro r
    induction r with
    | zero =>
      intro _
      simp only [Function.iterate_zero, id_eq, init, List.length_replicate, freeVars_replicate_none,
        List.length_range, pow_zero, one_mul, List.length_map, zero_mul, Nat.sub_zero]
      refine ⟨trivial, hM, le_rfl, trivial, fun i hi => ?_⟩
      simp only [List.getElem_map]
      refine ⟨fun x => by simp [evalCube, List.filter_cons], by simp, fun p hp => ?_⟩
      simp only [List.mem_singleton] at hp; subst hp
      have hget_cnfs : cnfs.getD i [] = cnfs[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
      rw [hget_cnfs]
      refine ⟨⟨List.nodup_nil, Nat.zero_le 0, fun _ h => by simp at h⟩,
        hvalid cnfs[i] (List.getElem_mem hi),
        fun _ h => by simp at h, fun y _ => ?_⟩
      exact (evalCNF_eq_of_eq_lt (hvalid cnfs[i] (List.getElem_mem hi))
        fun v hv => restrictAssign_replicate_none y hv).symm
    | succ r ih =>
      intro hr
      obtain ⟨hρ_len, hM_pos, hM_bound, hlen_eq, hinv⟩ := ih (Nat.le_of_succ_le hr)
      rw [Function.iterate_succ_apply']
      set st := (collapseOneRound K K1 Q B)^[r] init
      set fns : List ((ℕ → Bool) → Bool) :=
        cnfs.map fun φ y => evalCNF (restrictAssign st.1 y) φ
      have hinv_fns : ∀ i (hi : i < st.2.length),
          PTreeCNFInv (freeVars st.1).length (r * K1) (K - r)
            (fns.getD i fun _ => false) st.2[i] := by
        intro i hi
        have hi_c : i < cnfs.length := hlen_eq ▸ hi
        have h1 : fns.getD i (fun _ => false) = fun y =>
            evalCNF (restrictAssign st.1 y) (cnfs.getD i []) := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fns, hi_c]),
            Option.getD_some, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_c,
            Option.getD_some]
          simp [fns]
        rw [h1]; exact hinv i hi
      have hall_len : (st.2.flatMap fun T => T.map Prod.snd).length ≤
          cnfs.length * 2 ^ (K * K1) := by
        have hle1 : (st.2.flatMap fun T => T.map Prod.snd).length ≤
            st.2.length * 2 ^ (r * K1) :=
          length_flatMap_le st.2 (fun T => T.map Prod.snd) (2 ^ (r * K1)) fun T hT => by
            obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hT
            simpa using (hinv i hi).2.1
        rw [hlen_eq] at hle1
        have hpow : 2 ^ (r * K1) ≤ 2 ^ (K * K1) :=
          Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right K1 (Nat.le_of_succ_le hr))
        exact hle1.trans (Nat.mul_le_mul_left _ hpow)
      have hbig_step :
          8 * Q * (st.2.flatMap fun T => T.map Prod.snd).length * (3 ^ K - 1) ^ B < (3 ^ K) ^ B :=
        lt_of_le_of_lt
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hall_len)) hbig
      have hsmall_step :
          8 * Q * (st.2.flatMap fun T => T.map Prod.snd).length * (B * K) ^ K1 < Q ^ K1 :=
        lt_of_le_of_lt
          (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hall_len)) hsmall
      obtain ⟨h1_len, hfree_lt, h2_len, h2_inv, hcomp⟩ :=
        collapseOneRound_spec hQ (Nat.sub_le K r) hM_pos hinv_fns hbig_step hsmall_step
      have hpos_next : 1 ≤ (freeVars (collapseOneRound K K1 Q B st).1).length := by
        by_contra h0
        have heq0 : (freeVars (collapseOneRound K K1 Q B st).1).length = 0 := by omega
        rw [heq0, mul_zero] at hfree_lt
        omega
      refine ⟨h1_len.trans hρ_len, hpos_next, ?_, h2_len.trans hlen_eq, fun i hi => ?_⟩
      · calc M ≤ (2 * Q) ^ r * (freeVars st.1).length := hM_bound
          _ ≤ (2 * Q) ^ r * (2 * Q * (freeVars (collapseOneRound K K1 Q B st).1).length) :=
            Nat.mul_le_mul_left _ (Nat.le_of_lt hfree_lt)
          _ = (2 * Q) ^ (r + 1) * (freeVars (collapseOneRound K K1 Q B st).1).length := by
            rw [pow_succ]; ring
      · have hstep_inv := h2_inv i hi
        have hi_c : i < cnfs.length := (h2_len.trans hlen_eq) ▸ hi
        have hget_c : cnfs.getD i [] = cnfs[i] := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi_c, Option.getD_some]
        have hfn_eq : (fun y => (fns.getD i fun _ => false)
            (restrictAssign (findRestriction K K1 (freeVars st.1).length Q B
              (st.2.flatMap fun T => T.map Prod.snd)) y)) =
            (fun y => evalCNF (restrictAssign (collapseOneRound K K1 Q B st).1 y)
              (cnfs.getD i [])) := by
          funext y
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [fns, hi_c]),
            Option.getD_some, hget_c]
          simp only [fns, List.getElem_map]
          exact (evalCNF_eq_of_eq_lt (hvalid cnfs[i] (List.getElem_mem hi_c))
            fun v hv => hcomp y v (hρ_len.symm ▸ hv)).symm
        rw [hfn_eq] at hstep_inv
        have hD_eq : r * K1 + K1 = (r + 1) * K1 := by ring
        have hW_eq : K - r - 1 = K - (r + 1) := by omega
        rwa [hD_eq, hW_eq] at hstep_inv
  obtain ⟨hρ_len, hpos, hM_bound, hlen_eq, hinv⟩ := hiter K le_rfl
  refine ⟨hρ_len, hpos, hM_bound, by rw [List.length_map, hlen_eq], fun i hi hi' => ?_⟩
  have hi_st : i < ((collapseOneRound K K1 Q B)^[K] init).2.length := hlen_eq.symm ▸ hi
  obtain ⟨hpart, hlen, hmem⟩ := hinv i hi_st
  simp only [List.getElem_map]
  set T := ((collapseOneRound K K1 Q B)^[K] init).2[i]
  refine ⟨⟨?_, by simp [hlen], fun p hp => ?_⟩, fun y => ?_⟩
  · intro y
    rw [List.filter_map]
    simpa [Function.comp_def] using hpart y
  · simp only [List.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩
    exact (hmem q hq).1
  · obtain ⟨q, hq, hqcube, huniq⟩ := exists_unique_of_filter_length_one (hpart y)
    have hev_pt : evalPTree y (T.map fun p => (p.1, !p.2.any List.isEmpty)) =
        !q.2.any List.isEmpty := by
      rw [Bool.eq_iff_iff]
      simp only [evalPTree, List.any_eq_true, List.mem_map, Bool.and_eq_true]
      constructor
      · rintro ⟨_, ⟨p, hp, rfl⟩, hpc, hpb⟩
        exact huniq p hp hpc ▸ hpb
      · intro h
        exact ⟨(q.1, !q.2.any List.isEmpty), ⟨q, hq, rfl⟩, hqcube, h⟩
    rw [hev_pt]
    have hW0 : CNFValid (freeVars ((collapseOneRound K K1 Q B)^[K] init).1).length 0 q.2 := by
      simpa using (hmem q hq).2.1
    rw [← evalCNF_zero_width hW0 y]
    have hget_c : cnfs.getD i [] = cnfs[i] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    rw [← hget_c]
    exact (hmem q hq).2.2.2 y hqcube

theorem evalCube_eq (x : ℕ → Bool) (cube : Clause) :
    evalCube x cube = cube.all fun l => x l.1 == l.2 := rfl

theorem evalPTree_eq (x : ℕ → Bool) (T : PartitionTree Bool) :
    evalPTree x T = T.any fun p => evalCube x p.1 && p.2 := rfl

theorem negPTree_eq (T : PartitionTree Bool) :
    negPTree T = T.map fun p => (p.1, !p.2) := rfl

theorem ptreeToCNF_eq (T : PartitionTree Bool) :
    ptreeToCNF T = (T.filter fun p => !p.2).map fun p => p.1.map fun l => (l.1, !l.2) := rfl

theorem freeVars_eq (ρ : List (Option Bool)) :
    freeVars ρ = (List.range ρ.length).filter fun v => (ρ.getD v (some false)).isNone := rfl

theorem reindexAssign_eq (f : List ℕ) (y : ℕ → Bool) (v : ℕ) :
    reindexAssign f y v = y (f.idxOf v) := rfl

theorem restrictAssign_eq (ρ : List (Option Bool)) (y : ℕ → Bool) (v : ℕ) :
    restrictAssign ρ y v = extendAssign ρ (reindexAssign (freeVars ρ) y) v := rfl

theorem reindexClause_eq (f : List ℕ) (c : Clause) :
    reindexClause f c = c.map fun l => (f.idxOf l.1, l.2) := rfl

theorem reindexCNF_eq (f : List ℕ) (φ : CNF) :
    reindexCNF f φ = φ.map (reindexClause f) := rfl

theorem cubeFalsified_eq (ρ : List (Option Bool)) (cube : Clause) :
    cubeFalsified ρ cube = cube.any (litFalsified ρ) := rfl

theorem restrictReindexPTree_eq (ρ : List (Option Bool)) (T : PartitionTree Bool) :
    restrictReindexPTree ρ T =
      let f := freeVars ρ
      (T.filter fun p => !cubeFalsified ρ p.1).map fun p =>
        (reindexClause f (applyRestToClause ρ p.1), p.2) := rfl

theorem composeRest_eq (ρ₁ ρ₂ : List (Option Bool)) :
    composeRest ρ₁ ρ₂ =
      let f := freeVars ρ₁
      (List.range ρ₁.length).map fun v =>
        match ρ₁.getD v none with | some b => some b | none => ρ₂.getD (f.idxOf v) none := rfl

theorem clauseSatVar_eq (u : ℕ) (b : Bool) (c : Clause) :
    clauseSatVar u b c = c.any fun l => (l.1 == u) && (l.2 == b) := rfl

theorem clauseDelVar_eq (u : ℕ) (c : Clause) :
    clauseDelVar u c = c.filter fun l => decide (l.1 ≠ u) := rfl

theorem substCNFVar_eq (u : ℕ) (b : Bool) (φ : CNF) :
    substCNFVar u b φ =
      if φ.any fun c => !clauseSatVar u b c && (clauseDelVar u c).isEmpty then [[]]
      else (φ.filter fun c => !clauseSatVar u b c).map (clauseDelVar u) := rfl

theorem collapseCNFs_eq (K K1 M Q B : ℕ) (cnfs : List CNF) :
    collapseCNFs K K1 M Q B cnfs =
      let init : List (Option Bool) × List (PartitionTree CNF) :=
        (List.replicate M none, cnfs.map fun φ => [([], φ)])
      let final := (collapseOneRound K K1 Q B)^[K] init
      (final.1, final.2.map fun T => T.map fun p => (p.1, !p.2.any List.isEmpty)) := rfl

end Papers.toc_v013a004
