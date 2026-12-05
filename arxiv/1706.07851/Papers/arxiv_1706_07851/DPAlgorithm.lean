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

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.DotProduct
public import Papers.arxiv_1706_07851.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Chain
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Rat.Cast.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dynamic Programming Algorithm, Correctness (Lemma 3), and System Bound (Lemma 5)

This module formalizes Algorithm 1 of Kloster et al. (`arXiv:1706.07851`, Section 3 & Appendix A),
proving its correctness (`Lemma \ref{lem:correctness}`, `main.tex:482-500`), the upper bound on
distinct consistent linear systems per dynamic programming table (`Lemma \ref{lem:linear-systems}`,
`main.tex:546-562`), and stating `Conjecture \ref{conjecture}` (`main.tex:1144-1148`) together with
its unique-recovery consequence (`main.tex:1151-1153`).

## Main definitions

* `binVec`: indicator vector in `Fin k → ℚ` of a binary row `u : Fin k → Bool`.
* `BinEq`, `BinSystem`, `BinSystem.solSet`, `BinSystem.rank`: binary linear systems `A w = b`.
* `dpTable`, `dpFinalTable`: Algorithm 1's dynamic programming tables `T_i` (`1 ≤ i ≤ |V| - 1`)
  and final table `T_n`, identifying reduced consistent linear systems by their canonical rational
  affine solution spaces.
* `MinDecompFullRankConjecture`: Conjecture 13 (`main.tex:1144-1148`).

## Main results

* `dpFinalTable_correct_int`: **Lemma 3 (`lem:correctness`)** for all integer weight vectors
  `w : Fin k → ℤ`.
* `dpFinalTable_correct_pos`: **Lemma 3 (`lem:correctness`)** for positive-integer flow
  decompositions, characterizing `HasExactFlowDecomp G f k`.
* `card_dpSystems_le`: **Lemma 5 (`lem:linear-systems`)**: for every `k ≥ 1`, each DP table `T_i`
  contains at most `4^(k^2) / (k! * k^k)` distinct consistent linear systems (proved unconditionally
  via row-space codimension stratification).
* `unique_solution_of_full_rank`: if a consistent system has rank `k`, its rational solution is
  unique, capturing the Section 6 remark following Conjecture 13.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset

/-! ### Binary linear systems and solution spaces -/

/-- Rational `{0, 1}`-indicator vector of a Boolean mask `u : Fin k → Bool`. -/
@[expose] def binVec {k : ℕ} (u : Fin k → Bool) : Fin k → ℚ :=
  fun j => if u j then 1 else 0

theorem binVec_apply {k : ℕ} (u : Fin k → Bool) (j : Fin k) :
    binVec u j = if u j then 1 else 0 := rfl

theorem binVec_injective (k : ℕ) : Function.Injective (binVec (k := k)) := by
  intro u v h
  funext j
  have hj := congrFun h j
  simp only [binVec] at hj
  cases hu : u j <;> cases hv : v j <;> simp [hu, hv] at hj ⊢

/-- A single binary linear equation `∑_{j : mask j} w_j = rhs`. -/
@[ext]
structure BinEq (k : ℕ) where
  /-- Binary row vector in `{0, 1}^k`. -/
  mask : Fin k → Bool
  /-- Nonnegative integer right-hand side (a flow value). -/
  rhs : ℕ
  deriving DecidableEq

/-- A finite binary linear system `A w = b`. -/
abbrev BinSystem (k : ℕ) := List (BinEq k)

/-- Rational satisfaction of a binary linear equation `mask · w = rhs`. -/
@[expose] def BinEq.Satisfies {k : ℕ} (eq : BinEq k) (w : Fin k → ℚ) : Prop :=
  dotProduct (binVec eq.mask) w = (eq.rhs : ℚ)

theorem BinEq.satisfies_iff_dotProduct {k : ℕ} (eq : BinEq k) (w : Fin k → ℚ) :
    eq.Satisfies w ↔ dotProduct (binVec eq.mask) w = (eq.rhs : ℚ) := Iff.rfl

theorem BinEq.satisfies_iff_sum {k : ℕ} (eq : BinEq k) (w : Fin k → ℚ) :
    eq.Satisfies w ↔ (∑ j : Fin k, if eq.mask j then w j else (0 : ℚ)) = (eq.rhs : ℚ) := by
  simp only [Satisfies, dotProduct, binVec]
  refine Iff.of_eq (congrArg (· = (eq.rhs : ℚ)) (sum_congr rfl fun j _ => ?_))
  cases eq.mask j <;> simp

/-- Rational solution set `{ w ∈ ℚ^k | A w = b }` of a binary linear system `L`. -/
@[expose] def BinSystem.solSet {k : ℕ} (L : BinSystem k) : Set (Fin k → ℚ) :=
  { w | ∀ eq ∈ L, eq.Satisfies w }

theorem BinSystem.mem_solSet {k : ℕ} (L : BinSystem k) (w : Fin k → ℚ) :
    w ∈ L.solSet ↔ ∀ eq ∈ L, eq.Satisfies w := Iff.rfl

/-- Row space of a binary linear system `L` in `ℚ^k`. -/
def BinSystem.rowSpace {k : ℕ} (L : BinSystem k) : Submodule ℚ (Fin k → ℚ) :=
  Submodule.span ℚ ((fun eq : BinEq k => binVec eq.mask) '' { eq | eq ∈ L })

/-- Rank of a binary linear system `L` over `ℚ`. -/
noncomputable def BinSystem.rank {k : ℕ} (L : BinSystem k) : ℕ :=
  Module.finrank ℚ L.rowSpace

theorem BinSystem.rank_eq_finrank_rowSpace {k : ℕ} (L : BinSystem k) :
    L.rank = Module.finrank ℚ L.rowSpace := by rfl

theorem BinSystem.mem_rowSpace_of_mem {k : ℕ} {L : BinSystem k} {eq : BinEq k} (h : eq ∈ L) :
    binVec eq.mask ∈ L.rowSpace :=
  Submodule.subset_span ⟨eq, h, rfl⟩

/-- The subspace of linear forms that are constant on a set `S ⊆ ℚ^k`. -/
def affineAnnihilator {k : ℕ} (S : Set (Fin k → ℚ)) : Submodule ℚ (Fin k → ℚ) where
  carrier := { a | ∃ c : ℚ, ∀ w ∈ S, dotProduct a w = c }
  zero_mem' := ⟨0, fun _ _ => by simp [dotProduct]⟩
  add_mem' := by
    rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca + cb, fun w hw => ?_⟩
    rw [add_dotProduct, ha w hw, hb w hw]
  smul_mem' := by
    rintro r a ⟨ca, ha⟩
    refine ⟨r * ca, fun w hw => ?_⟩
    rw [smul_dotProduct, ha w hw, smul_eq_mul]

theorem affineAnnihilator_mono {k : ℕ} {S₁ S₂ : Set (Fin k → ℚ)} (h : S₁ ⊆ S₂) :
    affineAnnihilator S₂ ≤ affineAnnihilator S₁ := by
  rintro a ⟨c, hc⟩
  exact ⟨c, fun w hw => hc w (h hw)⟩

theorem rowSpace_le_affineAnnihilator {k : ℕ} (L : BinSystem k) :
    L.rowSpace ≤ affineAnnihilator L.solSet := by
  rw [BinSystem.rowSpace, Submodule.span_le]
  rintro _ ⟨eq, heq, rfl⟩
  exact ⟨(eq.rhs : ℚ), fun w hw => hw eq heq⟩

/-- Subsingleton solution set when the annihilator has full dimension `k`. -/
theorem subsingleton_of_finrank_affineAnnihilator_eq {k : ℕ} {S : Set (Fin k → ℚ)}
    (h : Module.finrank ℚ (affineAnnihilator S) = k) : S.Subsingleton := by
  have htop : affineAnnihilator S = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by simpa [Module.finrank_fin_fun] using h)
  intro w₁ hw₁ w₂ hw₂
  funext j
  have hmem : Pi.single j (1 : ℚ) ∈ affineAnnihilator S := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := hmem
  have h1 := hc w₁ hw₁
  have h2 := hc w₂ hw₂
  simp only [single_dotProduct, one_mul] at h1 h2
  exact h1.trans h2.symm

/-- **Consequence of Conjecture 13 (`main.tex:1151-1153`)**: if a consistent linear system `L`
has full rank `k`, then it admits a unique rational solution (so no ILP search is needed). -/
theorem unique_solution_of_full_rank {k : ℕ} (L : BinSystem k) (hcons : L.solSet.Nonempty)
    (hrank : L.rank = k) : ∃! w : Fin k → ℚ, w ∈ L.solSet := by
  obtain ⟨w₀, hw₀⟩ := hcons
  refine ⟨w₀, hw₀, fun w hw => ?_⟩
  have hle : k ≤ Module.finrank ℚ (affineAnnihilator L.solSet) := by
    calc k = L.rank := hrank.symm
      _ = Module.finrank ℚ L.rowSpace := rfl
      _ ≤ Module.finrank ℚ (affineAnnihilator L.solSet) :=
          Submodule.finrank_mono (rowSpace_le_affineAnnihilator L)
  have hge : Module.finrank ℚ (affineAnnihilator L.solSet) ≤ k := by
    simpa [Module.finrank_fin_fun] using Submodule.finrank_le (affineAnnihilator L.solSet)
  exact subsingleton_of_finrank_affineAnnihilator_eq (le_antisymm hge hle) hw hw₀

/-! ### Algorithm 1: Dynamic programming tables `T_i` -/

section DP

variable {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]

/-- Binary constraint induced by arc `a` under a routing `g : Routing G ord i k`:
`∑_{j : g j = a} w_j = f(a)`. -/
@[expose] def routingArcEq {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) {i k : ℕ}
    (g : Routing G ord i k) (a : A) : BinEq k :=
  ⟨fun j => decide ((g.toFun j).val = a), f.val a⟩

theorem routingArcEq_mask {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) {i k : ℕ}
    (g : Routing G ord i k) (a : A) (j : Fin k) :
    (routingArcEq ord f g a).mask j = decide ((g.toFun j).val = a) := rfl

theorem routingArcEq_rhs {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) {i k : ℕ}
    (g : Routing G ord i k) (a : A) :
    (routingArcEq ord f g a).rhs = f.val a := rfl

/-- Solution set cut out by the constraints on all arcs of `G.outArcs v` under routing `g`. -/
@[expose] def vertexConstraintSet {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) {i k : ℕ}
    (v : V) (g : Routing G ord i k) : Set (Fin k → ℚ) :=
  { w | ∀ a ∈ G.outArcs v, (routingArcEq ord f g a).Satisfies w }

theorem mem_vertexConstraintSet {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) {i k : ℕ}
    (v : V) (g : Routing G ord i k) (w : Fin k → ℚ) :
    w ∈ vertexConstraintSet ord f v g ↔
      ∀ a ∈ G.outArcs v, (routingArcEq ord f g a).Satisfies w := Iff.rfl

/-- Initial total-flow constraint `L_0`: `∑_{j : Fin k} w_j = F`. -/
@[expose] def initConstraintSet {G : StDAG V A} (f : StFlow G) (k : ℕ) : Set (Fin k → ℚ) :=
  { w | (⟨fun _ => true, f.totalFlow⟩ : BinEq k).Satisfies w }

theorem mem_initConstraintSet {G : StDAG V A} (f : StFlow G) (k : ℕ) (w : Fin k → ℚ) :
    w ∈ initConstraintSet f k ↔ (⟨fun _ => true, f.totalFlow⟩ : BinEq k).Satisfies w := Iff.rfl

/-- **Algorithm 1 DP table `T_i`** (`1 ≤ i ≤ |V| - 1`): pairs `(g, S)` where `g` is a routing
of `k` paths across `A^+(S_i)` and `S ⊆ ℚ^k` is the nonempty affine solution space of the reduced
consistent linear system accumulated along some chain of extensions `g_1, ..., g_i = g`. -/
def dpTable (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k : ℕ) :
    (i : ℕ) → Set (Routing G ord i k × Set (Fin k → ℚ))
  | 0 => ∅
  | 1 =>
    { p | p.2 = initConstraintSet f k ∩ vertexConstraintSet ord f G.s p.1 ∧ p.2.Nonempty }
  | i + 2 =>
    if hi : i + 2 < Fintype.card V then
      { p | ∃ g : Routing G ord (i + 1) k, ∃ S : Set (Fin k → ℚ),
          (g, S) ∈ dpTable G ord f k (i + 1) ∧
          IsExtension ord (by omega) g p.1 ∧
          p.2 = S ∩ vertexConstraintSet ord f (ord.vertex ⟨i + 1, by omega⟩) p.1 ∧
          p.2.Nonempty }
    else ∅

/-- Distinct consistent linear systems (canonical affine solution spaces) appearing in `T_i`. -/
def dpSystems (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k i : ℕ) :
    Set (Set (Fin k → ℚ)) :=
  Prod.snd '' dpTable G ord f k i

/-- Final DP table `T_n` (`main.tex:474-478`, `L1234-1239`): the distinct consistent linear
systems surviving after visiting all vertices up to `v_{n-1}` (since `v_n = t` has no out-arcs
in `G` and only collapses all paths onto the dummy arc `a_t`). -/
def dpFinalTable (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k : ℕ) :
    Set (Set (Fin k → ℚ)) :=
  dpSystems G ord f k (Fintype.card V - 1)

theorem mem_dpTable_one {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) (k : ℕ)
    (g : Routing G ord 1 k) (S : Set (Fin k → ℚ)) :
    (g, S) ∈ dpTable G ord f k 1 ↔
      S = initConstraintSet f k ∩ vertexConstraintSet ord f G.s g ∧ S.Nonempty :=
  Iff.rfl

theorem mem_dpTable_succ_succ {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) (k i : ℕ)
    (hi : i + 2 < Fintype.card V) (g' : Routing G ord (i + 2) k) (S' : Set (Fin k → ℚ)) :
    (g', S') ∈ dpTable G ord f k (i + 2) ↔
      ∃ g : Routing G ord (i + 1) k, ∃ S : Set (Fin k → ℚ),
        (g, S) ∈ dpTable G ord f k (i + 1) ∧
        IsExtension ord (by omega) g g' ∧
        S' = S ∩ vertexConstraintSet ord f (ord.vertex ⟨i + 1, by omega⟩) g' ∧
        S'.Nonempty := by
  simp [dpTable, hi]

theorem mem_dpFinalTable_iff {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) (k : ℕ)
    (S : Set (Fin k → ℚ)) :
    S ∈ dpFinalTable G ord f k ↔
      ∃ g : Routing G ord (Fintype.card V - 1) k,
        (g, S) ∈ dpTable G ord f k (Fintype.card V - 1) := by
  simp only [dpFinalTable, dpSystems, Set.mem_image, Prod.exists, exists_eq_right]

/-! ### Chain characterization of `dpTable` and Lemma 3 (`lem:correctness`) -/

/-- A valid prefix chain of extensions `g_1, ..., g_m` of length `m` (`1 ≤ m < |V|`). -/
private structure ExtensionChain (G : StDAG V A) (ord : G.TopOrder) (k m : ℕ) where
  route : ∀ i : ℕ, 1 ≤ i → i ≤ m → Routing G ord i k
  ext : ∀ i (h1 : 1 ≤ i) (hm : i < m) (hi : i < Fintype.card V),
    IsExtension ord hi (route i h1 hm.le) (route (i + 1) (by omega) hm)

private theorem vertex_zero_eq_s {G : StDAG V A} (ord : G.TopOrder) :
    ord.vertex ⟨0, by linarith [G.two_le_card_verts]⟩ = G.s := by
  have h0 : ord.ord G.s = ⟨0, by linarith [G.two_le_card_verts]⟩ := Fin.ext ord.ord_s_val
  exact ord.ord.injective (by rw [ord.ord_vertex, h0])

private theorem dpTable_iff_chain {G : StDAG V A} (ord : G.TopOrder) (f : StFlow G) (k : ℕ) :
    ∀ (m : ℕ) (h1m : 1 ≤ m) (hmlt : m < Fintype.card V)
      (g : Routing G ord m k) (S : Set (Fin k → ℚ)),
        (g, S) ∈ dpTable G ord f k m ↔
          ∃ C : ExtensionChain G ord k m,
            C.route m h1m le_rfl = g ∧
            S = initConstraintSet f k ∩
              { w | ∀ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ m),
                  w ∈ vertexConstraintSet ord f
                    (ord.vertex ⟨i - 1, by omega⟩) (C.route i h1 hm) } ∧
            S.Nonempty := by
  intro m
  induction m with
  | zero => intro h1; omega
  | succ m ih =>
    cases m with
    | zero =>
      intro _ _ g S
      simp only [dpTable, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hS, hne⟩
        let C : ExtensionChain G ord k 1 :=
          { route := fun i h1 hm => by
              have hi : i = 1 := by omega
              subst hi; exact g
            ext := fun i h1 hm => by omega }
        refine ⟨C, rfl, ?_, hne⟩
        rw [hS]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
        intro _
        constructor
        · intro hw i h1 hm
          have hi : i = 1 := by omega
          subst hi
          simpa [C, vertex_zero_eq_s] using hw
        · intro hw
          have h := hw 1 le_rfl le_rfl
          simpa [C, vertex_zero_eq_s] using h
      · rintro ⟨C, hCg, hS, hne⟩
        refine ⟨?_, hne⟩
        rw [hS]
        ext w
        simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, and_congr_right_iff]
        intro _
        constructor
        · intro hw
          have h := hw 1 le_rfl le_rfl
          rwa [hCg, vertex_zero_eq_s] at h
        · intro hw i h1 hm
          have hi : i = 1 := by omega
          subst hi
          rwa [hCg, vertex_zero_eq_s]
    | succ m =>
      intro _ hm_lt g S
      have hm1_lt : m + 1 < Fintype.card V := by omega
      simp only [dpTable, hm_lt, ↓reduceDIte, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨gPrev, SPrev, hprev, hext, hS, hne⟩
        obtain ⟨CPrev, hCgPrev, hSPrev, _⟩ := (ih (by omega) hm1_lt gPrev SPrev).1 hprev
        let C : ExtensionChain G ord k (m + 2) :=
          { route := fun i h1 hm =>
              if h : i ≤ m + 1 then CPrev.route i h1 h
              else (show i = m + 2 by omega) ▸ g
            ext := fun i h1 hm hi => by
              by_cases h : i + 1 ≤ m + 1
              · simp only [show i ≤ m + 1 by omega, ↓reduceDIte, h]
                exact CPrev.ext i h1 (by omega) hi
              · have hi_eq : i = m + 1 := by omega
                subst hi_eq
                simp only [le_refl, ↓reduceDIte, Nat.not_succ_le_self]
                simpa [hCgPrev] using hext }
        refine ⟨C, ?_, ?_, hne⟩
        · simp [C]
        · rw [hS, hSPrev, Set.inter_assoc]
          congr 1
          ext w
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · rintro ⟨hw1, hw2⟩ i h1 hm
            by_cases hi : i ≤ m + 1
            · simpa [C, hi] using hw1 i h1 hi
            · have hi_eq : i = m + 2 := by omega
              subst hi_eq
              simpa [C] using hw2
          · intro hw
            refine ⟨fun i h1 hi => ?_, ?_⟩
            · simpa [C, hi] using hw i h1 (by omega)
            · simpa [C] using hw (m + 2) (by omega) le_rfl
      · rintro ⟨C, hCg, hS, hne⟩
        let CPrev : ExtensionChain G ord k (m + 1) :=
          { route := fun i h1 hm => C.route i h1 (by omega)
            ext := fun i h1 hm hi => C.ext i h1 (by omega) hi }
        let gPrev := C.route (m + 1) (by omega) (by omega)
        let SPrev := initConstraintSet f k ∩
          { w | ∀ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ m + 1),
              w ∈ vertexConstraintSet ord f
                (ord.vertex ⟨i - 1, by omega⟩) (CPrev.route i h1 hm) }
        have hS_eq : S = SPrev ∩ vertexConstraintSet ord f (ord.vertex ⟨m + 1, hm1_lt⟩) g := by
          rw [hS, Set.inter_assoc]
          congr 1
          ext w
          simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
          constructor
          · intro hw
            refine ⟨fun i h1 hi => hw i h1 (by omega), ?_⟩
            simpa [hCg] using hw (m + 2) (by omega) le_rfl
          · rintro ⟨hw1, hw2⟩ i h1 hm
            by_cases hi : i ≤ m + 1
            · exact hw1 i h1 hi
            · have hi_eq : i = m + 2 := by omega
              subst hi_eq
              simpa [hCg] using hw2
        have hSPrev_ne : SPrev.Nonempty := by
          obtain ⟨w, hw⟩ := hne
          rw [hS_eq] at hw
          exact ⟨w, hw.1⟩
        refine ⟨gPrev, SPrev, (ih (by omega) hm1_lt gPrev SPrev).2
          ⟨CPrev, rfl, rfl, hSPrev_ne⟩, ?_, hS_eq, hne⟩
        simpa [gPrev, hCg] using C.ext (m + 1) (by omega) (by omega) hm1_lt

/-- Reconstruct an `s`-`t`-path `p_j` from a complete extension chain `g_1, ..., g_{n-1}` by
collecting the distinct arcs visited by index `j` (removing consecutive duplicates as in
`main.tex:489-493`). -/
private theorem path_of_extensionChain {G : StDAG V A} (ord : G.TopOrder) {k : ℕ}
    (C : ExtensionChain G ord k (Fintype.card V - 1)) (j : Fin k) :
    ∃ p : StPath G, ∀ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ Fintype.card V - 1),
      ((C.route i h1 hm).toFun j).val ∈ p.arcs ∧
      ∀ a : A, a ∈ p.arcs →
        ∃ (i' : ℕ) (h1' : 1 ≤ i') (hm' : i' ≤ Fintype.card V - 1),
          ((C.route i' h1' hm').toFun j).val = a := by
  have hn2 : 2 ≤ Fintype.card V := G.two_le_card_verts
  have hprefix : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmn : m ≤ Fintype.card V - 1),
      ∃ (L : List A) (hne : L ≠ []),
        G.src (L.head hne) = G.s ∧
        L.getLast hne = ((C.route m hm1 hmn).toFun j).val ∧
        L.IsChain (fun a b => G.tgt a = G.src b) ∧
        (∀ (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ m), ((C.route i h1 (by omega)).toFun j).val ∈ L) ∧
        (∀ a ∈ L, ∃ (i : ℕ) (h1 : 1 ≤ i) (hi : i ≤ m),
          ((C.route i h1 (by omega)).toFun j).val = a) := by
    intro m
    induction m with
    | zero => intro h1; omega
    | succ m ih =>
      cases m with
      | zero =>
        intro _ hmn
        let a1 := ((C.route 1 le_rfl hmn).toFun j).val
        have ha1_cut : a1 ∈ ord.topCut 1 := ((C.route 1 le_rfl hmn).toFun j).property
        have ha1_src : G.src a1 = G.s := by
          rw [ord.topCut_one] at ha1_cut
          exact StDAG.mem_outArcs.1 ha1_cut
        refine ⟨[a1], List.cons_ne_nil _ _, by simpa using ha1_src, rfl,
          List.isChain_singleton a1, ?_, ?_⟩
        · intro i h1 hi
          have : i = 1 := by omega
          subst this; simp [a1]
        · intro a ha
          simp only [List.mem_singleton] at ha
          exact ⟨1, le_rfl, le_rfl, ha.symm⟩
      | succ m =>
        intro _ hmn
        have hm1 : 1 ≤ m + 1 := by omega
        have hmn1 : m + 1 ≤ Fintype.card V - 1 := by omega
        obtain ⟨L, hne, hhead, hlast, hch, hmem1, hmem2⟩ := ih hm1 hmn1
        have hext := C.ext (m + 1) hm1 (by omega) (by omega) j
        set v := ord.vertex ⟨m + 1, by omega⟩
        set aPrev := ((C.route (m + 1) hm1 hmn1).toFun j).val
        set aCurr := ((C.route (m + 2) (by omega) hmn).toFun j).val
        by_cases hsrc : G.src aCurr = v
        · have htgt : G.tgt aPrev = v := hext.2 hsrc
          refine ⟨L ++ [aCurr], List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _),
            ?_, by simp, ?_, ?_, ?_⟩
          · rw [List.head_append_of_ne_nil hne]; exact hhead
          · rw [List.isChain_append]
            refine ⟨hch, List.isChain_singleton aCurr, ?_⟩
            intro x hx y hy
            rw [List.getLast?_eq_some_getLast hne] at hx
            have hx' : x = aPrev := (Option.some.inj hx).symm.trans hlast
            simp only [List.head?_cons] at hy
            have hy' : y = aCurr := (Option.some.inj hy).symm
            subst hx' hy'
            exact htgt.trans hsrc.symm
          · intro i h1 hi
            by_cases hle : i ≤ m + 1
            · exact List.mem_append_left _ (hmem1 i h1 hle)
            · have : i = m + 2 := by omega
              subst this; simp [aCurr]
          · intro a ha
            rcases List.mem_append.1 ha with haL | haC
            · obtain ⟨i, h1, hi, rfl⟩ := hmem2 a haL
              exact ⟨i, h1, by omega, rfl⟩
            · simp only [List.mem_singleton] at haC
              exact ⟨m + 2, by omega, le_rfl, haC.symm⟩
        · have heq : aCurr = aPrev := hext.1 hsrc
          refine ⟨L, hne, hhead, by rw [hlast, ← heq], hch, ?_, ?_⟩
          · intro i h1 hi
            by_cases hle : i ≤ m + 1
            · exact hmem1 i h1 hle
            · have : i = m + 2 := by omega
              subst this
              have : ((C.route (m + 2) (by omega) hmn).toFun j).val = aPrev := heq
              rw [this]
              exact hmem1 (m + 1) hm1 le_rfl
          · intro a ha
            obtain ⟨i, h1, hi, rfl⟩ := hmem2 a ha
            exact ⟨i, h1, by omega, rfl⟩
  obtain ⟨L, hne, hhead, hlast, hch, hmem1, hmem2⟩ :=
    hprefix (Fintype.card V - 1) (by omega) le_rfl
  have hlast_tgt : G.tgt (L.getLast hne) = G.t := by
    rw [hlast]
    have hcut := ((C.route (Fintype.card V - 1) (by omega) le_rfl).toFun j).property
    have hge : Fintype.card V - 1 ≤
        (ord.ord (G.tgt ((C.route (Fintype.card V - 1) (by omega) le_rfl).toFun j).val)).val :=
      (ord.mem_topCut.1 hcut).2
    have hlt :=
      (ord.ord (G.tgt ((C.route (Fintype.card V - 1) (by omega) le_rfl).toFun j).val)).isLt
    have hord_t :
        ord.ord (G.tgt ((C.route (Fintype.card V - 1) (by omega) le_rfl).toFun j).val) =
          ord.ord G.t :=
      Fin.ext (by rw [ord.ord_t_val]; omega)
    exact ord.ord.injective hord_t
  refine ⟨⟨L, hne, hhead, hlast_tgt, hch⟩, fun i h1 hm => ⟨hmem1 i h1 hm, hmem2⟩⟩

/-- **Lemma 3 (`lem:correctness`, `main.tex:482-500`, general integer weights)**:
an integer weight vector `w : Fin k → ℤ` satisfies some system `S ∈ T_n` if and only if there
exists a family of `k` `s`-`t`-paths `P` whose `w`-weighted arc sums reproduce `f`. -/
theorem dpFinalTable_correct_int (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k : ℕ)
    (w : Fin k → ℤ) :
    (∃ S ∈ dpFinalTable G ord f k, (fun j => (w j : ℚ)) ∈ S) ↔
      ∃ P : Fin k → StPath G,
        ∀ a : A, (f.val a : ℤ) = ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 := by
  classical
  set n := Fintype.card V
  have hn2 : 2 ≤ n := G.two_le_card_verts
  have hnm1 : 1 ≤ n - 1 := by omega
  have hnlt : n - 1 < n := by omega
  constructor
  · rintro ⟨S, ⟨⟨g, S'⟩, hmem, rfl⟩, hwS⟩
    obtain ⟨C, _, hS, _⟩ := (dpTable_iff_chain ord f k (n - 1) hnm1 hnlt g S').1 hmem
    rw [hS] at hwS
    have hpaths : ∀ j : Fin k, ∃ p : StPath G,
        (∀ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ n - 1), ((C.route i h1 hm).toFun j).val ∈ p.arcs) ∧
        (∀ a : A, a ∈ p.arcs → ∃ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ n - 1),
          ((C.route i h1 hm).toFun j).val = a) := fun j => by
      obtain ⟨p, hp⟩ := path_of_extensionChain ord C j
      exact ⟨p, fun i h1 hm => (hp i h1 hm).1, (hp 1 le_rfl hnm1).2⟩
    choose P hP1 hP2 using hpaths
    refine ⟨P, fun a => ?_⟩
    set r := (ord.ord (G.src a)).val
    have hr_lt : r < n - 1 := by
      have h1 := ord.lt_of_arc a
      have h2 := (ord.ord (G.tgt a)).isLt
      omega
    have ha_out : a ∈ G.outArcs (ord.vertex ⟨r, by omega⟩) := by
      rw [StDAG.mem_outArcs]
      exact (ord.vertex_ord (G.src a)).symm
    have heq_a := hwS.2 (r + 1) (by omega) (by omega) a ha_out
    rw [BinEq.satisfies_iff_sum] at heq_a
    simp only [routingArcEq] at heq_a
    have ha_cut : a ∈ ord.topCut (r + 1) := by
      rw [ord.mem_topCut]
      have hlt := ord.lt_of_arc a
      exact ⟨by omega, by omega⟩
    have hiff : ∀ j : Fin k, a ∈ (P j).arcs ↔
        ((C.route (r + 1) (by omega) (by omega)).toFun j).val = a := by
      intro j
      constructor
      · intro hap
        have hmem_route : ((C.route (r + 1) (by omega) (by omega)).toFun j).val ∈ (P j).arcs :=
          hP1 j (r + 1) (by omega) (by omega)
        have hcut_route :
            ((C.route (r + 1) (by omega) (by omega)).toFun j).val ∈ ord.topCut (r + 1) :=
          ((C.route (r + 1) (by omega) (by omega)).toFun j).property
        obtain ⟨a0, _, ha0u⟩ :=
          (P j).existsUnique_mem_topCut ord (i := r + 1) (by omega) (by omega)
        exact (ha0u _ ⟨hmem_route, hcut_route⟩).trans (ha0u a ⟨hap, ha_cut⟩).symm
      · intro heq
        rw [← heq]
        exact hP1 j (r + 1) (by omega) (by omega)
    have hq : (f.val a : ℚ) = ∑ j : Fin k, if a ∈ (P j).arcs then (w j : ℚ) else 0 := by
      rw [← heq_a]
      refine sum_congr rfl fun j _ => ?_
      simp only [decide_eq_true_eq]
      by_cases h : a ∈ (P j).arcs
      · simp [h, (hiff j).1 h]
      · simp [h, mt (hiff j).2 h]
    exact_mod_cast hq
  · rintro ⟨P, hdec⟩
    have hcov : ∀ a : A, ∃ j : Fin k, a ∈ (P j).arcs := by
      intro a
      by_contra hnone
      push Not at hnone
      have hzero : (f.val a : ℤ) = 0 := by
        rw [hdec a]
        exact sum_eq_zero fun j _ => by simp [hnone j]
      have hpos : (0 : ℤ) < (f.val a : ℤ) := by exact_mod_cast f.pos a
      omega
    have hex_arc : ∀ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ n - 1) (j : Fin k),
        ∃ a : ord.topCut i, a.val ∈ (P j).arcs ∧
          ∀ b : A, b ∈ (P j).arcs → b ∈ ord.topCut i → b = a.val := by
      intro i h1 hm j
      obtain ⟨a0, ⟨ha0p, ha0c⟩, ha0u⟩ := (P j).existsUnique_mem_topCut ord h1 (by omega)
      exact ⟨⟨a0, ha0c⟩, ha0p, fun b hbp hbc => ha0u b ⟨hbp, hbc⟩⟩
    choose gFun hgMem hgUniq using hex_arc
    let route (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ n - 1) : Routing G ord i k :=
      { toFun := fun j => gFun i h1 hm j
        surjective := fun ⟨a, ha⟩ => by
          obtain ⟨j, hj⟩ := hcov a
          exact ⟨j, Subtype.ext (hgUniq i h1 hm j a hj ha).symm⟩ }
    let C : ExtensionChain G ord k (n - 1) :=
      { route := route
        ext := fun i h1 hm hi j => by
          set v := ord.vertex ⟨i, hi⟩
          set a1 := (gFun i h1 hm.le j).val
          set a2 := (gFun (i + 1) (by omega) hm j).val
          have ha1p : a1 ∈ (P j).arcs := hgMem i h1 hm.le j
          have ha2p : a2 ∈ (P j).arcs := hgMem (i + 1) (by omega) hm j
          have ha2c : a2 ∈ ord.topCut (i + 1) := (gFun (i + 1) (by omega) hm j).property
          constructor
          · intro hsrc_ne
            have ha2_lt : (ord.ord (G.src a2)).val < i := by
              have hle := (ord.mem_topCut.1 ha2c).1
              have hne : (ord.ord (G.src a2)).val ≠ i := by
                intro heq
                apply hsrc_ne
                exact ord.ord.injective (by rw [ord.ord_vertex]; exact Fin.ext heq)
              omega
            have ha2_cut_i : a2 ∈ ord.topCut i :=
              ord.mem_topCut.2 ⟨ha2_lt, le_trans (Nat.le_succ i) (ord.mem_topCut.1 ha2c).2⟩
            exact hgUniq i h1 hm.le j a2 ha2p ha2_cut_i
          · intro hsrc_eq
            obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem ha2p
            have hidx_pos : 0 < idx := by
              by_contra h0
              have h0' : idx = 0 := by omega
              subst h0'
              have hhead := (P j).head_src
              rw [List.head_eq_getElem_zero, hget, hsrc_eq] at hhead
              have : (ord.ord v).val = 0 := by rw [hhead, ord.ord_s_val]
              have hv_ord : (ord.ord v).val = i := by simp [v]
              omega
            have hchain := List.isChain_iff_getElem.1 (P j).chained (idx - 1) (by omega)
            have hprev_tgt : G.tgt ((P j).arcs[idx - 1]'(by omega)) = v := by
              have hget' : (P j).arcs[idx - 1 + 1]'(by omega) = a2 := by
                simp only [Nat.sub_add_cancel hidx_pos, hget]
              rw [hget', hsrc_eq] at hchain
              exact hchain
            set aPrev := (P j).arcs[idx - 1]'(by omega)
            have haPrev_p : aPrev ∈ (P j).arcs := List.getElem_mem (by omega)
            have hv_ord : (ord.ord v).val = i := by simp [v]
            have haPrev_cut : aPrev ∈ ord.topCut i := by
              rw [ord.mem_topCut, hprev_tgt, hv_ord]
              have hlt : (ord.ord (G.src aPrev)).val < (ord.ord (G.tgt aPrev)).val :=
                ord.lt_of_arc aPrev
              rw [hprev_tgt, hv_ord] at hlt
              exact ⟨hlt, le_rfl⟩
            have heq_prev : aPrev = a1 := hgUniq i h1 hm.le j aPrev haPrev_p haPrev_cut
            rw [← heq_prev]
            exact hprev_tgt }
    let S := initConstraintSet f k ∩
      { w' | ∀ (i : ℕ) (h1 : 1 ≤ i) (hm : i ≤ n - 1),
          w' ∈ vertexConstraintSet ord f (ord.vertex ⟨i - 1, by omega⟩) (C.route i h1 hm) }
    have hw_in_S : (fun j => (w j : ℚ)) ∈ S := by
      refine ⟨?_, ?_⟩
      · rw [initConstraintSet, Set.mem_ofPred_eq, BinEq.satisfies_iff_sum]
        have htot_int : (f.totalFlow : ℤ) = ∑ j : Fin k, w j := by
          rw [StFlow.totalFlow_eq_sum, ← ord.topCut_one]
          push_cast
          calc ∑ a ∈ ord.topCut 1, (f.val a : ℤ)
              = ∑ a ∈ ord.topCut 1, ∑ j : Fin k, if a ∈ (P j).arcs then w j else 0 :=
                sum_congr rfl fun a _ => hdec a
            _ = ∑ j : Fin k, ∑ a ∈ ord.topCut 1, if a ∈ (P j).arcs then w j else 0 := sum_comm
            _ = ∑ j : Fin k, w j := by
                refine sum_congr rfl fun j _ => ?_
                obtain ⟨a0, ⟨ha0p, ha0c⟩, ha0u⟩ :=
                  (P j).existsUnique_mem_topCut ord le_rfl (by omega)
                rw [sum_eq_single a0]
                · simp [ha0p]
                · intro b hb hne
                  have : b ∉ (P j).arcs := fun hbp => hne (ha0u b ⟨hbp, hb⟩)
                  simp [this]
                · intro hnot; exact absurd ha0c hnot
        have htot_q : (∑ j : Fin k, (w j : ℚ)) = (f.totalFlow : ℚ) := by
          exact_mod_cast htot_int.symm
        simpa using htot_q
      · intro i h1 hm a ha_out
        rw [BinEq.satisfies_iff_sum]
        have hsrc_ord : (ord.ord (G.src a)).val = i - 1 := by
          have hs := StDAG.mem_outArcs.1 ha_out
          rw [hs]; simp
        have ha_cut : a ∈ ord.topCut i := by
          rw [ord.mem_topCut]
          have hlt := ord.lt_of_arc a
          exact ⟨by omega, by omega⟩
        have hiff : ∀ j : Fin k, ((C.route i h1 hm).toFun j).val = a ↔ a ∈ (P j).arcs := by
          intro j
          constructor
          · intro heq; rw [← heq]; exact hgMem i h1 hm j
          · intro hap; exact (hgUniq i h1 hm j a hap ha_cut).symm
        have hdec_q : (f.val a : ℚ) = ∑ j : Fin k, if a ∈ (P j).arcs then (w j : ℚ) else 0 := by
          exact_mod_cast hdec a
        simp only [routingArcEq]
        rw [hdec_q]
        refine sum_congr rfl fun j _ => ?_
        simp only [decide_eq_true_eq]
        by_cases h : a ∈ (P j).arcs
        · simp [h, (hiff j).2 h]
        · simp [h, mt (hiff j).1 h]
    refine ⟨S, ⟨(C.route (n - 1) hnm1 le_rfl, S), ?_, rfl⟩, hw_in_S⟩
    exact (dpTable_iff_chain ord f k (n - 1) hnm1 hnlt _ S).2 ⟨C, rfl, rfl, ⟨_, hw_in_S⟩⟩

/-- **Lemma 3 (`lem:correctness`, `main.tex:476-478, 482-500`)**: a positive weight vector
`w : Fin k → ℕ` satisfies some linear system `S ∈ T_n` iff there is a family of `k` `s`-`t`-paths
`P` such that `(P, w)` is a flow decomposition of `(G, f)`. -/
theorem dpFinalTable_correct_pos (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k : ℕ)
    (w : Fin k → ℕ) (hw : ∀ j : Fin k, 0 < w j) :
    (∃ S ∈ dpFinalTable G ord f k, (fun j => (w j : ℚ)) ∈ S) ↔
      ∃ P : Fin k → StPath G, IsFlowDecomp G f k P w := by
  have h := dpFinalTable_correct_int G ord f k (fun j => (w j : ℤ))
  simp only [Int.cast_natCast] at h
  rw [h]
  constructor
  · rintro ⟨P, hdec⟩
    refine ⟨P, hw, fun a => ?_⟩
    have ha := hdec a
    exact_mod_cast ha
  · rintro ⟨P, _, hdec⟩
    refine ⟨P, fun a => ?_⟩
    have ha := hdec a
    exact_mod_cast ha

/-- Characterization of `HasExactFlowDecomp` via the final DP table `T_n` (`main.tex:476-477`). -/
theorem hasExactFlowDecomp_iff_dpFinalTable (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G)
    (k : ℕ) :
    HasExactFlowDecomp G f k ↔
      ∃ S ∈ dpFinalTable G ord f k,
        ∃ w : Fin k → ℕ, (∀ j : Fin k, 0 < w j) ∧ (fun j => (w j : ℚ)) ∈ S := by
  constructor
  · rintro ⟨P, w, hw, hdec⟩
    obtain ⟨S, hS, hwS⟩ := (dpFinalTable_correct_pos G ord f k w hw).2 ⟨P, hw, hdec⟩
    exact ⟨S, hS, w, hw, hwS⟩
  · rintro ⟨S, hS, w, hw, hwS⟩
    obtain ⟨P, hP⟩ := (dpFinalTable_correct_pos G ord f k w hw).1 ⟨S, hS, hwS⟩
    exact ⟨P, w, hP⟩

/-! ### Lemma 5 (`lem:linear-systems`): Row-space codimension stratification bound -/

/-- Any submodule `U ≤ ℚ^k` contains at most `2^(dim U)` binary `{0, 1}`-vectors. -/
theorem card_binVec_mem_submodule_le :
    ∀ (k : ℕ) (U : Submodule ℚ (Fin k → ℚ)),
      Nat.card { u : Fin k → Bool // binVec u ∈ U } ≤ 2 ^ Module.finrank ℚ U := by
  classical
  intro k
  induction k with
  | zero =>
    intro U
    rw [Nat.card_eq_fintype_card]
    have hle : Fintype.card { u : Fin 0 → Bool // binVec u ∈ U } ≤ Fintype.card (Fin 0 → Bool) :=
      Fintype.card_subtype_le _
    have h1 : Fintype.card (Fin 0 → Bool) = 1 := by simp
    have h2 : 1 ≤ 2 ^ Module.finrank ℚ U := Nat.one_le_pow _ _ (by omega)
    omega
  | succ k ih =>
    intro U
    rw [Nat.card_eq_fintype_card]
    let π : U →ₗ[ℚ] (Fin k → ℚ) :=
      { toFun := fun x i => x.1 i.succ
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hrn := LinearMap.finrank_range_add_finrank_ker π
    have htail_mem : ∀ u : Fin (k + 1) → Bool, binVec u ∈ U →
        binVec (Fin.tail u) ∈ LinearMap.range π := by
      intro u hu
      exact ⟨⟨binVec u, hu⟩, rfl⟩
    by_cases hker : Module.finrank ℚ (LinearMap.ker π) = 0
    · have hbot : LinearMap.ker π = ⊥ := Submodule.finrank_eq_zero.1 hker
      have hinj_π : Function.Injective π := LinearMap.ker_eq_bot.1 hbot
      let φ : { u : Fin (k + 1) → Bool // binVec u ∈ U } →
          { v : Fin k → Bool // binVec v ∈ LinearMap.range π } :=
        fun ⟨u, hu⟩ => ⟨Fin.tail u, htail_mem u hu⟩
      have hinj_φ : Function.Injective φ := by
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
        have htail_eq : Fin.tail u₁ = Fin.tail u₂ := congrArg Subtype.val h
        have hπ_eq : π ⟨binVec u₁, hu₁⟩ = π ⟨binVec u₂, hu₂⟩ := by
          funext i
          exact congrFun (congrArg binVec htail_eq) i
        have heq_vec : binVec u₁ = binVec u₂ := congrArg Subtype.val (hinj_π hπ_eq)
        exact Subtype.ext (binVec_injective (k + 1) heq_vec)
      have hcard := Fintype.card_le_of_injective φ hinj_φ
      have hih := ih (LinearMap.range π)
      rw [Nat.card_eq_fintype_card] at hih
      have hdim : Module.finrank ℚ (LinearMap.range π) = Module.finrank ℚ U := by omega
      rw [← hdim]
      exact hcard.trans hih
    · have hker_pos : 1 ≤ Module.finrank ℚ (LinearMap.ker π) := by omega
      let ψ : { u : Fin (k + 1) → Bool // binVec u ∈ U } →
          Bool × { v : Fin k → Bool // binVec v ∈ LinearMap.range π } :=
        fun ⟨u, hu⟩ => (u 0, ⟨Fin.tail u, htail_mem u hu⟩)
      have hinj_ψ : Function.Injective ψ := by
        rintro ⟨u₁, hu₁⟩ ⟨u₂, hu₂⟩ h
        have h0 : u₁ 0 = u₂ 0 := congrArg Prod.fst h
        have htail : Fin.tail u₁ = Fin.tail u₂ := congrArg (Subtype.val ∘ Prod.snd) h
        apply Subtype.ext
        funext j
        refine Fin.cases h0 (fun i => congrFun htail i) j
      have hcard := Fintype.card_le_of_injective ψ hinj_ψ
      rw [Fintype.card_prod, Fintype.card_bool] at hcard
      have hih := ih (LinearMap.range π)
      rw [Nat.card_eq_fintype_card] at hih
      have hdim : Module.finrank ℚ (LinearMap.range π) + 1 ≤ Module.finrank ℚ U := by omega
      calc Fintype.card { u : Fin (k + 1) → Bool // binVec u ∈ U }
          ≤ 2 * Fintype.card { v : Fin k → Bool // binVec v ∈ LinearMap.range π } := hcard
        _ ≤ 2 * 2 ^ Module.finrank ℚ (LinearMap.range π) := Nat.mul_le_mul_left 2 hih
        _ = 2 ^ (Module.finrank ℚ (LinearMap.range π) + 1) := by rw [pow_succ']
        _ ≤ 2 ^ Module.finrank ℚ U := Nat.pow_le_pow_right (by omega) hdim

/-- Core codimension-stratification recurrence for Lemma 5. -/
private theorem card_systems_subset_le (k : ℕ) (hk : 1 ≤ k) (F : ℕ)
    (Vvals : Finset ℕ) (hVpos : ∀ v ∈ Vvals, 0 < v)
    (ℱ : Finset (Set (Fin k → ℚ)))
    (hℱ : ∀ S ∈ ℱ, S.Nonempty ∧
      ∃ E : Finset (BinEq k),
        S = { w | (⟨fun _ => true, F⟩ : BinEq k).Satisfies w ∧ ∀ eq ∈ E, eq.Satisfies w } ∧
        (∀ eq ∈ E, eq.rhs ∈ Vvals) ∧
        (∀ v ∈ Vvals, ∃ eq ∈ E, eq.rhs = v)) :
    ∀ (d : ℕ) (W : Set (Fin k → ℚ)),
      W.Nonempty →
      binVec (fun _ : Fin k => true) ∈ affineAnnihilator W →
      k - Module.finrank ℚ (affineAnnihilator W) = d →
      Nat.card { S // S ∈ ℱ ∧ S ⊆ W } ≤
        2 ^ (d * k + ∑ j ∈ Finset.Ico (Module.finrank ℚ (affineAnnihilator W)) k, j) := by
  classical
  have hnc (W : Set (Fin k → ℚ)) :
      Nat.card { S // S ∈ ℱ ∧ S ⊆ W } = (ℱ.filter fun S => S ⊆ W).card := by
    refine (Nat.card_congr
      ({ toFun := fun ⟨S, h1, h2⟩ => ⟨S, mem_filter.2 ⟨h1, h2⟩⟩
         invFun := fun ⟨S, h⟩ => ⟨S, (mem_filter.1 h).1, (mem_filter.1 h).2⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } :
        { S // S ∈ ℱ ∧ S ⊆ W } ≃ { S // S ∈ ℱ.filter fun S => S ⊆ W })).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro W hWne h1W hd
    rw [hnc]
    set r := Module.finrank ℚ (affineAnnihilator W)
    have hr_le : r ≤ k := by
      simpa [r, Module.finrank_fin_fun] using Submodule.finrank_le (affineAnnihilator W)
    by_cases hd0 : d = 0
    · have hreq : r = k := by omega
      have hsub : W.Subsingleton := subsingleton_of_finrank_affineAnnihilator_eq hreq
      have hcard : (ℱ.filter fun S => S ⊆ W).card ≤ 1 := by
        refine Finset.card_le_one.2 fun S₁ hS₁ S₂ hS₂ => ?_
        have h1 := mem_filter.1 hS₁
        have h2 := mem_filter.1 hS₂
        obtain ⟨w₁, hw₁⟩ := (hℱ S₁ h1.1).1
        obtain ⟨w₂, hw₂⟩ := (hℱ S₂ h2.1).1
        have hw_eq : w₁ = w₂ := hsub (h1.2 hw₁) (h2.2 hw₂)
        ext w
        constructor
        · intro hw; exact hsub (h1.2 hw) (h1.2 hw₁) ▸ hw_eq ▸ hw₂
        · intro hw; exact hsub (h2.2 hw) (h2.2 hw₂) ▸ hw_eq.symm ▸ hw₁
      exact hcard.trans (Nat.one_le_pow _ 2 (by omega))
    · have hr_lt : r < k := by omega
      have hr_pos : 1 ≤ r := by
        have h1ne : binVec (fun _ : Fin k => true) ≠ 0 := by
          intro h0
          have := congrFun h0 ⟨0, by omega⟩
          simp [binVec] at this
        have hne_bot : affineAnnihilator W ≠ ⊥ := by
          intro hbot
          rw [hbot] at h1W
          exact h1ne ((Submodule.mem_bot ℚ).1 h1W)
        have hne0 : r ≠ 0 := fun h0 => hne_bot (Submodule.finrank_eq_zero.1 h0)
        omega
      let C : Finset ℕ := Vvals.filter fun v =>
        ∃ u : Fin k → Bool, binVec u ∈ affineAnnihilator W ∧
          ∀ w ∈ W, dotProduct (binVec u) w = (v : ℚ)
      have hC_card : C.card ≤ 2 ^ r - 1 := by
        let Ubin := { u : Fin k → Bool // binVec u ∈ affineAnnihilator W }
        have hUbin_le : Fintype.card Ubin ≤ 2 ^ r := by
          rw [← Nat.card_eq_fintype_card]; exact card_binVec_mem_submodule_le k _
        let zeroVec : Ubin := ⟨fun _ => false, by
          have : binVec (fun _ : Fin k => false) = 0 := by funext j; simp [binVec]
          rw [this]; exact Submodule.zero_mem _⟩
        have hchoose : ∀ v ∈ C, ∃ u : Ubin, u ≠ zeroVec ∧
            ∀ w ∈ W, dotProduct (binVec u.1) w = (v : ℚ) := by
          intro v hv
          obtain ⟨hvV, u, huW, huval⟩ := mem_filter.1 hv
          refine ⟨⟨u, huW⟩, ?_, huval⟩
          intro heq
          have hu0 : u = fun _ => false := congrArg Subtype.val heq
          obtain ⟨w₀, hw₀⟩ := hWne
          have hv0 := huval w₀ hw₀
          rw [hu0] at hv0
          have hdot0 : dotProduct (binVec (fun _ : Fin k => false)) w₀ = 0 := by
            simp [dotProduct, binVec]
          rw [hdot0] at hv0
          have hpos : (0 : ℚ) < (v : ℚ) := by exact_mod_cast hVpos v hvV
          linarith
        let fMap : C → { u : Ubin // u ≠ zeroVec } := fun v =>
          ⟨(hchoose v.1 v.2).choose, (hchoose v.1 v.2).choose_spec.1⟩
        have hfMap_inj : Function.Injective fMap := by
          rintro ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ heq
          have hu_eq : (hchoose v₁ hv₁).choose = (hchoose v₂ hv₂).choose :=
            congrArg Subtype.val heq
          obtain ⟨w₀, hw₀⟩ := hWne
          have h1 := (hchoose v₁ hv₁).choose_spec.2 w₀ hw₀
          have h2 := (hchoose v₂ hv₂).choose_spec.2 w₀ hw₀
          rw [hu_eq] at h1
          have hvq : (v₁ : ℚ) = (v₂ : ℚ) := h1.symm.trans h2
          have hvn : v₁ = v₂ := by exact_mod_cast hvq
          exact Subtype.ext hvn
        have hle1 : Fintype.card C ≤ Fintype.card { u : Ubin // u ≠ zeroVec } :=
          Fintype.card_le_of_injective fMap hfMap_inj
        rw [Fintype.card_coe, Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hle1
        omega
      let Uout : Finset (Fin k → Bool) := univ.filter fun u => binVec u ∉ affineAnnihilator W
      have hUout_card : Uout.card ≤ 2 ^ k - 2 := by
        have h0_not : (fun _ : Fin k => false) ∉ Uout := by
          simp only [Uout, mem_filter, mem_univ, true_and, not_not]
          have : binVec (fun _ : Fin k => false) = 0 := by funext j; simp [binVec]
          rw [this]; exact Submodule.zero_mem _
        have h1_not : (fun _ : Fin k => true) ∉ Uout := by
          simp only [Uout, mem_filter, mem_univ, true_and, not_not]
          exact h1W
        have h01 : (fun _ : Fin k => false) ≠ (fun _ : Fin k => true) := by
          intro h; have := congrFun h ⟨0, by omega⟩; simp at this
        have hsub : Uout ⊆ (univ.erase (fun _ => false)).erase (fun _ => true) := by
          intro u hu
          refine mem_erase.2 ⟨fun h => h1_not (h ▸ hu), mem_erase.2 ⟨fun h => h0_not (h ▸ hu),
            mem_univ u⟩⟩
        have hcard := card_le_card hsub
        rw [card_erase_of_mem (mem_erase.2 ⟨h01.symm, mem_univ _⟩),
          card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin] at hcard
        exact hcard
      set M := 2 ^ ((d - 1) * k + ∑ j ∈ Finset.Ico (r + 1) k, j)
      have hstep : ∀ u ∈ Uout, ∀ v : ℕ,
          (ℱ.filter fun S => S ⊆ W ∩ { w | (⟨u, v⟩ : BinEq k).Satisfies w }).card ≤ M := by
        intro u hu v
        set W' := W ∩ { w | (⟨u, v⟩ : BinEq k).Satisfies w }
        by_cases hne' : W'.Nonempty
        · have hle_ann : affineAnnihilator W ≤ affineAnnihilator W' :=
            affineAnnihilator_mono Set.inter_subset_left
          have hu_in : binVec u ∈ affineAnnihilator W' := ⟨(v : ℚ), fun w hw => hw.2⟩
          have hu_out : binVec u ∉ affineAnnihilator W := (mem_filter.1 hu).2
          have hlt_ann : affineAnnihilator W < affineAnnihilator W' :=
            lt_of_le_of_ne hle_ann fun heq => hu_out (heq ▸ hu_in)
          have hlt_dim : r < Module.finrank ℚ (affineAnnihilator W') :=
            Submodule.finrank_lt_finrank_of_lt hlt_ann
          have hle_k : Module.finrank ℚ (affineAnnihilator W') ≤ k := by
            simpa [Module.finrank_fin_fun] using Submodule.finrank_le (affineAnnihilator W')
          set r' := Module.finrank ℚ (affineAnnihilator W')
          set d' := k - r'
          have hd'_lt : d' < d := by omega
          have hih := ih d' hd'_lt W' hne' (hle_ann h1W) rfl
          rw [hnc] at hih
          have hsum_le : ∑ j ∈ Finset.Ico r' k, j ≤ ∑ j ∈ Finset.Ico (r + 1) k, j :=
            Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left (by omega))
          have hexp_le : d' * k + ∑ j ∈ Finset.Ico r' k, j ≤
              (d - 1) * k + ∑ j ∈ Finset.Ico (r + 1) k, j := by
            have hmul : d' * k ≤ (d - 1) * k := Nat.mul_le_mul_right k (by omega)
            omega
          exact hih.trans (Nat.pow_le_pow_right (by omega) hexp_le)
        · have hemp : (ℱ.filter fun S => S ⊆ W') = ∅ := by
            ext S
            simp only [mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hS hsub
            obtain ⟨w, hw⟩ := (hℱ S hS).1
            exact hne' ⟨w, hsub hw⟩
          rw [hemp, card_empty]; exact Nat.zero_le _
      have hbranch : (ℱ.filter fun S => S ⊆ W).card ≤ 1 + (2 ^ k - 2) * (2 ^ r - 1) * M := by
        by_cases hcov : ∀ v ∈ Vvals, v ∈ C
        · have hsub : ℱ.filter (fun S => S ⊆ W) ⊆
              insert W ((Uout ×ˢ C).biUnion fun uv =>
                ℱ.filter fun S => S ⊆ W ∩ { w | (⟨uv.1, uv.2⟩ : BinEq k).Satisfies w }) := by
            intro S hS
            obtain ⟨hSℱ, hSW⟩ := mem_filter.1 hS
            by_cases hEq : S = W
            · exact mem_insert.2 (Or.inl hEq)
            · refine mem_insert.2 (Or.inr (mem_biUnion.2 ?_))
              obtain ⟨hSne, E, hSE, hEV, _⟩ := hℱ S hSℱ
              have hnotSub : ¬ W ⊆ S := fun hWS => hEq (Set.Subset.antisymm hSW hWS)
              rw [Set.not_subset] at hnotSub
              obtain ⟨w₀, hw₀W, hw₀nS⟩ := hnotSub
              have hF_W : ∀ w ∈ W, (⟨fun _ => true, F⟩ : BinEq k).Satisfies w := by
                obtain ⟨c, hc⟩ := h1W
                obtain ⟨w₁, hw₁S⟩ := hSne
                have h1 : dotProduct (binVec (fun _ => true)) w₁ = (F : ℚ) := by
                  rw [hSE] at hw₁S; exact hw₁S.1
                have hcF : c = (F : ℚ) := (hc w₁ (hSW hw₁S)).symm.trans h1
                intro w hw; exact (hc w hw).trans hcF
              have hex_eq : ∃ eq ∈ E, ¬ eq.Satisfies w₀ := by
                by_contra hall
                push Not at hall
                apply hw₀nS
                rw [hSE]
                exact ⟨hF_W w₀ hw₀W, hall⟩
              obtain ⟨eq, heqE, hnot_sat⟩ := hex_eq
              have hu_out : eq.mask ∈ Uout := by
                refine mem_filter.2 ⟨mem_univ _, fun hin => ?_⟩
                obtain ⟨c, hc⟩ := hin
                obtain ⟨w₁, hw₁S⟩ := hSne
                have hsat1 : eq.Satisfies w₁ := by rw [hSE] at hw₁S; exact hw₁S.2 eq heqE
                have hc_eq : c = (eq.rhs : ℚ) := (hc w₁ (hSW hw₁S)).symm.trans hsat1
                exact hnot_sat ((hc w₀ hw₀W).trans hc_eq)
              have hv_C : eq.rhs ∈ C := hcov eq.rhs (hEV eq heqE)
              refine ⟨(eq.mask, eq.rhs), mem_product.2 ⟨hu_out, hv_C⟩, mem_filter.2 ⟨hSℱ, ?_⟩⟩
              intro w hwS
              exact ⟨hSW hwS, by rw [hSE] at hwS; exact hwS.2 eq heqE⟩
          calc (ℱ.filter fun S => S ⊆ W).card
              ≤ (insert W ((Uout ×ˢ C).biUnion fun uv =>
                  ℱ.filter fun S =>
                    S ⊆ W ∩ { w | (⟨uv.1, uv.2⟩ : BinEq k).Satisfies w })).card :=
                card_le_card hsub
            _ ≤ 1 + ((Uout ×ˢ C).biUnion fun uv =>
                  ℱ.filter fun S =>
                    S ⊆ W ∩ { w | (⟨uv.1, uv.2⟩ : BinEq k).Satisfies w }).card :=
                (card_insert_le _ _).trans (by omega)
            _ ≤ 1 + ∑ uv ∈ Uout ×ˢ C,
                  (ℱ.filter fun S =>
                    S ⊆ W ∩ { w | (⟨uv.1, uv.2⟩ : BinEq k).Satisfies w }).card :=
                Nat.add_le_add_left card_biUnion_le 1
            _ ≤ 1 + ∑ _uv ∈ Uout ×ˢ C, M := by
                refine Nat.add_le_add_left (Finset.sum_le_sum fun uv huv => ?_) 1
                exact hstep uv.1 (mem_product.1 huv).1 uv.2
            _ = 1 + Uout.card * C.card * M := by
                rw [Finset.sum_const, smul_eq_mul, card_product]
            _ ≤ 1 + (2 ^ k - 2) * (2 ^ r - 1) * M := by
                refine Nat.add_le_add_left ?_ 1
                exact Nat.mul_le_mul_right M (Nat.mul_le_mul hUout_card hC_card)
        · push Not at hcov
          obtain ⟨vstar, hvstarV, hvstar_nC⟩ := hcov
          have hsub : ℱ.filter (fun S => S ⊆ W) ⊆
              Uout.biUnion fun u =>
                ℱ.filter fun S => S ⊆ W ∩ { w | (⟨u, vstar⟩ : BinEq k).Satisfies w } := by
            intro S hS
            obtain ⟨hSℱ, hSW⟩ := mem_filter.1 hS
            obtain ⟨hSne, E, hSE, _, hVcov⟩ := hℱ S hSℱ
            obtain ⟨eq, heqE, heq2⟩ := hVcov vstar hvstarV
            have hu_out : eq.mask ∈ Uout := by
              refine mem_filter.2 ⟨mem_univ _, fun hin => ?_⟩
              obtain ⟨c, hc⟩ := hin
              obtain ⟨w₁, hw₁S⟩ := hSne
              have hsat1 : eq.Satisfies w₁ := by rw [hSE] at hw₁S; exact hw₁S.2 eq heqE
              have hc_eq : c = (vstar : ℚ) := (hc w₁ (hSW hw₁S)).symm.trans (heq2 ▸ hsat1)
              have hmemW : binVec eq.mask ∈ affineAnnihilator W := ⟨c, hc⟩
              exact hvstar_nC (mem_filter.2 ⟨hvstarV, eq.mask, hmemW,
                fun w hw => (hc w hw).trans hc_eq⟩)
            refine mem_biUnion.2 ⟨eq.mask, hu_out, mem_filter.2 ⟨hSℱ, ?_⟩⟩
            intro w hwS
            exact ⟨hSW hwS, by rw [hSE] at hwS; exact heq2 ▸ hwS.2 eq heqE⟩
          have h2r_pos : 1 ≤ 2 ^ r - 1 := by
            have : 2 ≤ 2 ^ r := by
              calc 2 = 2 ^ 1 := by norm_num
                _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
            omega
          calc (ℱ.filter fun S => S ⊆ W).card
              ≤ (Uout.biUnion fun u =>
                  ℱ.filter fun S =>
                    S ⊆ W ∩ { w | (⟨u, vstar⟩ : BinEq k).Satisfies w }).card :=
                card_le_card hsub
            _ ≤ ∑ u ∈ Uout,
                  (ℱ.filter fun S =>
                    S ⊆ W ∩ { w | (⟨u, vstar⟩ : BinEq k).Satisfies w }).card :=
                card_biUnion_le
            _ ≤ ∑ _u ∈ Uout, M := Finset.sum_le_sum fun u hu => hstep u hu vstar
            _ = Uout.card * M := by rw [Finset.sum_const, smul_eq_mul]
            _ ≤ (2 ^ k - 2) * M := Nat.mul_le_mul_right M hUout_card
            _ ≤ (2 ^ k - 2) * (2 ^ r - 1) * M := by
                have := Nat.mul_le_mul_left (2 ^ k - 2) h2r_pos
                have h1 : (2 ^ k - 2) * 1 * M ≤ (2 ^ k - 2) * (2 ^ r - 1) * M :=
                  Nat.mul_le_mul_right M this
                simpa using h1
            _ ≤ 1 + (2 ^ k - 2) * (2 ^ r - 1) * M := Nat.le_add_left _ _
      have hM_pos : 1 ≤ M := Nat.one_le_pow _ _ (by omega)
      have h2k : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
      have h2r : 2 ≤ 2 ^ r := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr_pos
      have h2r1 : 1 ≤ 2 ^ r := by omega
      have hcoeff : 1 + (2 ^ k - 2) * (2 ^ r - 1) ≤ 2 ^ (k + r) := by
        rw [pow_add]
        zify [h2k, h2r1]
        nlinarith
      have hmul_step : 1 + (2 ^ k - 2) * (2 ^ r - 1) * M ≤ 2 ^ (k + r) * M := by
        calc 1 + (2 ^ k - 2) * (2 ^ r - 1) * M
            ≤ M + (2 ^ k - 2) * (2 ^ r - 1) * M := Nat.add_le_add_right hM_pos _
          _ = (1 + (2 ^ k - 2) * (2 ^ r - 1)) * M := by ring
          _ ≤ 2 ^ (k + r) * M := Nat.mul_le_mul_right M hcoeff
      have hexp_eq : k + r + ((d - 1) * k + ∑ j ∈ Finset.Ico (r + 1) k, j) =
          d * k + ∑ j ∈ Finset.Ico r k, j := by
        have hsum := Finset.sum_eq_sum_Ico_succ_bot hr_lt (f := fun j => j)
        have hd_mul : k + (d - 1) * k = d * k := by
          cases d with
          | zero => contradiction
          | succ d' => simp [Nat.add_mul, Nat.add_comm]
        omega
      calc (ℱ.filter fun S => S ⊆ W).card
          ≤ 1 + (2 ^ k - 2) * (2 ^ r - 1) * M := hbranch
        _ ≤ 2 ^ (k + r) * M := hmul_step
        _ = 2 ^ (k + r + ((d - 1) * k + ∑ j ∈ Finset.Ico (r + 1) k, j)) := by
            simp only [M, ← pow_add]
        _ = 2 ^ (d * k + ∑ j ∈ Finset.Ico r k, j) := by rw [hexp_eq]

/-! ### Elementary arithmetic comparison `2^(3k(k-1)/2) * k! * k^k ≤ 4^(k^2)` -/

private theorem two_mul_sum_Ico_one (k : ℕ) :
    2 * ∑ j ∈ Finset.Ico 1 k, j = k * (k - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ k + 1), mul_add, ih]
      simp only [Nat.add_sub_cancel]
      ring

private theorem succ_pow_le_three_mul_pow {k : ℕ} (hk : 1 ≤ k) :
    (k + 1) ^ k ≤ 3 * k ^ k := by
  have hkR : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
    have hstep : 1 + 1 / (k : ℝ) ≤ Real.exp (1 / (k : ℝ)) := by
      linarith [Real.add_one_le_exp (1 / (k : ℝ))]
    calc (1 + 1 / (k : ℝ)) ^ k
        ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hstep k
      _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
      _ = Real.exp 1 := by congr 1; field_simp
  have hexp3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hreal : ((k + 1 : ℕ) : ℝ) ^ k ≤ 3 * (k : ℝ) ^ k := by
    have hdiv : ((k + 1 : ℕ) : ℝ) / (k : ℝ) = 1 + 1 / (k : ℝ) := by
      push_cast; field_simp
    have hle : (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ^ k ≤ 3 := by
      rw [hdiv]; exact h1.trans hexp3
    rw [div_pow, div_le_iff₀ (pow_pos hkR k)] at hle
    exact hle
  exact_mod_cast hreal

private theorem three_mul_sq_le_two_pow {k : ℕ} (hk : 5 ≤ k) :
    3 * (k + 1) ^ 2 ≤ 2 ^ (k + 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction m with
  | zero => norm_num
  | succ m ih =>
    have hpow : 2 ^ (5 + (m + 1) + 2) = 2 * 2 ^ (5 + m + 2) := by
      rw [show 5 + (m + 1) + 2 = (5 + m + 2) + 1 by omega, pow_succ']
    have hsq : 3 * (5 + (m + 1) + 1) ^ 2 ≤ 2 * (3 * (5 + m + 1) ^ 2) := by
      zify; nlinarith [Int.natCast_nonneg m]
    linarith

private theorem factorial_mul_pow_le_two_pow_half (k : ℕ) (hk : 1 ≤ k) :
    k.factorial * k ^ k ≤ 2 ^ ((k ^ 2 + 3 * k) / 2) := by
  by_cases h5 : k ≤ 5
  · rcases k with _ | _ | _ | _ | _ | _ | k
    · omega
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
    · norm_num [Nat.factorial]
    · omega
  · have hge5 : 5 ≤ k := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hge5
    clear hk h5 hge5
    induction m with
    | zero => norm_num [Nat.factorial]
    | succ m ih =>
      set n := 5 + m
      have hn1 : 1 ≤ n := by omega
      have hn5 : 5 ≤ n := by omega
      have heven : 2 ∣ n ^ 2 + 3 * n := by
        have hfact : n ^ 2 + 3 * n = n * (n + 1) + 2 * n := by ring
        rw [hfact]
        exact dvd_add (Nat.even_mul_succ_self n).two_dvd (dvd_mul_right 2 n)
      have hexp : ((n + 1) ^ 2 + 3 * (n + 1)) / 2 = (n ^ 2 + 3 * n) / 2 + (n + 2) := by
        obtain ⟨q, hq⟩ := heven
        have hq' : (n + 1) ^ 2 + 3 * (n + 1) = 2 * (q + (n + 2)) := by linarith
        omega
      rw [show 5 + (m + 1) = n + 1 by omega, hexp, Nat.factorial_succ, pow_succ' (n + 1) n]
      calc (n + 1) * n.factorial * ((n + 1) * (n + 1) ^ n)
          = (n + 1) ^ 2 * n.factorial * (n + 1) ^ n := by ring
        _ ≤ (n + 1) ^ 2 * n.factorial * (3 * n ^ n) :=
            Nat.mul_le_mul_left _ (succ_pow_le_three_mul_pow hn1)
        _ = (3 * (n + 1) ^ 2) * (n.factorial * n ^ n) := by ring
        _ ≤ 2 ^ (n + 2) * 2 ^ ((n ^ 2 + 3 * n) / 2) :=
            Nat.mul_le_mul (three_mul_sq_le_two_pow hn5) ih
        _ = 2 ^ ((n ^ 2 + 3 * n) / 2 + (n + 2)) := by rw [← pow_add, Nat.add_comm]

private theorem two_pow_strat_mul_le_four_pow (k : ℕ) (hk : 1 ≤ k) :
    2 ^ (3 * k * (k - 1) / 2) * k.factorial * k ^ k ≤ 4 ^ (k ^ 2) := by
  have heven1 : 2 ∣ k * (k - 1) := by
    cases k with
    | zero => omega
    | succ k' =>
      simpa [Nat.mul_comm] using (Nat.even_mul_succ_self k').two_dvd
  have heven2 : 2 ∣ k ^ 2 + 3 * k := by
    have hfact : k ^ 2 + 3 * k = k * (k + 1) + 2 * k := by ring
    rw [hfact]
    exact dvd_add (Nat.even_mul_succ_self k).two_dvd (dvd_mul_right 2 k)
  have hsum_exp : 3 * k * (k - 1) / 2 + (k ^ 2 + 3 * k) / 2 = 2 * k ^ 2 := by
    obtain ⟨q1, hq1⟩ := heven1
    obtain ⟨q2, hq2⟩ := heven2
    have h1 : 3 * k * (k - 1) = 2 * (3 * q1) := by
      calc 3 * k * (k - 1) = 3 * (k * (k - 1)) := by ring
        _ = 3 * (2 * q1) := by rw [hq1]
        _ = 2 * (3 * q1) := by ring
    have h2 : 3 * k * (k - 1) + (k ^ 2 + 3 * k) = 4 * k ^ 2 := by
      cases k with
      | zero => omega
      | succ k' => simp only [Nat.add_sub_cancel]; ring
    omega
  have h4 : 4 ^ (k ^ 2) = 2 ^ (2 * k ^ 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
  rw [h4, ← hsum_exp, pow_add, mul_assoc]
  exact Nat.mul_le_mul_left _ (factorial_mul_pow_le_two_pow_half k hk)

/-- Every DP table `T_i` has finitely many distinct linear systems. -/
theorem dpSystems_finite (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k i : ℕ) :
    (dpSystems G ord f k i).Finite := by
  classical
  let allEqs : Finset (BinEq k) :=
    ((univ : Finset (Fin k → Bool)) ×ˢ (univ.image f.val)).image fun p => ⟨p.1, p.2⟩
  let mkSet (E : Finset (BinEq k)) : Set (Fin k → ℚ) :=
    { w | (⟨fun _ => true, f.totalFlow⟩ : BinEq k).Satisfies w ∧ ∀ eq ∈ E, eq.Satisfies w }
  refine (allEqs.powerset.image mkSet).finite_toSet.subset ?_
  rintro S ⟨⟨g, S'⟩, hmem, rfl⟩
  by_cases hrange : 1 ≤ i ∧ i < Fintype.card V
  · obtain ⟨hi1, hilt⟩ := hrange
    obtain ⟨C, _, hS, _⟩ := (dpTable_iff_chain ord f k i hi1 hilt g S').1 hmem
    let E' : Finset (BinEq k) :=
      (Finset.Icc 1 i).biUnion fun j =>
        if hj : 1 ≤ j ∧ j ≤ i then
          (G.outArcs (ord.vertex ⟨j - 1, by omega⟩)).image
            (routingArcEq ord f (C.route j hj.1 hj.2))
        else ∅
    have hEsub : E' ⊆ allEqs := by
      intro eq heq
      simp only [E', mem_biUnion, Finset.mem_Icc] at heq
      obtain ⟨j, ⟨hj1, hji⟩, heq'⟩ := heq
      simp only [hj1, hji, and_self, ↓reduceDIte, mem_image] at heq'
      obtain ⟨a, _, rfl⟩ := heq'
      exact mem_image.2 ⟨((routingArcEq ord f (C.route j hj1 hji) a).mask, f.val a),
        mem_product.2 ⟨mem_univ _, mem_image_of_mem f.val (mem_univ a)⟩, rfl⟩
    refine mem_coe.2 (mem_image.2 ⟨E', mem_powerset.2 hEsub, ?_⟩)
    rw [hS]
    ext w
    simp only [mkSet, Set.mem_ofPred_eq, Set.mem_inter_iff, initConstraintSet, E', mem_biUnion,
      Finset.mem_Icc]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h j hj1 hji a ha
      exact h (routingArcEq ord f (C.route j hj1 hji) a)
        ⟨j, ⟨hj1, hji⟩, by simp only [hj1, hji, and_self, ↓reduceDIte]; exact mem_image_of_mem _ ha⟩
    · rintro h eq ⟨j, ⟨hj1, hji⟩, heq⟩
      simp only [hj1, hji, and_self, ↓reduceDIte, mem_image] at heq
      obtain ⟨a, ha, rfl⟩ := heq
      exact h j hj1 hji a ha
  · exfalso
    cases i with
    | zero => simp [dpTable] at hmem
    | succ i =>
      cases i with
      | zero =>
        have : 1 < Fintype.card V := by linarith [G.two_le_card_verts]
        exact hrange ⟨le_rfl, this⟩
      | succ i =>
        have hnot : ¬ i + 2 < Fintype.card V := fun h => hrange ⟨by omega, h⟩
        simp [dpTable, hnot] at hmem

/-- **Lemma 5 (`lem:linear-systems`, `main.tex:546-562`, integer form)**: for every `k ≥ 1` and
every DP stage `i`, the number of distinct consistent linear systems in table `T_i` satisfies
`|dpSystems| * k! * k^k ≤ 4^(k^2)`. -/
theorem ncard_dpSystems_mul_le (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G)
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    (dpSystems G ord f k i).ncard * k.factorial * k ^ k ≤ 4 ^ (k ^ 2) := by
  classical
  have hfin := dpSystems_finite G ord f k i
  by_cases hrange : 1 ≤ i ∧ i < Fintype.card V
  · obtain ⟨hi1, hilt⟩ := hrange
    set ℱ : Finset (Set (Fin k → ℚ)) := hfin.toFinset
    have hncard : (dpSystems G ord f k i).ncard = ℱ.card := by
      rw [Set.ncard_eq_toFinset_card _ hfin]
    rw [hncard]
    let A_i : Finset A := univ.filter fun a => (ord.ord (G.src a)).val < i
    let Vvals : Finset ℕ := A_i.image f.val
    have hVpos : ∀ v ∈ Vvals, 0 < v := by
      intro v hv
      obtain ⟨a, _, rfl⟩ := mem_image.1 hv
      exact f.pos a
    have hℱ : ∀ S ∈ ℱ, S.Nonempty ∧
        ∃ E : Finset (BinEq k),
          S = { w | (⟨fun _ => true, f.totalFlow⟩ : BinEq k).Satisfies w ∧
            ∀ eq ∈ E, eq.Satisfies w } ∧
          (∀ eq ∈ E, eq.rhs ∈ Vvals) ∧
          (∀ v ∈ Vvals, ∃ eq ∈ E, eq.rhs = v) := by
      intro S hS
      have hSmem : S ∈ dpSystems G ord f k i := hfin.mem_toFinset.1 hS
      obtain ⟨⟨g, S'⟩, hmem, rfl⟩ := hSmem
      obtain ⟨C, _, hSeq, hne⟩ := (dpTable_iff_chain ord f k i hi1 hilt g S').1 hmem
      let E : Finset (BinEq k) :=
        (Finset.Icc 1 i).biUnion fun j =>
          if hj : 1 ≤ j ∧ j ≤ i then
            (G.outArcs (ord.vertex ⟨j - 1, by omega⟩)).image
              (routingArcEq ord f (C.route j hj.1 hj.2))
          else ∅
      refine ⟨hne, E, ?_, ?_, ?_⟩
      · rw [hSeq]
        ext w
        simp only [Set.mem_inter_iff, initConstraintSet, Set.mem_ofPred_eq, E, mem_biUnion,
          Finset.mem_Icc]
        refine and_congr_right fun _ => ?_
        constructor
        · rintro h eq ⟨j, ⟨hj1, hji⟩, heq⟩
          simp only [hj1, hji, and_self, ↓reduceDIte, mem_image] at heq
          obtain ⟨a, ha, rfl⟩ := heq
          exact h j hj1 hji a ha
        · intro h j hj1 hji a ha
          exact h (routingArcEq ord f (C.route j hj1 hji) a)
            ⟨j, ⟨hj1, hji⟩,
              by simp only [hj1, hji, and_self, ↓reduceDIte]; exact mem_image_of_mem _ ha⟩
      · intro eq heq
        simp only [E, mem_biUnion, Finset.mem_Icc] at heq
        obtain ⟨j, ⟨hj1, hji⟩, heq'⟩ := heq
        simp only [hj1, hji, and_self, ↓reduceDIte, mem_image] at heq'
        obtain ⟨a, ha, rfl⟩ := heq'
        refine mem_image.2 ⟨a, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
        have hs := StDAG.mem_outArcs.1 ha
        rw [hs, ord.ord_vertex]
        change j - 1 < i
        omega
      · intro v hv
        obtain ⟨a, haAi, rfl⟩ := mem_image.1 hv
        have ha_lt : (ord.ord (G.src a)).val < i := (mem_filter.1 haAi).2
        set j := (ord.ord (G.src a)).val + 1
        have hj1 : 1 ≤ j := by omega
        have hji : j ≤ i := by omega
        have ha_out : a ∈ G.outArcs (ord.vertex ⟨j - 1, by omega⟩) := by
          rw [StDAG.mem_outArcs]
          refine ord.ord.injective ?_
          rw [ord.ord_vertex]
          apply Fin.ext
          change (ord.ord (G.src a)).val = j - 1
          omega
        refine ⟨routingArcEq ord f (C.route j hj1 hji) a, ?_, rfl⟩
        simp only [E, mem_biUnion, Finset.mem_Icc]
        exact ⟨j, ⟨hj1, hji⟩,
          by simp only [hj1, hji, and_self, ↓reduceDIte]; exact mem_image_of_mem _ ha_out⟩
    set W₀ : Set (Fin k → ℚ) := initConstraintSet f k
    have hW₀_ne : W₀.Nonempty := by
      refine ⟨fun _ => (f.totalFlow : ℚ) / (k : ℚ), ?_⟩
      simp only [W₀, initConstraintSet, Set.mem_ofPred_eq, BinEq.satisfies_iff_sum, ↓reduceIte,
        Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hk0 : (k : ℚ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
      field_simp
    have h1W₀ : binVec (fun _ : Fin k => true) ∈ affineAnnihilator W₀ :=
      ⟨(f.totalFlow : ℚ), fun w hw => by simpa [W₀, initConstraintSet, BinEq.Satisfies] using hw⟩
    have hsub_all : ℱ.filter (fun S => S ⊆ W₀) = ℱ := by
      ext S
      simp only [mem_filter, and_iff_left_iff_imp]
      intro hS
      obtain ⟨_, E, hSE, _, _⟩ := hℱ S hS
      intro w hw
      rw [hSE] at hw
      exact hw.1
    have hbound := card_systems_subset_le k hk f.totalFlow Vvals hVpos ℱ hℱ
      (k - Module.finrank ℚ (affineAnnihilator W₀)) W₀ hW₀_ne h1W₀ rfl
    have hnc₀ : Nat.card { S // S ∈ ℱ ∧ S ⊆ W₀ } = (ℱ.filter fun S => S ⊆ W₀).card := by
      refine (Nat.card_congr
        ({ toFun := fun ⟨S, h1, h2⟩ => ⟨S, mem_filter.2 ⟨h1, h2⟩⟩
           invFun := fun ⟨S, h⟩ => ⟨S, (mem_filter.1 h).1, (mem_filter.1 h).2⟩
           left_inv := fun _ => rfl
           right_inv := fun _ => rfl } :
          { S // S ∈ ℱ ∧ S ⊆ W₀ } ≃ { S // S ∈ ℱ.filter fun S => S ⊆ W₀ })).trans ?_
      rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    rw [hnc₀, hsub_all] at hbound
    set r₀ := Module.finrank ℚ (affineAnnihilator W₀)
    have hr₀_pos : 1 ≤ r₀ := by
      have h1ne : binVec (fun _ : Fin k => true) ≠ 0 := by
        intro h0
        have := congrFun h0 ⟨0, by omega⟩
        simp [binVec] at this
      have hne_bot : affineAnnihilator W₀ ≠ ⊥ := by
        intro hbot
        rw [hbot] at h1W₀
        exact h1ne ((Submodule.mem_bot ℚ).1 h1W₀)
      have hne0 : r₀ ≠ 0 := fun h0 => hne_bot (Submodule.finrank_eq_zero.1 h0)
      omega
    have hr₀_le : r₀ ≤ k := by
      simpa [r₀, Module.finrank_fin_fun] using Submodule.finrank_le (affineAnnihilator W₀)
    have hexp_le : (k - r₀) * k + ∑ j ∈ Finset.Ico r₀ k, j ≤ 3 * k * (k - 1) / 2 := by
      have h1 : (k - r₀) * k ≤ (k - 1) * k := Nat.mul_le_mul_right k (by omega)
      have h2 : ∑ j ∈ Finset.Ico r₀ k, j ≤ ∑ j ∈ Finset.Ico 1 k, j :=
        Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_left hr₀_pos)
      have hsum := two_mul_sum_Ico_one k
      have hmul : 2 * ((k - 1) * k + ∑ j ∈ Finset.Ico 1 k, j) = 3 * k * (k - 1) := by
        rw [mul_add, hsum]; ring
      omega
    have hcard_le : ℱ.card ≤ 2 ^ (3 * k * (k - 1) / 2) :=
      hbound.trans (Nat.pow_le_pow_right (by omega) hexp_le)
    calc ℱ.card * k.factorial * k ^ k
        ≤ 2 ^ (3 * k * (k - 1) / 2) * k.factorial * k ^ k :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hcard_le)
      _ ≤ 4 ^ (k ^ 2) := two_pow_strat_mul_le_four_pow k hk
  · have hemp : dpSystems G ord f k i = ∅ := by
      have htab : dpTable G ord f k i = ∅ := by
        cases i with
        | zero => rfl
        | succ i =>
          cases i with
          | zero =>
            have : 1 < Fintype.card V := by linarith [G.two_le_card_verts]
            exact absurd ⟨le_rfl, this⟩ hrange
          | succ i =>
            have hnot : ¬ i + 2 < Fintype.card V := fun h => hrange ⟨by omega, h⟩
            simp [dpTable, hnot]
      simp [dpSystems, htab]
    rw [hemp, Set.ncard_empty]
    simp

/-- **Lemma 5 (`lem:linear-systems`, `main.tex:546-562`, real form)**: for every `k ≥ 1` and
every DP stage `i`, each table `T_i` contains at most `4^(k^2) / (k! * k^k)` distinct consistent
linear systems. -/
theorem card_dpSystems_le (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G)
    {k : ℕ} (hk : 1 ≤ k) (i : ℕ) :
    ((dpSystems G ord f k i).ncard : ℝ) ≤
      (4 : ℝ) ^ (k ^ 2) / ((k.factorial : ℝ) * (k : ℝ) ^ k) := by
  have hden : (0 : ℝ) < (k.factorial : ℝ) * (k : ℝ) ^ k := by
    have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    positivity
  rw [le_div_iff₀ hden]
  have hnat : ((dpSystems G ord f k i).ncard * k.factorial * k ^ k : ℕ) ≤ 4 ^ (k ^ 2) :=
    ncard_dpSystems_mul_le G ord f hk i
  have hreal : (((dpSystems G ord f k i).ncard * k.factorial * k ^ k : ℕ) : ℝ) ≤
      ((4 ^ (k ^ 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  push_cast at hreal
  linarith

/-- Every DP table `T_i` is finite. -/
theorem dpTable_finite (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k i : ℕ) :
    (dpTable G ord f k i).Finite := by
  have hsub : dpTable G ord f k i ⊆ Set.univ ×ˢ dpSystems G ord f k i := by
    rintro ⟨g, S⟩ h
    exact ⟨Set.mem_univ g, ⟨(g, S), h, rfl⟩⟩
  exact ((Set.finite_univ).prod (dpSystems_finite G ord f k i)).subset hsub

/-- Total number of entries `(g, S)` in DP table `T_i` is bounded by `|Routing| * |dpSystems|`. -/
theorem ncard_dpTable_le (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) (k i : ℕ) :
    (dpTable G ord f k i).ncard ≤
      Fintype.card (Routing G ord i k) * (dpSystems G ord f k i).ncard := by
  have hsub : dpTable G ord f k i ⊆ Set.univ ×ˢ dpSystems G ord f k i := by
    rintro ⟨g, S⟩ h
    exact ⟨Set.mem_univ g, ⟨(g, S), h, rfl⟩⟩
  have hprod_fin : (Set.univ ×ˢ dpSystems G ord f k i :
      Set (Routing G ord i k × Set (Fin k → ℚ))).Finite :=
    (Set.finite_univ).prod (dpSystems_finite G ord f k i)
  calc (dpTable G ord f k i).ncard
      ≤ (Set.univ ×ˢ dpSystems G ord f k i :
          Set (Routing G ord i k × Set (Fin k → ℚ))).ncard :=
        Set.ncard_le_ncard hsub hprod_fin
    _ = (Set.univ : Set (Routing G ord i k)).ncard * (dpSystems G ord f k i).ncard :=
        Set.ncard_prod
    _ = Fintype.card (Routing G ord i k) * (dpSystems G ord f k i).ncard := by
        rw [Set.ncard_univ, Nat.card_eq_fintype_card]

/-! ### Conjecture 13 (`conjecture`, `main.tex:1144-1148`) -/

/-- Path-arc incidence binary linear system associated with a path family `P : Fin k → StPath G`
and flow `f`: for each arc `a : A`, the binary constraint `∑_{j : a ∈ P j} w_j = f(a)`. -/
noncomputable def pathFamilySystem {G : StDAG V A} (f : StFlow G) {k : ℕ}
    (P : Fin k → StPath G) : BinSystem k :=
  (Finset.univ : Finset A).toList.map fun a => ⟨fun j => decide (a ∈ (P j).arcs), f.val a⟩

theorem mem_pathFamilySystem {G : StDAG V A} (f : StFlow G) {k : ℕ}
    (P : Fin k → StPath G) (a : A) :
    (⟨fun j => decide (a ∈ (P j).arcs), f.val a⟩ : BinEq k) ∈ pathFamilySystem f P :=
  List.mem_map.2 ⟨a, Finset.mem_toList.2 (Finset.mem_univ a), rfl⟩

/-- **Conjecture 13 (`conjecture`, `main.tex:1144-1148`)**: if `k` is the minimum size for which
`(G, f)` admits an integral flow decomposition, then every integer-weighted flow decomposition
`(P, w)` of size `k` has a corresponding binary linear system of full rank `k`. -/
def MinDecompFullRankConjecture : Prop :=
  ∀ (n m : ℕ) (G : StDAG (Fin n) (Fin m)) (f : StFlow G) (k : ℕ),
    HasExactFlowDecomp G f k →
    (∀ k' < k, ¬ HasExactFlowDecomp G f k') →
    ∀ (P : Fin k → StPath G) (w : Fin k → ℕ),
      IsFlowDecomp G f k P w →
      (pathFamilySystem f P).rank = k

end DP

end Papers.arxiv_1706_07851
