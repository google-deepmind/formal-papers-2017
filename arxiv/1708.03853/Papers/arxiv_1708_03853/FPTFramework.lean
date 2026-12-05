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

public import CslibFrontier.Computability.Complexity.Parameterized
public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_1708_03853.Defs

import CslibFrontier.Algorithms.Lean.MaxFlow.Hungarian
import CslibFrontier.Algorithms.WordRAM.Hungarian.Instance
import CslibFrontier.Algorithms.WordRAM.Hungarian.Programs
import CslibFrontier.Computability.Complexity.Parameterized.VertexCover
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeTermination
import CslibFrontier.Computability.WordRAM.Native
import CslibFrontier.Computability.WordRAM.Signed.Encoding
import CslibFrontier.Computability.WordRAM.Turing
import CslibFrontier.Foundations.Data.List.EraseDupsBy
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith

/-!
# Shared FPT and Polynomial-Time Algorithmic Infrastructure

Provides reusable algorithmic building blocks for the `FPT` and `P` theorems of arXiv:1708.03853:

1. **Unary-budget FPT lifting** (`mem_FPT_of_polyTime_unaryBudget`): any decision procedure that
   runs in polynomial time given a unary budget `B` and succeeds for some `B ≤ F (κ a)` places
   the language in `Cslib.Complexity.FPT`.
2. **Polynomial-time maximum-weight bipartite matching** (`maxWeightMatchingFlat`), bridged from
   `Cslib.Algorithms.WordRAM.Hungarian` via `Cslib.WordRAM.Turing`.
3. **Budgeted minimum vertex cover search** (`findVertexCoverInBudget`), built on
   `Cslib.Complexity.VertexCover.foldBranch`.
4. **Polynomial-time graph reachability** (`bfsReachable`) and list deduplication (`dedupNat`).

## Main definitions

* `Papers.arxiv_1708_03853.maxWeightMatchingFlat`: maximum-weight assignment value on a flat
  `n × n` nonnegative weight matrix.
* `Papers.arxiv_1708_03853.findVertexCoverInBudget`: finds a minimum vertex cover within unary
  branching budget `B`.
* `Papers.arxiv_1708_03853.bfsReachable`: computes all vertices reachable from a seed list in a
  graph `G`.
* `Papers.arxiv_1708_03853.dedupNat`: deduplicates a list of natural numbers.

## Main results

* `Papers.arxiv_1708_03853.mem_FPT_of_polyTime_unaryBudget`
* `Papers.arxiv_1708_03853.computableInPolyTime_maxWeightMatchingFlat`,
  `Papers.arxiv_1708_03853.exists_perm_sum_eq_maxWeightMatchingFlat`,
  `Papers.arxiv_1708_03853.sum_perm_le_maxWeightMatchingFlat`,
  `Papers.arxiv_1708_03853.exists_emb_sum_eq_maxWeightMatchingFlat`,
  `Papers.arxiv_1708_03853.sum_emb_le_maxWeightMatchingFlat`
* `Papers.arxiv_1708_03853.computableInPolyTime_findVertexCoverInBudget`,
  `Papers.arxiv_1708_03853.findVertexCoverInBudget_sound`,
  `Papers.arxiv_1708_03853.findVertexCoverInBudget_complete`
* `Papers.arxiv_1708_03853.computableInPolyTime_bfsReachable`,
  `Papers.arxiv_1708_03853.mem_bfsReachable_iff`
* `Papers.arxiv_1708_03853.computableInPolyTime_dedupNat`

## References

* Neeldhara Misra, I. Vinod Reddy, *The Parameterized Complexity of Happy Colorings*,
  arXiv:1708.03853 (2017).
-/

public section

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

/-! ### 1. Unary-budget FPT lifting -/

section UnaryBudgetFPT

private abbrev BudgetState (α : Type) : Type :=
  Option ((α × ℕ) × Option Bool)

private def encBudgetState {α : Type} (enc : α ↪ List Bool) : BudgetState α ↪ List Bool :=
  encOption (encPair (encPair enc encUnary) (encOption encBool))

private def budgetInit {α : Type} (tryBudget : α × ℕ → Option Bool) (a : α) : BudgetState α :=
  some ((a, 0), tryBudget (a, 0))

private def budgetStep {α : Type} (tryBudget : α × ℕ → Option Bool) (s : BudgetState α) :
    BudgetState α :=
  s.elim none fun p =>
    p.2.elim (some ((p.1.1, p.1.2 + 1), tryBudget (p.1.1, p.1.2 + 1))) (fun _ => none)

private def budgetFin {α : Type} (s : BudgetState α) : Bool :=
  s.elim false fun p => p.2.getD false

private theorem iterate_budgetStep {α : Type} (tryBudget : α × ℕ → Option Bool) (a : α) :
    ∀ n : ℕ, (∀ m < n, tryBudget (a, m) = none) →
      (budgetStep tryBudget)^[n] (budgetInit tryBudget a) =
        some ((a, n), tryBudget (a, n)) := by
  intro n
  induction n with
  | zero => intro _; rfl
  | succ n ih =>
    intro hlt
    rw [Function.iterate_succ_apply', ih (fun m hm => hlt m (Nat.lt_succ_of_lt hm))]
    simp [budgetStep, hlt n (Nat.lt_succ_self n)]

/-- **Unary-budget FPT criterion.** If `tryBudget (a, B)` is computable in polynomial time with
`B` in unary, returns a sound answer whenever it outputs `some b`, and succeeds for some
`B ≤ F (κ a)`, then `A ∈ FPT enc κ`. -/
theorem mem_FPT_of_polyTime_unaryBudget {α : Type} {enc : α ↪ List Bool}
    {κ : α → ℕ} {A : Set α} {tryBudget : α × ℕ → Option Bool}
    (htry : ComputableInPolyTime tryBudget (encPair enc encUnary) (encOption encBool))
    (hsound : ∀ a B b, tryBudget (a, B) = some b → (b = true ↔ a ∈ A))
    (hcomplete : ∃ F : ℕ → ℕ, ∀ a, ∃ B ≤ F (κ a), (tryBudget (a, B)).isSome = true) :
    A ∈ FPT enc κ := by
  classical
  obtain ⟨F, hF⟩ := hcomplete
  have hex : ∀ a, ∃ B, (tryBudget (a, B)).isSome = true := fun a =>
    let ⟨B, _, hB⟩ := hF a; ⟨B, hB⟩
  let r : α → ℕ := fun a => Nat.find (hex a)
  have hr_spec (a : α) : (tryBudget (a, r a)).isSome = true := Nat.find_spec (hex a)
  have hr_le (a : α) : r a ≤ F (κ a) := by
    obtain ⟨B, hBF, hB⟩ := hF a
    exact (Nat.find_min' (hex a) hB).trans hBF
  have hr_none (a : α) : ∀ m < r a, tryBudget (a, m) = none := fun m hm =>
    Option.isNone_iff_eq_none.mp
      (Option.isSome_eq_false_iff.mp (Bool.eq_false_iff.mpr (Nat.find_min (hex a) hm)))
  have hinit : ComputableInPolyTime (budgetInit tryBudget) enc (encBudgetState enc) := by
    unfold budgetInit encBudgetState
    have hpair : ComputableInPolyTime (fun a : α => (a, (0 : ℕ))) enc (encPair enc encUnary) :=
      ComputableInPolyTime.id'.prod (ComputableInPolyTime.const 0)
    exact (ComputableInPolyTime.optionSome _).comp (hpair.prod (htry.comp hpair))
  have hstep : ComputableInPolyTime (budgetStep tryBudget)
      (encBudgetState enc) (encBudgetState enc) := by
    unfold budgetStep encBudgetState
    refine ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const none) ?_
    refine ComputableInPolyTime.optionElimWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)) ?_
      (ComputableInPolyTime.const none)
    have ha : ComputableInPolyTime
        (fun q : BudgetState α × ((α × ℕ) × Option Bool) => q.2.1.1)
        (encPair (encOption (encPair (encPair enc encUnary) (encOption encBool)))
          (encPair (encPair enc encUnary) (encOption encBool))) enc :=
      (ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
    have hB : ComputableInPolyTime
        (fun q : BudgetState α × ((α × ℕ) × Option Bool) => q.2.1.2 + 1)
        (encPair (encOption (encPair (encPair enc encUnary) (encOption encBool)))
          (encPair (encPair enc encUnary) (encOption encBool))) encUnary :=
      ComputableInPolyTime.unary_succ.comp
        ((ComputableInPolyTime.snd _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)))
    have hp : ComputableInPolyTime
        (fun q : BudgetState α × ((α × ℕ) × Option Bool) => (q.2.1.1, q.2.1.2 + 1))
        (encPair (encOption (encPair (encPair enc encUnary) (encOption encBool)))
          (encPair (encPair enc encUnary) (encOption encBool))) (encPair enc encUnary) :=
      ha.prod hB
    exact (ComputableInPolyTime.optionSome _).comp (hp.prod (htry.comp hp))
  have hfin : ComputableInPolyTime (budgetFin (α := α)) (encBudgetState enc) encBool := by
    unfold budgetFin encBudgetState
    refine ComputableInPolyTime.optionElimWithInput ComputableInPolyTime.id'
      (ComputableInPolyTime.const false) ?_
    exact ComputableInPolyTime.optionGetDWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
      (ComputableInPolyTime.const false)
  let l : α → ℕ := fun a => 4 * (enc a).length + 2 * F (κ a) + 12
  have hl : ∀ a, ∀ n ≤ r a,
      (encBudgetState enc ((budgetStep tryBudget)^[n] (budgetInit tryBudget a))).length ≤ l a := by
    intro a n hn
    rw [iterate_budgetStep tryBudget a n (fun m hm => hr_none a m (lt_of_lt_of_le hm hn))]
    have hopt : (encOption encBool (tryBudget (a, n))).length ≤ 2 := by
      cases tryBudget (a, n) <;> simp [encOption_none, encOption_some]
    have hnF : n ≤ F (κ a) := hn.trans (hr_le a)
    have hun : (encUnary n).length = n := List.length_replicate
    simp only [encBudgetState, encOption_some, List.length_cons, length_encPair, hun]
    dsimp only [l]
    omega
  have hne : ∀ a, ∀ n < r a,
      encBudgetState enc ((budgetStep tryBudget)^[n + 1] (budgetInit tryBudget a)) ≠ [] := by
    intro a n hn
    rw [iterate_budgetStep tryBudget a (n + 1) (fun m hm => hr_none a m (lt_of_lt_of_le hm hn))]
    simp [encBudgetState, encOption_some]
  have hnil : ∀ a,
      encBudgetState enc ((budgetStep tryBudget)^[r a + 1] (budgetInit tryBudget a)) = [] := by
    intro a
    rw [Function.iterate_succ_apply', iterate_budgetStep tryBudget a (r a) (hr_none a)]
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hr_spec a)
    simp [budgetStep, hb, encBudgetState, encOption_none]
  obtain ⟨c, d, hcomp⟩ := exists_computableInTimeAndSpace_iterateWhile hinit hstep hfin hl hne hnil
  have hbound : ∀ a, c * (r a + 1) * (l a + (enc a).length + 1) ^ d ≤
      (c * (F (κ a) + 1) * (2 * F (κ a) + 13) ^ d) * ((enc a).length + 1) ^ d := by
    intro a
    have hr1 : r a + 1 ≤ F (κ a) + 1 := Nat.add_le_add_right (hr_le a) 1
    have hl1 : l a + (enc a).length + 1 ≤ (2 * F (κ a) + 13) * ((enc a).length + 1) := by
      dsimp only [l]
      have h1 : 5 * (enc a).length + 2 * F (κ a) + 13 ≤
          (2 * F (κ a) + 13) * ((enc a).length + 1) := by
        nlinarith
      omega
    have hpow := Nat.pow_le_pow_left hl1 d
    rw [Nat.mul_pow] at hpow
    calc c * (r a + 1) * (l a + (enc a).length + 1) ^ d
        ≤ c * (F (κ a) + 1) * ((2 * F (κ a) + 13) ^ d * ((enc a).length + 1) ^ d) := by
          gcongr
      _ = (c * (F (κ a) + 1) * (2 * F (κ a) + 13) ^ d) * ((enc a).length + 1) ^ d := by ring
  have hfpt : ComputableInFPTTime
      (fun a => budgetFin ((budgetStep tryBudget)^[r a] (budgetInit tryBudget a)))
      enc encBool κ :=
    ComputableInTimeAndSpace.computableInFPTTime
      (F := fun k => c * (F k + 1) * (2 * F k + 13) ^ d) (c := d)
      (hcomp.mono hbound (fun _ => le_rfl))
  refine mem_FPT_iff_computableInFPTTime.mpr ⟨_, hfpt, fun a => ?_⟩
  rw [iterate_budgetStep tryBudget a (r a) (hr_none a)]
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp (hr_spec a)
  simp only [budgetFin, Option.elim_some, hb, Option.getD_some]
  exact (hsound a (r a) b hb).symm

end UnaryBudgetFPT

/-! ### 2. Polynomial-time maximum-weight bipartite matching via Hungarian -/

section MaxWeightMatching

open Cslib.Algorithms.WordRAM.Hungarian Cslib.Algorithms.Lean.MaxFlow Cslib.WordRAM

private def hungarianInstOfFlat (n M : ℕ) (weights : List ℕ) :
    Cslib.Algorithms.WordRAM.Hungarian.Instance where
  n := n
  cost p := ((M - min M (weights.getD (p.1.1 * n + p.2.1) 0) : ℕ) : ℤ)

/-- Maximum-weight perfect assignment on an `n × n` matrix of nonnegative weights bounded by `M`
(stored in row-major order in `weights`). -/
def maxWeightMatchingFlat (n M : ℕ) (weights : List ℕ) : ℕ :=
  n * M - (hungarianInstOfFlat n M weights).encodedMinCost / 2

private theorem matchingCost_nonneg_of_nonneg {n : ℕ} {c : Fin n × Fin n → ℤ}
    (hc : ∀ p, 0 ≤ c p) (M : Finset (Fin n × Fin n)) : 0 ≤ matchingCost c M :=
  Finset.sum_nonneg fun p _ => hc p

private theorem perm_sum_cost_eq_matchingCost {n : ℕ} (c : Fin n × Fin n → ℤ)
    (σ : Equiv.Perm (Fin n)) :
    matchingCost c (Finset.univ.image fun u : Fin n => (u, σ u)) = ∑ u : Fin n, c (u, σ u) := by
  rw [matchingCost, Finset.sum_image fun _ _ _ _ h => (Prod.mk.inj h).1]

private theorem isPerfectMatching_of_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    IsPerfectMatching (fun _ => true) (Finset.univ.image fun u : Fin n => (u, σ u)) := by
  refine ⟨⟨fun _ _ => rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro u v₁ v₂ h₁ h₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
    obtain ⟨u₁, rfl, rfl⟩ := h₁
    obtain ⟨u₂, hu, rfl⟩ := h₂
    subst hu; rfl
  · intro v u₁ u₂ h₁ h₂
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq] at h₁ h₂
    obtain ⟨u₁', rfl, hv₁⟩ := h₁
    obtain ⟨u₂', rfl, hv₂⟩ := h₂
    exact σ.injective (hv₁.trans hv₂.symm)
  · ext u
    simp only [mem_matchedLeft, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      iff_true]
    exact ⟨σ u, u, rfl, rfl⟩
  · ext v
    simp only [mem_matchedRight, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq,
      iff_true]
    exact ⟨σ.symm v, σ.symm v, rfl, σ.apply_symm_apply v⟩

private theorem perm_of_isPerfectMatching {n : ℕ} {M : Finset (Fin n × Fin n)}
    (hM : IsPerfectMatching (fun _ => true) M) :
    ∃ σ : Equiv.Perm (Fin n), M = Finset.univ.image fun u : Fin n => (u, σ u) := by
  classical
  have h1 : ∀ u : Fin n, ∃! v : Fin n, (u, v) ∈ M := by
    intro u
    obtain ⟨v, hv⟩ := mem_matchedLeft.mp (hM.2.1.symm ▸ Finset.mem_univ u)
    exact ⟨v, hv, fun v' hv' => hM.1.2.1 u v' v hv' hv⟩
  let f : Fin n → Fin n := fun u => (h1 u).choose
  have hf_mem : ∀ u, (u, f u) ∈ M := fun u => (h1 u).choose_spec.1
  have hf_inj : Function.Injective f := fun u₁ u₂ heq =>
    hM.1.2.2 u₁ u₂ (f u₂) (heq ▸ hf_mem u₁) (hf_mem u₂)
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, ?_⟩
  ext ⟨u, v⟩
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨u, rfl, ?_⟩
    exact ((h1 u).choose_spec.2 v h).symm
  · rintro ⟨u', rfl, rfl⟩
    exact hf_mem u'

/-- For every permutation `σ`, the weight sum is at most `maxWeightMatchingFlat n M weights`. -/
theorem sum_perm_le_maxWeightMatchingFlat {n M : ℕ} {weights : List ℕ}
    (hle : ∀ u v : Fin n, weights.getD (u.1 * n + v.1) 0 ≤ M)
    (σ : Equiv.Perm (Fin n)) :
    (∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0) ≤ maxWeightMatchingFlat n M weights := by
  set inst := hungarianInstOfFlat n M weights
  have hmin := (hungarian_correct inst.cost).1
  have hle_cost : matchingCost inst.cost (hungarian inst.cost).matching ≤
      matchingCost inst.cost (Finset.univ.image fun u : Fin n => (u, σ u)) :=
    hmin.2 _ (isPerfectMatching_of_perm σ)
  have hperm : matchingCost inst.cost (Finset.univ.image fun u : Fin n => (u, σ u)) =
      ∑ u : Fin n, inst.cost (u, σ u) :=
    perm_sum_cost_eq_matchingCost inst.cost σ
  rw [hperm] at hle_cost
  have hnonneg : 0 ≤ matchingCost inst.cost (hungarian inst.cost).matching :=
    matchingCost_nonneg_of_nonneg (fun p => Int.natCast_nonneg _) _
  have hdiv : inst.encodedMinCost / 2 =
      (matchingCost inst.cost (hungarian inst.cost).matching).natAbs :=
    Signed.encode_div_two _
  have hcast : ((inst.encodedMinCost / 2 : ℕ) : ℤ) =
      matchingCost inst.cost (hungarian inst.cost).matching := by
    rw [hdiv, Int.natAbs_of_nonneg hnonneg]
  have hsum_cast : (∑ u : Fin n, inst.cost (u, σ u)) =
      ((n * M : ℕ) : ℤ) - ((∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0 : ℕ) : ℤ) := by
    have hstep : ∀ u : Fin n, inst.cost (u, σ u) =
        (M : ℤ) - (weights.getD (u.1 * n + (σ u).1) 0 : ℤ) := by
      intro u
      have hu := hle u (σ u)
      change ((M - min M (weights.getD (u.1 * n + (σ u).1) 0) : ℕ) : ℤ) = _
      rw [Nat.min_eq_right hu]
      exact Int.ofNat_sub hu
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  have hle_sum : (∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0) ≤ n * M := by
    calc ∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0
        ≤ ∑ _u : Fin n, M := Finset.sum_le_sum fun u _ => hle u (σ u)
      _ = n * M := by simp
  change _ ≤ n * M - inst.encodedMinCost / 2
  omega

/-- There exists a permutation `σ` attaining `maxWeightMatchingFlat n M weights`. -/
theorem exists_perm_sum_eq_maxWeightMatchingFlat {n M : ℕ} {weights : List ℕ}
    (hle : ∀ u v : Fin n, weights.getD (u.1 * n + v.1) 0 ≤ M) :
    ∃ σ : Equiv.Perm (Fin n),
      (∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0) = maxWeightMatchingFlat n M weights := by
  set inst := hungarianInstOfFlat n M weights
  have hmin := (hungarian_correct inst.cost).1
  obtain ⟨σ, hσ⟩ := perm_of_isPerfectMatching hmin.1
  refine ⟨σ, ?_⟩
  have heq_cost : matchingCost inst.cost (hungarian inst.cost).matching =
      ∑ u : Fin n, inst.cost (u, σ u) := by
    rw [hσ]
    exact perm_sum_cost_eq_matchingCost inst.cost σ
  have hnonneg : 0 ≤ matchingCost inst.cost (hungarian inst.cost).matching :=
    matchingCost_nonneg_of_nonneg (fun p => Int.natCast_nonneg _) _
  have hdiv : inst.encodedMinCost / 2 =
      (matchingCost inst.cost (hungarian inst.cost).matching).natAbs :=
    Signed.encode_div_two _
  have hcast : ((inst.encodedMinCost / 2 : ℕ) : ℤ) =
      matchingCost inst.cost (hungarian inst.cost).matching := by
    rw [hdiv, Int.natAbs_of_nonneg hnonneg]
  have hsum_cast : (∑ u : Fin n, inst.cost (u, σ u)) =
      ((n * M : ℕ) : ℤ) - ((∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0 : ℕ) : ℤ) := by
    have hstep : ∀ u : Fin n, inst.cost (u, σ u) =
        (M : ℤ) - (weights.getD (u.1 * n + (σ u).1) 0 : ℤ) := by
      intro u
      have hu := hle u (σ u)
      change ((M - min M (weights.getD (u.1 * n + (σ u).1) 0) : ℕ) : ℤ) = _
      rw [Nat.min_eq_right hu]
      exact Int.ofNat_sub hu
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_sum]
  have hle_sum : (∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0) ≤ n * M := by
    calc ∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0
        ≤ ∑ _u : Fin n, M := Finset.sum_le_sum fun u _ => hle u (σ u)
      _ = n * M := by simp
  change _ = n * M - inst.encodedMinCost / 2
  omega

private theorem exists_perm_extending_emb {m n : ℕ} (hmn : m ≤ n) (f : Fin m ↪ Fin n) :
    ∃ σ : Equiv.Perm (Fin n), ∀ u : Fin m, σ ⟨u.1, lt_of_lt_of_le u.2 hmn⟩ = f u := by
  classical
  let s : Finset (Fin n) := Finset.univ.filter fun i => i.1 < m
  let t : Finset (Fin n) := Finset.univ.image f
  have hs_card : s.card = m := by
    refine Finset.card_bij (fun (i : Fin n) hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin m))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun u _ => ⟨⟨u.1, lt_of_lt_of_le u.2 hmn⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u.2⟩,
        rfl⟩) |>.trans (by simp)
  have ht_card : t.card = m := by
    rw [Finset.card_image_of_injective _ f.injective, Finset.card_univ, Fintype.card_fin]
  have hcompl_equiv : (sᶜ : Finset (Fin n)) ≃ (tᶜ : Finset (Fin n)) :=
    Fintype.equivOfCardEq (by simp [hs_card, ht_card])
  let g : Fin n → Fin n := fun i =>
    if hi : i.1 < m then f ⟨i.1, hi⟩
    else (hcompl_equiv ⟨i, Finset.mem_compl.mpr (by simp [s, hi])⟩).1
  have hg_inj : Function.Injective g := by
    intro i j hij
    by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exact Fin.ext (Fin.mk.inj (f.injective hij))
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exfalso
      have hmem : (hcompl_equiv ⟨j, Finset.mem_compl.mpr (by simp [s, hj])⟩).1 ∈ tᶜ :=
        (hcompl_equiv ⟨j, _⟩).2
      have hmem2 : f ⟨i.1, hi⟩ ∈ t := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [← hij] at hmem
      exact (Finset.mem_compl.mp hmem) hmem2
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      exfalso
      have hmem : (hcompl_equiv ⟨i, Finset.mem_compl.mpr (by simp [s, hi])⟩).1 ∈ tᶜ :=
        (hcompl_equiv ⟨i, _⟩).2
      have hmem2 : f ⟨j.1, hj⟩ ∈ t := Finset.mem_image_of_mem f (Finset.mem_univ _)
      rw [hij] at hmem
      exact (Finset.mem_compl.mp hmem) hmem2
    · simp only [g, hi, hj, ↓reduceDIte] at hij
      have hsub := hcompl_equiv.injective (Subtype.ext hij)
      exact congrArg Subtype.val hsub
  refine ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj), fun u => ?_⟩
  simp [g, u.2]

/-- Rectangular version (upper bound): for `m ≤ n`, every injection `f : Fin m ↪ Fin n` has total
weight `≤ maxWeightMatchingFlat n M weights`. -/
theorem sum_emb_le_maxWeightMatchingFlat {m n M : ℕ} {weights : List ℕ} (hmn : m ≤ n)
    (hle : ∀ u v : Fin n, weights.getD (u.1 * n + v.1) 0 ≤ M)
    (f : Fin m ↪ Fin n) :
    (∑ u : Fin m, weights.getD (u.1 * n + (f u).1) 0) ≤ maxWeightMatchingFlat n M weights := by
  obtain ⟨σ, hσ⟩ := exists_perm_extending_emb hmn f
  let ι : Fin m ↪ Fin n := ⟨fun u => ⟨u.1, lt_of_lt_of_le u.2 hmn⟩,
    fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  calc ∑ u : Fin m, weights.getD (u.1 * n + (f u).1) 0
      = ∑ u : Fin m, weights.getD ((ι u).1 * n + (σ (ι u)).1) 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        have h1 : (ι u).1 = u.1 := rfl
        have h2 : σ (ι u) = f u := hσ u
        rw [h1, h2]
    _ = ∑ u ∈ Finset.univ.map ι, weights.getD (u.1 * n + (σ u).1) 0 := by
        rw [Finset.sum_map]
    _ ≤ ∑ u : Fin n, weights.getD (u.1 * n + (σ u).1) 0 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    _ ≤ maxWeightMatchingFlat n M weights := sum_perm_le_maxWeightMatchingFlat hle σ

/-- Rectangular version (attainment): for `m ≤ n` and rows `≥ m` having weight `0`, there exists
an injection `f : Fin m ↪ Fin n` whose total weight equals `maxWeightMatchingFlat n M weights`. -/
theorem exists_emb_sum_eq_maxWeightMatchingFlat {m n M : ℕ} {weights : List ℕ} (hmn : m ≤ n)
    (hle : ∀ u v : Fin n, weights.getD (u.1 * n + v.1) 0 ≤ M)
    (hzero : ∀ u v : Fin n, m ≤ u.1 → weights.getD (u.1 * n + v.1) 0 = 0) :
    ∃ f : Fin m ↪ Fin n,
      (∑ u : Fin m, weights.getD (u.1 * n + (f u).1) 0) = maxWeightMatchingFlat n M weights := by
  obtain ⟨σ, hσ⟩ := exists_perm_sum_eq_maxWeightMatchingFlat hle
  let ι : Fin m ↪ Fin n := ⟨fun u => ⟨u.1, lt_of_lt_of_le u.2 hmn⟩,
    fun _ _ h => Fin.ext (Fin.mk.inj h)⟩
  refine ⟨ι.trans σ.toEmbedding, ?_⟩
  rw [← hσ]
  have hmap : ∑ u : Fin m, weights.getD (u.1 * n + ((ι.trans σ.toEmbedding) u).1) 0 =
      ∑ u ∈ Finset.univ.map ι, weights.getD (u.1 * n + (σ u).1) 0 := by
    rw [Finset.sum_map]; rfl
  rw [hmap]
  refine Finset.sum_subset (Finset.subset_univ _) fun u _ hu => ?_
  apply hzero u (σ u)
  by_contra hlt
  push Not at hlt
  apply hu
  exact Finset.mem_map.mpr ⟨⟨u.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩

private theorem map_val_finRange_eq_range (n : ℕ) :
    (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i hi₁ hi₂
  simp

private theorem flatMap_range_mul (k n : ℕ) (f : ℕ → ℕ) :
    ((List.range k).flatMap fun a => (List.range n).map fun b => f (a * n + b)) =
      (List.range (k * n)).map f := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih,
      Nat.succ_mul, List.range_add, List.map_append, List.map_map]
    rfl

private theorem encode_hungarianInstOfFlat (n M : ℕ) (weights : List ℕ) :
    (hungarianInstOfFlat n M weights).encode =
      n :: (List.range (n * n)).map fun idx => 2 * (M - min M (weights.getD idx 0)) := by
  unfold Cslib.Algorithms.WordRAM.Hungarian.Instance.encode hungarianInstOfFlat
  congr 1
  have h1 : ∀ u v : Fin n,
      Signed.encode ((M - min M (weights.getD (u.1 * n + v.1) 0) : ℕ) : ℤ) =
        2 * (M - min M (weights.getD (u.1 * n + v.1) 0)) := by
    intro u v
    unfold Signed.encode
    simp only [Int.natAbs_natCast, Int.natCast_nonneg, not_lt_of_ge, ↓reduceIte, Nat.add_zero]
  simp_rw [h1]
  have hfinEq : ((List.finRange n).flatMap fun a =>
      (List.finRange n).map fun b => 2 * (M - min M (weights.getD (a.1 * n + b.1) 0))) =
    ((List.range n).flatMap fun a =>
      (List.range n).map fun b => 2 * (M - min M (weights.getD (a * n + b) 0))) := by
    rw [← map_val_finRange_eq_range n, List.flatMap_map]
    congr 1
    funext a
    rw [List.map_map]
    rfl
  rw [hfinEq]
  exact flatMap_range_mul n n fun idx => 2 * (M - min M (weights.getD idx 0))

private theorem two_pow_width_gt_wordBound (n M : ℕ) (weights : List ℕ) :
    Fits (2 * n + M.size + 10) (hungarianInstOfFlat n M weights).wordBound := by
  unfold Fits Cslib.Algorithms.WordRAM.Hungarian.Instance.wordBound
  change 2 * n * n + 8 * n + 4 * (n + 1) * (hungarianInstOfFlat n M weights).maxMag + 4 <
    2 ^ (2 * n + M.size + 10)
  have hmax : (hungarianInstOfFlat n M weights).maxMag ≤ M := by
    unfold Cslib.Algorithms.WordRAM.Hungarian.Instance.maxMag
    refine Finset.sup_le fun p _ => ?_
    simp only [hungarianInstOfFlat, Int.natAbs_natCast]
    exact Nat.sub_le _ _
  have hM : M < 2 ^ M.size := Nat.lt_size_self M
  have h2n : n + 1 ≤ 2 ^ (n + 1) := by
    have := Nat.lt_two_pow_self (n := n + 1)
    omega
  have h2n2 : (n + 1) * (n + 1) ≤ 2 ^ (2 * n + 2) := by
    have h := Nat.mul_le_mul h2n h2n
    rw [← pow_add] at h
    simpa [show n + 1 + (n + 1) = 2 * n + 2 by omega] using h
  have hpow_split : 2 ^ (2 * n + M.size + 10) = 2 ^ (2 * n + 2) * 2 ^ M.size * 256 := by
    rw [show 2 * n + M.size + 10 = (2 * n + 2) + M.size + 8 by omega, pow_add, pow_add]
    norm_num
  have hpos1 : 1 ≤ 2 ^ (2 * n + 2) := Nat.one_le_two_pow
  have hpos2 : 1 ≤ 2 ^ M.size := Nat.one_le_two_pow
  have h4 : 4 * (n + 1) * (hungarianInstOfFlat n M weights).maxMag ≤ 4 * (n + 1) * M := by
    gcongr
  have h5 : 4 * (n + 1) * M ≤ 4 * (2 ^ (2 * n + 2) * 2 ^ M.size) := by
    have : (n + 1) ≤ 2 ^ (2 * n + 2) := (Nat.le_mul_self (n + 1)).trans h2n2
    nlinarith
  have h6 : 2 * n * n + 8 * n + 4 ≤ 10 * (n + 1) * (n + 1) := by nlinarith
  have h7 : 10 * (n + 1) * (n + 1) ≤ 10 * (2 ^ (2 * n + 2) * 2 ^ M.size) := by nlinarith
  rw [hpow_split]
  nlinarith

/-- **Maximum-weight bipartite matching is computable in polynomial time** on a unary dimension `n`,
binary weight cap `M`, and flat row-major list of weights. -/
theorem computableInPolyTime_maxWeightMatchingFlat :
    ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => maxWeightMatchingFlat q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encNat) (encList encNat)) encNat := by
  let encQ : (ℕ × ℕ) × List ℕ ↪ List Bool :=
    encPair (encPair encUnary encNat) (encList encNat)
  have hnU : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1) encQ encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hnB : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1) encQ encNat :=
    ComputableInPolyTime.unary_to_binary.comp hnU
  have hM : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.2) encQ encNat :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hW : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.2) encQ (encList encNat) :=
    ComputableInPolyTime.snd _ _
  have hwidth : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => 2 * q.1.1 + q.1.2.size + 10) encQ encUnary := by
    have h2n : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => 2 * q.1.1) encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 2).prod hnU)
    have hsz : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.2.size) encQ encUnary :=
      ComputableInPolyTime.binary_size.comp hM
    exact ComputableInPolyTime.unary_add.comp
      ((ComputableInPolyTime.unary_add.comp (h2n.prod hsz)).prod (ComputableInPolyTime.const 10))
  have hencode : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => (hungarianInstOfFlat q.1.1 q.1.2 q.2).encode)
      encQ (encList encNat) := by
    have heq : (fun q : (ℕ × ℕ) × List ℕ => (hungarianInstOfFlat q.1.1 q.1.2 q.2).encode) =
        fun q => q.1.1 :: (List.range (q.1.1 * q.1.1)).map
          fun idx => 2 * (q.1.2 - min q.1.2 (q.2.getD idx 0)) := by
      funext q; exact encode_hungarianInstOfFlat q.1.1 q.1.2 q.2
    rw [heq]
    have hnn : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1 * q.1.1) encQ encUnary :=
      ComputableInPolyTime.unary_mul.comp (hnU.prod hnU)
    have hrng : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List ℕ => List.range (q.1.1 * q.1.1)) encQ (encList encUnary) :=
      ComputableInPolyTime.range.comp hnn
    have hrngB : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List ℕ => List.range (q.1.1 * q.1.1)) encQ (encList encNat) :=
      ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp hrng).of_enc_eq
        fun _ => by simp
    have hmap : ComputableInPolyTime
        (fun q : (ℕ × ℕ) × List ℕ =>
          (List.range (q.1.1 * q.1.1)).map
            fun idx => 2 * (q.1.2 - min q.1.2 (q.2.getD idx 0)))
        encQ (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hrngB ?_
      have hM' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.1.2)
          (encPair encQ encNat) encNat := hM.comp (ComputableInPolyTime.fst _ _)
      have hW' : ComputableInPolyTime (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.2)
          (encPair encQ encNat) (encList encNat) := hW.comp (ComputableInPolyTime.fst _ _)
      have hget : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => p.1.2.getD p.2 0)
          (encPair encQ encNat) encNat :=
        ComputableInPolyTime.listGetD_binary 0 hW' (ComputableInPolyTime.snd _ _)
      have hmin : ComputableInPolyTime
          (fun p : ((ℕ × ℕ) × List ℕ) × ℕ => min p.1.1.2 (p.1.2.getD p.2 0))
          (encPair encQ encNat) encNat := by
        have hlt := ComputableInPolyTime.binary_le.comp (hM'.prod hget)
        refine (ComputableInPolyTime.ite hlt hM' hget).of_enc_eq fun p => congrArg encNat ?_
        dsimp only [Function.comp_apply]
        by_cases h : p.1.1.2 ≤ p.1.2.getD p.2 0
        · simp only [decide_eq_true h, ↓reduceIte, Nat.min_eq_left h]
        · have hle : p.1.2.getD p.2 0 ≤ p.1.1.2 := Nat.le_of_not_le h
          simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte, Nat.min_eq_right hle]
      have hsub := ComputableInPolyTime.binary_sub' hM' hmin
      exact ComputableInPolyTime.binary_mul.comp ((ComputableInPolyTime.const 2).prod hsub)
    exact ComputableInPolyTime.cons' hnB hmap
  have hcomp_run : minCostProgram.ComputesInTime
      (fun (_ : ℕ) (q : (ℕ × ℕ) × List ℕ) => (hungarianInstOfFlat q.1.1 q.1.2 q.2).encode)
      (fun q _ => hungarianTime q.1.1)
      (fun q w => Fits w (hungarianInstOfFlat q.1.1 q.1.2 q.2).wordBound)
      (fun q => (hungarianInstOfFlat q.1.1 q.1.2 q.2).encodedMinCost) := by
    intro q w hfit _
    exact executes_minCost (hungarianInstOfFlat q.1.1 q.1.2 q.2) hfit
  have htime : PolyBounded (fun q : (ℕ × ℕ) × List ℕ => (encQ q).length)
      (fun q => hungarianTime q.1.1) := by
    have hn_le : ∀ q : (ℕ × ℕ) × List ℕ, q.1.1 ≤ (encQ q).length := by
      intro q
      have hun : (encUnary q.1.1).length = q.1.1 := List.length_replicate
      simp only [encQ, length_encPair, hun]
      omega
    refine PolyBounded.of_forall_le 300 3 fun q => ?_
    unfold hungarianTime
    have h1 := hn_le q
    have h2 : q.1.1 ≤ (encQ q).length + 1 := by omega
    have h3 : 1 ≤ ((encQ q).length + 1) ^ 3 := Nat.one_le_pow 3 _ (Nat.succ_pos _)
    have h4 : q.1.1 ≤ ((encQ q).length + 1) ^ 3 :=
      h2.trans (Nat.le_self_pow (by norm_num) _)
    have h5 : q.1.1 ^ 2 ≤ ((encQ q).length + 1) ^ 3 :=
      (Nat.pow_le_pow_left h2 2).trans (Nat.pow_le_pow_right (Nat.succ_pos _) (by norm_num))
    have h6 : q.1.1 ^ 3 ≤ ((encQ q).length + 1) ^ 3 := Nat.pow_le_pow_left h2 3
    nlinarith
  have hencMinCost : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => (hungarianInstOfFlat q.1.1 q.1.2 q.2).encodedMinCost)
      encQ encNat :=
    hcomp_run.turingComputableInPolyTime_of_width checkedOp_polyTime hwidth
      (fun q => two_pow_width_gt_wordBound q.1.1 q.1.2 q.2)
      (fun q => Instance.inputFits_encode _ (two_pow_width_gt_wordBound q.1.1 q.1.2 q.2))
      hencode htime
  unfold maxWeightMatchingFlat
  have hnM : ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => q.1.1 * q.1.2) encQ encNat :=
    ComputableInPolyTime.binary_mul.comp (hnB.prod hM)
  have hdiv2 : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ => (hungarianInstOfFlat q.1.1 q.1.2 q.2).encodedMinCost / 2)
      encQ encNat :=
    ComputableInPolyTime.binary_div' hencMinCost (ComputableInPolyTime.const 2)
  exact ComputableInPolyTime.binary_sub' hnM hdiv2

end MaxWeightMatching

/-! ### 3. List deduplication and polynomial-time BFS reachability -/

section GraphUtilities

/-- Deduplicate a list of natural numbers preserving membership. -/
def dedupNat (l : List ℕ) : List ℕ :=
  l.eraseDupsBy (fun a b => decide (a = b))

@[simp]
theorem mem_dedupNat {l : List ℕ} {a : ℕ} : a ∈ dedupNat l ↔ a ∈ l :=
  List.mem_eraseDupsBy_eq

theorem nodup_dedupNat (l : List ℕ) : (dedupNat l).Nodup :=
  List.nodup_eraseDupsBy_eq l

theorem length_dedupNat_le (l : List ℕ) : (dedupNat l).length ≤ l.length :=
  (List.eraseDupsBy_sublist l).length_le

theorem computableInPolyTime_dedupNat :
    ComputableInPolyTime dedupNat (encList encNat) (encList encNat) := by
  unfold dedupNat
  have hbeq : ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => (p.1.2 == p.2))
      (encPair (encPair (encList encNat) encNat) encNat) encBool :=
    ComputableInPolyTime.beq
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      (ComputableInPolyTime.snd _ _)
  exact ComputableInPolyTime.eraseDupsByWithInput ComputableInPolyTime.id'
    (hbeq.of_enc_eq fun _ => by simp [beq_eq_decide])

/-- One BFS expansion step on `G`: keep all vertices in `S` and add all declared vertices of `G`
adjacent to some vertex in `S`. -/
def bfsStep (G : Graph) (S : List ℕ) : List ℕ :=
  G.distinctVertices.filter fun v =>
    S.any (fun u => decide (u = v)) || S.any (fun u => G.adjBool u v)

/-- Vertices of `G` reachable from `seeds` in at most `|V(G)|` steps. -/
def bfsReachable (G : Graph) (seeds : List ℕ) : List ℕ :=
  (bfsStep G)^[G.distinctVertices.length + 1] (G.distinctVertices.filter fun v =>
    seeds.any fun u => decide (u = v))

private theorem mem_bfsStep_iff {G : Graph} {S : List ℕ} {v : ℕ} :
    v ∈ bfsStep G S ↔ v ∈ G.vertices ∧
      (v ∈ S ∨ ∃ u ∈ S, G.toSimpleGraph.Adj u v) := by
  simp only [bfsStep, List.mem_filter, Graph.mem_distinctVertices, Bool.or_eq_true,
    List.any_eq_true, decide_eq_true_eq, Graph.adjBool_eq_true_iff]
  constructor
  · rintro ⟨hv, ⟨u, hu, rfl⟩ | ⟨u, hu, hadj⟩⟩
    · exact ⟨hv, Or.inl hu⟩
    · exact ⟨hv, Or.inr ⟨u, hu, hadj⟩⟩
  · rintro ⟨hv, hmem | ⟨u, hu, hadj⟩⟩
    · exact ⟨hv, Or.inl ⟨v, hmem, rfl⟩⟩
    · exact ⟨hv, Or.inr ⟨u, hu, hadj⟩⟩

private theorem mem_iterate_bfsStep_subset_vertices (G : Graph) (seeds : List ℕ) (k : ℕ) :
    ∀ v ∈ (bfsStep G)^[k] (G.distinctVertices.filter fun w =>
      seeds.any fun s => decide (s = w)), v ∈ G.vertices := by
  cases k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, List.mem_filter, Graph.mem_distinctVertices] at hv
    exact hv.1
  | succ k =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    exact (mem_bfsStep_iff.mp hv).1

private theorem mem_iterate_bfsStep_mono (G : Graph) (seeds : List ℕ) {k₁ k₂ : ℕ} (hle : k₁ ≤ k₂)
    {v : ℕ}
    (hv : v ∈ (bfsStep G)^[k₁] (G.distinctVertices.filter fun w =>
      seeds.any fun s => decide (s = w))) :
    v ∈ (bfsStep G)^[k₂] (G.distinctVertices.filter fun w =>
      seeds.any fun s => decide (s = w)) := by
  induction hle with
  | refl => exact hv
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact mem_bfsStep_iff.mpr ⟨mem_iterate_bfsStep_subset_vertices G seeds m v ih, Or.inl ih⟩

private theorem mem_iterate_bfsStep_of_walk {G : Graph} {seeds : List ℕ}
    {u v : {w // w ∈ G.vertices}} (hu : u.1 ∈ seeds) (p : G.induced.Walk u v) :
    v.1 ∈ (bfsStep G)^[p.length] (G.distinctVertices.filter fun w =>
      seeds.any fun s => decide (s = w)) := by
  have hrev : ∀ (k : ℕ) {w : {z // z ∈ G.vertices}} (q : G.induced.Walk u w),
      q.length = k →
      w.1 ∈ (bfsStep G)^[k] (G.distinctVertices.filter fun z =>
        seeds.any fun s => decide (s = z)) := by
    intro k
    induction k with
    | zero =>
      intro w q hlen
      cases q with
      | nil =>
        simp only [Function.iterate_zero, id_eq, List.mem_filter, Graph.mem_distinctVertices,
          List.any_eq_true, decide_eq_true_eq]
        exact ⟨u.2, u.1, hu, rfl⟩
      | cons _ _ => simp at hlen
    | succ k ih =>
      intro w q hlen
      let q' := q.reverse
      cases hq' : q' with
      | nil =>
        have : q.length = 0 := by
          have := congrArg SimpleGraph.Walk.length hq'
          simpa [q'] using this
        omega
      | @cons a b c hadj rest =>
        have hlen_rest : rest.reverse.length = k := by
          have h1 : q'.length = rest.length + 1 := by rw [hq']; rfl
          have h2 : q'.length = q.length := SimpleGraph.Walk.length_reverse q
          rw [SimpleGraph.Walk.length_reverse]
          omega
        have hb_mem := ih rest.reverse hlen_rest
        rw [Function.iterate_succ_apply']
        refine mem_bfsStep_iff.mpr ⟨w.2, Or.inr ⟨b.1, hb_mem, ?_⟩⟩
        exact Graph.induced_adj.mp hadj.symm
  exact hrev p.length p rfl

private theorem reachable_of_mem_iterate_bfsStep (G : Graph) (seeds : List ℕ) (k : ℕ) :
    ∀ v ∈ (bfsStep G)^[k] (G.distinctVertices.filter fun w =>
      seeds.any fun s => decide (s = w)),
      ∃ hv : v ∈ G.vertices, ∃ u : {w // w ∈ G.vertices}, u.1 ∈ seeds ∧
        G.induced.Reachable u ⟨v, hv⟩ := by
  induction k with
  | zero =>
    intro v hv
    simp only [Function.iterate_zero, id_eq, List.mem_filter, Graph.mem_distinctVertices,
      List.any_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hvG, s, hs, rfl⟩ := hv
    exact ⟨hvG, ⟨s, hvG⟩, hs, SimpleGraph.Reachable.refl _⟩
  | succ k ih =>
    intro v hv
    rw [Function.iterate_succ_apply'] at hv
    obtain ⟨hvG, hmem | ⟨w, hw, hadj⟩⟩ := mem_bfsStep_iff.mp hv
    · exact ih v hmem
    · obtain ⟨hwG, u, hu, hreach⟩ := ih w hw
      exact ⟨hvG, u, hu, hreach.trans (SimpleGraph.Adj.reachable (Graph.induced_adj.mpr hadj))⟩

/-- **Exact characterization of `bfsReachable`**: `v ∈ bfsReachable G seeds` iff `v ∈ G.vertices`
and `v` is reachable in `G.induced` from some vertex in `seeds ∩ G.vertices`. -/
theorem mem_bfsReachable_iff {G : Graph} {seeds : List ℕ} {v : ℕ} :
    v ∈ bfsReachable G seeds ↔
      ∃ hv : v ∈ G.vertices, ∃ u : {w // w ∈ G.vertices}, u.1 ∈ seeds ∧
        G.induced.Reachable u ⟨v, hv⟩ := by
  constructor
  · exact reachable_of_mem_iterate_bfsStep G seeds (G.distinctVertices.length + 1) v
  · rintro ⟨hv, u, hu, hreach⟩
    obtain ⟨p⟩ := hreach
    let q := p.toPath
    have hlen : q.1.length ≤ G.distinctVertices.length := by
      have hcard : q.1.support.length ≤ Fintype.card {w // w ∈ G.vertices} := by
        rw [← List.toFinset_card_of_nodup q.2.support_nodup]
        exact Finset.card_le_univ _
      rw [SimpleGraph.Walk.length_support, Graph.card_vertexSubtype,
        ← Graph.length_distinctVertices] at hcard
      omega
    exact mem_iterate_bfsStep_mono G seeds (by omega) (mem_iterate_bfsStep_of_walk hu q.1)

theorem nodup_bfsReachable (G : Graph) (seeds : List ℕ) : (bfsReachable G seeds).Nodup := by
  unfold bfsReachable
  rw [Function.iterate_succ_apply']
  exact G.nodup_distinctVertices.filter _

theorem computableInPolyTime_bfsReachable :
    ComputableInPolyTime (fun p : Graph × List ℕ => bfsReachable p.1 p.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
  unfold bfsReachable
  have hinit : ComputableInPolyTime
      (fun p : Graph × List ℕ =>
        p.1.distinctVertices.filter fun v => p.2.any fun u => decide (u = v))
      (encPair encGraph (encList encNat)) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)) ?_
    refine ComputableInPolyTime.anyWithInput
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
    have hbeq : ComputableInPolyTime
        (fun r : ((Graph × List ℕ) × ℕ) × ℕ => (r.2 == r.1.2))
        (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool :=
      ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact hbeq.of_enc_eq fun _ => by simp [beq_eq_decide]
  have hstep : ComputableInPolyTime (fun q : Graph × List ℕ => bfsStep q.1 q.2)
      (encPair encGraph (encList encNat)) (encList encNat) := by
    unfold bfsStep
    refine ComputableInPolyTime.filterWithInput
      (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)) ?_
    have h1 : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ℕ => r.1.2.any fun u => decide (u = r.2))
        (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
      have hbeq : ComputableInPolyTime
          (fun r : ((Graph × List ℕ) × ℕ) × ℕ => (r.2 == r.1.2))
          (encPair (encPair (encPair encGraph (encList encNat)) encNat) encNat) encBool :=
        ComputableInPolyTime.beq (ComputableInPolyTime.snd _ _)
          ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
      exact hbeq.of_enc_eq fun _ => by simp [beq_eq_decide]
    have h2 : ComputableInPolyTime
        (fun r : (Graph × List ℕ) × ℕ => r.1.2.any fun u => r.1.1.adjBool u r.2)
        (encPair (encPair encGraph (encList encNat)) encNat) encBool := by
      refine ComputableInPolyTime.anyWithInput
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)) ?_
      exact Graph.computableInPolyTime_adjBool_comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _)
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.bool_or.comp (h1.prod h2)
  have hsteps : ComputableInPolyTime
      (fun p : Graph × List ℕ => p.1.distinctVertices.length + 1)
      (encPair encGraph (encList encNat)) encUnary :=
    ComputableInPolyTime.unary_succ.comp
      ((ComputableInPolyTime.length_list encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)))
  have hV : ComputableInPolyTime (fun p : Graph × List ℕ => p.1.distinctVertices)
      (encPair encGraph (encList encNat)) (encList encNat) :=
    Graph.computableInPolyTime_distinctVertices.comp (ComputableInPolyTime.fst _ _)
  refine ComputableInPolyTime.iterateWith (ComputableInPolyTime.fst _ _) hsteps hinit hstep
    hV.polyBounded_length fun p j _ => ?_
  cases j with
  | zero =>
    exact length_encList_sublist encNat List.filter_sublist
  | succ k =>
    rw [Function.iterate_succ_apply']
    exact length_encList_sublist encNat List.filter_sublist

end GraphUtilities

/-! ### 4. Budgeted minimum vertex cover search -/

section BudgetedVertexCover

private def branchCoverAt (G : Graph) (d i : ℕ) : List ℕ :=
  VertexCover.foldBranch G ((List.range d).map i.testBit)

/-- Search for a vertex cover of `G` of size at most `d` using unary budget `B` (checking
`i < min B (2 ^ d)`). Returns the first valid deduplicated cover found, or `none`. -/
def findVertexCoverAtSize (G : Graph) (d B : ℕ) : Option (List ℕ) :=
  let lim := min B (2 ^ d)
  let hits := (List.range lim).filter fun i => VertexCover.isCover G (branchCoverAt G d i)
  if hits.isEmpty then none
  else some (dedupNat (branchCoverAt G d (hits.headD 0)))

/-- Search for a vertex cover of `G` of minimum size `d ≤ min |V(G)| (Nat.log 2 B)` within unary
budget `B`. -/
def findVertexCoverInBudget (G : Graph) (B : ℕ) : Option (List ℕ) :=
  let maxD := min G.distinctVertices.length (Nat.log 2 B)
  let cands := (List.range (maxD + 1)).filter fun d => (findVertexCoverAtSize G d B).isSome
  if cands.isEmpty then none
  else findVertexCoverAtSize G (cands.headD 0) B

private theorem mem_of_mem_branchStep_local (G : Graph) (C : List ℕ) (b : Bool)
    (hC : ∀ v ∈ C, v ∈ G.vertices) : ∀ v ∈ VertexCover.branchStep G C b, v ∈ G.vertices := by
  intro v hv
  cases hcov : VertexCover.isCover G C with
  | true =>
    simp only [VertexCover.branchStep, hcov, ↓reduceIte] at hv
    exact hC v hv
  | false =>
    simp only [VertexCover.branchStep, hcov, Bool.false_eq_true, ↓reduceIte, List.mem_cons] at hv
    rcases hv with rfl | htail
    · have hne : VertexCover.uncoveredEdges G C ≠ [] := by
        intro hemp; rw [VertexCover.isCover, hemp] at hcov; simp at hcov
      cases hu : VertexCover.uncoveredEdges G C with
      | nil => exact absurd hu hne
      | cons e es =>
        have he : e ∈ VertexCover.uncoveredEdges G C := by rw [hu]; exact List.mem_cons_self
        obtain ⟨_, he1, he2, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.mp he
        simp only [List.headD_cons]
        cases b <;> assumption
    · exact hC v htail

private theorem mem_of_mem_branchCoverAt (G : Graph) (d i : ℕ) :
    ∀ v ∈ branchCoverAt G d i, v ∈ G.vertices := by
  unfold branchCoverAt VertexCover.foldBranch
  suffices h : ∀ (bs : List Bool), ∀ v ∈ bs.foldl (VertexCover.branchStep G) [], v ∈ G.vertices from
    h _
  intro bs
  induction bs using List.reverseRecOn with
  | nil => simp
  | append_singleton bs b ih =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact mem_of_mem_branchStep_local G _ b ih

private theorem length_branchCoverAt_le (G : Graph) (d i : ℕ) :
    (branchCoverAt G d i).length ≤ d := by
  unfold branchCoverAt VertexCover.foldBranch
  have h : ∀ (bs : List Bool), (bs.foldl (VertexCover.branchStep G) []).length ≤ bs.length := by
    intro bs
    induction bs using List.reverseRecOn with
    | nil => simp
    | append_singleton bs b ih =>
      rw [List.foldl_append, List.foldl_cons, List.foldl_nil, List.length_append,
        List.length_singleton]
      cases hcov : VertexCover.isCover G (bs.foldl (VertexCover.branchStep G) []) with
      | true => simp [VertexCover.branchStep, hcov]; omega
      | false => simp [VertexCover.branchStep, hcov]; omega
  exact (h _).trans (by simp)

/-- Soundness of `findVertexCoverInBudget`: any returned list `X` is a nodup vertex cover of
declared vertices of `G`. -/
theorem findVertexCoverInBudget_sound {G : Graph} {B : ℕ} {X : List ℕ}
    (h : findVertexCoverInBudget G B = some X) :
    X.Nodup ∧ (∀ v ∈ X, v ∈ G.vertices) ∧
      (∀ u ∈ G.vertices, ∀ v ∈ G.vertices, G.toSimpleGraph.Adj u v → u ∈ X ∨ v ∈ X) := by
  unfold findVertexCoverInBudget at h
  dsimp only at h
  set maxD := min G.distinctVertices.length (Nat.log 2 B)
  set cands := (List.range (maxD + 1)).filter fun d => (findVertexCoverAtSize G d B).isSome
  cases hc : cands.isEmpty with
  | true => rw [hc] at h; simp at h
  | false =>
    rw [hc] at h
    have h1 : findVertexCoverAtSize G (cands.headD 0) B = some X := by
      simpa only [Bool.false_eq_true, ↓reduceIte] using h
    set d := cands.headD 0
    unfold findVertexCoverAtSize at h1
    dsimp only at h1
    set hits := (List.range (min B (2 ^ d))).filter fun i =>
      VertexCover.isCover G (branchCoverAt G d i)
    cases hh : hits.isEmpty with
    | true => rw [hh] at h1; simp at h1
    | false =>
      rw [hh] at h1
      have h2 : dedupNat (branchCoverAt G d (hits.headD 0)) = X :=
        Option.some.inj (by simpa only [Bool.false_eq_true, ↓reduceIte] using h1)
      subst h2
      have hhead : hits.headD 0 ∈ hits := by
        cases hcons : hits with
        | nil => simp [hcons] at hh
        | cons a t => simp
      have hcov := (List.mem_filter.mp hhead).2
      refine ⟨nodup_dedupNat _, fun v hv => mem_of_mem_branchCoverAt G d _ v (mem_dedupNat.mp hv),
        fun u hu v hv hadj => ?_⟩
      rcases VertexCover.isCover_eq_true_iff.mp hcov u hu v hv hadj with hu' | hv'
      · exact Or.inl (mem_dedupNat.mpr hu')
      · exact Or.inr (mem_dedupNat.mpr hv')

/-- Completeness of `findVertexCoverInBudget`: once `2 ^ G.vertexCoverNum ≤ B`, the search returns
a minimum-size vertex cover (`X.length ≤ G.vertexCoverNum`). -/
theorem findVertexCoverInBudget_complete {G : Graph} {B : ℕ}
    (hB : 2 ^ G.vertexCoverNum ≤ B) :
    ∃ X : List ℕ, findVertexCoverInBudget G B = some X ∧ X.length ≤ G.vertexCoverNum := by
  set τ := G.vertexCoverNum
  have hmem : (⟨G, τ⟩ : VertexCoverInstance) ∈ VertexCover := G.vertexCoverNum_mem_VertexCover
  obtain ⟨hτ_le, S, hSV, hScov, hScard⟩ := mem_VertexCover_iff_exists_card_le.mp hmem
  have hτ_le' : τ ≤ G.distinctVertices.length := by
    rwa [Graph.length_distinctVertices]
  have hτ_log : τ ≤ Nat.log 2 B :=
    Nat.le_log_of_pow_le (by norm_num) hB
  have hhit_τ : (findVertexCoverAtSize G τ B).isSome = true := by
    obtain ⟨i, hi, hcov⟩ :=
      (VertexCover.exists_lt_two_pow_isCover_foldBranch G τ).mp ⟨S, hSV, hScov, hScard⟩
    unfold findVertexCoverAtSize
    dsimp only
    have hmin : min B (2 ^ τ) = 2 ^ τ := Nat.min_eq_right hB
    have hne : ((List.range (min B (2 ^ τ))).filter fun j =>
        VertexCover.isCover G (branchCoverAt G τ j)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff]
      refine List.ne_nil_of_mem (a := i) ?_
      rw [List.mem_filter, List.mem_range, hmin]
      exact ⟨hi, hcov⟩
    simp [hne]
  unfold findVertexCoverInBudget
  dsimp only
  set maxD := min G.distinctVertices.length (Nat.log 2 B)
  have hτ_maxD : τ ≤ maxD := le_min hτ_le' hτ_log
  set cands := (List.range (maxD + 1)).filter fun d => (findVertexCoverAtSize G d B).isSome
  have hτ_mem : τ ∈ cands := by
    rw [List.mem_filter, List.mem_range]
    exact ⟨Nat.lt_succ_of_le hτ_maxD, hhit_τ⟩
  have hne_cands : cands.isEmpty = false :=
    List.isEmpty_eq_false_iff.mpr (List.ne_nil_of_mem hτ_mem)
  simp only [hne_cands, Bool.false_eq_true, ↓reduceIte]
  have hsorted : cands.Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  cases hc : cands with
  | nil => exact absurd (hc ▸ hτ_mem) List.not_mem_nil
  | cons d₀ rest =>
    simp only [List.headD_cons]
    have hd₀_mem : d₀ ∈ cands := by rw [hc]; exact List.mem_cons_self
    have hd₀_some : (findVertexCoverAtSize G d₀ B).isSome = true := (List.mem_filter.mp hd₀_mem).2
    have hd₀_le : d₀ ≤ τ := by
      rw [hc, List.pairwise_cons] at hsorted
      have hτ_in : τ ∈ d₀ :: rest := hc ▸ hτ_mem
      rcases List.mem_cons.mp hτ_in with rfl | hrest
      · exact le_rfl
      · exact (hsorted.1 τ hrest).le
    obtain ⟨X, hX⟩ := Option.isSome_iff_exists.mp hd₀_some
    refine ⟨X, hX, ?_⟩
    unfold findVertexCoverAtSize at hX
    dsimp only at hX
    set hits := (List.range (min B (2 ^ d₀))).filter fun i =>
      VertexCover.isCover G (branchCoverAt G d₀ i)
    cases hh : hits.isEmpty with
    | true => rw [hh] at hX; simp at hX
    | false =>
      rw [hh] at hX
      have hX' : dedupNat (branchCoverAt G d₀ (hits.headD 0)) = X :=
        Option.some.inj (by simpa only [Bool.false_eq_true, ↓reduceIte] using hX)
      subst hX'
      exact (length_dedupNat_le _).trans ((length_branchCoverAt_le G d₀ _).trans hd₀_le)

private theorem computableInPolyTime_branchCoverAt :
    ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => branchCoverAt q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encUnary) encNat) (encList encNat) := by
  let encS : (Graph × ℕ) × ℕ ↪ List Bool := encPair (encPair encGraph encUnary) encNat
  have hG : ComputableInPolyTime (fun s : (Graph × ℕ) × ℕ => s.1.1) encS encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hd : ComputableInPolyTime (fun s : (Graph × ℕ) × ℕ => s.1.2) encS encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hi : ComputableInPolyTime (fun s : (Graph × ℕ) × ℕ => s.2) encS encNat :=
    ComputableInPolyTime.snd _ _
  have hbits : ComputableInPolyTime
      (fun s : (Graph × ℕ) × ℕ => (List.range s.1.2).map s.2.testBit)
      encS (encList encBool) := by
    have heq : (fun s : (Graph × ℕ) × ℕ => (List.range s.1.2).map s.2.testBit) =
        fun s => (List.range s.1.2).map fun j => (encNat s.2).getD j false := by
      funext s
      congr 1 with j : 1
      rw [Nat.testBit_eq_inth]; rfl
    rw [heq]
    exact ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hd)
      (ComputableInPolyTime.bitsGetDWithInput
        ((ComputableInPolyTime.of_eq (f := encNat) (encIn := encNat) (encOut := encBits)
          fun _ => rfl).comp (hi.comp (ComputableInPolyTime.fst _ _)))
        (ComputableInPolyTime.snd _ _) false)
  have hgrowth : PolyBounded (fun s : (Graph × ℕ) × ℕ => (encS s).length)
      (fun s => 2 * (encGraph s.1.1).length + 2) :=
    ((PolyBounded.const 2).mul hG.polyBounded_length).add (.const 2)
  refine ComputableInPolyTime.foldlWith_of_bounded_growth hG hbits (ComputableInPolyTime.const [])
    VertexCover.computableInPolyTime_branchStep hgrowth fun s C b _ => ?_
  cases hcov : VertexCover.isCover s.1.1 C with
  | true =>
    simp only [VertexCover.branchStep, hcov, ↓reduceIte]; omega
  | false =>
    simp only [VertexCover.branchStep, hcov, Bool.false_eq_true, ↓reduceIte]
    have hne : VertexCover.uncoveredEdges s.1.1 C ≠ [] := by
      intro hemp; rw [VertexCover.isCover, hemp] at hcov; simp at hcov
    cases hu : VertexCover.uncoveredEdges s.1.1 C with
    | nil => exact absurd hu hne
    | cons e es =>
      have he : e ∈ VertexCover.uncoveredEdges s.1.1 C := by rw [hu]; exact List.mem_cons_self
      obtain ⟨_, he1, he2, _, _, _⟩ := VertexCover.mem_uncoveredEdges_iff.mp he
      have hw : (if b then e.2 else e.1) ∈ s.1.1.vertices := by cases b <;> assumption
      have hlen : (encNat (if b then e.2 else e.1)).length ≤ (encGraph s.1.1).length := by
        calc (encNat (if b then e.2 else e.1)).length
            ≤ (encList encNat s.1.1.vertices).length := length_le_encList_of_mem encNat hw
          _ ≤ (encGraph s.1.1).length := by
            rw [encGraph_apply, length_encPair]; dsimp only; omega
      simp only [List.headD_cons, encList_cons, List.length_append, length_frame]
      omega

private theorem computableInPolyTime_findVertexCoverAtSize :
    ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => findVertexCoverAtSize q.1.1 q.1.2 q.2)
      (encPair (encPair encGraph encUnary) encUnary) (encOption (encList encNat)) := by
  unfold findVertexCoverAtSize
  have hG : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.1)
      (encPair (encPair encGraph encUnary) encUnary) encGraph :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hd : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hB : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => q.2)
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    ComputableInPolyTime.snd _ _
  have hpow : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => 2 ^ q.1.2)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    ComputableInPolyTime.binary_two_pow.comp hd
  have hlim : ComputableInPolyTime (fun q : (Graph × ℕ) × ℕ => min q.2 (2 ^ q.1.2))
      (encPair (encPair encGraph encUnary) encUnary) encUnary :=
    ComputableInPolyTime.binary_min_unary' hB hpow
  have hrng : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ => List.range (min q.2 (2 ^ q.1.2)))
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hlim)).of_enc_eq fun _ => by simp
  have hhits : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        (List.range (min q.2 (2 ^ q.1.2))).filter fun i =>
          VertexCover.isCover q.1.1 (branchCoverAt q.1.1 q.1.2 i))
      (encPair (encPair encGraph encUnary) encUnary) (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hrng ?_
    have hG' : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => r.1.1.1)
        (encPair (encPair (encPair encGraph encUnary) encUnary) encNat) encGraph :=
      hG.comp (ComputableInPolyTime.fst _ _)
    have hGd' : ComputableInPolyTime (fun r : ((Graph × ℕ) × ℕ) × ℕ => (r.1.1, r.2))
        (encPair (encPair (encPair encGraph encUnary) encUnary) encNat)
        (encPair (encPair encGraph encUnary) encNat) :=
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)
    exact VertexCover.computableInPolyTime_isCover.comp
      (hG'.prod (computableInPolyTime_branchCoverAt.comp hGd'))
  have hemp : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        ((List.range (min q.2 (2 ^ q.1.2))).filter fun i =>
          VertexCover.isCover q.1.1 (branchCoverAt q.1.1 q.1.2 i)).isEmpty)
      (encPair (encPair encGraph encUnary) encUnary) encBool :=
    (ComputableInPolyTime.listIsEmpty (encA := encNat) (encL := encList encNat)).comp hhits
  have hhead : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        ((List.range (min q.2 (2 ^ q.1.2))).filter fun i =>
          VertexCover.isCover q.1.1 (branchCoverAt q.1.1 q.1.2 i)).headD 0)
      (encPair (encPair encGraph encUnary) encUnary) encNat :=
    (ComputableInPolyTime.headD 0).comp hhits
  have hcov : ComputableInPolyTime
      (fun q : (Graph × ℕ) × ℕ =>
        some (dedupNat (branchCoverAt q.1.1 q.1.2
          (((List.range (min q.2 (2 ^ q.1.2))).filter fun i =>
            VertexCover.isCover q.1.1 (branchCoverAt q.1.1 q.1.2 i)).headD 0))))
      (encPair (encPair encGraph encUnary) encUnary) (encOption (encList encNat)) :=
    (ComputableInPolyTime.optionSome _).comp
      (computableInPolyTime_dedupNat.comp
        (computableInPolyTime_branchCoverAt.comp
          ((ComputableInPolyTime.fst _ _).prod hhead)))
  exact ComputableInPolyTime.ite hemp (ComputableInPolyTime.const none) hcov

/-- **`findVertexCoverInBudget` is computable in polynomial time** when `B` is given in unary. -/
theorem computableInPolyTime_findVertexCoverInBudget :
    ComputableInPolyTime (fun p : Graph × ℕ => findVertexCoverInBudget p.1 p.2)
      (encPair encGraph encUnary) (encOption (encList encNat)) := by
  unfold findVertexCoverInBudget
  have hG : ComputableInPolyTime (fun p : Graph × ℕ => p.1)
      (encPair encGraph encUnary) encGraph := ComputableInPolyTime.fst _ _
  have hB : ComputableInPolyTime (fun p : Graph × ℕ => p.2)
      (encPair encGraph encUnary) encUnary := ComputableInPolyTime.snd _ _
  have hnU : ComputableInPolyTime (fun p : Graph × ℕ => p.1.distinctVertices.length)
      (encPair encGraph encUnary) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hG)
  have hlog : ComputableInPolyTime (fun p : Graph × ℕ => Nat.log 2 p.2)
      (encPair encGraph encUnary) encUnary :=
    ComputableInPolyTime.unary_log_two.comp hB
  have hmaxD : ComputableInPolyTime
      (fun p : Graph × ℕ => min p.1.distinctVertices.length (Nat.log 2 p.2))
      (encPair encGraph encUnary) encUnary :=
    ComputableInPolyTime.binary_min_unary' hnU
      (ComputableInPolyTime.unary_to_binary.comp hlog)
  have hrng : ComputableInPolyTime
      (fun p : Graph × ℕ => List.range (min p.1.distinctVertices.length (Nat.log 2 p.2) + 1))
      (encPair encGraph encUnary) (encList encUnary) :=
    ComputableInPolyTime.range.comp (ComputableInPolyTime.unary_succ.comp hmaxD)
  have hcands : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        (List.range (min p.1.distinctVertices.length (Nat.log 2 p.2) + 1)).filter fun d =>
          (findVertexCoverAtSize p.1 d p.2).isSome)
      (encPair encGraph encUnary) (encList encUnary) := by
    have harg : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ => ((r.1.1, r.2), r.1.2))
        (encPair (encPair encGraph encUnary) encUnary)
        (encPair (encPair encGraph encUnary) encUnary) :=
      (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
        (ComputableInPolyTime.snd _ _)).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
    have hval : ComputableInPolyTime
        (fun r : (Graph × ℕ) × ℕ => findVertexCoverAtSize r.1.1 r.2 r.1.2)
        (encPair (encPair encGraph encUnary) encUnary) (encOption (encList encNat)) :=
      (computableInPolyTime_findVertexCoverAtSize.comp harg).of_enc_eq fun _ => rfl
    exact ComputableInPolyTime.filterWithInput hrng
      (ComputableInPolyTime.optionIsSome (encB := encList encNat) hval)
  have hemp : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range (min p.1.distinctVertices.length (Nat.log 2 p.2) + 1)).filter fun d =>
          (findVertexCoverAtSize p.1 d p.2).isSome).isEmpty)
      (encPair encGraph encUnary) encBool :=
    (ComputableInPolyTime.listIsEmpty (encA := encUnary) (encL := encList encUnary)).comp hcands
  have hhead : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        ((List.range (min p.1.distinctVertices.length (Nat.log 2 p.2) + 1)).filter fun d =>
          (findVertexCoverAtSize p.1 d p.2).isSome).headD 0)
      (encPair encGraph encUnary) encUnary :=
    (ComputableInPolyTime.headD 0).comp hcands
  have hres : ComputableInPolyTime
      (fun p : Graph × ℕ =>
        findVertexCoverAtSize p.1
          (((List.range (min p.1.distinctVertices.length (Nat.log 2 p.2) + 1)).filter fun d =>
            (findVertexCoverAtSize p.1 d p.2).isSome).headD 0) p.2)
      (encPair encGraph encUnary) (encOption (encList encNat)) :=
    (computableInPolyTime_findVertexCoverAtSize.comp ((hG.prod hhead).prod hB)).of_enc_eq
      fun _ => rfl
  exact (ComputableInPolyTime.ite hemp (ComputableInPolyTime.const none) hres).of_enc_eq
    fun _ => rfl

end BudgetedVertexCover

end Papers.arxiv_1708_03853
