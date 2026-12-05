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

public import CslibFrontier.Computability.Complexity.Parameterized.Compression
public import Papers.arxiv_1706_07851.AndCrossComp
public import Papers.arxiv_1706_07851.FlowChain
public import Papers.arxiv_1706_07851.FlowHardness
public import Papers.arxiv_1706_07851.FlowNP

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Perm.Basic

/-!
# Kernelization Lower Bounds for Flow Decomposition Problems (Theorem 10, Corollary 11)

This module formalizes Section 5's kernelization lower bounds (`main.tex:986-1047`) of
arXiv:1706.07851 via an AND-cross-composition from the `NP`-complete problem `UKFR {1, 2, 4}`
(Lemma 8, `FlowHardness.lean`):

* `weightMultisetEquiv`: the polynomial equivalence relation `\mathcal{R}_w` identifying
  `{1, 2, 4}`-`k`-Flow Routing instances with the same prescribed weight multiset.
* `chainUKFRDAG`, `chainUKFRToKFD`, `chainUKFRToUKFR`: chaining `ℓ` instances `(G_1, ..., G_ℓ)`
  with a final `k`-parallel-arc gadget `G_{ℓ+1}` carrying the canonical weight multiset
  `(1^{c₁}, 2^{c₂}, 4^{c₄})`, forcing any `≤ k` decomposition to use `k` paths with those weights.
* **Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-1038`)**: `KFD_no_poly_kernel`,
  `KFD_no_poly_kernel_of_PH_ne_SigmaP_three` (`k`-FD admits no polynomial kernel unless
  `NP ⊆ coNP/poly` and `PH = Σ₃`).
* **Corollary 11 (`main.tex:1044-1047`)**: `UKFD_no_poly_kernel`, `UKFD_unary_no_poly_kernel`,
  `UKFR_no_poly_kernel` (for any weight universe `U ⊇ {1, 2, 4}`, neither `U`-`k`FD nor `U`-`k`FR
  admits a polynomial kernel unless `NP ⊆ coNP/poly` and `PH = Σ₃`).
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Cslib Cslib.Complexity Turing.MultiTapeTM ComputableInPolyTime

/-! ### Weight-multiset equivalence relation and canonical weight lists -/

/-- Check that `ws` is a nonempty list of weights in `{1, 2, 4}`. -/
@[expose] def isValid124Weights (ws : List ℕ) : Bool :=
  decide (0 < ws.length) && ws.all fun w => decide (w = 1) || decide (w = 2) || decide (w = 4)

/-- Canonical `{1, 2, 4}` weight list having the same counts of `1`, `2`, `4` as `ws`. -/
@[expose] def canonWeights (ws : List ℕ) : List ℕ :=
  List.replicate (ws.count 1) 1 ++ List.replicate (ws.count 2) 2 ++ List.replicate (ws.count 4) 4

/-- Polynomial-size unary key encoding the `{1, 2, 4}` weight multiset (`0` if invalid). -/
@[expose] def weightMultisetKey (x : UKFRInstance) : ℕ :=
  if isValid124Weights x.weights then
    1 + Nat.pair (x.weights.count 1) (Nat.pair (x.weights.count 2) (x.weights.count 4))
  else 0

/-- Polynomial equivalence relation `\mathcal{R}_w` (`main.tex:991-995`) identifying valid
`{1, 2, 4}` instances with identical weight multisets. -/
@[expose] def weightMultisetEquiv (p : UKFRInstance × UKFRInstance) : Bool :=
  decide (weightMultisetKey p.1 = weightMultisetKey p.2)

private lemma isValid124Weights_iff (ws : List ℕ) :
    isValid124Weights ws = true ↔
      0 < ws.length ∧ ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ) := by
  simp [isValid124Weights, Set.mem_insert_iff, Set.mem_singleton_iff, or_assoc]

private lemma perm_canonWeights {ws : List ℕ} (h : ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ)) :
    ws.Perm (canonWeights ws) := by
  rw [List.perm_iff_count]
  intro a
  simp only [canonWeights, List.count_append, List.count_replicate]
  by_cases h1 : a = 1
  · subst h1; simp
  · by_cases h2 : a = 2
    · subst h2; simp
    · by_cases h4 : a = 4
      · subst h4; simp
      · have hnot : a ∉ ws := fun ha => by
          rcases h a ha with rfl | rfl | rfl <;> contradiction
        simp [List.count_eq_zero.2 hnot, Ne.symm h1, Ne.symm h2, Ne.symm h4]

private lemma canonWeights_length {ws : List ℕ} (h : ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ)) :
    (canonWeights ws).length = ws.length :=
  (perm_canonWeights h).length_eq.symm

private lemma canonWeights_sum {ws : List ℕ} (h : ∀ w ∈ ws, w ∈ ({1, 2, 4} : Set ℕ)) :
    (canonWeights ws).sum = ws.sum :=
  (perm_canonWeights h).sum_eq.symm

private lemma canonWeights_mem {ws : List ℕ} {w : ℕ} (hw : w ∈ canonWeights ws) :
    w ∈ ({1, 2, 4} : Set ℕ) := by
  simp only [canonWeights, List.mem_append, List.mem_replicate] at hw
  rcases hw with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> simp

private lemma canonWeights_pos {ws : List ℕ} {w : ℕ} (hw : w ∈ canonWeights ws) : 0 < w := by
  rcases canonWeights_mem hw with rfl | rfl | rfl <;> omega

private lemma exists_equiv_of_perm {α : Type*} {l₁ l₂ : List α} (h : l₁.Perm l₂) :
    ∃ e : Fin l₁.length ≃ Fin l₂.length, ∀ i : Fin l₁.length, l₂[(e i).val] = l₁[i.val] := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
  | @cons x l₁ l₂ _ ih =>
    obtain ⟨e, he⟩ := ih
    let fwd : Fin (x :: l₁).length → Fin (x :: l₂).length := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
      | ⟨k + 1, hi⟩ =>
        ⟨(e ⟨k, Nat.lt_of_succ_lt_succ hi⟩).val + 1, Nat.succ_lt_succ (e _).isLt⟩
    let inv : Fin (x :: l₂).length → Fin (x :: l₁).length := fun j =>
      match j with
      | ⟨0, _⟩ => ⟨0, Nat.succ_pos _⟩
      | ⟨k + 1, hj⟩ =>
        ⟨(e.symm ⟨k, Nat.lt_of_succ_lt_succ hj⟩).val + 1, Nat.succ_lt_succ (e.symm _).isLt⟩
    refine ⟨⟨fwd, inv, fun i => ?_, fun j => ?_⟩, fun i => ?_⟩
    · rcases i with ⟨_ | k, hi⟩
      · rfl
      · exact Fin.ext (by simp [fwd, inv])
    · rcases j with ⟨_ | k, hj⟩
      · rfl
      · exact Fin.ext (by simp [fwd, inv])
    · rcases i with ⟨_ | k, hi⟩
      · rfl
      · exact he ⟨k, Nat.lt_of_succ_lt_succ hi⟩
  | swap x y l =>
    let fwd : Fin (y :: x :: l).length → Fin (x :: y :: l).length := fun i =>
      match i with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨1, _⟩ => ⟨0, by simp⟩
      | ⟨k + 2, hi⟩ => ⟨k + 2, hi⟩
    let inv : Fin (x :: y :: l).length → Fin (y :: x :: l).length := fun j =>
      match j with
      | ⟨0, _⟩ => ⟨1, by simp⟩
      | ⟨1, _⟩ => ⟨0, by simp⟩
      | ⟨k + 2, hj⟩ => ⟨k + 2, hj⟩
    refine ⟨⟨fwd, inv, fun i => ?_, fun j => ?_⟩, fun i => ?_⟩
    · rcases i with ⟨_ | _ | k, hi⟩ <;> rfl
    · rcases j with ⟨_ | _ | k, hj⟩ <;> rfl
    · rcases i with ⟨_ | _ | k, hi⟩ <;> rfl
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨e₁, he₁⟩ := ih₁
    obtain ⟨e₂, he₂⟩ := ih₂
    exact ⟨e₁.trans e₂, fun i => (he₂ (e₁ i)).trans (he₁ i)⟩

private lemma weightMultisetEquiv_counts {x y : UKFRInstance}
    (hxy : weightMultisetEquiv (x, y) = true) (hx : isValid124Weights x.weights = true) :
    isValid124Weights y.weights = true ∧
      x.weights.count 1 = y.weights.count 1 ∧
      x.weights.count 2 = y.weights.count 2 ∧
      x.weights.count 4 = y.weights.count 4 := by
  simp only [weightMultisetEquiv, decide_eq_true_eq, weightMultisetKey, hx, ↓reduceIte] at hxy
  cases hy : isValid124Weights y.weights
  · simp [hy] at hxy
  · simp only [hy, ↓reduceIte, Nat.add_left_cancel_iff] at hxy
    have h1 := (Nat.pair_eq_pair.1 hxy)
    have h2 := (Nat.pair_eq_pair.1 h1.2)
    exact ⟨rfl, h1.1, h2.1, h2.2⟩

private lemma cpoly_count_nat (c : ℕ) :
    ComputableInPolyTime (fun ws : List ℕ => ws.count c) (encList encNat) encUnary := by
  have hfilt : ComputableInPolyTime (fun ws : List ℕ => ws.filter fun w => decide (w = c))
      (encList encNat) (encList encNat) :=
    filterWithInput id' (decide_eq' (snd (encList encNat) encNat) (const c))
  refine ((length_list encNat).comp hfilt).of_enc_eq fun ws => congrArg encUnary ?_
  rw [List.count_eq_countP, List.countP_eq_length_filter]
  congr 1

private lemma cpoly_isValid124Weights :
    ComputableInPolyTime isValid124Weights (encList encNat) encBool := by
  unfold isValid124Weights
  have hpos : ComputableInPolyTime (fun ws : List ℕ => decide (0 < ws.length))
      (encList encNat) encBool := unary_lt' (const 0) (length_list encNat)
  have hall : ComputableInPolyTime
      (fun ws : List ℕ => ws.all fun w => decide (w = 1) || decide (w = 2) || decide (w = 4))
      (encList encNat) encBool := by
    apply allWithInput id'
    have hw := snd (encList encNat) encNat
    exact bool_or.comp ((bool_or.comp ((decide_eq' hw (const 1)).prod
      (decide_eq' hw (const 2)))).prod (decide_eq' hw (const 4)))
  exact bool_and' hpos hall

private lemma cpoly_weightMultisetKey :
    ComputableInPolyTime weightMultisetKey encUKFR encUnary := by
  unfold weightMultisetKey
  have hws : ComputableInPolyTime UKFRInstance.weights encUKFR (encList encNat) :=
    computableInPolyTime_UKFR_weights
  have hval := cpoly_isValid124Weights.comp hws
  have hc1 := (cpoly_count_nat 1).comp hws
  have hc2 := (cpoly_count_nat 2).comp hws
  have hc4 := (cpoly_count_nat 4).comp hws
  have hpair := unary_add' (const 1) (unary_pair.comp (hc1.prod (unary_pair.comp (hc2.prod hc4))))
  exact hval.ite hpair (const 0)

/-- `\mathcal{R}_w` (`weightMultisetEquiv`) is a polynomial equivalence relation
(`main.tex:991-995`). -/
theorem isPolyEquivalence_weightMultisetEquiv :
    IsPolyEquivalence encUKFR weightMultisetEquiv :=
  IsPolyEquivalence.of_key cpoly_weightMultisetKey


/-! ### The AND-cross-composition `chainUKFRDAG`, `chainUKFRToKFD`, `chainUKFRToUKFR` -/

/-- Decidable check that `l` is nonempty, every `x ∈ l` is a valid `FlowDAG` with valid
`{1, 2, 4}` weights matching `l.head`'s weight multiset and `totalFlowNat = weights.sum`. -/
@[expose] def isValidChainInput (l : List UKFRInstance) : Bool :=
  match l with
  | [] => false
  | x0 :: _ =>
    let c1 := x0.weights.count 1
    let c2 := x0.weights.count 2
    let c4 := x0.weights.count 4
    isValid124Weights x0.weights &&
      l.all fun x =>
        x.dag.isValidBool && isValid124Weights x.weights &&
          decide (x.dag.totalFlowNat = x.weights.sum) &&
          decide (x.weights.count 1 = c1) &&
          decide (x.weights.count 2 = c2) &&
          decide (x.weights.count 4 = c4)

/-- Composite flow DAG for Theorem 10 (`main.tex:1011-1022`), outputting the invalid empty DAG
`FlowDAG.mk 0 0 0 []` if any entry fails validity, `{1, 2, 4}` weights, or total-flow match. -/
@[expose] def chainUKFRDAG (l : List UKFRInstance) : FlowDAG :=
  match l with
  | [] => FlowDAG.mk 0 0 0 []
  | x0 :: _ =>
    if isValidChainInput l then
      chainNormDAGs ((l.map fun x => normFlowDAG x.dag) ++ [gadgetDAG (canonWeights x0.weights)])
    else FlowDAG.mk 0 0 0 []

/-- AND-cross-composition from `UKFR {1, 2, 4}` into `KFD` and `UKFD U` (`main.tex:1015-1022`). -/
@[expose] def chainUKFRToKFD (l : List UKFRInstance) : KFDInstance :=
  ⟨chainUKFRDAG l, match l with | [] => 0 | x0 :: _ => x0.weights.length⟩

/-- AND-cross-composition from `UKFR {1, 2, 4}` into `UKFR U` (`main.tex:1041-1047`). -/
@[expose] def chainUKFRToUKFR (l : List UKFRInstance) : UKFRInstance :=
  ⟨chainUKFRDAG l, match l with | [] => [] | x0 :: _ => canonWeights x0.weights⟩

/-! ### Polynomial-time computability of the cross-composition -/

private lemma cpoly_swapNat {α : Type} {enc : α ↪ List Bool} {a b v : α → ℕ}
    (ha : ComputableInPolyTime a enc encNat) (hb : ComputableInPolyTime b enc encNat)
    (hv : ComputableInPolyTime v enc encNat) :
    ComputableInPolyTime (fun x => swapNat (a x) (b x) (v x)) enc encNat :=
  (decide_eq' hv ha).ite hb ((decide_eq' hv hb).ite ha hv)

private lemma cpoly_normFlowDAG :
    ComputableInPolyTime normFlowDAG encFlowDAG encFlowDAG := by
  have hnv_u := computableInPolyTime_FlowDAG_numVerts
  have hnv_b : ComputableInPolyTime FlowDAG.numVerts encFlowDAG encNat :=
    unary_to_binary.comp hnv_u
  have hsrc := computableInPolyTime_FlowDAG_source
  have hsnk := computableInPolyTime_FlowDAG_sink
  have harcs := computableInPolyTime_FlowDAG_arcs
  have hnv1 : ComputableInPolyTime (fun D : FlowDAG => D.numVerts - 1) encFlowDAG encNat :=
    binary_sub' hnv_b (const 1)
  have harcs' : ComputableInPolyTime
      (fun D : FlowDAG => D.arcs.map fun e =>
        ((normVert D.numVerts D.source D.sink e.1.1,
          normVert D.numVerts D.source D.sink e.1.2), e.2))
      encFlowDAG (encList (encPair (encPair encNat encNat) encNat)) := by
    apply mapWithInput harcs
    let encE := encPair (encPair encNat encNat) encNat
    have hD := fst encFlowDAG encE
    have he := snd encFlowDAG encE
    have hnv1' := hnv1.comp hD
    have hs' := hsrc.comp hD
    have ht' := hsnk.comp hD
    have ht0' := cpoly_swapNat hs' (const 0) ht'
    have hu := cpoly_swapNat ht0' hnv1' (cpoly_swapNat hs' (const 0) he.fst'.fst')
    have hv := cpoly_swapNat ht0' hnv1' (cpoly_swapNat hs' (const 0) he.fst'.snd')
    exact (hu.prod hv).prod he.snd'
  exact (computableInPolyTime_FlowDAG_mk hnv_u (const 0) hnv1 harcs').of_enc_eq fun _ => rfl

private lemma cpoly_canonWeights :
    ComputableInPolyTime canonWeights (encList encNat) (encList encNat) := by
  unfold canonWeights
  have hc1 := cpoly_count_nat 1
  have hc2 := cpoly_count_nat 2
  have hc4 := cpoly_count_nat 4
  have hr1 : ComputableInPolyTime (fun ws : List ℕ => List.replicate (ws.count 1) 1)
      (encList encNat) (encList encNat) :=
    (mapWith (const (encOut := encNat) 1) id' (range.comp hc1)).of_enc_eq fun ws => by simp
  have hr2 : ComputableInPolyTime (fun ws : List ℕ => List.replicate (ws.count 2) 2)
      (encList encNat) (encList encNat) :=
    (mapWith (const (encOut := encNat) 2) id' (range.comp hc2)).of_enc_eq fun ws => by simp
  have hr4 : ComputableInPolyTime (fun ws : List ℕ => List.replicate (ws.count 4) 4)
      (encList encNat) (encList encNat) :=
    (mapWith (const (encOut := encNat) 4) id' (range.comp hc4)).of_enc_eq fun ws => by simp
  exact listAppend' (listAppend' hr1 hr2) hr4

private lemma cpoly_gadgetDAG :
    ComputableInPolyTime gadgetDAG (encList encNat) encFlowDAG := by
  have harcs : ComputableInPolyTime (fun ws : List ℕ => ws.map fun w => ((0, 1), w))
      (encList encNat) (encList (encPair (encPair encNat encNat) encNat)) :=
    mapWith (((const 0).prod (const 1)).prod (snd (encList encNat) encNat)) id' id'
  exact (computableInPolyTime_FlowDAG_mk (const 2) (const 0) (const 1) harcs).of_enc_eq
    fun _ => rfl

private lemma cpoly_unary_sum :
    ComputableInPolyTime (fun l : List ℕ => l.sum) (encList encUnary) encUnary := by
  have hlen : ComputableInPolyTime
      (fun l : List ℕ => (l.map fun n => List.replicate n true).flatten)
      (encList encUnary) (encList encBool) := by
    have hrep : ComputableInPolyTime (fun p : List ℕ × ℕ => List.replicate p.2 true)
        (encPair (encList encUnary) encUnary) (encList encBool) :=
      (mapWith (const (encOut := encBool) true) id'
        (range.comp (snd (encList encUnary) encUnary))).of_enc_eq fun p => by simp
    have hmap : ComputableInPolyTime (fun l : List ℕ => l.map fun n => List.replicate n true)
        (encList encUnary) (encList (encList encBool)) :=
      mapWith hrep id' id'
    exact (flatten encBool).comp hmap
  exact ((length_list encBool).comp hlen).of_enc_eq fun l => congrArg encUnary (by
    induction l with
    | nil => simp
    | cons a as ih => simp [ih])

private lemma cpoly_chainNormDAGs :
    ComputableInPolyTime chainNormDAGs (encList encFlowDAG) encFlowDAG := by
  have hoffs : ComputableInPolyTime (fun Ds : List FlowDAG => Ds.map fun D => D.numVerts - 1)
      (encList encFlowDAG) (encList encUnary) :=
    mapWith (unary_sub' (computableInPolyTime_FlowDAG_numVerts.comp
      (snd (encList encFlowDAG) encFlowDAG)) (const 1)) id' id'
  have htot : ComputableInPolyTime
      (fun Ds : List FlowDAG => (Ds.map fun D => D.numVerts - 1).sum)
      (encList encFlowDAG) encUnary := cpoly_unary_sum.comp hoffs
  have hnv := unary_add' (const 1) htot
  have hsink := unary_to_binary.comp htot
  have hzip : ComputableInPolyTime (fun Ds : List FlowDAG => Ds.zipIdx)
      (encList encFlowDAG) (encList (encPair encFlowDAG encUnary)) :=
    ComputableInPolyTime.zipIdx encFlowDAG
  have harcs : ComputableInPolyTime
      (fun Ds : List FlowDAG => (Ds.zipIdx).flatMap fun p =>
        let off := prefixOffset Ds p.2
        p.1.arcs.map fun e => ((e.1.1 + off, e.1.2 + off), e.2))
      (encList encFlowDAG) (encList (encPair (encPair encNat encNat) encNat)) := by
    apply flatMapWithInput hzip
    let encP := encPair encFlowDAG encUnary
    let encQ := encPair (encList encFlowDAG) encP
    have hDs := fst (encList encFlowDAG) encP
    have hD := (snd (encList encFlowDAG) encP).fst'
    have hi := (snd (encList encFlowDAG) encP).snd'
    have htake : ComputableInPolyTime (fun q : List FlowDAG × (FlowDAG × ℕ) => q.1.take q.2.2)
        encQ (encList encFlowDAG) := listTakeWithInput hDs hi
    have hoff_b : ComputableInPolyTime
        (fun q : List FlowDAG × (FlowDAG × ℕ) => prefixOffset q.1 q.2.2) encQ encNat :=
      unary_to_binary.comp (htot.comp htake)
    apply mapWithInput (computableInPolyTime_FlowDAG_arcs.comp hD)
    let encE := encPair (encPair encNat encNat) encNat
    have hoff' := hoff_b.comp (fst encQ encE)
    have he := snd encQ encE
    exact ((binary_add' he.fst'.fst' hoff').prod (binary_add' he.fst'.snd' hoff')).prod he.snd'
  exact (computableInPolyTime_FlowDAG_mk hnv (const 0) hsink harcs).of_enc_eq fun _ => rfl

private lemma cpoly_head?_UKFR :
    ComputableInPolyTime (fun l : List UKFRInstance => l.head?)
      (encList encUKFR) (encOption encUKFR) :=
  (ComputableInPolyTime.getElem? id' (const 0)).of_enc_eq fun l =>
    congrArg (encOption encUKFR) (by cases l <;> rfl)

private lemma cpoly_isValidChainInput :
    ComputableInPolyTime isValidChainInput (encList encUKFR) encBool := by
  let body : List UKFRInstance → UKFRInstance → Bool := fun l x0 =>
    let c1 := x0.weights.count 1
    let c2 := x0.weights.count 2
    let c4 := x0.weights.count 4
    isValid124Weights x0.weights &&
      l.all fun x =>
        x.dag.isValidBool && isValid124Weights x.weights &&
          decide (x.dag.totalFlowNat = x.weights.sum) &&
          decide (x.weights.count 1 = c1) &&
          decide (x.weights.count 2 = c2) &&
          decide (x.weights.count 4 = c4)
  have hbody : ComputableInPolyTime (fun p : List UKFRInstance × UKFRInstance => body p.1 p.2)
      (encPair (encList encUKFR) encUKFR) encBool := by
    let encP := encPair (encList encUKFR) encUKFR
    have hl := fst (encList encUKFR) encUKFR
    have hx0 := snd (encList encUKFR) encUKFR
    have hws0 := computableInPolyTime_UKFR_weights.comp hx0
    have hval0 := cpoly_isValid124Weights.comp hws0
    have hall : ComputableInPolyTime
        (fun p : List UKFRInstance × UKFRInstance =>
          p.1.all fun x =>
            x.dag.isValidBool && isValid124Weights x.weights &&
              decide (x.dag.totalFlowNat = x.weights.sum) &&
              decide (x.weights.count 1 = p.2.weights.count 1) &&
              decide (x.weights.count 2 = p.2.weights.count 2) &&
              decide (x.weights.count 4 = p.2.weights.count 4)) encP encBool := by
      apply allWithInput hl
      let encQ := encPair encP encUKFR
      have hx0' := hx0.comp (fst encP encUKFR)
      have hx := snd encP encUKFR
      have hws0' := computableInPolyTime_UKFR_weights.comp hx0'
      have hws := computableInPolyTime_UKFR_weights.comp hx
      have hdag := computableInPolyTime_UKFR_dag.comp hx
      have h1 := computableInPolyTime_FlowDAG_isValidBool.comp hdag
      have h2 := cpoly_isValid124Weights.comp hws
      have h3 := decide_eq' (computableInPolyTime_FlowDAG_totalFlowNat.comp hdag)
        (binary_sum.comp hws)
      have h4 := decide_eq' ((cpoly_count_nat 1).comp hws) ((cpoly_count_nat 1).comp hws0')
      have h5 := decide_eq' ((cpoly_count_nat 2).comp hws) ((cpoly_count_nat 2).comp hws0')
      have h6 := decide_eq' ((cpoly_count_nat 4).comp hws) ((cpoly_count_nat 4).comp hws0')
      exact bool_and' (bool_and' (bool_and' (bool_and' (bool_and' h1 h2) h3) h4) h5) h6
    exact bool_and' hval0 hall
  exact (optionElimWithInput (body := body) cpoly_head?_UKFR (const false) hbody).of_enc_eq fun l =>
    congrArg encBool (by cases l <;> rfl)

private lemma cpoly_chainUKFRDAG :
    ComputableInPolyTime chainUKFRDAG (encList encUKFR) encFlowDAG := by
  let body : List UKFRInstance → UKFRInstance → FlowDAG := fun l x0 =>
    if isValidChainInput l then
      chainNormDAGs ((l.map fun x => normFlowDAG x.dag) ++ [gadgetDAG (canonWeights x0.weights)])
    else FlowDAG.mk 0 0 0 []
  have hbody : ComputableInPolyTime (fun p : List UKFRInstance × UKFRInstance => body p.1 p.2)
      (encPair (encList encUKFR) encUKFR) encFlowDAG := by
    let encP := encPair (encList encUKFR) encUKFR
    have hl := fst (encList encUKFR) encUKFR
    have hx0 := snd (encList encUKFR) encUKFR
    have hnorm : ComputableInPolyTime
        (fun p : List UKFRInstance × UKFRInstance => p.1.map fun x => normFlowDAG x.dag)
        encP (encList encFlowDAG) :=
      mapWith (cpoly_normFlowDAG.comp (computableInPolyTime_UKFR_dag.comp (snd encP encUKFR)))
        id' hl
    have hgad : ComputableInPolyTime
        (fun p : List UKFRInstance × UKFRInstance => [gadgetDAG (canonWeights p.2.weights)])
        encP (encList encFlowDAG) :=
      cons' (cpoly_gadgetDAG.comp (cpoly_canonWeights.comp
        (computableInPolyTime_UKFR_weights.comp hx0))) (const [])
    exact (cpoly_isValidChainInput.comp hl).ite
      (cpoly_chainNormDAGs.comp (listAppend' hnorm hgad)) (const (FlowDAG.mk 0 0 0 []))
  exact (optionElimWithInput (body := body) cpoly_head?_UKFR
    (const (FlowDAG.mk 0 0 0 [])) hbody).of_enc_eq fun l =>
    congrArg encFlowDAG (by cases l <;> rfl)

private lemma cpoly_headWeightsLen_unary :
    ComputableInPolyTime
      (fun l : List UKFRInstance => match l with | [] => 0 | x0 :: _ => x0.weights.length)
      (encList encUKFR) encUnary :=
  (optionElimWithInput
    (body := fun (_ : List UKFRInstance) (x0 : UKFRInstance) => x0.weights.length)
    cpoly_head?_UKFR (const 0)
    ((length_list encNat).comp (computableInPolyTime_UKFR_weights.comp
      (snd (encList encUKFR) encUKFR)))).of_enc_eq fun l => congrArg encUnary (by cases l <;> rfl)

private lemma cpoly_chainUKFRToKFD :
    ComputableInPolyTime chainUKFRToKFD (encList encUKFR) encKFD :=
  computableInPolyTime_KFD_mk cpoly_chainUKFRDAG (unary_to_binary.comp cpoly_headWeightsLen_unary)

private lemma cpoly_chainUKFRToKFD_unary :
    ComputableInPolyTime chainUKFRToKFD (encList encUKFR) encKFDUnary :=
  computableInPolyTime_KFDUnary_mk cpoly_chainUKFRDAG cpoly_headWeightsLen_unary

private lemma cpoly_chainUKFRToUKFR :
    ComputableInPolyTime chainUKFRToUKFR (encList encUKFR) encUKFR := by
  have hcw : ComputableInPolyTime
      (fun l : List UKFRInstance => match l with | [] => [] | x0 :: _ => canonWeights x0.weights)
      (encList encUKFR) (encList encNat) :=
    (optionElimWithInput
      (body := fun (_ : List UKFRInstance) (x0 : UKFRInstance) => canonWeights x0.weights)
      cpoly_head?_UKFR (const [])
      (cpoly_canonWeights.comp (computableInPolyTime_UKFR_weights.comp
        (snd (encList encUKFR) encUKFR)))).of_enc_eq fun l =>
      congrArg (encList encNat) (by cases l <;> rfl)
  exact computableInPolyTime_UKFR_mk cpoly_chainUKFRDAG hcw

/-! ### Correctness of the AND-cross-composition -/

private lemma hasPrescribedWeightFlowDecomp_congr {D₁ D₂ : FlowDAG} (h : D₁ = D₂)
    {h₁ : D₁.IsValid} {h₂ : D₂.IsValid} {k : ℕ} {w : Fin k → ℕ}
    (hd : HasPrescribedWeightFlowDecomp (D₁.toStDAG h₁) (D₁.toStFlow h₁) k w) :
    HasPrescribedWeightFlowDecomp (D₂.toStDAG h₂) (D₂.toStFlow h₂) k w := by
  subst h; exact hd

private lemma chainUKFR_correct {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    (l : List UKFRInstance) (hne : l ≠ [])
    (hrel : ∀ a ∈ l, ∀ b ∈ l, weightMultisetEquiv (a, b) = true) :
    ((chainUKFRToKFD l ∈ KFD ↔ ∀ a ∈ l, a ∈ UKFR {1, 2, 4}) ∧
     (chainUKFRToKFD l ∈ UKFD U ↔ ∀ a ∈ l, a ∈ UKFR {1, 2, 4}) ∧
     (chainUKFRToUKFR l ∈ UKFR U ↔ ∀ a ∈ l, a ∈ UKFR {1, 2, 4})) := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x0 rest =>
    let l := x0 :: rest
    have hnot_empty_valid : ¬ (FlowDAG.mk 0 0 0 []).IsValid := fun h => by
      have := h.source_lt; dsimp at this; omega
    by_cases hgood : isValidChainInput l = true
    · -- Valid DAGs with matching `{1, 2, 4}` weight multiset and matching total flow.
      have hgood' := hgood
      simp only [l, isValidChainInput, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq] at hgood'
      obtain ⟨hws0_val, hall⟩ := hgood'
      obtain ⟨hws0_pos, hws0_124⟩ := (isValid124Weights_iff x0.weights).1 hws0_val
      let w0 := canonWeights x0.weights
      have hw0_len : w0.length = x0.weights.length := canonWeights_length hws0_124
      have hw0_pos_len : 0 < w0.length := hw0_len.symm ▸ hws0_pos
      have hw0_pos : ∀ w ∈ w0, 0 < w := fun w hw => canonWeights_pos hw
      have hw0_124 : ∀ w ∈ w0, w ∈ ({1, 2, 4} : Set ℕ) := fun w hw => canonWeights_mem hw
      have hw0_sum : w0.sum = x0.weights.sum := canonWeights_sum hws0_124
      let Ds : List FlowDAG := l.map fun x => normFlowDAG x.dag
      let G_tail : FlowDAG := gadgetDAG w0
      have hDs_spec : ∀ D ∈ Ds, IsNormValid D ∧ D.totalFlowNat = w0.sum := by
        intro D hD
        obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hD
        have hax := hall x hx
        have hval : x.dag.IsValid := (FlowDAG.isValidBool_eq_true_iff x.dag).1 hax.1.1.1.1.1
        obtain ⟨_, hx124⟩ := (isValid124Weights_iff x.weights).1 hax.1.1.1.1.2
        have hcw_eq : canonWeights x.weights = w0 := by
          simp only [w0, canonWeights, hax.1.1.2, hax.1.2, hax.2]
        have hsum_eq : x.weights.sum = w0.sum := by
          rw [← hcw_eq]; exact (canonWeights_sum hx124).symm
        exact ⟨normFlowDAG_isNormValid hval,
          (normFlowDAG_totalFlowNat hval).trans (hax.1.1.1.2.trans hsum_eq)⟩
      have hG_spec : IsNormValid G_tail := gadgetDAG_isNormValid hw0_pos_len hw0_pos
      have hGF : G_tail.totalFlowNat = w0.sum := gadgetDAG_totalFlowNat hw0_pos_len hw0_pos
      have hdag_eq : chainUKFRDAG l = chainList Ds G_tail := by
        simp only [chainUKFRDAG, l, hgood, ↓reduceIte]
        exact (chainList_eq_chainNormDAGs Ds G_tail
          (fun D hD => by have := (hDs_spec D hD).1.two_le; omega)
          (by have := hG_spec.two_le; omega) rfl rfl).symm
      have hC_spec := chainList_isNormValid hDs_spec hG_spec hGF
      -- Helper: for any `x ∈ l`, `x ∈ UKFR {1,2,4}` iff `normFlowDAG x.dag` has a `w0`-decomp.
      have hmem_x_iff (x : UKFRInstance) (hx : x ∈ l) :
          x ∈ UKFR {1, 2, 4} ↔
            ∃ hD : (normFlowDAG x.dag).IsValid,
              HasPrescribedWeightFlowDecomp ((normFlowDAG x.dag).toStDAG hD)
                ((normFlowDAG x.dag).toStFlow hD) w0.length (fun j => w0[j.val]) := by
        have hax := hall x hx
        have hval : x.dag.IsValid := (FlowDAG.isValidBool_eq_true_iff x.dag).1 hax.1.1.1.1.1
        obtain ⟨hx_pos, hx124⟩ := (isValid124Weights_iff x.weights).1 hax.1.1.1.1.2
        have hperm : x.weights.Perm w0 := by
          have hcw_eq : canonWeights x.weights = w0 := by
            simp only [w0, canonWeights, hax.1.1.2, hax.1.2, hax.2]
          rw [← hcw_eq]; exact perm_canonWeights hx124
        obtain ⟨e, he⟩ := exists_equiv_of_perm hperm
        have hlen_eq : x.weights.length = w0.length := hperm.length_eq
        constructor
        · rintro ⟨hval', _, _, hdec⟩
          refine ⟨normFlowDAG_isValid hval', ?_⟩
          rw [normFlowDAG_decomp_iff hval']
          obtain ⟨P, hwpos, hcov⟩ := hdec
          refine ⟨fun j => P (e.symm j), fun j => hw0_pos _ (List.getElem_mem j.isLt),
            fun a => ?_⟩
          rw [hcov a]
          refine Fintype.sum_equiv e _ _ fun j => ?_
          simp only [he j, e.symm_apply_apply]
        · rintro ⟨hD, hdec⟩
          rw [normFlowDAG_decomp_iff hval] at hdec
          obtain ⟨P, hwpos, hcov⟩ := hdec
          refine ⟨hval, hx_pos, hx124, fun j => P (e j), fun j => by
              dsimp only; rw [← he j]; exact hwpos (e j), fun a => ?_⟩
          rw [hcov a]
          refine (Fintype.sum_equiv e _ _ fun j => ?_).symm
          simp only [← he j]
      -- Forward: `∀ x ∈ l, x ∈ UKFR {1,2,4}` implies `chainUKFRToUKFR l ∈ UKFR U`,
      -- `chainUKFRToKFD l ∈ UKFD U`, and `chainUKFRToKFD l ∈ KFD`.
      have hfwd : (∀ a ∈ l, a ∈ UKFR {1, 2, 4}) →
          chainUKFRToUKFR l ∈ UKFR U ∧ chainUKFRToKFD l ∈ UKFD U ∧ chainUKFRToKFD l ∈ KFD := by
        intro hall_yes
        have hdecDs : ∀ D (hD : D ∈ Ds),
            HasPrescribedWeightFlowDecomp (D.toStDAG (hDs_spec D hD).1.valid)
              (D.toStFlow (hDs_spec D hD).1.valid) w0.length (fun j => w0[j.val]) := by
          intro D hD
          obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hD
          obtain ⟨hDx, hdec⟩ := (hmem_x_iff x hx).1 (hall_yes x hx)
          exact hdec
        have hdecC := chainList_decomp_of hDs_spec hG_spec hGF hdecDs
          (gadgetDAG_decomp_self hw0_pos_len hw0_pos)
        have hC_val : (chainUKFRDAG l).IsValid := hdag_eq.symm ▸ hC_spec.1.valid
        have hdecC' : HasPrescribedWeightFlowDecomp ((chainUKFRDAG l).toStDAG hC_val)
            ((chainUKFRDAG l).toStFlow hC_val) w0.length (fun j => w0[j.val]) :=
          hasPrescribedWeightFlowDecomp_congr hdag_eq.symm hdecC
        obtain ⟨P, hP⟩ := hdecC'
        refine ⟨⟨hC_val, hw0_pos_len, fun w hw => hU (hw0_124 w hw), P, hP⟩,
          ⟨hC_val, hws0_pos, ?_⟩, ⟨hC_val, hws0_pos, x0.weights.length, le_rfl, ?_⟩⟩
        · refine ⟨fun j => P (Fin.cast hw0_len.symm j), fun j => w0[(Fin.cast hw0_len.symm j).val],
            ⟨fun j => hP.1 _, fun a => ?_⟩, fun j => hU (hw0_124 _ (List.getElem_mem _))⟩
          change ((chainUKFRDAG l).toStFlow hC_val).val a = _
          rw [hP.2 a]
          exact (Fintype.sum_equiv (finCongr hw0_len.symm) _ _ fun _ => rfl).symm
        · refine ⟨fun j => P (Fin.cast hw0_len.symm j), fun j => w0[(Fin.cast hw0_len.symm j).val],
            fun j => hP.1 _, fun a => ?_⟩
          change ((chainUKFRDAG l).toStFlow hC_val).val a = _
          rw [hP.2 a]
          exact (Fintype.sum_equiv (finCongr hw0_len.symm) _ _ fun _ => rfl).symm
      -- Backward: `chainUKFRToKFD l ∈ KFD` implies `∀ a ∈ l, a ∈ UKFR {1,2,4}`.
      have hbwd_KFD : chainUKFRToKFD l ∈ KFD → ∀ a ∈ l, a ∈ UKFR {1, 2, 4} := by
        rintro ⟨hvalC, _, k', hk', P, w, hdec⟩ a ha
        obtain ⟨P_cl, hdec_cl⟩ :=
          hasPrescribedWeightFlowDecomp_congr (h₁ := hvalC) (h₂ := hC_spec.1.valid) hdag_eq
            ⟨P, hdec⟩
        obtain ⟨hdDs, ⟨PG, hdecG⟩⟩ := chainList_decomp_split hDs_spec hG_spec hGF hdec_cl
        have hk'_le : k' ≤ w0.length := by rwa [hw0_len]
        obtain ⟨hk_eq, e, he⟩ := gadgetDAG_decomp_unique hw0_pos_len hw0_pos hk'_le hdecG
        have hDa : normFlowDAG a.dag ∈ Ds := List.mem_map.2 ⟨a, ha, rfl⟩
        obtain ⟨Pa, hwpos, hcov⟩ := hdDs (normFlowDAG a.dag) hDa
        refine (hmem_x_iff a ha).2 ⟨(hDs_spec _ hDa).1.valid, fun j => Pa (e.symm j),
          fun j => hw0_pos _ (List.getElem_mem j.isLt),
          fun arc => ?_⟩
        rw [hcov arc]
        refine Fintype.sum_equiv e _ _ fun j => ?_
        simp only [he j, e.symm_apply_apply]
      have hUKFD_to_KFD : chainUKFRToKFD l ∈ UKFD U → chainUKFRToKFD l ∈ KFD := by
        rintro ⟨h1, h2, P, w, hdec, _⟩; exact ⟨h1, h2, _, le_rfl, P, w, hdec⟩
      have hUKFR_to_KFD : chainUKFRToUKFR l ∈ UKFR U → chainUKFRToKFD l ∈ KFD := by
        rintro ⟨h1, _, _, P, hdec⟩
        refine ⟨h1, hws0_pos, w0.length, hw0_len.le, P, _, hdec⟩
      exact ⟨⟨hbwd_KFD, fun h => (hfwd h).2.2⟩,
        ⟨fun h => hbwd_KFD (hUKFD_to_KFD h), fun h => (hfwd h).2.1⟩,
        ⟨fun h => hbwd_KFD (hUKFR_to_KFD h), fun h => (hfwd h).1⟩⟩
    · -- `isValidChainInput l = false`: output is invalid, and not all entries can be in `UKFR`.
      have hdag_eq : chainUKFRDAG l = FlowDAG.mk 0 0 0 [] := by
        simp [chainUKFRDAG, l, hgood]
      have hnot_all : ¬ ∀ a ∈ l, a ∈ UKFR {1, 2, 4} := by
        intro hall_yes
        apply hgood
        have hx0 := hall_yes x0 (List.mem_cons_self ..)
        obtain ⟨hx0_val, hx0_pos, hx0_124, _⟩ := hx0
        have hws0_val : isValid124Weights x0.weights = true :=
          (isValid124Weights_iff x0.weights).2 ⟨hx0_pos, hx0_124⟩
        simp only [l, isValidChainInput, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
        refine ⟨hws0_val, fun x hx => ?_⟩
        obtain ⟨hx_val, hx_pos, hx_124, Px, hdecx⟩ := hall_yes x hx
        have hws_val : isValid124Weights x.weights = true :=
          (isValid124Weights_iff x.weights).2 ⟨hx_pos, hx_124⟩
        have htot : x.dag.totalFlowNat = x.weights.sum := by
          rw [← x.dag.totalFlow_toStFlow hx_val, ← hdecx.sum_weights_eq_totalFlow,
            Fin.sum_univ_getElem]
        have ⟨_, hc1, hc2, hc4⟩ :=
          weightMultisetEquiv_counts (hrel x hx x0 (List.mem_cons_self ..)) hws_val
        exact ⟨⟨⟨⟨⟨(FlowDAG.isValidBool_eq_true_iff x.dag).2 hx_val, hws_val⟩, htot⟩,
          hc1⟩, hc2⟩, hc4⟩
      refine ⟨?_, ?_, ?_⟩
      · exact ⟨fun ⟨h, _⟩ => absurd (hdag_eq ▸ h) hnot_empty_valid, fun h => absurd h hnot_all⟩
      · exact ⟨fun ⟨h, _⟩ => absurd (hdag_eq ▸ h) hnot_empty_valid, fun h => absurd h hnot_all⟩
      · exact ⟨fun ⟨h, _⟩ => absurd (hdag_eq ▸ h) hnot_empty_valid, fun h => absurd h hnot_all⟩

private lemma headWeightsLen_le_encUKFR (l : List UKFRInstance) (hne : l ≠ []) {n : ℕ}
    (hl : ∀ a ∈ l, (encUKFR a).length ≤ n) :
    (chainUKFRToKFD l).k ≤ n + Nat.log 2 l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x0 rest =>
    dsimp [chainUKFRToKFD]
    have h1 : x0.weights.length ≤ (encList encNat x0.weights).length :=
      SizedListEncoding.length_le (encA := encNat) (encL := encList encNat) x0.weights
    have h2 : (encList encNat x0.weights).length ≤ (encUKFR x0).length :=
      length_le_encPair_right encFlowDAG (encList encNat) (x0.dag, x0.weights)
    have h3 : (encUKFR x0).length ≤ n := hl x0 (List.mem_cons_self ..)
    omega

private lemma headCanonWeightsLen_le_encUKFR (l : List UKFRInstance) (hne : l ≠ []) {n : ℕ}
    (hl : ∀ a ∈ l, (encUKFR a).length ≤ n) :
    (chainUKFRToUKFR l).weights.length ≤ n + Nat.log 2 l.length := by
  cases l with
  | nil => exact absurd rfl hne
  | cons x0 rest =>
    dsimp [chainUKFRToUKFR]
    have hcw : (canonWeights x0.weights).length ≤ x0.weights.length := by
      simp only [canonWeights, List.length_append, List.length_replicate]
      have hle : x0.weights.count 1 + x0.weights.count 2 + x0.weights.count 4 ≤
          x0.weights.length := by
        induction x0.weights with
        | nil => simp
        | cons w ws ih =>
          simp only [List.count_cons, List.length_cons]
          by_cases h1 : w = 1
          · subst h1; simp; omega
          · by_cases h2 : w = 2
            · subst h2; simp; omega
            · by_cases h4 : w = 4
              · subst h4; simp; omega
              · simp [beq_false_of_ne h1, beq_false_of_ne h2, beq_false_of_ne h4]; omega
      exact hle
    exact hcw.trans (headWeightsLen_le_encUKFR (x0 :: rest) hne hl)

/-! ### AND-cross-composition theorems, Theorem 10, and Corollary 11 -/

/-- Explicit `IsANDCrossComposition` certificate for `chainUKFRToKFD` into `(KFD, k)`. -/
theorem isANDCrossComposition_UKFR_124_KFD :
    IsANDCrossComposition encUKFR weightMultisetEquiv (UKFR {1, 2, 4})
      encKFD KFDInstance.k KFD chainUKFRToKFD id :=
  ⟨cpoly_chainUKFRToKFD,
   fun l hne hrel => (chainUKFR_correct subset_rfl l hne hrel).1,
   fun _ l hne _ hl => headWeightsLen_le_encUKFR l hne hl⟩

/-- Explicit `IsANDCrossComposition` certificate for `chainUKFRToUKFR` into `(UKFR U, |w|)`. -/
theorem isANDCrossComposition_UKFR_124_UKFR {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U) :
    IsANDCrossComposition encUKFR weightMultisetEquiv (UKFR {1, 2, 4})
      encUKFR (fun x => x.weights.length) (UKFR U) chainUKFRToUKFR id :=
  ⟨cpoly_chainUKFRToUKFR,
   fun l hne hrel => (chainUKFR_correct hU l hne hrel).2.2,
   fun _ l hne _ hl => headCanonWeightsLen_le_encUKFR l hne hl⟩

/-- `UKFR {1, 2, 4}` AND-cross-composes into `(KFD, k)` under `encKFD` (`main.tex:986-1038`). -/
theorem andCrossComposes_UKFR_124_KFD :
    ANDCrossComposes encUKFR (UKFR {1, 2, 4}) encKFD KFDInstance.k KFD :=
  ⟨weightMultisetEquiv, chainUKFRToKFD, id, isPolyEquivalence_weightMultisetEquiv,
    by fun_prop, isANDCrossComposition_UKFR_124_KFD⟩

/-- `UKFR {1, 2, 4}` AND-cross-composes into `(UKFD U, k)` (binary `k`) for `{1, 2, 4} ⊆ U`. -/
theorem andCrossComposes_UKFR_124_UKFD {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U) :
    ANDCrossComposes encUKFR (UKFR {1, 2, 4}) encKFD KFDInstance.k (UKFD U) :=
  ⟨weightMultisetEquiv, chainUKFRToKFD, id, isPolyEquivalence_weightMultisetEquiv,
    by fun_prop,
    ⟨cpoly_chainUKFRToKFD,
     fun l hne hrel => (chainUKFR_correct hU l hne hrel).2.1,
     fun _ l hne _ hl => headWeightsLen_le_encUKFR l hne hl⟩⟩

/-- `UKFR {1, 2, 4}` AND-cross-composes into `(UKFD U, k)` (unary `k`) for `{1, 2, 4} ⊆ U`. -/
theorem andCrossComposes_UKFR_124_UKFD_unary {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U) :
    ANDCrossComposes encUKFR (UKFR {1, 2, 4}) encKFDUnary KFDInstance.k (UKFD U) :=
  ⟨weightMultisetEquiv, chainUKFRToKFD, id, isPolyEquivalence_weightMultisetEquiv,
    by fun_prop,
    ⟨cpoly_chainUKFRToKFD_unary,
     fun l hne hrel => (chainUKFR_correct hU l hne hrel).2.1,
     fun _ l hne _ hl => headWeightsLen_le_encUKFR l hne hl⟩⟩

/-- `UKFR {1, 2, 4}` AND-cross-composes into `(UKFR U, |w|)` for `{1, 2, 4} ⊆ U`. -/
theorem andCrossComposes_UKFR_124_UKFR {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U) :
    ANDCrossComposes encUKFR (UKFR {1, 2, 4}) encUKFR (fun x => x.weights.length) (UKFR U) :=
  ⟨weightMultisetEquiv, chainUKFRToUKFR, id, isPolyEquivalence_weightMultisetEquiv,
    by fun_prop,
    ⟨cpoly_chainUKFRToUKFR,
     fun l hne hrel => (chainUKFR_correct hU l hne hrel).2.2,
     fun _ l hne _ hl => headCanonWeightsLen_le_encUKFR l hne hl⟩⟩

/-- **Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-989`)**, implication form: if `k`-FD admits
a polynomial kernel, then `NP ⊆ coNP/poly`. -/
theorem NP_subset_coNPPoly_of_KFD_hasPolyKernel
    (hK : HasPolyKernel encKFD KFDInstance.k KFD)
    {δ : Type} (encC : δ ↪ List Bool) : NP encC ⊆ coNPPoly encC :=
  NP_subset_coNPPoly_of_andCrossComposes UKFR_124_npComplete.2 andCrossComposes_UKFR_124_KFD
    hK.hasPolyCompression encC

/-- **Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-989`)**, hierarchy-collapse form: if `k`-FD
admits a polynomial kernel, then `PH = Σ₃`. -/
theorem PH_eq_SigmaP_three_of_KFD_hasPolyKernel
    (hK : HasPolyKernel encKFD KFDInstance.k KFD)
    {δ : Type} (encC : δ ↪ List Bool) : PH encC = SigmaP 3 encC :=
  PH_eq_SigmaP_three_of_andCrossComposes UKFR_124_npComplete.2 andCrossComposes_UKFR_124_KFD
    hK.hasPolyCompression encC

/-- **Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-989`)**: `$k$-Flow Decomposition` (`KFD`)
admits no polynomial compression unless `NP ⊆ coNP/poly`. -/
theorem KFD_no_poly_compression {δ : Type} {encC : δ ↪ List Bool}
    (hNP : ¬ NP encC ⊆ coNPPoly encC) : ¬ HasPolyCompression encKFD KFDInstance.k KFD :=
  not_hasPolyCompression_of_andCrossComposes UKFR_124_npComplete.2 andCrossComposes_UKFR_124_KFD hNP

/-- **Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-989`)**: `$k$-Flow Decomposition` (`KFD`)
admits no polynomial kernel unless `NP ⊆ coNP/poly`. -/
theorem KFD_no_poly_kernel {δ : Type} {encC : δ ↪ List Bool}
    (hNP : ¬ NP encC ⊆ coNPPoly encC) : ¬ HasPolyKernel encKFD KFDInstance.k KFD :=
  not_hasPolyKernel_of_andCrossComposes UKFR_124_npComplete.2 andCrossComposes_UKFR_124_KFD hNP

/-- **Theorem 10 (`thm:kfd_nopolyker`, `main.tex:986-989`)**, polynomial-hierarchy form: `KFD`
admits no polynomial kernel unless `PH = Σ₃`. -/
theorem KFD_no_poly_kernel_of_PH_ne_SigmaP_three {δ : Type} {encC : δ ↪ List Bool}
    (hPH : PH encC ≠ SigmaP 3 encC) : ¬ HasPolyKernel encKFD KFDInstance.k KFD :=
  not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three UKFR_124_npComplete.2
    andCrossComposes_UKFR_124_KFD hPH

/-- **Corollary 11 (`main.tex:1044-1047`)**: for any `{1, 2, 4} ⊆ U`, `U`-`$k$-Flow Decomposition`
(`UKFD U`, binary `k`) admits no polynomial kernel unless `NP ⊆ coNP/poly`. -/
theorem UKFD_no_poly_kernel {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    {δ : Type} {encC : δ ↪ List Bool} (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyKernel encKFD KFDInstance.k (UKFD U) :=
  not_hasPolyKernel_of_andCrossComposes UKFR_124_npComplete.2
    (andCrossComposes_UKFR_124_UKFD hU) hNP

/-- **Corollary 11 (`main.tex:1044-1047`)**, hierarchy-collapse form for `UKFD U` (binary `k`). -/
theorem UKFD_no_poly_kernel_of_PH_ne_SigmaP_three {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    {δ : Type} {encC : δ ↪ List Bool} (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyKernel encKFD KFDInstance.k (UKFD U) :=
  not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three UKFR_124_npComplete.2
    (andCrossComposes_UKFR_124_UKFD hU) hPH

/-- **Corollary 11 (`main.tex:1044-1047`)**: for any `{1, 2, 4} ⊆ U`, `U`-`$k$-Flow Decomposition`
(`UKFD U`, unary `k`) admits no polynomial kernel unless `NP ⊆ coNP/poly`. -/
theorem UKFD_unary_no_poly_kernel {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    {δ : Type} {encC : δ ↪ List Bool} (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyKernel encKFDUnary KFDInstance.k (UKFD U) :=
  not_hasPolyKernel_of_andCrossComposes UKFR_124_npComplete.2
    (andCrossComposes_UKFR_124_UKFD_unary hU) hNP

/-- **Corollary 11 (`main.tex:1044-1047`)**, hierarchy-collapse form for `UKFD U` (unary `k`). -/
theorem UKFD_unary_no_poly_kernel_of_PH_ne_SigmaP_three {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    {δ : Type} {encC : δ ↪ List Bool} (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyKernel encKFDUnary KFDInstance.k (UKFD U) :=
  not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three UKFR_124_npComplete.2
    (andCrossComposes_UKFR_124_UKFD_unary hU) hPH

/-- **Corollary 11 (`main.tex:1044-1047`)**: for any `{1, 2, 4} ⊆ U`, `U`-`$k$-Flow Routing`
(`UKFR U`) admits no polynomial kernel unless `NP ⊆ coNP/poly`. -/
theorem UKFR_no_poly_kernel {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    {δ : Type} {encC : δ ↪ List Bool} (hNP : ¬ NP encC ⊆ coNPPoly encC) :
    ¬ HasPolyKernel encUKFR (fun x => x.weights.length) (UKFR U) :=
  not_hasPolyKernel_of_andCrossComposes UKFR_124_npComplete.2
    (andCrossComposes_UKFR_124_UKFR hU) hNP

/-- **Corollary 11 (`main.tex:1044-1047`)**, hierarchy-collapse form for `UKFR U`. -/
theorem UKFR_no_poly_kernel_of_PH_ne_SigmaP_three {U : Set ℕ} (hU : ({1, 2, 4} : Set ℕ) ⊆ U)
    {δ : Type} {encC : δ ↪ List Bool} (hPH : PH encC ≠ SigmaP 3 encC) :
    ¬ HasPolyKernel encUKFR (fun x => x.weights.length) (UKFR U) :=
  not_hasPolyKernel_of_andCrossComposes_of_PH_ne_SigmaP_three UKFR_124_npComplete.2
    (andCrossComposes_UKFR_124_UKFR hU) hPH

end Papers.arxiv_1706_07851
