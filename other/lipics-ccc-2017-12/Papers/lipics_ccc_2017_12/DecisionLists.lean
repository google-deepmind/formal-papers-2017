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

public import Mathlib.Data.Nat.Log
public import Papers.lipics_ccc_2017_12.Defs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Decision Lists, `P^NP` Equivalences, and Lower-Bound Preliminaries

This module formalizes Inequality (1), Facts 4–5, and Section 2 (Lemmas 10–11 and the
Impagliazzo–Williams product method) from Göös, Kamath, Pitassi, and Watson (CCC 2017), under
standard Lean axioms.

## Main definitions

* `Papers.«lipics-ccc-2017-12».bipartitionFun`: a boolean function equipped with an arbitrary
  bipartition of its input coordinates between Alice and Bob.

## Main results

* `pnpcc_bipartitionFun_le`, `pnpcc_bipartitionFun_asymptotic`: arbitrary-bipartition simulation
  of `P^NP` decision trees by `P^NP` communication protocols (Inequality (1)).
* `dldtPartial_le_pnpdtPartial`, `pnpdtPartial_le_dldtPartial_sq`, `fact4_pnpdt_dldt`:
  quadratic equivalence between `DL^dt` and `P^{NPdt}` (Fact 4).
* `dlccPartial_le_two_mul_pnpccPartial`, `pnpccPartial_le_dlccPartial_sq`:
  quadratic equivalence between `DL^cc` and `P^{NPcc}` (Fact 5).
* `lemma10_product_method`, `lemma10_product_method_logb`, `impagliazzo_williams_product_method`:
  the product method for `DL^cc` and `P^{NPcc}` (Lemma 10).
* `lemma11_dldtPartial_le_iff`, `lemma11_dldt_le_iff`:
  combinatorial characterization of conjunction decision list width `DL^dt` (Lemma 11).
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open PaperLib

/-! ### Auxiliary counting, logarithm, and binary-search helpers -/

private def tupleToConj {n k : ℕ} (g : Fin k → Option (Fin n × Bool)) : Conjunction n :=
  ⟨Finset.univ.biUnion fun i =>
    match g i with
    | none => ∅
    | some p => {⟨p.1, p.2⟩}⟩

private theorem card_conjunctions_le {n k : ℕ} (F : Finset (Conjunction n))
    (hF : ∀ C ∈ F, C.width ≤ k) : F.card ≤ (2 * n + 1) ^ k := by
  classical
  have hsub : F ⊆ Finset.univ.image (tupleToConj (n := n) (k := k)) := by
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
    simp only [tupleToConj, Finset.mem_biUnion, Finset.mem_univ, true_and]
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
    F.card ≤ (Finset.univ.image (tupleToConj (n := n) (k := k))).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin k → Option (Fin n × Bool))).card := Finset.card_image_le
    _ = (2 * n + 1) ^ k := by
      simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool]
      ring

private theorem pow_le_two_pow_mul_clog (m k : ℕ) :
    m ^ k ≤ 2 ^ (k * Nat.clog 2 m) := by
  calc
    m ^ k ≤ (2 ^ Nat.clog 2 m) ^ k := Nat.pow_le_pow_left (Nat.le_pow_clog Nat.one_lt_two m) k
    _ = 2 ^ (k * Nat.clog 2 m) := by rw [← pow_mul, mul_comm]

/-- Logarithmic upper bound on `Nat.clog 2 m` when `2 ≤ m ≤ n ^ e` and `2 ≤ n`. -/
theorem clog_le_mul_logb_of_le_pow {n m e : ℕ} (hn : 2 ≤ n) (hm : 2 ≤ m)
    (hle : m ≤ n ^ e) :
    (Nat.clog 2 m : ℝ) ≤ (e + 1 : ℝ) * Real.logb 2 (n : ℝ) := by
  set c := Nat.clog 2 m
  have hc1 : 1 ≤ c := by
    by_contra h
    have hc0 : c = 0 := by omega
    have hpow := Nat.le_pow_clog Nat.one_lt_two m
    rw [show Nat.clog 2 m = 0 from hc0] at hpow
    omega
  have hlt : 2 ^ (c - 1) < m := by
    by_contra hge
    push Not at hge
    have := (Nat.clog_le_iff_le_pow Nat.one_lt_two).2 hge
    omega
  have hpow : 2 ^ (c - 1) ≤ n ^ e := le_trans (le_of_lt hlt) hle
  have hpowR : (2 : ℝ) ^ ((c - 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ (e : ℕ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast hpow
  have hnpos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog : ((c - 1 : ℕ) : ℝ) ≤ (e : ℝ) * Real.logb 2 (n : ℝ) := by
    have h1 :=
      (Real.le_logb_iff_rpow_le one_lt_two (by positivity : (0 : ℝ) < (n : ℝ) ^ e)).2 hpowR
    rw [Real.logb_pow] at h1
    simpa using h1
  have hlog1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hnpos, Real.rpow_one]
    exact_mod_cast hn
  have hcast : (c : ℝ) = ((c - 1 : ℕ) : ℝ) + 1 := by
    have : c - 1 + 1 = c := Nat.sub_add_cancel hc1
    exact_mod_cast this.symm
  linarith

private theorem clog_two_mul_add_one_le_four_logb {n : ℕ} (hn : 2 ≤ n) :
    (Nat.clog 2 (2 * n + 1) : ℝ) ≤ 4 * Real.logb 2 (n : ℝ) := by
  have hle : 2 * n + 1 ≤ n ^ 3 := by
    have h4 : 4 ≤ n * n := by nlinarith
    calc
      2 * n + 1 ≤ 4 * n := by omega
      _ ≤ (n * n) * n := Nat.mul_le_mul_right n h4
      _ = n ^ 3 := by ring
  simpa [show (3 : ℝ) + 1 = 4 by norm_num] using
    clog_le_mul_logb_of_le_pow hn (by omega : 2 ≤ 2 * n + 1) hle

/-- A width-`0` conjunction decision list evaluates to a constant boolean function. -/
theorem ConjunctionDL.eval_const_of_hasWidth_zero {n : ℕ} (L : ConjunctionDL n)
    (h0 : L.HasWidth 0) (x y : Fin n → Bool) : L.eval x = L.eval y := by
  cases h : L.rules with
  | nil => simp [ConjunctionDL.eval_eq_match, h]
  | cons r rs =>
    have hw : r.1.width ≤ 0 := h0 r (by simp [h])
    have hempty : r.1.lits = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hw)
    have hx : r.1.eval x = true := by simp [Conjunction.eval_eq_decide, hempty]
    have hy : r.1.eval y = true := by simp [Conjunction.eval_eq_decide, hempty]
    simp [ConjunctionDL.eval_eq_match, h, hx, hy]

/-- Generic binary search `P^NP` decision tree over `[lo, lo + 2 ^ d)`, where query `Q m` tests
`idx < m` (branching `onTrue` to the lower half and `onFalse` to the upper half). -/
private def binSearchTreeLT {n : ℕ} (w : ℕ) (Q : ℕ → DNF n) (hQ : ∀ m, (Q m).HasWidth w)
    (out : ℕ → Bool) : ℕ → ℕ → PNPDTree n
  | 0, lo => PNPDTree.leaf (out lo)
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      PNPDTree.node w (Q mid) (hQ mid)
        (binSearchTreeLT w Q hQ out d mid) (binSearchTreeLT w Q hQ out d lo)

private theorem binSearchTreeLT_costOn_le {n : ℕ} (w : ℕ) (Q : ℕ → DNF n)
    (hQ : ∀ m, (Q m).HasWidth w) (out : ℕ → Bool) (d lo : ℕ) (x : Fin n → Bool) :
    (binSearchTreeLT w Q hQ out d lo).costOn x ≤ d * w := by
  induction d generalizing lo with
  | zero => simp [binSearchTreeLT]
  | succ d ih =>
    simp only [binSearchTreeLT, PNPDTree.costOn_node]
    rw [Nat.succ_mul]
    split_ifs
    · have := ih lo; omega
    · have := ih (lo + 2 ^ d); omega

private theorem binSearchTreeLT_eval {n : ℕ} (w : ℕ) (Q : ℕ → DNF n)
    (hQ : ∀ m, (Q m).HasWidth w) (out : ℕ → Bool) (d lo : ℕ) (x : Fin n → Bool) (idx : ℕ)
    (hspec : ∀ m, 1 ≤ m → ((Q m).eval x = true ↔ idx < m))
    (hlo : lo ≤ idx) (hhi : idx < lo + 2 ^ d) :
    (binSearchTreeLT w Q hQ out d lo).eval x = out idx := by
  induction d generalizing lo with
  | zero =>
    have heq : lo = idx := by omega
    simp [binSearchTreeLT, heq]
  | succ d ih =>
    simp only [binSearchTreeLT, PNPDTree.eval_node]
    set mid := lo + 2 ^ d
    have hmid1 : 1 ≤ mid := by
      have : 1 ≤ 2 ^ d := Nat.one_le_two_pow
      omega
    have _ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    cases hq : (Q mid).eval x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hge : mid ≤ idx := by
        by_contra hlt
        push Not at hlt
        have := (hspec mid hmid1).2 hlt
        rw [hq] at this
        exact Bool.false_ne_true this
      exact ih mid hge (by omega)
    · simp only [↓reduceIte]
      have hlt : idx < mid := (hspec mid hmid1).1 hq
      exact ih lo hlo hlt

/-! ### Inequality (1): Arbitrary bipartition simulation -/

/-- A boolean function `f : {0, 1}^n → {0, 1}` equipped with an arbitrary bipartition `P` of its
coordinates between Alice (`P i = false`) and Bob (`P i = true`). -/
@[expose] def bipartitionFun {n : ℕ} (P : Fin n → Bool) (f : (Fin n → Bool) → Bool)
    (x y : Fin n → Bool) : Bool :=
  f (fun i => if P i then y i else x i)

private def conjRect {n : ℕ} (P : Fin n → Bool) (C : Conjunction n) :
    Rect (Fin n → Bool) (Fin n → Bool) :=
  ⟨{x | ∀ l ∈ C.lits, P l.var = false → x l.var = l.val},
   {y | ∀ l ∈ C.lits, P l.var = true → y l.var = l.val}⟩

private theorem conjRect_mem_iff {n : ℕ} (P : Fin n → Bool) (C : Conjunction n)
    (x y : Fin n → Bool) :
    (conjRect P C).Mem x y ↔ C.eval (fun i => if P i then y i else x i) = true := by
  simp only [conjRect, Rect.mem_iff, Set.mem_ofPred_eq, Conjunction.eval_eq_true]
  constructor
  · rintro ⟨hx, hy⟩ l hl
    cases hP : P l.var
    · simpa [hP] using hx l hl hP
    · simpa [hP] using hy l hl hP
  · intro h
    refine ⟨fun l hl hP => ?_, fun l hl hP => ?_⟩
    · simpa [hP] using h l hl
    · simpa [hP] using h l hl

private noncomputable def simulateDNFQuery {n k : ℕ} (P : Fin n → Bool) (D : DNF n) :
    RectUnion (Fin n → Bool) (Fin n → Bool) (k * Nat.clog 2 (2 * n + 1)) := by
  classical
  let l : List (Conjunction n) := D.terms.toFinset.toList
  exact ⟨fun i => if hi : i.val < l.length then conjRect P l[i.val] else ⟨∅, ∅⟩⟩

private theorem simulateDNFQuery_mem_iff {n k : ℕ} (P : Fin n → Bool) (D : DNF n)
    (hD : D.HasWidth k) (x y : Fin n → Bool) :
    (simulateDNFQuery (k := k) P D).Mem x y ↔
      D.eval (fun i => if P i then y i else x i) = true := by
  classical
  let F : Finset (Conjunction n) := D.terms.toFinset
  let l : List (Conjunction n) := F.toList
  have hlen : l.length ≤ 2 ^ (k * Nat.clog 2 (2 * n + 1)) := by
    have hcard : F.card ≤ (2 * n + 1) ^ k :=
      card_conjunctions_le F fun C hC => hD C (List.mem_toFinset.mp hC)
    calc
      l.length = F.card := Finset.length_toList F
      _ ≤ (2 * n + 1) ^ k := hcard
      _ ≤ 2 ^ (k * Nat.clog 2 (2 * n + 1)) := pow_le_two_pow_mul_clog (2 * n + 1) k
  rw [DNF.eval_eq_true_iff]
  rw [RectUnion.mem_iff]; unfold simulateDNFQuery
  constructor
  · rintro ⟨i, hi⟩
    change (if h : i.val < l.length then conjRect P l[i.val] else ⟨∅, ∅⟩).Mem x y at hi
    by_cases hlt : i.val < l.length
    · rw [dite_eq_left_of_eq_true (eq_true hlt)] at hi
      refine ⟨l[i.val], List.mem_toFinset.mp (Finset.mem_toList.mp (List.getElem_mem hlt)), ?_⟩
      exact (conjRect_mem_iff P l[i.val] x y).1 hi
    · rw [dite_eq_right_of_eq_false (eq_false hlt)] at hi
      simp [Rect.mem_iff] at hi
  · rintro ⟨C, hC, hCx⟩
    have hlmem : C ∈ l := Finset.mem_toList.mpr (List.mem_toFinset.mpr hC)
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hlmem
    refine ⟨⟨j, lt_of_lt_of_le hj hlen⟩, ?_⟩
    change (if h : j < l.length then conjRect P l[j] else ⟨∅, ∅⟩).Mem x y
    rw [dite_eq_left_of_eq_true (eq_true hj)]
    exact (conjRect_mem_iff P l[j] x y).2 hCx

private noncomputable def simulatePNPDTree {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Bool) :
    PNPDTree n → PNPProtocol (Fin n → Bool) (Fin n → Bool)
  | .leaf b => PNPProtocol.leaf b
  | .node k D _ t₀ t₁ =>
      if hk : 1 ≤ k then
        have hclog : 1 ≤ Nat.clog 2 (2 * n + 1) := by
          by_contra h
          have hc0 : Nat.clog 2 (2 * n + 1) = 0 := by omega
          have hle := Nat.le_pow_clog Nat.one_lt_two (2 * n + 1)
          rw [hc0] at hle
          omega
        PNPProtocol.node (k * Nat.clog 2 (2 * n + 1)) (Nat.mul_pos hk hclog)
          (simulateDNFQuery (k := k) P D)
          (simulatePNPDTree hn P t₀) (simulatePNPDTree hn P t₁)
      else
        if D.terms.isEmpty then simulatePNPDTree hn P t₀ else simulatePNPDTree hn P t₁

private theorem simulatePNPDTree_eval {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Bool)
    (T : PNPDTree n) (x y : Fin n → Bool) :
    (simulatePNPDTree hn P T).eval x y = T.eval (fun i => if P i then y i else x i) := by
  induction T with
  | leaf b => simp [simulatePNPDTree]
  | node k D hD t₀ t₁ ih₀ ih₁ =>
    classical
    unfold simulatePNPDTree
    by_cases hk : 1 ≤ k
    · rw [dite_eq_left_of_eq_true (eq_true hk), PNPProtocol.eval_node, PNPDTree.eval_node]
      have hiff := simulateDNFQuery_mem_iff P D hD x y
      by_cases hmem : (simulateDNFQuery (k := k) P D).Mem x y
      · simp [hmem, hiff.1 hmem, ih₁]
      · have hfalse : D.eval (fun i => if P i then y i else x i) = false :=
          Bool.eq_false_iff.mpr (mt hiff.2 hmem)
        simp [hmem, hfalse, ih₀]
    · rw [dite_eq_right_of_eq_false (eq_false hk), PNPDTree.eval_node]
      have hk0 : k = 0 := by omega
      cases hterms : D.terms with
      | nil =>
        have hDf : D.eval (fun i => if P i then y i else x i) = false := by
          simp [DNF.eval_eq_any, hterms]
        simp [hDf, ih₀]
      | cons C cs =>
        have hCw : C.width = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ hD C (by simp [hterms]))
        have hCempty : C.lits = ∅ := Finset.card_eq_zero.mp hCw
        have hDt : D.eval (fun i => if P i then y i else x i) = true := by
          rw [DNF.eval_eq_true_iff]
          exact ⟨C, by simp [hterms], by simp [Conjunction.eval_eq_decide, hCempty]⟩
        simp [hDt, ih₁]

private theorem simulatePNPDTree_costOn {n : ℕ} (hn : 1 ≤ n) (P : Fin n → Bool)
    (T : PNPDTree n) (x y : Fin n → Bool) :
    (simulatePNPDTree hn P T).costOn x y ≤
      T.costOn (fun i => if P i then y i else x i) * Nat.clog 2 (2 * n + 1) := by
  induction T with
  | leaf b => simp [simulatePNPDTree]
  | node k D hD t₀ t₁ ih₀ ih₁ =>
    classical
    unfold simulatePNPDTree
    by_cases hk : 1 ≤ k
    · rw [dite_eq_left_of_eq_true (eq_true hk), PNPProtocol.costOn_node, PNPDTree.costOn_node]
      have hiff := simulateDNFQuery_mem_iff P D hD x y
      by_cases hmem : (simulateDNFQuery (k := k) P D).Mem x y
      · simp only [hmem, ↓reduceIte, hiff.1 hmem, Nat.add_mul]
        exact Nat.add_le_add_left ih₁ _
      · have hfalse : D.eval (fun i => if P i then y i else x i) = false :=
          Bool.eq_false_iff.mpr (mt hiff.2 hmem)
        simp only [hmem, ↓reduceIte, hfalse, Bool.false_eq_true, Nat.add_mul]
        exact Nat.add_le_add_left ih₀ _
    · rw [dite_eq_right_of_eq_false (eq_false hk), PNPDTree.costOn_node]
      have hk0 : k = 0 := by omega
      cases hterms : D.terms with
      | nil =>
        have hDf : D.eval (fun i => if P i then y i else x i) = false := by
          simp [DNF.eval_eq_any, hterms]
        simpa [hk0, hDf] using ih₀
      | cons C cs =>
        have hCw : C.width = 0 := Nat.eq_zero_of_le_zero (hk0 ▸ hD C (by simp [hterms]))
        have hCempty : C.lits = ∅ := Finset.card_eq_zero.mp hCw
        have hDt : D.eval (fun i => if P i then y i else x i) = true := by
          rw [DNF.eval_eq_true_iff]
          exact ⟨C, by simp [hterms], by simp [Conjunction.eval_eq_decide, hCempty]⟩
        simpa [hk0, hDt] using ih₁

/-- Inequality (1): simulating any `P^NP` decision tree for `f` under an arbitrary bipartition `P`
yields a `P^NP` communication protocol of cost at most `P^{NPdt}(f) · ⌈log₂ (2n + 1)⌉`. -/
theorem pnpcc_bipartitionFun_le {n : ℕ} (P : Fin n → Bool) (f : (Fin n → Bool) → Bool) :
    pnpcc (bipartitionFun P f) ≤ pnpdt f * Nat.clog 2 (2 * n + 1) := by
  by_cases hn : 1 ≤ n
  · obtain ⟨T, hTe, hTc⟩ := hasPNPDTreeOn_pnpdt f
    apply pnpccPartial_le_of_hasPNPProtocolOn
    refine ⟨simulatePNPDTree hn P T, fun x y _ => ?_, ?_⟩
    · rw [simulatePNPDTree_eval hn P T x y, bipartitionFun]
      exact hTe _ (Set.mem_univ _)
    · rw [PNPProtocol.cost_le_iff]
      intro x y
      calc
        (simulatePNPDTree hn P T).costOn x y
            ≤ T.costOn (fun i => if P i then y i else x i) * Nat.clog 2 (2 * n + 1) :=
              simulatePNPDTree_costOn hn P T x y
        _ ≤ T.cost * Nat.clog 2 (2 * n + 1) :=
              Nat.mul_le_mul_right _ (T.costOn_le_cost _)
        _ ≤ pnpdt f * Nat.clog 2 (2 * n + 1) := Nat.mul_le_mul_right _ hTc
  · have hn0 : n = 0 := by omega
    subst hn0
    apply pnpccPartial_le_of_hasPNPProtocolOn
    refine ⟨PNPProtocol.leaf (f Fin.elim0), fun x y _ => ?_, ?_⟩
    · simp only [PNPProtocol.eval_leaf, bipartitionFun]
      congr 1; funext i; exact Fin.elim0 i
    · rw [PNPProtocol.cost_le_iff]; intro x y; simp

/-- Inequality (1), asymptotic form: there exists `C > 0` such that for all `n ≥ 2`, all
bipartitions `P`, and all `f : {0, 1}^n → {0, 1}`,
`P^{NPcc}(bipartitionFun P f) ≤ C · P^{NPdt}(f) · log₂ n`. -/
theorem pnpcc_bipartitionFun_asymptotic :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (P : Fin n → Bool) (f : (Fin n → Bool) → Bool),
      (pnpcc (bipartitionFun P f) : ℝ) ≤ C * (pnpdt f : ℝ) * Real.logb 2 n := by
  refine ⟨4, by norm_num, fun n hn P f => ?_⟩
  have hnat : (pnpcc (bipartitionFun P f) : ℝ) ≤
      (pnpdt f : ℝ) * (Nat.clog 2 (2 * n + 1) : ℝ) := by
    exact_mod_cast pnpcc_bipartitionFun_le P f
  have hclog := clog_two_mul_add_one_le_four_logb hn
  have hnonneg : (0 : ℝ) ≤ (pnpdt f : ℝ) := Nat.cast_nonneg _
  calc
    (pnpcc (bipartitionFun P f) : ℝ)
        ≤ (pnpdt f : ℝ) * (Nat.clog 2 (2 * n + 1) : ℝ) := hnat
    _ ≤ (pnpdt f : ℝ) * (4 * Real.logb 2 n) := mul_le_mul_of_nonneg_left hclog hnonneg
    _ = 4 * (pnpdt f : ℝ) * Real.logb 2 n := by ring

/-! ### Fact 4: Quadratic relation between `DL^dt` and `P^{NPdt}` -/

private theorem pnpdtree_to_rules {n : ℕ} (T : PNPDTree n) :
    ∀ (c : ℕ) (C : Conjunction n) (S : Set (Fin n → Bool)),
      (∀ x ∈ S, C.eval x = true) →
      (∀ x ∈ S, T.costOn x ≤ c) →
      ∃ rs : List (Conjunction n × Bool),
        (∀ r ∈ rs, r.1.width ≤ C.width + c) ∧
        (∀ r ∈ rs, ∀ x, r.1.eval x = true → C.eval x = true) ∧
        (∀ x ∈ S, ∃ r, rs.find? (fun r => r.1.eval x) = some r ∧ r.2 = T.eval x) := by
  induction T with
  | leaf b =>
    intro c C S hC _
    refine ⟨[(C, b)], ?_, ?_, ?_⟩
    · intro r hr; simp only [List.mem_singleton] at hr; subst hr; exact Nat.le_add_right _ _
    · intro r hr x hx; simp only [List.mem_singleton] at hr; subst hr; exact hx
    · intro x hx; exact ⟨(C, b), by simp [List.find?, hC x hx], rfl⟩
  | node k D hD t₀ t₁ ih₀ ih₁ =>
    intro c C S hC hcost
    by_cases hne : S.Nonempty
    · obtain ⟨x₀, hx₀⟩ := hne
      have hk : k ≤ c := by
        have := hcost x₀ hx₀
        simp only [PNPDTree.costOn_node] at this
        omega
      have hterms : ∀ (ts : List (Conjunction n)), (∀ C' ∈ ts, C' ∈ D.terms) →
          ∃ rs₁ : List (Conjunction n × Bool),
            (∀ r ∈ rs₁, r.1.width ≤ C.width + c) ∧
            (∀ r ∈ rs₁, ∀ x, r.1.eval x = true →
              C.eval x = true ∧ ∃ C' ∈ ts, C'.eval x = true) ∧
            (∀ x ∈ S, (∃ C' ∈ ts, C'.eval x = true) →
              ∃ r, rs₁.find? (fun r => r.1.eval x) = some r ∧ r.2 = t₁.eval x) := by
        intro ts
        induction ts with
        | nil =>
          intro _
          exact ⟨[], by simp, by simp, fun x _ ⟨C', hC', _⟩ => by simp at hC'⟩
        | cons C' rest ihrest =>
          intro hts
          have hC'mem : C' ∈ D.terms := hts C' (List.mem_cons_self ..)
          have hC'w : C'.width ≤ k := hD C' hC'mem
          let S' : Set (Fin n → Bool) := {x ∈ S | C'.eval x = true}
          have hS'C : ∀ x ∈ S', (C.and C').eval x = true := by
            intro x ⟨hxS, hxC'⟩
            rw [Conjunction.eval_and, hC x hxS, hxC']; rfl
          have hS'cost : ∀ x ∈ S', t₁.costOn x ≤ c - k := by
            intro x ⟨hxS, hxC'⟩
            have hDx : D.eval x = true := (DNF.eval_eq_true_iff D x).2 ⟨C', hC'mem, hxC'⟩
            have hc := hcost x hxS
            simp only [PNPDTree.costOn_node, hDx, ↓reduceIte] at hc
            omega
          obtain ⟨rs', hrs'w, hrs'imp, hrs'eval⟩ := ih₁ (c - k) (C.and C') S' hS'C hS'cost
          obtain ⟨rsRest, hRestW, hRestImp, hRestEval⟩ :=
            ihrest fun C'' hC'' => hts C'' (List.mem_cons_of_mem C' hC'')
          refine ⟨rs' ++ rsRest, ?_, ?_, ?_⟩
          · intro r hr
            rcases List.mem_append.mp hr with hr' | hr'
            · have hw1 := hrs'w r hr'
              have hw2 := Conjunction.width_and_le C C'
              omega
            · exact hRestW r hr'
          · intro r hr x hx
            rcases List.mem_append.mp hr with hr' | hr'
            · have hCC' := hrs'imp r hr' x hx
              rw [Conjunction.eval_and, Bool.and_eq_true] at hCC'
              exact ⟨hCC'.1, ⟨C', List.mem_cons_self .., hCC'.2⟩⟩
            · obtain ⟨hCx, C'', hC'', hC''x⟩ := hRestImp r hr' x hx
              exact ⟨hCx, ⟨C'', List.mem_cons_of_mem C' hC'', hC''x⟩⟩
          · intro x hxS ⟨C'', hC'', hC''x⟩
            by_cases hxC' : C'.eval x = true
            · obtain ⟨r, hrfind, hreval⟩ := hrs'eval x ⟨hxS, hxC'⟩
              refine ⟨r, ?_, hreval⟩
              rw [List.find?_append, hrfind]; rfl
            · have hnone : rs'.find? (fun r => r.1.eval x) = none := by
                rw [List.find?_eq_none]
                intro r hr hrx
                have hCC' := hrs'imp r hr x (by simpa using hrx)
                rw [Conjunction.eval_and, Bool.and_eq_true] at hCC'
                exact hxC' hCC'.2
              have hC''rest : ∃ C''' ∈ rest, C'''.eval x = true := by
                rcases List.mem_cons.mp hC'' with rfl | hmem
                · exact absurd hC''x hxC'
                · exact ⟨C'', hmem, hC''x⟩
              obtain ⟨r, hrfind, hreval⟩ := hRestEval x hxS hC''rest
              refine ⟨r, ?_, hreval⟩
              rw [List.find?_append, hnone]; exact hrfind
      obtain ⟨rs₁, hrs₁w, hrs₁imp, hrs₁eval⟩ := hterms D.terms (fun _ h => h)
      let S₀ : Set (Fin n → Bool) := {x ∈ S | D.eval x = false}
      have hS₀cost : ∀ x ∈ S₀, t₀.costOn x ≤ c - k := by
        intro x ⟨hxS, hxD⟩
        have hc := hcost x hxS
        simp only [PNPDTree.costOn_node, hxD, Bool.false_eq_true, ↓reduceIte] at hc
        omega
      obtain ⟨rs₀, hrs₀w, hrs₀imp, hrs₀eval⟩ :=
        ih₀ (c - k) C S₀ (fun x hx => hC x hx.1) hS₀cost
      refine ⟨rs₁ ++ rs₀, ?_, ?_, ?_⟩
      · intro r hr
        rcases List.mem_append.mp hr with hr' | hr'
        · exact hrs₁w r hr'
        · have := hrs₀w r hr'; omega
      · intro r hr x hx
        rcases List.mem_append.mp hr with hr' | hr'
        · exact (hrs₁imp r hr' x hx).1
        · exact hrs₀imp r hr' x hx
      · intro x hxS
        cases hDx : D.eval x
        · have hnone : rs₁.find? (fun r => r.1.eval x) = none := by
            rw [List.find?_eq_none]
            intro r hr hrx
            obtain ⟨_, C', hC', hC'x⟩ := hrs₁imp r hr x (by simpa using hrx)
            have hDt : D.eval x = true := (DNF.eval_eq_true_iff D x).2 ⟨C', hC', hC'x⟩
            rw [hDx] at hDt
            exact Bool.false_ne_true hDt
          obtain ⟨r, hrfind, hreval⟩ := hrs₀eval x ⟨hxS, hDx⟩
          refine ⟨r, ?_, ?_⟩
          · rw [List.find?_append, hnone]; exact hrfind
          · simp [PNPDTree.eval_node, hDx, hreval]
        · have hex : ∃ C' ∈ D.terms, C'.eval x = true := (DNF.eval_eq_true_iff D x).1 hDx
          obtain ⟨r, hrfind, hreval⟩ := hrs₁eval x hxS hex
          refine ⟨r, ?_, ?_⟩
          · rw [List.find?_append, hrfind]; rfl
          · simp [PNPDTree.eval_node, hDx, hreval]
    · exact ⟨[], by simp, by simp, fun x hx => absurd ⟨x, hx⟩ hne⟩

/-- Fact 4 (first inequality, partial functions): `DL^dt(f) ≤ P^{NPdt}(f)`. -/
theorem dldtPartial_le_pnpdtPartial {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    dldtPartial Dom f ≤ pnpdtPartial Dom f := by
  obtain ⟨T, hTe, hTc⟩ := hasPNPDTreeOn_pnpdtPartial Dom f
  obtain ⟨rs, hrsw, _, hrseval⟩ := pnpdtree_to_rules T (pnpdtPartial Dom f) (Conjunction.empty n)
    Dom (fun _ _ => Conjunction.eval_empty _) (fun x _ => le_trans (T.costOn_le_cost x) hTc)
  apply dldtPartial_le_of_hasConjunctionDLOn
  refine ⟨⟨rs, false⟩, ?_, fun x hx => ?_⟩
  · intro r hr
    simpa [Conjunction.width_empty] using hrsw r hr
  · obtain ⟨r, hrfind, hreval⟩ := hrseval x hx
    simp only [ConjunctionDL.eval_eq_match, hrfind, hreval, hTe x hx]

/-- Fact 4 (first inequality, total functions): `DL^dt(f) ≤ P^{NPdt}(f)`. -/
theorem dldt_le_pnpdt {n : ℕ} (f : (Fin n → Bool) → Bool) : dldt f ≤ pnpdt f :=
  dldtPartial_le_pnpdtPartial Set.univ f

private def dedupRules {n : ℕ} (seen : Finset (Conjunction n)) :
    List (Conjunction n × Bool) → List (Conjunction n × Bool)
  | [] => []
  | r :: rs =>
      if r.1 ∈ seen then dedupRules seen rs else r :: dedupRules (insert r.1 seen) rs

private theorem dedupRules_mem_subset {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) :
    ∀ r ∈ dedupRules seen rs, r ∈ rs ∧ r.1 ∉ seen := by
  induction rs generalizing seen with
  | nil => intro r hr; simp [dedupRules] at hr
  | cons r₀ rs ih =>
    intro r hr
    unfold dedupRules at hr
    by_cases hmem : r₀.1 ∈ seen
    · simp only [hmem, ↓reduceIte] at hr
      obtain ⟨h1, h2⟩ := ih seen r hr
      exact ⟨List.mem_cons_of_mem r₀ h1, h2⟩
    · simp only [hmem, ↓reduceIte] at hr
      rcases List.mem_cons.mp hr with rfl | hr'
      · exact ⟨List.mem_cons_self .., hmem⟩
      · obtain ⟨h1, h2⟩ := ih (insert r₀.1 seen) r hr'
        exact ⟨List.mem_cons_of_mem r₀ h1, fun hs => h2 (Finset.mem_insert_of_mem hs)⟩

private theorem dedupRules_nodup {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) :
    ((dedupRules seen rs).map Prod.fst).Nodup := by
  induction rs generalizing seen with
  | nil => simp [dedupRules]
  | cons r₀ rs ih =>
    unfold dedupRules
    by_cases hmem : r₀.1 ∈ seen
    · simp only [hmem, ↓reduceIte]; exact ih seen
    · simp only [hmem, ↓reduceIte, List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (insert r₀.1 seen)⟩
      intro hdup
      rcases List.mem_map.mp hdup with ⟨r, hr, hreq⟩
      have hnot := (dedupRules_mem_subset (insert r₀.1 seen) rs r hr).2
      rw [hreq] at hnot
      exact hnot (Finset.mem_insert_self r₀.1 seen)

private theorem dedupRules_find?_eq {n : ℕ} (seen : Finset (Conjunction n))
    (rs : List (Conjunction n × Bool)) (x : Fin n → Bool)
    (hseen : ∀ C ∈ seen, C.eval x = false) :
    (dedupRules seen rs).find? (fun r => r.1.eval x) = rs.find? (fun r => r.1.eval x) := by
  induction rs generalizing seen with
  | nil => simp [dedupRules]
  | cons r₀ rs ih =>
    unfold dedupRules
    by_cases hmem : r₀.1 ∈ seen
    · simp only [hmem, ↓reduceIte, List.find?_cons, hseen r₀.1 hmem]
      exact ih seen hseen
    · simp only [hmem, ↓reduceIte, List.find?_cons]
      cases heval : r₀.1.eval x
      · refine ih (insert r₀.1 seen) fun C hC => ?_
        rcases Finset.mem_insert.mp hC with rfl | hCs
        · exact heval
        · exact hseen C hCs
      · rfl

/-- Fact 4 (second inequality, partial functions):
`P^{NPdt}(f) ≤ DL^dt(f)^2 · ⌈log₂ (2n + 1)⌉`. -/
theorem pnpdtPartial_le_dldtPartial_sq {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    pnpdtPartial Dom f ≤ dldtPartial Dom f ^ 2 * Nat.clog 2 (2 * n + 1) := by
  classical
  set k := dldtPartial Dom f
  obtain ⟨L, hLw, hLe⟩ := hasConjunctionDLOn_dldtPartial Dom f
  change L.HasWidth k at hLw
  by_cases hk0 : k = 0
  · rw [hk0] at hLw
    apply pnpdtPartial_le_of_hasPNPDTreeOn
    refine ⟨PNPDTree.leaf (L.eval (fun _ => false)), fun x hx => ?_, ?_⟩
    · simp only [PNPDTree.eval_leaf]
      rw [ConjunctionDL.eval_const_of_hasWidth_zero L hLw (fun _ => false) x, hLe x hx]
    · rw [PNPDTree.cost_le_iff]; intro _; simp
  · let full : List (Conjunction n × Bool) := L.rules ++ [(Conjunction.empty n, L.default)]
    let rs : List (Conjunction n × Bool) := dedupRules ∅ full
    have hrsW : ∀ r ∈ rs, r.1.width ≤ k := by
      intro r hr
      have hmem : r ∈ full := (dedupRules_mem_subset ∅ full r hr).1
      rcases List.mem_append.mp hmem with h1 | h2
      · exact hLw r h1
      · simp only [List.mem_singleton] at h2; subst h2; simp
    have hrsLen : rs.length ≤ (2 * n + 1) ^ k := by
      have hnodup : (rs.map Prod.fst).Nodup := dedupRules_nodup ∅ full
      have hcard : (rs.map Prod.fst).toFinset.card ≤ (2 * n + 1) ^ k := by
        apply card_conjunctions_le
        intro C hC
        rcases List.mem_map.mp (List.mem_toFinset.mp hC) with ⟨r, hr, rfl⟩
        exact hrsW r hr
      calc
        rs.length = (rs.map Prod.fst).length := (List.length_map Prod.fst).symm
        _ = (rs.map Prod.fst).toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
        _ ≤ (2 * n + 1) ^ k := hcard
    have hrsFind : ∀ x : Fin n → Bool,
        ∃ r, rs.find? (fun r => r.1.eval x) = some r ∧ r.2 = L.eval x := by
      intro x
      have hdedup : rs.find? (fun r => r.1.eval x) = full.find? (fun r => r.1.eval x) :=
        dedupRules_find?_eq ∅ full x (by simp)
      rw [hdedup]
      rw [ConjunctionDL.eval_eq_match]
      cases hf : L.rules.find? (fun r => r.1.eval x) with
      | some r =>
        refine ⟨r, ?_, rfl⟩
        rw [List.find?_append, hf]; rfl
      | none =>
        refine ⟨(Conjunction.empty n, L.default), ?_, rfl⟩
        rw [List.find?_append, hf]
        simp [List.find?, Conjunction.eval_empty]
    let d := k * Nat.clog 2 (2 * n + 1)
    have hpow : rs.length ≤ 2 ^ d := le_trans hrsLen (pow_le_two_pow_mul_clog (2 * n + 1) k)
    let Q : ℕ → DNF n := fun m => ⟨(rs.take m).map Prod.fst⟩
    have hQ : ∀ m, (Q m).HasWidth k := by
      intro m C hC
      rcases List.mem_map.mp hC with ⟨r, hr, rfl⟩
      exact hrsW r (List.mem_of_mem_take hr)
    let out : ℕ → Bool := fun j =>
      match rs[j]? with
      | some r => r.2
      | none => false
    apply pnpdtPartial_le_of_hasPNPDTreeOn
    refine ⟨binSearchTreeLT k Q hQ out d 0, fun x hx => ?_, ?_⟩
    · have hex : ∃ j : ℕ, ∃ hj : j < rs.length, (rs[j]).1.eval x = true := by
        obtain ⟨r, hrfind, _⟩ := hrsFind x
        have hmem := List.mem_of_find?_eq_some hrfind
        have hev := List.find?_some hrfind
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        exact ⟨j, hj, hev⟩
      let idx := Nat.find hex
      have hidx_lt : idx < rs.length := (Nat.find_spec hex).1
      have hidx_eval : (rs[idx]'hidx_lt).1.eval x = true := (Nat.find_spec hex).2
      have hidx_min : ∀ j (hj : j < rs.length), j < idx → (rs[j]'hj).1.eval x = false := by
        intro j hj hlt
        apply Bool.eq_false_iff.mpr
        intro htrue
        exact Nat.find_min hex hlt ⟨hj, htrue⟩
      have hout : out idx = L.eval x := by
        have hfind_idx : rs.find? (fun r => r.1.eval x) = some (rs[idx]'hidx_lt) := by
          rw [List.find?_eq_some_iff_getElem]
          refine ⟨hidx_eval, idx, hidx_lt, rfl, fun j hj => ?_⟩
          have hjlt : j < rs.length := lt_trans hj hidx_lt
          simp [hidx_min j hjlt hj]
        obtain ⟨r, hrfind, hreval⟩ := hrsFind x
        rw [hfind_idx] at hrfind
        have hreq : rs[idx]'hidx_lt = r := Option.some.inj hrfind
        simp only [out, List.getElem?_eq_getElem hidx_lt, hreq, hreval]
      rw [← hLe x hx, ← hout]
      refine binSearchTreeLT_eval k Q hQ out d 0 x idx ?_ (Nat.zero_le _)
        (by omega)
      intro m _
      rw [DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨C, hC, hCx⟩
        rcases List.mem_map.mp hC with ⟨r, hr, rfl⟩
        obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp hr
        rw [List.length_take] at hj
        have hjlt : j < rs.length := lt_of_lt_of_le hj (Nat.min_le_right _ _)
        have hjm : j < m := lt_of_lt_of_le hj (Nat.min_le_left _ _)
        rw [List.getElem_take] at hget
        have hev : (rs[j]'hjlt).1.eval x = true := by rw [hget]; exact hCx
        have hle : idx ≤ j := Nat.find_min' hex ⟨hjlt, hev⟩
        omega
      · intro hlt
        have hlt_take : idx < (rs.take m).length := by
          rw [List.length_take]; exact lt_min hlt hidx_lt
        refine ⟨(rs[idx]'hidx_lt).1, ?_, hidx_eval⟩
        refine List.mem_map.mpr ⟨rs[idx]'hidx_lt, ?_, rfl⟩
        have hmem := List.getElem_mem hlt_take
        simpa [List.getElem_take] using hmem
    · rw [PNPDTree.cost_le_iff]
      intro x
      have h := binSearchTreeLT_costOn_le k Q hQ out d 0 x
      calc
        (binSearchTreeLT k Q hQ out d 0).costOn x ≤ d * k := h
        _ = k ^ 2 * Nat.clog 2 (2 * n + 1) := by dsimp [d]; ring

/-- Fact 4 (second inequality, total functions):
`P^{NPdt}(f) ≤ DL^dt(f)^2 · ⌈log₂ (2n + 1)⌉`. -/
theorem pnpdt_le_dldt_sq {n : ℕ} (f : (Fin n → Bool) → Bool) :
    pnpdt f ≤ dldt f ^ 2 * Nat.clog 2 (2 * n + 1) :=
  pnpdtPartial_le_dldtPartial_sq Set.univ f

/-- Fact 4 (asymptotic form for partial and total functions): for all `n ≥ 2`,
`DL^dt(f) ≤ P^{NPdt}(f) ≤ C · DL^dt(f)^2 · log₂ n`. -/
theorem fact4_pnpdt_dldt :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 2 ≤ n → ∀ (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool),
      (dldtPartial Dom f : ℝ) ≤ (pnpdtPartial Dom f : ℝ) ∧
      (pnpdtPartial Dom f : ℝ) ≤ C * (dldtPartial Dom f : ℝ) ^ 2 * Real.logb 2 n := by
  refine ⟨4, by norm_num, fun n hn Dom f => ⟨?_, ?_⟩⟩
  · exact_mod_cast dldtPartial_le_pnpdtPartial Dom f
  · have hnat : (pnpdtPartial Dom f : ℝ) ≤
        (dldtPartial Dom f : ℝ) ^ 2 * (Nat.clog 2 (2 * n + 1) : ℝ) := by
      exact_mod_cast pnpdtPartial_le_dldtPartial_sq Dom f
    have hclog := clog_two_mul_add_one_le_four_logb hn
    have hnonneg : (0 : ℝ) ≤ (dldtPartial Dom f : ℝ) ^ 2 := sq_nonneg _
    calc
      (pnpdtPartial Dom f : ℝ)
          ≤ (dldtPartial Dom f : ℝ) ^ 2 * (Nat.clog 2 (2 * n + 1) : ℝ) := hnat
      _ ≤ (dldtPartial Dom f : ℝ) ^ 2 * (4 * Real.logb 2 n) :=
            mul_le_mul_of_nonneg_left hclog hnonneg
      _ = 4 * (dldtPartial Dom f : ℝ) ^ 2 * Real.logb 2 n := by ring

/-! ### Fact 5: Quadratic relation between `DL^cc` and `P^{NPcc}` -/

private def dlccLenBound (c : ℕ) : ℕ :=
  if c = 0 then 1 else 4 ^ c - 1

private theorem dlccLenBound_step {c k : ℕ} (hk : 1 ≤ k) (hkc : k ≤ c) :
    (2 ^ k + 1) * dlccLenBound (c - k) ≤ 4 ^ c - 1 := by
  have h2k_ge : 2 ≤ 2 ^ k := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hk
  have h2k_sq : 2 ^ k * 2 ^ k = 4 ^ k := by
    rw [← mul_pow]; norm_num
  have h2k_plus2 : 2 ^ k + 2 ≤ 4 ^ k := by
    calc
      2 ^ k + 2 ≤ 2 ^ k + 2 ^ k := Nat.add_le_add_left h2k_ge _
      _ = 2 * 2 ^ k := by ring
      _ ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right _ h2k_ge
      _ = 4 ^ k := h2k_sq
  have h4k_pos : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
  by_cases hck : c = k
  · subst hck
    simp only [Nat.sub_self, dlccLenBound, ↓reduceIte, mul_one]
    omega
  · have hpos : c - k ≠ 0 := by omega
    simp only [dlccLenBound, hpos, ↓reduceIte]
    have h4mul : 4 ^ k * 4 ^ (c - k) = 4 ^ c := by
      rw [← pow_add, Nat.add_sub_of_le hkc]
    have hle1 : (2 ^ k + 1) * (4 ^ (c - k) - 1) ≤ 4 ^ k * (4 ^ (c - k) - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have hsub : 4 ^ k * (4 ^ (c - k) - 1) = 4 ^ c - 4 ^ k := by
      rw [Nat.mul_sub_left_distrib, mul_one, h4mul]
    omega

private theorem pnpProtocol_to_rules {X Y : Type*} (P : PNPProtocol X Y) :
    ∀ (c : ℕ) (R : Rect X Y) (S : Set (X × Y)),
      (∀ p ∈ S, R.Mem p.1 p.2) →
      (∀ p ∈ S, P.costOn p.1 p.2 ≤ c) →
      ∃ rs : List (Rect X Y × Bool),
        rs.length ≤ dlccLenBound c ∧
        (∀ r ∈ rs, ∀ x y, r.1.Mem x y → R.Mem x y) ∧
        (∀ p ∈ S, ∃ (j : ℕ) (hj : j < rs.length),
          (rs[j]'hj).1.Mem p.1 p.2 ∧
          (∀ j' (hj' : j' < rs.length), j' < j → ¬(rs[j']'hj').1.Mem p.1 p.2) ∧
          (rs[j]'hj).2 = P.eval p.1 p.2) := by
  induction P with
  | leaf b =>
    intro c R S hR _
    refine ⟨[(R, b)], ?_, ?_, ?_⟩
    · unfold dlccLenBound
      split_ifs with hc0
      · simp
      · have : 4 ≤ 4 ^ c := by
          calc
            4 = 4 ^ 1 := by norm_num
            _ ≤ 4 ^ c := Nat.pow_le_pow_right (by norm_num) (by omega)
        simp; omega
    · intro r hr x y hxy; simp only [List.mem_singleton] at hr; subst hr; exact hxy
    · intro p hp
      refine ⟨0, by simp, hR p hp, fun j' _ hj' => absurd hj' (Nat.not_lt_zero _), by simp⟩
  | node k hk U p₀ p₁ ih₀ ih₁ =>
    intro c R S hR hcost
    by_cases hne : S.Nonempty
    · obtain ⟨p_ex, hp_ex⟩ := hne
      have hkc : k ≤ c := by
        classical
        have hc := hcost p_ex hp_ex
        rw [PNPProtocol.costOn_node] at hc
        omega
      have hc0 : c ≠ 0 := by omega
      have hfin : ∀ (m : ℕ) (_hm : m ≤ 2 ^ k),
          ∃ rs₁ : List (Rect X Y × Bool),
            rs₁.length ≤ m * dlccLenBound (c - k) ∧
            (∀ r ∈ rs₁, ∀ x y, r.1.Mem x y →
              R.Mem x y ∧ ∃ i : Fin (2 ^ k), i.val < m ∧ (U.rects i).Mem x y) ∧
            (∀ p ∈ S, (∃ i : Fin (2 ^ k), i.val < m ∧ (U.rects i).Mem p.1 p.2) →
              ∃ (j : ℕ) (hj : j < rs₁.length),
                (rs₁[j]'hj).1.Mem p.1 p.2 ∧
                (∀ j' (hj' : j' < rs₁.length), j' < j → ¬(rs₁[j']'hj').1.Mem p.1 p.2) ∧
                (rs₁[j]'hj).2 = p₁.eval p.1 p.2) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨[], by simp, by simp, fun p _ ⟨i, hi, _⟩ => absurd hi (Nat.not_lt_zero _)⟩
        | succ m ihm =>
          intro hm
          obtain ⟨rsPrev, hPrevLen, hPrevImp, hPrevEval⟩ := ihm (Nat.le_of_succ_le hm)
          let idx : Fin (2 ^ k) := ⟨m, hm⟩
          let S' : Set (X × Y) := {p ∈ S | (U.rects idx).Mem p.1 p.2}
          have hS'R : ∀ p ∈ S', (R.inter (U.rects idx)).Mem p.1 p.2 := by
            intro p ⟨hpS, hpU⟩
            exact (Rect.mem_inter R (U.rects idx) p.1 p.2).2 ⟨hR p hpS, hpU⟩
          have hS'cost : ∀ p ∈ S', p₁.costOn p.1 p.2 ≤ c - k := by
            classical
            intro p ⟨hpS, hpU⟩
            have hUm : U.Mem p.1 p.2 := ⟨idx, hpU⟩
            have hc := hcost p hpS
            rw [PNPProtocol.costOn_node] at hc
            simp only [hUm, ↓reduceIte] at hc
            omega
          obtain ⟨rsCur, hCurLen, hCurImp, hCurEval⟩ :=
            ih₁ (c - k) (R.inter (U.rects idx)) S' hS'R hS'cost
          refine ⟨rsPrev ++ rsCur, ?_, ?_, ?_⟩
          · rw [List.length_append, Nat.succ_mul]
            exact Nat.add_le_add hPrevLen hCurLen
          · intro r hr x y hxy
            rcases List.mem_append.mp hr with hr' | hr'
            · obtain ⟨hRx, i, hi, hUi⟩ := hPrevImp r hr' x y hxy
              exact ⟨hRx, ⟨i, Nat.lt_succ_of_lt hi, hUi⟩⟩
            · have hRR := (Rect.mem_inter R (U.rects idx) x y).1 (hCurImp r hr' x y hxy)
              exact ⟨hRR.1, ⟨idx, Nat.lt_succ_self m, hRR.2⟩⟩
          · intro p hpS ⟨i, hi, hUi⟩
            by_cases hprev : ∃ i' : Fin (2 ^ k), i'.val < m ∧ (U.rects i').Mem p.1 p.2
            · obtain ⟨j, hj, hmem, hmin, hev⟩ := hPrevEval p hpS hprev
              have hj' : j < (rsPrev ++ rsCur).length := by
                rw [List.length_append]; omega
              refine ⟨j, hj', ?_, ?_, ?_⟩
              · rw [List.getElem_append_left hj]; exact hmem
              · intro j' hj'' hlt
                have hj'prev : j' < rsPrev.length := lt_trans hlt hj
                rw [List.getElem_append_left hj'prev]
                exact hmin j' hj'prev hlt
              · rw [List.getElem_append_left hj]; exact hev
            · have him : i = idx := by
                apply Fin.ext
                by_contra hne'
                have hne'' : i.val ≠ m := hne'
                have hlt : i.val < m := by omega
                exact hprev ⟨i, hlt, hUi⟩
              rw [him] at hUi
              obtain ⟨j, hj, hmem, hmin, hev⟩ := hCurEval p ⟨hpS, hUi⟩
              have hj' : rsPrev.length + j < (rsPrev ++ rsCur).length := by
                rw [List.length_append]; omega
              refine ⟨rsPrev.length + j, hj', ?_, ?_, ?_⟩
              · rw [List.getElem_append_right (Nat.le_add_right _ _)]
                simpa using hmem
              · intro j' hj'' hlt
                by_cases hleft : j' < rsPrev.length
                · rw [List.getElem_append_left hleft]
                  intro hjm
                  obtain ⟨_, i', hi', hUi'⟩ :=
                    hPrevImp _ (List.getElem_mem hleft) p.1 p.2 hjm
                  exact hprev ⟨i', hi', hUi'⟩
                · rw [List.getElem_append_right (Nat.le_of_not_lt hleft)]
                  exact hmin (j' - rsPrev.length) (by omega) (by omega)
              · rw [List.getElem_append_right (Nat.le_add_right _ _)]
                simpa using hev
      obtain ⟨rs₁, hrs₁Len, hrs₁Imp, hrs₁Eval⟩ := hfin (2 ^ k) le_rfl
      let S₀ : Set (X × Y) := {p ∈ S | ¬U.Mem p.1 p.2}
      have hS₀cost : ∀ p ∈ S₀, p₀.costOn p.1 p.2 ≤ c - k := by
        classical
        intro p ⟨hpS, hpU⟩
        have hc := hcost p hpS
        rw [PNPProtocol.costOn_node] at hc
        simp only [hpU, ↓reduceIte] at hc
        omega
      obtain ⟨rs₀, hrs₀Len, hrs₀Imp, hrs₀Eval⟩ :=
        ih₀ (c - k) R S₀ (fun p hp => hR p hp.1) hS₀cost
      refine ⟨rs₁ ++ rs₀, ?_, ?_, ?_⟩
      · simp only [dlccLenBound, hc0, ↓reduceIte]
        calc
          (rs₁ ++ rs₀).length = rs₁.length + rs₀.length := List.length_append
          _ ≤ 2 ^ k * dlccLenBound (c - k) + dlccLenBound (c - k) :=
                Nat.add_le_add hrs₁Len hrs₀Len
          _ = (2 ^ k + 1) * dlccLenBound (c - k) := by ring
          _ ≤ 4 ^ c - 1 := dlccLenBound_step hk hkc
      · intro r hr x y hxy
        rcases List.mem_append.mp hr with hr' | hr'
        · exact (hrs₁Imp r hr' x y hxy).1
        · exact hrs₀Imp r hr' x y hxy
      · intro p hpS
        classical
        by_cases hU : U.Mem p.1 p.2
        · obtain ⟨i, hi⟩ := hU
          obtain ⟨j, hj, hmem, hmin, hev⟩ := hrs₁Eval p hpS ⟨i, i.isLt, hi⟩
          have hj' : j < (rs₁ ++ rs₀).length := by rw [List.length_append]; omega
          refine ⟨j, hj', ?_, ?_, ?_⟩
          · rw [List.getElem_append_left hj]; exact hmem
          · intro j' _ hlt
            have hj'1 : j' < rs₁.length := lt_trans hlt hj
            rw [List.getElem_append_left hj'1]
            exact hmin j' hj'1 hlt
          · rw [List.getElem_append_left hj, hev, PNPProtocol.eval_node]
            simp [RectUnion.mem_iff, show ∃ i, (U.rects i).Mem p.1 p.2 from ⟨i, hi⟩]
        · obtain ⟨j, hj, hmem, hmin, hev⟩ := hrs₀Eval p ⟨hpS, hU⟩
          have hj' : rs₁.length + j < (rs₁ ++ rs₀).length := by rw [List.length_append]; omega
          refine ⟨rs₁.length + j, hj', ?_, ?_, ?_⟩
          · rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simpa using hmem
          · intro j' _ hlt
            by_cases hleft : j' < rs₁.length
            · rw [List.getElem_append_left hleft]
              intro hjm
              obtain ⟨_, i, _, hi⟩ := hrs₁Imp _ (List.getElem_mem hleft) p.1 p.2 hjm
              exact hU ⟨i, hi⟩
            · rw [List.getElem_append_right (Nat.le_of_not_lt hleft)]
              exact hmin (j' - rs₁.length) (by omega) (by omega)
          · rw [List.getElem_append_right (Nat.le_add_right _ _)]
            simp only [Nat.add_sub_cancel_left, hev, PNPProtocol.eval_node, hU, ↓reduceIte]
    · exact ⟨[], Nat.zero_le _, by simp, fun p hp => absurd ⟨p, hp⟩ hne⟩

/-- Fact 5 (first inequality, partial functions): `DL^cc(F) ≤ 2 · P^{NPcc}(F)`. -/
theorem dlccPartial_le_two_mul_pnpccPartial {X Y : Type*} [Fintype X] [Fintype Y]
    (Dom : Set (X × Y)) (F : X → Y → Bool) :
    dlccPartial Dom F ≤ 2 * pnpccPartial Dom F := by
  set c := pnpccPartial Dom F
  obtain ⟨P, hPe, hPc⟩ := hasPNPProtocolOn_pnpccPartial Dom F
  by_cases hc0 : c = 0
  · rw [hc0, mul_zero]
    apply dlccPartial_le_of_hasRectangleDLOn
    rw [hasRectangleDLOn_iff]
    cases P with
    | leaf b =>
      refine ⟨⟨fun _ => Rect.univ X Y, fun _ => b, fun x y => Rect.mem_univ x y⟩,
        fun x y hxy => ?_⟩
      rw [RectangleDL.eval_eq_label_firstIdx]
      simpa using hPe x y hxy
    | node k hk U p₀ p₁ =>
      refine ⟨⟨fun _ => Rect.univ X Y, fun _ => false, fun x y => Rect.mem_univ x y⟩,
        fun x y _ => ?_⟩
      classical
      have hcost := le_trans ((PNPProtocol.node k hk U p₀ p₁).costOn_le_cost x y) hPc
      rw [PNPProtocol.costOn_node] at hcost
      omega
  · obtain ⟨rs, hrsLen, _, hrsEval⟩ :=
      pnpProtocol_to_rules P c (Rect.univ X Y) Dom (fun p _ => Rect.mem_univ p.1 p.2)
        (fun p _ => le_trans (P.costOn_le_cost p.1 p.2) hPc)
    simp only [dlccLenBound, hc0, ↓reduceIte] at hrsLen
    have h4eq : 4 ^ c = 2 ^ (2 * c) := by
      rw [pow_mul]; norm_num
    rw [h4eq] at hrsLen
    apply dlccPartial_le_of_hasRectangleDLOn
    rw [hasRectangleDLOn_iff]
    let rects : Fin (2 ^ (2 * c)) → Rect X Y := fun i =>
      if hi : i.val < rs.length then (rs[i.val]'hi).1 else Rect.univ X Y
    let labels : Fin (2 ^ (2 * c)) → Bool := fun i =>
      if hi : i.val < rs.length then (rs[i.val]'hi).2 else false
    have hlast : ∀ x y, (rects ⟨2 ^ (2 * c) - 1,
        Nat.sub_lt (Nat.two_pow_pos (2 * c)) Nat.one_pos⟩).Mem x y := by
      intro x y
      have hnot : ¬(2 ^ (2 * c) - 1 < rs.length) := by omega
      simp [rects, hnot]
    let L : RectangleDL X Y (2 * c) := ⟨rects, labels, hlast⟩
    refine ⟨L, fun x y hxy => ?_⟩
    obtain ⟨j, hj, hmem, hmin, hev⟩ := hrsEval (x, y) hxy
    have hjlt : j < 2 ^ (2 * c) := by omega
    let idx : Fin (2 ^ (2 * c)) := ⟨j, hjlt⟩
    have hfirst : L.firstIdx x y = idx := by
      rw [L.firstIdx_eq_iff]
      refine ⟨by simpa [L, rects, idx, hj] using hmem, fun j' hj' => ?_⟩
      have hj'lt : j'.val < rs.length := lt_trans hj' hj
      simpa [L, rects, hj'lt] using hmin j'.val hj'lt hj'
    rw [RectangleDL.eval_eq_label_firstIdx, hfirst]
    simpa [L, labels, idx, hj, hPe x y hxy] using hev

/-- Fact 5 (first inequality, total functions): `DL^cc(F) ≤ 2 · P^{NPcc}(F)`. -/
theorem dlcc_le_two_mul_pnpcc {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → Bool) :
    dlcc F ≤ 2 * pnpcc F := by
  rw [dlcc_eq_dlccPartial]
  exact dlccPartial_le_two_mul_pnpccPartial Set.univ F

private def binSearchProt {X Y : Type*} {k : ℕ} (L : RectangleDL X Y k) (hk : 1 ≤ k) :
    ℕ → ℕ → PNPProtocol X Y
  | 0, lo => PNPProtocol.leaf (if h : lo < 2 ^ k then L.label ⟨lo, h⟩ else false)
  | d + 1, lo =>
      let mid := lo + 2 ^ d
      let U : RectUnion X Y k := ⟨fun i => if i.val < mid then L.rect i else ⟨∅, ∅⟩⟩
      PNPProtocol.node k hk U (binSearchProt L hk d mid) (binSearchProt L hk d lo)

private theorem binSearchProt_costOn_le {X Y : Type*} {k : ℕ} (L : RectangleDL X Y k)
    (hk : 1 ≤ k) (d lo : ℕ) (x : X) (y : Y) :
    (binSearchProt L hk d lo).costOn x y ≤ d * k := by
  induction d generalizing lo with
  | zero => simp [binSearchProt]
  | succ d ih =>
    classical
    unfold binSearchProt
    rw [PNPProtocol.costOn_node, Nat.succ_mul]
    split_ifs
    · have := ih lo; omega
    · have := ih (lo + 2 ^ d); omega

private theorem binSearchProt_eval {X Y : Type*} {k : ℕ} (L : RectangleDL X Y k)
    (hk : 1 ≤ k) (d lo : ℕ) (x : X) (y : Y)
    (hlo : lo ≤ (L.firstIdx x y).val) (hhi : (L.firstIdx x y).val < lo + 2 ^ d) :
    (binSearchProt L hk d lo).eval x y = L.eval x y := by
  induction d generalizing lo with
  | zero =>
    have heq : lo = (L.firstIdx x y).val := by omega
    have hlt : lo < 2 ^ k := by rw [heq]; exact (L.firstIdx x y).isLt
    simp only [binSearchProt, PNPProtocol.eval_leaf, hlt, dite_true,
      RectangleDL.eval_eq_label_firstIdx]
    congr 1; exact Fin.ext heq
  | succ d ih =>
    classical
    unfold binSearchProt
    rw [PNPProtocol.eval_node]
    set mid := lo + 2 ^ d
    set U : RectUnion X Y k := ⟨fun i => if i.val < mid then L.rect i else ⟨∅, ∅⟩⟩
    have hUiff : U.Mem x y ↔ (L.firstIdx x y).val < mid := by
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlt : i.val < mid
        · simp only [U, hlt, ↓reduceIte] at hi
          exact lt_of_le_of_lt (L.firstIdx_le_of_mem hi) hlt
        · simp [U, hlt, Rect.mem_iff] at hi
      · intro hlt
        exact ⟨L.firstIdx x y, by simpa [U, hlt] using L.mem_firstIdx x y⟩
    have _ : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by ring
    by_cases hmem : U.Mem x y
    · simp only [hmem, ↓reduceIte]
      exact ih lo hlo (hUiff.1 hmem)
    · simp only [hmem, ↓reduceIte]
      have hge : mid ≤ (L.firstIdx x y).val := by
        by_contra hlt; exact hmem (hUiff.2 (by omega))
      exact ih mid hge (by omega)

/-- Fact 5 (second inequality, partial functions): `P^{NPcc}(F) ≤ DL^cc(F)^2`. -/
theorem pnpccPartial_le_dlccPartial_sq {X Y : Type*} [Fintype X] [Fintype Y]
    (Dom : Set (X × Y)) (F : X → Y → Bool) :
    pnpccPartial Dom F ≤ dlccPartial Dom F ^ 2 := by
  set k := dlccPartial Dom F
  obtain ⟨L, hLe⟩ := (hasRectangleDLOn_iff Dom F k).1 (hasRectangleDLOn_dlccPartial Dom F)
  by_cases hk : 1 ≤ k
  · apply pnpccPartial_le_of_hasPNPProtocolOn
    refine ⟨binSearchProt L hk k 0, fun x y hxy => ?_, ?_⟩
    · rw [← hLe x y hxy]
      exact binSearchProt_eval L hk k 0 x y (Nat.zero_le _) (by simp)
    · rw [PNPProtocol.cost_le_iff]
      intro x y
      simpa [sq] using binSearchProt_costOn_le L hk k 0 x y
  · have hk0 : k = 0 := by omega
    have hdl0 : HasRectangleDLOn Dom F 0 := hk0 ▸ hasRectangleDLOn_dlccPartial Dom F
    obtain ⟨L₀, hLe₀⟩ := (hasRectangleDLOn_iff Dom F 0).1 hdl0
    apply pnpccPartial_le_of_hasPNPProtocolOn
    refine ⟨PNPProtocol.leaf (L₀.label ⟨0, by norm_num⟩), fun x y hxy => ?_, ?_⟩
    · rw [PNPProtocol.eval_leaf, ← hLe₀ x y hxy, RectangleDL.eval_eq_label_firstIdx]
      congr 1
      apply Fin.ext
      have := (L₀.firstIdx x y).isLt
      omega
    · rw [PNPProtocol.cost_le_iff]; intro x y; simp

/-- Fact 5 (second inequality, total functions): `P^{NPcc}(F) ≤ DL^cc(F)^2`. -/
theorem pnpcc_le_dlcc_sq {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → Bool) :
    pnpcc F ≤ dlcc F ^ 2 := by
  rw [dlcc_eq_dlccPartial]
  exact pnpccPartial_le_dlccPartial_sq Set.univ F

/-! ### Section 2: Lemma 10 (Product method for `DL^cc` and `P^{NPcc}`) -/

/-- Lemma 10 (Product method for `DL^cc`, exponential weight form): for any two-party boolean
function `F` and product distribution `μ`, there exists a monochromatic rectangle `A × B` with
`μ(A × B) ≥ 2 ^ (-2 · DL^cc(F))`. -/
theorem lemma10_product_method {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) (μ : ProductDist X Y) :
    ∃ (A : Set X) (B : Set Y),
      PaperLib.Communication.IsMonochromaticRectangle F A B ∧
      (2 : ℝ) ^ (-(2 * (dlcc F : ℝ))) ≤ μ.rectWeight A B := by
  set k := dlcc F
  obtain ⟨L, hLe⟩ := (hasRectangleDLOn_iff Set.univ F k).1 (hasRectangleDLOn_dlcc F)
  by_contra hno
  push Not at hno
  set ε : ℝ := ((2 : ℝ) ^ k)⁻¹
  have hεpos : 0 < ε := by positivity
  have hεsq : ε * ε = (2 : ℝ) ^ (-(2 * (k : ℝ))) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast, pow_mul, show (2 : ℝ) ^ 2 = 2 * 2 by norm_num]
    dsimp only [ε]
    rw [← mul_inv, ← mul_pow]
  have hround : ∀ (t : ℕ), t ≤ 2 ^ k →
      ∃ (A : Set X) (B : Set Y),
        (∀ j : Fin (2 ^ k), j.val < t → ∀ x ∈ A, ∀ y ∈ B, ¬(L.rect j).Mem x y) ∧
        ((t = 0 ∧ μ.rectWeight A B = 1) ∨ (1 - (t : ℝ) * ε < μ.rectWeight A B)) := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨Set.univ, Set.univ, fun j hj => absurd hj (Nat.not_lt_zero _), Or.inl ⟨rfl, ?_⟩⟩
      rw [ProductDist.rectWeight_eq_mul, μ.leftWeight_univ, μ.rightWeight_univ, mul_one]
    | succ t ih =>
      intro htle
      obtain ⟨A, B, hdisj, hwt⟩ := ih (Nat.le_of_succ_le htle)
      have hwt_ge : 1 - (t : ℝ) * ε ≤ μ.rectWeight A B := by
        rcases hwt with ⟨rfl, h1⟩ | hlt
        · simp [h1]
        · exact le_of_lt hlt
      let i : Fin (2 ^ k) := ⟨t, htle⟩
      let Ai : Set X := A ∩ (L.rect i).alice
      let Bi : Set Y := B ∩ (L.rect i).bob
      have hmono : PaperLib.Communication.IsMonochromaticRectangle F Ai Bi := by
        rw [PaperLib.Communication.isMonochromaticRectangle_iff_exists]
        refine ⟨L.label i, fun x hx y hy => ?_⟩
        have hfirst : L.firstIdx x y = i := by
          rw [L.firstIdx_eq_iff]
          exact ⟨⟨hx.2, hy.2⟩, fun j hj => hdisj j hj x hx.1 y hy.1⟩
        rw [← hLe x y (Set.mem_univ _), RectangleDL.eval_eq_label_firstIdx, hfirst]
      have hsmall : μ.leftWeight Ai * μ.rightWeight Bi < ε * ε := by
        rw [hεsq, ← ProductDist.rectWeight_eq_mul]
        exact hno Ai Bi hmono
      have hsplit : μ.leftWeight Ai < ε ∨ μ.rightWeight Bi < ε := by
        by_contra hboth
        push Not at hboth
        have hge : ε * ε ≤ μ.leftWeight Ai * μ.rightWeight Bi :=
          mul_le_mul hboth.1 hboth.2 (le_of_lt hεpos) (μ.leftWeight_nonneg Ai)
        linarith
      rcases hsplit with hleft | hright
      · refine ⟨A \ Ai, B, ?_, Or.inr ?_⟩
        · intro j hj x hx y hy
          by_cases hjt : j.val < t
          · exact hdisj j hjt x hx.1 y hy
          · have hji : j = i := Fin.ext (by dsimp [i]; omega)
            rw [hji]
            intro hmem
            exact hx.2 ⟨hx.1, hmem.1⟩
        · have hsub : Ai ⊆ A := Set.inter_subset_left
          have hwt' : μ.rectWeight (A \ Ai) B =
              μ.rectWeight A B - μ.leftWeight Ai * μ.rightWeight B := by
            rw [ProductDist.rectWeight_eq_mul, μ.leftWeight_sdiff hsub, sub_mul,
              ← ProductDist.rectWeight_eq_mul]
          have hloss : μ.leftWeight Ai * μ.rightWeight B < ε := by
            calc
              μ.leftWeight Ai * μ.rightWeight B ≤ μ.leftWeight Ai * 1 :=
                mul_le_mul_of_nonneg_left (μ.rightWeight_le_one B) (μ.leftWeight_nonneg Ai)
              _ = μ.leftWeight Ai := mul_one _
              _ < ε := hleft
          rw [hwt']
          push_cast
          linarith
      · refine ⟨A, B \ Bi, ?_, Or.inr ?_⟩
        · intro j hj x hx y hy
          by_cases hjt : j.val < t
          · exact hdisj j hjt x hx y hy.1
          · have hji : j = i := Fin.ext (by dsimp [i]; omega)
            rw [hji]
            intro hmem
            exact hy.2 ⟨hy.1, hmem.2⟩
        · have hsub : Bi ⊆ B := Set.inter_subset_left
          have hwt' : μ.rectWeight A (B \ Bi) =
              μ.rectWeight A B - μ.leftWeight A * μ.rightWeight Bi := by
            rw [ProductDist.rectWeight_eq_mul, μ.rightWeight_sdiff hsub, mul_sub,
              ← ProductDist.rectWeight_eq_mul]
          have hloss : μ.leftWeight A * μ.rightWeight Bi < ε := by
            calc
              μ.leftWeight A * μ.rightWeight Bi ≤ 1 * μ.rightWeight Bi :=
                mul_le_mul_of_nonneg_right (μ.leftWeight_le_one A) (μ.rightWeight_nonneg Bi)
              _ = μ.rightWeight Bi := one_mul _
              _ < ε := hright
          rw [hwt']
          push_cast
          linarith
  obtain ⟨A, B, hdisj, hwt⟩ := hround (2 ^ k) le_rfl
  have h2k_ne : (2 ^ k : ℕ) ≠ 0 := Nat.ne_of_gt (Nat.two_pow_pos k)
  have hpos : (0 : ℝ) < μ.rectWeight A B := by
    rcases hwt with ⟨h0, _⟩ | hlt
    · exact absurd h0 h2k_ne
    · have hprod : ((2 ^ k : ℕ) : ℝ) * ε = 1 := by
        dsimp only [ε]
        push_cast
        exact mul_inv_cancel₀ (by positivity)
      linarith
  have hempty : A = ∅ ∨ B = ∅ := by
    by_contra hboth
    push Not at hboth
    obtain ⟨x, hx⟩ := hboth.1
    obtain ⟨y, hy⟩ := hboth.2
    let last : Fin (2 ^ k) := ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩
    exact hdisj last last.isLt x hx y hy (L.last_covers x y)
  have hzero : μ.rectWeight A B = 0 := by
    rw [ProductDist.rectWeight_eq_mul]
    rcases hempty with rfl | rfl
    · rw [μ.leftWeight_empty, zero_mul]
    · rw [μ.rightWeight_empty, mul_zero]
  linarith

/-- Lemma 10 (Product method for `DL^cc`, logarithmic form): for any two-party boolean function `F`
and product distribution `μ`, there exists a monochromatic rectangle `A × B` with positive weight
satisfying `log₂ (1 / μ(A × B)) ≤ 2 · DL^cc(F)`. -/
theorem lemma10_product_method_logb {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) (μ : ProductDist X Y) :
    ∃ (A : Set X) (B : Set Y),
      PaperLib.Communication.IsMonochromaticRectangle F A B ∧
      0 < μ.rectWeight A B ∧
      Real.logb 2 (1 / μ.rectWeight A B) ≤ 2 * (dlcc F : ℝ) := by
  obtain ⟨A, B, hmono, hwt⟩ := lemma10_product_method F μ
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (-(2 * (dlcc F : ℝ))) := by positivity
  have hpos : 0 < μ.rectWeight A B := lt_of_lt_of_le hpow_pos hwt
  refine ⟨A, B, hmono, hpos, ?_⟩
  rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity : 0 < 1 / μ.rectWeight A B)]
  have hinv : 1 / μ.rectWeight A B ≤ 1 / (2 : ℝ) ^ (-(2 * (dlcc F : ℝ))) :=
    one_div_le_one_div_of_le hpow_pos hwt
  have heq : 1 / (2 : ℝ) ^ (-(2 * (dlcc F : ℝ))) = (2 : ℝ) ^ (2 * (dlcc F : ℝ)) := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), one_div, inv_inv]
  linarith

/-- Impagliazzo–Williams product method for `P^{NPcc}` (Section 1.2 & Section 2): if every
monochromatic rectangle of `F` has `μ`-weight at most `δ > 0`, then
`log₂ (1 / δ) ≤ 4 · P^{NPcc}(F)`. -/
theorem impagliazzo_williams_product_method {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) (μ : ProductDist X Y) {δ : ℝ} (hδ : 0 < δ)
    (hmono : ∀ A B, PaperLib.Communication.IsMonochromaticRectangle F A B →
      μ.rectWeight A B ≤ δ) :
    Real.logb 2 (1 / δ) ≤ 4 * (pnpcc F : ℝ) := by
  obtain ⟨A, B, hR, hpos, hlog⟩ := lemma10_product_method_logb F μ
  have hle : μ.rectWeight A B ≤ δ := hmono A B hR
  have hdiv : 1 / δ ≤ 1 / μ.rectWeight A B := one_div_le_one_div_of_le hpos hle
  have hlog_mono : Real.logb 2 (1 / δ) ≤ Real.logb 2 (1 / μ.rectWeight A B) :=
    Real.logb_le_logb_of_le one_lt_two (by positivity) hdiv
  have hdl : (dlcc F : ℝ) ≤ 2 * (pnpcc F : ℝ) := by
    exact_mod_cast dlcc_le_two_mul_pnpcc F
  linarith

/-! ### Section 2: Lemma 11 (Combinatorial characterization of `DL^dt`) -/

private theorem dldt_forward_aux {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ)
    (Z : Finset (Fin n → Bool)) (hZ : Z.Nonempty) :
    ∀ (rs : List (Conjunction n × Bool)) (d : Bool),
      (∀ r ∈ rs, r.1.width ≤ k) →
      (∀ x ∈ Z, (ConjunctionDL.mk rs d).eval x = f x) →
      ∃ (ℓ : Bool) (C : Conjunction n),
        C.width ≤ k ∧
        (∃ x ∈ Z, f x = ℓ ∧ C.eval x = true) ∧
        (∀ x ∈ Z, f x = !ℓ → C.eval x = false) := by
  intro rs
  induction rs with
  | nil =>
    intro d _ heval
    obtain ⟨x₀, hx₀⟩ := hZ
    refine ⟨d, Conjunction.empty n, by simp, ⟨x₀, hx₀, ?_, Conjunction.eval_empty x₀⟩,
      fun x hx hfx => ?_⟩
    · exact (heval x₀ hx₀).symm
    · have := heval x hx
      simp only [ConjunctionDL.eval_nil] at this
      rw [← this] at hfx
      cases d <;> simp at hfx
  | cons r rs ih =>
    intro d hw heval
    by_cases hhit : ∃ x ∈ Z, r.1.eval x = true
    · obtain ⟨x₀, hx₀, hr₀⟩ := hhit
      refine ⟨r.2, r.1, hw r (List.mem_cons_self ..), ⟨x₀, hx₀, ?_, hr₀⟩, fun x hx hfx => ?_⟩
      · have h := heval x₀ hx₀
        rw [ConjunctionDL.eval_cons, hr₀] at h
        simpa using h.symm
      · apply Bool.eq_false_iff.mpr
        intro hrx
        have h := heval x hx
        rw [ConjunctionDL.eval_cons, hrx] at h
        simp only [↓reduceIte] at h
        rw [← h] at hfx
        cases r.2 <;> simp at hfx
    · push Not at hhit
      refine ih d (fun r' hr' => hw r' (List.mem_cons_of_mem r hr')) fun x hx => ?_
      have h := heval x hx
      have hf : r.1.eval x = false := Bool.eq_false_iff.mpr (hhit x hx)
      rw [ConjunctionDL.eval_cons, hf] at h
      simpa using h

/-- Lemma 11 (Characterization for `DL^dt`, partial functions): `DL^dt(f) ≤ k` on domain `Dom`
iff every nonempty `Z ⊆ Dom` admits a label `ℓ` and a width-`≤ k` conjunction accepting at least
one point of `Z ∩ f⁻¹(ℓ)` and no point of `Z ∩ f⁻¹(!ℓ)`. -/
theorem lemma11_dldtPartial_le_iff {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) (k : ℕ) :
    dldtPartial Dom f ≤ k ↔
      ∀ Z : Finset (Fin n → Bool), Z.Nonempty → (↑Z : Set (Fin n → Bool)) ⊆ Dom →
        ∃ (ℓ : Bool) (C : Conjunction n),
          C.width ≤ k ∧
          (∃ x ∈ Z, f x = ℓ ∧ C.eval x = true) ∧
          (∀ x ∈ Z, f x = !ℓ → C.eval x = false) := by
  constructor
  · intro hle Z hZ hZDom
    obtain ⟨L, hLw, hLe⟩ := hasConjunctionDLOn_dldtPartial Dom f
    exact dldt_forward_aux f k Z hZ L.rules L.default
      (fun r hr => le_trans (hLw r hr) hle)
      (fun x hx => hLe x (hZDom hx))
  · intro hchar
    classical
    have hbuild : ∀ (m : ℕ) (Z : Finset (Fin n → Bool)),
        Z.card ≤ m → (↑Z : Set (Fin n → Bool)) ⊆ Dom →
        ∃ L : ConjunctionDL n, L.HasWidth k ∧ ∀ x ∈ Z, L.eval x = f x := by
      intro m
      induction m with
      | zero =>
        intro Z hcard _
        have hZempty : Z = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
        refine ⟨⟨[], false⟩, fun r hr => by simp at hr, fun x hx => ?_⟩
        simp [hZempty] at hx
      | succ m ih =>
        intro Z hcard hZDom
        by_cases hZ : Z.Nonempty
        · obtain ⟨ℓ, C, hCw, ⟨x₀, hx₀, _, hCx₀⟩, hnoOpp⟩ := hchar Z hZ hZDom
          let Z' := Z.filter (fun x => C.eval x = false)
          have hsub : Z' ⊂ Z := by
            refine Finset.ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ Z, ?_⟩
            intro heq
            have : x₀ ∈ Z' := by rw [heq]; exact hx₀
            have hfalse := (Finset.mem_filter.mp this).2
            rw [hCx₀] at hfalse
            exact absurd hfalse (by decide)
          have hcard' : Z'.card ≤ m := by
            have := Finset.card_lt_card hsub
            omega
          have hZ'Dom : (↑Z' : Set (Fin n → Bool)) ⊆ Dom :=
            Set.Subset.trans (Finset.coe_subset.mpr (Finset.filter_subset _ Z)) hZDom
          obtain ⟨L', hL'w, hL'e⟩ := ih Z' hcard' hZ'Dom
          refine ⟨⟨(C, ℓ) :: L'.rules, L'.default⟩, ?_, fun x hx => ?_⟩
          · intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · exact hCw
            · exact hL'w r hr'
          · rw [ConjunctionDL.eval_cons]
            cases hCx : C.eval x
            · simp only [Bool.false_eq_true, ↓reduceIte]
              exact hL'e x (Finset.mem_filter.mpr ⟨hx, hCx⟩)
            · simp only [↓reduceIte]
              by_contra hne
              have hopp : f x = !ℓ := by cases hfx : f x <;> cases ℓ <;> simp_all
              have := hnoOpp x hx hopp
              rw [hCx] at this
              exact absurd this (by decide)
        · have hZempty : Z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hZ
          refine ⟨⟨[], false⟩, fun r hr => by simp at hr, fun x hx => ?_⟩
          simp [hZempty] at hx
    let DomFin : Finset (Fin n → Bool) := Finset.univ.filter (fun x => x ∈ Dom)
    have hDomSub : (↑DomFin : Set (Fin n → Bool)) ⊆ Dom := by
      intro x hx
      exact (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
    obtain ⟨L, hLw, hLe⟩ := hbuild DomFin.card DomFin le_rfl hDomSub
    apply dldtPartial_le_of_hasConjunctionDLOn
    refine ⟨L, hLw, fun x hx => hLe x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hx⟩)⟩

/-- Lemma 11 (Characterization for `DL^dt`, total functions): `DL^dt(f) ≤ k` iff every nonempty
`Z ⊆ {0, 1}^n` admits a label `ℓ` and a width-`≤ k` conjunction accepting an input in
`Z ∩ f⁻¹(ℓ)` and none in `Z ∩ f⁻¹(!ℓ)`. -/
theorem lemma11_dldt_le_iff {n : ℕ} (f : (Fin n → Bool) → Bool) (k : ℕ) :
    dldt f ≤ k ↔
      ∀ Z : Finset (Fin n → Bool), Z.Nonempty →
        ∃ (ℓ : Bool) (C : Conjunction n),
          C.width ≤ k ∧
          (∃ x ∈ Z, f x = ℓ ∧ C.eval x = true) ∧
          (∀ x ∈ Z, f x = !ℓ → C.eval x = false) := by
  rw [dldt_eq_dldtPartial, lemma11_dldtPartial_le_iff]
  constructor
  · intro h Z hZ; exact h Z hZ (Set.subset_univ _)
  · intro h Z hZ _; exact h Z hZ

end Papers.lipics_ccc_2017_12
