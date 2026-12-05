module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, Nutan Limaye, Srikanth
   Srinivasan, "Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication,
   with Applications", arXiv:1710.05481, https://arxiv.org/abs/1710.05481. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05481.MultilinearFormula
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.Unfolding
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Multilinear Circuit to Syntactic `(ΣΠ)^Δ Σ` Formula Normal Form

This module formalizes Lemma 4 (`lem:RY-nf-ckts`, Raz–Yehudayoff 2009 Lemma 2.1) of Chillara,
Limaye, and Srinivasan (`arXiv:1710.05481`), converting any semantically multilinear circuit of
product-depth at most `Δ` and total size `s` into a syntactically multilinear `(ΣΠ)^Δ Σ` formula
of size at most `(Δ + 1) ^ 2 * s ^ (2 * Δ + 1)`.

## Main results

* `Papers.arxiv_1710_05481.exists_syntactic_sigmaPiSigma_of_multilinear_circuit`:
  **Lemma 4 (`lem:RY-nf-ckts`)**, Raz–Yehudayoff (2009, Lemma 2.1).
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section CircuitNormalForm

variable {K : Type*} {N : ℕ}

/-- Multiply the top sum gate's edge weights of a `(ΣΠ)^k Σ` formula by scalar `α`. -/
private def scaleSigmaPiSigma [Mul K] (α : K) : SPFormula K N → SPFormula K N
  | .gate (.add _ c) args => SPFormula.add (fun j => α * c j) args
  | F => F

private theorem scaleSigmaPiSigma_spec [CommSemiring K] {k : ℕ} (α : K) {F : SPFormula K N}
    (hF : IsSigmaPiSigma k F) (hsyn : IsSyntacticMultilinear F) :
    IsSigmaPiSigma k (scaleSigmaPiSigma α F) ∧
      (scaleSigmaPiSigma α F).polynomial = C α * F.polynomial ∧
      formulaSupp (scaleSigmaPiSigma α F) = formulaSupp F ∧
      IsSyntacticMultilinear (scaleSigmaPiSigma α F) ∧
      (scaleSigmaPiSigma α F).nodeCount = F.nodeCount := by
  cases F with
  | input _ => cases k <;> cases hF
  | gate op args =>
    cases op with
    | const _ => cases k <;> cases hF
    | mul _ => cases k <;> cases hF
    | add m c =>
      refine ⟨by cases k <;> exact hF, ?_, rfl, hsyn, rfl⟩
      change (SPFormula.add (fun j => α * c j) args).polynomial =
        C α * (SPFormula.add c args).polynomial
      simp only [SPFormula.polynomial_add, Finset.mul_sum, map_mul, mul_assoc]

/-- The product-depth of each wire in a circuit's program. -/
private def wireProdDepth (ckt : SPCircuit K N) (w : Wire N ckt.size) : ℕ :=
  ckt.program.wireDepthsWith SigmaPiOp.mulCost w

private theorem wireProdDepth_gate (ckt : SPCircuit K N) (k : Fin ckt.size) :
    wireProdDepth ckt (.gate k) =
      (Finset.univ.sup fun j => wireProdDepth ckt ((ckt.program.lines k).wires j)) +
        ((ckt.program.lines k).op).mulCost := by
  have h1 : ckt.program.wireDepthsWith SigmaPiOp.mulCost (.gate k) =
      (ckt.program.wireFormula (.gate k)).depthWith SigmaPiOp.mulCost :=
    (ckt.program.depthWith_wireFormula SigmaPiOp.mulCost (.gate k)).symm
  rw [wireProdDepth, h1, Program.wireFormula_gate, Program.gateFormula_eq_gate,
    Formula.depthWith_gate]
  congr 1
  refine Finset.sup_congr rfl fun j _ => ?_
  exact ckt.program.depthWith_wireFormula SigmaPiOp.mulCost _

private theorem wireProdDepth_child_le (ckt : SPCircuit K N) (k : Fin ckt.size)
    (j : Fin ((sigmaPiSignature K).Arity (ckt.program.lines k).op)) :
    wireProdDepth ckt ((ckt.program.lines k).wires j) + ((ckt.program.lines k).op).mulCost ≤
      wireProdDepth ckt (.gate k) := by
  rw [wireProdDepth_gate]
  exact Nat.add_le_add_right
    (Finset.le_sup (f := fun a => wireProdDepth ckt ((ckt.program.lines k).wires a))
      (Finset.mem_univ j)) _

private theorem wirePolynomial_gate_of_op [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) {op : SigmaPiOp K} (hop : (ckt.program.lines k).op = op) :
    wirePolynomial ckt (.gate k) =
      sigmaPiInterpretationWith K MvPolynomial.C op
        fun a => wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ a)) := by
  rw [wirePolynomial_gate]
  generalize ckt.program.lines k = line at hop ⊢
  rcases line with ⟨op', ws⟩
  dsimp only at hop ⊢
  subst hop
  rfl

private theorem wirePolynomial_gate_const [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) {a : K} (hop : (ckt.program.lines k).op = .const a) :
    wirePolynomial ckt (.gate k) = C a :=
  wirePolynomial_gate_of_op ckt k hop

private theorem wirePolynomial_gate_mul [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) {m : ℕ} (hop : (ckt.program.lines k).op = .mul m) :
    wirePolynomial ckt (.gate k) =
      ∏ j : Fin m, wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)) :=
  wirePolynomial_gate_of_op ckt k hop

private theorem wirePolynomial_gate_add [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) {m : ℕ} {c : Fin m → K} (hop : (ckt.program.lines k).op = .add m c) :
    wirePolynomial ckt (.gate k) =
      ∑ j : Fin m, C (c j) * wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)) :=
  wirePolynomial_gate_of_op ckt k hop

private def wireRank {N g : ℕ} : Wire N g → ℕ
  | .input _ => 0
  | .gate k => k.val + 1

private noncomputable def wireLinCombStep [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) (op : (sigmaPiSignature K).Op)
    (ws : Fin ((sigmaPiSignature K).Arity op) → Wire N ckt.size)
    (rec : ∀ u : Wire N ckt.size, wireRank u < wireRank (Wire.gate k : Wire N ckt.size) →
      (Wire N ckt.size →₀ K) × K)
    (hlt : ∀ j, wireRank (ws j) < wireRank (Wire.gate k : Wire N ckt.size)) :
    (Wire N ckt.size →₀ K) × K :=
  match op, ws, hlt with
  | .const a, _, _ => (0, a)
  | .mul _, _, _ =>
    let _ := Classical.decEq (Finset (Fin N))
    if (wirePolynomial ckt (.gate k)).vars = ∅ then
      (0, (wirePolynomial ckt (.gate k)).coeff 0)
    else
      (Finsupp.single (.gate k) 1, 0)
  | .add m c, ws, hlt =>
    (∑ j : Fin m, c j • (rec (ws j) (hlt j)).1,
     ∑ j : Fin m, c j * (rec (ws j) (hlt j)).2)

/-- Linear combination of non-sum wires (inputs and non-constant product gates) plus a merged
constant scalar, representing the polynomial at wire `w` of a circuit `ckt`. -/
private noncomputable def wireLinComb [CommSemiring K] (ckt : SPCircuit K N) :
    Wire N ckt.size → (Wire N ckt.size →₀ K) × K :=
  WellFounded.fix (measure wireRank).wf fun w rec =>
    match w with
    | .input i => (Finsupp.single (.input i) 1, 0)
    | .gate k =>
      wireLinCombStep ckt k (ckt.program.lines k).op (ckt.program.lines k).wires rec (by
        intro j
        cases hw : (ckt.program.lines k).wires j with
        | input _ => exact Nat.succ_pos _
        | gate k' => exact Nat.succ_lt_succ (ckt.program.lt_of_lines_wires_eq_gate k j k' hw))

private theorem wireLinComb_input [CommSemiring K] (ckt : SPCircuit K N) (i : Fin N) :
    wireLinComb ckt (.input i) = (Finsupp.single (.input i) 1, 0) := by
  rw [wireLinComb, WellFounded.fix_eq]

private theorem wireLinCombStep_eq_const [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) (op : (sigmaPiSignature K).Op)
    (ws : Fin ((sigmaPiSignature K).Arity op) → Wire N ckt.size)
    (rec : ∀ u : Wire N ckt.size, wireRank u < wireRank (Wire.gate k : Wire N ckt.size) →
      (Wire N ckt.size →₀ K) × K)
    (hlt : ∀ j, wireRank (ws j) < wireRank (Wire.gate k : Wire N ckt.size))
    {a : K} (hop : op = .const a) :
    wireLinCombStep ckt k op ws rec hlt = (0, a) := by
  subst hop; rfl

private theorem wireLinCombStep_eq_mul [CommSemiring K] [DecidableEq (Finset (Fin N))]
    (ckt : SPCircuit K N) (k : Fin ckt.size) (op : (sigmaPiSignature K).Op)
    (ws : Fin ((sigmaPiSignature K).Arity op) → Wire N ckt.size)
    (rec : ∀ u : Wire N ckt.size, wireRank u < wireRank (Wire.gate k : Wire N ckt.size) →
      (Wire N ckt.size →₀ K) × K)
    (hlt : ∀ j, wireRank (ws j) < wireRank (Wire.gate k : Wire N ckt.size))
    {m : ℕ} (hop : op = .mul m) :
    wireLinCombStep ckt k op ws rec hlt =
      if (wirePolynomial ckt (.gate k)).vars = ∅ then
        (0, (wirePolynomial ckt (.gate k)).coeff 0)
      else (Finsupp.single (.gate k) 1, 0) := by
  subst hop
  dsimp only [wireLinCombStep]
  split_ifs <;> rfl

private theorem wireLinCombStep_eq_add [CommSemiring K] (ckt : SPCircuit K N)
    (k : Fin ckt.size) (op : (sigmaPiSignature K).Op)
    (ws : Fin ((sigmaPiSignature K).Arity op) → Wire N ckt.size)
    (rec : ∀ u : Wire N ckt.size, wireRank u < wireRank (Wire.gate k : Wire N ckt.size) →
      (Wire N ckt.size →₀ K) × K)
    (hlt : ∀ j, wireRank (ws j) < wireRank (Wire.gate k : Wire N ckt.size))
    {m : ℕ} {c : Fin m → K} (hop : op = .add m c) :
    wireLinCombStep ckt k op ws rec hlt =
      (∑ j : Fin m, c j • (rec (ws (hop ▸ j)) (hlt (hop ▸ j))).1,
       ∑ j : Fin m, c j * (rec (ws (hop ▸ j)) (hlt (hop ▸ j))).2) := by
  subst hop; rfl

private theorem wireLinComb_gate_const [CommSemiring K] (ckt : SPCircuit K N) (k : Fin ckt.size)
    {a : K} (hop : (ckt.program.lines k).op = .const a) :
    wireLinComb ckt (.gate k) = (0, a) := by
  conv_lhs => rw [wireLinComb, WellFounded.fix_eq]
  exact wireLinCombStep_eq_const ckt k _ _ _ _ hop

private theorem wireLinComb_gate_mul [CommSemiring K] [DecidableEq (Finset (Fin N))]
    (ckt : SPCircuit K N) (k : Fin ckt.size) {m : ℕ}
    (hop : (ckt.program.lines k).op = .mul m) :
    wireLinComb ckt (.gate k) =
      if (wirePolynomial ckt (.gate k)).vars = ∅ then
        (0, (wirePolynomial ckt (.gate k)).coeff 0)
      else (Finsupp.single (.gate k) 1, 0) := by
  conv_lhs => rw [wireLinComb, WellFounded.fix_eq]
  exact wireLinCombStep_eq_mul ckt k _ _ _ _ hop

private theorem wireLinComb_gate_add [CommSemiring K] (ckt : SPCircuit K N) (k : Fin ckt.size)
    {m : ℕ} {c : Fin m → K} (hop : (ckt.program.lines k).op = .add m c) :
    wireLinComb ckt (.gate k) =
      (∑ j : Fin m, c j • (wireLinComb ckt ((ckt.program.lines k).wires (hop ▸ j))).1,
       ∑ j : Fin m, c j * (wireLinComb ckt ((ckt.program.lines k).wires (hop ▸ j))).2) := by
  conv_lhs => rw [wireLinComb, WellFounded.fix_eq]
  exact wireLinCombStep_eq_add ckt k _ _ _ _ hop

/-- Decidable predicate for wires strictly preceding gate `k`. -/
private def isWirePrev {g : ℕ} (k : Fin g) : Wire N g → Bool
  | .input _ => true
  | .gate j => decide (j < k)

/-- Strict predecessor set of wires relative to `w` (all inputs and gates strictly before `k` if
`w = .gate k`, or empty if `w = .input i`). -/
private def wirePrev (ckt : SPCircuit K N) (w : Wire N ckt.size) : Finset (Wire N ckt.size) :=
  match w with
  | .input _ => ∅
  | .gate k => Finset.univ.filter fun u => isWirePrev k u = true

private theorem mem_wirePrev_gate (ckt : SPCircuit K N) (k : Fin ckt.size)
    (u : Wire N ckt.size) :
    u ∈ wirePrev ckt (.gate k) ↔ isWirePrev k u = true := by
  change u ∈ Finset.univ.filter (fun u => isWirePrev k u = true) ↔ _
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ u)

private theorem mem_wirePrev_gate_input (ckt : SPCircuit K N) (k : Fin ckt.size) (i : Fin N) :
    Wire.input i ∈ wirePrev ckt (.gate k) :=
  (mem_wirePrev_gate ckt k (.input i)).mpr rfl

private theorem mem_wirePrev_gate_gate (ckt : SPCircuit K N) (k j : Fin ckt.size) :
    Wire.gate j ∈ wirePrev ckt (.gate k) ↔ j < k := by
  rw [mem_wirePrev_gate]
  simp [isWirePrev]

private theorem line_wire_mem_wirePrev (ckt : SPCircuit K N) (k : Fin ckt.size)
    (j : Fin ((sigmaPiSignature K).Arity (ckt.program.lines k).op)) :
    (ckt.program.lines k).wires j ∈ wirePrev ckt (.gate k) := by
  cases hw : (ckt.program.lines k).wires j with
  | input i => exact mem_wirePrev_gate_input ckt k i
  | gate k' =>
    exact (mem_wirePrev_gate_gate ckt k k').mpr (ckt.program.lt_of_lines_wires_eq_gate k j k' hw)

private theorem card_wirePrev_le (ckt : SPCircuit K N) (w : Wire N ckt.size) :
    (wirePrev ckt w).card ≤ ckt.size + N - 1 := by
  cases w with
  | input _ => simp [wirePrev]
  | gate k =>
    have hnotmem : Wire.gate k ∉ wirePrev ckt (.gate k) := by
      rw [mem_wirePrev_gate_gate]
      exact lt_irrefl k
    have hlt : (wirePrev ckt (.gate k)).card < Fintype.card (Wire N ckt.size) :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.subset_univ _, fun h => hnotmem (h.symm ▸ Finset.mem_univ _)⟩)
    rw [Wire.card] at hlt
    omega

/-- Invariant of `wireLinComb`: polynomial correctness, product-depth bound, non-sum support, and
predecessor containment. -/
private theorem wireLinComb_spec [CommSemiring K] (ckt : SPCircuit K N) (w : Wire N ckt.size) :
    let lc := wireLinComb ckt w
    (Finsupp.linearCombination K (wirePolynomial ckt) lc.1 + C lc.2 = wirePolynomial ckt w) ∧
    (∀ u ∈ lc.1.support, wireProdDepth ckt u ≤ wireProdDepth ckt w) ∧
    (∀ u ∈ lc.1.support,
      (∃ i : Fin N, u = .input i) ∨
      (∃ (k : Fin ckt.size) (m : ℕ), u = .gate k ∧ (ckt.program.lines k).op = .mul m ∧
        (wirePolynomial ckt (.gate k)).vars.Nonempty)) ∧
    (∀ u ∈ lc.1.support, u = w ∨ u ∈ wirePrev ckt w) ∧
    (lc.2 ≠ 0 → ∃ u, (u = w ∨ u ∈ wirePrev ckt w) ∧ u ∉ lc.1.support) := by
  classical
  refine ckt.program.wire_induction
    (P := fun w =>
      (Finsupp.linearCombination K (wirePolynomial ckt) (wireLinComb ckt w).1 +
          C (wireLinComb ckt w).2 = wirePolynomial ckt w) ∧
      (∀ u ∈ (wireLinComb ckt w).1.support, wireProdDepth ckt u ≤ wireProdDepth ckt w) ∧
      (∀ u ∈ (wireLinComb ckt w).1.support,
        (∃ i : Fin N, u = .input i) ∨
        (∃ (k : Fin ckt.size) (m : ℕ), u = .gate k ∧ (ckt.program.lines k).op = .mul m ∧
          (wirePolynomial ckt (.gate k)).vars.Nonempty)) ∧
      (∀ u ∈ (wireLinComb ckt w).1.support, u = w ∨ u ∈ wirePrev ckt w) ∧
      ((wireLinComb ckt w).2 ≠ 0 →
        ∃ u, (u = w ∨ u ∈ wirePrev ckt w) ∧ u ∉ (wireLinComb ckt w).1.support))
    (fun i => ?_) (fun k ih => ?_) w
  · rw [wireLinComb_input]
    refine ⟨by simp [wirePolynomial_input], fun u hu => by
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)],
      fun u hu => Or.inl ⟨i, Finset.mem_singleton.mp (Finsupp.support_single_subset hu)⟩,
      fun u hu => Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hu)),
      fun h => absurd rfl h⟩
  · have hprev_mem : ∀ j, (ckt.program.lines k).wires j ∈ wirePrev ckt (.gate k) :=
      line_wire_mem_wirePrev ckt k
    have hprev_trans : ∀ u v, u ∈ wirePrev ckt v → v ∈ wirePrev ckt (.gate k) →
        u ∈ wirePrev ckt (.gate k) := by
      intro u v huv hvk
      cases v with
      | input _ => simp [wirePrev] at huv
      | gate k' =>
        rw [mem_wirePrev_gate_gate] at hvk
        cases u with
        | input i => exact mem_wirePrev_gate_input ckt k i
        | gate k'' =>
          rw [mem_wirePrev_gate_gate] at huv ⊢
          exact lt_trans huv hvk
    cases hop : (ckt.program.lines k).op with
    | const a =>
      rw [wireLinComb_gate_const ckt k hop]
      have hpoly : wirePolynomial ckt (.gate k) = C a := wirePolynomial_gate_const ckt k hop
      refine ⟨by simp [hpoly], fun u hu => by simp at hu, fun u hu => by simp at hu,
        fun u hu => by simp at hu, fun _ => ⟨.gate k, Or.inl rfl, by simp⟩⟩
    | mul m =>
      rw [wireLinComb_gate_mul ckt k hop]
      split_ifs with hvars
      · refine ⟨?_, fun u hu => by simp at hu, fun u hu => by simp at hu,
          fun u hu => by simp at hu, fun _ => ⟨.gate k, Or.inl rfl, by simp⟩⟩
        simp only [map_zero, zero_add]
        exact (vars_eq_empty_iff_eq_C.mp hvars).symm
      · refine ⟨by simp, fun u hu => by
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hu)],
          fun u hu => Or.inr ⟨k, m, Finset.mem_singleton.mp (Finsupp.support_single_subset hu),
            hop, Finset.nonempty_iff_ne_empty.mpr hvars⟩,
          fun u hu => Or.inl (Finset.mem_singleton.mp (Finsupp.support_single_subset hu)),
          fun h => absurd rfl h⟩
    | add m c =>
      rw [wireLinComb_gate_add ckt k hop]
      have hpd_ch : ∀ j : Fin m,
          wireProdDepth ckt ((ckt.program.lines k).wires (hop ▸ j)) ≤
            wireProdDepth ckt (.gate k) := by
        intro j
        have h := wireProdDepth_child_le ckt k (hop ▸ j)
        omega
      have hpoly_k : wirePolynomial ckt (.gate k) =
          ∑ j : Fin m, C (c j) * wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)) :=
        wirePolynomial_gate_add ckt k hop
      have hsupp_sub : ∀ u ∈ (∑ j : Fin m, c j • (wireLinComb ckt
            ((ckt.program.lines k).wires (hop ▸ j))).1).support,
          ∃ j : Fin m,
            u ∈ (wireLinComb ckt ((ckt.program.lines k).wires (hop ▸ j))).1.support := by
        intro u hu
        obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hu)
        exact ⟨j, Finsupp.support_smul hj⟩
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · rw [map_sum, map_sum, ← Finset.sum_add_distrib, hpoly_k]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hj := (ih (hop ▸ j)).1
        rw [map_smul, smul_eq_C_mul, map_mul, ← mul_add, hj]
      · intro u hu
        obtain ⟨j, hj⟩ := hsupp_sub u hu
        exact ((ih (hop ▸ j)).2.1 u hj).trans (hpd_ch j)
      · intro u hu
        obtain ⟨j, hj⟩ := hsupp_sub u hu
        exact (ih (hop ▸ j)).2.2.1 u hj
      · intro u hu
        obtain ⟨j, hj⟩ := hsupp_sub u hu
        rcases (ih (hop ▸ j)).2.2.2.1 u hj with rfl | hprev
        · exact Or.inr (hprev_mem (hop ▸ j))
        · exact Or.inr (hprev_trans u _ hprev (hprev_mem (hop ▸ j)))
      · intro _
        refine ⟨.gate k, Or.inl rfl, fun hmem => ?_⟩
        obtain ⟨j, hj⟩ := hsupp_sub (.gate k) hmem
        rcases (ih (hop ▸ j)).2.2.1 (.gate k) hj with ⟨_, hi⟩ | ⟨_, _, hk', hop', _⟩
        · cases hi
        · cases hk'
          rw [hop] at hop'
          cases hop'

/-- Cardinality bound on the number of active terms in `wireLinComb ckt w`. -/
private theorem wireLinComb_card_le [CommSemiring K] [DecidableEq K] (ckt : SPCircuit K N)
    (w : Wire N ckt.size) (hs : 2 ≤ ckt.size + N) :
    (wireLinComb ckt w).1.support.card + (if (wireLinComb ckt w).2 = 0 then 0 else 1) ≤
      ckt.size + N - 1 := by
  classical
  obtain ⟨-, -, hkind, hsub, -⟩ := wireLinComb_spec ckt w
  let lc := wireLinComb ckt w
  change lc.1.support.card + (if lc.2 = 0 then 0 else 1) ≤ ckt.size + N - 1
  by_cases hw_mem : w ∈ lc.1.support
  · have hlc1 : lc.1.support.card ≤ 1 ∧ lc.2 = 0 := by
      cases w with
      | input i =>
        have hlc : lc = (Finsupp.single (.input i) 1, 0) := wireLinComb_input ckt i
        rw [hlc]
        refine ⟨Finset.card_le_one.mpr fun a ha b hb => ?_, rfl⟩
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha),
          Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
      | gate k =>
        rcases hkind (.gate k) hw_mem with ⟨_, hi⟩ | ⟨k', m', hk', hop', hne⟩
        · cases hi
        · cases hk'
          have hfix : lc = (Finsupp.single (.gate k) 1, 0) := by
            change wireLinComb ckt (.gate k) = _
            rw [wireLinComb_gate_mul ckt k hop', ite_eq_right (fun h => absurd h hne.ne_empty)]
          rw [hfix]
          refine ⟨Finset.card_le_one.mpr fun a ha b hb => ?_, rfl⟩
          rw [Finset.mem_singleton.mp (Finsupp.support_single_subset ha),
            Finset.mem_singleton.mp (Finsupp.support_single_subset hb)]
    simp only [hlc1.2, ↓reduceIte]
    omega
  · have hsub_prev : lc.1.support ⊆ wirePrev ckt w := fun u hu =>
      (hsub u hu).elim (fun h => absurd (h ▸ hu) hw_mem) id
    by_cases hc0 : lc.2 = 0
    · simp only [hc0, ↓reduceIte, add_zero]
      exact (Finset.card_le_card hsub_prev).trans (card_wirePrev_le ckt w)
    · simp only [hc0, ↓reduceIte]
      by_cases h1 : lc.1 = 0
      · simp [h1]; omega
      · have hex_notmem : ∃ u ∈ wirePrev ckt w, u ∉ lc.1.support := by
          by_contra hall
          push Not at hall
          have hno_const : ∀ u ∈ wirePrev ckt w, (wireLinComb ckt u).2 = 0 := by
            intro u hu
            have hkind_u := hkind u (hall u hu)
            cases u with
            | input i => rw [wireLinComb_input]
            | gate k' =>
              rcases hkind_u with ⟨_, hi⟩ | ⟨k'', m'', hk'', hop'', hne⟩
              · cases hi
              · cases hk''
                rw [wireLinComb_gate_mul ckt k' hop'',
                  ite_eq_right (fun h => absurd h hne.ne_empty)]
          cases w with
          | input i =>
            exact hc0 (by change (wireLinComb ckt (.input i)).2 = 0; rw [wireLinComb_input])
          | gate k =>
            cases hop : (ckt.program.lines k).op with
            | const a =>
              have : lc = (0, a) := wireLinComb_gate_const ckt k hop
              rw [this] at h1; exact h1 rfl
            | mul m =>
              have hfix : lc = if (wirePolynomial ckt (.gate k)).vars = ∅ then
                  (0, (wirePolynomial ckt (.gate k)).coeff 0)
                else (Finsupp.single (.gate k) 1, 0) := wireLinComb_gate_mul ckt k hop
              rw [hfix] at h1 hc0
              split_ifs at h1 hc0
              · exact h1 rfl
              · exact hc0 rfl
            | add m c =>
              have hfix := wireLinComb_gate_add ckt k hop
              have hc_eq : lc.2 = ∑ j : Fin m,
                  c j * (wireLinComb ckt ((ckt.program.lines k).wires (hop ▸ j))).2 := by
                change (wireLinComb ckt (.gate k)).2 = _
                rw [hfix]
              have hzero : lc.2 = 0 := by
                rw [hc_eq]
                refine Finset.sum_eq_zero fun j _ => ?_
                have hmem : (ckt.program.lines k).wires (hop ▸ j) ∈ wirePrev ckt (.gate k) :=
                  line_wire_mem_wirePrev ckt k (hop ▸ j)
                rw [hno_const _ hmem, mul_zero]
              exact hc0 hzero
        obtain ⟨u₀, hu₀_prev, hu₀_not⟩ := hex_notmem
        have hlt : lc.1.support.card < (wirePrev ckt w).card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub_prev, fun h => hu₀_not (h ▸ hu₀_prev)⟩)
        have hprev := card_wirePrev_le ckt w
        omega

/-- Construct a syntactically multilinear `(ΣΠ)^d Σ` formula computing `wirePolynomial ckt w` for
any wire `w` of a semantically multilinear circuit `ckt` with `wireProdDepth ckt w ≤ d` and
`2 ≤ s`. -/
private theorem exists_circuit_wire_sigmaPiSigma [Field K] (ckt : SPCircuit K N)
    (hml : IsSemMultilinearCircuit ckt) (hs2 : 2 ≤ ckt.size + N) :
    ∀ d : ℕ, ∀ w : Wire N ckt.size, wireProdDepth ckt w ≤ d →
      ∃ F : SPFormula K N,
        IsSigmaPiSigma d F ∧
        IsSyntacticMultilinear F ∧
        F.polynomial = wirePolynomial ckt w ∧
        formulaSupp F ⊆ (wirePolynomial ckt w).vars ∧
        F.nodeCount ≤ (ckt.size + N) ^ (2 * d + 1) := by
  classical
  let s := ckt.size + N
  intro d
  induction d with
  | zero =>
    intro w hpd
    let lc := wireLinComb ckt w
    obtain ⟨hpoly, hdp, hkind, -, -⟩ := wireLinComb_spec ckt w
    have hcard := wireLinComb_card_le ckt w hs2
    have hinput : ∀ u ∈ lc.1.support, ∃ i : Fin N, u = .input i := by
      intro u hu
      rcases hkind u hu with h | ⟨k, m, rfl, hop, _⟩
      · exact h
      · exfalso
        have h1 := hdp (.gate k) hu
        have hcost : ((ckt.program.lines k).op).mulCost = 1 := by rw [hop]; rfl
        rw [wireProdDepth_gate, hcost] at h1
        omega
    let suppList : Fin lc.1.support.card ≃ lc.1.support := lc.1.support.equivFin.symm
    let m : ℕ := lc.1.support.card + if lc.2 = 0 then 0 else 1
    have hm_le : m ≤ s - 1 := hcard
    let coeffFn : Fin m → K := fun j =>
      if hj : j.val < lc.1.support.card then
        lc.1 (suppList ⟨j.val, hj⟩).1
      else
        lc.2
    let argFn : Fin m → SPFormula K N := fun j =>
      if hj : j.val < lc.1.support.card then
        match (suppList ⟨j.val, hj⟩).1 with
        | .input i => .input i
        | .gate _ => SPFormula.const 0
      else
        SPFormula.const 1
    let F0 : SPFormula K N := SPFormula.add coeffFn argFn
    have hF0_sig : IsSigmaPiSigma 0 F0 := by
      intro j
      dsimp only [argFn]
      split_ifs with hj
      · cases (suppList ⟨j.val, hj⟩).1 <;> trivial
      · trivial
    have hF0_syn : IsSyntacticMultilinear F0 := by
      intro j
      dsimp only [argFn]
      split_ifs with hj
      · cases (suppList ⟨j.val, hj⟩).1 <;> trivial
      · trivial
    have hF0_poly : F0.polynomial = wirePolynomial ckt w := by
      rw [← hpoly, SPFormula.polynomial_add, Finsupp.linearCombination_apply, Finsupp.sum]
      by_cases hc0 : lc.2 = 0
      · have hm_eq : m = lc.1.support.card := by simp [m, hc0]
        rw [hc0, map_zero, add_zero]
        have h1 : (∑ j : Fin m, C (coeffFn j) * (argFn j).polynomial) =
            ∑ j : Fin lc.1.support.card,
              C (lc.1 (suppList j).1) * wirePolynomial ckt (suppList j).1 := by
          refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩) (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun j _ => ⟨⟨j.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩) (fun j _ => ?_)
          have hj : j.val < lc.1.support.card := by omega
          simp only [coeffFn, argFn, hj, ↓reduceDIte]
          obtain ⟨i, hi⟩ := hinput _ (suppList ⟨j.val, hj⟩).2
          rw [hi]
          simp [wirePolynomial_input]
        rw [h1]
        refine (suppList.sum_comp fun u : lc.1.support =>
            C (lc.1 u.1) * wirePolynomial ckt u.1).trans ?_
        rw [Finset.sum_coe_sort lc.1.support fun u => C (lc.1 u) * wirePolynomial ckt u]
        exact Finset.sum_congr rfl fun u _ => (smul_eq_C_mul _ _).symm
      · have hm_eq : m = lc.1.support.card + 1 := by simp [m, hc0]
        have hsum_split : (∑ j : Fin m, C (coeffFn j) * (argFn j).polynomial) =
            (∑ j : Fin lc.1.support.card,
              C (lc.1 (suppList j).1) * wirePolynomial ckt (suppList j).1) + C lc.2 := by
          let lastJ : Fin m := ⟨lc.1.support.card, by omega⟩
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastJ)]
          congr 1
          · refine Finset.sum_bij (fun j hj => ⟨j.val, by
                have hne : j ≠ lastJ := Finset.ne_of_mem_erase hj
                have : j.val ≠ lc.1.support.card := fun h => hne (Fin.ext h)
                omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun j _ => ⟨⟨j.val, by omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by
                  have := congrArg Fin.val h; simp [lastJ] at this; omega,
                  Finset.mem_univ _⟩, Fin.ext rfl⟩)
              (fun j hj => ?_)
            have hlt : j.val < lc.1.support.card := by
              have hne : j ≠ lastJ := Finset.ne_of_mem_erase hj
              have : j.val ≠ lc.1.support.card := fun h => hne (Fin.ext h)
              omega
            simp only [coeffFn, argFn, hlt, ↓reduceDIte]
            obtain ⟨i, hi⟩ := hinput _ (suppList ⟨j.val, hlt⟩).2
            rw [hi]
            simp [wirePolynomial_input]
          · simp [coeffFn, argFn, lastJ]
        rw [hsum_split]
        congr 1
        refine (suppList.sum_comp fun u : lc.1.support =>
            C (lc.1 u.1) * wirePolynomial ckt u.1).trans ?_
        rw [Finset.sum_coe_sort lc.1.support fun u => C (lc.1 u) * wirePolynomial ckt u]
        exact Finset.sum_congr rfl fun u _ => (smul_eq_C_mul _ _).symm
    have hF0_nc : F0.nodeCount ≤ s := by
      have harg_nc : ∀ j, (argFn j).nodeCount = 1 := by
        intro j; dsimp only [argFn]
        split_ifs with hj
        · cases (suppList ⟨j.val, hj⟩).1 <;> rfl
        · rfl
      simp only [F0, SPFormula.add, Formula.nodeCount_gate, harg_nc, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one, SigmaPiOp.arity]
      dsimp only [m, s] at hm_le ⊢
      omega
    refine ⟨zeroOut (wirePolynomial ckt w).vars F0, hF0_sig.zeroOut _, hF0_syn.zeroOut _,
      ?_, ?_, ?_⟩
    · rw [polynomial_zeroOut_eq (by rw [hF0_poly]), hF0_poly]
    · exact (formulaSupp_zeroOut _ _).trans Finset.inter_subset_right
    · rw [nodeCount_zeroOut]; simpa using hF0_nc
  | succ d ih =>
    intro w hpd
    let lc := wireLinComb ckt w
    obtain ⟨hpoly, hdp, hkind, -, -⟩ := wireLinComb_spec ckt w
    have hcard := wireLinComb_card_le ckt w hs2
    have hpi : ∀ u ∈ lc.1.support, ∃ P : SPFormula K N,
        IsPiSigma d P ∧
        IsSyntacticMultilinear P ∧
        P.polynomial = wirePolynomial ckt u ∧
        P.nodeCount ≤ 1 + (s - 1) * s ^ (2 * d + 1) := by
      intro u hu
      rcases hkind u hu with ⟨i, rfl⟩ | ⟨k, m, rfl, hop, hne_vars⟩
      · obtain ⟨hsig, hpoly', -, hsyn', hnc'⟩ :=
          padLeafFormula_spec (K := K) d (L := .input i) trivial
        refine ⟨SPFormula.mul (fun _ : Fin 1 => padLeafFormula d (.input i)),
          ⟨le_rfl, fun _ => hsig⟩,
          ⟨fun a b hab => absurd (Subsingleton.elim a b) hab, fun _ => hsyn'⟩,
          by simp [hpoly', wirePolynomial_input], ?_⟩
        rw [SPFormula.mul, Formula.nodeCount_gate, Finset.univ_unique, Finset.sum_singleton, hnc']
        have h2d : 2 * d + 2 ≤ s ^ (2 * d + 1) := by
          have h2pow : ∀ n : ℕ, 2 * n + 2 ≤ 2 ^ (2 * n + 1) := fun n => by
            induction n with
            | zero => decide
            | succ d' ihd =>
              have : 2 ^ (2 * (d' + 1) + 1) = 4 * 2 ^ (2 * d' + 1) := by ring
              omega
          exact (h2pow d).trans (Nat.pow_le_pow_left hs2 _)
        have h1 : 1 ≤ s - 1 := by omega
        nlinarith
      · have hpd_k : wireProdDepth ckt (.gate k) ≤ d + 1 := (hdp (.gate k) hu).trans hpd
        have hpd_ch : ∀ j : Fin m,
            wireProdDepth ckt ((ckt.program.lines k).wires (hop ▸ j)) ≤ d := by
          intro j
          have h1 := wireProdDepth_gate ckt k
          have hcost : ((ckt.program.lines k).op).mulCost = 1 := by rw [hop]; rfl
          rw [hcost] at h1
          have h2 := Finset.le_sup (f := fun a => wireProdDepth ckt ((ckt.program.lines k).wires a))
            (Finset.mem_univ (hop ▸ j))
          omega
        have hpoly_k : wirePolynomial ckt (.gate k) =
            ∏ j : Fin m, wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)) :=
          wirePolynomial_gate_mul ckt k hop
        have hk_ne : wirePolynomial ckt (.gate k) ≠ 0 := by
          intro h0; rw [h0, vars_0] at hne_vars; exact Finset.not_nonempty_empty hne_vars
        have hch_ne :
            ∀ j : Fin m, wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)) ≠ 0 := by
          intro j hj
          exact hk_ne (by rw [hpoly_k]; exact Finset.prod_eq_zero (Finset.mem_univ j) hj)
        have hprod_ml : IsMultilinear (∏ j : Fin m,
            wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j))) := by
          rw [← hpoly_k]; exact hml (.gate k)
        obtain ⟨hpair, hvars_prod⟩ := pairwise_disjoint_vars_of_isMultilinear_prod Finset.univ
          (fun j _ => hch_ne j) hprod_ml
        let nonConst : Finset (Fin m) := Finset.univ.filter fun j =>
          (wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j))).vars.Nonempty
        let constIdx : Finset (Fin m) := Finset.univ.filter fun j =>
          (wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j))).vars = ∅
        have hnc_nonempty : nonConst.Nonempty := by
          rw [hpoly_k, hvars_prod] at hne_vars
          obtain ⟨v, hv⟩ := hne_vars
          obtain ⟨j, _, hvj⟩ := Finset.mem_biUnion.mp hv
          exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨v, hvj⟩⟩⟩
        have hwire_inj : Set.InjOn (fun j : Fin m => (ckt.program.lines k).wires (hop ▸ j))
            (nonConst : Set (Fin m)) := by
          intro j₁ hj₁ j₂ hj₂ heq
          by_contra hne
          have hdisj := hpair (Finset.mem_univ j₁) (Finset.mem_univ j₂) hne
          dsimp only at heq
          rw [Function.onFun, heq] at hdisj
          obtain ⟨v, hv⟩ := (Finset.mem_filter.mp hj₂).2
          exact Finset.disjoint_left.mp hdisj hv hv
        have hnc_card : nonConst.card ≤ s - 1 := by
          have himg_sub :
              nonConst.image (fun j : Fin m => (ckt.program.lines k).wires (hop ▸ j)) ⊆
                wirePrev ckt (.gate k) := by
            intro v hv
            obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
            exact line_wire_mem_wirePrev ckt k (hop ▸ j)
          rw [← Finset.card_image_of_injOn hwire_inj]
          exact (Finset.card_le_card himg_sub).trans (card_wirePrev_le ckt (.gate k))
        let cProd : K := ∏ j ∈ constIdx,
          (wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j))).coeff 0
        have hcProd_eq : (∏ j ∈ constIdx,
            wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j))) = C cProd := by
          rw [map_prod]
          refine Finset.prod_congr rfl fun j hj => ?_
          exact vars_eq_empty_iff_eq_C.mp (Finset.mem_filter.mp hj).2
        have hprod_split : wirePolynomial ckt (.gate k) =
            C cProd *
              ∏ j ∈ nonConst, wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)) := by
          rw [hpoly_k, ← hcProd_eq, mul_comm]
          have hunion : nonConst ∪ constIdx = Finset.univ := by
            ext j; simp only [nonConst, constIdx, Finset.mem_union, Finset.mem_filter,
              Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]; tauto
          have hdisj_idx : Disjoint nonConst constIdx := by
            rw [Finset.disjoint_left]
            intro j h1 h2
            exact (Finset.mem_filter.mp h1).2.ne_empty (Finset.mem_filter.mp h2).2
          rw [← Finset.prod_union hdisj_idx, hunion]
        let eNC : Fin nonConst.card ≃ nonConst := nonConst.equivFin.symm
        choose subF hsub_sig hsub_syn hsub_poly hsub_supp hsub_nc using
          fun r : Fin nonConst.card =>
            ih ((ckt.program.lines k).wires (hop ▸ (eNC r).1)) (hpd_ch (eNC r).1)
        let r₀ : Fin nonConst.card := ⟨0, Finset.card_pos.mpr hnc_nonempty⟩
        let chF : Fin nonConst.card → SPFormula K N := fun r =>
          if r = r₀ then scaleSigmaPiSigma cProd (subF r) else subF r
        refine ⟨SPFormula.mul chF, ⟨Finset.card_pos.mpr hnc_nonempty, ?_⟩, ?_, ?_, ?_⟩
        · intro r
          dsimp only [chF]
          split_ifs
          · exact (scaleSigmaPiSigma_spec cProd (hsub_sig r) (hsub_syn r)).1
          · exact hsub_sig r
        · refine ⟨fun r₁ r₂ hr => ?_, fun r => ?_⟩
          · have hsupp_le : ∀ r, formulaSupp (chF r) ⊆
                (wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ (eNC r).1))).vars := by
              intro r; dsimp only [chF]; split_ifs
              · rw [(scaleSigmaPiSigma_spec cProd (hsub_sig r) (hsub_syn r)).2.2.1]
                exact hsub_supp r
              · exact hsub_supp r
            refine Disjoint.mono (hsupp_le r₁) (hsupp_le r₂) ?_
            exact hpair (Finset.mem_univ _) (Finset.mem_univ _)
              (fun h => hr (eNC.injective (Subtype.ext h)))
          · dsimp only [chF]; split_ifs
            · exact (scaleSigmaPiSigma_spec cProd (hsub_sig r) (hsub_syn r)).2.2.2.1
            · exact hsub_syn r
        · rw [SPFormula.polynomial_mul, hprod_split]
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
          have h0 : (chF r₀).polynomial = C cProd * (subF r₀).polynomial := by
            simp only [chF, ↓reduceIte]
            exact (scaleSigmaPiSigma_spec cProd (hsub_sig r₀) (hsub_syn r₀)).2.1
          rw [h0, mul_assoc]
          congr 1
          have hrest : ∏ r ∈ Finset.univ.erase r₀, (chF r).polynomial =
              ∏ r ∈ Finset.univ.erase r₀, (subF r).polynomial :=
            Finset.prod_congr rfl fun r hr => by simp [chF, Finset.ne_of_mem_erase hr]
          rw [hrest, Finset.mul_prod_erase Finset.univ (fun r => (subF r).polynomial)
            (Finset.mem_univ r₀)]
          have h1 : (∏ r : Fin nonConst.card, (subF r).polynomial) =
              ∏ r : Fin nonConst.card,
                wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ (eNC r).1)) :=
            Finset.prod_congr rfl fun r _ => hsub_poly r
          rw [h1]
          exact (eNC.prod_comp fun j : nonConst =>
            wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j.1))).trans
            (Finset.prod_coe_sort nonConst fun j =>
              wirePolynomial ckt ((ckt.program.lines k).wires (hop ▸ j)))
        · rw [SPFormula.mul, Formula.nodeCount_gate]
          have hch_nc : ∀ r, (chF r).nodeCount ≤ s ^ (2 * d + 1) := by
            intro r; dsimp only [chF]; split_ifs
            · rw [(scaleSigmaPiSigma_spec cProd (hsub_sig r) (hsub_syn r)).2.2.2.2]
              exact hsub_nc r
            · exact hsub_nc r
          have hsum_nc : ∑ r : Fin nonConst.card, (chF r).nodeCount ≤
              nonConst.card * s ^ (2 * d + 1) :=
            (Finset.sum_le_card_nsmul _ _ _ fun r _ => hch_nc r).trans (by simp)
          have hmul_le := Nat.mul_le_mul_right (s ^ (2 * d + 1)) hnc_card
          rw [add_comm]
          exact Nat.add_le_add_left (hsum_nc.trans hmul_le) 1
    let eSupp : Fin lc.1.support.card ≃ lc.1.support := lc.1.support.equivFin.symm
    choose piF hpi_sig hpi_syn hpi_poly hpi_nc using fun r : Fin lc.1.support.card =>
      hpi (eSupp r).1 (eSupp r).2
    let m : ℕ := lc.1.support.card + if lc.2 = 0 then 0 else 1
    let constPi : SPFormula K N :=
      SPFormula.mul (fun _ : Fin 1 => padLeafFormula d (SPFormula.const 1))
    have hconstPi : IsPiSigma d constPi ∧ IsSyntacticMultilinear constPi ∧
        constPi.polynomial = 1 ∧ constPi.nodeCount ≤ 1 + (s - 1) * s ^ (2 * d + 1) := by
      obtain ⟨hsig, hpoly', -, hsyn', hnc'⟩ :=
        padLeafFormula_spec (K := K) d (L := SPFormula.const (1 : K)) trivial
      refine ⟨⟨le_rfl, fun _ => hsig⟩,
        ⟨fun a b hab => absurd (Subsingleton.elim a b) hab, fun _ => hsyn'⟩,
        by simp [constPi, hpoly'], ?_⟩
      dsimp only [constPi]
      rw [SPFormula.mul, Formula.nodeCount_gate, Finset.univ_unique,
        Finset.sum_singleton, hnc']
      have h2d : 2 * d + 2 ≤ s ^ (2 * d + 1) := by
        have h2pow : ∀ n : ℕ, 2 * n + 2 ≤ 2 ^ (2 * n + 1) := fun n => by
          induction n with
          | zero => decide
          | succ d' ihd =>
            have : 2 ^ (2 * (d' + 1) + 1) = 4 * 2 ^ (2 * d' + 1) := by ring
            omega
        exact (h2pow d).trans (Nat.pow_le_pow_left hs2 _)
      have h1 : 1 ≤ s - 1 := by omega
      nlinarith
    let cTop : Fin m → K := fun j =>
      if hj : j.val < lc.1.support.card then lc.1 (eSupp ⟨j.val, hj⟩).1 else lc.2
    let argTop : Fin m → SPFormula K N := fun j =>
      if hj : j.val < lc.1.support.card then piF ⟨j.val, hj⟩ else constPi
    let F0 : SPFormula K N := SPFormula.add cTop argTop
    have hF0_sig : IsSigmaPiSigma (d + 1) F0 := by
      intro j; dsimp only [argTop]; split_ifs with hj
      · exact hpi_sig _
      · exact hconstPi.1
    have hF0_syn : IsSyntacticMultilinear F0 := by
      intro j; dsimp only [argTop]; split_ifs with hj
      · exact hpi_syn _
      · exact hconstPi.2.1
    have hF0_poly : F0.polynomial = wirePolynomial ckt w := by
      rw [← hpoly, SPFormula.polynomial_add, Finsupp.linearCombination_apply, Finsupp.sum]
      by_cases hc0 : lc.2 = 0
      · have hm_eq : m = lc.1.support.card := by simp [m, hc0]
        rw [hc0, map_zero, add_zero]
        have h1 : (∑ j : Fin m, C (cTop j) * (argTop j).polynomial) =
            ∑ r : Fin lc.1.support.card,
              C (lc.1 (eSupp r).1) * wirePolynomial ckt (eSupp r).1 := by
          refine Finset.sum_bij (fun j _ => ⟨j.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
            (fun r _ => ⟨⟨r.val, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun j _ => ?_)
          have hj : j.val < lc.1.support.card := by omega
          simp only [cTop, argTop, hj, ↓reduceDIte, hpi_poly]
        rw [h1]
        refine (eSupp.sum_comp fun u : lc.1.support =>
            C (lc.1 u.1) * wirePolynomial ckt u.1).trans ?_
        rw [Finset.sum_coe_sort lc.1.support fun u => C (lc.1 u) * wirePolynomial ckt u]
        exact Finset.sum_congr rfl fun u _ => (smul_eq_C_mul _ _).symm
      · have hm_eq : m = lc.1.support.card + 1 := by simp [m, hc0]
        let lastJ : Fin m := ⟨lc.1.support.card, by omega⟩
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ lastJ)]
        congr 1
        · have h1 : (∑ j ∈ Finset.univ.erase lastJ, C (cTop j) * (argTop j).polynomial) =
              ∑ r : Fin lc.1.support.card,
                C (lc.1 (eSupp r).1) * wirePolynomial ckt (eSupp r).1 := by
            refine Finset.sum_bij (fun j hj => ⟨j.val, by
                have hne : j ≠ lastJ := Finset.ne_of_mem_erase hj
                have : j.val ≠ lc.1.support.card := fun h => hne (Fin.ext h)
                omega⟩)
              (fun _ _ => Finset.mem_univ _)
              (fun a _ b _ h => Fin.ext (by simpa using congrArg Fin.val h))
              (fun r _ => ⟨⟨r.val, by omega⟩,
                Finset.mem_erase.mpr ⟨fun h => by
                  have := congrArg Fin.val h; simp [lastJ] at this; omega,
                  Finset.mem_univ _⟩, Fin.ext rfl⟩)
              (fun j hj => ?_)
            have hne : j ≠ lastJ := Finset.ne_of_mem_erase hj
            have : j.val ≠ lc.1.support.card := fun h => hne (Fin.ext h)
            have hlt : j.val < lc.1.support.card := by omega
            simp only [cTop, argTop, hlt, ↓reduceDIte, hpi_poly]
          rw [h1]
          refine (eSupp.sum_comp fun u : lc.1.support =>
              C (lc.1 u.1) * wirePolynomial ckt u.1).trans ?_
          rw [Finset.sum_coe_sort lc.1.support fun u => C (lc.1 u) * wirePolynomial ckt u]
          exact Finset.sum_congr rfl fun u _ => (smul_eq_C_mul _ _).symm
        · simp [cTop, argTop, lastJ, hconstPi.2.2.1]; rfl
    have hF0_nc : F0.nodeCount ≤ s ^ (2 * (d + 1) + 1) := by
      have harg_nc : ∀ j : Fin m, (argTop j).nodeCount ≤ 1 + (s - 1) * s ^ (2 * d + 1) := by
        intro j; dsimp only [argTop]; split_ifs with hj
        · exact hpi_nc _
        · exact hconstPi.2.2.2
      dsimp only [F0]
      rw [SPFormula.add, Formula.nodeCount_gate]
      have hsum_nc : ∑ j : Fin m, (argTop j).nodeCount ≤
          (s - 1) * (1 + (s - 1) * s ^ (2 * d + 1)) := by
        calc ∑ j : Fin m, (argTop j).nodeCount
            ≤ m * (1 + (s - 1) * s ^ (2 * d + 1)) :=
              (Finset.sum_le_card_nsmul _ _ _ fun j _ => harg_nc j).trans (by simp)
          _ ≤ (s - 1) * (1 + (s - 1) * s ^ (2 * d + 1)) :=
              Nat.mul_le_mul_right _ hcard
      have hpow : s ^ (2 * (d + 1) + 1) = s * s * s ^ (2 * d + 1) := by ring
      rw [hpow]
      have hspow : s ≤ s ^ (2 * d + 1) := Nat.le_self_pow (by omega) s
      have h2 : 1 + (s - 1) * (s - 1) ≤ s * s := by
        have : s = (s - 1) + 1 := by omega
        nlinarith
      calc (∑ j : Fin m, (argTop j).nodeCount) + 1
          ≤ (s - 1) * (1 + (s - 1) * s ^ (2 * d + 1)) + 1 := Nat.add_le_add_right hsum_nc 1
        _ = s + (s - 1) * (s - 1) * s ^ (2 * d + 1) := by
            rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc]; omega
        _ ≤ s ^ (2 * d + 1) + (s - 1) * (s - 1) * s ^ (2 * d + 1) :=
            Nat.add_le_add_right hspow _
        _ = (1 + (s - 1) * (s - 1)) * s ^ (2 * d + 1) := by ring
        _ ≤ (s * s) * s ^ (2 * d + 1) := Nat.mul_le_mul_right _ h2
        _ = s * s * s ^ (2 * d + 1) := by ring
    refine ⟨zeroOut (wirePolynomial ckt w).vars F0, hF0_sig.zeroOut _, hF0_syn.zeroOut _,
      ?_, ?_, ?_⟩
    · rw [polynomial_zeroOut_eq (by rw [hF0_poly]), hF0_poly]
    · exact (formulaSupp_zeroOut _ _).trans Finset.inter_subset_right
    · rw [nodeCount_zeroOut]; exact hF0_nc

/-- **Lemma 4 (`lem:RY-nf-ckts`, Raz–Yehudayoff 2009 Lemma 2.1)**: for any semantically
multilinear circuit `ckt` of product-depth at most `Δ` (`Δ ≥ 1`) and total size `ckt.size + N ≤ s`
(`s ≥ 1`), there is a syntactically multilinear `(ΣΠ)^Δ Σ` formula `F` of size at most
`(Δ + 1) ^ 2 * s ^ (2 * Δ + 1)` computing the same polynomial as `ckt`. -/
theorem exists_syntactic_sigmaPiSigma_of_multilinear_circuit [Field K] {Δ s : ℕ}
    (hΔ : 1 ≤ Δ) (hs : 1 ≤ s) (ckt : SPCircuit K N) (hml : IsSemMultilinearCircuit ckt)
    (hpd : ckt.productDepth ≤ Δ) (hsize : circuitTotalSize ckt ≤ s) :
    ∃ F : SPFormula K N,
      IsSyntacticMultilinear F ∧
      IsSigmaPiSigma Δ F ∧
      F.polynomial = ckt.polynomial ∧
      F.nodeCount ≤ (Δ + 1) ^ 2 * s ^ (2 * Δ + 1) := by
  by_cases h2 : 2 ≤ ckt.size + N
  · have hpd_out : wireProdDepth ckt (ckt.outputs 0) ≤ Δ :=
      (Circuit.wireDepthsWith_outputs_le_depthWith SigmaPiOp.mulCost ckt 0).trans hpd
    obtain ⟨F, hFsig, hFsyn, hFpoly, -, hFnc⟩ :=
      exists_circuit_wire_sigmaPiSigma ckt hml h2 Δ (ckt.outputs 0) hpd_out
    have hpoly_eq : wirePolynomial ckt (ckt.outputs 0) = ckt.polynomial := rfl
    refine ⟨F, hFsyn, hFsig, hFpoly.trans hpoly_eq, ?_⟩
    have hpow : (ckt.size + N) ^ (2 * Δ + 1) ≤ s ^ (2 * Δ + 1) :=
      Nat.pow_le_pow_left hsize _
    have h1 : 1 ≤ (Δ + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    calc F.nodeCount ≤ (ckt.size + N) ^ (2 * Δ + 1) := hFnc
      _ ≤ s ^ (2 * Δ + 1) := hpow
      _ ≤ (Δ + 1) ^ 2 * s ^ (2 * Δ + 1) := Nat.le_mul_of_pos_left _ (by omega)
  · have hle1 : ckt.size + N ≤ 1 := by omega
    obtain ⟨L, hL_leaf, hL_poly⟩ :
        ∃ L : SPFormula K N, IsLeaf L ∧ L.polynomial = ckt.polynomial := by
      by_cases hN0 : N = 0
      · subst hN0
        refine ⟨SPFormula.const (ckt.polynomial.coeff 0), trivial, ?_⟩
        rw [SPFormula.polynomial_const]
        exact (vars_eq_empty_iff_eq_C.mp (by ext i; exact i.elim0)).symm
      · have hC0 : ckt.size = 0 := by omega
        cases hw : ckt.outputs 0 with
        | gate k => exact absurd k.isLt (by omega)
        | input i =>
          refine ⟨.input i, trivial, ?_⟩
          change X i = wirePolynomial ckt (ckt.outputs 0)
          rw [hw, wirePolynomial_input]
    obtain ⟨hsig, hpoly', -, hsyn', hnc'⟩ := padLeafFormula_spec (K := K) Δ hL_leaf
    refine ⟨padLeafFormula Δ L, hsyn', hsig, hpoly'.trans hL_poly, ?_⟩
    rw [hnc']
    have hpow1 : 1 ≤ s ^ (2 * Δ + 1) := Nat.one_le_pow _ _ hs
    have hquad : 2 * Δ + 2 ≤ (Δ + 1) ^ 2 := by nlinarith
    exact hquad.trans (Nat.le_mul_of_pos_right _ hpow1)

end CircuitNormalForm

end Papers.arxiv_1710_05481
