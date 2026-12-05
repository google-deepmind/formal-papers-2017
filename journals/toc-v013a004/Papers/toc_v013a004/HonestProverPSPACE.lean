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

public import CslibFrontier.Computability.Complexity.Classes.IP.TQBF
public import CslibFrontier.Computability.Complexity.Classes.Space
import Papers.toc_v013a004.ArithEvalPSPACE
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolySpace.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Eq
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Prime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Search
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatPower
import CslibFrontier.Computability.Machines.Turing.MultiTape.ResourceBounds.Polynomial.Automation
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Space Honest Prover for the `TQBF` Interactive Proof (Section 4.3)

Combines the explicit-stack `PSPACE` evaluator from `Papers.«toc-v013a004».ArithEvalPSPACE` with
polynomial-time Lagrange interpolation over `ZMod p` to build an explicit deterministic
polynomial-space algorithm computing every bit of the honest prover's reply in Shamir/Shen's
interactive proof for `TQBF` (`Cslib.Complexity.QBFProtocol.verifier`).

## Main definitions

* `Papers.«toc-v013a004».honestReplyRaw`: explicit PSPACE function computing the honest prover's
  encoded reply word from a raw `(ψ, (msg, idx))` bitstring.
* `Papers.«toc-v013a004».honestBitRaw`: single-bit query predicate of the honest prover.
* `Papers.«toc-v013a004».honestBitLang`: bit-level language of the honest `TQBF` prover.

## Main results

* `Papers.«toc-v013a004».honestBitLang_mem_PSPACE`: `honestBitLang ∈ PSPACE encBits`.
* `Papers.«toc-v013a004».honestReplyRaw_eq_encodeReply`: on every verifier query `q`,
  `honestReplyRaw` produces the exact honest reply word `encodeReply p ((honestReplyAt D q.formula
  q.point).map ZMod.val)`.
* `Papers.«toc-v013a004».length_honestReplyRaw_le`: every honest reply word has length at most
  `replyLimit p D`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Logic.PL Cslib.Complexity Cslib.Complexity.QBFProtocol
open Cslib.Complexity.QBFProtocol.Machine
open Turing Turing.MultiTapeTM Polynomial

attribute [local fun_prop] aInput_pt aValue_pt

/-! ### Part 1: Polynomial-Time Lagrange Interpolation Modulo Prime `p` -/

/-- Multiplicative inverse of `a` modulo `p` by brute-force search over `0 .. p - 1`. -/
private def invMod (p a : ℕ) : ℕ :=
  ((List.range p).find? fun b => (a * b) % p == 1).getD 0

private theorem invMod_lt {p : ℕ} (hp : 0 < p) (a : ℕ) : invMod p a < p := by
  unfold invMod
  cases h : (List.range p).find? fun b => (a * b) % p == 1 with
  | none => simpa using hp
  | some b =>
    have hmem := List.mem_of_find?_eq_some h
    simpa [List.mem_range] using hmem

private theorem natCast_mul_invMod {p : ℕ} [Fact p.Prime] {a : ℕ} (ha : (a : ZMod p) ≠ 0) :
    (a : ZMod p) * (invMod p a : ZMod p) = 1 := by
  have hp : 1 < p := (Fact.out (p := p.Prime)).one_lt
  let b₀ := ((a : ZMod p)⁻¹).val
  have hb₀_lt : b₀ < p := ZMod.val_lt _
  have hb₀_ok : (a * b₀) % p = 1 := by
    have h1 : ((a * b₀ : ℕ) : ZMod p) = (1 : ZMod p) := by
      simp [b₀, mul_inv_cancel₀ ha]
    have h2 : ((a * b₀ : ℕ) : ZMod p).val = (1 : ZMod p).val := congrArg ZMod.val h1
    rw [ZMod.val_natCast, ZMod.val_one] at h2
    exact h2
  have hex : ∃ b ∈ List.range p, ((a * b) % p == 1) = true :=
    ⟨b₀, List.mem_range.2 hb₀_lt, beq_iff_eq.2 hb₀_ok⟩
  rcases hfind : (List.range p).find? (fun b => (a * b) % p == 1) with _ | b
  · rcases hex with ⟨b₀, hmem, hok⟩
    exact absurd hok (by simpa using List.find?_eq_none.1 hfind b₀ hmem)
  · have hsat : (a * b) % p = 1 := by
      have h := List.find?_some hfind
      exact beq_iff_eq.1 h
    have hinv : invMod p a = b := by simp [invMod, hfind]
    rw [hinv, ← Nat.cast_mul, ← ZMod.natCast_mod, hsat, Nat.cast_one]

/-- Multiply coefficient list `cs` by `(X - c)` modulo `p` (`p ≥ 1`; returns `0`s if `p = 0`). -/
private def polyMulLinearMod (p c : ℕ) (cs : List ℕ) : List ℕ :=
  (List.range (cs.length + 1)).map fun k =>
    if p == 0 then 0
    else ((if k == 0 then 0 else cs.getD (k - 1) 0) + subMod p 0 (c * cs.getD k 0)) % p

private theorem length_polyMulLinearMod (p c : ℕ) (cs : List ℕ) :
    (polyMulLinearMod p c cs).length = cs.length + 1 := by
  simp [polyMulLinearMod]

private theorem ofCoeffList_polyMulLinearMod {p : ℕ} [NeZero p] (c : ℕ) (cs : List ℕ) :
    ofCoeffList ((polyMulLinearMod p c cs).map (Nat.cast : ℕ → ZMod p)) =
      (X - C (c : ZMod p)) * ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p)) := by
  have hp0 : (p == 0) = false := beq_false_of_ne (NeZero.ne p)
  ext k
  cases k with
  | zero =>
    rw [coeff_ofCoeffList, sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, zero_sub,
      List.getD_eq_getElem _ _ (by simp [length_polyMulLinearMod])]
    simp only [polyMulLinearMod, hp0, Bool.false_eq_true, ↓reduceIte, List.getElem_map,
      List.getElem_range, beq_self_eq_true, zero_add, ZMod.natCast_mod, natCast_subMod,
      Nat.cast_zero, Nat.cast_mul, zero_sub]
    rw [coeff_ofCoeffList, ← Nat.cast_zero (R := ZMod p), List.getD_map]
  | succ k =>
    rw [coeff_ofCoeffList, sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul]
    by_cases hk : k + 1 < cs.length + 1
    · have hk0 : (k + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero k)
      rw [List.getD_eq_getElem _ _ (by simp [length_polyMulLinearMod, hk])]
      simp only [polyMulLinearMod, hp0, hk0, Bool.false_eq_true, ↓reduceIte, List.getElem_map,
        List.getElem_range, Nat.add_sub_cancel, ZMod.natCast_mod, Nat.cast_add, natCast_subMod,
        Nat.cast_zero, Nat.cast_mul, zero_sub]
      rw [coeff_ofCoeffList, coeff_ofCoeffList, ← Nat.cast_zero (R := ZMod p), List.getD_map,
        List.getD_map, sub_eq_add_neg]
    · rw [List.getD_eq_default _ _ (by simp [length_polyMulLinearMod]; omega),
        coeff_ofCoeffList, coeff_ofCoeffList,
        List.getD_eq_default (l := cs.map (Nat.cast : ℕ → ZMod p)) _ (by simp; omega),
        List.getD_eq_default (l := cs.map (Nat.cast : ℕ → ZMod p)) _ (by simp; omega),
        mul_zero, sub_self]

/-- Numerator basis polynomial `∏_{j ≤ D, j ≠ i} (X - j)` modulo `p`. -/
private def lagrangeNumMod (p D i : ℕ) : List ℕ :=
  ((List.range (D + 1)).filter (· != i)).foldl (fun cs j => polyMulLinearMod p j cs)
    [if p == 0 then 0 else 1 % p]

/-- Denominator `∏_{j ≤ D, j ≠ i} (i - j)` modulo `p`. -/
private def lagrangeDenMod (p D i : ℕ) : ℕ :=
  ((List.range (D + 1)).filter (· != i)).foldl
    (fun acc j => if p == 0 then 0 else (acc * subMod p i j) % p) (if p == 0 then 0 else 1 % p)

/-- Lagrange interpolation modulo `p` at nodes `0, 1, ..., D` for values `vals`. -/
private def lagrangeMod (p D : ℕ) (vals : List ℕ) : List ℕ :=
  let nums := (List.range (D + 1)).map fun i =>
    let w := if p == 0 then 0 else (vals.getD i 0 * invMod p (lagrangeDenMod p D i)) % p
    (w, lagrangeNumMod p D i)
  (List.range (D + 1)).map fun k =>
    nums.foldl (fun acc pair => if p == 0 then 0 else (acc + pair.1 * pair.2.getD k 0) % p) 0

private theorem length_lagrangeMod (p D : ℕ) (vals : List ℕ) :
    (lagrangeMod p D vals).length = D + 1 := by
  simp [lagrangeMod]

private theorem lt_of_mem_lagrangeMod {p : ℕ} (hp : 0 < p) (D : ℕ) (vals : List ℕ) {a : ℕ}
    (ha : a ∈ lagrangeMod p D vals) : a < p := by
  have hp0 : (p == 0) = false := beq_false_of_ne (Nat.ne_of_gt hp)
  unfold lagrangeMod at ha
  simp only [hp0, Bool.false_eq_true, ↓reduceIte, List.mem_map, List.mem_range] at ha
  rcases ha with ⟨k, _, rfl⟩
  have hgen : ∀ (l : List (ℕ × List ℕ)) (init : ℕ), init < p →
      l.foldl (fun acc pair => (acc + pair.1 * pair.2.getD k 0) % p) init < p := by
    intro l
    induction l with
    | nil => intro init hi; exact hi
    | cons x xs ih => intro init _; exact ih _ (Nat.mod_lt _ hp)
  exact hgen _ 0 hp

private theorem ofCoeffList_lagrangeNumMod {p : ℕ} [NeZero p] (D i : ℕ) :
    ofCoeffList ((lagrangeNumMod p D i).map (Nat.cast : ℕ → ZMod p)) =
      (((List.range (D + 1)).filter (· != i)).map fun (j : ℕ) =>
        X - C (j : ZMod p)).prod := by
  have hp0 : (p == 0) = false := beq_false_of_ne (NeZero.ne p)
  unfold lagrangeNumMod
  simp only [hp0, Bool.false_eq_true, ↓reduceIte]
  have hgen : ∀ (l : List ℕ) (cs : List ℕ),
      ofCoeffList ((l.foldl (fun acc j => polyMulLinearMod p j acc) cs).map
        (Nat.cast : ℕ → ZMod p)) =
      (l.map fun (j : ℕ) => X - C (j : ZMod p)).prod *
        ofCoeffList (cs.map (Nat.cast : ℕ → ZMod p)) := by
    intro l
    induction l with
    | nil => intro cs; simp
    | cons j js ih =>
      intro cs
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih,
        ofCoeffList_polyMulLinearMod]
      ring
  rw [hgen]
  have h1 : ofCoeffList (([1 % p] : List ℕ).map (Nat.cast : ℕ → ZMod p)) = 1 := by
    ext k
    cases k with
    | zero => simp [coeff_ofCoeffList, ZMod.natCast_mod]
    | succ k => simp [coeff_ofCoeffList, coeff_one]
  rw [h1, mul_one]

private theorem natCast_lagrangeDenMod {p : ℕ} [NeZero p] (D i : ℕ) :
    (lagrangeDenMod p D i : ZMod p) =
      (((List.range (D + 1)).filter (· != i)).map fun (j : ℕ) =>
        (i : ZMod p) - (j : ZMod p)).prod := by
  have hp0 : (p == 0) = false := beq_false_of_ne (NeZero.ne p)
  unfold lagrangeDenMod
  simp only [hp0, Bool.false_eq_true, ↓reduceIte]
  have hgen : ∀ (l : List ℕ) (acc : ℕ),
      ((l.foldl (fun a j => (a * subMod p i j) % p) acc : ℕ) : ZMod p) =
      (acc : ZMod p) * (l.map fun (j : ℕ) => (i : ZMod p) - (j : ZMod p)).prod := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j js ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, ZMod.natCast_mod,
        Nat.cast_mul, natCast_subMod]
      ring
  rw [hgen]
  simp [ZMod.natCast_mod]

private theorem length_filter_bne_nodup {l : List ℕ} {i : ℕ} (hnd : l.Nodup) (hm : i ∈ l) :
    (l.filter (· != i)).length + 1 = l.length := by
  induction l with
  | nil => simp at hm
  | cons a as ih =>
    rw [List.nodup_cons] at hnd
    rw [List.filter_cons, List.length_cons]
    by_cases hai : a = i
    · subst hai
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      have hfilt : as.filter (· != a) = as :=
        List.filter_eq_self.2 fun x hx => bne_iff_ne.2 fun h => hnd.1 (h ▸ hx)
      rw [hfilt]
    · have hne : (a != i) = true := bne_iff_ne.2 hai
      simp only [hne, ↓reduceIte, List.length_cons]
      have hih := ih hnd.2 ((List.mem_cons.1 hm).resolve_left (Ne.symm hai))
      omega

private theorem lagrangeMod_eq_coeffsBelow {p D : ℕ} [Fact p.Prime] (hDp : D + 1 ≤ p)
    (P : (ZMod p)[X]) (hdeg : P.natDegree ≤ D) (vals : List ℕ)
    (hvals : ∀ z < D + 1, vals.getD z 0 = (P.eval (z : ZMod p)).val) :
    lagrangeMod p D vals = (coeffsBelow P (D + 1)).map ZMod.val := by
  have hp : 0 < p := (Fact.out (p := p.Prime)).pos
  have hp0 : (p == 0) = false := beq_false_of_ne (Nat.ne_of_gt hp)
  let Q : (ZMod p)[X] := ofCoeffList ((lagrangeMod p D vals).map (Nat.cast : ℕ → ZMod p))
  have hQ_deg : Q.natDegree ≤ D := by
    have h1 := natDegree_ofCoeffList_le ((lagrangeMod p D vals).map (Nat.cast : ℕ → ZMod p))
    rw [List.length_map, length_lagrangeMod] at h1
    dsimp only [Q]
    omega
  have hQ_eq_sum : Q = ∑ i ∈ Finset.range (D + 1),
      C (((vals.getD i 0 * invMod p (lagrangeDenMod p D i)) % p : ℕ) : ZMod p) *
        ofCoeffList ((lagrangeNumMod p D i).map (Nat.cast : ℕ → ZMod p)) := by
    ext k
    rw [finsetSum_coeff]
    by_cases hk : k < D + 1
    · rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ (by simp [length_lagrangeMod, hk])]
      simp only [lagrangeMod, hp0, Bool.false_eq_true, ↓reduceIte, List.getElem_map,
        List.getElem_range]
      have hfold : ∀ (l : List ℕ) (acc : ℕ),
          (((l.map fun i => ((vals.getD i 0 * invMod p (lagrangeDenMod p D i)) % p,
              lagrangeNumMod p D i)).foldl (fun a pair => (a + pair.1 * pair.2.getD k 0) % p)
              acc : ℕ) : ZMod p) =
          (acc : ZMod p) + (l.map fun i =>
            (((vals.getD i 0 * invMod p (lagrangeDenMod p D i)) % p : ℕ) : ZMod p) *
              ((lagrangeNumMod p D i).getD k 0 : ZMod p)).sum := by
        intro l
        induction l with
        | nil => intro acc; simp
        | cons i is ih =>
          intro acc
          simp only [List.map_cons, List.foldl_cons, List.sum_cons, ih, ZMod.natCast_mod,
            Nat.cast_add, Nat.cast_mul]
          ring
      rw [hfold, Nat.cast_zero, zero_add]
      have hsum : ∀ (m : ℕ) (f : ℕ → ZMod p),
          ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
        intro m f
        induction m with
        | zero => simp
        | succ m ih =>
          rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
            List.sum_singleton, ih, Finset.sum_range_succ]
      rw [hsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_C_mul, coeff_ofCoeffList, ← Nat.cast_zero (R := ZMod p), List.getD_map]
    · rw [coeff_ofCoeffList, List.getD_eq_default _ _ (by simp [length_lagrangeMod]; omega)]
      symm
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [coeff_C_mul, coeff_ofCoeffList]
      have hlen_num : (lagrangeNumMod p D i).length = D + 1 := by
        unfold lagrangeNumMod
        have hfold_len : ∀ (l : List ℕ) (cs : List ℕ),
            (l.foldl (fun acc j => polyMulLinearMod p j acc) cs).length =
              cs.length + l.length := by
          intro l
          induction l with
          | nil => intro cs; simp
          | cons j js ih =>
            intro cs
            rw [List.foldl_cons, ih, length_polyMulLinearMod, List.length_cons]
            omega
        rw [hfold_len, List.length_singleton]
        have hfl := length_filter_bne_nodup (l := List.range (D + 1)) List.nodup_range
          (List.mem_range.2 (Finset.mem_range.1 hi))
        rw [List.length_range] at hfl
        omega
      rw [List.getD_eq_default (l := (lagrangeNumMod p D i).map (Nat.cast : ℕ → ZMod p)) _
        (by simp [hlen_num]; omega), mul_zero]
  have heval_eq : ∀ z < D + 1, Q.eval (z : ZMod p) = P.eval (z : ZMod p) := by
    intro z hz
    rw [hQ_eq_sum, eval_finsetSum]
    rw [Finset.sum_eq_single z]
    · rw [eval_mul, eval_C, ofCoeffList_lagrangeNumMod, eval_list_prod]
      have hprod_nz : ∀ l : List (ZMod p), (∀ x ∈ l, x ≠ 0) → l.prod ≠ 0 := by
        intro l hl
        induction l with
        | nil => simp
        | cons a as ih =>
          rw [List.prod_cons]
          exact mul_ne_zero (hl a List.mem_cons_self)
            (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))
      have hden_ne : (lagrangeDenMod p D z : ZMod p) ≠ 0 := by
        rw [natCast_lagrangeDenMod]
        refine hprod_nz _ fun x hx => ?_
        simp only [List.mem_map, List.mem_filter, List.mem_range, bne_iff_ne] at hx
        rcases hx with ⟨j, ⟨hj, hjz⟩, rfl⟩
        intro h0
        have heq_z : (z : ZMod p) = (j : ZMod p) := sub_eq_zero.1 h0
        have hval_eq := congrArg ZMod.val heq_z
        rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval_eq
        exact hjz hval_eq.symm
      have hprod_eq : ((((List.range (D + 1)).filter (· != z)).map fun (j : ℕ) =>
          X - C (j : ZMod p)).map (eval (z : ZMod p))).prod = (lagrangeDenMod p D z : ZMod p) := by
        rw [natCast_lagrangeDenMod, List.map_map]
        congr 1
        refine List.map_congr_left fun j _ => ?_
        simp
      rw [hprod_eq, ZMod.natCast_mod, Nat.cast_mul, mul_assoc,
        mul_comm (invMod p (lagrangeDenMod p D z) : ZMod p), natCast_mul_invMod hden_ne, mul_one,
        hvals z hz, ZMod.natCast_zmod_val]
    · intro i hi hiz
      rw [eval_mul, eval_C, ofCoeffList_lagrangeNumMod, eval_list_prod]
      have hzero : (0 : ZMod p) ∈ ((((List.range (D + 1)).filter (· != i)).map fun (j : ℕ) =>
          X - C (j : ZMod p)).map (eval (z : ZMod p))) := by
        rw [List.mem_map]
        refine ⟨X - C (z : ZMod p), ?_, by simp⟩
        rw [List.mem_map]
        exact ⟨z, List.mem_filter.2 ⟨List.mem_range.2 hz, bne_iff_ne.2 hiz.symm⟩, rfl⟩
      rw [List.prod_eq_zero hzero, mul_zero]
    · intro hz'; exact absurd (Finset.mem_range.2 hz) hz'
  have hQP : Q = P := by
    by_contra hne
    have hdiff_ne : Q - P ≠ 0 := sub_ne_zero.2 hne
    have hdeg_lt : (Q - P).natDegree < (Finset.range (D + 1)).card := by
      rw [Finset.card_range]
      exact Nat.lt_succ_of_le ((natDegree_sub_le Q P).trans (max_le hQ_deg hdeg))
    let S : Finset (ZMod p) := (Finset.range (D + 1)).image (Nat.cast : ℕ → ZMod p)
    have hS_card : S.card = D + 1 := by
      rw [Finset.card_image_of_injOn]
      · exact Finset.card_range _
      · intro a ha b hb hab
        have h1 : a < D + 1 := Finset.mem_range.1 ha
        have h2 : b < D + 1 := Finset.mem_range.1 hb
        have hval := congrArg ZMod.val hab
        rwa [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at hval
    have hsub : S ⊆ (Q - P).roots.toFinset := by
      intro x hx
      rcases Finset.mem_image.1 hx with ⟨z, hz, rfl⟩
      rw [Multiset.mem_toFinset, mem_roots hdiff_ne, IsRoot, eval_sub,
        heval_eq z (Finset.mem_range.1 hz), sub_self]
    have hle := (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (card_roots' (Q - P)))
    rw [hS_card] at hle
    rw [Finset.card_range] at hdeg_lt
    omega
  apply List.ext_getElem
  · simp [length_lagrangeMod]
  · intro k hk1 hk2
    have hk : k < D + 1 := by simpa [length_lagrangeMod] using hk1
    have hcoeff : Q.coeff k = P.coeff k := congrArg (fun f => f.coeff k) hQP
    rw [coeff_ofCoeffList, List.getD_eq_getElem _ _ (by simp [hk1])] at hcoeff
    simp only [List.getElem_map, coeffsBelow, List.getElem_range] at hcoeff ⊢
    have hlt := lt_of_mem_lagrangeMod hp D vals (List.getElem_mem hk1)
    have hval := congrArg ZMod.val hcoeff
    rwa [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hval

section LagrangePolyTime

open ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime ComputableInPolySpace

@[local fun_prop] private lemma invMod_pt {γ : Type} {encIn : γ ↪ List Bool} {p a : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (ha : ComputableInPolyTime a encIn encUnary) :
    ComputableInPolyTime (fun x => invMod (p x) (a x)) encIn encUnary := by
  unfold invMod
  have htest : ComputableInPolyTime (fun q : γ × ℕ => (a q.1 * q.2) % p q.1 == 1)
      (encPair encIn encUnary) encBool := by fun_prop
  exact optionGetDWithInput (findWithInput (range.comp hp) htest) (const 0)

@[local fun_prop] private lemma polyMulLinearMod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p c : γ → ℕ} {cs : γ → List ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hc : ComputableInPolyTime c encIn encUnary)
    (hcs : ComputableInPolyTime cs encIn (encList encUnary)) :
    ComputableInPolyTime (fun x => polyMulLinearMod (p x) (c x) (cs x)) encIn
      (encList encUnary) := by
  unfold polyMulLinearMod
  have hbody : ComputableInPolyTime
      (fun q : γ × ℕ =>
        if p q.1 == 0 then 0
        else ((if q.2 == 0 then 0 else (cs q.1).getD (q.2 - 1) 0) +
          subMod (p q.1) 0 (c q.1 * (cs q.1).getD q.2 0)) % p q.1)
      (encPair encIn encUnary) encUnary := by fun_prop
  exact mapWithInput (range.comp (by fun_prop)) hbody

@[local fun_prop] private lemma lagrangeDenMod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p D i : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => lagrangeDenMod (p x) (D x) (i x)) encIn encUnary := by
  unfold lagrangeDenMod
  have hfilt : ComputableInPolyTime (fun x => (List.range (D x + 1)).filter (· != i x))
      encIn (encList encUnary) :=
    filterWithInput (range.comp (by fun_prop)) (by fun_prop)
  refine foldlWithInput_of_bounded_growth (encA := encUnary) (encL := encList encUnary)
    (by fun_prop : ComputableInPolyTime (fun x => if p x == 0 then 0 else 1 % p x) encIn encUnary)
    ⟨hfilt, by fun_prop, inferInstance, inferInstance⟩
    (growth := fun x => p x + 1) ⟨(polyBounded hp).add (.const 1), fun x acc j _ => ?_⟩
  simp only [encUnary_apply, List.length_replicate]
  by_cases h0 : p x = 0
  · simp [h0]
  · have hne : (p x == 0) = false := beq_false_of_ne h0
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    have := Nat.mod_lt (acc * subMod (p x) (i x) j) (Nat.pos_of_ne_zero h0); omega

@[local fun_prop] private lemma lagrangeNumMod_pt {γ : Type} {encIn : γ ↪ List Bool}
    {p D i : γ → ℕ}
    (hp : ComputableInPolyTime p encIn encUnary)
    (hD : ComputableInPolyTime D encIn encUnary)
    (hi : ComputableInPolyTime i encIn encUnary) :
    ComputableInPolyTime (fun x => lagrangeNumMod (p x) (D x) (i x)) encIn
      (encList encUnary) := by
  unfold lagrangeNumMod
  have hfilt : ComputableInPolyTime (fun x => (List.range (D x + 1)).filter (· != i x))
      encIn (encList encUnary) :=
    filterWithInput (range.comp (by fun_prop)) (by fun_prop)
  have hinit : ComputableInPolyTime (fun x => [if p x == 0 then 0 else 1 % p x])
      encIn (encList encUnary) := by fun_prop
  have hstep : ComputableInPolyTime
      (fun q : (γ × List ℕ) × ℕ => polyMulLinearMod (p q.1.1) q.2 q.1.2)
      (encPair (encPair encIn (encList encUnary)) encUnary) (encList encUnary) := by fun_prop
  refine foldlWith (encA := encUnary) (encL := encList encUnary) (encP := encIn)
    (encB := encList encUnary) (par := id)
    (list := fun x => (List.range (D x + 1)).filter (· != i x))
    (init := fun x => [if p x == 0 then 0 else 1 % p x])
    (step := fun x acc j => polyMulLinearMod (p x) j acc)
    id' hfilt hinit hstep
    (B := fun x => (D x + 2) * (2 * (p x + 1) + 1))
    (((polyBounded hD).add (.const 2)).mul
      (((PolyBounded.const 2).mul ((polyBounded hp).add (.const 1))).add (.const 1))) ?_
  intro x k hk
  have hlen_lt : (((List.range (D x + 1)).filter (· != i x)).take k).length ≤ D x + 1 := by
    calc (((List.range (D x + 1)).filter (· != i x)).take k).length
        ≤ ((List.range (D x + 1)).filter (· != i x)).length := by simp [List.length_take]
      _ ≤ (List.range (D x + 1)).length := List.length_filter_le _ _
      _ = D x + 1 := List.length_range
  have hgen : ∀ (l : List ℕ) (cs : List ℕ), (∀ a ∈ cs, a ≤ p x) →
      (l.foldl (fun acc j => polyMulLinearMod (p x) j acc) cs).length = cs.length + l.length ∧
      ∀ a ∈ l.foldl (fun acc j => polyMulLinearMod (p x) j acc) cs, a ≤ p x := by
    intro l
    induction l with
    | nil => intro cs hcs; exact ⟨by simp, hcs⟩
    | cons j js ih =>
      intro cs _
      rw [List.foldl_cons]
      have h1 := ih (polyMulLinearMod (p x) j cs) fun a ha => by
        simp only [polyMulLinearMod, List.mem_map, List.mem_range] at ha
        rcases ha with ⟨_, _, rfl⟩
        by_cases hp0 : p x = 0
        · simp [hp0]
        · have hne : (p x == 0) = false := beq_false_of_ne hp0
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
      rw [length_polyMulLinearMod] at h1
      exact ⟨by rw [h1.1, List.length_cons]; omega, h1.2⟩
  have h0 : ∀ a ∈ ([if p x == 0 then 0 else 1 % p x] : List ℕ), a ≤ p x := by
    intro a ha; simp only [List.mem_singleton] at ha; subst ha
    by_cases hp0 : p x = 0
    · simp [hp0]
    · have hne : (p x == 0) = false := beq_false_of_ne hp0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hp0)).le
  obtain ⟨hlen_f, hmem_f⟩ := hgen _ [if p x == 0 then 0 else 1 % p x] h0
  calc (encList encUnary _).length
      ≤ ((((List.range (D x + 1)).filter (· != i x)).take k).foldl
          (fun acc j => polyMulLinearMod (p x) j acc)
          [if p x == 0 then 0 else 1 % p x]).length * (2 * (p x + 1) + 1) :=
        length_encList_le encUnary _ fun a ha => by
          simp only [encUnary_apply, List.length_replicate]
          exact (hmem_f a ha).trans (Nat.le_succ _)
    _ ≤ (D x + 2) * (2 * (p x + 1) + 1) :=
        Nat.mul_le_mul_right _ (by rw [hlen_f, List.length_singleton]; omega)

private theorem computableInPolyTime_lagrangeMod :
    ComputableInPolyTime (fun q : (ℕ × ℕ) × List ℕ => lagrangeMod q.1.1 q.1.2 q.2)
      (encPair (encPair encUnary encUnary) (encList encUnary)) (encList encUnary) := by
  set encIn := encPair (encPair encUnary encUnary) (encList encUnary)
  unfold lagrangeMod
  have hnums : ComputableInPolyTime
      (fun q : (ℕ × ℕ) × List ℕ =>
        (List.range (q.1.2 + 1)).map fun i =>
          (if q.1.1 == 0 then 0 else (q.2.getD i 0 * invMod q.1.1 (lagrangeDenMod q.1.1 q.1.2 i)) %
            q.1.1, lagrangeNumMod q.1.1 q.1.2 i))
      encIn (encList (encPair encUnary (encList encUnary))) := by
    have hbody : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × List ℕ) × ℕ =>
          (if r.1.1.1 == 0 then 0
            else (r.1.2.getD r.2 0 * invMod r.1.1.1 (lagrangeDenMod r.1.1.1 r.1.1.2 r.2)) %
              r.1.1.1, lagrangeNumMod r.1.1.1 r.1.1.2 r.2))
        (encPair encIn encUnary) (encPair encUnary (encList encUnary)) := by
      have hp : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => r.1.1.1)
          (encPair encIn encUnary) encUnary := by fun_prop
      have hD : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => r.1.1.2)
          (encPair encIn encUnary) encUnary := by fun_prop
      have hv : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => r.1.2)
          (encPair encIn encUnary) (encList encUnary) := by fun_prop
      have hi : ComputableInPolyTime (fun r : ((ℕ × ℕ) × List ℕ) × ℕ => r.2)
          (encPair encIn encUnary) encUnary := by fun_prop
      exact (by fun_prop : ComputableInPolyTime
        (fun r : ((ℕ × ℕ) × List ℕ) × ℕ =>
          if r.1.1.1 == 0 then 0
          else (r.1.2.getD r.2 0 * invMod r.1.1.1 (lagrangeDenMod r.1.1.1 r.1.1.2 r.2)) %
            r.1.1.1)
        (encPair encIn encUnary) encUnary).prod (lagrangeNumMod_pt hp hD hi)
    exact mapWithInput (range.comp (by fun_prop)) hbody
  have hcoeff : ComputableInPolyTime
      (fun r : (((ℕ × ℕ) × List ℕ) × List (ℕ × List ℕ)) × ℕ =>
        r.1.2.foldl (fun acc pair =>
          if r.1.1.1.1 == 0 then 0 else (acc + pair.1 * pair.2.getD r.2 0) % r.1.1.1.1) 0)
      (encPair (encPair encIn (encList (encPair encUnary (encList encUnary)))) encUnary)
      encUnary := by
    refine foldlWithInput_of_bounded_growth
      (encA := encPair encUnary (encList encUnary))
      (encL := encList (encPair encUnary (encList encUnary)))
      (const 0) ⟨by fun_prop, by fun_prop, inferInstance, inferInstance⟩
      (growth := fun r => r.1.1.1.1 + 1)
      ⟨(polyBounded (by fun_prop : ComputableInPolyTime
          (fun r : (((ℕ × ℕ) × List ℕ) × List (ℕ × List ℕ)) × ℕ => r.1.1.1.1) _ encUnary)).add
        (.const 1), fun r acc pair _ => ?_⟩
    simp only [encUnary_apply, List.length_replicate]
    by_cases h0 : r.1.1.1.1 = 0
    · simp [h0]
    · have hne : (r.1.1.1.1 == 0) = false := beq_false_of_ne h0
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have := Nat.mod_lt (acc + pair.1 * pair.2.getD r.2 0) (Nat.pos_of_ne_zero h0); omega
  exact mapWithInput (range.comp (by fun_prop))
    (hcoeff.comp ((((id'.prod hnums).comp (fst _ _))).prod (snd _ _)))

end LagrangePolyTime

attribute [local irreducible] ComputableInPolyTime ComputableInPolySpace

/-! ### Part 2: The Honest Prover Bit Language in `PSPACE` -/

/-- State for collecting the `D + 1` evaluations of an operator body at `z = 0, 1, ..., D`. -/
private abbrev OpLoopState : Type :=
  ((ℕ × ℕ) × (ℕ × List (ℕ × ℕ))) × ((List (ArithQBF.Kind × ℕ) × ℕ) × (ℕ × List ℕ))

private abbrev encOpLoopState : OpLoopState ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair encNat encPt))
    (encPair (encPair (encList encArithToken) encNat) (encPair encUnary (encList encUnary)))

private def opLoopStep (s : OpLoopState) : OpLoopState :=
  let pPred := s.1.1.1
  let v := s.1.2.1
  let pt := s.1.2.2
  let toks := s.2.1.1
  let steps := s.2.1.2
  let z := s.2.2.1
  let vals := s.2.2.2
  let st := evalArithState ((pPred, (v, z % (pPred + 1)) :: pt), (toks, steps))
  (s.1, (s.2.1, (z + 1, vals ++ [st.value.getD 0 % (pPred + 1)])))

private theorem computableInPolySpace_opLoopStep :
    ComputableInPolySpace opLoopStep encOpLoopState encOpLoopState := by
  unfold opLoopStep
  have harg : ComputableInPolySpace
      (fun s : OpLoopState => ((s.1.1.1, (s.1.2.1, s.2.2.1 % (s.1.1.1 + 1)) :: s.1.2.2),
        (s.2.1.1, s.2.1.2)))
      encOpLoopState encArithEvalIn :=
    ComputableInPolySpace.of_polyTime (by fun_prop)
  have hst : ComputableInPolySpace
      (fun s : OpLoopState =>
        evalArithState ((s.1.1.1, (s.1.2.1, s.2.2.1 % (s.1.1.1 + 1)) :: s.1.2.2),
          (s.2.1.1, s.2.1.2)))
      encOpLoopState encAState :=
    computableInPolySpace_evalArithState.comp harg
  have hval : ComputableInPolySpace
      (fun s : OpLoopState =>
        (evalArithState ((s.1.1.1, (s.1.2.1, s.2.2.1 % (s.1.1.1 + 1)) :: s.1.2.2),
          (s.2.1.1, s.2.1.2))).value.getD 0 % (s.1.1.1 + 1))
      encOpLoopState encUnary :=
    (ComputableInPolySpace.of_polyTime (by
      have h1 : ComputableInPolyTime (fun p : AState × ℕ => p.1.value.getD 0 % (p.2 + 1))
          (encPair encAState encUnary) encUnary := by fun_prop
      exact h1)).comp (hst.prod (ComputableInPolySpace.of_polyTime
        (by fun_prop : ComputableInPolyTime (fun s : OpLoopState => s.1.1.1)
          encOpLoopState encUnary)))
  have hpost : ComputableInPolySpace
      (fun q : OpLoopState × ℕ =>
        (q.1.1, (q.1.2.1, (q.1.2.2.1 + 1, q.1.2.2.2 ++ [q.2]))))
      (encPair encOpLoopState encUnary) encOpLoopState :=
    ComputableInPolySpace.of_polyTime (by fun_prop)
  exact hpost.comp (ComputableInPolySpace.id'.prod hval)

/-- Raw input parameters decoded from a bitstring `w`: `(p, D, toks, pt, steps, idx)`. -/
private def rawParams (w : List Bool) :
    ((ℕ × ℕ) × (List (ArithQBF.Kind × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ) :=
  let (ψBits, (msg, idx)) := decRawQuery.decode w
  let nTok := (frames ψBits).length
  let D := 2 * nTok
  let B := 12 * nTok ^ 2 * (nTok + 1)
  let p := Nat.findGreatest Nat.Prime (2 * B)
  let (toks, pt) := decMsg.decode msg
  (((p, D), (toks, pt)), (2 ^ w.length, idx))

private abbrev RawParams : Type :=
  ((ℕ × ℕ) × (List (ArithQBF.Kind × ℕ) × List (ℕ × ℕ))) × (ℕ × ℕ)

private abbrev encRawParams : RawParams ↪ List Bool :=
  encPair (encPair (encPair encUnary encUnary) (encPair (encList encArithToken) encPt))
    (encPair encNat encUnary)

private theorem computableInPolyTime_rawParams :
    ComputableInPolyTime rawParams encBits encRawParams := by
  unfold rawParams
  have hq := decRawQuery.computableInPolyTime
  have hψ : ComputableInPolyTime (fun w => (decRawQuery.decode w).1) encBits encBits :=
    (ComputableInPolyTime.fst _ _).comp hq
  have hmsg : ComputableInPolyTime (fun w => (decRawQuery.decode w).2.1) encBits encBits :=
    ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)).comp hq
  have hidx : ComputableInPolyTime (fun w => (decRawQuery.decode w).2.2) encBits encUnary :=
    ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp hq
  have hnTok : ComputableInPolyTime (fun w => (frames (decRawQuery.decode w).1).length)
      encBits encUnary :=
    (ComputableInPolyTime.length_list encBits).comp (computableInPolyTime_frames.comp hψ)
  have hD : ComputableInPolyTime (fun w => 2 * (frames (decRawQuery.decode w).1).length)
      encBits encUnary := by fun_prop
  have hp : ComputableInPolyTime
      (fun w => Nat.findGreatest Nat.Prime
        (2 * (12 * (frames (decRawQuery.decode w).1).length ^ 2 *
          ((frames (decRawQuery.decode w).1).length + 1))))
      encBits encUnary :=
    ComputableInPolyTime.findGreatest (by fun_prop)
      (ComputableInPolyTime.unary_decide_prime.comp (ComputableInPolyTime.snd _ _))
  have hdecM := decMsg.computableInPolyTime.comp hmsg
  have hsteps : ComputableInPolyTime (fun w : List Bool => 2 ^ w.length) encBits encNat :=
    (ComputableInDegree.two_pow_length encBits).computableInPolyTime
  exact ((hp.prod hD).prod hdecM).prod (hsteps.prod hidx)

/-- Compute the honest prover's encoded reply word from a raw `(ψ, (msg, idx))` bitstring. -/
def honestReplyRaw (w : List Bool) : List Bool :=
  let r := rawParams w
  let p := r.1.1.1
  let D := r.1.1.2
  let toks := r.1.2.1
  let pt := r.1.2.2
  let steps := r.2.1
  let pPred := p - 1
  let head := toks.headD (.bot, 0)
  if head.1 == .and || head.1 == .or then
    let s₁ := evalArithState ((pPred, pt), (toks.tail, steps))
    let s₂ := evalArithState ((pPred, pt), (s₁.input, steps))
    encodeReply p [s₁.value.getD 0, s₂.value.getD 0]
  else if head.1 == .ex || head.1 == .all || head.1 == .lin then
    let init : OpLoopState := (((pPred, D), (head.2, pt)), ((toks.tail, steps), (0, [])))
    let fin := opLoopStep^[D + 1] init
    encodeReply p (lagrangeMod p D fin.2.2.2)
  else []

/-- Single-bit query predicate of the honest `TQBF` prover. -/
def honestBitRaw (w : List Bool) : Bool :=
  (honestReplyRaw w).getD (decRawQuery.decode w).2.2 false

/-- The bit-level language of the honest `TQBF` prover (`honestBitLang ∈ PSPACE encBits`). -/
def honestBitLang : Set (List Bool) :=
  {w : List Bool | honestBitRaw w = true}

/-- Membership in `honestBitLang` is equivalent to `honestBitRaw w = true`. -/
theorem mem_honestBitLang_iff (w : List Bool) :
    w ∈ honestBitLang ↔ honestBitRaw w = true :=
  Iff.rfl

/-- Evaluating `honestBitRaw` on a raw encoded query `(ψ, (msg, idx))` returns the `idx`-th bit of
`honestReplyRaw`. -/
theorem honestBitRaw_enc (ψ : QBF ℕ) (msg : List Bool) (idx : ℕ) :
    let w := encPair encQBF (encPair encBits encUnary) (ψ, (msg, idx))
    honestBitRaw w = (honestReplyRaw w).getD idx false := by
  intro w
  unfold honestBitRaw
  have hw : w = encPair encBits (encPair encBits encUnary) (encQBF ψ, (msg, idx)) := rfl
  rw [hw, decRawQuery.decode_enc]

private theorem opLoopStep_iterate_inv (pPred D v : ℕ) (pt : List (ℕ × ℕ))
    (toks : List (ArithQBF.Kind × ℕ)) (steps k : ℕ) :
    let init : OpLoopState := (((pPred, D), (v, pt)), ((toks, steps), (0, [])))
    let st := opLoopStep^[k] init
    st.1 = ((pPred, D), (v, pt)) ∧
    st.2.1 = (toks, steps) ∧
    st.2.2.1 = k ∧
    st.2.2.2.length = k ∧
    (∀ a ∈ st.2.2.2, a < pPred + 1) := by
  induction k with
  | zero => exact ⟨rfl, rfl, rfl, rfl, fun _ h => by simp at h⟩
  | succ k ih =>
    rcases ih with ⟨h1, h2, h3, h4, h5⟩
    dsimp only
    rw [Function.iterate_succ_apply']
    dsimp only [opLoopStep]
    rw [h1, h2, h3]
    refine ⟨rfl, rfl, rfl, by simp [h4], fun a ha => ?_⟩
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with ha | rfl
    · exact h5 a ha
    · exact Nat.mod_lt _ (Nat.succ_pos _)

private theorem computableInPolySpace_honestReplyRaw :
    ComputableInPolySpace honestReplyRaw encBits encBits := by
  have hbin : ComputableInPolySpace
      (fun r : RawParams =>
        let p := r.1.1.1
        let toks := r.1.2.1
        let pt := r.1.2.2
        let steps := r.2.1
        let s₁ := evalArithState ((p - 1, pt), (toks.tail, steps))
        let s₂ := evalArithState ((p - 1, pt), (s₁.input, steps))
        encodeReply p [s₁.value.getD 0, s₂.value.getD 0])
      encRawParams encBits := by
    have hs₁ : ComputableInPolySpace
        (fun r : RawParams => evalArithState ((r.1.1.1 - 1, r.1.2.2), (r.1.2.1.tail, r.2.1)))
        encRawParams encAState :=
      computableInPolySpace_evalArithState.comp (ComputableInPolySpace.of_polyTime (by fun_prop))
    have hs₂ : ComputableInPolySpace
        (fun r : RawParams =>
          evalArithState ((r.1.1.1 - 1, r.1.2.2),
            ((evalArithState ((r.1.1.1 - 1, r.1.2.2), (r.1.2.1.tail, r.2.1))).input, r.2.1)))
        encRawParams encAState :=
      computableInPolySpace_evalArithState.comp
        ((ComputableInPolySpace.of_polyTime (by
          have h : ComputableInPolyTime
              (fun q : RawParams × AState => ((q.1.1.1.1 - 1, q.1.1.2.2), (q.2.input, q.1.2.1)))
              (encPair encRawParams encAState) encArithEvalIn := by fun_prop
          exact h)).comp (ComputableInPolySpace.id'.prod hs₁))
    have henc : ComputableInPolySpace
        (fun q : RawParams × (AState × AState) =>
          encodeReply q.1.1.1.1 [q.2.1.value.getD 0, q.2.2.value.getD 0])
        (encPair encRawParams (encPair encAState encAState)) encBits :=
      ComputableInPolySpace.of_polyTime (computableInPolyTime_encodeReply.comp
        (by fun_prop : ComputableInPolyTime
          (fun q : RawParams × (AState × AState) =>
            (q.1.1.1.1, [q.2.1.value.getD 0, q.2.2.value.getD 0]))
          (encPair encRawParams (encPair encAState encAState))
          (encPair encUnary (encList encUnary))))
    exact henc.comp (ComputableInPolySpace.id'.prod (hs₁.prod hs₂))
  have hop : ComputableInPolySpace
      (fun r : RawParams =>
        let p := r.1.1.1
        let D := r.1.1.2
        let toks := r.1.2.1
        let pt := r.1.2.2
        let steps := r.2.1
        let head := toks.headD (.bot, 0)
        let init : OpLoopState := (((p - 1, D), (head.2, pt)), ((toks.tail, steps), (0, [])))
        let fin := opLoopStep^[D + 1] init
        encodeReply p (lagrangeMod p D fin.2.2.2))
      encRawParams encBits := by
    have hfin : ComputableInPolySpace
        (fun r : RawParams =>
          opLoopStep^[r.1.1.2 + 1]
            (((r.1.1.1 - 1, r.1.1.2), ((r.1.2.1.headD (.bot, 0)).2, r.1.2.2)),
              ((r.1.2.1.tail, r.2.1), (0, []))))
        encRawParams encOpLoopState := by
      have hn : ComputableInPolyTime (fun r : RawParams => r.1.1.2 + 1) encRawParams encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by fun_prop)
      have hinit : ComputableInPolySpace
          (fun r : RawParams =>
            ((((r.1.1.1 - 1, r.1.1.2), ((r.1.2.1.headD (.bot, 0)).2, r.1.2.2)),
              ((r.1.2.1.tail, r.2.1), (0, []))) : OpLoopState))
          encRawParams encOpLoopState :=
        ComputableInPolySpace.of_polyTime (by fun_prop)
      refine ComputableInPolySpace.iterate hn hinit computableInPolySpace_opLoopStep
        (B := fun r => 64 * ((encRawParams r).length + 1) ^ 2) (by growth_poly) fun r k hk => ?_
      obtain ⟨h1, h2, h3, h4, h5⟩ := opLoopStep_iterate_inv (r.1.1.1 - 1) r.1.1.2
        (r.1.2.1.headD (.bot, 0)).2 r.1.2.2 r.1.2.1.tail r.2.1 k
      set st := opLoopStep^[k] _
      have hvals_len : (encList encUnary st.2.2.2).length ≤
          (r.1.1.2 + 1) * (2 * (r.1.1.1 + 1) + 1) := by
        calc (encList encUnary st.2.2.2).length
            ≤ st.2.2.2.length * (2 * (r.1.1.1 + 1) + 1) :=
              length_encList_le encUnary _ fun a ha => by
                simp only [encUnary_apply, List.length_replicate]
                have := h5 a ha; omega
          _ ≤ (r.1.1.2 + 1) * (2 * (r.1.1.1 + 1) + 1) :=
              Nat.mul_le_mul_right _ (by omega)
      have htail : (encList encArithToken r.1.2.1.tail).length ≤
          (encList encArithToken r.1.2.1).length :=
        length_encList_sublist encArithToken (List.tail_sublist r.1.2.1)
      have hhd : (encNat (r.1.2.1.headD (.bot, 0)).2).length ≤
          (encList encArithToken r.1.2.1).length + 1 := by
        cases htoks : r.1.2.1 with
        | nil => simp [encNat_apply]
        | cons t ts =>
          simp only [List.headD_cons, encList_cons, List.length_append, length_frame,
            encArithToken, length_encPair]
          omega
      have hlen_r : (encRawParams r).length =
          2 * (2 * (2 * r.1.1.1 + 1 + r.1.1.2) + 1 +
            (2 * (encList encArithToken r.1.2.1).length + 1 + (encPt r.1.2.2).length)) + 1 +
          (2 * (encNat r.2.1).length + 1 + r.2.2) := by
        simp only [encRawParams, length_encPair, encUnary_apply, List.length_replicate]
      have hst_len : (encOpLoopState st).length =
          2 * (2 * (2 * (r.1.1.1 - 1) + 1 + r.1.1.2) + 1 +
            (2 * (encNat (r.1.2.1.headD (.bot, 0)).2).length + 1 + (encPt r.1.2.2).length)) + 1 +
          (2 * (2 * (encList encArithToken r.1.2.1.tail).length + 1 + (encNat r.2.1).length) + 1 +
            (2 * k + 1 + (encList encUnary st.2.2.2).length)) := by
        simp only [encOpLoopState, length_encPair, h1, h2, h3, encUnary_apply,
          List.length_replicate]
      rw [hst_len]
      have hsub : r.1.1.1 - 1 ≤ r.1.1.1 := Nat.sub_le _ 1
      nlinarith
    have hpost : ComputableInPolySpace
        (fun q : RawParams × OpLoopState =>
          encodeReply q.1.1.1.1 (lagrangeMod q.1.1.1.1 q.1.1.1.2 q.2.2.2.2))
        (encPair encRawParams encOpLoopState) encBits :=
      ComputableInPolySpace.of_polyTime
        (computableInPolyTime_encodeReply.comp
          ((by fun_prop : ComputableInPolyTime (fun q : RawParams × OpLoopState => q.1.1.1.1)
            (encPair encRawParams encOpLoopState) encUnary).prod
          (computableInPolyTime_lagrangeMod.comp
            (by fun_prop : ComputableInPolyTime
              (fun q : RawParams × OpLoopState => ((q.1.1.1.1, q.1.1.1.2), q.2.2.2.2))
              (encPair encRawParams encOpLoopState)
              (encPair (encPair encUnary encUnary) (encList encUnary))))))
    exact hpost.comp (ComputableInPolySpace.id'.prod hfin)
  have hcond1 : ComputableInPolySpace
      (fun r : RawParams =>
        (r.1.2.1.headD (.bot, 0)).1 == .and || (r.1.2.1.headD (.bot, 0)).1 == .or)
      encRawParams encBool :=
    ComputableInPolySpace.of_polyTime (by
      have hk : ComputableInPolyTime (fun k : ArithQBF.Kind => k == .and || k == .or)
          (encFinEnum ArithQBF.Kind) encBool := ComputableInPolyTime.of_finite _
      exact hk.comp (by fun_prop))
  have hcond2 : ComputableInPolySpace
      (fun r : RawParams =>
        (r.1.2.1.headD (.bot, 0)).1 == .ex || (r.1.2.1.headD (.bot, 0)).1 == .all ||
          (r.1.2.1.headD (.bot, 0)).1 == .lin)
      encRawParams encBool :=
    ComputableInPolySpace.of_polyTime (by
      have hk : ComputableInPolyTime
          (fun k : ArithQBF.Kind => k == .ex || k == .all || k == .lin)
          (encFinEnum ArithQBF.Kind) encBool := ComputableInPolyTime.of_finite _
      exact hk.comp (by fun_prop))
  have hall := ComputableInPolySpace.ite hcond1 hbin
    (ComputableInPolySpace.ite hcond2 hop
      (ComputableInPolySpace.of_polyTime (ComputableInPolyTime.const [])))
  exact hall.comp (ComputableInPolySpace.of_polyTime computableInPolyTime_rawParams)

/-- **`honestBitLang ∈ PSPACE encBits`**: every bit of the honest prover's reply in the `TQBF`
interactive proof is computable in deterministic polynomial space. -/
theorem honestBitLang_mem_PSPACE : honestBitLang ∈ PSPACE encBits := by
  refine mem_PSPACE.2 ⟨honestBitRaw, ?_, fun _ => Iff.rfl⟩
  unfold honestBitRaw
  have hget : ComputableInPolySpace (fun q : List Bool × ℕ => q.1.getD q.2 false)
      (encPair encBits encUnary) encBool :=
    ComputableInPolySpace.of_polyTime (ComputableInPolyTime.listGetD false)
  have hidx : ComputableInPolySpace (fun w : List Bool => (decRawQuery.decode w).2.2)
      encBits encUnary :=
    ComputableInPolySpace.of_polyTime
      (((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)).comp
        decRawQuery.computableInPolyTime)
  exact hget.comp (computableInPolySpace_honestReplyRaw.prod hidx)

/-! ### Part 3: Exact Agreement with the Honest `TQBF` Prover -/

private theorem length_encArithToken_ge_three (t : ArithQBF.Kind × ℕ) :
    3 ≤ (frame (encArithToken t)).length := by
  rw [length_frame, encArithToken, length_encPair]
  omega

private theorem two_mul_length_le_encList_arith (l : List (ArithQBF.Kind × ℕ)) :
    2 * l.length ≤ (encList encArithToken l).length := by
  induction l with
  | nil => simp
  | cons t ts ih =>
    rw [encList_cons, List.length_append, List.length_cons]
    have h3 := length_encArithToken_ge_three t
    omega

private theorem aAssign_canonPt {p : ℕ} [NeZero p] {xs : List ℕ} (r : ℕ → ZMod p)
    {v : ℕ} (hv : v ∈ xs) : aAssign p (canonPt xs r) [] v = r v := by
  rw [aAssign_nil_eq, lookupPt_canonPt r hv, ZMod.natCast_mod, ZMod.natCast_zmod_val]

private theorem aAssign_cons_canonPt {p : ℕ} [NeZero p] {xs : List ℕ} (r : ℕ → ZMod p)
    (v z : ℕ) {w : ℕ} (hw : w ∈ xs) :
    aAssign p ((v, z % p) :: canonPt xs r) [] w = Function.update r v (z : ZMod p) w := by
  rw [aAssign_nil_eq]
  by_cases hvw : w = v
  · subst hvw
    simp [lookupPt, ZMod.natCast_mod]
  · have hne : (v == w) = false := beq_false_of_ne (Ne.symm hvw)
    have hlu : lookupPt ((v, z % p) :: canonPt xs r) w = lookupPt (canonPt xs r) w := by
      simp [lookupPt, hne]
    rw [hlu, Function.update_of_ne hvw, lookupPt_canonPt r hw, ZMod.natCast_mod,
      ZMod.natCast_zmod_val]

private theorem arith_eval_val_congr (e : ArithQBF ℕ) {a b : ℕ} [NeZero a] (h : a = b)
    (f : ℕ → ZMod a) (g : ℕ → ZMod b) (hfg : ∀ u ∈ e.vars, (f u).val = (g u).val) :
    (e.eval f).val = (e.eval g).val := by
  subst h
  exact congrArg ZMod.val (ArithQBF.eval_congr e fun u hu => ZMod.val_injective _ (hfg u hu))

private theorem zmod_cast_val_congr {a b : ℕ} (h : a = b) (x : ℕ) :
    ((x : ZMod a)).val = ((x : ZMod b)).val := by
  subst h; rfl

private def connKind : ArithQBF.Connective → ArithQBF.Kind
  | .and => .and
  | .or => .or

private def operKind : ArithQBF.Operator → ArithQBF.Kind
  | .ex => .ex
  | .all => .all
  | .lin => .lin

private theorem length_flatMap_const {α β : Type*} (f : α → List β) (k : ℕ) (l : List α)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a as ih =>
    rw [List.flatMap_cons, List.length_append, hf a (List.mem_cons_self),
      ih fun x hx => hf x (List.mem_cons_of_mem _ hx), List.length_cons, Nat.add_mul,
      Nat.one_mul, Nat.add_comm]

/-- On every query `q` about a subformula `e` whose variables lie in `(loopInput ψ).xs` and whose
round degree is at most `(loopInput ψ).degree`, `honestReplyRaw` returns the exact honest prover
reply word `encodeReply p ((honestReplyAt D e r).map ZMod.val)`. -/
theorem honestReplyRaw_eq_encodeReply (ψ : QBF ℕ) (q : QueryAt (ZMod (loopInput ψ).modulus))
    (hvars : ∀ w ∈ q.formula.vars, w ∈ (loopInput ψ).xs)
    (hdeg : q.formula.maxRoundDegree ≤ (loopInput ψ).degree) (idx : ℕ) :
    let w := encPair encQBF (encPair encBits encUnary) (ψ, (queryMessage (loopInput ψ) q, idx))
    honestReplyRaw w =
      encodeReply (loopInput ψ).modulus
        ((honestReplyAt (loopInput ψ).degree q.formula q.point).map ZMod.val) := by
  intro w
  have hp_eq : (loopInput ψ).modulus = QBFProtocol.modulus ψ :=
    Nat.sub_add_cancel (prime_modulus ψ).1.one_lt.le
  have : Fact (loopInput ψ).modulus.Prime := ⟨hp_eq ▸ (prime_modulus ψ).1⟩
  have hmod_ge : 1 ≤ (loopInput ψ).modulus := (Fact.out (p := (loopInput ψ).modulus.Prime)).pos
  have hraw : rawParams w =
      ((((loopInput ψ).modulus, (loopInput ψ).degree),
        (q.formula.tokens ++ q.rest, canonPt (loopInput ψ).xs q.point)),
        (2 ^ w.length, idx)) := by
    unfold rawParams
    have hw_eq : w = encPair encBits (encPair encBits encUnary)
        (encQBF ψ, (queryMessage (loopInput ψ) q, idx)) := rfl
    rw [hw_eq, decRawQuery.decode_enc]
    simp only [queryMessage, decMsg.decode_enc]
    have hfr : (frames (encQBF ψ)).length = ψ.tokens.length := by
      rw [encQBF_apply, frames_encList, List.length_map]
    rw [hfr]
    refine Prod.ext (Prod.ext (Prod.ext ?_ rfl) rfl) rfl
    exact hp_eq.symm
  have hsteps_ge : 4 ^ (q.formula.tokens.length) ≤ 2 ^ w.length := by
    have hlen1 : 2 * q.formula.tokens.length ≤
        (encList encArithToken (q.formula.tokens ++ q.rest)).length := by
      have h1 := two_mul_length_le_encList_arith (q.formula.tokens ++ q.rest)
      rw [List.length_append] at h1; omega
    have hlen2 : (encList encArithToken (q.formula.tokens ++ q.rest)).length ≤ w.length := by
      simp only [w, queryMessage, length_encPair, encBits_apply]
      omega
    calc 4 ^ q.formula.tokens.length = (2 ^ 2) ^ q.formula.tokens.length := rfl
      _ = 2 ^ (2 * q.formula.tokens.length) := (pow_mul 2 2 _).symm
      _ ≤ 2 ^ w.length := Nat.pow_le_pow_right (by norm_num) (hlen1.trans hlen2)
  unfold honestReplyRaw
  rw [hraw]
  dsimp only
  have hpred : (loopInput ψ).modulus - 1 + 1 = (loopInput ψ).modulus := Nat.sub_add_cancel hmod_ge
  rcases q with ⟨e, rest, r⟩
  dsimp only at hvars hdeg hsteps_ge ⊢
  cases e with
  | var v | top | bot | not e =>
    simp [ArithQBF.tokens, honestReplyAt, encodeReply]
  | bin o e₁ e₂ =>
    have hhead : ((ArithQBF.bin o e₁ e₂).tokens ++ rest).headD (.bot, 0) = (connKind o, 0) := by
      cases o <;> rfl
    have htail : ((ArithQBF.bin o e₁ e₂).tokens ++ rest).tail =
        e₁.tokens ++ (e₂.tokens ++ rest) := by
      cases o <;> simp [ArithQBF.tokens, List.append_assoc]
    have hcond : (connKind o == .and || connKind o == .or) = true := by
      cases o <;> rfl
    simp only [hhead, hcond, ↓reduceIte, htail]
    have he₁_steps : arithCallSteps e₁ ≤ 2 ^ w.length := by
      have h1 := arithCallSteps_lt e₁
      have h2 : e₁.tokens.length ≤ (ArithQBF.bin o e₁ e₂).tokens.length := by
        cases o <;> simp [ArithQBF.tokens] <;> omega
      exact h1.le.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans hsteps_ge)
    have he₂_steps : arithCallSteps e₂ ≤ 2 ^ w.length := by
      have h1 := arithCallSteps_lt e₂
      have h2 : e₂.tokens.length ≤ (ArithQBF.bin o e₁ e₂).tokens.length := by
        cases o <;> simp [ArithQBF.tokens] <;> omega
      exact h1.le.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans hsteps_ge)
    obtain ⟨T₁, hT₁, hs₁⟩ := exists_iterate_aStep_call ((loopInput ψ).modulus - 1)
      (canonPt (loopInput ψ).xs r) e₁ (e₂.tokens ++ rest) []
    obtain ⟨T₂, hT₂, hs₂⟩ := exists_iterate_aStep_call ((loopInput ψ).modulus - 1)
      (canonPt (loopInput ψ).xs r) e₂ rest []
    have hrun₁ : evalArithState (((loopInput ψ).modulus - 1, canonPt (loopInput ψ).xs r),
        (e₁.tokens ++ (e₂.tokens ++ rest), 2 ^ w.length)) =
        ⟨(loopInput ψ).modulus - 1, canonPt (loopInput ψ).xs r, e₂.tokens ++ rest, [],
          some (e₁.eval (aAssign ((loopInput ψ).modulus - 1 + 1)
            (canonPt (loopInput ψ).xs r) [])).val⟩ := by
      rw [evalArithState_eq, show 2 ^ w.length = (2 ^ w.length - T₁) + T₁ by omega,
        Function.iterate_add_apply, hs₁, iterate_aStep_done]
    have hrun₂ : evalArithState (((loopInput ψ).modulus - 1, canonPt (loopInput ψ).xs r),
        (e₂.tokens ++ rest, 2 ^ w.length)) =
        ⟨(loopInput ψ).modulus - 1, canonPt (loopInput ψ).xs r, rest, [],
          some (e₂.eval (aAssign ((loopInput ψ).modulus - 1 + 1)
            (canonPt (loopInput ψ).xs r) [])).val⟩ := by
      rw [evalArithState_eq, show 2 ^ w.length = (2 ^ w.length - T₂) + T₂ by omega,
        Function.iterate_add_apply, hs₂, iterate_aStep_done]
    rw [hrun₁, hrun₂]
    dsimp only [Option.getD_some, honestReplyAt, List.map_cons, List.map_nil]
    congr 1
    have hcong₁ : (e₁.eval (aAssign ((loopInput ψ).modulus - 1 + 1)
        (canonPt (loopInput ψ).xs r) [])).val = (e₁.eval r).val := by
      refine arith_eval_val_congr e₁ hpred _ _ fun u hu => ?_
      have hu_xs : u ∈ (loopInput ψ).xs := hvars u (List.mem_append_left _ hu)
      rw [aAssign_nil_eq, hpred, zmod_cast_val_congr hpred, ← aAssign_nil_eq,
        aAssign_canonPt (p := (loopInput ψ).modulus) r hu_xs]
    have hcong₂ : (e₂.eval (aAssign ((loopInput ψ).modulus - 1 + 1)
        (canonPt (loopInput ψ).xs r) [])).val = (e₂.eval r).val := by
      refine arith_eval_val_congr e₂ hpred _ _ fun u hu => ?_
      have hu_xs : u ∈ (loopInput ψ).xs := hvars u (List.mem_append_right _ hu)
      rw [aAssign_nil_eq, hpred, zmod_cast_val_congr hpred, ← aAssign_nil_eq,
        aAssign_canonPt (p := (loopInput ψ).modulus) r hu_xs]
    rw [hcong₁, hcong₂]
    rfl
  | op o v e =>
    have hhead : ((ArithQBF.op o v e).tokens ++ rest).headD (.bot, 0) = (operKind o, v) := by
      cases o <;> rfl
    have htail : ((ArithQBF.op o v e).tokens ++ rest).tail = e.tokens ++ rest := by
      cases o <;> rfl
    have hcond1 : (operKind o == .and || operKind o == .or) = false := by cases o <;> rfl
    have hcond2 : (operKind o == .ex || operKind o == .all || operKind o == .lin) = true := by
      cases o <;> rfl
    simp only [hhead, hcond1, hcond2, htail, Bool.false_eq_true, ↓reduceIte]
    have he_steps : arithCallSteps e ≤ 2 ^ w.length := by
      have h1 := arithCallSteps_lt e
      have h2 : e.tokens.length ≤ (ArithQBF.op o v e).tokens.length := by
        cases o <;> simp [ArithQBF.tokens]
      exact h1.le.trans ((Nat.pow_le_pow_right (by norm_num) h2).trans hsteps_ge)
    have hvals_ok : ∀ k,
        let init : OpLoopState :=
          ((((loopInput ψ).modulus - 1, (loopInput ψ).degree), (v, canonPt (loopInput ψ).xs r)),
            ((e.tokens ++ rest, 2 ^ w.length), (0, [])))
        (opLoopStep^[k] init).2.2.2 = (List.range k).map fun (z : ℕ) =>
          (e.eval (Function.update r v (z : ZMod (loopInput ψ).modulus))).val := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        obtain ⟨h1, h2, h3, -, -⟩ := opLoopStep_iterate_inv ((loopInput ψ).modulus - 1)
          (loopInput ψ).degree v (canonPt (loopInput ψ).xs r) (e.tokens ++ rest) (2 ^ w.length) k
        dsimp only at ih ⊢
        rw [Function.iterate_succ_apply']
        dsimp only [opLoopStep]
        rw [h1, h2, h3, ih, List.range_succ, List.map_append, List.map_singleton]
        congr 2
        obtain ⟨T, hT, hrun⟩ := exists_iterate_aStep_call ((loopInput ψ).modulus - 1)
          ((v, k % ((loopInput ψ).modulus - 1 + 1)) :: canonPt (loopInput ψ).xs r) e rest []
        have hev : evalArithState (((loopInput ψ).modulus - 1,
            (v, k % ((loopInput ψ).modulus - 1 + 1)) :: canonPt (loopInput ψ).xs r),
            (e.tokens ++ rest, 2 ^ w.length)) =
            ⟨(loopInput ψ).modulus - 1,
              (v, k % ((loopInput ψ).modulus - 1 + 1)) :: canonPt (loopInput ψ).xs r,
              rest, [], some (e.eval (aAssign ((loopInput ψ).modulus - 1 + 1)
                ((v, k % ((loopInput ψ).modulus - 1 + 1)) ::
                  canonPt (loopInput ψ).xs r) [])).val⟩ := by
          rw [evalArithState_eq, show 2 ^ w.length = (2 ^ w.length - T) + T by omega,
            Function.iterate_add_apply, hrun, iterate_aStep_done]
        rw [hev, Option.getD_some, Nat.mod_eq_of_lt (ZMod.val_lt _)]
        refine arith_eval_val_congr e hpred _ _ fun u hu => ?_
        have hu_xs : u ∈ (loopInput ψ).xs := hvars u (List.mem_cons_of_mem _ hu)
        rw [aAssign_nil_eq, hpred, zmod_cast_val_congr hpred, ← aAssign_nil_eq,
          aAssign_cons_canonPt (p := (loopInput ψ).modulus) r v k hu_xs]
    rw [hvals_ok ((loopInput ψ).degree + 1)]
    have hDp : (loopInput ψ).degree + 1 ≤ (loopInput ψ).modulus := by
      have hlt := lt_modulus ψ
      have hlen_pos : 1 ≤ ψ.tokens.length := List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)
      rw [hp_eq]
      dsimp only [loopInput, degreeBound, primeBound] at hlt ⊢
      nlinarith
    have hdeg_r : (e.restrict r v).natDegree ≤ (loopInput ψ).degree :=
      (e.natDegree_restrict_le r v).trans (le_trans (le_max_left _ _) hdeg)
    congr 1
    refine lagrangeMod_eq_coeffsBelow hDp (e.restrict r v) hdeg_r _ fun z hz => ?_
    rw [List.getD_eq_getElem _ _ (by simp [hz]), List.getElem_map, List.getElem_range,
      ArithQBF.eval_restrict]

/-- The honest reply word for any valid verifier query has length at most `replyLimit`. -/
theorem length_honestReplyRaw_le (ψ : QBF ℕ) (q : QueryAt (ZMod (loopInput ψ).modulus))
    (hvars : ∀ w ∈ q.formula.vars, w ∈ (loopInput ψ).xs)
    (hdeg : q.formula.maxRoundDegree ≤ (loopInput ψ).degree) (idx : ℕ) :
    let w := encPair encQBF (encPair encBits encUnary) (ψ, (queryMessage (loopInput ψ) q, idx))
    (honestReplyRaw w).length ≤ replyLimit (loopInput ψ).modulus (loopInput ψ).degree := by
  intro w
  rw [honestReplyRaw_eq_encodeReply ψ q hvars hdeg idx]
  have hp_eq : (loopInput ψ).modulus = QBFProtocol.modulus ψ :=
    Nat.sub_add_cancel (prime_modulus ψ).1.one_lt.le
  have : NeZero (loopInput ψ).modulus := ⟨Nat.succ_ne_zero _⟩
  have hdeg_pos : 1 ≤ (loopInput ψ).degree :=
    Nat.succ_le_of_lt (Nat.mul_pos zero_lt_two (List.length_pos_of_ne_nil (QBF.tokens_ne_nil ψ)))
  have hlen : (honestReplyAt (loopInput ψ).degree q.formula q.point).length ≤
      (loopInput ψ).degree + 1 := by
    cases q.formula <;> simp only [honestReplyAt, length_coeffsBelow, List.length_cons,
      List.length_nil] <;> omega
  rw [encodeReply, replyLimit, length_flatMap_const _ (width (loopInput ψ).modulus) _ fun a ha => by
    rcases List.mem_map.1 ha with ⟨b, -, rfl⟩
    exact BitString.length_binaryWord ((ZMod.val_lt b).trans
      (Nat.lt_pow_succ_log_self (by norm_num) _))]
  exact Nat.mul_le_mul_right _ (by simpa only [List.length_map] using hlen)

end Papers.toc_v013a004
