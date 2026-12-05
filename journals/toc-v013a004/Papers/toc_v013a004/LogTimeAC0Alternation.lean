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
public import Papers.toc_v013a004.LogTimeAC0Compile
public import CslibFrontier.Computability.Complexity.Classes.PH
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.Data.BitString.List.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Alternating `SigmaP` Evaluator for Logtime-Uniform `AC0` Circuits (Section 4.2)

## Main definitions

* `Papers.«toc-v013a004».layerVer`: uniform `3 * ℓ`-block alternating verifier for layer `ℓ` of a
  logtime-uniform layered direct-connection circuit.

## Main results

* `Papers.«toc-v013a004».computableInPolyTime_layerVer`: polynomial-time computability of
  `layerVer`.
* `Papers.«toc-v013a004».evalLayeredDC_iff_alternation_layerVer`: exact equivalence between
  `evalLayeredDC` and `3 * ℓ`-block alternation over `layerVer`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM

/-! ### Part 2: Alternating quantifier helpers and uniform layered-circuit `SigmaP` evaluation -/

/-- Alternating quantifiers over a constant predicate reduce to the predicate itself. -/
theorem alternation_const {q : Bool} {ns : List ℕ} {P : Prop} :
    Alternation q ns (fun _ => P) ↔ P := by
  induction ns generalizing q with
  | nil => simp
  | cons n ns ih =>
    cases q
    · simp only [alternation_false_cons, ih]
      exact ⟨fun h => h (List.replicate n false) List.length_replicate, fun hp _ _ => hp⟩
    · simp only [alternation_true_cons, ih]
      exact ⟨fun ⟨_, _, hp⟩ => hp, fun hp => ⟨List.replicate n false, List.length_replicate, hp⟩⟩

/-- Pull a constant left conjunct out of alternating quantifiers. -/
theorem alternation_and_left {q : Bool} {ns : List ℕ} {A : Prop} {P : List Bool → Prop} :
    Alternation q ns (fun w => A ∧ P w) ↔ A ∧ Alternation q ns P := by
  induction ns generalizing q P with
  | nil => simp
  | cons n ns ih =>
    cases q
    · simp only [alternation_false_cons, ih]
      exact ⟨fun h => ⟨(h (List.replicate n false) List.length_replicate).1,
          fun w hw => (h w hw).2⟩,
        fun ⟨ha, hp⟩ w hw => ⟨ha, hp w hw⟩⟩
    · simp only [alternation_true_cons, ih]
      exact ⟨fun ⟨w, hw, ha, hp⟩ => ⟨ha, w, hw, hp⟩, fun ⟨ha, w, hw, hp⟩ => ⟨w, hw, ha, hp⟩⟩

/-- Pull a constant premise out of alternating quantifiers. -/
theorem alternation_imp_left {q : Bool} {ns : List ℕ} {A : Prop} {P : List Bool → Prop} :
    Alternation q ns (fun w => A → P w) ↔ (A → Alternation q ns P) := by
  induction ns generalizing q P with
  | nil => simp
  | cons n ns ih =>
    cases q
    · simp only [alternation_false_cons, ih]
      exact ⟨fun h ha w hw => h w hw ha, fun h w hw ha => h ha w hw⟩
    · simp only [alternation_true_cons, ih]
      constructor
      · rintro ⟨w, hw, hp⟩ ha
        exact ⟨w, hw, hp ha⟩
      · intro h
        by_cases ha : A
        · obtain ⟨w, hw, hp⟩ := h ha
          exact ⟨w, hw, fun _ => hp⟩
        · exact ⟨List.replicate n false, List.length_replicate, fun h' => absurd h' ha⟩

/-- Drop an ignored leading quantifier block. -/
theorem alternation_ignore_head {q : Bool} {k : ℕ} {ns : List ℕ}
    {P : List Bool → Prop} :
    Alternation q (k :: ns) (fun w => P (w.drop k)) ↔ Alternation (!q) ns P := by
  cases q
  · simp only [alternation_false_cons, Bool.not_false]
    constructor
    · intro h
      have h0 := h (List.replicate k false) List.length_replicate
      exact (alternation_congr fun v => by simp).1 h0
    · intro h w hw
      exact (alternation_congr fun v => by simp [hw]).2 h
  · simp only [alternation_true_cons, Bool.not_true]
    constructor
    · rintro ⟨w, hw, h⟩
      exact (alternation_congr fun v => by simp [hw]).1 h
    · intro h
      refine ⟨List.replicate k false, List.length_replicate, ?_⟩
      exact (alternation_congr fun v => by simp).2 h

/-- Drop an ignored trailing quantifier block. -/
theorem alternation_ignore_last {q : Bool} {k : ℕ} {ns : List ℕ}
    {P : List Bool → Prop} :
    Alternation q (ns ++ [k]) (fun w => P (w.take ns.sum)) ↔ Alternation q ns P := by
  induction ns generalizing q P with
  | nil =>
    simp only [List.nil_append, List.sum_nil, List.take_zero]
    exact alternation_const
  | cons m ns ih =>
    cases q
    · simp only [List.cons_append, alternation_false_cons, List.sum_cons]
      refine forall_congr' fun w => imp_congr_right fun hw => ?_
      have hcongr : Alternation true (ns ++ [k]) (fun v => P ((w ++ v).take (m + ns.sum))) ↔
          Alternation true (ns ++ [k]) (fun v => P (w ++ v.take ns.sum)) :=
        alternation_congr fun v => by
          rw [List.take_append, hw, Nat.add_sub_cancel_left,
            List.take_of_length_le (by omega : w.length ≤ m + ns.sum)]
      rw [hcongr]
      exact ih (P := fun v => P (w ++ v))
    · simp only [List.cons_append, alternation_true_cons, List.sum_cons]
      refine exists_congr fun w => and_congr_right fun hw => ?_
      have hcongr : Alternation false (ns ++ [k]) (fun v => P ((w ++ v).take (m + ns.sum))) ↔
          Alternation false (ns ++ [k]) (fun v => P (w ++ v.take ns.sum)) :=
        alternation_congr fun v => by
          rw [List.take_append, hw, Nat.add_sub_cancel_left,
            List.take_of_length_le (by omega : w.length ≤ m + ns.sum)]
      rw [hcongr]
      exact ih (P := fun v => P (w ++ v))

private theorem alternation_ignore_two_heads {q : Bool} {k : ℕ} {ns : List ℕ}
    {P : List Bool → Prop} :
    Alternation q (k :: k :: ns) (fun w => P (w.drop (2 * k))) ↔ Alternation q ns P := by
  have hdrop : ∀ w : List Bool, w.drop (2 * k) = (w.drop k).drop k := fun w => by
    rw [List.drop_drop, two_mul]
  simp only [hdrop]
  rw [alternation_ignore_head (P := fun w => P (w.drop k)), alternation_ignore_head, Bool.not_not]

/-- Uniform `3 * ℓ`-block alternating verifier for evaluating layer `ℓ` of a logtime-uniform
layered direct-connection circuit on a succinct input `(x, g)` with uniform block length `L`. -/
@[expose] def layerVer (N_fn : List Bool → ℕ) (zBit : List Bool × ℕ → Bool)
    (width : ℕ → ℕ) (kind : ℕ → ℕ → ℕ → LayerGateKind) (wire : ℕ → ℕ → ℕ → ℕ → Bool) :
    ℕ → ((List Bool × ℕ) × ℕ × List Bool) → Bool
  | 0, ((x, g), _, _) =>
    match kind (N_fn x) 0 g with
    | .const b => b
    | .input => zBit (x, g)
    | _ => false
  | ℓ + 1, ((x, g), L, w) =>
    let N := N_fn x
    let W := width N
    let w₁ := w.take L
    let w₂ := (w.drop L).take L
    let rest := w.drop (2 * L)
    let h₁ := BitString.binaryValue w₁
    let h₂ := BitString.binaryValue w₂
    match kind N (ℓ + 1) g with
    | .const b => b
    | .input => zBit (x, g)
    | .or =>
      decide (h₁ < W) && wire N (ℓ + 1) g h₁ &&
        layerVer N_fn zBit width kind wire ℓ ((x, h₁), L, rest.take (3 * ℓ * L))
    | .and =>
      !(decide (h₂ < W) && wire N (ℓ + 1) g h₂) ||
        layerVer N_fn zBit width kind wire ℓ ((x, h₂), L, rest.take (3 * ℓ * L))
    | .not =>
      !(decide (h₂ < W) && wire N (ℓ + 1) g h₂) ||
        !(layerVer N_fn zBit width kind wire ℓ ((x, h₂), L, rest.drop L))

/-- `layerVer` is computable in deterministic polynomial time. -/
theorem computableInPolyTime_layerVer
    {N_fn : List Bool → ℕ} {zBit : List Bool × ℕ → Bool}
    {width : ℕ → ℕ} {kind : ℕ → ℕ → ℕ → LayerGateKind} {wire : ℕ → ℕ → ℕ → ℕ → Bool}
    (hN : ComputableInPolyTime N_fn encBits encNat)
    (hzBit : ComputableInPolyTime zBit (encPair encBits encNat) encBool)
    (hW : ComputableInPolyTime width encNat encNat)
    (hkind : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => kind p.1.1 p.1.2 p.2)
      (encPair (encPair encNat encNat) encNat) encLayerGateKind)
    (hwire : ComputableInPolyTime (fun p : ((ℕ × ℕ) × ℕ) × ℕ => wire p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair encNat encNat) encNat) encNat) encBool)
    (ℓ : ℕ) :
    ComputableInPolyTime (layerVer N_fn zBit width kind wire ℓ)
      (encPair (encPair encBits encNat) (encPair encUnary encBits)) encBool := by
  let : Finite LayerGateKind := finite_layerGateKind
  let encIn := encPair (encPair encBits encNat) (encPair encUnary encBits)
  have hxg : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.1)
      encIn (encPair encBits encNat) := ComputableInPolyTime.fst _ _
  have hx : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.1.1)
      encIn encBits := (ComputableInPolyTime.fst encBits encNat).comp hxg
  have hg : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.1.2)
      encIn encNat := (ComputableInPolyTime.snd encBits encNat).comp hxg
  have hLw : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.2)
      encIn (encPair encUnary encBits) := ComputableInPolyTime.snd _ _
  have hL : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.2.1)
      encIn encUnary := (ComputableInPolyTime.fst encUnary encBits).comp hLw
  have hw : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.2.2)
      encIn encBits := (ComputableInPolyTime.snd encUnary encBits).comp hLw
  have hNx : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => N_fn p.1.1)
      encIn encNat := hN.comp hx
  have hWx : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => width (N_fn p.1.1))
      encIn encNat := hW.comp hNx
  have hz : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => zBit p.1)
      encIn encBool := hzBit.comp hxg
  induction ℓ with
  | zero =>
    have htag : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => kind (N_fn p.1.1) 0 p.1.2)
        encIn encLayerGateKind := hkind.comp ((hNx.prod (.const 0)).prod hg)
    let branch0 : LayerGateKind → ((List Bool × ℕ) × ℕ × List Bool) → Bool := fun k p =>
      match k with
      | .const b => b
      | .input => zBit p.1
      | _ => false
    have hfc : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => branch0 (kind (N_fn p.1.1) 0 p.1.2) p)
        encIn encBool :=
      ComputableInPolyTime.finite_cases (branch := branch0) htag fun k => by
        cases k with
        | const b => exact .const b
        | input => exact hz
        | _ => exact .const false
    convert hfc using 1
    funext p; simp [layerVer, branch0]; rfl
  | succ ℓ ih =>
    have htag : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => kind (N_fn p.1.1) (ℓ + 1) p.1.2)
        encIn encLayerGateKind := hkind.comp ((hNx.prod (.const (ℓ + 1))).prod hg)
    have hw1 : ComputableInPolyTime (fun p : (List Bool × ℕ) × ℕ × List Bool => p.2.2.take p.2.1)
        encIn encBits := ComputableInPolyTime.bitsTakeWithInput hw hL
    have hw2 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => (p.2.2.drop p.2.1).take p.2.1)
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput (ComputableInPolyTime.bitsDropWithInput hw hL) hL
    have hrest : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => p.2.2.drop (2 * p.2.1)) encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hw ((ComputableInPolyTime.const 2).unary_mul' hL)
    have hrestT : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => (p.2.2.drop (2 * p.2.1)).take (3 * ℓ * p.2.1))
        encIn encBits :=
      ComputableInPolyTime.bitsTakeWithInput hrest
        ((ComputableInPolyTime.const (3 * ℓ)).unary_mul' hL)
    have hrestF : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => (p.2.2.drop (2 * p.2.1)).drop p.2.1)
        encIn encBits :=
      ComputableInPolyTime.bitsDropWithInput hrest hL
    have hh1 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => BitString.binaryValue (p.2.2.take p.2.1))
        encIn encNat := ComputableInPolyTime.bitsBinaryValue.comp hw1
    have hh2 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool =>
          BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1))
        encIn encNat := ComputableInPolyTime.bitsBinaryValue.comp hw2
    have hcond1 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool =>
          decide (BitString.binaryValue (p.2.2.take p.2.1) < width (N_fn p.1.1)) &&
            wire (N_fn p.1.1) (ℓ + 1) p.1.2 (BitString.binaryValue (p.2.2.take p.2.1)))
        encIn encBool :=
      (ComputableInPolyTime.binary_lt' hh1 hWx).bool_and'
        (hwire.comp (((hNx.prod (.const (ℓ + 1))).prod hg).prod hh1))
    have hcond2 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool =>
          decide (BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1) < width (N_fn p.1.1)) &&
            wire (N_fn p.1.1) (ℓ + 1) p.1.2
              (BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1)))
        encIn encBool :=
      (ComputableInPolyTime.binary_lt' hh2 hWx).bool_and'
        (hwire.comp (((hNx.prod (.const (ℓ + 1))).prod hg).prod hh2))
    have hrec1 : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool =>
          layerVer N_fn zBit width kind wire ℓ
            ((p.1.1, BitString.binaryValue (p.2.2.take p.2.1)), p.2.1,
              (p.2.2.drop (2 * p.2.1)).take (3 * ℓ * p.2.1)))
        encIn encBool := ih.comp ((hx.prod hh1).prod (hL.prod hrestT))
    have hrec2T : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool =>
          layerVer N_fn zBit width kind wire ℓ
            ((p.1.1, BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1)), p.2.1,
              (p.2.2.drop (2 * p.2.1)).take (3 * ℓ * p.2.1)))
        encIn encBool := ih.comp ((hx.prod hh2).prod (hL.prod hrestT))
    have hrec2F : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool =>
          layerVer N_fn zBit width kind wire ℓ
            ((p.1.1, BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1)), p.2.1,
              (p.2.2.drop (2 * p.2.1)).drop p.2.1))
        encIn encBool := ih.comp ((hx.prod hh2).prod (hL.prod hrestF))
    let branchS : LayerGateKind → ((List Bool × ℕ) × ℕ × List Bool) → Bool := fun k p =>
      match k with
      | .const b => b
      | .input => zBit p.1
      | .or =>
        (decide (BitString.binaryValue (p.2.2.take p.2.1) < width (N_fn p.1.1)) &&
          wire (N_fn p.1.1) (ℓ + 1) p.1.2 (BitString.binaryValue (p.2.2.take p.2.1))) &&
        layerVer N_fn zBit width kind wire ℓ
          ((p.1.1, BitString.binaryValue (p.2.2.take p.2.1)), p.2.1,
            (p.2.2.drop (2 * p.2.1)).take (3 * ℓ * p.2.1))
      | .and =>
        !(decide (BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1) < width (N_fn p.1.1)) &&
          wire (N_fn p.1.1) (ℓ + 1) p.1.2
            (BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1))) ||
        layerVer N_fn zBit width kind wire ℓ
          ((p.1.1, BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1)), p.2.1,
            (p.2.2.drop (2 * p.2.1)).take (3 * ℓ * p.2.1))
      | .not =>
        !(decide (BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1) < width (N_fn p.1.1)) &&
          wire (N_fn p.1.1) (ℓ + 1) p.1.2
            (BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1))) ||
        !(layerVer N_fn zBit width kind wire ℓ
          ((p.1.1, BitString.binaryValue ((p.2.2.drop p.2.1).take p.2.1)), p.2.1,
            (p.2.2.drop (2 * p.2.1)).drop p.2.1))
    have hfc : ComputableInPolyTime
        (fun p : (List Bool × ℕ) × ℕ × List Bool => branchS (kind (N_fn p.1.1) (ℓ + 1) p.1.2) p)
        encIn encBool :=
      ComputableInPolyTime.finite_cases (branch := branchS) htag fun k => by
        cases k with
        | const b => exact .const b
        | input => exact hz
        | or => exact hcond1.bool_and' hrec1
        | and => exact (ComputableInPolyTime.bool_not.comp hcond2).bool_or' hrec2T
        | not =>
          exact (ComputableInPolyTime.bool_not.comp hcond2).bool_or'
            (ComputableInPolyTime.bool_not.comp hrec2F)
    convert hfc using 1
    funext p; simp [layerVer, branchS]

/-- Exact equivalence between `evalLayeredDC` and `3 * ℓ`-block alternation of `layerVer`. -/
theorem evalLayeredDC_iff_alternation_layerVer
    {N_fn : List Bool → ℕ} {z_fn : List Bool → List Bool} {zBit : List Bool × ℕ → Bool}
    {width : ℕ → ℕ} {kind : ℕ → ℕ → ℕ → LayerGateKind} {wire : ℕ → ℕ → ℕ → ℕ → Bool}
    (hzBit : ∀ x g, zBit (x, g) = (z_fn x).getD g false)
    (x : List Bool) (L : ℕ) (hWL : width (N_fn x) ≤ 2 ^ L) :
    ∀ ℓ g,
      evalLayeredDC (kind (N_fn x)) (wire (N_fn x)) (width (N_fn x)) (z_fn x) ℓ g = true ↔
        Alternation true (List.replicate (3 * ℓ) L)
          fun w => layerVer N_fn zBit width kind wire ℓ ((x, g), L, w) = true := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro g
    simp only [Nat.mul_zero, List.replicate_zero, alternation_nil, evalLayeredDC_zero, layerVer,
      hzBit]
    rfl
  | succ ℓ ih =>
    intro g
    have hrep : List.replicate (3 * (ℓ + 1)) L =
        L :: L :: (List.replicate (3 * ℓ) L ++ [L]) := by
      rw [show 3 * (ℓ + 1) = 1 + 1 + (3 * ℓ + 1) by omega]
      simp [List.replicate_add]
    have hsum : (List.replicate (3 * ℓ) L).sum = 3 * ℓ * L := by
      simp [List.sum_replicate]
    rw [hrep]
    simp only [evalLayeredDC_succ, layerVer]
    cases hk : kind (N_fn x) (ℓ + 1) g with
    | const b => exact (alternation_const).symm
    | input => rw [hzBit]; exact (alternation_const).symm
    | or =>
      rw [alternation_true_cons]
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, alternation_false_cons]
      constructor
      · rintro ⟨h, hW, hwh, hev⟩
        have hlt2L : h < 2 ^ L := lt_of_lt_of_le hW hWL
        refine ⟨BitString.binaryWord L h, BitString.length_binaryWord hlt2L, fun w₂ hw₂ => ?_⟩
        have hcongr : Alternation true (List.replicate (3 * ℓ) L ++ [L])
            (fun v =>
              let w := BitString.binaryWord L h ++ (w₂ ++ v)
              (decide (BitString.binaryValue (w.take L) < width (N_fn x)) = true ∧
                wire (N_fn x) (ℓ + 1) g (BitString.binaryValue (w.take L)) = true) ∧
              layerVer N_fn zBit width kind wire ℓ
                ((x, BitString.binaryValue (w.take L)), L,
                  (w.drop (2 * L)).take (3 * ℓ * L)) = true) ↔
            Alternation true (List.replicate (3 * ℓ) L ++ [L])
              (fun v =>
                layerVer N_fn zBit width kind wire ℓ
                  ((x, h), L, v.take (List.replicate (3 * ℓ) L).sum) = true) := by
          refine alternation_congr fun v => ?_
          have ht1 : (BitString.binaryWord L h ++ (w₂ ++ v)).take L = BitString.binaryWord L h := by
            rw [List.take_left' (BitString.length_binaryWord hlt2L)]
          have hd2 : (BitString.binaryWord L h ++ (w₂ ++ v)).drop (2 * L) = v := by
            rw [two_mul, ← List.drop_drop, List.drop_left' (BitString.length_binaryWord hlt2L),
              List.drop_left' hw₂]
          simp only [ht1, hd2, BitString.binaryValue_binaryWord, hsum, decide_eq_true_eq,
            hW, hwh, and_self, true_and]
        rw [hcongr, alternation_ignore_last (P := fun v =>
          layerVer N_fn zBit width kind wire ℓ ((x, h), L, v) = true)]
        exact (ih h).1 hev
      · rintro ⟨w₁, hw₁, hall⟩
        have h0 := hall (List.replicate L false) List.length_replicate
        set h := BitString.binaryValue w₁
        have hcongr : Alternation true (List.replicate (3 * ℓ) L ++ [L])
            (fun v =>
              let w := w₁ ++ (List.replicate L false ++ v)
              (decide (BitString.binaryValue (w.take L) < width (N_fn x)) = true ∧
                wire (N_fn x) (ℓ + 1) g (BitString.binaryValue (w.take L)) = true) ∧
              layerVer N_fn zBit width kind wire ℓ
                ((x, BitString.binaryValue (w.take L)), L,
                  (w.drop (2 * L)).take (3 * ℓ * L)) = true) ↔
            Alternation true (List.replicate (3 * ℓ) L ++ [L])
              (fun v => (h < width (N_fn x) ∧ wire (N_fn x) (ℓ + 1) g h = true) ∧
                layerVer N_fn zBit width kind wire ℓ
                  ((x, h), L, v.take (List.replicate (3 * ℓ) L).sum) = true) := by
          refine alternation_congr fun v => ?_
          have ht1 : (w₁ ++ (List.replicate L false ++ v)).take L = w₁ := by
            rw [List.take_left' hw₁]
          have hd2 : (w₁ ++ (List.replicate L false ++ v)).drop (2 * L) = v := by
            rw [two_mul, ← List.drop_drop, List.drop_left' hw₁,
              List.drop_left' List.length_replicate]
          simp only [ht1, hd2, h, hsum, decide_eq_true_eq]
        rw [hcongr, alternation_and_left, alternation_ignore_last (P := fun v =>
          layerVer N_fn zBit width kind wire ℓ ((x, h), L, v) = true)] at h0
        exact ⟨h, h0.1.1, h0.1.2, (ih h).2 h0.2⟩
    | and =>
      rw [alternation_true_cons]
      simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
        Bool.and_eq_false_iff, decide_eq_false_iff_not, alternation_false_cons]
      constructor
      · intro hall
        refine ⟨List.replicate L false, List.length_replicate, fun w₂ hw₂ => ?_⟩
        set h := BitString.binaryValue w₂
        have hcongr : Alternation true (List.replicate (3 * ℓ) L ++ [L])
            (fun v =>
              let w := List.replicate L false ++ (w₂ ++ v)
              (¬ BitString.binaryValue ((w.drop L).take L) < width (N_fn x) ∨
                wire (N_fn x) (ℓ + 1) g (BitString.binaryValue ((w.drop L).take L)) = false) ∨
              layerVer N_fn zBit width kind wire ℓ
                ((x, BitString.binaryValue ((w.drop L).take L)), L,
                  (w.drop (2 * L)).take (3 * ℓ * L)) = true) ↔
            Alternation true (List.replicate (3 * ℓ) L ++ [L])
              (fun v => (h < width (N_fn x) ∧ wire (N_fn x) (ℓ + 1) g h = true) →
                layerVer N_fn zBit width kind wire ℓ
                  ((x, h), L, v.take (List.replicate (3 * ℓ) L).sum) = true) := by
          refine alternation_congr fun v => ?_
          have ht2 : ((List.replicate L false ++ (w₂ ++ v)).drop L).take L = w₂ := by
            rw [List.drop_left' List.length_replicate, List.take_left' hw₂]
          have hd2 : (List.replicate L false ++ (w₂ ++ v)).drop (2 * L) = v := by
            rw [two_mul, ← List.drop_drop, List.drop_left' List.length_replicate,
              List.drop_left' hw₂]
          simp only [ht2, hd2, hsum]
          change (¬ h < width (N_fn x) ∨ wire (N_fn x) (ℓ + 1) g h = false) ∨ _ ↔ _
          by_cases hW : h < width (N_fn x) <;> cases hwh : wire (N_fn x) (ℓ + 1) g h <;>
            simp [hW, h]
        rw [hcongr, alternation_imp_left, alternation_ignore_last (P := fun v =>
          layerVer N_fn zBit width kind wire ℓ ((x, h), L, v) = true)]
        rintro ⟨hW, hwh⟩
        have hstep := hall h hW
        simp only [hwh, Bool.true_eq_false, false_or] at hstep
        exact (ih h).1 hstep
      · rintro ⟨w₁, hw₁, hall⟩ h hW
        by_cases hwh : wire (N_fn x) (ℓ + 1) g h = true
        · have hlt2L : h < 2 ^ L := lt_of_lt_of_le hW hWL
          have h0 := hall (BitString.binaryWord L h) (BitString.length_binaryWord hlt2L)
          have hcongr : Alternation true (List.replicate (3 * ℓ) L ++ [L])
              (fun v =>
                let w := w₁ ++ (BitString.binaryWord L h ++ v)
                (¬ BitString.binaryValue ((w.drop L).take L) < width (N_fn x) ∨
                  wire (N_fn x) (ℓ + 1) g (BitString.binaryValue ((w.drop L).take L)) = false) ∨
                layerVer N_fn zBit width kind wire ℓ
                  ((x, BitString.binaryValue ((w.drop L).take L)), L,
                    (w.drop (2 * L)).take (3 * ℓ * L)) = true) ↔
              Alternation true (List.replicate (3 * ℓ) L ++ [L])
                (fun v =>
                  layerVer N_fn zBit width kind wire ℓ
                    ((x, h), L, v.take (List.replicate (3 * ℓ) L).sum) = true) := by
            refine alternation_congr fun v => ?_
            have ht2 : ((w₁ ++ (BitString.binaryWord L h ++ v)).drop L).take L =
                BitString.binaryWord L h := by
              rw [List.drop_left' hw₁, List.take_left' (BitString.length_binaryWord hlt2L)]
            have hd2 : (w₁ ++ (BitString.binaryWord L h ++ v)).drop (2 * L) = v := by
              rw [two_mul, ← List.drop_drop, List.drop_left' hw₁,
                List.drop_left' (BitString.length_binaryWord hlt2L)]
            simp only [ht2, hd2, BitString.binaryValue_binaryWord, hsum, hW, hwh,
              not_true_eq_false, Bool.true_eq_false, or_self, false_or]
          rw [hcongr, alternation_ignore_last (P := fun v =>
            layerVer N_fn zBit width kind wire ℓ ((x, h), L, v) = true)] at h0
          exact Or.inr ((ih h).2 h0)
        · simp [hwh]
    | not =>
      have hrep_head : List.replicate (3 * ℓ) L ++ [L] = L :: List.replicate (3 * ℓ) L := by
        rw [← List.replicate_succ, ← List.replicate_succ']
      rw [hrep_head, alternation_true_cons]
      simp only [Bool.not_eq_true', List.any_eq_false, List.mem_range, Bool.and_eq_true,
        not_and, Bool.or_eq_true, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        alternation_false_cons]
      constructor
      · intro hall
        refine ⟨List.replicate L false, List.length_replicate, fun w₂ hw₂ => ?_⟩
        set h := BitString.binaryValue w₂
        have hcongr : Alternation true (L :: List.replicate (3 * ℓ) L)
            (fun v =>
              let w := List.replicate L false ++ (w₂ ++ v)
              (¬ BitString.binaryValue ((w.drop L).take L) < width (N_fn x) ∨
                wire (N_fn x) (ℓ + 1) g (BitString.binaryValue ((w.drop L).take L)) = false) ∨
              layerVer N_fn zBit width kind wire ℓ
                ((x, BitString.binaryValue ((w.drop L).take L)), L,
                  (w.drop (2 * L)).drop L) = false) ↔
            Alternation true (L :: List.replicate (3 * ℓ) L)
              (fun v => (h < width (N_fn x) ∧ wire (N_fn x) (ℓ + 1) g h = true) →
                ¬ layerVer N_fn zBit width kind wire ℓ ((x, h), L, v.drop L) = true) := by
          refine alternation_congr fun v => ?_
          have ht2 : ((List.replicate L false ++ (w₂ ++ v)).drop L).take L = w₂ := by
            rw [List.drop_left' List.length_replicate, List.take_left' hw₂]
          have hd2 : (List.replicate L false ++ (w₂ ++ v)).drop (2 * L) = v := by
            rw [two_mul, ← List.drop_drop, List.drop_left' List.length_replicate,
              List.drop_left' hw₂]
          simp only [ht2, hd2, Bool.not_eq_true]
          change (¬ h < width (N_fn x) ∨ wire (N_fn x) (ℓ + 1) g h = false) ∨ _ ↔ _
          by_cases hW : h < width (N_fn x) <;> cases hwh : wire (N_fn x) (ℓ + 1) g h <;>
            simp [hW, h]
        rw [hcongr, alternation_imp_left,
          alternation_ignore_head (P := fun v =>
            ¬ layerVer N_fn zBit width kind wire ℓ ((x, h), L, v) = true),
          ← not_alternation]
        rintro ⟨hW, hwh⟩
        have hnot := hall h hW hwh
        exact fun hA => hnot ((ih h).2 hA)
      · rintro ⟨w₁, hw₁, hall⟩ h hW hwh
        have hlt2L : h < 2 ^ L := lt_of_lt_of_le hW hWL
        have h0 := hall (BitString.binaryWord L h) (BitString.length_binaryWord hlt2L)
        have hcongr : Alternation true (L :: List.replicate (3 * ℓ) L)
            (fun v =>
              let w := w₁ ++ (BitString.binaryWord L h ++ v)
              (¬ BitString.binaryValue ((w.drop L).take L) < width (N_fn x) ∨
                wire (N_fn x) (ℓ + 1) g (BitString.binaryValue ((w.drop L).take L)) = false) ∨
              layerVer N_fn zBit width kind wire ℓ
                ((x, BitString.binaryValue ((w.drop L).take L)), L,
                  (w.drop (2 * L)).drop L) = false) ↔
            Alternation true (L :: List.replicate (3 * ℓ) L)
              (fun v => ¬ layerVer N_fn zBit width kind wire ℓ ((x, h), L, v.drop L) = true) := by
          refine alternation_congr fun v => ?_
          have ht2 : ((w₁ ++ (BitString.binaryWord L h ++ v)).drop L).take L =
              BitString.binaryWord L h := by
            rw [List.drop_left' hw₁, List.take_left' (BitString.length_binaryWord hlt2L)]
          have hd2 : (w₁ ++ (BitString.binaryWord L h ++ v)).drop (2 * L) = v := by
            rw [two_mul, ← List.drop_drop, List.drop_left' hw₁,
              List.drop_left' (BitString.length_binaryWord hlt2L)]
          simp only [ht2, hd2, BitString.binaryValue_binaryWord, hW, hwh,
            not_true_eq_false, Bool.true_eq_false, or_self, false_or, Bool.not_eq_true]
        rw [hcongr, alternation_ignore_head (P := fun v =>
          ¬ layerVer N_fn zBit width kind wire ℓ ((x, h), L, v) = true),
          ← not_alternation] at h0
        exact fun hev => h0 ((ih h).1 hev)

/-! ### Part 3: Binary `Nat.bits` / `ofBits` characterization and Theorem 4.3 -/

/-- `ofBits m.bits = m`. -/
theorem ofBits_eq_self_bits (m : ℕ) : ofBits m.bits = m := by
  induction m using Nat.binaryRec with
  | zero => simp [ofBits]
  | bit b n ih =>
    by_cases h : n = 0 ∧ b = false
    · rcases h with ⟨rfl, rfl⟩; simp [ofBits]
    · rw [Nat.bits_append_bit n b (fun hn => by
        cases b with
        | false => exact absurd ⟨hn, rfl⟩ h
        | true => simp)]
      simp only [ofBits, List.foldr_cons]
      exact congrArg (Nat.bit b) ih

/-- The top bit of `m.bits` is `true` for every `m > 0`. -/
theorem getD_bits_last_true {m : ℕ} (hm : 0 < m) :
    m.bits.getD (m.bits.length - 1) false = true := by
  induction m using Nat.binaryRec with
  | zero => omega
  | bit b n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · cases b with
      | false => simp [Nat.bit] at hm
      | true => simp
    · rw [Nat.bits_append_bit n b (fun h0 => absurd h0 hn.ne')]
      have hne : n.bits ≠ [] := by
        intro hnil
        have := congrArg ofBits hnil
        rw [ofBits_eq_self_bits] at this
        simp [ofBits] at this; omega
      have hlen : 0 < n.bits.length := List.length_pos_of_ne_nil hne
      simp only [List.length_cons, Nat.add_sub_cancel]
      rcases Nat.exists_eq_succ_of_ne_zero hlen.ne' with ⟨k, hk⟩
      rw [hk, List.getD_cons_succ]
      have hsub : n.bits.length - 1 = k := by omega
      rw [← hsub]
      exact ih hn

/-- `(ofBits bs).bits = bs` when `bs` is empty or ends in `true`. -/
theorem ofBits_bits_eq (bs : List Bool) (hlast : bs.length = 0 ∨
    bs.getD (bs.length - 1) false = true) :
    (ofBits bs).bits = bs := by
  induction bs with
  | nil => simp [ofBits]
  | cons b tl ih =>
    cases tl with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero] at hlast
      rcases hlast with h0 | rfl
      · omega
      · simp [ofBits]
    | cons b₂ tl₂ =>
      have hlast_tl : (b₂ :: tl₂).length = 0 ∨
        (b₂ :: tl₂).getD ((b₂ :: tl₂).length - 1) false = true := by
        rcases hlast with h0 | htr
        · simp at h0
        · right
          simpa [List.length_cons] using htr
      have iht := ih hlast_tl
      have hne : ofBits (b₂ :: tl₂) ≠ 0 := by
        intro h0
        rw [h0, Nat.zero_bits] at iht
        cases iht
      simp only [ofBits, List.foldr_cons]
      change (Nat.bit b (ofBits (b₂ :: tl₂))).bits = b :: b₂ :: tl₂
      rw [Nat.bits_append_bit _ _ (fun h0 => absurd h0 hne), iht]

/-- A nonempty bitstring ending in `true` has `ofBits bs ≥ 2 ^ (bs.length - 1)`. -/
theorem two_pow_le_ofBits_of_last_true (bs : List Bool) (hpos : 0 < bs.length)
    (hlast : bs.getD (bs.length - 1) false = true) :
    2 ^ (bs.length - 1) ≤ ofBits bs := by
  induction bs with
  | nil => simp at hpos
  | cons b tl ih =>
    cases tl with
    | nil =>
      simp only [List.length_singleton, Nat.sub_self, List.getD_cons_zero] at hlast
      subst hlast; simp [ofBits]
    | cons b₂ tl₂ =>
      have hlast_tl : (b₂ :: tl₂).getD ((b₂ :: tl₂).length - 1) false = true := by
        simpa [List.length_cons] using hlast
      have h1 := ih (by simp) hlast_tl
      simp only [List.length_cons, Nat.add_sub_cancel] at h1 ⊢
      have hbit : 2 * ofBits (b₂ :: tl₂) ≤ Nat.bit b (ofBits (b₂ :: tl₂)) := by
        cases b <;> simp [Nat.bit]
      change 2 ^ (tl₂.length + 1) ≤ Nat.bit b (ofBits (b₂ :: tl₂))
      rw [pow_succ']
      exact (Nat.mul_le_mul_left 2 h1).trans hbit


end Papers.toc_v013a004
