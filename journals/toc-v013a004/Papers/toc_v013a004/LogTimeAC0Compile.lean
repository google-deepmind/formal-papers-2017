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
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Compilation of Logtime-Uniform `AC0` Reductions to `P`-Uniform `AC0` (Section 4.2)

## Main results

* `Papers.«toc-v013a004».LogTimeUniformAC0Reducible.toPUniformAC0Reducible`: every logtime-uniform
  `AC0` reduction is a `P`-uniform `AC0` reduction.
* `Papers.«toc-v013a004».LogTimeUniformAC0Hard.toPUniformAC0Hard`: logtime-uniform `AC0` hardness
  implies `P`-uniform `AC0` hardness.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM Polynomial

/-! ### Part 1: Compiling logtime-uniform `AC0` circuits into `P`-uniform `AC0` circuits -/

private def layerGateKindToFin : LayerGateKind → Fin 6
  | .const false => 0
  | .const true  => 1
  | .input       => 2
  | .not         => 3
  | .and         => 4
  | .or          => 5

private theorem layerGateKindToFin_injective : Function.Injective layerGateKindToFin := by
  intro a b h
  cases a with
  | const b₁ =>
    cases b₁ <;> cases b with
    | const b₂ => cases b₂ <;> simp_all [layerGateKindToFin]
    | _ => simp_all [layerGateKindToFin]
  | _ =>
    cases b with
    | const b₂ => cases b₂ <;> simp_all [layerGateKindToFin]
    | _ => simp_all [layerGateKindToFin]

/-- `LayerGateKind` has finitely many constructors (6). -/
theorem finite_layerGateKind : Finite LayerGateKind :=
  Finite.of_injective layerGateKindToFin layerGateKindToFin_injective

private def layeredGatePair (n W : ℕ) (kind : ℕ → ℕ → LayerGateKind)
    (wire : ℕ → ℕ → ℕ → Bool) (ℓ g : ℕ) : List (Unbounded.Op × List ℕ) :=
  match ℓ with
  | 0 =>
    match kind 0 g with
    | .const false => [(.or 0, []), (.or 0, [])]
    | .const true  => [(.and 0, []), (.and 0, [])]
    | .input       => if g < n then [(.or 1, [g]), (.or 1, [g])] else [(.or 0, []), (.or 0, [])]
    | _            => [(.or 0, []), (.or 0, [])]
  | ℓ' + 1 =>
    let base := 2 * ((ℓ' + 1) * W + g)
    let ins := ((List.range W).filter fun h => wire (ℓ' + 1) g h).map
      fun h => n + 2 * (ℓ' * W + h) + 1
    match kind (ℓ' + 1) g with
    | .const false => [(.or 0, []), (.or 0, [])]
    | .const true  => [(.and 0, []), (.and 0, [])]
    | .input       => if g < n then [(.or 1, [g]), (.or 1, [g])] else [(.or 0, []), (.or 0, [])]
    | .not         => [(.or ins.length, ins), (.not, [n + base])]
    | .and         => [(.and ins.length, ins), (.or 1, [n + base])]
    | .or          => [(.or ins.length, ins), (.or 1, [n + base])]

private theorem length_layeredGatePair (n W : ℕ) (kind : ℕ → ℕ → LayerGateKind)
    (wire : ℕ → ℕ → ℕ → Bool) (ℓ g : ℕ) :
    (layeredGatePair n W kind wire ℓ g).length = 2 := by
  cases ℓ with
  | zero =>
    simp only [layeredGatePair]
    cases kind 0 g with
    | const b => cases b <;> rfl
    | input => split_ifs <;> rfl
    | _ => rfl
  | succ ℓ' =>
    simp only [layeredGatePair]
    cases kind (ℓ' + 1) g with
    | const b => cases b <;> rfl
    | input => split_ifs <;> rfl
    | _ => rfl

private def layeredGates (n d W : ℕ) (kind : ℕ → ℕ → LayerGateKind)
    (wire : ℕ → ℕ → ℕ → Bool) : List (Unbounded.Op × List ℕ) :=
  (List.range (d + 1)).flatMap fun ℓ =>
    (List.range W).flatMap fun g => layeredGatePair n W kind wire ℓ g

private def layeredOuts (n d W m : ℕ) : List ℕ :=
  (List.range m).map fun i => n + 2 * (d * W + i) + 1

private theorem length_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun x hx => hf x (List.mem_cons_of_mem _ hx))]
    ring

private theorem getElem?_flatMap_const {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) {i j : ℕ} (hi : i < l.length) (hj : j < k) :
    (l.flatMap f)[i * k + j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    have ha : (f a).length = k := hf a (List.mem_cons_self ..)
    cases i with
    | zero =>
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by omega)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hge : (f a).length ≤ (i' + 1) * k + j := by rw [ha]; nlinarith
      rw [List.getElem?_append_right hge, ha]
      have hsub : (i' + 1) * k + j - k = i' * k + j := by
        rw [Nat.add_mul, one_mul]; omega
      rw [hsub]
      exact ih (fun x hx => hf x (List.mem_cons_of_mem _ hx)) (by simpa using hi)

private theorem length_layeredGates (n d W : ℕ) (kind : ℕ → ℕ → LayerGateKind)
    (wire : ℕ → ℕ → ℕ → Bool) :
    (layeredGates n d W kind wire).length = (d + 1) * (W * 2) := by
  unfold layeredGates
  rw [length_flatMap_const _ _ (W * 2)]
  · simp
  · intro ℓ _
    rw [length_flatMap_const _ _ 2]
    · simp
    · intro g _; exact length_layeredGatePair n W kind wire ℓ g

private theorem getElem?_layeredGates (n d W : ℕ) (kind : ℕ → ℕ → LayerGateKind)
    (wire : ℕ → ℕ → ℕ → Bool) {ℓ g r : ℕ} (hℓ : ℓ ≤ d) (hg : g < W) (hr : r < 2) :
    (layeredGates n d W kind wire)[2 * (ℓ * W + g) + r]? =
      (layeredGatePair n W kind wire ℓ g)[r]? := by
  unfold layeredGates
  have h1 := getElem?_flatMap_const (List.range (d + 1))
    (fun ℓ' => (List.range W).flatMap fun g' => layeredGatePair n W kind wire ℓ' g')
    (W * 2)
    (fun ℓ' _ => by
      rw [length_flatMap_const _ _ 2 (fun g' _ => length_layeredGatePair ..)]; simp)
    (i := ℓ) (j := g * 2 + r) (by simp; omega) (by nlinarith)
  have h2 := getElem?_flatMap_const (List.range W)
    (fun g' => layeredGatePair n W kind wire ℓ g') 2
    (fun g' _ => length_layeredGatePair ..) (i := g) (j := r) (by simp; omega) hr
  have hidx : 2 * (ℓ * W + g) + r = ℓ * (W * 2) + (g * 2 + r) := by ring
  rw [hidx, h1]
  simp only [List.getElem_range] at h2 ⊢
  exact h2

private theorem isCodeFrom_layeredGates (n d W : ℕ) (kind : ℕ → ℕ → LayerGateKind)
    (wire : ℕ → ℕ → ℕ → Bool) :
    Program.IsCodeFrom Unbounded.signature n 0 (layeredGates n d W kind wire) := by
  refine Program.isCodeFrom_of_getElem fun idx hidx => ?_
  have hlen : (layeredGates n d W kind wire).length = (d + 1) * (W * 2) :=
    length_layeredGates n d W kind wire
  have hWpos : 0 < W := by
    by_contra h0; push Not at h0
    have hW0 : W = 0 := by omega
    rw [hlen, hW0] at hidx; simp at hidx
  have h2W : 0 < 2 * W := by omega
  set ℓ := idx / (2 * W)
  set rem := idx % (2 * W)
  set g := rem / 2
  set r := rem % 2
  have hℓ : ℓ ≤ d := by
    have : idx < (d + 1) * (2 * W) := by rw [hlen] at hidx; linarith
    exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul h2W).2 this)
  have hrem_lt : rem < 2 * W := Nat.mod_lt idx h2W
  have hg : g < W := by omega
  have hr : r < 2 := Nat.mod_lt rem (by norm_num)
  have hidx_eq : 2 * (ℓ * W + g) + r = idx := by
    have hd1 : (2 * W) * ℓ + rem = idx := Nat.div_add_mod idx (2 * W)
    have hd2 : 2 * g + r = rem := Nat.div_add_mod rem 2
    have hmul : (2 * W) * ℓ = 2 * (ℓ * W) := by ring
    omega
  have hget : (layeredGates n d W kind wire)[idx] =
      (layeredGatePair n W kind wire ℓ g).getD r (.or 0, []) := by
    have hq := getElem?_layeredGates n d W kind wire hℓ hg hr
    rw [hidx_eq, List.getElem?_eq_getElem hidx] at hq
    rw [List.getD_eq_getElem?_getD, ← hq, Option.getD_some]
  rw [hget, Nat.add_zero]
  cases hℓ_eq : ℓ with
  | zero =>
    simp only [layeredGatePair]
    cases kind 0 g with
    | const b =>
      cases b <;> (rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> simp [hr0])
    | input =>
      split_ifs with hgn
      · rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> (simp [hr0]; omega)
      · rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> simp [hr0]
    | _ => rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> simp [hr0]
  | succ ℓ' =>
    simp only [layeredGatePair]
    have hbase_le : 2 * ((ℓ' + 1) * W + g) ≤ idx := by rw [← hℓ_eq]; omega
    have hprev_lt : ∀ i ∈ ((List.range W).filter fun h => wire (ℓ' + 1) g h).map
        (fun h => n + 2 * (ℓ' * W + h) + 1), i < n + idx := by
      intro i hi
      simp only [List.mem_map, List.mem_filter, List.mem_range] at hi
      rcases hi with ⟨h, ⟨hW, _⟩, rfl⟩
      have hmul : ℓ' * W + h < (ℓ' + 1) * W := by rw [Nat.add_mul, one_mul]; omega
      omega
    cases kind (ℓ' + 1) g with
    | const b =>
      cases b <;> (rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> simp [hr0])
    | input =>
      split_ifs with hgn
      · rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> (simp [hr0]; omega)
      · rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr0 <;> simp [hr0]
    | not =>
      rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
      · simp only [hr0, List.getD_cons_zero]; exact ⟨by simp, hprev_lt⟩
      · simp only [hr1, List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨by simp, fun i hi => by simp only [List.mem_singleton] at hi; subst hi; omega⟩
    | and =>
      rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
      · simp only [hr0, List.getD_cons_zero]; exact ⟨by simp, hprev_lt⟩
      · simp only [hr1, List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨by simp, fun i hi => by simp only [List.mem_singleton] at hi; subst hi; omega⟩
    | or =>
      rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
      · simp only [hr0, List.getD_cons_zero]; exact ⟨by simp, hprev_lt⟩
      · simp only [hr1, List.getD_cons_succ, List.getD_cons_zero]
        exact ⟨by simp, fun i hi => by simp only [List.mem_singleton] at hi; subst hi; omega⟩

private theorem layeredCircuit_props (n d W m : ℕ) (hm : m ≤ W)
    (kind : ℕ → ℕ → LayerGateKind) (wire : ℕ → ℕ → ℕ → Bool) :
    let code := (layeredGates n d W kind wire, layeredOuts n d W m)
    ∃ C : Circuit Unbounded.signature n m, C.code = code ∧
      C.size = (d + 1) * (W * 2) ∧
      C.depth ≤ 2 * d + 2 ∧
      ∀ (x : BitString n) (i : Fin m),
        C.eval Unbounded.interpretation x i = evalLayeredDC kind wire W (List.ofFn x) d i.val := by
  intro code
  have hsome : (Circuit.ofCode n m code : Option (Circuit Unbounded.signature n m)).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨isCodeFrom_layeredGates n d W kind wire, by simp [code, layeredOuts], ?_⟩
    intro w hw
    simp only [code, layeredOuts, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨i, hi, rfl⟩
    rw [length_layeredGates]
    have h1 : d * W + i < (d + 1) * W := by rw [Nat.add_mul, one_mul]; omega
    have hmul : (d + 1) * (W * 2) = 2 * ((d + 1) * W) := by ring
    omega
  set C : Circuit Unbounded.signature n m := (Circuit.ofCode n m code).get hsome
  have hcode : C.code = code := Circuit.code_of_ofCode_eq_some (Option.some_get _).symm
  have hsz : C.size = (d + 1) * (W * 2) := by
    rw [← Circuit.length_code_fst, hcode, length_layeredGates]
  have hline_code : ∀ (ℓ g r : ℕ) (hℓ : ℓ ≤ d) (hg : g < W) (hr : r < 2)
      (hidx : 2 * (ℓ * W + g) + r < C.size), (C.program.lines ⟨2 * (ℓ * W + g) + r, hidx⟩).code =
        (layeredGatePair n W kind wire ℓ g).getD r (.or 0, []) := by
    intro ℓ g r hℓ hg hr hidx
    have h1 : C.program.code[2 * (ℓ * W + g) + r]? =
        some (C.program.lines ⟨2 * (ℓ * W + g) + r, hidx⟩).code := by
      simp [Program.code_eq_ofFn_lines, hidx]
    have h2 : C.program.code = layeredGates n d W kind wire := congrArg Prod.fst hcode
    rw [h2, getElem?_layeredGates n d W kind wire hℓ hg hr] at h1
    rw [List.getD_eq_getElem?_getD, h1, Option.getD_some]
  -- Depth bound: gates at layer `ℓ` have depth ≤ `2 * ℓ + 1` (slot 0) and ≤ `2 * ℓ + 2` (slot 1)
  have hdep_layer : ∀ ℓ ≤ d, ∀ g (hg : g < W),
      (∀ (h0 : 2 * (ℓ * W + g) < C.size), C.program.depths ⟨2 * (ℓ * W + g), h0⟩ ≤ 2 * ℓ + 1) ∧
      (∀ (h1 : 2 * (ℓ * W + g) + 1 < C.size),
        C.program.depths ⟨2 * (ℓ * W + g) + 1, h1⟩ ≤ 2 * ℓ + 2) := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro hℓ g hg
      have h0_fn : ∀ (h0 : 2 * (0 * W + g) < C.size),
          C.program.depths ⟨2 * (0 * W + g), h0⟩ ≤ 1 := by
        intro h0
        rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
        intro j
        have hc := hline_code 0 g 0 hℓ hg (by omega) h0
        simp only [Nat.add_zero] at hc
        have hw_mem : ((C.program.lines ⟨2 * (0 * W + g), h0⟩).wires j).toNat ∈
            ((layeredGatePair n W kind wire 0 g).getD 0 (.or 0, [])).2 := by
          rw [← congrArg Prod.snd hc, Line.code]
          exact List.mem_ofFn.2 ⟨j, rfl⟩
        have hlt_n : ((C.program.lines ⟨2 * (0 * W + g), h0⟩).wires j).toNat < n := by
          simp only [layeredGatePair] at hw_mem
          cases hk : kind 0 g with
          | const b => rw [hk] at hw_mem; cases b <;> simp at hw_mem
          | input =>
            rw [hk] at hw_mem
            split_ifs at hw_mem with hgn
            · simp only [List.getD_cons_zero, List.mem_singleton] at hw_mem; omega
            · simp at hw_mem
          | _ => rw [hk] at hw_mem; simp at hw_mem
        cases hw : (C.program.lines ⟨2 * (0 * W + g), h0⟩).wires j with
        | input i => simp
        | gate k => rw [hw, Wire.toNat_gate] at hlt_n; omega
      have h1_fn : ∀ (h1 : 2 * (0 * W + g) + 1 < C.size),
          C.program.depths ⟨2 * (0 * W + g) + 1, h1⟩ ≤ 2 := by
        intro h1
        rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
        intro j
        have hc := hline_code 0 g 1 hℓ hg (by omega) h1
        have hw_mem : ((C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires j).toNat ∈
            ((layeredGatePair n W kind wire 0 g).getD 1 (.or 0, [])).2 := by
          rw [← congrArg Prod.snd hc, Line.code]
          exact List.mem_ofFn.2 ⟨j, rfl⟩
        have hlt_n : ((C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires j).toNat < n := by
          simp only [layeredGatePair] at hw_mem
          cases hk : kind 0 g with
          | const b => rw [hk] at hw_mem; cases b <;> simp at hw_mem
          | input =>
            rw [hk] at hw_mem
            split_ifs at hw_mem with hgn
            · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hw_mem
              omega
            · simp at hw_mem
          | _ => rw [hk] at hw_mem; simp at hw_mem
        cases hw : (C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires j with
        | input i => simp
        | gate k => rw [hw, Wire.toNat_gate] at hlt_n; omega
      exact ⟨h0_fn, h1_fn⟩
    | succ ℓ' ih =>
      intro hℓ g hg
      have ih' := ih (by omega)
      have h0_fn : ∀ (h0 : 2 * ((ℓ' + 1) * W + g) < C.size),
          C.program.depths ⟨2 * ((ℓ' + 1) * W + g), h0⟩ ≤ 2 * (ℓ' + 1) + 1 := by
        intro h0
        rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
        intro j
        have hc := hline_code (ℓ' + 1) g 0 hℓ hg (by omega) h0
        simp only [Nat.add_zero] at hc
        have hw_mem : ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires j).toNat ∈
            ((layeredGatePair n W kind wire (ℓ' + 1) g).getD 0 (.or 0, [])).2 := by
          rw [← congrArg Prod.snd hc, Line.code]
          exact List.mem_ofFn.2 ⟨j, rfl⟩
        cases hw : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires j with
        | input i => simp
        | gate k =>
          simp only [Program.wireDepths_gateWire]
          rw [hw, Wire.toNat_gate] at hw_mem
          simp only [layeredGatePair] at hw_mem
          have hk_prev : ∃ h < W, k.val = 2 * (ℓ' * W + h) + 1 := by
            cases hk : kind (ℓ' + 1) g with
            | const b => rw [hk] at hw_mem; cases b <;> simp at hw_mem
            | input =>
              rw [hk] at hw_mem
              split_ifs at hw_mem with hgn
              · simp only [List.getD_cons_zero, List.mem_singleton] at hw_mem; omega
              · simp at hw_mem
            | not | and | or =>
              rw [hk] at hw_mem
              simp only [List.getD_cons_zero, List.mem_map, List.mem_filter,
                List.mem_range] at hw_mem
              rcases hw_mem with ⟨h, ⟨hW, _⟩, heq⟩
              exact ⟨h, hW, by omega⟩
          rcases hk_prev with ⟨h, hW, hk_eq⟩
          have hk_fin : k = ⟨2 * (ℓ' * W + h) + 1, by omega⟩ := Fin.ext hk_eq
          rw [hk_fin]
          exact (ih' h hW).2 _
      have h1_fn : ∀ (h1 : 2 * ((ℓ' + 1) * W + g) + 1 < C.size),
          C.program.depths ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩ ≤ 2 * (ℓ' + 1) + 2 := by
        intro h1
        rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
        intro j
        have hc := hline_code (ℓ' + 1) g 1 hℓ hg (by omega) h1
        have hw_mem : ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires j).toNat ∈
            ((layeredGatePair n W kind wire (ℓ' + 1) g).getD 1 (.or 0, [])).2 := by
          rw [← congrArg Prod.snd hc, Line.code]
          exact List.mem_ofFn.2 ⟨j, rfl⟩
        cases hw : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires j with
        | input i => simp
        | gate k =>
          simp only [Program.wireDepths_gateWire]
          rw [hw, Wire.toNat_gate] at hw_mem
          simp only [layeredGatePair] at hw_mem
          have hk_eq : k.val = 2 * ((ℓ' + 1) * W + g) := by
            cases hk : kind (ℓ' + 1) g with
            | const b => rw [hk] at hw_mem; cases b <;> simp at hw_mem
            | input =>
              rw [hk] at hw_mem
              split_ifs at hw_mem with hgn
              · simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hw_mem
                omega
              · simp at hw_mem
            | not | and | or => rw [hk] at hw_mem; simp at hw_mem; omega
          have hk_fin : k = ⟨2 * ((ℓ' + 1) * W + g), by omega⟩ := Fin.ext hk_eq
          rw [hk_fin]
          exact h0_fn _
      exact ⟨h0_fn, h1_fn⟩
  have hdepth : C.depth ≤ 2 * d + 2 := by
    refine C.depth_le_program_depth.trans ((Program.depth_le_iff C.program).2 fun k => ?_)
    have hk_lt_sz : k.val < (d + 1) * (W * 2) := lt_of_lt_of_eq k.isLt hsz
    have hWpos : 0 < W := by
      by_contra h0; push Not at h0
      have hW0 : W = 0 := by omega
      rw [hW0] at hk_lt_sz; simp at hk_lt_sz
    set ℓ := k.val / (2 * W)
    set rem := k.val % (2 * W)
    set g := rem / 2
    set r := rem % 2
    have hℓ : ℓ ≤ d := by
      have : k.val < (d + 1) * (2 * W) := by linarith
      exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul (by omega)).2 this)
    have hg : g < W := by have := Nat.mod_lt k.val (show 0 < 2 * W by omega); omega
    have hr : r < 2 := Nat.mod_lt rem (by norm_num)
    have hk_eq : 2 * (ℓ * W + g) + r = k.val := by
      have hd1 : (2 * W) * ℓ + rem = k.val := Nat.div_add_mod k.val (2 * W)
      have hd2 : 2 * g + r = rem := Nat.div_add_mod rem 2
      have hmul : (2 * W) * ℓ = 2 * (ℓ * W) := by ring
      omega
    rcases (by omega : r = 0 ∨ r = 1) with hr0 | hr1
    · have hlt0 : 2 * (ℓ * W + g) < C.size := by have := k.isLt; omega
      have hk_fin : k = ⟨2 * (ℓ * W + g), hlt0⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_fin]
      exact ((hdep_layer ℓ hℓ g hg).1 hlt0).trans (by omega)
    · have hlt1 : 2 * (ℓ * W + g) + 1 < C.size := by have := k.isLt; omega
      have hk_fin : k = ⟨2 * (ℓ * W + g) + 1, hlt1⟩ := Fin.ext (by dsimp only; omega)
      rw [hk_fin]
      exact ((hdep_layer ℓ hℓ g hg).2 hlt1).trans (by omega)
  -- Evaluation correctness by induction on layer `ℓ ≤ d`
  have heval_layer : ∀ (x : BitString n) ℓ (hℓ : ℓ ≤ d) g (hg : g < W)
      (h1 : 2 * (ℓ * W + g) + 1 < C.size),
      C.program.trace Unbounded.interpretation x (.gate ⟨2 * (ℓ * W + g) + 1, h1⟩) =
        evalLayeredDC kind wire W (List.ofFn x) ℓ g := by
    intro x ℓ
    induction ℓ with
    | zero =>
      intro hℓ g hg h1
      rw [Program.trace_gate]
      have hc := hline_code 0 g 1 hℓ hg (by omega) h1
      have hop : (C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).op =
          ((layeredGatePair n W kind wire 0 g).getD 1 (.or 0, [])).1 := congrArg Prod.fst hc
      have hws : List.ofFn (fun a => ((C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires a).toNat) =
          ((layeredGatePair n W kind wire 0 g).getD 1 (.or 0, [])).2 := congrArg Prod.snd hc
      simp only [evalLayeredDC_zero, layeredGatePair] at hop hws ⊢
      cases hk : kind 0 g with
      | const b =>
        rw [hk] at hop
        cases b
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop]
          simp only [Bool.false_eq_true, iff_false, not_exists]
          intro a; have hlt := a.isLt; simp only [hop, Unbounded.Op.arity] at hlt; omega
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hop]
          simp only [iff_true]
          intro a; have hlt := a.isLt; simp only [hop, Unbounded.Op.arity] at hlt; omega
      | input =>
        rw [hk] at hop hws
        split_ifs at hop hws with hgn
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop hws
          have ha_pos : 0 < Unbounded.signature.Arity
              (C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).op := by
            simp only [hop, Unbounded.signature, Unbounded.Op.arity]; omega
          have h0 : ((C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires ⟨0, ha_pos⟩).toNat = g := by
            have := congrArg (fun l => l[0]?) hws
            simp only [List.getElem?_ofFn, ha_pos, ↓reduceDIte, List.getElem?_cons_zero,
              Option.some.injEq] at this
            exact this
          have hw_eq : (C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires ⟨0, ha_pos⟩ =
              .input ⟨g, hgn⟩ := by
            cases hw : (C.program.lines ⟨2 * (0 * W + g) + 1, h1⟩).wires ⟨0, ha_pos⟩ with
            | input i => rw [hw, Wire.toNat_input] at h0; exact congrArg Wire.input (Fin.ext h0)
            | gate k => rw [hw, Wire.toNat_gate] at h0; omega
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hgn, ↓reduceDIte,
            Option.getD_some]
          constructor
          · rintro ⟨a, ha⟩
            have ha0 : a = ⟨0, ha_pos⟩ := by
              have hlt := a.isLt; simp only [hop, Unbounded.Op.arity] at hlt
              exact Fin.ext (by dsimp only; omega)
            rw [ha0, hw_eq] at ha; simpa using ha
          · intro hx
            exact ⟨⟨0, ha_pos⟩, by rw [hw_eq]; simpa using hx⟩
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
            hgn, ↓reduceDIte, Option.getD_none, Bool.false_eq_true, iff_false, not_exists]
          intro a; have hlt := a.isLt; simp only [hop, Unbounded.Op.arity] at hlt; omega
      | not | and | or =>
        rw [hk] at hop
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hop
        rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop]
        simp only [Bool.false_eq_true, iff_false, not_exists]
        intro a; have hlt := a.isLt; simp only [hop, Unbounded.Op.arity] at hlt; omega
    | succ ℓ' ih =>
      intro hℓ g hg h1
      have h0 : 2 * ((ℓ' + 1) * W + g) < C.size := by omega
      have hc0 := hline_code (ℓ' + 1) g 0 hℓ hg (by omega) h0
      simp only [Nat.add_zero] at hc0
      have hc1 := hline_code (ℓ' + 1) g 1 hℓ hg (by omega) h1
      have hop0 : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).op =
          ((layeredGatePair n W kind wire (ℓ' + 1) g).getD 0 (.or 0, [])).1 := congrArg Prod.fst hc0
      have hws0 : List.ofFn (fun a => ((C.program.lines ⟨2 * ((ℓ' + 1) * W +
        g), h0⟩).wires a).toNat) =
          ((layeredGatePair n W kind wire (ℓ' + 1) g).getD 0 (.or 0, [])).2 := congrArg Prod.snd hc0
      have hop1 : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).op =
          ((layeredGatePair n W kind wire (ℓ' + 1) g).getD 1 (.or 0, [])).1 := congrArg Prod.fst hc1
      have hws1 : List.ofFn (fun a => ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) +
        1, h1⟩).wires a).toNat) =
          ((layeredGatePair n W kind wire (ℓ' + 1) g).getD 1 (.or 0, [])).2 := congrArg Prod.snd hc1
      set ins := ((List.range W).filter fun h => wire (ℓ' + 1) g h).map
        fun h => n + 2 * (ℓ' * W + h) + 1
      -- Helper connecting any wire of slot 0 (when `ins` is its wire list) to layer `ℓ'`
      have hwire_ins :
          List.ofFn (fun a => ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a).toNat) =
            ins →
          ∀ (a : Fin (Unbounded.signature.Arity (C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).op)),
            ∃ h < W, wire (ℓ' + 1) g h = true ∧
              C.program.trace Unbounded.interpretation x
                ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a) =
                evalLayeredDC kind wire W (List.ofFn x) ℓ' h := by
        intro hws_eq a
        have hmem : ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a).toNat ∈ ins := by
          rw [← hws_eq]; simp
        simp only [ins, List.mem_map, List.mem_filter, List.mem_range] at hmem
        rcases hmem with ⟨h, ⟨hW, hwh⟩, heq⟩
        refine ⟨h, hW, hwh, ?_⟩
        have h1' : 2 * (ℓ' * W + h) + 1 < C.size := by
          rw [hsz]
          have : ℓ' * W + h < (d + 1) * W := by
            have : (ℓ' + 1) * W ≤ (d + 1) * W := Nat.mul_le_mul_right W (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          have hmul : (d + 1) * (W * 2) = 2 * ((d + 1) * W) := by ring
          omega
        cases hw : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a with
        | input i => rw [hw, Wire.toNat_input] at heq; omega
        | gate k =>
          rw [hw, Wire.toNat_gate] at heq
          have hk_fin : k = ⟨2 * (ℓ' * W + h) + 1, h1'⟩ := Fin.ext (by dsimp only; omega)
          rw [hk_fin]
          exact ih (by omega) h hW h1'
      have hmem_ins_wire :
          List.ofFn (fun a => ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a).toNat) =
            ins →
          ∀ h < W, wire (ℓ' + 1) g h = true →
            ∃ a : Fin (Unbounded.signature.Arity (C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).op),
              C.program.trace Unbounded.interpretation x
                ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a) =
                evalLayeredDC kind wire W (List.ofFn x) ℓ' h := by
        intro hws_eq h hW hwh
        have hmem : n + 2 * (ℓ' * W + h) + 1 ∈
            List.ofFn (fun a => ((C.program.lines ⟨2 * ((ℓ' + 1) * W +
              g), h0⟩).wires a).toNat) := by
          rw [hws_eq]
          exact List.mem_map.2 ⟨h, List.mem_filter.2 ⟨List.mem_range.2 hW, hwh⟩, rfl⟩
        rw [List.mem_ofFn] at hmem
        rcases hmem with ⟨a, ha⟩
        refine ⟨a, ?_⟩
        have h1' : 2 * (ℓ' * W + h) + 1 < C.size := by
          rw [hsz]
          have : ℓ' * W + h < (d + 1) * W := by
            have : (ℓ' + 1) * W ≤ (d + 1) * W := Nat.mul_le_mul_right W (by omega)
            rw [Nat.add_mul, one_mul] at this; omega
          have hmul : (d + 1) * (W * 2) = 2 * ((d + 1) * W) := by ring
          omega
        cases hw : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g), h0⟩).wires a with
        | input i => rw [hw, Wire.toNat_input] at ha; omega
        | gate k =>
          rw [hw, Wire.toNat_gate] at ha
          have hk_fin : k = ⟨2 * (ℓ' * W + h) + 1, h1'⟩ := Fin.ext (by dsimp only; omega)
          rw [hk_fin]
          exact ih (by omega) h hW h1'
      -- Helper for slot 1 pointing to slot 0
      have hslot1_wire :
          List.ofFn (fun a => ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires a).toNat) =
            [n + 2 * ((ℓ' + 1) * W + g)] →
          ∀ (ha : 0 < Unbounded.signature.Arity (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) +
            1, h1⟩).op), (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires ⟨0, ha⟩ =
            .gate ⟨2 * ((ℓ' + 1) * W + g), h0⟩ := by
        intro hws1_eq ha
        have h0eq : ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires ⟨0, ha⟩).toNat =
            n + 2 * ((ℓ' + 1) * W + g) := by
          have := congrArg (fun l => l[0]?) hws1_eq
          simpa [ha] using this
        cases hw : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires ⟨0, ha⟩ with
        | input i => rw [hw, Wire.toNat_input] at h0eq; omega
        | gate k =>
          rw [hw, Wire.toNat_gate] at h0eq
          exact congrArg Wire.gate (Fin.ext (by dsimp only; omega))
      simp only [evalLayeredDC_succ, layeredGatePair] at hop0 hws0 hop1 hws1 ⊢
      cases hk : kind (ℓ' + 1) g with
      | const b =>
        rw [hk] at hop1
        rw [Program.trace_gate]
        cases b
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop1
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop1]
          simp [hop1, Unbounded.Op.arity]
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop1
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hop1]
          simp [hop1, Unbounded.Op.arity]
      | input =>
        rw [hk] at hop1 hws1
        rw [Program.trace_gate]
        split_ifs at hop1 hws1 with hgn
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop1 hws1
          have ha_pos : 0 < Unbounded.signature.Arity
              (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).op := by
            simp [hop1, Unbounded.signature, Unbounded.Op.arity]
          have h0eq : ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires
              ⟨0, ha_pos⟩).toNat = g := by
            have := congrArg (fun l => l[0]?) hws1
            simpa [ha_pos] using this
          have hw_eq : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires
              ⟨0, ha_pos⟩ = .input ⟨g, hgn⟩ := by
            cases hw : (C.program.lines ⟨2 * ((ℓ' + 1) * W + g) +
              1, h1⟩).wires ⟨0, ha_pos⟩ with
            | input i => rw [hw, Wire.toNat_input] at h0eq; exact congrArg Wire.input (Fin.ext h0eq)
            | gate k => rw [hw, Wire.toNat_gate] at h0eq; omega
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop1]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hgn, ↓reduceDIte,
            Option.getD_some]
          constructor
          · rintro ⟨a, ha⟩
            have ha0 : a = ⟨0, ha_pos⟩ := by
              have hlt := a.isLt; simp [hop1, Unbounded.Op.arity] at hlt; exact Fin.ext (by omega)
            rw [ha0, hw_eq] at ha; simpa using ha
          · intro hx
            exact ⟨⟨0, ha_pos⟩, by rw [hw_eq]; simpa using hx⟩
        · simp only [List.getD_cons_succ, List.getD_cons_zero] at hop1
          rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop1]
          simp [hop1, Unbounded.Op.arity, List.getD_eq_getElem?_getD, hgn]
      | not =>
        rw [hk] at hop0 hws0 hop1 hws1
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hop0 hws0 hop1 hws1
        rw [Program.trace_gate, Unbounded.interpretation_of_op_eq_not hop1,
          hslot1_wire hws1 (by simp [hop1]), Program.trace_gate]
        rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true', Bool.eq_false_iff,
          Bool.eq_false_iff, not_iff_not, Unbounded.interpretation_of_op_eq_or hop0,
          List.any_eq_true]
        constructor
        · rintro ⟨a, ha⟩
          obtain ⟨h, hW, hwh, hev⟩ := hwire_ins hws0 a
          exact ⟨h, List.mem_range.2 hW, by simp [hwh, ← hev, ha]⟩
        · rintro ⟨h, hh, hcond⟩
          simp only [List.mem_range, Bool.and_eq_true] at hh hcond
          obtain ⟨a, ha⟩ := hmem_ins_wire hws0 h hh hcond.1
          exact ⟨a, by rw [ha, hcond.2]⟩
      | and =>
        rw [hk] at hop0 hws0 hop1 hws1
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hop0 hws0 hop1 hws1
        rw [Program.trace_gate, Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop1]
        have hstep1 : (∃ a, C.program.trace Unbounded.interpretation x
            ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires a) = true) ↔
            C.program.trace Unbounded.interpretation x (.gate ⟨2 * ((ℓ' + 1) * W + g), h0⟩) =
              true := by
          constructor
          · rintro ⟨a, ha⟩
            have ha0 : a = ⟨0, by simp [hop1]⟩ := by
              have hlt := a.isLt; simp [hop1] at hlt; exact Fin.ext (by omega)
            rw [ha0, hslot1_wire hws1 (by simp [hop1])] at ha; exact ha
          · intro ht; exact ⟨⟨0, by simp [hop1]⟩,
            by rw [hslot1_wire hws1 (by simp [hop1])]; exact ht⟩
        rw [hstep1, Program.trace_gate, Unbounded.interpretation_of_op_eq_and hop0,
          List.all_eq_true]
        constructor
        · intro hall h hh
          simp only [List.mem_range] at hh
          by_cases hwh : wire (ℓ' + 1) g h = true
          · obtain ⟨a, ha⟩ := hmem_ins_wire hws0 h hh hwh
            simp [hwh, ← ha, hall a]
          · simp [hwh]
        · intro hall a
          obtain ⟨h, hW, hwh, hev⟩ := hwire_ins hws0 a
          have := hall h (List.mem_range.2 hW)
          simp only [hwh, Bool.not_true, Bool.false_or] at this
          rw [hev, this]
      | or =>
        rw [hk] at hop0 hws0 hop1 hws1
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hop0 hws0 hop1 hws1
        rw [Program.trace_gate, Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop1]
        have hstep1 : (∃ a, C.program.trace Unbounded.interpretation x
            ((C.program.lines ⟨2 * ((ℓ' + 1) * W + g) + 1, h1⟩).wires a) = true) ↔
            C.program.trace Unbounded.interpretation x (.gate ⟨2 * ((ℓ' + 1) * W + g), h0⟩) =
              true := by
          constructor
          · rintro ⟨a, ha⟩
            have ha0 : a = ⟨0, by simp [hop1]⟩ := by
              have hlt := a.isLt; simp [hop1] at hlt; exact Fin.ext (by omega)
            rw [ha0, hslot1_wire hws1 (by simp [hop1])] at ha; exact ha
          · intro ht; exact ⟨⟨0, by simp [hop1]⟩,
            by rw [hslot1_wire hws1 (by simp [hop1])]; exact ht⟩
        rw [hstep1, Program.trace_gate, Unbounded.interpretation_of_op_eq_or hop0, List.any_eq_true]
        constructor
        · rintro ⟨a, ha⟩
          obtain ⟨h, hW, hwh, hev⟩ := hwire_ins hws0 a
          exact ⟨h, List.mem_range.2 hW, by simp [hwh, ← hev, ha]⟩
        · rintro ⟨h, hh, hcond⟩
          simp only [List.mem_range, Bool.and_eq_true] at hh hcond
          obtain ⟨a, ha⟩ := hmem_ins_wire hws0 h hh hcond.1
          exact ⟨a, by rw [ha, hcond.2]⟩
  refine ⟨C, hcode, hsz, hdepth, fun x i => ?_⟩
  have hiW : i.val < W := lt_of_lt_of_le i.isLt hm
  have hout_eq : (C.outputs i).toNat = n + 2 * (d * W + i.val) + 1 := by
    have h2 : C.code.2 = layeredOuts n d W m := congrArg Prod.snd hcode
    have := congrArg (fun l => l[i.val]?) h2
    simpa [Circuit.code, layeredOuts, i.isLt] using this
  have h1 : 2 * (d * W + i.val) + 1 < C.size := by
    rw [hsz]
    have : d * W + i.val < (d + 1) * W := by rw [Nat.add_mul, one_mul]; omega
    have hmul : (d + 1) * (W * 2) = 2 * ((d + 1) * W) := by ring
    omega
  have hout_wire : C.outputs i = .gate ⟨2 * (d * W + i.val) + 1, h1⟩ := by
    cases hw : C.outputs i with
    | input j => rw [hw, Wire.toNat_input] at hout_eq; omega
    | gate k =>
      rw [hw, Wire.toNat_gate] at hout_eq
      exact congrArg Wire.gate (Fin.ext (by dsimp only; omega))
  change C.program.trace Unbounded.interpretation x (C.outputs i) = _
  rw [hout_wire]
  exact heval_layer x d le_rfl i.val hiW h1

/-- Every logtime-uniform `AC0` many-one reduction is a `P`-uniform `AC0` many-one reduction. -/
theorem LogTimeUniformAC0Reducible.toPUniformAC0Reducible {α β : Type}
    {encA : α ↪ List Bool} {encB : β ↪ List Bool} {A : Set α} {B : Set β}
    (h : LogTimeUniformAC0Reducible encA encB A B) :
    PUniformAC0Reducible encA encB A B := by
  let : Finite LayerGateKind := finite_layerGateKind
  obtain ⟨d, c, width, outLen, kind, wire, hbd, hW_pt, hout_pt, hkind_pt, hwire_pt, hiff⟩ := h
  have hexC : ∀ n, ∃ C : Circuit Unbounded.signature n (outLen n),
      C.code = (layeredGates n d (width n) (kind n) (wire n),
        layeredOuts n d (width n) (outLen n)) ∧
      C.size = (d + 1) * (width n * 2) ∧
      C.depth ≤ 2 * d + 2 ∧
      ∀ (x : BitString n) (i : Fin (outLen n)), C.eval Unbounded.interpretation x i =
          evalLayeredDC (kind n) (wire n) (width n) (List.ofFn x) d i.val :=
    fun n => layeredCircuit_props n d (width n) (outLen n) (hbd n).2 (kind n) (wire n)
  choose C hC_code hC_sz hC_dep hC_ev using hexC
  let pPoly : Polynomial ℕ := Polynomial.C (2 * (d + 1)) * (Polynomial.X + Polynomial.C 2) ^ c
  refine ⟨2 * d + 2, outLen, C, pPoly, ?_, ?_, ?_⟩
  · -- Polynomial-time uniformity of `encodeUnboundedCircuit (C n)` from `1 ^ n`
    have hCodeEq : (fun n => encodeUnboundedCircuit (C n)) =
        fun n => ((n, outLen n), (layeredGates n d (width n) (kind n) (wire n),
            layeredOuts n d (width n) (outLen n))) := by
      funext n; simp only [encodeUnboundedCircuit_eq, hC_code n]
    rw [hCodeEq]
    have hnb : ComputableInPolyTime (fun n : ℕ => n) encUnary encNat :=
      ComputableInPolyTime.unary_to_binary
    have hW_bin : ComputableInPolyTime width encUnary encNat := hW_pt.comp hnb
    have hout_bin : ComputableInPolyTime outLen encUnary encNat := hout_pt.comp hnb
    have hbound_u : ComputableInPolyTime (fun n : ℕ => (n + 2) ^ c) encUnary encUnary :=
      (ComputableInPolyTime.unary_pow c).comp
        ((ComputableInPolyTime.id').unary_add' (.const 2))
    have hW_u : ComputableInPolyTime width encUnary encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hW_bin hbound_u (fun n => (hbd n).1)
    have hout_u : ComputableInPolyTime outLen encUnary encUnary :=
      ComputableInPolyTime.binary_to_unary_bounded hout_bin hbound_u
        (fun n => (hbd n).2.trans (hbd n).1)
    have hgates_pt : ComputableInPolyTime
        (fun n => layeredGates n d (width n) (kind n) (wire n))
        encUnary (encList (encPair Unbounded.encOp (encList encNat))) := by
      unfold layeredGates
      refine ComputableInPolyTime.flatMapConst (List.range (d + 1)) fun ℓ _ => ?_
      refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hW_u) ?_
      -- Input `(n, g)` encoded as `encPair encUnary encUnary`
      let encNG := encPair encUnary encUnary
      have hn_u : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) encNG encUnary :=
        ComputableInPolyTime.fst encUnary encUnary
      have hg_u : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) encNG encUnary :=
        ComputableInPolyTime.snd encUnary encUnary
      have hn_b : ComputableInPolyTime (fun q : ℕ × ℕ => q.1) encNG encNat :=
        ComputableInPolyTime.unary_to_binary.comp hn_u
      have hg_b : ComputableInPolyTime (fun q : ℕ × ℕ => q.2) encNG encNat :=
        ComputableInPolyTime.unary_to_binary.comp hg_u
      have hW_ng_u : ComputableInPolyTime (fun q : ℕ × ℕ => width q.1) encNG encUnary :=
        hW_u.comp hn_u
      have hW_ng_b : ComputableInPolyTime (fun q : ℕ × ℕ => width q.1) encNG encNat :=
        hW_bin.comp hn_u
      have hkind_ng : ComputableInPolyTime (fun q : ℕ × ℕ => kind q.1 ℓ q.2)
          encNG encLayerGateKind :=
        hkind_pt.comp ((hn_b.prod (.const ℓ)).prod hg_b)
      have hconstF : ComputableInPolyTime
          (fun _ : ℕ × ℕ => ([(Unbounded.Op.or 0, ([] : List ℕ)), (.or 0, [])] :
            List (Unbounded.Op × List ℕ)))
          encNG (encList (encPair Unbounded.encOp (encList encNat))) := .const _
      have hconstT : ComputableInPolyTime
          (fun _ : ℕ × ℕ => ([(Unbounded.Op.and 0, ([] : List ℕ)), (.and 0, [])] :
            List (Unbounded.Op × List ℕ)))
          encNG (encList (encPair Unbounded.encOp (encList encNat))) := .const _
      have hinputBranch : ComputableInPolyTime
          (fun q : ℕ × ℕ => if q.2 < q.1 then
            [(Unbounded.Op.or 1, [q.2]), (.or 1, [q.2])]
            else [(.or 0, []), (.or 0, [])])
          encNG (encList (encPair Unbounded.encOp (encList encNat))) := by
        have hlt : ComputableInPolyTime (fun q : ℕ × ℕ => decide (q.2 < q.1)) encNG encBool :=
          ComputableInPolyTime.binary_lt' hg_b hn_b
        have hgate : ComputableInPolyTime (fun q : ℕ × ℕ => (Unbounded.Op.or 1, [q.2]))
            encNG (encPair Unbounded.encOp (encList encNat)) :=
          (ComputableInPolyTime.const (Unbounded.Op.or 1)).prod (hg_b.cons' (.const []))
        have hpair : ComputableInPolyTime
            (fun q : ℕ × ℕ => [(Unbounded.Op.or 1, [q.2]), (.or 1, [q.2])])
            encNG (encList (encPair Unbounded.encOp (encList encNat))) :=
          hgate.cons' (hgate.cons' (.const []))
        simpa only [decide_eq_true_eq] using hlt.ite hpair hconstF
      cases ℓ with
      | zero =>
        let branch0 : LayerGateKind → (ℕ × ℕ) → List (Unbounded.Op × List ℕ) := fun k q =>
          match k with
          | .const false => [(.or 0, []), (.or 0, [])]
          | .const true  => [(.and 0, []), (.and 0, [])]
          | .input       => if q.2 < q.1 then [(.or 1, [q.2]), (.or 1, [q.2])]
                            else [(.or 0, []), (.or 0, [])]
          | _            => [(.or 0, []), (.or 0, [])]
        have hfc : ComputableInPolyTime (fun q : ℕ × ℕ => branch0 (kind q.1 0 q.2) q)
            encNG (encList (encPair Unbounded.encOp (encList encNat))) :=
          ComputableInPolyTime.finite_cases (branch := branch0) hkind_ng fun k => by
            cases k with
            | const b => cases b with | false => exact hconstF | true => exact hconstT
            | input => exact hinputBranch
            | _ => exact hconstF
        convert hfc using 1
        funext q; simp [layeredGatePair, branch0]
      | succ ℓ' =>
        let insFn (q : ℕ × ℕ) : List ℕ :=
          ((List.range (width q.1)).filter fun h => wire q.1 (ℓ' + 1) q.2 h).map
            fun h => q.1 + 2 * (ℓ' * width q.1 + h) + 1
        have hins_pt : ComputableInPolyTime insFn encNG (encList encNat) := by
          have hfilt : ComputableInPolyTime
              (fun q : ℕ × ℕ => (List.range (width q.1)).filter fun h => wire q.1 (ℓ' + 1) q.2 h)
              encNG (encList encUnary) := by
            refine ComputableInPolyTime.filterWithInput (ComputableInPolyTime.range.comp hW_ng_u) ?_
            have hq1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
                (encPair encNG encUnary) encNat :=
                  hn_b.comp (ComputableInPolyTime.fst encNG encUnary)
            have hq2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.2)
                (encPair encNG encUnary) encNat :=
                  hg_b.comp (ComputableInPolyTime.fst encNG encUnary)
            have hh : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
                (encPair encNG encUnary) encNat :=
              ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNG encUnary)
            exact hwire_pt.comp (((hq1.prod (.const (ℓ' + 1))).prod hq2).prod hh)
          refine ComputableInPolyTime.mapWithInput hfilt ?_
          have hq1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.1.1)
              (encPair encNG encUnary) encNat := hn_b.comp (ComputableInPolyTime.fst encNG encUnary)
          have hW1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => width p.1.1)
              (encPair encNG encUnary) encNat :=
                hW_ng_b.comp (ComputableInPolyTime.fst encNG encUnary)
          have hh : ComputableInPolyTime (fun p : (ℕ × ℕ) × ℕ => p.2)
              (encPair encNG encUnary) encNat :=
            ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encNG encUnary)
          exact (hq1.binary_add'
            ((ComputableInPolyTime.const 2).binary_mul'
              (((ComputableInPolyTime.const ℓ').binary_mul' hW1).binary_add' hh))).binary_add'
            (.const 1)
        have hinsLen_u : ComputableInPolyTime (fun q : ℕ × ℕ => (insFn q).length) encNG encUnary :=
          (ComputableInPolyTime.length_list encNat).comp hins_pt
        have hbase_b : ComputableInPolyTime
            (fun q : ℕ × ℕ => q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)) encNG encNat :=
          hn_b.binary_add' ((ComputableInPolyTime.const 2).binary_mul'
            (((ComputableInPolyTime.const (ℓ' + 1)).binary_mul' hW_ng_b).binary_add' hg_b))
        have hnotBranch : ComputableInPolyTime
            (fun q : ℕ × ℕ => [(Unbounded.Op.or (insFn q).length, insFn q),
              (.not, [q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)])])
            encNG (encList (encPair Unbounded.encOp (encList encNat))) :=
          ((Unbounded.computableInPolyTime_or.comp hinsLen_u).prod hins_pt).cons'
            (((ComputableInPolyTime.const Unbounded.Op.not).prod
              (hbase_b.cons' (.const []))).cons' (.const []))
        have handBranch : ComputableInPolyTime
            (fun q : ℕ × ℕ => [(Unbounded.Op.and (insFn q).length, insFn q),
              (.or 1, [q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)])])
            encNG (encList (encPair Unbounded.encOp (encList encNat))) :=
          ((Unbounded.computableInPolyTime_and.comp hinsLen_u).prod hins_pt).cons'
            (((ComputableInPolyTime.const (Unbounded.Op.or 1)).prod
              (hbase_b.cons' (.const []))).cons' (.const []))
        have horBranch : ComputableInPolyTime
            (fun q : ℕ × ℕ => [(Unbounded.Op.or (insFn q).length, insFn q),
              (.or 1, [q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)])])
            encNG (encList (encPair Unbounded.encOp (encList encNat))) :=
          ((Unbounded.computableInPolyTime_or.comp hinsLen_u).prod hins_pt).cons'
            (((ComputableInPolyTime.const (Unbounded.Op.or 1)).prod
              (hbase_b.cons' (.const []))).cons' (.const []))
        let branchS : LayerGateKind → (ℕ × ℕ) → List (Unbounded.Op × List ℕ) := fun k q =>
          match k with
          | .const false => [(.or 0, []), (.or 0, [])]
          | .const true  => [(.and 0, []), (.and 0, [])]
          | .input       => if q.2 < q.1 then [(.or 1, [q.2]), (.or 1, [q.2])]
                            else [(.or 0, []), (.or 0, [])]
          | .not         => [(.or (insFn q).length, insFn q),
                              (.not, [q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)])]
          | .and         => [(.and (insFn q).length, insFn q),
                              (.or 1, [q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)])]
          | .or          => [(.or (insFn q).length, insFn q),
                              (.or 1, [q.1 + 2 * ((ℓ' + 1) * width q.1 + q.2)])]
        have hfc : ComputableInPolyTime (fun q : ℕ × ℕ => branchS (kind q.1 (ℓ' + 1) q.2) q)
            encNG (encList (encPair Unbounded.encOp (encList encNat))) :=
          ComputableInPolyTime.finite_cases (branch := branchS) hkind_ng fun k => by
            cases k with
            | const b => cases b with | false => exact hconstF | true => exact hconstT
            | input => exact hinputBranch
            | not => exact hnotBranch
            | and => exact handBranch
            | or => exact horBranch
        convert hfc using 1
        funext q; simp [layeredGatePair, branchS, insFn]
    have houts_pt : ComputableInPolyTime
        (fun n => layeredOuts n d (width n) (outLen n)) encUnary (encList encNat) := by
      unfold layeredOuts
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hout_u) ?_
      have hn_b : ComputableInPolyTime (fun p : ℕ × ℕ => p.1) (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.fst encUnary encUnary)
      have hW_b : ComputableInPolyTime (fun p : ℕ × ℕ => width p.1)
          (encPair encUnary encUnary) encNat :=
        hW_bin.comp (ComputableInPolyTime.fst encUnary encUnary)
      have hi_b : ComputableInPolyTime (fun p : ℕ × ℕ => p.2) (encPair encUnary encUnary) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encUnary encUnary)
      exact (hn_b.binary_add'
        ((ComputableInPolyTime.const 2).binary_mul'
          (((ComputableInPolyTime.const d).binary_mul' hW_b).binary_add' hi_b))).binary_add'
        (.const 1)
    exact (hnb.prod hout_bin).prod (hgates_pt.prod houts_pt)
  · intro n
    have hpeval : pPoly.eval n = 2 * (d + 1) * (n + 2) ^ c := by
      simp [pPoly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X]
    refine ⟨hC_dep n, ?_, ?_⟩
    · rw [hC_sz n, hpeval]
      have hW := (hbd n).1
      calc (d + 1) * (width n * 2) = 2 * (d + 1) * width n := by ring
        _ ≤ 2 * (d + 1) * (n + 2) ^ c := Nat.mul_le_mul_left _ hW
    · rw [hpeval]
      have hle := (hbd n).2.trans (hbd n).1
      have h1 : 1 ≤ 2 * (d + 1) := by omega
      calc outLen n ≤ (n + 2) ^ c := hle
        _ = 1 * (n + 2) ^ c := by ring
        _ ≤ 2 * (d + 1) * (n + 2) ^ c := Nat.mul_le_mul_right _ h1
  · intro a
    rw [hiff a]
    have hofFn : List.ofFn ((C (encA a).length).eval Unbounded.interpretation
          (BitString.ofList (encA a).length (encA a))) =
        List.ofFn (fun i : Fin (outLen (encA a).length) =>
          evalLayeredDC (kind (encA a).length) (wire (encA a).length) (width (encA a).length)
            (encA a) d i.val) := by
      apply List.ext_getElem
      · simp
      · intro i hi1 hi2
        simp only [List.length_ofFn] at hi1
        simp only [List.getElem_ofFn, hC_ev (encA a).length
          (BitString.ofList (encA a).length (encA a)) ⟨i, hi1⟩]
        have hlist : List.ofFn (BitString.ofList (encA a).length (encA a)) = encA a := by
          apply List.ext_getElem
          · simp
          · intro j hj1 hj2
            simp [BitString.ofList, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2]
        rw [hlist]
    rw [hofFn]

/-- Logtime-uniform `AC0` hardness implies `P`-uniform `AC0` hardness. -/
theorem LogTimeUniformAC0Hard.toPUniformAC0Hard
    {C : ∀ {α : Type}, (α ↪ List Bool) → Set (Set α)} {β : Type}
    {encB : β ↪ List Bool} {B : Set β}
    (h : LogTimeUniformAC0Hard (@C) encB B) :
    PUniformAC0Hard (@C) encB B :=
  fun encA A hA => (h encA A hA).toPUniformAC0Reducible

end Papers.toc_v013a004
