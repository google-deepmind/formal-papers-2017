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

public import Papers.toc_v013a004.AC0PartitionTrees
public import Papers.toc_v013a004.AC0PartitionPolyTime
public import Papers.toc_v013a004.Defs
import CslibFrontier.Computability.Circuit.Boolean.Unbounded.Encoding
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Encoding.Basic
import CslibFrontier.Computability.Circuit.Program
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Finite
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fan-in-2 Compilation of Partition Trees to `NC0` Circuits (Section 4.2)

Compiles a list of constant-depth `PartitionTree Bool`s into a fan-in-at-most-2
`Circuit Unbounded.signature n m` of constant depth `≤ D + 2 + 2 ^ D` and linear size
`n + 2 + m * (2 ^ D * (D + 2))`, certified in deterministic polynomial time.

## Main definitions

* `Papers.«toc-v013a004».compilePTreesCode`: fan-in-2 `EncodedAC0Circuit` code for a list of
  `PartitionTree Bool`s of cube depth `≤ D`.

## Main results

* `Papers.«toc-v013a004».compilePTrees_spec`: existence, fan-in `≤ 2`, depth `≤ D + 2 + 2 ^ D`,
  size, and exact evaluation of the compiled `NC0` circuit.
* `Papers.«toc-v013a004».computableInPolyTime_compilePTreesCode`: `compilePTreesCode D` runs in
  polynomial time for every fixed constant `D`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity
open Turing Turing.MultiTapeTM

/-! ### Part 1: Fixed-Block Fan-in-2 Compilation of `PartitionTree Bool`s -/

/-- Wire index of literal `l` given `n` inputs and `n` negation gates `n .. 2*n - 1`. -/
@[expose] def litWire (n : ℕ) (l : Lit) : ℕ :=
  if l.2 then l.1 else n + l.1

/-- Number of fan-in-2 gates in the fixed block for a single `PartitionTree Bool` of cube
depth `≤ D`. -/
@[expose] def ptreeBlockSize (D : ℕ) : ℕ :=
  2 ^ D * (D + 1) + 2 ^ D

/-- Gates for cube slot `j` (length `D + 1`) at wire offset `cubeBase`. -/
@[expose] def cubeSlotGates (n D cubeBase : ℕ) (entry : Option (Clause × Bool)) :
    List (Unbounded.Op × List ℕ) :=
  match entry with
  | some (cube, true) =>
    (.and 0, []) :: (List.range D).map fun t =>
      match cube[t]? with
      | some l => (.and 2, [cubeBase + t, litWire n l])
      | none => (.and 2, [cubeBase + t, 2 * n + 1])
  | _ => List.replicate (D + 1) (.or 0, [])

/-- Gates for one `PartitionTree Bool` block (length `ptreeBlockSize D`) at wire offset `base`. -/
@[expose] def ptreeBlockGates (n D base : ℕ) (T : PartitionTree Bool) :
    List (Unbounded.Op × List ℕ) :=
  let S := 2 ^ D
  let cubeGates := (List.range S).flatMap fun j =>
    cubeSlotGates n D (base + j * (D + 1)) T[j]?
  let orBase := base + S * (D + 1)
  let orGates := (List.range S).map fun j =>
    let prev := if j == 0 then 2 * n else orBase + (j - 1)
    (.or 2, [prev, base + j * (D + 1) + D])
  cubeGates ++ orGates

/-- Full gate list of the fan-in-2 `NC0` circuit compiling `trees : List (PartitionTree Bool)` on
`n` input bits. -/
@[expose] def compilePTreesGates (n D : ℕ) (trees : List (PartitionTree Bool)) :
    List (Unbounded.Op × List ℕ) :=
  (((List.range n).map fun v => (.not, [v])) ++ [(.or 0, []), (.and 0, [])]) ++
  (List.range trees.length).flatMap fun i =>
    ptreeBlockGates n D (2 * n + 2 + i * ptreeBlockSize D) (trees.getD i [])

/-- Output wire indices of the fan-in-2 `NC0` circuit for `m` partition trees. -/
@[expose] def compilePTreesOuts (n D m : ℕ) : List ℕ :=
  (List.range m).map fun i =>
    2 * n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1)

/-- Full `EncodedAC0Circuit` representation of the compiled fan-in-2 `NC0` circuit. -/
@[expose] def compilePTreesCode (n D : ℕ) (trees : List (PartitionTree Bool)) :
    EncodedAC0Circuit :=
  ((n, trees.length), (compilePTreesGates n D trees, compilePTreesOuts n D trees.length))

theorem compilePTreesOuts_eq (n D m : ℕ) :
    compilePTreesOuts n D m = (List.range m).map fun i =>
      2 * n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1) := rfl

theorem compilePTreesCode_eq (n D : ℕ) (trees : List (PartitionTree Bool)) :
    compilePTreesCode n D trees =
      ((n, trees.length), (compilePTreesGates n D trees, compilePTreesOuts n D trees.length)) :=
  rfl

private theorem length_cubeSlotGates (n D cubeBase : ℕ) (entry : Option (Clause × Bool)) :
    (cubeSlotGates n D cubeBase entry).length = D + 1 := by
  cases entry with
  | none => simp [cubeSlotGates]
  | some p =>
    rcases p with ⟨cube, b⟩
    cases b <;> simp [cubeSlotGates]

private theorem length_flatMap_fixed {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) : (l.flatMap f).length = l.length * k := by
  induction l with
  | nil => simp
  | cons a ls ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons,
      hf a (List.mem_cons_self ..), ih (fun b hb => hf b (List.mem_cons_of_mem _ hb))]
    ring

private theorem getElem?_flatMap_fixed {α β : Type*} (l : List α) (f : α → List β) (k : ℕ)
    (hf : ∀ a ∈ l, (f a).length = k) {i j : ℕ} (hi : i < l.length) (hj : j < k) :
    (l.flatMap f)[i * k + j]? = (f l[i])[j]? := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a ls ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem?_append_left (by rw [hf a (List.mem_cons_self ..)]; exact hj)]
    | succ i' =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have ha : (f a).length = k := hf a (List.mem_cons_self ..)
      have hge : k ≤ (i' + 1) * k + j := by rw [Nat.add_mul, one_mul]; omega
      rw [List.getElem?_append_right (ha.symm ▸ hge), ha]
      have hsub : (i' + 1) * k + j - k = i' * k + j := by rw [Nat.add_mul, one_mul]; omega
      rw [hsub]
      exact ih (fun b hb => hf b (List.mem_cons_of_mem _ hb)) (by simp at hi; omega)

private theorem length_ptreeBlockGates (n D base : ℕ) (T : PartitionTree Bool) :
    (ptreeBlockGates n D base T).length = ptreeBlockSize D := by
  unfold ptreeBlockGates ptreeBlockSize
  rw [List.length_append, length_flatMap_fixed _ _ (D + 1) fun _ _ => length_cubeSlotGates ..]
  simp

theorem length_compilePTreesGates (n D : ℕ) (trees : List (PartitionTree Bool)) :
    (compilePTreesGates n D trees).length = n + 2 + trees.length * ptreeBlockSize D := by
  unfold compilePTreesGates
  rw [List.length_append, List.length_append,
    length_flatMap_fixed _ _ (ptreeBlockSize D) fun _ _ => length_ptreeBlockGates ..]
  simp

private theorem cubeSlotGates_valid (n D cubeBase : ℕ) (entry : Option (Clause × Bool))
    (hvars : ∀ cube b, entry = some (cube, b) → ∀ l ∈ cube, l.1 < n)
    (hbase : 2 * n + 2 ≤ cubeBase) :
    ∀ t (ht : t < D + 1),
      let g := (cubeSlotGates n D cubeBase entry)[t]'(by rw [length_cubeSlotGates]; exact ht)
      Unbounded.signature.Arity g.1 = g.2.length ∧
      Unbounded.signature.Arity g.1 ≤ 2 ∧
      ∀ w ∈ g.2, w < cubeBase + t := by
  intro t ht
  cases entry with
  | none =>
    simp [cubeSlotGates]
  | some p =>
    rcases p with ⟨cube, b⟩
    cases b with
    | false =>
      simp [cubeSlotGates]
    | true =>
      cases t with
      | zero =>
        simp [cubeSlotGates]
      | succ t' =>
        have ht' : t' < D := by omega
        simp only [cubeSlotGates, List.getElem_cons_succ, List.getElem_map, List.getElem_range]
        cases hct : cube[t']? with
        | none =>
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
            le_refl, true_and, List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl) <;> omega
        | some l =>
          have hl : l.1 < n := hvars cube true rfl l (List.mem_of_getElem? hct)
          have hlw : litWire n l < 2 * n := by
            unfold litWire; split_ifs <;> omega
          simp only [List.length_cons, List.length_nil, Nat.reduceAdd,
            le_refl, true_and, List.mem_cons, List.not_mem_nil, or_false]
          rintro w (rfl | rfl) <;> omega

private theorem compilePTreesGates_props (n D : ℕ) (trees : List (PartitionTree Bool))
    (hvars : ∀ T ∈ trees, ∀ p ∈ T, ∀ l ∈ p.1, l.1 < n) :
    Program.IsCodeFrom Unbounded.signature n 0 (compilePTreesGates n D trees) ∧
    ∀ idx (hidx : idx < (compilePTreesGates n D trees).length),
      Unbounded.signature.Arity (compilePTreesGates n D trees)[idx].1 ≤ 2 := by
  have hlen := length_compilePTreesGates n D trees
  have hboth : ∀ idx (hidx : idx < (compilePTreesGates n D trees).length),
      let g := (compilePTreesGates n D trees)[idx]
      Unbounded.signature.Arity g.1 = g.2.length ∧
      Unbounded.signature.Arity g.1 ≤ 2 ∧
      ∀ w ∈ g.2, w < n + idx := by
    intro idx hidx
    have hidx_len : idx < n + 2 + trees.length * ptreeBlockSize D := hlen ▸ hidx
    unfold compilePTreesGates at hidx ⊢
    by_cases hpre : idx < n + 2
    · rw [List.getElem_append_left (by simp; omega)]
      by_cases hn : idx < n
      · rw [List.getElem_append_left (by simp; omega)]
        simp only [List.getElem_map, List.getElem_range, List.length_singleton,
          true_and, List.mem_singleton]
        exact ⟨by decide, fun w hw => by subst hw; omega⟩
      · rw [List.getElem_append_right (by simp; omega)]
        have hr : idx - n = 0 ∨ idx - n = 1 := by omega
        rcases hr with h0 | h1
        · simp [h0]
        · simp [h1]
    · have hge : n + 2 ≤ idx := by omega
      rw [List.getElem_append_right (by simp; omega)]
      have hplen : (((List.range n).map fun v => (Unbounded.Op.not, [v])) ++
          [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])]).length = n + 2 := by simp
      simp only [hplen]
      set rel := idx - (n + 2)
      set B := ptreeBlockSize D
      have hBpos : 0 < B := by
        unfold B ptreeBlockSize
        have := Nat.one_le_two_pow (n := D)
        omega
      set i := rel / B
      set off := rel % B
      have hi : i < trees.length := by
        have : rel < trees.length * B := by omega
        exact (Nat.div_lt_iff_lt_mul hBpos).2 this
      have hoff : off < B := Nat.mod_lt rel hBpos
      have hrel_eq : i * B + off = rel := by
        have := Nat.div_add_mod rel B; rw [mul_comm] at this; exact this
      have hget_blk :
          ((List.range trees.length).flatMap fun i' =>
            ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' []))[rel]? =
          (ptreeBlockGates n D (2 * n + 2 + i * B) (trees.getD i []))[off]? := by
        have h := getElem?_flatMap_fixed (List.range trees.length)
          (fun i' => ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' []))
          B (fun _ _ => length_ptreeBlockGates ..) (i := i) (j := off) (by simp [hi]) hoff
        simpa [hrel_eq] using h
      have hrel_lt : rel < ((List.range trees.length).flatMap fun i' =>
          ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' [])).length := by
        rw [length_flatMap_fixed _ _ B fun _ _ => length_ptreeBlockGates ..]
        simp only [List.length_range]; omega
      have hget_eq : ((List.range trees.length).flatMap fun i' =>
          ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' []))[rel]'hrel_lt =
          (ptreeBlockGates n D (2 * n + 2 + i * B) (trees.getD i []))[off]'(by
            rw [length_ptreeBlockGates]; exact hoff) := by
        apply Option.some.inj
        rw [← List.getElem?_eq_getElem hrel_lt, hget_blk, List.getElem?_eq_getElem]
      change (fun g : Unbounded.Op × List ℕ =>
        Unbounded.signature.Arity g.1 = g.2.length ∧
        Unbounded.signature.Arity g.1 ≤ 2 ∧
        ∀ w ∈ g.2, w < n + idx)
        (((List.range trees.length).flatMap fun i' =>
          ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' []))[rel]'hrel_lt)
      rw [hget_eq]
      set base := 2 * n + 2 + i * B
      have hidx_wire : n + idx = base + off := by omega
      rw [hidx_wire]
      unfold ptreeBlockGates
      by_cases hcube : off < 2 ^ D * (D + 1)
      · have hclen : ((List.range (2 ^ D)).flatMap fun j =>
            cubeSlotGates n D (base + j * (D + 1)) (trees.getD i [])[j]?).length =
            2 ^ D * (D + 1) := by
          rw [length_flatMap_fixed _ _ (D + 1) fun _ _ => length_cubeSlotGates ..]; simp
        rw [List.getElem_append_left (hclen.symm ▸ hcube)]
        set j := off / (D + 1)
        set t := off % (D + 1)
        have hj : j < 2 ^ D := (Nat.div_lt_iff_lt_mul (Nat.succ_pos D)).2 hcube
        have ht : t < D + 1 := Nat.mod_lt off (Nat.succ_pos D)
        have hoff_eq : j * (D + 1) + t = off := by
          have := Nat.div_add_mod off (D + 1); rw [mul_comm] at this; exact this
        have hget_c : ((List.range (2 ^ D)).flatMap fun j' =>
            cubeSlotGates n D (base + j' * (D + 1)) (trees.getD i [])[j']?)[off]? =
            (cubeSlotGates n D (base + j * (D + 1)) (trees.getD i [])[j]?)[t]? := by
          have h := getElem?_flatMap_fixed (List.range (2 ^ D))
            (fun j' => cubeSlotGates n D (base + j' * (D + 1)) (trees.getD i [])[j']?)
            (D + 1) (fun _ _ => length_cubeSlotGates ..) (i := j) (j := t) (by simp [hj]) ht
          simpa [hoff_eq] using h
        have hceq : ((List.range (2 ^ D)).flatMap fun j' =>
            cubeSlotGates n D (base + j' * (D +
              1)) (trees.getD i [])[j']?)[off]'(hclen.symm ▸ hcube) =
            (cubeSlotGates n D (base + j * (D + 1)) (trees.getD i [])[j]?)[t]'(by
              rw [length_cubeSlotGates]; exact ht) := by
          apply Option.some.inj
          rw [← List.getElem?_eq_getElem, hget_c, List.getElem?_eq_getElem]
        rw [hceq]
        have hTmem : trees.getD i [] ∈ trees := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
          exact List.getElem_mem hi
        have hval := cubeSlotGates_valid n D (base + j * (D + 1)) (trees.getD i [])[j]?
          (fun cube b heq l hl => hvars _ hTmem (cube, b) (List.mem_of_getElem? heq) l hl)
          (by omega) t ht
        refine ⟨hval.1, hval.2.1, fun w hw => ?_⟩
        have := hval.2.2 w hw
        omega
      · have hclen : ((List.range (2 ^ D)).flatMap fun j =>
            cubeSlotGates n D (base + j * (D + 1)) (trees.getD i [])[j]?).length =
            2 ^ D * (D + 1) := by
          rw [length_flatMap_fixed _ _ (D + 1) fun _ _ => length_cubeSlotGates ..]; simp
        rw [List.getElem_append_right (by rw [hclen]; omega)]
        simp only [List.getElem_map, List.getElem_range]
        set j := off - 2 ^ D * (D + 1)
        have hj : j < 2 ^ D := by unfold B ptreeBlockSize at hoff; omega
        have hj_eq : off - ((List.range (2 ^ D)).flatMap fun j' =>
            cubeSlotGates n D (base + j' * (D + 1)) (trees.getD i [])[j']?).length = j := by
          rw [hclen]
        rw [hj_eq]
        refine ⟨by simp, by simp, fun w hw => ?_⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · split_ifs with h0
          · omega
          · simp only [beq_iff_eq] at h0
            omega
        · have h1 : j * (D + 1) + D < 2 ^ D * (D + 1) := by
            have : (j + 1) * (D + 1) ≤ 2 ^ D * (D + 1) :=
              Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
            rw [Nat.add_mul, one_mul] at this; omega
          omega
  refine ⟨Program.isCodeFrom_of_getElem fun idx hidx => ?_, fun idx hidx => (hboth idx hidx).2.1⟩
  obtain ⟨ha, _, hw⟩ := hboth idx hidx
  exact ⟨ha.symm, by simpa using hw⟩

private theorem trace_of_code_or0 {n g : ℕ} (P : Program Unbounded.signature n g)
    (x : BitString n) (k : Fin g) (hc : (P.lines k).code = (.or 0, [])) :
    P.trace Unbounded.interpretation x (.gate k) = false := by
  rw [Program.trace_gate]
  have hop : (P.lines k).op = .or 0 := congrArg Prod.fst hc
  rw [Bool.eq_false_iff]
  intro ht
  rw [Unbounded.interpretation_of_op_eq_or hop] at ht
  rcases ht with ⟨a, _⟩
  have hlt := a.isLt
  simp only [hop, Unbounded.signature, Unbounded.Op.arity] at hlt
  omega

private theorem trace_of_code_and0 {n g : ℕ} (P : Program Unbounded.signature n g)
    (x : BitString n) (k : Fin g) (hc : (P.lines k).code = (.and 0, [])) :
    P.trace Unbounded.interpretation x (.gate k) = true := by
  rw [Program.trace_gate]
  have hop : (P.lines k).op = .and 0 := congrArg Prod.fst hc
  rw [Unbounded.interpretation_of_op_eq_and hop]
  intro a
  have hlt := a.isLt
  simp only [hop, Unbounded.signature, Unbounded.Op.arity] at hlt
  omega

private theorem trace_of_code_not {n g : ℕ} (P : Program Unbounded.signature n g)
    (x : BitString n) (k : Fin g) (w : ℕ) (hc : (P.lines k).code = (.not, [w]))
    (hw : w < n + g) :
    P.trace Unbounded.interpretation x (.gate k) =
      !(P.trace Unbounded.interpretation x (Wire.ofNat w hw)) := by
  rw [Program.trace_gate]
  generalize hL : P.lines k = L at hc ⊢
  rcases L with ⟨op, wires⟩
  have hop : op = .not := congrArg Prod.fst hc
  subst hop
  have hws : List.ofFn (fun a => (wires a).toNat) = [w] := congrArg Prod.snd hc
  have h0_lt : 0 < Unbounded.signature.Arity Unbounded.Op.not := by decide
  have hw0 : (wires ⟨0, h0_lt⟩).toNat = w := by
    have := congrArg (fun l => l[0]?) hws
    simp only [List.getElem?_ofFn, h0_lt, ↓reduceDIte, List.getElem?_cons_zero,
      Option.some.injEq] at this
    exact this
  have hwire : wires ⟨0, h0_lt⟩ = Wire.ofNat w hw :=
    Wire.toNat_injective (by simp only [Wire.toNat_ofNat, hw0])
  simp only [Unbounded.interpretation]
  rw [show (0 : Fin (Unbounded.signature.Arity Unbounded.Op.not)) = ⟨0, h0_lt⟩ from rfl, hwire]

private theorem trace_of_code_and2 {n g : ℕ} (P : Program Unbounded.signature n g)
    (x : BitString n) (k : Fin g) (w₁ w₂ : ℕ) (hc : (P.lines k).code = (.and 2, [w₁, w₂]))
    (hw₁ : w₁ < n + g) (hw₂ : w₂ < n + g) :
    P.trace Unbounded.interpretation x (.gate k) =
      (P.trace Unbounded.interpretation x (Wire.ofNat w₁ hw₁) &&
       P.trace Unbounded.interpretation x (Wire.ofNat w₂ hw₂)) := by
  rw [Program.trace_gate]
  have hop : (P.lines k).op = .and 2 := congrArg Prod.fst hc
  have hws : List.ofFn (fun a => ((P.lines k).wires a).toNat) = [w₁, w₂] := congrArg Prod.snd hc
  have h0_lt : 0 < Unbounded.signature.Arity (P.lines k).op := by
    simp only [hop, Unbounded.signature, Unbounded.Op.arity]; omega
  have h1_lt : 1 < Unbounded.signature.Arity (P.lines k).op := by
    simp only [hop, Unbounded.signature, Unbounded.Op.arity]; omega
  have hw0 : ((P.lines k).wires ⟨0, h0_lt⟩).toNat = w₁ := by
    have := congrArg (fun l => l[0]?) hws
    simp only [List.getElem?_ofFn, h0_lt, ↓reduceDIte, List.getElem?_cons_zero,
      Option.some.injEq] at this
    exact this
  have hw1 : ((P.lines k).wires ⟨1, h1_lt⟩).toNat = w₂ := by
    have := congrArg (fun l => l[1]?) hws
    simp only [List.getElem?_ofFn, h1_lt, ↓reduceDIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at this
    exact this
  have hwr0 : (P.lines k).wires ⟨0, h0_lt⟩ = Wire.ofNat w₁ hw₁ :=
    Wire.toNat_injective (by simp [Wire.toNat_ofNat, hw0])
  have hwr1 : (P.lines k).wires ⟨1, h1_lt⟩ = Wire.ofNat w₂ hw₂ :=
    Wire.toNat_injective (by simp [Wire.toNat_ofNat, hw1])
  rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_and hop, Bool.and_eq_true]
  constructor
  · intro hall
    exact ⟨hwr0 ▸ hall ⟨0, h0_lt⟩, hwr1 ▸ hall ⟨1, h1_lt⟩⟩
  · rintro ⟨h1, h2⟩ a
    have ha : a.val = 0 ∨ a.val = 1 := by
      have := a.isLt; simp only [hop, Unbounded.signature, Unbounded.Op.arity] at this; omega
    rcases ha with ha0 | ha1
    · have : a = ⟨0, h0_lt⟩ := Fin.ext ha0; rw [this, hwr0]; exact h1
    · have : a = ⟨1, h1_lt⟩ := Fin.ext ha1; rw [this, hwr1]; exact h2

private theorem trace_of_code_or2 {n g : ℕ} (P : Program Unbounded.signature n g)
    (x : BitString n) (k : Fin g) (w₁ w₂ : ℕ) (hc : (P.lines k).code = (.or 2, [w₁, w₂]))
    (hw₁ : w₁ < n + g) (hw₂ : w₂ < n + g) :
    P.trace Unbounded.interpretation x (.gate k) =
      (P.trace Unbounded.interpretation x (Wire.ofNat w₁ hw₁) ||
       P.trace Unbounded.interpretation x (Wire.ofNat w₂ hw₂)) := by
  rw [Program.trace_gate]
  have hop : (P.lines k).op = .or 2 := congrArg Prod.fst hc
  have hws : List.ofFn (fun a => ((P.lines k).wires a).toNat) = [w₁, w₂] := congrArg Prod.snd hc
  have h0_lt : 0 < Unbounded.signature.Arity (P.lines k).op := by
    simp only [hop, Unbounded.signature, Unbounded.Op.arity]; omega
  have h1_lt : 1 < Unbounded.signature.Arity (P.lines k).op := by
    simp only [hop, Unbounded.signature, Unbounded.Op.arity]; omega
  have hw0 : ((P.lines k).wires ⟨0, h0_lt⟩).toNat = w₁ := by
    have := congrArg (fun l => l[0]?) hws
    simp only [List.getElem?_ofFn, h0_lt, ↓reduceDIte, List.getElem?_cons_zero,
      Option.some.injEq] at this
    exact this
  have hw1 : ((P.lines k).wires ⟨1, h1_lt⟩).toNat = w₂ := by
    have := congrArg (fun l => l[1]?) hws
    simp only [List.getElem?_ofFn, h1_lt, ↓reduceDIte, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.some.injEq] at this
    exact this
  have hwr0 : (P.lines k).wires ⟨0, h0_lt⟩ = Wire.ofNat w₁ hw₁ :=
    Wire.toNat_injective (by simp [Wire.toNat_ofNat, hw0])
  have hwr1 : (P.lines k).wires ⟨1, h1_lt⟩ = Wire.ofNat w₂ hw₂ :=
    Wire.toNat_injective (by simp [Wire.toNat_ofNat, hw1])
  rw [Bool.eq_iff_iff, Unbounded.interpretation_of_op_eq_or hop, Bool.or_eq_true]
  constructor
  · rintro ⟨a, ha⟩
    have hlt : a.val = 0 ∨ a.val = 1 := by
      have := a.isLt; simp only [hop, Unbounded.signature, Unbounded.Op.arity] at this; omega
    rcases hlt with ha0 | ha1
    · left; have : a = ⟨0, h0_lt⟩ := Fin.ext ha0; rw [this, hwr0] at ha; exact ha
    · right; have : a = ⟨1, h1_lt⟩ := Fin.ext ha1; rw [this, hwr1] at ha; exact ha
  · rintro (h1 | h2)
    · exact ⟨⟨0, h0_lt⟩, by rw [hwr0]; exact h1⟩
    · exact ⟨⟨1, h1_lt⟩, by rw [hwr1]; exact h2⟩

private theorem getElem_compilePTreesGates_neg {n D : ℕ} {trees : List (PartitionTree Bool)}
    {v : ℕ} (hv : v < n) (hidx : v < (compilePTreesGates n D trees).length) :
    (compilePTreesGates n D trees)[v]'hidx = (.not, [v]) := by
  unfold compilePTreesGates at hidx ⊢
  rw [List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega)]
  simp

private theorem getElem_compilePTreesGates_false {n D : ℕ} {trees : List (PartitionTree Bool)}
    (hidx : n < (compilePTreesGates n D trees).length) :
    (compilePTreesGates n D trees)[n]'hidx = (.or 0, []) := by
  unfold compilePTreesGates at hidx ⊢
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
  simp

private theorem getElem_compilePTreesGates_true {n D : ℕ} {trees : List (PartitionTree Bool)}
    (hidx : n + 1 < (compilePTreesGates n D trees).length) :
    (compilePTreesGates n D trees)[n + 1]'hidx = (.and 0, []) := by
  unfold compilePTreesGates at hidx ⊢
  rw [List.getElem_append_left (by simp), List.getElem_append_right (by simp)]
  simp

private theorem getElem_compilePTreesGates_cube {n D : ℕ} {trees : List (PartitionTree Bool)}
    {i j t : ℕ} (hi : i < trees.length) (hj : j < 2 ^ D) (ht : t < D + 1)
    (hidx : n + 2 + i * ptreeBlockSize D + j * (D + 1) +
      t < (compilePTreesGates n D trees).length) :
    (compilePTreesGates n D trees)[n + 2 + i * ptreeBlockSize D + j * (D + 1) + t]'hidx =
      (cubeSlotGates n D (2 * n + 2 + i * ptreeBlockSize D + j * (D + 1)) trees[i][j]?)[t]'(by
        rw [length_cubeSlotGates]; exact ht) := by
  unfold compilePTreesGates at hidx ⊢
  rw [List.getElem_append_right (by simp; omega)]
  have hplen : (((List.range n).map fun v => (Unbounded.Op.not, [v])) ++
      [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])]).length = n + 2 := by simp
  simp only [hplen]
  set B := ptreeBlockSize D
  set off := j * (D + 1) + t
  have hoff_lt_c : off < 2 ^ D * (D + 1) := by
    have : (j + 1) * (D + 1) ≤ 2 ^ D * (D + 1) := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
    rw [Nat.add_mul, one_mul] at this; omega
  have hoff_lt_B : off < B := by unfold B ptreeBlockSize; omega
  have hsub : n + 2 + i * B + j * (D + 1) + t - (n + 2) = i * B + off := by omega
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, hsub]
  rw [getElem?_flatMap_fixed (List.range trees.length)
    (fun i' => ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' []))
    B (fun _ _ => length_ptreeBlockGates ..) (by simp [hi]) hoff_lt_B]
  simp only [List.getElem_range]
  have hget_T : trees.getD i [] = trees[i] := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  rw [hget_T]
  unfold ptreeBlockGates
  rw [List.getElem?_append_left (by
    rw [length_flatMap_fixed _ _ (D +
      1) fun _ _ => length_cubeSlotGates ..]; simp only [List.length_range]; exact hoff_lt_c)]
  rw [getElem?_flatMap_fixed (List.range (2 ^ D))
    (fun j' => cubeSlotGates n D (2 * n + 2 + i * B + j' * (D + 1)) trees[i][j']?)
    (D + 1) (fun _ _ => length_cubeSlotGates ..) (by simp [hj]) ht]
  simp only [List.getElem_range]
  rw [List.getElem?_eq_getElem]

private theorem getElem_compilePTreesGates_or {n D : ℕ} {trees : List (PartitionTree Bool)}
    {i j : ℕ} (hi : i < trees.length) (hj : j < 2 ^ D)
    (hidx : n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + j <
      (compilePTreesGates n D trees).length) :
    (compilePTreesGates n D trees)[n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + j]'hidx =
      (.or 2,
        [if j == 0 then 2 * n else 2 * n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + (j - 1),
         2 * n + 2 + i * ptreeBlockSize D + j * (D + 1) + D]) := by
  unfold compilePTreesGates at hidx ⊢
  rw [List.getElem_append_right (by simp; omega)]
  have hplen : (((List.range n).map fun v => (Unbounded.Op.not, [v])) ++
      [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])]).length = n + 2 := by simp
  simp only [hplen]
  set B := ptreeBlockSize D
  set off := 2 ^ D * (D + 1) + j
  have hoff_lt_B : off < B := by unfold B ptreeBlockSize; omega
  have hsub : n + 2 + i * B + 2 ^ D * (D + 1) + j - (n + 2) = i * B + off := by omega
  apply Option.some.inj
  rw [← List.getElem?_eq_getElem, hsub]
  rw [getElem?_flatMap_fixed (List.range trees.length)
    (fun i' => ptreeBlockGates n D (2 * n + 2 + i' * B) (trees.getD i' []))
    B (fun _ _ => length_ptreeBlockGates ..) (by simp [hi]) hoff_lt_B]
  simp only [List.getElem_range]
  unfold ptreeBlockGates
  have hclen : ((List.range (2 ^ D)).flatMap fun j' =>
      cubeSlotGates n D (2 * n + 2 + i * B + j' * (D + 1)) (trees.getD i [])[j']?).length =
      2 ^ D * (D + 1) := by
    rw [length_flatMap_fixed _ _ (D + 1) fun _ _ => length_cubeSlotGates ..]; simp
  rw [List.getElem?_append_right (by omega), hclen]
  have hsub2 : off - 2 ^ D * (D + 1) = j := by omega
  rw [hsub2, List.getElem?_map, List.getElem?_range hj]
  rfl

/-- Main soundness theorem for compiling a list of valid `PartitionTree Bool`s into a fan-in-2
`NC0` circuit over `Unbounded.signature`. -/
theorem compilePTrees_spec (n D : ℕ) (trees : List (PartitionTree Bool))
    (hvalid : ∀ T ∈ trees, PTreeValid n D T) :
    let code := (compilePTreesGates n D trees, compilePTreesOuts n D trees.length)
    ∃ C : Circuit Unbounded.signature n trees.length,
      C.code = code ∧
      C.size = n + 2 + trees.length * ptreeBlockSize D ∧
      C.FanInAtMost 2 ∧
      C.depth ≤ D + 2 + 2 ^ D ∧
      ∀ (x : BitString n) (i : Fin trees.length),
        C.eval Unbounded.interpretation x i =
          evalPTree (fun v => if h : v < n then x ⟨v, h⟩ else false) trees[i] := by
  intro code
  have hvars : ∀ T ∈ trees, ∀ p ∈ T, ∀ l ∈ p.1, l.1 < n :=
    fun T hT p hp l hl => ((hvalid T hT).2.2 p hp).2.2 l hl
  obtain ⟨hcodeFrom, hfan⟩ := compilePTreesGates_props n D trees hvars
  have hlen := length_compilePTreesGates n D trees
  have hsome : (Circuit.ofCode n trees.length code :
      Option (Circuit Unbounded.signature n trees.length)).isSome := by
    rw [Circuit.isSome_ofCode_iff]
    refine ⟨hcodeFrom, by simp [code, compilePTreesOuts], fun w hw => ?_⟩
    simp only [code, compilePTreesOuts, List.mem_map, List.mem_range] at hw
    rcases hw with ⟨i, hi, rfl⟩
    rw [hlen]
    have h1 : (i + 1) * ptreeBlockSize D ≤ trees.length * ptreeBlockSize D :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)
    have h2 : ptreeBlockSize D = 2 ^ D * (D + 1) + 2 ^ D := rfl
    have h3 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
    rw [Nat.add_mul, one_mul] at h1
    omega
  obtain ⟨C, hC_some⟩ := Option.isSome_iff_exists.1 hsome
  have hcode : C.code = code := Circuit.code_of_ofCode_eq_some hC_some
  have hsz : C.size = n + 2 + trees.length * ptreeBlockSize D := by
    rw [← Circuit.length_code_fst, hcode, hlen]
  have hprog_code : C.program.code = compilePTreesGates n D trees := congrArg Prod.fst hcode
  have hline_code : ∀ (idx : ℕ) (hidx : idx < C.size),
      (C.program.lines ⟨idx, hidx⟩).code =
        (compilePTreesGates n D trees)[idx]'(hlen.symm ▸ (hsz ▸ hidx)) := by
    intro idx hidx
    have h1 : C.program.code[idx]? = some (C.program.lines ⟨idx, hidx⟩).code := by
      simp [Program.code_eq_ofFn_lines, hidx]
    rw [hprog_code, List.getElem?_eq_getElem (hlen.symm ▸ (hsz ▸ hidx))] at h1
    exact (Option.some.inj h1).symm
  have hfanC : C.FanInAtMost 2 := by
    change C.program.FanInAtMost 2
    rw [Program.fanInAtMost_iff]
    intro k
    have hc := hline_code k.val k.isLt
    have hop : (C.program.lines k).op =
        ((compilePTreesGates n D trees)[k.val]'(hlen.symm ▸ (hsz ▸ k.isLt))).1 :=
      congrArg Prod.fst hc
    rw [hop]
    exact hfan k.val (hlen.symm ▸ (hsz ▸ k.isLt))
  -- Depth bounds: prefix gates have depth ≤ 1, cube gates ≤ t + 1, OR gates ≤ D + 2 + j
  have hdep_pref : ∀ idx (hidx : idx < C.size), idx < n + 2 →
      C.program.depths ⟨idx, hidx⟩ ≤ 1 := by
    intro idx hidx hlt
    rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
    intro a
    have hw_mem : ((C.program.lines ⟨idx, hidx⟩).wires a).toNat ∈
        ((compilePTreesGates n D trees)[idx]'(hlen.symm ▸ (hsz ▸ hidx))).2 := by
      rw [← congrArg Prod.snd (hline_code idx hidx), Line.code]
      exact List.mem_ofFn.2 ⟨a, rfl⟩
    have hlt_n : ((C.program.lines ⟨idx, hidx⟩).wires a).toNat < n := by
      by_cases hn : idx < n
      · rw [getElem_compilePTreesGates_neg hn] at hw_mem
        simp only [List.mem_singleton] at hw_mem; omega
      · rcases (by omega : idx = n ∨ idx = n + 1) with rfl | rfl
        · rw [getElem_compilePTreesGates_false] at hw_mem; simp at hw_mem
        · rw [getElem_compilePTreesGates_true] at hw_mem; simp at hw_mem
    cases hw : (C.program.lines ⟨idx, hidx⟩).wires a with
    | input v => simp
    | gate k => rw [hw, Wire.toNat_gate] at hlt_n; omega
  have hdep_cube : ∀ i (hi : i < trees.length) j (hj : j < 2 ^ D) t (ht : t < D + 1)
      (hidx : n + 2 + i * ptreeBlockSize D + j * (D + 1) + t < C.size),
      C.program.depths ⟨n + 2 + i * ptreeBlockSize D + j * (D + 1) + t, hidx⟩ ≤ t + 2 := by
    intro i hi j hj t
    induction t with
    | zero =>
      intro ht hidx
      rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
      intro a
      have hw_mem : ((C.program.lines ⟨_, hidx⟩).wires a).toNat ∈
          ((compilePTreesGates n D trees)[n + 2 + i * ptreeBlockSize D + j * (D + 1) + 0]'(
            hlen.symm ▸ (hsz ▸ hidx))).2 := by
        rw [← congrArg Prod.snd (hline_code _ hidx), Line.code]
        exact List.mem_ofFn.2 ⟨a, rfl⟩
      rw [getElem_compilePTreesGates_cube hi hj ht] at hw_mem
      cases hget : trees[i][j]? with
      | none => simp [hget, cubeSlotGates] at hw_mem
      | some p =>
        rcases p with ⟨cube, b⟩
        cases b <;> simp [hget, cubeSlotGates] at hw_mem
    | succ t' ih =>
      intro ht hidx
      rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
      intro a
      have hw_mem : ((C.program.lines ⟨_, hidx⟩).wires a).toNat ∈
          ((compilePTreesGates n D trees)[n + 2 + i * ptreeBlockSize D + j * (D + 1) + (t' + 1)]'(
            hlen.symm ▸ (hsz ▸ hidx))).2 := by
        rw [← congrArg Prod.snd (hline_code _ hidx), Line.code]
        exact List.mem_ofFn.2 ⟨a, rfl⟩
      rw [getElem_compilePTreesGates_cube hi hj ht] at hw_mem
      cases hw : (C.program.lines ⟨_, hidx⟩).wires a with
      | input v => simp
      | gate k =>
        simp only [Program.wireDepths_gateWire]
        rw [hw, Wire.toNat_gate] at hw_mem
        have hk_cases : k.val < n + 2 ∨
          k.val = n + 2 + i * ptreeBlockSize D + j * (D + 1) + t' := by
          cases hget : trees[i][j]? with
          | none => simp [hget, cubeSlotGates] at hw_mem
          | some p =>
            rcases p with ⟨cube, b⟩
            cases b with
            | false => simp [hget, cubeSlotGates] at hw_mem
            | true =>
              simp only [hget, cubeSlotGates, List.getElem_cons_succ, List.getElem_map,
                List.getElem_range] at hw_mem
              cases hct : cube[t']? with
              | none =>
                simp only [hct, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
                rcases hw_mem with h1 | h2 <;> omega
              | some l =>
                have hl := hvars trees[i] (List.getElem_mem hi) (cube, true)
                  (List.mem_of_getElem? hget) l (List.mem_of_getElem? hct)
                have hlw : litWire n l < 2 * n := by unfold litWire; split_ifs <;> omega
                simp only [hct, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
                rcases hw_mem with h1 | h2 <;> omega
        rcases hk_cases with hlt | heq
        · exact (hdep_pref k.val k.isLt hlt).trans (by omega)
        · have hk_fin : k = ⟨n + 2 + i * ptreeBlockSize D + j * (D + 1) + t', by omega⟩ :=
            Fin.ext heq
          rw [hk_fin]
          exact ih (by omega) (by omega)
  have hdep_or : ∀ i (hi : i < trees.length) j (hj : j < 2 ^ D)
      (hidx : n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + j < C.size),
      C.program.depths ⟨n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + j, hidx⟩ ≤ D + 3 + j := by
    intro i hi j
    induction j with
    | zero =>
      intro hj hidx
      rw [Program.depths_eq_depth_lines, Line.depth_le_add_one_iff]
      intro a
      have hw_mem : ((C.program.lines ⟨_, hidx⟩).wires a).toNat ∈
          ((compilePTreesGates n D trees)[n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + 0]'(
            hlen.symm ▸ (hsz ▸ hidx))).2 := by
        rw [← congrArg Prod.snd (hline_code _ hidx), Line.code]
        exact List.mem_ofFn.2 ⟨a, rfl⟩
      rw [getElem_compilePTreesGates_or hi hj] at hw_mem
      cases hw : (C.program.lines ⟨_, hidx⟩).wires a with
      | input v => simp
      | gate k =>
        simp only [Program.wireDepths_gateWire]
        rw [hw, Wire.toNat_gate] at hw_mem
        simp only [beq_self_eq_true, ↓reduceIte, zero_mul, Nat.add_zero, List.mem_cons,
          List.not_mem_nil, or_false] at hw_mem
        rcases hw_mem with h1 | h2
        · exact (hdep_pref k.val k.isLt (by omega)).trans (by omega)
        · have hk_fin : k = ⟨n + 2 + i * ptreeBlockSize D + 0 * (D + 1) + D, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hk_fin]
          exact hdep_cube i hi 0 hj D (by omega) (by omega)
    | succ j' ih =>
      intro hj hidx
      rw [Program.depths_eq_depth_lines, ← Nat.add_assoc (D + 3) j' 1, Line.depth_le_add_one_iff]
      intro a
      have hw_mem : ((C.program.lines ⟨_, hidx⟩).wires a).toNat ∈
          ((compilePTreesGates n D trees)[
            n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + (j' + 1)]'(
            hlen.symm ▸ (hsz ▸ hidx))).2 := by
        rw [← congrArg Prod.snd (hline_code _ hidx), Line.code]
        exact List.mem_ofFn.2 ⟨a, rfl⟩
      rw [getElem_compilePTreesGates_or hi hj] at hw_mem
      cases hw : (C.program.lines ⟨_, hidx⟩).wires a with
      | input v => simp
      | gate k =>
        simp only [Program.wireDepths_gateWire]
        rw [hw, Wire.toNat_gate] at hw_mem
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
          Nat.add_sub_cancel, List.mem_cons, List.not_mem_nil, or_false] at hw_mem
        rcases hw_mem with h1 | h2
        · have hk_fin : k = ⟨n + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + j', by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hk_fin]
          exact ih (by omega) (by omega)
        · have hk_fin : k = ⟨n + 2 + i * ptreeBlockSize D + (j' + 1) * (D + 1) + D, by omega⟩ :=
            Fin.ext (by dsimp only; omega)
          rw [hk_fin]
          exact (hdep_cube i hi (j' + 1) hj D (by omega) (by omega)).trans (by omega)
  have hdepthC : C.depth ≤ D + 2 + 2 ^ D := by
    rw [← Circuit.depthWith_one, Circuit.depthWith_le_iff]
    intro i
    have hout_eq : (C.outputs i).toNat =
        2 * n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1) := by
      have h2 := congrArg Prod.snd hcode
      have h3 : (List.ofFn fun j => (C.outputs j).toNat)[i.val]? =
          (compilePTreesOuts n D trees.length)[i.val]? := congrArg (fun l => l[i.val]?) h2
      simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, compilePTreesOuts, List.getElem?_map,
        List.getElem?_range, Option.map_some, Option.some.injEq] at h3
      exact h3
    cases hwo : C.outputs i with
    | input v => simp [Program.wireDepthsWith]
    | gate k =>
      rw [hwo, Wire.toNat_gate] at hout_eq
      have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
      have hk_fin : k = ⟨n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1),
          by omega⟩ := Fin.ext (by dsimp only; omega)
      simp only [Program.wireDepthsWith_one, Program.wireDepths_gateWire, hk_fin]
      exact (hdep_or i.val i.isLt (2 ^ D - 1) (by omega) (by omega)).trans (by omega)
  -- Evaluation correctness
  refine ⟨C, hcode, hsz, hfanC, hdepthC, fun x i => ?_⟩
  set xNat : ℕ → Bool := fun v => if h : v < n then x ⟨v, h⟩ else false
  have htr_in (v : ℕ) (hv : v < n) :
      C.program.trace Unbounded.interpretation x (Wire.ofNat v (by omega)) = x ⟨v, hv⟩ := by
    have hweq : Wire.ofNat v (show v < n + C.size by omega) = .input ⟨v, hv⟩ :=
      Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_input])
    rw [hweq, Program.trace_input]
  have htr_neg (v : ℕ) (hv : v < n) :
      C.program.trace Unbounded.interpretation x (Wire.ofNat (n + v) (by omega)) =
        !(x ⟨v, hv⟩) := by
    have hlt : v < C.size := by omega
    have hweq : Wire.ofNat (n + v) (show n + v < n + C.size by omega) = .gate ⟨v, hlt⟩ :=
      Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate])
    rw [hweq, trace_of_code_not C.program x ⟨v, hlt⟩ v
      ((hline_code v hlt).trans (getElem_compilePTreesGates_neg hv _)) (by omega), htr_in v hv]
  have htr_lit (l : Lit) (hl : l.1 < n) :
      C.program.trace Unbounded.interpretation x (Wire.ofNat (litWire n l) (by
        unfold litWire; split_ifs <;> omega)) = (xNat l.1 == l.2) := by
    rcases l with ⟨v, b⟩
    cases b
    · simp only [litWire, Bool.false_eq_true, ↓reduceIte, xNat, hl, ↓reduceDIte, htr_neg v hl]
      cases x ⟨v, hl⟩ <;> rfl
    · simp only [litWire, ↓reduceIte, xNat, hl, ↓reduceDIte, htr_in v hl]
      cases x ⟨v, hl⟩ <;> rfl
  have htr_false : C.program.trace Unbounded.interpretation x (Wire.ofNat (2 * n) (by omega)) =
    false := by
    have hlt : n < C.size := by omega
    have hweq : Wire.ofNat (2 * n) (show 2 * n < n + C.size by omega) = .gate ⟨n, hlt⟩ :=
      Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate]; omega)
    rw [hweq]
    exact trace_of_code_or0 C.program x ⟨n, hlt⟩
      ((hline_code n hlt).trans (getElem_compilePTreesGates_false _))
  have htr_true : C.program.trace Unbounded.interpretation x (Wire.ofNat (2 * n + 1) (by omega)) =
    true := by
    have hlt : n + 1 < C.size := by omega
    have hweq : Wire.ofNat (2 * n + 1) (show 2 * n + 1 < n + C.size by omega) =
      .gate ⟨n + 1, hlt⟩ :=
      Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate]; omega)
    rw [hweq]
    exact trace_of_code_and0 C.program x ⟨n + 1, hlt⟩
      ((hline_code (n + 1) hlt).trans (getElem_compilePTreesGates_true _))
  have htr_cube (j : ℕ) (hj : j < 2 ^ D) :
      ∀ t (ht : t < D + 1),
        let idx := n + 2 + i.val * ptreeBlockSize D + j * (D + 1) + t
        have hidx : idx < C.size := by
          have h1 : (i.val + 1) * ptreeBlockSize D ≤ trees.length * ptreeBlockSize D :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
          have h2 : (j + 1) * (D + 1) ≤ 2 ^ D * (D + 1) :=
            Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
          have h3 : ptreeBlockSize D = 2 ^ D * (D + 1) + 2 ^ D := rfl
          rw [Nat.add_mul, one_mul] at h1 h2; omega
        C.program.trace Unbounded.interpretation x (.gate ⟨idx, hidx⟩) =
          match trees[i.val][j]? with
          | some (cube, true) => evalCube xNat (cube.take t)
          | _ => false := by
    intro t
    induction t with
    | zero =>
      intro ht idx hidx
      have hcode_c := (hline_code idx hidx).trans (getElem_compilePTreesGates_cube i.isLt hj ht _)
      cases hget : trees[i.val][j]? with
      | none =>
        rw [hget] at hcode_c
        exact trace_of_code_or0 C.program x ⟨idx, hidx⟩ hcode_c
      | some p =>
        rcases p with ⟨cube, b⟩
        cases b with
        | false =>
          rw [hget] at hcode_c
          exact trace_of_code_or0 C.program x ⟨idx, hidx⟩ hcode_c
        | true =>
          rw [hget] at hcode_c
          simpa [evalCube_eq] using trace_of_code_and0 C.program x ⟨idx, hidx⟩ hcode_c
    | succ t' ih =>
      intro ht idx hidx
      have hcode_c := (hline_code idx hidx).trans (getElem_compilePTreesGates_cube i.isLt hj ht _)
      cases hget : trees[i.val][j]? with
      | none =>
        rw [hget] at hcode_c
        simp only [cubeSlotGates, List.getElem_replicate] at hcode_c
        exact trace_of_code_or0 C.program x ⟨idx, hidx⟩ hcode_c
      | some p =>
        rcases p with ⟨cube, b⟩
        cases b with
        | false =>
          rw [hget] at hcode_c
          simp only [cubeSlotGates, List.getElem_replicate] at hcode_c
          exact trace_of_code_or0 C.program x ⟨idx, hidx⟩ hcode_c
        | true =>
          rw [hget] at hcode_c
          simp only [cubeSlotGates, List.getElem_cons_succ, List.getElem_map,
            List.getElem_range] at hcode_c
          have hprev_lt : n + 2 + i.val * ptreeBlockSize D + j * (D + 1) + t' < C.size := by omega
          have hprev_w : Wire.ofNat (2 * n + 2 + i.val * ptreeBlockSize D + j * (D + 1) + t')
              (show 2 * n + 2 + i.val * ptreeBlockSize D + j * (D + 1) + t' < n + C.size by omega) =
              .gate ⟨n + 2 + i.val * ptreeBlockSize D + j * (D + 1) + t', hprev_lt⟩ :=
            Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate]; omega)
          have hih := ih (by omega)
          rw [hget] at hih
          cases hct : cube[t']? with
          | none =>
            rw [hct] at hcode_c
            rw [trace_of_code_and2 C.program x ⟨idx, hidx⟩ _ _ hcode_c (by omega) (by omega),
              hprev_w, hih, htr_true, Bool.and_true]
            dsimp only
            have hle : cube.length ≤ t' := by
              by_contra hlt; push Not at hlt
              rw [List.getElem?_eq_getElem hlt] at hct; cases hct
            rw [List.take_of_length_le (hle.trans (Nat.le_succ t')), List.take_of_length_le hle]
          | some l =>
            rw [hct] at hcode_c
            have hl : l.1 < n := hvars trees[i.val] (List.getElem_mem i.isLt) (cube, true)
              (List.mem_of_getElem? hget) l (List.mem_of_getElem? hct)
            have hlw : litWire n l < 2 * n := by unfold litWire; split_ifs <;> omega
            rw [trace_of_code_and2 C.program x ⟨idx, hidx⟩ _ _ hcode_c (by omega) (by omega),
              hprev_w, hih, htr_lit l hl]
            dsimp only
            have htk : cube.take (t' + 1) = cube.take t' ++ [l] := by
              rw [List.take_add_one, hct, Option.toList_some]
            rw [htk]; simp [evalCube_eq]
  have htr_or : ∀ j (hj : j < 2 ^ D),
      let idx := n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + j
      have hidx : idx < C.size := by
        have h1 : (i.val + 1) * ptreeBlockSize D ≤ trees.length * ptreeBlockSize D :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
        have h3 : ptreeBlockSize D = 2 ^ D * (D + 1) + 2 ^ D := rfl
        rw [Nat.add_mul, one_mul] at h1; omega
      C.program.trace Unbounded.interpretation x (.gate ⟨idx, hidx⟩) =
        evalPTree xNat (trees[i.val].take (j + 1)) := by
    intro j
    induction j with
    | zero =>
      intro hj idx hidx
      have hcode_o := (hline_code idx hidx).trans (getElem_compilePTreesGates_or i.isLt hj _)
      simp only [beq_self_eq_true, ↓reduceIte, zero_mul, Nat.add_zero] at hcode_o
      have hc_lt : n + 2 + i.val * ptreeBlockSize D + 0 * (D + 1) + D < C.size := by
        have h1 : (i.val + 1) * ptreeBlockSize D ≤ trees.length * ptreeBlockSize D :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
        have h2 : 1 * (D + 1) ≤ 2 ^ D * (D + 1) :=
          Nat.mul_le_mul_right _ Nat.one_le_two_pow
        have h3 : ptreeBlockSize D = 2 ^ D * (D + 1) + 2 ^ D := rfl
        rw [Nat.add_mul, one_mul] at h1; omega
      have hcw : Wire.ofNat (2 * n + 2 + i.val * ptreeBlockSize D + D)
          (show 2 * n + 2 + i.val * ptreeBlockSize D + D < n + C.size by omega) =
          .gate ⟨n + 2 + i.val * ptreeBlockSize D + 0 * (D + 1) + D, hc_lt⟩ :=
        Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate]; omega)
      rw [trace_of_code_or2 C.program x ⟨idx, hidx⟩ _ _ hcode_o (by omega) (by omega),
        htr_false, Bool.false_or, hcw, htr_cube 0 hj D (by omega)]
      cases hget : trees[i.val][0]? with
      | none =>
        have hnil : trees[i.val] = [] := by
          cases hT : trees[i.val] with
          | nil => rfl
          | cons a as => simp [hT] at hget
        simp [hnil, evalPTree_eq]
      | some p =>
        rcases p with ⟨cube, b⟩
        have htk : trees[i.val].take 1 = [(cube, b)] := by
          rw [List.take_add_one, List.take_zero, List.nil_append, hget, Option.toList_some]
        rw [htk]
        have hclen : cube.length ≤ D :=
          ((hvalid trees[i.val] (List.getElem_mem i.isLt)).2.2 (cube, b)
            (List.mem_of_getElem? hget)).2.1
        cases b <;> simp [evalPTree_eq, List.take_of_length_le hclen]
    | succ j' ih =>
      intro hj idx hidx
      have hcode_o := (hline_code idx hidx).trans (getElem_compilePTreesGates_or i.isLt hj _)
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, beq_iff_eq, ↓reduceIte,
        Nat.add_sub_cancel] at hcode_o
      have hp_lt : n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + j' < C.size := by omega
      have hpw : Wire.ofNat (2 * n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + j')
          (show 2 * n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + j' < n +
            C.size by omega) =
          .gate ⟨n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + j', hp_lt⟩ :=
        Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate]; omega)
      have hc_lt : n + 2 + i.val * ptreeBlockSize D + (j' + 1) * (D + 1) + D < C.size := by
        have h1 : (i.val + 1) * ptreeBlockSize D ≤ trees.length * ptreeBlockSize D :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
        have h2 : (j' + 1 + 1) * (D + 1) ≤ 2 ^ D * (D + 1) :=
          Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hj)
        have h3 : ptreeBlockSize D = 2 ^ D * (D + 1) + 2 ^ D := rfl
        rw [Nat.add_mul, one_mul] at h1 h2; omega
      have hcw : Wire.ofNat (2 * n + 2 + i.val * ptreeBlockSize D + (j' + 1) * (D + 1) + D)
          (show 2 * n + 2 + i.val * ptreeBlockSize D + (j' + 1) * (D + 1) + D < n +
            C.size by omega) =
          .gate ⟨n + 2 + i.val * ptreeBlockSize D + (j' + 1) * (D + 1) + D, hc_lt⟩ :=
        Wire.toNat_injective (by simp [Wire.toNat_ofNat, Wire.toNat_gate]; omega)
      rw [trace_of_code_or2 C.program x ⟨idx, hidx⟩ _ _ hcode_o (by omega) (by omega),
        hpw, ih (by omega), hcw, htr_cube (j' + 1) hj D (by omega)]
      conv_rhs => rw [List.take_add_one]
      cases hget : trees[i.val][j' + 1]? with
      | none => simp [evalPTree_eq]
      | some p =>
        rcases p with ⟨cube, b⟩
        have hclen : cube.length ≤ D :=
          ((hvalid trees[i.val] (List.getElem_mem i.isLt)).2.2 (cube, b)
            (List.mem_of_getElem? hget)).2.1
        cases b <;> simp [evalPTree_eq, List.take_of_length_le hclen]
  -- Evaluate output wire `C.outputs i`
  change C.program.trace Unbounded.interpretation x (C.outputs i) = _
  have hout_eq : (C.outputs i).toNat =
      2 * n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1) := by
    have h2 := congrArg Prod.snd hcode
    have h3 : (List.ofFn fun j => (C.outputs j).toNat)[i.val]? =
        (compilePTreesOuts n D trees.length)[i.val]? := congrArg (fun l => l[i.val]?) h2
    simp only [List.getElem?_ofFn, i.isLt, ↓reduceDIte, compilePTreesOuts, List.getElem?_map,
      List.getElem?_range, Option.map_some, Option.some.injEq] at h3
    exact h3
  have h1 : 1 ≤ 2 ^ D := Nat.one_le_two_pow
  have hidx_out : n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1) < C.size := by
    have h2 : (i.val + 1) * ptreeBlockSize D ≤ trees.length * ptreeBlockSize D :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    have h3 : ptreeBlockSize D = 2 ^ D * (D + 1) + 2 ^ D := rfl
    rw [Nat.add_mul, one_mul] at h2; omega
  have hwo : C.outputs i = .gate ⟨n + 2 + i.val * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1),
      hidx_out⟩ :=
    Wire.toNat_injective (by simp [Wire.toNat_gate, hout_eq]; omega)
  rw [hwo, htr_or (2 ^ D - 1) (by omega)]
  have htake_all : trees[i.val].take (2 ^ D - 1 + 1) = trees[i.val] :=
    List.take_of_length_le (by have := (hvalid trees[i.val] (List.getElem_mem i.isLt)).2.1; omega)
  rw [htake_all]
  rfl

/-! ### Part 3: Polynomial-Time Certification of `compilePTreesCode` -/

private theorem computableInPolyTime_cubeSlotGates (D : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Option (Clause × Bool) => cubeSlotGates p.1.1 D p.1.2 p.2)
      (encPair (encPair encNat encNat) (encOption (encPair encClause encBool)))
      (encList (encPair Unbounded.encOp (encList encNat))) := by
  set encG := encPair Unbounded.encOp (encList encNat)
  set encE := encOption (encPair encClause encBool)
  set encIn := encPair (encPair encNat encNat) encE
  have hn := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.fst (encPair encNat encNat) encE)
  have hbase := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.fst (encPair encNat encNat) encE)
  have hent := ComputableInPolyTime.snd (encPair encNat encNat) encE
  have hisSome : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Option (Clause × Bool) =>
        match p.2 with | some (_, true) => true | _ => false)
      encIn encBool := by
    have h1 := ComputableInPolyTime.optionIsSome hent
    have h2 := (ComputableInPolyTime.snd encClause encBool).comp
      (ComputableInPolyTime.optionGetDWithInput hent (ComputableInPolyTime.const ([], false)))
    refine (h1.bool_and' h2).of_enc_eq fun p => ?_
    cases h2p : p.2 with
    | none => simp [h2p]
    | some q =>
      rcases q with ⟨cube, b⟩
      cases b <;> simp [h2p]
  have hcube := (ComputableInPolyTime.fst encClause encBool).comp
    (ComputableInPolyTime.optionGetDWithInput hent (ComputableInPolyTime.const ([], false)))
  have h2n1 := ComputableInPolyTime.binary_add'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hn)
    (ComputableInPolyTime.const 1)
  have htail : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × Option (Clause × Bool) =>
        let cube := (p.2.getD ([], false)).1
        (List.range D).map fun t =>
          match cube[t]? with
          | some l => (Unbounded.Op.and 2, [p.1.2 + t, litWire p.1.1 l])
          | none => (Unbounded.Op.and 2, [p.1.2 + t, 2 * p.1.1 + 1]))
      encIn (encList encG) := by
    refine ComputableInPolyTime.mapConst (List.range D) fun t _ => ?_
    have hltOpt := ComputableInPolyTime.getElem? (encA := encLit) (encL := encList encLit)
      (by exact hcube) (ComputableInPolyTime.const t)
    have hhas := ComputableInPolyTime.optionIsSome hltOpt
    have hl := ComputableInPolyTime.optionGetDWithInput hltOpt (ComputableInPolyTime.const (0,
      false))
    have hlitW : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × Option (Clause × Bool) =>
          litWire p.1.1 (((p.2.getD ([], false)).1[t]?).getD (0, false)))
        encIn encNat := by
      have hv := (ComputableInPolyTime.fst encNat encBool).comp hl
      have hb := (ComputableInPolyTime.snd encNat encBool).comp hl
      exact (hb.ite hv (ComputableInPolyTime.binary_add' hn hv)).of_enc_eq fun _ => rfl
    have hbt := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const t)
    have harg2 := hhas.ite hlitW h2n1
    have hargs := (ComputableInPolyTime.cons encNat).comp
      (hbt.prod ((ComputableInPolyTime.cons encNat).comp
        (harg2.prod (ComputableInPolyTime.const []))))
    refine ((ComputableInPolyTime.const (encOut := Unbounded.encOp)
      (Unbounded.Op.and 2)).prod hargs).of_enc_eq fun p => ?_
    change encG _ = encG _
    congr 1
    dsimp only [Function.comp_apply]
    have haux : ∀ o : Option Lit,
        (match o with
        | some l => (Unbounded.Op.and 2, [p.1.2 + t, litWire p.1.1 l])
        | none => (Unbounded.Op.and 2, [p.1.2 + t, 2 * p.1.1 + 1])) =
        (Unbounded.Op.and 2,
          [p.1.2 + t, if o.isSome = true then litWire p.1.1 (o.getD (0, false))
            else 2 * p.1.1 + 1]) := fun o => by cases o <;> rfl
    exact haux _
  have hthen := (ComputableInPolyTime.cons encG).comp
    ((ComputableInPolyTime.const (Unbounded.Op.and 0, [])).prod htail)
  have helse : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × Option (Clause × Bool) => List.replicate (D + 1) (Unbounded.Op.or 0, []))
      encIn (encList encG) := ComputableInPolyTime.const _
  refine (hisSome.ite hthen helse).of_enc_eq fun p => ?_
  cases h : p.2 with
  | none => simp [cubeSlotGates]
  | some q =>
    rcases q with ⟨cube, b⟩
    cases b <;> simp [h, cubeSlotGates]

private theorem computableInPolyTime_ptreeBlockGates (D : ℕ) :
    ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PartitionTree Bool => ptreeBlockGates p.1.1 D p.1.2 p.2)
      (encPair (encPair encNat encNat) (encPTree encBool))
      (encList (encPair Unbounded.encOp (encList encNat))) := by
  unfold ptreeBlockGates
  set encG := encPair Unbounded.encOp (encList encNat)
  set encIn := encPair (encPair encNat encNat) (encPTree encBool)
  have hn := (ComputableInPolyTime.fst encNat encNat).comp
    (ComputableInPolyTime.fst (encPair encNat encNat) (encPTree encBool))
  have hbase := (ComputableInPolyTime.snd encNat encNat).comp
    (ComputableInPolyTime.fst (encPair encNat encNat) (encPTree encBool))
  have hT := ComputableInPolyTime.snd (encPair encNat encNat) (encPTree encBool)
  have hcubes : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PartitionTree Bool =>
        (List.range (2 ^ D)).flatMap fun j =>
          cubeSlotGates p.1.1 D (p.1.2 + j * (D + 1)) p.2[j]?)
      encIn (encList encG) := by
    refine ComputableInPolyTime.flatMapConst (List.range (2 ^ D)) fun j _ => ?_
    have hcbase := ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const (j * (D + 1)))
    have hent := ComputableInPolyTime.getElem? (encA := encPair encClause encBool)
      (encL := encList (encPair encClause encBool))
      (by exact hT) (ComputableInPolyTime.const j)
    exact (computableInPolyTime_cubeSlotGates D).comp ((hn.prod hcbase).prod hent)
  have hors : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × PartitionTree Bool =>
        let orBase := p.1.2 + 2 ^ D * (D + 1)
        (List.range (2 ^ D)).map fun j =>
          let prev := if j == 0 then 2 * p.1.1 else orBase + (j - 1)
          (Unbounded.Op.or 2, [prev, p.1.2 + j * (D + 1) + D]))
      encIn (encList encG) := by
    refine ComputableInPolyTime.mapConst (List.range (2 ^ D)) fun j _ => ?_
    have hprev : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × PartitionTree Bool =>
          if j == 0 then 2 * p.1.1 else (p.1.2 + 2 ^ D * (D + 1)) + (j - 1))
        encIn encNat := by
      cases j with
      | zero =>
        simpa using ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hn
      | succ j' =>
        simpa using ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const (2 ^ D * (D + 1))))
          (ComputableInPolyTime.const j')
    have hcur := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add' hbase (ComputableInPolyTime.const (j * (D + 1))))
      (ComputableInPolyTime.const D)
    have hargs := (ComputableInPolyTime.cons encNat).comp
      (hprev.prod ((ComputableInPolyTime.cons encNat).comp
        (hcur.prod (ComputableInPolyTime.const []))))
    exact ((ComputableInPolyTime.const (encOut := Unbounded.encOp)
      (Unbounded.Op.or 2)).prod hargs).of_enc_eq fun _ => rfl
  exact (ComputableInPolyTime.listAppend encG).comp (hcubes.prod hors)

/-- Polynomial-time certifiability of `compilePTreesCode` for fixed constant `D`. -/
theorem computableInPolyTime_compilePTreesCode (D : ℕ) :
    ComputableInPolyTime
      (fun p : ℕ × List (PartitionTree Bool) => compilePTreesCode p.1 D p.2)
      (encPair encUnary (encList (encPTree encBool))) encAC0Circuit := by
  unfold compilePTreesCode compilePTreesGates compilePTreesOuts
  set encG := encPair Unbounded.encOp (encList encNat)
  set encIn := encPair encUnary (encList (encPTree encBool))
  have hn_u := ComputableInPolyTime.fst encUnary (encList (encPTree encBool))
  have hn_b := ComputableInPolyTime.unary_to_binary.comp hn_u
  have htrees := ComputableInPolyTime.snd encUnary (encList (encPTree encBool))
  have hm_u := (ComputableInPolyTime.length_list (encPTree encBool)).comp htrees
  have hm_b := ComputableInPolyTime.unary_to_binary.comp hm_u
  have hpref : ComputableInPolyTime
      (fun p : ℕ × List (PartitionTree Bool) =>
        ((List.range p.1).map fun v => (Unbounded.Op.not, [v])) ++
          [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])])
      encIn (encList encG) := by
    have hr := ComputableInPolyTime.range.comp hn_u
    have hnegs : ComputableInPolyTime
        (fun p : ℕ × List (PartitionTree Bool) =>
          (List.range p.1).map fun v => (Unbounded.Op.not, [v]))
        encIn (encList encG) := by
      refine ComputableInPolyTime.mapWithInput hr ?_
      have hvb := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encIn encUnary)
      have hargs := (ComputableInPolyTime.cons encNat).comp
        (hvb.prod (ComputableInPolyTime.const []))
      exact (ComputableInPolyTime.const Unbounded.Op.not).prod hargs
    exact (ComputableInPolyTime.listAppend encG).comp
      (hnegs.prod (ComputableInPolyTime.const [(Unbounded.Op.or 0, []), (Unbounded.Op.and 0, [])]))
  have hbody : ComputableInPolyTime
      (fun p : ℕ × List (PartitionTree Bool) =>
        (List.range p.2.length).flatMap fun i =>
          ptreeBlockGates p.1 D (2 * p.1 + 2 + i * ptreeBlockSize D) (p.2.getD i []))
      encIn (encList encG) := by
    refine ComputableInPolyTime.flatMapWithInput (ComputableInPolyTime.range.comp hm_u) ?_
    have hn' := hn_b.comp (ComputableInPolyTime.fst encIn encUnary)
    have htrees' := htrees.comp (ComputableInPolyTime.fst encIn encUnary)
    have hi_u := ComputableInPolyTime.snd encIn encUnary
    have hi_b := ComputableInPolyTime.unary_to_binary.comp hi_u
    have hbase := ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hn')
        (ComputableInPolyTime.const 2))
      (ComputableInPolyTime.binary_mul' hi_b (ComputableInPolyTime.const (ptreeBlockSize D)))
    have hTi := ComputableInPolyTime.listGetDWithInput htrees' hi_u []
    exact (computableInPolyTime_ptreeBlockGates D).comp ((hn'.prod hbase).prod hTi)
  have hgates := (ComputableInPolyTime.listAppend encG).comp (hpref.prod hbody)
  have houts : ComputableInPolyTime
      (fun p : ℕ × List (PartitionTree Bool) =>
        (List.range p.2.length).map fun i =>
          2 * p.1 + 2 + i * ptreeBlockSize D + 2 ^ D * (D + 1) + (2 ^ D - 1))
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hm_u) ?_
    have hn' := hn_b.comp (ComputableInPolyTime.fst encIn encUnary)
    have hi_b := ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd encIn encUnary)
    exact ComputableInPolyTime.binary_add'
      (ComputableInPolyTime.binary_add'
        (ComputableInPolyTime.binary_add'
          (ComputableInPolyTime.binary_add'
            (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hn')
            (ComputableInPolyTime.const 2))
          (ComputableInPolyTime.binary_mul' hi_b (ComputableInPolyTime.const (ptreeBlockSize D))))
        (ComputableInPolyTime.const (2 ^ D * (D + 1))))
      (ComputableInPolyTime.const (2 ^ D - 1))
  exact ((hn_b.prod hm_b).prod (hgates.prod houts)).of_enc_eq fun _ => rfl

end Papers.toc_v013a004
