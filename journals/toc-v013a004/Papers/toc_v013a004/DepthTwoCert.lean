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

public import CslibFrontier.Computability.Circuit.Boolean.Unbounded
public import CslibFrontier.Computability.Circuit.Depth
public import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Circuit.Encoding.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Bitmask Certificates for Depth-Two Unbounded Fan-In Circuits

This module defines a fixed-width bitmask certificate encoding for unbounded fan-in Boolean
circuits of AND/OR depth at most `2` and size at most `S`, together with executable validity and
evaluation functions (`validD2Cert`, `evalD2Cert`) and exact soundness/completeness proofs
(`exists_d2_circuit_of_validD2Cert`, `encodeD2Cert_valid_and_eval`). Used in the formalization of
the depth-two variant of Theorem 1.9 in Section 4.3 of Murray and Williams (2017).

## Main definitions

* `Papers.«toc-v013a004».d2SlotWidth`, `Papers.«toc-v013a004».d2CertLen`: fixed gate-slot and
  certificate bit-lengths for depth-two unbounded fan-in circuits.
* `Papers.«toc-v013a004».d2FirstTrue`: first set bit in a bitmask window.
* `Papers.«toc-v013a004».d2DepthsAndOk`, `Papers.«toc-v013a004».validD2Cert`: executable depth-`≤ 2`
  certificate validator tracking wire depths capped at `3`.
* `Papers.«toc-v013a004».d2EvalWires`, `Papers.«toc-v013a004».evalD2Cert`: executable evaluator for
  canonical bitmask certificates.
* `Papers.«toc-v013a004».encodeD2Cert`: canonical bitmask encoder for a depth-`≤ 2` circuit.

## Main results

* `Papers.«toc-v013a004».exists_d2_circuit_of_validD2Cert`: soundness of `validD2Cert` and
  `evalD2Cert`.
* `Papers.«toc-v013a004».encodeD2Cert_valid_and_eval`: completeness of `encodeD2Cert`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean

/-- Width of a single gate slot in the canonical depth-two bitmask certificate: `2` kind bits
plus `N + S` input-wire mask bits. -/
@[expose] def d2SlotWidth (N S : ℕ) : ℕ := 2 + (N + S)

/-- Total bit-length of a canonical bitmask certificate on `N` inputs with at most `S` gates. -/
@[expose] def d2CertLen (N S : ℕ) : ℕ :=
  S * d2SlotWidth N S + (N + S)

/-- Index of the first `true` bit in `w[offset .. offset + bound)`. -/
@[expose] def d2FirstTrue (w : List Bool) (offset bound : ℕ) : Option ℕ :=
  (List.range bound).find? fun j => w.getD (offset + j) false

/-- If `d2FirstTrue` returns `some j`, then `j < bound` and bit `offset + j` of `w` is `true`. -/
theorem d2FirstTrue_eq_some_iff {w : List Bool} {offset bound j : ℕ}
    (h : d2FirstTrue w offset bound = some j) :
    j < bound ∧ w.getD (offset + j) false = true := by
  unfold d2FirstTrue at h
  exact ⟨List.mem_range.1 (List.mem_of_find?_eq_some h),
    List.find?_some (p := fun j => w.getD (offset + j) false) h⟩

/-- Single gate-validation step appending the capped AND/OR depth (at most `3`) of gate `k` and
updating the validity flag. -/
@[expose] def d2DepthStep (N S : ℕ) (w : List Bool) (st : List ℕ × Bool) (k : ℕ) : List ℕ × Bool :=
  let ds := st.1
  let ok := st.2
  let base := k * d2SlotWidth N S
  let b0 := w.getD base false
  let b1 := w.getD (base + 1) false
  if !b0 && !b1 then
    match d2FirstTrue w (base + 2) (N + k) with
    | none => (ds ++ [3], false)
    | some j => (ds ++ [min 3 (ds.getD j 0)], ok)
  else if (!b0 && b1) || (b0 && !b1) then
    let dIn := (List.range (N + k)).foldl (fun acc j =>
      if w.getD (base + 2 + j) false then max acc (ds.getD j 0) else acc) 0
    (ds ++ [min 3 (dIn + 1)], ok)
  else
    (ds ++ [3], false)

/-- Compute wire depths (capped at `3`) and gate validity for the first `g` gates of `w`. -/
@[expose] def d2DepthsAndOk (N g S : ℕ) (w : List Bool) : List ℕ × Bool :=
  (List.range g).foldl (d2DepthStep N S w) (List.replicate N 0, true)

/-- Check whether `w` encodes a valid depth-`≤ 2` unbounded fan-in circuit on `N` inputs with `g`
gates within slot budget `S`. -/
@[expose] def validD2Cert (N g S : ℕ) (w : List Bool) : Bool :=
  let st := d2DepthsAndOk N g S w
  match d2FirstTrue w (S * d2SlotWidth N S) (N + g) with
  | none => false
  | some out => st.2 && decide (st.1.getD out 3 ≤ 2)

/-- Single gate-evaluation step appending the Boolean value of gate `k` to `vals`. -/
@[expose] def d2EvalStep (N S : ℕ) (w : List Bool) (vals : List Bool) (k : ℕ) : List Bool :=
  let base := k * d2SlotWidth N S
  let b0 := w.getD base false
  let b1 := w.getD (base + 1) false
  let val :=
    if !b0 && !b1 then
      match d2FirstTrue w (base + 2) (N + k) with
      | none => false
      | some j => !(vals.getD j false)
    else if !b0 && b1 then
      (List.range (N + k)).all fun j => !w.getD (base + 2 + j) false || vals.getD j false
    else if b0 && !b1 then
      (List.range (N + k)).any fun j => w.getD (base + 2 + j) false && vals.getD j false
    else false
  vals ++ [val]

/-- Evaluate all `N` input wires and `g` gate wires of the certificate `w` on input `inp`. -/
@[expose] def d2EvalWires (N g S : ℕ) (w inp : List Bool) : List Bool :=
  let init : List Bool := (List.range N).map fun i => inp.getD i false
  (List.range g).foldl (d2EvalStep N S w) init

/-- Evaluate the output bit of the depth-two circuit encoded by `(N, g, S, w)` on input `inp`. -/
@[expose] def evalD2Cert (N g S : ℕ) (w inp : List Bool) : Bool :=
  let vals := d2EvalWires N g S w inp
  match d2FirstTrue w (S * d2SlotWidth N S) (N + g) with
  | none => false
  | some out => vals.getD out false

theorem d2SlotWidth_eq (N S : ℕ) : d2SlotWidth N S = 2 + (N + S) := rfl

theorem d2CertLen_eq (N S : ℕ) : d2CertLen N S = S * d2SlotWidth N S + (N + S) := rfl

theorem d2CertLen_mono {N₁ N₂ S₁ S₂ : ℕ} (hN : N₁ ≤ N₂) (hS : S₁ ≤ S₂) :
    d2CertLen N₁ S₁ ≤ d2CertLen N₂ S₂ := by
  unfold d2CertLen d2SlotWidth; gcongr

theorem d2FirstTrue_eq (w : List Bool) (offset bound : ℕ) :
    d2FirstTrue w offset bound = (List.range bound).find? fun j => w.getD (offset + j) false :=
  rfl

theorem d2DepthStep_eq (N S : ℕ) (w : List Bool) (st : List ℕ × Bool) (k : ℕ) :
    d2DepthStep N S w st k =
      let ds := st.1; let ok := st.2; let base := k * d2SlotWidth N S
      let b0 := w.getD base false; let b1 := w.getD (base + 1) false
      if !b0 && !b1 then
        match d2FirstTrue w (base + 2) (N + k) with
        | none => (ds ++ [3], false)
        | some j => (ds ++ [min 3 (ds.getD j 0)], ok)
      else if (!b0 && b1) || (b0 && !b1) then
        let dIn := (List.range (N + k)).foldl (fun acc j =>
          if w.getD (base + 2 + j) false then max acc (ds.getD j 0) else acc) 0
        (ds ++ [min 3 (dIn + 1)], ok)
      else (ds ++ [3], false) := rfl

theorem d2DepthsAndOk_eq (N g S : ℕ) (w : List Bool) :
    d2DepthsAndOk N g S w = (List.range g).foldl (d2DepthStep N S w) (List.replicate N 0, true) :=
  rfl

theorem validD2Cert_eq (N g S : ℕ) (w : List Bool) :
    validD2Cert N g S w =
      let st := d2DepthsAndOk N g S w
      match d2FirstTrue w (S * d2SlotWidth N S) (N + g) with
      | none => false
      | some out => st.2 && decide (st.1.getD out 3 ≤ 2) := rfl

theorem d2EvalStep_eq (N S : ℕ) (w vals : List Bool) (k : ℕ) :
    d2EvalStep N S w vals k =
      let base := k * d2SlotWidth N S
      let b0 := w.getD base false; let b1 := w.getD (base + 1) false
      let val :=
        if !b0 && !b1 then
          match d2FirstTrue w (base + 2) (N + k) with
          | none => false
          | some j => !(vals.getD j false)
        else if !b0 && b1 then
          (List.range (N + k)).all fun j => !w.getD (base + 2 + j) false || vals.getD j false
        else if b0 && !b1 then
          (List.range (N + k)).any fun j => w.getD (base + 2 + j) false && vals.getD j false
        else false
      vals ++ [val] := rfl

theorem d2EvalWires_eq (N g S : ℕ) (w inp : List Bool) :
    d2EvalWires N g S w inp =
      (List.range g).foldl (d2EvalStep N S w) ((List.range N).map fun i => inp.getD i false) :=
  rfl

theorem evalD2Cert_eq (N g S : ℕ) (w inp : List Bool) :
    evalD2Cert N g S w inp =
      let vals := d2EvalWires N g S w inp
      match d2FirstTrue w (S * d2SlotWidth N S) (N + g) with
      | none => false
      | some out => vals.getD out false := rfl

private theorem d2DepthsAndOk_succ (N g S : ℕ) (w : List Bool) :
    d2DepthsAndOk N (g + 1) S w = d2DepthStep N S w (d2DepthsAndOk N g S w) g := by
  unfold d2DepthsAndOk
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem d2EvalWires_succ (N g S : ℕ) (w inp : List Bool) :
    d2EvalWires N (g + 1) S w inp = d2EvalStep N S w (d2EvalWires N g S w inp) g := by
  unfold d2EvalWires
  rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

/-- `d2DepthsAndOk N g S w` produces a depth list of exact length `N + g`. -/
theorem length_d2DepthsAndOk (N g S : ℕ) (w : List Bool) :
    (d2DepthsAndOk N g S w).1.length = N + g := by
  induction g with
  | zero => simp [d2DepthsAndOk]
  | succ g ih =>
    rw [d2DepthsAndOk_succ]
    unfold d2DepthStep
    dsimp only
    split_ifs
    · cases d2FirstTrue w (g * d2SlotWidth N S + 2) (N + g) <;>
        simp [ih, Nat.add_assoc]
    · simp [ih, Nat.add_assoc]
    · simp [ih, Nat.add_assoc]

/-- Every entry in `(d2DepthsAndOk N g S w).1` is capped at `3`. -/
theorem d2DepthsAndOk_le_three (N g S : ℕ) (w : List Bool) :
    ∀ d ∈ (d2DepthsAndOk N g S w).1, d ≤ 3 := by
  induction g with
  | zero =>
    intro d hd
    simp only [d2DepthsAndOk, List.range_zero, List.foldl_nil, List.mem_replicate] at hd
    omega
  | succ g ih =>
    intro d hd
    rw [d2DepthsAndOk_succ] at hd
    unfold d2DepthStep at hd
    dsimp only at hd
    split_ifs at hd
    · cases hft : d2FirstTrue w (g * d2SlotWidth N S + 2) (N + g) with
      | none =>
        rw [hft] at hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with h | rfl
        · exact ih d h
        · omega
      | some j =>
        rw [hft] at hd
        simp only [List.mem_append, List.mem_singleton] at hd
        rcases hd with h | rfl
        · exact ih d h
        · exact Nat.min_le_left 3 _
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with h | rfl
      · exact ih d h
      · exact Nat.min_le_left 3 _
    · simp only [List.mem_append, List.mem_singleton] at hd
      rcases hd with h | rfl
      · exact ih d h
      · omega

/-- `d2EvalWires N g S w inp` produces a wire-value list of exact length `N + g`. -/
theorem length_d2EvalWires (N g S : ℕ) (w inp : List Bool) :
    (d2EvalWires N g S w inp).length = N + g := by
  induction g with
  | zero => simp [d2EvalWires]
  | succ g ih =>
    rw [d2EvalWires_succ]
    unfold d2EvalStep
    simp [ih, Nat.add_assoc]

private def natToWire {N k : ℕ} (j : ℕ) (hj : j < N + k) : Wire N k :=
  if h : j < N then .input ⟨j, h⟩ else .gate ⟨j - N, by omega⟩

private theorem eval_wire_eq_getD {N g : ℕ} (p : Program Unbounded.signature N g)
    (x : BitString N) (vals : List Bool)
    (hinp : ∀ i : Fin N, vals.getD i.val false = x i)
    (hgate : ∀ k : Fin g, vals.getD (N + k.val) false = p.eval Unbounded.interpretation x k)
    (j : ℕ) (hj : j < N + g) :
    Wire.elim x (p.eval Unbounded.interpretation x) (natToWire j hj) = vals.getD j false := by
  unfold natToWire
  split_ifs with h
  · exact (hinp ⟨j, h⟩).symm
  · have := hgate ⟨j - N, by omega⟩
    simpa [Nat.add_sub_cancel' (not_lt.1 h)] using this.symm

private theorem wireDepth_eq_getD {N g : ℕ} (p : Program Unbounded.signature N g)
    (ds : List ℕ)
    (hinp : ∀ i : Fin N, ds.getD i.val 0 = 0)
    (hgate : ∀ k : Fin g,
      ds.getD (N + k.val) 0 = min 3 (p.depthsWith Unbounded.andOrCost k))
    (j : ℕ) (hj : j < N + g) :
    min 3 (p.wireDepthsWith Unbounded.andOrCost (natToWire j hj)) = ds.getD j 0 := by
  unfold natToWire
  split_ifs with h
  · rw [Program.wireDepthsWith_input, hinp ⟨j, h⟩]; rfl
  · rw [Program.wireDepthsWith_gateWire, ← hgate ⟨j - N, by omega⟩]
    simp [Nat.add_sub_cancel' (not_lt.1 h)]

private theorem min_three_max (a b : ℕ) : min 3 (max a b) = max (min 3 a) (min 3 b) := by omega

private theorem min_three_add_one (a : ℕ) : min 3 (min 3 a + 1) = min 3 (a + 1) := by omega

private theorem sup_min_three {ι : Type*} (s : Finset ι) (F : ι → ℕ) :
    s.sup (fun a => min 3 (F a)) = min 3 (s.sup F) := by
  classical
  refine Finset.induction_on s (by simp) fun a t _ iht => ?_
  rw [Finset.sup_insert, Finset.sup_insert]
  change max (min 3 (F a)) (t.sup fun b => min 3 (F b)) = min 3 (max (F a) (t.sup F))
  rw [iht, min_three_max]

private theorem fin1_univ_eq_singleton : (Finset.univ : Finset (Fin 1)) = {0} := by
  ext i
  fin_cases i
  simp

private theorem exists_program_of_d2DepthsAndOk (N g S : ℕ) (w : List Bool)
    (hok : (d2DepthsAndOk N g S w).2 = true) :
    ∃ p : Program Unbounded.signature N g,
      (∀ i : Fin N, (d2DepthsAndOk N g S w).1.getD i.val 0 = 0) ∧
      (∀ k : Fin g, (d2DepthsAndOk N g S w).1.getD (N + k.val) 0 =
        min 3 (p.depthsWith Unbounded.andOrCost k)) ∧
      (∀ x : BitString N, ∀ i : Fin N,
        (d2EvalWires N g S w (List.ofFn x)).getD i.val false = x i) ∧
      (∀ x : BitString N, ∀ k : Fin g,
        (d2EvalWires N g S w (List.ofFn x)).getD (N + k.val) false =
          p.eval Unbounded.interpretation x k) := by
  induction g with
  | zero =>
    refine ⟨.empty, fun i => ?_, fun k => k.elim0, fun x i => ?_, fun _ k => k.elim0⟩
    · simp [d2DepthsAndOk, List.getD_eq_getElem?_getD, i.isLt]
    · simp [d2EvalWires, List.getD_eq_getElem?_getD, i.isLt]
  | succ g ih =>
    have hlen_d : (d2DepthsAndOk N g S w).1.length = N + g := length_d2DepthsAndOk N g S w
    have hlen_e (x : BitString N) : (d2EvalWires N g S w (List.ofFn x)).length = N + g :=
      length_d2EvalWires N g S w (List.ofFn x)
    have hprev_ok : (d2DepthsAndOk N g S w).2 = true := by
      rw [d2DepthsAndOk_succ] at hok
      unfold d2DepthStep at hok
      dsimp only at hok
      cases hb0 : w.getD (g * d2SlotWidth N S) false <;>
        cases hb1 : w.getD (g * d2SlotWidth N S + 1) false <;>
        simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_self, Bool.and_false,
          Bool.and_true, Bool.true_or, Bool.or_true, Bool.false_or,
          Bool.false_eq_true, ↓reduceIte] at hok
      · cases hft : d2FirstTrue w (g * d2SlotWidth N S + 2) (N + g) with
        | none => simp only [hft, Bool.false_eq_true] at hok
        | some j => simpa only [hft] using hok
      · exact hok
      · exact hok
    obtain ⟨p, hdinp, hdgate, heinp, hegate⟩ := ih hprev_ok
    have hget_prefix_d {idx : ℕ} (hidx : idx < N + g) (v : ℕ) :
        ((d2DepthsAndOk N g S w).1 ++ [v]).getD idx 0 = (d2DepthsAndOk N g S w).1.getD idx 0 :=
      List.getD_append _ _ 0 idx (hlen_d.symm ▸ hidx)
    have hget_last_d (v : ℕ) : ((d2DepthsAndOk N g S w).1 ++ [v]).getD (N + g) 0 = v := by
      rw [List.getD_append_right _ _ 0 (N + g) hlen_d.le, hlen_d, Nat.sub_self]; rfl
    have hget_prefix_e (x : BitString N) {idx : ℕ} (hidx : idx < N + g) (v : Bool) :
        ((d2EvalWires N g S w (List.ofFn x)) ++ [v]).getD idx false =
          (d2EvalWires N g S w (List.ofFn x)).getD idx false :=
      List.getD_append _ _ false idx ((hlen_e x).symm ▸ hidx)
    have hget_last_e (x : BitString N) (v : Bool) :
        ((d2EvalWires N g S w (List.ofFn x)) ++ [v]).getD (N + g) false = v := by
      rw [List.getD_append_right _ _ false (N + g) (hlen_e x).le, hlen_e x, Nat.sub_self]; rfl
    let sel : List ℕ :=
      (List.range (N + g)).filter fun j => w.getD (g * d2SlotWidth N S + 2 + j) false
    have hsel_lt : ∀ a : Fin sel.length, sel[a] < N + g := fun a =>
      List.mem_range.1 (List.mem_filter.1 (List.getElem_mem a.isLt)).1
    have hsel_mem : ∀ j, j ∈ sel ↔ j < N + g ∧ w.getD (g * d2SlotWidth N S + 2 + j) false = true :=
      fun j => by simp [sel, List.mem_filter, List.mem_range]
    have hfold_max : ∀ (l : List ℕ) (f : ℕ → ℕ) (acc : ℕ),
        l.foldl (fun a j =>
          if w.getD (g * d2SlotWidth N S + 2 + j) false then max a (f j) else a) acc =
        (l.filter fun j => w.getD (g * d2SlotWidth N S + 2 + j) false).foldl
          (fun a j => max a (f j)) acc := by
      intro l f
      induction l with
      | nil => intro acc; rfl
      | cons a as ih =>
        intro acc
        rw [List.foldl_cons, List.filter_cons]
        cases hw : w.getD (g * d2SlotWidth N S + 2 + a) false
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
        · simp only [↓reduceIte, List.foldl_cons]; exact ih (max acc (f a))
    have hfold_sup : ∀ (l : List ℕ) (f : ℕ → ℕ) (init : ℕ),
        l.foldl (fun acc j => max acc (f j)) init =
          max init (Finset.univ.sup fun a : Fin l.length => f l[a]) := by
      intro l f
      induction l with
      | nil => intro init; simp
      | cons a as ih =>
        intro init
        rw [List.foldl_cons, ih, Fin.univ_succ, Finset.sup_cons, Finset.sup_map]
        simp [max_assoc, Function.comp_def]
    have hsup_min3 :
        (Finset.univ.sup fun a : Fin sel.length => (d2DepthsAndOk N g S w).1.getD sel[a] 0) =
        min 3 (Finset.univ.sup fun a : Fin sel.length =>
          p.wireDepthsWith Unbounded.andOrCost (natToWire sel[a] (hsel_lt a))) := by
      have h1 : ∀ a : Fin sel.length,
          (d2DepthsAndOk N g S w).1.getD sel[a] 0 =
          min 3 (p.wireDepthsWith Unbounded.andOrCost (natToWire sel[a] (hsel_lt a))) :=
        fun a => (wireDepth_eq_getD p _ hdinp hdgate sel[a] (hsel_lt a)).symm
      simp_rw [h1]
      exact sup_min_three Finset.univ _
    cases hb0 : w.getD (g * d2SlotWidth N S) false <;>
      cases hb1 : w.getD (g * d2SlotWidth N S + 1) false
    · -- `.not` gate
      rw [d2DepthsAndOk_succ] at hok
      unfold d2DepthStep at hok
      dsimp only at hok
      simp only [hb0, hb1, Bool.not_false, Bool.and_self, ↓reduceIte] at hok
      cases hft : d2FirstTrue w (g * d2SlotWidth N S + 2) (N + g) with
      | none => simp [hft] at hok
      | some j =>
        have hj := (d2FirstTrue_eq_some_iff hft).1
        let line : Line Unbounded.signature N g := ⟨.not, fun _ => natToWire j hj⟩
        refine ⟨p.gate line, fun i => ?_, fun k => ?_, fun x i => ?_, fun x k => ?_⟩
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [hget_prefix_d (by omega), hdinp i]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          induction k using Fin.lastCases with
          | last =>
            rw [Fin.val_last, hget_last_d, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
            simp only [line, Unbounded.andOrCost_not, add_zero, fin1_univ_eq_singleton,
              Finset.sup_singleton, ← wireDepth_eq_getD p _ hdinp hdgate j hj,
              Nat.min_eq_right (Nat.min_le_left 3 _)]
          | cast k =>
            rw [Fin.val_castSucc, hget_prefix_d (by omega), Program.depthsWith_gate_castSucc,
              hdgate k]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [hget_prefix_e x (by omega), heinp x i]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          induction k using Fin.lastCases with
          | last =>
            rw [Fin.val_last, hget_last_e, Program.eval_gate_last]
            simp only [line, Line.eval, Function.comp_apply, Unbounded.interpretation_not]
            rw [eval_wire_eq_getD p x _ (heinp x) (hegate x) j hj]
          | cast k =>
            rw [Fin.val_castSucc, hget_prefix_e x (by omega), Program.eval_gate_castSucc,
              hegate x k]
    · -- `.and` gate
      let line : Line Unbounded.signature N g :=
        ⟨.and sel.length, fun a => natToWire sel[a] (hsel_lt a)⟩
      refine ⟨p.gate line, fun i => ?_, fun k => ?_, fun x i => ?_, fun x k => ?_⟩
      · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
        simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true, Bool.true_or]
        rw [hget_prefix_d (by omega), hdinp i]
      · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
        simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true, Bool.true_or]
        induction k using Fin.lastCases with
        | last =>
          rw [Fin.val_last, hget_last_d, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
          simp only [line, Unbounded.andOrCost_and]
          rw [hfold_max, hfold_sup, Nat.zero_max, hsup_min3, min_three_add_one]
        | cast k =>
          rw [Fin.val_castSucc, hget_prefix_d (by omega), Program.depthsWith_gate_castSucc,
            hdgate k]
      · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
        simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true]
        rw [hget_prefix_e x (by omega), heinp x i]
      · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
        simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true]
        induction k using Fin.lastCases with
        | last =>
          rw [Fin.val_last, hget_last_e, Program.eval_gate_last, Bool.eq_iff_iff]
          simp only [line, Line.eval, Function.comp_apply, Unbounded.interpretation_and,
            List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
            decide_eq_true_eq]
          constructor
          · intro hall a
            have hmem := (hsel_mem sel[a]).1 (List.getElem_mem a.isLt)
            have h1 := hall sel[a] hmem.1
            rw [hmem.2] at h1
            rcases h1 with hfalse | htrue
            · exact absurd hfalse (by decide)
            · rw [eval_wire_eq_getD p x _ (heinp x) (hegate x) sel[a] (hsel_lt a)]
              exact htrue
          · intro hall j hj
            by_cases hwj : w.getD (g * d2SlotWidth N S + 2 + j) false = true
            · right
              have hmem : j ∈ sel := (hsel_mem j).2 ⟨hj, hwj⟩
              obtain ⟨idx, hidx, hjeq⟩ := List.getElem_of_mem hmem
              let a : Fin sel.length := ⟨idx, hidx⟩
              have := hall a
              rw [eval_wire_eq_getD p x _ (heinp x) (hegate x) sel[a] (hsel_lt a)] at this
              simpa [a, hjeq] using this
            · left; cases h' : w.getD (g * d2SlotWidth N S + 2 + j) false <;> simp_all
        | cast k =>
          rw [Fin.val_castSucc, hget_prefix_e x (by omega), Program.eval_gate_castSucc, hegate x k]
    · -- `.or` gate
      let line : Line Unbounded.signature N g :=
        ⟨.or sel.length, fun a => natToWire sel[a] (hsel_lt a)⟩
      refine ⟨p.gate line, fun i => ?_, fun k => ?_, fun x i => ?_, fun x k => ?_⟩
      · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
        simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true, Bool.or_true]
        rw [hget_prefix_d (by omega), hdinp i]
      · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
        simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true, Bool.or_true]
        induction k using Fin.lastCases with
        | last =>
          rw [Fin.val_last, hget_last_d, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
          simp only [line, Unbounded.andOrCost_or]
          rw [hfold_max, hfold_sup, Nat.zero_max, hsup_min3, min_three_add_one]
        | cast k =>
          rw [Fin.val_castSucc, hget_prefix_d (by omega), Program.depthsWith_gate_castSucc,
            hdgate k]
      · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
        simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true]
        rw [hget_prefix_e x (by omega), heinp x i]
      · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
        simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
          ↓reduceIte, Bool.and_true]
        induction k using Fin.lastCases with
        | last =>
          rw [Fin.val_last, hget_last_e, Program.eval_gate_last, Bool.eq_iff_iff]
          simp only [line, Line.eval, Function.comp_apply, Unbounded.interpretation_or,
            List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨j, hj, hwj, hval⟩
            have hmem : j ∈ sel := (hsel_mem j).2 ⟨hj, hwj⟩
            obtain ⟨idx, hidx, hjeq⟩ := List.getElem_of_mem hmem
            let a : Fin sel.length := ⟨idx, hidx⟩
            refine ⟨a, ?_⟩
            rw [eval_wire_eq_getD p x _ (heinp x) (hegate x) sel[a] (hsel_lt a)]
            simpa [a, hjeq] using hval
          · rintro ⟨a, ha⟩
            have hmem := (hsel_mem sel[a]).1 (List.getElem_mem a.isLt)
            refine ⟨sel[a], hmem.1, hmem.2, ?_⟩
            rw [← eval_wire_eq_getD p x _ (heinp x) (hegate x) sel[a] (hsel_lt a)]
            exact ha
        | cast k =>
          rw [Fin.val_castSucc, hget_prefix_e x (by omega), Program.eval_gate_castSucc, hegate x k]
    · -- `(true, true)` is invalid
      rw [d2DepthsAndOk_succ] at hok
      unfold d2DepthStep at hok
      dsimp only at hok
      simp only [hb0, hb1, Bool.not_true, Bool.and_self, Bool.and_false, Bool.false_and,
        Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hok

/-- Soundness of `validD2Cert` and `evalD2Cert`: every valid certificate corresponds to an
unbounded fan-in circuit of exact size `g` and AND/OR depth at most `2` computing `evalD2Cert`. -/
theorem exists_d2_circuit_of_validD2Cert {N g S : ℕ} {w : List Bool}
    (hv : validD2Cert N g S w = true) :
    ∃ C : Circuit Unbounded.signature N 1,
      C.size = g ∧ C.depthWith Unbounded.andOrCost ≤ 2 ∧
      ∀ x : BitString N,
        C.eval Unbounded.interpretation x 0 = evalD2Cert N g S w (List.ofFn x) := by
  unfold validD2Cert at hv
  cases hft : d2FirstTrue w (S * d2SlotWidth N S) (N + g) with
  | none => simp [hft] at hv
  | some out =>
    rw [hft] at hv
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hv
    obtain ⟨hok, hdep⟩ := hv
    have hout := (d2FirstTrue_eq_some_iff hft).1
    obtain ⟨p, hdinp, hdgate, heinp, hegate⟩ := exists_program_of_d2DepthsAndOk N g S w hok
    let C : Circuit Unbounded.signature N 1 := ⟨p, fun _ => natToWire out hout⟩
    refine ⟨C, rfl, ?_, fun x => ?_⟩
    · rw [Circuit.depthWith_eq_sup, fin1_univ_eq_singleton, Finset.sup_singleton]
      have h1 := wireDepth_eq_getD p _ hdinp hdgate out hout
      have h2 : (d2DepthsAndOk N g S w).1.getD out 3 = (d2DepthsAndOk N g S w).1.getD out 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [length_d2DepthsAndOk]; exact hout),
          List.getD_eq_getElem _ _ (by rw [length_d2DepthsAndOk]; exact hout)]
      rw [h2] at hdep
      change p.wireDepthsWith Unbounded.andOrCost (natToWire out hout) ≤ 2
      omega
    · unfold evalD2Cert
      rw [hft]
      exact eval_wire_eq_getD p x _ (heinp x) (hegate x) out hout

/-- Canonical bitmask certificate of a depth-`≤ 2` unbounded fan-in circuit `C` of size `≤ S`. -/
@[expose] def encodeD2Cert {N : ℕ} (S : ℕ) (C : Circuit Unbounded.signature N 1) : List Bool :=
  let g := C.size
  let slot (k : ℕ) : List Bool :=
    if hk : k < g then
      let line := C.program.lines ⟨k, hk⟩
      let kindBits : List Bool := match line.op with
        | .not => [false, false]
        | .and _ => [false, true]
        | .or _ => [true, false]
      let mask : List Bool := (List.range (N + S)).map fun j =>
        decide (∃ a : Fin (Unbounded.signature.Arity line.op), (line.wires a).toNat = j)
      kindBits ++ mask
    else List.replicate (d2SlotWidth N S) false
  let outMask : List Bool := (List.range (N + S)).map fun j => decide ((C.outputs 0).toNat = j)
  ((List.range S).flatMap slot) ++ outMask

private theorem length_encodeD2Cert {N : ℕ} (S : ℕ) (C : Circuit Unbounded.signature N 1) :
    (encodeD2Cert S C).length = d2CertLen N S := by
  unfold encodeD2Cert d2CertLen
  rw [List.length_append, List.length_map, List.length_range]
  congr 1
  have hflat : ∀ (l : List ℕ) (f : ℕ → List Bool),
      (∀ k ∈ l, (f k).length = d2SlotWidth N S) →
      (l.flatMap f).length = l.length * d2SlotWidth N S := by
    intro l f hf
    induction l with
    | nil => simp
    | cons a as ih =>
      rw [List.flatMap_cons, List.length_append, hf a List.mem_cons_self,
        ih fun x hx => hf x (List.mem_cons_of_mem _ hx), List.length_cons, Nat.add_mul,
        Nat.one_mul, Nat.add_comm]
  rw [hflat (List.range S) _ fun k _ => by
    dsimp only; split_ifs with hk
    · have hkb : (match (C.program.lines ⟨k, hk⟩).op with
        | .not => [false, false] | .and _ => [false, true]
        | .or _ => [true, false]).length = 2 := by
        cases (C.program.lines ⟨k, hk⟩).op <;> rfl
      rw [List.length_append, hkb, List.length_map, List.length_range]; rfl
    · simp [d2SlotWidth]]
  rw [List.length_range]

private theorem getD_flatMap_fixed {α : Type*} (f : ℕ → List α) (W : ℕ)
    (hf : ∀ k, (f k).length = W) (S k j : ℕ) (hk : k < S) (hj : j < W) (d : α) :
    ((List.range S).flatMap f).getD (k * W + j) d = (f k).getD j d := by
  have hgen : ∀ (m : ℕ), k < m →
      ((List.range m).flatMap f).getD (k * W + j) d = (f k).getD j d := by
    intro m
    induction m with
    | zero => intro h; omega
    | succ m ih =>
      intro hkm
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
      have hlen : ((List.range m).flatMap f).length = m * W := by
        clear ih hkm
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
            ihm, hf m, Nat.add_mul, Nat.one_mul]
      by_cases hlt : k < m
      · have hidx : k * W + j < ((List.range m).flatMap f).length := by
          rw [hlen]; nlinarith
        rw [List.getD_append _ _ d _ hidx]
        exact ih hlt
      · have heq : k = m := by omega
        subst heq
        have hidx : ((List.range k).flatMap f).length ≤ k * W + j := by rw [hlen]; omega
        rw [List.getD_append_right _ _ d _ hidx, hlen, Nat.add_sub_cancel_left]
  exact hgen S hk

/-- Completeness of `encodeD2Cert`: every depth-`≤ 2` unbounded fan-in circuit `C` of size `≤ S`
produces a valid certificate of length `d2CertLen N S` that evaluates identically to `C`. -/
theorem encodeD2Cert_valid_and_eval {N S : ℕ} (C : Circuit Unbounded.signature N 1)
    (hsz : C.size ≤ S) (hdep : C.depthWith Unbounded.andOrCost ≤ 2) :
    let w := encodeD2Cert S C
    w.length = d2CertLen N S ∧ validD2Cert N C.size S w = true ∧
    ∀ x : BitString N, evalD2Cert N C.size S w (List.ofFn x) =
      C.eval Unbounded.interpretation x 0 := by
  intro w
  have hw_len : w.length = d2CertLen N S := length_encodeD2Cert S C
  let g := C.size
  let slot (k : ℕ) : List Bool :=
    if hk : k < g then
      let line := C.program.lines ⟨k, hk⟩
      let kindBits : List Bool := match line.op with
        | .not => [false, false]
        | .and _ => [false, true]
        | .or _ => [true, false]
      let mask : List Bool := (List.range (N + S)).map fun j =>
        decide (∃ a : Fin (Unbounded.signature.Arity line.op), (line.wires a).toNat = j)
      kindBits ++ mask
    else List.replicate (d2SlotWidth N S) false
  have hslot_len (k : ℕ) : (slot k).length = d2SlotWidth N S := by
    dsimp only [slot]; split_ifs with hk
    · have hkb : (match (C.program.lines ⟨k, hk⟩).op with
        | .not => [false, false] | .and _ => [false, true]
        | .or _ => [true, false]).length = 2 := by
        cases (C.program.lines ⟨k, hk⟩).op <;> rfl
      rw [List.length_append, hkb, List.length_map, List.length_range]; rfl
    · simp [d2SlotWidth]
  have hprefix_len : ((List.range S).flatMap slot).length = S * d2SlotWidth N S := by
    have hgen : ∀ m, ((List.range m).flatMap slot).length = m * d2SlotWidth N S := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
          ih, hslot_len, Nat.add_mul, Nat.one_mul]
    exact hgen S
  have hget_slot (k j : ℕ) (hk : k < g) (hj : j < d2SlotWidth N S) :
      w.getD (k * d2SlotWidth N S + j) false = (slot k).getD j false := by
    have hlt : k * d2SlotWidth N S + j < ((List.range S).flatMap slot).length := by
      rw [hprefix_len]
      have hkS : k < S := lt_of_lt_of_le hk hsz
      nlinarith
    have hw_eq : w = ((List.range S).flatMap slot) ++
        ((List.range (N + S)).map fun j => decide ((C.outputs 0).toNat = j)) := rfl
    rw [hw_eq, List.getD_append _ _ false _ hlt]
    exact getD_flatMap_fixed slot (d2SlotWidth N S) hslot_len S k j
      (lt_of_lt_of_le hk hsz) hj false
  have hget_out (j : ℕ) (hj : j < N + g) :
      w.getD (S * d2SlotWidth N S + j) false = decide ((C.outputs 0).toNat = j) := by
    have hw_eq : w = ((List.range S).flatMap slot) ++
        ((List.range (N + S)).map fun j => decide ((C.outputs 0).toNat = j)) := rfl
    rw [hw_eq, List.getD_append_right _ _ false _ (by rw [hprefix_len]; omega), hprefix_len,
      Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp; omega)]
    simp [List.getElem_range]
  have hout_ft : d2FirstTrue w (S * d2SlotWidth N S) (N + g) = some (C.outputs 0).toNat := by
    unfold d2FirstTrue
    have hout_lt : (C.outputs 0).toNat < N + g := (C.outputs 0).toNat_lt
    have hmem : (C.outputs 0).toNat ∈ List.range (N + g) := List.mem_range.2 hout_lt
    cases h : (List.range (N + g)).find? fun j => w.getD (S * d2SlotWidth N S + j) false with
    | none =>
      have hfalse := List.find?_eq_none.1 h _ hmem
      rw [hget_out _ hout_lt] at hfalse
      simp at hfalse
    | some j =>
      have hj_lt : j < N + g := List.mem_range.1 (List.mem_of_find?_eq_some h)
      have hj_t := List.find?_some (p := fun j => w.getD (S * d2SlotWidth N S + j) false) h
      rw [hget_out j hj_lt, decide_eq_true_eq] at hj_t
      rw [hj_t]
  have hwire_lt (k : ℕ) (hk : k < g)
      (a : Fin (Unbounded.signature.Arity (C.program.lines ⟨k, hk⟩).op)) :
      ((C.program.lines ⟨k, hk⟩).wires a).toNat < N + k := by
    have hsome : (Circuit.ofCode N 1 C.code : Option (Circuit Unbounded.signature N 1)).isSome := by
      rw [Circuit.ofCode_code]; rfl
    have hcf := (Circuit.isSome_ofCode_iff.1 hsome).1
    have hclen : C.code.1.length = g := Circuit.length_code_fst C
    have hline_eq : C.code.1[k]'(hclen.symm ▸ hk) = (C.program.lines ⟨k, hk⟩).code := by
      have hk' : k < C.size := hk
      have h1 : C.program.code[k]? = some (C.program.lines ⟨k, hk⟩).code := by
        simp only [Program.code_eq_ofFn_lines, List.getElem?_ofFn, hk', ↓reduceDIte]
      have h2 : C.code.1[k]? = some (C.code.1[k]'(hclen.symm ▸ hk)) :=
        List.getElem?_eq_getElem (hclen.symm ▸ hk)
      change C.program.code[k]? = _ at h2
      exact Option.some.inj (h2.symm.trans h1)
    have hmem : ((C.program.lines ⟨k, hk⟩).wires a).toNat ∈
        (C.code.1[k]'(hclen.symm ▸ hk)).2 := by
      rw [hline_eq, Line.code]; exact List.mem_ofFn.2 ⟨a, rfl⟩
    have := (hcf.getElem k (hclen.symm ▸ hk)).2 _ hmem
    omega
  have hmain : ∀ (m : ℕ) (hm : m ≤ g),
      (d2DepthsAndOk N m S w).2 = true ∧
      (∀ i : Fin N, (d2DepthsAndOk N m S w).1.getD i.val 0 = 0) ∧
      (∀ (k : ℕ) (hk : k < m),
        (d2DepthsAndOk N m S w).1.getD (N + k) 0 =
          min 3 (C.program.depthsWith Unbounded.andOrCost ⟨k, lt_of_lt_of_le hk hm⟩)) ∧
      (∀ (x : BitString N) (i : Fin N),
        (d2EvalWires N m S w (List.ofFn x)).getD i.val false = x i) ∧
      (∀ (x : BitString N) (k : ℕ) (hk : k < m),
        (d2EvalWires N m S w (List.ofFn x)).getD (N + k) false =
          C.program.eval Unbounded.interpretation x ⟨k, lt_of_lt_of_le hk hm⟩) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨rfl, fun i => by simp [d2DepthsAndOk, List.getD_eq_getElem?_getD, i.isLt],
        fun _ hk => by omega,
        fun x i => by simp [d2EvalWires, List.getD_eq_getElem?_getD, i.isLt],
        fun _ _ hk => by omega⟩
    | succ m ih =>
      intro hm_le
      have hm_lt : m < g := by omega
      obtain ⟨hok, hdinp, hdgate, heinp, hegate⟩ := ih (by omega)
      have hlen_d : (d2DepthsAndOk N m S w).1.length = N + m := length_d2DepthsAndOk N m S w
      have hlen_e (x : BitString N) : (d2EvalWires N m S w (List.ofFn x)).length = N + m :=
        length_d2EvalWires N m S w (List.ofFn x)
      have hget_m_mask (j : ℕ) (hj : j < N + m) :
          w.getD (m * d2SlotWidth N S + 2 + j) false =
            decide (∃ a : Fin (Unbounded.signature.Arity (C.program.lines ⟨m, hm_lt⟩).op),
              ((C.program.lines ⟨m, hm_lt⟩).wires a).toNat = j) := by
        have h1 := hget_slot m (2 + j) hm_lt (by unfold d2SlotWidth; omega)
        rw [← Nat.add_assoc] at h1
        rw [h1]
        dsimp only [slot]
        simp only [hm_lt, ↓reduceDIte]
        have hkb : (match (C.program.lines ⟨m, hm_lt⟩).op with
          | .not => [false, false] | .and _ => [false, true] | .or _ => [true, false]).length =
            2 := by cases (C.program.lines ⟨m, hm_lt⟩).op <;> rfl
        rw [List.getD_append_right _ _ false _ (by rw [hkb]; omega), hkb,
          Nat.add_sub_cancel_left, List.getD_eq_getElem _ _ (by simp; omega)]
        simp [List.getElem_range]
      have hwire_d (u : Wire N g) (hu : u.toNat < N + m) :
          (d2DepthsAndOk N m S w).1.getD u.toNat 0 =
            min 3 (C.program.wireDepthsWith Unbounded.andOrCost u) := by
        cases u with
        | input i => exact hdinp i
        | gate j =>
          have hj : j.val < m := by simp at hu; omega
          simpa using hdgate j.val hj
      have hwire_e (x : BitString N) (u : Wire N g) (hu : u.toNat < N + m) :
          (d2EvalWires N m S w (List.ofFn x)).getD u.toNat false =
            Wire.elim x (C.program.eval Unbounded.interpretation x) u := by
        cases u with
        | input i => exact heinp x i
        | gate j =>
          have hj : j.val < m := by simp at hu; omega
          simpa using hegate x j.val hj
      have hget_prefix_d {idx : ℕ} (hidx : idx < N + m) (v : ℕ) :
          ((d2DepthsAndOk N m S w).1 ++ [v]).getD idx 0 = (d2DepthsAndOk N m S w).1.getD idx 0 :=
        List.getD_append _ _ 0 idx (hlen_d.symm ▸ hidx)
      have hget_last_d (v : ℕ) : ((d2DepthsAndOk N m S w).1 ++ [v]).getD (N + m) 0 = v := by
        rw [List.getD_append_right _ _ 0 (N + m) hlen_d.le, hlen_d, Nat.sub_self]; rfl
      have hget_prefix_e (x : BitString N) {idx : ℕ} (hidx : idx < N + m) (v : Bool) :
          ((d2EvalWires N m S w (List.ofFn x)) ++ [v]).getD idx false =
            (d2EvalWires N m S w (List.ofFn x)).getD idx false :=
        List.getD_append _ _ false idx ((hlen_e x).symm ▸ hidx)
      have hget_last_e (x : BitString N) (v : Bool) :
          ((d2EvalWires N m S w (List.ofFn x)) ++ [v]).getD (N + m) false = v := by
        rw [List.getD_append_right _ _ false (N + m) (hlen_e x).le, hlen_e x, Nat.sub_self]; rfl
      have hfold_bound (L : List ℕ) (acc : ℕ) (f : ℕ → ℕ) :
          L.foldl (fun a j => if w.getD (m * d2SlotWidth N S + 2 + j) false then max a (f j) else a)
            acc =
          max acc (Finset.sup (L.toFinset.filter fun j =>
            w.getD (m * d2SlotWidth N S + 2 + j) false = true) f) := by
        induction L generalizing acc with
        | nil => simp
        | cons a as ih =>
          rw [List.foldl_cons, ih, List.toFinset_cons, Finset.filter_insert]
          split_ifs with hwa
          · rw [Finset.sup_insert]; exact max_assoc _ _ _
          · rfl
      have hdep_sup :
          (List.range (N + m)).foldl (fun acc j =>
            if w.getD (m * d2SlotWidth N S + 2 + j) false then
              max acc ((d2DepthsAndOk N m S w).1.getD j 0)
            else acc) 0 =
          min 3 (Finset.univ.sup fun a : Fin (Unbounded.signature.Arity
              (C.program.lines ⟨m, hm_lt⟩).op) =>
            C.program.wireDepthsWith Unbounded.andOrCost
              ((C.program.lines ⟨m, hm_lt⟩).wires a)) := by
        rw [hfold_bound (List.range (N + m)) 0 _, Nat.zero_max]
        let F (a : Fin (Unbounded.signature.Arity (C.program.lines ⟨m, hm_lt⟩).op)) : ℕ :=
          C.program.wireDepthsWith Unbounded.andOrCost ((C.program.lines ⟨m, hm_lt⟩).wires a)
        have hmin_sup : min 3 (Finset.univ.sup F) = Finset.univ.sup fun a => min 3 (F a) := by
          refine Finset.induction_on Finset.univ (by simp) fun a s _ ihs => ?_
          rw [Finset.sup_insert, Finset.sup_insert, min_three_max, ihs]
        rw [hmin_sup]
        apply le_antisymm
        · refine Finset.sup_le fun j hj => ?_
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range] at hj
          rw [hget_m_mask j hj.1, decide_eq_true_eq] at hj
          obtain ⟨a, ha⟩ := hj.2
          rw [← ha, hwire_d _ (ha.symm ▸ hj.1)]
          exact Finset.le_sup (f := fun a => min 3 (F a)) (Finset.mem_univ a)
        · refine Finset.sup_le fun a _ => ?_
          have hlt := hwire_lt m hm_lt a
          rw [← hwire_d _ hlt]
          refine Finset.le_sup (f := fun j => (d2DepthsAndOk N m S w).1.getD j 0) ?_
          simp only [Finset.mem_filter, List.mem_toFinset, List.mem_range, hget_m_mask _ hlt,
            decide_eq_true_eq]
          exact ⟨hlt, ⟨a, rfl⟩⟩
      cases hop : (C.program.lines ⟨m, hm_lt⟩).op with
      | not =>
        have hb0 : w.getD (m * d2SlotWidth N S) false = false := by
          have := hget_slot m 0 hm_lt (by unfold d2SlotWidth; omega)
          simp only [add_zero, slot, hm_lt, ↓reduceDIte, hop] at this; exact this
        have hb1 : w.getD (m * d2SlotWidth N S + 1) false = false := by
          have := hget_slot m 1 hm_lt (by unfold d2SlotWidth; omega)
          simp only [slot, hm_lt, ↓reduceDIte, hop] at this; exact this
        let u := (C.program.lines ⟨m, hm_lt⟩).wires ⟨0, by simp [hop]⟩
        have hu_lt : u.toNat < N + m := hwire_lt m hm_lt ⟨0, by simp [hop]⟩
        have hft : d2FirstTrue w (m * d2SlotWidth N S + 2) (N + m) = some u.toNat := by
          unfold d2FirstTrue
          cases h : (List.range (N + m)).find? fun j =>
              w.getD (m * d2SlotWidth N S + 2 + j) false with
          | none =>
            have hf := List.find?_eq_none.1 h u.toNat (List.mem_range.2 hu_lt)
            rw [hget_m_mask u.toNat hu_lt, decide_eq_true_eq] at hf
            exact absurd ⟨⟨0, by simp [hop]⟩, rfl⟩ hf
          | some j =>
            have hj_lt := List.mem_range.1 (List.mem_of_find?_eq_some h)
            have hj_t := List.find?_some
              (p := fun j => w.getD (m * d2SlotWidth N S + 2 + j) false) h
            rw [hget_m_mask j hj_lt, decide_eq_true_eq] at hj_t
            obtain ⟨a, ha⟩ := hj_t
            have ha0 : a = ⟨0, by simp [hop]⟩ := by
              apply Fin.ext
              have := a.isLt; simp [hop] at this; omega
            rw [← ha, ha0]
        refine ⟨?_, fun i => ?_, fun k hk => ?_, fun x i => ?_, fun x k hk => ?_⟩
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hft, hok, Bool.not_false, Bool.and_self, ↓reduceIte]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [hget_prefix_d (by omega), hdinp i]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          by_cases hkm : k < m
          · rw [hget_prefix_d (by omega), hdgate k hkm]
          · have heq : k = m := by omega
            subst heq
            rw [hget_last_d, hwire_d u hu_lt, Nat.min_eq_right (Nat.min_le_left 3 _),
              Program.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup]
            simp only [hop, Unbounded.andOrCost_not, add_zero]
            congr 1
            have hsing : (Finset.univ : Finset (Fin (Unbounded.signature.Arity
                (C.program.lines ⟨k, hm_lt⟩).op))) = {⟨0, by simp [hop]⟩} := by
              ext a; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
              apply Fin.ext; have := a.isLt; simp [hop] at this; omega
            rw [hsing, Finset.sup_singleton]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          rw [hget_prefix_e x (by omega), heinp x i]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, hft, Bool.not_false, Bool.and_self, ↓reduceIte]
          by_cases hkm : k < m
          · rw [hget_prefix_e x (by omega), hegate x k hkm]
          · have heq : k = m := by omega
            subst heq
            rw [hget_last_e, hwire_e x u hu_lt, ← C.program.lines_eval Unbounded.interpretation x]
            exact (Unbounded.interpretation_of_op_eq_not hop _).symm
      | and r =>
        have hb0 : w.getD (m * d2SlotWidth N S) false = false := by
          have := hget_slot m 0 hm_lt (by unfold d2SlotWidth; omega)
          simp only [add_zero, slot, hm_lt, ↓reduceDIte, hop] at this; exact this
        have hb1 : w.getD (m * d2SlotWidth N S + 1) false = true := by
          have := hget_slot m 1 hm_lt (by unfold d2SlotWidth; omega)
          simp only [slot, hm_lt, ↓reduceDIte, hop] at this; exact this
        refine ⟨?_, fun i => ?_, fun k hk => ?_, fun x i => ?_, fun x k hk => ?_⟩
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hok, Bool.not_false, Bool.not_true, Bool.and_false,
            Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.true_or]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true, Bool.true_or]
          rw [hget_prefix_d (by omega), hdinp i]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true, Bool.true_or]
          by_cases hkm : k < m
          · rw [hget_prefix_d (by omega), hdgate k hkm]
          · have heq : k = m := by omega
            subst heq
            have hcost : Unbounded.andOrCost (C.program.lines ⟨k, hm_lt⟩).op = 1 := by
              rw [hop]; rfl
            rw [hget_last_d, hdep_sup, min_three_add_one,
              Program.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup, hcost]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true]
          rw [hget_prefix_e x (by omega), heinp x i]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, Bool.not_false, Bool.not_true, Bool.and_false, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true]
          by_cases hkm : k < m
          · rw [hget_prefix_e x (by omega), hegate x k hkm]
          · have heq : k = m := by omega
            subst heq
            rw [hget_last_e, ← C.program.lines_eval Unbounded.interpretation x, Bool.eq_iff_iff,
              Line.eval]
            dsimp only [Function.comp_def]
            rw [Unbounded.interpretation_of_op_eq_and hop, List.all_eq_true]
            constructor
            · intro h a
              have hlt := hwire_lt k hm_lt a
              rw [← hwire_e x _ hlt]
              have h1 := h _ (List.mem_range.2 hlt)
              rw [hget_m_mask _ hlt, decide_eq_true ⟨a, rfl⟩] at h1
              simpa using h1
            · intro h j hj
              have hlt := List.mem_range.1 hj
              rw [hget_m_mask j hlt]
              by_cases hex : ∃ a : Fin (Unbounded.signature.Arity
                  (C.program.lines ⟨k, hm_lt⟩).op), ((C.program.lines ⟨k, hm_lt⟩).wires a).toNat = j
              · obtain ⟨a, ha⟩ := hex
                rw [decide_eq_true ⟨a, ha⟩, Bool.not_true, Bool.false_or, ← ha,
                  hwire_e x _ (ha.symm ▸ hlt)]
                exact h a
              · rw [decide_eq_false hex]; rfl
      | or r =>
        have hb0 : w.getD (m * d2SlotWidth N S) false = true := by
          have := hget_slot m 0 hm_lt (by unfold d2SlotWidth; omega)
          simp only [add_zero, slot, hm_lt, ↓reduceDIte, hop] at this; exact this
        have hb1 : w.getD (m * d2SlotWidth N S + 1) false = false := by
          have := hget_slot m 1 hm_lt (by unfold d2SlotWidth; omega)
          simp only [slot, hm_lt, ↓reduceDIte, hop] at this; exact this
        refine ⟨?_, fun i => ?_, fun k hk => ?_, fun x i => ?_, fun x k hk => ?_⟩
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, hok, Bool.not_true, Bool.not_false, Bool.false_and,
            Bool.false_eq_true, ↓reduceIte, Bool.and_true, Bool.or_true]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true, Bool.or_true]
          rw [hget_prefix_d (by omega), hdinp i]
        · rw [d2DepthsAndOk_succ]; unfold d2DepthStep; dsimp only
          simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true, Bool.or_true]
          by_cases hkm : k < m
          · rw [hget_prefix_d (by omega), hdgate k hkm]
          · have heq : k = m := by omega
            subst heq
            have hcost : Unbounded.andOrCost (C.program.lines ⟨k, hm_lt⟩).op = 1 := by
              rw [hop]; rfl
            rw [hget_last_d, hdep_sup, min_three_add_one,
              Program.depthsWith_eq_depthWith_lines, Line.depthWith_eq_sup, hcost]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true]
          rw [hget_prefix_e x (by omega), heinp x i]
        · rw [d2EvalWires_succ]; unfold d2EvalStep; dsimp only
          simp only [hb0, hb1, Bool.not_true, Bool.not_false, Bool.false_and, Bool.false_eq_true,
            ↓reduceIte, Bool.and_true]
          by_cases hkm : k < m
          · rw [hget_prefix_e x (by omega), hegate x k hkm]
          · have heq : k = m := by omega
            subst heq
            rw [hget_last_e, ← C.program.lines_eval Unbounded.interpretation x, Bool.eq_iff_iff,
              Line.eval]
            dsimp only [Function.comp_def]
            rw [Unbounded.interpretation_of_op_eq_or hop, List.any_eq_true]
            constructor
            · rintro ⟨j, hj, h1⟩
              have hlt := List.mem_range.1 hj
              rw [Bool.and_eq_true, hget_m_mask j hlt, decide_eq_true_eq] at h1
              obtain ⟨⟨a, ha⟩, hval⟩ := h1
              refine ⟨a, ?_⟩
              rw [← hwire_e x _ (ha.symm ▸ hlt), ha]
              exact hval
            · rintro ⟨a, ha⟩
              have hlt := hwire_lt k hm_lt a
              refine ⟨((C.program.lines ⟨k, hm_lt⟩).wires a).toNat, List.mem_range.2 hlt, ?_⟩
              rw [Bool.and_eq_true, hget_m_mask _ hlt, decide_eq_true ⟨a, rfl⟩,
                hwire_e x _ hlt]
              exact ⟨rfl, ha⟩
  obtain ⟨hok, hdinp, hdgate, heinp, hegate⟩ := hmain g le_rfl
  refine ⟨hw_len, ?_, fun x => ?_⟩
  · unfold validD2Cert
    rw [hout_ft]
    change (d2DepthsAndOk N g S w).2 &&
      decide ((d2DepthsAndOk N g S w).1.getD (C.outputs 0).toNat 3 ≤ 2) = true
    rw [hok, Bool.true_and]
    have hle : (d2DepthsAndOk N g S w).1.getD (C.outputs 0).toNat 3 ≤ 2 := by
      have hout_lt : (C.outputs 0).toNat < N + g := (C.outputs 0).toNat_lt
      have hget3 : (d2DepthsAndOk N g S w).1.getD (C.outputs 0).toNat 3 =
          (d2DepthsAndOk N g S w).1.getD (C.outputs 0).toNat 0 := by
        rw [List.getD_eq_getElem _ _ (by rw [length_d2DepthsAndOk]; exact hout_lt),
          List.getD_eq_getElem _ _ (by rw [length_d2DepthsAndOk]; exact hout_lt)]
      rw [hget3]
      have hwd : C.program.wireDepthsWith Unbounded.andOrCost (C.outputs 0) ≤ 2 :=
        (C.wireDepthsWith_outputs_le_depthWith Unbounded.andOrCost 0).trans hdep
      cases hu : C.outputs 0 with
      | input i =>
        rw [Wire.toNat_input, hdinp i]
        omega
      | gate k =>
        have hk := hdgate k.val k.isLt
        rw [Wire.toNat_gate, hk]
        rw [hu, Program.wireDepthsWith_gateWire] at hwd
        change min 3 (C.program.depthsWith Unbounded.andOrCost k) ≤ 2
        omega
    simp only [decide_eq_true_eq]
    exact hle
  · unfold evalD2Cert
    rw [hout_ft]
    change (d2EvalWires N g S w (List.ofFn x)).getD (C.outputs 0).toNat false =
      Wire.elim x (C.program.eval Unbounded.interpretation x) (C.outputs 0)
    cases hu : C.outputs 0 with
    | input i =>
      rw [Wire.toNat_input, Wire.elim_input]
      exact heinp x i
    | gate k =>
      rw [Wire.toNat_gate, Wire.elim_gate]
      exact hegate x k.val k.isLt

end Papers.toc_v013a004
