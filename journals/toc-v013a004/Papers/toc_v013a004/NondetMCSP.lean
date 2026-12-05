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
public import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin
public import CslibFrontier.Computability.Complexity.Classes.EXP
public import CslibFrontier.Computability.Complexity.Classes.PH
import Papers.toc_v013a004.BuhrmanFortnowThierauf
import Papers.toc_v013a004.DepthTwoCert
import Papers.toc_v013a004.NondetDepthTwoSearch
import CslibFrontier.Computability.Circuit.Boolean.Substitution
import CslibFrontier.Computability.Circuit.Depth
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Computability.Circuit.WireNumber
import CslibFrontier.Computability.Complexity.Classes.ArthurMerlin.PH
import CslibFrontier.Computability.Complexity.Classes.EXP.Padding
import CslibFrontier.Computability.Complexity.Classes.Inclusions
import CslibFrontier.Computability.MCSP.NP
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunPropLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import CslibFrontier.Tactic.EncLen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hardness of Nondeterministic MCSP Implies `EXP ⊄ P/poly` (Section 4.3)

Formalizes **Theorem 1.9** of Murray and Williams (2017) for both the general nondeterministic
circuit version (`NMCSP`) and the depth-two unbounded fan-in nondeterministic version
(`NMCSPDepthTwo`), together with the immediate `Σ₂P`-hardness corollaries (since `MA ⊆ Σ₂P`).

## Main results

* `Papers.«toc-v013a004».hasNondetDepthTwoSize_of_complexity_le`: Tseitin CNF conversion showing
  every Boolean function of deterministic De Morgan circuit complexity at most `s` has a depth-two
  unbounded fan-in nondeterministic circuit of size at most `10 * s + 3`.
* `Papers.«toc-v013a004».theorem_1_9_nmcsp_ma_hardness`: if `NMCSP` is `MA`-hard under
  polynomial-time reductions, then `EXP ⊄ P/poly`.
* `Papers.«toc-v013a004».theorem_1_9_nmcsp_depth_two_ma_hardness`: if `NMCSPDepthTwo` is
  `MA`-hard under polynomial-time reductions, then `EXP ⊄ P/poly`.
* `Papers.«toc-v013a004».theorem_1_9_nmcsp_sigma2p_hardness`,
  `Papers.«toc-v013a004».theorem_1_9_nmcsp_depth_two_sigma2p_hardness`: corresponding
  `Σ₂P`-hardness corollaries.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Cslib.Complexity Cslib.MCSP
open Turing Turing.MultiTapeTM Polynomial Filter

/-! ### Part 1: Tseitin CNF Conversion (`complexity ≤ s → HasNondetDepthTwoSize (10 * s + 3)`) -/

private def litCircuit (N : ℕ) (lit : Fin N × Bool) : Circuit Unbounded.signature N 1 :=
  if lit.2 then Circuit.wiring Unbounded.signature (fun _ => lit.1)
  else Circuit.oneGate (σ := Unbounded.signature) .not (fun _ => lit.1)

private theorem eval_litCircuit (N : ℕ) (lit : Fin N × Bool) (x : BitString N) :
    (litCircuit N lit).eval Unbounded.interpretation x 0 = (x lit.1 == lit.2) := by
  unfold litCircuit
  cases h : lit.2 <;> simp [Circuit.eval_wiring]

private theorem size_litCircuit_le (N : ℕ) (lit : Fin N × Bool) : (litCircuit N lit).size ≤ 1 := by
  unfold litCircuit; split_ifs <;> simp

private theorem depthWith_litCircuit (N : ℕ) (lit : Fin N × Bool) :
    (litCircuit N lit).depthWith Unbounded.andOrCost ≤ 0 := by
  unfold litCircuit
  split_ifs <;> simp

private def clauseCircuit (N : ℕ) (cl : List (Fin N × Bool)) : Circuit Unbounded.signature N 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.or cl.length) id).comp
    (Circuit.pi fun a : Fin cl.length => litCircuit N cl[a])

private theorem eval_clauseCircuit (N : ℕ) (cl : List (Fin N × Bool)) (x : BitString N) :
    (clauseCircuit N cl).eval Unbounded.interpretation x 0 = true ↔
      ∃ l ∈ cl, x l.1 = l.2 := by
  simp only [clauseCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, id_eq,
    Unbounded.interpretation_or, decide_eq_true_eq, eval_litCircuit, beq_iff_eq]
  constructor
  · rintro ⟨a, ha⟩; exact ⟨cl[a], List.getElem_mem a.isLt, ha⟩
  · rintro ⟨l, hl, hxl⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hl
    exact ⟨⟨i, hi⟩, hxl⟩

private theorem size_clauseCircuit_le (N : ℕ) (cl : List (Fin N × Bool)) :
    (clauseCircuit N cl).size ≤ 1 + cl.length := by
  simp only [clauseCircuit, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  have hsum : (∑ a : Fin cl.length, (litCircuit N cl[a]).size) ≤ ∑ _a : Fin cl.length, 1 :=
    Finset.sum_le_sum fun a _ => size_litCircuit_le N cl[a]
  simp only [Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one] at hsum
  rw [Nat.add_comm]
  exact Nat.add_le_add_left hsum 1

private theorem depthWith_clauseCircuit (N : ℕ) (cl : List (Fin N × Bool)) :
    (clauseCircuit N cl).depthWith Unbounded.andOrCost ≤ 1 := by
  unfold clauseCircuit
  refine (Circuit.depthWith_comp_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans ?_
  have h1 : (Circuit.oneGate (σ := Unbounded.signature) (.or cl.length) id).depthWith
      Unbounded.andOrCost = 1 := by simp
  have h2 : (Circuit.pi fun a : Fin cl.length => litCircuit N cl[a]).depthWith
      Unbounded.andOrCost ≤ 0 :=
    Circuit.depthWith_pi_le _ _ fun a => depthWith_litCircuit N cl[a]
  omega

private def cnfCircuit (N : ℕ) (clauses : List (List (Fin N × Bool))) :
    Circuit Unbounded.signature N 1 :=
  (Circuit.oneGate (σ := Unbounded.signature) (.and clauses.length) id).comp
    (Circuit.pi fun c : Fin clauses.length => clauseCircuit N clauses[c])

private theorem eval_cnfCircuit (N : ℕ) (clauses : List (List (Fin N × Bool))) (x : BitString N) :
    (cnfCircuit N clauses).eval Unbounded.interpretation x 0 = true ↔
      ∀ cl ∈ clauses, ∃ l ∈ cl, x l.1 = l.2 := by
  simp only [cnfCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi, id_eq,
    Unbounded.interpretation_and, decide_eq_true_eq, eval_clauseCircuit]
  constructor
  · intro h cl hcl
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hcl
    exact h ⟨i, hi⟩
  · intro h c
    exact h clauses[c] (List.getElem_mem c.isLt)

private theorem size_cnfCircuit_le (N : ℕ) (clauses : List (List (Fin N × Bool))) :
    (cnfCircuit N clauses).size ≤
      1 + clauses.length + (clauses.map List.length).sum := by
  simp only [cnfCircuit, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi]
  have hsum : (∑ c : Fin clauses.length, (clauseCircuit N clauses[c]).size) ≤
      ∑ c : Fin clauses.length, (1 + clauses[c].length) :=
    Finset.sum_le_sum fun c _ => size_clauseCircuit_le N clauses[c]
  have hfin : (∑ c : Fin clauses.length, (1 + clauses[c].length)) =
      clauses.length + (clauses.map List.length).sum := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    congr 1
    clear hsum
    induction clauses with
    | nil => simp
    | cons a as ih =>
      simp only [List.length_cons, List.map_cons, List.sum_cons, Fin.sum_univ_succ]
      exact congrArg (a.length + ·) ih
  have hle : (∑ c : Fin clauses.length, (clauseCircuit N clauses[c]).size) ≤
      clauses.length + (clauses.map List.length).sum := hsum.trans_eq hfin
  rw [Nat.add_comm _ 1]
  exact (Nat.add_le_add_left hle 1).trans_eq (Nat.add_assoc 1 _ _).symm

private theorem depthWith_cnfCircuit (N : ℕ) (clauses : List (List (Fin N × Bool))) :
    (cnfCircuit N clauses).depthWith Unbounded.andOrCost ≤ 2 := by
  unfold cnfCircuit
  refine (Circuit.depthWith_comp_le (σ := Unbounded.signature) Unbounded.andOrCost _ _).trans ?_
  have h1 : (Circuit.oneGate (σ := Unbounded.signature) (.and clauses.length) id).depthWith
      Unbounded.andOrCost = 1 := by simp
  have h2 : (Circuit.pi fun c : Fin clauses.length => clauseCircuit N clauses[c]).depthWith
      Unbounded.andOrCost ≤ 1 :=
    Circuit.depthWith_pi_le _ _ fun c => depthWith_clauseCircuit N clauses[c]
  omega

private def wireToFin {n g : ℕ} (w : Wire n g) : Fin (n + g) :=
  ⟨w.toNat, w.toNat_lt⟩

private theorem fin_append_wireToFin {n g : ℕ} (x : BitString n) (y : BitString g)
    (w : Wire n g) : Fin.append x y (wireToFin w) = Wire.elim x y w := by
  cases w with
  | input i =>
    have : wireToFin (g := g) (.input i) = Fin.castAdd g i := by ext; simp [wireToFin]
    rw [this, Fin.append_left]; rfl
  | gate j =>
    have : wireToFin (n := n) (.gate j) = Fin.natAdd n j := by ext; simp [wireToFin]
    rw [this, Fin.append_right]; rfl

private def gateClauses {n g : ℕ} (k : Fin g) (line : Line Boolean.signature n g) :
    List (List (Fin (n + g) × Bool)) :=
  let yk : Fin (n + g) := Fin.natAdd n k
  match h : line.op with
  | .const true => [[(yk, true)]]
  | .const false => [[(yk, false)]]
  | .not =>
    let u := wireToFin (line.wires ⟨0, by simp [h]⟩)
    [[(yk, true), (u, true)], [(yk, false), (u, false)]]
  | .and =>
    let u := wireToFin (line.wires ⟨0, by simp [h]⟩)
    let v := wireToFin (line.wires ⟨1, by simp [h]⟩)
    [[(yk, false), (u, true)], [(yk, false), (v, true)], [(yk, true), (u, false), (v, false)]]
  | .or =>
    let u := wireToFin (line.wires ⟨0, by simp [h]⟩)
    let v := wireToFin (line.wires ⟨1, by simp [h]⟩)
    [[(yk, true), (u, false)], [(yk, true), (v, false)], [(yk, false), (u, true), (v, true)]]

private theorem gateClauses_sat_iff {n g : ℕ} (k : Fin g) (line : Line Boolean.signature n g)
    (x : BitString n) (y : BitString g) :
    (∀ cl ∈ gateClauses k line, ∃ l ∈ cl, Fin.append x y l.1 = l.2) ↔
      y k = interpretation line.op (fun a => Wire.elim x y (line.wires a)) := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b =>
    cases b <;> simp [gateClauses, interpretation, Fin.append_right]
  | not =>
    simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left, Fin.append_right, fin_append_wireToFin,
      interpretation]
    rw [show (⟨0, by simp⟩ : Fin 1) = 0 from rfl]
    cases y k <;> cases Wire.elim x y (wires 0) <;> decide
  | and =>
    simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left, Fin.append_right, fin_append_wireToFin,
      interpretation]
    rw [show (⟨0, by simp⟩ : Fin 2) = 0 from rfl, show (⟨1, by simp⟩ : Fin 2) = 1 from rfl]
    cases y k <;> cases Wire.elim x y (wires 0) <;> cases Wire.elim x y (wires 1) <;> decide
  | or =>
    simp only [gateClauses, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, exists_eq_or_imp, exists_eq_left, Fin.append_right, fin_append_wireToFin,
      interpretation]
    rw [show (⟨0, by simp⟩ : Fin 2) = 0 from rfl, show (⟨1, by simp⟩ : Fin 2) = 1 from rfl]
    cases y k <;> cases Wire.elim x y (wires 0) <;> cases Wire.elim x y (wires 1) <;> decide

private theorem gateClauses_size_le {n g : ℕ} (k : Fin g) (line : Line Boolean.signature n g) :
    (gateClauses k line).length + ((gateClauses k line).map List.length).sum ≤ 10 := by
  rcases line with ⟨op, wires⟩
  cases op with
  | const b => cases b <;> simp [gateClauses]
  | not => simp [gateClauses]
  | and => simp [gateClauses]
  | or => simp [gateClauses]

/-- **Tseitin CNF conversion** (Section 4.3): every Boolean function of deterministic De Morgan
circuit complexity at most `s` has a depth-two unbounded fan-in nondeterministic circuit of size
at most `10 * s + 3`. -/
theorem hasNondetDepthTwoSize_of_complexity_le {n s : ℕ} {f : BooleanFunction n}
    (hf : complexity interpretation (single f) ≤ s) :
    HasNondetDepthTwoSize f (10 * s + 3) := by
  obtain ⟨C, hC_comp, hC_sz⟩ := complexity_le_iff.1 hf
  let g := C.size
  let clauses : List (List (Fin (n + g) × Bool)) :=
    [(wireToFin (C.outputs 0), true)] ::
      (List.finRange g).flatMap fun k => gateClauses k (C.program.lines k)
  let D : Circuit Unbounded.signature (n + g) 1 := cnfCircuit (n + g) clauses
  have hD_sz : D.size ≤ 10 * s + 3 := by
    have hflat : ∀ (l : List (Fin g)),
        (l.flatMap fun k => gateClauses k (C.program.lines k)).length +
          ((l.flatMap fun k => gateClauses k (C.program.lines k)).map List.length).sum ≤
          10 * l.length := by
      intro l
      induction l with
      | nil => simp
      | cons k ks ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_append, List.sum_append,
          List.length_cons]
        have hk := gateClauses_size_le k (C.program.lines k)
        omega
    have h1 := size_cnfCircuit_le (n + g) clauses
    have h2 := hflat (List.finRange g)
    rw [List.length_finRange] at h2
    have hclauses_len : clauses.length =
        ((List.finRange g).flatMap fun k => gateClauses k (C.program.lines k)).length + 1 := rfl
    have hclauses_sum : (clauses.map List.length).sum =
        1 + (((List.finRange g).flatMap fun k =>
          gateClauses k (C.program.lines k)).map List.length).sum := rfl
    have hD_le : D.size ≤ 1 + clauses.length + (clauses.map List.length).sum := h1
    have hg_le : g ≤ s := hC_sz
    omega
  refine ⟨g, D, by exact hC_sz.trans (by omega), depthWith_cnfCircuit _ _, hD_sz, fun x => ?_⟩
  rw [← Circuit.computes_single_iff.1 hC_comp x]
  constructor
  · intro htrue
    refine ⟨C.program.eval interpretation x, ?_⟩
    rw [eval_cnfCircuit]
    intro cl hcl
    simp only [clauses, List.mem_cons, List.mem_flatMap, List.mem_finRange, true_and] at hcl
    rcases hcl with rfl | ⟨k, hclk⟩
    · refine ⟨(wireToFin (C.outputs 0), true), List.mem_singleton.2 rfl, ?_⟩
      rw [fin_append_wireToFin]
      exact htrue
    · exact (gateClauses_sat_iff k (C.program.lines k) x _).2
        (C.program.lines_eval interpretation x k).symm cl hclk
  · rintro ⟨y, hy⟩
    rw [eval_cnfCircuit] at hy
    have hy_eq : y = C.program.eval interpretation x := by
      apply C.program.eq_eval_of_forall_lines_eval interpretation x y
      intro k
      exact ((gateClauses_sat_iff k (C.program.lines k) x y).1 fun cl hcl =>
        hy cl (List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨k, List.mem_finRange k, hcl⟩))).symm
    obtain ⟨l, hl, hxl⟩ := hy [(wireToFin (C.outputs 0), true)] List.mem_cons_self
    rw [List.mem_singleton] at hl
    subst hl
    rw [fin_append_wireToFin, hy_eq] at hxl
    exact hxl

/-! ### Part 2: Bounded Nondeterministic Circuit Search for `NMCSP` -/

private theorem two_pow_mul_le_of_le_log_nmcsp {c B : ℕ} (h : c ≤ Nat.log 2 B) :
    2 ^ c * (2 * c + 1) ≤ 2 * (B + 1) ^ 2 := by
  have hpow : 2 ^ c ≤ B + 1 :=
    (Nat.pow_le_pow_right (by norm_num) h).trans (Nat.pow_log_le_add_one 2 B)
  have hlin : 2 * c + 1 ≤ 2 * (B + 1) := by
    have := Nat.log_le_self 2 B
    omega
  calc 2 ^ c * (2 * c + 1) ≤ (B + 1) * (2 * (B + 1)) := Nat.mul_le_mul hpow hlin
    _ = 2 * (B + 1) ^ 2 := by ring

private def boundedNMCSPSearch (T : List Bool) (S K : ℕ) : Bool :=
  let n := Nat.log 2 T.length
  let logK := Nat.log 2 K
  let mMax := min S logK
  (List.range (mMax + 1)).any fun m =>
    let cLen := min (certLength (n + m) S) logK
    (BitString.enumList cLen).any fun u =>
      MCSP.validCertificate (n + m) S u &&
      (BitString.enumList n).all fun x =>
        MCSP.tableValue T x ==
          (BitString.enumList m).any fun y =>
            MCSP.evalCertificate (n + m) S u (x ++ y)

private theorem boundedNMCSPSearch_ofFn_eq_true_iff (inst : MCSP.Instance) {S K : ℕ}
    (hS : S ≤ Nat.log 2 K) (hcert : certLength (inst.arity + S) S ≤ Nat.log 2 K) :
    boundedNMCSPSearch (List.ofFn inst.table) S K = true ↔
      HasNondetCircuitSize inst.function S := by
  have hlogT : Nat.log 2 (List.ofFn inst.table).length = inst.arity := by
    rw [List.length_ofFn, Nat.log_pow Nat.one_lt_two]
  have hmMax : min S (Nat.log 2 K) = S := Nat.min_eq_left hS
  unfold boundedNMCSPSearch
  simp only [hlogT, hmMax, List.any_eq_true, List.mem_range, Nat.lt_succ_iff, Bool.and_eq_true,
    List.all_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨m, hm, u, _, hvalid, hall⟩
    obtain ⟨C, hC_sz, hC_ev⟩ := MCSP.exists_circuit_of_validCertificate hvalid
    refine ⟨m, C, hm, hC_sz, fun x => ?_⟩
    have hx := hall (List.ofFn x) (BitString.mem_enumList.2 List.length_ofFn)
    rw [MCSP.tableValue_ofFn] at hx
    rw [hx, List.any_eq_true]
    constructor
    · rintro ⟨y, hy, hev⟩
      have hy_len : y.length = m := BitString.mem_enumList.1 hy
      refine ⟨BitString.ofList m y, ?_⟩
      rw [hC_ev, List.ofFn_fin_append, BitString.ofFn_ofList hy_len]
      exact hev
    · rintro ⟨y, hy⟩
      refine ⟨List.ofFn y, BitString.mem_enumList.2 List.length_ofFn, ?_⟩
      rw [← List.ofFn_fin_append, ← hC_ev]
      exact hy
  · rintro ⟨m, C, hm, hC_sz, hev⟩
    have hc_le : certLength (inst.arity + m) S ≤ Nat.log 2 K := by
      have hmono : certLength (inst.arity + m) S ≤ certLength (inst.arity + S) S := by
        unfold certLength; gcongr
      exact hmono.trans hcert
    obtain ⟨u, hu_len, hvalid, hu_ev⟩ := MCSP.exists_validCertificate_of_circuit C hC_sz
    refine ⟨m, hm, u, BitString.mem_enumList.2 (by rw [Nat.min_eq_left hc_le]; exact hu_len),
      hvalid, fun x hx => ?_⟩
    have hx_len : x.length = inst.arity := BitString.mem_enumList.1 hx
    let x' : BitString inst.arity := BitString.ofList inst.arity x
    have hx' : List.ofFn x' = x := BitString.ofFn_ofList hx_len
    rw [← hx', MCSP.tableValue_ofFn, Bool.eq_iff_iff, hev x', List.any_eq_true]
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨List.ofFn y, BitString.mem_enumList.2 List.length_ofFn, ?_⟩
      rw [← List.ofFn_fin_append, hu_ev]
      exact hy
    · rintro ⟨y, hy, hval⟩
      have hy_len : y.length = m := BitString.mem_enumList.1 hy
      refine ⟨BitString.ofList m y, ?_⟩
      rw [← hu_ev, List.ofFn_fin_append, BitString.ofFn_ofList hy_len]
      exact hval

section NMCSPPolyTime

open ComputableInPolyTime

attribute [local irreducible] ComputableInPolyTime

private theorem computableInPolyTime_boundedNMCSPSearch {γ : Type} {encIn : γ ↪ List Bool}
    {T : γ → List Bool} {S K : γ → ℕ}
    (hT : ComputableInPolyTime T encIn encBits)
    (hS : ComputableInPolyTime S encIn encUnary)
    (hK : ComputableInPolyTime K encIn encUnary) :
    ComputableInPolyTime (fun a => boundedNMCSPSearch (T a) (S a) (K a)) encIn encBool := by
  let n (a : γ) : ℕ := Nat.log 2 (T a).length
  let logK (a : γ) : ℕ := Nat.log 2 (K a)
  let mMax (a : γ) : ℕ := min (S a) (logK a)
  have hn : ComputableInPolyTime n encIn encUnary :=
    binary_log_two.comp (unary_to_binary.comp (length_bits.comp hT))
  have hlogK : ComputableInPolyTime logK encIn encUnary :=
    binary_log_two.comp (unary_to_binary.comp hK)
  have hmMax : ComputableInPolyTime mMax encIn encUnary := by
    change ComputableInPolyTime (fun a => min (S a) (logK a)) encIn encUnary
    simpa only [Nat.min_def] using ite_decide (unary_le' hS hlogK) hS hlogK
  obtain ⟨c_K, d_K, hK_len⟩ := hK.polyBounded_length.exists_le
  simp only [encUnary_apply, List.length_replicate] at hK_len
  obtain ⟨c_T, d_T, hT_len⟩ := hT.polyBounded_length.exists_le
  simp only [encBits_apply] at hT_len
  let sizeK (L : ℕ) : ℕ := 2 * (c_K * (L + 1) ^ d_K + 1) ^ 2
  have hsizeK : PolynomiallyBounded sizeK := by unfold sizeK; fun_prop
  let sizeT (L : ℕ) : ℕ := 2 * (c_T * (L + 1) ^ d_T + 1) ^ 2
  have hsizeT : PolynomiallyBounded sizeT := by unfold sizeT; fun_prop
  let enc1 := encPair encIn encUnary
  let enc2 := encPair enc1 encBits
  let enc3 := encPair enc2 encBits
  have hm_cap : ComputableInPolyTime (fun r : ((γ × ℕ) × List Bool) × List Bool =>
      min r.1.1.2 (logK r.1.1.1)) enc3 encUnary := by
    have h1 : ComputableInPolyTime (fun r : ((γ × ℕ) × List Bool) × List Bool => r.1.1.2)
        enc3 encUnary := (snd encIn encUnary).comp ((fst enc1 encBits).comp (fst enc2 encBits))
    have h2 : ComputableInPolyTime (fun r : ((γ × ℕ) × List Bool) × List Bool => logK r.1.1.1)
        enc3 encUnary :=
      hlogK.comp ((fst encIn encUnary).comp ((fst enc1 encBits).comp (fst enc2 encBits)))
    simpa only [Nat.min_def] using ite_decide (unary_le' h1 h2) h1 h2
  have henumY : ComputableInPolyTime
      (fun r : ((γ × ℕ) × List Bool) × List Bool => BitString.enumList (min r.1.1.2 (logK r.1.1.1)))
      enc3 (encList encBits) := by
    refine bitsEnumList hm_cap hsizeK fun r => ?_
    have hlen_a : (encIn r.1.1.1).length ≤ (enc3 r).length :=
      (length_le_encPair_left _ _ _).trans
        ((length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _))
    have hKa : K r.1.1.1 + 1 ≤ c_K * ((enc3 r).length + 1) ^ d_K + 1 :=
      Nat.add_le_add_right ((hK_len r.1.1.1).trans (by gcongr)) 1
    calc 2 ^ min r.1.1.2 (logK r.1.1.1) * (2 * min r.1.1.2 (logK r.1.1.1) + 1)
        ≤ 2 * (K r.1.1.1 + 1) ^ 2 := two_pow_mul_le_of_le_log_nmcsp (Nat.min_le_right _ _)
      _ ≤ sizeK (enc3 r).length := by unfold sizeK; gcongr
  have hevalY : ComputableInPolyTime
      (fun q : (((γ × ℕ) × List Bool) × List Bool) × List Bool =>
        MCSP.evalCertificate (n q.1.1.1.1 + q.1.1.1.2) (S q.1.1.1.1) q.1.1.2 (q.1.2 ++ q.2))
      (encPair enc3 encBits) encBool := by
    let p3 := fst enc3 encBits
    let p2 := (fst enc2 encBits).comp p3
    let p1 := (fst enc1 encBits).comp p2
    have h_a : ComputableInPolyTime
        (fun q : (((γ × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.1.1)
        (encPair enc3 encBits) encIn := (fst encIn encUnary).comp p1
    have h_m : ComputableInPolyTime
        (fun q : (((γ × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.1.2)
        (encPair enc3 encBits) encUnary := (snd encIn encUnary).comp p1
    have h_u : ComputableInPolyTime
        (fun q : (((γ × ℕ) × List Bool) × List Bool) × List Bool => q.1.1.2)
        (encPair enc3 encBits) encBits := (snd enc1 encBits).comp p2
    have h_xy : ComputableInPolyTime
        (fun q : (((γ × ℕ) × List Bool) × List Bool) × List Bool => q.1.2 ++ q.2)
        (encPair enc3 encBits) encBits := bitsAppend ((snd enc2 encBits).comp p3) (snd enc3 encBits)
    exact MCSP.computableInPolyTime_evalCertificate ((hn.comp h_a).unary_add' h_m) (hS.comp h_a)
      h_u h_xy
  have hcheckX : ComputableInPolyTime
      (fun r : ((γ × ℕ) × List Bool) × List Bool =>
        MCSP.tableValue (T r.1.1.1) r.2 ==
          (BitString.enumList (min r.1.1.2 (logK r.1.1.1))).any fun y =>
            MCSP.evalCertificate (n r.1.1.1 + r.1.1.2) (S r.1.1.1) r.1.2 (r.2 ++ y))
      enc3 encBool := by
    have h_a : ComputableInPolyTime (fun r : ((γ × ℕ) × List Bool) × List Bool => r.1.1.1)
        enc3 encIn := (fst encIn encUnary).comp ((fst enc1 encBits).comp (fst enc2 encBits))
    have htv : ComputableInPolyTime
        (fun r : ((γ × ℕ) × List Bool) × List Bool => MCSP.tableValue (T r.1.1.1) r.2)
        enc3 encBool :=
      MCSP.computableInPolyTime_tableValue.comp ((hT.comp h_a).prod (snd _ _))
    exact htv.beq (anyWithInput henumY hevalY)
  have henumX : ComputableInPolyTime
      (fun p : (γ × ℕ) × List Bool => BitString.enumList (n p.1.1)) enc2 (encList encBits) := by
    have h_a : ComputableInPolyTime (fun p : (γ × ℕ) × List Bool => p.1.1) enc2 encIn :=
      (fst encIn encUnary).comp (fst enc1 encBits)
    refine bitsEnumList (hn.comp h_a) hsizeT fun p => ?_
    have hlen_a : (encIn p.1.1).length ≤ (enc2 p).length :=
      (length_le_encPair_left _ _ _).trans (length_le_encPair_left _ _ _)
    have hTa : (T p.1.1).length + 1 ≤ c_T * ((enc2 p).length + 1) ^ d_T + 1 :=
      Nat.add_le_add_right ((hT_len p.1.1).trans (by gcongr)) 1
    calc 2 ^ n p.1.1 * (2 * n p.1.1 + 1)
        ≤ 2 * ((T p.1.1).length + 1) ^ 2 := two_pow_mul_le_of_le_log_nmcsp le_rfl
      _ ≤ sizeT (enc2 p).length := by unfold sizeT; gcongr
  have hcheckU : ComputableInPolyTime
      (fun p : (γ × ℕ) × List Bool =>
        MCSP.validCertificate (n p.1.1 + p.1.2) (S p.1.1) p.2 &&
        (BitString.enumList (n p.1.1)).all fun x =>
          MCSP.tableValue (T p.1.1) x ==
            (BitString.enumList (min p.1.2 (logK p.1.1))).any fun y =>
              MCSP.evalCertificate (n p.1.1 + p.1.2) (S p.1.1) p.2 (x ++ y))
      enc2 encBool := by
    have h_a : ComputableInPolyTime (fun p : (γ × ℕ) × List Bool => p.1.1) enc2 encIn :=
      (fst encIn encUnary).comp (fst enc1 encBits)
    have h_m : ComputableInPolyTime (fun p : (γ × ℕ) × List Bool => p.1.2) enc2 encUnary :=
      (snd encIn encUnary).comp (fst enc1 encBits)
    have hval := MCSP.computableInPolyTime_validCertificate ((hn.comp h_a).unary_add' h_m)
      (hS.comp h_a) (snd _ _)
    exact hval.bool_and' (allWithInput henumX hcheckX)
  have hcLen : ComputableInPolyTime
      (fun p : γ × ℕ => min (certLength (n p.1 + p.2) (S p.1)) (logK p.1)) enc1 encUnary := by
    have h_a : ComputableInPolyTime (fun p : γ × ℕ => p.1) enc1 encIn := fst _ _
    have hcert : ComputableInPolyTime (fun p : γ × ℕ => certLength (n p.1 + p.2) (S p.1))
        enc1 encUnary := by
      have hnm : ComputableInPolyTime (fun p : γ × ℕ => n p.1 + p.2) enc1 encUnary :=
        (hn.comp h_a).unary_add' (snd _ _)
      have hSp : ComputableInPolyTime (fun p : γ × ℕ => S p.1) enc1 encUnary := hS.comp h_a
      have hns := hnm.unary_add' hSp
      unfold certLength
      exact (hSp.unary_add' hns).unary_add'
        (hSp.unary_mul' ((const 3).unary_add' ((const 2).unary_mul' hns)))
    have hlk : ComputableInPolyTime (fun p : γ × ℕ => logK p.1) enc1 encUnary := hlogK.comp h_a
    simpa only [Nat.min_def] using ite_decide (unary_le' hcert hlk) hcert hlk
  have henumU : ComputableInPolyTime
      (fun p : γ × ℕ => BitString.enumList (min (certLength (n p.1 + p.2) (S p.1)) (logK p.1)))
      enc1 (encList encBits) := by
    refine bitsEnumList hcLen hsizeK fun p => ?_
    have hlen_a : (encIn p.1).length ≤ (enc1 p).length := length_le_encPair_left _ _ _
    have hKa : K p.1 + 1 ≤ c_K * ((enc1 p).length + 1) ^ d_K + 1 :=
      Nat.add_le_add_right ((hK_len p.1).trans (by gcongr)) 1
    calc 2 ^ min (certLength (n p.1 + p.2) (S p.1)) (logK p.1) *
          (2 * min (certLength (n p.1 + p.2) (S p.1)) (logK p.1) + 1)
        ≤ 2 * (K p.1 + 1) ^ 2 := two_pow_mul_le_of_le_log_nmcsp (Nat.min_le_right _ _)
      _ ≤ sizeK (enc1 p).length := by unfold sizeK; gcongr
  have hcheckM : ComputableInPolyTime
      (fun p : γ × ℕ =>
        (BitString.enumList (min (certLength (n p.1 + p.2) (S p.1)) (logK p.1))).any fun u =>
          MCSP.validCertificate (n p.1 + p.2) (S p.1) u &&
          (BitString.enumList (n p.1)).all fun x =>
            MCSP.tableValue (T p.1) x ==
              (BitString.enumList (min p.2 (logK p.1))).any fun y =>
                MCSP.evalCertificate (n p.1 + p.2) (S p.1) u (x ++ y))
      (encPair encIn encUnary) encBool :=
    anyWithInput henumU hcheckU
  have hmain := anyWithInput
    (test := fun a m =>
      (BitString.enumList (min (certLength (n a + m) (S a)) (logK a))).any fun u =>
        MCSP.validCertificate (n a + m) (S a) u &&
        (BitString.enumList (n a)).all fun x =>
          MCSP.tableValue (T a) x ==
            (BitString.enumList (min m (logK a))).any fun y =>
              MCSP.evalCertificate (n a + m) (S a) u (x ++ y))
    (range.comp (hmMax.unary_add' (const 1))) hcheckM
  refine hmain.of_enc_eq fun a => ?_
  congr 1
  unfold boundedNMCSPSearch
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true]
  refine exists_congr fun m => and_congr_right fun hm => ?_
  have hm_le : m ≤ logK a := by
    have hlt := List.mem_range.1 hm
    dsimp only [logK]
    omega
  simp only [Nat.min_eq_left hm_le]
  exact Iff.rfl

end NMCSPPolyTime

/-! ### Part 3: Theorem 1.9 (`NMCSP` / `NMCSPDepthTwo` `MA`-Hardness Implies `EXP ⊄ P/poly`) -/

private theorem length_encPair_decPair_nmcsp :
    ∀ w : List Bool, (encPair encBits encBits (unframe w, dropFrame w)).length ≤ w.length + 1
  | [] => by simp [unframe, dropFrame]
  | [false] => by simp [unframe, dropFrame]
  | [true] => by simp [unframe, dropFrame]
  | false :: _ :: _ => by simp [unframe, dropFrame]
  | true :: _ :: v => by
    have ih := length_encPair_decPair_nmcsp v
    enc_len [unframe, dropFrame] at ih ⊢

private theorem computableInPolyTime_two_pow_min_log :
    ComputableInPolyTime (fun q : List Bool × ℕ => 2 ^ min q.1.length (Nat.log 2 q.2))
      (encPair encBits encUnary) encUnary := by
  let g : List Bool × ℕ → ℕ := fun q => min q.1.length (Nat.log 2 q.2)
  have hg : ComputableInPolyTime g (encPair encBits encUnary) encUnary := by
    have h1 : ComputableInPolyTime (fun q : List Bool × ℕ => q.1.length)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)
    have h2 : ComputableInPolyTime (fun q : List Bool × ℕ => Nat.log 2 q.2)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.binary_log_two.comp
        (ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.snd _ _))
    simpa only [g, Nat.min_def] using ComputableInPolyTime.ite_decide
      (ComputableInPolyTime.unary_le' h1 h2) h1 h2
  have hstep : ComputableInPolyTime (fun p : ℕ × Bool => p.1 + p.1)
      (encPair encUnary encBool) encUnary :=
    (ComputableInPolyTime.fst encUnary encBool).unary_add'
      (ComputableInPolyTime.fst encUnary encBool)
  have hval : ∀ (init : ℕ) (xs : List Bool),
      xs.foldl (fun acc (_ : Bool) => acc + acc) init = init * 2 ^ xs.length := by
    intro init xs
    induction xs generalizing init with
    | nil => simp
    | cons _ xs ih => rw [List.foldl_cons, ih, List.length_cons, pow_succ']; ring
  have hfold := ComputableInPolyTime.foldl'
    (encA := encBool) (encB := encUnary) (encL := encBits)
    (list := fun q : List Bool × ℕ => List.replicate (g q) true)
    (init := fun _ : List Bool × ℕ => 1)
    (step := fun acc _ => acc + acc)
    (hg.of_enc_eq fun _ => rfl) (.const 1) hstep
    (B := fun q => q.2 + 1)
    ((ComputableInPolyTime.snd encBits encUnary).polyBounded.add (.const 1)) fun q l hl => by
      have hlen_le : l ≤ g q := by simpa using hl
      rw [hval, Nat.one_mul, List.length_take, List.length_replicate, Nat.min_eq_left hlen_le]
      simp only [encUnary_apply, List.length_replicate]
      exact (Nat.pow_le_pow_right (by norm_num) (hlen_le.trans (Nat.min_le_right _ _))).trans
        (Nat.pow_log_le_add_one 2 q.2)
  refine hfold.of_enc_eq fun q => ?_
  congr 1
  rw [hval, Nat.one_mul, List.length_replicate]

private theorem computableInPolyTime_mcsp_table_threshold
    {R : List Bool × ℕ → MCSP.Instance}
    (hR : ComputableInPolyTime R (encPair encBits encUnary) MCSP.encInstance) :
    ComputableInPolyTime (fun p : List Bool × ℕ => List.ofFn (R p).table)
        (encPair encBits encUnary) encBits ∧
      ComputableInPolyTime (fun p : List Bool × ℕ => (R p).threshold)
        (encPair encBits encUnary) encNat := by
  have hR_pair : ComputableInPolyTime
      (fun p : List Bool × ℕ => (List.ofFn (R p).table, (R p).threshold))
      (encPair encBits encUnary) (encPair encBits encNat) :=
    hR.of_enc_eq (encD := encPair encBits encNat) fun _ => rfl
  exact ⟨(ComputableInPolyTime.fst encBits encNat).comp hR_pair,
    (ComputableInPolyTime.snd encBits encNat).comp hR_pair⟩

private theorem exists_poly_cc_bound_of_expDiagPad_red
    (hEXP : EXP encBits ⊆ PPolyOn encBits)
    (R : List Bool × ℕ → MCSP.Instance)
    (hR : ComputableInPolyTime R (encPair encBits encUnary) MCSP.encInstance) :
    ∃ (m_bound s_bound : ℕ → ℕ),
      ComputableInPolyTime m_bound encUnary encUnary ∧
      ComputableInPolyTime s_bound encUnary encUnary ∧
      ∀ x : List Bool,
        (R (x, 2 ^ x.length)).arity ≤ m_bound x.length ∧
        complexity interpretation (single (R (x, 2 ^ x.length)).function) ≤ s_bound x.length := by
  have hR_table := (computableInPolyTime_mcsp_table_threshold hR).1
  let Ψ : (List Bool × List Bool) × ℕ → Bool := fun q =>
    MCSP.tableValue (List.ofFn (R (q.1.1, q.2)).table) q.1.2
  have hΨ : ComputableInPolyTime Ψ (encPair (encPair encBits encBits) encUnary) encBool :=
    MCSP.computableInPolyTime_tableValue.comp
      ((hR_table.comp
        (((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)).prod
          (ComputableInPolyTime.snd _ _))).prod
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)))
  have hL_len : ComputableInPolyTime (fun p : List Bool × List Bool => p.1.length)
      (encPair encBits encBits) encUnary :=
    ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst encBits encBits)
  let L_bit : Set (List Bool × List Bool) := {p | Ψ (p, 2 ^ p.1.length) = true}
  have hL_EXP : L_bit ∈ EXP (encPair encBits encBits) :=
    setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL_len
  have hL_PPoly : L_bit ∈ PPolyOn (encPair encBits encBits) := by
    let decPair (w : List Bool) : List Bool × List Bool := (unframe w, dropFrame w)
    obtain ⟨kp, hkp⟩ := mem_EXP_iff.1 hL_EXP
    have hkp' : L_bit ∈ DTIME (encPair encBits encBits) fun m => 2 ^ m ^ (kp + 1) :=
      DTIME_mono_of_eventually_le (Filter.eventually_atTop.2 ⟨1, fun m hm =>
        Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right hm (Nat.le_succ kp))⟩) hkp
    have hdecO : ComputableInO decPair encBits (encPair encBits encBits)
        (fun w => w.length + w.length) (fun w => w.length + w.length) := by
      unfold decPair; fun_prop
    have hpre : decPair ⁻¹' L_bit ∈ DTIME encBits fun n => 2 ^ (n + 1) ^ (kp + 1) := by
      refine preimage_mem_DTIME (C := 3) hkp' hdecO fun w => ?_
      set n := w.length
      have h₁ : n + 1 ≤ 2 ^ (n + 1) ^ (kp + 1) :=
        (Nat.le_self_pow (by omega) (n + 1)).trans Nat.lt_two_pow_self.le
      have h₄ : 2 ^ (encPair encBits encBits (decPair w)).length ^ (kp + 1) ≤
          2 ^ (n + 1) ^ (kp + 1) :=
        Nat.pow_le_pow_right (by norm_num)
          (Nat.pow_le_pow_left (length_encPair_decPair_nmcsp w) (kp + 1))
      change n + n + 2 ^ (encPair encBits encBits (decPair w)).length ^ (kp + 1) ≤
        3 * 2 ^ (n + 1) ^ (kp + 1) + 3
      omega
    have hpre_PPoly : decPair ⁻¹' L_bit ∈ PPolyOn encBits :=
      hEXP (DTIME_two_pow_subset_EXP (by fun_prop) hpre)
    obtain ⟨M₀, hM₀, hpre₀⟩ := mem_PPolyOn.1 hpre_PPoly
    refine mem_PPolyOn.2 ⟨M₀, hM₀, fun p => ?_⟩
    have h := hpre₀ (encPair encBits encBits p)
    simpa [decPair, encBits_apply] using h
  obtain ⟨M, hM_PPoly, hM⟩ := mem_PPolyOn.1 hL_PPoly
  obtain ⟨c_R, d_R, hR_len⟩ := hR.polyBounded_length.exists_le
  obtain ⟨c_M, d_M, hM_size⟩ := polynomiallyBounded_iff_le.1 (mem_PPoly.1 hM_PPoly)
  let m_bound (n : ℕ) : ℕ := c_R + (n + 2) * d_R
  let s_bound (n : ℕ) : ℕ := c_M * (2 * n + 1 + m_bound n + 1) ^ d_M + 2
  have hm_pt : ComputableInPolyTime m_bound encUnary encUnary := by
    unfold m_bound; fun_prop
  have hs_pt : ComputableInPolyTime s_bound encUnary encUnary := by
    unfold s_bound m_bound; fun_prop
  refine ⟨m_bound, s_bound, hm_pt, hs_pt, fun x => ?_⟩
  have harity : (R (x, 2 ^ x.length)).arity ≤ m_bound x.length := by
    set n := x.length
    have h2_arity : 2 ^ (R (x, 2 ^ n)).arity ≤ (MCSP.encInstance (R (x, 2 ^ n))).length := by
      enc_len [MCSP.encInstance_apply, List.length_ofFn]
    have hlen_in : (encPair encBits encUnary (x, 2 ^ n)).length + 1 ≤ 2 ^ (n + 2) := by
      simp only [length_encPair, encBits_apply, encUnary_apply, List.length_replicate, pow_add]
      have hn : n < 2 ^ n := Nat.lt_two_pow_self
      omega
    have hpow_le : 2 ^ (R (x, 2 ^ n)).arity ≤ 2 ^ m_bound n := by
      calc 2 ^ (R (x, 2 ^ n)).arity
          ≤ (MCSP.encInstance (R (x, 2 ^ n))).length := h2_arity
        _ ≤ c_R * ((encPair encBits encUnary (x, 2 ^ n)).length + 1) ^ d_R := hR_len (x, 2 ^ n)
        _ ≤ 2 ^ c_R * (2 ^ (n + 2)) ^ d_R :=
            Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hlen_in d_R)
        _ = 2 ^ m_bound n := by simp only [m_bound, ← pow_mul, ← pow_add]
    exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).1 hpow_le
  refine ⟨harity, ?_⟩
  let a_frame : Fin (frame x).length → Bool := fun j => (frame x)[j]
  have ha_frame : List.ofFn a_frame = frame x := List.ofFn_getElem
  have hslice : (R (x, 2 ^ x.length)).function =
      fun y => M.slice ((frame x).length + (R (x, 2 ^ x.length)).arity)
        (substitute (prependInputs a_frame) y) := by
    funext y
    have hMx := hM (x, List.ofFn y)
    rw [encPair_apply, encBits_apply] at hMx
    rw [Bool.eq_iff_iff, ← MCSP.tableValue_ofFn, Language.slice_eq_true_iff,
      substitute_prependInputs, List.ofFn_fin_append, ha_frame]
    exact hMx
  have hc : complexity interpretation (single (R (x, 2 ^ x.length)).function) ≤
      complexity interpretation
        (single (M.slice (2 * x.length + 1 + (R (x, 2 ^ x.length)).arity))) + 2 := by
    have hc₀ := complexity_substitute_le (prependInputs a_frame)
      (M.slice ((frame x).length + (R (x, 2 ^ x.length)).arity))
    rwa [← hslice, length_frame] at hc₀
  calc complexity interpretation (single (R (x, 2 ^ x.length)).function)
      ≤ complexity interpretation
          (single (M.slice (2 * x.length + 1 + (R (x, 2 ^ x.length)).arity))) + 2 := hc
    _ ≤ c_M * (2 * x.length + 1 + (R (x, 2 ^ x.length)).arity + 1) ^ d_M + 2 :=
        Nat.add_le_add_right (hM_size _) 2
    _ ≤ c_M * (2 * x.length + 1 + m_bound x.length + 1) ^ d_M + 2 := by gcongr

/-- **Theorem 1.9** (Murray and Williams, Sections 1 and 4.3): if `NMCSP` is `MA`-hard under
polynomial-time many-one reductions, then `EXP ⊄ P/poly`. -/
theorem theorem_1_9_nmcsp_ma_hardness
    (hHard : PolyTimeHard (@MA) MCSP.encInstance NMCSP) :
    ¬ (EXP encBits ⊆ PPolyOn encBits) := by
  intro hEXP
  have hPSPACE_PPoly : PSPACE encBits ⊆ PPolyOn encBits := PSPACE_subset_EXP.trans hEXP
  have hPad_MA : expDiagPad ∈ MA (encPair encBits encUnary) :=
    PSPACE_subset_MA_of_PSPACE_subset_PPoly hPSPACE_PPoly (encPair encBits encUnary)
      expDiagPad_mem_PSPACE
  obtain ⟨R, hR, hR_iff⟩ := hHard (encPair encBits encUnary) expDiagPad hPad_MA
  obtain ⟨m_bound, s_bound, hm_pt, hs_pt, hbd⟩ :=
    exists_poly_cc_bound_of_expDiagPad_red hEXP R hR
  obtain ⟨hR_table, hR_thresh⟩ := computableInPolyTime_mcsp_table_threshold hR
  let L_exp (n : ℕ) : ℕ := certLength (m_bound n + s_bound n) (s_bound n) + s_bound n + n
  have hL_pt : ComputableInPolyTime (fun x : List Bool => L_exp x.length) encBits encUnary := by
    have hlen := ComputableInPolyTime.length_bits
    have hm := hm_pt.comp hlen
    have hs := hs_pt.comp hlen
    have hms := hm.unary_add' hs
    have hns := hms.unary_add' hs
    have hcert : ComputableInPolyTime
        (fun x : List Bool => certLength (m_bound x.length + s_bound x.length) (s_bound x.length))
        encBits encUnary := by
      unfold certLength
      exact (hs.unary_add' hns).unary_add'
        (hs.unary_mul' ((ComputableInPolyTime.const 3).unary_add'
          ((ComputableInPolyTime.const 2).unary_mul' hns)))
    exact (hcert.unary_add' hs).unary_add' hlen
  let Ψ : List Bool × ℕ → Bool := fun q =>
    let pad := 2 ^ min q.1.length (Nat.log 2 q.2)
    let inst := R (q.1, pad)
    let cap := min (s_bound q.1.length) inst.threshold
    boundedNMCSPSearch (List.ofFn inst.table) cap q.2
  have hΨ : ComputableInPolyTime Ψ (encPair encBits encUnary) encBool := by
    have harg : ComputableInPolyTime
        (fun q : List Bool × ℕ => (q.1, 2 ^ min q.1.length (Nat.log 2 q.2)))
        (encPair encBits encUnary) (encPair encBits encUnary) :=
      (ComputableInPolyTime.fst _ _).prod computableInPolyTime_two_pow_min_log
    have hcap : ComputableInPolyTime
        (fun q : List Bool × ℕ =>
          min (s_bound q.1.length) (R (q.1, 2 ^ min q.1.length (Nat.log 2 q.2))).threshold)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (hs_pt.comp (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)))
        (hR_thresh.comp harg)
    exact computableInPolyTime_boundedNMCSPSearch (hR_table.comp harg) hcap
      (ComputableInPolyTime.snd _ _)
  have hDiag_EXP : (expDiagLang : Set (List Bool)) ∈ EXP encBits := by
    have hmem := setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL_pt
    have heq : (expDiagLang : Set (List Bool)) =
        {x : List Bool | Ψ (x, 2 ^ L_exp x.length) = true} := by
      ext x
      change x ∈ expDiagLang ↔ Ψ (x, 2 ^ L_exp x.length) = true
      dsimp only [Ψ]
      have hlog : Nat.log 2 (2 ^ L_exp x.length) = L_exp x.length := Nat.log_pow Nat.one_lt_two _
      have hmin_x : min x.length (L_exp x.length) = x.length :=
        Nat.min_eq_left (by dsimp only [L_exp]; omega)
      rw [hlog, hmin_x]
      have hcap_le : min (s_bound x.length) (R (x, 2 ^ x.length)).threshold ≤ L_exp x.length :=
        (Nat.min_le_left _ _).trans (by dsimp only [L_exp]; omega)
      have hcert_le : certLength ((R (x, 2 ^ x.length)).arity +
          min (s_bound x.length) (R (x, 2 ^ x.length)).threshold)
          (min (s_bound x.length) (R (x, 2 ^ x.length)).threshold) ≤ L_exp x.length := by
        have h1 : certLength ((R (x, 2 ^ x.length)).arity +
            min (s_bound x.length) (R (x, 2 ^ x.length)).threshold)
            (min (s_bound x.length) (R (x, 2 ^ x.length)).threshold) ≤
            certLength (m_bound x.length + s_bound x.length) (s_bound x.length) := by
          have ha := (hbd x).1
          have hs := Nat.min_le_left (s_bound x.length) (R (x, 2 ^ x.length)).threshold
          unfold certLength; gcongr
        exact h1.trans (by dsimp only [L_exp]; omega)
      rw [boundedNMCSPSearch_ofFn_eq_true_iff (R (x, 2 ^ x.length))
        (by rw [hlog]; exact hcap_le) (by rw [hlog]; exact hcert_le)]
      have hpad : x ∈ expDiagLang ↔ (x, 2 ^ x.length) ∈ expDiagPad :=
        ⟨fun hx => (mem_expDiagPad_iff _).2 ⟨rfl, hx⟩, fun hp => ((mem_expDiagPad_iff _).1 hp).2⟩
      rw [hpad, hR_iff (x, 2 ^ x.length), mem_NMCSP_iff]
      constructor
      · intro h
        by_cases hle : s_bound x.length ≤ (R (x, 2 ^ x.length)).threshold
        · rw [Nat.min_eq_left hle]
          exact hasNondetCircuitSize_of_complexity_le (hbd x).2
        · rw [Nat.min_eq_right (le_of_not_ge hle)]
          exact h
      · intro h
        obtain ⟨m, C, hm, hC_sz, hev⟩ := h
        exact ⟨m, C, hm.trans (Nat.min_le_right _ _), hC_sz.trans (Nat.min_le_right _ _), hev⟩
    exact heq ▸ hmem
  have hDiag_PPoly : expDiagLang ∈ PPoly := by
    obtain ⟨M, hM, hpre⟩ := hEXP hDiag_EXP
    have heq : expDiagLang = M := Set.ext fun x => hpre x
    rwa [heq]
  exact expDiagLang_notMem_PPoly hDiag_PPoly

/-- **Theorem 1.9 (depth-two unbounded fan-in variant)** (Murray and Williams, Section 4.3):
if `NMCSPDepthTwo` is `MA`-hard under polynomial-time many-one reductions, then
`EXP ⊄ P/poly`. -/
theorem theorem_1_9_nmcsp_depth_two_ma_hardness
    (hHard : PolyTimeHard (@MA) MCSP.encInstance NMCSPDepthTwo) :
    ¬ (EXP encBits ⊆ PPolyOn encBits) := by
  intro hEXP
  have hPSPACE_PPoly : PSPACE encBits ⊆ PPolyOn encBits := PSPACE_subset_EXP.trans hEXP
  have hPad_MA : expDiagPad ∈ MA (encPair encBits encUnary) :=
    PSPACE_subset_MA_of_PSPACE_subset_PPoly hPSPACE_PPoly (encPair encBits encUnary)
      expDiagPad_mem_PSPACE
  obtain ⟨R, hR, hR_iff⟩ := hHard (encPair encBits encUnary) expDiagPad hPad_MA
  obtain ⟨m_bound, s_bound, hm_pt, hs_pt, hbd⟩ :=
    exists_poly_cc_bound_of_expDiagPad_red hEXP R hR
  obtain ⟨hR_table, hR_thresh⟩ := computableInPolyTime_mcsp_table_threshold hR
  let s2_bound (n : ℕ) : ℕ := 10 * s_bound n + 3
  have hs2_pt : ComputableInPolyTime s2_bound encUnary encUnary := by
    unfold s2_bound; fun_prop
  let L_exp (n : ℕ) : ℕ := d2CertLen (m_bound n + s2_bound n) (s2_bound n) + s2_bound n + n
  have hL_pt : ComputableInPolyTime (fun x : List Bool => L_exp x.length) encBits encUnary := by
    have hlen := ComputableInPolyTime.length_bits
    have hm := hm_pt.comp hlen
    have hs := hs2_pt.comp hlen
    have hms := hm.unary_add' hs
    have hns := hms.unary_add' hs
    have hcert : ComputableInPolyTime
        (fun x : List Bool => d2CertLen (m_bound x.length + s2_bound x.length) (s2_bound x.length))
        encBits encUnary := by
      simp only [d2CertLen_eq, d2SlotWidth_eq]
      exact (hs.unary_mul' ((ComputableInPolyTime.const 2).unary_add' hns)).unary_add' hns
    exact (hcert.unary_add' hs).unary_add' hlen
  let Ψ : List Bool × ℕ → Bool := fun q =>
    let pad := 2 ^ min q.1.length (Nat.log 2 q.2)
    let inst := R (q.1, pad)
    let cap := min (s2_bound q.1.length) inst.threshold
    boundedNMCSPDepthTwoSearch (List.ofFn inst.table) cap q.2
  have hΨ : ComputableInPolyTime Ψ (encPair encBits encUnary) encBool := by
    have harg : ComputableInPolyTime
        (fun q : List Bool × ℕ => (q.1, 2 ^ min q.1.length (Nat.log 2 q.2)))
        (encPair encBits encUnary) (encPair encBits encUnary) :=
      (ComputableInPolyTime.fst _ _).prod computableInPolyTime_two_pow_min_log
    have hcap : ComputableInPolyTime
        (fun q : List Bool × ℕ =>
          min (s2_bound q.1.length) (R (q.1, 2 ^ min q.1.length (Nat.log 2 q.2))).threshold)
        (encPair encBits encUnary) encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (hs2_pt.comp (ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.fst _ _)))
        (hR_thresh.comp harg)
    exact computableInPolyTime_boundedNMCSPDepthTwoSearch (hR_table.comp harg) hcap
      (ComputableInPolyTime.snd _ _)
  have hDiag_EXP : (expDiagLang : Set (List Bool)) ∈ EXP encBits := by
    have hmem := setOf_mem_EXP_of_computableInPolyTime_pad hΨ hL_pt
    have heq : (expDiagLang : Set (List Bool)) =
        {x : List Bool | Ψ (x, 2 ^ L_exp x.length) = true} := by
      ext x
      change x ∈ expDiagLang ↔ Ψ (x, 2 ^ L_exp x.length) = true
      dsimp only [Ψ]
      have hlog : Nat.log 2 (2 ^ L_exp x.length) = L_exp x.length := Nat.log_pow Nat.one_lt_two _
      have hmin_x : min x.length (L_exp x.length) = x.length :=
        Nat.min_eq_left (by dsimp only [L_exp]; omega)
      rw [hlog, hmin_x]
      have hcap_le : min (s2_bound x.length) (R (x, 2 ^ x.length)).threshold ≤ L_exp x.length :=
        (Nat.min_le_left _ _).trans (by dsimp only [L_exp]; omega)
      have hcert_le : d2CertLen ((R (x, 2 ^ x.length)).arity +
          min (s2_bound x.length) (R (x, 2 ^ x.length)).threshold)
          (min (s2_bound x.length) (R (x, 2 ^ x.length)).threshold) ≤ L_exp x.length := by
        have h1 : d2CertLen ((R (x, 2 ^ x.length)).arity +
            min (s2_bound x.length) (R (x, 2 ^ x.length)).threshold)
            (min (s2_bound x.length) (R (x, 2 ^ x.length)).threshold) ≤
            d2CertLen (m_bound x.length + s2_bound x.length) (s2_bound x.length) := by
          have ha := (hbd x).1
          have hs := Nat.min_le_left (s2_bound x.length) (R (x, 2 ^ x.length)).threshold
          simp only [d2CertLen_eq, d2SlotWidth_eq]; gcongr
        exact h1.trans (by dsimp only [L_exp]; omega)
      rw [boundedNMCSPDepthTwoSearch_ofFn_eq_true_iff (R (x, 2 ^ x.length))
        (by rw [hlog]; exact hcap_le) (by rw [hlog]; exact hcert_le)]
      have hpad : x ∈ expDiagLang ↔ (x, 2 ^ x.length) ∈ expDiagPad :=
        ⟨fun hx => (mem_expDiagPad_iff _).2 ⟨rfl, hx⟩, fun hp => ((mem_expDiagPad_iff _).1 hp).2⟩
      rw [hpad, hR_iff (x, 2 ^ x.length)]
      change HasNondetDepthTwoSize (R (x, 2 ^ x.length)).function
          (R (x, 2 ^ x.length)).threshold ↔ _
      constructor
      · intro h
        by_cases hle : s2_bound x.length ≤ (R (x, 2 ^ x.length)).threshold
        · rw [Nat.min_eq_left hle]
          exact hasNondetDepthTwoSize_of_complexity_le (hbd x).2
        · rw [Nat.min_eq_right (le_of_not_ge hle)]
          exact h
      · intro h
        obtain ⟨m, C, hm, hC_dep, hC_sz, hev⟩ := h
        exact ⟨m, C, hm.trans (Nat.min_le_right _ _), hC_dep,
          hC_sz.trans (Nat.min_le_right _ _), hev⟩
    exact heq ▸ hmem
  have hDiag_PPoly : expDiagLang ∈ PPoly := by
    obtain ⟨M, hM, hpre⟩ := hEXP hDiag_EXP
    have heq : expDiagLang = M := Set.ext fun x => hpre x
    rwa [heq]
  exact expDiagLang_notMem_PPoly hDiag_PPoly

/-- **Theorem 1.9 (`Σ₂P`-hardness corollary)** (Murray and Williams, Abstract & Section 1):
if `NMCSP` is `Σ₂P`-hard under polynomial-time reductions, then `EXP ⊄ P/poly`. -/
theorem theorem_1_9_nmcsp_sigma2p_hardness
    (hHard : PolyTimeHard (SigmaP 2) MCSP.encInstance NMCSP) :
    ¬ (EXP encBits ⊆ PPolyOn encBits) :=
  theorem_1_9_nmcsp_ma_hardness fun {_} encA A hA => hHard encA A (MA_subset_SigmaP_two hA)

/-- **Theorem 1.9 (`Σ₂P`-hardness corollary, depth-two variant)** (Murray and Williams,
Section 4.3): if `NMCSPDepthTwo` is `Σ₂P`-hard under polynomial-time reductions, then
`EXP ⊄ P/poly`. -/
theorem theorem_1_9_nmcsp_depth_two_sigma2p_hardness
    (hHard : PolyTimeHard (SigmaP 2) MCSP.encInstance NMCSPDepthTwo) :
    ¬ (EXP encBits ⊆ PPolyOn encBits) :=
  theorem_1_9_nmcsp_depth_two_ma_hardness fun {_} encA A hA =>
    hHard encA A (MA_subset_SigmaP_two hA)

end Papers.toc_v013a004
