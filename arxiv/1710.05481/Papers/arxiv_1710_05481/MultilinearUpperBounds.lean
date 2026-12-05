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
import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multilinear Upper Bounds for Iterated Matrix Multiplication (`IMM_d`)

This module formalizes all upper bounds in Section 2.2 of Chillara, Limaye, and Srinivasan
(`arXiv:1710.05481`):

* **Lemma 6 (`lem:IMMubds`)**: divide-and-conquer syntactic multilinear `(ΣΠ)^Δ` formulas of size
  at most `2 ^ (6 * Δ * d ^ (1 / Δ))` and syntactic multilinear product-depth-`Δ` circuits of size
  at most `16 * d ^ 2 * 2 ^ (2 * d ^ (1 / Δ))` computing `imm2Fin K d` over any commutative ring
  `K`.

## Main definitions

* `Papers.arxiv_1710_05481.wireSupp`: syntactic variable support of every wire of an arithmetic
  circuit program.
* `Papers.arxiv_1710_05481.IsSyntacticMultilinearCircuit`: syntactic multilinearity of an
  arithmetic circuit (`SPCircuit K N`).

## Main results

* `Papers.arxiv_1710_05481.exists_multilinear_formula_imm2`: **Lemma 6** (multilinear formula).
* `Papers.arxiv_1710_05481.exists_multilinear_circuit_imm2`: **Lemma 6** (multilinear circuit).
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

section SyntacticMultilinearCircuit

variable {K : Type*} {N g : ℕ}

/-- Syntactic variable support of every wire of a `SigmaPi` straight-line program. -/
@[expose] def wireSupp (p : Program (sigmaPiSignature K) N g) : Wire N g → Finset (Fin N) :=
  p.trace (fun _ args => Finset.univ.biUnion args) fun i => {i}

/-- A `SigmaPi` arithmetic circuit is syntactically multilinear if the child wires of every
product gate have pairwise disjoint syntactic variable supports. -/
@[expose] def IsSyntacticMultilinearCircuit (ckt : SPCircuit K N) : Prop :=
  ∀ (k : Fin ckt.size) (m : ℕ) (hop : (ckt.program.lines k).op = .mul m),
    Pairwise (Disjoint on fun j : Fin m =>
      wireSupp ckt.program ((ckt.program.lines k).wires (hop ▸ j)))

private theorem wireSupp_input (p : Program (sigmaPiSignature K) N g) (i : Fin N) :
    wireSupp p (.input i) = {i} := rfl

private theorem wireSupp_gate_last (p : Program (sigmaPiSignature K) N g)
    (line : Line (sigmaPiSignature K) N g) :
    wireSupp (p.gate line) (.gate (Fin.last g)) =
      Finset.univ.biUnion fun a => wireSupp p (line.wires a) := by
  change (p.gate line).eval (fun _ args => Finset.univ.biUnion args) (fun i => {i}) (Fin.last g) = _
  rw [Program.eval_gate_last]
  rfl

private theorem wireSupp_gate_castSucc (p : Program (sigmaPiSignature K) N g)
    (line : Line (sigmaPiSignature K) N g) (w : Wire N g) :
    wireSupp (p.gate line) w.castSucc = wireSupp p w := by
  cases w with
  | input _ => rfl
  | gate k =>
    change (p.gate line).eval (fun _ args => Finset.univ.biUnion args) (fun i => {i}) k.castSucc = _
    rw [Program.eval_gate_castSucc]
    rfl

private theorem wireSupp_gate_lines (p : Program (sigmaPiSignature K) N g) (k : Fin g) :
    wireSupp p (.gate k) =
      Finset.univ.biUnion fun a => wireSupp p ((p.lines k).wires a) := by
  change p.eval (fun _ args => Finset.univ.biUnion args) (fun i => {i}) k = _
  rw [← p.lines_eval (fun _ args => Finset.univ.biUnion args) (fun i => {i}) k]
  rfl

private theorem isSemMultilinear_gate_step [CommSemiring K] {ckt : SPCircuit K N}
    (op : SigmaPiOp K) (ws : Fin ((sigmaPiSignature K).Arity op) → Wire N ckt.size)
    (ih : ∀ a, IsMultilinear (wirePolynomial ckt (ws a)) ∧
      (wirePolynomial ckt (ws a)).vars ⊆ wireSupp ckt.program (ws a))
    (hdisj : ∀ (m : ℕ) (hop : op = .mul m),
      Pairwise (Disjoint on fun j : Fin m => wireSupp ckt.program (ws (hop ▸ j)))) :
    IsMultilinear (sigmaPiInterpretationWith K MvPolynomial.C op fun a =>
        wirePolynomial ckt (ws a)) ∧
      (sigmaPiInterpretationWith K MvPolynomial.C op fun a =>
        wirePolynomial ckt (ws a)).vars ⊆
        Finset.univ.biUnion fun a => wireSupp ckt.program (ws a) := by
  cases op with
  | const a =>
    simp only [sigmaPiInterpretationWith]
    exact ⟨isMultilinear_C a, by simp⟩
  | add m c =>
    simp only [sigmaPiInterpretationWith]
    refine ⟨IsMultilinear.sum Finset.univ fun j _ => (ih j).1.C_mul (c j), ?_⟩
    refine (MvPolynomial.vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun j _ => ?_)
    refine (MvPolynomial.vars_mul _ _).trans (Finset.union_subset (by simp) ?_)
    exact (ih j).2.trans
      (Finset.subset_biUnion_of_mem (fun a => wireSupp ckt.program (ws a)) (Finset.mem_univ j))
  | mul m =>
    simp only [sigmaPiInterpretationWith]
    have hpair := hdisj m rfl
    refine ⟨IsMultilinear.prod_of_pairwise_disjoint_vars Finset.univ (fun j _ => (ih j).1) ?_, ?_⟩
    · intro a _ b _ hab
      exact Disjoint.mono (ih a).2 (ih b).2 (hpair hab)
    · refine (MvPolynomial.vars_prod _).trans (Finset.biUnion_subset.mpr fun j _ => ?_)
      exact (ih j).2.trans
        (Finset.subset_biUnion_of_mem (fun a => wireSupp ckt.program (ws a)) (Finset.mem_univ j))

/-- Every syntactically multilinear arithmetic circuit is semantically multilinear, and each
wire's polynomial depends only on variables in its syntactic support `wireSupp`. -/
theorem IsSyntacticMultilinearCircuit.isSemMultilinearCircuit [CommSemiring K]
    {ckt : SPCircuit K N} (hsyn : IsSyntacticMultilinearCircuit ckt) :
    IsSemMultilinearCircuit ckt := by
  have hboth : ∀ w : Wire N ckt.size,
      IsMultilinear (wirePolynomial ckt w) ∧
      (wirePolynomial ckt w).vars ⊆ wireSupp ckt.program w := by
    intro w
    refine ckt.program.wire_induction
      (P := fun w => IsMultilinear (wirePolynomial ckt w) ∧
        (wirePolynomial ckt w).vars ⊆ wireSupp ckt.program w)
      (fun i => ?_) (fun k ih => ?_) w
    · refine ⟨isMultilinear_X i, ?_⟩
      rw [wirePolynomial_input, wireSupp_input]
      exact vars_X_subset_singleton i
    · rw [wireSupp_gate_lines, wirePolynomial_gate]
      exact isSemMultilinear_gate_step (ckt.program.lines k).op (ckt.program.lines k).wires ih
        (hsyn k)
  exact fun w => (hboth w).1

end SyntacticMultilinearCircuit

section BlockPartitionHelpers

variable {K : Type*}

/-- Left vertex of edge `j` along a path of `r ≥ 1` steps starting at `u` with intermediate
vertices `p : Fin (r - 1) → Fin 2`. -/
@[expose] def pathLeft {r : ℕ} (u : Fin 2) (p : Fin (r - 1) → Fin 2) (j : Fin r) : Fin 2 :=
  if hj : j.val = 0 then u else p ⟨j.val - 1, by omega⟩

/-- Right vertex of edge `j` along a path of `r ≥ 1` steps ending at `v` with intermediate
vertices `p : Fin (r - 1) → Fin 2`. -/
@[expose] def pathRight {r : ℕ} (v : Fin 2) (p : Fin (r - 1) → Fin 2) (j : Fin r) : Fin 2 :=
  if hj : j.val + 1 < r then p ⟨j.val, by omega⟩ else v

/-- Entry `(u, v)` of a product of `r ≥ 1` `2 × 2` matrices equals the sum over all intermediate
paths `p : Fin (r - 1) → Fin 2` of the edge products. -/
theorem listProd_matrix_apply {R : Type*} [CommSemiring R] :
    ∀ {r : ℕ} (_ : 1 ≤ r) (M : Fin r → Matrix (Fin 2) (Fin 2) R) (u v : Fin 2),
      (List.ofFn M).prod u v =
        ∑ p : Fin (r - 1) → Fin 2, ∏ j : Fin r, M j (pathLeft u p j) (pathRight v p j)
  | 0, hr, _, _, _ => by omega
  | 1, _, M, u, v => by
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one]
    rw [Finset.sum_eq_single Fin.elim0]
    · simp [pathLeft, pathRight]
    · intro p _ hp
      exact absurd (funext fun x => x.elim0) hp
    · intro h; exact absurd (Finset.mem_univ _) h
  | r + 2, _, M, u, v => by
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have ih := listProd_matrix_apply (r := r + 1) (by omega) (fun j => M j.succ)
    simp_rw [ih, Finset.mul_sum]
    -- Re-index `(w, p') : Fin 2 × (Fin r → Fin 2)` to `p : Fin (r + 1) → Fin 2` via `Fin.cons`.
    let e : Fin 2 × (Fin r → Fin 2) ≃ (Fin (r + 1) → Fin 2) :=
      { toFun := fun wp => Fin.cons wp.1 wp.2
        invFun := fun p => (p 0, Fin.tail p)
        left_inv := fun ⟨w, p'⟩ => by simp
        right_inv := fun p => Fin.cons_self_tail p }
    have hrhs_eq :
        ∑ p : Fin (r + 1) → Fin 2, ∏ j : Fin (r + 2), M j (pathLeft u p j) (pathRight v p j) =
          ∑ w : Fin 2, ∑ p' : Fin r → Fin 2,
            ∏ j : Fin (r + 2), M j (pathLeft u (e (w, p')) j) (pathRight v (e (w, p')) j) := by
      rw [← e.sum_comp, Fintype.sum_prod_type]
    refine Eq.trans ?_ hrhs_eq.symm
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun p' _ => ?_
    conv_rhs => rw [Fin.prod_univ_succ]
    congr 1
    refine Finset.prod_congr rfl fun j _ => ?_
    dsimp only [pathLeft, pathRight]
    congr 1
    · simp only [Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte,
        Nat.add_sub_cancel]
      by_cases hj : j.val = 0
      · simp [hj, e]
      · have hjpos : 0 < j.val := Nat.pos_of_ne_zero hj
        have hfin : (⟨j.val, by omega⟩ : Fin (r + 1)) = (⟨j.val - 1, by omega⟩ : Fin r).succ := by
          ext; dsimp; omega
        simp only [hj, ↓reduceDIte, hfin]
        exact (Fin.cons_succ (α := fun _ => Fin 2) w p' ⟨j.val - 1, by omega⟩).symm
    · by_cases hj : j.val + 1 < r + 1
      · have hj' : j.val + 1 + 1 < r + 2 := by omega
        simp only [Fin.val_succ, hj', hj, ↓reduceDIte]
        have hfin : (⟨j.val + 1, by omega⟩ : Fin (r + 1)) = (⟨j.val, by omega⟩ : Fin r).succ :=
          rfl
        rw [hfin]
        exact (Fin.cons_succ (α := fun _ => Fin 2) w p' ⟨j.val, by omega⟩).symm
      · have hj' : ¬(j.val + 1 + 1 < r + 2) := by omega
        simp [hj, hj']

/-- Sum of `(0, 0)` and `(0, 1)` entries of a product of `r ≥ 1` `2 × 2` matrices as a sum over
all `p : Fin r → Fin 2`. -/
private theorem listProd_matrix_imm2 {R : Type*} [CommSemiring R] {r : ℕ} (hr : 1 ≤ r)
    (M : Fin r → Matrix (Fin 2) (Fin 2) R) :
    (List.ofFn M).prod 0 0 + (List.ofFn M).prod 0 1 =
      ∑ p : Fin r → Fin 2,
        ∏ j : Fin r, M j (if j.val = 0 then 0 else p ⟨j.val - 1, by omega⟩) (p j) := by
  have h01 : (List.ofFn M).prod 0 0 + (List.ofFn M).prod 0 1 =
      ∑ v : Fin 2, (List.ofFn M).prod 0 v := by
    rw [Fin.sum_univ_two]
  rw [h01]
  simp_rw [listProd_matrix_apply hr M 0]
  let e : Fin 2 × (Fin (r - 1) → Fin 2) ≃ (Fin r → Fin 2) :=
    { toFun := fun vp j => if _ : j.val + 1 < r then vp.2 ⟨j.val, by omega⟩ else vp.1
      invFun := fun p => (p ⟨r - 1, by omega⟩, fun k => p ⟨k.val, by omega⟩)
      left_inv := fun ⟨v, p'⟩ => by
        ext
        · dsimp; simp only [show ¬(r - 1 + 1 < r) by omega, ↓reduceDIte]
        · rename_i k; dsimp; simp [show k.val + 1 < r by omega]
      right_inv := fun p => by
        funext j; dsimp
        split_ifs with hj
        · rfl
        · congr 1; ext; dsimp; omega }
  have hrhs_eq :
      ∑ p : Fin r → Fin 2,
        ∏ j : Fin r, M j (if j.val = 0 then 0 else p ⟨j.val - 1, by omega⟩) (p j) =
      ∑ v : Fin 2, ∑ p' : Fin (r - 1) → Fin 2,
        ∏ j : Fin r, M j (if j.val = 0 then 0 else e (v, p') ⟨j.val - 1, by omega⟩)
          (e (v, p') j) := by
    rw [← e.sum_comp, Fintype.sum_prod_type]
  rw [hrhs_eq]
  refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun p' _ =>
    Finset.prod_congr rfl fun j _ => ?_
  dsimp only [pathLeft, pathRight]
  congr 1
  split_ifs with hj
  · rfl
  · change p' ⟨j.val - 1, by omega⟩ =
      if h : j.val - 1 + 1 < r then p' ⟨j.val - 1, by omega⟩ else v
    simp only [show j.val - 1 + 1 < r by omega, ↓reduceDIte]

/-- Variables belonging to the contiguous matrix block `[a, a + len)` inside `Fin (4 * d)`. -/
private def imm2BlockVars (d a len : ℕ) : Finset (Fin (4 * d)) :=
  Finset.univ.filter fun idx =>
    a ≤ (imm2VarEquiv d idx).1.val ∧ (imm2VarEquiv d idx).1.val < a + len

/-- The matrix product `imm2MatProd K d` transferred to `Fin (4 * d)` variables. -/
noncomputable def imm2MatProdFin (K : Type*) [CommSemiring K] (d : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (4 * d)) K) :=
  (imm2MatProd K d).map (MvPolynomial.rename (imm2VarEquiv d).symm)

/-- The block matrix product `imm2BlockProd K a len` transferred to `Fin (4 * d)` variables
(defaulting to `1` outside `[0, d]`). -/
noncomputable def imm2BlockProdFin (K : Type*) [CommSemiring K] (d a len : ℕ) :
    Matrix (Fin 2) (Fin 2) (MvPolynomial (Fin (4 * d)) K) :=
  if h : a + len ≤ d then
    (imm2BlockProd K a len h).map (MvPolynomial.rename (imm2VarEquiv d).symm)
  else 1

/-- Matrix mapping distributes over list products. -/
theorem matrix_map_list_prod {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (l : List (Matrix (Fin 2) (Fin 2) R)) :
    l.prod.map φ = (l.map (Matrix.map · φ)).prod := by
  induction l with
  | nil => simp [Matrix.map_one]
  | cons M l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, Matrix.map_mul, ih]

/-- Express `imm2Fin` as the sum of `(0, 0)` and `(0, 1)` entries of `imm2MatProdFin`. -/
theorem imm2Fin_eq_matProdFin [CommSemiring K] (d : ℕ) :
    imm2Fin K d = imm2MatProdFin K d 0 0 + imm2MatProdFin K d 0 1 := by
  simp [imm2Fin_eq_add, imm2MatProdFin, Matrix.map_apply]

private theorem disjoint_imm2BlockVars {d a₁ len₁ a₂ len₂ : ℕ}
    (h : a₁ + len₁ ≤ a₂ ∨ a₂ + len₂ ≤ a₁) :
    Disjoint (imm2BlockVars d a₁ len₁) (imm2BlockVars d a₂ len₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have h1 := (Finset.mem_filter.mp hx₁).2
  have h2 := (Finset.mem_filter.mp hx₂).2
  omega

private theorem imm2BlockVars_subset {d a₁ len₁ a₂ len₂ : ℕ}
    (ha : a₂ ≤ a₁) (hb : a₁ + len₁ ≤ a₂ + len₂) :
    imm2BlockVars d a₁ len₁ ⊆ imm2BlockVars d a₂ len₂ := by
  intro x hx
  have h1 := (Finset.mem_filter.mp hx).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, by omega⟩

/-- Number of contiguous blocks of size at most `B` needed to cover length `len`. -/
@[expose] def numBlocks (len B : ℕ) : ℕ := (len + B - 1) / B

/-- Starting index of sub-block `j` when splitting `[a, a + len)` into chunks of size `B`. -/
@[expose] def blockStart (a B j : ℕ) : ℕ := a + j * B

/-- Length of sub-block `j` when splitting `[a, a + len)` into chunks of size `B`. -/
@[expose] def blockLen (len B j : ℕ) : ℕ := min B (len - j * B)

/-- With block size `1`, `numBlocks len 1 = len`. -/
theorem numBlocks_one (len : ℕ) : numBlocks len 1 = len := by simp [numBlocks]

/-- With block size `1`, `blockStart a 1 j = a + j`. -/
theorem blockStart_one (a j : ℕ) : blockStart a 1 j = a + j := by simp [blockStart]

/-- With block size `1`, `blockLen len 1 j = 1` for every `j < len`. -/
theorem blockLen_one {len j : ℕ} (hj : j < len) : blockLen len 1 j = 1 := by
  unfold blockLen; omega

/-- `numBlocks len B ≥ 1` whenever `1 ≤ len` and `1 ≤ B`. -/
theorem numBlocks_pos {len B : ℕ} (hlen : 1 ≤ len) (hB : 1 ≤ B) :
    1 ≤ numBlocks len B := by
  unfold numBlocks
  exact Nat.div_pos (by omega) hB

/-- `numBlocks len B ≤ t` whenever `len ≤ t * B` and `1 ≤ B`. -/
theorem numBlocks_le {len B t : ℕ} (hB : 1 ≤ B) (h : len ≤ t * B) :
    numBlocks len B ≤ t := by
  unfold numBlocks
  have h1 : B * (t + 1) = t * B + B := by ring
  have hlt : len + B - 1 < B * (t + 1) := by omega
  exact Nat.lt_succ_iff.mp (Nat.div_lt_of_lt_mul hlt)

/-- Every block has positive length. -/
theorem blockLen_pos {len B j : ℕ} (hB : 1 ≤ B) (hj : j < numBlocks len B) :
    1 ≤ blockLen len B j := by
  have hlt : j * B < len := by
    by_contra hge
    push Not at hge
    have := numBlocks_le hB hge
    omega
  unfold blockLen
  omega

/-- Every block has length at most `B`. -/
theorem blockLen_le {len B j : ℕ} : blockLen len B j ≤ B := min_le_left _ _

/-- Endpoint of sub-block `j`. -/
theorem blockStart_add_blockLen {len B a j : ℕ} (hB : 1 ≤ B) (hj : j < numBlocks len B) :
    blockStart a B j + blockLen len B j = a + min ((j + 1) * B) len := by
  have hlt : j * B < len := by
    by_contra hge
    push Not at hge
    have := numBlocks_le hB hge
    omega
  unfold blockStart blockLen
  have hmul : (j + 1) * B = j * B + B := by ring
  omega

private theorem imm2BlockProd_eq_listProd_blocks [CommSemiring K] {d a len B : ℕ}
    (hlen : 1 ≤ len) (hB : 1 ≤ B) (hbound : a + len ≤ d) :
    imm2BlockProd K a len hbound =
      (List.ofFn fun j : Fin (numBlocks len B) =>
        imm2BlockProd K (blockStart a B j.val) (blockLen len B j.val) (by
          rw [blockStart_add_blockLen hB j.isLt]
          exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound)).prod := by
  have haux : ∀ (k : ℕ) (hk : k ≤ numBlocks len B),
      imm2BlockProd K a (min (k * B) len)
        ((Nat.add_le_add_left (min_le_right _ _) a).trans hbound) =
        (List.ofFn fun j : Fin k =>
          imm2BlockProd K (blockStart a B j.val) (blockLen len B j.val) (by
            rw [blockStart_add_blockLen hB (by omega : j.val < numBlocks len B)]
            exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound)).prod := by
    intro k hk
    induction k with
    | zero =>
      exact (imm2BlockProd_congr K rfl (by simp) _ (by omega)).trans
        (imm2BlockProd_zero K a (by omega))
    | succ k ih =>
      have hk_lt : k < numBlocks len B := by omega
      have hkB_lt : k * B < len := by
        by_contra hge
        push Not at hge
        have := numBlocks_le hB hge
        omega
      have hmin1 : min (k * B) len = k * B := min_eq_left hkB_lt.le
      have hmin2 : min ((k + 1) * B) len = k * B + blockLen len B k := by
        unfold blockLen
        have hmul : (k + 1) * B = k * B + B := by ring
        omega
      have hbd_k : a + min (k * B) len ≤ d :=
        (Nat.add_le_add_left (min_le_right _ _) a).trans hbound
      have hbd_k1 : a + min ((k + 1) * B) len ≤ d :=
        (Nat.add_le_add_left (min_le_right _ _) a).trans hbound
      calc imm2BlockProd K a (min ((k + 1) * B) len) hbd_k1
          = imm2BlockProd K a (k * B + blockLen len B k) (by unfold blockLen; omega) :=
            imm2BlockProd_congr K rfl hmin2 _ _
        _ = imm2BlockProd K a (k * B) (by omega) *
              imm2BlockProd K (a + k * B) (blockLen len B k) (by unfold blockLen; omega) :=
            imm2BlockProd_add K a (k * B) (blockLen len B k) _
        _ = imm2BlockProd K a (min (k * B) len) hbd_k *
              imm2BlockProd K (blockStart a B k) (blockLen len B k) (by
                rw [blockStart_add_blockLen hB hk_lt]
                exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound) := by
            congr 1
            exact imm2BlockProd_congr K rfl hmin1.symm _ _
        _ = (List.ofFn fun j : Fin (k + 1) =>
              imm2BlockProd K (blockStart a B j.val) (blockLen len B j.val) (by
                rw [blockStart_add_blockLen hB (by omega : j.val < numBlocks len B)]
                exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound)).prod := by
            rw [ih (by omega), List.ofFn_succ', List.prod_concat]
            rfl
  have hfull : len ≤ numBlocks len B * B := by
    unfold numBlocks
    have hmod := Nat.div_add_mod (len + B - 1) B
    have hlt := Nat.mod_lt (len + B - 1) hB
    rw [mul_comm] at hmod
    omega
  have h := haux (numBlocks len B) le_rfl
  exact (imm2BlockProd_congr K rfl (min_eq_right hfull).symm _ _).trans h

/-- Block product decomposition of `imm2BlockProdFin`. -/
theorem imm2BlockProdFin_eq_listProd_blocks [CommSemiring K] {d a len B : ℕ}
    (hlen : 1 ≤ len) (hB : 1 ≤ B) (hbound : a + len ≤ d) :
    imm2BlockProdFin K d a len =
      (List.ofFn fun j : Fin (numBlocks len B) =>
        imm2BlockProdFin K d (blockStart a B j.val) (blockLen len B j.val)).prod := by
  simp only [imm2BlockProdFin, hbound, ↓reduceDIte]
  rw [imm2BlockProd_eq_listProd_blocks hlen hB hbound]
  refine (matrix_map_list_prod (MvPolynomial.rename (imm2VarEquiv d).symm).toRingHom _).trans ?_
  rw [List.map_ofFn]
  congr 1
  refine List.ext_getElem (by simp) fun i hi1 hi2 => ?_
  have hi : i < numBlocks len B := by simpa using hi1
  have hbd_i : blockStart a B i + blockLen len B i ≤ d := by
    rw [blockStart_add_blockLen hB hi]
    exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound
  simp only [List.getElem_ofFn, Function.comp_apply, hbd_i, ↓reduceDIte]
  rfl

/-- Single-matrix block entry of `imm2BlockProdFin`. -/
theorem imm2BlockProdFin_one_apply [CommSemiring K] {d a : ℕ} (ha : a < d) (u v : Fin 2) :
    imm2BlockProdFin K d a 1 u v = MvPolynomial.X ((imm2VarEquiv d).symm (⟨a, ha⟩, u, v)) := by
  have ha' : a + 1 ≤ d := by omega
  simp only [imm2BlockProdFin, ha', ↓reduceDIte, Matrix.map_apply,
    imm2BlockProd_one_apply K a ha' u v, MvPolynomial.rename_X]

/-- Full-interval `imm2BlockProdFin` equals `imm2MatProdFin`. -/
theorem imm2BlockProdFin_full [CommSemiring K] (d : ℕ) :
    imm2BlockProdFin K d 0 d = imm2MatProdFin K d := by
  have h0d : 0 + d ≤ d := by omega
  simp only [imm2BlockProdFin, h0d, ↓reduceDIte, imm2MatProdFin, imm2BlockProd_full]

end BlockPartitionHelpers

section Lemma6Formula

variable {K : Type*}

private theorem isPiOnly_mul {N k m : ℕ} {args : Fin m → SPFormula K N}
    (hm : 1 ≤ m) (hargs : ∀ j, IsSigmaPi k (args j)) :
    IsPiOnly k (SPFormula.mul args) := by
  cases k with
  | zero => exact ⟨hm, fun j => (isSigmaPi_zero_iff _).mp (hargs j)⟩
  | succ k' => exact ⟨hm, fun j => hargs j⟩

/-- Recursive divide-and-conquer syntactic multilinear `(ΣΠ)^k` formula for any entry `(u, v)` of
a contiguous block `imm2BlockProdFin K d a len` (`1 ≤ len ≤ t ^ k`, `t ≥ 2`). -/
private theorem exists_multilinear_formula_block [CommSemiring K] {d t : ℕ} (ht : 2 ≤ t) :
    ∀ (k : ℕ) (a len : ℕ) (_ : 1 ≤ len) (_ : len ≤ t ^ k) (_ : a + len ≤ d) (u v : Fin 2),
      ∃ F : SPFormula K (4 * d),
        IsSigmaPi k F ∧
        IsSyntacticMultilinear F ∧
        F.polynomial = imm2BlockProdFin K d a len u v ∧
        formulaSupp F ⊆ imm2BlockVars d a len ∧
        F.nodeCount ≤ (4 * t * 2 ^ t) ^ k
  | 0, a, len, hlen, hle, hbound, u, v => by
    have hlen1 : len = 1 := by simp at hle; omega
    subst hlen1
    let idx := (imm2VarEquiv d).symm (⟨a, by omega⟩, u, v)
    refine ⟨Formula.input idx, trivial, trivial, ?_, ?_, by simp⟩
    · exact (imm2BlockProdFin_one_apply (by omega) u v).symm
    · intro x hx
      rw [formulaSupp_input, Finset.mem_singleton] at hx
      subst hx
      simp [imm2BlockVars, idx]
  | k + 1, a, len, hlen, hle, hbound, u, v => by
    let B := t ^ k
    have hB : 1 ≤ B := Nat.one_le_pow k t (by omega)
    let r := numBlocks len B
    have hr1 : 1 ≤ r := numBlocks_pos hlen hB
    have hrt : r ≤ t := numBlocks_le hB (by simpa [B, pow_succ', mul_comm] using hle)
    have hsub_ex : ∀ (j : Fin r) (u' v' : Fin 2),
        ∃ F : SPFormula K (4 * d),
          IsSigmaPi k F ∧
          IsSyntacticMultilinear F ∧
          F.polynomial = imm2BlockProdFin K d (blockStart a B j.val) (blockLen len B j.val) u' v' ∧
          formulaSupp F ⊆ imm2BlockVars d (blockStart a B j.val) (blockLen len B j.val) ∧
          F.nodeCount ≤ (4 * t * 2 ^ t) ^ k := by
      intro j u' v'
      have hlen_j : 1 ≤ blockLen len B j.val := blockLen_pos hB j.isLt
      have hle_j : blockLen len B j.val ≤ t ^ k := blockLen_le
      have hbd_j : blockStart a B j.val + blockLen len B j.val ≤ d := by
        rw [blockStart_add_blockLen hB j.isLt]
        exact (Nat.add_le_add_left (min_le_right _ _) a).trans hbound
      exact exists_multilinear_formula_block ht k (blockStart a B j.val) (blockLen len B j.val)
        hlen_j hle_j hbd_j u' v'
    choose Fsub hFsub_sp hFsub_syn hFsub_poly hFsub_supp hFsub_nc using hsub_ex
    let prodGate : Fin (2 ^ (r - 1)) → SPFormula K (4 * d) := fun idx =>
      let p := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (r - 1) → Fin 2) =
        2 ^ (r - 1))).symm idx
      SPFormula.mul fun j : Fin r => Fsub j (pathLeft u p j) (pathRight v p j)
    let F : SPFormula K (4 * d) := SPFormula.add (fun _ => (1 : K)) prodGate
    refine ⟨F, ?_, ?_, ?_, ?_, ?_⟩
    · intro idx
      exact isPiOnly_mul hr1 fun j => hFsub_sp j _ _
    · intro idx
      refine ⟨fun j₁ j₂ hj => ?_, fun j => hFsub_syn j _ _⟩
      have hdisj : Disjoint (imm2BlockVars d (blockStart a B j₁.val) (blockLen len B j₁.val))
          (imm2BlockVars d (blockStart a B j₂.val) (blockLen len B j₂.val)) := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
        · refine disjoint_imm2BlockVars (Or.inl ?_)
          have h1 : blockStart a B j₁.val + blockLen len B j₁.val ≤ a + (j₁.val + 1) * B := by
            rw [blockStart_add_blockLen hB j₁.isLt]; exact Nat.add_le_add_left (min_le_left _ _) a
          have h2 : (j₁.val + 1) * B ≤ j₂.val * B := Nat.mul_le_mul_right B hlt
          unfold blockStart at h1 ⊢; omega
        · refine disjoint_imm2BlockVars (Or.inr ?_)
          have h1 : blockStart a B j₂.val + blockLen len B j₂.val ≤ a + (j₂.val + 1) * B := by
            rw [blockStart_add_blockLen hB j₂.isLt]; exact Nat.add_le_add_left (min_le_left _ _) a
          have h2 : (j₂.val + 1) * B ≤ j₁.val * B := Nat.mul_le_mul_right B hgt
          unfold blockStart at h1 ⊢; omega
      exact Disjoint.mono (hFsub_supp j₁ _ _) (hFsub_supp j₂ _ _) hdisj
    · rw [imm2BlockProdFin_eq_listProd_blocks hlen hB hbound, listProd_matrix_apply hr1]
      simp only [F, SPFormula.polynomial_add, map_one, one_mul]
      let e := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (r - 1) → Fin 2) =
        2 ^ (r - 1))).symm
      rw [e.sum_comp (fun p : Fin (r - 1) → Fin 2 =>
        (SPFormula.mul fun j : Fin r => Fsub j (pathLeft u p j) (pathRight v p j)).polynomial)]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [SPFormula.polynomial_mul]
      exact Finset.prod_congr rfl fun j _ => hFsub_poly j _ _
    · rw [formulaSupp_add]
      refine Finset.biUnion_subset.mpr fun idx _ => ?_
      rw [formulaSupp_mul]
      refine Finset.biUnion_subset.mpr fun j _ => (hFsub_supp j _ _).trans ?_
      refine imm2BlockVars_subset (by unfold blockStart; omega) ?_
      rw [blockStart_add_blockLen hB j.isLt]
      exact Nat.add_le_add_left (min_le_right _ _) a
    · simp only [F, SPFormula.add, Formula.nodeCount_gate, SigmaPiOp.arity]
      have hprod_nc : ∀ idx, (prodGate idx).nodeCount ≤ 1 + r * (4 * t * 2 ^ t) ^ k := by
        intro idx
        simp only [prodGate, SPFormula.mul, Formula.nodeCount_gate, SigmaPiOp.arity]
        let p := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (r - 1) → Fin 2) =
          2 ^ (r - 1))).symm idx
        have hsum :
            ∑ j : Fin r, (Fsub j (pathLeft u p j) (pathRight v p j)).nodeCount ≤
              r * (4 * t * 2 ^ t) ^ k :=
          (Finset.sum_le_card_nsmul Finset.univ _ ((4 * t * 2 ^ t) ^ k)
            fun j _ => hFsub_nc j _ _).trans (by simp)
        dsimp only [p] at hsum
        omega
      have hsum_nc : ∑ idx : Fin (2 ^ (r - 1)), (prodGate idx).nodeCount ≤
          2 ^ (r - 1) * (1 + r * (4 * t * 2 ^ t) ^ k) :=
        (Finset.sum_le_card_nsmul Finset.univ _ _ fun idx _ => hprod_nc idx).trans (by simp)
      have hpow_le : 2 ^ (r - 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
      have hSpos : 1 ≤ (4 * t * 2 ^ t) ^ k := Nat.one_le_pow k _ (by positivity)
      have hstep : 1 + 2 ^ (r - 1) * (1 + r * (4 * t * 2 ^ t) ^ k) ≤
          (4 * t * 2 ^ t) * (4 * t * 2 ^ t) ^ k := by
        have h1 : 1 + r * (4 * t * 2 ^ t) ^ k ≤ (t + 1) * (4 * t * 2 ^ t) ^ k := by
          have : r * (4 * t * 2 ^ t) ^ k ≤ t * (4 * t * 2 ^ t) ^ k :=
            Nat.mul_le_mul_right _ hrt
          nlinarith
        have h2 : 2 ^ (r - 1) * (1 + r * (4 * t * 2 ^ t) ^ k) ≤
            2 ^ t * ((t + 1) * (4 * t * 2 ^ t) ^ k) := Nat.mul_le_mul hpow_le h1
        have h3 : 2 ^ t * (t + 1) + 1 ≤ 4 * t * 2 ^ t := by
          have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
          nlinarith
        nlinarith
      rw [pow_succ']
      omega

/-- **Lemma 6 (`lem:IMMubds`, formula part)**: for any `2 ≤ d` and `1 ≤ Δ ≤ log₂ d`, `imm2Fin K d`
is computed by a syntactic multilinear `(ΣΠ)^Δ` formula of size at most
`2 ^ (6 * Δ * d ^ (1 / Δ))`. -/
theorem exists_multilinear_formula_imm2 [CommSemiring K] {d Δ : ℕ}
    (hd : 2 ≤ d) (hΔ : 1 ≤ Δ) (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d) :
    ∃ F : SPFormula K (4 * d),
      IsSigmaPi Δ F ∧
      IsSyntacticMultilinear F ∧
      F.polynomial = imm2Fin K d ∧
      (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ (6 * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have h2le : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) := by
    have hlog : (Δ : ℝ) * Real.log 2 ≤ Real.log d := by
      have h1 := (le_div_iff₀ (Real.log_pos one_lt_two)).mp hΔlog
      linarith
    have hdiv : Real.log 2 ≤ Real.log d / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp (Real.log d / Δ) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp (Real.log d * (1 / Δ)) := by ring_nf
      _ = (d : ℝ) ^ ((1 : ℝ) / Δ) := by rw [Real.rpow_def_of_pos hd_pos]
  let t : ℕ := Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / Δ))
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ t := h2le.trans (Nat.le_ceil _)
    exact_mod_cast this
  have ht_le : (t : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / Δ) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) by positivity)
    linarith
  have hd_le_tpow : d ≤ t ^ Δ := by
    have h1 : (d : ℝ) = ((d : ℝ) ^ ((1 : ℝ) / Δ)) ^ Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hΔ_pos.ne',
        Real.rpow_one]
    have h2 : ((d : ℝ) ^ ((1 : ℝ) / Δ)) ^ Δ ≤ (t : ℝ) ^ Δ :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) Δ
    rw [← h1] at h2
    exact_mod_cast h2
  -- Build the top `(ΣΠ)^Δ` gate directly summing over `p : Fin r → Fin 2` (`2^r ≤ 2^t` paths).
  obtain ⟨Δ', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : Δ ≠ 0)
  let B := t ^ Δ'
  have hB : 1 ≤ B := Nat.one_le_pow Δ' t (by omega)
  let r := numBlocks d B
  have hr1 : 1 ≤ r := numBlocks_pos (by omega) hB
  have hrt : r ≤ t := numBlocks_le hB (by simpa [B, pow_succ', mul_comm] using hd_le_tpow)
  have hsub_ex : ∀ (j : Fin r) (u' v' : Fin 2),
      ∃ F : SPFormula K (4 * d),
        IsSigmaPi Δ' F ∧
        IsSyntacticMultilinear F ∧
        F.polynomial = imm2BlockProdFin K d (blockStart 0 B j.val) (blockLen d B j.val) u' v' ∧
        formulaSupp F ⊆ imm2BlockVars d (blockStart 0 B j.val) (blockLen d B j.val) ∧
        F.nodeCount ≤ (4 * t * 2 ^ t) ^ Δ' := by
    intro j u' v'
    have hlen_j : 1 ≤ blockLen d B j.val := blockLen_pos hB j.isLt
    have hbd_j : blockStart 0 B j.val + blockLen d B j.val ≤ d := by
      rw [blockStart_add_blockLen hB j.isLt]
      exact (Nat.zero_add _).le.trans (min_le_right _ _)
    exact exists_multilinear_formula_block ht2 Δ' (blockStart 0 B j.val) (blockLen d B j.val)
      hlen_j blockLen_le hbd_j u' v'
  choose Fsub hFsub_sp hFsub_syn hFsub_poly hFsub_supp hFsub_nc using hsub_ex
  let e := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin r → Fin 2) = 2 ^ r)).symm
  let prodGate : Fin (2 ^ r) → SPFormula K (4 * d) := fun idx =>
    let p := e idx
    SPFormula.mul fun j : Fin r =>
      Fsub j (if hj : j.val = 0 then 0 else p ⟨j.val - 1, by omega⟩) (p j)
  let F : SPFormula K (4 * d) := SPFormula.add (fun _ => (1 : K)) prodGate
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · intro idx
    exact isPiOnly_mul hr1 fun j => hFsub_sp j _ _
  · intro idx
    refine ⟨fun j₁ j₂ hj => ?_, fun j => hFsub_syn j _ _⟩
    have hdisj : Disjoint (imm2BlockVars d (blockStart 0 B j₁.val) (blockLen d B j₁.val))
        (imm2BlockVars d (blockStart 0 B j₂.val) (blockLen d B j₂.val)) := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
      · refine disjoint_imm2BlockVars (Or.inl ?_)
        have h1 : blockStart 0 B j₁.val + blockLen d B j₁.val ≤ 0 + (j₁.val + 1) * B := by
          rw [blockStart_add_blockLen hB j₁.isLt]; exact Nat.add_le_add_left (min_le_left _ _) 0
        have h2 : (j₁.val + 1) * B ≤ j₂.val * B := Nat.mul_le_mul_right B hlt
        unfold blockStart at h1 ⊢; omega
      · refine disjoint_imm2BlockVars (Or.inr ?_)
        have h1 : blockStart 0 B j₂.val + blockLen d B j₂.val ≤ 0 + (j₂.val + 1) * B := by
          rw [blockStart_add_blockLen hB j₂.isLt]; exact Nat.add_le_add_left (min_le_left _ _) 0
        have h2 : (j₂.val + 1) * B ≤ j₁.val * B := Nat.mul_le_mul_right B hgt
        unfold blockStart at h1 ⊢; omega
    exact Disjoint.mono (hFsub_supp j₁ _ _) (hFsub_supp j₂ _ _) hdisj
  · rw [imm2Fin_eq_matProdFin, ← imm2BlockProdFin_full,
      imm2BlockProdFin_eq_listProd_blocks (by omega) hB (by omega), listProd_matrix_imm2 hr1]
    simp only [F, SPFormula.polynomial_add, map_one, one_mul]
    rw [e.sum_comp (fun p : Fin r → Fin 2 =>
      (SPFormula.mul fun j : Fin r =>
        Fsub j (if hj : j.val = 0 then 0 else p ⟨j.val - 1, by omega⟩) (p j)).polynomial)]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [SPFormula.polynomial_mul]
    exact Finset.prod_congr rfl fun j _ => hFsub_poly j _ _
  · have hnc_nat : F.nodeCount ≤ (4 * t * 2 ^ t) ^ (Δ' + 1) := by
      simp only [F, SPFormula.add, Formula.nodeCount_gate, SigmaPiOp.arity]
      have hprod_nc : ∀ idx, (prodGate idx).nodeCount ≤ 1 + r * (4 * t * 2 ^ t) ^ Δ' := by
        intro idx
        simp only [prodGate, SPFormula.mul, Formula.nodeCount_gate, SigmaPiOp.arity]
        have hsum :
            ∑ j : Fin r,
              (Fsub j (if hj : j.val = 0 then 0 else e idx ⟨j.val - 1, by omega⟩)
                (e idx j)).nodeCount ≤ r * (4 * t * 2 ^ t) ^ Δ' :=
          (Finset.sum_le_card_nsmul Finset.univ _ ((4 * t * 2 ^ t) ^ Δ')
            fun j _ => hFsub_nc j _ _).trans (by simp)
        omega
      have hsum_nc : ∑ idx : Fin (2 ^ r), (prodGate idx).nodeCount ≤
          2 ^ r * (1 + r * (4 * t * 2 ^ t) ^ Δ') :=
        (Finset.sum_le_card_nsmul Finset.univ _ _ fun idx _ => hprod_nc idx).trans (by simp)
      have hpow_le : 2 ^ r ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) hrt
      have hSpos : 1 ≤ (4 * t * 2 ^ t) ^ Δ' := Nat.one_le_pow Δ' _ (by positivity)
      have h1 : 1 + r * (4 * t * 2 ^ t) ^ Δ' ≤ (t + 1) * (4 * t * 2 ^ t) ^ Δ' := by
        have : r * (4 * t * 2 ^ t) ^ Δ' ≤ t * (4 * t * 2 ^ t) ^ Δ' := Nat.mul_le_mul_right _ hrt
        nlinarith
      have h2 : 2 ^ r * (1 + r * (4 * t * 2 ^ t) ^ Δ') ≤
          2 ^ t * ((t + 1) * (4 * t * 2 ^ t) ^ Δ') := Nat.mul_le_mul hpow_le h1
      have h3 : 2 ^ t * (t + 1) + 1 ≤ 4 * t * 2 ^ t := by
        have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
        nlinarith
      rw [pow_succ']
      nlinarith
    have h4t : 4 * t * 2 ^ t ≤ 2 ^ (3 * t) := by
      have hle_pow : ∀ n : ℕ, 2 ≤ n → 4 * n ≤ 2 ^ (2 * n) := by
        intro n hn
        induction n with
        | zero => omega
        | succ n ih =>
          by_cases hn2 : n < 2
          · interval_cases n <;> omega
          · have h1 := ih (by omega)
            have h2 : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by
              rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]; ring
            omega
      calc 4 * t * 2 ^ t ≤ 2 ^ (2 * t) * 2 ^ t := Nat.mul_le_mul_right _ (hle_pow t ht2)
        _ = 2 ^ (3 * t) := by rw [← pow_add]; congr 1; ring
    have hnc_pow : F.nodeCount ≤ 2 ^ (3 * t * (Δ' + 1)) := by
      calc F.nodeCount ≤ (4 * t * 2 ^ t) ^ (Δ' + 1) := hnc_nat
        _ ≤ (2 ^ (3 * t)) ^ (Δ' + 1) := Nat.pow_le_pow_left h4t _
        _ = 2 ^ (3 * t * (Δ' + 1)) := by rw [← pow_mul]
    have hcast : (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ ((3 * t * (Δ' + 1) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hnc_pow
    refine hcast.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
    push_cast at ht_le ⊢
    nlinarith

end Lemma6Formula

section Lemma6Circuit

variable {K : Type*}

/-- Valid layered program invariant: all gates are syntactically multilinear. -/
private def ProgramSyntacticML {N g : ℕ} (p : Program (sigmaPiSignature K) N g) : Prop :=
  ∀ (k : Fin g) (m : ℕ) (hop : (p.lines k).op = .mul m),
    Pairwise (Disjoint on fun j : Fin m => wireSupp p ((p.lines k).wires (hop ▸ j)))

private theorem programSyntacticML_empty {N : ℕ} :
    ProgramSyntacticML (K := K) (Program.empty : Program (sigmaPiSignature K) N 0) :=
  fun k => k.elim0

private theorem line_wires_congr {N g : ℕ} {l₁ l₂ : Line (sigmaPiSignature K) N g}
    (hl : l₁ = l₂) {m : ℕ} (h₁ : l₁.op = .mul m) (h₂ : l₂.op = .mul m) (j : Fin m) :
    l₁.wires (h₁ ▸ j) = l₂.wires (h₂ ▸ j) := by
  subst hl; rfl

private theorem programSyntacticML_gate {N g : ℕ} (p : Program (sigmaPiSignature K) N g)
    (hp : ProgramSyntacticML p) (line : Line (sigmaPiSignature K) N g)
    (hline : ∀ (m : ℕ) (hop : line.op = .mul m),
      Pairwise (Disjoint on fun j : Fin m => wireSupp p (line.wires (hop ▸ j)))) :
    ProgramSyntacticML (p.gate line) := by
  intro k m hop
  induction k using Fin.lastCases with
  | last =>
    have hop' : line.op = .mul m := by simpa [Program.lines_gate_last] using hop
    intro a b hab
    have hd := hline m hop' hab
    simp only [Function.onFun]
    have hweq : ∀ j : Fin m,
        ((p.gate line).lines (Fin.last g)).wires (hop ▸ j) = (line.wires (hop' ▸ j)).castSucc := by
      intro j
      exact line_wires_congr (Program.lines_gate_last p line) hop hop' j
    rw [hweq a, hweq b, wireSupp_gate_castSucc, wireSupp_gate_castSucc]
    exact hd
  | cast k =>
    have hop' : (p.lines k).op = .mul m := by simpa [Program.lines_gate_castSucc] using hop
    intro a b hab
    have hd := hp k m hop' hab
    simp only [Function.onFun]
    have hweq : ∀ j : Fin m,
        ((p.gate line).lines k.castSucc).wires (hop ▸ j) =
          ((p.lines k).wires (hop' ▸ j)).castSucc := by
      intro j
      exact line_wires_congr (Program.lines_gate_castSucc p line k) hop hop' j
    rw [hweq a, hweq b, wireSupp_gate_castSucc, wireSupp_gate_castSucc]
    exact hd

/-- Cast a wire from `g` gates to `g + k` gates by iterating `Wire.castSucc`. -/
private def wireAddRight {N g : ℕ} (k : ℕ) : Wire N g → Wire N (g + k)
  | .input i => .input i
  | .gate j => .gate (Fin.castAdd k j)

private theorem wireAddRight_zero {N g : ℕ} (w : Wire N g) : wireAddRight 0 w = w := by
  cases w <;> rfl

private theorem wireAddRight_succ {N g k : ℕ} (w : Wire N g) :
    wireAddRight (k + 1) w = (wireAddRight k w).castSucc := by
  cases w <;> rfl

/-- Append `m` product gates of fan-in `r` followed by one unweighted sum gate of fan-in `m`,
preserving all earlier wires and syntactic multilinearity. -/
private theorem appendSumOfProds [CommSemiring K] {N g m r l : ℕ}
    (p : Program (sigmaPiSignature K) N g) (hp : ProgramSyntacticML p)
    (ws : Fin m → Fin r → Wire N g)
    (hdisj : ∀ a : Fin m, Pairwise (Disjoint on fun j : Fin r => wireSupp p (ws a j)))
    (hdep : ∀ a j, p.wireDepthsWith SigmaPiOp.mulCost (ws a j) ≤ l)
    (S : Finset (Fin N)) (hsupp : ∀ a j, wireSupp p (ws a j) ⊆ S) :
    ∃ (p' : Program (sigmaPiSignature K) N (g + (m + 1))),
      ProgramSyntacticML p' ∧
      (∀ w : Wire N g,
        p'.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
          (wireAddRight (m + 1) w) =
        p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w) ∧
      (∀ w : Wire N g, wireSupp p' (wireAddRight (m + 1) w) = wireSupp p w) ∧
      (∀ w : Wire N g, p'.wireDepthsWith SigmaPiOp.mulCost (wireAddRight (m + 1) w) =
        p.wireDepthsWith SigmaPiOp.mulCost w) ∧
      p'.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
        (.gate (Fin.last (g + m))) =
        ∑ a : Fin m, ∏ j : Fin r,
          p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (ws a j) ∧
      wireSupp p' (.gate (Fin.last (g + m))) ⊆ S ∧
      p'.wireDepthsWith SigmaPiOp.mulCost (.gate (Fin.last (g + m))) ≤ l + 1 := by
  -- First append the `m` product gates by induction on `k ≤ m`.
  have hmul_stage : ∀ (k : ℕ) (hk : k ≤ m),
      ∃ (q : Program (sigmaPiSignature K) N (g + k)),
        ProgramSyntacticML q ∧
        (∀ w : Wire N g,
          q.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (wireAddRight k w) =
          p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w) ∧
        (∀ w : Wire N g, wireSupp q (wireAddRight k w) = wireSupp p w) ∧
        (∀ w : Wire N g, q.wireDepthsWith SigmaPiOp.mulCost (wireAddRight k w) =
          p.wireDepthsWith SigmaPiOp.mulCost w) ∧
        (∀ a : Fin k,
          q.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
            (.gate ⟨g + a.val, by omega⟩) =
          ∏ j : Fin r,
            p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
              (ws ⟨a.val, by omega⟩ j)) ∧
        (∀ a : Fin k, wireSupp q (.gate ⟨g + a.val, by omega⟩) ⊆ S) ∧
        (∀ a : Fin k,
          q.wireDepthsWith SigmaPiOp.mulCost (.gate ⟨g + a.val, by omega⟩) ≤ l + 1) := by
    intro k hk
    induction k with
    | zero =>
      exact ⟨p, hp, fun w => by rw [wireAddRight_zero], fun w => by rw [wireAddRight_zero],
        fun w => by rw [wireAddRight_zero], fun a => a.elim0, fun a => a.elim0, fun a => a.elim0⟩
    | succ k ih =>
      obtain ⟨q, hq_ml, hq_tr, hq_supp, hq_dep, hq_prod, hq_psupp, hq_pdep⟩ := ih (by omega)
      let line : Line (sigmaPiSignature K) N (g + k) :=
        ⟨.mul r, fun j => wireAddRight k (ws ⟨k, by omega⟩ j)⟩
      refine ⟨q.gate line, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · refine programSyntacticML_gate q hq_ml line fun m' hop => ?_
        cases hop
        intro j₁ j₂ hj
        simp only [Function.onFun, line, hq_supp]
        exact hdisj ⟨k, by omega⟩ hj
      · intro w
        rw [wireAddRight_succ, Program.trace_gate_castSucc, hq_tr]
      · intro w
        rw [wireAddRight_succ, wireSupp_gate_castSucc, hq_supp]
      · intro w
        rw [wireAddRight_succ, Program.wireDepthsWith_gate_castSucc, hq_dep]
      · intro a
        by_cases hak : a.val < k
        · have heq : (⟨g + a.val, by omega⟩ : Fin (g + (k + 1))) =
              (⟨g + a.val, by omega⟩ : Fin (g + k)).castSucc := rfl
          rw [heq]
          change (q.gate line).trace _ _ (Wire.gate ⟨g + a.val, by omega⟩).castSucc = _
          rw [Program.trace_gate_castSucc]
          exact hq_prod ⟨a.val, hak⟩
        · have hak_eq : a.val = k := by omega
          have heq : (⟨g + a.val, by omega⟩ : Fin (g + (k + 1))) = Fin.last (g + k) := by
            ext; dsimp; omega
          rw [heq]
          change (q.gate line).eval _ _ (Fin.last (g + k)) = _
          rw [Program.eval_gate_last]
          simp only [Line.eval, line, sigmaPiInterpretationWith]
          refine Finset.prod_congr rfl fun j _ => ?_
          have harg : (⟨a.val, by omega⟩ : Fin m) = ⟨k, by omega⟩ := by ext; exact hak_eq
          rw [harg]
          exact hq_tr (ws ⟨k, by omega⟩ j)
      · intro a
        by_cases hak : a.val < k
        · have heq : (⟨g + a.val, by omega⟩ : Fin (g + (k + 1))) =
              (⟨g + a.val, by omega⟩ : Fin (g + k)).castSucc := rfl
          rw [heq]
          change wireSupp (q.gate line) (Wire.gate ⟨g + a.val, by omega⟩).castSucc ⊆ S
          rw [wireSupp_gate_castSucc]
          exact hq_psupp ⟨a.val, hak⟩
        · have heq : (⟨g + a.val, by omega⟩ : Fin (g + (k + 1))) = Fin.last (g + k) := by
            ext; dsimp; omega
          rw [heq, wireSupp_gate_last]
          refine Finset.biUnion_subset.mpr fun j _ => ?_
          simp only [line, hq_supp]
          exact hsupp ⟨k, by omega⟩ j
      · intro a
        by_cases hak : a.val < k
        · have heq : (⟨g + a.val, by omega⟩ : Fin (g + (k + 1))) =
              (⟨g + a.val, by omega⟩ : Fin (g + k)).castSucc := rfl
          rw [heq]
          change (q.gate line).wireDepthsWith _ (Wire.gate ⟨g + a.val, by omega⟩).castSucc ≤ _
          rw [Program.wireDepthsWith_gate_castSucc]
          exact hq_pdep ⟨a.val, hak⟩
        · have heq : (⟨g + a.val, by omega⟩ : Fin (g + (k + 1))) = Fin.last (g + k) := by
            ext; dsimp; omega
          rw [heq, Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last,
            Line.depthWith_eq_sup]
          have hcost : SigmaPiOp.mulCost line.op = 1 := rfl
          rw [hcost]
          refine Nat.add_le_add_right (Finset.sup_le fun j _ => ?_) 1
          simp only [line, hq_dep]
          exact hdep ⟨k, by omega⟩ j
  obtain ⟨q, hq_ml, hq_tr, hq_supp, hq_dep, hq_prod, hq_psupp, hq_pdep⟩ := hmul_stage m le_rfl
  let sumLine : Line (sigmaPiSignature K) N (g + m) :=
    ⟨.add m (fun _ => (1 : K)),
      fun a => .gate ⟨g + a.val, by have ha_lt : a.val < m := a.isLt; omega⟩⟩
  refine ⟨q.gate sumLine, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine programSyntacticML_gate q hq_ml sumLine fun m' hop => by cases hop
  · intro w
    rw [wireAddRight_succ, Program.trace_gate_castSucc, hq_tr]
  · intro w
    rw [wireAddRight_succ, wireSupp_gate_castSucc, hq_supp]
  · intro w
    rw [wireAddRight_succ, Program.wireDepthsWith_gate_castSucc, hq_dep]
  · change (q.gate sumLine).eval _ _ (Fin.last (g + m)) = _
    rw [Program.eval_gate_last]
    simp only [Line.eval, sumLine, sigmaPiInterpretationWith, map_one, one_mul]
    refine Finset.sum_congr rfl fun a _ => hq_prod a
  · rw [wireSupp_gate_last]
    exact Finset.biUnion_subset.mpr fun a _ => hq_psupp a
  · rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    have hcost : SigmaPiOp.mulCost sumLine.op = 0 := rfl
    rw [hcost, add_zero]
    exact Finset.sup_le fun a _ => hq_pdep a

/-- **Lemma 6 (`lem:IMMubds`, circuit part)**: for any `2 ≤ d` and `1 ≤ Δ ≤ log₂ d`, `imm2Fin K d`
is computed by a syntactic (hence also semantic) multilinear arithmetic circuit `ckt` of
product-depth at most `Δ` and total size at most `16 * d ^ 2 * 2 ^ (2 * d ^ (1 / Δ))`. -/
theorem exists_multilinear_circuit_imm2 [CommSemiring K] {d Δ : ℕ}
    (hd : 2 ≤ d) (hΔ : 1 ≤ Δ) (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d) :
    ∃ ckt : SPCircuit K (4 * d),
      IsSyntacticMultilinearCircuit ckt ∧
      IsSemMultilinearCircuit ckt ∧
      ckt.productDepth ≤ Δ ∧
      ckt.polynomial = imm2Fin K d ∧
      (circuitTotalSize ckt : ℝ) ≤
        16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (2 * (d : ℝ) ^ ((1 : ℝ) / Δ)) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have h2le : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) := by
    have hlog : (Δ : ℝ) * Real.log 2 ≤ Real.log d := by
      have h1 := (le_div_iff₀ (Real.log_pos one_lt_two)).mp hΔlog
      linarith
    have hdiv : Real.log 2 ≤ Real.log d / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
    calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
      _ ≤ Real.exp (Real.log d / Δ) := Real.exp_le_exp.mpr hdiv
      _ = Real.exp (Real.log d * (1 / Δ)) := by ring_nf
      _ = (d : ℝ) ^ ((1 : ℝ) / Δ) := by rw [Real.rpow_def_of_pos hd_pos]
  let t : ℕ := Nat.ceil ((d : ℝ) ^ ((1 : ℝ) / Δ))
  have ht2 : 2 ≤ t := by
    have : (2 : ℝ) ≤ t := h2le.trans (Nat.le_ceil _)
    exact_mod_cast this
  have ht_le : (t : ℝ) ≤ 2 * (d : ℝ) ^ ((1 : ℝ) / Δ) := by
    have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) by positivity)
    linarith
  have hd_le_tpow : d ≤ t ^ Δ := by
    have h1 : (d : ℝ) = ((d : ℝ) ^ ((1 : ℝ) / Δ)) ^ Δ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hd_pos.le, one_div_mul_cancel hΔ_pos.ne',
        Real.rpow_one]
    have h2 : ((d : ℝ) ^ ((1 : ℝ) / Δ)) ^ Δ ≤ (t : ℝ) ^ Δ :=
      pow_le_pow_left₀ (by positivity) (Nat.le_ceil _) Δ
    rw [← h1] at h2
    exact_mod_cast h2
  have hΔ_le_d : Δ ≤ d := by
    have hlog_lt : Real.logb 2 d ≤ d := by
      rw [Real.logb]
      have h1 : Real.log (d : ℝ) ≤ d := (Real.log_le_sub_one_of_pos hd_pos).trans (by linarith)
      have h2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      have h3 : Real.log (d : ℝ) / Real.log 2 ≤ d := by
        have hlt2 : (d : ℝ) ≤ (2 : ℝ) ^ d := by
          have : d ≤ 2 ^ d := Nat.le_of_lt (Nat.lt_two_pow_self)
          exact_mod_cast this
        rw [div_le_iff₀ (Real.log_pos one_lt_two)]
        have hlog2 : Real.log (d : ℝ) ≤ Real.log ((2 : ℝ) ^ d) :=
          Real.log_le_log hd_pos hlt2
        rw [Real.log_pow] at hlog2
        exact hlog2
      exact h3
    exact_mod_cast hΔlog.trans hlog_lt
  -- Build layers `l = 0, ..., Δ` bottom-up!
  have hlayer : ∀ l : ℕ,
      ∃ (g : ℕ) (p : Program (sigmaPiSignature K) (4 * d) g)
        (wAt : Fin (numBlocks d (t ^ l)) → Fin 2 → Fin 2 → Wire (4 * d) g),
        g ≤ l * (4 * d * (2 ^ t + 1)) ∧
        ProgramSyntacticML p ∧
        (∀ q u v,
          p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (wAt q u v) =
            imm2BlockProdFin K d (blockStart 0 (t ^ l) q.val) (blockLen d (t ^ l) q.val) u v) ∧
        (∀ q u v, wireSupp p (wAt q u v) ⊆
          imm2BlockVars d (blockStart 0 (t ^ l) q.val) (blockLen d (t ^ l) q.val)) ∧
        (∀ q u v, p.wireDepthsWith SigmaPiOp.mulCost (wAt q u v) ≤ l) := by
    intro l
    induction l with
    | zero =>
      have hnb : numBlocks d (t ^ 0) = d := by simp [numBlocks]
      have hq_lt : ∀ q : Fin (numBlocks d (t ^ 0)), q.val < d := fun q => by
        have := q.isLt; omega
      refine ⟨0, Program.empty, fun q u v =>
        .input ((imm2VarEquiv d).symm (⟨q.val, hq_lt q⟩, u, v)),
        by simp, programSyntacticML_empty, ?_, ?_, ?_⟩
      · intro q u v
        have hlen1 : blockLen d (t ^ 0) q.val = 1 := by
          have := hq_lt q; unfold blockLen; simp; omega
        have hst : blockStart 0 (t ^ 0) q.val = q.val := by simp [blockStart]
        rw [hlen1, hst, imm2BlockProdFin_one_apply (hq_lt q)]
        rfl
      · intro q u v x hx
        rw [wireSupp_input, Finset.mem_singleton] at hx
        subst hx
        have hlen1 : blockLen d (t ^ 0) q.val = 1 := by
          have := hq_lt q; unfold blockLen; simp; omega
        have hst : blockStart 0 (t ^ 0) q.val = q.val := by simp [blockStart]
        rw [hlen1, hst]
        simp [imm2BlockVars]
      · intro q u v; rfl
    | succ l ih =>
      obtain ⟨g₀, p₀, w₀, hg₀, hp₀, htr₀, hsupp₀, hdep₀⟩ := ih
      let B := t ^ l
      have hB : 1 ≤ B := Nat.one_le_pow l t (by omega)
      let B' := t ^ (l + 1)
      have hB' : 1 ≤ B' := Nat.one_le_pow (l + 1) t (by omega)
      let n' := numBlocks d B'
      have hn'_le_d : n' ≤ d := numBlocks_le hB' (by nlinarith)
      -- Append gates for the `4 * n'` entries `(q, u, v)` one by one!
      let eEntry : Fin (n' * 4) ≃ Fin n' × Fin 2 × Fin 2 :=
        finProdFinEquiv.symm.trans
          (Equiv.prodCongr (Equiv.refl _)
            ((finCongr (by decide : 4 = 2 * 2)).trans finProdFinEquiv.symm))
      have hstep_entries : ∀ (k : ℕ) (hk : k ≤ n' * 4),
          ∃ (g : ℕ) (p : Program (sigmaPiSignature K) (4 * d) g)
            (emb : Wire (4 * d) g₀ → Wire (4 * d) g)
            (out : Fin k → Wire (4 * d) g),
            g ≤ g₀ + k * (2 ^ t + 1) ∧
            ProgramSyntacticML p ∧
            (∀ w, p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (emb w) =
              p₀.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X w) ∧
            (∀ w, wireSupp p (emb w) = wireSupp p₀ w) ∧
            (∀ w, p.wireDepthsWith SigmaPiOp.mulCost (emb w) =
              p₀.wireDepthsWith SigmaPiOp.mulCost w) ∧
            (∀ idx : Fin k,
              let e := eEntry ⟨idx.val, by omega⟩
              p.trace (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X (out idx) =
                imm2BlockProdFin K d (blockStart 0 B' e.1.val) (blockLen d B' e.1.val)
                  e.2.1 e.2.2) ∧
            (∀ idx : Fin k,
              let e := eEntry ⟨idx.val, by omega⟩
              wireSupp p (out idx) ⊆
                imm2BlockVars d (blockStart 0 B' e.1.val) (blockLen d B' e.1.val)) ∧
            (∀ idx : Fin k, p.wireDepthsWith SigmaPiOp.mulCost (out idx) ≤ l + 1) := by
        intro k hk
        induction k with
        | zero =>
          exact ⟨g₀, p₀, id, Fin.elim0, by simp, hp₀, fun _ => rfl, fun _ => rfl, fun _ => rfl,
            fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
        | succ k ihk =>
          obtain ⟨g₁, p₁, emb₁, out₁, hg₁, hp₁, htr₁, hsupp₁, hdep₁, hout_tr, hout_supp,
            hout_dep⟩ := ihk (by omega)
          let e := eEntry ⟨k, by omega⟩
          let q := e.1
          let u := e.2.1
          let v := e.2.2
          let a := blockStart 0 B' q.val
          let len := blockLen d B' q.val
          have hlen1 : 1 ≤ len := blockLen_pos hB' q.isLt
          have hlen_le : len ≤ t * B := by
            have : len ≤ B' := blockLen_le
            simpa [B', B, pow_succ', mul_comm] using this
          have hbound_q : a + len ≤ d := by
            rw [blockStart_add_blockLen hB' q.isLt]
            exact (Nat.zero_add _).le.trans (min_le_right _ _)
          let r := numBlocks len B
          have hr1 : 1 ≤ r := numBlocks_pos hlen1 hB
          have hrt : r ≤ t := numBlocks_le hB hlen_le
          have hchild_idx : ∀ j : Fin r, q.val * t + j.val < numBlocks d B := by
            intro j
            have hlt_len : j.val * B < len := by
              by_contra hge
              push Not at hge
              have := numBlocks_le hB hge
              have := j.isLt; omega
            have hlt_d : (q.val * t + j.val) * B < d := by
              have ha_eq : a = q.val * t * B := by
                dsimp only [a, blockStart, B', B]
                rw [Nat.zero_add, pow_succ']
                ring
              have hmul : (q.val * t + j.val) * B = a + j.val * B := by rw [ha_eq]; ring
              omega
            by_contra hge
            push Not at hge
            have hmod := Nat.div_add_mod (d + B - 1) B
            have hmlt := Nat.mod_lt (d + B - 1) hB
            have hdiv_le : (d + B - 1) / B ≤ q.val * t + j.val := hge
            have hmul_le : B * ((d + B - 1) / B) ≤ B * (q.val * t + j.val) :=
              Nat.mul_le_mul_left B hdiv_le
            rw [mul_comm] at hlt_d
            omega
          have hchild_start : ∀ j : Fin r,
              blockStart 0 B (q.val * t + j.val) = blockStart a B j.val := by
            intro j
            dsimp only [a, blockStart, B', B]
            rw [Nat.zero_add, pow_succ']
            ring
          have hchild_len : ∀ j : Fin r,
              blockLen d B (q.val * t + j.val) = blockLen len B j.val := by
            intro j
            have h1 : (q.val * t + j.val) * B = a + j.val * B := by
              dsimp only [a, blockStart, B', B]; rw [Nat.zero_add, pow_succ']; ring
            unfold blockLen
            rw [h1]
            have hlen_eq : len = min B' (d - a) := by
              dsimp only [len, blockLen, a, blockStart]; rw [Nat.zero_add]
            have hB'_eq : B' = t * B := by dsimp only [B', B]; rw [pow_succ']
            have hj_le : j.val + 1 ≤ t := by omega
            have h2 : j.val * B + B ≤ B' := by rw [hB'_eq]; nlinarith
            omega
          let eP := (Fintype.equivFinOfCardEq (by simp : Fintype.card (Fin (r - 1) → Fin 2) =
            2 ^ (r - 1))).symm
          let ws : Fin (2 ^ (r - 1)) → Fin r → Wire (4 * d) g₁ := fun idx j =>
            emb₁ (w₀ ⟨q.val * t + j.val, hchild_idx j⟩
              (pathLeft u (eP idx) j) (pathRight v (eP idx) j))
          have hws_disj : ∀ idx,
              Pairwise (Disjoint on fun j : Fin r => wireSupp p₁ (ws idx j)) := by
            intro idx j₁ j₂ hj
            simp only [Function.onFun, ws, hsupp₁]
            refine Disjoint.mono (hsupp₀ _ _ _) (hsupp₀ _ _ _) ?_
            rw [hchild_start j₁, hchild_len j₁, hchild_start j₂, hchild_len j₂]
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
            · refine disjoint_imm2BlockVars (Or.inl ?_)
              have h1 : blockStart a B j₁.val + blockLen len B j₁.val ≤ a + (j₁.val + 1) * B := by
                rw [blockStart_add_blockLen hB j₁.isLt]
                exact Nat.add_le_add_left (min_le_left _ _) a
              have h2 : (j₁.val + 1) * B ≤ j₂.val * B := Nat.mul_le_mul_right B hlt
              unfold blockStart at h1 ⊢; omega
            · refine disjoint_imm2BlockVars (Or.inr ?_)
              have h1 : blockStart a B j₂.val + blockLen len B j₂.val ≤ a + (j₂.val + 1) * B := by
                rw [blockStart_add_blockLen hB j₂.isLt]
                exact Nat.add_le_add_left (min_le_left _ _) a
              have h2 : (j₂.val + 1) * B ≤ j₁.val * B := Nat.mul_le_mul_right B hgt
              unfold blockStart at h1 ⊢; omega
          have hws_dep : ∀ idx j, p₁.wireDepthsWith SigmaPiOp.mulCost (ws idx j) ≤ l := by
            intro idx j; simp only [ws, hdep₁]; exact hdep₀ _ _ _
          have hws_supp : ∀ idx j, wireSupp p₁ (ws idx j) ⊆ imm2BlockVars d a len := by
            intro idx j
            simp only [ws, hsupp₁]
            refine (hsupp₀ _ _ _).trans ?_
            rw [hchild_start j, hchild_len j]
            refine imm2BlockVars_subset (by unfold blockStart; omega) ?_
            rw [blockStart_add_blockLen hB j.isLt]
            exact Nat.add_le_add_left (min_le_right _ _) a
          obtain ⟨p₂, hp₂, htr₂, hsupp₂, hdep₂, hlast_tr, hlast_supp, hlast_dep⟩ :=
            appendSumOfProds p₁ hp₁ ws hws_disj hws_dep (imm2BlockVars d a len) hws_supp
          let step := 2 ^ (r - 1) + 1
          refine ⟨g₁ + step, p₂,
            fun w => wireAddRight step (emb₁ w),
            fun idx => if h : idx.val < k then wireAddRight step (out₁ ⟨idx.val, h⟩)
              else .gate (Fin.last (g₁ + 2 ^ (r - 1))),
            ?_, hp₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · have hpow : 2 ^ (r - 1) ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) (by omega)
            dsimp only [step]
            nlinarith
          · intro w; rw [htr₂, htr₁]
          · intro w; rw [hsupp₂, hsupp₁]
          · intro w; rw [hdep₂, hdep₁]
          · intro idx
            dsimp only
            split_ifs with hlt
            · rw [htr₂]; exact hout_tr ⟨idx.val, hlt⟩
            · have heq : idx.val = k := by omega
              have he_eq : eEntry ⟨idx.val, by omega⟩ = e := by congr 1; ext; exact heq
              rw [he_eq, hlast_tr]
              change _ = imm2BlockProdFin K d a len u v
              rw [imm2BlockProdFin_eq_listProd_blocks hlen1 hB hbound_q, listProd_matrix_apply hr1]
              have hcomp := eP.sum_comp (fun p : Fin (r - 1) → Fin 2 =>
                ∏ j : Fin r, imm2BlockProdFin K d (blockStart a B j.val) (blockLen len B j.val)
                  (pathLeft u p j) (pathRight v p j))
              refine Eq.trans ?_ hcomp
              refine Finset.sum_congr rfl fun idx' _ => Finset.prod_congr rfl fun j _ => ?_
              simp only [ws, htr₁, htr₀]
              change imm2BlockProdFin K d (blockStart 0 B (q.val * t + j.val))
                  (blockLen d B (q.val * t + j.val)) _ _ = _
              rw [hchild_start j, hchild_len j]
          · intro idx
            dsimp only
            split_ifs with hlt
            · rw [hsupp₂]; exact hout_supp ⟨idx.val, hlt⟩
            · have heq : idx.val = k := by omega
              have he_eq : eEntry ⟨idx.val, by omega⟩ = e := by congr 1; ext; exact heq
              rw [he_eq]; exact hlast_supp
          · intro idx
            dsimp only
            split_ifs with hlt
            · rw [hdep₂]; exact hout_dep ⟨idx.val, hlt⟩
            · exact hlast_dep
      obtain ⟨g, p, -, out, hg, hp, -, -, -, hout_tr, hout_supp, hout_dep⟩ :=
        hstep_entries (n' * 4) le_rfl
      refine ⟨g, p, fun q u v => out (eEntry.symm (q, u, v)), ?_, hp, ?_, ?_, ?_⟩
      · have h1 : n' * 4 ≤ 4 * d := by omega
        have h2 : (n' * 4) * (2 ^ t + 1) ≤ 4 * d * (2 ^ t + 1) := Nat.mul_le_mul_right _ h1
        have h3 : (l + 1) * (4 * d * (2 ^ t + 1)) =
            l * (4 * d * (2 ^ t + 1)) + 4 * d * (2 ^ t + 1) := by ring
        omega
      · intro q u v
        have h := hout_tr (eEntry.symm (q, u, v))
        simpa using h
      · intro q u v
        have h := hout_supp (eEntry.symm (q, u, v))
        simpa using h
      · intro q u v; exact hout_dep _
  obtain ⟨g, p, wAt, hg, hp, htr, -, hdep⟩ := hlayer Δ
  have hnb1 : numBlocks d (t ^ Δ) = 1 :=
    le_antisymm (numBlocks_le (Nat.one_le_pow Δ t (by omega)) (by simpa using hd_le_tpow))
      (numBlocks_pos (by omega) (Nat.one_le_pow Δ t (by omega)))
  let q0 : Fin (numBlocks d (t ^ Δ)) := ⟨0, by omega⟩
  have hlen_full : blockLen d (t ^ Δ) 0 = d := by
    unfold blockLen; simp [hd_le_tpow]
  have hst_full : blockStart 0 (t ^ Δ) 0 = 0 := by simp [blockStart]
  let topLine : Line (sigmaPiSignature K) (4 * d) g :=
    ⟨.add 2 (fun _ => (1 : K)), fun i => if i = 0 then wAt q0 0 0 else wAt q0 0 1⟩
  let ckt : SPCircuit K (4 * d) :=
    { program := p.gate topLine, outputs := fun _ => .gate (Fin.last g) }
  have hsyn : IsSyntacticMultilinearCircuit ckt :=
    programSyntacticML_gate p hp topLine fun _ hop => by cases hop
  refine ⟨ckt, hsyn, hsyn.isSemMultilinearCircuit, ?_, ?_, ?_⟩
  · change ckt.depthWith SigmaPiOp.mulCost ≤ Δ
    rw [Circuit.depthWith_eq_sup]
    refine Finset.sup_le fun _ _ => ?_
    change (p.gate topLine).wireDepthsWith SigmaPiOp.mulCost (.gate (Fin.last g)) ≤ Δ
    rw [Program.wireDepthsWith_gateWire, Program.depthsWith_gate_last, Line.depthWith_eq_sup]
    have hcost : SigmaPiOp.mulCost topLine.op = 0 := rfl
    rw [hcost, add_zero]
    refine Finset.sup_le fun i _ => ?_
    dsimp only [topLine]
    split_ifs <;> exact hdep _ _ _
  · change (p.gate topLine).eval (sigmaPiInterpretationWith K MvPolynomial.C) MvPolynomial.X
        (Fin.last g) = imm2Fin K d
    rw [Program.eval_gate_last]
    simp only [Line.eval, topLine, sigmaPiInterpretationWith, Fin.sum_univ_two, map_one, one_mul]
    have h00 := htr q0 0 0
    have h01 := htr q0 0 1
    rw [hst_full, hlen_full, imm2BlockProdFin_full] at h00 h01
    change p.trace _ _ (wAt q0 0 0) + p.trace _ _ (wAt q0 0 1) = imm2Fin K d
    rw [h00, h01, ← imm2Fin_eq_matProdFin]
  · have hsz : circuitTotalSize ckt = (g + 1) + 4 * d := rfl
    have h2t_ge : 4 ≤ 2 ^ t := by
      have : 2 ^ 2 ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht2
      omega
    have hle_nat : circuitTotalSize ckt ≤ 16 * d ^ 2 * 2 ^ t := by
      rw [hsz]
      have hg1 : g ≤ d * (4 * d * (2 ^ t + 1)) := hg.trans (Nat.mul_le_mul_right _ hΔ_le_d)
      have h1 : 4 * d * (2 ^ t + 1) ≤ 8 * d * 2 ^ t := by nlinarith
      have h2 : d * (4 * d * (2 ^ t + 1)) ≤ 8 * d ^ 2 * 2 ^ t := by nlinarith
      nlinarith
    have hcast : (circuitTotalSize ckt : ℝ) ≤ 16 * (d : ℝ) ^ 2 * (2 : ℝ) ^ (t : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hle_nat
    refine hcast.trans ?_
    gcongr
    exact one_le_two

end Lemma6Circuit

end Papers.arxiv_1710_05481
