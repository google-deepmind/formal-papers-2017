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

public import Papers.arxiv_1710_05481.CircuitNormalForm
public import Papers.arxiv_1710_05481.ProductLemma
public import Papers.arxiv_1710_05481.RestrictionBounds
public import Papers.arxiv_1710_05481.UpperBounds
import CslibFrontier.Probability.PMF.Event
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Main Lower Bounds and Separations for Small-Depth Multilinear Formulas and Circuits

This module combines the Product Lemma (`ProductLemma.lean`), the random-restriction rank bounds
(`RandomRestriction.lean`, `RestrictionBounds.lean`), the Raz–Yehudayoff normal forms
(`MultilinearFormula.lean`, `CircuitNormalForm.lean`), and the multilinear and characteristic-zero
upper bounds (`MultilinearUpperBounds.lean`, `UpperBounds.lean`) to prove the main theorems and
corollaries of Chillara, Limaye, and Srinivasan (`arXiv:1710.05481`):

## Main results

* `Papers.arxiv_1710_05481.main_lower_bound_explicit` and
  `Papers.arxiv_1710_05481.main_lower_bound`: **Theorem 9 (`thm:mainlbd`)**, the
  `2 ^ Ω(Δ * d ^ (1 / Δ))` size lower bound for syntactically multilinear `(ΣΠ)^Δ Σ` formulas
  computing `IMM_d`.
* `Papers.arxiv_1710_05481.multilinear_formula_lower_bound_explicit`,
  `Papers.arxiv_1710_05481.multilinear_formula_lower_bound`, and
  `Papers.arxiv_1710_05481.multilinear_formula_depth_lower_bound`: **Theorem 1
  (`thm:mainlbd-informal`)** and **Corollary 11 (`cor:formlbd`)** for semantically multilinear
  formulas.
* `Papers.arxiv_1710_05481.multilinear_circuit_lower_bound_explicit`,
  `Papers.arxiv_1710_05481.multilinear_circuit_lower_bound`, and
  `Papers.arxiv_1710_05481.multilinear_circuit_depth_lower_bound`: **Corollary 10
  (`cor:cktlbd`)** for semantically multilinear circuits.
* `Papers.arxiv_1710_05481.brent_depth_reduction_tight`: **Corollary 12 (`cor:Brent`)**,
  tightness of Brent's depth-reduction for multilinear formulas.
* `Papers.arxiv_1710_05481.general_vs_multilinear_separation` and
  `Papers.arxiv_1710_05481.general_vs_multilinear_separation_eps`: **Corollary 13 (`cor:sep`)**,
  superpolynomial separation between general and multilinear `(ΣΠ)^Δ Σ` formulas over fields of
  characteristic zero (including up to product-depth `(2 - ε) * Δ`).
* `Papers.arxiv_1710_05481.nonvacuous_multilinear_formula_witness`,
  `Papers.arxiv_1710_05481.nonvacuous_multilinear_circuit_witness`, and
  `Papers.arxiv_1710_05481.nonvacuous_general_formula_witness`: concrete non-degenerate joint
  non-vacuity witnesses on intended-domain objects.
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic Cslib.Probability

section Helpers

variable {K : Type*}

/-- Any `d ≥ 1` with `1 ≤ Δ ≤ log₂ d` satisfies `2 ≤ d`. -/
private theorem two_le_of_one_le_logb {d Δ : ℕ} (hd : 1 ≤ d) (hΔ : 1 ≤ Δ)
    (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d) : 2 ≤ d := by
  have h1 : (1 : ℝ) ≤ Real.logb 2 d := (by exact_mod_cast hΔ : (1 : ℝ) ≤ Δ).trans hΔlog
  have h2 : (2 : ℝ) ^ (1 : ℝ) ≤ (d : ℝ) :=
    (Real.le_logb_iff_rpow_le one_lt_two (by positivity)).mp h1
  rw [Real.rpow_one] at h2
  exact_mod_cast h2

/-- `MvPolynomial.rename (imm2VarEquiv d)` maps `imm2Fin K d` back to `imm2 K d`. -/
private theorem rename_imm2Fin [CommSemiring K] (d : ℕ) :
    MvPolynomial.rename (imm2VarEquiv d) (imm2Fin K d) = imm2 K d := by
  rw [imm2Fin_eq_add, map_add, MvPolynomial.rename_rename, MvPolynomial.rename_rename]
  have hid : (imm2VarEquiv d : Fin (4 * d) → _) ∘ (imm2VarEquiv d).symm = id :=
    funext (imm2VarEquiv d).apply_symm_apply
  rw [hid, MvPolynomial.rename_id, AlgHom.id_apply, AlgHom.id_apply, imm2_eq_imm_add]
  congr 1
  rw [imm2MatProd_eq_listProd]
  rfl

/-- Pointwise evaluation of a finite sum of `Finsupp`s. -/
private theorem finsupp_finset_sum_apply {α β : Type*} (s : Finset α)
    (f : α → β →₀ ℕ) (b : β) : (∑ i ∈ s, f i) b = ∑ i ∈ s, f i b := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

/-- Product of `X (g i)` over a `Finset` equals a single monomial with coefficient `1`. -/
private theorem prod_X_eq_monomial [CommSemiring K] {ι σ : Type*} (s : Finset ι) (g : ι → σ) :
    (∏ i ∈ s, (X (g i) : MvPolynomial σ K)) =
      monomial (∑ i ∈ s, Finsupp.single (g i) 1) (1 : K) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
      MvPolynomial.monomial_mul_monomial, one_mul]

/-- `imm2 K d` has total degree at least `d` over any nontrivial commutative semiring. -/
private theorem le_totalDegree_imm2 [CommSemiring K] [Nontrivial K] (d : ℕ) :
    d ≤ (imm2 K d).totalDegree := by
  classical
  let m₀ : (Fin d × Fin 2 × Fin 2) →₀ ℕ :=
    ∑ i : Fin d, Finsupp.single (i, (0 : Fin 2), (0 : Fin 2)) 1
  have hm₀_apply : ∀ (i : Fin d) (u v : Fin 2),
      m₀ (i, u, v) = if u = 0 ∧ v = 0 then 1 else 0 := by
    intro i u v
    dsimp only [m₀]
    rw [finsupp_finset_sum_apply, Finset.sum_eq_single i]
    · by_cases h : u = 0 ∧ v = 0
      · obtain ⟨rfl, rfl⟩ := h; simp
      · simp [h]
    · intro j _ hji
      have hne : (j, (0 : Fin 2), (0 : Fin 2)) ≠ (i, u, v) := fun heq =>
        hji (congrArg Prod.fst heq)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hcoeff : (imm2 K d).coeff m₀ = 1 := by
    rw [imm2_eq_sum_paths, MvPolynomial.coeff_sum]
    have hterm : ∀ p : Fin d → Fin 2,
        (∏ i : Fin d, (X (i, Fin.cons (α := fun _ => Fin 2) 0 p i.castSucc, p i) :
          MvPolynomial (Fin d × Fin 2 × Fin 2) K)) =
        monomial (∑ i : Fin d,
          Finsupp.single (i, Fin.cons (α := fun _ => Fin 2) 0 p i.castSucc, p i) 1) (1 : K) :=
      fun p => prod_X_eq_monomial Finset.univ _
    simp_rw [hterm, MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single (fun _ : Fin d => (0 : Fin 2))]
    · have h0 : ∀ i : Fin (d + 1),
          Fin.cons (α := fun _ => Fin 2) 0 (fun _ : Fin d => (0 : Fin 2)) i = 0 := by
        intro i; cases i using Fin.cases with
        | zero => simp
        | succ j => simp
      have heq : (∑ i : Fin d, Finsupp.single
          (i, Fin.cons (α := fun _ => Fin 2) 0 (fun _ : Fin d => (0 : Fin 2)) i.castSucc,
            (0 : Fin 2)) 1) = m₀ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [h0 i.castSucc]
      simp [heq]
    · intro p _ hp
      have hne : (∑ i : Fin d,
          Finsupp.single (i, Fin.cons (α := fun _ => Fin 2) 0 p i.castSucc, p i) 1) ≠ m₀ := by
        intro heq
        apply hp
        funext i
        have h1 := DFunLike.congr_fun heq
          (i, Fin.cons (α := fun _ => Fin 2) 0 p i.castSucc, p i)
        rw [hm₀_apply, finsupp_finset_sum_apply] at h1
        have hpos : 0 < ∑ j : Fin d,
            (Finsupp.single (j, Fin.cons (α := fun _ => Fin 2) 0 p j.castSucc, p j) 1)
              (i, Fin.cons (α := fun _ => Fin 2) 0 p i.castSucc, p i) := by
          refine lt_of_lt_of_le (by decide : 0 < 1) ?_
          have hle := Finset.single_le_sum
            (f := fun j : Fin d =>
              (Finsupp.single (j, Fin.cons (α := fun _ => Fin 2) 0 p j.castSucc, p j) 1)
                (i, Fin.cons (α := fun _ => Fin 2) 0 p i.castSucc, p i))
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          simpa using hle
        rw [h1] at hpos
        split_ifs at hpos with h00
        · exact h00.2
        · omega
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hmem : m₀ ∈ (imm2 K d).support := MvPolynomial.mem_support_iff.mpr (by rw [hcoeff]; simp)
  have hdeg_m₀ : m₀.sum (fun _ k => k) = d := by
    have hsupp : m₀.support = Finset.univ.image fun i : Fin d => (i, (0 : Fin 2), (0 : Fin 2)) := by
      ext ⟨i, u, v⟩
      simp only [Finsupp.mem_support_iff, hm₀_apply, Finset.mem_image, Finset.mem_univ, true_and,
        Prod.mk.injEq]
      by_cases h : u = 0 ∧ v = 0
      · obtain ⟨rfl, rfl⟩ := h
        exact ⟨fun _ => ⟨i, rfl, rfl, rfl⟩, fun _ => one_ne_zero⟩
      · simp only [h, ↓reduceIte, ne_eq, not_true_eq_false, false_iff, not_exists]
        intro j hj; exact h ⟨hj.2.1.symm, hj.2.2.symm⟩
    rw [Finsupp.sum, hsupp, Finset.sum_image]
    · simp [hm₀_apply]
    · intro i₁ _ i₂ _ heq; exact congrArg Prod.fst heq
  rw [MvPolynomial.totalDegree]
  conv_lhs => rw [← hdeg_m₀]
  exact Finset.le_sup (f := fun s : (Fin d × Fin 2 × Fin 2) →₀ ℕ => s.sum fun _ e => e) hmem

/-- `imm2Fin K d` has total degree at least `d` over any nontrivial commutative semiring. -/
private theorem le_totalDegree_imm2Fin [CommSemiring K] [Nontrivial K] (d : ℕ) :
    d ≤ (imm2Fin K d).totalDegree := by
  calc d ≤ (imm2 K d).totalDegree := le_totalDegree_imm2 d
    _ = (MvPolynomial.rename (imm2VarEquiv d) (imm2Fin K d)).totalDegree := by
        rw [rename_imm2Fin]
    _ ≤ (imm2Fin K d).totalDegree := MvPolynomial.totalDegree_rename_le _ _

private theorem totalDegree_X_le_one [CommSemiring K] {σ : Type*} (i : σ) :
    (X i : MvPolynomial σ K).totalDegree ≤ 1 := by
  rw [MvPolynomial.X]
  exact (MvPolynomial.totalDegree_monomial_le _ _).trans (by simp)

/-- Any `SPFormula` of product-depth `0` computes a polynomial of total degree at most `1`. -/
private theorem totalDegree_le_one_of_productDepth_zero [CommSemiring K] {N : ℕ}
    (F : SPFormula K N) (hpd : F.productDepth = 0) : F.polynomial.totalDegree ≤ 1 := by
  induction F with
  | input i =>
    change (X i : MvPolynomial (Fin N) K).totalDegree ≤ 1
    exact totalDegree_X_le_one i
  | gate op args ih =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change (SPFormula.const a : SPFormula K N).polynomial.totalDegree ≤ 1
      simp
    | mul m =>
      change (SPFormula.mul args).productDepth = 0 at hpd
      rw [SPFormula.productDepth_mul] at hpd
      omega
    | add m c =>
      change (SPFormula.add c args).productDepth = 0 at hpd
      rw [SPFormula.productDepth_add] at hpd
      change (SPFormula.add c args).polynomial.totalDegree ≤ 1
      rw [SPFormula.polynomial_add]
      refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
      rw [Finset.sup_le_iff]
      intro j _
      have hj : SPFormula.productDepth (args j) = 0 := Nat.eq_zero_of_le_zero
        ((Finset.le_sup (f := fun i => SPFormula.productDepth (args i))
          (Finset.mem_univ j)).trans hpd.le)
      exact (MvPolynomial.totalDegree_mul _ _).trans (by
        rw [MvPolynomial.totalDegree_C, zero_add]; exact ih j hj)

/-- Step helper for `totalDegree_le_one_of_circuit_productDepth_zero`. -/
private theorem totalDegree_le_one_gate_step [CommSemiring K] {N : ℕ}
    (ckt : SPCircuit K N) (op : SigmaPiOp K)
    (ws : Fin ((sigmaPiSignature K).Arity op) → Wire N ckt.size)
    (hdep : (Finset.univ.sup fun a =>
      ckt.program.wireDepthsWith SigmaPiOp.mulCost (ws a)) + op.mulCost = 0)
    (hch : ∀ a, ckt.program.wireDepthsWith SigmaPiOp.mulCost (ws a) = 0 →
      (wirePolynomial ckt (ws a)).totalDegree ≤ 1) :
    (sigmaPiInterpretationWith K MvPolynomial.C op
      fun a => wirePolynomial ckt (ws a)).totalDegree ≤ 1 := by
  cases op with
  | const a =>
    simp only [sigmaPiInterpretationWith, MvPolynomial.totalDegree_C, Nat.zero_le]
  | mul m =>
    simp only [SigmaPiOp.mulCost_mul] at hdep
    omega
  | add m c =>
    simp only [SigmaPiOp.mulCost_add, add_zero] at hdep
    simp only [sigmaPiInterpretationWith]
    refine (MvPolynomial.totalDegree_finsetSum Finset.univ _).trans ?_
    rw [Finset.sup_le_iff]
    intro j _
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    have hdep_j : ckt.program.wireDepthsWith SigmaPiOp.mulCost (ws j) = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.le_sup (f := fun a =>
        ckt.program.wireDepthsWith SigmaPiOp.mulCost (ws a)) (Finset.mem_univ j)).trans hdep.le)
    exact hch j hdep_j

/-- Any `SPCircuit` of product-depth `0` computes a polynomial of total degree at most `1`. -/
private theorem totalDegree_le_one_of_circuit_productDepth_zero [CommSemiring K] {N : ℕ}
    (ckt : SPCircuit K N) (hpd : ckt.productDepth = 0) : ckt.polynomial.totalDegree ≤ 1 := by
  have hgate : ∀ n : ℕ, ∀ k : Fin ckt.size, k.val = n →
      ckt.program.wireDepthsWith SigmaPiOp.mulCost (.gate k) = 0 →
        (wirePolynomial ckt (.gate k)).totalDegree ≤ 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hkn hk
      have hdep_eq : ckt.program.wireDepthsWith SigmaPiOp.mulCost (.gate k) =
          (Finset.univ.sup fun a =>
            ckt.program.wireDepthsWith SigmaPiOp.mulCost ((ckt.program.lines k).wires a)) +
            ((ckt.program.lines k).op).mulCost := by
        have h1 : ckt.program.wireDepthsWith SigmaPiOp.mulCost (.gate k) =
            (ckt.program.wireFormula (.gate k)).depthWith SigmaPiOp.mulCost :=
          (ckt.program.depthWith_wireFormula SigmaPiOp.mulCost (.gate k)).symm
        rw [h1, Program.wireFormula_gate, Program.gateFormula_eq_gate, Formula.depthWith_gate]
        congr 1
        exact Finset.sup_congr rfl fun j _ =>
          ckt.program.depthWith_wireFormula SigmaPiOp.mulCost _
      rw [hdep_eq] at hk
      rw [wirePolynomial_gate]
      refine totalDegree_le_one_gate_step ckt (ckt.program.lines k).op (ckt.program.lines k).wires
        hk fun a ha => ?_
      cases hw : (ckt.program.lines k).wires a with
      | input i =>
        change (X i : MvPolynomial (Fin N) K).totalDegree ≤ 1
        exact totalDegree_X_le_one i
      | gate k' =>
        have hlt : k'.val < n := by
          have h1 : k' < k := ckt.program.lt_of_lines_wires_eq_gate k a k' hw
          omega
        exact ih k'.val hlt k' rfl (by rwa [← hw])
  have h0 : ckt.program.wireDepthsWith SigmaPiOp.mulCost (ckt.outputs 0) = 0 :=
    Nat.eq_zero_of_le_zero
      ((Circuit.wireDepthsWith_outputs_le_depthWith SigmaPiOp.mulCost ckt 0).trans hpd.le)
  cases hout : ckt.outputs 0 with
  | input i =>
    change (wirePolynomial ckt (ckt.outputs 0)).totalDegree ≤ 1
    rw [hout]
    change (X i : MvPolynomial (Fin N) K).totalDegree ≤ 1
    exact totalDegree_X_le_one i
  | gate k =>
    change (wirePolynomial ckt (ckt.outputs 0)).totalDegree ≤ 1
    rw [hout]
    exact hgate k.val k rfl (by rwa [← hout])

/-- Any `SPFormula` computing a polynomial of total degree at least `2` has at least `2` nodes. -/
private theorem two_le_nodeCount_of_two_le_totalDegree [CommSemiring K] {N : ℕ}
    (F : SPFormula K N) (hdeg : 2 ≤ F.polynomial.totalDegree) : 2 ≤ F.nodeCount := by
  cases F with
  | input i =>
    have : (X i : MvPolynomial (Fin N) K).totalDegree ≤ 1 := totalDegree_X_le_one i
    change 2 ≤ (X i : MvPolynomial (Fin N) K).totalDegree at hdeg
    omega
  | gate op args =>
    cases op with
    | const a =>
      have hargs : args = Fin.elim0 := funext fun j => j.elim0
      subst hargs
      change 2 ≤ (SPFormula.const a : SPFormula K N).polynomial.totalDegree at hdeg
      simp at hdeg
    | add m c =>
      by_cases hm : m = 0
      · subst hm
        change 2 ≤ (SPFormula.add c args).polynomial.totalDegree at hdeg
        simp [SPFormula.polynomial_add] at hdeg
      · rw [Formula.nodeCount_gate]
        have hpos : 1 ≤ ∑ j : Fin ((sigmaPiSignature K).Arity (.add m c)), (args j).nodeCount := by
          let j0 : Fin ((sigmaPiSignature K).Arity (.add m c)) := ⟨0, Nat.pos_of_ne_zero hm⟩
          exact (Nat.succ_le_of_lt (Formula.nodeCount_pos (args j0))).trans
            (Finset.single_le_sum (f := fun j => (args j).nodeCount)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
        omega
    | mul m =>
      by_cases hm : m = 0
      · subst hm
        change 2 ≤ (SPFormula.mul args).polynomial.totalDegree at hdeg
        simp [SPFormula.polynomial_mul] at hdeg
      · rw [Formula.nodeCount_gate]
        have hpos : 1 ≤ ∑ j : Fin ((sigmaPiSignature K).Arity (.mul m)), (args j).nodeCount := by
          let j0 : Fin ((sigmaPiSignature K).Arity (.mul m)) := ⟨0, Nat.pos_of_ne_zero hm⟩
          exact (Nat.succ_le_of_lt (Formula.nodeCount_pos (args j0))).trans
            (Finset.single_le_sum (f := fun j => (args j).nodeCount)
              (fun _ _ => Nat.zero_le _) (Finset.mem_univ j0))
        omega

/-- `MvPolynomial.rename e` along an equivalence preserves `IsTProduct` on `Finset.univ`. -/
private theorem IsTProduct.rename_equiv [CommSemiring K] {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (e : σ ≃ τ) {t : ℕ} {f : MvPolynomial σ K}
    (hf : IsTProduct t Finset.univ f) :
    IsTProduct t Finset.univ (MvPolynomial.rename e f) := by
  obtain ⟨X, fs, hdisj, hU, hne, hml, hvars, rfl⟩ := hf
  refine ⟨fun i => (X i).map e.toEmbedding, fun i => MvPolynomial.rename e (fs i),
    ?_, ?_, ?_, ?_, ?_, by rw [map_prod]⟩
  · intro i j hij
    rw [Function.onFun, Finset.disjoint_map]
    exact hdisj hij
  · ext y
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, iff_true]
    have hx : e.symm y ∈ Finset.univ.biUnion X := by rw [hU]; exact Finset.mem_univ _
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hx
    exact ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
  · intro i
    obtain ⟨x, hx⟩ := hne i
    exact ⟨e x, Finset.mem_map.mpr ⟨x, hx, rfl⟩⟩
  · intro i
    exact (hml i).rename e.injective
  · intro i
    refine (MvPolynomial.vars_rename e (fs i)).trans ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_map.mpr ⟨x, hvars i hx, rfl⟩

/-- `MvPolynomial.rename e` along an equivalence preserves `IsRSimple` on `Finset.univ`. -/
private theorem IsRSimple.rename_equiv [CommSemiring K] {σ τ : Type*} [Fintype σ] [Fintype τ]
    [DecidableEq σ] [DecidableEq τ] (e : σ ≃ τ) {r : ℕ} {f : MvPolynomial σ K}
    (hf : IsRSimple r Finset.univ f) :
    IsRSimple r Finset.univ (MvPolynomial.rename e f) := by
  obtain ⟨r', X, Xg, L, G, hr', hdisjX, hdisjXg, hU, hcard, hdegL, hvarsL, hmlG, hvarsG, rfl⟩ := hf
  refine ⟨r', fun i => (X i).map e.toEmbedding, Xg.map e.toEmbedding,
    fun i => MvPolynomial.rename e (L i), MvPolynomial.rename e G, hr', ?_, ?_, ?_, ?_, ?_, ?_,
    hmlG.rename e.injective, ?_, by rw [map_mul, map_prod]⟩
  · intro i j hij
    rw [Function.onFun, Finset.disjoint_map]
    exact hdisjX hij
  · intro i
    rw [Finset.disjoint_map]
    exact hdisjXg i
  · ext y
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.toEmbedding_apply, iff_true]
    have hx : e.symm y ∈ Finset.univ.biUnion X ∪ Xg := by rw [hU]; exact Finset.mem_univ _
    rcases Finset.mem_union.mp hx with h1 | h2
    · obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp h1
      exact Or.inl ⟨i, e.symm y, hi, e.apply_symm_apply y⟩
    · exact Or.inr ⟨e.symm y, h2, e.apply_symm_apply y⟩
  · have hmap_eq : (Finset.univ.biUnion fun i => (X i).map e.toEmbedding) =
        (Finset.univ.biUnion X).map e.toEmbedding := by
      ext y; simp
    rw [hmap_eq, Finset.card_map]
    exact hcard
  · intro i
    exact (MvPolynomial.totalDegree_rename_le e (L i)).trans (hdegL i)
  · intro i
    refine (MvPolynomial.vars_rename e (L i)).trans ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_map.mpr ⟨x, hvarsL i hx, rfl⟩
  · refine (MvPolynomial.vars_rename e G).trans ?_
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_map.mpr ⟨x, hvarsG hx, rfl⟩

/-- Subadditivity of `partialDerivMatrix` rank for a `List.sum`. -/
private theorem rank_partialDerivMatrix_listSum_le [Field K] {σ : Type*} (Y Z : Finset σ)
    (L : List (MvPolynomial σ K)) :
    (partialDerivMatrix Y Z L.sum).rank ≤ (L.map fun f => (partialDerivMatrix Y Z f).rank).sum := by
  induction L with
  | nil => simp
  | cons f L ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    exact (rank_partialDerivMatrix_add_le Y Z f L.sum).trans (Nat.add_le_add_left ih _)

/-- `List.sum` of a list of natural numbers equals the `Fin`-indexed sum of its entries. -/
private theorem list_sum_eq_fin_sum (L : List ℕ) : L.sum = ∑ i : Fin L.length, L[i] := by
  induction L with
  | nil => simp
  | cons a l ih =>
    rw [List.sum_cons, ih]
    dsimp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    rfl

/-- `applyRestriction ω` commutes with `List.sum`. -/
private theorem applyRestriction_listSum [CommSemiring K] {d : ℕ} (ω : SampleSpace d)
    (L : List (MvPolynomial (Fin d × Fin 2 × Fin 2) K)) :
    applyRestriction ω L.sum = (L.map (applyRestriction ω)).sum := by
  induction L with
  | nil => simp
  | cons f L ih => rw [List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]

/-- Elementary inequality: for `u ≥ 0`, `u ^ 2 ≤ 4 * exp u`. -/
private theorem sq_le_four_mul_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 2 ≤ 4 * Real.exp u := by
  have h1 : u / 2 ≤ Real.exp (u / 2) := by
    have := Real.add_one_le_exp (u / 2)
    linarith
  have h2 : (u / 2) ^ 2 ≤ (Real.exp (u / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [← Real.exp_nat_mul] at h2
  have h3 : (2 : ℕ) * (u / 2) = u := by push_cast; ring
  rw [h3] at h2
  linarith

/-- Union bound for a finite `Fin n`-indexed family of events under a `PMF`. -/
private theorem pmf_toOuterMeasure_iUnion_toReal_le {α : Type*} (p : PMF α) {n : ℕ}
    (E : Fin n → Set α) :
    (p.toOuterMeasure (⋃ i : Fin n, E i)).toReal ≤
      ∑ i : Fin n, (p.toOuterMeasure (E i)).toReal := by
  have h1 : p.toOuterMeasure (⋃ i : Fin n, E i) ≤ ∑ i : Fin n, p.toOuterMeasure (E i) := by
    simpa using MeasureTheory.measure_biUnion_finset_le (μ := p.toOuterMeasure) Finset.univ E
  have hfin : ∀ i ∈ (Finset.univ : Finset (Fin n)), p.toOuterMeasure (E i) ≠ ⊤ :=
    fun i _ => PMF.toOuterMeasure_ne_top p (E i)
  have hsum_ne_top : (∑ i : Fin n, p.toOuterMeasure (E i)) ≠ ⊤ := ENNReal.sum_ne_top.mpr hfin
  calc (p.toOuterMeasure (⋃ i : Fin n, E i)).toReal
      ≤ (∑ i : Fin n, p.toOuterMeasure (E i)).toReal := ENNReal.toReal_mono hsum_ne_top h1
    _ = ∑ i : Fin n, (p.toOuterMeasure (E i)).toReal := ENNReal.toReal_sum hfin

end Helpers

/-! ### Theorem 9 (`thm:mainlbd`): Main Lower Bound for Syntactic `(ΣΠ)^Δ Σ` Formulas -/

section Theorem9

/-- **Theorem 9 (`thm:mainlbd`, explicit constant)**: over any field `K`, for all `d ≥ 1` and
`1 ≤ Δ ≤ log₂ d`, every syntactically multilinear `(ΣΠ)^Δ Σ` formula `F` computing `imm2Fin K d`
has size at least `2 ^ (Δ * d ^ (1 / Δ) / 16000000)`. -/
theorem main_lower_bound_explicit {K : Type*} [Field K] {d Δ : ℕ}
    (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d)
    (F : SPFormula K (4 * d)) (hsyn : IsSyntacticMultilinear F)
    (hsig : IsSigmaPiSigma Δ F) (hpoly : F.polynomial = imm2Fin K d) :
    (2 : ℝ) ^ ((Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ) / 16000000) ≤ (F.nodeCount : ℝ) := by
  classical
  have hd2 : 2 ≤ d := two_le_of_one_le_logb hd hΔ hΔlog
  have hnc2 : 2 ≤ F.nodeCount :=
    two_le_nodeCount_of_two_le_totalDegree F
      (by rw [hpoly]; exact hd2.trans (le_totalDegree_imm2Fin d))
  set x : ℝ := (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ)
  set t : ℕ := max 1 (Nat.floor (x / 1000))
  by_cases ht8000 : t < 8000
  · -- Small parameter regime: `x < 8000000`, so `2 ^ (x / 16000000) ≤ 2 ≤ F.nodeCount`.
    have hx_lt : x < 8000000 := by
      have hfl_lt : Nat.floor (x / 1000) < 8000 := lt_of_le_of_lt (le_max_right _ _) ht8000
      have h1 : x / 1000 < (Nat.floor (x / 1000) : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (Nat.floor (x / 1000) : ℝ) ≤ 7999 := by exact_mod_cast Nat.le_sub_one_of_lt hfl_lt
      linarith
    calc (2 : ℝ) ^ (x / 16000000)
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
      _ ≤ (F.nodeCount : ℝ) := by exact_mod_cast hnc2
  · -- Main regime: `t ≥ 8000`, apply Product Lemma + Lemma 17 union bound.
    push Not at ht8000
    have hfl_eq : t = Nat.floor (x / 1000) := by dsimp only [t]; omega
    have ht_ge_x : x / 2000 ≤ (t : ℝ) := by
      have h1 : x / 1000 < (t : ℝ) + 1 := by rw [hfl_eq]; exact Nat.lt_floor_add_one _
      have h2 : (8000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht8000
      linarith
    have hexp_le : x / 16000000 ≤ (t : ℝ) / 4000 := by linarith
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le).trans ?_
    by_contra hlt
    push Not at hlt
    -- Step 1: Decompose `F` via the Product Lemma (`product_lemma`).
    have hS : 2 * d ≤ (Finset.univ : Finset (Fin (4 * d))).card := by simp; omega
    obtain ⟨P, Q, hPlen, hQlen, hPQsum, hPtp, hQrs⟩ :=
      product_lemma hd hΔ hΔlog Finset.univ hS F hsyn hsig (Finset.subset_univ _) le_rfl
    change ∀ f ∈ P, IsTProduct t Finset.univ f at hPtp
    change ∀ g ∈ Q, IsRSimple t Finset.univ g at hQrs
    let e := imm2VarEquiv d
    let P' := P.map (MvPolynomial.rename e)
    let Q' := Q.map (MvPolynomial.rename e)
    have hP'len : P'.length ≤ F.nodeCount := by simpa [P'] using hPlen
    have hQ'len : Q'.length ≤ F.nodeCount := by simpa [Q'] using hQlen
    have himm_sum : imm2 K d = P'.sum + Q'.sum := by
      have hren : MvPolynomial.rename e F.polynomial = imm2 K d := by
        rw [hpoly]
        exact rename_imm2Fin d
      rw [← hren, hPQsum, map_add]
      have hmap_sum : ∀ L : List (MvPolynomial (Fin (4 * d)) K),
          MvPolynomial.rename e L.sum = (L.map (MvPolynomial.rename e)).sum := fun L => by
        induction L with
        | nil => simp
        | cons a l ih => rw [List.sum_cons, map_add, ih, List.map_cons, List.sum_cons]
      rw [hmap_sum P, hmap_sum Q]
    -- Step 2: Union bound over all bad events for `P'` and `Q'`.
    let badP : Fin P'.length → Set (SampleSpace d) := fun i =>
      {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω P'[i])).rank : ℝ)}
    let badQ : Fin Q'.length → Set (SampleSpace d) := fun j =>
      {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 2) ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω Q'[j])).rank : ℝ)}
    let Bad : Set (SampleSpace d) := (⋃ i, badP i) ∪ (⋃ j, badQ j)
    have hbadP_prob : ∀ i : Fin P'.length,
        ((sampleDist d).toOuterMeasure (badP i)).toReal ≤ 2 * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
      intro i
      have hmem : P'[i] ∈ P' := List.getElem_mem i.isLt
      obtain ⟨f, hfP, hfeq⟩ := List.mem_map.mp hmem
      have htp : IsTProduct t Finset.univ P'[i] := hfeq ▸ (hPtp f hfP).rename_equiv e
      exact prob_tProduct_high_rank_le hd htp
    have hbadQ_prob : ∀ j : Fin Q'.length,
        ((sampleDist d).toOuterMeasure (badQ j)).toReal ≤ (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
      intro j
      obtain ⟨g, hgQ, hgeq⟩ := List.mem_map.mp (List.getElem_mem j.isLt)
      have hrs : IsRSimple t Finset.univ Q'[j] := hgeq ▸ (hQrs g hgQ).rename_equiv e
      have h1 := prob_rSimple_high_rank_le (by omega : 1 ≤ t) hrs
      refine h1.trans (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    have hBad_prob : ((sampleDist d).toOuterMeasure Bad).toReal < 1 := by
      have hunion_enn : (sampleDist d).toOuterMeasure Bad ≤
          (sampleDist d).toOuterMeasure (⋃ i, badP i) +
            (sampleDist d).toOuterMeasure (⋃ j, badQ j) :=
        MeasureTheory.measure_union_le _ _
      have hunion : ((sampleDist d).toOuterMeasure Bad).toReal ≤
          ((sampleDist d).toOuterMeasure (⋃ i, badP i)).toReal +
            ((sampleDist d).toOuterMeasure (⋃ j, badQ j)).toReal := by
        have hne : (sampleDist d).toOuterMeasure (⋃ i, badP i) +
            (sampleDist d).toOuterMeasure (⋃ j, badQ j) ≠ ⊤ :=
          ENNReal.add_ne_top.mpr ⟨PMF.toOuterMeasure_ne_top _ _, PMF.toOuterMeasure_ne_top _ _⟩
        calc ((sampleDist d).toOuterMeasure Bad).toReal
            ≤ ((sampleDist d).toOuterMeasure (⋃ i, badP i) +
                (sampleDist d).toOuterMeasure (⋃ j, badQ j)).toReal :=
              ENNReal.toReal_mono hne hunion_enn
          _ = _ := ENNReal.toReal_add (PMF.toOuterMeasure_ne_top _ _)
              (PMF.toOuterMeasure_ne_top _ _)
      have hsumP : ∑ i : Fin P'.length, ((sampleDist d).toOuterMeasure (badP i)).toReal ≤
          (F.nodeCount : ℝ) * (2 * (2 : ℝ) ^ (-(t : ℝ) / 2000)) := by
        calc ∑ i : Fin P'.length, ((sampleDist d).toOuterMeasure (badP i)).toReal
            ≤ ∑ _ : Fin P'.length, (2 * (2 : ℝ) ^ (-(t : ℝ) / 2000)) :=
              Finset.sum_le_sum fun i _ => hbadP_prob i
          _ = (P'.length : ℝ) * (2 * (2 : ℝ) ^ (-(t : ℝ) / 2000)) := by simp
          _ ≤ (F.nodeCount : ℝ) * (2 * (2 : ℝ) ^ (-(t : ℝ) / 2000)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hP'len) (by positivity)
      have hsumQ : ∑ j : Fin Q'.length, ((sampleDist d).toOuterMeasure (badQ j)).toReal ≤
          (F.nodeCount : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
        calc ∑ j : Fin Q'.length, ((sampleDist d).toOuterMeasure (badQ j)).toReal
            ≤ ∑ _ : Fin Q'.length, (2 : ℝ) ^ (-(t : ℝ) / 2000) :=
              Finset.sum_le_sum fun j _ => hbadQ_prob j
          _ = (Q'.length : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by simp
          _ ≤ (F.nodeCount : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 2000) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hQ'len) (by positivity)
      have hcomb : ((sampleDist d).toOuterMeasure Bad).toReal ≤
          3 * (F.nodeCount : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
        have hP := pmf_toOuterMeasure_iUnion_toReal_le (sampleDist d) badP
        have hQ := pmf_toOuterMeasure_iUnion_toReal_le (sampleDist d) badQ
        linarith
      have hstrict : 3 * (F.nodeCount : ℝ) * (2 : ℝ) ^ (-(t : ℝ) / 2000) <
          3 * (2 : ℝ) ^ ((t : ℝ) / 4000) * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
        have hpos : 0 < (2 : ℝ) ^ (-(t : ℝ) / 2000) := by positivity
        nlinarith
      have hprod : 3 * (2 : ℝ) ^ ((t : ℝ) / 4000) * (2 : ℝ) ^ (-(t : ℝ) / 2000) =
          3 * (2 : ℝ) ^ (-(t : ℝ) / 4000) := by
        rw [mul_assoc, ← Real.rpow_add two_pos]
        congr 2; ring
      have hle_34 : 3 * (2 : ℝ) ^ (-(t : ℝ) / 4000) ≤ 3 / 4 := by
        have htR : (8000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht8000
        have hpow : (2 : ℝ) ^ (-(t : ℝ) / 4000) ≤ (2 : ℝ) ^ (-2 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        have hval : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg two_pos.le,
            Real.rpow_natCast]
          norm_num
        linarith
      linarith
    -- Step 3: Extract a good restriction `ω ∉ Bad` and contradict full rank `2 ^ m(ω)`.
    have hgood_ex : ∃ ω : SampleSpace d, ω ∉ Bad := by
      by_contra hall
      push Not at hall
      have huniv : Bad = Set.univ := Set.eq_univ_of_forall hall
      rw [huniv] at hBad_prob
      have h1 : ((sampleDist d).toOuterMeasure Set.univ).toReal = 1 := by
        have := PMF.toOuterMeasure_toReal_add_compl (sampleDist d) Set.univ
        simp only [Set.compl_univ] at this
        have h0 : (sampleDist d).toOuterMeasure ∅ = 0 := MeasureTheory.OuterMeasure.empty _
        rw [h0, ENNReal.toReal_zero, add_zero] at this
        exact this
      linarith
    obtain ⟨ω, hω⟩ := hgood_ex
    have hnotP : ∀ i : Fin P'.length,
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω P'[i])).rank : ℝ) <
          (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
      intro i
      have hni : ω ∉ badP i := fun h => hω (Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩))
      exact lt_of_not_ge hni
    have hnotQ : ∀ j : Fin Q'.length,
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω Q'[j])).rank : ℝ) <
          (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
      intro j
      have hnj : ω ∉ badQ j := fun h => hω (Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩))
      have hltQ : ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω Q'[j])).rank : ℝ) <
          (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 2) := lt_of_not_ge hnj
      refine hltQ.trans_le (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
      have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      linarith
    have hrank_ub_nat :
        (partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω (imm2 K d))).rank ≤
          (∑ i : Fin P'.length,
            (partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω P'[i])).rank) +
          (∑ j : Fin Q'.length,
            (partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω Q'[j])).rank) := by
      rw [himm_sum, map_add]
      refine (rank_partialDerivMatrix_add_le _ _ _ _).trans (Nat.add_le_add ?_ ?_)
      · rw [applyRestriction_listSum]
        refine (rank_partialDerivMatrix_listSum_le _ _ _).trans ?_
        rw [list_sum_eq_fin_sum]
        refine le_of_eq (Finset.sum_bij (fun i _ => ⟨i.val, by simpa using i.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun i _ => ⟨⟨i.val, by simp [i.isLt]⟩, Finset.mem_univ _, rfl⟩)
          (fun i _ => by simp))
      · rw [applyRestriction_listSum]
        refine (rank_partialDerivMatrix_listSum_le _ _ _).trans ?_
        rw [list_sum_eq_fin_sum]
        refine le_of_eq (Finset.sum_bij (fun j _ => ⟨j.val, by simpa using j.isLt⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => Fin.ext (by simpa using congrArg Fin.val h))
          (fun j _ => ⟨⟨j.val, by simp [j.isLt]⟩, Finset.mem_univ _, rfl⟩)
          (fun j _ => by simp))
    have hrank_ub :
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω (imm2 K d))).rank : ℝ) ≤
          2 * (F.nodeCount : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
      have hcast : ((partialDerivMatrix (YSet ω) (ZSet ω)
            (applyRestriction ω (imm2 K d))).rank : ℝ) ≤
          (∑ i : Fin P'.length,
            ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω P'[i])).rank : ℝ)) +
          (∑ j : Fin Q'.length,
            ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω Q'[j])).rank : ℝ)) := by
        exact_mod_cast hrank_ub_nat
      have hsp : ∑ i : Fin P'.length,
          ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω P'[i])).rank : ℝ) ≤
          (F.nodeCount : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
        calc ∑ i : Fin P'.length, _
            ≤ ∑ _ : Fin P'.length, (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) :=
              Finset.sum_le_sum fun i _ => (hnotP i).le
          _ = (P'.length : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by simp
          _ ≤ (F.nodeCount : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hP'len) (by positivity)
      have hsq : ∑ j : Fin Q'.length,
          ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω Q'[j])).rank : ℝ) ≤
          (F.nodeCount : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
        calc ∑ j : Fin Q'.length, _
            ≤ ∑ _ : Fin Q'.length, (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) :=
              Finset.sum_le_sum fun j _ => (hnotQ j).le
          _ = (Q'.length : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by simp
          _ ≤ (F.nodeCount : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hQ'len) (by positivity)
      linarith
    have hrank_full :
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω (imm2 K d))).rank : ℝ) =
          (2 : ℝ) ^ (mParam ω : ℝ) := by
      rw [rank_partialDerivMatrix_imm2_restriction ω, Real.rpow_natCast]
      norm_cast
    rw [hrank_full] at hrank_ub
    have hstrict2 : 2 * (F.nodeCount : ℝ) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) <
        2 * (2 : ℝ) ^ ((t : ℝ) / 4000) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
      have hpos : 0 < (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by positivity
      nlinarith
    have hsimp2 : 2 * (2 : ℝ) ^ ((t : ℝ) / 4000) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) =
        (2 : ℝ) ^ ((mParam ω : ℝ) + 1 - 3 * (t : ℝ) / 4000) := by
      calc (2 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 4000) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000)
          = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ ((t : ℝ) / 4000) *
              (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by rw [Real.rpow_one]
        _ = (2 : ℝ) ^ (1 + (t : ℝ) / 4000) * (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) := by
            rw [← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ ((1 + (t : ℝ) / 4000) + ((mParam ω : ℝ) - (t : ℝ) / 1000)) := by
            rw [← Real.rpow_add two_pos]
        _ = (2 : ℝ) ^ ((mParam ω : ℝ) + 1 - 3 * (t : ℝ) / 4000) := by congr 1; ring
    have hlt_full : (2 : ℝ) ^ ((mParam ω : ℝ) + 1 - 3 * (t : ℝ) / 4000) <
        (2 : ℝ) ^ (mParam ω : ℝ) := by
      refine Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_
      have htR : (8000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht8000
      linarith
    linarith

/-- **Theorem 9 (`thm:mainlbd`)**: there exists an absolute constant `c > 0` such that over every
field `K`, for all `d ≥ 1` and `1 ≤ Δ ≤ log₂ d`, any syntactically multilinear `(ΣΠ)^Δ Σ` formula
computing `imm2Fin K d` has size at least `2 ^ (c * Δ * d ^ (1 / Δ))`. -/
theorem main_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {K : Type u} [Field K] {d Δ : ℕ}, 1 ≤ d → 1 ≤ Δ → (Δ : ℝ) ≤ Real.logb 2 d →
        ∀ F : SPFormula K (4 * d),
          IsSyntacticMultilinear F → IsSigmaPiSigma Δ F → F.polynomial = imm2Fin K d →
          (2 : ℝ) ^ (c * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ)) ≤ (F.nodeCount : ℝ) := by
  refine ⟨1 / 16000000, by norm_num, fun hd hΔ hΔlog F hsyn hsig hpoly => ?_⟩
  have h := main_lower_bound_explicit hd hΔ hΔlog F hsyn hsig hpoly
  convert h using 2
  ring

end Theorem9

/-! ### Theorem 1 (`thm:mainlbd-informal`) & Corollary 11 (`cor:formlbd`): Multilinear Formulas -/

section Theorem1AndCorollary11

/-- **Theorem 1 (`thm:mainlbd-informal`) & Corollary 11 (`cor:formlbd`, explicit constant)**: over
any field `K`, for all `d ≥ 1` and `1 ≤ Δ ≤ log₂ d`, any semantically multilinear formula `F` of
product-depth at most `Δ` computing `imm2Fin K d` has size at least
`2 ^ (Δ * d ^ (1 / Δ) / 3840000000)`. -/
theorem multilinear_formula_lower_bound_explicit {K : Type*} [Field K] {d Δ : ℕ}
    (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d)
    (F : SPFormula K (4 * d)) (hml : IsSemMultilinearFormula F)
    (hpd : F.productDepth ≤ Δ) (hpoly : F.polynomial = imm2Fin K d) :
    (2 : ℝ) ^ ((Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ) / 3840000000) ≤ (F.nodeCount : ℝ) := by
  have hd2 : 2 ≤ d := two_le_of_one_le_logb hd hΔ hΔlog
  have hnc2 : 2 ≤ F.nodeCount :=
    two_le_nodeCount_of_two_le_totalDegree F
      (by rw [hpoly]; exact hd2.trans (le_totalDegree_imm2Fin d))
  set x : ℝ := (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ)
  by_cases hx : x < 3840000000
  · calc (2 : ℝ) ^ (x / 3840000000)
        ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
      _ ≤ (F.nodeCount : ℝ) := by exact_mod_cast hnc2
  · push Not at hx
    obtain ⟨F', hF'syn, hF'sig, hF'poly, hF'nc⟩ :=
      exists_syntactic_sigmaPiSigma_of_multilinear_formula hΔ F hml hpd le_rfl
    have hlbd := main_lower_bound_explicit hd hΔ hΔlog F' hF'syn hF'sig (hF'poly.trans hpoly)
    have hF'ncR : (F'.nodeCount : ℝ) ≤ ((Δ + 1 : ℕ) : ℝ) ^ 2 * (F.nodeCount : ℝ) := by
      exact_mod_cast hF'nc
    have h2le : (2 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) := by
      have hd_pos : (0 : ℝ) < d := by positivity
      have hΔ_pos : (0 : ℝ) < Δ := by positivity
      have hlog : (Δ : ℝ) * Real.log 2 ≤ Real.log d := by
        have h1 := (le_div_iff₀ (Real.log_pos one_lt_two)).mp hΔlog
        linarith
      have hdiv : Real.log 2 ≤ Real.log d / Δ := (le_div_iff₀ hΔ_pos).mpr (by linarith)
      calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log two_pos).symm
        _ ≤ Real.exp (Real.log d / Δ) := Real.exp_le_exp.mpr hdiv
        _ = Real.exp (Real.log d * (1 / Δ)) := by ring_nf
        _ = (d : ℝ) ^ ((1 : ℝ) / Δ) := by rw [Real.rpow_def_of_pos hd_pos]
    have hΔ1_le_x : ((Δ + 1 : ℕ) : ℝ) ≤ x := by
      have hΔR : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ
      push_cast
      nlinarith
    have hsq_le : ((Δ + 1 : ℕ) : ℝ) ^ 2 ≤ (2 : ℝ) ^ (x / 32000000) := by
      have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
        have := Real.log_two_gt_d9
        linarith
      set u : ℝ := x * Real.log 2 / 64000000
      have hu : 0 ≤ u := by dsimp only [u]; positivity
      have hexp_u : Real.exp u = (2 : ℝ) ^ (x / 64000000) := by
        rw [Real.rpow_def_of_pos two_pos]
        congr 1; dsimp only [u]; ring
      have hu2 : u ^ 2 ≤ 4 * (2 : ℝ) ^ (x / 64000000) := by
        rw [← hexp_u]; exact sq_le_four_mul_exp hu
      have hx_le_u : x ≤ 128000000 * u := by
        dsimp only [u]
        nlinarith
      have hx2 : x ^ 2 ≤ (2 : ℝ) ^ (56 : ℝ) * (2 : ℝ) ^ (x / 64000000) := by
        have h1 : x ^ 2 ≤ (128000000 * u) ^ 2 := pow_le_pow_left₀ (by linarith) hx_le_u 2
        have h2 : (128000000 : ℝ) ^ 2 * 4 ≤ (2 : ℝ) ^ (56 : ℝ) := by norm_num
        nlinarith
      have h56 : (2 : ℝ) ^ (56 : ℝ) ≤ (2 : ℝ) ^ (x / 64000000) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      calc ((Δ + 1 : ℕ) : ℝ) ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hΔ1_le_x 2
        _ ≤ (2 : ℝ) ^ (56 : ℝ) * (2 : ℝ) ^ (x / 64000000) := hx2
        _ ≤ (2 : ℝ) ^ (x / 64000000) * (2 : ℝ) ^ (x / 64000000) :=
            mul_le_mul_of_nonneg_right h56 (by positivity)
        _ = (2 : ℝ) ^ (x / 32000000) := by
            rw [← Real.rpow_add two_pos]; congr 1; ring
    have hmul_le : (2 : ℝ) ^ (x / 16000000) ≤ (2 : ℝ) ^ (x / 32000000) * (F.nodeCount : ℝ) :=
      hlbd.trans (hF'ncR.trans (mul_le_mul_of_nonneg_right hsq_le (Nat.cast_nonneg _)))
    have hsplit : (2 : ℝ) ^ (x / 16000000) =
        (2 : ℝ) ^ (x / 32000000) * (2 : ℝ) ^ (x / 32000000) := by
      rw [← Real.rpow_add two_pos]; congr 1; ring
    rw [hsplit] at hmul_le
    have hhalf : (2 : ℝ) ^ (x / 32000000) ≤ (F.nodeCount : ℝ) :=
      le_of_mul_le_mul_left hmul_le (by positivity)
    exact (Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)).trans hhalf

/-- **Theorem 1 (`thm:mainlbd-informal`) & Corollary 11 (`cor:formlbd`)**: there exists an absolute
constant `c > 0` such that over every field `K`, for all `d ≥ 1` and `1 ≤ Δ ≤ log₂ d`, any
semantically multilinear formula `F` of product-depth at most `Δ` computing `imm2Fin K d` has size
at least `2 ^ (c * Δ * d ^ (1 / Δ))`. -/
theorem multilinear_formula_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {K : Type u} [Field K] {d Δ : ℕ}, 1 ≤ d → 1 ≤ Δ → (Δ : ℝ) ≤ Real.logb 2 d →
        ∀ F : SPFormula K (4 * d),
          IsSemMultilinearFormula F → F.productDepth ≤ Δ → F.polynomial = imm2Fin K d →
          (2 : ℝ) ^ (c * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ)) ≤ (F.nodeCount : ℝ) := by
  refine ⟨1 / 3840000000, by norm_num, fun hd hΔ hΔlog F hml hpd hpoly => ?_⟩
  have h := multilinear_formula_lower_bound_explicit hd hΔ hΔlog F hml hpd hpoly
  convert h using 2
  ring

/-- **Corollary 11 (`cor:formlbd`, polynomial-size depth lower bound)**: for every degree bound
`k : ℕ`, there exists `c > 0` such that over every field `K` and for every `d ≥ 2`, any
semantically multilinear formula `F` of size at most `d ^ k` computing `imm2Fin K d` has
product-depth at least `c * log₂ d`. -/
theorem multilinear_formula_depth_lower_bound.{u} (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {K : Type u} [Field K] {d : ℕ}, 2 ≤ d →
        ∀ F : SPFormula K (4 * d),
          IsSemMultilinearFormula F → F.polynomial = imm2Fin K d →
          (F.nodeCount : ℝ) ≤ (d : ℝ) ^ k →
          c * Real.logb 2 d ≤ (F.productDepth : ℝ) := by
  let c : ℝ := min 1 ((Real.log 2) ^ 2 / (4 * 3840000000 * ((k : ℝ) + 1)))
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hc_pos : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨c, hc_pos, fun {K} _ {d} hd F hml hpoly hsize => ?_⟩
  have hpd_pos : 1 ≤ F.productDepth := by
    by_contra h0
    have hpd0 : F.productDepth = 0 := by omega
    have hdeg1 := totalDegree_le_one_of_productDepth_zero F hpd0
    have hdeg2 := hd.trans (le_totalDegree_imm2Fin (K := K) d)
    rw [hpoly] at hdeg1
    omega
  by_contra hlt
  push Not at hlt
  have hlogd_pos : 0 < Real.logb 2 d :=
    Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < d))
  have hc_le1 : c ≤ 1 := min_le_left _ _
  have hΔlog : (F.productDepth : ℝ) ≤ Real.logb 2 d := by nlinarith
  have hlbd := multilinear_formula_lower_bound_explicit (by omega : 1 ≤ d) hpd_pos hΔlog F hml
    le_rfl hpoly
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔ_pos : (0 : ℝ) < F.productDepth := by positivity
  have hrpow_eq : (d : ℝ) ^ ((1 : ℝ) / F.productDepth) =
      Real.exp (Real.log 2 * (Real.logb 2 d / F.productDepth)) := by
    rw [Real.rpow_def_of_pos hd_pos, Real.logb]
    congr 1
    field_simp [hlog2_pos.ne', hΔ_pos.ne']
  have hexp_lb : (Real.log 2 * (Real.logb 2 d / F.productDepth)) ^ 2 / 4 ≤
      (d : ℝ) ^ ((1 : ℝ) / F.productDepth) := by
    rw [hrpow_eq]
    have h := sq_le_four_mul_exp (show 0 ≤ Real.log 2 * (Real.logb 2 d / F.productDepth) by
      positivity)
    linarith
  have hc_le2 : c ≤ (Real.log 2) ^ 2 / (4 * 3840000000 * ((k : ℝ) + 1)) := min_le_right _ _
  have hratio : ((k : ℝ) + 1) * Real.logb 2 d <
      (F.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / F.productDepth) / 3840000000 := by
    have hstep1 : (F.productDepth : ℝ) *
        ((Real.log 2 * (Real.logb 2 d / F.productDepth)) ^ 2 / 4) / 3840000000 =
        ((Real.log 2) ^ 2 / (4 * 3840000000)) * (Real.logb 2 d / F.productDepth) *
          Real.logb 2 d := by
      field_simp [hΔ_pos.ne']
    have hstep2 : (1 : ℝ) / c < Real.logb 2 d / F.productDepth := by
      rw [div_lt_div_iff₀ hc_pos hΔ_pos, one_mul]
      linarith
    have hstep3 : ((k : ℝ) + 1) ≤ ((Real.log 2) ^ 2 / (4 * 3840000000)) * (1 / c) := by
      have h1 : c * (4 * 3840000000 * ((k : ℝ) + 1)) ≤ (Real.log 2) ^ 2 :=
        (le_div_iff₀ (by positivity)).mp hc_le2
      rw [mul_one_div, le_div_iff₀ hc_pos]
      linarith
    have hstep4 : ((k : ℝ) + 1) * Real.logb 2 d <
        ((Real.log 2) ^ 2 / (4 * 3840000000)) * (Real.logb 2 d / F.productDepth) *
          Real.logb 2 d := by
      have hpos : 0 < (Real.log 2) ^ 2 / (4 * 3840000000) := by positivity
      have hlt_coef : ((k : ℝ) + 1) <
          ((Real.log 2) ^ 2 / (4 * 3840000000)) * (Real.logb 2 d / F.productDepth) :=
        lt_of_le_of_lt hstep3 (mul_lt_mul_of_pos_left hstep2 hpos)
      exact mul_lt_mul_of_pos_right hlt_coef hlogd_pos
    have hstep5 : (F.productDepth : ℝ) *
        ((Real.log 2 * (Real.logb 2 d / F.productDepth)) ^ 2 / 4) / 3840000000 ≤
        (F.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / F.productDepth) / 3840000000 := by
      have := mul_le_mul_of_nonneg_left hexp_lb hΔ_pos.le
      linarith
    linarith
  have hdk : (d : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 d) := by
    rw [← Real.rpow_natCast (d : ℝ) k, Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos two_pos,
      Real.logb]
    congr 1
    field_simp [hlog2_pos.ne']
  have hstrict : (d : ℝ) ^ k <
      (2 : ℝ) ^ ((F.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / F.productDepth) / 3840000000) := by
    rw [hdk]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by nlinarith)
  linarith

end Theorem1AndCorollary11

/-! ### Corollary 10 (`cor:cktlbd`): Multilinear Circuit Lower Bounds -/

section Corollary10

/-- Helper: `Δ + 1 ≤ 2 ^ Δ` for all `Δ ≥ 1`. -/
private theorem add_one_le_two_pow {Δ : ℕ} (hΔ : 1 ≤ Δ) : Δ + 1 ≤ 2 ^ Δ := by
  induction Δ with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => decide
    | succ m =>
      have h1 := ih (by omega)
      have h2 : 2 ^ (m + 2) = 2 * 2 ^ (m + 1) := by ring
      omega

/-- **Corollary 10 (`cor:cktlbd`, explicit constant, full range `1 ≤ Δ ≤ log₂ d`)**: over any field
`K`, for all `d ≥ 1` and `1 ≤ Δ ≤ log₂ d`, any semantically multilinear circuit `ckt` of
product-depth at most `Δ` computing `imm2Fin K d` has total size at least
`2 ^ (d ^ (1 / Δ) / 96000000)`. -/
theorem multilinear_circuit_lower_bound_explicit {K : Type*} [Field K] {d Δ : ℕ}
    (hd : 1 ≤ d) (hΔ : 1 ≤ Δ) (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d)
    (ckt : SPCircuit K (4 * d)) (hml : IsSemMultilinearCircuit ckt)
    (hpd : ckt.productDepth ≤ Δ) (hpoly : ckt.polynomial = imm2Fin K d) :
    (2 : ℝ) ^ ((d : ℝ) ^ ((1 : ℝ) / Δ) / 96000000) ≤ (circuitTotalSize ckt : ℝ) := by
  have hd2 : 2 ≤ d := two_le_of_one_le_logb hd hΔ hΔlog
  set s := circuitTotalSize ckt
  have hs2 : 2 ≤ s := by
    change 2 ≤ ckt.size + 4 * d
    omega
  obtain ⟨F, hFsyn, hFsig, hFpoly, hFnc⟩ :=
    exists_syntactic_sigmaPiSigma_of_multilinear_circuit hΔ (by omega : 1 ≤ s) ckt hml hpd le_rfl
  have hlbd := main_lower_bound_explicit hd hΔ hΔlog F hFsyn hFsig (hFpoly.trans hpoly)
  have hΔpow : (Δ + 1) ^ 2 ≤ 2 ^ (2 * Δ + 1) := by
    have h1 := Nat.pow_le_pow_left (add_one_le_two_pow hΔ) 2
    rw [← pow_mul, mul_comm Δ 2] at h1
    exact h1.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have hFnc_le : F.nodeCount ≤ (2 * s) ^ (2 * Δ + 1) := by
    refine hFnc.trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hΔpow
  have hFncR : (F.nodeCount : ℝ) ≤ (2 * (s : ℝ)) ^ (2 * Δ + 1) := by exact_mod_cast hFnc_le
  have hpow_le : ((2 : ℝ) ^ ((d : ℝ) ^ ((1 : ℝ) / Δ) / 48000000)) ^ (2 * Δ + 1) ≤
      (2 * (s : ℝ)) ^ (2 * Δ + 1) := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
    refine (Real.rpow_le_rpow_of_exponent_le one_le_two ?_).trans (hlbd.trans hFncR)
    have h3 : ((2 * Δ + 1 : ℕ) : ℝ) ≤ 3 * (Δ : ℝ) := by
      have : 2 * Δ + 1 ≤ 3 * Δ := by omega
      exact_mod_cast this
    have hy : (0 : ℝ) ≤ (d : ℝ) ^ ((1 : ℝ) / Δ) := by positivity
    nlinarith
  have h2s : (2 : ℝ) ^ ((d : ℝ) ^ ((1 : ℝ) / Δ) / 48000000) ≤ 2 * (s : ℝ) :=
    le_of_pow_le_pow_left₀ (by omega : 2 * Δ + 1 ≠ 0) (by positivity) hpow_le
  have hsq : ((2 : ℝ) ^ ((d : ℝ) ^ ((1 : ℝ) / Δ) / 96000000)) ^ 2 ≤ (s : ℝ) ^ 2 := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul two_pos.le]
    have h1 : (d : ℝ) ^ ((1 : ℝ) / Δ) / 96000000 * (2 : ℕ) =
        (d : ℝ) ^ ((1 : ℝ) / Δ) / 48000000 := by push_cast; ring
    rw [h1]
    have hs_ge2 : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs2
    exact h2s.trans (by nlinarith)
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (Nat.cast_nonneg s) hsq

/-- **Corollary 10 (`cor:cktlbd`)**: there exists an absolute constant `c > 0` such that over every
field `K`, for all `d ≥ 4` and `1 ≤ Δ ≤ log₂ d / log₂ (log₂ d)`, any semantically multilinear
circuit of product-depth at most `Δ` computing `imm2Fin K d` has total size at least
`2 ^ (c * d ^ (1 / Δ))`. -/
theorem multilinear_circuit_lower_bound.{u} :
    ∃ c : ℝ, 0 < c ∧
      ∀ {K : Type u} [Field K] {d Δ : ℕ}, 4 ≤ d → 1 ≤ Δ →
        (Δ : ℝ) ≤ Real.logb 2 d / Real.logb 2 (Real.logb 2 d) →
        ∀ ckt : SPCircuit K (4 * d),
          IsSemMultilinearCircuit ckt → ckt.productDepth ≤ Δ → ckt.polynomial = imm2Fin K d →
          (2 : ℝ) ^ (c * (d : ℝ) ^ ((1 : ℝ) / Δ)) ≤ (circuitTotalSize ckt : ℝ) := by
  refine ⟨1 / 96000000, by norm_num, fun {K} _ {d Δ} hd4 hΔ hΔlog ckt hml hpd hpoly => ?_⟩
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity)]
    norm_num
    exact_mod_cast hd4
  have hloglog_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 d) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith)]
    rw [Real.rpow_one]
    exact hlogd_ge2
  have hΔle_logd : (Δ : ℝ) ≤ Real.logb 2 d :=
    hΔlog.trans (div_le_self (by linarith) hloglog_ge1)
  have h := multilinear_circuit_lower_bound_explicit (by omega : 1 ≤ d) hΔ hΔle_logd ckt hml hpd
    hpoly
  convert h using 2
  ring

/-- **Corollary 10 (`cor:cktlbd`, polynomial-size depth lower bound)**: for every degree bound
`k : ℕ`, there exist `c > 0` and `d₀ : ℕ` such that over every field `K` and for all `d ≥ d₀`, any
semantically multilinear circuit of total size at most `d ^ k` computing `imm2Fin K d` has
product-depth at least `c * (log₂ d / log₂ (log₂ d))`. -/
theorem multilinear_circuit_depth_lower_bound.{u} (k : ℕ) :
    ∃ (c : ℝ) (d₀ : ℕ), 0 < c ∧
      ∀ {K : Type u} [Field K] {d : ℕ}, d₀ ≤ d →
        ∀ ckt : SPCircuit K (4 * d),
          IsSemMultilinearCircuit ckt → ckt.polynomial = imm2Fin K d →
          (circuitTotalSize ckt : ℝ) ≤ (d : ℝ) ^ k →
          c * (Real.logb 2 d / Real.logb 2 (Real.logb 2 d)) ≤ (ckt.productDepth : ℝ) := by
  refine ⟨1 / 2, 2 ^ (96000000 * k + 2), by norm_num, fun {K} _ {d} hd ckt hml hpoly hsize => ?_⟩
  have hd_ge4 : 4 ≤ d :=
    (show 4 ≤ 2 ^ (96000000 * k + 2) from
      (by decide : 4 = 2 ^ 2).le.trans (Nat.pow_le_pow_right (by decide) (by omega))).trans hd
  have hpd_pos : 1 ≤ ckt.productDepth := by
    by_contra h0
    have hpd0 : ckt.productDepth = 0 := by omega
    have hdeg1 := totalDegree_le_one_of_circuit_productDepth_zero ckt hpd0
    have hdeg2 := (show 2 ≤ d by omega).trans (le_totalDegree_imm2Fin (K := K) d)
    rw [hpoly] at hdeg1
    omega
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlogd_ge : ((96000000 * k + 2 : ℕ) : ℝ) ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hd_pos, Real.rpow_natCast]
    exact_mod_cast hd
  have hlogd_ge2 : (2 : ℝ) ≤ Real.logb 2 d := by
    have : (2 : ℝ) ≤ ((96000000 * k + 2 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 ≤ 96000000 * k + 2)
    linarith
  have hloglog_ge1 : (1 : ℝ) ≤ Real.logb 2 (Real.logb 2 d) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by linarith), Real.rpow_one]
    exact hlogd_ge2
  by_contra hlt
  push Not at hlt
  have hΔ_pos : (0 : ℝ) < ckt.productDepth := by positivity
  have hΔle_logd : (ckt.productDepth : ℝ) ≤ Real.logb 2 d := by
    have h1 : Real.logb 2 d / Real.logb 2 (Real.logb 2 d) ≤ Real.logb 2 d :=
      div_le_self (by linarith) hloglog_ge1
    linarith
  have hlbd := multilinear_circuit_lower_bound_explicit (by omega : 1 ≤ d) hpd_pos hΔle_logd ckt
    hml le_rfl hpoly
  have hlog_ratio : 2 * Real.logb 2 (Real.logb 2 d) < Real.logb 2 d / ckt.productDepth := by
    rw [lt_div_iff₀ hΔ_pos]
    have h1 := (lt_div_iff₀ (by linarith : (0 : ℝ) < Real.logb 2 (Real.logb 2 d))).mp
      (by linarith : 2 * (ckt.productDepth : ℝ) < Real.logb 2 d / Real.logb 2 (Real.logb 2 d))
    linarith
  have hpow_gt : (Real.logb 2 d) ^ 2 < (d : ℝ) ^ ((1 : ℝ) / ckt.productDepth) := by
    have h1 : (d : ℝ) ^ ((1 : ℝ) / ckt.productDepth) =
        (2 : ℝ) ^ (Real.logb 2 d / ckt.productDepth) := by
      rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos two_pos, Real.logb]
      congr 1; field_simp [(Real.log_pos one_lt_two).ne', hΔ_pos.ne']
    have h2 : (Real.logb 2 d) ^ 2 = (2 : ℝ) ^ (2 * Real.logb 2 (Real.logb 2 d)) := by
      rw [← Real.rpow_natCast (Real.logb 2 d) 2, Real.rpow_def_of_pos (by linarith),
        Real.rpow_def_of_pos two_pos, Real.logb, Real.logb]
      congr 1; push_cast; field_simp [(Real.log_pos one_lt_two).ne']
    rw [h1, h2]
    exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlog_ratio
  have hdk : (d : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 d) := by
    rw [← Real.rpow_natCast (d : ℝ) k, Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos two_pos,
      Real.logb]
    congr 1; field_simp [(Real.log_pos one_lt_two).ne']
  have hexp_gt : (k : ℝ) * Real.logb 2 d < (d : ℝ) ^ ((1 : ℝ) / ckt.productDepth) / 96000000 := by
    have h1 : (96000000 : ℝ) * (k : ℝ) < Real.logb 2 d := by push_cast at hlogd_ge; linarith
    have h2 : (96000000 : ℝ) * (k : ℝ) * Real.logb 2 d < (Real.logb 2 d) ^ 2 := by nlinarith
    linarith
  have hstrict : (d : ℝ) ^ k < (2 : ℝ) ^ ((d : ℝ) ^ ((1 : ℝ) / ckt.productDepth) / 96000000) := by
    rw [hdk]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_gt
  linarith

end Corollary10

/-! ### Corollary 12 (`cor:Brent`): Tightness of Brent's Depth-Reduction -/

section Corollary12

/-- **Corollary 12 (`cor:Brent`, Tightness of Brent's depth-reduction for multilinear formulas)**:
for every field `K`, the explicit `4 * d`-variable polynomial family `imm2Fin K d` satisfies:
1. For every `d ≥ 2`, `imm2Fin K d` has a syntactically multilinear formula of size at most
   `d ^ 24` (and product-depth `⌊log₂ d⌋`).
2. For any depth function `Δ : ℕ → ℕ` with `Δ(d) = o(log₂ d)` and any exponent `k : ℕ`, for all
   sufficiently large `d`, every semantically multilinear formula computing `imm2Fin K d` of depth
   (or product-depth) at most `Δ d` has size strictly larger than `d ^ k`. -/
theorem brent_depth_reduction_tight {K : Type*} [Field K] :
    (∀ d : ℕ, 2 ≤ d →
      ∃ F : SPFormula K (4 * d),
        IsSyntacticMultilinear F ∧
        F.polynomial = imm2Fin K d ∧
        (F.nodeCount : ℝ) ≤ (d : ℝ) ^ (24 : ℕ)) ∧
    (∀ (Δ : ℕ → ℕ), (∀ ε : ℝ, 0 < ε → ∃ d₀ : ℕ, ∀ d ≥ d₀, (Δ d : ℝ) ≤ ε * Real.logb 2 d) →
      ∀ k : ℕ, ∃ d₀ : ℕ, ∀ d ≥ d₀,
        ∀ F : SPFormula K (4 * d),
          IsSemMultilinearFormula F → F.depth ≤ Δ d → F.polynomial = imm2Fin K d →
          (d : ℝ) ^ k < (F.nodeCount : ℝ)) := by
  constructor
  · intro d hd
    have hlogd_ge1 : (1 : ℝ) ≤ Real.logb 2 d := by
      rw [Real.le_logb_iff_rpow_le one_lt_two (by positivity), Real.rpow_one]
      exact_mod_cast hd
    let Δ := Nat.floor (Real.logb 2 d)
    have hΔ1 : 1 ≤ Δ := Nat.one_le_iff_ne_zero.mpr (by
      intro h0
      have hlt : Real.logb 2 d < 1 := by
        have := Nat.lt_floor_add_one (Real.logb 2 d)
        change Real.logb 2 d < (Δ : ℝ) + 1 at this
        rw [h0] at this; norm_num at this; linarith
      linarith)
    have hΔlog : (Δ : ℝ) ≤ Real.logb 2 d := Nat.floor_le (by linarith)
    obtain ⟨F, -, hFsyn, hFpoly, hFnc⟩ := exists_multilinear_formula_imm2 (K := K) hd hΔ1 hΔlog
    refine ⟨F, hFsyn, hFpoly, hFnc.trans ?_⟩
    have hd_pos : (0 : ℝ) < d := by positivity
    have hΔ_pos : (0 : ℝ) < Δ := by positivity
    have hlog_div : Real.logb 2 d / Δ ≤ 2 := by
      rw [div_le_iff₀ hΔ_pos]
      have h1 : Real.logb 2 d < (Δ : ℝ) + 1 := Nat.lt_floor_add_one _
      have h2 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔ1
      linarith
    have hdrpow : (d : ℝ) ^ ((1 : ℝ) / Δ) ≤ 4 := by
      have h1 : (d : ℝ) ^ ((1 : ℝ) / Δ) = (2 : ℝ) ^ (Real.logb 2 d / Δ) := by
        rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos two_pos, Real.logb]
        congr 1
        field_simp [(Real.log_pos one_lt_two).ne', hΔ_pos.ne']
      rw [h1]
      calc (2 : ℝ) ^ (Real.logb 2 d / Δ) ≤ (2 : ℝ) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hlog_div
        _ = 4 := by norm_num
    have hd24 : (d : ℝ) ^ (24 : ℕ) = (2 : ℝ) ^ (24 * Real.logb 2 d) := by
      rw [← Real.rpow_natCast (d : ℝ) 24, Real.rpow_def_of_pos hd_pos,
        Real.rpow_def_of_pos two_pos, Real.logb]
      congr 1
      push_cast
      field_simp [(Real.log_pos one_lt_two).ne']
    rw [hd24]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
  · intro Δ hΔo k
    obtain ⟨c, hc_pos, hdepth⟩ := multilinear_formula_depth_lower_bound k
    obtain ⟨d₀, hd₀⟩ := hΔo (c / 2) (by linarith)
    refine ⟨max 2 d₀, fun d hd F hml hdep hpoly => ?_⟩
    have hd2 : 2 ≤ d := (le_max_left 2 d₀).trans hd
    have hlogd_pos : 0 < Real.logb 2 d :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < d))
    by_contra hle
    push Not at hle
    have hpd_lb := hdepth hd2 F hml hpoly hle
    have hpd_ub : (F.productDepth : ℝ) ≤ (c / 2) * Real.logb 2 d := by
      have h1 : F.productDepth ≤ Δ d := (SPFormula.productDepth_le_depth F).trans hdep
      have h2 : (F.productDepth : ℝ) ≤ (Δ d : ℝ) := by exact_mod_cast h1
      exact h2.trans (hd₀ d ((le_max_right 2 d₀).trans hd))
    nlinarith

end Corollary12

/-! ### Corollary 13 (`cor:sep`): Separation of General vs. Multilinear Formulas -/

section Corollary13

/-- Parameterized separation kernel behind Corollary 13 (`cor:sep`): over any characteristic-zero
field `K`, given `s ≥ 2`, `Δ ≥ 1`, `0 < ε ≤ 1`, and `k : ℕ`, if `log₂ s / Δ` is sufficiently large,
then setting `d = ⌊(log₂ s / (81 * Δ)) ^ (2 * Δ)⌋` yields a multilinear polynomial `imm2Fin K d`
that has a general `(ΣΠ)^Δ Σ` formula of size at most `s`, while every semantically multilinear
formula computing `imm2Fin K d` of product-depth at most `⌊(2 - ε) * Δ⌋` has size strictly greater
than `s ^ k`. -/
theorem general_vs_multilinear_separation_eps {K : Type*} [Field K] [CharZero K]
    (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) :
    ∃ M : ℝ, 0 < M ∧
      ∀ {s Δ : ℕ}, 2 ≤ s → 1 ≤ Δ → M ≤ Real.logb 2 s / Δ →
        let d := Nat.floor ((Real.logb 2 s / (81 * (Δ : ℝ))) ^ (2 * Δ))
        (∃ Fgen : SPFormula K (4 * d),
          IsSigmaPiSigma Δ Fgen ∧
          Fgen.polynomial = imm2Fin K d ∧
          (Fgen.nodeCount : ℝ) ≤ (s : ℝ)) ∧
        (∀ Fml : SPFormula K (4 * d),
          IsSemMultilinearFormula Fml →
          (Fml.productDepth : ℝ) ≤ (2 - ε) * (Δ : ℝ) →
          Fml.polynomial = imm2Fin K d →
          (s : ℝ) ^ k < (Fml.nodeCount : ℝ)) := by
  let B : ℝ := max 2 (3840000000 * 162 * ((k : ℝ) + 1))
  let M : ℝ := max 486 (162 * B ^ ((2 - ε) / ε))
  have hB_ge2 : 2 ≤ B := le_max_left _ _
  have hM_pos : 0 < M := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 486) (le_max_left _ _)
  refine ⟨M, hM_pos, fun {s Δ} hs2 hΔ1 hratio => ?_⟩
  intro d
  set f : ℝ := Real.logb 2 s / Δ
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  have hs_pos : (0 : ℝ) < s := by positivity
  have hf_ge486 : 486 ≤ f := (le_max_left _ _).trans hratio
  have hf_geB : 162 * B ^ ((2 - ε) / ε) ≤ f := (le_max_right _ _).trans hratio
  have hf81_ge6 : (6 : ℝ) ≤ f / 81 := by linarith
  have hf162_ge3 : (3 : ℝ) ≤ f / 162 := by linarith
  have hpow_ge : (f / 81) ^ (2 * Δ) ≥ 36 := by
    have h2 : (6 : ℝ) ^ 2 ≤ (6 : ℝ) ^ (2 * Δ) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (6 : ℝ) ^ (2 * Δ) ≤ (f / 81) ^ (2 * Δ) :=
      pow_le_pow_left₀ (by norm_num) hf81_ge6 (2 * Δ)
    linarith [show (6 : ℝ) ^ 2 = 36 by norm_num]
  have hd_ge_half : (f / 81) ^ (2 * Δ) / 2 ≤ (d : ℝ) := by
    have h1 : (f / 81) ^ (2 * Δ) < (d : ℝ) + 1 := by
      have : (Real.logb 2 s / (81 * (Δ : ℝ))) = f / 81 := by dsimp only [f]; ring
      rw [← this]
      exact Nat.lt_floor_add_one _
    linarith
  have hd_ge_f162 : (f / 162) ^ (2 * Δ) ≤ (d : ℝ) := by
    have hdiv : (f / 162) ^ (2 * Δ) = (f / 81) ^ (2 * Δ) / (2 : ℝ) ^ (2 * Δ) := by
      rw [← div_pow]; congr 1; ring
    have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (2 * Δ) := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
        _ ≤ (2 : ℝ) ^ (2 * Δ) := pow_le_pow_right₀ one_le_two (by omega)
    rw [hdiv]
    exact (div_le_div_of_nonneg_left (by positivity) two_pos h2pow).trans hd_ge_half
  have hd_le_f81 : (d : ℝ) ≤ (f / 81) ^ (2 * Δ) := by
    have : (Real.logb 2 s / (81 * (Δ : ℝ))) = f / 81 := by dsimp only [f]; ring
    rw [← this]
    exact Nat.floor_le (by rw [this]; positivity)
  have hd2 : 2 ≤ d := by
    have : (2 : ℝ) ≤ (d : ℝ) := by linarith
    exact_mod_cast this
  have hd_pos : (0 : ℝ) < d := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h2Δ_le_logd : 2 * (Δ : ℝ) ≤ Real.logb 2 d := by
    rw [Real.le_logb_iff_rpow_le one_lt_two hd_pos]
    calc (2 : ℝ) ^ (2 * (Δ : ℝ))
        = (2 : ℝ) ^ (2 * Δ : ℕ) := by rw [← Real.rpow_natCast]; push_cast; rfl
      _ ≤ (3 : ℝ) ^ (2 * Δ) := pow_le_pow_left₀ (by norm_num) (by norm_num) (2 * Δ)
      _ ≤ (f / 162) ^ (2 * Δ) := pow_le_pow_left₀ (by norm_num) hf162_ge3 (2 * Δ)
      _ ≤ (d : ℝ) := hd_ge_f162
  have hΔlog : (Δ : ℝ) ≤ Real.logb 2 d := by linarith
  constructor
  · -- Part 1: General `(ΣΠ)^Δ Σ` upper bound via Lemma 7 (`exists_general_formula_imm2`).
    obtain ⟨Fgen, hFgen_sig, hFgen_poly, hFgen_nc⟩ :=
      exists_general_formula_imm2 (K := K) hd2 hΔ1 hΔlog
    refine ⟨Fgen, hFgen_sig, hFgen_poly, hFgen_nc.trans ?_⟩
    have hd_rpow : (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) ≤ f / 81 := by
      have h1 : ((f / 81) ^ (2 * Δ)) ^ ((1 : ℝ) / (2 * Δ)) = f / 81 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hexp : ((2 * Δ : ℕ) : ℝ) * ((1 : ℝ) / (2 * Δ)) = 1 := by
          push_cast; field_simp [hΔ_pos.ne']
        rw [hexp, Real.rpow_one]
      calc (d : ℝ) ^ ((1 : ℝ) / (2 * Δ))
          ≤ ((f / 81) ^ (2 * Δ)) ^ ((1 : ℝ) / (2 * Δ)) :=
            Real.rpow_le_rpow hd_pos.le hd_le_f81 (by positivity)
        _ = f / 81 := h1
    have hexp_le : 81 * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) ≤ Real.logb 2 s := by
      have h1 : 81 * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)) ≤ 81 * (Δ : ℝ) * (f / 81) :=
        mul_le_mul_of_nonneg_left hd_rpow (by positivity)
      have h2 : 81 * (Δ : ℝ) * (f / 81) = Real.logb 2 s := by
        dsimp only [f]; field_simp [hΔ_pos.ne']
      linarith
    have hs_eq : (2 : ℝ) ^ Real.logb 2 s = (s : ℝ) := Real.rpow_logb two_pos one_lt_two.ne' hs_pos
    calc (2 : ℝ) ^ (81 * (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / (2 * Δ)))
        ≤ (2 : ℝ) ^ Real.logb 2 s := Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
      _ = (s : ℝ) := hs_eq
  · -- Part 2: Multilinear lower bound via Corollary 11.
    intro Fml hFml hFpd hFpoly
    have hpd_pos : 1 ≤ Fml.productDepth := by
      by_contra h0
      have hpd0 : Fml.productDepth = 0 := by omega
      have hdeg1 := totalDegree_le_one_of_productDepth_zero Fml hpd0
      have hdeg2 := hd2.trans (le_totalDegree_imm2Fin (K := K) d)
      rw [hFpoly] at hdeg1
      omega
    have hΔ'_le_logd : (Fml.productDepth : ℝ) ≤ Real.logb 2 d := by nlinarith
    have hlbd := multilinear_formula_lower_bound_explicit (by omega : 1 ≤ d) hpd_pos hΔ'_le_logd
      Fml hFml le_rfl hFpoly
    have hΔ'_pos : (0 : ℝ) < Fml.productDepth := by positivity
    -- Show `Δ' * d ^ (1 / Δ') ≥ Δ * (f / 162) ^ (2 / (2 - ε))` (using `g(u) = u * d^(1/u)`
    -- decreasing on `[1, log₂ d]`, or directly via `Δ' * d^(1/Δ') ≥ ((2-ε)Δ) * d^(1/((2-ε)Δ))`?
    -- Better: split `Δ' ≤ Δ` vs `Δ < Δ' ≤ (2 - ε) * Δ`!).
    have h2me_pos : 0 < 2 - ε := by linarith
    have hexp_ge_B : B ≤ (f / 162) ^ (ε / (2 - ε)) := by
      have h1 : B ^ ((2 - ε) / ε) ≤ f / 162 := by linarith
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show 0 ≤ ε / (2 - ε) by positivity)
      rw [← Real.rpow_mul (by positivity)] at h2
      have hcancel : (2 - ε) / ε * (ε / (2 - ε)) = 1 := by
        field_simp [hε0.ne', h2me_pos.ne']
      rw [hcancel, Real.rpow_one] at h2
      exact h2
    have hd_rpow_lb : ∀ u : ℝ, 0 < u → u ≤ (2 - ε) * (Δ : ℝ) →
        (f / 162) ^ ((2 : ℝ) / (2 - ε)) ≤ (d : ℝ) ^ ((1 : ℝ) / u) := by
      intro u hu_pos hu_le
      have h1 : (2 : ℝ) / (2 - ε) ≤ (2 * (Δ : ℝ)) / u := by
        rw [div_le_div_iff₀ h2me_pos hu_pos]
        nlinarith
      calc (f / 162) ^ ((2 : ℝ) / (2 - ε))
          ≤ (f / 162) ^ ((2 * (Δ : ℝ)) / u) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) h1
        _ = ((f / 162) ^ (2 * Δ : ℕ)) ^ ((1 : ℝ) / u) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
            congr 1; push_cast; ring
        _ ≤ (d : ℝ) ^ ((1 : ℝ) / u) := Real.rpow_le_rpow (by positivity) hd_ge_f162 (by positivity)
    have hsplit : (f / 162) ^ ((2 : ℝ) / (2 - ε)) =
        (f / 162) * (f / 162) ^ (ε / (2 - ε)) := by
      have hexp : (2 : ℝ) / (2 - ε) = 1 + ε / (2 - ε) := by field_simp [h2me_pos.ne']; ring
      rw [hexp, Real.rpow_add (by positivity), Real.rpow_one]
    have hmul_of : ∀ y : ℝ, (f / 162) ^ ((2 : ℝ) / (2 - ε)) ≤ y → (f / 162) * B ≤ y := fun y hy =>
      calc (f / 162) * B ≤ (f / 162) * (f / 162) ^ (ε / (2 - ε)) :=
            mul_le_mul_of_nonneg_left hexp_ge_B (by positivity)
        _ = (f / 162) ^ ((2 : ℝ) / (2 - ε)) := hsplit.symm
        _ ≤ y := hy
    have hprod_lb : (Δ : ℝ) * (f / 162) * B ≤
        (Fml.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) := by
      by_cases hcmp : (Fml.productDepth : ℝ) ≤ (Δ : ℝ)
      · have hstep_anti : (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ) ≤
            (Fml.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) := by
          have hlogd_ge_Δ : (Δ : ℝ) ≤ Real.log d := by
            have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by have := Real.log_two_gt_d9; linarith
            have h1 := (le_div_iff₀ hlog2_pos).mp h2Δ_le_logd
            nlinarith
          have harg : (Δ : ℝ) / (Fml.productDepth : ℝ) - 1 ≤
              Real.log d * (1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ)) := by
            have hnonneg : 0 ≤ 1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ) := by
              rw [sub_nonneg, one_div_le_one_div hΔ_pos hΔ'_pos]; exact hcmp
            calc (Δ : ℝ) / (Fml.productDepth : ℝ) - 1
                = (Δ : ℝ) * (1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ)) := by
                  field_simp [hΔ_pos.ne', hΔ'_pos.ne']
              _ ≤ Real.log d * (1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ)) :=
                  mul_le_mul_of_nonneg_right hlogd_ge_Δ hnonneg
          have hexp_ratio : (Δ : ℝ) / (Fml.productDepth : ℝ) ≤
              Real.exp (Real.log d * (1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ))) :=
            (by linarith : (Δ : ℝ) / (Fml.productDepth : ℝ) ≤
              Real.log d * (1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ)) + 1).trans
              (Real.add_one_le_exp _)
          have hratio_eq : Real.exp (Real.log d * (1 / (Fml.productDepth : ℝ) - 1 / (Δ : ℝ))) =
              (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) / (d : ℝ) ^ ((1 : ℝ) / Δ) := by
            rw [Real.rpow_def_of_pos hd_pos, Real.rpow_def_of_pos hd_pos, ← Real.exp_sub]
            congr 1; ring
          rw [hratio_eq, div_le_div_iff₀ hΔ'_pos (by positivity)] at hexp_ratio
          linarith
        have hmul := hmul_of _ (hd_rpow_lb Δ hΔ_pos (by nlinarith))
        calc (Δ : ℝ) * (f / 162) * B = (Δ : ℝ) * ((f / 162) * B) := by ring
          _ ≤ (Δ : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Δ) := mul_le_mul_of_nonneg_left hmul hΔ_pos.le
          _ ≤ (Fml.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) := hstep_anti
      · push Not at hcmp
        have hmul := hmul_of _ (hd_rpow_lb Fml.productDepth hΔ'_pos hFpd)
        calc (Δ : ℝ) * (f / 162) * B = (Δ : ℝ) * ((f / 162) * B) := by ring
          _ ≤ (Fml.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) :=
              mul_le_mul hcmp.le hmul (by positivity) hΔ'_pos.le
    have hlogs_pos : 0 < Real.logb 2 s :=
      Real.logb_pos one_lt_two (by exact_mod_cast (by omega : 1 < s))
    have hΔf : (Δ : ℝ) * f = Real.logb 2 s := by dsimp only [f]; field_simp [hΔ_pos.ne']
    have hB_ge : 3840000000 * 162 * ((k : ℝ) + 1) ≤ B := le_max_right _ _
    have hexp_gt : (k : ℝ) * Real.logb 2 s <
        (Fml.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) / 3840000000 := by
      have h1 : ((k : ℝ) + 1) * Real.logb 2 s ≤ (Δ : ℝ) * (f / 162) * B / 3840000000 := by
        have h2 : (Δ : ℝ) * (f / 162) * B / 3840000000 =
            (B / (3840000000 * 162)) * Real.logb 2 s := by
          rw [← hΔf]; ring
        rw [h2]
        have h3 : (k : ℝ) + 1 ≤ B / (3840000000 * 162) := by
          rw [le_div_iff₀ (by norm_num)]; linarith
        exact mul_le_mul_of_nonneg_right h3 hlogs_pos.le
      linarith
    have hsk : (s : ℝ) ^ k = (2 : ℝ) ^ ((k : ℝ) * Real.logb 2 s) := by
      rw [← Real.rpow_natCast (s : ℝ) k, Real.rpow_def_of_pos hs_pos,
        Real.rpow_def_of_pos two_pos, Real.logb]
      congr 1
      field_simp [hlog2_pos.ne']
    have hstrict : (s : ℝ) ^ k <
        (2 : ℝ) ^ ((Fml.productDepth : ℝ) * (d : ℝ) ^ ((1 : ℝ) / Fml.productDepth) /
          3840000000) := by
      rw [hsk]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two hexp_gt
    exact hstrict.trans_le hlbd

/-- **Corollary 13 (`cor:sep`, Separation of multilinear and general formulas over characteristic
zero)**: over any field `K` of characteristic zero, for any depth function `Δ : ℕ → ℕ` with
`1 ≤ Δ s` and `Δ(s) = o(log₂ s)`, there is an explicit family `d(s)` such that for every
sufficiently large `s`, `imm2Fin K (d s)` has a `(ΣΠ)^(Δ s) Σ` formula of size at most `s`, while
for every polynomial degree `k : ℕ` and all sufficiently large `s`, every semantically multilinear
`(ΣΠ)^(Δ s) Σ` formula (or formula of product-depth at most `Δ s`) computing `imm2Fin K (d s)` has
size strictly greater than `s ^ k`. -/
theorem general_vs_multilinear_separation {K : Type*} [Field K] [CharZero K]
    (Δ : ℕ → ℕ) (hΔ1 : ∀ s, 2 ≤ s → 1 ≤ Δ s)
    (hΔo : ∀ M : ℝ, 0 < M → ∃ s₀ : ℕ, ∀ s ≥ s₀, M ≤ Real.logb 2 s / Δ s) :
    let d : ℕ → ℕ := fun s => Nat.floor ((Real.logb 2 s / (81 * (Δ s : ℝ))) ^ (2 * Δ s))
    (∃ s₀ : ℕ, ∀ s ≥ s₀,
      ∃ Fgen : SPFormula K (4 * d s),
        IsSigmaPiSigma (Δ s) Fgen ∧
        Fgen.polynomial = imm2Fin K (d s) ∧
        (Fgen.nodeCount : ℝ) ≤ (s : ℝ)) ∧
    (∀ k : ℕ, ∃ s₀ : ℕ, ∀ s ≥ s₀,
      ∀ Fml : SPFormula K (4 * d s),
        IsSemMultilinearFormula Fml →
        Fml.productDepth ≤ Δ s →
        Fml.polynomial = imm2Fin K (d s) →
        (s : ℝ) ^ k < (Fml.nodeCount : ℝ)) := by
  intro d
  constructor
  · obtain ⟨M, hMpos, hsep⟩ := general_vs_multilinear_separation_eps (K := K) 1 zero_lt_one le_rfl 0
    obtain ⟨s₀, hs₀⟩ := hΔo M hMpos
    refine ⟨max 2 s₀, fun s hs => ?_⟩
    have hs2 : 2 ≤ s := (le_max_left 2 s₀).trans hs
    exact (hsep hs2 (hΔ1 s hs2) (hs₀ s ((le_max_right 2 s₀).trans hs))).1
  · intro k
    obtain ⟨M, hMpos, hsep⟩ := general_vs_multilinear_separation_eps (K := K) 1 zero_lt_one le_rfl k
    obtain ⟨s₀, hs₀⟩ := hΔo M hMpos
    refine ⟨max 2 s₀, fun s hs Fml hFml hFpd hFpoly => ?_⟩
    have hs2 : 2 ≤ s := (le_max_left 2 s₀).trans hs
    have hpdR : (Fml.productDepth : ℝ) ≤ (2 - 1) * (Δ s : ℝ) := by
      have : (Fml.productDepth : ℝ) ≤ (Δ s : ℝ) := by exact_mod_cast hFpd
      linarith
    exact (hsep hs2 (hΔ1 s hs2) (hs₀ s ((le_max_right 2 s₀).trans hs))).2 Fml hFml hpdR hFpoly

end Corollary13

/-! ### Non-Degenerate Joint Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Concrete non-degenerate joint non-vacuity witness for **Theorem 9**, **Theorem 1**, and
**Corollary 11** over any field `K` (e.g. `ℚ` or `ZMod 2`): at `d = 2, Δ = 1`, there exists a
syntactically (hence semantically) multilinear `(ΣΠ)^1 Σ` formula computing `imm2Fin K 2` (`8`
variables, non-constant degree-`2` polynomial), which simultaneously satisfies the size lower bound
of Theorem 9 and the upper bound of Lemma 6. -/
theorem nonvacuous_multilinear_formula_witness {K : Type*} [Field K] :
    ∃ F : SPFormula K (4 * 2),
      IsSyntacticMultilinear F ∧
      IsSemMultilinearFormula F ∧
      IsSigmaPiSigma 1 F ∧
      F.productDepth ≤ 1 ∧
      F.polynomial = imm2Fin K 2 ∧
      (2 : ℝ) ^ ((1 : ℝ) * (2 : ℝ) ^ ((1 : ℝ) / 1) / 16000000) ≤ (F.nodeCount : ℝ) := by
  have hlog : ((1 : ℕ) : ℝ) ≤ Real.logb 2 (2 : ℕ) := by simp
  obtain ⟨F₀, hF₀sp, hF₀syn, hF₀poly, -⟩ :=
    exists_multilinear_formula_imm2 (K := K) (d := 2) (Δ := 1) le_rfl le_rfl hlog
  obtain ⟨F, hFsyn, hFsig, hFpoly, -⟩ :=
    exists_syntactic_sigmaPiSigma_of_multilinear_formula (K := K) (Δ := 1) (s := F₀.nodeCount)
      le_rfl F₀ hF₀syn.isSemMultilinear (isSigmaPi_productDepth_le 1 F₀ hF₀sp) le_rfl
  refine ⟨F, hFsyn, hFsyn.isSemMultilinear, hFsig, isSigmaPiSigma_productDepth_le 1 F hFsig,
    hFpoly.trans hF₀poly, ?_⟩
  simpa using main_lower_bound_explicit (K := K) (d := 2) (Δ := 1) (by omega) le_rfl hlog F
    hFsyn hFsig (hFpoly.trans hF₀poly)

/-- Concrete non-degenerate joint non-vacuity witness for **Corollary 10** over any field `K` at
`d = 4, Δ = 2`: there exists a syntactically (hence semantically) multilinear circuit of
product-depth at most `2` computing `imm2Fin K 4` (`16` variables) satisfying the circuit lower
bound of Corollary 10. -/
theorem nonvacuous_multilinear_circuit_witness {K : Type*} [Field K] :
    ∃ ckt : SPCircuit K (4 * 4),
      IsSyntacticMultilinearCircuit ckt ∧
      IsSemMultilinearCircuit ckt ∧
      ckt.productDepth ≤ 2 ∧
      ckt.polynomial = imm2Fin K 4 ∧
      (2 : ℝ) ^ ((4 : ℝ) ^ ((1 : ℝ) / 2) / 96000000) ≤ (circuitTotalSize ckt : ℝ) := by
  have hlog : ((2 : ℕ) : ℝ) ≤ Real.logb 2 (4 : ℕ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num)]
    norm_num
  obtain ⟨ckt, hsyn, hsem, hpd, hpoly, -⟩ :=
    exists_multilinear_circuit_imm2 (K := K) (d := 4) (Δ := 2) (by omega) (by omega) hlog
  refine ⟨ckt, hsyn, hsem, hpd, hpoly, ?_⟩
  simpa using multilinear_circuit_lower_bound_explicit (K := K) (d := 4) (Δ := 2)
    (by omega) (by omega) hlog ckt hsem hpd hpoly

/-- Concrete non-degenerate joint non-vacuity witness for **Lemma 7** over `ℚ` at `d = 4, Δ = 2`:
there exists a `(ΣΠ)^2 Σ` formula computing `imm2Fin ℚ 4` (`16` variables) with size at most
`2 ^ (81 * 2 * 4 ^ (1 / 4))`. -/
theorem nonvacuous_general_formula_witness :
    ∃ F : SPFormula ℚ (4 * 4),
      IsSigmaPiSigma 2 F ∧
      F.polynomial = imm2Fin ℚ 4 ∧
      (F.nodeCount : ℝ) ≤ (2 : ℝ) ^ (81 * (2 : ℝ) * (4 : ℝ) ^ ((1 : ℝ) / (2 * 2))) := by
  have hlog : ((2 : ℕ) : ℝ) ≤ Real.logb 2 (4 : ℕ) := by
    rw [Real.le_logb_iff_rpow_le one_lt_two (by norm_num)]
    norm_num
  simpa using exists_general_formula_imm2 (K := ℚ) (d := 4) (Δ := 2) (by omega) (by omega) hlog

end NonVacuityWitnesses

end Papers.arxiv_1710_05481
