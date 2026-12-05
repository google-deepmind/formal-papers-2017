module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabian Pedregosa, Rémi Leblond, Simon
   Lacoste-Julien, "Breaking the Nonsmooth Barrier: A Scalable Parallel Method for Composite
   Optimization", arXiv:1707.06468v3, https://arxiv.org/abs/1707.06468v3. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1707_06468.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.UniformOn

import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Topology.Semicontinuity.Basic
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Data.EReal.Operations
import TauCeti.MeasureTheory.Integral.Pi
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Sparse Proximal SAGA and Appendix B Convergence Analysis

Formalization of §2 (`(SPS)`) and Appendix B of *Breaking the Nonsmooth Barrier: A Scalable
Parallel Method for Composite Optimization* (`arXiv:1707.06468v3`):
* Supports & weights: `gradSupport`, `extSupport`, `blockCount`, `blockWeight`,
  `blockCount_pos_of_strongConvex`.
* Reweighted regularizers & diagonal maps (§2): `reweightedBlockFun`,
  `fullReweightedReg`, `reweightedReg`, `fullReweightedMap`, `reweightedBlockMap`.
* Estimator, mapping, recursion & Lyapunov: `sparseGradEst`, `sparseGradMapping`, `spsStep`,
  `spsRun`, `spsMeasure`, `spsLyapunov`.
* Appendix B: Lemma 5 (`lemma_unbiasedness_map`, `lemma_unbiasedness_reg`),
  Lemma 6 (`lemma_fixed_point`), Lemma 7 (`lemma_gradient_mapping_1`), Lemma 8 / Eq. (29)
  (`lemma_variance`, repaired with `∀ i, blockProj (extSupport P g i) (α i) = α i`),
  Lemma 9 / Eq. (35) (`lemma_lyapunov_inequality`, repaired with `0 ≤ c`, memory sparsity,
  `g i xStar`), and Theorem 1 (`rates_sparse_saga`).
-/

public section
noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_1707_06468

private lemma finiteSumObj_hasFDerivAt {n p : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hderiv : ∀ i z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z) (z : EuclideanSpace ℝ (Fin p)) :
    HasFDerivAt (TauCeti.finiteSumObj f) (innerSL ℝ (TauCeti.finiteSumGrad g z)) z := by
  have hsum := HasFDerivAt.fun_sum fun i (_ : i ∈ Finset.univ) ↦ hderiv i z
  refine ((hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_).congr_of_eventuallyEq
    (Eventually.of_forall fun u ↦ by simp [TauCeti.finiteSumObj_def])
  ext w; simp [TauCeti.finiteSumGrad_def]

/-! ### Supports, block counts, and reweighting coefficients -/

section SupportsAndWeights

/-- Coordinate support `S_i = {b : Fin p | ∃ x, g i x b ≠ 0}` of the partial gradient `g i`. -/
def gradSupport {n p : ℕ} (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (i : Fin n) : Finset (Fin p) :=
  @Finset.filter (Fin p) (fun b ↦ ∃ x, g i x b ≠ 0) (fun _ ↦ Classical.propDecidable _)
    Finset.univ
/-- Defining formula for `gradSupport`. -/
theorem gradSupport_def {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    gradSupport g i = @Finset.filter (Fin p) (fun b ↦ ∃ x, g i x b ≠ 0)
      (fun _ ↦ Classical.propDecidable _) Finset.univ := (rfl)
/-- Membership characterization for `gradSupport`. -/
@[simp] theorem mem_gradSupport_iff {n p : ℕ}
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) (i : Fin n) (b : Fin p) :
    b ∈ gradSupport g i ↔ ∃ x : EuclideanSpace ℝ (Fin p), g i x b ≠ 0 := by simp [gradSupport]

section Partitioned
variable {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- Extended block support `T_i` of `g i` with respect to partition `P`. -/
def extSupport (i : Fin n) : Finset (Finset (Fin p)) :=
  @Finset.filter (Finset (Fin p)) (fun B ↦ ∃ b ∈ B, ∃ x, g i x b ≠ 0)
    (fun _ ↦ Classical.propDecidable _) P.parts
/-- Defining formula for `extSupport`. -/
theorem extSupport_def (i : Fin n) : extSupport P g i = @Finset.filter (Finset (Fin p))
    (fun B ↦ ∃ b ∈ B, ∃ x, g i x b ≠ 0) (fun _ ↦ Classical.propDecidable _) P.parts := (rfl)
/-- Membership characterization for `extSupport`. -/
@[simp] theorem mem_extSupport_iff (i : Fin n) (B : Finset (Fin p)) :
    B ∈ extSupport P g i ↔ B ∈ P.parts ∧ ∃ b ∈ B, ∃ x, g i x b ≠ 0 := by simp [extSupport]
/-- Equivalence between `B ∈ extSupport P g i` and `B` meeting `gradSupport g i`. -/
theorem mem_extSupport_iff_gradSupport (i : Fin n) (B : Finset (Fin p)) :
    B ∈ extSupport P g i ↔ B ∈ P.parts ∧ ∃ b ∈ B, b ∈ gradSupport g i := by
  simp [mem_extSupport_iff, mem_gradSupport_iff]
/-- Every extended support `extSupport P g i` is a subset of `P.parts`. -/
theorem extSupport_subset (i : Fin n) : extSupport P g i ⊆ P.parts :=
  fun _ hB ↦ ((mem_extSupport_iff P g i _).1 hB).1
/-- Partial gradients are invariant under projection onto `extSupport P g i`. -/
@[simp] theorem blockProj_extSupport_grad (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    blockProj (extSupport P g i) (g i x) = g i x := by
  ext b; rw [blockProj_apply]
  by_cases h0 : g i x b = 0
  · simp [h0]
  · obtain ⟨B, hB, hb⟩ := P.exists_mem (Finset.mem_univ b)
    exact ite_eq_left_iff.2 fun hnot ↦
      absurd ⟨B, (mem_extSupport_iff P g i B).2 ⟨hB, b, hb, x, h0⟩, hb⟩ hnot
/-- Differences of partial gradients at index `i` are supported on `extSupport P g i`. -/
theorem blockProj_extSupport_grad_sub (i : Fin n) (x y : EuclideanSpace ℝ (Fin p)) :
    blockProj (extSupport P g i) (g i x - g i y) = g i x - g i y := by simp

end Partitioned

/-- Partial gradient coordinates on blocks `B ∈ P.parts \ extSupport P g i` vanish identically. -/
theorem apply_grad_eq_zero_of_not_mem_extSupport {n p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i : Fin n}
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBT : B ∉ extSupport P g i)
    {b : Fin p} (hb : b ∈ B) (x : EuclideanSpace ℝ (Fin p)) : g i x b = 0 :=
  by_contradiction fun hne ↦ hBT ((mem_extSupport_iff P g i B).2 ⟨hB, b, hb, x, hne⟩)
/-- Block restriction of `g i x` onto any block `B ∈ P.parts \ extSupport P g i` is zero. -/
theorem blockRestrict_grad_of_not_mem_extSupport {n p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {i : Fin n}
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBT : B ∉ extSupport P g i)
    (x : EuclideanSpace ℝ (Fin p)) : blockRestrict B (g i x) = 0 := by
  ext ⟨b, hb⟩; simp [apply_grad_eq_zero_of_not_mem_extSupport hB hBT hb x]
/-- Characterization of `blockProj S x = x` in terms of coordinate supports. -/
theorem blockProj_eq_self_iff {p : ℕ} {S : Finset (Finset (Fin p))}
    {x : EuclideanSpace ℝ (Fin p)} :
    blockProj S x = x ↔ ∀ b : Fin p, x b ≠ 0 → ∃ B ∈ S, b ∈ B := by
  refine ⟨fun hx b hb ↦ ?_, fun hx ↦ by
    ext b; rw [blockProj_apply]; by_cases h0 : x b = 0 <;> simp [h0, hx]⟩
  have hc := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z b) hx; rw [blockProj_apply] at hc
  exact by_contradiction fun hnot ↦
    hb (by rw [ite_eq_right_iff.2 fun h ↦ absurd h hnot] at hc; exact hc.symm)
/-- If `blockProj S x = x` with `S ⊆ P.parts`, `blockRestrict B x = 0` for `B ∈ P.parts \ S`. -/
theorem blockRestrict_eq_zero_of_blockProj_eq_self {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) {x : EuclideanSpace ℝ (Fin p)} (hx : blockProj S x = x)
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBS : B ∉ S) : blockRestrict B x = 0 := by
  ext ⟨b, hb⟩; simp only [blockRestrict_apply, PiLp.zero_apply]; by_contra hne
  obtain ⟨C, hCS, hbC⟩ := blockProj_eq_self_iff.1 hx b hne
  exact hBS (P.eq_of_mem_parts hB (hS hCS) hb hbC ▸ hCS)
/-- If `blockProj S x = x` with `S ⊆ P.parts`, then `innerRes S x y = ⟪x, y⟫_ℝ`. -/
theorem innerRes_of_blockProj_eq_self_left {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) {x : EuclideanSpace ℝ (Fin p)} (hx : blockProj S x = x)
    (y : EuclideanSpace ℝ (Fin p)) : innerRes S x y = ⟪x, y⟫_ℝ := by
  rw [innerRes_eq_inner_blockProj_left hS x y, hx]
/-- If `blockProj S x = x` with `S ⊆ P.parts`, then `normResSq S x = ‖x‖ ^ 2`. -/
theorem normResSq_of_blockProj_eq_self {p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {S : Finset (Finset (Fin p))}
    (hS : S ⊆ P.parts) {x : EuclideanSpace ℝ (Fin p)} (hx : blockProj S x = x) :
    normResSq S x = ‖x‖ ^ 2 := by rw [normResSq_eq_norm_blockProj_sq hS x, hx]

section CountsAndWeights
variable {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- Block appearance count `n_B = ∑ i, 1{B ∈ T_i}` of block `B` across extended supports. -/
def blockCount (B : Finset (Fin p)) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ B ∈ extSupport P g i).card
/-- Defining formula for `blockCount`. -/
theorem blockCount_def (B : Finset (Fin p)) :
    blockCount P g B = (Finset.univ.filter fun i : Fin n ↦ B ∈ extSupport P g i).card := (rfl)
/-- Positivity of `blockCount P g B` is equivalent to `B ∈ extSupport P g i` for some `i`. -/
theorem blockCount_pos_iff (B : Finset (Fin p)) :
    0 < blockCount P g B ↔ ∃ i : Fin n, B ∈ extSupport P g i := by
  simp [blockCount, Finset.card_pos, Finset.Nonempty]
/-- Real-valued sum representation `(blockCount P g B : ℝ) = ∑ i, if B ∈ T_i then 1 else 0`. -/
theorem blockCount_eq_sum (B : Finset (Fin p)) :
    (blockCount P g B : ℝ) = ∑ i : Fin n, if B ∈ extSupport P g i then (1 : ℝ) else 0 := by
  rw [blockCount_def, Finset.card_filter, Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
/-- Upper bound `blockCount P g B ≤ n`. -/
theorem blockCount_le (B : Finset (Fin p)) : blockCount P g B ≤ n :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Reweighting factor `d_B = n / n_B` for block `B`. -/
def blockWeight (B : Finset (Fin p)) : ℝ := (n : ℝ) / (blockCount P g B : ℝ)
/-- Defining formula for `blockWeight`. -/
theorem blockWeight_def (B : Finset (Fin p)) :
    blockWeight P g B = (n : ℝ) / (blockCount P g B : ℝ) := (rfl)
/-- Nonnegativity of `blockWeight P g B`. -/
theorem blockWeight_nonneg (B : Finset (Fin p)) : 0 ≤ blockWeight P g B := by
  rw [blockWeight_def]; positivity

end CountsAndWeights

/-- Positivity of `blockWeight P g B` when `0 < n` and `0 < blockCount P g B`. -/
theorem blockWeight_pos {n p : ℕ} (hn : 0 < n) {P : Finpartition (Finset.univ : Finset (Fin p))}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} {B : Finset (Fin p)}
    (hcnt : 0 < blockCount P g B) : 0 < blockWeight P g B := by
  rw [blockWeight_def]; exact div_pos (Nat.cast_pos.2 hn) (Nat.cast_pos.2 hcnt)
/-- Positivity of `blockWeight P g B` from `B ∈ extSupport P g i` alone. -/
theorem blockWeight_pos_of_mem_extSupport {n p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {i : Fin n} {B : Finset (Fin p)} (hB : B ∈ extSupport P g i) : 0 < blockWeight P g B :=
  have hcnt : 0 < blockCount P g B := (blockCount_pos_iff P g B).2 ⟨i, hB⟩
  blockWeight_pos (lt_of_lt_of_le hcnt (blockCount_le P g B)) hcnt
/-- Lower bound `1 ≤ blockWeight P g B` when `0 < blockCount P g B`. -/
theorem one_le_blockWeight {n p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {B : Finset (Fin p)} (hcnt : 0 < blockCount P g B) : 1 ≤ blockWeight P g B := by
  rw [blockWeight_def, one_le_div (Nat.cast_pos.2 hcnt)]; exact_mod_cast blockCount_le P g B
/-- Averaging identity `n⁻¹ * ∑ i, 1{B ∈ T_i} * d_B = 1` when `0 < n`, `0 < blockCount`. -/
theorem sum_blockWeight_ite_eq {n p : ℕ} (hn : 0 < n)
    {P : Finpartition (Finset.univ : Finset (Fin p))}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    {B : Finset (Fin p)} (hcnt : 0 < blockCount P g B) :
    (n : ℝ)⁻¹ * ∑ i : Fin n, (if B ∈ extSupport P g i then blockWeight P g B else 0) = 1 := by
  have hite : ∑ i : Fin n, (if B ∈ extSupport P g i then blockWeight P g B else 0) =
      (blockCount P g B : ℝ) * blockWeight P g B := by
    rw [blockCount_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring
  rw [hite, blockWeight_def]; field_simp [(Nat.cast_pos.2 hn).ne', (Nat.cast_pos.2 hcnt).ne']

/-- If `TauCeti.finiteSumObj f` is `μ`-strongly convex (`0 < μ`), `0 < blockCount P g B`. -/
theorem blockCount_pos_of_strongConvex {n p : ℕ}
    {P : Finpartition (Finset.univ : Finset (Fin p))} {μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)} (hμ : 0 < μ)
    (hderiv : ∀ i z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z)
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {B : Finset (Fin p)} (hB : B ∈ P.parts) : 0 < blockCount P g B := by
  classical
  by_contra hnot
  have hnot_mem : ∀ i : Fin n, B ∉ extSupport P g i := fun i hi ↦
    Nat.not_lt_zero _ ((Nat.eq_zero_of_not_pos hnot) ▸ (blockCount_pos_iff P g B).2 ⟨i, hi⟩)
  obtain ⟨b₀, hb₀⟩ := Finset.nonempty_iff_ne_empty.2 (P.ne_bot hB)
  let v : EuclideanSpace ℝ B := WithLp.toLp 2 fun b : B ↦ if b.1 = b₀ then (1 : ℝ) else 0
  let y : EuclideanSpace ℝ (Fin p) := blockEmbed B v
  have hv_sq : ‖v‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Finset.sum_eq_single_of_mem ⟨b₀, hb₀⟩ (Finset.mem_univ _)
      fun b _ hb ↦ by simp [v, show b.1 ≠ b₀ from fun h ↦ hb (Subtype.ext h)]]; simp [v]
  have hy_sq : ‖y‖ ^ 2 = 1 := by rw [show y = blockEmbed B v from rfl, norm_blockEmbed, hv_sq]
  have hF := finiteSumObj_hasFDerivAt hderiv
  have hinner_zero (z : EuclideanSpace ℝ (Fin p)) : ⟪TauCeti.finiteSumGrad g z, y⟫_ℝ = 0 := by
    rw [TauCeti.finiteSumGrad_def, real_inner_smul_left, sum_inner,
      Finset.sum_eq_zero fun i _ ↦ ?_, mul_zero]
    rw [show y = blockEmbed B v from rfl, ← inner_blockRestrict_left,
      blockRestrict_grad_of_not_mem_extSupport hB (hnot_mem i) z, inner_zero_left]
  have h1 := hstrong.add_inner_add_half_le_of_hasFDerivAt (hF 0) y
  have h2 := hstrong.add_inner_add_half_le_of_hasFDerivAt (hF y) 0
  rw [sub_zero, hinner_zero 0, add_zero, hy_sq] at h1
  rw [zero_sub, inner_neg_right, hinner_zero y, neg_zero, add_zero, norm_neg, hy_sq] at h2
  linarith

end SupportsAndWeights

/-! ### Reweighted regularizers, proximal decomposition, and diagonal maps -/

section ReweightedOperators

section RegDefs
variable {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
  (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)

/-- Block-wise reweighted regularizer term `(d_B : EReal) * hBlock B v`. -/
def reweightedBlockFun (B : Finset (Fin p)) (v : EuclideanSpace ℝ B) : EReal :=
  (blockWeight P g B : EReal) * hBlock B v
/-- Defining formula for `reweightedBlockFun`. -/
theorem reweightedBlockFun_def : reweightedBlockFun P g hBlock =
    fun B v ↦ (blockWeight P g B : EReal) * hBlock B v := (rfl)
/-- Applied formula for `reweightedBlockFun`. -/
@[simp] theorem reweightedBlockFun_apply (B : Finset (Fin p)) (v : EuclideanSpace ℝ B) :
    reweightedBlockFun P g hBlock B v = (blockWeight P g B : EReal) * hBlock B v := (rfl)

/-- Full reweighted regularizer `φ(x) = ∑ B ∈ P.parts, d_B h_B(⟦x⟧_B)`. -/
def fullReweightedReg (x : EuclideanSpace ℝ (Fin p)) : EReal :=
  blockSepFun P (reweightedBlockFun P g hBlock) x
/-- Defining formula for `fullReweightedReg`. -/
theorem fullReweightedReg_def :
    fullReweightedReg P g hBlock = blockSepFun P (reweightedBlockFun P g hBlock) := (rfl)
/-- Applied formula for `fullReweightedReg`. -/
theorem fullReweightedReg_apply (x : EuclideanSpace ℝ (Fin p)) :
    fullReweightedReg P g hBlock x = blockSepFun P (reweightedBlockFun P g hBlock) x := (rfl)

/-- Sparse reweighted regularizer `φ_i(x) = ∑ B ∈ T_i, d_B h_B(⟦x⟧_B)`. -/
def reweightedReg (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : EReal := blockSepFun P
  (fun B v ↦ if B ∈ extSupport P g i then reweightedBlockFun P g hBlock B v else 0) x
/-- Defining formula for `reweightedReg`. -/
theorem reweightedReg_def (i : Fin n) : reweightedReg P g hBlock i = blockSepFun P
    (fun B v ↦ if B ∈ extSupport P g i then reweightedBlockFun P g hBlock B v else 0) := (rfl)
/-- Applied formula for `reweightedReg`. -/
theorem reweightedReg_apply (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    reweightedReg P g hBlock i x = blockSepFun P
      (fun B v ↦ if B ∈ extSupport P g i then reweightedBlockFun P g hBlock B v else 0) x := (rfl)
/-- Finite-sum formula for `reweightedReg` restricted to `extSupport P g i`. -/
theorem reweightedReg_eq_sum (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    reweightedReg P g hBlock i x =
      ∑ B ∈ extSupport P g i, reweightedBlockFun P g hBlock B (blockRestrict B x) := by
  rw [reweightedReg_apply, blockSepFun_def,
    ← Finset.sum_subset (extSupport_subset P g i) fun B _ hBT ↦ by simp [hBT]]
  exact Finset.sum_congr rfl fun B hBT ↦ by simp [hBT]

end RegDefs

private lemma isProper_coe_mul {H : Type*} {φ : H → EReal} (hprop : TauCeti.IsProper φ)
    {c : ℝ} (hc : 0 < c) : TauCeti.IsProper (fun z ↦ (c : EReal) * φ z) := by
  rw [TauCeti.isProper_iff]; refine ⟨fun z ↦ ?_, ?_⟩
  · rcases eq_or_ne (φ z) ⊤ with ht | ht
    · rw [ht, EReal.coe_mul_top_of_pos hc]; exact top_ne_bot
    · rw [← EReal.coe_toReal ht (hprop.ne_bot z), ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  · obtain ⟨x₀, hx₀⟩ := hprop.exists_ne_top; exact ⟨x₀, by
      rw [← EReal.coe_toReal hx₀ (hprop.ne_bot x₀), ← EReal.coe_mul]; exact EReal.coe_ne_top _⟩
private lemma lowerSemicontinuous_coe_mul {X : Type*} [TopologicalSpace X] {φ : X → EReal}
    (hlsc : LowerSemicontinuous φ) {c : ℝ} (hc : 0 < c) :
    LowerSemicontinuous (fun x ↦ (c : EReal) * φ x) := by
  rw [lowerSemicontinuous_iff_isOpen_preimage] at hlsc ⊢; intro y
  have heq : {x : X | y < (c : EReal) * φ x} = {x : X | ((c⁻¹ : ℝ) : EReal) * y < φ x} := by
    ext x; have hc' : (0 : EReal) < c := EReal.coe_pos.2 hc
    have hinv : (0 : EReal) < (c⁻¹ : ℝ) := EReal.coe_pos.2 (inv_pos.2 hc)
    change y < (c : EReal) * φ x ↔ ((c⁻¹ : ℝ) : EReal) * y < φ x
    generalize φ x = b; induction y with
    | bot => rw [EReal.mul_bot_of_pos hinv]; cases b <;>
        simp [EReal.mul_bot_of_pos hc', EReal.mul_top_of_pos hc', ← EReal.coe_mul]
    | top => simp [EReal.mul_top_of_pos hinv]
    | coe r => cases b with
      | bot => simp [EReal.mul_bot_of_pos hc', ← EReal.coe_mul]
      | top => simp [EReal.mul_top_of_pos hc', ← EReal.coe_mul]
      | coe s => rw [← EReal.coe_mul, ← EReal.coe_mul, EReal.coe_lt_coe_iff,
          EReal.coe_lt_coe_iff, inv_mul_lt_iff₀ hc, mul_comm]
  change IsOpen {x : X | y < (c : EReal) * φ x}; rw [heq]; exact hlsc (((c⁻¹ : ℝ) : EReal) * y)
private lemma isProper_zero_ereal (H : Type*) [Zero H] :
    TauCeti.IsProper (fun _ : H ↦ (0 : EReal)) :=
  TauCeti.isProper_iff.2 ⟨fun _ ↦ EReal.zero_ne_bot, ⟨0, EReal.zero_ne_top⟩⟩
private lemma convex_epigraph_zero_ereal (H : Type*) [AddCommMonoid H] [SMul ℝ H] :
    Convex ℝ {q : H × ℝ | (0 : EReal) ≤ q.2} := by
  rw [show {q : H × ℝ | (0 : EReal) ≤ q.2} = {q : H × ℝ | (0 : ℝ) ≤ q.2} by ext; simp]
  exact fun _ hp _ hq _ _ ha hb _ ↦ add_nonneg (mul_nonneg ha hp) (mul_nonneg hb hq)
private lemma proximalMap_zero_ereal {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {γ : ℝ≥0} (hγ : 0 < γ) (v : H) :
    TauCeti.proximalMap (fun _ : H ↦ (0 : EReal)) γ v = v := by
  symm; rw [lemma_charac_prox (isProper_zero_ereal H) lowerSemicontinuous_const
    (convex_epigraph_zero_ereal H) hγ v v, sub_self, smul_zero, TauCeti.mem_subdifferential_iff]
  exact ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun _ ↦ by simp⟩

section
variable {n p : ℕ} {P : Finpartition (Finset.univ : Finset (Fin p))}
  {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
  {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
private lemma reweightedRegBlock_isProper (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (i : Fin n) (B : Finset (Fin p)) (hB : B ∈ P.parts) : TauCeti.IsProper
      (fun v ↦ if B ∈ extSupport P g i then reweightedBlockFun P g hBlock B v else 0) := by
  by_cases hBT : B ∈ extSupport P g i <;> simp only [hBT, ↓reduceIte, reweightedBlockFun_def]
  exacts [isProper_coe_mul (hprop B hB) (blockWeight_pos_of_mem_extSupport hBT),
    isProper_zero_ereal _]
private lemma reweightedRegBlock_lsc (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (i : Fin n) (B : Finset (Fin p)) (hB : B ∈ P.parts) : LowerSemicontinuous
      (fun v ↦ if B ∈ extSupport P g i then reweightedBlockFun P g hBlock B v else 0) := by
  by_cases hBT : B ∈ extSupport P g i <;> simp only [hBT, ↓reduceIte, reweightedBlockFun_def]
  exacts [lowerSemicontinuous_coe_mul (hlsc B hB) (blockWeight_pos_of_mem_extSupport hBT),
    lowerSemicontinuous_const]
private lemma reweightedRegBlock_convex
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (i : Fin n) (B : Finset (Fin p)) (hB : B ∈ P.parts) : Convex ℝ {q : EuclideanSpace ℝ B × ℝ |
      (if B ∈ extSupport P g i then reweightedBlockFun P g hBlock B q.1 else 0) ≤ q.2} := by
  by_cases hBT : B ∈ extSupport P g i <;> simp only [hBT, ↓reduceIte, reweightedBlockFun_def]
  exacts [(TauCeti.convex_epigraph_coe_mul_iff (blockWeight_pos_of_mem_extSupport hBT)
    (hBlock B)).2 (hconv B hB), convex_epigraph_zero_ereal _]
end

/-- Properness of `fullReweightedReg P g hBlock`. -/
theorem isProper_fullReweightedReg {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) :
    TauCeti.IsProper (fullReweightedReg P g hBlock) := by
  rw [fullReweightedReg_def, reweightedBlockFun_def]
  exact isProper_blockSepFun P fun B hB ↦
    isProper_coe_mul (hprop B hB) (blockWeight_pos hn (hcnt B hB))
/-- Lower semicontinuity of `fullReweightedReg P g hBlock`. -/
theorem lowerSemicontinuous_fullReweightedReg {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) :
    LowerSemicontinuous (fullReweightedReg P g hBlock) := by
  rw [fullReweightedReg_def, reweightedBlockFun_def]
  exact lowerSemicontinuous_blockSepFun P
    (fun B hB v ↦ (isProper_coe_mul (hprop B hB) (blockWeight_pos hn (hcnt B hB))).ne_bot v)
    (fun B hB ↦ lowerSemicontinuous_coe_mul (hlsc B hB) (blockWeight_pos hn (hcnt B hB)))
/-- Epigraph convexity of `fullReweightedReg P g hBlock`. -/
theorem convex_epigraph_fullReweightedReg {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2}) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | fullReweightedReg P g hBlock q.1 ≤ q.2} := by
  rw [fullReweightedReg_def, reweightedBlockFun_def]
  exact convex_epigraph_blockSepFun P
    (fun B hB v ↦ (isProper_coe_mul (hprop B hB) (blockWeight_pos hn (hcnt B hB))).ne_bot v)
    (fun B hB ↦ (TauCeti.convex_epigraph_coe_mul_iff (blockWeight_pos hn (hcnt B hB))
      (hBlock B)).2 (hconv B hB))
/-- Block-wise decomposition of `TauCeti.proximalMap (fullReweightedReg P g hBlock) γ`. -/
theorem blockRestrict_proximalMap_fullReweightedReg {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin p))
    {B : Finset (Fin p)} (hB : B ∈ P.parts) :
    blockRestrict B (TauCeti.proximalMap (fullReweightedReg P g hBlock) γ x) =
      TauCeti.proximalMap (hBlock B)
        (⟨blockWeight P g B, blockWeight_nonneg P g B⟩ * γ) (blockRestrict B x) := by
  rw [fullReweightedReg_def, reweightedBlockFun_def, blockRestrict_proximalMap_blockSepFun P
    (fun C hC ↦ isProper_coe_mul (hprop C hC) (blockWeight_pos hn (hcnt C hC)))
    (fun C hC ↦ lowerSemicontinuous_coe_mul (hlsc C hC) (blockWeight_pos hn (hcnt C hC)))
    (fun C hC ↦ (TauCeti.convex_epigraph_coe_mul_iff (blockWeight_pos hn (hcnt C hC))
      (hBlock C)).2 (hconv C hC)) hγ x hB]
  exact proximalMap_coe_mul (hprop B hB) (hlsc B hB) (hconv B hB)
    (blockWeight_pos hn (hcnt B hB)) hγ (blockRestrict B x)
/-- Properness of `reweightedReg P g hBlock i`. -/
theorem isProper_reweightedReg {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) (i : Fin n) :
    TauCeti.IsProper (reweightedReg P g hBlock i) := by
  rw [reweightedReg_def]; exact isProper_blockSepFun P (reweightedRegBlock_isProper hprop i)
/-- Lower semicontinuity of `reweightedReg P g hBlock i`. -/
theorem lowerSemicontinuous_reweightedReg {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B)) (i : Fin n) :
    LowerSemicontinuous (reweightedReg P g hBlock i) := by
  rw [reweightedReg_def]; exact lowerSemicontinuous_blockSepFun P
    (fun B hB v ↦ (reweightedRegBlock_isProper hprop i B hB).ne_bot v)
    (reweightedRegBlock_lsc hlsc i)
/-- Epigraph convexity of `reweightedReg P g hBlock i`. -/
theorem convex_epigraph_reweightedReg {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (i : Fin n) :
    Convex ℝ {q : EuclideanSpace ℝ (Fin p) × ℝ | reweightedReg P g hBlock i q.1 ≤ q.2} := by
  rw [reweightedReg_def]; exact convex_epigraph_blockSepFun P
    (fun B hB v ↦ (reweightedRegBlock_isProper hprop i B hB).ne_bot v)
    (reweightedRegBlock_convex hconv i)
/-- Proximal decomposition (§2) on blocks `B ∈ extSupport P g i`. -/
theorem blockRestrict_proximalMap_reweightedReg_of_mem {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    {B : Finset (Fin p)} (hBT : B ∈ extSupport P g i) :
    blockRestrict B (TauCeti.proximalMap (reweightedReg P g hBlock i) γ x) =
      TauCeti.proximalMap (hBlock B)
        (⟨blockWeight P g B, blockWeight_nonneg P g B⟩ * γ) (blockRestrict B x) := by
  have hB := extSupport_subset P g i hBT
  rw [reweightedReg_def, blockRestrict_proximalMap_blockSepFun P (reweightedRegBlock_isProper
    hprop i) (reweightedRegBlock_lsc hlsc i) (reweightedRegBlock_convex hconv i) hγ x hB]
  simp only [hBT, ↓reduceIte, reweightedBlockFun_def]
  exact proximalMap_coe_mul (hprop B hB) (hlsc B hB) (hconv B hB)
    (blockWeight_pos_of_mem_extSupport hBT) hγ (blockRestrict B x)
/-- Proximal identity (§2) on blocks `B ∈ P.parts \ extSupport P g i`. -/
theorem blockRestrict_proximalMap_reweightedReg_of_not_mem {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBT : B ∉ extSupport P g i) :
    blockRestrict B (TauCeti.proximalMap (reweightedReg P g hBlock i) γ x) =
      blockRestrict B x := by
  rw [reweightedReg_def, blockRestrict_proximalMap_blockSepFun P (reweightedRegBlock_isProper
    hprop i) (reweightedRegBlock_lsc hlsc i) (reweightedRegBlock_convex hconv i) hγ x hB]
  simp only [hBT, ↓reduceIte]; exact proximalMap_zero_ereal hγ (blockRestrict B x)

section DiagonalMaps
variable {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- Full block-diagonal reweighting linear operator `D : x ↦ ∑ B ∈ P.parts, d_B ⟦x⟧_B`. -/
def fullReweightedMap : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ∑ B ∈ P.parts,
    (blockWeight P g B) • ((blockEmbed B).toContinuousLinearMap.comp (blockRestrict B))
/-- Defining formula for `fullReweightedMap`. -/
theorem fullReweightedMap_def :
    (fullReweightedMap P g : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) =
      fun x ↦ ∑ B ∈ P.parts, blockEmbed B (blockWeight P g B • blockRestrict B x) := by
  funext x; simp only [fullReweightedMap, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  exact Finset.sum_congr rfl fun B _ ↦ (map_smul (blockEmbed B) _ _).symm
/-- Applied formula for `fullReweightedMap`. -/
theorem fullReweightedMap_apply (x : EuclideanSpace ℝ (Fin p)) : fullReweightedMap P g x =
    ∑ B ∈ P.parts, blockEmbed B (blockWeight P g B • blockRestrict B x) :=
  congrFun (fullReweightedMap_def P g) x
/-- Block restriction of `fullReweightedMap P g x` onto `B ∈ P.parts`. -/
@[simp] theorem blockRestrict_fullReweightedMap {B : Finset (Fin p)} (hB : B ∈ P.parts)
    (x : EuclideanSpace ℝ (Fin p)) :
    blockRestrict B (fullReweightedMap P g x) = blockWeight P g B • blockRestrict B x := by
  rw [fullReweightedMap_apply, map_sum, Finset.sum_eq_single B]
  · simp
  · exact fun C hC hCB ↦ blockRestrict_blockEmbed_of_disjoint (P.disjoint hB hC hCB.symm) _
  · exact fun hnot ↦ absurd hB hnot
/-- Symmetry of `fullReweightedMap` with respect to the Euclidean inner product. -/
theorem inner_fullReweightedMap_comm (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪fullReweightedMap P g x, y⟫_ℝ = ⟪x, fullReweightedMap P g y⟫_ℝ := by
  rw [← innerRes_parts P (fullReweightedMap P g x) y,
    ← innerRes_parts P x (fullReweightedMap P g y), innerRes_def, innerRes_def]
  exact Finset.sum_congr rfl fun B hB ↦ by
    rw [blockRestrict_fullReweightedMap P g hB, blockRestrict_fullReweightedMap P g hB,
      real_inner_smul_left, real_inner_smul_right]
/-- Positive semidefiniteness of `fullReweightedMap`: `0 ≤ ⟪x, D x⟫_ℝ`. -/
theorem inner_fullReweightedMap_self_nonneg (x : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪x, fullReweightedMap P g x⟫_ℝ := by
  rw [← innerRes_parts P x (fullReweightedMap P g x), innerRes_def]
  exact Finset.sum_nonneg fun B hB ↦ by
    rw [blockRestrict_fullReweightedMap P g hB, real_inner_smul_right]
    exact mul_nonneg (blockWeight_nonneg P g B) real_inner_self_nonneg

/-- Sparse block-diagonal reweighting operator `D_i : x ↦ ∑ B ∈ T_i, d_B ⟦x⟧_B`. -/
def reweightedBlockMap (i : Fin n) : EuclideanSpace ℝ (Fin p) →L[ℝ] EuclideanSpace ℝ (Fin p) :=
  ∑ B ∈ extSupport P g i,
    (blockWeight P g B) • ((blockEmbed B).toContinuousLinearMap.comp (blockRestrict B))
/-- Defining formula for `reweightedBlockMap`. -/
theorem reweightedBlockMap_def (i : Fin n) :
    (reweightedBlockMap P g i : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)) =
      fun x ↦ ∑ B ∈ extSupport P g i, blockEmbed B (blockWeight P g B • blockRestrict B x) := by
  funext x; simp only [reweightedBlockMap, FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap]
  exact Finset.sum_congr rfl fun B _ ↦ (map_smul (blockEmbed B) _ _).symm
/-- Applied formula for `reweightedBlockMap`. -/
theorem reweightedBlockMap_apply (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    reweightedBlockMap P g i x =
      ∑ B ∈ extSupport P g i, blockEmbed B (blockWeight P g B • blockRestrict B x) :=
  congrFun (reweightedBlockMap_def P g i) x
/-- Block restriction of `reweightedBlockMap P g i x` on `B ∈ extSupport P g i`. -/
@[simp] theorem blockRestrict_reweightedBlockMap_of_mem {i : Fin n}
    {B : Finset (Fin p)} (hBT : B ∈ extSupport P g i) (x : EuclideanSpace ℝ (Fin p)) :
    blockRestrict B (reweightedBlockMap P g i x) = blockWeight P g B • blockRestrict B x := by
  rw [reweightedBlockMap_apply, map_sum, Finset.sum_eq_single B]
  · simp
  · exact fun C hC hCB ↦ blockRestrict_blockEmbed_of_disjoint
      (P.disjoint (extSupport_subset P g i hBT) (extSupport_subset P g i hC) hCB.symm) _
  · exact fun hnot ↦ absurd hBT hnot
/-- Block restriction of `reweightedBlockMap P g i x` vanishes outside `extSupport P g i`. -/
@[simp] theorem blockRestrict_reweightedBlockMap_of_not_mem {i : Fin n}
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBT : B ∉ extSupport P g i)
    (x : EuclideanSpace ℝ (Fin p)) : blockRestrict B (reweightedBlockMap P g i x) = 0 := by
  rw [reweightedBlockMap_apply, map_sum, Finset.sum_eq_zero]
  exact fun C hC ↦ blockRestrict_blockEmbed_of_disjoint
    (P.disjoint hB (extSupport_subset P g i hC) fun h ↦ hBT (h ▸ hC)) _
/-- `reweightedBlockMap P g i x` equals `blockProj (extSupport P g i) (fullReweightedMap P g x)`.
-/
theorem reweightedBlockMap_eq_blockProj (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    reweightedBlockMap P g i x = blockProj (extSupport P g i) (fullReweightedMap P g x) := by
  rw [blockProj_eq_sum_of_subset (extSupport_subset P g i), reweightedBlockMap_apply]
  exact Finset.sum_congr rfl fun B hBT ↦ by
    rw [blockRestrict_fullReweightedMap P g (extSupport_subset P g i hBT)]
/-- `reweightedBlockMap P g i x` is invariant under projection onto `extSupport P g i`. -/
@[simp] theorem blockProj_reweightedBlockMap (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    blockProj (extSupport P g i) (reweightedBlockMap P g i x) = reweightedBlockMap P g i x := by
  rw [blockProj_eq_sum_of_subset (extSupport_subset P g i)]
  exact (Finset.sum_congr rfl fun B hBT ↦ by
    rw [blockRestrict_reweightedBlockMap_of_mem P g hBT]).trans
    (reweightedBlockMap_apply P g i x).symm
/-- Symmetry of `reweightedBlockMap P g i` with respect to the Euclidean inner product. -/
theorem inner_reweightedBlockMap_comm (i : Fin n) (x y : EuclideanSpace ℝ (Fin p)) :
    ⟪reweightedBlockMap P g i x, y⟫_ℝ = ⟪x, reweightedBlockMap P g i y⟫_ℝ := by
  rw [← innerRes_parts P (reweightedBlockMap P g i x) y,
    ← innerRes_parts P x (reweightedBlockMap P g i y), innerRes_def, innerRes_def]
  refine Finset.sum_congr rfl fun B hB ↦ ?_; by_cases hBT : B ∈ extSupport P g i
  · rw [blockRestrict_reweightedBlockMap_of_mem P g hBT,
      blockRestrict_reweightedBlockMap_of_mem P g hBT,
      real_inner_smul_left, real_inner_smul_right]
  · simp [blockRestrict_reweightedBlockMap_of_not_mem P g hB hBT]
/-- For any `T_i`-sparse `z`, `⟪z, D_i y⟫_ℝ = ⟪z, D y⟫_ℝ`. -/
theorem inner_reweightedBlockMap_eq_inner_fullReweightedMap_of_blockProj (i : Fin n)
    {z : EuclideanSpace ℝ (Fin p)} (hz : blockProj (extSupport P g i) z = z)
    (y : EuclideanSpace ℝ (Fin p)) :
    ⟪z, reweightedBlockMap P g i y⟫_ℝ = ⟪z, fullReweightedMap P g y⟫_ℝ := by
  have hT := extSupport_subset P g i
  rw [reweightedBlockMap_eq_blockProj, ← innerRes_eq_inner_blockProj_right hT,
    innerRes_of_blockProj_eq_self_left hT hz]
/-- Identity `‖D_i y‖ ^ 2 = ⟪D_i y, D y⟫_ℝ`. -/
theorem norm_reweightedBlockMap_sq_eq_inner (i : Fin n) (y : EuclideanSpace ℝ (Fin p)) :
    ‖reweightedBlockMap P g i y‖ ^ 2 =
      ⟪reweightedBlockMap P g i y, fullReweightedMap P g y⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq]
  exact inner_reweightedBlockMap_eq_inner_fullReweightedMap_of_blockProj
    P g i (blockProj_reweightedBlockMap P g i y) y
/-- Identity `‖D_i y‖ ^ 2 = normResSq (extSupport P g i) (fullReweightedMap P g y)`. -/
theorem norm_reweightedBlockMap_sq_eq_normResSq (i : Fin n) (y : EuclideanSpace ℝ (Fin p)) :
    ‖reweightedBlockMap P g i y‖ ^ 2 =
      normResSq (extSupport P g i) (fullReweightedMap P g y) := by
  rw [reweightedBlockMap_eq_blockProj, normResSq_eq_norm_blockProj_sq (extSupport_subset P g i)]

end DiagonalMaps

/-- Subdifferential characterization `D v ∈ ∂φ(x) ↔ v ∈ ∂h(x)`. -/
theorem fullReweightedMap_mem_subdifferential_fullReweightedReg_iff {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B)) (x v : EuclideanSpace ℝ (Fin p)) :
    fullReweightedMap P g v ∈
        TauCeti.subdifferential (innerₗ _) (fullReweightedReg P g hBlock) x ↔
      v ∈ TauCeti.subdifferential (innerₗ _) (blockSepFun P hBlock) x := by
  rw [fullReweightedReg_def, reweightedBlockFun_def,
    mem_subdifferential_blockSepFun_iff P hprop x v, mem_subdifferential_blockSepFun_iff P
      (fun B hB ↦ isProper_coe_mul (hprop B hB) (blockWeight_pos hn (hcnt B hB))) x _]
  refine forall₂_congr fun B hB ↦ ?_
  have hw_pos : 0 < blockWeight P g B := blockWeight_pos hn (hcnt B hB)
  rw [blockRestrict_fullReweightedMap P g hB, mem_subdifferential_coe_mul_iff (hprop B hB) hw_pos,
    inv_smul_smul₀ hw_pos.ne']

end ReweightedOperators

/-! ### Sparse gradient estimator, mapping, `(SPS)` recursion, and path measure -/

section SparseProxSAGARecursion

section EstAndStep
variable {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
  (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))

/-- Sparse SAGA gradient estimator `v_i = g_i(x) - α_i + D_i (n⁻¹ ∑_j α_j)`. -/
def sparseGradEst (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    (α : Fin n → EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  g i x - α i + reweightedBlockMap P g i ((n : ℝ)⁻¹ • ∑ j : Fin n, α j)
/-- Defining formula for `sparseGradEst`. -/
theorem sparseGradEst_def (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) : sparseGradEst P g i x =
    fun α ↦ g i x - α i + reweightedBlockMap P g i ((n : ℝ)⁻¹ • ∑ j : Fin n, α j) := (rfl)
/-- Applied formula for `sparseGradEst`. -/
theorem sparseGradEst_apply (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    (α : Fin n → EuclideanSpace ℝ (Fin p)) : sparseGradEst P g i x α =
    g i x - α i + reweightedBlockMap P g i ((n : ℝ)⁻¹ • ∑ j : Fin n, α j) := (rfl)
/-- When `α i` is `T_i`-sparse, `sparseGradEst P g i x α` is `T_i`-sparse. -/
theorem blockProj_sparseGradEst (i : Fin n) (x : EuclideanSpace ℝ (Fin p))
    {α : Fin n → EuclideanSpace ℝ (Fin p)} (hα : blockProj (extSupport P g i) (α i) = α i) :
    blockProj (extSupport P g i) (sparseGradEst P g i x α) = sparseGradEst P g i x α := by
  rw [sparseGradEst_apply, blockProj_add, blockProj_sub, blockProj_extSupport_grad, hα,
    blockProj_reweightedBlockMap]

variable (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal)
/-- Sparse proximal gradient mapping `g(x, v, i) = γ⁻¹ (x - prox_{γ φ_i}(x - γ v))`. -/
def sparseGradMapping (γ : ℝ≥0) (i : Fin n) (x v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  if γ = 0 then 0 else
    (γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • v))
/-- Defining formula for `sparseGradMapping`. -/
theorem sparseGradMapping_def (γ : ℝ≥0) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) :
    sparseGradMapping P g hBlock γ i x = fun v ↦ if γ = 0 then 0 else (γ : ℝ)⁻¹ •
      (x - TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • v)) := (rfl)
/-- Applied formula for `sparseGradMapping`. -/
theorem sparseGradMapping_apply (γ : ℝ≥0) (i : Fin n) (x v : EuclideanSpace ℝ (Fin p)) :
    sparseGradMapping P g hBlock γ i x v = if γ = 0 then 0 else (γ : ℝ)⁻¹ •
      (x - TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • v)) := (rfl)
/-- At `γ = 0`, `sparseGradMapping` evaluates to `0`. -/
@[simp] theorem sparseGradMapping_zero (i : Fin n) (x v : EuclideanSpace ℝ (Fin p)) :
    sparseGradMapping P g hBlock 0 i x v = 0 := by simp [sparseGradMapping_apply]
/-- For `0 < γ`, `sparseGradMapping` equals `γ⁻¹ • (x - prox_{γ φ_i}(x - γ v))`. -/
theorem sparseGradMapping_of_pos {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n)
    (x v : EuclideanSpace ℝ (Fin p)) : sparseGradMapping P g hBlock γ i x v = (γ : ℝ)⁻¹ •
      (x - TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • v)) := by
  simp [sparseGradMapping_apply, hγ.ne']
/-- Equivalence between `sparseGradMapping` and `TauCeti.gradMapping`. -/
theorem sparseGradMapping_eq_gradMapping (γ : ℝ≥0) (i : Fin n) (x v : EuclideanSpace ℝ (Fin p)) :
    sparseGradMapping P g hBlock γ i x v =
      TauCeti.gradMapping (fun _ ↦ v) (reweightedReg P g hBlock i) γ x := by
  rw [sparseGradMapping_apply, TauCeti.gradMapping_def, TauCeti.proxGradStep_def]
/-- Proximal step identity `prox_{γ φ_i}(x - γ v) = x - γ • sparseGradMapping ... v`
for `0 < γ`. -/
theorem proximalMap_reweightedReg_eq_sub_smul_sparseGradMapping {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n)
    (x v : EuclideanSpace ℝ (Fin p)) :
    TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • v) =
      x - (γ : ℝ) • sparseGradMapping P g hBlock γ i x v := by
  rw [sparseGradMapping_of_pos P g hBlock hγ, smul_inv_smul₀ (NNReal.coe_pos.2 hγ).ne']; abel
/-- Single `(SPS)` iteration updating state `(x, α)` at sampled index `i : Fin n`. -/
def spsStep (γ : ℝ≥0) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p)) :=
  (TauCeti.proximalMap (reweightedReg P g hBlock i) γ
    (s.1 - (γ : ℝ) • sparseGradEst P g i s.1 s.2), Function.update s.2 i (g i s.1))
/-- Defining formula for `spsStep`. -/
theorem spsStep_def (γ : ℝ≥0) (i : Fin n) : spsStep P g hBlock γ i = fun s ↦
    (TauCeti.proximalMap (reweightedReg P g hBlock i) γ
      (s.1 - (γ : ℝ) • sparseGradEst P g i s.1 s.2), Function.update s.2 i (g i s.1)) := (rfl)
/-- Applied formula for `spsStep`. -/
theorem spsStep_apply (γ : ℝ≥0) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    spsStep P g hBlock γ i s = (TauCeti.proximalMap (reweightedReg P g hBlock i) γ
      (s.1 - (γ : ℝ) • sparseGradEst P g i s.1 s.2), Function.update s.2 i (g i s.1)) := (rfl)
/-- First component of `spsStep`. -/
@[simp] theorem spsStep_fst (γ : ℝ≥0) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    (spsStep P g hBlock γ i s).1 = TauCeti.proximalMap (reweightedReg P g hBlock i) γ
      (s.1 - (γ : ℝ) • sparseGradEst P g i s.1 s.2) := (rfl)
/-- Second component of `spsStep`. -/
@[simp] theorem spsStep_snd (γ : ℝ≥0) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    (spsStep P g hBlock γ i s).2 = Function.update s.2 i (g i s.1) := (rfl)
/-- Writing `(spsStep ... i s).1` in terms of `sparseGradMapping` when `0 < γ`. -/
theorem spsStep_fst_eq_sub_smul_sparseGradMapping {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n)
    (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) :
    (spsStep P g hBlock γ i s).1 =
      s.1 - (γ : ℝ) • sparseGradMapping P g hBlock γ i s.1 (sparseGradEst P g i s.1 s.2) := by
  rw [spsStep_fst, proximalMap_reweightedReg_eq_sub_smul_sparseGradMapping P g hBlock hγ]
/-- `spsStep` preserves the memory-table support invariant `∀ j, blockProj T_j (α_j) = α_j`. -/
theorem blockProj_spsStep_snd (γ : ℝ≥0) (i : Fin n)
    {s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))}
    (hs : ∀ j : Fin n, blockProj (extSupport P g j) (s.2 j) = s.2 j) :
    ∀ j : Fin n, blockProj (extSupport P g j) ((spsStep P g hBlock γ i s).2 j) =
      (spsStep P g hBlock γ i s).2 j := fun j ↦ by
  rw [spsStep_snd]; by_cases hj : j = i
  · subst hj; rw [Function.update_self, blockProj_extSupport_grad]
  · rw [Function.update_of_ne hj, hs j]
/-- Trajectory `t ↦ (x_t, α_t)` of Sparse Proximal SAGA driven by `ω : ℕ → Fin n`. -/
def spsRun (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (ω : ℕ → Fin n) : ℕ → EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))
  | 0 => (x₀, α₀)
  | t + 1 => spsStep P g hBlock γ (ω t) (spsRun γ x₀ α₀ ω t)
/-- Defining formula for `spsRun`. -/
theorem spsRun_def (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p))
    (α₀ : Fin n → EuclideanSpace ℝ (Fin p)) (ω : ℕ → Fin n) (t : ℕ) :
    spsRun P g hBlock γ x₀ α₀ ω t = Nat.casesOn t (x₀, α₀)
      (fun m ↦ spsStep P g hBlock γ (ω m) (spsRun P g hBlock γ x₀ α₀ ω m)) := by cases t <;> rfl
/-- Initial state of `spsRun` at `t = 0`. -/
@[simp] theorem spsRun_zero (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p))
    (α₀ : Fin n → EuclideanSpace ℝ (Fin p)) (ω : ℕ → Fin n) :
    spsRun P g hBlock γ x₀ α₀ ω 0 = (x₀, α₀) := (rfl)
/-- Recursive step of `spsRun` at `t + 1`. -/
@[simp] theorem spsRun_succ (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p))
    (α₀ : Fin n → EuclideanSpace ℝ (Fin p)) (ω : ℕ → Fin n) (t : ℕ) :
    spsRun P g hBlock γ x₀ α₀ ω (t + 1) =
      spsStep P g hBlock γ (ω t) (spsRun P g hBlock γ x₀ α₀ ω t) := (rfl)
/-- `spsRun` preserves the memory-table support invariant at every iteration `t`. -/
theorem blockProj_spsRun_snd (γ : ℝ≥0) (x₀ : EuclideanSpace ℝ (Fin p))
    {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀ : ∀ j : Fin n, blockProj (extSupport P g j) (α₀ j) = α₀ j) (ω : ℕ → Fin n) (t : ℕ) :
    ∀ j : Fin n, blockProj (extSupport P g j) ((spsRun P g hBlock γ x₀ α₀ ω t).2 j) =
      (spsRun P g hBlock γ x₀ α₀ ω t).2 j := by
  induction t with
  | zero => exact hα₀
  | succ k ih => rw [spsRun_succ]; exact blockProj_spsStep_snd P g hBlock γ (ω k) ih
end EstAndStep

/-- On `B ∈ P.parts \ extSupport P g i`,
`blockRestrict B (sparseGradMapping ... v) = blockRestrict B v`. -/
theorem blockRestrict_sparseGradMapping_of_not_mem {n p : ℕ}
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (i : Fin n) (x v : EuclideanSpace ℝ (Fin p))
    {B : Finset (Fin p)} (hB : B ∈ P.parts) (hBT : B ∉ extSupport P g i) :
    blockRestrict B (sparseGradMapping P g hBlock γ i x v) = blockRestrict B v := by
  rw [sparseGradMapping_of_pos P g hBlock hγ, map_smul, map_sub,
    blockRestrict_proximalMap_reweightedReg_of_not_mem P g hprop hlsc hconv hγ i _ hB hBT,
    map_sub, map_smul, sub_sub_cancel, smul_smul, inv_mul_cancel₀ (NNReal.coe_pos.2 hγ).ne',
    one_smul]
/-- When `v` is `T_i`-sparse, `sparseGradMapping P g hBlock γ i x v` is also `T_i`-sparse. -/
theorem blockProj_sparseGradMapping {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (γ : ℝ≥0) (i : Fin n) (x : EuclideanSpace ℝ (Fin p)) {v : EuclideanSpace ℝ (Fin p)}
    (hv : blockProj (extSupport P g i) v = v) :
    blockProj (extSupport P g i) (sparseGradMapping P g hBlock γ i x v) =
      sparseGradMapping P g hBlock γ i x v := by
  rcases eq_or_ne γ 0 with rfl | hγ0
  · ext b; simp
  · have hγ : 0 < γ := pos_iff_ne_zero.2 hγ0
    rw [blockProj_eq_sum_of_subset (extSupport_subset P g i)]
    conv_rhs => rw [← sum_blockEmbed_blockRestrict P (sparseGradMapping P g hBlock γ i x v)]
    exact Finset.sum_subset (extSupport_subset P g i) fun B hB hBT ↦ by
      rw [blockRestrict_sparseGradMapping_of_not_mem P g hprop hlsc hconv hγ i x v hB hBT,
        blockRestrict_eq_zero_of_blockProj_eq_self (extSupport_subset P g i) hv hB hBT, map_zero]
/-- Infinite i.i.d. uniform path measure on `ℕ → Fin n` for `(SPS)`. -/
def spsMeasure (n : ℕ) : Measure (ℕ → Fin n) :=
  Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))
/-- Defining formula for `spsMeasure`. -/
theorem spsMeasure_def (n : ℕ) : spsMeasure n =
    Measure.infinitePi fun _ : ℕ ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n)) := (rfl)
/-- Whenever `0 < n`, `spsMeasure n` is a probability measure. -/
theorem isProbabilityMeasure_spsMeasure {n : ℕ} (hn : 0 < n) :
    IsProbabilityMeasure (spsMeasure n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩; rw [spsMeasure_def]; infer_instance
private lemma spsRun_eq_of_eq_lt {n p : ℕ} (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    {ω₁ ω₂ : ℕ → Fin n} (t : ℕ) (hω : ∀ k < t, ω₁ k = ω₂ k) :
    spsRun P g hBlock γ x₀ α₀ ω₁ t = spsRun P g hBlock γ x₀ α₀ ω₂ t := by
  induction t with
  | zero => rfl
  | succ m ih =>
    rw [spsRun_succ, spsRun_succ, hω m (Nat.lt_succ_self m), ih fun k hk ↦ hω k (by omega)]
private lemma measurePreserving_spsMeasure_prefix {n : ℕ} (hn : 0 < n) (m : ℕ) :
    MeasurePreserving (fun ω : ℕ → Fin n ↦ fun k : Fin m ↦ ω k.1) (spsMeasure n)
      (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine ⟨measurable_pi_iff.mpr fun k ↦ measurable_pi_apply k.1, ?_⟩
  rw [spsMeasure_def, Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective,
    Measure.infinitePi_eq_pi]
private lemma integrable_finPi {n m : ℕ} (hn : 0 < n) (G : (Fin m → Fin n) → ℝ) : Integrable G
    (Measure.pi fun _ : Fin m ↦ ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) :=
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  (integrable_const (∑ v : Fin m → Fin n, |G v|)).mono'
    (measurable_of_finite G).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      rw [Real.norm_eq_abs]
      exact Finset.single_le_sum (f := fun u ↦ |G u|) (fun _ _ ↦ abs_nonneg _) (mem_univ v))
private def padPrefix {n : ℕ} (hn : 0 < n) (m : ℕ) (v : Fin m → Fin n) (k : ℕ) : Fin n :=
  if hk : k < m then v ⟨k, hk⟩ else ⟨0, hn⟩
private lemma padPrefix_lt {n : ℕ} (hn : 0 < n) (m : ℕ) (v : Fin m → Fin n) {k : ℕ}
    (hk : k < m) : padPrefix hn m v k = v ⟨k, hk⟩ := by simp [padPrefix, hk]
/-- Any function of `spsRun ... ω t` is integrable against `spsMeasure n` for `0 < n`. -/
theorem integrable_comp_spsRun {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (F : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ) (t : ℕ) :
    Integrable (fun ω ↦ F (spsRun P g hBlock γ x₀ α₀ ω t)) (spsMeasure n) := by
  let G : (Fin t → Fin n) → ℝ := fun v ↦ F (spsRun P g hBlock γ x₀ α₀ (padPrefix hn t v) t)
  refine ((measurePreserving_spsMeasure_prefix hn t).integrable_comp_of_integrable
    (integrable_finPi hn G)).congr (ae_of_all _ fun ω ↦ ?_)
  dsimp [G]; congr 1
  exact spsRun_eq_of_eq_lt P g hBlock γ x₀ α₀ t fun k hk ↦ padPrefix_lt hn t _ hk
/-- Expectation of `F (spsRun ... ω 0)` equals `F (x₀, α₀)`. -/
theorem integral_spsRun_zero {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (F : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ) :
    ∫ ω, F (spsRun P g hBlock γ x₀ α₀ ω 0) ∂(spsMeasure n) = F (x₀, α₀) := by
  have := isProbabilityMeasure_spsMeasure hn; simp
/-- One-step Markov expectation identity for `spsRun` under `spsMeasure n`. -/
theorem integral_spsRun_succ_eq_avg {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal) (γ : ℝ≥0)
    (x₀ : EuclideanSpace ℝ (Fin p)) (α₀ : Fin n → EuclideanSpace ℝ (Fin p))
    (F : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p)) → ℝ) (t : ℕ) :
    ∫ ω, F (spsRun P g hBlock γ x₀ α₀ ω (t + 1)) ∂(spsMeasure n) =
      ∫ ω, (n : ℝ)⁻¹ * ∑ i : Fin n,
        F (spsStep P g hBlock γ i (spsRun P g hBlock γ x₀ α₀ ω t)) ∂(spsMeasure n) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let step (v : Fin (t + 1) → Fin n) :=
    spsRun P g hBlock γ x₀ α₀ (padPrefix hn t fun j : Fin t ↦ v j.castSucc) t
  let h (v : Fin (t + 1) → Fin n) := F (spsStep P g hBlock γ (v (Fin.last t)) (step v))
  let hAvg (v : Fin (t + 1) → Fin n) :=
    (n : ℝ)⁻¹ * ∑ i : Fin n, F (spsStep P g hBlock γ i (step v))
  have hmp := measurePreserving_spsMeasure_prefix hn (t + 1)
  have hcast (g0 : (Fin (t + 1) → Fin n) → ℝ) :
      ∫ ω, g0 (fun k : Fin (t + 1) ↦ ω k.1) ∂(spsMeasure n) = ∫ v, g0 v ∂(Measure.pi fun _ ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
    rw [← hmp.map_eq]; exact (integral_map hmp.measurable.aemeasurable
      (measurable_of_finite g0).aestronglyMeasurable).symm
  have hrun (ω : ℕ → Fin n) : spsRun P g hBlock γ x₀ α₀ ω t = step (fun k ↦ ω k.1) :=
    spsRun_eq_of_eq_lt P g hBlock γ x₀ α₀ t fun k hk ↦ by rw [padPrefix_lt hn t _ hk]; rfl
  have hupd : ∫ v, h v ∂(Measure.pi fun _ : Fin (t + 1) ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) =
      ∫ v, hAvg v ∂(Measure.pi fun _ : Fin (t + 1) ↦
        ProbabilityTheory.uniformOn (Set.univ : Set (Fin n))) := by
    rw [← TauCeti.integral_integral_update_pi _ (Fin.last t) (integrable_finPi hn h)]
    refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
    have hi : (fun i : Fin n ↦ h (Function.update v (Fin.last t) i)) =
        fun i : Fin n ↦ F (spsStep P g hBlock γ i (step v)) := by
      ext i; dsimp [h, step]; simp_rw [Function.update_self,
        fun j : Fin t ↦ Function.update_of_ne (Fin.castSucc_ne_last j) i v]
    dsimp only [hAvg]
    rw [hi, TauCeti.Probability.integral_uniformOn_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (fun ω ↦ F (spsRun P g hBlock γ x₀ α₀ ω (t + 1))) = fun ω ↦ h (fun k ↦ ω k.1) by
      ext ω; dsimp [h]; rw [spsRun_succ, hrun],
    hcast h, hupd, ← hcast hAvg, show (fun ω ↦ hAvg (fun k ↦ ω k.1)) = fun ω ↦ (n : ℝ)⁻¹ *
      ∑ i : Fin n, F (spsStep P g hBlock γ i (spsRun P g hBlock γ x₀ α₀ ω t)) by
      ext ω; dsimp [hAvg]; simp_rw [hrun]]
/-- Lyapunov function `L_c(x, α) = ‖x - x*‖ ^ 2 + (c / n) ∑_i ‖α_i - g_i(x*)‖ ^ 2`. -/
def spsLyapunov {n p : ℕ} (c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)) : ℝ :=
  ‖x - xStar‖ ^ 2 + c / (n : ℝ) * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2
/-- Defining formula for `spsLyapunov`. -/
theorem spsLyapunov_def {n p : ℕ} (c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar x : EuclideanSpace ℝ (Fin p)) : spsLyapunov c g xStar x =
      fun α ↦ ‖x - xStar‖ ^ 2 + c / (n : ℝ) * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2 := (rfl)
/-- Applied formula for `spsLyapunov`. -/
@[simp] theorem spsLyapunov_apply {n p : ℕ} (c : ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)) :
    spsLyapunov c g xStar x α =
      ‖x - xStar‖ ^ 2 + c / (n : ℝ) * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2 := (rfl)
/-- `spsLyapunov` majorizes `‖x - x*‖ ^ 2` whenever `0 ≤ c`. -/
theorem norm_sub_sq_le_spsLyapunov {n p : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (xStar x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)) :
    ‖x - xStar‖ ^ 2 ≤ spsLyapunov c g xStar x α := by
  rw [spsLyapunov_apply]; exact le_add_of_nonneg_right (by positivity)

end SparseProxSAGARecursion

/-! ### Appendix B: Auxiliary lemmas and Theorem 1 -/

section AppendixB

private lemma sum_ereal_ne_bot' {ι : Type*} (s : Finset ι) (f : ι → EReal)
    (hf : ∀ i ∈ s, f i ≠ ⊥) : ∑ i ∈ s, f i ≠ ⊥ :=
  Finset.sum_induction f (· ≠ ⊥) (fun _ _ ha hb ↦ EReal.add_ne_bot_iff.2 ⟨ha, hb⟩) (by simp) hf
private lemma coe_finset_sum_ereal {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, EReal.coe_add, ih]

/-- **Appendix B, Lemma 5, operator part.** -/
theorem lemma_unbiasedness_map {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B) (x : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, reweightedBlockMap P g i x = x := by
  have hpart (i : Fin n) : reweightedBlockMap P g i x = ∑ B ∈ P.parts, if B ∈ extSupport P g i
      then blockEmbed B (blockWeight P g B • blockRestrict B x) else 0 := by
    rw [reweightedBlockMap_apply, ← Finset.sum_filter]; congr 1; ext B; simp
  simp_rw [hpart]; rw [Finset.sum_comm, Finset.smul_sum]
  conv_rhs => rw [← sum_blockEmbed_blockRestrict P x]
  refine Finset.sum_congr rfl fun B hB ↦ ?_
  rw [show (∑ i : Fin n, if B ∈ extSupport P g i then blockEmbed B (blockWeight P g B •
        blockRestrict B x) else 0) = (∑ i : Fin n, if B ∈ extSupport P g i then blockWeight P g B
        else 0) • blockEmbed B (blockRestrict B x) by
      rw [Finset.sum_smul]; exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp [map_smul],
    smul_smul, sum_blockWeight_ite_eq hn (hcnt B hB), one_smul]
/-- Unbiasedness of the sparse gradient estimator `sparseGradEst`. -/
theorem sparseGradEst_avg_eq {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ • ∑ i : Fin n, sparseGradEst P g i x α = TauCeti.finiteSumGrad g x := by
  simp_rw [sparseGradEst_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib, smul_add,
    smul_sub]
  rw [lemma_unbiasedness_map hn P g hcnt ((n : ℝ)⁻¹ • ∑ j : Fin n, α j),
    ← TauCeti.finiteSumGrad_def]; abel

/-- **Appendix B, Lemma 5, regularizer part on `EReal`.** -/
theorem lemma_unbiasedness_reg {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hbot : ∀ B ∈ P.parts, ∀ v, hBlock B v ≠ ⊥) (x : EuclideanSpace ℝ (Fin p)) :
    (((n : ℝ)⁻¹ : ℝ) : EReal) * ∑ i : Fin n, reweightedReg P g hBlock i x =
      blockSepFun P hBlock x := by
  have hinv_pos : (0 : ℝ) < (n : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 hn)
  have hrew_bot (B : Finset (Fin p)) (hB : B ∈ P.parts) :
      reweightedBlockFun P g hBlock B (blockRestrict B x) ≠ ⊥ := by
    rw [reweightedBlockFun_apply]; rcases eq_or_ne (hBlock B (blockRestrict B x)) ⊤ with ht | ht
    · rw [ht, EReal.coe_mul_top_of_pos (blockWeight_pos hn (hcnt B hB))]; exact top_ne_bot
    · rw [← EReal.coe_toReal ht (hbot B hB _), ← EReal.coe_mul]; exact EReal.coe_ne_bot _
  by_cases htop : ∃ B ∈ P.parts, hBlock B (blockRestrict B x) = ⊤
  · obtain ⟨B₀, hB₀, hB₀_top⟩ := htop
    obtain ⟨i₀, hi₀⟩ := (blockCount_pos_iff P g B₀).1 (hcnt B₀ hB₀)
    have hreg_top : reweightedReg P g hBlock i₀ x = ⊤ := by
      rw [reweightedReg_eq_sum, ← Finset.add_sum_erase _ _ hi₀, reweightedBlockFun_apply, hB₀_top,
        EReal.coe_mul_top_of_pos (blockWeight_pos hn (hcnt B₀ hB₀)), EReal.top_add_of_ne_bot]
      exact sum_ereal_ne_bot' _ _ fun _ hB ↦
        hrew_bot _ (extSupport_subset P g i₀ (Finset.erase_subset _ _ hB))
    have hsum_top : ∑ i : Fin n, reweightedReg P g hBlock i x = ⊤ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀), hreg_top, EReal.top_add_of_ne_bot]
      exact sum_ereal_ne_bot' _ _ fun i _ ↦ by
        rw [reweightedReg_eq_sum]
        exact sum_ereal_ne_bot' _ _ fun _ hBT ↦ hrew_bot _ (extSupport_subset P g i hBT)
    rw [hsum_top, EReal.coe_mul_top_of_pos hinv_pos, blockSepFun_def,
      ← Finset.add_sum_erase _ _ hB₀, hB₀_top, EReal.top_add_of_ne_bot]
    exact sum_ereal_ne_bot' _ _ fun _ hB ↦ hbot _ (Finset.erase_subset _ _ hB) _
  · push Not at htop
    have hB_eq (B : Finset (Fin p)) (hB : B ∈ P.parts) :
        hBlock B (blockRestrict B x) = ((hBlock B (blockRestrict B x)).toReal : EReal) :=
      (EReal.coe_toReal (htop B hB) (hbot B hB _)).symm
    have hreg_eq (i : Fin n) : reweightedReg P g hBlock i x = ((∑ B ∈ P.parts,
        (if B ∈ extSupport P g i then blockWeight P g B else 0) *
          (hBlock B (blockRestrict B x)).toReal : ℝ) : EReal) := by
      rw [reweightedReg_apply, blockSepFun_def, coe_finset_sum_ereal]
      refine Finset.sum_congr rfl fun B hB ↦ ?_; by_cases hBT : B ∈ extSupport P g i
      · simp only [hBT, ↓reduceIte, reweightedBlockFun_apply]
        conv_lhs => rw [hB_eq B hB, ← EReal.coe_mul]
      · simp [hBT]
    simp_rw [hreg_eq]; rw [← coe_finset_sum_ereal, ← EReal.coe_mul, Finset.sum_comm,
      Finset.mul_sum, show (∑ B ∈ P.parts, (n : ℝ)⁻¹ * ∑ i : Fin n,
          (if B ∈ extSupport P g i then blockWeight P g B else 0) *
            (hBlock B (blockRestrict B x)).toReal) =
        ∑ B ∈ P.parts, (hBlock B (blockRestrict B x)).toReal from Finset.sum_congr rfl
          fun B hB ↦ by rw [← Finset.sum_mul, ← mul_assoc, sum_blockWeight_ite_eq hn
            (hcnt B hB), one_mul],
      coe_finset_sum_ereal, blockSepFun_def]
    exact Finset.sum_congr rfl fun B hB ↦ (hB_eq B hB).symm

/-- **Appendix B, Lemma 6.** -/
theorem lemma_fixed_point {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) (xStar : EuclideanSpace ℝ (Fin p)) :
    (blockSepFun P hBlock xStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) (blockSepFun P hBlock))
        {x | blockSepFun P hBlock x ≠ ⊤} xStar) ↔
      xStar = TauCeti.proximalMap (fullReweightedReg P g hBlock) γ
        (xStar - (γ : ℝ) • fullReweightedMap P g (TauCeti.finiteSumGrad g xStar)) := by
  have hh_prop := isProper_blockSepFun P hprop
  have hh_conv := convex_epigraph_blockSepFun P (fun B hB v ↦ (hprop B hB).ne_bot v) hconv
  have hstep1 : (blockSepFun P hBlock xStar ≠ ⊤ ∧
      IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) (blockSepFun P hBlock))
        {x | blockSepFun P hBlock x ≠ ⊤} xStar) ↔ -TauCeti.finiteSumGrad g xStar ∈
        TauCeti.subdifferential (innerₗ _) (blockSepFun P hBlock) xStar := by
    rw [TauCeti.neg_mem_subdifferential_iff_forall_erealCompositeObj_le hh_prop hh_conv
      (TauCeti.convexOn_finiteSumObj hf_conv) (finiteSumObj_hasFDerivAt hderiv) xStar]
    refine ⟨fun ⟨hx_top, hx_min⟩ z ↦ ?_, fun hall ↦ ?_⟩
    · rcases eq_or_ne (blockSepFun P hBlock z) ⊤ with hz | hz
      · simp [TauCeti.erealCompositeObj_def, hz]
      · rw [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot xStar) hx_top,
          TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot z) hz,
          EReal.coe_le_coe_iff]; exact hx_min hz
    · have hx_top : blockSepFun P hBlock xStar ≠ ⊤ := fun htop ↦ by
        obtain ⟨z₀, hz₀⟩ := hh_prop.exists_ne_top; have hle := hall z₀
        rw [TauCeti.erealCompositeObj_def, htop, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
          TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot z₀) hz₀] at hle
        exact not_le_of_gt (EReal.coe_lt_top _) hle
      refine ⟨hx_top, fun z hz ↦ ?_⟩
      have hle := hall z
      rwa [TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot xStar) hx_top,
        TauCeti.erealCompositeObj_eq_coe_compositeObj (hh_prop.ne_bot z) hz,
        EReal.coe_le_coe_iff] at hle
  rw [hstep1, ← fullReweightedMap_mem_subdifferential_fullReweightedReg_iff hn P g hcnt hprop,
    lemma_charac_prox (isProper_fullReweightedReg hn P g hcnt hprop)
      (lowerSemicontinuous_fullReweightedReg hn P g hcnt hprop hlsc)
      (convex_epigraph_fullReweightedReg hn P g hcnt hprop hconv) hγ,
    sub_sub_cancel_left, smul_neg, inv_smul_smul₀ (NNReal.coe_pos.2 hγ).ne', map_neg]
/-- Specialization of `lemma_fixed_point` at `optMinimizer f (blockSepFun P hBlock)`. -/
theorem optMinimizer_fixedPoint {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {L : ℝ} (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {μ : ℝ} (hμ : 0 < μ) (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {γ : ℝ≥0} (hγ : 0 < γ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    xStar = TauCeti.proximalMap (fullReweightedReg P g hBlock) γ
      (xStar - (γ : ℝ) • fullReweightedMap P g (TauCeti.finiteSumGrad g xStar)) :=
  (lemma_fixed_point hn P f g hcnt hf_conv (fun i ↦ (hsmooth i).hasFDerivAt)
    hprop hlsc hconv hγ _).1 <| optMinimizer_spec
      (existsUnique_opt_minimizer hn hsmooth hμ hstrong (isProper_blockSepFun P hprop)
        (lowerSemicontinuous_blockSepFun P (fun B hB _ ↦ (hprop B hB).ne_bot _) hlsc)
        (convex_epigraph_blockSepFun P (fun B hB _ ↦ (hprop B hB).ne_bot _) hconv)).exists

/-- **Appendix B, Lemma 7.** Holds for any `v` (without assuming
`supp(v) ⊆ T_i`) by combining block firm non-expansiveness on `T_i` with
`⟦gm⟧_B = ⟦v - D_i ∇f(x*)⟧_B` on `P.parts \ T_i`. -/
theorem lemma_gradient_mapping_1 {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hderiv : ∀ i z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z)
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {xStar : EuclideanSpace ℝ (Fin p)} (hxStar_dom : blockSepFun P hBlock xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) (blockSepFun P hBlock))
      {z | blockSepFun P hBlock z ≠ ⊤} xStar)
    {γ : ℝ≥0} (hγ : 0 < γ) {β : ℝ} (hβ : 0 < β) (i : Fin n) (x v : EuclideanSpace ℝ (Fin p)) :
    let gm := sparseGradMapping P g hBlock γ i x v
    ⟪gm, x - xStar⟫_ℝ ≥ -(γ : ℝ) / 2 * (β - 2) * ‖gm‖ ^ 2 -
      (γ : ℝ) / (2 * β) * ‖v - reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2 +
      ⟪v - reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar), x - xStar⟫_ℝ := by
  intro gm; have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  let T := extSupport P g i; have hT : T ⊆ P.parts := extSupport_subset P g i
  let Tc := P.parts \ T; let wStar := fullReweightedMap P g (TauCeti.finiteSumGrad g xStar)
  let w := reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)
  let xPlus := TauCeti.proximalMap (reweightedReg P g hBlock i) γ (x - (γ : ℝ) • v)
  let zTilde := TauCeti.proximalMap (reweightedReg P g hBlock i) γ (xStar - (γ : ℝ) • wStar)
  have hx_fixed := (lemma_fixed_point hn P f g hcnt hf_conv hderiv hprop hlsc hconv hγ xStar).1
    ⟨hxStar_dom, hxStar_min⟩
  have hgm_eq : (γ : ℝ) • gm = x - xPlus := by
    dsimp [gm, xPlus]; rw [sparseGradMapping_of_pos P g hBlock hγ, smul_inv_smul₀ hγ_pos.ne']
  have hzTilde_eq {B : Finset (Fin p)} (hBT : B ∈ T) :
      blockRestrict B zTilde = blockRestrict B xStar := by
    rw [show zTilde = _ from rfl, blockRestrict_proximalMap_reweightedReg_of_mem P g hprop hlsc
      hconv hγ i _ hBT, ← blockRestrict_proximalMap_fullReweightedReg hn P g hcnt hprop hlsc
      hconv hγ _ (hT hBT), ← hx_fixed]
  have hw_eq {B : Finset (Fin p)} (hBT : B ∈ T) : blockRestrict B w = blockRestrict B wStar := by
    dsimp [w, wStar]; rw [blockRestrict_reweightedBlockMap_of_mem P g hBT,
      blockRestrict_fullReweightedMap P g (hT hBT)]
  have hnonexp_res : normResSq T (xPlus - xStar) ≤
      innerRes T (xPlus - xStar) ((x - xStar) - (γ : ℝ) • (v - w)) := by
    have hraw := lemma_block_nonexpansive P
      (φBlock := fun B v' ↦ if B ∈ T then reweightedBlockFun P g hBlock B v' else 0)
      (reweightedRegBlock_isProper hprop i) (reweightedRegBlock_lsc hlsc i)
      (reweightedRegBlock_convex hconv i) hγ hT (x - (γ : ℝ) • v) (xStar - (γ : ℝ) • wStar)
    dsimp only at hraw; rw [← reweightedReg_def P g hBlock i] at hraw
    rwa [show normResSq T (xPlus - zTilde) = normResSq T (xPlus - xStar) by
          rw [normResSq_def, innerRes_def, normResSq_def, innerRes_def]
          exact Finset.sum_congr rfl fun _ hBT ↦ by rw [map_sub, map_sub, hzTilde_eq hBT],
        show innerRes T (xPlus - zTilde) ((x - (γ : ℝ) • v) - (xStar - (γ : ℝ) • wStar)) =
            innerRes T (xPlus - xStar) ((x - xStar) - (γ : ℝ) • (v - w)) by
          rw [innerRes_def, innerRes_def]; exact Finset.sum_congr rfl fun B hBT ↦ by
            simp only [map_sub, map_smul, hzTilde_eq hBT, hw_eq hBT]; congr 1; module] at hraw
  let a := blockProj T (x - xPlus); let d := blockProj T (x - xStar)
  let e := blockProj T ((γ : ℝ) • (v - w))
  have hnonexp : ‖d - a‖ ^ 2 ≤ ⟪d - a, d - e⟫_ℝ := by
    rw [show d - a = blockProj T (xPlus - xStar) by
          dsimp [a, d]; rw [← blockProj_sub]; congr 1; abel,
      show d - e = blockProj T ((x - xStar) - (γ : ℝ) • (v - w)) by
          dsimp [d, e]; rw [← blockProj_sub]]
    rwa [normResSq_eq_norm_blockProj_sq hT, innerRes_eq_inner_blockProj hT] at hnonexp_res
  rw [norm_sub_sq_real, inner_sub_left, inner_sub_right, inner_sub_right,
    real_inner_self_eq_norm_sq, real_inner_comm e d, real_inner_comm a d] at hnonexp
  have hyoung : 2 * β * ⟪a, e⟫_ℝ ≤ β ^ 2 * ‖a‖ ^ 2 + ‖e‖ ^ 2 := by
    have h0 := sq_nonneg ‖β • a - e‖
    rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hβ.le, mul_pow,
      real_inner_smul_left] at h0; linarith
  have ha_ge : (2 * β - β ^ 2) * ‖a‖ ^ 2 - ‖e‖ ^ 2 + 2 * β * ⟪e, d⟫_ℝ ≤ 2 * β * ⟪a, d⟫_ℝ := by
    nlinarith [hnonexp, hyoung]
  rw [show a = (γ : ℝ) • blockProj T gm by dsimp [a]; rw [← hgm_eq, blockProj_smul],
    show e = (γ : ℝ) • blockProj T (v - w) by dsimp [e]; rw [blockProj_smul],
    real_inner_smul_left, real_inner_smul_left, norm_smul, norm_smul,
    Real.norm_of_nonneg hγ_pos.le, mul_pow, mul_pow] at ha_ge
  have hTi : innerRes T gm (x - xStar) ≥ -(γ : ℝ) / 2 * (β - 2) * normResSq T gm -
      (γ : ℝ) / (2 * β) * normResSq T (v - w) + innerRes T (v - w) (x - xStar) := by
    rw [innerRes_eq_inner_blockProj hT gm _, innerRes_eq_inner_blockProj hT (v - w) _,
      normResSq_eq_norm_blockProj_sq hT gm, normResSq_eq_norm_blockProj_sq hT (v - w)]
    refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * β * γ); dsimp [d] at ha_ge
    exact (ha_ge.trans_eq (by ring)).trans_eq' (by field_simp [hβ.ne']; ring)
  have hcomp_eq (B : Finset (Fin p)) (hB : B ∈ Tc) :
      blockRestrict B gm = blockRestrict B (v - w) := by
    rw [Finset.mem_sdiff] at hB
    rw [map_sub, blockRestrict_reweightedBlockMap_of_not_mem P g hB.1 hB.2, sub_zero]
    exact blockRestrict_sparseGradMapping_of_not_mem P g hprop hlsc hconv hγ i x v hB.1 hB.2
  have hTc : innerRes Tc gm (x - xStar) ≥ -(γ : ℝ) / 2 * (β - 2) * normResSq Tc gm -
      (γ : ℝ) / (2 * β) * normResSq Tc (v - w) + innerRes Tc (v - w) (x - xStar) := by
    have h1 : innerRes Tc gm (x - xStar) = innerRes Tc (v - w) (x - xStar) := by
      rw [innerRes_def, innerRes_def]; exact Finset.sum_congr rfl fun B hB ↦ by rw [hcomp_eq B hB]
    have h2 : normResSq Tc gm = normResSq Tc (v - w) := by
      rw [normResSq_def, innerRes_def, normResSq_def, innerRes_def]
      exact Finset.sum_congr rfl fun B hB ↦ by rw [hcomp_eq B hB]
    rw [h1, ← h2]; refine le_of_mul_le_mul_left ?_ (by positivity : (0 : ℝ) < 2 * β)
    field_simp [hβ.ne']
    nlinarith [mul_nonneg hγ_pos.le (normResSq_nonneg Tc gm), sq_nonneg (β - 1)]
  have hsplit_in (u z : EuclideanSpace ℝ (Fin p)) :
      innerRes T u z + innerRes Tc u z = ⟪u, z⟫_ℝ := by
    rw [innerRes_def, innerRes_def, add_comm, Finset.sum_sdiff hT, ← innerRes_def, innerRes_parts]
  have hsplit_nr (u : EuclideanSpace ℝ (Fin p)) : normResSq T u + normResSq Tc u = ‖u‖ ^ 2 := by
    rw [normResSq_def, normResSq_def, hsplit_in u u, real_inner_self_eq_norm_sq]
  rw [← hsplit_nr gm, ← hsplit_nr (v - w), ← hsplit_in (v - w) (x - xStar), mul_add, mul_add]
  linarith [add_le_add hTi hTc, hsplit_in gm (x - xStar)]

/-- **Appendix B, Lemma 8 (Eq. (29), repaired).** -/
theorem lemma_variance {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p)))
    {L : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ}
    {g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p)}
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    {α : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα : ∀ i : Fin n, blockProj (extSupport P g i) (α i) = α i)
    (x xStar : EuclideanSpace ℝ (Fin p)) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        ‖sparseGradEst P g i x α - reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2 ≤
      4 * L * bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) := by
  let y := TauCeti.finiteSumGrad g xStar - (n : ℝ)⁻¹ • ∑ j : Fin n, α j
  have hpt (i : Fin n) :
      ‖sparseGradEst P g i x α - reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)‖ ^ 2 ≤
        2 * ‖g i x - g i xStar‖ ^ 2 + 2 * ‖α i - g i xStar‖ ^ 2 -
          4 * ⟪g i xStar - α i, fullReweightedMap P g y⟫_ℝ +
          2 * ⟪reweightedBlockMap P g i y, fullReweightedMap P g y⟫_ℝ := by
    let a := g i x - g i xStar; let b := (g i xStar - α i) - reweightedBlockMap P g i y
    have hsplit : sparseGradEst P g i x α -
          reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar) = a + b := by
      rw [sparseGradEst_apply]; dsimp only [a, b, y]; rw [map_sub]; abel
    have h2 : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
      linarith [norm_add_sq_real a b, norm_sub_sq_real a b, sq_nonneg ‖a - b‖]
    have hexp : ‖b‖ ^ 2 = ‖α i - g i xStar‖ ^ 2 -
        2 * ⟪g i xStar - α i, fullReweightedMap P g y⟫_ℝ +
        ⟪reweightedBlockMap P g i y, fullReweightedMap P g y⟫_ℝ := by
      dsimp [b]; rw [norm_sub_sq_real, norm_sub_rev (g i xStar) (α i),
        ← norm_reweightedBlockMap_sq_eq_inner P g i y,
        inner_reweightedBlockMap_eq_inner_fullReweightedMap_of_blockProj P g i
          (by rw [blockProj_sub, blockProj_extSupport_grad, hα i]) y]
    rw [hsplit]; dsimp only [a] at h2; linarith
  have hsum_le := mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i) (inv_nonneg.2 (Nat.cast_pos.2 hn).le)
  have hcross1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪g i xStar - α i, fullReweightedMap P g y⟫_ℝ =
      ⟪y, fullReweightedMap P g y⟫_ℝ := by
    rw [← sum_inner, ← real_inner_smul_left, Finset.sum_sub_distrib, smul_sub]; congr 1
  have hcross2 : (n : ℝ)⁻¹ * ∑ i : Fin n,
        ⟪reweightedBlockMap P g i y, fullReweightedMap P g y⟫_ℝ =
      ⟪y, fullReweightedMap P g y⟫_ℝ := by
    rw [← sum_inner, ← real_inner_smul_left, lemma_unbiasedness_map hn P g hcnt y]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_add, mul_sub]
    at hsum_le
  linarith [inner_fullReweightedMap_self_nonneg P g y,
    lemma_l_smooth_ineq hn hf_conv hsmooth x xStar]

/-- **Appendix B, Lemma 9 (Eq. (35), repaired).** -/
theorem lemma_lyapunov_inequality {n p : ℕ} (hn : 0 < n)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ c : ℝ} (hc : 0 ≤ c)
    (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B)
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    {xStar : EuclideanSpace ℝ (Fin p)} (hxStar_dom : blockSepFun P hBlock xStar ≠ ⊤)
    (hxStar_min : IsMinOn (TauCeti.compositeObj (TauCeti.finiteSumObj f) (blockSepFun P hBlock))
      {z | blockSepFun P hBlock z ≠ ⊤} xStar)
    {γ : ℝ≥0} (hγ : 0 < γ) (x : EuclideanSpace ℝ (Fin p)) {α : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα : ∀ i : Fin n, blockProj (extSupport P g i) (α i) = α i) :
    (n : ℝ)⁻¹ * ∑ i : Fin n,
        spsLyapunov c g xStar (spsStep P g hBlock γ i (x, α)).1
          (spsStep P g hBlock γ i (x, α)).2 -
      spsLyapunov c g xStar x α ≤
    -(γ : ℝ) * μ * ‖x - xStar‖ ^ 2 +
      (4 * L * (γ : ℝ) ^ 2 - 2 * (γ : ℝ) + 2 * L * (c / (n : ℝ))) *
        bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
      (2 * (γ : ℝ) ^ 2 - c / (n : ℝ)) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.2 hγ
  have hderiv : ∀ i z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z := fun i ↦ (hsmooth i).hasFDerivAt
  let v := fun i ↦ sparseGradEst P g i x α
  let gm := fun i ↦ sparseGradMapping P g hBlock γ i x (v i)
  let u := fun i ↦ v i - reweightedBlockMap P g i (TauCeti.finiteSumGrad g xStar)
  have hx_pt (i : Fin n) : ‖(spsStep P g hBlock γ i (x, α)).1 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 + (γ : ℝ) ^ 2 * ‖u i‖ ^ 2 - 2 * (γ : ℝ) * ⟪u i, x - xStar⟫_ℝ := by
    rw [spsStep_fst_eq_sub_smul_sparseGradMapping P g hBlock hγ,
      show (x - (γ : ℝ) • gm i) - xStar = (x - xStar) - (γ : ℝ) • gm i by abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hγ_pos.le, real_inner_smul_right,
      real_inner_comm (gm i) (x - xStar)]
    have hmul := mul_le_mul_of_nonneg_left (lemma_gradient_mapping_1 hn P f g hcnt hf_conv hderiv
      hprop hlsc hconv hxStar_dom hxStar_min hγ one_pos i x (v i))
      (by positivity : 0 ≤ 2 * (γ : ℝ))
    linarith [hmul, show 2 * (γ : ℝ) * (-(γ : ℝ) / 2 * (1 - 2) * ‖gm i‖ ^ 2 -
        (γ : ℝ) / (2 * 1) * ‖u i‖ ^ 2 + ⟪u i, x - xStar⟫_ℝ) = (γ : ℝ) ^ 2 * ‖gm i‖ ^ 2 -
      (γ : ℝ) ^ 2 * ‖u i‖ ^ 2 + 2 * (γ : ℝ) * ⟪u i, x - xStar⟫_ℝ by ring]
  have hx_avg1 : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(spsStep P g hBlock γ i (x, α)).1 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 + (γ : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) - 2 * (γ : ℝ) *
        ⟪TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g xStar, x - xStar⟫_ℝ := by
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hx_pt i) (inv_nonneg.2 hn_pos.le)
    have hinner : (n : ℝ)⁻¹ * ∑ i : Fin n, ⟪u i, x - xStar⟫_ℝ =
        ⟪TauCeti.finiteSumGrad g x - TauCeti.finiteSumGrad g xStar, x - xStar⟫_ℝ := by
      simp only [u, v, ← sum_inner, ← real_inner_smul_left, Finset.sum_sub_distrib, smul_sub,
        sparseGradEst_avg_eq hn P g hcnt x α,
        lemma_unbiasedness_map hn P g hcnt (TauCeti.finiteSumGrad g xStar)]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add, mul_sub,
      inv_mul_cancel_left₀ hn0] at hsum
    rw [← hinner]; linarith
  have hnes := lemma_nesterov_ineq (finiteSumObj_hasFDerivAt hderiv) hstrong x xStar
  rw [norm_sub_rev xStar x, ← neg_sub (TauCeti.finiteSumGrad g x) (TauCeti.finiteSumGrad g xStar),
    ← neg_sub x xStar, inner_neg_neg] at hnes
  have hvar := mul_le_mul_of_nonneg_left (lemma_variance hn P hcnt hf_conv hsmooth hα x xStar)
    (sq_nonneg (γ : ℝ))
  have hx_avg : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖(spsStep P g hBlock γ i (x, α)).1 - xStar‖ ^ 2 ≤
      (1 - (γ : ℝ) * μ) * ‖x - xStar‖ ^ 2 + (4 * L * (γ : ℝ) ^ 2 - 2 * (γ : ℝ)) *
        bregmanDivergence (TauCeti.finiteSumObj f) x xStar +
        2 * (γ : ℝ) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left hnes (by positivity : (0 : ℝ) ≤ 2 * γ)]
  have hα_upd (i : Fin n) : ∑ j : Fin n, ‖Function.update α i (g i x) j - g j xStar‖ ^ 2 =
      ‖g i x - g i xStar‖ ^ 2 + (∑ j : Fin n, ‖α j - g j xStar‖ ^ 2) - ‖α i - g i xStar‖ ^ 2 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Function.update_self,
      Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.mem_erase.1 hj).1],
      ← Finset.add_sum_erase Finset.univ (fun j ↦ ‖α j - g j xStar‖ ^ 2) (Finset.mem_univ i)]
    ring
  have hα_avg : (n : ℝ)⁻¹ * ∑ i : Fin n,
        (c / (n : ℝ) * ∑ j : Fin n, ‖(spsStep P g hBlock γ i (x, α)).2 j - g j xStar‖ ^ 2) ≤
      c * (1 - (n : ℝ)⁻¹) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) +
        2 * L * (c / (n : ℝ)) * bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
    have hα_sum : ∑ i : Fin n, ∑ j : Fin n, ‖Function.update α i (g i x) j - g j xStar‖ ^ 2 =
        (∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2) +
          ((n : ℝ) - 1) * ∑ j : Fin n, ‖α j - g j xStar‖ ^ 2 := by
      simp_rw [hα_upd, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    simp only [spsStep_snd, ← Finset.mul_sum, hα_sum]
    have hl := mul_le_mul_of_nonneg_left (lemma_l_smooth_ineq hn hf_conv hsmooth x xStar)
      (div_nonneg hc hn_pos.le)
    rw [show (n : ℝ)⁻¹ * (c / (n : ℝ) * ((∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2) +
          ((n : ℝ) - 1) * ∑ j : Fin n, ‖α j - g j xStar‖ ^ 2)) =
        c * (1 - (n : ℝ)⁻¹) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) +
          c / (n : ℝ) * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2) by
      field_simp [hn0]; ring]; linarith
  simp_rw [spsLyapunov_apply, Finset.sum_add_distrib, mul_add]
  refine (sub_le_sub_right (add_le_add hx_avg hα_avg)
    (‖x - xStar‖ ^ 2 + c / (n : ℝ) * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2)).trans_eq ?_
  ring

/-- **Theorem 1 (§2 / Appendix B).** -/
theorem rates_sparse_saga {n p : ℕ} (hn : 0 < n) (hp : 0 < p)
    (P : Finpartition (Finset.univ : Finset (Fin p))) {L μ a : ℝ} (ha_pos : 0 < a) (ha_le : a ≤ 1)
    (hμ : 0 < μ) (f : Fin n → EuclideanSpace ℝ (Fin p) → ℝ)
    (g : Fin n → EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
    (hf_conv : ∀ i : Fin n, ConvexOn ℝ Set.univ (f i))
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : StrongConvexOn Set.univ μ (TauCeti.finiteSumObj f))
    {hBlock : ∀ B : Finset (Fin p), EuclideanSpace ℝ B → EReal}
    (hprop : ∀ B ∈ P.parts, TauCeti.IsProper (hBlock B))
    (hlsc : ∀ B ∈ P.parts, LowerSemicontinuous (hBlock B))
    (hconv : ∀ B ∈ P.parts, Convex ℝ {q : EuclideanSpace ℝ B × ℝ | hBlock B q.1 ≤ q.2})
    (γNN : ℝ≥0) (hγ : (γNN : ℝ) = a / (5 * L)) (x₀ : EuclideanSpace ℝ (Fin p))
    {α₀ : Fin n → EuclideanSpace ℝ (Fin p)}
    (hα₀ : ∀ i : Fin n, blockProj (extSupport P g i) (α₀ i) = α₀ i) (t : ℕ) :
    let xStar := optMinimizer f (blockSepFun P hBlock)
    let ρ : ℝ := (1 / 5 : ℝ) * min ((n : ℝ)⁻¹) (a / (L / μ))
    ∫ ω, ‖(spsRun P g hBlock γNN x₀ α₀ ω t).1 - xStar‖ ^ 2 ∂(spsMeasure n) ≤
      (1 - ρ) ^ t * (‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2) := by
  intro xStar ρ
  have : Nontrivial (EuclideanSpace ℝ (Fin p)) := ⟨⟨WithLp.toLp 2 (fun _ : Fin p ↦ 1), 0,
    fun h ↦ by have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin p) ↦ z ⟨0, hp⟩) h; simp at h0⟩⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL : 0 < L := hμ.trans_le
    (hstrong.le_of_hasLipschitzGrad (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth))
  have hγ_pos : 0 < γNN := NNReal.coe_pos.1 (by rw [hγ]; positivity)
  have hcnt : ∀ B ∈ P.parts, 0 < blockCount P g B := fun _ hB ↦
    blockCount_pos_of_strongConvex hμ (fun i ↦ (hsmooth i).hasFDerivAt) hstrong hB
  obtain ⟨hxStar_dom, hxStar_min⟩ := optMinimizer_spec
    (existsUnique_opt_minimizer hn hsmooth hμ hstrong (isProper_blockSepFun P hprop)
      (lowerSemicontinuous_blockSepFun P (fun B hB _ ↦ (hprop B hB).ne_bot _) hlsc)
      (convex_epigraph_blockSepFun P (fun B hB _ ↦ (hprop B hB).ne_bot _) hconv)).exists
  let c : ℝ := 3 * (n : ℝ) * (γNN : ℝ) ^ 2; have hc_nn : 0 ≤ c := by positivity
  have hρ_inv : ρ ≤ (1 / 5 : ℝ) * (n : ℝ)⁻¹ :=
    mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
  have hρ_cond : ρ ≤ (1 / 5 : ℝ) * (a / (L / μ)) :=
    mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)
  have h1ρ_nn : 0 ≤ 1 - ρ := by
    have : (n : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hn); linarith
  have hstep (x : EuclideanSpace ℝ (Fin p)) (α : Fin n → EuclideanSpace ℝ (Fin p))
      (hα : ∀ i : Fin n, blockProj (extSupport P g i) (α i) = α i) :
      (n : ℝ)⁻¹ * ∑ i : Fin n, spsLyapunov c g xStar (spsStep P g hBlock γNN i (x, α)).1
          (spsStep P g hBlock γNN i (x, α)).2 ≤ (1 - ρ) * spsLyapunov c g xStar x α := by
    have hlyap := lemma_lyapunov_inequality hn P hc_nn f g hcnt hf_conv hsmooth hstrong
      hprop hlsc hconv hxStar_dom hxStar_min hγ_pos x hα
    have hcn : c / (n : ℝ) = 3 * (γNN : ℝ) ^ 2 := by dsimp [c]; field_simp [hn_pos.ne']
    have hc1 : ρ - (γNN : ℝ) * μ ≤ 0 := by
      have : (γNN : ℝ) * μ = (1 / 5 : ℝ) * (a / (L / μ)) := by
        rw [hγ]; field_simp [hL.ne', hμ.ne']
      linarith
    have hc2 : 4 * L * (γNN : ℝ) ^ 2 - 2 * (γNN : ℝ) + 2 * L * (c / (n : ℝ)) ≤ 0 := by
      rw [hcn, show 4 * L * (γNN : ℝ) ^ 2 - 2 * (γNN : ℝ) + 2 * L * (3 * (γNN : ℝ) ^ 2) =
        2 * (γNN : ℝ) * (5 * L * (γNN : ℝ) - 1) by ring, hγ,
        show 5 * L * (a / (5 * L)) - 1 = a - 1 by field_simp [hL.ne']]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 ha_le)
    have hc3 : 2 * (γNN : ℝ) ^ 2 - c / (n : ℝ) + ρ * c ≤ 0 := by
      have hnρ : (n : ℝ) * ρ ≤ 1 / 5 := by
        have h := mul_le_mul_of_nonneg_left hρ_inv hn_pos.le
        rwa [show (n : ℝ) * ((1 / 5 : ℝ) * (n : ℝ)⁻¹) = 1 / 5 by field_simp [hn_pos.ne']] at h
      rw [show 2 * (γNN : ℝ) ^ 2 - c / (n : ℝ) + ρ * c =
        (γNN : ℝ) ^ 2 * (3 * ((n : ℝ) * ρ) - 1) by rw [hcn]; dsimp [c]; ring]
      exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
    have hB_nn : 0 ≤ bregmanDivergence (TauCeti.finiteSumObj f) x xStar := by
      have := lemma_l_smooth_ineq hn hf_conv hsmooth x xStar
      nlinarith [show 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖g i x - g i xStar‖ ^ 2 by positivity]
    have hH_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2 := by positivity
    have hlyap_eq : spsLyapunov c g xStar x α =
        ‖x - xStar‖ ^ 2 + c * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖α i - g i xStar‖ ^ 2) := by
      rw [spsLyapunov_apply]; ring
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc1 (sq_nonneg ‖x - xStar‖),
      mul_nonpos_of_nonpos_of_nonneg hc2 hB_nn, mul_nonpos_of_nonpos_of_nonneg hc3 hH_nn]
  let Lfn (s : EuclideanSpace ℝ (Fin p) × (Fin n → EuclideanSpace ℝ (Fin p))) : ℝ :=
    spsLyapunov c g xStar s.1 s.2
  let Φ (k : ℕ) : ℝ := ∫ ω, Lfn (spsRun P g hBlock γNN x₀ α₀ ω k) ∂(spsMeasure n)
  have hΦ : ∀ k : ℕ, Φ k ≤ (1 - ρ) ^ k * Lfn (x₀, α₀) := fun k ↦ by
    induction k with
    | zero =>
      dsimp [Φ]; rw [pow_zero, one_mul]
      exact (integral_spsRun_zero hn P g hBlock γNN x₀ α₀ Lfn).le
    | succ m ih =>
      refine le_trans ?_
        ((mul_le_mul_of_nonneg_left ih h1ρ_nn).trans_eq (by rw [pow_succ']; ring))
      dsimp [Φ]; rw [integral_spsRun_succ_eq_avg hn P g hBlock γNN x₀ α₀ Lfn m]
      exact (integral_mono
        (integrable_comp_spsRun hn P g hBlock γNN x₀ α₀
          (fun s ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, Lfn (spsStep P g hBlock γNN i s)) m)
        ((integrable_comp_spsRun hn P g hBlock γNN x₀ α₀ Lfn m).const_mul (1 - ρ))
        fun ω ↦ hstep _ _ (blockProj_spsRun_snd P g hBlock γNN x₀ hα₀ ω m)).trans_eq
          (integral_const_mul _ _)
  have hnorm : ∫ ω, ‖(spsRun P g hBlock γNN x₀ α₀ ω t).1 - xStar‖ ^ 2 ∂(spsMeasure n) ≤ Φ t :=
    integral_mono (integrable_comp_spsRun hn P g hBlock γNN x₀ α₀ (fun s ↦ ‖s.1 - xStar‖ ^ 2) t)
      (integrable_comp_spsRun hn P g hBlock γNN x₀ α₀ Lfn t)
      fun ω ↦ norm_sub_sq_le_spsLyapunov hc_nn g xStar _ _
  have hc_div : c / (n : ℝ) ≤ (5 * L ^ 2)⁻¹ := by
    rw [show c / (n : ℝ) = 3 * a ^ 2 / (25 * L ^ 2) by
      dsimp [c]; rw [hγ]; field_simp [hn_pos.ne', hL.ne']; ring,
      show (5 * L ^ 2)⁻¹ = 5 / (25 * L ^ 2) by field_simp [hL.ne']; ring]
    exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
  have hinit : Lfn (x₀, α₀) ≤
      ‖x₀ - xStar‖ ^ 2 + (5 * L ^ 2)⁻¹ * ∑ i : Fin n, ‖α₀ i - g i xStar‖ ^ 2 := by
    dsimp [Lfn]; rw [spsLyapunov_apply]; linarith [mul_le_mul_of_nonneg_right hc_div
      (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin n) _ ↦ sq_nonneg ‖α₀ i - g i xStar‖)]
  exact hnorm.trans ((hΦ t).trans (mul_le_mul_of_nonneg_left hinit (pow_nonneg h1ρ_nn t)))

end AppendixB

end Papers.arxiv_1707_06468
