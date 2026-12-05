module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shuichi Hirahara, "A Duality Between
   Depth-Three Formulas and Approximation by Depth-Two", arXiv:1705.03588,
   https://arxiv.org/abs/1705.03588. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1705_03588.Duality
public import CslibFrontier.Computability.Circuit.Boolean.Smolensky
public import CslibFrontier.Foundations.Data.BitString.Parity
public import CslibFrontier.Foundations.Data.BitString.Threshold
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.GroupTheory.Perm.Basic
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.AltFormula
import CslibFrontier.Computability.Circuit.Pi
import CslibFrontier.Foundations.Data.BitString.Flip
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Computing Hard Distributions and `AC⁰[p]` One-Sided Correlation (Section 3 & Theorem 2)

Formalizes the symmetry reduction for hard distributions (`Lemma \ref{lemma:symmetric}`,
`Corollary \ref{cor:symmetric}`, `Corollary \ref{cor:hard_dist_of_parity}`), the one-sided-error
correlation bound for `AC⁰[p]` circuits computing parity (`Theorem \ref{thm:worst_to_average}`),
the hardest distribution for monotone CNFs approximating majority
(`Proposition \ref{prob:hardest_for_maj}`), and the hypergraph hitting-set characterization of
`L₃⁺(MAJₙ)` (`Corollary \ref{cor:characterizingmajority}`) from Shuichi Hirahara,
"A Duality Between Depth-Three Formulas and Approximation by Depth-Two" (`arXiv:1705.03588`).
-/

public section

namespace Papers.arxiv_1705_03588

open Finset Cslib Cslib.Logic.PL Cslib.BitString PaperLib.Circuit

/-! ### Lemma `lemma:symmetric`: Group-invariant hard distributions -/

/-- **Lemma 5 (`lemma:symmetric`, general circuit-class form)**: Let `Π` be a subgroup of
`Equiv.Perm (BitString n)` leaving `f` invariant and acting by size-preserving symmetries on
`𝒞.valid f`. Then there exists a `Π`-invariant distribution `μ` on `f⁻¹(1)` attaining
`D_μ^𝒞(f) = D^𝒞(f)`. -/
theorem exists_invariant_hardest_dist {C : Type*} {n : ℕ} {𝒞 : CircuitClass C n}
    {f : BooleanFunction n} (hadm : 𝒞.Admissible f)
    (G : Subgroup (Equiv.Perm (BitString n)))
    (hf : ∀ π ∈ G, ∀ x, f (π x) = f x)
    (h𝒞 : ∀ π ∈ G, ∀ φ ∈ 𝒞.valid f,
      ∃ φπ ∈ 𝒞.valid f, (∀ x, 𝒞.eval φ x = 𝒞.eval φπ (π x)) ∧ 𝒞.size φπ = 𝒞.size φ) :
    ∃ μ : DistOn (ones f),
      (∀ π ∈ G, ∀ x, μ.prob (π x) = μ.prob x) ∧
      𝒞.corrAtDist f μ = 𝒞.maxOneSidedCorr f := by
  classical
  obtain ⟨μStar, hμStar⟩ := hadm.exists_hardest_dist
  have hGpos : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hmem_iff : ∀ (π : G) (x : BitString n), π.1 x ∈ ones f ↔ x ∈ ones f := fun π x ↦ by
    simp only [mem_ones, hf π.1 π.2 x]
  let μ : DistOn (ones f) := {
    prob := fun x ↦ (∑ π : G, μStar.prob (π.1 x)) / (Fintype.card G : ℝ)
    nonneg := fun x ↦ div_nonneg (sum_nonneg fun π _ ↦ μStar.nonneg _) hGpos.le
    zero_of_notMem := fun x hx ↦ by
      have h0 : ∑ π : G, μStar.prob (π.1 x) = 0 := sum_eq_zero fun π _ ↦
        μStar.zero_of_notMem _ (by rwa [hmem_iff π x])
      rw [h0, zero_div]
    sum_eq_one := by
      rw [← sum_div, sum_comm]
      have hinner : ∀ π : G, ∑ x ∈ ones f, μStar.prob (π.1 x) = 1 := fun π ↦ by
        have hbij : ∑ x ∈ ones f, μStar.prob (π.1 x) = ∑ y ∈ ones f, μStar.prob y :=
          sum_nbij (fun x ↦ π.1 x)
            (fun x hx ↦ (hmem_iff π x).mpr hx)
            (fun _ _ _ _ h ↦ π.1.injective h)
            (fun y hy ↦ ⟨π.1.symm y, (hmem_iff π _).mp (by simpa using hy), by simp⟩)
            (fun _ _ ↦ rfl)
        rw [hbij, μStar.sum_eq_one]
      simp only [hinner, sum_const, card_univ, nsmul_eq_mul, mul_one]
      exact div_self hGpos.ne'
  }
  have hinv : ∀ π ∈ G, ∀ x, μ.prob (π x) = μ.prob x := by
    intro π hπ x
    dsimp only [μ]
    congr 1
    let e : G ≃ G := Equiv.mulRight ⟨π, hπ⟩
    exact Fintype.sum_equiv e (fun σ : G ↦ μStar.prob (σ.1 (π x))) (fun τ : G ↦ μStar.prob (τ.1 x))
      fun σ ↦ rfl
  refine ⟨μ, hinv, le_antisymm ?_ (hμStar ▸ hadm.maxOneSidedCorr_le_corrAtDist μ)⟩
  rw [← hμStar]
  refine hadm.corrAtDist_le μ fun φ hφ ↦ ?_
  by_cases hacc : ∃ x, 𝒞.eval φ x = true
  · have hszPos : (0 : ℝ) < (𝒞.size φ : ℝ) :=
      Nat.cast_pos.mpr (hadm.pos_size_of_accepts φ hφ hacc)
    rw [CircuitClass.corrPerSize_eq, div_le_iff₀ hszPos]
    have hprob : μ.probEvent (𝒞.eval φ) =
        (∑ π : G, ∑ x ∈ ones f, if 𝒞.eval φ x = true then μStar.prob (π.1 x) else 0) /
          (Fintype.card G : ℝ) := by
      rw [DistOn.probEvent_eq_sum]
      calc ∑ x ∈ ones f, (if 𝒞.eval φ x = true then μ.prob x else 0)
          = ∑ x ∈ ones f, (∑ π : G, if 𝒞.eval φ x = true then μStar.prob (π.1 x) else 0) /
              (Fintype.card G : ℝ) := sum_congr rfl fun x _ ↦ by
            dsimp only [μ]; split_ifs <;> simp
        _ = (∑ π : G, ∑ x ∈ ones f, if 𝒞.eval φ x = true then μStar.prob (π.1 x) else 0) /
              (Fintype.card G : ℝ) := by rw [← sum_div, sum_comm]
    rw [hprob, div_le_iff₀ hGpos]
    have hterm : ∀ π : G,
        (∑ x ∈ ones f, if 𝒞.eval φ x = true then μStar.prob (π.1 x) else 0) ≤
          𝒞.corrAtDist f μStar * (𝒞.size φ : ℝ) := by
      intro π
      obtain ⟨φπ, hφπ, hevπ, hszπ⟩ := h𝒞 π.1 π.2 φ hφ
      have hrew : (∑ x ∈ ones f, if 𝒞.eval φ x = true then μStar.prob (π.1 x) else 0) =
          μStar.probEvent (𝒞.eval φπ) := by
        rw [DistOn.probEvent_eq_sum]
        refine sum_nbij (fun x ↦ π.1 x)
          (fun x hx ↦ (hmem_iff π x).mpr hx)
          (fun _ _ _ _ h ↦ π.1.injective h)
          (fun y hy ↦ ⟨π.1.symm y, (hmem_iff π _).mp (by simpa using hy), by simp⟩)
          (fun x _ ↦ by rw [hevπ x])
      rw [hrew, ← hszπ]
      have hszπPos : (0 : ℝ) < (𝒞.size φπ : ℝ) := hszπ.symm ▸ hszPos
      have hle := hadm.corrPerSize_le_corrAtDist μStar hφπ
      rw [CircuitClass.corrPerSize_eq] at hle
      exact (div_le_iff₀ hszπPos).mp hle
    calc ∑ π : G, ∑ x ∈ ones f, (if 𝒞.eval φ x = true then μStar.prob (π.1 x) else 0)
        ≤ ∑ _π : G, 𝒞.corrAtDist f μStar * (𝒞.size φ : ℝ) := sum_le_sum fun π _ ↦ hterm π
      _ = (Fintype.card G : ℝ) * (𝒞.corrAtDist f μStar * (𝒞.size φ : ℝ)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
      _ = 𝒞.corrAtDist f μStar * (𝒞.size φ : ℝ) * (Fintype.card G : ℝ) := by ring
  · push Not at hacc
    have h0 : μ.probEvent (𝒞.eval φ) = 0 := by
      rw [μ.probEvent_congr (q := fun _ ↦ false) (fun x _ ↦ Bool.eq_false_iff.mpr (hacc x)),
        DistOn.probEvent_const_false]
    rw [CircuitClass.corrPerSize_eq, h0, zero_div]
    exact hadm.corrAtDist_nonneg μStar

/-- **Lemma 5 (`lemma:symmetric`, CNF form)**: If `G ≤ Equiv.Perm (BitString n)` preserves `f` and
acts by size-preserving maps on `CNF_f`, there is a `G`-invariant hardest distribution `μ` on
`f⁻¹(1)` attaining `D_μ(f) = D(f)`. -/
theorem lemma_symmetric_cnf {n : ℕ} {f : BooleanFunction n} (hpos : 0 < minDepthThreeSize f)
    (G : Subgroup (Equiv.Perm (BitString n)))
    (hf : ∀ π ∈ G, ∀ x, f (π x) = f x)
    (hCNF : ∀ π ∈ G, ∀ φ ∈ (cnfClass n).valid f,
      ∃ φπ ∈ (cnfClass n).valid f, (∀ x, φ.eval x = φπ.eval (π x)) ∧ φπ.length = φ.length) :
    ∃ μ : DistOn (ones f),
      (∀ π ∈ G, ∀ x, μ.prob (π x) = μ.prob x) ∧
      cnfCorrAtDist f μ = cnfCorr f :=
  exists_invariant_hardest_dist (admissible_cnfClass hpos) G hf hCNF

/-! ### Corollary `cor:symmetric`: Symmetric functions have symmetric hard distributions -/

/-- A distribution `μ` on `S ⊆ {0,1}^n` is *symmetric* if `μ.prob x` depends only on `weight x`. -/
def DistOn.IsSymmetric {n : ℕ} {S : Finset (BitString n)} (μ : DistOn S) : Prop :=
  ∀ x y : BitString n, weight x = weight y → μ.prob x = μ.prob y

/-- Two bit strings of equal Hamming weight are related by a coordinate permutation. -/
private theorem exists_perm_comp_eq_of_weight_eq {n : ℕ} {x y : BitString n}
    (h : weight x = weight y) : ∃ σ : Equiv.Perm (Fin n), x ∘ σ = y := by
  classical
  have hT : Fintype.card {i : Fin n // x i = true} = Fintype.card {i : Fin n // y i = true} := by
    rw [← weight_eq_card_subtype, ← weight_eq_card_subtype, h]
  have hF : Fintype.card {i : Fin n // x i = false} = Fintype.card {i : Fin n // y i = false} := by
    rw [Fintype.card_subtype, Fintype.card_subtype,
      card_filter_eq_false_eq_card_sub_weight, card_filter_eq_false_eq_card_sub_weight, h]
  let eT : {i : Fin n // x i = true} ≃ {i : Fin n // y i = true} := Fintype.equivOfCardEq hT
  let eF : {i : Fin n // x i = false} ≃ {i : Fin n // y i = false} := Fintype.equivOfCardEq hF
  let split (z : BitString n) : Fin n ≃ {i : Fin n // z i = true} ⊕ {i : Fin n // z i = false} :=
    { toFun := fun i ↦ if hi : z i = true then Sum.inl ⟨i, hi⟩
        else Sum.inr ⟨i, Bool.eq_false_iff.mpr hi⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun i ↦ by dsimp only; split_ifs <;> rfl
      right_inv := fun s ↦ by rcases s with ⟨i, hi⟩ | ⟨i, hi⟩ <;> simp [hi] }
  let σ : Equiv.Perm (Fin n) := ((split y).trans (eT.symm.sumCongr eF.symm)).trans (split x).symm
  refine ⟨σ, funext fun i ↦ ?_⟩
  change x (σ i) = y i
  by_cases hy : y i = true
  · have hσ : σ i = (eT.symm ⟨i, hy⟩).1 := by simp [σ, split, hy]
    rw [hσ, (eT.symm ⟨i, hy⟩).2, hy]
  · have hyf : y i = false := Bool.eq_false_iff.mpr hy
    have hσ : σ i = (eF.symm ⟨i, hyf⟩).1 := by simp [σ, split, hy]
    rw [hσ, (eF.symm ⟨i, hyf⟩).2, hyf]

/-- Action of a coordinate permutation `σ : Equiv.Perm (Fin n)` on `BitString n`. -/
private def coordPerm {n : ℕ} (σ : Equiv.Perm (Fin n)) : Equiv.Perm (BitString n) where
  toFun x := x ∘ σ
  invFun x := x ∘ σ.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- The subgroup of coordinate permutations inside `Equiv.Perm (BitString n)`. -/
private def coordPermSubgroup (n : ℕ) : Subgroup (Equiv.Perm (BitString n)) where
  carrier := {π | ∃ σ : Equiv.Perm (Fin n), π = coordPerm σ}
  mul_mem' := by
    rintro _ _ ⟨σ, rfl⟩ ⟨τ, rfl⟩
    exact ⟨τ * σ, by ext x i; rfl⟩
  one_mem' := ⟨1, by ext x i; rfl⟩
  inv_mem' := by
    rintro _ ⟨σ, rfl⟩
    exact ⟨σ⁻¹, by ext x i; rfl⟩

/-- **Corollary 6 (`cor:symmetric`, general coordinate-relabeling-closed CNF classes)**: If `f` is
symmetric and `𝒞` is closed under coordinate relabeling, there is a symmetric hardest distribution
`μ` on `f⁻¹(1)`. -/
theorem exists_symmetric_hardest_dist_of_relabel {n : ℕ} {𝒞 : CircuitClass (CNF (Fin n)) n}
    {f : BooleanFunction n} (hadm : 𝒞.Admissible f) (hsym : f.IsSymmetric)
    (heval : ∀ φ, 𝒞.eval φ = fun x ↦ φ.eval x)
    (hsize : ∀ φ, 𝒞.size φ = φ.length)
    (hrel : ∀ (σ : Equiv.Perm (Fin n)) (φ : CNF (Fin n)), φ ∈ 𝒞.mem → φ.relabel σ ∈ 𝒞.mem) :
    ∃ μ : DistOn (ones f), μ.IsSymmetric ∧ 𝒞.corrAtDist f μ = 𝒞.maxOneSidedCorr f := by
  have hfInv : ∀ π ∈ coordPermSubgroup n, ∀ x, f (π x) = f x := by
    rintro _ ⟨σ, rfl⟩ x
    exact hsym _ _ (weight_comp_equiv x σ)
  have h𝒞Inv : ∀ π ∈ coordPermSubgroup n, ∀ φ ∈ 𝒞.valid f,
      ∃ φπ ∈ 𝒞.valid f, (∀ x, 𝒞.eval φ x = 𝒞.eval φπ (π x)) ∧ 𝒞.size φπ = 𝒞.size φ := by
    rintro _ ⟨σ, rfl⟩ φ ⟨hmem, hsub⟩
    refine ⟨φ.relabel σ.symm, ⟨hrel σ.symm φ hmem, fun y hy ↦ ?_⟩, ?_, ?_⟩
    · rw [heval] at hy
      dsimp only at hy
      rw [CNF.eval_relabel] at hy
      have h1 : f (y ∘ σ.symm) = true := hsub (y ∘ σ.symm) (by simpa [heval] using hy)
      rwa [hsym (y ∘ σ.symm) y (weight_comp_equiv y σ.symm)] at h1
    · intro x
      simp only [heval, coordPerm, Equiv.coe_fn_mk, CNF.eval_relabel]
      congr 1
      funext i
      simp
    · simp [hsize, CNF.relabel]
  obtain ⟨μ, hinv, hcorr⟩ := exists_invariant_hardest_dist hadm (coordPermSubgroup n) hfInv h𝒞Inv
  refine ⟨μ, fun x y hxy ↦ ?_, hcorr⟩
  obtain ⟨σ, hσ⟩ := exists_perm_comp_eq_of_weight_eq hxy
  have := hinv (coordPerm σ) ⟨σ, rfl⟩ x
  simpa [coordPerm, hσ] using this.symm

/-- **Corollary 6 (`cor:symmetric`)**: If `f : {0,1}^n → {0,1}` is symmetric with `L₃(f) > 0`,
there exists a symmetric distribution `μ` on `f⁻¹(1)` attaining `D(f) = D_μ(f)`. -/
theorem cor_symmetric_cnf {n : ℕ} {f : BooleanFunction n} (hpos : 0 < minDepthThreeSize f)
    (hsym : f.IsSymmetric) :
    ∃ μ : DistOn (ones f), μ.IsSymmetric ∧ cnfCorrAtDist f μ = cnfCorr f :=
  exists_symmetric_hardest_dist_of_relabel (admissible_cnfClass hpos) hsym
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ _ ↦ trivial)

/-- Monotone counterpart of Corollary 6 (`cor:symmetric`): if `f` is monotone and symmetric with
`L₃⁺(f) > 0`, there is a symmetric distribution `μ` on `f⁻¹(1)` attaining `D⁺(f) = D_μ⁺(f)`. -/
theorem cor_symmetric_monotone_cnf {n : ℕ} {f : BooleanFunction n} (hf : Monotone f)
    (hpos : 0 < minMonotoneDepthThreeSize f) (hsym : f.IsSymmetric) :
    ∃ μ : DistOn (ones f), μ.IsSymmetric ∧ monotoneCnfCorrAtDist f μ = monotoneCnfCorr f :=
  exists_symmetric_hardest_dist_of_relabel (admissible_monotoneCnfClass hf hpos) hsym
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun σ _ hmono ↦ hmono.relabel σ)

/-! ### Corollary `cor:hard_dist_of_parity`: Uniform distribution on `PARITY_n⁻¹(1)` -/

/-- `ones (parity n)` is nonempty whenever `1 ≤ n`. -/
theorem ones_parity_nonempty {n : ℕ} (hn : 1 ≤ n) : (ones (parity n)).Nonempty := by
  have hcard : #(ones (parity n)) = 2 ^ (n - 1) := by
    simpa [ones_eq_filter] using card_filter_parity_eq_true hn
  exact card_pos.mp (hcard ▸ by positivity)

private theorem parity_add {n : ℕ} (x y : BitString n) :
    parity n (x + y) = (parity n x ^^ parity n y) :=
  parityOn_add univ x y

private theorem parity_const_false (n : ℕ) : parity n (fun _ ↦ false) = false := by
  change parityOn univ (fun _ : Fin n ↦ false) = false
  rw [parityOn_eq_sum]
  simp only [← Bool.zero_eq_false, sum_const_zero]

/-- `minDepthThreeSize (parity n) > 0` whenever `1 ≤ n`. -/
theorem minDepthThreeSize_parity_pos {n : ℕ} (hn : 1 ≤ n) : 0 < minDepthThreeSize (parity n) := by
  rw [minDepthThreeSize_pos_iff]
  refine ⟨?_, ⟨fun _ ↦ false, parity_const_false n⟩⟩
  obtain ⟨x, hx⟩ := ones_parity_nonempty hn
  exact ⟨x, mem_ones.mp hx⟩

/-- Flip polarities of literals in a clause according to mask `a : BitString n`. -/
private def flipClause {n : ℕ} (a : BitString n) (c : Clause (Fin n)) : Clause (Fin n) :=
  c.map fun l ↦ (l.1, l.2 ^^ a l.1)

/-- Flip polarities of literals in a CNF formula according to mask `a : BitString n`. -/
private def flipCNF {n : ℕ} (a : BitString n) (φ : CNF (Fin n)) : CNF (Fin n) :=
  φ.map (flipClause a)

private theorem eval_flipClause {n : ℕ} (a x : BitString n) (c : Clause (Fin n)) :
    (flipClause a c).eval (x + a) = c.eval x := by
  rw [Bool.eq_iff_iff, Clause.eval_eq_true_iff, Clause.eval_eq_true_iff]
  simp only [flipClause, List.mem_map]
  constructor
  · rintro ⟨_, ⟨⟨i, b⟩, hl, rfl⟩, heq⟩
    refine ⟨(i, b), hl, ?_⟩
    change (x i ^^ a i) = (b ^^ a i) at heq
    cases hxi : x i <;> cases hai : a i <;> cases b <;> simp_all
  · rintro ⟨⟨i, b⟩, hl, heq⟩
    exact ⟨(i, b ^^ a i), ⟨(i, b), hl, rfl⟩, by change (x i ^^ a i) = (b ^^ a i); rw [heq]⟩

private theorem eval_flipCNF {n : ℕ} (a x : BitString n) (φ : CNF (Fin n)) :
    (flipCNF a φ).eval (x + a) = φ.eval x := by
  rw [Bool.eq_iff_iff, CNF.eval_eq_true_iff, CNF.eval_eq_true_iff]
  simp only [flipCNF, List.mem_map]
  exact ⟨fun h c hc ↦ (eval_flipClause a x c) ▸ h _ ⟨c, hc, rfl⟩,
    fun h _ ⟨c, hc, hEq⟩ ↦ hEq ▸ (eval_flipClause a x c).trans (h c hc)⟩

/-- Translation by a bit string `a` as a permutation of `BitString n`. -/
private def addMaskPerm {n : ℕ} (a : BitString n) : Equiv.Perm (BitString n) where
  toFun x := x + a
  invFun x := x + a
  left_inv x := by funext i; change ((x i ^^ a i) ^^ a i) = x i; cases x i <;> cases a i <;> rfl
  right_inv x := by funext i; change ((x i ^^ a i) ^^ a i) = x i; cases x i <;> cases a i <;> rfl

/-- The subgroup of even-parity bit-flip translations on `BitString n`. -/
private def evenFlipSubgroup (n : ℕ) : Subgroup (Equiv.Perm (BitString n)) where
  carrier := {π | ∃ a : BitString n, parity n a = false ∧ π = addMaskPerm a}
  mul_mem' := by
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    refine ⟨b + a, ?_, ?_⟩
    · rw [parity_add, hb, ha]; rfl
    · ext x i; change ((x i ^^ b i) ^^ a i) = (x i ^^ (b i ^^ a i))
      cases x i <;> cases a i <;> cases b i <;> rfl
  one_mem' := ⟨fun _ ↦ false, parity_const_false n, by
    ext x i; change x i = (x i ^^ false); simp⟩
  inv_mem' := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨a, ha, by ext x i; rfl⟩

/-- **Corollary 7 (`cor:hard_dist_of_parity`)**: For `n ≥ 1`, let `μ` be the uniform distribution
on `PARITY_n⁻¹(1)`. Then `D(PARITY_n) = D_μ(PARITY_n)`. -/
theorem cor_hard_dist_of_parity {n : ℕ} (hn : 1 ≤ n) :
    cnfCorr (parity n) = cnfCorrAtDist (parity n) (DistOn.uniform (ones_parity_nonempty hn)) := by
  have hpos := minDepthThreeSize_parity_pos hn
  have hfInv : ∀ π ∈ evenFlipSubgroup n, ∀ x, parity n (π x) = parity n x := by
    rintro _ ⟨a, ha, rfl⟩ x
    change parity n (x + a) = parity n x
    rw [parity_add, ha, Bool.xor_false]
  have hCNFInv : ∀ π ∈ evenFlipSubgroup n, ∀ φ ∈ (cnfClass n).valid (parity n),
      ∃ φπ ∈ (cnfClass n).valid (parity n),
        (∀ x, φ.eval x = φπ.eval (π x)) ∧ φπ.length = φ.length := by
    rintro _ ⟨a, ha, rfl⟩ φ ⟨_, hsub⟩
    refine ⟨flipCNF a φ, ⟨trivial, fun y hy ↦ ?_⟩, fun x ↦ (eval_flipCNF a x φ).symm,
      List.length_map _⟩
    have hy' : φ.eval (y + a) = true := by
      have := eval_flipCNF a (y + a) φ
      have hya : y + a + a = y := (addMaskPerm a).left_inv y
      rw [hya] at this
      exact this.symm.trans hy
    have hpy : parity n (y + a) = true := hsub (y + a) hy'
    rw [parity_add, ha, Bool.xor_false] at hpy
    exact hpy
  obtain ⟨μ, hinv, hcorr⟩ := lemma_symmetric_cnf hpos (evenFlipSubgroup n) hfInv hCNFInv
  have hμeq : μ = DistOn.uniform (ones_parity_nonempty hn) := by
    have hneP := ones_parity_nonempty hn
    obtain ⟨x₀, hx₀⟩ := hneP
    have hconst : ∀ x ∈ ones (parity n), μ.prob x = μ.prob x₀ := by
      intro x hx
      let a : BitString n := x + x₀
      have ha : parity n a = false := by
        rw [parity_add, mem_ones.mp hx, mem_ones.mp hx₀]; rfl
      have hxa : x + a = x₀ := by
        funext i; change (x i ^^ (x i ^^ x₀ i)) = x₀ i; cases x i <;> cases x₀ i <;> rfl
      simpa [addMaskPerm, hxa] using (hinv (addMaskPerm a) ⟨a, ha, rfl⟩ x).symm
    have hval : μ.prob x₀ = 1 / ((ones (parity n)).card : ℝ) := by
      have hsum := μ.sum_eq_one
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul] at hsum
      have hne : ((ones (parity n)).card : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ones_parity_nonempty hn).card_pos.ne'
      field_simp; linarith
    ext x
    by_cases hx : x ∈ ones (parity n)
    · rw [hconst x hx, hval, DistOn.uniform_prob_of_mem (ones_parity_nonempty hn) hx]
    · rw [μ.zero_of_notMem x hx, (DistOn.uniform (ones_parity_nonempty hn)).zero_of_notMem x hx]
  rw [← hμeq, hcorr]

/-! ### Theorem `thm:worst_to_average`: `AC⁰[p]` one-sided correlation bound with parity -/

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Shift the inputs of an `AC⁰[p]` circuit by a bit mask `a : BitString n`, wiring each input
wire `i` to the positive or negated literal according to `a i`. -/
private def shiftAC0ModCircuit {n : ℕ} (a : BitString n)
    (C : Circuit Unbounded.extSignature n 1) : Circuit Unbounded.extSignature (n + n) 1 :=
  C.comp (Circuit.wiring Unbounded.extSignature fun i : Fin n ↦
    if a i then Fin.natAdd n i else Fin.castAdd n i)

open Cslib.Circuits Cslib.Circuits.Boolean in
private theorem eval_shiftAC0ModCircuit {p n : ℕ} (a x : BitString n)
    (C : Circuit Unbounded.extSignature n 1) :
    (shiftAC0ModCircuit a C).eval (Unbounded.extInterpretation (modGate p))
      (AltFormula.literals x) 0 =
      C.eval (Unbounded.extInterpretation (modGate p)) (x + a) 0 := by
  simp only [shiftAC0ModCircuit, Circuit.eval_comp, Circuit.eval_wiring]
  congr 1
  funext i
  change AltFormula.literals x (if a i then Fin.natAdd n i else Fin.castAdd n i) = (x i ^^ a i)
  cases hai : a i
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.xor_false, AltFormula.literals, Fin.append_left]
  · simp only [↓reduceIte, Bool.xor_true, AltFormula.literals, Fin.append_right]

open Cslib.Circuits Cslib.Circuits.Boolean in
private theorem size_shiftAC0ModCircuit {n : ℕ} (a : BitString n)
    (C : Circuit Unbounded.extSignature n 1) :
    (shiftAC0ModCircuit a C).size = C.size := by
  simp [shiftAC0ModCircuit]

open Cslib.Circuits Cslib.Circuits.Boolean in
private theorem depth_shiftAC0ModCircuit_le {n : ℕ} (a : BitString n)
    (C : Circuit Unbounded.extSignature n 1) :
    (shiftAC0ModCircuit a C).depth ≤ C.depth := by
  simpa [shiftAC0ModCircuit] using
    Circuit.depth_comp_le C (Circuit.wiring Unbounded.extSignature fun i : Fin n ↦
      if a i then Fin.natAdd n i else Fin.castAdd n i)

open Cslib.Circuits Cslib.Circuits.Boolean in
/-- Combine `m` shifted copies of `C` with a single top unbounded `OR` gate and shared negated
input wires, producing an `AC⁰[p]` circuit of depth `≤ C.depth + 2` and size
`≤ m * C.size + n + 1`. -/
private def orShiftAC0ModCircuit {n m : ℕ} (masks : Fin m → BitString n)
    (C : Circuit Unbounded.extSignature n 1) : Circuit Unbounded.extSignature n 1 :=
  let litCirc : Circuit Unbounded.extSignature n (n + n) :=
    (AltFormula.literalsCircuit n).mapOp Unbounded.toExt
  let body : Circuit Unbounded.extSignature (n + n) m :=
    Circuit.pi fun j : Fin m ↦ shiftAC0ModCircuit (masks j) C
  let topOr : Circuit Unbounded.extSignature m 1 :=
    Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or m)) id
  (topOr.comp body).comp litCirc

open Cslib.Circuits Cslib.Circuits.Boolean in
private theorem eval_orShiftAC0ModCircuit {p n m : ℕ} (masks : Fin m → BitString n)
    (C : Circuit Unbounded.extSignature n 1) (x : BitString n) :
    (orShiftAC0ModCircuit masks C).eval (Unbounded.extInterpretation (modGate p)) x 0 =
      decide (∃ j : Fin m,
        C.eval (Unbounded.extInterpretation (modGate p)) (x + masks j) 0 = true) := by
  simp only [orShiftAC0ModCircuit, Circuit.eval_comp, Circuit.eval_oneGate, Circuit.eval_pi,
    Circuit.eval_mapOp (I := Unbounded.interpretation), AltFormula.eval_literalsCircuit,
    Unbounded.extInterpretation_ac, Unbounded.interpretation_or, id_eq]
  congr 1
  simp only [eval_shiftAC0ModCircuit]

open Cslib.Circuits Cslib.Circuits.Boolean in
private theorem size_orShiftAC0ModCircuit {n m : ℕ} (masks : Fin m → BitString n)
    (C : Circuit Unbounded.extSignature n 1) :
    (orShiftAC0ModCircuit masks C).size = 1 + m * C.size + n := by
  simp only [orShiftAC0ModCircuit, Circuit.size_comp, Circuit.size_oneGate, Circuit.size_pi,
    Circuit.size_mapOp, AltFormula.size_literalsCircuit, size_shiftAC0ModCircuit, sum_const,
    card_univ, Fintype.card_fin, smul_eq_mul]
  ring

open Cslib.Circuits Cslib.Circuits.Boolean in
private theorem depth_orShiftAC0ModCircuit_le {n m : ℕ} (masks : Fin m → BitString n)
    (C : Circuit Unbounded.extSignature n 1) :
    (orShiftAC0ModCircuit masks C).depth ≤ C.depth + 2 := by
  have h1 : ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or m)) id).comp
      (Circuit.pi fun j : Fin m ↦ shiftAC0ModCircuit (masks j) C)).depth ≤
      (Circuit.pi fun j : Fin m ↦ shiftAC0ModCircuit (masks j) C).depth + 1 := by
    have := Circuit.depth_comp_le
      (Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or m)) id)
      (Circuit.pi fun j : Fin m ↦ shiftAC0ModCircuit (masks j) C)
    simp only [Circuit.depth_oneGate] at this
    omega
  have hpi : (Circuit.pi fun j : Fin m ↦ shiftAC0ModCircuit (masks j) C).depth ≤ C.depth :=
    Circuit.depth_pi_le _ fun j ↦ depth_shiftAC0ModCircuit_le (masks j) C
  have hlit : ((AltFormula.literalsCircuit n).mapOp Unbounded.toExt).depth ≤ 1 := by
    rw [Circuit.depth_mapOp]
    exact AltFormula.depth_literalsCircuit_le n
  have htot := Circuit.depth_comp_le
    ((Circuit.oneGate (σ := Unbounded.extSignature) (.ac (.or m)) id).comp
      (Circuit.pi fun j : Fin m ↦ shiftAC0ModCircuit (masks j) C))
    ((AltFormula.literalsCircuit n).mapOp Unbounded.toExt)
  dsimp only [orShiftAC0ModCircuit]
  omega

/-- Greedy averaging covering step on `PARITY_n⁻¹(1)` by even-parity shifts of a subset `S`. -/
private theorem exists_even_shift_covering_fraction {n : ℕ} (hn : 1 ≤ n)
    {S R : Finset (BitString n)} (hS : S ⊆ ones (parity n)) (hR : R ⊆ ones (parity n)) :
    ∃ a : BitString n, parity n a = false ∧
      #S * #R ≤ 2 ^ (n - 1) * #(R.filter fun x ↦ x + a ∈ S) := by
  classical
  let E : Finset (BitString n) := univ.filter fun a : BitString n ↦ parity n a = false
  have hEcard : #E = 2 ^ (n - 1) := card_filter_parity_eq_false hn
  have hEne : E.Nonempty := card_pos.mp (hEcard ▸ by positivity)
  have hdouble : ∑ a ∈ E, #(R.filter fun x ↦ x + a ∈ S) = #S * #R := by
    calc ∑ a ∈ E, #(R.filter fun x ↦ x + a ∈ S)
        = ∑ a ∈ E, ∑ x ∈ R, (if x + a ∈ S then 1 else 0) :=
          sum_congr rfl fun a _ ↦ by rw [card_eq_sum_ones, sum_filter]
      _ = ∑ x ∈ R, ∑ a ∈ E, (if x + a ∈ S then 1 else 0) := sum_comm
      _ = ∑ x ∈ R, #S := by
          refine sum_congr rfl fun x hx ↦ ?_
          have hpx : parity n x = true := mem_ones.mp (hR hx)
          rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
          have hinv (b : BitString n) : x + (x + b) = b := by
            funext i; change (x i ^^ (x i ^^ b i)) = b i; cases x i <;> cases b i <;> rfl
          refine card_nbij (fun a ↦ x + a) (fun _ ha ↦ (mem_filter.mp ha).2)
            (fun a₁ _ a₂ _ h ↦ by simpa [hinv] using congrArg (x + ·) h) ?_
          intro s hs
          refine ⟨x + s, mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩, hinv s⟩
          · rw [parity_add, hpx, mem_ones.mp (hS hs)]; rfl
          · rwa [hinv s]
      _ = #R * #S := by rw [sum_const, smul_eq_mul]
      _ = #S * #R := mul_comm _ _
  obtain ⟨a, haE, hmax⟩ := E.exists_max_image (fun a ↦ #(R.filter fun x ↦ x + a ∈ S)) hEne
  refine ⟨a, (mem_filter.mp haE).2, ?_⟩
  have hle : ∑ b ∈ E, #(R.filter fun x ↦ x + b ∈ S) ≤ #E * #(R.filter fun x ↦ x + a ∈ S) :=
    (sum_le_sum fun b hb ↦ hmax b hb).trans_eq (by rw [sum_const, smul_eq_mul])
  rwa [hdouble, hEcard] at hle

/-- Covering `PARITY_n⁻¹(1)` by at most `m` even-parity shifts of `S` whenever
`2^(n-1) * (1 - |S| / 2^(n-1))^m < 1`. -/
private theorem exists_even_shift_cover {n : ℕ} (hn : 1 ≤ n)
    {S : Finset (BitString n)} (hS : S ⊆ ones (parity n)) (hSne : S.Nonempty) :
    ∃ (m : ℕ) (masks : Fin m → BitString n),
      (∀ j, parity n (masks j) = false) ∧
      (∀ x ∈ ones (parity n), ∃ j : Fin m, x + masks j ∈ S) ∧
      (m : ℝ) ≤ (n : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ)) + 1 := by
  classical
  have hPcard : #(ones (parity n)) = 2 ^ (n - 1) := by
    simpa [ones_eq_filter] using card_filter_parity_eq_true hn
  have hPpos : (0 : ℝ) < (2 ^ (n - 1) : ℝ) := by positivity
  have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  set q : ℝ := (#S : ℝ) / (2 ^ (n - 1) : ℝ)
  have hqpos : 0 < q := div_pos hSpos hPpos
  have hqle1 : q ≤ 1 := by
    rw [div_le_one hPpos]
    exact_mod_cast (card_le_card hS).trans_eq hPcard
  -- Iteratively pick shifts reducing the uncovered set `R` by a factor `≤ 1 - q`.
  have hstep : ∀ k : ℕ, ∃ (masks : Fin k → BitString n),
      (∀ j, parity n (masks j) = false) ∧
      (#((ones (parity n)).filter fun x ↦ ∀ j : Fin k, x + masks j ∉ S) : ℝ) ≤
        (2 ^ (n - 1) : ℝ) * (1 - q) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨Fin.elim0, fun j ↦ j.elim0, ?_⟩
      simp [hPcard]
    | succ k ih =>
      obtain ⟨masks, hpar, hcard⟩ := ih
      set R : Finset (BitString n) := (ones (parity n)).filter fun x ↦ ∀ j : Fin k, x + masks j ∉ S
      have hRsub : R ⊆ ones (parity n) := filter_subset _ _
      obtain ⟨a, ha, hcov⟩ := exists_even_shift_covering_fraction hn hS hRsub
      let masks' : Fin (k + 1) → BitString n := Fin.snoc (α := fun _ ↦ BitString n) masks a
      refine ⟨masks', fun j ↦ by
        induction j using Fin.lastCases with
        | last => simpa [masks'] using ha
        | cast i => simpa [masks'] using hpar i, ?_⟩
      have hfiltEq : ((ones (parity n)).filter fun x ↦ ∀ j : Fin (k + 1), x + masks' j ∉ S) =
          R.filter fun x ↦ x + a ∉ S := by
        ext x
        simp only [R, masks', mem_filter, and_assoc]
        refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc,
          by simpa using h (Fin.last k)⟩, fun ⟨h1, h2⟩ j ↦ by
          induction j using Fin.lastCases with
          | last => simpa using h2
          | cast i => simpa using h1 i⟩
      rw [hfiltEq]
      have hsplit : #(R.filter fun x ↦ x + a ∈ S) + #(R.filter fun x ↦ x + a ∉ S) = #R :=
        card_filter_add_card_filter_not _
      have hcovR : q * (#R : ℝ) ≤ (#(R.filter fun x ↦ x + a ∈ S) : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hPpos]
        exact_mod_cast hcov.trans_eq (mul_comm _ _)
      have hrem : (#(R.filter fun x ↦ x + a ∉ S) : ℝ) ≤ (#R : ℝ) * (1 - q) := by
        have hsplitR : (#(R.filter fun x ↦ x + a ∈ S) : ℝ) +
            (#(R.filter fun x ↦ x + a ∉ S) : ℝ) = (#R : ℝ) := by exact_mod_cast hsplit
        linarith
      calc (#(R.filter fun x ↦ x + a ∉ S) : ℝ)
          ≤ (#R : ℝ) * (1 - q) := hrem
        _ ≤ ((2 ^ (n - 1) : ℝ) * (1 - q) ^ k) * (1 - q) :=
            mul_le_mul_of_nonneg_right hcard (by linarith)
        _ = (2 ^ (n - 1) : ℝ) * (1 - q) ^ (k + 1) := by rw [pow_succ]; ring
  let m : ℕ := Nat.ceil ((n : ℝ) / q)
  obtain ⟨masks, hpar, hcard⟩ := hstep m
  have hmge : (n : ℝ) / q ≤ (m : ℝ) := Nat.le_ceil _
  have hmle : (m : ℝ) ≤ (n : ℝ) / q + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hqm : (n : ℝ) ≤ q * (m : ℝ) := (div_le_iff₀ hqpos).mp hmge |>.trans_eq (mul_comm _ _)
  have hlt1 : (2 ^ (n - 1) : ℝ) * (1 - q) ^ m < 1 := by
    have h1 : (1 - q) ^ m ≤ Real.exp (-q * (m : ℝ)) := by
      calc (1 - q) ^ m ≤ (Real.exp (-q)) ^ m :=
            pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp (-q)]) m
        _ = Real.exp ((m : ℝ) * (-q)) := (Real.exp_nat_mul (-q) m).symm
        _ = Real.exp (-q * (m : ℝ)) := by ring_nf
    have h2 : Real.exp (-q * (m : ℝ)) ≤ Real.exp (-(n : ℝ)) :=
      Real.exp_le_exp.mpr (by linarith)
    have h2ltE : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : (2 : ℝ) ^ (n - 1) < Real.exp (n : ℝ) := by
      calc (2 : ℝ) ^ (n - 1) ≤ (2 : ℝ) ^ n := pow_le_pow_right₀ (by norm_num) (Nat.sub_le n 1)
        _ < (Real.exp 1) ^ n := pow_lt_pow_left₀ h2ltE (by norm_num) (by omega)
        _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]
    have h3 : (2 ^ (n - 1) : ℝ) * Real.exp (-(n : ℝ)) < 1 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
      exact hpow
    calc (2 ^ (n - 1) : ℝ) * (1 - q) ^ m
        ≤ (2 ^ (n - 1) : ℝ) * Real.exp (-(n : ℝ)) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) hPpos.le
      _ < 1 := h3
  have hempty : ((ones (parity n)).filter fun x ↦ ∀ j : Fin m, x + masks j ∉ S) = ∅ := by
    rw [← card_eq_zero]
    have hlt : (#((ones (parity n)).filter fun x ↦ ∀ j : Fin m, x + masks j ∉ S) : ℝ) < 1 :=
      lt_of_le_of_lt hcard hlt1
    have hnat : #((ones (parity n)).filter fun x ↦ ∀ j : Fin m, x + masks j ∉ S) < 1 := by
      exact_mod_cast hlt
    omega
  refine ⟨m, masks, hpar, ?_, ?_⟩
  · intro x hx
    by_contra hno
    push Not at hno
    have hmem : x ∈ (ones (parity n)).filter fun x ↦ ∀ j : Fin m, x + masks j ∉ S :=
      mem_filter.mpr ⟨hx, hno⟩
    rw [hempty] at hmem
    exact notMem_empty _ hmem
  · simpa [q, div_div_eq_mul_div, mul_div_assoc] using hmle

/-- Any zero-gate `AC⁰[p]` circuit is a projection and cannot be `≤ PARITY_n` for `n ≥ 2`. -/
private theorem size_pos_of_oneSidedSub_parity {p d n : ℕ} (hn : 2 ≤ n)
    {C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature n 1}
    (hsub : OneSidedSub (ac0ModClass p d n |>.eval C) (parity n)) :
    0 < C.size := by
  by_contra hle
  have hsz0 : C.size = 0 := Nat.eq_zero_of_le_zero (not_lt.mp hle)
  have hwire : ∃ i : Fin n, ∀ x : BitString n,
      (ac0ModClass p d n |>.eval C) x = x i := by
    cases h0 : C.outputs 0 with
    | input i =>
      refine ⟨i, fun x ↦ ?_⟩
      rw [ac0ModClass_eval]
      simp [Cslib.Circuits.Circuit.eval, h0]
    | gate j => exact Fin.elim0 (hsz0 ▸ j)
  obtain ⟨i, hi⟩ := hwire
  -- Pick another coordinate `j ≠ i` and set `x` to have weight `2` (even parity, `x i = true`).
  obtain ⟨j, hji⟩ : ∃ j : Fin n, j ≠ i :=
    if h0 : i = ⟨0, by omega⟩ then ⟨⟨1, by omega⟩, fun h ↦ by simp [h0] at h⟩
    else ⟨⟨0, by omega⟩, Ne.symm h0⟩
  let x : BitString n := fun k ↦ decide (k = i ∨ k = j)
  have hCx : (ac0ModClass p d n |>.eval C) x = true := by rw [hi x]; simp [x]
  have hpx : parity n x = false := by
    have h1 : x = (fun k ↦ decide (k = i)) + (fun k ↦ decide (k = j)) := by
      funext k; change decide (k = i ∨ k = j) = (decide (k = i) ^^ decide (k = j))
      by_cases hki : k = i
      · subst hki; simp [hji.symm]
      · by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
    have hsingle (v : Fin n) : parity n (fun k ↦ decide (k = v)) = true := by
      change parityOn univ (fun k : Fin n ↦ decide (k = v)) = true
      rw [parityOn_eq_xor_erase (mem_univ v),
        parityOn_congr (y := fun _ ↦ false) (fun k hk ↦ by simp [(mem_erase.mp hk).1]),
        parityOn_eq_sum]
      simp only [← Bool.zero_eq_false, sum_const_zero, decide_true]; rfl
    rw [h1, parity_add, hsingle i, hsingle j]; rfl
  exact Bool.noConfusion ((hsub x hCx).symm.trans hpx)

/-- **Theorem 2 (`thm:worst_to_average`)**: For any odd prime `p` and depth `d`, there exist
universal constants `c > 0` and `N₀` (depending only on `p` and `d`) such that for every `n ≥ N₀`
and every `AC⁰[p]` circuit `C` of depth at most `d` with `C⁻¹(1) ⊆ PARITY_n⁻¹(1)`,
`Pr_{x ∼ {0,1}^n}[C(x) = PARITY_n(x)] ≤ 1/2 + |C| · 2^{-n^{c / (d + 1)}}`. -/
theorem ac0Mod_oneSided_parity_correlation (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (d : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      ∀ C : Cslib.Circuits.Circuit Cslib.Circuits.Boolean.Unbounded.extSignature n 1,
        C.depth ≤ d →
        OneSidedSub (ac0ModClass p d n |>.eval C) (parity n) →
        ((univ.filter fun x : BitString n ↦
            (ac0ModClass p d n |>.eval C) x = parity n x).card : ℝ) / (2 ^ n : ℝ) ≤
          1 / 2 + (C.size : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ (c / ((d : ℝ) + 1))) := by
  classical
  have hp_ge3 : 3 ≤ p := by
    have hprime := (Fact.out : p.Prime)
    have h2le := hprime.two_le
    omega
  -- Choose `c = 1 / (8 * (d + 2))` so `c / (d + 1) ≤ 1 / (4 * (d + 2))` and we have plenty of
  -- slack.
  let α : ℝ := 1 / (4 * ((d : ℝ) + 2))
  have hαpos : 0 < α := by positivity
  let c : ℝ := ((d : ℝ) + 1) / (4 * ((d : ℝ) + 2))
  have hcpos : 0 < c := by positivity
  have hcα : c / ((d : ℝ) + 1) = α := by
    dsimp only [c, α]
    field_simp
  -- For sufficiently large `n`, pick `ℓ = ⌊ n^(1/(3*(d+2))) ⌋`, satisfying Smolensky's
  -- `100 * (((p - 1) * ℓ)^(d + 2) + 1)^2 ≤ n + 1` and `2^ℓ ≥ 10 * (n + 1)^2 * 2^(n^α)`.
  let β : ℝ := 1 / (3 * ((d : ℝ) + 2))
  have hβpos : 0 < β := by positivity
  have hαltβ : α < β := by
    dsimp only [α, β]
    gcongr
    linarith
  -- Find `N₁` so `100 * (((p - 1) * n^β)^(d + 2) + 1)^2 ≤ n + 1` and `1 ≤ ⌊n^β⌋`.
  have h1_ev : ∀ᶠ n : ℕ in Filter.atTop,
      1 ≤ Nat.floor ((n : ℝ) ^ β) ∧
      100 * (((p - 1) * Nat.floor ((n : ℝ) ^ β)) ^ (d + 2) + 1) ^ 2 ≤ n + 1 := by
    have hgrow : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hβpos).comp tendsto_natCast_atTop_atTop
    have hratio : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 : ℝ) / 3)) Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    have hsmall : Filter.Tendsto
        (fun n : ℕ ↦ (100 : ℝ) * (((p - 1 : ℝ) * (n : ℝ) ^ β) ^ (d + 2) + 1) ^ 2 / (n : ℝ))
        Filter.atTop (nhds 0) := by
      have hpow : ∀ n : ℕ, 1 ≤ n →
          ((n : ℝ) ^ β) ^ (d + 2) = (n : ℝ) ^ ((1 : ℝ) / 3) := fun n hn ↦ by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg n)]
        congr 1
        dsimp only [β]
        push_cast
        field_simp
      have hdom : Filter.Tendsto
          (fun n : ℕ ↦ (100 : ℝ) * ((p : ℝ) ^ (d + 2) + 1) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)))
          Filter.atTop (nhds 0) := by
        simpa only [Function.comp_def, mul_zero] using
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp
            tendsto_natCast_atTop_atTop).const_mul ((100 : ℝ) * ((p : ℝ) ^ (d + 2) + 1) ^ 2)
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnPos : (0 : ℝ) < (n : ℝ) := by linarith
      rw [Real.norm_of_nonneg (by positivity), mul_pow, hpow n hn]
      have h1le : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 3) := Real.one_le_rpow hnR (by positivity)
      have hp1nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        linarith [show (3 : ℝ) ≤ p from by exact_mod_cast hp_ge3]
      have hinner : ((p - 1 : ℝ) ^ (d + 2) * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) ≤
          ((p : ℝ) ^ (d + 2) + 1) * (n : ℝ) ^ ((1 : ℝ) / 3) := by
        have hple : (p - 1 : ℝ) ^ (d + 2) ≤ (p : ℝ) ^ (d + 2) :=
          pow_le_pow_left₀ hp1nn (by linarith) _
        nlinarith
      have hsq : ((p - 1 : ℝ) ^ (d + 2) * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) ^ 2 ≤
          ((p : ℝ) ^ (d + 2) + 1) ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hinner 2
      have hdiv : ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 / (n : ℝ) = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by
        calc ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 / (n : ℝ)
            = (n : ℝ) ^ (((1 : ℝ) / 3) * (2 : ℕ)) / (n : ℝ) ^ (1 : ℝ) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hnPos.le, Real.rpow_one]
          _ = (n : ℝ) ^ (((1 : ℝ) / 3) * (2 : ℕ) - 1) := (Real.rpow_sub hnPos _ _).symm
          _ = (n : ℝ) ^ (-(1 / 3 : ℝ)) := by congr 1; norm_num
      calc (100 : ℝ) * ((p - 1 : ℝ) ^ (d + 2) * (n : ℝ) ^ ((1 : ℝ) / 3) + 1) ^ 2 / (n : ℝ)
          ≤ (100 : ℝ) * (((p : ℝ) ^ (d + 2) + 1) ^ 2 * ((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2) /
              (n : ℝ) := by gcongr
        _ = (100 : ℝ) * ((p : ℝ) ^ (d + 2) + 1) ^ 2 *
              (((n : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 / (n : ℝ)) := by ring
        _ = (100 : ℝ) * ((p : ℝ) ^ (d + 2) + 1) ^ 2 * (n : ℝ) ^ (-(1 / 3 : ℝ)) := by rw [hdiv]
    filter_upwards [hgrow.eventually_ge_atTop 1,
      hsmall.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)),
      Filter.eventually_ge_atTop 1] with n hge1 hlt1 hn1
    refine ⟨Nat.one_le_iff_ne_zero.mpr (Nat.floor_pos.mpr hge1).ne', ?_⟩
    have hfl : (Nat.floor ((n : ℝ) ^ β) : ℝ) ≤ (n : ℝ) ^ β := Nat.floor_le (by positivity)
    have hreal : (100 : ℝ) * (((p - 1 : ℝ) * (Nat.floor ((n : ℝ) ^ β) : ℝ)) ^ (d + 2) + 1) ^ 2 ≤
        (n : ℝ) + 1 := by
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
      have h1 : (100 : ℝ) * (((p - 1 : ℝ) * (n : ℝ) ^ β) ^ (d + 2) + 1) ^ 2 < (n : ℝ) :=
        (div_lt_one hnPos).mp hlt1
      have hp1nn : (0 : ℝ) ≤ (p : ℝ) - 1 := by
        linarith [show (3 : ℝ) ≤ p from by exact_mod_cast hp_ge3]
      have h2 : (100 : ℝ) * (((p - 1 : ℝ) * (Nat.floor ((n : ℝ) ^ β) : ℝ)) ^ (d + 2) + 1) ^ 2 ≤
          (100 : ℝ) * (((p - 1 : ℝ) * (n : ℝ) ^ β) ^ (d + 2) + 1) ^ 2 := by gcongr
      linarith
    have hcast : ((100 * (((p - 1) * Nat.floor ((n : ℝ) ^ β)) ^ (d + 2) + 1) ^ 2 : ℕ) : ℝ) ≤
        ((n + 1 : ℕ) : ℝ) := by
      have hp1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one]
      push_cast [hp1]; exact hreal
    exact_mod_cast hcast
  -- Find `N₂` so `5 * (n + 1)^2 ≤ 2 ^ (⌊n^β⌋ - n^α)` (i.e., `2^α` beats polynomial factor).
  have h2_ev : ∀ᶠ n : ℕ in Filter.atTop,
      (5 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ α) ≤
        (2 : ℝ) ^ (Nat.floor ((n : ℝ) ^ β)) := by
    -- Suffices `n^β - 1 - n^α ≥ 4 * log_2(n + 1) + 4` for large `n`.
    have hdiff : Filter.Tendsto
        (fun n : ℕ ↦ (n : ℝ) ^ β - 1 - (n : ℝ) ^ α - (10 : ℝ) * Real.log ((n : ℝ) + 2))
        Filter.atTop Filter.atTop := by
      -- Factor out `n^β`.
      have hlim : Filter.Tendsto
          (fun n : ℕ ↦ (1 : ℝ) - (n : ℝ) ^ (-β) - (n : ℝ) ^ (α - β) -
            (10 : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) ^ β)
          Filter.atTop (nhds 1) := by
        have ht1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-β)) Filter.atTop (nhds 0) :=
          (tendsto_rpow_neg_atTop hβpos).comp tendsto_natCast_atTop_atTop
        have ht2 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (α - β)) Filter.atTop (nhds 0) := by
          have : α - β = -(β - α) := by ring
          rw [this]
          exact (tendsto_rpow_neg_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
        have ht3 : Filter.Tendsto
            (fun n : ℕ ↦ (10 : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) ^ β)
            Filter.atTop (nhds 0) := by
          have hlog0 : Filter.Tendsto (fun x : ℝ ↦ Real.log x / x ^ β) Filter.atTop (nhds 0) := by
            have hdom : Filter.Tendsto (fun x : ℝ ↦ (2 / β) * x ^ (-(β / 2)))
                Filter.atTop (nhds 0) := by
              simpa only [mul_zero] using
                (tendsto_rpow_neg_atTop (by positivity : 0 < β / 2)).const_mul (2 / β)
            refine squeeze_zero_norm' ?_ hdom
            filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
            have hxpos : (0 : ℝ) < x := by linarith
            have hlognn : 0 ≤ Real.log x := Real.log_nonneg hx
            rw [Real.norm_of_nonneg (by positivity)]
            have h1 : Real.log (x ^ (β / 2)) ≤ x ^ (β / 2) := by
              linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hxpos (β / 2))]
            rw [Real.log_rpow hxpos] at h1
            have h2 : Real.log x ≤ (2 / β) * x ^ (β / 2) := by
              have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 / β)
              have hcancel : (2 / β) * ((β / 2) * Real.log x) = Real.log x := by field_simp
              linarith
            have hdiv : x ^ (β / 2) / x ^ β = x ^ (-(β / 2)) := by
              rw [← Real.rpow_sub hxpos]; congr 1; ring
            calc Real.log x / x ^ β ≤ ((2 / β) * x ^ (β / 2)) / x ^ β := by gcongr
              _ = (2 / β) * (x ^ (β / 2) / x ^ β) := by ring
              _ = (2 / β) * x ^ (-(β / 2)) := by rw [hdiv]
          have hshift : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
            Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
          have hcomp : Filter.Tendsto
              (fun n : ℕ ↦ (10 : ℝ) * (2 * (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ β)))
              Filter.atTop (nhds 0) := by
            simpa only [Function.comp_def, mul_zero] using
              (((hlog0.comp hshift).const_mul (2 : ℝ)).const_mul (10 : ℝ))
          refine squeeze_zero_norm' ?_ hcomp
          filter_upwards [Filter.eventually_ge_atTop 2] with n hn
          have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          have hlognn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
          rw [Real.norm_of_nonneg (by positivity)]
          have hle2 : ((n : ℝ) + 2) ^ β ≤ (2 : ℝ) * (n : ℝ) ^ β := by
            calc ((n : ℝ) + 2) ^ β ≤ (2 * (n : ℝ)) ^ β :=
                  Real.rpow_le_rpow (by positivity) (by linarith) hβpos.le
              _ = (2 : ℝ) ^ β * (n : ℝ) ^ β := Real.mul_rpow (by norm_num) (by positivity)
              _ ≤ 2 * (n : ℝ) ^ β := by
                  gcongr
                  calc (2 : ℝ) ^ β ≤ (2 : ℝ) ^ (1 : ℝ) :=
                        Real.rpow_le_rpow_of_exponent_le (by norm_num)
                          ((div_le_one (by positivity)).mpr
                            (by linarith [show (0 : ℝ) ≤ (d : ℝ) from Nat.cast_nonneg d]))
                    _ = 2 := Real.rpow_one 2
          have hpos1 : (0 : ℝ) < (n : ℝ) ^ β := by positivity
          have hpos2 : (0 : ℝ) < ((n : ℝ) + 2) ^ β := by positivity
          rw [mul_div_assoc]
          have : Real.log ((n : ℝ) + 2) / (n : ℝ) ^ β ≤
              2 * (Real.log ((n : ℝ) + 2) / ((n : ℝ) + 2) ^ β) := by
            rw [mul_div_assoc', div_le_div_iff₀ hpos1 hpos2]; nlinarith
          linarith
        have hcomb := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht1).sub ht2 |>.sub ht3
        simpa using hcomb
      have hnb : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) ^ β) Filter.atTop Filter.atTop :=
        (tendsto_rpow_atTop hβpos).comp tendsto_natCast_atTop_atTop
      have hmul := Filter.Tendsto.atTop_mul_pos (by norm_num : (0 : ℝ) < 1) hnb hlim
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hmul
      filter_upwards [Filter.eventually_ge_atTop 1] with n hn
      have hnPos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hnbPos : (0 : ℝ) < (n : ℝ) ^ β := by positivity
      have h1 : (n : ℝ) ^ β * (n : ℝ) ^ (-β) = 1 := by
        rw [← Real.rpow_add hnPos, add_neg_cancel, Real.rpow_zero]
      have h2 : (n : ℝ) ^ β * (n : ℝ) ^ (α - β) = (n : ℝ) ^ α := by
        rw [← Real.rpow_add hnPos]
        congr 1; ring
      have h3 : (n : ℝ) ^ β * ((10 : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) ^ β) =
          (10 : ℝ) * Real.log ((n : ℝ) + 2) := by field_simp
      linarith [show (n : ℝ) ^ β * (1 - (n : ℝ) ^ (-β) - (n : ℝ) ^ (α - β) -
          (10 : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) ^ β) =
          (n : ℝ) ^ β - (n : ℝ) ^ β * (n : ℝ) ^ (-β) - (n : ℝ) ^ β * (n : ℝ) ^ (α - β) -
          (n : ℝ) ^ β * ((10 : ℝ) * Real.log ((n : ℝ) + 2) / (n : ℝ) ^ β) by ring]
    filter_upwards [hdiff.eventually_ge_atTop 10, Filter.eventually_ge_atTop 1] with n hbig hn1
    have hfl : (n : ℝ) ^ β - 1 ≤ (Nat.floor ((n : ℝ) ^ β) : ℝ) := by
      linarith [Nat.lt_floor_add_one ((n : ℝ) ^ β)]
    have hlog2pos : (1 : ℝ) / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hexp : (5 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤
      (2 : ℝ) ^ ((Nat.floor ((n : ℝ) ^ β) : ℝ) - (n : ℝ) ^ α) := by
      have h5 : (5 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 2) ^ 5 := by
        have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have hcube : (5 : ℝ) ≤ ((n : ℝ) + 2) ^ 3 :=
          (by norm_num : (5 : ℝ) ≤ 3 ^ 3).trans (pow_le_pow_left₀ (by norm_num) (by linarith) 3)
        calc (5 : ℝ) * ((n : ℝ) + 1) ^ 2 ≤ (5 : ℝ) * ((n : ℝ) + 2) ^ 2 := by nlinarith
          _ ≤ ((n : ℝ) + 2) ^ 3 * ((n : ℝ) + 2) ^ 2 :=
              mul_le_mul_of_nonneg_right hcube (sq_nonneg _)
          _ = ((n : ℝ) + 2) ^ 5 := by ring
      have hpow5 : ((n : ℝ) + 2) ^ 5 = Real.exp (5 * Real.log ((n : ℝ) + 2)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity)]
        ring_nf
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc (5 : ℝ) * ((n : ℝ) + 1) ^ 2
          ≤ Real.exp (5 * Real.log ((n : ℝ) + 2)) := hpow5 ▸ h5
        _ ≤ Real.exp (Real.log 2 * ((Nat.floor ((n : ℝ) ^ β) : ℝ) - (n : ℝ) ^ α)) := by
            apply Real.exp_le_exp.mpr
            have hlognn : 0 ≤ Real.log ((n : ℝ) + 2) := Real.log_nonneg (by linarith)
            nlinarith
    calc (5 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ α)
        ≤ (2 : ℝ) ^ ((Nat.floor ((n : ℝ) ^ β) : ℝ) - (n : ℝ) ^ α) * (2 : ℝ) ^ ((n : ℝ) ^ α) := by
          gcongr
      _ = (2 : ℝ) ^ (Nat.floor ((n : ℝ) ^ β) : ℝ) := by
          rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_add_cancel]
      _ = (2 : ℝ) ^ (Nat.floor ((n : ℝ) ^ β)) := Real.rpow_natCast 2 _
  -- Combine `h1_ev`, `h2_ev`, and `n ≥ 2`.
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
    ((h1_ev.and h2_ev).and (Filter.eventually_ge_atTop 2))
  refine ⟨c, hcpos, N₀, fun n hn C hCd hsub ↦ ?_⟩
  obtain ⟨⟨⟨hℓ1, hSmolCond⟩, hDom⟩, hn2⟩ := hN₀ n hn
  have hn1 : 1 ≤ n := by omega
  set S : Finset (BitString n) := univ.filter fun x ↦ (ac0ModClass p d n |>.eval C) x = true
  have hSsub : S ⊆ ones (parity n) := fun x hx ↦ mem_ones.mpr (hsub x (mem_filter.mp hx).2)
  -- Express `Pr[C(x) = PARITY_n(x)]` in terms of `#S`.
  have hagree : #{x : BitString n | (ac0ModClass p d n |>.eval C) x = parity n x} =
      2 ^ (n - 1) + #S := by
    have hpart : (univ.filter fun x : BitString n ↦ (ac0ModClass p d n |>.eval C) x = parity n x) =
        (univ.filter fun x : BitString n ↦ parity n x = false) ∪ S := by
      ext x
      simp only [S, mem_union, mem_filter, mem_univ, true_and]
      cases hpx : parity n x
      · have hCx : (ac0ModClass p d n |>.eval C) x = false := by
          by_contra h
          exact Bool.noConfusion ((hsub x (Bool.eq_true_of_not_eq_false h)).symm.trans hpx)
        simp [hCx]
      · simp
    have hdisj : Disjoint (univ.filter fun x : BitString n ↦ parity n x = false) S :=
      disjoint_left.mpr fun x h1 h2 ↦
        Bool.false_ne_true ((mem_filter.mp h1).2.symm.trans (mem_ones.mp (hSsub h2)))
    rw [hpart, card_union_of_disjoint hdisj, card_filter_parity_eq_false hn1]
  have hprobEq : (#{x : BitString n | (ac0ModClass p d n |>.eval C) x = parity n x} : ℝ) /
      (2 ^ n : ℝ) = 1 / 2 + (#S : ℝ) / (2 ^ n : ℝ) := by
    rw [hagree, Nat.cast_add, add_div]
    have h2 : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := by
      rw [← pow_succ]; congr 1; omega
    have hne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
    push_cast
    rw [h2]
    field_simp
  rw [hprobEq, hcα]
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · rw [hSe, card_empty, Nat.cast_zero, zero_div]
    linarith [show 0 ≤ (C.size : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ α) by positivity]
  · -- Apply greedy even-shift covering + Smolensky's lower bound!
    obtain ⟨m, masks, hpar, hcov, hmle⟩ := exists_even_shift_cover hn1 hSsub hSne
    let D := orShiftAC0ModCircuit masks C
    have hDcomp : D.Computes
        (Cslib.Circuits.Boolean.Unbounded.extInterpretation (Cslib.Circuits.Boolean.modGate p))
        (Cslib.Circuits.single (parity n)) := by
      intro x
      funext j
      rw [Subsingleton.elim j 0, Cslib.Circuits.single, eval_orShiftAC0ModCircuit]
      rw [Bool.eq_iff_iff, decide_eq_true_iff]
      constructor
      · rintro ⟨k, hk⟩
        have hp := hsub (x + masks k) hk
        rw [parity_add, hpar k, Bool.xor_false] at hp
        exact hp
      · intro hpx
        obtain ⟨k, hk⟩ := hcov x (mem_ones.mpr hpx)
        exact ⟨k, (mem_filter.mp hk).2⟩
    have hDdepth : D.depth ≤ d + 2 := (depth_orShiftAC0ModCircuit_le masks C).trans (by omega)
    set ℓ : ℕ := Nat.floor ((n : ℝ) ^ β)
    have hbase : 1 ≤ (p - 1) * ℓ :=
      Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
    have hSmol := Cslib.Circuits.Boolean.Smolensky.two_mul_two_pow_le_size_of_computes_parity
      (p := p) hp2 hDcomp hℓ1 <| by
        have h1 := Nat.pow_le_pow_right hbase hDdepth
        have h2 := Nat.pow_le_pow_left (Nat.add_le_add_right h1 1) 2
        exact (Nat.mul_le_mul_left 100 h2).trans hSmolCond
    have hDsz : D.size = 1 + m * C.size + n := size_orShiftAC0ModCircuit masks C
    have hCpos : 1 ≤ C.size := size_pos_of_oneSidedSub_parity hn2 hsub
    have hSmolR : (2 : ℝ) * (2 : ℝ) ^ ℓ ≤
      (5 : ℝ) * ((1 : ℝ) + (m : ℝ) * (C.size : ℝ) + (n : ℝ)) := by
      have : 2 * 2 ^ ℓ ≤ 5 * (1 + m * C.size + n) := hDsz ▸ hSmol
      exact_mod_cast this
    have hSpos : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hSne.card_pos
    have hCposR : (1 : ℝ) ≤ (C.size : ℝ) := by exact_mod_cast hCpos
    have hm1 : (1 : ℝ) + (m : ℝ) * (C.size : ℝ) + (n : ℝ) ≤
        ((n : ℝ) + 1) ^ 2 * (C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ (2 ^ (n - 1) : ℝ) / (#S : ℝ) := by
        rw [one_le_div hSpos]
        have hPcard : #(ones (parity n)) = 2 ^ (n - 1) := by
          simpa [ones_eq_filter] using card_filter_parity_eq_true hn1
        exact_mod_cast (card_le_card hSsub).trans_eq hPcard
      have h1 : (m : ℝ) ≤ ((n : ℝ) + 1) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ)) := by
        linarith only [hmle, hge1]
      have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
      have hCq : (1 : ℝ) ≤ (C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ)) :=
        one_le_mul_of_one_le_of_one_le hCposR hge1
      have h2 : (m : ℝ) * (C.size : ℝ) ≤
          ((n : ℝ) + 1) * ((C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ))) :=
        (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (by ring)
      have h3 : (n : ℝ) + 1 ≤
          ((n : ℝ) + 1) * ((C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ))) :=
        le_mul_of_one_le_right (by linarith only [hnR]) hCq
      have h4 : 2 * ((n : ℝ) + 1) ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith only [hnR]
      calc (1 : ℝ) + (m : ℝ) * (C.size : ℝ) + (n : ℝ)
          ≤ 2 * ((n : ℝ) + 1) * ((C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ))) := by
            linarith only [h2, h3]
        _ ≤ ((n : ℝ) + 1) ^ 2 * ((C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ))) :=
            mul_le_mul_of_nonneg_right h4 (by linarith only [hCq])
        _ = ((n : ℝ) + 1) ^ 2 * (C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ)) := by ring
    have hcomb : (2 : ℝ) ^ ℓ ≤
        (5 : ℝ) * ((n : ℝ) + 1) ^ 2 * (C.size : ℝ) * ((2 ^ (n - 1) : ℝ) / (#S : ℝ)) := by
      have h2pos : (0 : ℝ) ≤ (2 : ℝ) ^ ℓ := by positivity
      linarith only [hSmolR, hm1, h2pos]
    have hbound : (#S : ℝ) / (2 ^ (n - 1) : ℝ) ≤
        (C.size : ℝ) * (2 : ℝ) ^ (-(n : ℝ) ^ α) := by
      rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), ← div_eq_mul_inv,
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hPpos : (0 : ℝ) < (2 ^ (n - 1) : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_left hcomb hSpos.le
      have hsimp : (#S : ℝ) * ((5 : ℝ) * ((n : ℝ) + 1) ^ 2 * (C.size : ℝ) *
          ((2 ^ (n - 1) : ℝ) / (#S : ℝ))) =
          (5 : ℝ) * ((n : ℝ) + 1) ^ 2 * (C.size : ℝ) * (2 ^ (n - 1) : ℝ) := by field_simp
      rw [hsimp] at hmul
      have hmul2 : (#S : ℝ) * ((5 : ℝ) * ((n : ℝ) + 1) ^ 2 * (2 : ℝ) ^ ((n : ℝ) ^ α)) ≤
          (#S : ℝ) * (2 : ℝ) ^ ℓ := mul_le_mul_of_nonneg_left hDom hSpos.le
      have hcancel : (5 : ℝ) * ((n : ℝ) + 1) ^ 2 * ((#S : ℝ) * (2 : ℝ) ^ ((n : ℝ) ^ α)) ≤
          (5 : ℝ) * ((n : ℝ) + 1) ^ 2 * ((C.size : ℝ) * (2 ^ (n - 1) : ℝ)) := by
        linarith only [hmul, hmul2]
      exact le_of_mul_le_mul_left hcancel (by positivity)
    have hhalf : (#S : ℝ) / (2 ^ n : ℝ) ≤ (#S : ℝ) / (2 ^ (n - 1) : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
        (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.sub_le n 1))
    linarith only [hbound, hhalf]

/-! ### Proposition `prob:hardest_for_maj`: Uniform on `S^n_{⌈n/2⌉}` is hardest for `MAJ_n` -/

/-- Double-counting layer monotonicity (Blais–Håstad–Servedio–Tan 2014, Section 3): for any
monotone `f : BooleanFunction n` and `k < n`, the fraction of `1`-inputs on layer `k` is at most
that on layer `k + 1`. -/
theorem layer_density_mono {n k : ℕ} (hk : k < n) {f : BooleanFunction n} (hf : Monotone f) :
    (#((weightLayer n k).filter fun x ↦ f x = true) : ℝ) / (n.choose k : ℝ) ≤
      (#((weightLayer n (k + 1)).filter fun y ↦ f y = true) : ℝ) / (n.choose (k + 1) : ℝ) := by
  classical
  set A : Finset (BitString n) := (weightLayer n k).filter fun x ↦ f x = true
  set B : Finset (BitString n) := (weightLayer n (k + 1)).filter fun y ↦ f y = true
  let P₁ : Finset (BitString n × Fin n) := A.biUnion fun x ↦
    (univ.filter fun i : Fin n ↦ x i = false).image fun i ↦ (x, i)
  let P₂ : Finset (BitString n × Fin n) := B.biUnion fun y ↦
    (univ.filter fun i : Fin n ↦ y i = true).image fun i ↦ (y, i)
  have hP₁ : #P₁ = #A * (n - k) := by
    rw [card_biUnion fun x₁ _ x₂ _ hne ↦ disjoint_left.mpr fun p hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm]
    calc ∑ x ∈ A, #((univ.filter fun i : Fin n ↦ x i = false).image fun i ↦ (x, i))
        = ∑ _x ∈ A, (n - k) := sum_congr rfl fun x hx ↦ by
          rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
            card_filter_eq_false_eq_card_sub_weight, Fintype.card_fin,
            mem_weightLayer.mp (mem_filter.mp hx).1]
      _ = #A * (n - k) := by rw [sum_const, smul_eq_mul]
  have hP₂ : #P₂ = #B * (k + 1) := by
    rw [card_biUnion fun y₁ _ y₂ _ hne ↦ disjoint_left.mpr fun p hp1 hp2 ↦ by
      obtain ⟨_, _, rfl⟩ := mem_image.mp hp1; obtain ⟨_, _, h2⟩ := mem_image.mp hp2
      exact hne (Prod.mk.inj h2).1.symm]
    calc ∑ y ∈ B, #((univ.filter fun i : Fin n ↦ y i = true).image fun i ↦ (y, i))
        = ∑ _y ∈ B, (k + 1) := sum_congr rfl fun y hy ↦ by
          rw [card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2)]
          exact mem_weightLayer.mp (mem_filter.mp hy).1
      _ = #B * (k + 1) := by rw [sum_const, smul_eq_mul]
  have hinj : #P₁ ≤ #P₂ := by
    refine card_le_card_of_injOn (fun p ↦ (Function.update p.1 p.2 true, p.2)) ?_ ?_
    · intro p hp
      obtain ⟨x, hxA, hp'⟩ := mem_biUnion.mp hp
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hp'
      have hxi : x i = false := (mem_filter.mp hi).2
      have hxk : weight x = k := mem_weightLayer.mp (mem_filter.mp hxA).1
      have hfx : f x = true := (mem_filter.mp hxA).2
      let y := Function.update x i true
      have hxy : x ≤ y := fun j ↦ by by_cases hji : j = i <;> simp [y, hji]
      have hyB : y ∈ B := mem_filter.mpr ⟨mem_weightLayer.mpr
        (by rw [weight_update_true hxi, hxk]), le_antisymm (Bool.le_true _) (hfx ▸ hf hxy)⟩
      exact mem_biUnion.mpr ⟨y, hyB, mem_image.mpr
        ⟨i, mem_filter.mpr ⟨mem_univ _, by simp [y]⟩, rfl⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨x₁, _, hp₁'⟩ := mem_biUnion.mp hp₁; obtain ⟨i₁, hi₁, rfl⟩ := mem_image.mp hp₁'
      obtain ⟨x₂, _, hp₂'⟩ := mem_biUnion.mp hp₂; obtain ⟨i₂, hi₂, rfl⟩ := mem_image.mp hp₂'
      have hiEq : i₁ = i₂ := (Prod.mk.inj heq).2; subst hiEq
      have hupd : Function.update x₁ i₁ true = Function.update x₂ i₁ true := (Prod.mk.inj heq).1
      refine Prod.ext (funext fun j ↦ ?_) rfl
      by_cases hji : j = i₁
      · subst hji; exact (mem_filter.mp hi₁).2.trans (mem_filter.mp hi₂).2.symm
      · simpa [hji] using congrFun hupd j
  rw [hP₁, hP₂] at hinj
  have hbinom : n.choose (k + 1) * (k + 1) = n.choose k * (n - k) := by
    have := Nat.choose_succ_right_eq n k; linarith
  have hc1 : (0 : ℝ) < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk.le)
  have hc2 : (0 : ℝ) < (n.choose (k + 1) : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  rw [div_le_div_iff₀ hc1 hc2]
  have h1 : (#A : ℝ) * ((n - k : ℕ) : ℝ) ≤ (#B : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hinj
  have h2 : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n.choose k : ℝ) * ((n - k : ℕ) : ℝ) := by
    exact_mod_cast hbinom
  have h3 : (#A : ℝ) * (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
      (#B : ℝ) * (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) := by
    calc (#A : ℝ) * (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)
        = (n.choose k : ℝ) * ((#A : ℝ) * ((n - k : ℕ) : ℝ)) := by
          rw [mul_assoc, h2]; ring
      _ ≤ (n.choose k : ℝ) * ((#B : ℝ) * ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left h1 hc1.le
      _ = (#B : ℝ) * (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

/-- Iterated layer monotonicity: for `k₁ ≤ k₂ ≤ n`, layer density at `k₁` ≤ layer density at
`k₂`. -/
theorem layer_density_le_of_le {n k₁ k₂ : ℕ} (hle : k₁ ≤ k₂) (hkn : k₂ ≤ n)
    {f : BooleanFunction n} (hf : Monotone f) :
    (#((weightLayer n k₁).filter fun x ↦ f x = true) : ℝ) / (n.choose k₁ : ℝ) ≤
      (#((weightLayer n k₂).filter fun y ↦ f y = true) : ℝ) / (n.choose k₂ : ℝ) := by
  induction k₂ with
  | zero =>
    have h0 : k₁ = 0 := by omega
    subst h0; exact le_rfl
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.lt_succ_iff.mp hlt) (by omega)).trans (layer_density_mono (by omega) hf)

/-- The middle slice `S^n_{⌈n/2⌉}` is a subset of `ones (majority n)`. -/
theorem weightLayer_middle_subset_ones_majority (n : ℕ) :
    weightLayer n ((n + 1) / 2) ⊆ ones (majority n) := by
  intro x hx
  rw [mem_ones, majority_eq_true_iff, mem_weightLayer.mp hx]

/-- `minMonotoneDepthThreeSize (majority n) > 0` for `n ≥ 1`. -/
theorem minMonotoneDepthThreeSize_majority_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < minMonotoneDepthThreeSize (majority n) := by
  rw [minMonotoneDepthThreeSize_pos_iff monotone_majority]
  refine ⟨⟨fun _ ↦ true, ?_⟩, ⟨fun _ ↦ false, ?_⟩⟩
  · rw [majority_eq_true_iff, weight]
    simp; omega
  · rw [← Bool.not_eq_true, majority_eq_true_iff, weight]
    simp; omega

/-- Uniform distribution on the middle slice `S^n_{⌈n/2⌉}` viewed as a distribution on
`ones (majority n)`. -/
noncomputable def middleSliceDist {n : ℕ} (hn : 1 ≤ n) : DistOn (ones (majority n)) := by
  classical
  have hle : (n + 1) / 2 ≤ n := by omega
  have hne : (weightLayer n ((n + 1) / 2)).Nonempty := weightLayer_nonempty hle
  let S := weightLayer n ((n + 1) / 2)
  exact {
    prob := fun x ↦ if x ∈ S then (1 : ℝ) / (#S : ℝ) else 0
    nonneg := fun x ↦ by split_ifs <;> positivity
    zero_of_notMem := fun x hx ↦ by
      have hxS : x ∉ S := fun h ↦ hx (weightLayer_middle_subset_ones_majority n h)
      simp [hxS]
    sum_eq_one := by
      have hcard : (#S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
      calc ∑ x ∈ ones (majority n), (if x ∈ S then (1 : ℝ) / (#S : ℝ) else 0)
          = ∑ x ∈ S, (1 : ℝ) / (#S : ℝ) := by
            rw [← sum_filter, filter_mem_eq_inter,
              inter_eq_right.mpr (weightLayer_middle_subset_ones_majority n)]
        _ = (#S : ℝ) * (1 / (#S : ℝ)) := by rw [sum_const, nsmul_eq_mul]
        _ = 1 := by field_simp
  }

/-- Event probability under `middleSliceDist hn` equals the fraction of the middle slice
satisfying `p`. -/
theorem probEvent_middleSliceDist {n : ℕ} (hn : 1 ≤ n) (p : BooleanFunction n) :
    (middleSliceDist hn).probEvent p =
      (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ p x = true) : ℝ) /
        (n.choose ((n + 1) / 2) : ℝ) := by
  classical
  set S := weightLayer n ((n + 1) / 2)
  rw [DistOn.probEvent_eq_sum_filter]
  have hsub : S ⊆ ones (majority n) := weightLayer_middle_subset_ones_majority n
  have h1 : ∑ x ∈ (ones (majority n)).filter (fun x ↦ p x = true), (middleSliceDist hn).prob x =
      ∑ x ∈ S.filter (fun x ↦ p x = true), (1 : ℝ) / (#S : ℝ) := by
    have hsplit : ∑ x ∈ (ones (majority n)).filter (fun x ↦ p x = true),
        (if x ∈ S then (1 : ℝ) / (#S : ℝ) else 0) =
        ∑ x ∈ ((ones (majority n)).filter fun x ↦ p x = true).filter (fun x ↦ x ∈ S),
          (1 : ℝ) / (#S : ℝ) := (sum_filter _ _).symm
    have hset : ((ones (majority n)).filter fun x ↦ p x = true).filter (fun x ↦ x ∈ S) =
        S.filter fun x ↦ p x = true := by
      ext x
      simp only [mem_filter]
      exact ⟨fun ⟨⟨_, hp⟩, hxS⟩ ↦ ⟨hxS, hp⟩, fun ⟨hxS, hp⟩ ↦ ⟨⟨hsub hxS, hp⟩, hxS⟩⟩
    dsimp only [middleSliceDist]
    rw [hsplit, hset]
  rw [h1, sum_const, nsmul_eq_mul, card_weightLayer]
  ring

/-- General monotone-CNF-subclass form of Proposition 8 (`prob:hardest_for_maj`): for any
relabeling-closed subclass `𝒞` of monotone CNFs admissible for `MAJ_n` (`n ≥ 1`), the uniform
distribution on the middle slice `S^n_{⌈n/2⌉}` is a hardest distribution. -/
theorem hardest_dist_majority_of_monotone_relabel {n : ℕ} (hn : 1 ≤ n)
    {𝒞 : CircuitClass (CNF (Fin n)) n} (hadm : 𝒞.Admissible (majority n))
    (heval : ∀ φ, 𝒞.eval φ = fun x ↦ φ.eval x)
    (hsize : ∀ φ, 𝒞.size φ = φ.length)
    (hmono : ∀ φ, φ ∈ 𝒞.mem → IsMonotoneCNF φ)
    (hrel : ∀ (σ : Equiv.Perm (Fin n)) (φ : CNF (Fin n)), φ ∈ 𝒞.mem → φ.relabel σ ∈ 𝒞.mem) :
    𝒞.maxOneSidedCorr (majority n) = 𝒞.corrAtDist (majority n) (middleSliceDist hn) := by
  classical
  obtain ⟨μStar, hsym, hcorrStar⟩ :=
    exists_symmetric_hardest_dist_of_relabel hadm isSymmetric_majority heval hsize hrel
  refine le_antisymm (hadm.maxOneSidedCorr_le_corrAtDist (middleSliceDist hn)) ?_
  rw [← hcorrStar]
  refine hadm.corrAtDist_le (middleSliceDist hn) fun φ hφ ↦ ?_
  have hmonoφ : Monotone (𝒞.eval φ) := by
    rw [heval]
    exact (hmono φ hφ.1).monotone_eval
  -- Show `(middleSliceDist hn).probEvent (𝒞.eval φ) ≤ μStar.probEvent (𝒞.eval φ)`.
  have hprobLe : (middleSliceDist hn).probEvent (𝒞.eval φ) ≤ μStar.probEvent (𝒞.eval φ) := by
    -- Decompose `μStar` by weight layers `k ∈ Icc ((n + 1) / 2) n`.
    let layers := Icc ((n + 1) / 2) n
    have hpart : ones (majority n) = layers.biUnion (weightLayer n) := by
      ext x
      simp only [mem_ones, majority_eq_true_iff, mem_biUnion, layers, mem_Icc, mem_weightLayer]
      exact ⟨fun h ↦ ⟨weight x, ⟨h, weight_le_length x⟩, rfl⟩, fun ⟨_, ⟨h1, _⟩, h2⟩ ↦ h2 ▸ h1⟩
    have hdisj : (layers : Set ℕ).PairwiseDisjoint (weightLayer n) := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, disjoint_left]
      intro x hx1 hx2
      exact hne ((mem_weightLayer.mp hx1).symm.trans (mem_weightLayer.mp hx2))
    have hμStarsum : μStar.probEvent (𝒞.eval φ) =
        ∑ k ∈ layers, (∑ x ∈ weightLayer n k, μStar.prob x) *
          ((#((weightLayer n k).filter fun x ↦ 𝒞.eval φ x = true) : ℝ) / (n.choose k : ℝ)) := by
      rw [DistOn.probEvent_eq_sum, sum_congr hpart (fun _ _ ↦ rfl), sum_biUnion hdisj]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := (mem_Icc.mp hk).2
      obtain ⟨x₀, hx₀⟩ := weightLayer_nonempty hkn
      have hconst : ∀ x ∈ weightLayer n k, μStar.prob x = μStar.prob x₀ := fun x hx ↦
        hsym x x₀ ((mem_weightLayer.mp hx).trans (mem_weightLayer.mp hx₀).symm)
      have hlayer : ∑ x ∈ weightLayer n k, μStar.prob x = (n.choose k : ℝ) * μStar.prob x₀ := by
        rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_weightLayer]
      have hfilt : ∑ x ∈ weightLayer n k, (if 𝒞.eval φ x = true then μStar.prob x else 0) =
          (#((weightLayer n k).filter fun x ↦ 𝒞.eval φ x = true) : ℝ) * μStar.prob x₀ := by
        rw [← sum_filter,
          sum_congr rfl fun x hx ↦ hconst x (mem_filter.mp hx).1, sum_const, nsmul_eq_mul]
      have hchoosePos : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      rw [hfilt, hlayer]; field_simp
    have htot1 : ∑ k ∈ layers, ∑ x ∈ weightLayer n k, μStar.prob x = 1 :=
      (sum_biUnion hdisj).symm.trans ((sum_congr hpart.symm fun _ _ ↦ rfl).trans μStar.sum_eq_one)
    rw [hμStarsum, probEvent_middleSliceDist hn]
    calc (#((weightLayer n ((n + 1) / 2)).filter fun x ↦ 𝒞.eval φ x = true) : ℝ) /
            (n.choose ((n + 1) / 2) : ℝ)
        = (∑ k ∈ layers, ∑ x ∈ weightLayer n k, μStar.prob x) *
            ((#((weightLayer n ((n + 1) / 2)).filter fun x ↦ 𝒞.eval φ x = true) : ℝ) /
              (n.choose ((n + 1) / 2) : ℝ)) := by rw [htot1, one_mul]
      _ = ∑ k ∈ layers, (∑ x ∈ weightLayer n k, μStar.prob x) *
            ((#((weightLayer n ((n + 1) / 2)).filter fun x ↦ 𝒞.eval φ x = true) : ℝ) /
              (n.choose ((n + 1) / 2) : ℝ)) := sum_mul _ _ _
      _ ≤ ∑ k ∈ layers, (∑ x ∈ weightLayer n k, μStar.prob x) *
            ((#((weightLayer n k).filter fun x ↦ 𝒞.eval φ x = true) : ℝ) / (n.choose k : ℝ)) :=
          sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left
            (layer_density_le_of_le (mem_Icc.mp hk).1 (mem_Icc.mp hk).2 hmonoφ)
            (sum_nonneg fun x _ ↦ μStar.nonneg x)
  calc 𝒞.corrPerSize (middleSliceDist hn) φ
      ≤ 𝒞.corrPerSize μStar φ := by
        rw [CircuitClass.corrPerSize_eq, CircuitClass.corrPerSize_eq]
        exact div_le_div_of_nonneg_right hprobLe (Nat.cast_nonneg _)
    _ ≤ 𝒞.corrAtDist (majority n) μStar := hadm.corrPerSize_le_corrAtDist μStar hφ

/-- **Proposition 8 (`prob:hardest_for_maj`)**: For `n ≥ 1`, let `μ` be the uniform distribution
on the middle slice `S^n_{⌈n/2⌉}`. Then `D⁺(MAJ_n) = D_μ⁺(MAJ_n)`. -/
theorem prop_hardest_for_maj {n : ℕ} (hn : 1 ≤ n) :
    monotoneCnfCorr (majority n) = monotoneCnfCorrAtDist (majority n) (middleSliceDist hn) :=
  hardest_dist_majority_of_monotone_relabel hn
    (admissible_monotoneCnfClass monotone_majority (minMonotoneDepthThreeSize_majority_pos hn))
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ h ↦ h) (fun σ _ h ↦ h.relabel σ)

/-! ### Corollary `cor:characterizingmajority`: Hypergraph characterization of `L₃⁺(MAJ_n)` -/

/-- Support set of a bit string `x : BitString n`. -/
private def suppSet {n : ℕ} (x : BitString n) : Finset (Fin n) :=
  univ.filter fun i ↦ x i = true

private theorem card_suppSet {n : ℕ} (x : BitString n) : #(suppSet x) = weight x := rfl

private theorem mem_suppSet {n : ℕ} {x : BitString n} {i : Fin n} :
    i ∈ suppSet x ↔ x i = true := by simp [suppSet]

/-- Hypergraph associated to a monotone CNF formula: each clause maps to its set of variables. -/
private def cnfToHypergraph {n : ℕ} (φ : CNF (Fin n)) : Finset (Finset (Fin n)) :=
  (φ.map fun c ↦ (c.map Prod.fst).toFinset).toFinset

private theorem card_cnfToHypergraph_le {n : ℕ} (φ : CNF (Fin n)) :
    #(cnfToHypergraph φ) ≤ φ.length :=
  (List.toFinset_card_le _).trans_eq (List.length_map _)

private theorem eval_eq_true_iff_isHittingSet {n : ℕ} {φ : CNF (Fin n)} (hmono : IsMonotoneCNF φ)
    (x : BitString n) : φ.eval x = true ↔ IsHittingSet (cnfToHypergraph φ) (suppSet x) := by
  rw [CNF.eval_eq_true_iff, isHittingSet_iff]
  simp only [cnfToHypergraph, List.mem_toFinset, List.mem_map]
  constructor
  · rintro h _ ⟨c, hc, rfl⟩
    obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x c).mp (h c hc)
    have hpos : l.2 = true := isMonotoneClause_iff.mp (isMonotoneCNF_iff.mp hmono c hc) l hl
    exact ⟨l.1, mem_inter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, rfl⟩),
      mem_suppSet.mpr (hlx.trans hpos)⟩⟩
  · intro h c hc
    obtain ⟨v, hv⟩ := h _ ⟨c, hc, rfl⟩
    obtain ⟨hv1, hv2⟩ := mem_inter.mp hv
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv1)
    have hpos : l.2 = true := isMonotoneClause_iff.mp (isMonotoneCNF_iff.mp hmono c hc) l hl
    exact (Clause.eval_eq_true_iff x c).mpr ⟨l, hl, (mem_suppSet.mp hv2).trans hpos.symm⟩

/-- Monotone CNF associated to a hypergraph `ℋ`. -/
private noncomputable def hypergraphToCNF {n : ℕ} (ℋ : Finset (Finset (Fin n))) : CNF (Fin n) :=
  ℋ.toList.map fun e ↦ e.toList.map fun v ↦ (v, true)

private theorem isMonotoneCNF_hypergraphToCNF {n : ℕ} (ℋ : Finset (Finset (Fin n))) :
    IsMonotoneCNF (hypergraphToCNF ℋ) := by
  rw [isMonotoneCNF_iff]
  intro c hc
  obtain ⟨e, _, rfl⟩ := List.mem_map.mp hc
  rw [isMonotoneClause_iff]
  intro l hl
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hl
  rfl

private theorem length_hypergraphToCNF {n : ℕ} (ℋ : Finset (Finset (Fin n))) :
    (hypergraphToCNF ℋ).length = #ℋ := by
  simp [hypergraphToCNF]

private theorem eval_hypergraphToCNF_iff {n : ℕ} (ℋ : Finset (Finset (Fin n))) (x : BitString n) :
    (hypergraphToCNF ℋ).eval x = true ↔ IsHittingSet ℋ (suppSet x) := by
  rw [CNF.eval_eq_true_iff, isHittingSet_iff]
  simp only [hypergraphToCNF, List.mem_map, mem_toList]
  constructor
  · intro h e he
    obtain ⟨l, hl, hlx⟩ := (Clause.eval_eq_true_iff x _).mp (h _ ⟨e, he, rfl⟩)
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact ⟨v, mem_inter.mpr ⟨mem_toList.mp hv, mem_suppSet.mpr hlx⟩⟩
  · rintro h _ ⟨e, he, rfl⟩
    obtain ⟨v, hv⟩ := h e he
    obtain ⟨hve, hvx⟩ := mem_inter.mp hv
    exact (Clause.eval_eq_true_iff x _).mpr
      ⟨(v, true), List.mem_map.mpr ⟨v, mem_toList.mpr hve, rfl⟩, mem_suppSet.mp hvx⟩

/-- Equality `T(n, ⌈n/2⌉) = C(n, ⌈n/2⌉) · D⁺(MAJ_n)` for all `n ≥ 1`. -/
theorem hypergraphT_eq_choose_mul_monotoneCnfCorr {n : ℕ} (hn : 1 ≤ n) :
    hypergraphT n ((n + 1) / 2) =
      (n.choose ((n + 1) / 2) : ℝ) * monotoneCnfCorr (majority n) := by
  classical
  set τ : ℕ := (n + 1) / 2
  have hτpos : 1 ≤ τ := by omega
  have hτle : τ ≤ n := by omega
  have hchoosePos : (0 : ℝ) < (n.choose τ : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hτle)
  have hadm := admissible_monotoneCnfClass monotone_majority
    (minMonotoneDepthThreeSize_majority_pos hn)
  rw [prop_hardest_for_maj hn]
  -- Helper bijection between `BitString n` of weight `τ` and `Finset (Fin n)` of card `τ`.
  have hcountEq : ∀ (ℋ : Finset (Finset (Fin n))),
      #((weightLayer n τ).filter fun x ↦ decide (IsHittingSet ℋ (suppSet x)) = true) =
        #{S : Finset (Fin n) | IsHittingSet ℋ S ∧ S.card = τ} := by
    intro ℋ
    refine card_nbij suppSet ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxw, hhit⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨mem_univ _, of_decide_eq_true hhit,
        (card_suppSet x).trans (mem_weightLayer.mp hxw)⟩
    · intro x₁ _ x₂ _ heq
      funext i
      rw [Bool.eq_iff_iff, ← mem_suppSet, ← mem_suppSet, heq]
    · intro S hS
      obtain ⟨_, hhit, hcard⟩ := mem_filter.mp hS
      let x : BitString n := fun i ↦ decide (i ∈ S)
      have hsupp : suppSet x = S := by ext i; simp [suppSet, x]
      exact ⟨x, mem_filter.mpr ⟨mem_weightLayer.mpr (by rw [← card_suppSet, hsupp, hcard]),
        decide_eq_true (hsupp ▸ hhit)⟩, hsupp⟩
  -- Nonempty witness hypergraph with `τ(ℋ₀) = τ`: all `(n - τ + 1)`-subsets of `Fin n`.
  let ℋ₀ : Finset (Finset (Fin n)) := powersetCard (n - τ + 1) univ
  have hℋ₀_hit : ∀ S : Finset (Fin n), IsHittingSet ℋ₀ S ↔ τ ≤ S.card := by
    intro S
    constructor
    · intro hhit
      by_contra hlt
      have hcompl : n - τ + 1 ≤ Sᶜ.card := by
        rw [card_compl, Fintype.card_fin]; omega
      obtain ⟨e, hesub, hecard⟩ := exists_subset_card_eq hcompl
      have heMem : e ∈ ℋ₀ := mem_powersetCard.mpr ⟨subset_univ _, hecard⟩
      obtain ⟨v, hv⟩ := isHittingSet_iff.mp hhit e heMem
      exact (mem_compl.mp (hesub (mem_inter.mp hv).1)) (mem_inter.mp hv).2
    · intro hge
      rw [isHittingSet_iff]
      intro e he
      have hecard : e.card = n - τ + 1 := (mem_powersetCard.mp he).2
      by_contra hempty
      rw [not_nonempty_iff_eq_empty] at hempty
      have hdisj : Disjoint e S := disjoint_iff_inter_eq_empty.mpr hempty
      have hsum : (e ∪ S).card = e.card + S.card := card_union_of_disjoint hdisj
      have hle : (e ∪ S).card ≤ n := by simpa using card_le_univ (e ∪ S)
      omega
  have hℋ₀_ex : ∃ S, IsHittingSet ℋ₀ S := ⟨univ, (hℋ₀_hit _).mpr (by simpa using hτle)⟩
  have hℋ₀_min : minHittingSetSize ℋ₀ = τ := by
    apply le_antisymm
    · obtain ⟨S, _, hSc⟩ := exists_subset_card_eq (s :=
        (univ : Finset (Fin n))) (by simpa using hτle)
      exact (minHittingSetSize_le ((hℋ₀_hit S).mpr hSc.ge)).trans_eq hSc
    · exact le_minHittingSetSize hℋ₀_ex fun S hhit ↦ (hℋ₀_hit S).mp hhit
  have hℋ₀_pos : 0 < #ℋ₀ := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos (by omega)
  let TSet : Set ℝ :=
    {r : ℝ | ∃ ℋ : Finset (Finset (Fin n)), (∃ S, IsHittingSet ℋ S) ∧
      minHittingSetSize ℋ = τ ∧ 0 < #ℋ ∧ (numMinHittingSets ℋ : ℝ) / (#ℋ : ℝ) = r}
  have hTne : TSet.Nonempty := ⟨_, ℋ₀, hℋ₀_ex, hℋ₀_min, hℋ₀_pos, rfl⟩
  have hTbdd : BddAbove TSet := by
    refine ⟨(2 ^ n : ℝ), ?_⟩
    rintro r ⟨ℋ, _, _, hcard, rfl⟩
    have h1 : (1 : ℝ) ≤ (#ℋ : ℝ) := by exact_mod_cast hcard
    have h2 : (numMinHittingSets ℋ : ℝ) ≤ (2 ^ n : ℝ) := by
      have hle : numMinHittingSets ℋ ≤ 2 ^ n := by
        rw [numMinHittingSets_eq]
        exact (card_le_univ _).trans_eq (by simp)
      exact_mod_cast hle
    exact (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  rw [hypergraphT_eq_sSup]
  apply le_antisymm
  · -- `T(n, τ) ≤ C(n, τ) * D_μ⁺(MAJ_n)`.
    refine csSup_le hTne ?_
    rintro r ⟨ℋ, _, hmin, hcard, rfl⟩
    let φ := hypergraphToCNF ℋ
    have hφValid : φ ∈ (monotoneCnfClass n).valid (majority n) := by
      refine ⟨isMonotoneCNF_hypergraphToCNF ℋ, fun x hx ↦ ?_⟩
      rw [majority_eq_true_iff, ← card_suppSet]
      have hhit : IsHittingSet ℋ (suppSet x) := (eval_hypergraphToCNF_iff ℋ x).mp hx
      have hge : minHittingSetSize ℋ ≤ (suppSet x).card := minHittingSetSize_le hhit
      omega
    have hcorr := hadm.corrPerSize_le_corrAtDist (middleSliceDist hn) hφValid
    rw [CircuitClass.corrPerSize_eq, monotoneCnfClass_eval, monotoneCnfClass_size,
      probEvent_middleSliceDist hn] at hcorr
    have hlen : φ.length = #ℋ := length_hypergraphToCNF ℋ
    have hfilt : #((weightLayer n τ).filter fun x ↦ φ.eval x = true) = numMinHittingSets ℋ := by
      rw [numMinHittingSets_eq, hmin, ← hcountEq ℋ]
      congr 1; ext x; simp [φ, eval_hypergraphToCNF_iff]
    rw [hlen, hfilt] at hcorr
    have hmul := mul_le_mul_of_nonneg_left hcorr hchoosePos.le
    calc (numMinHittingSets ℋ : ℝ) / (#ℋ : ℝ)
        = (n.choose τ : ℝ) * (((numMinHittingSets ℋ : ℝ) / (n.choose τ : ℝ)) / (#ℋ : ℝ)) := by
          field_simp
      _ ≤ (n.choose τ : ℝ) * monotoneCnfCorrAtDist (majority n) (middleSliceDist hn) := hmul
  · -- `C(n, τ) * D_μ⁺(MAJ_n) ≤ T(n, τ)`.
    obtain ⟨φ, hφ, hφEq⟩ := hadm.exists_valid_corrPerSize_eq_corrAtDist (middleSliceDist hn)
    change (n.choose τ : ℝ) * (monotoneCnfClass n).corrAtDist (majority n) (middleSliceDist hn) ≤ _
    rw [← hφEq, CircuitClass.corrPerSize_eq, monotoneCnfClass_eval, monotoneCnfClass_size,
      probEvent_middleSliceDist hn]
    have hchooseNe : (n.choose τ : ℝ) ≠ 0 := hchoosePos.ne'
    have hcancel : (n.choose τ : ℝ) *
        ((#((weightLayer n τ).filter fun x ↦ φ.eval x = true) : ℝ) / (n.choose τ : ℝ) /
          (φ.length : ℝ)) =
        (#((weightLayer n τ).filter fun x ↦ φ.eval x = true) : ℝ) / (φ.length : ℝ) := by
      field_simp
    rw [hcancel]
    set ℋ := cnfToHypergraph φ
    by_cases hnum0 : #((weightLayer n τ).filter fun x ↦ φ.eval x = true) = 0
    · rw [hnum0, Nat.cast_zero, zero_div]
      exact le_trans (by positivity) (le_csSup hTbdd ⟨ℋ₀, hℋ₀_ex, hℋ₀_min, hℋ₀_pos, rfl⟩)
    · have hne : ((weightLayer n τ).filter fun x ↦ φ.eval x = true).Nonempty :=
        card_pos.mp (Nat.pos_of_ne_zero hnum0)
      obtain ⟨x₀, hx₀⟩ := hne
      have hhit₀ : IsHittingSet ℋ (suppSet x₀) :=
        (eval_eq_true_iff_isHittingSet hφ.1 x₀).mp (mem_filter.mp hx₀).2
      have hcard₀ : (suppSet x₀).card = τ :=
        (card_suppSet x₀).trans (mem_weightLayer.mp (mem_filter.mp hx₀).1)
      have hge_all : ∀ S : Finset (Fin n), IsHittingSet ℋ S → τ ≤ S.card := by
        intro S hS
        let x : BitString n := fun i ↦ decide (i ∈ S)
        have hsupp : suppSet x = S := by ext i; simp [suppSet, x]
        have hφx : φ.eval x = true := (eval_eq_true_iff_isHittingSet hφ.1 x).mpr (hsupp ▸ hS)
        have hmaj : majority n x = true := hφ.2 x hφx
        have hw : τ ≤ weight x := majority_eq_true_iff.mp hmaj
        rwa [← card_suppSet, hsupp] at hw
      have hmin : minHittingSetSize ℋ = τ :=
        le_antisymm ((minHittingSetSize_le hhit₀).trans_eq hcard₀)
          (le_minHittingSetSize ⟨suppSet x₀, hhit₀⟩ hge_all)
      have hℋpos : 0 < #ℋ := by
        by_contra h0
        have hEmpty : ℋ = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero (not_lt.mp h0))
        have h0hit : IsHittingSet ℋ ∅ :=
          isHittingSet_iff.mpr fun e he ↦ (notMem_empty e (hEmpty ▸ he)).elim
        have := hge_all ∅ h0hit
        simp only [card_empty] at this
        omega
      have hnumEq : #((weightLayer n τ).filter fun x ↦ φ.eval x = true) = numMinHittingSets ℋ := by
        rw [numMinHittingSets_eq, hmin, ← hcountEq ℋ]
        congr 1; ext x; simp [ℋ, eval_eq_true_iff_isHittingSet hφ.1 x]
      have hleLen : (#ℋ : ℝ) ≤ (φ.length : ℝ) := by exact_mod_cast card_cnfToHypergraph_le φ
      calc (#((weightLayer n τ).filter fun x ↦ φ.eval x = true) : ℝ) / (φ.length : ℝ)
          ≤ (numMinHittingSets ℋ : ℝ) / (#ℋ : ℝ) := by
            rw [hnumEq]
            exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (Nat.cast_pos.mpr hℋpos) hleLen
        _ ≤ sSup TSet := le_csSup hTbdd ⟨ℋ, ⟨suppSet x₀, hhit₀⟩, hmin, hℋpos, rfl⟩

/-- **Corollary 9 (`cor:characterizingmajority`)**: For every `n ≥ 1`,
`1 / T(n, ⌈n/2⌉) ≤ L₃⁺(MAJ_n) / C(n, ⌈n/2⌉) ≤ (1 + n ln 2) / T(n, ⌈n/2⌉)`. -/
theorem cor_characterizing_majority {n : ℕ} (hn : 1 ≤ n) :
    1 / hypergraphT n ((n + 1) / 2) ≤
        (minMonotoneDepthThreeSize (majority n) : ℝ) / (n.choose ((n + 1) / 2) : ℝ) ∧
      (minMonotoneDepthThreeSize (majority n) : ℝ) / (n.choose ((n + 1) / 2) : ℝ) ≤
        (1 + (n : ℝ) * Real.log 2) / hypergraphT n ((n + 1) / 2) := by
  have hpos := minMonotoneDepthThreeSize_majority_pos hn
  have ⟨hlow, hup⟩ := duality_monotone_cnf monotone_majority hpos
  have hT := hypergraphT_eq_choose_mul_monotoneCnfCorr hn
  have hchoosePos : (0 : ℝ) < (n.choose ((n + 1) / 2) : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  have hDpos : 0 < monotoneCnfCorr (majority n) :=
    (admissible_monotoneCnfClass monotone_majority hpos).maxOneSidedCorr_pos
  rw [hT]
  constructor
  · rw [div_le_div_iff₀ (mul_pos hchoosePos hDpos) hchoosePos]
    have h1 : 1 ≤ (minMonotoneDepthThreeSize (majority n) : ℝ) * monotoneCnfCorr (majority n) := by
      have := mul_le_mul_of_nonneg_right hlow hDpos.le
      rwa [inv_mul_cancel₀ hDpos.ne'] at this
    nlinarith
  · rw [div_le_div_iff₀ hchoosePos (mul_pos hchoosePos hDpos)]
    have h2 : (minMonotoneDepthThreeSize (majority n) : ℝ) * monotoneCnfCorr (majority n) ≤
        1 + (n : ℝ) * Real.log 2 := by
      have := mul_le_mul_of_nonneg_right hup hDpos.le
      rwa [mul_assoc, inv_mul_cancel₀ hDpos.ne', mul_one] at this
    nlinarith

end Papers.arxiv_1705_03588
