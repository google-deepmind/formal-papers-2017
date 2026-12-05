module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arezoo Khatibi, Omid Khatibi, "Criteria for
   the Application of Double Exponential Transformation", arXiv:1704.05752 (v1),
   https://arxiv.org/abs/1704.05752. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Galerkin Projection Method on Complex Banach Spaces

This module formalizes Appendix A of Arezoo Khatibi and Omid Khatibi, *Criteria for the Application
of Double Exponential Transformation* (`arXiv:1704.05752v1`), under standard Lean axioms,
together with infinite-dimensional complex Hilbert space instantiations on $\ell^2(\mathbb{N})$
(`lp (fun _ : ℕ ↦ ℂ) 2`) and counterexamples to the coefficient-omission typo in the source text.

## Main declarations

- `Papers.arxiv_1704_05752.GalerkinProjection`: bounded finite-rank projection structure
  $P_n : X \to X$ on a complex Banach space $X$, equipped with basis vectors $\psi_0, \dots,
  \psi_{n-1}$ and biorthogonal bounded coordinate functionals.
- `Papers.arxiv_1704_05752.coord_sum_basis`, `Papers.arxiv_1704_05752.coord_proj`,
  `Papers.arxiv_1704_05752.coord_unique`, `Papers.arxiv_1704_05752.proj_idempotent`,
  `Papers.arxiv_1704_05752.proj_comp_proj`, `Papers.arxiv_1704_05752.linearIndependent_basis`,
  `Papers.arxiv_1704_05752.mem_range_proj_iff`: uniqueness of expansion coefficients,
  idempotence $P_n^2 = P_n$, linear independence of the basis, and characterization of
  $\mathrm{range}(P_n)$.
- `Papers.arxiv_1704_05752.galerkinMatrix`, `Papers.arxiv_1704_05752.proj_comp_apply_basis`,
  `Papers.arxiv_1704_05752.galerkinOperatorEq`, `Papers.arxiv_1704_05752.galerkinApproxEq`,
  `Papers.arxiv_1704_05752.galerkinLinearSystem`: the Galerkin matrix entries
  $c_{kj} = \mathrm{coord}(K \psi_k)_j$, the operator equation $(I - \lambda K) f = g$, the
  projected equation $(I - \lambda P_n K) f_n = P_n g$, and the reduced $n \times n$ linear system.
- `Papers.arxiv_1704_05752.galerkinApproxEq_iff_linearSystem`,
  `Papers.arxiv_1704_05752.galerkinApproxEq_exists_iff`: exact equivalence between the
  projected operator equation on $\mathrm{range}(P_n)$ and the finite-dimensional linear system.
- `Papers.arxiv_1704_05752.lpGalerkinProjection`,
  `Papers.arxiv_1704_05752.lp_infiniteDimensional`,
  `Papers.arxiv_1704_05752.galerkin_lp_witness`: canonical $n$-dimensional coordinate projection
  on the infinite-dimensional complex Hilbert space $\ell^2(\mathbb{N})$ and a nontrivial
  rank-two witness.
- `Papers.arxiv_1704_05752.appendixA_omitted_coeff_counterexample`,
  `Papers.arxiv_1704_05752.appendixA_omitted_coeff_shift_counterexample`: explicit
  $\ell^2(\mathbb{N})$ counterexamples showing that omitting the unknown multiplier $c_k$ inside
  the Galerkin sum produces vectors that fail the projected operator equation.

## Source correspondence

- `arXiv:1704.05752v1`, Appendix A (`GALERKIN METHOD`).

## Implementation notes

- In Appendix A of `arXiv:1704.05752v1`, when substituting $f_n = \sum_{k=1}^n c_k \psi_k$ into
  $(1 - \lambda p_n k) f_n = p_n g$ and expanding $p_n k \psi_k = \sum_{j=1}^n c_{kj} \psi_j$, the
  factor $c_k$ is omitted in the second sum, yielding $c_i - \lambda \sum_{k=1}^n c_{ki} = d_i$
  instead of the Galerkin system $c_i - \lambda \sum_{k=1}^n c_{ki} c_k = d_i$. Theorem
  `galerkinApproxEq_iff_linearSystem` establishes the corrected equivalence, and
  `appendixA_omitted_coeff_counterexample` and `appendixA_omitted_coeff_shift_counterexample`
  exhibit concrete $\ell^2(\mathbb{N})$ counterexamples to the unmultiplied equation.
-/

public section

namespace Papers.arxiv_1704_05752

noncomputable section

/-- Finite-rank bounded linear projection `proj : X →L[ℂ] X` on a complex normed space `X`,
represented via a finite basis `basis : Fin n → X` and biorthogonal continuous coordinate
functionals `coord : X →L[ℂ] (Fin n → ℂ)`. -/
@[ext]
structure GalerkinProjection (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] (n : ℕ) where
  /-- The bounded linear projection operator on `X`. -/
  proj : X →L[ℂ] X
  /-- The finite family of basis vectors in `X`. -/
  basis : Fin n → X
  /-- The bounded linear coordinate map extracting expansion coefficients in `ℂ^n`. -/
  coord : X →L[ℂ] (Fin n → ℂ)
  /-- Expansion of `proj f` as a finite linear combination of `basis`. -/
  proj_eq : ∀ f : X, proj f = ∑ k : Fin n, coord f k • basis k
  /-- Biorthogonality of `coord` and `basis`. -/
  coord_basis : ∀ j k : Fin n, coord (basis j) k = if j = k then 1 else 0

section Structural

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}

/-- Evaluating the `i`-th coordinate functional on a finite linear combination of `P.basis`
recovers the `i`-th scalar coefficient `c i`. -/
theorem coord_sum_basis (P : GalerkinProjection X n) (c : Fin n → ℂ) (i : Fin n) :
    P.coord (∑ k : Fin n, c k • P.basis k) i = c i := by
  rw [map_sum, Finset.sum_apply]
  have hterm : ∀ k : Fin n, P.coord (c k • P.basis k) i = if k = i then c k else 0 := by
    intro k
    rw [map_smul, Pi.smul_apply, smul_eq_mul, P.coord_basis k i]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun k _ => hterm k, Finset.sum_ite_eq']
  simp [Finset.mem_univ]

/-- Applying `P.coord` after `P.proj` leaves coordinates unchanged. -/
@[simp, grind =]
theorem coord_proj (P : GalerkinProjection X n) (f : X) :
    P.coord (P.proj f) = P.coord f := by
  ext i
  rw [P.proj_eq f, coord_sum_basis]

/-- Uniqueness of expansion coefficients: if `P.proj f = ∑ k, c k • P.basis k`, then `c` equals
`P.coord f`. -/
theorem coord_unique (P : GalerkinProjection X n) (f : X) (c : Fin n → ℂ)
    (hc : P.proj f = ∑ k : Fin n, c k • P.basis k) : c = P.coord f := by
  ext i
  rw [← coord_sum_basis P c i, ← hc, P.proj_eq f, coord_sum_basis]

/-- Idempotence of a Galerkin projection: `P.proj (P.proj f) = P.proj f` for all `f : X`. -/
@[simp, grind =]
theorem proj_idempotent (P : GalerkinProjection X n) (f : X) :
    P.proj (P.proj f) = P.proj f := by
  rw [P.proj_eq (P.proj f)]
  refine (Finset.sum_congr rfl fun k _ => ?_).trans (P.proj_eq f).symm
  rw [P.proj_eq f, coord_sum_basis]

/-- Operator composition form of idempotence: `P.proj.comp P.proj = P.proj`. -/
@[simp, grind =]
theorem proj_comp_proj (P : GalerkinProjection X n) : P.proj.comp P.proj = P.proj := by
  ext f
  exact proj_idempotent P f

/-- The basis vectors `P.basis : Fin n → X` of a Galerkin projection are linearly independent over
`ℂ`. -/
theorem linearIndependent_basis (P : GalerkinProjection X n) : LinearIndependent ℂ P.basis := by
  rw [linearIndependent_iff']
  intro s c hc i hi
  have hcoord : P.coord (∑ k ∈ s, c k • P.basis k) i = 0 := by
    rw [hc, map_zero, Pi.zero_apply]
  rw [map_sum, Finset.sum_apply] at hcoord
  have hterm : ∀ k ∈ s, P.coord (c k • P.basis k) i = if k = i then c k else 0 := by
    intro k _
    rw [map_smul, Pi.smul_apply, smul_eq_mul, P.coord_basis k i]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq'] at hcoord
  split_ifs at hcoord
  exact hcoord

/-- Characterization of the range of `P.proj`: an element `f : X` lies in the range of `P.proj`
if and only if `f` is a linear combination of `P.basis`. -/
theorem mem_range_proj_iff (P : GalerkinProjection X n) (f : X) :
    f ∈ LinearMap.range P.proj.toLinearMap ↔ ∃ c : Fin n → ℂ, f = ∑ k : Fin n, c k • P.basis k := by
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨P.coord x, P.proj_eq x⟩
  · rintro ⟨c, rfl⟩
    refine ⟨∑ k : Fin n, c k • P.basis k, ?_⟩
    change P.proj (∑ k : Fin n, c k • P.basis k) = ∑ k : Fin n, c k • P.basis k
    rw [P.proj_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [coord_sum_basis]

end Structural

section GalerkinEquation

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] {n : ℕ}

/-- The `(k, j)` Galerkin matrix entry `P.coord (K (P.basis k)) j` representing the `j`-th
coordinate of `P.proj (K (P.basis k))`. -/
@[expose]
def galerkinMatrix (P : GalerkinProjection X n) (K : X →L[ℂ] X) (k j : Fin n) : ℂ :=
  P.coord (K (P.basis k)) j

/-- Definitional unfolding lemma for `galerkinMatrix`. -/
theorem galerkinMatrix_def (P : GalerkinProjection X n) (K : X →L[ℂ] X) (k j : Fin n) :
    galerkinMatrix P K k j = P.coord (K (P.basis k)) j :=
  rfl

/-- Expansion of `P.proj (K (P.basis k))` in terms of `galerkinMatrix P K k j` and `P.basis j`. -/
theorem proj_comp_apply_basis (P : GalerkinProjection X n) (K : X →L[ℂ] X) (k : Fin n) :
    P.proj (K (P.basis k)) = ∑ j : Fin n, galerkinMatrix P K k j • P.basis j :=
  P.proj_eq (K (P.basis k))

/-- The infinite-dimensional operator equation `f - lam • K f = g` on `X`. -/
@[expose]
def galerkinOperatorEq (K : X →L[ℂ] X) (lam : ℂ) (f g : X) : Prop :=
  f - lam • K f = g

/-- Definitional unfolding lemma for `galerkinOperatorEq`. -/
theorem galerkinOperatorEq_def (K : X →L[ℂ] X) (lam : ℂ) (f g : X) :
    galerkinOperatorEq K lam f g ↔ f - lam • K f = g :=
  Iff.rfl

/-- The projected Galerkin approximation equation `fn - lam • P.proj (K fn) = P.proj g`. -/
@[expose]
def galerkinApproxEq (P : GalerkinProjection X n) (K : X →L[ℂ] X) (lam : ℂ) (fn g : X) : Prop :=
  fn - lam • P.proj (K fn) = P.proj g

/-- Definitional unfolding lemma for `galerkinApproxEq`. -/
theorem galerkinApproxEq_def (P : GalerkinProjection X n) (K : X →L[ℂ] X) (lam : ℂ) (fn g : X) :
    galerkinApproxEq P K lam fn g ↔ fn - lam • P.proj (K fn) = P.proj g :=
  Iff.rfl

/-- The finite-dimensional linear system of `n` equations in `n` unknowns `c : Fin n → ℂ`
associated with `galerkinApproxEq`:
`c i - lam * ∑ k : Fin n, galerkinMatrix P K k i * c k = P.coord g i` for all `i : Fin n`. -/
@[expose]
def galerkinLinearSystem (P : GalerkinProjection X n) (K : X →L[ℂ] X) (lam : ℂ) (g : X)
    (c : Fin n → ℂ) : Prop :=
  ∀ i : Fin n, c i - lam * ∑ k : Fin n, galerkinMatrix P K k i * c k = P.coord g i

/-- Definitional unfolding lemma for `galerkinLinearSystem`. -/
theorem galerkinLinearSystem_def (P : GalerkinProjection X n) (K : X →L[ℂ] X) (lam : ℂ) (g : X)
    (c : Fin n → ℂ) :
    galerkinLinearSystem P K lam g c ↔
      ∀ i : Fin n, c i - lam * ∑ k : Fin n, galerkinMatrix P K k i * c k = P.coord g i :=
  Iff.rfl

private theorem coord_proj_comp_sum_basis (P : GalerkinProjection X n) (K : X →L[ℂ] X)
    (c : Fin n → ℂ) (i : Fin n) :
    P.coord (P.proj (K (∑ k : Fin n, c k • P.basis k))) i =
      ∑ k : Fin n, galerkinMatrix P K k i * c k := by
  rw [coord_proj, map_sum, map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_smul, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rfl

/-- Equivalence between the projected Galerkin operator equation for `fn = ∑ k, c k • P.basis k`
and the finite-dimensional linear system `galerkinLinearSystem P K lam g c`. -/
theorem galerkinApproxEq_iff_linearSystem (P : GalerkinProjection X n) (K : X →L[ℂ] X)
    (lam : ℂ) (g : X) (c : Fin n → ℂ) :
    galerkinApproxEq P K lam (∑ k : Fin n, c k • P.basis k) g ↔
      galerkinLinearSystem P K lam g c := by
  rw [galerkinApproxEq, galerkinLinearSystem]
  set fn : X := ∑ k : Fin n, c k • P.basis k
  constructor
  · intro h i
    have hcoord := congrArg (fun x : X => P.coord x i) h
    rw [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      coord_sum_basis, coord_proj_comp_sum_basis, coord_proj] at hcoord
    exact hcoord
  · intro h
    have hprojK : P.proj (K fn) =
        ∑ i : Fin n, (∑ k : Fin n, galerkinMatrix P K k i * c k) • P.basis i := by
      rw [P.proj_eq (K fn)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← coord_proj P (K fn), coord_proj_comp_sum_basis]
    rw [hprojK, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hterm : ∀ i : Fin n,
        c i • P.basis i - lam • (∑ k : Fin n, galerkinMatrix P K k i * c k) • P.basis i =
          P.coord g i • P.basis i := by
      intro i
      rw [smul_smul, ← sub_smul, h i]
    exact (Finset.sum_congr rfl fun i _ => hterm i).trans (P.proj_eq g).symm

/-- Existence equivalence: the projected Galerkin equation admits a solution in the range of
`P.proj` if and only if the `n × n` complex linear system `galerkinLinearSystem P K lam g` admits
a solution `c : Fin n → ℂ`. -/
theorem galerkinApproxEq_exists_iff (P : GalerkinProjection X n) (K : X →L[ℂ] X)
    (lam : ℂ) (g : X) :
    (∃ fn ∈ LinearMap.range P.proj.toLinearMap, galerkinApproxEq P K lam fn g) ↔
      ∃ c : Fin n → ℂ, galerkinLinearSystem P K lam g c := by
  constructor
  · rintro ⟨fn, hfn, hEq⟩
    obtain ⟨c, rfl⟩ := (mem_range_proj_iff P fn).1 hfn
    exact ⟨c, (galerkinApproxEq_iff_linearSystem P K lam g c).1 hEq⟩
  · rintro ⟨c, hc⟩
    exact ⟨∑ k : Fin n, c k • P.basis k, (mem_range_proj_iff P _).2 ⟨c, rfl⟩,
      (galerkinApproxEq_iff_linearSystem P K lam g c).2 hc⟩

end GalerkinEquation

section HilbertInstantiation

@[simp]
private theorem lp_evalCLM_apply (i : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 i f = f i :=
  rfl

/-- Canonical `n`-dimensional coordinate Galerkin projection on the infinite-dimensional complex
Hilbert space `lp (fun _ : ℕ ↦ ℂ) 2`, projecting onto the first `n` standard basis vectors
`lp.single 2 k (1 : ℂ)`. -/
@[expose]
def lpGalerkinProjection (n : ℕ) : GalerkinProjection (lp (fun _ : ℕ ↦ ℂ) 2) n where
  proj := ∑ k : Fin n,
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 (k : ℕ)).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (k : ℕ))
  basis k := lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)
  coord := ContinuousLinearMap.pi fun k : Fin n => lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 (k : ℕ)
  proj_eq f := by
    rw [sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousLinearMap.comp_apply, lp.singleContinuousLinearMap_apply,
      ContinuousLinearMap.pi_apply, lp_evalCLM_apply]
    change lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (f (k : ℕ)) =
      f (k : ℕ) • lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ)
    rw [← lp.single_smul, smul_eq_mul, mul_one]
  coord_basis j k := by
    rw [ContinuousLinearMap.pi_apply, lp_evalCLM_apply]
    change lp.single (E := fun _ : ℕ ↦ ℂ) 2 (j : ℕ) (1 : ℂ) (k : ℕ) = if j = k then 1 else 0
    rw [lp.single_apply, Pi.single_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Fin.val_inj.1 h1.symm) h2
    · exact absurd (congrArg Fin.val h2.symm) h1
    · rfl

/-- Basis evaluation lemma for `lpGalerkinProjection`. -/
@[simp, grind =]
theorem lpGalerkinProjection_basis (n : ℕ) (k : Fin n) :
    (lpGalerkinProjection n).basis k = lp.single (E := fun _ : ℕ ↦ ℂ) 2 (k : ℕ) (1 : ℂ) :=
  rfl

/-- Coordinate evaluation lemma for `lpGalerkinProjection`. -/
@[simp, grind =]
theorem lpGalerkinProjection_coord (n : ℕ) (f : lp (fun _ : ℕ ↦ ℂ) 2) (k : Fin n) :
    (lpGalerkinProjection n).coord f k = f (k : ℕ) :=
  rfl

/-- The complex sequence space `lp (fun _ : ℕ ↦ ℂ) 2` is infinite-dimensional over `ℂ`,
established via the linear independence of `(lpGalerkinProjection (m + 1)).basis` for every
`m : ℕ`. -/
theorem lp_infiniteDimensional : ¬ FiniteDimensional ℂ (lp (fun _ : ℕ ↦ ℂ) 2) := by
  intro hfin
  set m : ℕ := Module.finrank ℂ (lp (fun _ : ℕ ↦ ℂ) 2)
  have hle : Fintype.card (Fin (m + 1)) ≤ m :=
    (linearIndependent_basis (lpGalerkinProjection (m + 1))).fintype_card_le_finrank
  rw [Fintype.card_fin] at hle
  exact Nat.not_succ_le_self m hle

/-- Bounded rank-one shift operator `f ↦ f 0 • e₁` on `lp (fun _ : ℕ ↦ ℂ) 2`, sending the zeroth
standard basis vector `e₀` to `e₁` and all higher standard basis vectors `eₖ` (`k ≥ 1`) to `0`. -/
@[expose]
def lpRankOneShiftOp : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 1).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)

/-- Evaluation formula for `lpRankOneShiftOp`. -/
@[simp, grind =]
theorem lpRankOneShiftOp_apply (f : lp (fun _ : ℕ ↦ ℂ) 2) :
    lpRankOneShiftOp f = lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (f 0) :=
  rfl

/-- Intended-domain witness on `lp (fun _ : ℕ ↦ ℂ) 2` for `n = 2`: with `K = lpRankOneShiftOp`,
`lam = 1`, and `g = lp.single 2 0 (1 : ℂ)`, the vector
`fn = lp.single 2 0 (1 : ℂ) + lp.single 2 1 (1 : ℂ)` solves
`galerkinApproxEq (lpGalerkinProjection 2) K 1 fn g`. -/
theorem galerkin_lp_witness :
    galerkinApproxEq (lpGalerkinProjection 2) lpRankOneShiftOp 1
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
        lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ))
      (lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)) := by
  set P := lpGalerkinProjection 2
  have hsum :
      lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ) +
          lp.single (E := fun _ : ℕ ↦ ℂ) 2 1 (1 : ℂ) =
        ∑ k : Fin 2, (fun _ : Fin 2 => (1 : ℂ)) k • P.basis k := by
    simp [Fin.sum_univ_two, P]
  rw [hsum, galerkinApproxEq_iff_linearSystem]
  intro i
  fin_cases i <;> simp [P, galerkinMatrix, Fin.sum_univ_two]

/-- Counterexample on `lp (fun _ : ℕ ↦ ℂ) 2` with `P = lpGalerkinProjection 2`, `lam = 1`,
`g = lp.single 2 0 (1 : ℂ)`, and the rank-one operator `K f = (f 0 + f 1) • e₁` (`e₀ ↦ e₁`,
`e₁ ↦ e₁`): the vector `c'` with `c' 0 = 1` and `c' 1 = 2` solves the unmultiplied equation
`∀ i : Fin 2, c' i - 1 * ∑ k : Fin 2, galerkinMatrix P K k i = P.coord g i`, yet
`∑ k : Fin 2, c' k • P.basis k` fails `galerkinApproxEq P K 1 _ g`. -/
theorem appendixA_omitted_coeff_counterexample :
    ∃ (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (c' : Fin 2 → ℂ),
      let P := lpGalerkinProjection 2
      let g : lp (fun _ : ℕ ↦ ℂ) 2 := lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (1 : ℂ)
      c' 0 = 1 ∧ c' 1 = 2 ∧
      (∀ i : Fin 2,
        c' i - 1 * ∑ k : Fin 2, galerkinMatrix P K k i = P.coord g i) ∧
      ¬ galerkinApproxEq P K 1 (∑ k : Fin 2, c' k • P.basis k) g := by
  let K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 :=
    (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 1).comp
      (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0 + lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 1)
  let c' : Fin 2 → ℂ := ![1, 2]
  refine ⟨K, c', rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [K, c', galerkinMatrix, Fin.sum_univ_two]; norm_num
  · rw [galerkinApproxEq_iff_linearSystem, galerkinLinearSystem]
    push Not
    refine ⟨1, ?_⟩
    simp [K, c', galerkinMatrix, Fin.sum_univ_two]

/-- Counterexample using `lpRankOneShiftOp` (`e₀ ↦ e₁`, `e₁ ↦ 0`), `P = lpGalerkinProjection 2`,
`lam = 1`, and `g = lp.single 2 0 (2 : ℂ)`: the vector `c'` with `c' 0 = 2` and `c' 1 = 1` solves
the unmultiplied equation
`∀ i : Fin 2, c' i - 1 * ∑ k : Fin 2, galerkinMatrix P K k i = P.coord g i`,
yet `∑ k : Fin 2, c' k • P.basis k` fails `galerkinApproxEq P lpRankOneShiftOp 1 _ g`. -/
theorem appendixA_omitted_coeff_shift_counterexample :
    ∃ (g : lp (fun _ : ℕ ↦ ℂ) 2) (c' : Fin 2 → ℂ),
      let P := lpGalerkinProjection 2
      c' 0 = 2 ∧ c' 1 = 1 ∧
      (∀ i : Fin 2,
        c' i - 1 * ∑ k : Fin 2, galerkinMatrix P lpRankOneShiftOp k i = P.coord g i) ∧
      ¬ galerkinApproxEq P lpRankOneShiftOp 1 (∑ k : Fin 2, c' k • P.basis k) g := by
  let c' : Fin 2 → ℂ := ![2, 1]
  refine ⟨lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (2 : ℂ), c', rfl, rfl, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [c', galerkinMatrix, Fin.sum_univ_two]
  · rw [galerkinApproxEq_iff_linearSystem, galerkinLinearSystem]
    push Not
    refine ⟨1, ?_⟩
    simp [c', galerkinMatrix, Fin.sum_univ_two]
    norm_num

end HilbertInstantiation

end

end Papers.arxiv_1704_05752
