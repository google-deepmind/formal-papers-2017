module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramakrishna Tipireddy, Panos Stinis,
   Alexandre Tartakovsky, "Stochastic basis adaptation and spatial domain decomposition for PDEs
   with random coefficients", arXiv:1709.02488v1, https://arxiv.org/abs/1709.02488. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Topology.MetricSpace.Basic
public import Papers.arxiv_1709_02488.BasisAdaptation
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.NumericalAnalysis.LinearAlgebra.Preconditioning

/-!
# Neumann–Neumann Domain Decomposition, Cross-Subdomain Projection, and Computational Cost

This module formalizes under standard Lean axioms Section 4 (Subsections 4.1–4.3) of Tipireddy,
Stinis, and Tartakovsky, *Stochastic basis adaptation and spatial domain decomposition for PDEs
with random coefficients* (`arXiv:1709.02488v1`):

1. **Subdomain Interface Geometry (`globalInterface`, `subdomainInterface`)**:
   $\Gamma = \bigl(\bigcup_s \partial D_s\bigr) \setminus \partial D$ and
   $\Gamma_s = \Gamma \cap \partial D_s$ in any `TopologicalSpace E`, proving
   $\Gamma_s \subseteq \Gamma$, $\bigcup_s \Gamma_s = \Gamma$, and $\Gamma = \emptyset$ when
   $N_D = 1$.
2. **Deterministic Non-Iterative & Iterative Neumann–Neumann (`subdomainSchur`,
   `subdomainSchurRhs`, `globalSchurMatrix`, `globalSchurRhs`, `nnGlobalInterfaceSol`,
   `nnSubdomainInteriorSol`, `nnRichardsonStep`, `nnPrecondOp`)**: exact block Schur complement
   elimination on canonical `Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ`, SPD inheritance when
   `⋂ s, ker R_s = {0}`, global-to-subdomain equivalence (`nnNonIterative_solves_all_subdomains`),
   iterative flux-residual identity `r_Γ = -(g_Γ - S_Γ *ᵥ u_Γ^n)`, general SPD preconditioned
   Richardson convergence in both the `S_Γ`-energy norm and Euclidean norm for `0 < θ < 2 / L`
   (`norm_nnRichardson_error_le_pow`), and a `Fin 1 ⊕ Fin 1` counterexample for the printed
   `(D_i)` typo `f^s_Γ` (`nnResidual_typo_ne_neg_schurResidual`).
3. **Stochastic Cross-Subdomain Projection & Non-Iterative N–N (`nnCrossBasisMap`,
   `projectToSubdomainPC`, `stochasticNNInterfaceSol`, `stochasticNNInteriorSol`)**:
   cross-subdomain basis rotation `A_{s'} A_s⁻¹`, collocation projection exactness
   (`projectToSubdomainPC_eq_self`), and full-dimension equivalence
   (`stochasticNN_solves_full_dim_system`) when `r = d`.
4. **Flop Complexity Models & Speedup Ratios (`luSolveFlops`, `fullPCCollocFlops`,
   `ddReducedCollocFlops`, `projectionFlops`, `costRatio`, `costRatioWithProj`)**: exact
   algebraic decomposition of LU, collocation, and projection flop counts and `1 < costRatio`
   theorems.

## Main declarations

* `Papers.arxiv_1709_02488.globalInterface`, `Papers.arxiv_1709_02488.subdomainInterface`,
  `Papers.arxiv_1709_02488.iUnion_subdomainInterface`,
  `Papers.arxiv_1709_02488.subdomainSchur`, `Papers.arxiv_1709_02488.subdomainSchurRhs`,
  `Papers.arxiv_1709_02488.globalSchurMatrix`, `Papers.arxiv_1709_02488.globalSchurRhs`,
  `Papers.arxiv_1709_02488.posDef_globalSchurMatrix`,
  `Papers.arxiv_1709_02488.nnNonIterative_solves_all_subdomains`,
  `Papers.arxiv_1709_02488.nnResidual_eq_neg_schurResidual`,
  `Papers.arxiv_1709_02488.posDef_nnPrecondOp`,
  `Papers.arxiv_1709_02488.nnRichardsonStep_eq_precondRichardson`,
  `Papers.arxiv_1709_02488.posDef_sqrt_schur_mul_precond_mul_sqrt`,
  `Papers.arxiv_1709_02488.spectrum_sqrt_schur_mul_precond_mul_sqrt`,
  `Papers.arxiv_1709_02488.norm_nnRichardson_error_le_pow`,
  `Papers.arxiv_1709_02488.nnResidual_typo_ne_neg_schurResidual`,
  `Papers.arxiv_1709_02488.nnCrossBasisMap`, `Papers.arxiv_1709_02488.projectToSubdomainPC`,
  `Papers.arxiv_1709_02488.projectToSubdomainPC_eq_self`,
  `Papers.arxiv_1709_02488.stochasticNNInterfaceSol`,
  `Papers.arxiv_1709_02488.stochasticNNInteriorSol`,
  `Papers.arxiv_1709_02488.stochasticNN_solves_full_dim_system`,
  `Papers.arxiv_1709_02488.luSolveFlops`, `Papers.arxiv_1709_02488.fullPCCollocFlops`,
  `Papers.arxiv_1709_02488.ddReducedCollocFlops`, `Papers.arxiv_1709_02488.projectionFlops`,
  `Papers.arxiv_1709_02488.costRatio_gt_one`,
  `Papers.arxiv_1709_02488.costRatioWithProj_gt_one`.

## Source correspondence

Corresponds to `JUQ_StochDD_revision_final.tex` (`arXiv:1709.02488v1`), lines 273–458:
Section 4, Subsections 4.1 (Eqs. (31)–(40)), 4.2 (Eqs. (41)–(42), Algorithms 1–2), and 4.3
(Eq. (43)).

## Formalization Notes

In Subsection 4.1 (Eq. (32), line 326 of `arXiv:1709.02488v1`), the interior Dirichlet subproblem
`(D_i)` prints right-hand side $f^s_\Gamma$ instead of $f^s_I$ (contrast Eqs. (31) and (40)). With
$f^s_I$, the flux residual identity `r_Γ = -(g_Γ - S_Γ u_Γ^n)` (Eq. (36)) holds unconditionally;
using $f^s_\Gamma$ in `(D_i)` fails on explicit diagonal/coupled SPD systems whenever
$f^s_I \ne f^s_\Gamma$ (`nnResidual_typo_ne_neg_schurResidual`).
-/

public section

noncomputable section

open Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace MatrixOrder

namespace Papers.arxiv_1709_02488

/-! ### 1. Subdomain Interface Geometry -/

section InterfaceGeometry

variable {E : Type*} [TopologicalSpace E]

/-- Global subdomain interface
$\Gamma = (\bigcup_{s=1}^{N_D} \partial D_s) \setminus \partial D$. -/
def globalInterface {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) : Set E :=
  (⋃ s : Fin N_D, frontier (Ds s)) \ frontier D

/-- Definitional expansion of `globalInterface`. -/
theorem globalInterface_def {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) :
    globalInterface D Ds = (⋃ s : Fin N_D, frontier (Ds s)) \ frontier D := by rfl

/-- Membership characterization for `globalInterface`. -/
@[simp, grind =]
theorem mem_globalInterface_iff {N_D : ℕ} {D : Set E} {Ds : Fin N_D → Set E} {x : E} :
    x ∈ globalInterface D Ds ↔ (∃ s : Fin N_D, x ∈ frontier (Ds s)) ∧ x ∉ frontier D := by
  simp [globalInterface_def]

/-- Local subdomain interface $\Gamma_s = \Gamma \cap \partial D_s$. -/
def subdomainInterface {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) (s : Fin N_D) : Set E :=
  globalInterface D Ds ∩ frontier (Ds s)

/-- Definitional expansion of `subdomainInterface`. -/
theorem subdomainInterface_def {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) (s : Fin N_D) :
    subdomainInterface D Ds s = globalInterface D Ds ∩ frontier (Ds s) := by rfl

/-- Membership characterization for `subdomainInterface`. -/
@[simp, grind =]
theorem mem_subdomainInterface_iff {N_D : ℕ} {D : Set E} {Ds : Fin N_D → Set E} {s : Fin N_D}
    {x : E} : x ∈ subdomainInterface D Ds s ↔ x ∈ globalInterface D Ds ∧ x ∈ frontier (Ds s) :=
  Iff.rfl

/-- Each subdomain interface $\Gamma_s$ is contained in the global interface $\Gamma$. -/
theorem subdomainInterface_subset_globalInterface {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E)
    (s : Fin N_D) : subdomainInterface D Ds s ⊆ globalInterface D Ds := Set.inter_subset_left

/-- Union of all local subdomain interfaces equals the global interface:
$\bigcup_s \Gamma_s = \Gamma$. -/
theorem iUnion_subdomainInterface {N_D : ℕ} (D : Set E) (Ds : Fin N_D → Set E) :
    (⋃ s : Fin N_D, subdomainInterface D Ds s) = globalInterface D Ds := by
  ext x; simp only [Set.mem_iUnion, mem_subdomainInterface_iff, mem_globalInterface_iff]
  exact ⟨fun ⟨s, ⟨_, hD⟩, hs⟩ ↦ ⟨⟨s, hs⟩, hD⟩, fun ⟨⟨s, hs⟩, hD⟩ ↦ ⟨s, ⟨⟨s, hs⟩, hD⟩, hs⟩⟩

/-- When `N_D = 1` and `Ds 0 = D`, the global interface `globalInterface D Ds` is empty. -/
theorem globalInterface_eq_empty_of_one (D : Set E) (Ds : Fin 1 → Set E) (h0 : Ds 0 = D) :
    globalInterface D Ds = ∅ := by
  ext x; simp [mem_globalInterface_iff, Fin.exists_fin_one, h0]

/-- For the 1D decomposition of `(0, 2)` into `(0, 1]` and `(1, 2)` on `ℝ`, the global interface
consists of the single interior point `{1}` shared by both subdomain boundaries. -/
theorem globalInterface_Ioo_two_subdomains :
    let D : Set ℝ := Set.Ioo 0 2
    let Ds : Fin 2 → Set ℝ := ![Set.Ioc 0 1, Set.Ioo 1 2]
    IsNonOverlappingDecomp D Ds ∧ globalInterface D Ds = {1} ∧
      subdomainInterface D Ds 0 = {1} ∧ subdomainInterface D Ds 1 = {1} := by
  dsimp only
  have hpart : IsNonOverlappingDecomp (Set.Ioo (0 : ℝ) 2) ![Set.Ioc 0 1, Set.Ioo 1 2] := by
    rw [isNonOverlappingDecomp_iff]; refine ⟨?_, ?_⟩
    · ext x; simp only [Set.mem_Ioo, Set.mem_iUnion, Fin.exists_fin_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Set.mem_Ioc]
      exact ⟨fun ⟨h0, h2⟩ ↦ (le_or_gt x 1).imp (fun h1 ↦ ⟨h0, h1⟩) (fun h1 ↦ ⟨h1, h2⟩),
        fun h ↦ h.elim (fun ⟨h0, h1⟩ ↦ ⟨by linarith, by linarith⟩)
          (fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩)⟩
    · intro i j hij; fin_cases i <;> fin_cases j
      · exact False.elim (hij rfl)
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.2, hx2.1]
      · exact Set.disjoint_left.mpr fun x hx1 hx2 ↦ by linarith [hx1.1, hx2.2]
      · exact False.elim (hij rfl)
  have hfD : frontier (Set.Ioo (0 : ℝ) 2) = {0, 2} := frontier_Ioo (by norm_num)
  have hf0 : frontier (Set.Ioc (0 : ℝ) 1) = {0, 1} := frontier_Ioc (by norm_num)
  have hf1 : frontier (Set.Ioo (1 : ℝ) 2) = {1, 2} := frontier_Ioo (by norm_num)
  have hG : globalInterface (Set.Ioo (0 : ℝ) 2) ![Set.Ioc 0 1, Set.Ioo 1 2] = {1} := by
    ext x; simp only [mem_globalInterface_iff, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one, hf0, hf1, hfD, Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨h, hne⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨Or.inl (Or.inr rfl), by norm_num⟩⟩
    rcases h with (rfl | rfl) | (rfl | rfl) <;> simp_all
  refine ⟨hpart, hG, ?_, ?_⟩
  · ext x; simp only [mem_subdomainInterface_iff, hG, Matrix.cons_val_zero, hf0,
      Set.mem_singleton_iff, Set.mem_insert_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inr h⟩⟩
  · ext x; simp only [mem_subdomainInterface_iff, hG, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hf1, Set.mem_singleton_iff, Set.mem_insert_iff]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩

end InterfaceGeometry

/-! ### 2. Deterministic Block Schur Elimination and Iterative / Non-Iterative N–N -/

section DeterministicNN

/-- Symmetry and interior positive definiteness of the `2 × 2` blocks of a positive-definite
block matrix `K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ`. -/
theorem posDef_toBlocks {ιI ιΓ : Type*} {K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ} (hpos : K.PosDef) :
    K.toBlocks₁₁.PosDef ∧ K.toBlocks₁₁ᵀ = K.toBlocks₁₁ ∧
      K.toBlocks₂₁ = K.toBlocks₁₂ᵀ ∧ K.toBlocks₂₂ᵀ = K.toBlocks₂₂ := by
  have hKII : K.toBlocks₁₁.PosDef := hpos.submatrix Sum.inl_injective
  have hsymm : Kᵀ = K := by simpa [conjTranspose_eq_transpose_of_trivial] using hpos.isHermitian.eq
  rw [← Matrix.fromBlocks_toBlocks K, fromBlocks_transpose, fromBlocks_inj] at hsymm
  exact ⟨hKII, hsymm.1, hsymm.2.2.1.symm, hsymm.2.2.2⟩

/-- Local subdomain Schur complement matrix
$S^s_\Gamma = K^s_{\Gamma\Gamma} - K^s_{\Gamma I} (K^s_{II})^{-1} K^s_{I\Gamma}$. -/
def subdomainSchur {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ) : Matrix ιΓ ιΓ ℝ :=
  K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂

/-- Definitional expansion of `subdomainSchur`. -/
theorem subdomainSchur_def {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ) :
    subdomainSchur K = K.toBlocks₂₂ - K.toBlocks₂₁ * K.toBlocks₁₁⁻¹ * K.toBlocks₁₂ := by rfl

/-- Connection between `subdomainSchur` and the generalized `(1,1)` Schur complement
`Matrix.genSchurComplement₁₁`. -/
theorem subdomainSchur_eq_genSchurComplement₁₁ {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ) :
    subdomainSchur K =
      Matrix.genSchurComplement₁₁ K.toBlocks₁₂ K.toBlocks₂₁ K.toBlocks₂₂ K.toBlocks₁₁⁻¹ := by rfl

/-- Local subdomain Schur right-hand side
$g^s_\Gamma = f^s_\Gamma - K^s_{\Gamma I} (K^s_{II})^{-1} f^s_I$. -/
def subdomainSchurRhs {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ) (f_I : ιI → ℝ) (f_Γ : ιΓ → ℝ) : ιΓ → ℝ :=
  f_Γ - K.toBlocks₂₁ *ᵥ (K.toBlocks₁₁⁻¹ *ᵥ f_I)

/-- Definitional expansion of `subdomainSchurRhs`. -/
theorem subdomainSchurRhs_def {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ) (f_I : ιI → ℝ) (f_Γ : ιΓ → ℝ) :
    subdomainSchurRhs K f_I f_Γ = f_Γ - K.toBlocks₂₁ *ᵥ (K.toBlocks₁₁⁻¹ *ᵥ f_I) := by rfl

/-- Positive definiteness of the local Schur complement `subdomainSchur K` whenever `K.PosDef`
holds. -/
theorem posDef_subdomainSchur {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI] [Finite ιΓ]
    {K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ} (hpos : K.PosDef) : (subdomainSchur K).PosDef := by
  classical
  let _ : Fintype ιΓ := Fintype.ofFinite ιΓ
  rcases posDef_toBlocks hpos with ⟨hKII, _, hΓI, _⟩
  let _ : Invertible K.toBlocks₁₁ := hKII.isUnit.invertible
  have hpos' :
      (Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₁₂ᴴ K.toBlocks₂₂).PosDef := by
    have hKeq : Matrix.fromBlocks K.toBlocks₁₁ K.toBlocks₁₂ K.toBlocks₁₂ᴴ K.toBlocks₂₂ = K := by
      rw [conjTranspose_eq_transpose_of_trivial, ← hΓI, Matrix.fromBlocks_toBlocks]
    exact hKeq.symm ▸ hpos
  have hsymm_s : (subdomainSchur K).IsHermitian := by
    have hH :=
      (IsHermitian.fromBlocks₁₁ K.toBlocks₁₂ K.toBlocks₂₂ hKII.isHermitian).mp hpos'.isHermitian
    simpa [subdomainSchur_def, hΓI, conjTranspose_eq_transpose_of_trivial] using hH
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsymm_s fun y hy ↦ ?_
  have hne : -((K.toBlocks₁₁⁻¹ * K.toBlocks₁₂) *ᵥ y) ⊕ᵥ y ≠ 0 := fun h0 ↦
    hy (funext fun j ↦ by simpa using congrFun h0 (Sum.inr j))
  have hq := hpos'.dotProduct_mulVec_pos hne
  rw [dotProduct_mulVec, schur_complement_eq₁₁ K.toBlocks₁₂ K.toBlocks₂₂ _ _ hKII.isHermitian,
    neg_add_cancel, dotProduct_zero, zero_add, ← dotProduct_mulVec] at hq
  simpa [subdomainSchur_def, hΓI, conjTranspose_eq_transpose_of_trivial] using hq

/-- Local block elimination equivalence for a single subdomain with `K.toBlocks₁₁.PosDef`:
`K *ᵥ Sum.elim u_I u_Γ = Sum.elim f_I f_Γ` if and only if
`u_I = K.toBlocks₁₁⁻¹ *ᵥ (f_I - K.toBlocks₁₂ *ᵥ u_Γ)` and
`subdomainSchur K *ᵥ u_Γ = subdomainSchurRhs K f_I f_Γ`. -/
theorem blockSystem_mulVec_sum_elim_iff {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI] [Fintype ιΓ]
    {K : Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ} (hKII : K.toBlocks₁₁.PosDef)
    (f_I u_I : ιI → ℝ) (f_Γ u_Γ : ιΓ → ℝ) :
    K *ᵥ Sum.elim u_I u_Γ = Sum.elim f_I f_Γ ↔
      u_I = K.toBlocks₁₁⁻¹ *ᵥ (f_I - K.toBlocks₁₂ *ᵥ u_Γ) ∧
        subdomainSchur K *ᵥ u_Γ = subdomainSchurRhs K f_I f_Γ := by
  have hdet : IsUnit K.toBlocks₁₁.det := isUnit_iff_ne_zero.mpr hKII.det_pos.ne'
  rw [← Matrix.fromBlocks_toBlocks K, fromBlocks_mulVec]
  have hsum : ∀ (a c : ιI → ℝ) (b d : ιΓ → ℝ),
      Sum.elim a b = Sum.elim c d ↔ a = c ∧ b = d := fun a c b d ↦
    ⟨fun h ↦ ⟨funext fun i ↦ by simpa using congrFun h (Sum.inl i),
      funext fun j ↦ by simpa using congrFun h (Sum.inr j)⟩, fun ⟨h1, h2⟩ ↦ by rw [h1, h2]⟩
  simp only [hsum]
  constructor
  · rintro ⟨h1, h2⟩
    have huI : u_I = K.toBlocks₁₁⁻¹ *ᵥ (f_I - K.toBlocks₁₂ *ᵥ u_Γ) := by
      have hK_eq : K.toBlocks₁₁ *ᵥ u_I = f_I - K.toBlocks₁₂ *ᵥ u_Γ := eq_sub_of_add_eq h1
      calc u_I = (K.toBlocks₁₁⁻¹ * K.toBlocks₁₁) *ᵥ u_I := by
            rw [nonsing_inv_mul K.toBlocks₁₁ hdet, one_mulVec]
        _ = K.toBlocks₁₁⁻¹ *ᵥ (K.toBlocks₁₁ *ᵥ u_I) := (mulVec_mulVec _ _ _).symm
        _ = K.toBlocks₁₁⁻¹ *ᵥ (f_I - K.toBlocks₁₂ *ᵥ u_Γ) := by rw [hK_eq]
    refine ⟨huI, ?_⟩
    rw [subdomainSchur_def, subdomainSchurRhs_def]
    rw [huI] at h2
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, sub_mulVec, mulVec_sub, Matrix.mul_assoc,
      ← mulVec_mulVec] at h2 ⊢
    ext j; have hj := congrFun h2 j; dsimp at hj ⊢; linarith
  · rintro ⟨rfl, hs⟩
    refine ⟨?_, ?_⟩
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.fromBlocks_toBlocks, mulVec_mulVec,
        mul_nonsing_inv K.toBlocks₁₁ hdet, one_mulVec, sub_add_cancel]
    · rw [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.fromBlocks_toBlocks]
      rw [subdomainSchur_def, subdomainSchurRhs_def] at hs
      simp only [sub_mulVec, mulVec_sub, Matrix.mul_assoc, ← mulVec_mulVec] at hs ⊢
      ext j; have hj := congrFun hs j; dsimp at hj ⊢; linarith

/-- Global assembled Schur complement matrix $S_\Gamma = \sum_{s=1}^{N_D} R_s^T S^s_\Gamma R_s$. -/
def globalSchurMatrix {N_D : ℕ} {ιΓ : Type*} {ιI_s ιΓ_s : Fin N_D → Type*}
    [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) : Matrix ιΓ ιΓ ℝ :=
  ∑ s : Fin N_D, (R s)ᵀ * subdomainSchur (K s) * R s

/-- Definitional expansion of `globalSchurMatrix`. -/
theorem globalSchurMatrix_def {N_D : ℕ} {ιΓ : Type*} {ιI_s ιΓ_s : Fin N_D → Type*}
    [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) :
    globalSchurMatrix K R = ∑ s : Fin N_D, (R s)ᵀ * subdomainSchur (K s) * R s := by rfl

/-- Global assembled Schur right-hand side $g_\Gamma = \sum_{s=1}^{N_D} R_s^T g^s_\Gamma$. -/
def globalSchurRhs {N_D : ℕ} {ιΓ : Type*} {ιI_s ιΓ_s : Fin N_D → Type*}
    [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) : ιΓ → ℝ :=
  ∑ s : Fin N_D, (R s)ᵀ *ᵥ subdomainSchurRhs (K s) (f_I s) (f_Γ s)

/-- Definitional expansion of `globalSchurRhs`. -/
theorem globalSchurRhs_def {N_D : ℕ} {ιΓ : Type*} {ιI_s ιΓ_s : Fin N_D → Type*}
    [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) :
    globalSchurRhs K f_I f_Γ R =
      ∑ s : Fin N_D, (R s)ᵀ *ᵥ subdomainSchurRhs (K s) (f_I s) (f_Γ s) := by rfl

private lemma posDef_sum_transpose_mul_mul {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιΓ_s s)] {M : ∀ s, Matrix (ιΓ_s s) (ιΓ_s s) ℝ}
    (hM : ∀ s, (M s).PosDef) (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ)
    (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    (∑ s : Fin N_D, (R s)ᵀ * M s * R s).PosDef := by
  have hterm : ∀ s, ((R s)ᵀ * M s * R s).PosSemidef := fun s ↦ by
    simpa [conjTranspose_eq_transpose_of_trivial] using
      (hM s).posSemidef.conjTranspose_mul_mul_same (R s)
  have hsum_psd : (∑ s : Fin N_D, (R s)ᵀ * M s * R s).PosSemidef :=
    Finset.sum_induction (fun s ↦ (R s)ᵀ * M s * R s)
      Matrix.PosSemidef (fun _ _ ha hb ↦ ha.add hb) Matrix.PosSemidef.zero fun s _ ↦ hterm s
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hsum_psd.isHermitian fun v hv ↦ ?_
  rw [star_trivial, sum_mulVec, dotProduct_sum]
  have hnn : ∀ s : Fin N_D, 0 ≤ v ⬝ᵥ (((R s)ᵀ * M s * R s) *ᵥ v) := fun s ↦ by
    simpa [star_trivial] using (hterm s).dotProduct_mulVec_nonneg v
  rcases (by by_contra h; push Not at h; exact hv (hcov v h) : ∃ s₀, R s₀ *ᵥ v ≠ 0) with ⟨s₀, hs₀⟩
  refine Finset.sum_pos' (fun s _ ↦ hnn s) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  have hquad : v ⬝ᵥ (((R s₀)ᵀ * M s₀ * R s₀) *ᵥ v) =
      (R s₀ *ᵥ v) ⬝ᵥ (M s₀ *ᵥ (R s₀ *ᵥ v)) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose, ← mulVec_mulVec]
  rw [hquad]; simpa [star_trivial] using (hM s₀).dotProduct_mulVec_pos hs₀

/-- When each subdomain block matrix is SPD and the restriction matrices `R s` have trivial common
kernel (`∀ v, (∀ s, R s *ᵥ v = 0) → v = 0`), `globalSchurMatrix K R` is symmetric positive
definite (`PosDef`). -/
theorem posDef_globalSchurMatrix {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ}
    (hpos : ∀ s, (K s).PosDef) (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ)
    (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) : (globalSchurMatrix K R).PosDef :=
  posDef_sum_transpose_mul_mul (fun s ↦ posDef_subdomainSchur (hpos s)) R hcov

/-- Global non-iterative Neumann–Neumann interface solution $u_\Gamma = S_\Gamma^{-1} g_\Gamma$. -/
def nnGlobalInterfaceSol {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) : ιΓ → ℝ :=
  (globalSchurMatrix K R)⁻¹ *ᵥ globalSchurRhs K f_I f_Γ R

/-- Definitional expansion of `nnGlobalInterfaceSol`. -/
theorem nnGlobalInterfaceSol_def {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) :
    nnGlobalInterfaceSol K f_I f_Γ R =
      (globalSchurMatrix K R)⁻¹ *ᵥ globalSchurRhs K f_I f_Γ R := by rfl

/-- Local interior solution recovered from the global interface vector $u_\Gamma$:
$u^s_I = (K^s_{II})^{-1} (f^s_I - K^s_{I\Gamma} R_s u_\Gamma)$. -/
def nnSubdomainInteriorSol {ιΓ ιI_s ιΓ_s : Type*} [Fintype ιI_s] [DecidableEq ιI_s] [Fintype ιΓ]
    [Fintype ιΓ_s] (K_s : Matrix (ιI_s ⊕ ιΓ_s) (ιI_s ⊕ ιΓ_s) ℝ) (f_I_s : ιI_s → ℝ)
    (R_s : Matrix ιΓ_s ιΓ ℝ) (u_Γ : ιΓ → ℝ) : ιI_s → ℝ :=
  K_s.toBlocks₁₁⁻¹ *ᵥ (f_I_s - K_s.toBlocks₁₂ *ᵥ (R_s *ᵥ u_Γ))

/-- Definitional expansion of `nnSubdomainInteriorSol`. -/
theorem nnSubdomainInteriorSol_def {ιΓ ιI_s ιΓ_s : Type*} [Fintype ιI_s] [DecidableEq ιI_s]
    [Fintype ιΓ] [Fintype ιΓ_s] (K_s : Matrix (ιI_s ⊕ ιΓ_s) (ιI_s ⊕ ιΓ_s) ℝ) (f_I_s : ιI_s → ℝ)
    (R_s : Matrix ιΓ_s ιΓ ℝ) (u_Γ : ιΓ → ℝ) :
    nnSubdomainInteriorSol K_s f_I_s R_s u_Γ =
      K_s.toBlocks₁₁⁻¹ *ᵥ (f_I_s - K_s.toBlocks₁₂ *ᵥ (R_s *ᵥ u_Γ)) := by rfl

/-- **Deterministic Non-Iterative Neumann–Neumann Theorem**: under SPD subdomain matrices and
covering restrictions `R`, `u_Γ = nnGlobalInterfaceSol K f_I f_Γ R` is the unique solution to
`S_Γ *ᵥ u_Γ = g_Γ`, and the induced interior states
`u^s_I = nnSubdomainInteriorSol (K s) (f_I s) (R s) u_Γ` satisfy every subdomain interior equation
and interface flux-balance equation
`∑ s, R_sᵀ *ᵥ (K^s_ΓI u^s_I + K^s_ΓΓ R_s u_Γ) = ∑ s, R_sᵀ *ᵥ f^s_Γ`. -/
theorem nnNonIterative_solves_all_subdomains {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ}
    (hpos : ∀ s, (K s).PosDef) (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    let u_Γ := nnGlobalInterfaceSol K f_I f_Γ R
    let u_I := fun s ↦ nnSubdomainInteriorSol (K s) (f_I s) (R s) u_Γ
    globalSchurMatrix K R *ᵥ u_Γ = globalSchurRhs K f_I f_Γ R ∧
      (∀ s, (K s).toBlocks₁₁ *ᵥ u_I s + (K s).toBlocks₁₂ *ᵥ (R s *ᵥ u_Γ) = f_I s) ∧
      (∑ s : Fin N_D, (R s)ᵀ *ᵥ
          ((K s).toBlocks₂₁ *ᵥ u_I s + (K s).toBlocks₂₂ *ᵥ (R s *ᵥ u_Γ)) =
        ∑ s : Fin N_D, (R s)ᵀ *ᵥ f_Γ s) := by
  intro u_Γ u_I
  have hS_pos : (globalSchurMatrix K R).PosDef := posDef_globalSchurMatrix hpos R hcov
  have hS_det : IsUnit (globalSchurMatrix K R).det := isUnit_iff_ne_zero.mpr hS_pos.det_pos.ne'
  have hschur : globalSchurMatrix K R *ᵥ u_Γ = globalSchurRhs K f_I f_Γ R := by
    rw [show u_Γ = nnGlobalInterfaceSol K f_I f_Γ R from rfl, nnGlobalInterfaceSol_def,
      mulVec_mulVec, mul_nonsing_inv _ hS_det, one_mulVec]
  have hint : ∀ s, (K s).toBlocks₁₁ *ᵥ u_I s + (K s).toBlocks₁₂ *ᵥ (R s *ᵥ u_Γ) = f_I s :=
    fun s ↦ by
      have hK_det : IsUnit (K s).toBlocks₁₁.det :=
        isUnit_iff_ne_zero.mpr (posDef_toBlocks (hpos s)).1.det_pos.ne'
      dsimp only [u_I, nnSubdomainInteriorSol]
      rw [mulVec_mulVec, mul_nonsing_inv _ hK_det, one_mulVec, sub_add_cancel]
  refine ⟨hschur, hint, sub_eq_zero.mp ?_⟩
  have hloc : ∀ s, (K s).toBlocks₂₁ *ᵥ u_I s + (K s).toBlocks₂₂ *ᵥ (R s *ᵥ u_Γ) - f_Γ s =
      subdomainSchur (K s) *ᵥ (R s *ᵥ u_Γ) - subdomainSchurRhs (K s) (f_I s) (f_Γ s) := fun s ↦ by
    dsimp only [u_I, nnSubdomainInteriorSol]
    rw [subdomainSchur_def, subdomainSchurRhs_def, sub_mulVec]
    simp only [mulVec_sub, Matrix.mul_assoc, ← mulVec_mulVec]; abel
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mulVec_sub, hloc, mulVec_sub, Finset.sum_sub_distrib, ← globalSchurRhs_def]
  have hsum_lhs : (∑ s : Fin N_D, (R s)ᵀ *ᵥ (subdomainSchur (K s) *ᵥ (R s *ᵥ u_Γ))) =
      globalSchurMatrix K R *ᵥ u_Γ := by
    rw [globalSchurMatrix_def, sum_mulVec]
    exact Finset.sum_congr rfl fun s _ ↦ by rw [mulVec_mulVec, mulVec_mulVec]
  rw [hsum_lhs, hschur, sub_self]

/-- Interior Dirichlet solve step `(D_i)` using interior force $f^s_I$:
$u^{s,n+1/2}_I = (K^s_{II})^{-1}(f^s_I - K^s_{I\Gamma} R_s u^n_\Gamma)$. -/
def nnDirichletSolve {ιΓ ιI_s ιΓ_s : Type*} [Fintype ιI_s] [DecidableEq ιI_s] [Fintype ιΓ]
    [Fintype ιΓ_s] (K_s : Matrix (ιI_s ⊕ ιΓ_s) (ιI_s ⊕ ιΓ_s) ℝ) (f_I_s : ιI_s → ℝ)
    (R_s : Matrix ιΓ_s ιΓ ℝ) (u_Γ_n : ιΓ → ℝ) : ιI_s → ℝ :=
  nnSubdomainInteriorSol K_s f_I_s R_s u_Γ_n

/-- Interface flux residual $r_\Gamma = \sum_s R_s^T (K^s_{\Gamma I} u^{s,n+1/2}_I +
K^s_{\Gamma\Gamma} R_s u^n_\Gamma - f^s_\Gamma)$ at iteration `n`. -/
def nnResidual {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (u_Γ_n : ιΓ → ℝ) : ιΓ → ℝ :=
  ∑ s : Fin N_D, (R s)ᵀ *ᵥ
    ((K s).toBlocks₂₁ *ᵥ nnDirichletSolve (K s) (f_I s) (R s) u_Γ_n +
      (K s).toBlocks₂₂ *ᵥ (R s *ᵥ u_Γ_n) - f_Γ s)

/-- Definitional expansion of `nnResidual`. -/
theorem nnResidual_def {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (u_Γ_n : ιΓ → ℝ) :
    nnResidual K f_I f_Γ R u_Γ_n = ∑ s : Fin N_D, (R s)ᵀ *ᵥ
      ((K s).toBlocks₂₁ *ᵥ nnDirichletSolve (K s) (f_I s) (R s) u_Γ_n +
        (K s).toBlocks₂₂ *ᵥ (R s *ᵥ u_Γ_n) - f_Γ s) := by rfl

/-- **Exact Iterative Flux-Residual Identity**: `r_Γ = -(g_Γ - S_Γ u^n_Γ)`. -/
theorem nnResidual_eq_neg_schurResidual {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (u_Γ_n : ιΓ → ℝ) :
    nnResidual K f_I f_Γ R u_Γ_n =
      -(globalSchurRhs K f_I f_Γ R - globalSchurMatrix K R *ᵥ u_Γ_n) := by
  rw [nnResidual_def, globalSchurRhs_def, globalSchurMatrix_def, sum_mulVec, neg_sub,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [nnDirichletSolve, nnSubdomainInteriorSol_def, subdomainSchur_def, subdomainSchurRhs_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, sub_mulVec, mulVec_sub, mulVec_add, Matrix.mul_assoc,
    ← mulVec_mulVec]; abel

/-- Subdomain Neumann problem solution on the interface:
$u^{s,n+1}_\Gamma = (S^s_\Gamma)^{-1} R_s r_\Gamma$. -/
def nnSubdomainNeumannSol {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (u_Γ_n : ιΓ → ℝ) (s : Fin N_D) : ιΓ_s s → ℝ :=
  (subdomainSchur (K s))⁻¹ *ᵥ (R s *ᵥ nnResidual K f_I f_Γ R u_Γ_n)

/-- Block-elimination characterization of the subdomain Neumann step `(N_i)` for `(K s).PosDef`:
`K s *ᵥ Sum.elim u_I u_Γ = Sum.elim 0 (R s *ᵥ nnResidual K f_I f_Γ R u_Γ_n)` holds if and only if
`u_I = -(K s).toBlocks₁₁⁻¹ *ᵥ ((K s).toBlocks₁₂ *ᵥ u_Γ)` and
`u_Γ = nnSubdomainNeumannSol K f_I f_Γ R u_Γ_n s`. -/
theorem nnSubdomainNeumannSystem_iff {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ} {s : Fin N_D}
    (hpos : (K s).PosDef) (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (u_Γ_n : ιΓ → ℝ)
    (u_I : ιI_s s → ℝ) (u_Γ : ιΓ_s s → ℝ) :
    (K s) *ᵥ Sum.elim u_I u_Γ =
        Sum.elim (0 : ιI_s s → ℝ) (R s *ᵥ nnResidual K f_I f_Γ R u_Γ_n) ↔
      u_I = -(K s).toBlocks₁₁⁻¹ *ᵥ ((K s).toBlocks₁₂ *ᵥ u_Γ) ∧
        u_Γ = nnSubdomainNeumannSol K f_I f_Γ R u_Γ_n s := by
  have hKII : (K s).toBlocks₁₁.PosDef := (posDef_toBlocks hpos).1
  have hS : (subdomainSchur (K s)).PosDef := posDef_subdomainSchur hpos
  have hS_det : IsUnit (subdomainSchur (K s)).det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [blockSystem_mulVec_sum_elim_iff hKII]
  have hrhs :
      subdomainSchurRhs (K s) (0 : ιI_s s → ℝ) (R s *ᵥ nnResidual K f_I f_Γ R u_Γ_n) =
        R s *ᵥ nnResidual K f_I f_Γ R u_Γ_n := by simp [subdomainSchurRhs_def]
  have huI_eq : (K s).toBlocks₁₁⁻¹ *ᵥ ((0 : ιI_s s → ℝ) - (K s).toBlocks₁₂ *ᵥ u_Γ) =
      -(K s).toBlocks₁₁⁻¹ *ᵥ ((K s).toBlocks₁₂ *ᵥ u_Γ) := by
    rw [zero_sub, mulVec_neg, neg_mulVec]
  rw [hrhs, huI_eq]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [nnSubdomainNeumannSol, ← h, mulVec_mulVec, nonsing_inv_mul _ hS_det, one_mulVec]
  · rw [h, nnSubdomainNeumannSol, mulVec_mulVec, mul_nonsing_inv _ hS_det, one_mulVec]

/-- Iterative Neumann–Neumann update
$u^{n+1}_\Gamma = u^n_\Gamma - \theta \sum_s R_s^T u^{s,n+1}_\Gamma$. -/
def nnRichardsonStep {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (θ : ℝ) (u_Γ_n : ιΓ → ℝ) : ιΓ → ℝ :=
  u_Γ_n - θ • ∑ s : Fin N_D, (R s)ᵀ *ᵥ nnSubdomainNeumannSol K f_I f_Γ R u_Γ_n s

/-- Neumann–Neumann preconditioning operator
$P_\mathrm{NN} = \sum_s R_s^T (S^s_\Gamma)^{-1} R_s$. -/
def nnPrecondOp {N_D : ℕ} {ιΓ : Type*} {ιI_s ιΓ_s : Fin N_D → Type*}
    [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) : Matrix ιΓ ιΓ ℝ :=
  ∑ s : Fin N_D, (R s)ᵀ * (subdomainSchur (K s))⁻¹ * R s

/-- When `K s` are `PosDef` and `R` has trivial common kernel, `nnPrecondOp K R` is symmetric
positive definite (`PosDef`). -/
theorem posDef_nnPrecondOp {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ} (hpos : ∀ s, (K s).PosDef)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    (nnPrecondOp K R).PosDef :=
  posDef_sum_transpose_mul_mul (fun s ↦ (posDef_subdomainSchur (hpos s)).inv) R hcov

/-- **Preconditioned Richardson Equivalence**:
`nnRichardsonStep K f_I f_Γ R θ u_Γ = u_Γ + θ • (nnPrecondOp K R *ᵥ (g_Γ - S_Γ *ᵥ u_Γ))`. -/
theorem nnRichardsonStep_eq_precondRichardson {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (θ : ℝ) (u_Γ_n : ιΓ → ℝ) :
    nnRichardsonStep K f_I f_Γ R θ u_Γ_n =
      u_Γ_n + θ • (nnPrecondOp K R *ᵥ
        (globalSchurRhs K f_I f_Γ R - globalSchurMatrix K R *ᵥ u_Γ_n)) := by
  rw [nnRichardsonStep, nnPrecondOp, sum_mulVec, sub_eq_add_neg]
  congr 1
  simp only [nnSubdomainNeumannSol, nnResidual_eq_neg_schurResidual, mulVec_neg, Matrix.mul_assoc,
    ← mulVec_mulVec]
  rw [Finset.sum_neg_distrib, smul_neg, neg_neg]

/-- When `nnPrecondOp K R = 1`, `nnRichardsonStep` agrees with
`Matrix.richardsonStep (globalSchurMatrix K R) θ (globalSchurRhs K f_I f_Γ R)`. -/
theorem nnRichardsonStep_eq_richardsonStep_of_precond_eq_one {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    [DecidableEq ιΓ] {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)]
    [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ}
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    {R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ} (hP : nnPrecondOp K R = 1) (θ : ℝ) (u_Γ_n : ιΓ → ℝ) :
    nnRichardsonStep K f_I f_Γ R θ u_Γ_n =
      (globalSchurMatrix K R).richardsonStep θ (globalSchurRhs K f_I f_Γ R) u_Γ_n := by
  rw [nnRichardsonStep_eq_precondRichardson, hP, one_mulVec, Matrix.richardsonStep_def]

/-- Exact error propagation for preconditioned N–N Richardson iteration:
`nnRichardsonStep K f_I f_Γ R θ u - u_* =
(1 - θ • (nnPrecondOp K R * globalSchurMatrix K R)) *ᵥ (u - u_*)`
whenever `globalSchurMatrix K R *ᵥ u_* = globalSchurRhs K f_I f_Γ R`. -/
theorem nnRichardsonStep_sub_sol {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    (K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (θ : ℝ) {u_Γ u_star : ιΓ → ℝ}
    (hsol : globalSchurMatrix K R *ᵥ u_star = globalSchurRhs K f_I f_Γ R) :
    nnRichardsonStep K f_I f_Γ R θ u_Γ - u_star =
      (1 - θ • (nnPrecondOp K R * globalSchurMatrix K R)) *ᵥ (u_Γ - u_star) := by
  rw [nnRichardsonStep_eq_precondRichardson, ← hsol, ← mulVec_sub, sub_mulVec, one_mulVec,
    smul_mulVec, mulVec_mulVec]
  ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← neg_sub u_Γ u_star, mulVec_neg, Pi.neg_apply]; ring

section RichardsonConvergence
open scoped Matrix.Norms.L2Operator

private lemma cfcSqrt_posDef_props {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    CFC.sqrt S * CFC.sqrt S = S ∧ (CFC.sqrt S)ᵀ = CFC.sqrt S ∧ IsUnit (CFC.sqrt S).det := by
  have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  have hherm : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  have htr : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]; exact hherm.eq
  have hdet_ne : (CFC.sqrt S).det ≠ 0 := fun h0 ↦ by
    have hpos := hS.det_pos
    rw [← hsq, Matrix.det_mul, h0, mul_zero] at hpos; exact lt_irrefl 0 hpos
  exact ⟨hsq, htr, isUnit_iff_ne_zero.mpr hdet_ne⟩

private lemma posDef_sqrt_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S P : Matrix ι ι ℝ} (hS : S.PosDef) (hP : P.PosDef) :
    (CFC.sqrt S * P * CFC.sqrt S).PosDef ∧ 0 < (CFC.sqrt S * P * CFC.sqrt S).det := by
  have hp : (CFC.sqrt S * P * CFC.sqrt S).PosDef := by
    rcases cfcSqrt_posDef_props hS with ⟨_, hQ_tr, hQ_det⟩
    have hH : (CFC.sqrt S * P * CFC.sqrt S).IsHermitian :=
      Matrix.isHermitian_sqrt_mul_mul_sqrt S hP.isHermitian
    generalize CFC.sqrt S = Q at hQ_tr hQ_det hH ⊢
    refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun v hv ↦ ?_
    have hQv_ne : Q *ᵥ v ≠ 0 := fun h0 ↦ hv <| by
      calc v = (Q⁻¹ * Q) *ᵥ v := by rw [nonsing_inv_mul _ hQ_det, one_mulVec]
        _ = Q⁻¹ *ᵥ (Q *ᵥ v) := (mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [h0, mulVec_zero]
    have hquad : v ⬝ᵥ ((Q * P * Q) *ᵥ v) = (Q *ᵥ v) ⬝ᵥ (P *ᵥ (Q *ᵥ v)) := by
      calc v ⬝ᵥ ((Q * P * Q) *ᵥ v)
          = v ⬝ᵥ (Q *ᵥ (P *ᵥ (Q *ᵥ v))) := by simp only [Matrix.mul_assoc, ← mulVec_mulVec]
        _ = (v ᵥ* Q) ⬝ᵥ (P *ᵥ (Q *ᵥ v)) := dotProduct_mulVec v _ _
        _ = (Qᵀ *ᵥ v) ⬝ᵥ (P *ᵥ (Q *ᵥ v)) := by rw [← mulVec_transpose]
        _ = (Q *ᵥ v) ⬝ᵥ (P *ᵥ (Q *ᵥ v)) := by rw [hQ_tr]
    rw [star_trivial, hquad]; simpa [star_trivial] using hP.dotProduct_mulVec_pos hQv_ne
  exact ⟨hp, hp.det_pos⟩

private lemma spectrum_sqrt_sandwich {ι : Type*} [Fintype ι] [DecidableEq ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) (P : Matrix ι ι ℝ) :
    CFC.sqrt S * (P * S) * (CFC.sqrt S)⁻¹ = CFC.sqrt S * P * CFC.sqrt S ∧
      spectrum ℝ (CFC.sqrt S * P * CFC.sqrt S) = spectrum ℝ (P * S) := by
  rcases cfcSqrt_posDef_props hS with ⟨hQ_sq, _, hQ_det⟩
  generalize CFC.sqrt S = Q at hQ_sq hQ_det ⊢
  have hconj : Q * (P * S) * Q⁻¹ = Q * P * Q := by
    calc Q * (P * S) * Q⁻¹
        = Q * (P * (Q * Q)) * Q⁻¹ := by rw [hQ_sq]
      _ = (Q * P * Q) * (Q * Q⁻¹) := by simp only [Matrix.mul_assoc]
      _ = Q * P * Q := by rw [mul_nonsing_inv Q hQ_det, Matrix.mul_one]
  let e : Matrix ι ι ℝ ≃ₐ[ℝ] Matrix ι ι ℝ :=
    { toFun := fun X ↦ Q * X * Q⁻¹
      invFun := fun X ↦ Q⁻¹ * X * Q
      left_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [nonsing_inv_mul Q hQ_det, Matrix.mul_one, ← Matrix.mul_assoc, nonsing_inv_mul Q hQ_det,
          Matrix.one_mul]
      right_inv := fun X ↦ by
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv Q hQ_det, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv Q hQ_det,
          Matrix.one_mul]
      map_mul' := fun X Y ↦ by
        rw [show Q * (X * Y) * Q⁻¹ = Q * X * (Q⁻¹ * Q) * Y * Q⁻¹ by
          rw [nonsing_inv_mul Q hQ_det, Matrix.mul_one, Matrix.mul_assoc Q X Y]]
        simp only [Matrix.mul_assoc]
      map_add' := fun X Y ↦ by rw [Matrix.mul_add, Matrix.add_mul]
      commutes' := fun r ↦ by
        simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, mul_nonsing_inv Q hQ_det] }
  have hspec := AlgEquiv.spectrum_eq e (P * S)
  rw [show e (P * S) = Q * P * Q from hconj] at hspec
  exact ⟨hconj, hspec⟩

/-- Symmetric positive definiteness and positive determinant of the square-root-symmetrized
preconditioned Schur operator `CFC.sqrt S_Γ * P_NN * CFC.sqrt S_Γ`. -/
theorem posDef_sqrt_schur_mul_precond_mul_sqrt {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    [DecidableEq ιΓ] {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)]
    [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ} (hpos : ∀ s, (K s).PosDef)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    let M := CFC.sqrt (globalSchurMatrix K R) * nnPrecondOp K R *
      CFC.sqrt (globalSchurMatrix K R)
    M.PosDef ∧ 0 < M.det :=
  posDef_sqrt_sandwich (posDef_globalSchurMatrix hpos R hcov) (posDef_nnPrecondOp hpos R hcov)

/-- Similarity conjugation identity
`CFC.sqrt S_Γ * (P_NN * S_Γ) * (CFC.sqrt S_Γ)⁻¹ = CFC.sqrt S_Γ * P_NN * CFC.sqrt S_Γ` and
spectral equality
`spectrum ℝ (CFC.sqrt S_Γ * P_NN * CFC.sqrt S_Γ) = spectrum ℝ (P_NN * S_Γ)`. -/
theorem spectrum_sqrt_schur_mul_precond_mul_sqrt {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ]
    [DecidableEq ιΓ] {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)]
    [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ} (hpos : ∀ s, (K s).PosDef)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0) :
    let S := globalSchurMatrix K R
    let P := nnPrecondOp K R
    let Q := CFC.sqrt S
    Q * (P * S) * Q⁻¹ = Q * P * Q ∧ spectrum ℝ (Q * P * Q) = spectrum ℝ (P * S) :=
  spectrum_sqrt_sandwich (posDef_globalSchurMatrix hpos R hcov) (nnPrecondOp K R)

/-- Intertwining identity `Q * (1 - θ • (P * S)) = (1 - θ • (Q * P * Q)) * Q` for
`Q = CFC.sqrt S` with `Q * Q = S`. -/
theorem sqrt_schur_mul_one_sub_smul_precond {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {S : Matrix ιΓ ιΓ ℝ} (P : Matrix ιΓ ιΓ ℝ) (hS : S.PosDef) (θ : ℝ) :
    CFC.sqrt S * (1 - θ • (P * S)) =
      (1 - θ • (CFC.sqrt S * P * CFC.sqrt S)) * CFC.sqrt S := by
  have hQ_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  calc CFC.sqrt S * (1 - θ • (P * S))
      = CFC.sqrt S - θ • (CFC.sqrt S * (P * (CFC.sqrt S * CFC.sqrt S))) := by
          rw [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul, hQ_sq]
    _ = CFC.sqrt S - θ • ((CFC.sqrt S * P * CFC.sqrt S) * CFC.sqrt S) := by
          simp only [Matrix.mul_assoc]
    _ = (1 - θ • (CFC.sqrt S * P * CFC.sqrt S)) * CFC.sqrt S := by
          rw [Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul]

/-- The squared Euclidean norm of `(CFC.sqrt S).toEuclideanLin v` equals the `S`-inner product
`⟪v, S.toEuclideanLin v⟫_ℝ` for symmetric positive-definite `S`. -/
theorem norm_sqrt_toEuclideanLin_sq_eq_inner {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {S : Matrix ιΓ ιΓ ℝ} (hS : S.PosDef) (v : EuclideanSpace ℝ ιΓ) :
    ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2 = ⟪v, S.toEuclideanLin v⟫_ℝ := by
  have hQ_sq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
  calc ‖(CFC.sqrt S).toEuclideanLin v‖ ^ 2
      = ⟪(CFC.sqrt S).toEuclideanLin v, (CFC.sqrt S).toEuclideanLin v⟫_ℝ :=
          (real_inner_self_eq_norm_sq _).symm
    _ = ⟪v, (CFC.sqrt S * CFC.sqrt S).toEuclideanLin v⟫_ℝ := by
          simpa [ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
            Matrix.inner_toEuclideanCLM_sqrt_toEuclideanLin S (1 : Matrix ιΓ ιΓ ℝ) v
    _ = ⟪v, S.toEuclideanLin v⟫_ℝ := by rw [hQ_sq]

private lemma l2_opNorm_pow_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : Matrix ι ι ℝ) (m : ℕ) : ‖T ^ m‖ ≤ ‖T‖ ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    by_cases hne : Nonempty ι
    · rw [Matrix.l2_opNorm_def]
      exact (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := EuclideanSpace ℝ ι)).trans_eq'
        (congrArg norm (by ext x; simp))
    · have : IsEmpty ι := not_nonempty_iff.mp hne; simp [Subsingleton.elim (1 : Matrix ι ι ℝ) 0]
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

private lemma euclidean_intertwine_decay {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    (Q M T : Matrix ιΓ ιΓ ℝ) (hQ_det : IsUnit Q.det) (hQM : Q * M = T * Q)
    (v0 vk : EuclideanSpace ℝ ιΓ) (k : ℕ) (hvk : vk = (M ^ k).toEuclideanLin v0) :
    ‖Q.toEuclideanLin vk‖ ≤ ‖T‖ ^ k * ‖Q.toEuclideanLin v0‖ ∧
      ‖vk‖ ≤ ‖Q⁻¹‖ * ‖Q‖ * ‖T‖ ^ k * ‖v0‖ := by
  have hQM_pow : ∀ m : ℕ, Q * M ^ m = T ^ m * Q := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
      calc Q * M ^ (m + 1) = (Q * M ^ m) * M := by rw [pow_succ, ← Matrix.mul_assoc]
        _ = (T ^ m * Q) * M := by rw [ih]
        _ = T ^ m * (Q * M) := by rw [Matrix.mul_assoc]
        _ = T ^ m * (T * Q) := by rw [hQM]
        _ = T ^ (m + 1) * Q := by rw [← Matrix.mul_assoc, ← pow_succ]
  have hQ_intertwine : Q.toEuclideanLin vk = (T ^ k).toEuclideanLin (Q.toEuclideanLin v0) := by
    apply WithLp.ofLp_injective 2; rw [hvk]
    change Q *ᵥ (M ^ k *ᵥ v0.ofLp) = T ^ k *ᵥ (Q *ᵥ v0.ofLp)
    rw [mulVec_mulVec, hQM_pow k, ← mulVec_mulVec]
  have henergy : ‖Q.toEuclideanLin vk‖ ≤ ‖T‖ ^ k * ‖Q.toEuclideanLin v0‖ := by
    rw [hQ_intertwine]
    exact ((T ^ k).l2_opNorm_mulVec (Q.toEuclideanLin v0)).trans
      (mul_le_mul_of_nonneg_right (l2_opNorm_pow_le T k) (norm_nonneg _))
  have hinv_id : vk = Q⁻¹.toEuclideanLin (Q.toEuclideanLin vk) := by
    apply WithLp.ofLp_injective 2
    change vk.ofLp = Q⁻¹ *ᵥ (Q *ᵥ vk.ofLp)
    rw [mulVec_mulVec, nonsing_inv_mul Q hQ_det, one_mulVec]
  have h1 : ‖vk‖ ≤ ‖Q⁻¹‖ * ‖Q.toEuclideanLin vk‖ :=
    (congrArg norm hinv_id).trans_le (Q⁻¹.l2_opNorm_mulVec (Q.toEuclideanLin vk))
  have h2 : ‖Q.toEuclideanLin v0‖ ≤ ‖Q‖ * ‖v0‖ := Q.l2_opNorm_mulVec v0
  have heucl : ‖vk‖ ≤ ‖Q⁻¹‖ * ‖Q‖ * ‖T‖ ^ k * ‖v0‖ := by
    calc ‖vk‖ ≤ ‖Q⁻¹‖ * ‖Q.toEuclideanLin vk‖ := h1
      _ ≤ ‖Q⁻¹‖ * (‖T‖ ^ k * ‖Q.toEuclideanLin v0‖) :=
          mul_le_mul_of_nonneg_left henergy (norm_nonneg _)
      _ ≤ ‖Q⁻¹‖ * (‖T‖ ^ k * (‖Q‖ * ‖v0‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h2 (pow_nonneg (norm_nonneg _) k)) (norm_nonneg _)
      _ = ‖Q⁻¹‖ * ‖Q‖ * ‖T‖ ^ k * ‖v0‖ := by ring
  exact ⟨henergy, heucl⟩

private lemma precond_richardson_bounds {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {S P : Matrix ιΓ ιΓ ℝ} (hS : S.PosDef) (hP : P.PosDef)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L) (hspec : spectrum ℝ (P * S) ⊆ Set.Icc μ L)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 / L))
    {step : (ιΓ → ℝ) → (ιΓ → ℝ)} {u_star_vec : ιΓ → ℝ}
    (hstep : ∀ v : ιΓ → ℝ, step v - u_star_vec = (1 - θ • (P * S)) *ᵥ (v - u_star_vec))
    (u0 : EuclideanSpace ℝ ιΓ) (k : ℕ) :
    let Q := CFC.sqrt S
    let u_star := (EuclideanSpace.equiv ιΓ ℝ).symm u_star_vec
    let uk := (EuclideanSpace.equiv ιΓ ℝ).symm (step^[k] u0.ofLp)
    ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ < 1 ∧
      ‖Q.toEuclideanLin (uk - u_star)‖ ≤
        ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ ^ k * ‖Q.toEuclideanLin (u0 - u_star)‖ ∧
      ‖uk - u_star‖ ≤
        ‖Q⁻¹‖ * ‖Q‖ * ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ ^ k * ‖u0 - u_star‖ := by
  intro Q u_star uk
  have hQPQ_pos : (Q * P * Q).PosDef := (posDef_sqrt_sandwich hS hP).1
  have hQPQ_spec : spectrum ℝ (Q * P * Q) ⊆ Set.Icc μ L := by
    rw [(spectrum_sqrt_sandwich hS P).2]; exact hspec
  have hnorm_lt : ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ < 1 :=
    (hQPQ_pos.l2_opNorm_one_sub_smul_lt_one hμ hμL hQPQ_spec hθ).2.2
  have hQM : Q * (1 - θ • (P * S)) = (1 - θ • (Q * P * Q)) * Q :=
    sqrt_schur_mul_one_sub_smul_precond P hS θ
  rcases cfcSqrt_posDef_props hS with ⟨_, _, hQ_det⟩
  have hiter : ∀ m : ℕ, step^[m] u0.ofLp - u_star_vec =
      (1 - θ • (P * S)) ^ m *ᵥ (u0.ofLp - u_star_vec) := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', hstep, ih, pow_succ', ← mulVec_mulVec]
  have hk_eq : uk - u_star = ((1 - θ • (P * S)) ^ k).toEuclideanLin (u0 - u_star) :=
    WithLp.ofLp_injective 2 (hiter k)
  rcases euclidean_intertwine_decay Q (1 - θ • (P * S)) (1 - θ • (Q * P * Q)) hQ_det hQM
      (u0 - u_star) (uk - u_star) k hk_eq with ⟨henergy, heucl⟩
  exact ⟨hnorm_lt, henergy, heucl⟩

/-- **General SPD Preconditioned Iterative Neumann–Neumann Convergence**: for any SPD subdomain
matrices `K s`, covering restrictions `R`, spectral bounds `0 < μ ≤ L` with
`spectrum ℝ (nnPrecondOp K R * globalSchurMatrix K R) ⊆ Set.Icc μ L`, and step size
`θ ∈ Set.Ioo 0 (2 / L)`, the symmetrized iteration operator `1 - θ • (Q * P * Q)` with
`Q = CFC.sqrt S_Γ` and `P = nnPrecondOp K R` satisfies:
1. strict contraction `‖1 - θ • (Q * P * Q)‖ < 1`,
2. geometric decay in the `S_Γ`-energy norm `‖Q.toEuclideanLin (u_k - u_*)‖`, and
3. geometric decay `‖u_k - u_*‖ ≤ ‖Q⁻¹‖ * ‖Q‖ * ‖1 - θ • (Q * P * Q)‖ ^ k * ‖u_0 - u_*‖`
   in the Euclidean norm. -/
theorem norm_nnRichardson_error_le_pow {N_D : ℕ} {ιΓ : Type*} [Fintype ιΓ] [DecidableEq ιΓ]
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] [∀ s, DecidableEq (ιΓ_s s)]
    {K : ∀ s, Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ} (hpos : ∀ s, (K s).PosDef)
    (f_I : ∀ s, ιI_s s → ℝ) (f_Γ : ∀ s, ιΓ_s s → ℝ)
    {R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ} (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0)
    {μ L : ℝ} (hμ : 0 < μ) (hμL : μ ≤ L)
    (hspec : spectrum ℝ (nnPrecondOp K R * globalSchurMatrix K R) ⊆ Set.Icc μ L)
    {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 / L)) (u0 : EuclideanSpace ℝ ιΓ) (k : ℕ) :
    let S := globalSchurMatrix K R
    let P := nnPrecondOp K R
    let Q := CFC.sqrt S
    let u_star := (EuclideanSpace.equiv ιΓ ℝ).symm (nnGlobalInterfaceSol K f_I f_Γ R)
    let uk := (EuclideanSpace.equiv ιΓ ℝ).symm ((nnRichardsonStep K f_I f_Γ R θ)^[k] u0.ofLp)
    ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ < 1 ∧
      ‖Q.toEuclideanLin (uk - u_star)‖ ≤
        ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ ^ k * ‖Q.toEuclideanLin (u0 - u_star)‖ ∧
      ‖uk - u_star‖ ≤
        ‖Q⁻¹‖ * ‖Q‖ * ‖(1 : Matrix ιΓ ιΓ ℝ) - θ • (Q * P * Q)‖ ^ k * ‖u0 - u_star‖ := by
  have hS_pos : (globalSchurMatrix K R).PosDef := posDef_globalSchurMatrix hpos R hcov
  have hP_pos : (nnPrecondOp K R).PosDef := posDef_nnPrecondOp hpos R hcov
  have hS_det : IsUnit (globalSchurMatrix K R).det := isUnit_iff_ne_zero.mpr hS_pos.det_pos.ne'
  have hsol : globalSchurMatrix K R *ᵥ nnGlobalInterfaceSol K f_I f_Γ R =
      globalSchurRhs K f_I f_Γ R := by
    rw [nnGlobalInterfaceSol_def, mulVec_mulVec, mul_nonsing_inv _ hS_det, one_mulVec]
  exact precond_richardson_bounds hS_pos hP_pos hμ hμL hspec hθ
    (fun v ↦ nnRichardsonStep_sub_sol K f_I f_Γ R θ hsol (u_Γ := v)) u0 k

end RichardsonConvergence

/-- **Interior-RHS Counterexample (`Fin 1 ⊕ Fin 1`, `N_D = 1`)**: substituting `f^s_Γ` for `f^s_I`
in the interior Dirichlet subproblem breaks `r_Γ = -(g_Γ - S_Γ u^n_Γ)` when `f^s_I ≠ f^s_Γ` and
`K^s_ΓI ≠ 0`. On `fromBlocks [2] [1] [1] [2]` with `f_I = 1`, `f_Γ = 0`, `R = 1`, and `u_Γ^0 = 0`,
`(K 0).PosDef` holds, yet the modified residual is `0` while `-(g_Γ - S_Γ *ᵥ 0) = 1 / 2`. -/
theorem nnResidual_typo_ne_neg_schurResidual :
    let K : Fin 1 → Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ := fun _ ↦
      Matrix.fromBlocks (Matrix.of ![![2]]) (Matrix.of ![![1]])
        (Matrix.of ![![1]]) (Matrix.of ![![2]])
    let f_I : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![1]
    let f_Γ : Fin 1 → Fin 1 → ℝ := fun _ ↦ ![0]
    let R : Fin 1 → Matrix (Fin 1) (Fin 1) ℝ := fun _ ↦ 1
    let u_dir_typo := (K 0).toBlocks₁₁⁻¹ *ᵥ (f_Γ 0 - (K 0).toBlocks₁₂ *ᵥ (R 0 *ᵥ ![0]))
    let r_typo : Fin 1 → ℝ := ∑ s : Fin 1, (R s)ᵀ *ᵥ
      ((K s).toBlocks₂₁ *ᵥ u_dir_typo + (K s).toBlocks₂₂ *ᵥ (R s *ᵥ ![0]) - f_Γ s)
    (K 0).PosDef ∧
      r_typo 0 = 0 ∧
      (-(globalSchurRhs K f_I f_Γ R - globalSchurMatrix K R *ᵥ ![0])) 0 = 1 / 2 ∧
      r_typo ≠ -(globalSchurRhs K f_I f_Γ R - globalSchurMatrix K R *ᵥ ![0]) := by
  dsimp only
  let KII : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  let KIΓ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
  let KΓΓ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![2]]
  have hM_pos : (Matrix.fromBlocks KII KIΓ KIΓ KΓΓ).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
    · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, fromBlocks_transpose]
      ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
    · rw [star_trivial]
      have hne : x (Sum.inl 0) ≠ 0 ∨ x (Sum.inr 0) ≠ 0 := by
        by_contra h; push Not at h
        exact hx (funext fun i ↦ by rcases i with i | i <;> fin_cases i <;> [exact h.1; exact h.2])
      have hcalc : x ⬝ᵥ (fromBlocks KII KIΓ KIΓ KΓΓ *ᵥ x) =
          (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 + x (Sum.inl 0) ^ 2 + x (Sum.inr 0) ^ 2 := by
        simp only [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_one, mulVec, fromBlocks_apply₁₁,
          fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, KII, KIΓ, KΓΓ,
          Matrix.of_apply, Matrix.cons_val_fin_one]; ring
      rw [hcalc]
      rcases hne with h0 | h1
      · nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)), sq_nonneg (x (Sum.inr 0)),
          mul_self_pos.mpr h0]
      · nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)), sq_nonneg (x (Sum.inl 0)),
          mul_self_pos.mpr h1]
  have hg : (-(globalSchurRhs (fun _ : Fin 1 ↦ Matrix.fromBlocks KII KIΓ KIΓ KΓΓ)
      (fun _ : Fin 1 ↦ ![1]) (fun _ : Fin 1 ↦ ![0]) (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ))
      - globalSchurMatrix (fun _ : Fin 1 ↦ Matrix.fromBlocks KII KIΓ KIΓ KΓΓ)
          (fun _ : Fin 1 ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ ![0])) 0 = 1 / 2 := by
    simp only [globalSchurRhs_def, globalSchurMatrix_def, subdomainSchurRhs_def,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      transpose_one, one_mulVec, Pi.neg_apply, Pi.sub_apply, neg_sub, KII, KIΓ,
      Matrix.mulVec, dotProduct, Matrix.cons_val_fin_one]
    norm_num
  have htypo0 : (∑ s : Fin 1, ((1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ *ᵥ
      ((Matrix.fromBlocks KII KIΓ KIΓ KΓΓ).toBlocks₂₁ *ᵥ
        ((Matrix.fromBlocks KII KIΓ KIΓ KΓΓ).toBlocks₁₁⁻¹ *ᵥ
          (![0] - (Matrix.fromBlocks KII KIΓ KIΓ KΓΓ).toBlocks₁₂ *ᵥ
            ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![0]))) +
        (Matrix.fromBlocks KII KIΓ KIΓ KΓΓ).toBlocks₂₂ *ᵥ
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ ![0]) - ![0])) 0 = 0 := by
    simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
      transpose_one, one_mulVec]
    rw [show (![(0 : ℝ)] : Fin 1 → ℝ) = 0 from funext fun i ↦ by fin_cases i; rfl]; simp
  refine ⟨hM_pos, htypo0, hg, fun heq ↦ ?_⟩
  have h0 := congrFun heq 0
  rw [htypo0, hg] at h0; norm_num at h0

end DeterministicNN

/-! ### 3. Stochastic Cross-Subdomain Projection and Stochastic Neumann–Neumann -/

section StochasticNN

/-- Cross-subdomain adapted coordinate transformation matrix
`T_{s', s} = A_{s'} A_s⁻¹`. -/
def nnCrossBasisMap {d : ℕ} (A_s A_s' : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  A_s' * A_s⁻¹

/-- Definitional expansion of `nnCrossBasisMap`. -/
theorem nnCrossBasisMap_def {d : ℕ} (A_s A_s' : Matrix (Fin d) (Fin d) ℝ) :
    nnCrossBasisMap A_s A_s' = A_s' * A_s⁻¹ := by rfl

/-- When `A_s * A_sᵀ = 1`, `nnCrossBasisMap A_s A_s' = A_s' * A_sᵀ`. -/
theorem nnCrossBasisMap_eq_mul_transpose {d : ℕ} {A_s : Matrix (Fin d) (Fin d) ℝ}
    (hAs : A_s * A_s.transpose = 1) (A_s' : Matrix (Fin d) (Fin d) ℝ) :
    nnCrossBasisMap A_s A_s' = A_s' * A_s.transpose := by
  rw [nnCrossBasisMap_def, Matrix.inv_eq_right_inv hAs]

/-- Self-projection identity `nnCrossBasisMap A_s A_s = 1` when `A_s * A_sᵀ = 1`. -/
@[simp]
theorem nnCrossBasisMap_self {d : ℕ} {A_s : Matrix (Fin d) (Fin d) ℝ}
    (hAs : A_s * A_s.transpose = 1) : nnCrossBasisMap A_s A_s = 1 := by
  rw [nnCrossBasisMap_eq_mul_transpose hAs, hAs]

/-- Cross-subdomain basis map is orthogonal (`T * Tᵀ = 1`) whenever `A_s` and `A_{s'}` are
orthogonal. -/
theorem nnCrossBasisMap_mul_transpose {d : ℕ} {A_s A_s' : Matrix (Fin d) (Fin d) ℝ}
    (hAs : A_s * A_s.transpose = 1) (hAs' : A_s' * A_s'.transpose = 1) :
    nnCrossBasisMap A_s A_s' * (nnCrossBasisMap A_s A_s').transpose = 1 := by
  rw [nnCrossBasisMap_eq_mul_transpose hAs, Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.mul_assoc, ← Matrix.mul_assoc A_s.transpose, mul_eq_one_comm.mp hAs, Matrix.one_mul,
    hAs']

/-- Reduced `r × r` cross-basis map extracting the top-left `r × r` block of
`A_{s'} * A_s⁻¹` (`r ≤ d`): `tilde_η_q^{s'} = [A_{s'} A_s⁻¹]_{r×r} tilde_η_q^s`. -/
def reducedCrossCoordMap {d r : ℕ} (hr : r ≤ d) (A_s A_s' : Matrix (Fin d) (Fin d) ℝ)
    (η_tilde_s : Fin r → ℝ) : Fin r → ℝ :=
  adaptedGaussianVec A_s' (liftedCollocNode A_s hr η_tilde_s) ∘ Fin.castLE hr

/-- Definitional expansion of `reducedCrossCoordMap`. -/
theorem reducedCrossCoordMap_def {d r : ℕ} (hr : r ≤ d) (A_s A_s' : Matrix (Fin d) (Fin d) ℝ)
    (η_tilde_s : Fin r → ℝ) : reducedCrossCoordMap hr A_s A_s' η_tilde_s =
      adaptedGaussianVec A_s' (liftedCollocNode A_s hr η_tilde_s) ∘ Fin.castLE hr := by rfl

/-- When `r = d` and `A_s * A_sᵀ = 1`, `reducedCrossCoordMap` coincides with multiplication by
`nnCrossBasisMap A_s A_s' = A_{s'} A_s⁻¹`. -/
theorem reducedCrossCoordMap_self_dim {d : ℕ} (hr : d ≤ d) {A_s : Matrix (Fin d) (Fin d) ℝ}
    (hAs : A_s * A_s.transpose = 1) (A_s' : Matrix (Fin d) (Fin d) ℝ) (η_s : Fin d → ℝ) :
    reducedCrossCoordMap hr A_s A_s' η_s = (nnCrossBasisMap A_s A_s').mulVec η_s := by
  ext i
  rw [reducedCrossCoordMap_def, Function.comp_apply, adaptedGaussianVec_def,
    liftedCollocNode_eq_transpose_mulVec_zeroPadVec hAs hr η_s,
    show zeroPadVec hr η_s = η_s from funext fun j ↦ by simp [zeroPadVec_def, j.isLt],
    Matrix.mulVec_mulVec, ← nnCrossBasisMap_eq_mul_transpose hAs A_s']
  rfl

/-- Cross-subdomain polynomial chaos projection of a function `y` from `s'`-coordinates onto the
`r`-dimensional `s`-basis at collocation quadrature `(pts_s, wts_s)`. -/
def projectToSubdomainPC {X : Type*} {d r Q : ℕ} (p : ℕ) (hr : r ≤ d)
    (A_s A_s' : Matrix (Fin d) (Fin d) ℝ) (pts_s : Fin Q → Fin r → ℝ) (wts_s : Fin Q → ℝ)
    (y : X → (Fin r → ℝ) → ℝ) (x : X) (η_tilde_s : Fin r → ℝ) : ℝ :=
  let yCoeff : (Fin r → ℕ) → X → ℝ := fun α z ↦
    ∑ q : Fin Q, y z (reducedCrossCoordMap hr A_s A_s' (pts_s q)) * hermiteChaosPoly α (pts_s q) *
      wts_s q
  pcExpansion p (yCoeff 0) yCoeff x η_tilde_s

/-- Definitional expansion of `projectToSubdomainPC`. -/
theorem projectToSubdomainPC_def {X : Type*} {d r Q : ℕ} (p : ℕ) (hr : r ≤ d)
    (A_s A_s' : Matrix (Fin d) (Fin d) ℝ) (pts_s : Fin Q → Fin r → ℝ) (wts_s : Fin Q → ℝ)
    (y : X → (Fin r → ℝ) → ℝ) (x : X) (η_tilde_s : Fin r → ℝ) :
    projectToSubdomainPC p hr A_s A_s' pts_s wts_s y x η_tilde_s =
      pcExpansion p (fun z ↦ ∑ q : Fin Q,
          y z (reducedCrossCoordMap hr A_s A_s' (pts_s q)) * hermiteChaosPoly 0 (pts_s q) *
            wts_s q)
        (fun α z ↦ ∑ q : Fin Q,
          y z (reducedCrossCoordMap hr A_s A_s' (pts_s q)) * hermiteChaosPoly α (pts_s q) *
            wts_s q)
        x η_tilde_s := by rfl

private lemma projectToSubdomainPC_congr {X₁ X₂ : Type*} {d r Q : ℕ} (p : ℕ) (hr : r ≤ d)
    (A_s A_s' : Matrix (Fin d) (Fin d) ℝ) (pts_s : Fin Q → Fin r → ℝ) (wts_s : Fin Q → ℝ)
    (y₁ : X₁ → (Fin r → ℝ) → ℝ) (x₁ : X₁) (y₂ : X₂ → (Fin r → ℝ) → ℝ) (x₂ : X₂)
    (h : ∀ q : Fin Q, y₁ x₁ (reducedCrossCoordMap hr A_s A_s' (pts_s q)) =
      y₂ x₂ (reducedCrossCoordMap hr A_s A_s' (pts_s q))) (η_tilde_s : Fin r → ℝ) :
    projectToSubdomainPC p hr A_s A_s' pts_s wts_s y₁ x₁ η_tilde_s =
      projectToSubdomainPC p hr A_s A_s' pts_s wts_s y₂ x₂ η_tilde_s := by
  simp only [projectToSubdomainPC_def, pcExpansion_def]
  have hsum : ∀ α : Fin r → ℕ, (∑ q : Fin Q, y₁ x₁ (reducedCrossCoordMap hr A_s A_s' (pts_s q)) *
        hermiteChaosPoly α (pts_s q) * wts_s q) =
      ∑ q : Fin Q, y₂ x₂ (reducedCrossCoordMap hr A_s A_s' (pts_s q)) *
        hermiteChaosPoly α (pts_s q) * wts_s q :=
    fun α ↦ Finset.sum_congr rfl fun q _ ↦ by rw [h q]
  rw [hsum 0]; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [hsum α]

/-- Self-projection exactness: when `s' = s`, `A_s * A_sᵀ = 1`, and `(pts_s, wts_s)` is exact of
degree `2 * p`, cross-subdomain PC projection reproduces every order-`p` PC expansion
`y = pcExpansion p y0 yCoeff` identically. -/
theorem projectToSubdomainPC_eq_self {X : Type*} {d r Q : ℕ} (p : ℕ) (hr : r ≤ d)
    {A_s : Matrix (Fin d) (Fin d) ℝ} (hAs : A_s * A_s.transpose = 1)
    {pts_s : Fin Q → Fin r → ℝ} {wts_s : Fin Q → ℝ}
    (hquad : IsGaussianExactQuad pts_s wts_s (2 * p))
    (y0 : X → ℝ) (yCoeff : (Fin r → ℕ) → X → ℝ) (x : X) (η_tilde_s : Fin r → ℝ) :
    projectToSubdomainPC p hr A_s A_s pts_s wts_s (pcExpansion p y0 yCoeff) x η_tilde_s =
      pcExpansion p y0 yCoeff x η_tilde_s := by
  have hcoord : ∀ ζ : Fin r → ℝ, reducedCrossCoordMap hr A_s A_s ζ = ζ := fun ζ ↦ by
    ext j; rw [reducedCrossCoordMap_def, Function.comp_apply, adaptedGaussianVec_def,
      liftedCollocNode_eq_transpose_mulVec_zeroPadVec hAs hr ζ, Matrix.mulVec_mulVec, hAs,
      Matrix.one_mulVec]; exact zeroPadVec_castLE hr ζ j
  rw [projectToSubdomainPC_def]
  have heq_a : ∀ α z, (∑ q : Fin Q, pcExpansion p y0 yCoeff z (reducedCrossCoordMap hr A_s A_s
        (pts_s q)) * hermiteChaosPoly α (pts_s q) * wts_s q) =
      collocationPCCoeff pts_s wts_s (pcExpansion p y0 yCoeff) α z := fun α z ↦ by
    simp [hcoord, collocationPCCoeff_def]
  simp_rw [heq_a, pcExpansion_def, collocationPCCoeff_pcExpansion_zero hquad]
  congr 1; exact Finset.sum_congr rfl fun α hα ↦ by
    rw [collocationPCCoeff_pcExpansion_of_mem hquad y0 yCoeff x hα]

/-- **Full-Dimension Cross-Subdomain Projection Theorem (`r = d`)**: when `r = d`, `A_s` and
`A_{s'}` are orthogonal, and `(pts_s, wts_s)` has quadrature degree `2 * p`, cross-subdomain PC
projection exactly transforms any degree-`p` PC expansion in `s'`-coordinates into its degree-`p`
PC expansion in `s`-coordinates evaluated at `η_s`:
`projectToSubdomainPC p hr A_s A_s' pts_s wts_s (pcExpansion p y0 yCoeff) x η_s =
pcExpansion p y0 yCoeff x ((A_{s'} A_s⁻¹) *ᵥ η_s)`. -/
theorem projectToSubdomainPC_full_dim_eq {X : Type*} {d Q : ℕ} (p : ℕ) (hr : d ≤ d)
    {A_s A_s' : Matrix (Fin d) (Fin d) ℝ} (hAs : A_s * A_s.transpose = 1)
    (hAs' : A_s' * A_s'.transpose = 1) {pts_s : Fin Q → Fin d → ℝ} {wts_s : Fin Q → ℝ}
    (hquad : IsGaussianExactQuad pts_s wts_s (2 * p)) (y0 : X → ℝ)
    (yCoeff : (Fin d → ℕ) → X → ℝ) (x : X) (η_s : Fin d → ℝ) :
    projectToSubdomainPC p hr A_s A_s' pts_s wts_s (pcExpansion p y0 yCoeff) x η_s =
      pcExpansion p y0 yCoeff x ((nnCrossBasisMap A_s A_s').mulVec η_s) := by
  let T := nnCrossBasisMap A_s A_s'
  have _ : T.transpose * T = 1 := mul_eq_one_comm.mp (nnCrossBasisMap_mul_transpose hAs hAs')
  let r0 := rotatedPCMean T.transpose (pcExpansion p y0 yCoeff)
  let rC := rotatedPCCoeff T.transpose (pcExpansion p y0 yCoeff)
  have htrans : ∀ z (ζ : Fin d → ℝ),
      pcExpansion p y0 yCoeff z (T.mulVec ζ) = pcExpansion p r0 rC z ζ := fun z ζ ↦ by
    conv_lhs => rw [← Matrix.transpose_transpose T]
    exact pcExpansion_transpose_mulVec_eq T.transpose p y0 yCoeff z ζ
  have heval_pc : projectToSubdomainPC p hr A_s A_s' pts_s wts_s (pcExpansion p y0 yCoeff) x η_s =
      projectToSubdomainPC p hr A_s A_s pts_s wts_s (pcExpansion p r0 rC) x η_s := by
    have hid : ∀ ζ : Fin d → ℝ, reducedCrossCoordMap hr A_s A_s ζ = ζ := fun ζ ↦ by
      rw [reducedCrossCoordMap_self_dim hr hAs A_s, nnCrossBasisMap_self hAs, one_mulVec]
    have hsum : ∀ α : Fin d → ℕ, (∑ q : Fin Q, pcExpansion p y0 yCoeff x
          (reducedCrossCoordMap hr A_s A_s' (pts_s q)) * hermiteChaosPoly α (pts_s q) * wts_s q) =
        ∑ q : Fin Q, pcExpansion p r0 rC x (reducedCrossCoordMap hr A_s A_s (pts_s q)) *
          hermiteChaosPoly α (pts_s q) * wts_s q := fun α ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [reducedCrossCoordMap_self_dim hr hAs A_s', hid, htrans]
    rw [projectToSubdomainPC_def, projectToSubdomainPC_def, pcExpansion_def, pcExpansion_def,
      hsum 0]; congr 1; exact Finset.sum_congr rfl fun α _ ↦ by rw [hsum α]
  rw [heval_pc, projectToSubdomainPC_eq_self p hr hAs hquad r0 rC x η_s, ← htrans x η_s]

private lemma projectToSubdomainPC_full_dim_of_eq_pcExpansion {X : Type*} {d Q : ℕ} (p : ℕ)
    (hr : d ≤ d) {A_s A_s' : Matrix (Fin d) (Fin d) ℝ} (hAs : A_s * A_s.transpose = 1)
    (hAs' : A_s' * A_s'.transpose = 1) {pts_s : Fin Q → Fin d → ℝ} {wts_s : Fin Q → ℝ}
    (hquad : IsGaussianExactQuad pts_s wts_s (2 * p))
    (f : X → (Fin d → ℝ) → ℝ) (y0 : ℝ) (yCoeff : (Fin d → ℕ) → ℝ)
    (x : X) (hf : ∀ ζ : Fin d → ℝ, f x ζ =
      pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ((A_s').transpose *ᵥ ζ))
    (η_s : Fin d → ℝ) :
    projectToSubdomainPC p hr A_s A_s' pts_s wts_s f x η_s =
      pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) ()
        ((A_s').transpose *ᵥ ((nnCrossBasisMap A_s A_s').mulVec η_s)) := by
  let u₀ : Unit → (Fin d → ℝ) → ℝ :=
    pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α)
  have hf2 : ∀ ζ : Fin d → ℝ, f x ζ =
      pcExpansion p (rotatedPCMean (A_s') u₀) (rotatedPCCoeff (A_s') u₀) () ζ := fun ζ ↦ by
    rw [hf ζ, ← pcExpansion_transpose_mulVec_eq A_s' p]
  rw [projectToSubdomainPC_congr p hr A_s A_s' pts_s wts_s f x
      (pcExpansion p (rotatedPCMean (A_s') u₀) (rotatedPCCoeff (A_s') u₀)) ()
      (fun q ↦ hf2 _) η_s,
    projectToSubdomainPC_full_dim_eq p hr hAs hAs' hquad,
    ← pcExpansion_transpose_mulVec_eq A_s' p]

private lemma collocReducedPC_congr {X₁ X₂ : Type*} {d r Q : ℕ} (p : ℕ)
    (A : Matrix (Fin d) (Fin d) ℝ) (hr : r ≤ d)
    (pts : Fin Q → Fin r → ℝ) (wts : Fin Q → ℝ)
    (u₁ : X₁ → (Fin d → ℝ) → ℝ) (x₁ : X₁) (u₂ : X₂ → (Fin d → ℝ) → ℝ) (x₂ : X₂)
    (h : ∀ ξ : Fin d → ℝ, u₁ x₁ ξ = u₂ x₂ ξ) (η_tilde : Fin r → ℝ) :
    collocReducedPC p A hr pts wts u₁ x₁ η_tilde =
      collocReducedPC p A hr pts wts u₂ x₂ η_tilde := by
  have hc : ∀ α : Fin r → ℕ, reducedCollocPCCoeff A hr pts wts u₁ α x₁ =
      reducedCollocPCCoeff A hr pts wts u₂ α x₂ := fun α ↦ by
    simp only [reducedCollocPCCoeff_def]; exact Finset.sum_congr rfl fun _ _ ↦ by rw [h]
  simp only [collocReducedPC_def, hc]

private lemma collocReducedPC_full_dim_of_eq_pcExpansion {X : Type*} {d Q : ℕ} (p : ℕ)
    (hr : d ≤ d) {A_s' : Matrix (Fin d) (Fin d) ℝ} (hAs' : A_s' * A_s'.transpose = 1)
    {pts_s' : Fin Q → Fin d → ℝ} {wts_s' : Fin Q → ℝ}
    (hquad_s' : IsGaussianExactQuad pts_s' wts_s' (2 * p))
    (g : X → (Fin d → ℝ) → ℝ) (y0 : ℝ) (yCoeff : (Fin d → ℕ) → ℝ) (x : X)
    (hg : ∀ ξ : Fin d → ℝ, g x ξ = pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ξ)
    (ζ : Fin d → ℝ) :
    collocReducedPC p A_s' hr pts_s' wts_s' g x ζ =
      pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ((A_s').transpose *ᵥ ζ) := by
  rw [collocReducedPC_congr p A_s' hr pts_s' wts_s' g x
      (pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α)) () hg ζ]
  have hadapt : adaptedGaussianVec A_s' ((A_s').transpose *ᵥ ζ) = ζ := by
    rw [adaptedGaussianVec_def, Matrix.mulVec_mulVec, hAs', Matrix.one_mulVec]
  have hsub := pcExpansion_sub_collocReducedPC_self hAs' hr hquad_s'
    (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ((A_s').transpose *ᵥ ζ)
  dsimp only at hsub; rw [hadapt] at hsub; linarith

/-- Local Schur complement evaluated at the lifted reduced collocation node
`ξ_q^s = [A_s⁻¹]_r tilde_η_q^s`. -/
def stochasticLocalSchurAt {d r : ℕ} (hr : r ≤ d) {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (A_s : Matrix (Fin d) (Fin d) ℝ) (K_s : (Fin d → ℝ) → Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ)
    (η_tilde_s : Fin r → ℝ) : Matrix ιΓ ιΓ ℝ :=
  subdomainSchur (K_s (liftedCollocNode A_s hr η_tilde_s))

/-- Local Schur right-hand side evaluated at the lifted reduced collocation node
`ξ_q^s = [A_s⁻¹]_r tilde_η_q^s`. -/
def stochasticLocalSchurRhsAt {d r : ℕ} (hr : r ≤ d) {ιI ιΓ : Type*} [Fintype ιI] [DecidableEq ιI]
    (A_s : Matrix (Fin d) (Fin d) ℝ) (K_s : (Fin d → ℝ) → Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ)
    (f_I_s : (Fin d → ℝ) → ιI → ℝ) (f_Γ_s : (Fin d → ℝ) → ιΓ → ℝ)
    (η_tilde_s : Fin r → ℝ) : ιΓ → ℝ :=
  let ξ := liftedCollocNode A_s hr η_tilde_s
  subdomainSchurRhs (K_s ξ) (f_I_s ξ) (f_Γ_s ξ)

/-- Subdomain `s'`'s local reduced polynomial-chaos surrogate `S_Γ^{s'}(tilde_η^{s'})` built via
non-intrusive collocation (`collocReducedPC`) from `stochasticLocalSchurAt` at subdomain `s'`'s
quadrature `(pts_s', wts_s')`. -/
def localSchurPCSurrogate {d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιI ιΓ : Type*} [Fintype ιI]
    [DecidableEq ιI] (A_s' : Matrix (Fin d) (Fin d) ℝ) (pts_s' : Fin Q → Fin r → ℝ)
    (wts_s' : Fin Q → ℝ) (K_s' : (Fin d → ℝ) → Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ)
    (η_tilde_s' : Fin r → ℝ) : Matrix ιΓ ιΓ ℝ :=
  Matrix.of fun i j ↦
    collocReducedPC p A_s' hr pts_s' wts_s'
      (fun (ij : ιΓ × ιΓ) ξ ↦ subdomainSchur (K_s' ξ) ij.1 ij.2) (i, j) η_tilde_s'

/-- Subdomain `s'`'s local reduced polynomial-chaos surrogate `g_Γ^{s'}(tilde_η^{s'})` built via
non-intrusive collocation (`collocReducedPC`) from `stochasticLocalSchurRhsAt` at subdomain `s'`'s
quadrature `(pts_s', wts_s')`. -/
def localSchurRhsPCSurrogate {d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιI ιΓ : Type*} [Fintype ιI]
    [DecidableEq ιI] (A_s' : Matrix (Fin d) (Fin d) ℝ) (pts_s' : Fin Q → Fin r → ℝ)
    (wts_s' : Fin Q → ℝ) (K_s' : (Fin d → ℝ) → Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ)
    (f_I_s' : (Fin d → ℝ) → ιI → ℝ) (f_Γ_s' : (Fin d → ℝ) → ιΓ → ℝ)
    (η_tilde_s' : Fin r → ℝ) : ιΓ → ℝ :=
  fun i ↦
    collocReducedPC p A_s' hr pts_s' wts_s'
      (fun (k : ιΓ) ξ ↦ subdomainSchurRhs (K_s' ξ) (f_I_s' ξ) (f_Γ_s' ξ) k) i η_tilde_s'

/-- Projected local Schur complement from subdomain `s'`'s reduced PC surrogate onto subdomain `s`'s
reduced basis `tilde_η^s` via `(pts_s, wts_s)`. -/
def projectedSchurMatrix {d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιI ιΓ : Type*} [Fintype ιI]
    [DecidableEq ιI] (A_s A_s' : Matrix (Fin d) (Fin d) ℝ)
    (pts_s pts_s' : Fin Q → Fin r → ℝ) (wts_s wts_s' : Fin Q → ℝ)
    (K_s' : (Fin d → ℝ) → Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ)
    (η_tilde_s : Fin r → ℝ) : Matrix ιΓ ιΓ ℝ :=
  Matrix.of fun i j ↦
    projectToSubdomainPC p hr A_s A_s' pts_s wts_s
      (fun (ij : ιΓ × ιΓ) ζ ↦
        localSchurPCSurrogate p hr A_s' pts_s' wts_s' K_s' ζ ij.1 ij.2) (i, j) η_tilde_s

/-- Projected local Schur right-hand side from subdomain `s'`'s reduced PC surrogate onto subdomain
`s`'s reduced basis `tilde_η^s` via `(pts_s, wts_s)`. -/
def projectedSchurRhs {d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιI ιΓ : Type*} [Fintype ιI]
    [DecidableEq ιI] (A_s A_s' : Matrix (Fin d) (Fin d) ℝ)
    (pts_s pts_s' : Fin Q → Fin r → ℝ) (wts_s wts_s' : Fin Q → ℝ)
    (K_s' : (Fin d → ℝ) → Matrix (ιI ⊕ ιΓ) (ιI ⊕ ιΓ) ℝ)
    (f_I_s' : (Fin d → ℝ) → ιI → ℝ) (f_Γ_s' : (Fin d → ℝ) → ιΓ → ℝ)
    (η_tilde_s : Fin r → ℝ) : ιΓ → ℝ :=
  fun i ↦ projectToSubdomainPC p hr A_s A_s' pts_s wts_s
    (fun (k : ιΓ) ζ ↦
      localSchurRhsPCSurrogate p hr A_s' pts_s' wts_s' K_s' f_I_s' f_Γ_s' ζ k) i η_tilde_s

/-- Assembled global Schur complement in subdomain `s`'s reduced coordinates `tilde_η^s`, combining
the unprojected local Schur complement on subdomain `s` with cross-projected reduced PC surrogates
from all other subdomains `s' ≠ s`. -/
def stochasticGlobalSchur {N_D d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιΓ : Type*}
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (A : Fin N_D → Matrix (Fin d) (Fin d) ℝ)
    (pts : Fin N_D → Fin Q → Fin r → ℝ) (wts : Fin N_D → Fin Q → ℝ)
    (K : ∀ s, (Fin d → ℝ) → Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (s : Fin N_D) (η_tilde_s : Fin r → ℝ) :
    Matrix ιΓ ιΓ ℝ :=
  (R s)ᵀ * stochasticLocalSchurAt hr (A s) (K s) η_tilde_s * R s +
    ∑ s' ∈ Finset.univ.erase s,
      (R s')ᵀ *
        projectedSchurMatrix p hr (A s) (A s') (pts s) (pts s') (wts s) (wts s') (K s') η_tilde_s *
        R s'

/-- Assembled global Schur right-hand side in subdomain `s`'s reduced coordinates `tilde_η^s`,
combining the unprojected local Schur right-hand side on subdomain `s` with cross-projected reduced
PC surrogates from all other subdomains `s' ≠ s`. -/
def stochasticGlobalSchurRhs {N_D d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιΓ : Type*}
    {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)] [∀ s, DecidableEq (ιI_s s)]
    [∀ s, Fintype (ιΓ_s s)] (A : Fin N_D → Matrix (Fin d) (Fin d) ℝ)
    (pts : Fin N_D → Fin Q → Fin r → ℝ) (wts : Fin N_D → Fin Q → ℝ)
    (K : ∀ s, (Fin d → ℝ) → Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, (Fin d → ℝ) → ιI_s s → ℝ) (f_Γ : ∀ s, (Fin d → ℝ) → ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (s : Fin N_D) (η_tilde_s : Fin r → ℝ) :
    ιΓ → ℝ :=
  (R s)ᵀ *ᵥ stochasticLocalSchurRhsAt hr (A s) (K s) (f_I s) (f_Γ s) η_tilde_s +
    ∑ s' ∈ Finset.univ.erase s,
      (R s')ᵀ *ᵥ projectedSchurRhs p hr (A s) (A s') (pts s) (pts s') (wts s) (wts s')
        (K s') (f_I s') (f_Γ s') η_tilde_s

/-- Interface solution in subdomain `s`'s reduced stochastic space. -/
def stochasticNNInterfaceSol {N_D d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιΓ : Type*} [Fintype ιΓ]
    [DecidableEq ιΓ] {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)]
    [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    (A : Fin N_D → Matrix (Fin d) (Fin d) ℝ) (pts : Fin N_D → Fin Q → Fin r → ℝ)
    (wts : Fin N_D → Fin Q → ℝ)
    (K : ∀ s, (Fin d → ℝ) → Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, (Fin d → ℝ) → ιI_s s → ℝ) (f_Γ : ∀ s, (Fin d → ℝ) → ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (s : Fin N_D) (η_tilde_s : Fin r → ℝ) : ιΓ → ℝ :=
  (stochasticGlobalSchur p hr A pts wts K R s η_tilde_s)⁻¹ *ᵥ
    stochasticGlobalSchurRhs p hr A pts wts K f_I f_Γ R s η_tilde_s

/-- Interior solution in subdomain `s`'s reduced stochastic space. -/
def stochasticNNInteriorSol {N_D d r Q : ℕ} (p : ℕ) (hr : r ≤ d) {ιΓ : Type*} [Fintype ιΓ]
    [DecidableEq ιΓ] {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)]
    [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    (A : Fin N_D → Matrix (Fin d) (Fin d) ℝ) (pts : Fin N_D → Fin Q → Fin r → ℝ)
    (wts : Fin N_D → Fin Q → ℝ)
    (K : ∀ s, (Fin d → ℝ) → Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, (Fin d → ℝ) → ιI_s s → ℝ) (f_Γ : ∀ s, (Fin d → ℝ) → ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (s : Fin N_D) (η_tilde_s : Fin r → ℝ) : ιI_s s → ℝ :=
  let ξ_s := liftedCollocNode (A s) hr η_tilde_s
  (K s ξ_s).toBlocks₁₁⁻¹ *ᵥ
    (f_I s ξ_s - (K s ξ_s).toBlocks₁₂ *ᵥ
      (R s *ᵥ stochasticNNInterfaceSol p hr A pts wts K f_I f_Γ R s η_tilde_s))

/-- **End-to-End Stochastic Neumann–Neumann Consistency (`r = d`)**: when `r = d`, every subdomain
basis matrix `A s` is orthogonal, every subdomain quadrature `(pts s', wts s')` has algebraic
exactness `2 * p`, each local Schur matrix and right-hand side is an order-`p` PC expansion in `ξ`
(polynomial degree `≤ p`), and each deterministic matrix at `ξ = A_sᵀ η_s` is `PosDef` with
covering `R`, both local PC surrogates (`s'`) and cross-subdomain projections (`s' ≠ s`) are exact,
so the assembled stochastic global Schur matrix and RHS coincide identically with the true global
Schur matrix and RHS at `ξ = (A s)ᵀ *ᵥ η_s`, recovering the exact interface and interior solutions
of every subdomain system at `ξ`. -/
theorem stochasticNN_solves_full_dim_system {N_D d Q : ℕ} (p : ℕ) (hr : d ≤ d) {ιΓ : Type*}
    [Fintype ιΓ] [DecidableEq ιΓ] {ιI_s ιΓ_s : Fin N_D → Type*} [∀ s, Fintype (ιI_s s)]
    [∀ s, DecidableEq (ιI_s s)] [∀ s, Fintype (ιΓ_s s)]
    {A : Fin N_D → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ s, A s * (A s).transpose = 1)
    {pts : Fin N_D → Fin Q → Fin d → ℝ} {wts : Fin N_D → Fin Q → ℝ}
    (hquad : ∀ s, IsGaussianExactQuad (pts s) (wts s) (2 * p))
    (K : ∀ s, (Fin d → ℝ) → Matrix (ιI_s s ⊕ ιΓ_s s) (ιI_s s ⊕ ιΓ_s s) ℝ)
    (f_I : ∀ s, (Fin d → ℝ) → ιI_s s → ℝ) (f_Γ : ∀ s, (Fin d → ℝ) → ιΓ_s s → ℝ)
    (R : ∀ s, Matrix (ιΓ_s s) ιΓ ℝ) (hcov : ∀ v : ιΓ → ℝ, (∀ s, R s *ᵥ v = 0) → v = 0)
    (hpos : ∀ s ξ, (K s ξ).PosDef)
    (hS_poly : ∀ s' (i j : ιΓ_s s'), ∃ (y0 : ℝ) (yCoeff : (Fin d → ℕ) → ℝ),
      ∀ ξ, subdomainSchur (K s' ξ) i j =
        pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ξ)
    (hg_poly : ∀ s' (i : ιΓ_s s'), ∃ (y0 : ℝ) (yCoeff : (Fin d → ℕ) → ℝ),
      ∀ ξ, subdomainSchurRhs (K s' ξ) (f_I s' ξ) (f_Γ s' ξ) i =
        pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ξ)
    (s : Fin N_D) (η_s : Fin d → ℝ) :
    let ξ := (A s).transpose *ᵥ η_s
    let K_ξ := fun s' ↦ K s' ξ
    let f_I_ξ := fun s' ↦ f_I s' ξ
    let f_Γ_ξ := fun s' ↦ f_Γ s' ξ
    let u_Γ := stochasticNNInterfaceSol p hr A pts wts K f_I f_Γ R s η_s
    let u_I := stochasticNNInteriorSol p hr A pts wts K f_I f_Γ R s η_s
    stochasticGlobalSchur p hr A pts wts K R s η_s = globalSchurMatrix K_ξ R ∧
      stochasticGlobalSchurRhs p hr A pts wts K f_I f_Γ R s η_s =
        globalSchurRhs K_ξ f_I_ξ f_Γ_ξ R ∧
      u_Γ = nnGlobalInterfaceSol K_ξ f_I_ξ f_Γ_ξ R ∧
      u_I = nnSubdomainInteriorSol (K_ξ s) (f_I_ξ s) (R s) u_Γ ∧
      globalSchurMatrix K_ξ R *ᵥ u_Γ = globalSchurRhs K_ξ f_I_ξ f_Γ_ξ R := by
  intro ξ K_ξ f_I_ξ f_Γ_ξ u_Γ u_I
  have hlift : ∀ s' (ζ : Fin d → ℝ),
      liftedCollocNode (A s') hr ζ = (A s').transpose *ᵥ ζ := fun s' ζ ↦ by
    rw [liftedCollocNode_eq_transpose_mulVec_zeroPadVec (hA s') hr ζ]
    congr 1; ext j; simp [zeroPadVec_def, j.isLt]
  have harg : ∀ s', (A s').transpose *ᵥ ((nnCrossBasisMap (A s) (A s')).mulVec η_s) = ξ :=
    fun s' ↦ by
      rw [nnCrossBasisMap_eq_mul_transpose (hA s), Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        mul_eq_one_comm.mp (hA s'), Matrix.one_mul]
  have hS_eq : ∀ s', projectedSchurMatrix p hr (A s) (A s') (pts s) (pts s') (wts s) (wts s')
      (K s') η_s = subdomainSchur (K_ξ s') := fun s' ↦ by
    ext i j; rcases hS_poly s' i j with ⟨y0, yCoeff, hy⟩
    have hsur : ∀ ζ : Fin d → ℝ,
        localSchurPCSurrogate p hr (A s') (pts s') (wts s') (K s') ζ i j =
          pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ((A s').transpose *ᵥ ζ) :=
      fun ζ ↦ collocReducedPC_full_dim_of_eq_pcExpansion p hr (hA s') (hquad s')
        (fun (ij : ιΓ_s s' × ιΓ_s s') ξ' ↦ subdomainSchur (K s' ξ') ij.1 ij.2)
        y0 yCoeff (i, j) hy ζ
    rw [projectedSchurMatrix, Matrix.of_apply,
      projectToSubdomainPC_full_dim_of_eq_pcExpansion p hr (hA s) (hA s') (hquad s)
        (fun (ij : ιΓ_s s' × ιΓ_s s') ζ ↦
          localSchurPCSurrogate p hr (A s') (pts s') (wts s') (K s') ζ ij.1 ij.2)
        y0 yCoeff (i, j) hsur η_s, harg s']
    exact (hy ξ).symm
  have hg_eq : ∀ s',
      projectedSchurRhs p hr (A s) (A s') (pts s) (pts s') (wts s) (wts s')
        (K s') (f_I s') (f_Γ s') η_s =
        subdomainSchurRhs (K_ξ s') (f_I_ξ s') (f_Γ_ξ s') := fun s' ↦ by
    ext i; rcases hg_poly s' i with ⟨y0, yCoeff, hy⟩
    have hsur : ∀ ζ : Fin d → ℝ,
        localSchurRhsPCSurrogate p hr (A s') (pts s') (wts s') (K s') (f_I s') (f_Γ s') ζ i =
          pcExpansion p (fun _ : Unit ↦ y0) (fun α _ ↦ yCoeff α) () ((A s').transpose *ᵥ ζ) :=
      fun ζ ↦ collocReducedPC_full_dim_of_eq_pcExpansion p hr (hA s') (hquad s')
        (fun (k : ιΓ_s s') ξ' ↦ subdomainSchurRhs (K s' ξ') (f_I s' ξ') (f_Γ s' ξ') k)
        y0 yCoeff i hy ζ
    rw [projectedSchurRhs,
      projectToSubdomainPC_full_dim_of_eq_pcExpansion p hr (hA s) (hA s') (hquad s)
        (fun (k : ιΓ_s s') ζ ↦
          localSchurRhsPCSurrogate p hr (A s') (pts s') (wts s') (K s') (f_I s') (f_Γ s') ζ k)
        y0 yCoeff i hsur η_s, harg s']
    exact (hy ξ).symm
  have hGS : stochasticGlobalSchur p hr A pts wts K R s η_s = globalSchurMatrix K_ξ R := by
    rw [stochasticGlobalSchur, stochasticLocalSchurAt, hlift s η_s, globalSchurMatrix_def,
      ← Finset.add_sum_erase Finset.univ
        (fun s' ↦ (R s')ᵀ * subdomainSchur (K_ξ s') * R s') (Finset.mem_univ s)]
    congr 1; exact Finset.sum_congr rfl fun s' _ ↦ by rw [hS_eq s']
  have hGR : stochasticGlobalSchurRhs p hr A pts wts K f_I f_Γ R s η_s =
      globalSchurRhs K_ξ f_I_ξ f_Γ_ξ R := by
    rw [stochasticGlobalSchurRhs, stochasticLocalSchurRhsAt, hlift s η_s, globalSchurRhs_def,
      ← Finset.add_sum_erase Finset.univ
        (fun s' ↦ (R s')ᵀ *ᵥ subdomainSchurRhs (K_ξ s') (f_I_ξ s') (f_Γ_ξ s'))
        (Finset.mem_univ s)]
    congr 1; exact Finset.sum_congr rfl fun s' _ ↦ by rw [hg_eq s']
  have huG : u_Γ = nnGlobalInterfaceSol K_ξ f_I_ξ f_Γ_ξ R := by
    dsimp only [u_Γ]; rw [stochasticNNInterfaceSol, nnGlobalInterfaceSol_def, hGS, hGR]
  have huI : u_I = nnSubdomainInteriorSol (K_ξ s) (f_I_ξ s) (R s) u_Γ := by
    dsimp only [u_I, u_Γ]; rw [stochasticNNInteriorSol, nnSubdomainInteriorSol_def, hlift s η_s]
  have hsol := (nnNonIterative_solves_all_subdomains (fun s' ↦ hpos s' ξ) f_I_ξ f_Γ_ξ R hcov).1
  rw [← huG] at hsol; exact ⟨hGS, hGR, huG, huI, hsol⟩

end StochasticNN

/-! ### 4. Computational Complexity (Flops) and Cost Ratio Analysis -/

section ComputationalCost

/-- Approximate LU factorization and triangular solve flop count `(2 / 3) * n ^ 3 + 2 * n ^ 2`
for a dense `n × n` linear system. -/
def luSolveFlops (n : ℝ) : ℝ := (2 / 3 : ℝ) * n ^ 3 + 2 * n ^ 2

/-- Definitional expansion of `luSolveFlops`. -/
theorem luSolveFlops_def (n : ℝ) : luSolveFlops n = (2 / 3 : ℝ) * n ^ 3 + 2 * n ^ 2 := by rfl

/-- Total collocation flop count for the full-domain `d`-dimensional stochastic solver with `N_xi`
collocation points and `n` total spatial degrees of freedom:
`N_xi * ((2 / 3) * n ^ 3 + 2 * n ^ 2)`. -/
def fullPCCollocFlops (N_xi n : ℝ) : ℝ := N_xi * luSolveFlops n

/-- Definitional expansion of `fullPCCollocFlops`. -/
theorem fullPCCollocFlops_def (N_xi n : ℝ) :
    fullPCCollocFlops N_xi n = N_xi * ((2 / 3 : ℝ) * n ^ 3 + 2 * n ^ 2) := by rfl

/-- Total collocation flop count for domain-decomposed reduced basis adaptation with uniform
collocation count `N_eta`, `N_D` subdomains of interior sizes `n_I s`, and global interface size
`n_Γ`: `N_eta * ∑ s, ((2 / 3) * n_I s ^ 3 + 2 * n_I s ^ 2 + (2 / 3) * n_Γ ^ 3 + 2 * n_Γ ^ 2)`. -/
def ddReducedCollocFlops {N_D : ℕ} (N_eta : ℝ) (n_I : Fin N_D → ℝ) (n_Γ : ℝ) : ℝ :=
  N_eta * ∑ s : Fin N_D, (luSolveFlops (n_I s) + luSolveFlops n_Γ)

/-- Definitional expansion of `ddReducedCollocFlops`. -/
theorem ddReducedCollocFlops_def {N_D : ℕ} (N_eta : ℝ) (n_I : Fin N_D → ℝ) (n_Γ : ℝ) :
    ddReducedCollocFlops N_eta n_I n_Γ = N_eta * ∑ s : Fin N_D,
      ((2 / 3 : ℝ) * (n_I s) ^ 3 + 2 * (n_I s) ^ 2 +
        ((2 / 3 : ℝ) * n_Γ ^ 3 + 2 * n_Γ ^ 2)) := by rfl

/-- Exact flop count of cross-subdomain polynomial chaos projections across `N_D` subdomains with
`N_eta_s` collocation nodes, `N_PC` polynomial chaos terms, and `n_Γ` interface degrees of freedom:
`N_D * ((N_D - 1) * N_eta_s * N_PC * (2 * n_Γ ^ 2 - 1) + N_D * N_eta_s * n_Γ ^ 2) +
N_D * ((N_D - 1) * N_eta_s * N_PC * (2 * n_Γ - 1) + N_D * N_eta_s * n_Γ)`. -/
def projectionFlops (N_D N_eta_s N_PC n_Γ : ℝ) : ℝ :=
  N_D * ((N_D - 1) * N_eta_s * N_PC * (2 * n_Γ ^ 2 - 1) + N_D * N_eta_s * n_Γ ^ 2) +
    N_D * ((N_D - 1) * N_eta_s * N_PC * (2 * n_Γ - 1) + N_D * N_eta_s * n_Γ)

/-- Definitional expansion of `projectionFlops`. -/
theorem projectionFlops_def (N_D N_eta_s N_PC n_Γ : ℝ) :
    projectionFlops N_D N_eta_s N_PC n_Γ =
      N_D * ((N_D - 1) * N_eta_s * N_PC * (2 * n_Γ ^ 2 - 1) + N_D * N_eta_s * n_Γ ^ 2) +
        N_D * ((N_D - 1) * N_eta_s * N_PC * (2 * n_Γ - 1) + N_D * N_eta_s * n_Γ) := by rfl

/-- Closed-form vectorization identity simplifying `projectionFlops` into the single-product form
`N_D * N_eta_s * ((N_D - 1) * N_PC * (2 * (n_Γ ^ 2 + n_Γ) - 2) + N_D * (n_Γ ^ 2 + n_Γ))`. -/
theorem projectionFlops_factored (N_D N_eta_s N_PC n_Γ : ℝ) :
    projectionFlops N_D N_eta_s N_PC n_Γ = N_D * N_eta_s *
      ((N_D - 1) * N_PC * (2 * (n_Γ ^ 2 + n_Γ) - 2) + N_D * (n_Γ ^ 2 + n_Γ)) := by
  rw [projectionFlops_def]; ring

/-- Computational cost ratio comparing full polynomial chaos collocation flops against
domain-decomposed reduced collocation flops (excluding projection overhead). -/
def costRatio {N_D : ℕ} (N_xi N_eta n : ℝ) (n_I : Fin N_D → ℝ) (n_Γ : ℝ) : ℝ :=
  fullPCCollocFlops N_xi n / ddReducedCollocFlops N_eta n_I n_Γ

/-- Computational cost ratio including cross-subdomain projection flops. -/
def costRatioWithProj {N_D : ℕ} (N_xi N_eta N_PC n : ℝ) (n_I : Fin N_D → ℝ) (n_Γ : ℝ) : ℝ :=
  fullPCCollocFlops N_xi n /
    (ddReducedCollocFlops N_eta n_I n_Γ + projectionFlops (N_D : ℝ) N_eta N_PC n_Γ)

/-- Strict positivity of `luSolveFlops n` for `n > 0`. -/
theorem luSolveFlops_pos {n : ℝ} (hn : 0 < n) : 0 < luSolveFlops n := by
  rw [luSolveFlops_def]; positivity

/-- Strict monotonicity of `luSolveFlops` on `[0, ∞)`. -/
theorem luSolveFlops_lt_of_lt {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) :
    luSolveFlops a < luSolveFlops b := by
  rw [luSolveFlops_def, luSolveFlops_def]
  have h3 : a ^ 3 < b ^ 3 := pow_lt_pow_left₀ hab ha (by decide)
  have h2 : a ^ 2 < b ^ 2 := pow_lt_pow_left₀ hab ha (by decide)
  nlinarith

/-- Nonnegativity of `projectionFlops` when `1 ≤ N_D`, `0 ≤ N_eta_s`, `0 ≤ N_PC`, and `1 ≤ n_Γ`. -/
theorem projectionFlops_nonneg {N_D N_eta_s N_PC n_Γ : ℝ} (hND : 1 ≤ N_D) (hQ : 0 ≤ N_eta_s)
    (hPC : 0 ≤ N_PC) (hnΓ : 1 ≤ n_Γ) : 0 ≤ projectionFlops N_D N_eta_s N_PC n_Γ := by
  rw [projectionFlops_def]
  have hND0 : 0 ≤ N_D := by linarith
  have h1 : 0 ≤ N_D - 1 := by linarith
  have hn1 : 0 ≤ 2 * n_Γ - 1 := by linarith
  have hn2 : 0 ≤ 2 * n_Γ ^ 2 - 1 := by nlinarith
  positivity

/-- **Cost Reduction Guarantee (`1 < costRatio`)**: whenever `0 < N_eta < N_xi`, the summed
subdomain and interface LU flop count is positive and bounded by `luSolveFlops n`, we have
`1 < costRatio N_xi N_eta n n_I n_Γ`. -/
theorem costRatio_gt_one {N_D : ℕ} {N_xi N_eta n : ℝ} (hN_eta : 0 < N_eta) (hN_lt : N_eta < N_xi)
    {n_I : Fin N_D → ℝ} {n_Γ : ℝ}
    (hsub : ∑ s : Fin N_D, (luSolveFlops (n_I s) + luSolveFlops n_Γ) ≤ luSolveFlops n)
    (hpos_dd : 0 < ∑ s : Fin N_D, (luSolveFlops (n_I s) + luSolveFlops n_Γ)) :
    1 < costRatio N_xi N_eta n n_I n_Γ := by
  rw [costRatio, ddReducedCollocFlops, fullPCCollocFlops, one_lt_div (mul_pos hN_eta hpos_dd)]
  have hlu_pos : 0 < luSolveFlops n := lt_of_lt_of_le hpos_dd hsub
  calc N_eta * ∑ s : Fin N_D, (luSolveFlops (n_I s) + luSolveFlops n_Γ)
      ≤ N_eta * luSolveFlops n := mul_le_mul_of_nonneg_left hsub hN_eta.le
    _ < N_xi * luSolveFlops n := mul_lt_mul_of_pos_right hN_lt hlu_pos

/-- **Full-Cost Reduction Guarantee Including Projection (`1 < costRatioWithProj`)**: when
`ddReducedCollocFlops N_eta n_I n_Γ + projectionFlops N_D N_eta N_PC n_Γ < fullPCCollocFlops N_xi n`
with positive denominator, `1 < costRatioWithProj N_xi N_eta N_PC n n_I n_Γ`. -/
theorem costRatioWithProj_gt_one {N_D : ℕ} {N_xi N_eta N_PC n : ℝ} {n_I : Fin N_D → ℝ} {n_Γ : ℝ}
    (hden : 0 < ddReducedCollocFlops N_eta n_I n_Γ + projectionFlops (N_D : ℝ) N_eta N_PC n_Γ)
    (hlt : ddReducedCollocFlops N_eta n_I n_Γ + projectionFlops (N_D : ℝ) N_eta N_PC n_Γ <
      fullPCCollocFlops N_xi n) :
    1 < costRatioWithProj N_xi N_eta N_PC n n_I n_Γ := by
  rw [costRatioWithProj, one_lt_div hden]; exact hlt

/-- **Benchmark Cost-Ratio Verification (`d = 10`, `N_D = 8`, `r = 3`)**: for `N_xi = 8761`,
`N_eta = 441` (level-5 Smolyak sparse grid in `r = 3` versus `d = 10` on `n = 1500` spatial
unknowns split into `N_D = 8` subdomains of `180` interior unknowns and `n_Γ = 60` interface
unknowns, with `N_PC = 19` chaos terms), `costRatioWithProj > 100`. -/
theorem costRatioWithProj_benchmark_gt_hundred :
    let n_I : Fin 8 → ℝ := fun _ ↦ 180
    100 < costRatioWithProj 8761 441 19 1500 n_I 60 := by
  dsimp only [costRatioWithProj, fullPCCollocFlops, ddReducedCollocFlops, projectionFlops,
    luSolveFlops]; norm_num

end ComputationalCost

end Papers.arxiv_1709_02488
