module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongsheng Tang, Ting Yao, Shixin Zhu,
   Xiaoshan Kai, "A family of constacyclic codes over $\mathbb{F}_{2^{m}}+u\mathbb{F}_{2^{m}}$
   and its application to quantum codes", arXiv:1712.02081 (v2),
   https://arxiv.org/abs/1712.02081. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1712_02081.Basic
public import Papers.arxiv_1712_02081.ConstacyclicGray
public import Papers.arxiv_1712_02081.DualContaining
public import PaperLib.InformationTheory.QuantumCode.CSS
public import TauCeti.InformationTheory.Coding.GeneratorParityCheck
public import TauCeti.InformationTheory.Coding.EuclideanDual

import Mathlib.Data.Fintype.BigOperators

/-!
# Binary Quantum CSS Codes from Dual-Containing `(1+u)`-Constacyclic Codes

Formalization of `Theorem 6.3`, `Theorem 6.4`, and `Theorem 6.5` of
`main.tex` (`arXiv:1712.02081v2`) under standard Lean axioms:

1. **Binary CSS construction (`Theorem 6.3`)**: given binary linear codes `C, C'` of length `N`
   with `Submodule.euclideanDual C ≤ C'`, construction of a CSS code `Q` with `Q.codeX = C`,
   `Q.codeZ = C'`, `Q.stabX = Submodule.euclideanDual C'`, `Q.stabZ = Submodule.euclideanDual C`,
   `Q.logicalQubits = dim C + dim C' - N`, and minimum distance at least `min d(C) d(C')` when
   `0 < Q.logicalQubits`, together with the dual-containing specialization `C^⊥ ≤ C`
   (`cssCodeOfDualLe`, `cssCode_of_euclideanDual_le`, `cssCodeOfSelfDualContaining`,
   `cssCode_of_euclideanDual_le_self`).
2. **Gray image duality and quasi-cyclicity (`Theorem 6.4`)**: under a trace-orthogonal basis `B`,
   the Gray map preserves orthogonality (`dotProduct_grayMap_eq_zero_of_dotProduct_eq_zero`), hence
   `grayImage B (Submodule.euclideanDual C) = Submodule.euclideanDual (grayImage B C)`
   (`grayImage_euclideanDual_eq`) and the Gray image of any dual-containing `(1+u)`-constacyclic
   code is a dual-containing binary linear quasi-cyclic code of index `m`, equal cardinality, and
   equal Lee/Hamming minimum distance (`dualContaining_quasiCyclic_grayImage`).
3. **Quantum CSS codes from `f ∣ g*` (`Theorem 6.5`)**: combining `Theorem 6.2`, `Theorem 6.3`,
   and `Theorem 6.4` to obtain binary quantum CSS codes of length `2 * m * n`, dimension
   `4 * m * g.natDegree + 2 * m * h.natDegree - 2 * m * n`, and minimum distance at least
   `leeMinDist B C` (`cssCodeOfConstacyclic`, `cssCode_of_constacyclic_dvd_reciprocal`), together
   with the exact minimum-distance witness theorem `cssCode_minDist_eq_of_witness`.

## Main declarations

* `Papers.arxiv_1712_02081.cssCodeOfDualLe`,
  `Papers.arxiv_1712_02081.cssCode_of_euclideanDual_le`,
  `Papers.arxiv_1712_02081.cssCodeOfSelfDualContaining`,
  `Papers.arxiv_1712_02081.cssCode_of_euclideanDual_le_self` (`Theorem 6.3`).
* `Papers.arxiv_1712_02081.dotProduct_grayMap_eq_zero_of_dotProduct_eq_zero`,
  `Papers.arxiv_1712_02081.grayImage_euclideanDual_le`,
  `Papers.arxiv_1712_02081.grayImage_euclideanDual_eq`,
  `Papers.arxiv_1712_02081.dualContaining_quasiCyclic_grayImage` (`Theorem 6.4`).
* `Papers.arxiv_1712_02081.finrank_grayImage_constacyclicPolyCode`,
  `Papers.arxiv_1712_02081.cssCodeOfConstacyclic`,
  `Papers.arxiv_1712_02081.cssCode_of_constacyclic_dvd_reciprocal` (`Theorem 6.5`),
  `Papers.arxiv_1712_02081.cssCode_minDist_eq_of_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:1712.02081v2`), Section 6:
* Theorem 6.3 (`main.tex:623–630`): `cssCode_of_euclideanDual_le`,
  `cssCode_of_euclideanDual_le_self`.
* Theorem 6.4 (`main.tex:639–675`): `dotProduct_grayMap_eq_zero_of_dotProduct_eq_zero`,
  `grayImage_euclideanDual_le`, `grayImage_euclideanDual_eq`,
  `dualContaining_quasiCyclic_grayImage`.
* Theorem 6.5 (`main.tex:684–690`): `cssCode_of_constacyclic_dvd_reciprocal`.

## Formalization Notes

None (in the proof of Theorem 6.4 at `main.tex:648`, the $u$-component of $c_1 \cdot c_2 = 0$ is
written $r_1 q_1 + r_2 q_2 = 0$ instead of $r_1 q_2 + q_1 r_2 = 0$; the statement of Theorem 6.4
and its formalized proof use the exact $(r_1 + u q_1)(r_2 + u q_2)$ expansion).
-/

public section

namespace Papers.arxiv_1712_02081

open Finset Module Polynomial

/-! ### 1. Binary CSS Construction (`Theorem 6.3`) -/

section Theorem63

private lemma reindex_checkedBy {F ι ρ ρ' : Type*} [Field F] [Fintype ι]
    (H : Matrix ρ ι F) (e : ρ' ≃ ρ) :
    (H.submatrix e id).checkedBy = H.checkedBy := by
  ext x
  rw [Matrix.mem_checkedBy_iff, Matrix.mem_checkedBy_iff]
  constructor
  · intro hx
    ext r
    have h := congrFun hx (e.symm r)
    change H.mulVec x (e (e.symm r)) = 0 at h
    simpa only [e.apply_symm_apply, Pi.zero_apply] using h
  · intro hx
    ext r'
    exact congrFun hx (e r')

private lemma reindex_generatedBy {F ι ρ ρ' : Type*} [Field F] [Fintype ρ] [Fintype ρ']
    (H : Matrix ρ ι F) (e : ρ' ≃ ρ) :
    (H.submatrix e id).generatedBy = H.generatedBy := by
  ext x
  rw [Matrix.mem_generatedBy_iff, Matrix.mem_generatedBy_iff]
  constructor
  · rintro ⟨a, rfl⟩
    refine ⟨fun r ↦ a (e.symm r), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv e.symm _ _ fun r' ↦ by simp
  · rintro ⟨a, rfl⟩
    refine ⟨fun r' ↦ a (e r'), ?_⟩
    ext j
    simp only [Matrix.vecMul, dotProduct, Matrix.submatrix_apply, id_eq]
    exact Fintype.sum_equiv e (fun r' ↦ a (e r') * H (e r') j)
      (fun r ↦ a r * H r j) fun _ ↦ rfl

private lemma exists_isParityCheckMatrix_fin {N : ℕ}
    (C : TauCeti.LinearCode (ZMod 2) (Fin N)) :
    ∃ H : Matrix (Fin (N - Module.finrank (ZMod 2) C)) (Fin N) (ZMod 2),
      C.IsParityCheckMatrix H ∧ LinearIndependent (ZMod 2) H.row := by
  obtain ⟨H, hH, hli⟩ := TauCeti.LinearCode.exists_isParityCheckMatrix C
  have hcard : Fintype.card (Fin N) - Module.finrank (ZMod 2) C =
      N - Module.finrank (ZMod 2) C := by rw [Fintype.card_fin]
  let e : Fin (N - Module.finrank (ZMod 2) C) ≃
      Fin (Fintype.card (Fin N) - Module.finrank (ZMod 2) C) := finCongr hcard.symm
  refine ⟨H.submatrix e id, ?_, ?_⟩
  · rw [TauCeti.LinearCode.isParityCheckMatrix_def] at hH ⊢
    exact (reindex_checkedBy H e).trans hH
  · exact hli.comp e e.injective

/-- Explicit binary CSS code built from parity-check matrices of two binary linear codes `C, C'`
of length `N` satisfying `Submodule.euclideanDual C ≤ C'` (`Theorem 6.3`). -/
noncomputable def cssCodeOfDualLe {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    TauCeti.CSSCode (ZMod 2) (Fin N)
      (Fin (N - Module.finrank (ZMod 2) C'))
      (Fin (N - Module.finrank (ZMod 2) C)) where
  checkX := Classical.choose (exists_isParityCheckMatrix_fin C')
  checkZ := Classical.choose (exists_isParityCheckMatrix_fin C)
  comm := by
    have hH' : C'.IsParityCheckMatrix (Classical.choose (exists_isParityCheckMatrix_fin C')) :=
      (Classical.choose_spec (exists_isParityCheckMatrix_fin C')).1
    have hH : C.IsParityCheckMatrix (Classical.choose (exists_isParityCheckMatrix_fin C)) :=
      (Classical.choose_spec (exists_isParityCheckMatrix_fin C)).1
    have hgen : (Classical.choose (exists_isParityCheckMatrix_fin C')).generatedBy =
        Submodule.euclideanDual C' :=
      (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
        ((TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mp hH')
    have hchk : (Classical.choose (exists_isParityCheckMatrix_fin C)).checkedBy = C :=
      (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp hH
    have hle : Submodule.euclideanDual C' ≤ C := by
      have h1 := Submodule.euclideanDual_antitone hsub
      rwa [Submodule.euclideanDual_euclideanDual] at h1
    rw [← TauCeti.isCSSPair_def, TauCeti.isCSSPair_iff_generatedBy_le_checkedBy, hgen, hchk]
    exact hle

/-- The X-code `Q.codeX` of `cssCodeOfDualLe hsub` is `C`. -/
@[simp]
theorem cssCodeOfDualLe_codeX {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    (cssCodeOfDualLe hsub).codeX = C := by
  rw [TauCeti.CSSCode.codeX_def]
  exact (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp
    (Classical.choose_spec (exists_isParityCheckMatrix_fin C)).1

/-- The Z-code `Q.codeZ` of `cssCodeOfDualLe hsub` is `C'`. -/
@[simp]
theorem cssCodeOfDualLe_codeZ {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    (cssCodeOfDualLe hsub).codeZ = C' := by
  rw [TauCeti.CSSCode.codeZ_def]
  exact (TauCeti.LinearCode.isParityCheckMatrix_def _ _).mp
    (Classical.choose_spec (exists_isParityCheckMatrix_fin C')).1

/-- The X-stabilizer code `Q.stabX` of `cssCodeOfDualLe hsub` is `Submodule.euclideanDual C'`. -/
@[simp]
theorem cssCodeOfDualLe_stabX {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    (cssCodeOfDualLe hsub).stabX = Submodule.euclideanDual C' := by
  rw [TauCeti.CSSCode.stabX_def]
  exact (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
    ((TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mp
      (Classical.choose_spec (exists_isParityCheckMatrix_fin C')).1)

/-- The Z-stabilizer code `Q.stabZ` of `cssCodeOfDualLe hsub` is `Submodule.euclideanDual C`. -/
@[simp]
theorem cssCodeOfDualLe_stabZ {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    (cssCodeOfDualLe hsub).stabZ = Submodule.euclideanDual C := by
  rw [TauCeti.CSSCode.stabZ_def]
  exact (TauCeti.LinearCode.isGeneratorMatrix_def _ _).mp
    ((TauCeti.LinearCode.isParityCheckMatrix_iff_isGeneratorMatrix_euclideanDual).mp
      (Classical.choose_spec (exists_isParityCheckMatrix_fin C)).1)

/-- Logical qubit count of `cssCodeOfDualLe hsub`. -/
@[simp]
theorem cssCodeOfDualLe_logicalQubits {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    (cssCodeOfDualLe hsub).logicalQubits =
      Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) C' - N := by
  set Q := cssCodeOfDualLe hsub
  have hdimC : Module.finrank (ZMod 2) Q.codeX = N - Q.checkZ.rank := by
    rw [TauCeti.CSSCode.codeX_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [cssCodeOfDualLe_codeX hsub] at hdimC
  have hdimC' : Module.finrank (ZMod 2) Q.codeZ = N - Q.checkX.rank := by
    rw [TauCeti.CSSCode.codeZ_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [cssCodeOfDualLe_codeZ hsub] at hdimC'
  have hrkX : Q.checkX.rank ≤ N := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkX
  have hrkZ : Q.checkZ.rank ≤ N := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkZ
  rw [TauCeti.CSSCode.logicalQubits_def, Fintype.card_fin]
  omega

/-- Minimum distance lower bound for `cssCodeOfDualLe hsub` when `0 < logicalQubits`. -/
theorem le_minDist_cssCodeOfDualLe {N : ℕ} {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') (hK : 0 < (cssCodeOfDualLe hsub).logicalQubits) :
    min (Set.hammingMinDist (C : Set (Fin N → ZMod 2)))
        (Set.hammingMinDist (C' : Set (Fin N → ZMod 2))) ≤
      (cssCodeOfDualLe hsub).minDist := by
  set Q := cssCodeOfDualLe hsub
  refine Q.le_minDist ?_ ?_
  · refine (min_le_left _ _).trans (Q.le_distX hK fun x hx hxS ↦ ?_)
    rw [cssCodeOfDualLe_codeX hsub] at hx
    have hx0 : x ≠ 0 := fun h ↦ hxS (h ▸ Q.stabX.zero_mem)
    exact Set.hammingMinDist_le_hammingNorm C.zero_mem hx hx0
  · refine (min_le_right _ _).trans (Q.le_distZ hK fun z hz hzS ↦ ?_)
    rw [cssCodeOfDualLe_codeZ hsub] at hz
    have hz0 : z ≠ 0 := fun h ↦ hzS (h ▸ Q.stabZ.zero_mem)
    exact Set.hammingMinDist_le_hammingNorm C'.zero_mem hz hz0

/-- **Theorem 6.3 (`arXiv:1712.02081v2`, Section 6 — general CSS construction)**: if `C, C'` are
binary linear codes of length `N` satisfying `C^⊥ ≤ C'`, there exists a binary CSS code `Q` on
`N` physical qubits with `Q.codeX = C`, `Q.codeZ = C'`, `Q.stabX = C'^⊥`, `Q.stabZ = C^⊥`,
`Q.logicalQubits = dim C + dim C' - N`, and `min d(C) d(C') ≤ Q.minDist` whenever
`0 < Q.logicalQubits`. -/
theorem cssCode_of_euclideanDual_le {N : ℕ}
    {C C' : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C') :
    ∃ Q : TauCeti.CSSCode (ZMod 2) (Fin N)
        (Fin (N - Module.finrank (ZMod 2) C'))
        (Fin (N - Module.finrank (ZMod 2) C)),
      Q.codeX = C ∧ Q.codeZ = C' ∧
      Q.stabX = Submodule.euclideanDual C' ∧ Q.stabZ = Submodule.euclideanDual C ∧
      Q.logicalQubits = Module.finrank (ZMod 2) C + Module.finrank (ZMod 2) C' - N ∧
      (0 < Q.logicalQubits →
        min (Set.hammingMinDist (C : Set (Fin N → ZMod 2)))
            (Set.hammingMinDist (C' : Set (Fin N → ZMod 2))) ≤ Q.minDist) :=
  ⟨cssCodeOfDualLe hsub,
    cssCodeOfDualLe_codeX hsub, cssCodeOfDualLe_codeZ hsub,
    cssCodeOfDualLe_stabX hsub, cssCodeOfDualLe_stabZ hsub,
    cssCodeOfDualLe_logicalQubits hsub, le_minDist_cssCodeOfDualLe hsub⟩

/-- Explicit binary CSS code constructed from a single dual-containing binary linear code
`Submodule.euclideanDual C ≤ C` (`Theorem 6.3`, self-dual-containing specialization). -/
noncomputable def cssCodeOfSelfDualContaining {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C) :
    TauCeti.CSSCode (ZMod 2) (Fin N)
      (Fin (N - Module.finrank (ZMod 2) C))
      (Fin (N - Module.finrank (ZMod 2) C)) :=
  cssCodeOfDualLe hsub

/-- The X-code `Q.codeX` of `cssCodeOfSelfDualContaining hsub` is `C`. -/
@[simp]
theorem cssCodeOfSelfDualContaining_codeX {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C) :
    (cssCodeOfSelfDualContaining hsub).codeX = C :=
  cssCodeOfDualLe_codeX hsub

/-- The Z-code `Q.codeZ` of `cssCodeOfSelfDualContaining hsub` is `C`. -/
@[simp]
theorem cssCodeOfSelfDualContaining_codeZ {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C) :
    (cssCodeOfSelfDualContaining hsub).codeZ = C :=
  cssCodeOfDualLe_codeZ hsub

/-- The X-stabilizer code `Q.stabX` of `cssCodeOfSelfDualContaining hsub` is `C^⊥`. -/
@[simp]
theorem cssCodeOfSelfDualContaining_stabX {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C) :
    (cssCodeOfSelfDualContaining hsub).stabX = Submodule.euclideanDual C :=
  cssCodeOfDualLe_stabX hsub

/-- The Z-stabilizer code `Q.stabZ` of `cssCodeOfSelfDualContaining hsub` is `C^⊥`. -/
@[simp]
theorem cssCodeOfSelfDualContaining_stabZ {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C) :
    (cssCodeOfSelfDualContaining hsub).stabZ = Submodule.euclideanDual C :=
  cssCodeOfDualLe_stabZ hsub

/-- Logical qubit count of `cssCodeOfSelfDualContaining hsub` is `2 * dim C - N`. -/
@[simp]
theorem cssCodeOfSelfDualContaining_logicalQubits {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C) :
    (cssCodeOfSelfDualContaining hsub).logicalQubits = 2 * Module.finrank (ZMod 2) C - N := by
  dsimp only [cssCodeOfSelfDualContaining]
  rw [cssCodeOfDualLe_logicalQubits hsub, two_mul]

/-- Minimum distance lower bound for `cssCodeOfSelfDualContaining hsub` when
`0 < logicalQubits`. -/
theorem le_minDist_cssCodeOfSelfDualContaining {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)} (hsub : Submodule.euclideanDual C ≤ C)
    (hK : 0 < (cssCodeOfSelfDualContaining hsub).logicalQubits) :
    Set.hammingMinDist (C : Set (Fin N → ZMod 2)) ≤
      (cssCodeOfSelfDualContaining hsub).minDist := by
  dsimp only [cssCodeOfSelfDualContaining] at hK ⊢
  simpa only [min_self] using le_minDist_cssCodeOfDualLe hsub hK

/-- **Theorem 6.3 (`arXiv:1712.02081v2`, Section 6 — dual-containing specialization)**: if a
binary linear code `C` of length `N` satisfies `C^⊥ ≤ C`, there exists a binary CSS code `Q`
with `Q.codeX = Q.codeZ = C`, `Q.stabX = Q.stabZ = C^⊥`, `Q.logicalQubits = 2 * dim C - N`,
and `d(C) ≤ Q.minDist` whenever `0 < Q.logicalQubits`. -/
theorem cssCode_of_euclideanDual_le_self {N : ℕ}
    {C : TauCeti.LinearCode (ZMod 2) (Fin N)}
    (hsub : Submodule.euclideanDual C ≤ C) :
    ∃ Q : TauCeti.CSSCode (ZMod 2) (Fin N)
        (Fin (N - Module.finrank (ZMod 2) C))
        (Fin (N - Module.finrank (ZMod 2) C)),
      Q.codeX = C ∧ Q.codeZ = C ∧
      Q.stabX = Submodule.euclideanDual C ∧ Q.stabZ = Submodule.euclideanDual C ∧
      Q.logicalQubits = 2 * Module.finrank (ZMod 2) C - N ∧
      (0 < Q.logicalQubits →
        Set.hammingMinDist (C : Set (Fin N → ZMod 2)) ≤ Q.minDist) :=
  ⟨cssCodeOfSelfDualContaining hsub,
    cssCodeOfSelfDualContaining_codeX hsub, cssCodeOfSelfDualContaining_codeZ hsub,
    cssCodeOfSelfDualContaining_stabX hsub, cssCodeOfSelfDualContaining_stabZ hsub,
    cssCodeOfSelfDualContaining_logicalQubits hsub,
    le_minDist_cssCodeOfSelfDualContaining hsub⟩

end Theorem63

/-! ### 2. Gray Images of Dual-Containing `(1+u)`-Constacyclic Codes (`Theorem 6.4`) -/

section Theorem64

private lemma dotProduct_equivFun_eq_trace_mul {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {m : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    (x y : F) :
    (∑ j : Fin m, B.equivFun x j * B.equivFun y j) = Algebra.trace (ZMod 2) F (x * y) := by
  symm
  conv_lhs => rw [← B.sum_equivFun x, ← B.sum_equivFun y, Finset.sum_mul]
  simp_rw [Finset.mul_sum, smul_mul_smul_comm, map_sum, map_smul, smul_eq_mul]
  rw [isTraceOrthogonalBasis_iff] at hB
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  simp [hB j₁]

/-- Under a trace-orthogonal basis `B` of `F` over `ZMod 2`, Euclidean orthogonality of codewords
in `Fin n → DualNumber F` implies Euclidean orthogonality of their binary Gray images
(`Theorem 6.4`). -/
theorem dotProduct_grayMap_eq_zero_of_dotProduct_eq_zero {F : Type*} [Field F]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F)
    (hB : IsTraceOrthogonalBasis F m B) {c₁ c₂ : Fin n → DualNumber F}
    (hdot : c₁ ⬝ᵥ c₂ = 0) :
    grayMap B n c₁ ⬝ᵥ grayMap B n c₂ = 0 := by
  have hz2 : ∀ r₁ q₁ r₂ q₂ : ZMod 2,
      q₁ * q₂ + (r₁ + q₁) * (r₂ + q₂) = r₁ * r₂ + (r₁ * q₂ + q₁ * r₂) := by decide
  have hfst : (c₁ ⬝ᵥ c₂).fst = 0 := by rw [hdot, TrivSqZeroExt.fst_zero]
  have hsnd : (c₁ ⬝ᵥ c₂).snd = 0 := by rw [hdot, TrivSqZeroExt.snd_zero]
  have hfst_sum : ∑ i : Fin n, (c₁ i).fst * (c₂ i).fst = 0 := by
    simpa only [dotProduct, TrivSqZeroExt.fst_sum, TrivSqZeroExt.fst_mul] using hfst
  have hsnd_sum : ∑ i : Fin n, ((c₁ i).fst * (c₂ i).snd + (c₁ i).snd * (c₂ i).fst) = 0 := by
    simpa only [dotProduct, TrivSqZeroExt.snd_sum, TrivSqZeroExt.snd_mul, smul_eq_mul,
      MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op] using hsnd
  rw [dotProduct, ← Equiv.sum_comp (blockIndexEquiv m n), Fintype.sum_prod_type,
    Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ), ← Finset.sum_add_distrib]
  simp_rw [grayMap_apply_fst_block, grayMap_apply_snd_block, ← Finset.sum_add_distrib, map_add,
    Pi.add_apply]
  have hrew :
      (∑ i : Fin n, ∑ j : Fin m,
        (B.equivFun (c₁ i).snd j * B.equivFun (c₂ i).snd j +
          (B.equivFun (c₁ i).fst j + B.equivFun (c₁ i).snd j) *
            (B.equivFun (c₂ i).fst j + B.equivFun (c₂ i).snd j))) =
      (∑ i : Fin n, ∑ j : Fin m, B.equivFun (c₁ i).fst j * B.equivFun (c₂ i).fst j) +
      (∑ i : Fin n, ∑ j : Fin m,
        (B.equivFun (c₁ i).fst j * B.equivFun (c₂ i).snd j +
          B.equivFun (c₁ i).snd j * B.equivFun (c₂ i).fst j)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    exact hz2 _ _ _ _
  rw [hrew]
  have h1 : (∑ i : Fin n, ∑ j : Fin m, B.equivFun (c₁ i).fst j * B.equivFun (c₂ i).fst j) = 0 := by
    simp_rw [dotProduct_equivFun_eq_trace_mul B hB, ← map_sum, hfst_sum, map_zero]
  have h2 : (∑ i : Fin n, ∑ j : Fin m,
      (B.equivFun (c₁ i).fst j * B.equivFun (c₂ i).snd j +
        B.equivFun (c₁ i).snd j * B.equivFun (c₂ i).fst j)) = 0 := by
    simp_rw [Finset.sum_add_distrib, dotProduct_equivFun_eq_trace_mul B hB, ← map_sum]
    rw [← map_add, ← Finset.sum_add_distrib, hsnd_sum, map_zero]
  rw [h1, h2, zero_add]

/-- The Gray map sends the Euclidean dual of `C` inside the Euclidean dual of `grayImage B C`. -/
theorem grayImage_euclideanDual_le {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    grayImage B (Submodule.euclideanDual C) ≤ Submodule.euclideanDual (grayImage B C) := by
  intro v hv
  rw [mem_grayImage_iff, Submodule.mem_euclideanDual] at hv
  rw [Submodule.mem_euclideanDual]
  intro w hw
  rw [mem_grayImage_iff] at hw
  have hdot := dotProduct_grayMap_eq_zero_of_dotProduct_eq_zero B hB
    (hv ((grayMap B n).symm w) hw)
  simpa only [LinearEquiv.apply_symm_apply] using hdot

/-- Monotonicity of `grayImage B`. -/
theorem grayImage_mono {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F)
    {C₁ C₂ : TauCeti.LinearCode (DualNumber F) (Fin n)} (h : C₁ ≤ C₂) :
    grayImage B C₁ ≤ grayImage B C₂ := by
  intro v hv
  rw [mem_grayImage_iff] at hv ⊢
  exact h hv

/-- Under a trace-orthogonal basis `B`, the Gray image commutes with Euclidean duality:
`grayImage B (Submodule.euclideanDual C) = Submodule.euclideanDual (grayImage B C)`
(`Theorem 6.4`). -/
theorem grayImage_euclideanDual_eq {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n)) :
    grayImage B (Submodule.euclideanDual C) = Submodule.euclideanDual (grayImage B C) := by
  classical
  let _ : Fintype F := Fintype.ofEquiv (Fin m → ZMod 2) B.equivFun.symm.toEquiv
  have hm : Fintype.card F = 2 ^ m := by
    rw [Fintype.card_congr B.equivFun.toEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  have hle := grayImage_euclideanDual_le B hB C
  have hprod_dual := natCard_mul_natCard_euclideanDual_dualNumber hm C
  have hprod_bin := Submodule.natCard_mul_natCard_euclideanDual (grayImage B C)
  rw [Nat.card_zmod, Fintype.card_fin, natCard_grayImage B C] at hprod_bin
  have hcard_eq :
      Nat.card (grayImage B (Submodule.euclideanDual C)) =
        Nat.card (Submodule.euclideanDual (grayImage B C)) := by
    have hmul :
        Nat.card C * Nat.card (grayImage B (Submodule.euclideanDual C)) =
          Nat.card C * Nat.card (Submodule.euclideanDual (grayImage B C)) := by
      rw [natCard_grayImage B (Submodule.euclideanDual C), hprod_dual, hprod_bin]
    have hpos : 0 < Nat.card C := by
      have _ : Nonempty C := ⟨⟨0, C.zero_mem⟩⟩
      have _ : Finite (DualNumber F) :=
        Finite.of_equiv (F × F) ⟨fun p ↦ ⟨p.1, p.2⟩, fun q ↦ (q.fst, q.snd),
          fun _ ↦ rfl, fun _ ↦ rfl⟩
      exact Nat.card_pos
    exact Nat.eq_of_mul_eq_mul_left hpos hmul
  have _ := Fintype.ofFinite (grayImage B (Submodule.euclideanDual C))
  have _ := Fintype.ofFinite (Submodule.euclideanDual (grayImage B C))
  let ι : grayImage B (Submodule.euclideanDual C) → Submodule.euclideanDual (grayImage B C) :=
    fun x ↦ ⟨x.1, hle x.2⟩
  have hbij : Function.Bijective ι :=
    (Fintype.bijective_iff_injective_and_card ι).mpr
      ⟨fun a b h ↦ Subtype.ext
          (congrArg (fun z : Submodule.euclideanDual (grayImage B C) ↦
            (z : Fin (2 * m * n) → ZMod 2)) h),
        by simpa only [Nat.card_eq_fintype_card] using hcard_eq⟩
  refine le_antisymm hle fun x hx ↦ ?_
  obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
  have hy' : (y : Fin (2 * m * n) → ZMod 2) = x :=
    congrArg (fun z : Submodule.euclideanDual (grayImage B C) ↦
      (z : Fin (2 * m * n) → ZMod 2)) hy
  exact hy' ▸ y.2

/-- **Theorem 6.4 (`arXiv:1712.02081v2`, Section 6)**: if `C` is a dual-containing
`(1 + u)`-constacyclic linear code of length `n` over `DualNumber F`, then its Gray image
`grayImage B C` under a trace-orthogonal basis `B` is a dual-containing binary linear
quasi-cyclic code of length `2 * m * n` and index `m`, preserving cardinality and minimum
distance. -/
theorem dualContaining_quasiCyclic_grayImage {F : Type*} [Field F] [CharP F 2]
    [Algebra (ZMod 2) F] {m n : ℕ} (B : Module.Basis (Fin m) (ZMod 2) F)
    (hB : IsTraceOrthogonalBasis F m B) (C : TauCeti.LinearCode (DualNumber F) (Fin n))
    (hC : TauCeti.IsConstacyclicCode (onePlusUUnit F) C)
    (hdual : Submodule.euclideanDual C ≤ C) :
    Submodule.euclideanDual (grayImage B C) ≤ grayImage B C ∧
    TauCeti.IsQuasiCyclicCode m (grayImage B C) ∧
    Nat.card (grayImage B C) = Nat.card C ∧
    Set.hammingMinDist (grayImage B C : Set (Fin (2 * m * n) → ZMod 2)) =
      leeMinDist B (C : Set (Fin n → DualNumber F)) :=
  ⟨by rw [← grayImage_euclideanDual_eq B hB C]; exact grayImage_mono B hdual,
    (isConstacyclicCode_iff_isQuasiCyclicCode_grayImage B C).mp hC,
    natCard_grayImage B C,
    hammingMinDist_grayImage B C⟩

end Theorem64

/-! ### 3. Quantum CSS Codes from `f ∣ g*` (`Theorem 6.5`) -/

section Theorem65

/-- Binary dimension of the Gray image of `C = ⟨f h, u f g⟩`:
`Module.finrank (ZMod 2) (grayImage B C) = 2 * m * g.natDegree + m * h.natDegree`. -/
theorem finrank_grayImage_constacyclicPolyCode
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F)) :
    Module.finrank (ZMod 2)
        (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) =
      2 * m * g.natDegree + m * h.natDegree := by
  have _ : NeZero n := ⟨hn.pos.ne'⟩
  obtain ⟨hf0, hg0, hh0⟩ := isUnit_coeff_zero_factors hfgh
  obtain ⟨hcard_C, _⟩ := constacyclicPolyCode_natCard_and_dual hm hn hmf hmg hmh hcop_fg hcop_fh
    hcop_gh hfgh hf0 hg0 hh0
  have hcard_img :
      Nat.card
          (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) =
        2 ^ (m * (2 * g.natDegree + h.natDegree)) := by
    rw [natCard_grayImage, hcard_C]
  have hcard_finrank :
      Nat.card
          (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) =
        2 ^ Module.finrank (ZMod 2)
          (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) := by
    have _ := Fintype.ofFinite
      (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)))
    rw [Nat.card_eq_fintype_card, Module.card_eq_pow_finrank (K := ZMod 2), ZMod.card]
  have hpow :
      2 ^ Module.finrank (ZMod 2)
          (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) =
        2 ^ (m * (2 * g.natDegree + h.natDegree)) :=
    hcard_finrank.symm.trans hcard_img
  have hfin := Nat.pow_right_injective (by decide : 1 < 2) hpow
  rw [hfin]
  ring

/-- Explicit binary CSS code constructed via `Theorem 6.2`, `Theorem 6.3`, and `Theorem 6.4` from
a monic pairwise coprime triple `f * g * h = X ^ n - C (onePlusU F)` satisfying `f ∣ g*`
(`Theorem 6.5`). -/
noncomputable def cssCodeOfConstacyclic
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    TauCeti.CSSCode (ZMod 2) (Fin (2 * m * n))
      (Fin (2 * m * n - (2 * m * g.natDegree + m * h.natDegree)))
      (Fin (2 * m * n - (2 * m * g.natDegree + m * h.natDegree))) :=
  let C := constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)
  have hdual_C : Submodule.euclideanDual C ≤ C :=
    (euclideanDual_le_iff_dvd_reciprocal hm hn hmf hmg hmh hcop_fg hcop_fh hcop_gh
      hfgh hg0).mpr hdvd
  have hdual_gray : Submodule.euclideanDual (grayImage B C) ≤ grayImage B C := by
    rw [← grayImage_euclideanDual_eq B hB C]
    exact grayImage_mono B hdual_C
  let Q₀ := cssCodeOfSelfDualContaining hdual_gray
  have hfin : Module.finrank (ZMod 2) (grayImage B C) = 2 * m * g.natDegree + m * h.natDegree :=
    finrank_grayImage_constacyclicPolyCode hm hn B hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh
  let e : Fin (2 * m * n - (2 * m * g.natDegree + m * h.natDegree)) ≃
      Fin (2 * m * n - Module.finrank (ZMod 2) (grayImage B C)) :=
    finCongr (by rw [hfin])
  { checkX := Q₀.checkX.submatrix e id
    checkZ := Q₀.checkZ.submatrix e id
    comm := by
      have hcomm0 : Q₀.checkX * Q₀.checkZ.transpose = 0 := Q₀.comm
      ext r₁ r₂
      have h := congrFun (congrFun hcomm0 (e r₁)) (e r₂)
      simpa only [Matrix.mul_apply, Matrix.submatrix_apply, Matrix.transpose_apply, id_eq,
        Matrix.zero_apply] using h }

/-- The X-code of `cssCodeOfConstacyclic` is `grayImage B C`. -/
@[simp]
theorem cssCodeOfConstacyclic_codeX
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd).codeX =
      grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) := by
  dsimp only [cssCodeOfConstacyclic]
  rw [TauCeti.CSSCode.codeX_def, reindex_checkedBy, ← TauCeti.CSSCode.codeX_def,
    cssCodeOfSelfDualContaining_codeX]

/-- The Z-code of `cssCodeOfConstacyclic` is `grayImage B C`. -/
@[simp]
theorem cssCodeOfConstacyclic_codeZ
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd).codeZ =
      grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)) := by
  dsimp only [cssCodeOfConstacyclic]
  rw [TauCeti.CSSCode.codeZ_def, reindex_checkedBy, ← TauCeti.CSSCode.codeZ_def,
    cssCodeOfSelfDualContaining_codeZ]

/-- The X-stabilizer of `cssCodeOfConstacyclic` is `Submodule.euclideanDual (grayImage B C)`. -/
@[simp]
theorem cssCodeOfConstacyclic_stabX
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd).stabX =
      Submodule.euclideanDual
        (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) := by
  dsimp only [cssCodeOfConstacyclic]
  rw [TauCeti.CSSCode.stabX_def, reindex_generatedBy, ← TauCeti.CSSCode.stabX_def,
    cssCodeOfSelfDualContaining_stabX]

/-- The Z-stabilizer of `cssCodeOfConstacyclic` is `Submodule.euclideanDual (grayImage B C)`. -/
@[simp]
theorem cssCodeOfConstacyclic_stabZ
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd).stabZ =
      Submodule.euclideanDual
        (grayImage B (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g))) := by
  dsimp only [cssCodeOfConstacyclic]
  rw [TauCeti.CSSCode.stabZ_def, reindex_generatedBy, ← TauCeti.CSSCode.stabZ_def,
    cssCodeOfSelfDualContaining_stabZ]

/-- The logical qubit count of `cssCodeOfConstacyclic` is
`4 * m * g.natDegree + 2 * m * h.natDegree - 2 * m * n`. -/
@[simp]
theorem cssCodeOfConstacyclic_logicalQubits
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh
        hfgh hg0 hdvd).logicalQubits =
      4 * m * g.natDegree + 2 * m * h.natDegree - 2 * m * n := by
  set Q := cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd
  set C := constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)
  have hfin : Module.finrank (ZMod 2) (grayImage B C) = 2 * m * g.natDegree + m * h.natDegree :=
    finrank_grayImage_constacyclicPolyCode hm hn B hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh
  have hdimX : Module.finrank (ZMod 2) Q.codeX = 2 * m * n - Q.checkZ.rank := by
    rw [TauCeti.CSSCode.codeX_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [cssCodeOfConstacyclic_codeX, hfin] at hdimX
  have hdimZ : Module.finrank (ZMod 2) Q.codeZ = 2 * m * n - Q.checkX.rank := by
    rw [TauCeti.CSSCode.codeZ_def, Matrix.finrank_checkedBy, Fintype.card_fin]
  rw [cssCodeOfConstacyclic_codeZ, hfin] at hdimZ
  have hrkX : Q.checkX.rank ≤ 2 * m * n := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkX
  have hrkZ : Q.checkZ.rank ≤ 2 * m * n := by
    simpa only [Fintype.card_fin] using Matrix.rank_le_card_width Q.checkZ
  have hdouble : 4 * m * g.natDegree + 2 * m * h.natDegree =
      2 * (2 * m * g.natDegree + m * h.natDegree) := by ring
  rw [TauCeti.CSSCode.logicalQubits_def, Fintype.card_fin, hdouble]
  omega

/-- Minimum distance lower bound `leeMinDist B C ≤ Q.minDist` for `cssCodeOfConstacyclic` when
`0 < Q.logicalQubits`. -/
theorem leeMinDist_le_minDist_cssCodeOfConstacyclic
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0)
    (hK : 0 < (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh
      hfgh hg0 hdvd).logicalQubits) :
    leeMinDist B
        (constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g) :
          Set (Fin n → DualNumber F)) ≤
      (cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh
        hfgh hg0 hdvd).minDist := by
  set Q := cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd
  set C := constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)
  rw [← hammingMinDist_grayImage B C]
  refine Q.le_minDist ?_ ?_
  · refine Q.le_distX hK fun x hx hxS ↦ ?_
    rw [cssCodeOfConstacyclic_codeX] at hx
    have hx0 : x ≠ 0 := fun h0 ↦ hxS (h0 ▸ Q.stabX.zero_mem)
    exact Set.hammingMinDist_le_hammingNorm (grayImage B C).zero_mem hx hx0
  · refine Q.le_distZ hK fun z hz hzS ↦ ?_
    rw [cssCodeOfConstacyclic_codeZ] at hz
    have hz0 : z ≠ 0 := fun h0 ↦ hzS (h0 ▸ Q.stabZ.zero_mem)
    exact Set.hammingMinDist_le_hammingNorm (grayImage B C).zero_mem hz hz0

/-- **Theorem 6.5 (`arXiv:1712.02081v2`, Section 6)**: for an odd-length `(1+u)`-constacyclic
code `C = ⟨f h, u f g⟩` with `f * g * h = X ^ n - (1 + u)` and `f ∣ g*`, we have `C^⊥ ≤ C` and
there exists a binary quantum CSS code `Q` on `2 * m * n` physical qubits with `Q.codeX = Q.codeZ =
grayImage B C`, `Q.stabX = Q.stabZ = (grayImage B C)^⊥`, `Q.logicalQubits = 4 * m * g.natDegree +
2 * m * h.natDegree - 2 * m * n`, and `leeMinDist B C ≤ Q.minDist` when `0 < Q.logicalQubits`. -/
theorem cssCode_of_constacyclic_dvd_reciprocal
    {F : Type*} [Field F] [Fintype F] [CharP F 2] [Algebra (ZMod 2) F] {m n : ℕ}
    (hm : Fintype.card F = 2 ^ m) (hn : Odd n)
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    {f g h : (DualNumber F)[X]} (hmf : f.Monic) (hmg : g.Monic) (hmh : h.Monic)
    (hcop_fg : IsCoprime f g) (hcop_fh : IsCoprime f h) (hcop_gh : IsCoprime g h)
    (hfgh : f * g * h = X ^ n - Polynomial.C (onePlusU F))
    (hg0 : IsUnit (g.coeff 0)) (hdvd : f ∣ reciprocalPoly g hg0) :
    let C := constacyclicPolyCode n (f * h) (Polynomial.C DualNumber.eps * f * g)
    Submodule.euclideanDual C ≤ C ∧
    ∃ Q : TauCeti.CSSCode (ZMod 2) (Fin (2 * m * n))
        (Fin (2 * m * n - (2 * m * g.natDegree + m * h.natDegree)))
        (Fin (2 * m * n - (2 * m * g.natDegree + m * h.natDegree))),
      Q.codeX = grayImage B C ∧ Q.codeZ = grayImage B C ∧
      Q.stabX = Submodule.euclideanDual (grayImage B C) ∧
      Q.stabZ = Submodule.euclideanDual (grayImage B C) ∧
      Q.logicalQubits = 4 * m * g.natDegree + 2 * m * h.natDegree - 2 * m * n ∧
      (0 < Q.logicalQubits →
        leeMinDist B (C : Set (Fin n → DualNumber F)) ≤ Q.minDist) := by
  refine ⟨(euclideanDual_le_iff_dvd_reciprocal hm hn hmf hmg hmh hcop_fg hcop_fh hcop_gh
      hfgh hg0).mpr hdvd,
    cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd,
    cssCodeOfConstacyclic_codeX hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd,
    cssCodeOfConstacyclic_codeZ hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd,
    cssCodeOfConstacyclic_stabX hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd,
    cssCodeOfConstacyclic_stabZ hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh hfgh hg0 hdvd,
    cssCodeOfConstacyclic_logicalQubits hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh
      hfgh hg0 hdvd,
    leeMinDist_le_minDist_cssCodeOfConstacyclic hm hn B hB hmf hmg hmh hcop_fg hcop_fh hcop_gh
      hfgh hg0 hdvd⟩

/-- Exact quantum minimum distance `Q.minDist = d` for a CSS code built from `grayImage B C`
when `d ≤ leeMinDist B C` and there exists a nontrivial codeword `c ∈ C \ C^⊥` of Lee weight
`d`. -/
theorem cssCode_minDist_eq_of_witness
    {F : Type*} [Field F] [Algebra (ZMod 2) F] {m n : ℕ}
    (B : Module.Basis (Fin m) (ZMod 2) F) (hB : IsTraceOrthogonalBasis F m B)
    (C : TauCeti.LinearCode (DualNumber F) (Fin n))
    {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]
    (Q : TauCeti.CSSCode (ZMod 2) (Fin (2 * m * n)) ρX ρZ)
    (hcodeX : Q.codeX = grayImage B C) (hcodeZ : Q.codeZ = grayImage B C)
    (hstabX : Q.stabX = Submodule.euclideanDual (grayImage B C))
    (_hstabZ : Q.stabZ = Submodule.euclideanDual (grayImage B C))
    (hK : 0 < Q.logicalQubits) {d : ℕ}
    (hlee : d ≤ leeMinDist B (C : Set (Fin n → DualNumber F)))
    (hwit : ∃ c ∈ C, c ∉ Submodule.euclideanDual C ∧ leeWeight B c = d) :
    Q.minDist = d := by
  apply le_antisymm
  · obtain ⟨c, hc, hc_not_dual, hwt⟩ := hwit
    have hx : grayMap B n c ∈ Q.codeX := by
      rw [hcodeX, mem_grayImage_iff, LinearEquiv.symm_apply_apply]
      exact hc
    have hxS : grayMap B n c ∉ Q.stabX := by
      rw [hstabX, ← grayImage_euclideanDual_eq B hB C, mem_grayImage_iff,
        LinearEquiv.symm_apply_apply]
      exact hc_not_dual
    exact (Q.minDist_le_of_distX (Q.distX_le hx hxS)).trans_eq
      ((hammingNorm_grayMap B c).trans hwt)
  · rw [← hammingMinDist_grayImage B C] at hlee
    refine hlee.trans (Q.le_minDist ?_ ?_)
    · refine Q.le_distX hK fun x hx hxS ↦ ?_
      rw [hcodeX] at hx
      have hx0 : x ≠ 0 := fun h0 ↦ hxS (h0 ▸ Q.stabX.zero_mem)
      exact Set.hammingMinDist_le_hammingNorm (grayImage B C).zero_mem hx hx0
    · refine Q.le_distZ hK fun z hz hzS ↦ ?_
      rw [hcodeZ] at hz
      have hz0 : z ≠ 0 := fun h0 ↦ hzS (h0 ▸ Q.stabZ.zero_mem)
      exact Set.hammingMinDist_le_hammingNorm (grayImage B C).zero_mem hz hz0

end Theorem65

end Papers.arxiv_1712_02081
