module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bahman Ahmadi, M.H. Shirdareh Haghighi,
   Ahmad Mokhtar, "Perfect quantum state transfer on the Johnson scheme", arXiv:1710.09096v2,
   https://arxiv.org/abs/1710.09096v2, DOI: https://doi.org/10.1016/j.laa.2019.09.021. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.AssociationScheme.JohnsonScheme
public import PaperLib.Combinatorics.SpectralGraph.SchemeStateTransfer

/-!
# Background on Perfect State Transfer in Association Schemes and the Johnson Scheme

Formalization of Sections 1 and 2 of Bahman Ahmadi, M. H. Shirdareh Haghighi, and Ahmad Mokhtar,
*Perfect quantum state transfer on the Johnson scheme* (`arXiv:1710.09096v2`, `main.tex`,
lines 120--238).

This module establishes the spectral, algebraic, and graph-theoretic preliminaries used to classify
perfect state transfer (PST) on classes and unions of classes of the Johnson association scheme:

1. **Symmetry and vertex periodicity of PST**: PST from $u$ to $v$ implies PST from $v$ to $u$ and
   periodicity at both $u$ and $v$.
2. **Dual eigenvalues and eigenmatrix reciprocity**: expansion of primitive idempotents in the
   adjacency basis and the symmetric reciprocity identity $q_j(i) / m_j = p_i(j) / v_i$.
3. **Permutation-matrix obstructions**: fixed-point-free involution permutation matrices arising
   from PST in symmetric association schemes and on vertex-transitive graphs.
4. **Eigenvalue integrality, idempotent sign partition, and $2$-adic valuation**: integrality of
   eigenvalues under PST in a symmetric association scheme, the partition
   $(\mathcal{I}_T^+, \mathcal{I}_T^-)$ of primitive idempotent indices, the eigenvalue-difference
   greatest common divisor $\alpha_X = \gcd_j (\lambda_0 - \lambda_j)$, and the Coutinho--Godsil--
   Guo--Vanhove $2$-adic valuation conditions.
5. **Complete graph $K_2$ PST and Godsil's integer-spectrum periodicity theorem**.
6. **Generalized Johnson graphs $J(V, k, i)$**: vertex count and valency, connectedness for
   $2k - |V| < i < k$ (and for $J(2k, k, i)$ when $0 < i < k$), closed-form Eberlein eigenvalues,
   and unconditional graph periodicity for all finite $V$ and all $k, i \in \mathbb{N}$.

## Main declarations

* **Idempotent sign partition sets** (in `Papers.arxiv_1710_09096`):
  `schemeIdempotentPosSet`, `schemeIdempotentPosSet_def`, `mem_schemeIdempotentPosSet_iff`,
  `schemeIdempotentNegSet`, `schemeIdempotentNegSet_def`, `mem_schemeIdempotentNegSet_iff`.
* **Eigenvalue-difference greatest common divisors**:
  `eigenvalueDiffGcd`, `eigenvalueDiffGcd_def`, `eigenvalueDiffGcd_nonneg`,
  `eigenvalueDiffGcd_dvd_sub`, `eigenvalueDiffGcd_dvd_sub_sub`,
  `eigenvalueDiffGcd_eq_finset_image_gcd`, `middleJohnsonEigenvalueDiffGcd`,
  `middleJohnsonEigenvalueDiffGcd_def`, `middleJohnsonEigenvalueDiffGcd_nonneg`,
  `middleJohnsonEigenvalueDiffGcd_dvd_sub`, `middleJohnsonEigenvalueDiffGcd_dvd_sub_sub`.
* **Section 1 & Section 2 background theorems**:
  `hasPerfectStateTransfer_symm_and_periodic`,
  `idempotent_eq_inv_card_smul_sum_secondEigenmatrix`,
  `dualEigenvalue_div_multiplicity_eq_eigenvalue_div_valency`,
  `exists_scheme_class_permMatrix_of_pstAt`,
  `toSimpleGraph_exists_scheme_class_permMatrix_of_pstAt`,
  `exists_permMatrix_of_vertexTransitive_pstAt`,
  `spectrum_subset_int_of_scheme_pst`,
  `existsUnique_int_eigenvalue_of_scheme_pst`,
  `ord_two_partition_of_scheme_pstAt`,
  `exists_ord_two_partition_of_scheme_pstAt`,
  `hasPerfectStateTransferAt_completeGraph_two`,
  `isPeriodicGraph_of_eigenvalues_int`,
  `connected_generalizedJohnsonGraph_of_bounds`,
  `connected_middleGeneralizedJohnsonGraph`,
  `card_and_isRegularOfDegree_generalizedJohnsonGraph`,
  `generalizedJohnsonEigenvalue_eq_sum`,
  `firstEigenmatrix_johnsonScheme_eq_generalizedJohnsonEigenvalue`,
  `mem_spectrumMultiset_generalizedJohnsonGraph_iff_eberlein`,
  `isPeriodicGraph_generalizedJohnsonGraph`.

## Source correspondence

`main.tex` (`arXiv:1710.09096v2`, Sections 1--2, lines 120--238):
* Section 1 (line 122): `hasPerfectStateTransfer_symm_and_periodic`.
* Eq. (1) (line 149): `idempotent_eq_inv_card_smul_sum_secondEigenmatrix`.
* Proposition 2.1 (line 152): `dualEigenvalue_div_multiplicity_eq_eigenvalue_div_valency`.
* Theorem 2.2 (line 158): `exists_scheme_class_permMatrix_of_pstAt`,
  `toSimpleGraph_exists_scheme_class_permMatrix_of_pstAt`.
* Theorem 2.3 (line 164): `exists_permMatrix_of_vertexTransitive_pstAt`.
* Idempotent sign partition $(\mathcal{I}_T^+, \mathcal{I}_T^-)$ (line 169) and eigenvalue
  integrality (line 173): `schemeIdempotentPosSet`, `schemeIdempotentNegSet`,
  `spectrum_subset_int_of_scheme_pst`, `existsUnique_int_eigenvalue_of_scheme_pst`.
* Eq. (2) (line 175): `eigenvalueDiffGcd`, `eigenvalueDiffGcd_eq_finset_image_gcd`,
  `middleJohnsonEigenvalueDiffGcd`.
* Theorem 2.4 (line 179): `exists_ord_two_partition_of_scheme_pstAt`,
  `ord_two_partition_of_scheme_pstAt`.
* Corollary 2.5 (line 186): `hasPerfectStateTransferAt_completeGraph_two`.
* Theorem 2.6 (line 191): `isPeriodicGraph_of_eigenvalues_int`.
* Lemma 2.7 (line 208), middle-slice remark (line 226), and valency (line 229):
  `connected_generalizedJohnsonGraph_of_bounds`, `connected_middleGeneralizedJohnsonGraph`,
  `card_and_isRegularOfDegree_generalizedJohnsonGraph`.
* Eq. (3) (lines 231--234): `generalizedJohnsonEigenvalue_eq_sum`,
  `firstEigenmatrix_johnsonScheme_eq_generalizedJohnsonEigenvalue`,
  `mem_spectrumMultiset_generalizedJohnsonGraph_iff_eberlein`.
* Corollary 2.8 (line 235): `isPeriodicGraph_generalizedJohnsonGraph`.

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_1710_09096

/-! ### 1. Symmetry and Periodicity of Perfect State Transfer -/

section Introduction

/-- If a finite simple graph `G` admits perfect state transfer from `u` to `v`, then `G` also
admits perfect state transfer from `v` to `u` and is periodic at both `u` and `v`. -/
theorem hasPerfectStateTransfer_symm_and_periodic {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {u v : V}
    (h : G.HasPerfectStateTransfer u v) :
    G.HasPerfectStateTransfer v u ∧
      (∃ τ : ℝ, G.IsPeriodicAt u τ) ∧ (∃ τ : ℝ, G.IsPeriodicAt v τ) := by
  obtain ⟨τ, hτ⟩ := (G.hasPerfectStateTransfer_def u v).mp h
  exact ⟨h.symm, ⟨2 * τ, hτ.isPeriodicAt_two_mul⟩, ⟨2 * τ, hτ.symm.isPeriodicAt_two_mul⟩⟩

end Introduction

/-! ### 2. Dual Eigenvalues and Permutation-Matrix Obstructions -/

section DualEigenvaluesAndPermMatrices

/-- Expansion of the `i`-th primitive idempotent `E i` of an association scheme `(A_j)_{j ∈ I}` as
`|V|⁻¹ • ∑ j, Q_{j, i} • A_j` in terms of the second eigenmatrix. -/
theorem idempotent_eq_inv_card_smul_sum_secondEigenmatrix
    {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix V V ℂ} {hA : IsAssociationScheme i₀ A}
    {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hA.IsPrimitiveIdempotentBasis j₀ E) (i : J) :
    E i = ((Fintype.card V : ℂ)⁻¹) •
      ∑ j : I, AssociationScheme.secondEigenmatrix A E j i • A j :=
  hE.idempotent_eq_sum_secondEigenmatrix i

/-- In a symmetric association scheme `(A_i)_{i ∈ I}` with primitive idempotent basis
`(E_j)_{j ∈ J}`, every multiplicity `m_j` and valency `v_i` is nonzero and the dual eigenvalue
ratio `Q_{i, j} / m_j` equals the eigenvalue ratio `P_{j, i} / v_i`. -/
theorem dualEigenvalue_div_multiplicity_eq_eigenvalue_div_valency
    {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E) (i : I) (j : J) :
    AssociationScheme.multiplicity (E j) ≠ 0 ∧
      AssociationScheme.valency A i ≠ 0 ∧
      AssociationScheme.secondEigenmatrix A E i j /
          (AssociationScheme.multiplicity (E j) : ℂ) =
        AssociationScheme.firstEigenmatrix A E j i /
          (AssociationScheme.valency A i : ℂ) := by
  have hm_ne : AssociationScheme.multiplicity (E j) ≠ 0 := (hE.multiplicity_pos j).ne'
  have hv_ne : AssociationScheme.valency A i ≠ 0 :=
    (hsym.isAssociationScheme.valency_pos i).ne'
  refine ⟨hm_ne, hv_ne, ?_⟩
  have hmC : (AssociationScheme.multiplicity (E j) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_ne
  have hvC : (AssociationScheme.valency A i : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hv_ne
  have hrec := hE.reciprocity i j
  have hstar : star (AssociationScheme.firstEigenmatrix A E j i) =
      AssociationScheme.firstEigenmatrix A E j i :=
    Complex.conj_eq_iff_im.mpr (hE.im_firstEigenmatrix_eq_zero_of_isSymm hsym j i)
  rw [hstar] at hrec
  rw [div_eq_div_iff hmC hvC]
  linear_combination -hrec

/-- If a simple graph `X` whose complex adjacency matrix belongs to the Bose--Mesner algebra of a
symmetric association scheme `(A_i)_{i ∈ I}` admits perfect state transfer from `u` to `v` at time
`τ`, then there exist a non-diagonal class `t : I` of valency `1`, a fixed-point-free involution
`σ : Equiv.Perm V` sending `u` to `v`, and a unit scalar `γ : ℂ` such that `A t = σ.permMatrix ℂ`
and `X.quantumWalk τ = γ • A t`. -/
theorem exists_scheme_class_permMatrix_of_pstAt
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} {τ : ℝ} (hpst : X.HasPerfectStateTransferAt u v τ) :
    ∃ (t : I) (σ : Equiv.Perm V) (γ : ℂ),
      t ≠ i₀ ∧ AssociationScheme.valency A t = 1 ∧
      orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧ σ u = v ∧
      ‖γ‖ = 1 ∧ A t = σ.permMatrix ℂ ∧ X.quantumWalk τ = γ • A t :=
  (hsym.exists_permMatrix_of_hasPerfectStateTransferAt hX hpst).2

/-- Single-class specialization: if the relation graph of a non-diagonal class `i₁ ≠ i₀` in a
symmetric association scheme `(A_i)_{i ∈ I}` admits perfect state transfer from `u` to `v` at time
`τ`, then its quantum walk at `τ` is a unit scalar multiple `γ • A t` of a valency-`1` class
`A t = σ.permMatrix ℂ` given by a fixed-point-free involution `σ : Equiv.Perm V` with `σ u = v`. -/
theorem toSimpleGraph_exists_scheme_class_permMatrix_of_pstAt
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {i₁ : I} (hi₁ : i₁ ≠ i₀)
    [DecidableRel (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).Adj]
    {u v : V} {τ : ℝ}
    (hpst : (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).HasPerfectStateTransferAt
      u v τ) :
    ∃ (t : I) (σ : Equiv.Perm V) (γ : ℂ),
      t ≠ i₀ ∧ AssociationScheme.valency A t = 1 ∧
      orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧ σ u = v ∧
      ‖γ‖ = 1 ∧ A t = σ.permMatrix ℂ ∧
      (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).quantumWalk τ = γ • A t := by
  have hmem : (hsym.isAssociationScheme.toSimpleGraph hi₁ (hsym.isSymm i₁)).adjMatrix ℂ ∈
      hsym.isAssociationScheme.boseMesnerSubmodule := by
    rw [hsym.isAssociationScheme.adjMatrix_toSimpleGraph hi₁ (hsym.isSymm i₁)]
    exact hsym.isAssociationScheme.apply_mem_boseMesnerSubmodule i₁
  exact exists_scheme_class_permMatrix_of_pstAt hsym hmem hpst

/-- If a vertex-transitive finite simple graph `X` admits perfect state transfer from `u` to `v`
at time `τ`, then there exist a fixed-point-free involution `σ : Equiv.Perm V` (`orderOf σ = 2`,
`Function.fixedPoints σ = ∅`, `σ u = v`) and a unit complex scalar `γ` (`‖γ‖ = 1`) such that
`X.quantumWalk τ = γ • σ.permMatrix ℂ` and `(σ.permMatrix ℂ).trace = 0`. Connectedness of `X` is
not required, generalizing the classical connected formulation. -/
theorem exists_permMatrix_of_vertexTransitive_pstAt
    {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
    (hvt : X.IsVertexTransitive) {u v : V} {τ : ℝ}
    (hpst : X.HasPerfectStateTransferAt u v τ) :
    ∃ (σ : Equiv.Perm V) (γ : ℂ),
      orderOf σ = 2 ∧ Function.fixedPoints σ = ∅ ∧ σ u = v ∧ ‖γ‖ = 1 ∧
      X.quantumWalk τ = γ • σ.permMatrix ℂ ∧ (σ.permMatrix ℂ).trace = 0 :=
  hvt.exists_permMatrix_of_hasPerfectStateTransferAt hpst

end DualEigenvaluesAndPermMatrices

/-! ### 3. Eigenvalue Integrality, Idempotent Sign Partition, and Eigenvalue-Difference GCD -/

section IdempotentSignPartitionAndGcd

/-- If a simple graph `X` in the Bose--Mesner algebra of a symmetric association scheme admits
perfect state transfer between `u` and `v`, then every real adjacency eigenvalue in
`X.spectrumMultiset.toFinset` is an integer. -/
theorem spectrum_subset_int_of_scheme_pst
    {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} (hpst : X.HasPerfectStateTransfer u v) :
    ∀ θ ∈ X.spectrumMultiset.toFinset, θ ∈ Set.range ((↑) : ℤ → ℝ) :=
  hsym.spectrum_subset_int_of_hasPerfectStateTransfer hX hpst

/-- If a simple graph `X` in the Bose--Mesner algebra of a symmetric association scheme with
primitive idempotent basis `(E_j)_{j ∈ J}` admits perfect state transfer between `u` and `v`, then
there exists a unique integer eigenvalue family `lam : J → ℤ` satisfying
`X.adjMatrix ℂ * E j = (lam j : ℂ) • E j` for all `j : J`, with `lam j₀ = (X.degree u : ℤ)`. -/
theorem existsUnique_int_eigenvalue_of_scheme_pst
    {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} (hpst : X.HasPerfectStateTransfer u v) :
    (∃! lam : J → ℤ, ∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) ∧
      ∀ lam : J → ℤ, (∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) →
        lam j₀ = (X.degree u : ℤ) :=
  hsym.existsUnique_int_eigenvalue_of_hasPerfectStateTransfer hE hX hpst

/-- The positive sign class $\mathcal{I}_T^+ = \{j \in J \mid T E_j = E_j\}$ of idempotent indices
fixed under left multiplication by $T$. -/
def schemeIdempotentPosSet {V J : Type*} [Fintype V] (T : Matrix V V ℂ)
    (E : J → Matrix V V ℂ) : Set J :=
  {j : J | T * E j = E j}

/-- Definitional unfolding of `schemeIdempotentPosSet`. -/
theorem schemeIdempotentPosSet_def {V J : Type*} [Fintype V] (T : Matrix V V ℂ)
    (E : J → Matrix V V ℂ) :
    schemeIdempotentPosSet T E = {j : J | T * E j = E j} := by
  unfold schemeIdempotentPosSet; rfl

/-- Membership characterization for `schemeIdempotentPosSet`. -/
@[simp, grind =]
theorem mem_schemeIdempotentPosSet_iff {V J : Type*} [Fintype V] {T : Matrix V V ℂ}
    {E : J → Matrix V V ℂ} {j : J} :
    j ∈ schemeIdempotentPosSet T E ↔ T * E j = E j := by
  rw [schemeIdempotentPosSet_def]; rfl

/-- The negative sign class $\mathcal{I}_T^- = \{j \in J \mid T E_j = -E_j\}$ of idempotent indices
negated under left multiplication by $T$. -/
def schemeIdempotentNegSet {V J : Type*} [Fintype V] (T : Matrix V V ℂ)
    (E : J → Matrix V V ℂ) : Set J :=
  {j : J | T * E j = -E j}

/-- Definitional unfolding of `schemeIdempotentNegSet`. -/
theorem schemeIdempotentNegSet_def {V J : Type*} [Fintype V] (T : Matrix V V ℂ)
    (E : J → Matrix V V ℂ) :
    schemeIdempotentNegSet T E = {j : J | T * E j = -E j} := by
  unfold schemeIdempotentNegSet; rfl

/-- Membership characterization for `schemeIdempotentNegSet`. -/
@[simp, grind =]
theorem mem_schemeIdempotentNegSet_iff {V J : Type*} [Fintype V] {T : Matrix V V ℂ}
    {E : J → Matrix V V ℂ} {j : J} :
    j ∈ schemeIdempotentNegSet T E ↔ T * E j = -E j := by
  rw [schemeIdempotentNegSet_def]; rfl

/-- The greatest common divisor $\alpha_X = \gcd_{j \in J} (\lambda_{j_0} - \lambda_j) \in
\mathbb{Z}$ of eigenvalue differences from the distinguished index $j_0$. -/
noncomputable def eigenvalueDiffGcd {J : Type*} [Fintype J] (j₀ : J) (lam : J → ℤ) : ℤ :=
  Finset.univ.gcd (fun j : J ↦ lam j₀ - lam j)

/-- Definitional unfolding of `eigenvalueDiffGcd`. -/
theorem eigenvalueDiffGcd_def {J : Type*} [Fintype J] (j₀ : J) (lam : J → ℤ) :
    eigenvalueDiffGcd j₀ lam = Finset.univ.gcd (fun j : J ↦ lam j₀ - lam j) := by
  unfold eigenvalueDiffGcd; rfl

/-- `eigenvalueDiffGcd j₀ lam` is always non-negative. -/
theorem eigenvalueDiffGcd_nonneg {J : Type*} [Fintype J] (j₀ : J) (lam : J → ℤ) :
    0 ≤ eigenvalueDiffGcd j₀ lam := by
  rw [eigenvalueDiffGcd_def]
  exact Int.nonneg_of_normalize_eq_self Finset.normalize_gcd

/-- `eigenvalueDiffGcd j₀ lam` divides `lam j₀ - lam j` for every `j : J`. -/
theorem eigenvalueDiffGcd_dvd_sub {J : Type*} [Fintype J] (j₀ j : J) (lam : J → ℤ) :
    eigenvalueDiffGcd j₀ lam ∣ lam j₀ - lam j := by
  rw [eigenvalueDiffGcd_def]
  exact Finset.gcd_dvd (Finset.mem_univ j)

/-- `eigenvalueDiffGcd j₀ lam` divides every pairwise eigenvalue difference `lam j₁ - lam j₂`. -/
theorem eigenvalueDiffGcd_dvd_sub_sub {J : Type*} [Fintype J] (j₀ j₁ j₂ : J) (lam : J → ℤ) :
    eigenvalueDiffGcd j₀ lam ∣ lam j₁ - lam j₂ := by
  have h1 : eigenvalueDiffGcd j₀ lam ∣ lam j₀ - lam j₂ := eigenvalueDiffGcd_dvd_sub j₀ j₂ lam
  have h2 : eigenvalueDiffGcd j₀ lam ∣ lam j₀ - lam j₁ := eigenvalueDiffGcd_dvd_sub j₀ j₁ lam
  have hsub : (lam j₀ - lam j₂) - (lam j₀ - lam j₁) = lam j₁ - lam j₂ := by ring
  exact hsub ▸ dvd_sub h1 h2

/-- Taking the greatest common divisor of `lam j₀ - μ` over the finset of distinct values
`μ ∈ Finset.univ.image lam` agrees with `eigenvalueDiffGcd j₀ lam`. -/
theorem eigenvalueDiffGcd_eq_finset_image_gcd {J : Type*} [Fintype J] (j₀ : J) (lam : J → ℤ) :
    (Finset.univ.image lam).gcd (fun μ : ℤ ↦ lam j₀ - μ) = eigenvalueDiffGcd j₀ lam := by
  rw [eigenvalueDiffGcd_def]
  refine Int.dvd_antisymm
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd)
    (Int.nonneg_of_normalize_eq_self Finset.normalize_gcd) ?_ ?_
  · exact Finset.dvd_gcd fun j _ ↦ Finset.gcd_dvd (Finset.mem_image_of_mem lam (Finset.mem_univ j))
  · refine Finset.dvd_gcd fun μ hμ ↦ ?_
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hμ
    exact Finset.gcd_dvd (Finset.mem_univ j)

/-- The eigenvalue-difference greatest common divisor $\alpha$ for the middle-slice generalized
Johnson graph $J(2k, k, i)$, formed from the Eberlein eigenvalues
$\lambda_j^i(2k, k)$ (`j : Fin (k + 1)`). -/
noncomputable def middleJohnsonEigenvalueDiffGcd (k i : ℕ) : ℤ :=
  eigenvalueDiffGcd (0 : Fin (k + 1))
    (fun j : Fin (k + 1) ↦ AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1)

/-- Definitional unfolding of `middleJohnsonEigenvalueDiffGcd`. -/
theorem middleJohnsonEigenvalueDiffGcd_def (k i : ℕ) :
    middleJohnsonEigenvalueDiffGcd k i =
      eigenvalueDiffGcd (0 : Fin (k + 1))
        (fun j : Fin (k + 1) ↦
          AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j.1) := by
  unfold middleJohnsonEigenvalueDiffGcd; rfl

/-- `middleJohnsonEigenvalueDiffGcd k i` is non-negative. -/
theorem middleJohnsonEigenvalueDiffGcd_nonneg (k i : ℕ) :
    0 ≤ middleJohnsonEigenvalueDiffGcd k i := by
  rw [middleJohnsonEigenvalueDiffGcd_def]
  exact eigenvalueDiffGcd_nonneg _ _

/-- For every `j ≤ k`, `middleJohnsonEigenvalueDiffGcd k i` divides
`generalizedJohnsonEigenvalue (2 * k) k i 0 - generalizedJohnsonEigenvalue (2 * k) k i j`. -/
theorem middleJohnsonEigenvalueDiffGcd_dvd_sub {k i j : ℕ} (hj : j ≤ k) :
    middleJohnsonEigenvalueDiffGcd k i ∣
      AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i 0 -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j := by
  rw [middleJohnsonEigenvalueDiffGcd_def]
  exact eigenvalueDiffGcd_dvd_sub (0 : Fin (k + 1)) ⟨j, Nat.lt_succ_of_le hj⟩
    (fun r : Fin (k + 1) ↦ AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i r.1)

/-- For all `j₁ ≤ k` and `j₂ ≤ k`, `middleJohnsonEigenvalueDiffGcd k i` divides the pairwise
eigenvalue difference
`generalizedJohnsonEigenvalue (2 * k) k i j₁ - generalizedJohnsonEigenvalue (2 * k) k i j₂`. -/
theorem middleJohnsonEigenvalueDiffGcd_dvd_sub_sub {k i j₁ j₂ : ℕ}
    (hj₁ : j₁ ≤ k) (hj₂ : j₂ ≤ k) :
    middleJohnsonEigenvalueDiffGcd k i ∣
      AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₁ -
        AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i j₂ := by
  rw [middleJohnsonEigenvalueDiffGcd_def]
  exact eigenvalueDiffGcd_dvd_sub_sub (0 : Fin (k + 1))
    ⟨j₁, Nat.lt_succ_of_le hj₁⟩ ⟨j₂, Nat.lt_succ_of_le hj₂⟩
    (fun r : Fin (k + 1) ↦ AssociationScheme.generalizedJohnsonEigenvalue (2 * k) k i r.1)

/-- Necessary $2$-adic valuation and sign-partition conditions for PST in a symmetric association
scheme for a specified transition class `t` and integer eigenvalue family `lam : J → ℤ`. -/
theorem ord_two_partition_of_scheme_pstAt
    {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} {τ : ℝ} (hpst : X.HasPerfectStateTransferAt u v τ)
    {t : I} {γ : ℂ} (hwalk : X.quantumWalk τ = γ • A t)
    {lam : J → ℤ} (hlam : ∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) :
    schemeIdempotentPosSet (A t) E ∪ schemeIdempotentNegSet (A t) E = Set.univ ∧
      Disjoint (schemeIdempotentPosSet (A t) E) (schemeIdempotentNegSet (A t) E) ∧
      j₀ ∈ schemeIdempotentPosSet (A t) E ∧
      (schemeIdempotentNegSet (A t) E).Nonempty ∧
      0 < eigenvalueDiffGcd j₀ lam ∧
      (∀ j ∈ schemeIdempotentPosSet (A t) E,
        emultiplicity (2 : ℤ) (eigenvalueDiffGcd j₀ lam) <
          emultiplicity (2 : ℤ) (lam j₀ - lam j)) ∧
      (∀ l ∈ schemeIdempotentNegSet (A t) E,
        emultiplicity (2 : ℤ) (lam j₀ - lam l) =
          emultiplicity (2 : ℤ) (eigenvalueDiffGcd j₀ lam)) := by
  obtain ⟨hpart, hdisj, hj₀_pos, ⟨l₀, hl₀⟩, hα_pos, hpos_ord, hneg_ord⟩ :=
    hsym.emultiplicity_two_sub_of_hasPerfectStateTransferAt hE hX hpst hwalk hlam
  refine ⟨?_, ?_, mem_schemeIdempotentPosSet_iff.mpr hj₀_pos,
    ⟨l₀, mem_schemeIdempotentNegSet_iff.mpr hl₀⟩, ?_, ?_, ?_⟩
  · exact Set.eq_univ_iff_forall.mpr fun j ↦ by
      simp only [Set.mem_union, mem_schemeIdempotentPosSet_iff, mem_schemeIdempotentNegSet_iff]
      exact hpart j
  · exact Set.disjoint_left.mpr fun j hj₁ hj₂ ↦
      hdisj j ⟨mem_schemeIdempotentPosSet_iff.mp hj₁, mem_schemeIdempotentNegSet_iff.mp hj₂⟩
  · rwa [eigenvalueDiffGcd_def]
  · intro j hj
    rw [eigenvalueDiffGcd_def]
    exact hpos_ord j (mem_schemeIdempotentPosSet_iff.mp hj)
  · intro l hl
    rw [eigenvalueDiffGcd_def]
    exact hneg_ord l (mem_schemeIdempotentNegSet_iff.mp hl)

/-- Self-contained Coutinho--Godsil--Guo--Vanhove $2$-adic valuation theorem: if a simple graph `X`
in the Bose--Mesner algebra of a symmetric association scheme `(A_i)_{i ∈ I}` admits perfect state
transfer from `u` to `v` at time `τ`, then there exist a valency-`1` non-diagonal class `t : I`, a
unit scalar `γ : ℂ` with `X.quantumWalk τ = γ • A t`, and an integer eigenvalue family
`lam : J → ℤ` (`X.adjMatrix ℂ * E j = (lam j : ℂ) • E j`, `lam j₀ = X.degree u`) satisfying the
sign partition and $2$-adic valuation conditions on `schemeIdempotentPosSet (A t) E` and
`schemeIdempotentNegSet (A t) E`. -/
theorem exists_ord_two_partition_of_scheme_pstAt
    {V I J : Type*} [Fintype V] [DecidableEq V] [Fintype I] [Fintype J] [DecidableEq J]
    {i₀ : I} {A : I → Matrix V V ℂ} (hsym : IsSymmAssociationScheme i₀ A)
    {j₀ : J} {E : J → Matrix V V ℂ}
    (hE : hsym.isAssociationScheme.IsPrimitiveIdempotentBasis j₀ E)
    {X : SimpleGraph V} [DecidableRel X.Adj]
    (hX : X.adjMatrix ℂ ∈ hsym.isAssociationScheme.boseMesnerSubmodule)
    {u v : V} {τ : ℝ} (hpst : X.HasPerfectStateTransferAt u v τ) :
    ∃ (t : I) (γ : ℂ) (lam : J → ℤ),
      t ≠ i₀ ∧ AssociationScheme.valency A t = 1 ∧ ‖γ‖ = 1 ∧
      X.quantumWalk τ = γ • A t ∧
      (∀ j : J, X.adjMatrix ℂ * E j = (lam j : ℂ) • E j) ∧
      lam j₀ = (X.degree u : ℤ) ∧
      schemeIdempotentPosSet (A t) E ∪ schemeIdempotentNegSet (A t) E = Set.univ ∧
      Disjoint (schemeIdempotentPosSet (A t) E) (schemeIdempotentNegSet (A t) E) ∧
      j₀ ∈ schemeIdempotentPosSet (A t) E ∧
      (schemeIdempotentNegSet (A t) E).Nonempty ∧
      0 < eigenvalueDiffGcd j₀ lam ∧
      (∀ j ∈ schemeIdempotentPosSet (A t) E,
        emultiplicity (2 : ℤ) (eigenvalueDiffGcd j₀ lam) <
          emultiplicity (2 : ℤ) (lam j₀ - lam j)) ∧
      (∀ l ∈ schemeIdempotentNegSet (A t) E,
        emultiplicity (2 : ℤ) (lam j₀ - lam l) =
          emultiplicity (2 : ℤ) (eigenvalueDiffGcd j₀ lam)) := by
  obtain ⟨t, _, γ, ht_ne, hval, _, _, _, hγ, _, hwalk⟩ :=
    exists_scheme_class_permMatrix_of_pstAt hsym hX hpst
  have hpst_ex : X.HasPerfectStateTransfer u v :=
    (X.hasPerfectStateTransfer_def u v).mpr ⟨τ, hpst⟩
  obtain ⟨⟨lam, hlam, _⟩, hlam_j₀⟩ :=
    existsUnique_int_eigenvalue_of_scheme_pst hsym hE hX hpst_ex
  obtain ⟨hu, hd, hj₀, hne, hα, hpos, hneg⟩ :=
    ord_two_partition_of_scheme_pstAt hsym hE hX hpst hwalk hlam
  exact ⟨t, γ, lam, ht_ne, hval, hγ, hwalk, hlam, hlam_j₀ lam hlam,
    hu, hd, hj₀, hne, hα, hpos, hneg⟩

end IdempotentSignPartitionAndGcd

/-! ### 4. Complete Graph $K_2$ PST and Integer-Eigenvalue Periodicity -/

section CompleteTwoAndIntegralPeriodicity

/-- On any `2`-element vertex type `V`, the complete graph `(⊤ : SimpleGraph V)` admits perfect
state transfer between distinct vertices `u` and `v` at time `Real.pi / 2`. -/
theorem hasPerfectStateTransferAt_completeGraph_two
    {V : Type*} [Fintype V] [DecidableEq V] (hcard : Fintype.card V = 2)
    {u v : V} (huv : u ≠ v) :
    (⊤ : SimpleGraph V).HasPerfectStateTransferAt u v (Real.pi / 2) :=
  SimpleGraph.hasPerfectStateTransferAt_top_of_card_eq_two huv hcard

/-- If every real adjacency eigenvalue in `X.spectrumMultiset` of a finite simple graph `X` is an
integer, then `X` is a periodic graph. -/
theorem isPeriodicGraph_of_eigenvalues_int
    {V : Type*} [Fintype V] [DecidableEq V] {X : SimpleGraph V} [DecidableRel X.Adj]
    (hint : ∀ θ ∈ X.spectrumMultiset, ∃ z : ℤ, (z : ℝ) = θ) :
    X.IsPeriodicGraph :=
  X.isPeriodicGraph_of_spectrum_subset_int fun θ hθ ↦
    hint θ (Multiset.mem_toFinset.mp hθ)

end CompleteTwoAndIntegralPeriodicity

/-! ### 5. Connectedness, Eberlein Spectrum, and Periodicity of Generalized Johnson Graphs -/

section GeneralizedJohnsonBackground

/-- Whenever `2 * k - |V| < i` (in `ℤ`) and `i < k`, the generalized Johnson graph
`SimpleGraph.generalizedJohnsonGraph V k i` is connected. -/
theorem connected_generalizedJohnsonGraph_of_bounds
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}
    (hlow : (2 : ℤ) * (k : ℤ) - (Fintype.card V : ℤ) < (i : ℤ)) (hik : i < k) :
    (SimpleGraph.generalizedJohnsonGraph V k i).Connected :=
  SimpleGraph.connected_generalizedJohnsonGraph hlow hik

/-- For `Fintype.card V = 2 * k` and `0 < i < k`, the middle-slice generalized Johnson graph
`SimpleGraph.generalizedJohnsonGraph V k i` is connected. -/
theorem connected_middleGeneralizedJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}
    (hn : Fintype.card V = 2 * k) (hi : 0 < i) (hik : i < k) :
    (SimpleGraph.generalizedJohnsonGraph V k i).Connected := by
  refine SimpleGraph.connected_generalizedJohnsonGraph ?_ hik
  rw [hn, Nat.cast_mul, Nat.cast_ofNat, sub_self]
  exact Nat.cast_pos.mpr hi

/-- For `i < k`, the vertex type `{s : Finset V // s.card = k}` has cardinality
`(Fintype.card V).choose k` and `SimpleGraph.generalizedJohnsonGraph V k i` is regular of degree
`k.choose i * (Fintype.card V - k).choose (k - i)`. -/
theorem card_and_isRegularOfDegree_generalizedJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ} (hik : i < k) :
    Fintype.card {s : Finset V // s.card = k} = (Fintype.card V).choose k ∧
      (SimpleGraph.generalizedJohnsonGraph V k i).IsRegularOfDegree
        (k.choose i * (Fintype.card V - k).choose (k - i)) :=
  ⟨SimpleGraph.card_finset_card_eq (V := V) k,
    SimpleGraph.isRegularOfDegree_generalizedJohnsonGraph hik⟩

/-- Explicit alternating-binomial Eberlein sum for the generalized Johnson eigenvalue
`AssociationScheme.generalizedJohnsonEigenvalue n k i j`. -/
theorem generalizedJohnsonEigenvalue_eq_sum (n k i j : ℕ) :
    AssociationScheme.generalizedJohnsonEigenvalue n k i j =
      ∑ l ∈ Finset.range (k - i + 1),
        (-1 : ℤ) ^ l * (j.choose l : ℤ) * ((k - j).choose (k - i - l) : ℤ) *
          ((n - k - j).choose (k - i - l) : ℤ) := by
  rw [AssociationScheme.generalizedJohnsonEigenvalue_def,
    AssociationScheme.eberleinEigenvalue_def]

/-- In the Johnson association scheme $J(V, k)$ (`2 * k ≤ Fintype.card V`), the `(j, m)`-entry
$p_m(j)$ of the first eigenmatrix equals $\lambda_j^{k - m}(|V|, k)$. -/
theorem firstEigenmatrix_johnsonScheme_eq_generalizedJohnsonEigenvalue
    {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ} (h2k : 2 * k ≤ Fintype.card V)
    (j m : Fin (k + 1)) :
    AssociationScheme.firstEigenmatrix
        (AssociationScheme.johnsonSchemeAdj V k)
        (AssociationScheme.johnsonSchemeIdempotent V k) j m =
      (AssociationScheme.generalizedJohnsonEigenvalue
        (Fintype.card V) k (k - m.1) j.1 : ℂ) := by
  rw [AssociationScheme.firstEigenmatrix_johnsonScheme h2k,
    AssociationScheme.generalizedJohnsonEigenvalue_def,
    Nat.sub_sub_self (Nat.lt_succ_iff.mp m.isLt)]

/-- For `2 * k ≤ Fintype.card V` and `i < k`, the real numbers in the adjacency spectrum multiset
of `SimpleGraph.generalizedJohnsonGraph V k i` are precisely the generalized Johnson Eberlein
eigenvalues `AssociationScheme.generalizedJohnsonEigenvalue (Fintype.card V) k i j.1` for
`j : Fin (k + 1)`. -/
theorem mem_spectrumMultiset_generalizedJohnsonGraph_iff_eberlein
    {V : Type*} [Fintype V] [DecidableEq V] {k i : ℕ}
    (h2k : 2 * k ≤ Fintype.card V) (hik : i < k) (θ : ℝ) :
    θ ∈ (SimpleGraph.generalizedJohnsonGraph V k i).spectrumMultiset ↔
      ∃ j : Fin (k + 1),
        θ = (AssociationScheme.generalizedJohnsonEigenvalue (Fintype.card V) k i j.1 : ℝ) :=
  SimpleGraph.mem_spectrumMultiset_generalizedJohnsonGraph_iff h2k hik θ

private lemma isPeriodicGraph_of_eq_bot {W : Type*} [Fintype W] [DecidableEq W]
    {G : SimpleGraph W} [DecidableRel G.Adj] (hbot : G = ⊥) :
    G.IsPeriodicGraph := by
  rw [G.isPeriodicGraph_def]
  refine ⟨2 * Real.pi, fun u ↦ (G.isPeriodicAt_iff_norm_eq_one u (2 * Real.pi)).mpr
    ⟨by positivity, ?_⟩⟩
  have hadj : G.adjMatrix ℂ = 0 := by
    ext x y
    simp [hbot, SimpleGraph.adjMatrix_apply]
  rw [G.quantumWalk_def, hadj, smul_zero, NormedSpace.exp_zero, Matrix.one_apply_eq, norm_one]

/-- Every generalized Johnson graph `SimpleGraph.generalizedJohnsonGraph V k i` on a finite type
`V` is a periodic graph, unconditionally for all `k, i : ℕ`. -/
theorem isPeriodicGraph_generalizedJohnsonGraph
    {V : Type*} [Fintype V] [DecidableEq V] (k i : ℕ) :
    (SimpleGraph.generalizedJohnsonGraph V k i).IsPeriodicGraph := by
  rcases le_or_gt k i with hik_ge | hik
  · exact isPeriodicGraph_of_eq_bot (SimpleGraph.generalizedJohnsonGraph_eq_bot_of_le V hik_ge)
  · rcases le_or_gt (2 * k) (Fintype.card V) with h2k | hlt2k
    · exact isPeriodicGraph_of_eigenvalues_int fun θ hθ ↦
        SimpleGraph.exists_int_eq_of_mem_spectrumMultiset_generalizedJohnsonGraph h2k hik hθ
    · rcases le_or_gt (Fintype.card V) k with hlek | hkn
      · exact isPeriodicGraph_of_eq_bot (SimpleGraph.generalizedJohnsonGraph_eq_bot_of_card_le hlek)
      · rcases lt_or_ge (Fintype.card V + i) (2 * k) with hi_lt | hi_ge
        · exact isPeriodicGraph_of_eq_bot
            (SimpleGraph.generalizedJohnsonGraph_eq_bot_of_two_mul_gt_add hi_lt)
        · refine (SimpleGraph.generalizedJohnsonGraphComplIso hkn.le hi_ge).isPeriodicGraph_iff.mp
            ?_
          exact isPeriodicGraph_of_eigenvalues_int fun θ hθ ↦
            SimpleGraph.exists_int_eq_of_mem_spectrumMultiset_generalizedJohnsonGraph
              (by omega) (by omega) hθ

end GeneralizedJohnsonBackground

end Papers.arxiv_1710_09096
