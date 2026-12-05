module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Delfosse, Naomi H. Nickerson,
   "Almost-linear time decoding algorithm for topological codes", arXiv:1709.06218,
   https://arxiv.org/abs/1709.06218, DOI: https://doi.org/10.22331/q-2021-12-02-595. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_06218.UnionFindComplexity

/-!
# Intended-Domain Non-Vacuity Witnesses (`[[50, 2, 5]]` 2D Toric Code)

This module instantiates every main definition and theorem of `arXiv:1709.06218` on concrete,
non-degenerate intended-domain objects—principally Kitaev's `5 × 5` 2D toric code (`[[50, 2, 5]]`,
`25` stabilizer vertices, `50` physical qubits, `k = 2` logical qubits, distance `d = d_Z = 5`)—to
verify joint hypothesis satisfiability and non-vacuity across:

* **Section 1** (`toricCode2DGraph 5`): code parameters `N = 50`, `k = 2`, `d_Z = d = 5`.
* **Section 2 Lemma 1** (`exists_error_subset_syndrome_iff_even_card`): both the satisfiable even
  syndrome direction (`|σ| = 2`) and the unsatisfiable odd syndrome direction (`|σ| = 1`) on a
  connected two-edge cluster.
* **Section 3 Theorem 1** (`naiveUFDecoder_correct_toricCode2D`), **Section 5 Weighted Growth**
  (`weightedGrowthDecoder_correct_toricCode2D`), and **Section 4 Algorithm 2**
  (`ufDecoder_toricCode2D_correct`): joint instantiation on a non-empty erasure (`t = 2`) combined
  with a non-erased Pauli `Z`-error (`s = 1`, `t + 2 * s = 4 < 5`) with non-trivial syndrome.
* **Sharpness of Theorem 1** (`theorem1_tight_toricCode2D`): concrete `t = 1, s = 2` boundary case
  (`t + 2 * s = 5 = d_Z`).
* **Section 4 & Appendix A Complexity** (`ufDecoder_toricCode2D_complexity`,
  `ufDecoder_toricCode2D_linear_practical`, `tarjanAlpha_le_three_of_le_ten_pow_eighty`): concrete
  step bounds on `[[50, 2, 5]]` and `N = 10 ^ 80`.
-/

public section

namespace Papers.arxiv_1709_06218

open QuantumCoding
open scoped symmDiff

/-- Concrete `5 × 5` 2D toric code (`[[50, 2, 5]]`) used for intended-domain witnesses. -/
abbrev toric5 :
    GraphCSSCode (ZMod 5 × ZMod 5) ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) (ZMod 5 × ZMod 5) :=
  toricCode2DGraph 5 (by decide)

/-- Concrete `5 × 5` 2D toric code reindexed onto `Fin 25` for Algorithm 2 witnesses. -/
noncomputable abbrev toric5Fin :
    GraphCSSCode (Fin 25) ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) (ZMod 5 × ZMod 5) :=
  toricCode2DFinGraph 5 (by decide)

/-- Connected 2-edge horizontal erasure `{((0,0),(1,0)), ((1,0),(2,0))}` on `toric5`. -/
def witnessErasure5 : Finset ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) :=
  {Sum.inl (0, 0), Sum.inl (1, 0)}

/-- Combined `Z`-error with 1 error inside `witnessErasure5` and 1 non-erased Pauli `Z`-error
outside `witnessErasure5` (`t = 2`, `s = 1`, `t + 2 * s = 4 < 5`). -/
def witnessError5 : Finset ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) :=
  {Sum.inl (0, 0), Sum.inr (3, 2)}

/-- Intended-domain code-parameter witness: `toric5` is a genuine `[[50, 2, 5]]` quantum CSS code
with commuting stabilizers, `50` physical qubits, `2` logical qubits, and `Z`-distance `5`. -/
theorem witness_toric5_params :
    toric5.code.Commutes ∧
    Fintype.card ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) = 50 ∧
    toric5.code.logicalDim = 2 ∧
    toric5.code.zDistENat = 5 ∧
    toric5.code.dist = 5 := by
  refine ⟨toricCode2DGraph_commutes 5 (by decide), ?_,
    toricCode2DGraph_logicalDim 5 (by decide),
    toricCode2DGraph_zDistENat 5 (by decide),
    toricCode2DGraph_dist 5 (by decide)⟩
  simp

/-- Non-degenerate erasure and error counts for `(witnessErasure5, witnessError5)`:
`t = 2`, `s = 1`, `t + 2 * s = 4 < 5`, and `syndromeSet witnessError5` is nonempty. -/
theorem witness_erasure_error5_nondegenerate :
    witnessErasure5.card = 2 ∧
    (witnessError5 \ witnessErasure5).card = 1 ∧
    witnessErasure5.card + 2 * (witnessError5 \ witnessErasure5).card = 4 ∧
    (toric5.syndromeSet witnessError5).Nonempty := by
  have h1 : witnessErasure5.card = 2 := by decide
  have h2 : (witnessError5 \ witnessErasure5).card = 1 := by decide
  refine ⟨h1, h2, by omega, ⟨(0, 0), ?_⟩⟩
  rw [GraphCSSCode.mem_syndromeSet_iff_odd]
  have hfilt : (witnessError5.filter fun e => (0, 0) ∈ toric5.ends e) = {Sum.inl (0, 0)} := by
    ext e
    simp only [witnessError5, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hm⟩
      · rfl
      · exfalso
        rw [toricCode2DGraph_ends_inr] at hm
        revert hm
        decide
    · rintro rfl
      refine ⟨Or.inl rfl, ?_⟩
      rw [toricCode2DGraph_ends_inl]
      exact Sym2.mem_mk_left _ _
  rw [hfilt, Finset.card_singleton]
  exact ⟨0, rfl⟩

/-- Joint intended-domain witness for **Lemma 1** (`exists_error_subset_syndrome_iff_even_card`):
on the connected 2-edge cluster `witnessErasure5` in `toric5`, the even syndrome `{(0,0), (2,0)}`
admits a matching error inside `witnessErasure5`, while the odd syndrome `{(0,0)}` does not. -/
theorem witness_lemma1_toric5 :
    toric5.IsConnectedEdges witnessErasure5 ∧
    ({(0, 0), (2, 0)} : Finset (ZMod 5 × ZMod 5)) ⊆ toric5.erasureVertices witnessErasure5 ∧
    (∃ err ⊆ witnessErasure5, toric5.syndromeSet err = {(0, 0), (2, 0)}) ∧
    ({(0, 0)} : Finset (ZMod 5 × ZMod 5)) ⊆ toric5.erasureVertices witnessErasure5 ∧
    ¬ (∃ err ⊆ witnessErasure5, toric5.syndromeSet err = {(0, 0)}) := by
  have he1_mem : Sum.inl ((0 : ZMod 5), (0 : ZMod 5)) ∈ witnessErasure5 := by decide
  have he2_mem : Sum.inl ((1 : ZMod 5), (0 : ZMod 5)) ∈ witnessErasure5 := by decide
  have hend1 : toric5.ends (Sum.inl (0, 0)) = s((0, 0), (1, 0)) := by simp
  have hend2 : toric5.ends (Sum.inl (1, 0)) = s((1, 0), (2, 0)) := by
    have h2 : (1 : ZMod 5) + 1 = 2 := by decide
    simp [h2]
  have hadj01 : (toric5.erasureGraph witnessErasure5).Adj (0, 0) (1, 0) :=
    (toric5.erasureGraph_adj witnessErasure5).mpr ⟨Sum.inl (0, 0), he1_mem, hend1⟩
  have hadj12 : (toric5.erasureGraph witnessErasure5).Adj (1, 0) (2, 0) :=
    (toric5.erasureGraph_adj witnessErasure5).mpr ⟨Sum.inl (1, 0), he2_mem, hend2⟩
  have hv_mem : ∀ v ∈ toric5.erasureVertices witnessErasure5,
      v = (0, 0) ∨ v = (1, 0) ∨ v = (2, 0) := by
    intro v hv
    obtain ⟨e, he, hve⟩ := (toric5.mem_erasureVertices_iff witnessErasure5 v).mp hv
    have he' : e = Sum.inl (0, 0) ∨ e = Sum.inl (1, 0) := by
      simpa [witnessErasure5] using he
    rcases he' with rfl | rfl
    · rw [hend1, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [hend2, Sym2.mem_iff] at hve
      rcases hve with rfl | rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  have hreach1 : ∀ v ∈ toric5.erasureVertices witnessErasure5,
      (toric5.erasureGraph witnessErasure5).Reachable v (1, 0) := by
    intro v hv
    rcases hv_mem v hv with rfl | rfl | rfl
    · exact hadj01.reachable
    · exact SimpleGraph.Reachable.refl _
    · exact hadj12.symm.reachable
  have hconn : toric5.IsConnectedEdges witnessErasure5 :=
    (toric5.isConnectedEdges_iff witnessErasure5).mpr fun u hu v hv =>
      (hreach1 u hu).trans (hreach1 v hv).symm
  have hv0 : ((0 : ZMod 5), (0 : ZMod 5)) ∈ toric5.erasureVertices witnessErasure5 :=
    (toric5.mem_erasureVertices_iff _ _).mpr ⟨Sum.inl (0, 0), he1_mem, hend1 ▸ Sym2.mem_mk_left _ _⟩
  have hv2 : ((2 : ZMod 5), (0 : ZMod 5)) ∈ toric5.erasureVertices witnessErasure5 :=
    (toric5.mem_erasureVertices_iff _ _).mpr
      ⟨Sum.inl (1, 0), he2_mem, hend2 ▸ Sym2.mem_mk_right _ _⟩
  have hsub_even : ({(0, 0), (2, 0)} : Finset (ZMod 5 × ZMod 5)) ⊆
      toric5.erasureVertices witnessErasure5 := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hv0
    · exact hv2
  have hsub_odd : ({(0, 0)} : Finset (ZMod 5 × ZMod 5)) ⊆
      toric5.erasureVertices witnessErasure5 := by
    intro v hv
    simp only [Finset.mem_singleton] at hv
    exact hv ▸ hv0
  have hev_card : Even (({(0, 0), (2, 0)} : Finset (ZMod 5 × ZMod 5)).card) := by
    have hc : (({(0, 0), (2, 0)} : Finset (ZMod 5 × ZMod 5)).card) = 2 := by decide
    rw [hc]; exact ⟨1, rfl⟩
  have hnot_ev : ¬ Even (({(0, 0)} : Finset (ZMod 5 × ZMod 5)).card) := by
    rw [Finset.card_singleton]; exact Nat.not_even_one
  refine ⟨hconn, hsub_even,
    (GraphCSSCode.exists_error_subset_syndrome_iff_even_card hconn hsub_even).mpr hev_card,
    hsub_odd, fun h => hnot_ev
      ((GraphCSSCode.exists_error_subset_syndrome_iff_even_card hconn hsub_odd).mp h)⟩

/-- Joint intended-domain witness for **Theorem 1** across all three decoders (Algorithm 1
`naiveUFDecoder`, Section 5 `weightedGrowthDecoder`, and Algorithm 2 `ufDecoder`) plus Algorithm 2's
worst-case complexity bound on `[[50, 2, 5]]` with `t = 2` erasures and `s = 1` non-erased Pauli
`Z`-error (`t + 2 * s = 4 < 5`). -/
theorem witness_decoders_and_complexity_toric5 :
    edgeIndicator (witnessError5 ∆ toric5.naiveUFDecoder witnessErasure5
        (toric5.syndromeSet witnessError5)) ∈ (CSSCode.toricCode2D 5).zStabilizerCode ∧
    edgeIndicator (witnessError5 ∆ toric5.weightedGrowthDecoder witnessErasure5
        (toric5.syndromeSet witnessError5)) ∈ (CSSCode.toricCode2D 5).zStabilizerCode ∧
    edgeIndicator (witnessError5 ∆ toric5Fin.ufDecoder witnessErasure5
        (toric5Fin.syndromeSet witnessError5)) ∈ (CSSCode.toricCode2D 5).zStabilizerCode ∧
    toric5Fin.ufDecoderTotalSteps witnessErasure5
      (toric5Fin.syndromeSet witnessError5) ≤ 13300 := by
  have hlt : witnessErasure5.card + 2 * (witnessError5 \ witnessErasure5).card < 5 := by
    have h := witness_erasure_error5_nondegenerate
    omega
  have hN50 : Fintype.card ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) = 50 :=
    witness_toric5_params.2.1
  have hlin := ufDecoder_toricCode2D_linear_practical 5 (by decide)
    (by rw [hN50]; decide) witnessErasure5 (toric5Fin.syndromeSet witnessError5)
  dsimp only at hlin
  rw [hN50] at hlin
  have hnaive := naiveUFDecoder_correct_toricCode2D 5 (by decide) witnessErasure5 witnessError5 hlt
  have hwg := weightedGrowthDecoder_correct_toricCode2D 5 (by decide)
    witnessErasure5 witnessError5 hlt
  rw [toricCode2DGraph_code] at hnaive hwg
  exact ⟨hnaive, hwg,
    ufDecoder_toricCode2D_correct 5 (by decide) witnessErasure5 witnessError5 hlt, by omega⟩

/-- Concrete boundary sharpness witness for **Theorem 1** on `[[50, 2, 5]]` at `t = 1, s = 2`
(`t + 2 * s = 5 = d_Z`): every decoder fails on some `(ε₀, err)` with `|ε₀| = 1` and
`|err \ ε₀| = 2`. -/
theorem witness_theorem1_tight_toric5
    (dec : Finset ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)) → Finset (ZMod 5 × ZMod 5) →
      Finset ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5))) :
    ∃ ε₀ err : Finset ((ZMod 5 × ZMod 5) ⊕ (ZMod 5 × ZMod 5)),
      ε₀.card = 1 ∧ (err \ ε₀).card = 2 ∧
      edgeIndicator (err ∆ dec ε₀ (toric5.syndromeSet err)) ∉
        (CSSCode.toricCode2D 5).zStabilizerCode := by
  simpa [toricCode2DGraph_code] using theorem1_tight_toricCode2D 5 (by decide) 1 2 (by decide) dec

end Papers.arxiv_1709_06218
