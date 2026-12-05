module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuriko Pitones, Enrique Reyes, Jonathan
   Toledo, "Monomial ideals of weighted oriented graphs", arXiv:1710.03785v1,
   https://arxiv.org/abs/1710.03785v1, DOI: https://doi.org/10.37236/8479. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.MvPolynomial.CohenMacaulayRadical
public import Papers.arxiv_1710_03785.Unmixed

import PaperLib.RingTheory.Depth.Grade
import PaperLib.RingTheory.KrullDimension.Product
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Regular.IsSMulRegular
import Mathlib.RingTheory.Regular.RegularSequence
import TauCeti.RingTheory.CohenMacaulay.Ring
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# Cohen–Macaulay Weighted Oriented Graphs

This module formalizes Section 5 (up to Theorem 5.7) of Pitones, Reyes, and Toledo,
*Monomial ideals of weighted oriented graphs* (`arXiv:1710.03785v1`), completely under standard
Lean axioms:

1. **Cohen–Macaulay weighted digraphs and radicals** (Definition 5.1, Remark 5.2):
   `IsCohenMacaulayDigraph` and
   `(weightedEdgeIdeal R D w).radical = D.toSimpleGraphInclusive.edgeIdeal R`.
2. **Necessary conditions for Cohen–Macaulayness** (Proposition 5.3):
   if `I(D)` is Cohen–Macaulay, then `I(G)` is Cohen–Macaulay and `(D, w)` has the minimal-strong
   property.
3. **Worked examples** (Example 5.4):
   for both `example1Digraph` and `example2Digraph` over every field `K`, `I(D)` is mixed (hence
   not Cohen–Macaulay), whereas `I(G)` is Cohen–Macaulay.
4. **The Cohen–Macaulay conjecture** (Conjecture 5.5):
   `CohenMacaulayConjecture` and its equivalence with the unmixedness formulation
   `cohenMacaulayConjecture_iff_unmixed`.
5. **Path graphs** (Proposition 5.6 and Erratum #2):
   three-way `List.TFAE` characterization of Cohen–Macaulay weighted oriented paths for `2 ≤ k`,
   together with the `k = 1` counterexample `erratum_path_one_counterexample`.
6. **Complete graphs** (Theorem 5.7 and Erratum #1):
   three-way `List.TFAE` characterization of Cohen–Macaulay complete weighted oriented graphs via
   unicycle partitions, together with the `Fin 4` tournament counterexample
   `erratum_complete_unicycleLiteral_fin4` under literal Definition 2.11(3).

## Source correspondence

- `main.tex` (Section 5, lines 726–805):
  - Definition 5.1: `IsCohenMacaulayDigraph`, `isCohenMacaulayDigraph_def`,
    `isCohenMacaulayDigraph_iff`.
  - Remark 5.2 (`\label{radical}`): `radical_weightedEdgeIdeal_eq_edgeIdeal`.
  - Proposition 5.3: `isCohenMacaulay_edgeIdeal_and_hasMinimalStrongProperty_of_isCohenMacaulay`.
  - Example 5.4: `not_isUnmixedIdeal_example1`, `not_isCohenMacaulay_example1`,
    `isCohenMacaulay_edgeIdeal_example1`, `not_isUnmixedIdeal_example2`,
    `not_isCohenMacaulay_example2`, `isCohenMacaulay_edgeIdeal_example2`.
  - Conjecture 5.5: `CohenMacaulayConjecture`, `cohenMacaulayConjecture_def`,
    `cohenMacaulayConjecture_iff_unmixed`.
  - Proposition 5.6 (`\label{prop-path}`): `isCohenMacaulay_path_tfae`,
    `erratum_path_one_counterexample`.
  - Theorem 5.7: `isCohenMacaulay_complete_tfae`, `erratum_complete_unicycleLiteral_fin4`.

See `README.md#formalization-notes` for full details on the Definition 2.11(3) degree threshold
(`erratum_complete_unicycleLiteral_fin4`) and the `2 ≤ k` path hypothesis
(`erratum_path_one_counterexample`).
-/

public section

namespace Papers.arxiv_1710_03785

open MvPolynomial

/-! ### Private Helpers: Krull Dimension, Primary Regularity, and Regular Sequences -/

section PrivateHelpers

private lemma isMonomialIdeal_edgeIdeal (R : Type*) [CommSemiring R] {V : Type*}
    (G : SimpleGraph V) : IsMonomialIdeal (G.edgeIdeal R) := by
  let D : Digraph V := ⟨G.Adj⟩
  have hD : D.IsLoopless := Digraph.isLoopless_iff.mpr G.loopless.irrefl
  have hG : D.toSimpleGraphInclusive = G := by
    ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, D]
    exact ⟨fun ⟨_, h⟩ ↦ h.elim id (fun h' ↦ G.adj_symm h'), fun h ↦ ⟨G.ne_of_adj h, .inl h⟩⟩
  rw [← hG, ← weightedEdgeIdeal_eq_edgeIdeal_of_weight_one R hD (fun _ _ ↦ rfl)]
  exact isMonomialIdeal_weightedEdgeIdeal R D (fun _ ↦ 1)

private lemma ringKrullDim_quotient_coordVarIdeal_le (K : Type*) [Field K] {V : Type*} [Finite V]
    (C : Set V) :
    ringKrullDim (MvPolynomial V K ⧸ coordVarIdeal K C) ≤
      ((Nat.card V - C.ncard : ℕ) : WithBot ℕ∞) := by
  have hle := Ideal.height_add_ringKrullDim_quotient_le (coordVarIdeal K C)
  rw [height_coordVarIdeal_field C,
    MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_isField (Field.toIsField K), zero_add] at hle
  have hcn : C.ncard ≤ Nat.card V := by
    simpa [Set.ncard_univ] using Set.ncard_le_ncard (Set.subset_univ C) (Set.toFinite _)
  cases hdim : ringKrullDim (MvPolynomial V K ⧸ coordVarIdeal K C) with
  | bot => exact bot_le
  | coe x =>
    rw [hdim] at hle
    cases x with
    | top =>
      have htop :
          ((C.ncard : ℕ∞) : WithBot ℕ∞) + ((⊤ : ℕ∞) : WithBot ℕ∞) = ((⊤ : ℕ∞) : WithBot ℕ∞) := by
        rw [← WithBot.coe_add, add_top]
      rw [htop] at hle
      exact absurd hle (not_le_of_gt (WithBot.coe_lt_coe.mpr (ENat.natCast_lt_top (Nat.card V))))
    | coe n =>
      have hnat : C.ncard + n ≤ Nat.card V := by exact_mod_cast hle
      exact WithBot.coe_le_coe.mpr (ENat.natCast_le_natCast.mpr (by omega))

private lemma X_mem_idealOfVars (K : Type*) [CommSemiring K] {V : Type*} (v : V) :
    X (R := K) v ∈ idealOfVars V K :=
  Ideal.subset_span ⟨v, rfl⟩

private lemma ringKrullDim_quotient_le_of_radical_edgeIdeal {K V : Type*} [Field K] [Finite V]
    {I : Ideal (MvPolynomial V K)} {G : SimpleGraph V} (hrad : I.radical = G.edgeIdeal K)
    {d : ℕ} (hcard : ∀ C : Set V, G.IsMinimalVertexCover C → Nat.card V - C.ncard ≤ d) :
    ringKrullDim (MvPolynomial V K ⧸ I) ≤ (d : WithBot ℕ∞) := by
  rw [← ringKrullDim_quotient_radical I, hrad, ringKrullDim_quotient_eq_iSup_minimalPrimes,
    minimalPrimes_edgeIdeal_eq K G]
  refine iSup₂_le fun P hP ↦ ?_
  rcases hP with ⟨C, hC, rfl⟩
  exact (ringKrullDim_quotient_coordVarIdeal_le K C).trans (by exact_mod_cast hcard C hC)

private lemma isCohenMacaulay_quotient_of_le_depth_of_ringKrullDim_le {K V : Type*} [Field K]
    [Finite V] {I : Ideal (MvPolynomial V K)} (hI : IsMonomialIdeal I) (hI_ne : I ≠ ⊤) {d : ℕ}
    (hdepth : (d : ℕ∞) ≤ (idealOfVars V K).depth
      (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)))
    (hdim : ringKrullDim (MvPolynomial V K ⧸ I) ≤ (d : WithBot ℕ∞)) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ I) := by
  rw [hI.isCohenMacaulay_quotient_iff_depth_eq_ringKrullDim hI_ne]
  have hle := IsHomogeneous.depth_idealOfVars_quotient_le_ringKrullDim hI.isHomogeneous hI_ne
  have hd_le : ((d : ℕ) : WithBot ℕ∞) ≤
      ((idealOfVars V K).depth (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ I)) :
        WithBot ℕ∞) := by
    exact_mod_cast hdepth
  exact le_antisymm hle (hdim.trans hd_le)

private lemma notMem_coordVarIdeal_of_eval_ne_zero {K V : Type*} [CommRing K] {C : Set V}
    {f : MvPolynomial V K} {c : V → K} (hc : ∀ i ∈ C, c i = 0) (hf : MvPolynomial.eval c f ≠ 0) :
    f ∉ coordVarIdeal K C := by
  intro hmem
  have hle : coordVarIdeal K C ≤ RingHom.ker (MvPolynomial.eval c) := by
    rw [coordVarIdeal_def, Ideal.span_le]
    rintro _ ⟨i, hi, rfl⟩
    simp [hc i hi]
  exact hf (hle hmem)

private lemma isSMulRegular_quotient_of_isPPrimary {R : Type*} [CommRing R] {Q P : Ideal R}
    (hQ : Q.IsPPrimary P) {f : R} (hf : f ∉ P) : IsSMulRegular (R ⧸ Q) f := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  rw [smul_eq_mul, mul_comm] at hx
  exact (hQ.mem_or_mem hx).resolve_right hf

private lemma isSMulRegular_quotient_inf {R : Type*} [CommRing R] {I J : Ideal R} {f : R}
    (hI : IsSMulRegular (R ⧸ I) f) (hJ : IsSMulRegular (R ⧸ J) f) :
    IsSMulRegular (R ⧸ (I ⊓ J)) f := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hI hJ ⊢
  intro x hx
  exact ⟨hI x hx.1, hJ x hx.2⟩

private lemma isSMulRegular_quotient_finsetInf {R ι : Type*} [CommRing R] {s : Finset ι}
    {g : ι → Ideal R} {f : R} (h : ∀ i ∈ s, IsSMulRegular (R ⧸ g i) f) :
    IsSMulRegular (R ⧸ s.inf g) f := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro x hx
  rw [Submodule.mem_finsetInf] at hx ⊢
  intro i hi
  have hi' := h i hi
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at hi'
  exact hi' x (hx i hi)

open scoped Pointwise in
private lemma isWeaklyRegular_pair_of_surjective {S T : Type*} [CommRing S] [CommRing T]
    {I : Ideal S} {r₁ r₂ : S} (φ : S →+* T) (hsurj : Function.Surjective φ)
    (hker : RingHom.ker φ = Ideal.span ({r₁} : Set S))
    (h1 : IsSMulRegular (S ⧸ I) r₁)
    (h2 : IsSMulRegular (T ⧸ I.map φ) (φ r₂)) :
    RingTheory.Sequence.IsWeaklyRegular (S ⧸ I) [r₁, r₂] := by
  have hmk_smul : ∀ a b : S, a • Ideal.Quotient.mk I b = Ideal.Quotient.mk I (a * b) := fun a b ↦ by
    rw [Algebra.smul_def, Ideal.Quotient.algebraMap_eq, ← map_mul]
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff]
  refine ⟨h1, fun a b hab ↦ ?_⟩
  rcases Submodule.Quotient.mk_surjective _ a with ⟨a', rfl⟩
  rcases Submodule.Quotient.mk_surjective _ b with ⟨b', rfl⟩
  rcases Ideal.Quotient.mk_surjective a' with ⟨x, rfl⟩
  rcases Ideal.Quotient.mk_surjective b' with ⟨y, rfl⟩
  dsimp only at hab
  have hsub : Submodule.Quotient.mk (p := r₁ • (⊤ : Submodule S (S ⧸ I)))
      (Ideal.Quotient.mk I (r₂ * (x - y))) = 0 := by
    have h0 : r₂ • (Submodule.Quotient.mk (p := r₁ • (⊤ : Submodule S (S ⧸ I)))
        (Ideal.Quotient.mk I x) - Submodule.Quotient.mk (Ideal.Quotient.mk I y)) = 0 := by
      rw [smul_sub, hab, sub_self]
    simpa [← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_smul, ← map_sub, hmk_smul] using h0
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hsub
  rcases hsub with ⟨z', -, hz'⟩
  rcases Ideal.Quotient.mk_surjective z' with ⟨z, rfl⟩
  have hmemI : r₂ * (x - y) - r₁ * z ∈ I := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hmk_smul]; exact hz'.symm
  have hφr₁ : φ r₁ = 0 := show r₁ ∈ RingHom.ker φ by rw [hker]; exact Ideal.subset_span rfl
  have hφmul : φ r₂ • φ (x - y) ∈ I.map φ := by
    have hmap := Ideal.mem_map_of_mem φ hmemI
    rw [map_sub, map_mul, map_mul, hφr₁, zero_mul, sub_zero] at hmap
    simpa [smul_eq_mul] using hmap
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem] at h2
  obtain ⟨u, huI, huφ⟩ := (Ideal.mem_map_iff_of_surjective φ hsurj).mp (h2 (φ (x - y)) hφmul)
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp (show x - y - u ∈ Ideal.span ({r₁} : Set S) by
    rw [← hker]; change φ (x - y - u) = 0; rw [map_sub, huφ, sub_self])
  rw [Submodule.Quotient.eq, Submodule.mem_smul_pointwise_iff_exists]
  refine ⟨Ideal.Quotient.mk I t, trivial, ?_⟩
  rw [← map_sub, hmk_smul]
  exact Ideal.Quotient.eq.mpr
    ((show r₁ * t - (x - y) = -u by linear_combination -ht) ▸ Submodule.neg_mem I huI)

private lemma not_exists_unicycle_partition_of_card_lt_three {V : Type*} [Finite V] [Nonempty V]
    (hcard : Nat.card V < 3) {D : Digraph V} {w : V → ℕ} :
    ¬ ∃ s : Finset D.Subgraph,
      (∀ H ∈ s, IsUnicycleOrientedSubgraph D w H) ∧
      (s : Set D.Subgraph).Pairwise (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
      (⋃ H ∈ s, H.verts) = Set.univ := by
  rintro ⟨s, hs_uni, _, hs_union⟩
  obtain ⟨v₀⟩ := ‹Nonempty V›
  obtain ⟨H, hHs, _⟩ := Set.mem_iUnion₂.mp (hs_union.symm ▸ Set.mem_univ v₀)
  have hH := (isUnicycleOriented_iff _ _).mp
    ((isUnicycleOrientedSubgraph_iff _ _ _).mp (hs_uni H hHs))
  obtain ⟨E, hE, _⟩ := hH.2.1
  have h3 := (hH.2.2.1 E hE).1.three_le_ncard
  have hle1 : Nat.card (cycleSubgraphOfEdgeSet H.coe E).verts ≤ Nat.card H.verts :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  have hle2 : Nat.card H.verts ≤ Nat.card V :=
    Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
  omega

private lemma monomial_mem_of_le {V K : Type*} [CommRing K] {I : Ideal (MvPolynomial V K)}
    {α m : V →₀ ℕ} (hle : α ≤ m) (hα : monomial α (1 : K) ∈ I) (c : K) :
    monomial m c ∈ I := by
  have h : monomial m c = monomial (m - α) c * monomial α 1 := by
    rw [monomial_mul_monomial, mul_one, tsub_add_cancel_of_le hle]
  rw [h]
  exact I.mul_mem_left _ hα

private lemma X_pow_mem_purePowerIdeal (K : Type*) [CommSemiring K] {V : Type*} (a : V →₀ ℕ)
    (i : V) (hi : a i ≠ 0) : X (R := K) i ^ a i ∈ purePowerIdeal K a := by
  rw [purePowerIdeal_def]
  exact Ideal.subset_span ⟨i, Finsupp.mem_support_iff.mpr hi, rfl⟩

private lemma isSMulRegular_purePowerIdeal_of_single (K : Type*) [Field K] {V : Type*}
    [DecidableEq V] (a : V →₀ ℕ) (v : V) (hv : a v = 0) {f : MvPolynomial V K}
    (hf : MvPolynomial.eval (Pi.single v (1 : K)) f ≠ 0) :
    IsSMulRegular (MvPolynomial V K ⧸ purePowerIdeal K a) f := by
  refine isSMulRegular_quotient_of_isPPrimary (isPPrimary_purePowerIdeal K a) ?_
  refine notMem_coordVarIdeal_of_eval_ne_zero (c := Pi.single v (1 : K)) (fun i hi ↦ ?_) hf
  exact Pi.single_eq_of_ne (by rintro rfl; exact Finsupp.mem_support_iff.mp hi hv) 1

private lemma ker_eq_span_of_section {K V W : Type*} [CommRing K] {r : MvPolynomial V K}
    (φ : MvPolynomial V K →ₐ[K] MvPolynomial W K)
    (ψ : MvPolynomial W K →ₐ[K] MvPolynomial V K)
    (hr : φ r = 0)
    (hsec : ∀ i : V, Ideal.Quotient.mk (Ideal.span ({r} : Set (MvPolynomial V K))) (ψ (φ (X i))) =
      Ideal.Quotient.mk (Ideal.span ({r} : Set (MvPolynomial V K))) (X i)) :
    RingHom.ker φ.toRingHom = Ideal.span ({r} : Set (MvPolynomial V K)) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hcomp :
        (Ideal.Quotient.mkₐ K (Ideal.span ({r} : Set (MvPolynomial V K)))).comp (ψ.comp φ) =
          Ideal.Quotient.mkₐ K (Ideal.span ({r} : Set (MvPolynomial V K))) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact hsec i
    have hmk : Ideal.Quotient.mk (Ideal.span ({r} : Set (MvPolynomial V K))) f = 0 := by
      have h1 := AlgHom.congr_fun hcomp f
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at h1
      rw [← h1, show φ f = 0 from hf, map_zero, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mp hmk
  · rw [Ideal.span_le]
    rintro _ rfl
    exact hr

end PrivateHelpers

/-! ### Section 1: Definition 5.1 and Remark 5.2 -/

section DefinitionAndRadical

/-- **Definition 5.1**: A weighted digraph `(D, w)` is *Cohen–Macaulay* over a field `K` if the
quotient ring `MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w` is Cohen–Macaulay. -/
def IsCohenMacaulayDigraph (K : Type*) [Field K] {V : Type*} (D : Digraph V) (w : V → ℕ) : Prop :=
  TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w)

/-- Definitional unfolding of `IsCohenMacaulayDigraph`. -/
lemma isCohenMacaulayDigraph_def (K : Type*) [Field K] {V : Type*} (D : Digraph V) (w : V → ℕ) :
    IsCohenMacaulayDigraph K D w =
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w) := by
  rfl

/-- Characterization of `IsCohenMacaulayDigraph`. -/
@[simp, grind =] theorem isCohenMacaulayDigraph_iff (K : Type*) [Field K] {V : Type*}
    {D : Digraph V} {w : V → ℕ} :
    IsCohenMacaulayDigraph K D w ↔
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w) := by
  rfl

/-- **Remark 5.2** (`\label{radical}`): Over any reduced commutative ring `R`, the radical of the
weighted edge ideal of a loopless positive-weight digraph `(D, w)` equals the edge ideal of its
underlying simple graph `D.toSimpleGraphInclusive`. -/
theorem radical_weightedEdgeIdeal_eq_edgeIdeal (R : Type*) [CommRing R] [IsReduced R]
    {V : Type*} {D : Digraph V} (hD : D.IsLoopless) {w : V → ℕ} (hw : IsPosWeight w) :
    (MvPolynomial.weightedEdgeIdeal R D w).radical = D.toSimpleGraphInclusive.edgeIdeal R := by
  refine le_antisymm ?_ ?_
  · rw [(SimpleGraph.isRadical_edgeIdeal R D.toSimpleGraphInclusive).radical_le_iff,
      weightedEdgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rw [weightedEdgeMonomial_def]
    have hwv : 1 ≤ w v := isPosWeight_iff.mp hw v
    have hpow : X (R := R) u * X v ^ w v = (X u * X v) * X v ^ (w v - 1) := by
      rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hwv]
    rw [hpow]
    have hadj : D.toSimpleGraphInclusive.Adj u v := ⟨hD.ne_of_adj huv, .inl huv⟩
    exact Ideal.mul_mem_right _ _ (SimpleGraph.mul_X_mem_edgeIdeal_of_adj R hadj)
  · rw [SimpleGraph.edgeIdeal_def, Ideal.span_le]
    rintro _ ⟨u, v, huv, rfl⟩
    rcases huv.2 with huv' | hvu'
    · refine ⟨w v, ?_⟩
      have hwv : 1 ≤ w v := isPosWeight_iff.mp hw v
      have hpow : (X (R := R) u * X v) ^ w v = X u ^ (w v - 1) * (X u * X v ^ w v) := by
        rw [mul_pow, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hwv]
      rw [hpow]
      exact Ideal.mul_mem_left _ _
        (weightedEdgeMonomial_def (R := R) w u v ▸
          weightedEdgeMonomial_mem_weightedEdgeIdeal R w huv')
    · refine ⟨w u, ?_⟩
      have hwu : 1 ≤ w u := isPosWeight_iff.mp hw u
      have hpow : (X (R := R) u * X v) ^ w u = X v ^ (w u - 1) * (X v * X u ^ w u) := by
        rw [mul_pow, mul_comm (X u ^ w u), ← mul_assoc, ← pow_succ, Nat.sub_add_cancel hwu]
      rw [hpow]
      exact Ideal.mul_mem_left _ _
        (weightedEdgeMonomial_def (R := R) w v u ▸
          weightedEdgeMonomial_mem_weightedEdgeIdeal R w hvu')

end DefinitionAndRadical

/-! ### Section 2: Proposition 5.3 — Necessary Conditions for Cohen–Macaulayness -/

section Proposition53

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Proposition 5.3**: If `MvPolynomial V K ⧸ weightedEdgeIdeal K D w` is Cohen–Macaulay for a
finite loopless positive-weight digraph `(D, w)`, then the underlying simple-graph edge ideal
`D.toSimpleGraphInclusive.edgeIdeal K` is Cohen–Macaulay and `(D, w)` has the minimal-strong
property. -/
theorem isCohenMacaulay_edgeIdeal_and_hasMinimalStrongProperty_of_isCohenMacaulay
    (K : Type*) [Field K] {V : Type*} [Finite V] {D : Digraph V} (hD : D.IsLoopless)
    {w : V → ℕ} (hw : IsPosWeight w)
    (hCM : TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w)) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ D.toSimpleGraphInclusive.edgeIdeal K) ∧
      HasMinimalStrongProperty D w := by
  have hmono := isMonomialIdeal_weightedEdgeIdeal K D w
  have hrad := radical_weightedEdgeIdeal_eq_edgeIdeal K hD hw
  have hCM_rad : TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial V K ⧸ (weightedEdgeIdeal K D w).radical) :=
    @IsMonomialIdeal.isCohenMacaulay_quotient_radical K V _ _ _ hmono hCM
  have hunm : IsUnmixedIdeal (weightedEdgeIdeal K D w) :=
    @isUnmixedIdeal_of_isCohenMacaulay_quotient K V _ _ _ hmono.isHomogeneous hCM
  exact ⟨hrad ▸ hCM_rad, ((isUnmixedIdeal_weightedEdgeIdeal_iff K hD hw).mp hunm).2⟩

end Proposition53

/-! ### Section 3: Conjecture 5.5 — Equivalence with Unmixedness Formulation -/

section Conjecture55

universe u v

/-- **Conjecture 5.5**: A finite source-normalized positive-weight oriented graph `(D, w)` has a
Cohen–Macaulay weighted edge ideal over `K` if and only if its underlying simple-graph edge ideal
is Cohen–Macaulay and `(D, w)` has the minimal-strong property. -/
def CohenMacaulayConjecture (K : Type v) [Field K] : Prop :=
  ∀ {V : Type u} [Finite V] (D : Digraph V) (w : V → ℕ),
    D.IsOriented → IsPosWeight w → IsSourceNormalized D w →
      (TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w) ↔
        TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ D.toSimpleGraphInclusive.edgeIdeal K) ∧
          HasMinimalStrongProperty D w)

/-- Definitional unfolding of `CohenMacaulayConjecture`. -/
lemma cohenMacaulayConjecture_def (K : Type v) [Field K] :
    CohenMacaulayConjecture.{u, v} K =
      ∀ {V : Type u} [Finite V] (D : Digraph V) (w : V → ℕ),
        D.IsOriented → IsPosWeight w → IsSourceNormalized D w →
          (TauCeti.Ring.IsCohenMacaulay
              (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w) ↔
            TauCeti.Ring.IsCohenMacaulay
                (MvPolynomial V K ⧸ D.toSimpleGraphInclusive.edgeIdeal K) ∧
              HasMinimalStrongProperty D w) := by rfl

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- Equivalent formulation of **Conjecture 5.5**: `I(D)` is Cohen–Macaulay iff `I(D)` is unmixed
and `I(G)` is Cohen–Macaulay. -/
theorem cohenMacaulayConjecture_iff_unmixed (K : Type v) [Field K] :
    CohenMacaulayConjecture.{u, v} K ↔
      ∀ {V : Type u} [Finite V] (D : Digraph V) (w : V → ℕ),
        D.IsOriented → IsPosWeight w → IsSourceNormalized D w →
          (TauCeti.Ring.IsCohenMacaulay
              (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w) ↔
            IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K D w) ∧
              TauCeti.Ring.IsCohenMacaulay
                (MvPolynomial V K ⧸ D.toSimpleGraphInclusive.edgeIdeal K)) := by
  rw [cohenMacaulayConjecture_def]
  refine forall_congr' fun V ↦ forall_congr' fun _ ↦ forall_congr' fun D ↦
    forall_congr' fun w ↦ forall_congr' fun hD ↦ forall_congr' fun hw ↦
    forall_congr' fun _ ↦ iff_congr Iff.rfl ?_
  constructor
  · rintro ⟨hCM_G, hMS⟩
    have hunm_G : IsUnmixedIdeal (D.toSimpleGraphInclusive.edgeIdeal K) :=
      @isUnmixedIdeal_of_isCohenMacaulay_quotient K V _ _ _
        (isMonomialIdeal_edgeIdeal K D.toSimpleGraphInclusive).isHomogeneous hCM_G
    have hwc : D.toSimpleGraphInclusive.IsWellCovered :=
      (isUnmixedIdeal_edgeIdeal_iff_isWellCovered K D.toSimpleGraphInclusive).mp hunm_G
    exact ⟨(isUnmixedIdeal_weightedEdgeIdeal_iff K hD.isLoopless hw).mpr ⟨hwc, hMS⟩, hCM_G⟩
  · rintro ⟨hunm_D, hCM_G⟩
    exact ⟨hCM_G, ((isUnmixedIdeal_weightedEdgeIdeal_iff K hD.isLoopless hw).mp hunm_D).2⟩

end Conjecture55

/-! ### Section 4: Theorem 5.7 (Complete Graphs) and Erratum #1 -/

section CompleteGraphs

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Theorem 5.7**: Let `(D, w)` be a finite nonempty positive-weight oriented graph whose
underlying simple graph is complete (`⊤`). Then the following are equivalent:
1. `weightedEdgeIdeal K D w` is unmixed.
2. `MvPolynomial V K ⧸ weightedEdgeIdeal K D w` is Cohen–Macaulay.
3. `V` admits no partition into vertex sets of vertex-disjoint unicycle oriented subgraphs of
   `(D, w)` (under the repaired `2 ≤ deg_G(x)` Definition 2.11). -/
theorem isCohenMacaulay_complete_tfae (K : Type*) [Field K] {V : Type*} [Finite V] [Nonempty V]
    {D : Digraph V} (hD : D.IsOriented) {w : V → ℕ} (hw : IsPosWeight w)
    (hG : D.toSimpleGraphInclusive = ⊤) :
    List.TFAE [
      IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K D w),
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial V K ⧸ MvPolynomial.weightedEdgeIdeal K D w),
      ¬ ∃ s : Finset D.Subgraph,
        (∀ H ∈ s, IsUnicycleOrientedSubgraph D w H) ∧
        (s : Set D.Subgraph).Pairwise (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
        (⋃ H ∈ s, H.verts) = Set.univ
    ] := by
  tfae_have 1 → 3 := by
    intro hunm hpart
    have huniv : IsStrongVertexCover D w Set.univ :=
      (isStrongVertexCover_univ_iff_exists_partition hD w).mpr hpart
    exact not_isUnmixedIdeal_weightedEdgeIdeal_of_isStrongVertexCover_univ K hD.isLoopless hw
      huniv hunm
  tfae_have 3 → 2 := by
    intro hnopart
    have hnotuniv : ¬ IsStrongVertexCover D w Set.univ := fun huniv ↦
      hnopart ((isStrongVertexCover_univ_iff_exists_partition hD w).mp huniv)
    have hdepth : (1 : ℕ∞) ≤ (idealOfVars V K).depth
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ weightedEdgeIdeal K D w)) := by
      have h13 := (Ideal.one_le_depth_tfae (idealOfVars V K)
        (ModuleCat.of (MvPolynomial V K) (MvPolynomial V K ⧸ weightedEdgeIdeal K D w))).out 1 3
      rw [h13]
      intro p hp hle
      rw [associatedPrimes_weightedEdgeIdeal_eq K hD.isLoopless hw] at hp
      rcases hp with ⟨C, hC, rfl⟩
      have hCne : C ≠ Set.univ := fun hEq ↦ hnotuniv (hEq ▸ hC)
      obtain ⟨v, hv⟩ : ∃ v : V, v ∉ C := by
        by_contra h
        push Not at h
        exact hCne (Set.eq_univ_of_forall h)
      have hXv : X v ∈ coordVarIdeal K C := hle (X_mem_idealOfVars K v)
      classical
      exact notMem_coordVarIdeal_of_eval_ne_zero (c := Pi.single v (1 : K))
        (fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact hv hi) 1)
        (by simp) hXv
    have hdim : ringKrullDim (MvPolynomial V K ⧸ weightedEdgeIdeal K D w) ≤ (1 : WithBot ℕ∞) := by
      refine ringKrullDim_quotient_le_of_radical_edgeIdeal
        (hG ▸ radical_weightedEdgeIdeal_eq_edgeIdeal K hD.isLoopless hw) (d := 1) fun C hC ↦ ?_
      have hpos : 1 ≤ Nat.card V := Nat.card_pos
      rw [ncard_eq_of_isMinimalVertexCover_top hC]
      omega
    exact isCohenMacaulay_quotient_of_le_depth_of_ringKrullDim_le
      (isMonomialIdeal_weightedEdgeIdeal K D w) (weightedEdgeIdeal_ne_top K D w) (d := 1)
      (by simpa using hdepth) (by simpa using hdim)
  tfae_have 2 → 1 := by
    intro hCM
    exact @isUnmixedIdeal_of_isCohenMacaulay_quotient K V _ _ _
      (isMonomialIdeal_weightedEdgeIdeal K D w).isHomogeneous hCM
  tfae_finish

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Erratum #1 counterexample for Theorem 5.7(3)**: on the source-normalized positive-weight
4-vertex tournament `(erratumUnicycleDigraph, erratumUnicycleWeights)`, the underlying graph is
complete (`⊤`), `weightedEdgeIdeal K` is neither unmixed nor Cohen–Macaulay over any field `K`,
and yet `Fin 4` admits no partition into literal Definition 2.11(3) unicycle subgraphs. -/
theorem erratum_complete_unicycleLiteral_fin4 (K : Type*) [Field K] :
    erratumUnicycleDigraph.IsOriented ∧
    IsPosWeight erratumUnicycleWeights ∧
    IsSourceNormalized erratumUnicycleDigraph erratumUnicycleWeights ∧
    erratumUnicycleDigraph.toSimpleGraphInclusive = ⊤ ∧
    ¬ IsUnmixedIdeal
        (MvPolynomial.weightedEdgeIdeal K erratumUnicycleDigraph erratumUnicycleWeights) ∧
    ¬ TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 4) K ⧸
          MvPolynomial.weightedEdgeIdeal K erratumUnicycleDigraph erratumUnicycleWeights) ∧
    ¬ ∃ s : Finset erratumUnicycleDigraph.Subgraph,
      (∀ H ∈ s, IsUnicycleOrientedSubgraphLiteral erratumUnicycleDigraph
        erratumUnicycleWeights H) ∧
      (s : Set erratumUnicycleDigraph.Subgraph).Pairwise
        (fun H₁ H₂ ↦ Disjoint H₁.verts H₂.verts) ∧
      (⋃ H ∈ s, H.verts) = Set.univ := by
  obtain ⟨hori, hpos, hnorm, hstrong, _, hno_part⟩ := erratum_unicycleLiteral_fin4
  have htop : erratumUnicycleDigraph.toSimpleGraphInclusive = ⊤ := by
    ext u v
    fin_cases u <;> fin_cases v <;> simp [Digraph.toSimpleGraphInclusive]
  have hnot_unm : ¬ IsUnmixedIdeal
      (weightedEdgeIdeal K erratumUnicycleDigraph erratumUnicycleWeights) :=
    not_isUnmixedIdeal_weightedEdgeIdeal_of_isStrongVertexCover_univ K hori.isLoopless hpos hstrong
  have hnot_cm : ¬ TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 4) K ⧸
        weightedEdgeIdeal K erratumUnicycleDigraph erratumUnicycleWeights) := fun hCM ↦
    hnot_unm (@isUnmixedIdeal_of_isCohenMacaulay_quotient K (Fin 4) _ _ _
      (isMonomialIdeal_weightedEdgeIdeal (R := K) _ _).isHomogeneous hCM)
  exact ⟨hori, hpos, hnorm, htop, hnot_unm, hnot_cm, hno_part⟩

end CompleteGraphs

/-! ### Section 5: Proposition 5.6 (Paths) and Erratum #2 -/

section PathGraphs

private lemma purePower_pathFour_decomp (K : Type*) [Field K] {p q r : ℕ}
    (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r) :
    Ideal.span ({X (0 : Fin 3) ^ p, X 0 * X 1 ^ q, X 1 ^ q * X 2 ^ r} :
        Set (MvPolynomial (Fin 3) K)) =
      purePowerIdeal K (Finsupp.single (0 : Fin 3) p + Finsupp.single 1 q) ⊓
        purePowerIdeal K (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 2 r) := by
  let a₁ : Fin 3 →₀ ℕ := Finsupp.single 0 p + Finsupp.single 1 q
  let a₂ : Fin 3 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 r
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    have hx0p₁ : X (0 : Fin 3) ^ p ∈ purePowerIdeal K a₁ := by
      simpa [a₁] using X_pow_mem_purePowerIdeal K a₁ 0 (by simp [a₁]; omega)
    have hx1q₁ : X (1 : Fin 3) ^ q ∈ purePowerIdeal K a₁ := by
      simpa [a₁] using X_pow_mem_purePowerIdeal K a₁ 1 (by simp [a₁]; omega)
    have hx0₁₂ : X (0 : Fin 3) ∈ purePowerIdeal K a₂ := by
      simpa [a₂] using X_pow_mem_purePowerIdeal K a₂ 0 (by simp [a₂])
    have hx2r₂ : X (2 : Fin 3) ^ r ∈ purePowerIdeal K a₂ := by
      simpa [a₂] using X_pow_mem_purePowerIdeal K a₂ 2 (by simp [a₂]; omega)
    rintro _ (rfl | rfl | rfl)
    · refine ⟨hx0p₁, ?_⟩
      rw [show X (R := K) (0 : Fin 3) ^ p = X 0 * X 0 ^ (p - 1) by
        rw [← pow_succ', Nat.sub_add_cancel hp]]
      exact Ideal.mul_mem_right _ _ hx0₁₂
    · exact ⟨Ideal.mul_mem_left _ _ hx1q₁, Ideal.mul_mem_right _ _ hx0₁₂⟩
    · exact ⟨Ideal.mul_mem_right _ _ hx1q₁, Ideal.mul_mem_left _ _ hx2r₂⟩
  · intro f hf
    obtain ⟨hf₁, hf₂⟩ := Ideal.mem_inf.mp hf
    rw [mem_purePowerIdeal_iff] at hf₁ hf₂
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have h1 : p ≤ m 0 ∨ q ≤ m 1 := by
      rcases hf₁ m hm with ⟨i, hi, hle⟩; fin_cases i <;> simp_all
    have h2 : 1 ≤ m 0 ∨ r ≤ m 2 := by
      rcases hf₂ m hm with ⟨i, hi, hle⟩; fin_cases i <;> simp_all
    rcases h1 with hm0 | hm1
    · refine monomial_mem_of_le (α := Finsupp.single (0 : Fin 3) p)
        (fun i ↦ by fin_cases i <;> simp [hm0])
        (by rw [← X_pow_eq_monomial]; exact Ideal.subset_span (by simp)) _
    · rcases h2 with hm0 | hm2
      · refine monomial_mem_of_le (α := Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 q)
          (fun i ↦ by fin_cases i <;> simp [hm0, hm1]) ?_ _
        rw [show monomial (Finsupp.single (0 : Fin 3) 1 + Finsupp.single 1 q) (1 : K) =
          X 0 * X 1 ^ q by rw [X, X_pow_eq_monomial, monomial_mul_monomial, mul_one]]
        exact Ideal.subset_span (by simp)
      · refine monomial_mem_of_le (α := Finsupp.single (1 : Fin 3) q + Finsupp.single 2 r)
          (fun i ↦ by fin_cases i <;> simp [hm1, hm2]) ?_ _
        rw [show monomial (Finsupp.single (1 : Fin 3) q + Finsupp.single 2 r) (1 : K) =
          X 1 ^ q * X 2 ^ r by
          rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, mul_one]]
        exact Ideal.subset_span (by simp)

private lemma isCohenMacaulay_pathFour_of_adj_one_two (K : Type*) [Field K]
    {D : Digraph (Fin 4)} (hD : D.IsOriented) {w : Fin 4 → ℕ} (hw : IsPosWeight w)
    (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 4) (h12 : D.Adj 1 2)
    (h10 : D.Adj 1 0 → w 1 = 1) (h23 : D.Adj 2 3 → w 2 = 1) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D w) := by
  have hAdj_iff : ∀ u v : Fin 4, D.Adj u v ∨ D.Adj v u ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) := by
    intro u v
    have heq := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj u v) hG
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
      SimpleGraph.pathGraph_adj] at heq
    constructor
    · intro h
      have hne : u ≠ v := h.elim (fun h1 ↦ hD.isLoopless.ne_of_adj h1)
        (fun h2 ↦ (hD.isLoopless.ne_of_adj h2).symm)
      have hp := heq.mp ⟨hne, h⟩
      fin_cases u <;> fin_cases v <;> simp_all
    · intro h
      have hp : u.1 + 1 = v.1 ∨ v.1 + 1 = u.1 := by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      exact (heq.mpr hp).2
  have h01 : D.Adj 0 1 ∨ D.Adj 1 0 := (hAdj_iff 0 1).mpr (by simp)
  have h23_or : D.Adj 2 3 ∨ D.Adj 3 2 := (hAdj_iff 2 3).mpr (by simp)
  have hnot21 : ¬ D.Adj 2 1 := fun h ↦ hD h12 h
  have hdim :
      ringKrullDim (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D w) ≤ (2 : WithBot ℕ∞) := by
    refine ringKrullDim_quotient_le_of_radical_edgeIdeal
      (hG ▸ radical_weightedEdgeIdeal_eq_edgeIdeal K hD.isLoopless hw) (d := 2) fun C hC ↦ ?_
    have hcov := (SimpleGraph.isMinimalVertexCover_iff.mp hC).1
    obtain ⟨a, ha01, haC⟩ : ∃ a : Fin 4, a ∈ ({0, 1} : Set (Fin 4)) ∧ a ∈ C :=
      (hcov (by rw [SimpleGraph.pathGraph_adj]; decide : (SimpleGraph.pathGraph 4).Adj 0 1)).elim
        (fun h ↦ ⟨0, by simp, h⟩) (fun h ↦ ⟨1, by simp, h⟩)
    obtain ⟨b, hb23, hbC⟩ : ∃ b : Fin 4, b ∈ ({2, 3} : Set (Fin 4)) ∧ b ∈ C :=
      (hcov (by rw [SimpleGraph.pathGraph_adj]; decide : (SimpleGraph.pathGraph 4).Adj 2 3)).elim
        (fun h ↦ ⟨2, by simp, h⟩) (fun h ↦ ⟨3, by simp, h⟩)
    have hab : a ≠ b := by rcases ha01 with rfl | rfl <;> rcases hb23 with rfl | rfl <;> decide
    have hsub : ({a, b} : Set (Fin 4)) ⊆ C := by rintro x (rfl | rfl) <;> assumption
    have hcard_ge := Set.ncard_le_ncard hsub (Set.toFinite C)
    rw [Set.ncard_pair hab] at hcard_ge
    rw [Nat.card_fin]; omega
  -- Step 1: X 0 - X 1 is regular on S / I(D)
  have hreg1 : IsSMulRegular (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D w)
      (X (R := K) (0 : Fin 4) - X 1) := by
    rw [(weightedEdgeIdeal_irredundant_irred_decomp K hD.isLoopless hw).1]
    refine isSMulRegular_quotient_finsetInf fun Q hQ ↦ ?_
    rw [mem_strongCoverIdeals_iff] at hQ
    rcases hQ with ⟨C, hC, rfl⟩
    refine isSMulRegular_quotient_of_isPPrimary (isPPrimary_coverIrredIdeal K hw C) ?_
    have hnot01 : (0 : Fin 4) ∉ C ∨ (1 : Fin 4) ∉ C := by
      by_contra hboth
      push Not at hboth
      obtain ⟨h0C, h1C⟩ := hboth
      have h0L3 : (0 : Fin 4) ∈ coverL3 D C := by
        rw [mem_coverL3_iff]
        refine ⟨h0C, fun y h0y ↦ ?_, fun y hy0 ↦ ?_⟩
        · have hy := (hAdj_iff 0 y).mp (.inl h0y); fin_cases y <;> simp_all
        · have hy := (hAdj_iff y 0).mp (.inl hy0); fin_cases y <;> simp_all
      obtain ⟨y, hy0, _, hyw⟩ := (isStrongVertexCover_iff.mp hC).2 0 h0L3
      have hy1 : y = 1 := by have hy := (hAdj_iff y 0).mp (.inl hy0); fin_cases y <;> simp_all
      subst hy1
      exact (mem_heavyVertices_iff.mp hyw) (h10 hy0)
    classical
    rcases hnot01 with h0 | h1
    · exact notMem_coordVarIdeal_of_eval_ne_zero (c := Pi.single (0 : Fin 4) (1 : K))
        (fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact h0 hi) 1) (by simp)
    · exact notMem_coordVarIdeal_of_eval_ne_zero (c := Pi.single (1 : Fin 4) (1 : K))
        (fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact h1 hi) 1) (by simp)
  -- Step 2: Eliminate X 0 - X 1 via φ : K[X_0..X_3] → K[Y_0..Y_2]
  let φ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 3) K :=
    MvPolynomial.aeval ![X (0 : Fin 3), X 0, X 1, X 2]
  let ψ : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval ![X (1 : Fin 4), X 2, X 3]
  have hsurj : Function.Surjective φ.toRingHom := fun g ↦ ⟨ψ g, AlgHom.congr_fun
    (show φ.comp ψ = AlgHom.id K _ from
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [φ, ψ]) g⟩
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span ({X (0 : Fin 4) - X 1} : Set (MvPolynomial (Fin 4) K)) := by
    refine ker_eq_span_of_section φ ψ (by simp [φ]) fun i ↦ ?_
    fin_cases i
    · rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨-1, by simp [φ, ψ]⟩
    all_goals simp [φ, ψ]
  -- Identify the image ideal (weightedEdgeIdeal K D w).map φ
  classical
  let p : ℕ := if D.Adj 0 1 then 1 + w 1 else 1 + w 0
  let q : ℕ := w 2
  let r : ℕ := if D.Adj 2 3 then w 3 else 1
  have hp : 1 ≤ p := by dsimp [p]; split_ifs <;> omega
  have hq : 1 ≤ q := isPosWeight_iff.mp hw 2
  have hr : 1 ≤ r := by dsimp [r]; have := isPosWeight_iff.mp hw 3; split_ifs <;> omega
  have hmap : (weightedEdgeIdeal K D w).map φ.toRingHom =
      Ideal.span ({X (0 : Fin 3) ^ p, X 0 * X 1 ^ q, X 1 ^ q * X 2 ^ r} :
        Set (MvPolynomial (Fin 3) K)) := by
    rw [weightedEdgeIdeal_def, Ideal.map_span]
    congr 1; ext g
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
      weightedEdgeMonomial_def, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    constructor
    · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
      rcases (hAdj_iff u v).mp (.inl huv) with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inl (by simp [φ, p, huv, pow_add, pow_one])
      · have hnot01 : ¬ D.Adj 0 1 := fun h ↦ hD h huv
        exact .inl (by simp [φ, p, hnot01, pow_add, pow_one])
      · exact .inr (.inl (by simp [φ, q]))
      · exact (hnot21 huv).elim
      · have hw2 : w 2 = 1 := h23 huv
        exact .inr (.inr (by simp [φ, q, r, huv, hw2]))
      · have hnot23 : ¬ D.Adj 2 3 := fun h ↦ hD h huv
        exact .inr (.inr (by simp [φ, q, r, hnot23, mul_comm]))
    · rintro (rfl | rfl | rfl)
      · rcases h01 with h01' | h10'
        · exact ⟨X 0 * X 1 ^ w 1, ⟨0, 1, h01', rfl⟩, by simp [φ, p, h01', pow_add, pow_one]⟩
        · have hnot01 : ¬ D.Adj 0 1 := fun h ↦ hD h h10'
          exact ⟨X 1 * X 0 ^ w 0, ⟨1, 0, h10', rfl⟩, by simp [φ, p, hnot01, pow_add, pow_one]⟩
      · exact ⟨X 1 * X 2 ^ w 2, ⟨1, 2, h12, rfl⟩, by simp [φ, q]⟩
      · rcases h23_or with h23' | h32'
        · have hw2 : w 2 = 1 := h23 h23'
          exact ⟨X 2 * X 3 ^ w 3, ⟨2, 3, h23', rfl⟩, by simp [φ, q, r, h23', hw2]⟩
        · have hnot23 : ¬ D.Adj 2 3 := fun h ↦ hD h h32'
          exact ⟨X 3 * X 2 ^ w 2, ⟨3, 2, h32', rfl⟩, by simp [φ, q, r, hnot23, mul_comm]⟩
  -- Step 3: φ (X 2 - X 3) = X 1 - X 2 is regular on K[Y] / J
  have hreg2 : IsSMulRegular (MvPolynomial (Fin 3) K ⧸ (weightedEdgeIdeal K D w).map φ.toRingHom)
      (φ.toRingHom (X (2 : Fin 4) - X 3)) := by
    rw [hmap, purePower_pathFour_decomp K hp hq hr,
      show φ.toRingHom (X (2 : Fin 4) - X 3) = X (1 : Fin 3) - X 2 by simp [φ]]
    exact isSMulRegular_quotient_inf
      (isSMulRegular_purePowerIdeal_of_single K _ 2 (by simp) (by simp))
      (isSMulRegular_purePowerIdeal_of_single K _ 1 (by simp) (by simp))
  have hwr := isWeaklyRegular_pair_of_surjective φ.toRingHom hsurj hker hreg1 hreg2
  have hdepth : (2 : ℕ∞) ≤ (idealOfVars (Fin 4) K).depth (ModuleCat.of (MvPolynomial (Fin 4) K)
      (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D w)) := by
    have hlen := Ideal.length_le_depth_of_isWeaklyRegular (idealOfVars (Fin 4) K)
      (ModuleCat.of (MvPolynomial (Fin 4) K) (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D w))
      [X (0 : Fin 4) - X 1, X 2 - X 3] hwr ?_
    · simpa using hlen
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact Ideal.sub_mem _ (X_mem_idealOfVars K 0) (X_mem_idealOfVars K 1)
      · exact Ideal.sub_mem _ (X_mem_idealOfVars K 2) (X_mem_idealOfVars K 3)
  exact isCohenMacaulay_quotient_of_le_depth_of_ringKrullDim_le
    (isMonomialIdeal_weightedEdgeIdeal K D w) (weightedEdgeIdeal_ne_top K D w) hdepth hdim

private def pathFourRev : Fin 4 ≃ Fin 4 where
  toFun i := ⟨3 - i.1, by omega⟩
  invFun i := ⟨3 - i.1, by omega⟩
  left_inv i := Fin.ext (by dsimp; omega)
  right_inv i := Fin.ext (by dsimp; omega)

private lemma pathFourRev_adj (u v : Fin 4) :
    (SimpleGraph.pathGraph 4).Adj (pathFourRev u) (pathFourRev v) ↔
      (SimpleGraph.pathGraph 4).Adj u v := by
  fin_cases u <;> fin_cases v <;> simp [pathFourRev, SimpleGraph.pathGraph_adj]

private lemma isCohenMacaulay_pathFour (K : Type*) [Field K]
    {D : Digraph (Fin 4)} (hD : D.IsOriented) {w : Fin 4 → ℕ} (hw : IsPosWeight w)
    (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 4)
    (h10 : D.Adj 1 0 → w 1 = 1) (h23 : D.Adj 2 3 → w 2 = 1) :
    TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D w) := by
  have h12_or : D.Adj 1 2 ∨ D.Adj 2 1 :=
    ((congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj 1 2) hG).mpr
      (by rw [SimpleGraph.pathGraph_adj]; decide)).2
  rcases h12_or with h12 | h21
  · exact isCohenMacaulay_pathFour_of_adj_one_two K hD hw hG h12 h10 h23
  · let D' : Digraph (Fin 4) := ⟨fun u v ↦ D.Adj (pathFourRev u) (pathFourRev v)⟩
    let w' : Fin 4 → ℕ := fun i ↦ w (pathFourRev i)
    have hD' : D'.IsOriented := fun u v huv hvu ↦ hD huv hvu
    have hw' : IsPosWeight w' := isPosWeight_iff.mpr fun i ↦ isPosWeight_iff.mp hw (pathFourRev i)
    have hG' : D'.toSimpleGraphInclusive = SimpleGraph.pathGraph 4 := by
      ext u v
      have heq := congrArg (fun G : SimpleGraph (Fin 4) ↦ G.Adj (pathFourRev u) (pathFourRev v)) hG
      rw [pathFourRev_adj] at heq
      rw [← heq]
      simp [D', Digraph.toSimpleGraphInclusive, pathFourRev.injective.ne_iff]
    have hCM' : TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin 4) K ⧸ weightedEdgeIdeal K D' w') :=
      isCohenMacaulay_pathFour_of_adj_one_two K hD' hw' hG' h21 h23 h10
    let e : MvPolynomial (Fin 4) K ≃+* MvPolynomial (Fin 4) K :=
      (MvPolynomial.renameEquiv K pathFourRev).toRingEquiv
    have hmap : (weightedEdgeIdeal K D' w').map e.toRingHom = weightedEdgeIdeal K D w := by
      rw [weightedEdgeIdeal_def, weightedEdgeIdeal_def, Ideal.map_span]
      congr 1; ext g
      simp only [Set.mem_image, Set.mem_ofPred_eq, weightedEdgeMonomial_def]
      constructor
      · rintro ⟨_, ⟨u, v, huv, rfl⟩, rfl⟩
        exact ⟨pathFourRev u, pathFourRev v, huv, by simp [e, w']⟩
      · rintro ⟨u, v, huv, rfl⟩
        exact ⟨X (pathFourRev.symm u) * X (pathFourRev.symm v) ^ w' (pathFourRev.symm v),
          ⟨pathFourRev.symm u, pathFourRev.symm v, by simpa [D'] using huv, rfl⟩, by simp [e, w']⟩
    exact (Ideal.quotientEquiv (weightedEdgeIdeal K D' w') (weightedEdgeIdeal K D w) e
      hmap.symm).isCohenMacaulay_iff.mp hCM'

private lemma pathFour_end_weight_one {D : Digraph (Fin 4)} (hD : D.IsOriented) {w : Fin 4 → ℕ}
    (hnorm : IsSourceNormalized D w) (hMS : HasMinimalStrongProperty D w)
    (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph 4) (σ : Fin 4 ≃ Fin 4)
    (hσ : ∀ u v : Fin 4,
      (SimpleGraph.pathGraph 4).Adj (σ u) (σ v) ↔ (SimpleGraph.pathGraph 4).Adj u v)
    (h10 : D.Adj (σ 1) (σ 0)) : w (σ 1) = 1 := by
  have hadj : ∀ x y : Fin 4, D.Adj x y → (SimpleGraph.pathGraph 4).Adj (σ.symm x) (σ.symm y) := by
    intro x y hxy
    have h : D.toSimpleGraphInclusive.Adj x y := ⟨hD.isLoopless.ne_of_adj hxy, .inl hxy⟩
    rw [hG] at h
    exact (hσ _ _).mp (by simpa using h)
  by_contra hw1
  have hns : ¬ D.IsSource (σ 1) := fun hs ↦ hw1 (isSourceNormalized_iff.mp hnorm (σ 1) hs)
  rw [Digraph.isSource_iff] at hns; push Not at hns
  obtain ⟨u, hu1⟩ := hns
  have hu1_p : (SimpleGraph.pathGraph 4).Adj (σ.symm u) 1 := by simpa using hadj u (σ 1) hu1
  have h21 : D.Adj (σ 2) (σ 1) := by
    have hcases : σ.symm u = 0 ∨ σ.symm u = 2 := by
      generalize σ.symm u = z at hu1_p; fin_cases z <;> simp_all [SimpleGraph.pathGraph_adj]
    rcases hcases with h0 | h2
    · exact (hD h10 ((show u = σ 0 by simpa using congrArg σ h0) ▸ hu1)).elim
    · exact (show u = σ 2 by simpa using congrArg σ h2) ▸ hu1
  let C : Set (Fin 4) := {σ 0, σ 1, σ 3}
  have hmemC : ∀ x : Fin 4, σ x ∈ C ↔ x = 0 ∨ x = 1 ∨ x = 3 := fun x ↦ by
    simp [C, σ.injective.eq_iff]
  have hCcov : IsVertexCover D C := by
    rw [isVertexCover_iff]
    intro a b hab
    have hp := hadj a b hab
    rw [← σ.apply_symm_apply a, ← σ.apply_symm_apply b, hmemC, hmemC]
    generalize σ.symm a = i at hp; generalize σ.symm b = j at hp
    fin_cases i <;> fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
  have h0L3 : σ 0 ∈ coverL3 D C := by
    rw [mem_coverL3_iff]
    refine ⟨by simp [C], fun y h0y ↦ ?_, fun y hy0 ↦ ?_⟩
    · have hp : (SimpleGraph.pathGraph 4).Adj 0 (σ.symm y) := by simpa using hadj (σ 0) y h0y
      rw [← σ.apply_symm_apply y, hmemC]
      generalize σ.symm y = j at hp; fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
    · have hp : (SimpleGraph.pathGraph 4).Adj (σ.symm y) 0 := by simpa using hadj y (σ 0) hy0
      rw [← σ.apply_symm_apply y, hmemC]
      generalize σ.symm y = j at hp; fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
  have h1L2 : σ 1 ∈ coverL2 D C := by
    rw [mem_coverL2_iff]
    refine ⟨by simp [C], fun y h1y ↦ ?_, σ 2, h21, by rw [hmemC]; decide⟩
    have hp : (SimpleGraph.pathGraph 4).Adj 1 (σ.symm y) := by simpa using hadj (σ 1) y h1y
    have hy0 : σ.symm y = 0 ∨ σ.symm y = 2 := by
      generalize σ.symm y = j at hp; fin_cases j <;> simp_all [SimpleGraph.pathGraph_adj]
    rcases hy0 with h0 | h2
    · rw [← σ.apply_symm_apply y, h0]; simp [C]
    · exact (hD h21 ((show y = σ 2 by simpa using congrArg σ h2) ▸ h1y)).elim
  have hCstrong : IsStrongVertexCover D w C := by
    rw [isStrongVertexCover_iff]
    refine ⟨hCcov, fun x hx ↦ ?_⟩
    have hx0 : x = σ 0 := by
      rw [mem_coverL3_iff] at hx; rcases hx with ⟨hxC, hout, hin⟩
      have hi : σ.symm x = 0 := by
        rcases (hmemC (σ.symm x)).mp (by simpa using hxC) with h0 | h1 | h3
        · exact h0
        · exact absurd (hin (σ 2) ((show x = σ 1 by simpa using congrArg σ h1) ▸ h21))
            (by rw [hmemC]; decide)
        · have hx3 : x = σ 3 := by simpa using congrArg σ h3
          rcases (hG ▸ (hσ 2 3).mpr (by rw [SimpleGraph.pathGraph_adj]; decide) :
              D.toSimpleGraphInclusive.Adj (σ 2) (σ 3)).2 with
            h23' | h32'
          · exact absurd (hin (σ 2) (hx3 ▸ h23')) (by rw [hmemC]; decide)
          · exact absurd (hout (σ 2) (hx3 ▸ h32')) (by rw [hmemC]; decide)
      simpa using congrArg σ hi
    subst hx0
    exact ⟨σ 1, h10, .inl h1L2, mem_heavyVertices_iff.mpr hw1⟩
  have hemp := (hasMinimalStrongProperty_iff_coverL3_empty hD.isLoopless).mp hMS C hCstrong
  rw [hemp] at h0L3; exact h0L3

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Proposition 5.6** (`\label{prop-path}`, repaired for `2 ≤ k`): Let `(D, w)` be a
source-normalized positive-weight oriented graph on `Fin k` (`2 ≤ k`) whose underlying simple graph
is the path `SimpleGraph.pathGraph k`. Then the following are equivalent:
1. `MvPolynomial (Fin k) K ⧸ weightedEdgeIdeal K D w` is Cohen–Macaulay.
2. `weightedEdgeIdeal K D w` is unmixed.
3. Either `k = 2`, or `k = 4` and `(D.Adj 1 0 → w 1 = 1) ∧ (D.Adj 2 3 → w 2 = 1)`. -/
theorem isCohenMacaulay_path_tfae (K : Type*) [Field K] {k : ℕ} (hk : 2 ≤ k)
    {D : Digraph (Fin k)} (hD : D.IsOriented) {w : Fin k → ℕ} (hw : IsPosWeight w)
    (hnorm : IsSourceNormalized D w) (hG : D.toSimpleGraphInclusive = SimpleGraph.pathGraph k) :
    List.TFAE [
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin k) K ⧸ MvPolynomial.weightedEdgeIdeal K D w),
      IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K D w),
      k = 2 ∨ (∃ hk4 : k = 4,
        (D.Adj ⟨1, by omega⟩ ⟨0, by omega⟩ → w ⟨1, by omega⟩ = 1) ∧
        (D.Adj ⟨2, by omega⟩ ⟨3, by omega⟩ → w ⟨2, by omega⟩ = 1))
    ] := by
  tfae_have 1 → 2 := fun hCM ↦
    @isUnmixedIdeal_of_isCohenMacaulay_quotient K (Fin k) _ _ _
      (isMonomialIdeal_weightedEdgeIdeal K D w).isHomogeneous hCM
  tfae_have 2 → 3 := by
    intro hunm
    obtain ⟨hwc, hMS⟩ := (isUnmixedIdeal_weightedEdgeIdeal_iff K hD.isLoopless hw).mp hunm
    rw [hG, isWellCovered_pathGraph_iff hk] at hwc
    rcases hwc with rfl | rfl
    · exact .inl rfl
    · exact .inr ⟨rfl,
        fun h10 ↦ pathFour_end_weight_one hD hnorm hMS hG (Equiv.refl _) (fun _ _ ↦ Iff.rfl) h10,
        fun h23 ↦ pathFour_end_weight_one hD hnorm hMS hG pathFourRev pathFourRev_adj h23⟩
  tfae_have 3 → 1 := by
    rintro (rfl | ⟨rfl, h10, h23⟩)
    · have htop : D.toSimpleGraphInclusive = ⊤ := hG.trans SimpleGraph.pathGraph_two_eq_top
      exact ((isCohenMacaulay_complete_tfae K hD hw htop).out 3 2).mp
        (not_exists_unicycle_partition_of_card_lt_three (by simp))
    · exact isCohenMacaulay_pathFour K hD hw hG h10 h23
  tfae_finish

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Erratum #2 counterexample**: at `k = 1`, the 1-vertex path `(⊥, fun _ ↦ 1)` is oriented,
positive-weight, source-normalized, has underlying graph `SimpleGraph.pathGraph 1`, and has both a
Cohen–Macaulay and unmixed weighted edge ideal over every field `K`, yet `1 ∉ {2, 4}`. -/
theorem erratum_path_one_counterexample (K : Type*) [Field K] :
    let D : Digraph (Fin 1) := ⊥
    let w : Fin 1 → ℕ := fun _ ↦ 1
    D.IsOriented ∧ IsPosWeight w ∧ IsSourceNormalized D w ∧
      D.toSimpleGraphInclusive = SimpleGraph.pathGraph 1 ∧
      TauCeti.Ring.IsCohenMacaulay (MvPolynomial (Fin 1) K ⧸ MvPolynomial.weightedEdgeIdeal K D w) ∧
      IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K D w) ∧
      (1 : ℕ) ≠ 2 ∧ (1 : ℕ) ≠ 4 := by
  dsimp only
  have hori : (⊥ : Digraph (Fin 1)).IsOriented := fun _ _ h _ ↦ h
  have hpos : IsPosWeight (fun _ : Fin 1 ↦ 1) := isPosWeight_iff.mpr fun _ ↦ le_rfl
  have hnorm : IsSourceNormalized (⊥ : Digraph (Fin 1)) (fun _ ↦ 1) :=
    isSourceNormalized_iff.mpr fun _ _ ↦ rfl
  have hG : (⊥ : Digraph (Fin 1)).toSimpleGraphInclusive = SimpleGraph.pathGraph 1 := by
    ext u v; fin_cases u; fin_cases v; simp [Digraph.toSimpleGraphInclusive]
  have htop : (⊥ : Digraph (Fin 1)).toSimpleGraphInclusive = ⊤ := by
    ext u v; fin_cases u; fin_cases v; simp [Digraph.toSimpleGraphInclusive]
  have hCM : TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 1) K ⧸ weightedEdgeIdeal K (⊥ : Digraph (Fin 1)) (fun _ ↦ 1)) := by
    have h32 := (isCohenMacaulay_complete_tfae K hori hpos htop).out 3 2
    exact h32.mp (not_exists_unicycle_partition_of_card_lt_three (by simp))
  have hunm : IsUnmixedIdeal (weightedEdgeIdeal K (⊥ : Digraph (Fin 1)) (fun _ ↦ 1)) :=
    @isUnmixedIdeal_of_isCohenMacaulay_quotient K (Fin 1) _ _ _
      (isMonomialIdeal_weightedEdgeIdeal K _ _).isHomogeneous hCM
  exact ⟨hori, hpos, hnorm, hG, hCM, hunm, by decide, by decide⟩

end PathGraphs

/-! ### Section 6: Example 5.4 — Mixed Weighted Edge Ideals with Cohen–Macaulay Underlying Graphs -/

section Example54

/-- **Example 5.4 (Example 3.13, mixedness)**: Over every field `K`, the weighted edge ideal of
`(example1Digraph, example1Weights)` is not unmixed. -/
theorem not_isUnmixedIdeal_example1 (K : Type*) [Field K] :
    ¬ IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K example1Digraph example1Weights) := by
  have huniv : IsStrongVertexCover example1Digraph example1Weights Set.univ :=
    (idealOfVars_mem_associatedPrimes_weightedEdgeIdeal_iff K example1_isOriented.isLoopless
      example1_isPosWeight).mp (example1_idealOfVars_mem_associatedPrimes K).1
  exact not_isUnmixedIdeal_weightedEdgeIdeal_of_isStrongVertexCover_univ K
    example1_isOriented.isLoopless example1_isPosWeight huniv

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Example 5.4 (Example 3.13, non-Cohen–Macaulayness)**: Over every field `K`, the weighted
edge ideal of `(example1Digraph, example1Weights)` is not Cohen–Macaulay. -/
theorem not_isCohenMacaulay_example1 (K : Type*) [Field K] :
    ¬ TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 5) K ⧸
          MvPolynomial.weightedEdgeIdeal K example1Digraph example1Weights) := fun hCM ↦
  not_isUnmixedIdeal_example1 K
    (@isUnmixedIdeal_of_isCohenMacaulay_quotient K (Fin 5) _ _ _
      (isMonomialIdeal_weightedEdgeIdeal K _ _).isHomogeneous hCM)

private lemma purePower_example1_decomp (K : Type*) [Field K] :
    Ideal.span ({X (0 : Fin 4) ^ 2, X 0 * X 1, X 1 * X 2, X 1 * X 3, X 2 * X 3} :
        Set (MvPolynomial (Fin 4) K)) =
      purePowerIdeal K (Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 1 + Finsupp.single 2 1) ⊓
        purePowerIdeal K (Finsupp.single (0 : Fin 4) 2 + Finsupp.single 1 1 + Finsupp.single 3 1) ⊓
        purePowerIdeal K
          (Finsupp.single (0 : Fin 4) 1 + Finsupp.single 2 1 + Finsupp.single 3 1) := by
  let a₁ : Fin 4 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 2 1
  let a₂ : Fin 4 →₀ ℕ := Finsupp.single 0 2 + Finsupp.single 1 1 + Finsupp.single 3 1
  let a₃ : Fin 4 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 2 1 + Finsupp.single 3 1
  refine le_antisymm ?_ ?_
  · rw [Ideal.span_le]
    have hx1 : ∀ (a : Fin 4 →₀ ℕ) (i : Fin 4), a i = 1 → X (R := K) i ∈ purePowerIdeal K a :=
      fun a i h ↦ by simpa [h] using X_pow_mem_purePowerIdeal K a i (by omega)
    have hx2 : ∀ (a : Fin 4 →₀ ℕ) (i : Fin 4), a i = 2 → X (R := K) i ^ 2 ∈ purePowerIdeal K a :=
      fun a i h ↦ h ▸ X_pow_mem_purePowerIdeal K a i (by omega)
    rintro _ (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨⟨hx2 a₁ 0 (by simp [a₁]), hx2 a₂ 0 (by simp [a₂])⟩,
        by rw [sq]; exact Ideal.mul_mem_right _ _ (hx1 a₃ 0 (by simp [a₃]))⟩
    · exact ⟨⟨Ideal.mul_mem_left _ _ (hx1 a₁ 1 (by simp [a₁])),
        Ideal.mul_mem_left _ _ (hx1 a₂ 1 (by simp [a₂]))⟩,
        Ideal.mul_mem_right _ _ (hx1 a₃ 0 (by simp [a₃]))⟩
    · exact ⟨⟨Ideal.mul_mem_right _ _ (hx1 a₁ 1 (by simp [a₁])),
        Ideal.mul_mem_right _ _ (hx1 a₂ 1 (by simp [a₂]))⟩,
        Ideal.mul_mem_left _ _ (hx1 a₃ 2 (by simp [a₃]))⟩
    · exact ⟨⟨Ideal.mul_mem_right _ _ (hx1 a₁ 1 (by simp [a₁])),
        Ideal.mul_mem_right _ _ (hx1 a₂ 1 (by simp [a₂]))⟩,
        Ideal.mul_mem_left _ _ (hx1 a₃ 3 (by simp [a₃]))⟩
    · exact ⟨⟨Ideal.mul_mem_right _ _ (hx1 a₁ 2 (by simp [a₁])),
        Ideal.mul_mem_left _ _ (hx1 a₂ 3 (by simp [a₂]))⟩,
        Ideal.mul_mem_right _ _ (hx1 a₃ 2 (by simp [a₃]))⟩
  · intro f hf
    obtain ⟨hf₁₂, hf₃⟩ := Ideal.mem_inf.mp hf
    obtain ⟨hf₁, hf₂⟩ := Ideal.mem_inf.mp hf₁₂
    rw [mem_purePowerIdeal_iff] at hf₁ hf₂ hf₃
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have h1 : 2 ≤ m 0 ∨ 1 ≤ m 1 ∨ 1 ≤ m 2 := by
      rcases hf₁ m hm with ⟨i, hi, hle⟩; fin_cases i <;> simp_all
    have h2 : 2 ≤ m 0 ∨ 1 ≤ m 1 ∨ 1 ≤ m 3 := by
      rcases hf₂ m hm with ⟨i, hi, hle⟩; fin_cases i <;> simp_all
    have h3 : 1 ≤ m 0 ∨ 1 ≤ m 2 ∨ 1 ≤ m 3 := by
      rcases hf₃ m hm with ⟨i, hi, hle⟩; fin_cases i <;> simp_all
    have hcase : 2 ≤ m 0 ∨ (1 ≤ m 0 ∧ 1 ≤ m 1) ∨ (1 ≤ m 1 ∧ 1 ≤ m 2) ∨
        (1 ≤ m 1 ∧ 1 ≤ m 3) ∨ (1 ≤ m 2 ∧ 1 ≤ m 3) := by omega
    have hspan_pair : ∀ (i j : Fin 4), X i * X j ∈
        Ideal.span ({X (0 : Fin 4) ^ 2, X 0 * X 1, X 1 * X 2, X 1 * X 3, X 2 * X 3} :
          Set (MvPolynomial (Fin 4) K)) →
        monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : K) ∈
          Ideal.span ({X (0 : Fin 4) ^ 2, X 0 * X 1, X 1 * X 2, X 1 * X 3, X 2 * X 3} :
            Set (MvPolynomial (Fin 4) K)) := fun i j hij ↦ by
      rwa [show monomial (Finsupp.single i 1 + Finsupp.single j 1) (1 : K) = X i * X j by
        simp [X, monomial_mul_monomial]]
    rcases hcase with h00 | ⟨h0, h1'⟩ | ⟨h1', h2'⟩ | ⟨h1', h3'⟩ | ⟨h2', h3'⟩
    · refine monomial_mem_of_le (α := Finsupp.single (0 : Fin 4) 2) (fun i ↦ ?_) ?_ _
      · fin_cases i <;> simp [h00]
      · rw [← X_pow_eq_monomial]; exact Ideal.subset_span (by simp)
    · refine monomial_mem_of_le (fun i ↦ ?_) (hspan_pair 0 1 (Ideal.subset_span (by simp))) _
      fin_cases i <;> simp [h0, h1']
    · refine monomial_mem_of_le (fun i ↦ ?_) (hspan_pair 1 2 (Ideal.subset_span (by simp))) _
      fin_cases i <;> simp [h1', h2']
    · refine monomial_mem_of_le (fun i ↦ ?_) (hspan_pair 1 3 (Ideal.subset_span (by simp))) _
      fin_cases i <;> simp [h1', h3']
    · refine monomial_mem_of_le (fun i ↦ ?_) (hspan_pair 2 3 (Ideal.subset_span (by simp))) _
      fin_cases i <;> simp [h2', h3']

/-- **Example 5.4 (Example 3.13, Cohen–Macaulayness of `I(G)`)**: Over every field `K`, the
edge ideal of the underlying simple graph of `example1Digraph` is Cohen–Macaulay. -/
theorem isCohenMacaulay_edgeIdeal_example1 (K : Type*) [Field K] :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 5) K ⧸ example1Digraph.toSimpleGraphInclusive.edgeIdeal K) := by
  let G₁ := example1Digraph.toSimpleGraphInclusive
  have hG₁_adj : ∀ u v : Fin 5, G₁.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) ∨
        (u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2) ∨ (u = 2 ∧ v = 4) ∨ (u = 4 ∧ v = 2) ∨
        (u = 3 ∧ v = 4) ∨ (u = 4 ∧ v = 3) := by
    intro u v; fin_cases u <;> fin_cases v <;> simp [G₁, Digraph.toSimpleGraphInclusive]
  -- Krull dimension ≤ 2: every vertex cover of G₁ has cardinality ≥ 3
  have hdim : ringKrullDim (MvPolynomial (Fin 5) K ⧸ G₁.edgeIdeal K) ≤ (2 : WithBot ℕ∞) := by
    refine ringKrullDim_quotient_le_of_radical_edgeIdeal
      (SimpleGraph.radical_edgeIdeal K G₁) (d := 2) fun C hC ↦ ?_
    have hcov := (SimpleGraph.isMinimalVertexCover_iff.mp hC).1
    have h01 : (0 : Fin 5) ∈ C ∨ (1 : Fin 5) ∈ C := hcov ((hG₁_adj 0 1).mpr (by simp))
    have h23 : (2 : Fin 5) ∈ C ∨ (3 : Fin 5) ∈ C := hcov ((hG₁_adj 2 3).mpr (by simp))
    have h24 : (2 : Fin 5) ∈ C ∨ (4 : Fin 5) ∈ C := hcov ((hG₁_adj 2 4).mpr (by simp))
    have h34 : (3 : Fin 5) ∈ C ∨ (4 : Fin 5) ∈ C := hcov ((hG₁_adj 3 4).mpr (by simp))
    obtain ⟨a, b, ha3, hb3, hab, haC, hbC⟩ :
        ∃ a b : Fin 5, a ∈ ({2, 3, 4} : Set (Fin 5)) ∧ b ∈ ({2, 3, 4} : Set (Fin 5)) ∧
          a ≠ b ∧ a ∈ C ∧ b ∈ C := by
      rcases h23 with h2 | h3
      · exact h34.elim (fun h3 ↦ ⟨2, 3, by simp, by simp, by decide, h2, h3⟩)
          (fun h4 ↦ ⟨2, 4, by simp, by simp, by decide, h2, h4⟩)
      · exact h24.elim (fun h2 ↦ ⟨2, 3, by simp, by simp, by decide, h2, h3⟩)
          (fun h4 ↦ ⟨3, 4, by simp, by simp, by decide, h3, h4⟩)
    obtain ⟨c, hc01, hcC⟩ : ∃ c : Fin 5, c ∈ ({0, 1} : Set (Fin 5)) ∧ c ∈ C :=
      h01.elim (fun h ↦ ⟨0, by simp, h⟩) (fun h ↦ ⟨1, by simp, h⟩)
    have hca : c ≠ a := by rcases hc01 with rfl | rfl <;> rcases ha3 with rfl | rfl | rfl <;> decide
    have hcb : c ≠ b := by rcases hc01 with rfl | rfl <;> rcases hb3 with rfl | rfl | rfl <;> decide
    have hsub : ({c, a, b} : Set (Fin 5)) ⊆ C := by rintro x (rfl | rfl | rfl) <;> assumption
    have hle := Set.ncard_le_ncard hsub (Set.toFinite C)
    rw [Set.ncard_insert_of_notMem (by simp [hca, hcb]), Set.ncard_pair hab] at hle
    rw [Nat.card_fin]; omega
  -- Step 1: X 0 + X 1 is regular on K[X] / I(G₁)
  have hreg1 : IsSMulRegular (MvPolynomial (Fin 5) K ⧸ G₁.edgeIdeal K)
      (X (R := K) (0 : Fin 5) + X 1) := by
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
    intro f hf
    rw [SimpleGraph.edgeIdeal_eq_iInf_span_X_isVertexCover, Ideal.mem_iInf] at hf ⊢
    intro C; rw [Ideal.mem_iInf]; intro hC
    obtain ⟨C', hC'sub, hC'min⟩ := exists_isMinimalVertexCover_subset hC
    have hC'mem : (X (R := K) (0 : Fin 5) + X 1) • f ∈
        Ideal.span ((X : Fin 5 → MvPolynomial (Fin 5) K) '' C') :=
      Ideal.mem_iInf.mp (hf C') (SimpleGraph.isMinimalVertexCover_iff.mp hC'min).1
    rw [← coordVarIdeal_def, smul_eq_mul] at hC'mem
    have hnot01 : (0 : Fin 5) ∉ C' ∨ (1 : Fin 5) ∉ C' := by
      by_contra hboth; push Not at hboth; obtain ⟨h0C', h1C'⟩ := hboth
      obtain ⟨y, h0y, hyC'⟩ := (isMinimalVertexCover_iff_exists_notMem.mp hC'min).2 0 h0C'
      have hy1 : y = 1 := by have h := (hG₁_adj 0 y).mp h0y; fin_cases y <;> simp_all
      exact hyC' (hy1 ▸ h1C')
    have hnotmem : X (R := K) (0 : Fin 5) + X 1 ∉ coordVarIdeal K C' := by
      classical
      rcases hnot01 with h0 | h1
      · exact notMem_coordVarIdeal_of_eval_ne_zero (c := Pi.single (0 : Fin 5) (1 : K))
          (fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact h0 hi) 1) (by simp)
      · exact notMem_coordVarIdeal_of_eval_ne_zero (c := Pi.single (1 : Fin 5) (1 : K))
          (fun i hi ↦ Pi.single_eq_of_ne (by rintro rfl; exact h1 hi) 1) (by simp)
    have hfC' : f ∈ coordVarIdeal K C' :=
      ((isPrime_coordVarIdeal K C').mem_or_mem hC'mem).resolve_left hnotmem
    rw [coordVarIdeal_def] at hfC'
    exact Ideal.span_mono (Set.image_mono hC'sub) hfC'
  -- Step 2: Eliminate X 0 + X 1 via φ : K[X_0..X_4] → K[Y_0..Y_3]
  let φ : MvPolynomial (Fin 5) K →ₐ[K] MvPolynomial (Fin 4) K :=
    MvPolynomial.aeval ![-X (0 : Fin 4), X 0, X 1, X 2, X 3]
  let ψ : MvPolynomial (Fin 4) K →ₐ[K] MvPolynomial (Fin 5) K :=
    MvPolynomial.aeval ![X (1 : Fin 5), X 2, X 3, X 4]
  have hsurj : Function.Surjective φ.toRingHom := fun g ↦ ⟨ψ g, AlgHom.congr_fun
    (show φ.comp ψ = AlgHom.id K _ from
      MvPolynomial.algHom_ext fun i ↦ by fin_cases i <;> simp [φ, ψ]) g⟩
  have hker : RingHom.ker φ.toRingHom =
      Ideal.span ({X (0 : Fin 5) + X 1} : Set (MvPolynomial (Fin 5) K)) := by
    refine ker_eq_span_of_section φ ψ (by simp [φ]) fun i ↦ ?_
    fin_cases i
    · rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton.mpr ⟨-1, by simp [φ, ψ]; ring⟩
    all_goals simp [φ, ψ]
  -- Compute (G₁.edgeIdeal K).map φ
  have hmap : (G₁.edgeIdeal K).map φ.toRingHom =
      Ideal.span ({X (0 : Fin 4) ^ 2, X 0 * X 1, X 1 * X 2, X 1 * X 3, X 2 * X 3} :
        Set (MvPolynomial (Fin 4) K)) := by
    have hG₁_span : G₁.edgeIdeal K =
        Ideal.span ({X (0 : Fin 5) * X 1, X 1 * X 2, X 2 * X 3, X 2 * X 4, X 3 * X 4} :
          Set (MvPolynomial (Fin 5) K)) := by
      rw [SimpleGraph.edgeIdeal_def]; congr 1; ext m
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨u, v, huv, rfl⟩
        rcases (hG₁_adj u v).mp huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
          ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [mul_comm]
      · rintro (rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, 1, (hG₁_adj 0 1).mpr (by simp), rfl⟩
        · exact ⟨1, 2, (hG₁_adj 1 2).mpr (by simp), rfl⟩
        · exact ⟨2, 3, (hG₁_adj 2 3).mpr (by simp), rfl⟩
        · exact ⟨2, 4, (hG₁_adj 2 4).mpr (by simp), rfl⟩
        · exact ⟨3, 4, (hG₁_adj 3 4).mpr (by simp), rfl⟩
    rw [hG₁_span, Ideal.map_span]
    refine le_antisymm ?_ ?_
    · rw [Ideal.span_le]
      rintro _ ⟨_, (rfl | rfl | rfl | rfl | rfl), rfl⟩
      · rw [show φ.toRingHom (X (0 : Fin 5) * X 1) = -(X (0 : Fin 4) ^ 2) by simp [φ, sq]]
        exact Submodule.neg_mem _ (Ideal.subset_span (by simp))
      all_goals exact Ideal.subset_span (by simp [φ])
    · rw [Ideal.span_le]
      rintro _ (rfl | rfl | rfl | rfl | rfl)
      · have h0 : -(X (0 : Fin 4) ^ 2) ∈ Ideal.span (φ.toRingHom ''
            ({X (0 : Fin 5) * X 1, X 1 * X 2, X 2 * X 3, X 2 * X 4, X 3 * X 4} :
              Set (MvPolynomial (Fin 5) K))) :=
          Ideal.subset_span ⟨X 0 * X 1, by simp, by simp [φ, sq]⟩
        simpa using Submodule.neg_mem _ h0
      · exact Ideal.subset_span ⟨X 1 * X 2, by simp, by simp [φ]⟩
      · exact Ideal.subset_span ⟨X 2 * X 3, by simp, by simp [φ]⟩
      · exact Ideal.subset_span ⟨X 2 * X 4, by simp, by simp [φ]⟩
      · exact Ideal.subset_span ⟨X 3 * X 4, by simp, by simp [φ]⟩
  -- Step 3: φ (X 2 + X 3 + X 4) = Y 1 + Y 2 + Y 3 is regular on K[Y] / J
  have hreg2 : IsSMulRegular (MvPolynomial (Fin 4) K ⧸ (G₁.edgeIdeal K).map φ.toRingHom)
      (φ.toRingHom (X (2 : Fin 5) + X 3 + X 4)) := by
    rw [hmap, purePower_example1_decomp K,
      show φ.toRingHom (X (2 : Fin 5) + X 3 + X 4) = X (1 : Fin 4) + X 2 + X 3 by simp [φ]]
    exact isSMulRegular_quotient_inf
      (isSMulRegular_quotient_inf
        (isSMulRegular_purePowerIdeal_of_single K _ 3 (by simp) (by simp))
        (isSMulRegular_purePowerIdeal_of_single K _ 2 (by simp) (by simp)))
      (isSMulRegular_purePowerIdeal_of_single K _ 1 (by simp) (by simp))
  have hwr := isWeaklyRegular_pair_of_surjective φ.toRingHom hsurj hker hreg1 hreg2
  have hdepth : (2 : ℕ∞) ≤ (idealOfVars (Fin 5) K).depth
      (ModuleCat.of (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K ⧸ G₁.edgeIdeal K)) := by
    have hlen := Ideal.length_le_depth_of_isWeaklyRegular (idealOfVars (Fin 5) K)
      (ModuleCat.of (MvPolynomial (Fin 5) K) (MvPolynomial (Fin 5) K ⧸ G₁.edgeIdeal K))
      [X (0 : Fin 5) + X 1, X 2 + X 3 + X 4] hwr ?_
    · simpa using hlen
    · intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl
      · exact Ideal.add_mem _ (X_mem_idealOfVars K 0) (X_mem_idealOfVars K 1)
      · exact Ideal.add_mem _ (Ideal.add_mem _ (X_mem_idealOfVars K 2) (X_mem_idealOfVars K 3))
          (X_mem_idealOfVars K 4)
  exact isCohenMacaulay_quotient_of_le_depth_of_ringKrullDim_le
    (isMonomialIdeal_edgeIdeal K G₁) (SimpleGraph.edgeIdeal_ne_top K G₁) hdepth hdim

/-- **Example 5.4 (Example 3.14, mixedness)**: Over every field `K`, the weighted edge ideal of
`(example2Digraph, example2Weights)` is not unmixed. -/
theorem not_isUnmixedIdeal_example2 (K : Type*) [Field K] :
    ¬ IsUnmixedIdeal (MvPolynomial.weightedEdgeIdeal K example2Digraph example2Weights) := by
  intro hunm
  rw [isUnmixedIdeal_iff] at hunm
  obtain ⟨h023, h02, _, _⟩ := example2_embedded_prime K
  have hht := hunm _ h023 _ h02
  rw [height_coordVarIdeal_field, height_coordVarIdeal_field] at hht
  have hcard : ({0, 2, 3} : Set (Fin 4)).ncard = ({0, 2} : Set (Fin 4)).ncard :=
    Nat.cast_injective hht
  rw [Set.ncard_insert_of_notMem (by simp), Set.ncard_pair (by decide),
    Set.ncard_pair (by decide)] at hcard
  omega

attribute [local instance] MvPolynomial.gradedAlgebra in
/-- **Example 5.4 (Example 3.14, non-Cohen–Macaulayness)**: Over every field `K`, the weighted
edge ideal of `(example2Digraph, example2Weights)` is not Cohen–Macaulay. -/
theorem not_isCohenMacaulay_example2 (K : Type*) [Field K] :
    ¬ TauCeti.Ring.IsCohenMacaulay
        (MvPolynomial (Fin 4) K ⧸
          MvPolynomial.weightedEdgeIdeal K example2Digraph example2Weights) := fun hCM ↦
  not_isUnmixedIdeal_example2 K
    (@isUnmixedIdeal_of_isCohenMacaulay_quotient K (Fin 4) _ _ _
      (isMonomialIdeal_weightedEdgeIdeal K _ _).isHomogeneous hCM)

/-- **Example 5.4 (Example 3.14, Cohen–Macaulayness of `I(G)`)**: Over every field `K`, the
edge ideal of the underlying simple graph of `example2Digraph` (`P_4`) is Cohen–Macaulay. -/
theorem isCohenMacaulay_edgeIdeal_example2 (K : Type*) [Field K] :
    TauCeti.Ring.IsCohenMacaulay
      (MvPolynomial (Fin 4) K ⧸ example2Digraph.toSimpleGraphInclusive.edgeIdeal K) := by
  have hG : example2Digraph.toSimpleGraphInclusive = SimpleGraph.pathGraph 4 := by
    ext u v; fin_cases u <;> fin_cases v <;>
      simp [Digraph.toSimpleGraphInclusive, SimpleGraph.pathGraph_adj]
  rw [← weightedEdgeIdeal_eq_edgeIdeal_of_weight_one K example2_isOriented.isLoopless
    (fun _ _ ↦ rfl)]
  exact isCohenMacaulay_pathFour K example2_isOriented (isPosWeight_iff.mpr fun _ ↦ le_rfl) hG
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end Example54

end Papers.arxiv_1710_03785
