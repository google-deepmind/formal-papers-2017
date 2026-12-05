module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongle Jiang, "Continuous cocycle
   superrigidity for coinduced actions and relative ends", arXiv:1711.02251v3,
   https://arxiv.org/abs/1711.02251. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_02251.Defs
public import PaperLib.GroupTheory.GeometricGroupTheory.SchreierGraph
public import PaperLib.GroupTheory.GeometricHyperbolic.GroupEnds
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

import Mathlib.Algebra.Field.ZMod
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Algebraic and Geometric Relative Ends for Group Pairs

Formalization under standard Lean axioms of the algebraic (`tildeEndCount`, $\widetilde{e}(G, K)$)
and geometric (`geomEndCount`, $e(G, K)$) relative end invariants for group pairs $K \le G$ in
Yongle Jiang's *Continuous cocycle superrigidity for coinduced actions and relative ends*
(`arXiv:1711.02251v3`):

1. **Finite-index vanishing** (`geomEndCount_eq_zero_iff_finiteIndex`,
   `tildeEndCount_eq_zero_iff_finiteIndex`): vanishing of $e(G, K)$ and $\widetilde{e}(G, K)$
   characterizes finite-index subgroups.
2. **Cohomological degree-1 formula** (`tildeEndCount_eq_one_add_dimZ2_H1`): when
   $[G : K] = \infty$, $\widetilde{e}(G, K) = 1 + \dim_{\mathbb{Z}_2} H^1(G, \mathfrak{F}_K G)$.
3. **Comparison and one-ended descent** (`geomEndCount_le_tildeEndCount`,
   `geomEndCount_eq_one_of_tildeEndCount_eq_one`): $e(G, K) \le \widetilde{e}(G, K)$ and
   $\widetilde{e}(G, K) = 1 \Rightarrow e(G, K) = 1$.
4. **Finite-boundary characterization and left coset graphs** (`FiniteBoundaryQuot`,
   `endCount_eq_dimZ2_finiteBoundary`, `leftCosetGraph`,
   `leftCosetGraphIsoCosetSchreier`, `geomEndCount_eq_endCount_leftCosetGraph`,
   `geomEndCount_eq_pairEndCount`): characterization of `SimpleGraph.endCount` via $\mathbb{Z}_2$
   finite-boundary cuts modulo finitely supported functions, identification with Scott's left
   coset graph, and agreement with `Group.pairEndCount G K` for finitely generated $G$.
5. **Commensurability invariance** (`tildeEndCount_eq_of_commensurable`,
   `tildeEndCount_eq_tildeEndCount_bot_of_finite`, `tildeEndCount_eq_groupEndCount_of_finite`):
   invariance of $\widetilde{e}(G, K)$ under commensurability and reduction to $e(G)$ for finite
   $K$.
6. **Finitely generated normal subgroups** (`tildeEndCount_eq_tildeEndCount_quotient_of_normal`,
   `tildeEndCount_eq_groupEndCount_quotient_of_normal`): $\widetilde{e}(G, K) = \widetilde{e}(G/K,
   1) = e(G/K)$ when $K \trianglelefteq G$ is finitely generated.

## Source correspondence

* Section 2, Proposition 2.5 (`arXiv:1711.02251v3`, L171–L186):
  * Part (1): `geomEndCount_eq_zero_iff_finiteIndex`, `tildeEndCount_eq_zero_iff_finiteIndex`.
  * Part (2): `tildeEndCount_eq_one_add_dimZ2_H1`.
  * Part (3): `geomEndCount_le_tildeEndCount`, `geomEndCount_eq_one_of_tildeEndCount_eq_one`.
  * Part (4): `endCount_eq_dimZ2_finiteBoundary`,
    `leftCosetGraph`, `leftCosetGraphIsoCosetSchreier`,
    `geomEndCount_eq_endCount_leftCosetGraph`, `geomEndCount_eq_pairEndCount`.
  * Part (7): `tildeEndCount_eq_of_commensurable`, `tildeEndCount_eq_tildeEndCount_bot_of_finite`,
    `tildeEndCount_eq_groupEndCount_of_finite`.
  * Part (8): `tildeEndCount_eq_tildeEndCount_quotient_of_normal`,
    `tildeEndCount_eq_groupEndCount_quotient_of_normal`.
-/

public section

universe u v

open Filter Function Set

namespace Papers.arxiv_1711_02251

/-! ### 0. Auxiliary `ZMod 2` Dimension Helpers -/

section DimZ2Helpers

private lemma dimZ2_eq_zero_of_subsingleton {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Subsingleton V] : dimZ2 V = 0 := by
  rw [dimZ2_def, rank_subsingleton', map_zero]

private lemma dimZ2_one_le_of_nontrivial {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    [Nontrivial V] : 1 ≤ dimZ2 V := by
  rw [dimZ2_def, Cardinal.one_le_toENat, Cardinal.one_le_iff_pos]
  exact rank_pos_iff_nontrivial.mpr ‹_›

private lemma dimZ2_zmod2 : dimZ2 (ZMod 2) = 1 := by
  rw [dimZ2_def, Module.rank_self, map_one]

private lemma dimZ2_eq_add_of_surjective {V : Type u} {W : Type v} [AddCommGroup V]
    [Module (ZMod 2) V] [AddCommGroup W] [Module (ZMod 2) W]
    (f : V →ₗ[ZMod 2] W) (hf : Function.Surjective f) :
    dimZ2 V = dimZ2 W + dimZ2 (LinearMap.ker f) := by
  have h := LinearMap.lift_rank_eq_of_surjective (R := ZMod 2) hf
  rw [dimZ2_def, dimZ2_def, dimZ2_def,
    ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) V),
    ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) W),
    ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) (LinearMap.ker f)),
    h, map_add]

end DimZ2Helpers

/-! ### 1. Finite-Index Vanishing -/

section FiniteIndexVanishing

variable {G : Type*} [Group G] (K : Subgroup G)

private lemma kFiniteSubmodule_eq_top_of_finite_quotient [Finite (G ⧸ K)] :
    kFiniteSubmodule G K = ⊤ := by
  classical
  let _ : Fintype (G ⧸ K) := Fintype.ofFinite (G ⧸ K)
  let F : Finset G := Finset.univ.image (Quotient.out : G ⧸ K → G)
  rw [eq_top_iff]
  intro f _
  refine (mem_kFiniteSubmodule_iff K f).mpr ⟨F, fun x _ ↦ ?_⟩
  let q : G ⧸ K := (x : G ⧸ K)
  let s : G := Quotient.out q
  have hsF : s ∈ F := Finset.mem_image_of_mem _ (Finset.mem_univ q)
  have hsk : s⁻¹ * x ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' q)
  exact ⟨s, hsF, s⁻¹ * x, hsk, (mul_inv_cancel_left s x).symm⟩

private lemma constOne_notMem_kFiniteSubmodule_of_infinite [Infinite (G ⧸ K)] :
    (fun _ : G ↦ (1 : ZMod 2)) ∉ kFiniteSubmodule G K := by
  rintro ⟨F, hF⟩
  have hsur : (Set.univ : Set (G ⧸ K)) ⊆ QuotientGroup.mk '' (F : Set G) := by
    intro q _
    refine Quotient.inductionOn q fun x ↦ ?_
    obtain ⟨s, hs, k, hk, rfl⟩ := hF x one_ne_zero
    refine ⟨s, Finset.mem_coe.mpr hs, ?_⟩
    exact (QuotientGroup.eq.mpr (by simpa using hk)).symm
  have hfin : (Set.univ : Set (G ⧸ K)).Finite :=
    (F.finite_toSet.image QuotientGroup.mk).subset hsur
  exact ‹Infinite (G ⧸ K)›.not_finite (Set.finite_univ_iff.mp hfin)

private lemma cosetFiniteSubmodule_eq_top_of_finite_quotient [Finite (G ⧸ K)] :
    cosetFiniteSubmodule G K = ⊤ := by
  rw [eq_top_iff]
  intro f _
  exact (mem_cosetFiniteSubmodule_iff K f).mpr (Set.toFinite _)

private lemma constOne_notMem_cosetFiniteSubmodule_of_infinite [Infinite (G ⧸ K)] :
    (fun _ : G ⧸ K ↦ (1 : ZMod 2)) ∉ cosetFiniteSubmodule G K := by
  rw [mem_cosetFiniteSubmodule_iff]
  intro hfin
  have huniv : Function.support (fun _ : G ⧸ K ↦ (1 : ZMod 2)) = Set.univ := by
    ext q; simp
  rw [huniv] at hfin
  exact ‹Infinite (G ⧸ K)›.not_finite (Set.finite_univ_iff.mp hfin)

private def constOneKFiniteInvariant :
    (quotKFiniteRepresentation G K).invariants :=
  ⟨Submodule.Quotient.mk (fun _ : G ↦ (1 : ZMod 2)), fun g ↦ by
    change Submodule.Quotient.mk (leftMulRepresentation G g (fun _ : G ↦ (1 : ZMod 2))) = _
    rfl⟩

private lemma constOneKFiniteInvariant_ne_zero (hinf : ¬ K.FiniteIndex) :
    constOneKFiniteInvariant K ≠ 0 := by
  have : Infinite (G ⧸ K) := by
    by_contra hnot
    have : Finite (G ⧸ K) := not_infinite_iff_finite.mp hnot
    exact hinf Subgroup.finiteIndex_of_finite_quotient
  intro h0
  apply constOne_notMem_kFiniteSubmodule_of_infinite K
  exact (Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h0)

/-- When $K$ has infinite index in $G$, `tildeEndCount G K` is at least `1`. -/
theorem one_le_tildeEndCount_of_infiniteIndex (hinf : ¬ K.FiniteIndex) :
    1 ≤ tildeEndCount G K := by
  have : Nontrivial (quotKFiniteRepresentation G K).invariants :=
    ⟨⟨constOneKFiniteInvariant K, 0, constOneKFiniteInvariant_ne_zero K hinf⟩⟩
  rw [tildeEndCount_def]
  exact dimZ2_one_le_of_nontrivial

/-- When $K$ has infinite index in $G$, `geomEndCount G K` is at least `1`. -/
theorem one_le_geomEndCount_of_infiniteIndex (hinf : ¬ K.FiniteIndex) :
    1 ≤ geomEndCount G K := by
  have : Infinite (G ⧸ K) := by
    by_contra hnot
    have : Finite (G ⧸ K) := not_infinite_iff_finite.mp hnot
    exact hinf Subgroup.finiteIndex_of_finite_quotient
  let x : (quotCosetFiniteRepresentation G K).invariants :=
    ⟨Submodule.Quotient.mk (fun _ : G ⧸ K ↦ (1 : ZMod 2)), fun g ↦ by
      change Submodule.Quotient.mk (cosetMulRepresentation G K g _) = _
      rfl⟩
  have hx0 : x ≠ 0 := fun h0 ↦
    constOne_notMem_cosetFiniteSubmodule_of_infinite K
      ((Submodule.Quotient.mk_eq_zero _).mp (congrArg Subtype.val h0))
  have : Nontrivial (quotCosetFiniteRepresentation G K).invariants := ⟨⟨x, 0, hx0⟩⟩
  rw [geomEndCount_def]
  exact dimZ2_one_le_of_nontrivial

/-- The geometric relative end invariant vanishes iff $K$ has finite index in $G$. -/
theorem geomEndCount_eq_zero_iff_finiteIndex : geomEndCount G K = 0 ↔ K.FiniteIndex := by
  constructor
  · intro h0
    by_contra hinf
    have h1 := one_le_geomEndCount_of_infiniteIndex K hinf
    rw [h0] at h1
    exact absurd h1 (by decide)
  · intro hfin
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    have htop := cosetFiniteSubmodule_eq_top_of_finite_quotient K
    have : Subsingleton ((G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    rw [geomEndCount_def]
    exact dimZ2_eq_zero_of_subsingleton

/-- The algebraic relative end invariant vanishes iff $K$ has finite index in $G$. -/
theorem tildeEndCount_eq_zero_iff_finiteIndex : tildeEndCount G K = 0 ↔ K.FiniteIndex := by
  constructor
  · intro h0
    by_contra hinf
    have h1 := one_le_tildeEndCount_of_infiniteIndex K hinf
    rw [h0] at h1
    exact absurd h1 (by decide)
  · intro hfin
    have : Finite (G ⧸ K) := Subgroup.finite_quotient_of_finiteIndex
    have htop := kFiniteSubmodule_eq_top_of_finite_quotient K
    have : Subsingleton ((G → ZMod 2) ⧸ kFiniteSubmodule G K) :=
      Submodule.Quotient.subsingleton_iff.mpr htop
    rw [tildeEndCount_def]
    exact dimZ2_eq_zero_of_subsingleton

end FiniteIndexVanishing

/-! ### 2. Cohomological Formula When `[G : K] = ∞` -/

section CohomologicalFormula

-- Note: `G : Type` is forced here by `groupCohomology.H1`, which requires `G` and
-- `ZMod 2 : Type` to inhabit the same universe.
variable {G : Type} [Group G] (K : Subgroup G)

private noncomputable def almostKInvariantSubmodule : Submodule (ZMod 2) (G → ZMod 2) :=
  (quotKFiniteRepresentation G K).invariants.comap (kFiniteSubmodule G K).mkQ

private lemma mem_almostKInvariantSubmodule_iff (f : G → ZMod 2) :
    f ∈ almostKInvariantSubmodule K ↔
      ∀ g : G, leftMulRepresentation G g f - f ∈ kFiniteSubmodule G K := by
  simp only [almostKInvariantSubmodule, Submodule.mem_comap, Representation.mem_invariants,
    Submodule.mkQ_apply]
  refine forall_congr' fun g ↦ ?_
  change Submodule.Quotient.mk (leftMulRepresentation G g f) = Submodule.Quotient.mk f ↔ _
  rw [Submodule.Quotient.eq]

private noncomputable def almostKInvariantToQuot :
    almostKInvariantSubmodule K →ₗ[ZMod 2] (quotKFiniteRepresentation G K).invariants where
  toFun f := ⟨Submodule.Quotient.mk f.1, f.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma almostKInvariantToQuot_surjective :
    Function.Surjective (almostKInvariantToQuot K) := by
  rintro ⟨q, hq⟩
  obtain ⟨f, rfl⟩ := (kFiniteSubmodule G K).mkQ_surjective q
  exact ⟨⟨f, hq⟩, rfl⟩

private lemma mem_ker_almostKInvariantToQuot_iff (f : almostKInvariantSubmodule K) :
    f ∈ LinearMap.ker (almostKInvariantToQuot K) ↔ f.1 ∈ kFiniteSubmodule G K := by
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  change Submodule.Quotient.mk f.1 = 0 ↔ _
  exact Submodule.Quotient.mk_eq_zero _

private noncomputable def almostKInvariantToCocycles :
    almostKInvariantSubmodule K →ₗ[ZMod 2] groupCohomology.cocycles₁ (kFiniteRep G K) where
  toFun f :=
    let c : G → kFiniteRep G K := fun g ↦
      ⟨leftMulRepresentation G g f.1 - f.1,
        (mem_almostKInvariantSubmodule_iff K f.1).mp f.2 g⟩
    ⟨c, (groupCohomology.mem_cocycles₁_iff c).mpr fun g h ↦ by
      apply Subtype.ext
      ext x
      change f.1 ((g * h)⁻¹ * x) - f.1 x =
        (f.1 (h⁻¹ * (g⁻¹ * x)) - f.1 (g⁻¹ * x)) + (f.1 (g⁻¹ * x) - f.1 x)
      rw [mul_inv_rev, mul_assoc, sub_add_sub_cancel]⟩
  map_add' f₁ f₂ := by
    ext g
    apply Subtype.ext
    ext x
    change (f₁.1 (g⁻¹ * x) + f₂.1 (g⁻¹ * x)) - (f₁.1 x + f₂.1 x) =
      (f₁.1 (g⁻¹ * x) - f₁.1 x) + (f₂.1 (g⁻¹ * x) - f₂.1 x)
    ring
  map_smul' a f := by
    ext g
    apply Subtype.ext
    ext x
    change a * f.1 (g⁻¹ * x) - a * f.1 x = a * (f.1 (g⁻¹ * x) - f.1 x)
    ring

private noncomputable def almostKInvariantToH1 :
    almostKInvariantSubmodule K →ₗ[ZMod 2] ↥(groupCohomology.H1 (kFiniteRep G K)) :=
  (groupCohomology.H1π (kFiniteRep G K)).hom.comp (almostKInvariantToCocycles K)

private noncomputable def invariantsToH1 :
    (quotKFiniteRepresentation G K).invariants →ₗ[ZMod 2]
      ↥(groupCohomology.H1 (kFiniteRep G K)) :=
  ((LinearMap.ker (almostKInvariantToQuot K)).liftQ (almostKInvariantToH1 K) fun f hker ↦ by
      rw [mem_ker_almostKInvariantToQuot_iff] at hker
      change groupCohomology.H1π (kFiniteRep G K) (almostKInvariantToCocycles K f) = 0
      rw [groupCohomology.H1π_eq_zero_iff]
      refine ⟨(⟨f.1, hker⟩ : kFiniteRep G K), ?_⟩
      ext g
      apply Subtype.ext
      ext x
      rfl).comp
    ((almostKInvariantToQuot K).quotKerEquivOfSurjective
      (almostKInvariantToQuot_surjective K)).symm.toLinearMap

private lemma invariantsToH1_apply_mk (f : almostKInvariantSubmodule K) :
    invariantsToH1 K (almostKInvariantToQuot K f) =
      groupCohomology.H1π (kFiniteRep G K) (almostKInvariantToCocycles K f) := by
  dsimp only [invariantsToH1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearMap.quotKerEquivOfSurjective_symm_apply]
  rfl

private lemma invariantsToH1_surjective : Function.Surjective (invariantsToH1 K) := by
  intro y
  refine groupCohomology.H1_induction_on y fun c ↦ ?_
  let f : G → ZMod 2 := fun x ↦ (c x).1 x
  have hf_eq (g : G) : leftMulRepresentation G g f - f = (c g).1 := by
    ext x
    have hcoc := (groupCohomology.mem_cocycles₁_iff c).1 c.2 g (g⁻¹ * x)
    have hmul : g * (g⁻¹ * x) = x := mul_inv_cancel_left g x
    have hval := congrArg (fun z : kFiniteSubmodule G K ↦ z.1 x) hcoc
    rw [hmul] at hval
    have hadd : (c x).1 x = (c (g⁻¹ * x)).1 (g⁻¹ * x) + (c g).1 x := hval
    change (c (g⁻¹ * x)).1 (g⁻¹ * x) - (c x).1 x = (c g).1 x
    have hneg : (c (g⁻¹ * x)).1 (g⁻¹ * x) - (c x).1 x = -(c g).1 x := by
      rw [hadd]
      ring
    rw [hneg, ZModModule.neg_eq_self]
  have hf_mem : f ∈ almostKInvariantSubmodule K := by
    rw [mem_almostKInvariantSubmodule_iff]
    intro g
    rw [hf_eq g]
    exact (c g).2
  refine ⟨almostKInvariantToQuot K ⟨f, hf_mem⟩, ?_⟩
  rw [invariantsToH1_apply_mk]
  congr 1
  ext g
  apply Subtype.ext
  exact hf_eq g

private lemma ker_invariantsToH1_eq_span :
    LinearMap.ker (invariantsToH1 K) = Submodule.span (ZMod 2) {constOneKFiniteInvariant K} := by
  apply le_antisymm
  · rintro x hx
    obtain ⟨⟨f, hf⟩, rfl⟩ := almostKInvariantToQuot_surjective K x
    rw [LinearMap.mem_ker, invariantsToH1_apply_mk, groupCohomology.H1π_eq_zero_iff] at hx
    obtain ⟨h, hh⟩ := hx
    have hconst : ∀ g : G, (f - h.1) g = (f - h.1) 1 := by
      intro g
      have hgx := congrArg (fun c : G → kFiniteRep G K ↦ (c g).1 g) hh
      change h.1 (g⁻¹ * g) - h.1 g = f (g⁻¹ * g) - f g at hgx
      rw [inv_mul_cancel] at hgx
      change h.1 1 - h.1 g = f 1 - f g at hgx
      change f g - h.1 g = f 1 - h.1 1
      calc f g - h.1 g = -(f 1 - f g) + (f 1 - h.1 g) := by ring
        _ = -(h.1 1 - h.1 g) + (f 1 - h.1 g) := by rw [hgx]
        _ = f 1 - h.1 1 := by ring
    let a : ZMod 2 := (f - h.1) 1
    have hq_eq : almostKInvariantToQuot K ⟨f, hf⟩ = a • constOneKFiniteInvariant K := by
      apply Subtype.ext
      change Submodule.Quotient.mk f =
        a • (Submodule.Quotient.mk (fun _ : G ↦ (1 : ZMod 2)) :
          (G → ZMod 2) ⧸ kFiniteSubmodule G K)
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.eq]
      have hdiff : f - (a • (fun _ : G ↦ (1 : ZMod 2)) : G → ZMod 2) = h.1 := by
        ext g
        have hg := hconst g
        change f g - h.1 g = a at hg
        change f g - a * 1 = h.1 g
        rw [mul_one, ← hg]
        ring
      rw [hdiff]
      exact h.2
    rw [hq_eq]
    exact Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_singleton _))
  · rw [Submodule.span_singleton_le_iff_mem, LinearMap.mem_ker]
    have hconst1 : (fun _ : G ↦ (1 : ZMod 2)) ∈ almostKInvariantSubmodule K := by
      rw [mem_almostKInvariantSubmodule_iff]
      intro g
      change (fun _ : G ↦ (1 : ZMod 2)) - (fun _ : G ↦ (1 : ZMod 2)) ∈ kFiniteSubmodule G K
      rw [sub_self]
      exact (kFiniteSubmodule G K).zero_mem
    have hq : constOneKFiniteInvariant K =
        almostKInvariantToQuot K ⟨fun _ : G ↦ (1 : ZMod 2), hconst1⟩ := rfl
    rw [hq, invariantsToH1_apply_mk]
    have hzero : almostKInvariantToCocycles K ⟨fun _ : G ↦ (1 : ZMod 2), hconst1⟩ = 0 := by
      ext g
      apply Subtype.ext
      ext x
      change (1 : ZMod 2) - 1 = 0
      exact sub_self 1
    rw [hzero, map_zero]

/-- When $K$ has infinite index in $G$, the algebraic relative end invariant satisfies
$\widetilde{e}(G, K) = 1 + \dim_{\mathbb{Z}_2} H^1(G, \mathfrak{F}_K G)$. Here `G : Type` is
forced by `groupCohomology.H1`, which requires `G` and `ZMod 2 : Type` to share the same
universe. -/
theorem tildeEndCount_eq_one_add_dimZ2_H1 (hinf : ¬ K.FiniteIndex) :
    tildeEndCount G K = 1 + dimZ2 (groupCohomology.H1 (kFiniteRep G K)) := by
  have hker_eq : dimZ2 (LinearMap.ker (invariantsToH1 K)) = 1 := by
    let e : ZMod 2 ≃ₗ[ZMod 2] LinearMap.ker (invariantsToH1 K) :=
      (LinearEquiv.toSpanNonzeroSingleton (ZMod 2) _ (constOneKFiniteInvariant K)
        (constOneKFiniteInvariant_ne_zero K hinf)).trans
        (LinearEquiv.ofEq _ _ (ker_invariantsToH1_eq_span K).symm)
    rw [← dimZ2_congr e]
    exact dimZ2_zmod2
  rw [tildeEndCount_def, dimZ2_eq_add_of_surjective (invariantsToH1 K)
      (invariantsToH1_surjective K), hker_eq, add_comm]

end CohomologicalFormula

/-! ### 3. Comparison Between Geometric and Algebraic Relative Ends -/

section Comparison

variable {G : Type*} [Group G] (K : Subgroup G)

private def cosetPullback : (G ⧸ K → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2) where
  toFun f x := f (x : G ⧸ K)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma cosetPullback_equivariant (g : G) (f : G ⧸ K → ZMod 2) :
    cosetPullback K (cosetMulRepresentation G K g f) =
      leftMulRepresentation G g (cosetPullback K f) := by
  ext x
  rfl

private lemma cosetPullback_mem_kFiniteSubmodule_iff (f : G ⧸ K → ZMod 2) :
    cosetPullback K f ∈ kFiniteSubmodule G K ↔ f ∈ cosetFiniteSubmodule G K := by
  classical
  constructor
  · rintro ⟨F, hF⟩
    rw [mem_cosetFiniteSubmodule_iff]
    refine (F.finite_toSet.image (QuotientGroup.mk : G → G ⧸ K)).subset ?_
    intro q hq
    refine Quotient.inductionOn q (fun x hx ↦ ?_) hq
    obtain ⟨s, hs, k, hk, rfl⟩ := hF x hx
    exact ⟨s, Finset.mem_coe.mpr hs, (QuotientGroup.eq.mpr (by simpa using hk)).symm⟩
  · intro hf
    rw [mem_cosetFiniteSubmodule_iff] at hf
    let F : Finset G := hf.toFinset.image (Quotient.out : G ⧸ K → G)
    refine (mem_kFiniteSubmodule_iff K _).mpr ⟨F, fun x hx ↦ ?_⟩
    let q : G ⧸ K := (x : G ⧸ K)
    have hq_mem : q ∈ hf.toFinset := hf.mem_toFinset.mpr hx
    let s : G := Quotient.out q
    have hsF : s ∈ F := Finset.mem_image_of_mem _ hq_mem
    have hsk : s⁻¹ * x ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' q)
    exact ⟨s, hsF, s⁻¹ * x, hsk, (mul_inv_cancel_left s x).symm⟩

private noncomputable def quotCosetToQuotKFinite :
    ((G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) →ₗ[ZMod 2]
      ((G → ZMod 2) ⧸ kFiniteSubmodule G K) :=
  (cosetFiniteSubmodule G K).mapQ (kFiniteSubmodule G K) (cosetPullback K) fun f hf ↦
    (cosetPullback_mem_kFiniteSubmodule_iff K f).mpr hf

private lemma quotCosetToQuotKFinite_injective :
    Function.Injective (quotCosetToQuotKFinite K) := by
  rw [← LinearMap.ker_eq_bot, quotCosetToQuotKFinite, Submodule.ker_mapQ, eq_bot_iff]
  intro q hq
  obtain ⟨f, rfl⟩ := (cosetFiniteSubmodule G K).mkQ_surjective q
  rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  obtain ⟨g, hg, hgf⟩ := Submodule.mem_map.mp hq
  have hdiff : f - g ∈ cosetFiniteSubmodule G K := by
    rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply]
    exact hgf.symm
  have hpg : cosetPullback K g ∈ kFiniteSubmodule G K := hg
  have hpdiff : cosetPullback K (f - g) ∈ kFiniteSubmodule G K :=
    (cosetPullback_mem_kFiniteSubmodule_iff K _).mpr hdiff
  rw [map_sub] at hpdiff
  have hpf : cosetPullback K f ∈ kFiniteSubmodule G K := by
    simpa using (kFiniteSubmodule G K).add_mem hpdiff hpg
  exact (cosetPullback_mem_kFiniteSubmodule_iff K f).mp hpf

private lemma quotCosetToQuotKFinite_equivariant (g : G)
    (q : (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) :
    quotCosetToQuotKFinite K (quotCosetFiniteRepresentation G K g q) =
      quotKFiniteRepresentation G K g (quotCosetToQuotKFinite K q) := by
  refine Quotient.inductionOn q fun f ↦ ?_
  change Submodule.Quotient.mk (cosetPullback K (cosetMulRepresentation G K g f)) =
    Submodule.Quotient.mk (leftMulRepresentation G g (cosetPullback K f))
  rw [cosetPullback_equivariant]

/-- The geometric relative end invariant is bounded above by the algebraic relative end
invariant: $e(G, K) \le \widetilde{e}(G, K)$. -/
theorem geomEndCount_le_tildeEndCount : geomEndCount G K ≤ tildeEndCount G K := by
  let φ : (quotCosetFiniteRepresentation G K).invariants →ₗ[ZMod 2]
      (quotKFiniteRepresentation G K).invariants :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨quotCosetToQuotKFinite K q, fun g ↦ by
        rw [← quotCosetToQuotKFinite_equivariant, hq g]⟩
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext ((quotCosetToQuotKFinite K).map_add _ _)
      map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext ((quotCosetToQuotKFinite K).map_smul _ _) }
  have hφ_inj : Function.Injective φ := fun x y hxy ↦
    Subtype.ext (quotCosetToQuotKFinite_injective K (congrArg Subtype.val hxy))
  rw [geomEndCount_def, tildeEndCount_def]
  exact dimZ2_le_of_injective φ hφ_inj

/-- If $\widetilde{e}(G, K) = 1$, then $e(G, K) = 1$. -/
theorem geomEndCount_eq_one_of_tildeEndCount_eq_one (h1 : tildeEndCount G K = 1) :
    geomEndCount G K = 1 := by
  have hinf : ¬ K.FiniteIndex := by
    intro hfin
    have h0 := (tildeEndCount_eq_zero_iff_finiteIndex K).mpr hfin
    rw [h1] at h0
    exact absurd h0 (by decide)
  exact le_antisymm ((geomEndCount_le_tildeEndCount K).trans h1.le)
    (one_le_geomEndCount_of_infiniteIndex K hinf)

end Comparison

/-! ### 4. Finite-Boundary Cuts and Left Coset Graphs -/

section FiniteBoundary

/-- The `ZMod 2`-submodule of finitely supported functions `V → ZMod 2`. -/
@[expose] def finiteSupportSubmodule (V : Type*) : Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | (Function.support f).Finite}
  add_mem' hf₁ hf₂ := (hf₁.union hf₂).subset (Function.support_add _ _)
  zero_mem' := by simp
  smul_mem' a f hf := hf.subset fun v hv ↦ by
    intro hf0
    exact hv (by simp [hf0])

lemma finiteSupportSubmodule_def (V : Type*) :
    (finiteSupportSubmodule V : Set (V → ZMod 2)) = {f | (Function.support f).Finite} := rfl

@[simp]
lemma mem_finiteSupportSubmodule_iff {V : Type*} (f : V → ZMod 2) :
    f ∈ finiteSupportSubmodule V ↔ (Function.support f).Finite :=
  Iff.rfl

/-- The `ZMod 2`-submodule of functions `V → ZMod 2` with finite edge boundary in `Γ`. -/
@[expose] def finiteBoundarySubmodule {V : Type*} (Γ : SimpleGraph V) :
    Submodule (ZMod 2) (V → ZMod 2) where
  carrier := {f | {p : V × V | Γ.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite}
  add_mem' {f₁ f₂} hf₁ hf₂ := by
    refine (hf₁.union hf₂).subset fun ⟨u, v⟩ ⟨hadj, hne⟩ ↦ ?_
    change f₁ u + f₂ u ≠ f₁ v + f₂ v at hne
    by_cases h1 : f₁ u = f₁ v
    · refine Or.inr ⟨hadj, fun h2 ↦ hne ?_⟩
      rw [h1, h2]
    · exact Or.inl ⟨hadj, h1⟩
  zero_mem' := by simp
  smul_mem' a f hf := hf.subset fun ⟨u, v⟩ ⟨hadj, hne⟩ ↦ ⟨hadj, fun heq ↦ by
    change a * f u ≠ a * f v at hne
    exact hne (by rw [heq])⟩

lemma finiteBoundarySubmodule_def {V : Type*} (Γ : SimpleGraph V) :
    (finiteBoundarySubmodule Γ : Set (V → ZMod 2)) =
      {f | {p : V × V | Γ.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite} := rfl

@[simp]
lemma mem_finiteBoundarySubmodule_iff {V : Type*} (Γ : SimpleGraph V) (f : V → ZMod 2) :
    f ∈ finiteBoundarySubmodule Γ ↔
      {p : V × V | Γ.Adj p.1 p.2 ∧ f p.1 ≠ f p.2}.Finite :=
  Iff.rfl

/-- In a locally finite graph, every finitely supported function has finite edge boundary. -/
theorem finiteSupportSubmodule_le_finiteBoundarySubmodule {V : Type*} (Γ : SimpleGraph V)
    [Γ.LocallyFinite] : finiteSupportSubmodule V ≤ finiteBoundarySubmodule Γ := by
  intro f hf
  rw [mem_finiteSupportSubmodule_iff] at hf
  rw [mem_finiteBoundarySubmodule_iff]
  refine ((hf.biUnion fun u _ ↦ (Γ.neighborSet u).toFinite.image (u, ·)).union
    (hf.biUnion fun v _ ↦ (Γ.neighborSet v).toFinite.image (·, v))).subset ?_
  rintro ⟨u, v⟩ ⟨hadj, hne⟩
  by_cases hu : u ∈ Function.support f
  · exact Or.inl (Set.mem_biUnion hu ⟨v, hadj, rfl⟩)
  · have hfu : f u = 0 := notMem_support.mp hu
    have hv : v ∈ Function.support f := fun hfv ↦ hne (hfu.trans hfv.symm)
    exact Or.inr (Set.mem_biUnion hv ⟨u, hadj.symm, rfl⟩)

/-- Quotient of finite-boundary functions `V → ZMod 2` modulo finitely supported functions. -/
abbrev FiniteBoundaryQuot {V : Type*} (Γ : SimpleGraph V) : Type _ :=
  finiteBoundarySubmodule Γ ⧸
    (finiteSupportSubmodule V).comap (finiteBoundarySubmodule Γ).subtype

/-- Canonical quotient map from `finiteBoundarySubmodule Γ` to `FiniteBoundaryQuot Γ`. -/
@[expose] def finiteBoundaryQuotMk {V : Type*} (Γ : SimpleGraph V) :
    finiteBoundarySubmodule Γ →ₗ[ZMod 2] FiniteBoundaryQuot Γ :=
  ((finiteSupportSubmodule V).comap (finiteBoundarySubmodule Γ).subtype).mkQ

lemma finiteBoundaryQuotMk_def {V : Type*} (Γ : SimpleGraph V) :
    finiteBoundaryQuotMk Γ =
      ((finiteSupportSubmodule V).comap (finiteBoundarySubmodule Γ).subtype).mkQ := rfl

lemma finiteBoundaryQuotMk_eq_zero_iff {V : Type*} (Γ : SimpleGraph V)
    (f : finiteBoundarySubmodule Γ) :
    finiteBoundaryQuotMk Γ f = 0 ↔ (f : V → ZMod 2) ∈ finiteSupportSubmodule V := by
  rw [finiteBoundaryQuotMk_def, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.coe_subtype]

private noncomputable def compInd {V : Type*} {Γ : SimpleGraph V} {K : Finset V}
    (C : Γ.ComponentCompl (K : Set V)) (v : V) : ZMod 2 := by
  classical
  exact if v ∈ (C : Set V) then 1 else 0

private lemma compInd_of_mem {V : Type*} {Γ : SimpleGraph V} {K : Finset V}
    {C : Γ.ComponentCompl (K : Set V)} {v : V} (hv : v ∈ (C : Set V)) :
    compInd C v = 1 := by
  classical
  change (if v ∈ (C : Set V) then (1 : ZMod 2) else 0) = 1
  simp [hv]

private lemma compInd_of_notMem {V : Type*} {Γ : SimpleGraph V} {K : Finset V}
    {C : Γ.ComponentCompl (K : Set V)} {v : V} (hv : v ∉ (C : Set V)) :
    compInd C v = 0 := by
  classical
  change (if v ∈ (C : Set V) then (1 : ZMod 2) else 0) = 0
  simp [hv]

private lemma compInd_mem_finiteBoundarySubmodule {V : Type*} (Γ : SimpleGraph V)
    [Γ.LocallyFinite] (K : Finset V) (C : Γ.ComponentCompl (K : Set V)) :
    compInd C ∈ finiteBoundarySubmodule Γ := by
  rw [mem_finiteBoundarySubmodule_iff]
  refine ((K.finite_toSet.biUnion fun w _ ↦
    (Γ.neighborSet w).toFinite.image (·, w)).union
      (K.finite_toSet.biUnion fun w _ ↦
        (Γ.neighborSet w).toFinite.image (w, ·))).subset ?_
  rintro ⟨u, v⟩ ⟨hadj, hne⟩
  by_cases huC : u ∈ (C : Set V)
  · have hvC : v ∉ (C : Set V) := fun hvC ↦
      hne ((compInd_of_mem huC).trans (compInd_of_mem hvC).symm)
    have hvK : v ∈ (K : Set V) := by
      by_contra hvnotK
      exact hvC (SimpleGraph.ComponentCompl.mem_of_adj u v huC hvnotK hadj)
    exact Or.inl (Set.mem_biUnion hvK ⟨u, hadj.symm, rfl⟩)
  · have hvC : v ∈ (C : Set V) := by
      by_contra hvnotC
      exact hne ((compInd_of_notMem huC).trans (compInd_of_notMem hvnotC).symm)
    have huK : u ∈ (K : Set V) := by
      by_contra hunotK
      exact huC (SimpleGraph.ComponentCompl.mem_of_adj v u hvC hunotK hadj.symm)
    exact Or.inr (Set.mem_biUnion huK ⟨v, hadj, rfl⟩)

private noncomputable def qCompInd {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (K : Finset V) (C : Γ.ComponentCompl (K : Set V)) : FiniteBoundaryQuot Γ :=
  finiteBoundaryQuotMk Γ ⟨compInd C, compInd_mem_finiteBoundarySubmodule Γ K C⟩

private lemma linearIndependent_qCompInd {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    (K : Finset V) :
    LinearIndependent (ZMod 2)
      (fun C : {C : Γ.ComponentCompl (K : Set V) // (C : Set V).Infinite} ↦
        qCompInd Γ K C.1) := by
  rw [linearIndependent_iff']
  intro s g hg C₀ hC₀
  have hg_mem :
      ((∑ C ∈ s, g C • ⟨compInd C.1,
        compInd_mem_finiteBoundarySubmodule Γ K C.1⟩ : finiteBoundarySubmodule Γ) :
        V → ZMod 2) ∈ finiteSupportSubmodule V := by
    rw [← finiteBoundaryQuotMk_eq_zero_iff Γ, map_sum]
    simp_rw [map_smul]
    exact hg
  rw [mem_finiteSupportSubmodule_iff] at hg_mem
  by_contra hne0
  have hsub : (C₀.1 : Set V) ⊆
      Function.support ((∑ C ∈ s, g C • ⟨compInd C.1,
        compInd_mem_finiteBoundarySubmodule Γ K C.1⟩ : finiteBoundarySubmodule Γ) :
        V → ZMod 2) := by
    intro v hvC₀
    rw [Function.mem_support]
    have hval : ((∑ C ∈ s, g C • ⟨compInd C.1,
        compInd_mem_finiteBoundarySubmodule Γ K C.1⟩ : finiteBoundarySubmodule Γ) :
        V → ZMod 2) v = g C₀ := by
      simp only [Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single C₀]
      · rw [compInd_of_mem hvC₀, mul_one]
      · intro C _ hCne
        have hdisj : Disjoint (C.1 : Set V) (C₀.1 : Set V) :=
          SimpleGraph.ComponentCompl.pairwise_disjoint fun heq ↦ hCne (Subtype.ext heq)
        have hvnot : v ∉ (C.1 : Set V) := Set.disjoint_right.mp hdisj hvC₀
        rw [compInd_of_notMem hvnot, mul_zero]
      · intro hnot
        exact absurd hC₀ hnot
    rw [hval]
    exact hne0
  exact C₀.2 (hg_mem.subset hsub)

private lemma endCount_le_dimZ2_finiteBoundary {V : Type*} (Γ : SimpleGraph V) [Γ.LocallyFinite] :
    Γ.endCount ≤ dimZ2 (FiniteBoundaryQuot Γ) := by
  rw [SimpleGraph.endCount_le_iff]
  intro K
  have hle := (linearIndependent_qCompInd Γ K).cardinal_le_rank
  rw [dimZ2_def, ← Cardinal.toENat_mk]
  exact OrderHomClass.mono Cardinal.toENat hle

private lemma eqOn_component_of_mem_finiteBoundary {V : Type*} (Γ : SimpleGraph V)
    {f : V → ZMod 2} (K₀ : Finset V)
    (hK₀ : ∀ p : V × V, Γ.Adj p.1 p.2 → f p.1 ≠ f p.2 → p.1 ∈ K₀ ∧ p.2 ∈ K₀)
    (C : Γ.ComponentCompl (K₀ : Set V)) {u v : V} (hu : u ∈ C) (hv : v ∈ C) :
    f u = f v := by
  obtain ⟨p, hp⟩ := C.exists_walk_mem hu hv
  have hp_notK : ∀ x ∈ p.support, x ∉ K₀ := fun x hx hmem ↦
    C.notMem_of_mem (hp x hx) (Finset.mem_coe.mpr hmem)
  induction p with
  | nil => rfl
  | @cons a b c hadj q ih =>
    have ha : a ∉ K₀ := hp_notK a (by simp)
    have hfab : f a = f b := by
      by_contra hne
      exact ha (hK₀ (a, b) hadj hne).1
    exact hfab.trans (ih (C.mem_of_adj a b hu (fun h ↦ hp_notK b (by simp) h) hadj) hv
      (fun x hx ↦ hp x (by simp [hx])) (fun x hx ↦ hp_notK x (by simp [hx])))

private noncomputable def boundaryEndpointFinset {V : Type*} (Γ : SimpleGraph V)
    (f : finiteBoundarySubmodule Γ) : Finset V := by
  classical
  have hf : {p : V × V | Γ.Adj p.1 p.2 ∧ f.1 p.1 ≠ f.1 p.2}.Finite :=
    (mem_finiteBoundarySubmodule_iff Γ f.1).mp f.2
  exact hf.toFinset.image Prod.fst ∪ hf.toFinset.image Prod.snd

private lemma mem_boundaryEndpointFinset {V : Type*} (Γ : SimpleGraph V)
    (f : finiteBoundarySubmodule Γ) {p : V × V} (hadj : Γ.Adj p.1 p.2)
    (hne : f.1 p.1 ≠ f.1 p.2) :
    p.1 ∈ boundaryEndpointFinset Γ f ∧ p.2 ∈ boundaryEndpointFinset Γ f := by
  classical
  have hf : {p : V × V | Γ.Adj p.1 p.2 ∧ f.1 p.1 ≠ f.1 p.2}.Finite :=
    (mem_finiteBoundarySubmodule_iff Γ f.1).mp f.2
  have hp : p ∈ hf.toFinset := hf.mem_toFinset.mpr ⟨hadj, hne⟩
  exact ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp),
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp)⟩

private lemma finiteBoundaryQuot_mem_span_compInd {V : Type*} (Γ : SimpleGraph V)
    [Γ.LocallyFinite] [Fact Γ.Preconnected] (f : finiteBoundarySubmodule Γ) (K₀ : Finset V)
    (hK₀ : boundaryEndpointFinset Γ f ⊆ K₀)
    (hclass : ∀ C : Γ.ComponentCompl (K₀ : Set V),
      (C : Set V).Finite ∨ (C : Set V).Infinite) :
    finiteBoundaryQuotMk Γ f ∈
      Submodule.span (ZMod 2)
        (Set.range (fun C : {C : Γ.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite} ↦
          qCompInd Γ K₀ C.1)) := by
  classical
  let InfComp := {C : Γ.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite}
  let _ : Finite (Γ.ComponentCompl (K₀ : Set V)) := Γ.componentCompl_finite K₀
  let _ : Fintype InfComp := Fintype.ofFinite InfComp
  let valC (C : InfComp) : ZMod 2 := f.1 C.1.nonempty.some
  let approx : finiteBoundarySubmodule Γ :=
    ∑ C : InfComp, valC C • ⟨compInd C.1, compInd_mem_finiteBoundarySubmodule Γ K₀ C.1⟩
  have hdiff_mem : (f - approx).1 ∈ finiteSupportSubmodule V := by
    rw [mem_finiteSupportSubmodule_iff]
    let finSet : Set V := (K₀ : Set V) ∪
      ⋃ C ∈ {C : Γ.ComponentCompl (K₀ : Set V) | (C : Set V).Finite}, (C : Set V)
    have hfinSet : finSet.Finite :=
      K₀.finite_toSet.union ((Set.toFinite _).biUnion fun _ hC ↦ hC)
    refine hfinSet.subset fun v hv ↦ ?_
    rw [Function.mem_support] at hv
    by_contra hv_not
    have hvK₀ : v ∉ (K₀ : Set V) := fun h ↦ hv_not (Or.inl h)
    let C₀ : Γ.ComponentCompl (K₀ : Set V) := Γ.componentComplMk hvK₀
    have hvC₀ : v ∈ (C₀ : Set V) := Γ.componentComplMk_mem hvK₀
    have hC₀_inf : (C₀ : Set V).Infinite := by
      rcases hclass C₀ with hfin | hinf
      · exact absurd (Or.inr (Set.mem_iUnion₂.mpr ⟨C₀, hfin, hvC₀⟩)) hv_not
      · exact hinf
    let C₀' : InfComp := ⟨C₀, hC₀_inf⟩
    have happrox_v : approx.1 v = valC C₀' := by
      simp only [approx, Submodule.coe_sum, SetLike.val_smul, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul]
      rw [Finset.sum_eq_single C₀']
      · rw [compInd_of_mem hvC₀, mul_one]
      · intro C _ hCne
        have hdisj : Disjoint (C.1 : Set V) (C₀ : Set V) :=
          SimpleGraph.ComponentCompl.pairwise_disjoint fun heq ↦ hCne (Subtype.ext heq)
        have hvnot : v ∉ (C.1 : Set V) := Set.disjoint_right.mp hdisj hvC₀
        rw [compInd_of_notMem hvnot, mul_zero]
      · intro hnot
        exact absurd (Finset.mem_univ C₀') hnot
    have hfv : f.1 v = valC C₀' := by
      apply eqOn_component_of_mem_finiteBoundary Γ K₀ _ C₀ hvC₀ C₀.nonempty.some_mem
      intro p hadj hne
      have hp := mem_boundaryEndpointFinset Γ f hadj hne
      exact ⟨hK₀ hp.1, hK₀ hp.2⟩
    apply hv
    change f.1 v - approx.1 v = 0
    rw [happrox_v, hfv, sub_self]
  have hq_eq : finiteBoundaryQuotMk Γ f = finiteBoundaryQuotMk Γ approx := by
    rw [← sub_eq_zero, ← map_sub, finiteBoundaryQuotMk_eq_zero_iff]
    exact hdiff_mem
  rw [hq_eq]
  change (finiteBoundaryQuotMk Γ) (∑ C : InfComp, valC C • _) ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun C _ ↦ ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨C, rfl⟩)

/-- For any locally finite preconnected simple graph `Γ`, `Γ.endCount` equals the `ZMod 2`
dimension of `FiniteBoundaryQuot Γ`. -/
theorem endCount_eq_dimZ2_finiteBoundary {V : Type u} (Γ : SimpleGraph V) [Γ.LocallyFinite]
    [Fact Γ.Preconnected] :
    Γ.endCount = dimZ2 (FiniteBoundaryQuot Γ) := by
  classical
  apply le_antisymm (endCount_le_dimZ2_finiteBoundary Γ)
  by_cases htop : Γ.endCount = ⊤
  · rw [htop]
    exact le_top
  · have hlt : Γ.endCount < ⊤ := lt_top_iff_ne_top.mpr htop
    have hfinEnd : Finite Γ.end := (SimpleGraph.finite_end_iff_endCount_lt_top Γ).mpr hlt
    let _ : Fintype Γ.end := Fintype.ofFinite Γ.end
    let N : ℕ := Fintype.card Γ.end
    have hEnd_eq : Γ.endCount = (N : ℕ∞) := by
      rw [SimpleGraph.endCount_eq_enatCard_end, ENat.card_eq_coe_fintype_card]
    rw [hEnd_eq]
    by_contra hnot
    have hgt : (N : ℕ∞) < dimZ2 (FiniteBoundaryQuot Γ) := lt_of_not_ge hnot
    have hN1_enat : ((N + 1 : ℕ) : ℕ∞) ≤ dimZ2 (FiniteBoundaryQuot Γ) :=
      Order.add_one_le_of_lt hgt
    rw [dimZ2_def, Cardinal.natCast_le_toENat] at hN1_enat
    obtain ⟨v, hv_ind⟩ := Module.le_rank_iff.mp hN1_enat
    let rep : Fin (N + 1) → finiteBoundarySubmodule Γ := fun i ↦
      (Submodule.mkQ_surjective _ (v i)).choose
    have hrep (i : Fin (N + 1)) : finiteBoundaryQuotMk Γ (rep i) = v i :=
      (Submodule.mkQ_surjective _ (v i)).choose_spec
    let K : Finset V := Finset.univ.biUnion fun i ↦ boundaryEndpointFinset Γ (rep i)
    obtain ⟨K₀, hKK₀, hbij, hcomp⟩ :=
      SimpleGraph.exists_finset_end_bijective_infinite_componentCompl Γ K
    let InfComp := {C : Γ.ComponentCompl (K₀ : Set V) // (C : Set V).Infinite}
    let _ : Finite (Γ.ComponentCompl (K₀ : Set V)) := Γ.componentCompl_finite K₀
    let _ : Fintype InfComp := Fintype.ofFinite InfComp
    have hcard_inf : Fintype.card InfComp = N := (Fintype.card_of_bijective hbij).symm
    let S : Submodule (ZMod 2) (FiniteBoundaryQuot Γ) :=
      Submodule.span (ZMod 2) (Set.range fun C : InfComp ↦ qCompInd Γ K₀ C.1)
    have hv_mem (i : Fin (N + 1)) : v i ∈ S := by
      rw [← hrep i]
      refine finiteBoundaryQuot_mem_span_compInd Γ (rep i) K₀ ?_ (fun C ↦ ?_)
      · exact (Finset.subset_biUnion_of_mem (fun j ↦ boundaryEndpointFinset Γ (rep j))
          (Finset.mem_univ i)).trans hKK₀
      · rcases hcomp C with hfin | ⟨e, he, _⟩
        · exact Or.inl hfin
        · exact Or.inr (he ▸ SimpleGraph.«end».component_infinite e K₀)
    let v' : Fin (N + 1) → S := fun i ↦ ⟨v i, hv_mem i⟩
    have hv'_ind : LinearIndependent (ZMod 2) v' := by
      rw [linearIndependent_iff']
      intro s g hg i hi
      apply linearIndependent_iff'.mp hv_ind s g _ i hi
      simpa using congrArg Subtype.val hg
    have hle1 : Cardinal.lift.{u, 0} ((N + 1 : ℕ) : Cardinal.{0}) ≤
        Cardinal.lift.{0, u} (Module.rank (ZMod 2) S) := by
      simpa using hv'_ind.cardinal_lift_le_rank
    have hle2 : Module.rank (ZMod 2) S ≤ (N : Cardinal.{u}) := by
      calc Module.rank (ZMod 2) S
          ≤ Cardinal.mk (Set.range fun C : InfComp ↦ qCompInd Γ K₀ C.1) := rank_span_le _
        _ ≤ Cardinal.mk InfComp := Cardinal.mk_range_le
        _ = (N : Cardinal.{u}) := by rw [Cardinal.mk_fintype, hcard_inf]
    have hle2' : Cardinal.lift.{0, u} (Module.rank (ZMod 2) S) ≤
        Cardinal.lift.{0, u} (N : Cardinal.{u}) := Cardinal.lift_le.mpr hle2
    have hbad_c : Cardinal.lift.{u, 0} ((N + 1 : ℕ) : Cardinal.{0}) ≤
        Cardinal.lift.{0, u} (N : Cardinal.{u}) := hle1.trans hle2'
    simp only [Cardinal.lift_natCast] at hbad_c
    have hbad : N + 1 ≤ N := Nat.cast_le.mp hbad_c
    omega

end FiniteBoundary

section LeftCosetGraph

variable {G : Type*} [Group G]

/-- Scott's left coset graph on left cosets `G ⧸ K` with respect to a subset `S ⊆ G`:
`q₁` and `q₂` are adjacent iff `q₁ ≠ q₂` and `q₂ = s • q₁` or `q₁ = s • q₂` for some `s ∈ S`. -/
@[expose] def leftCosetGraph (S : Set G) (K : Subgroup G) : SimpleGraph (G ⧸ K) where
  Adj q₁ q₂ := q₁ ≠ q₂ ∧ ∃ s ∈ S, q₂ = s • q₁ ∨ q₁ = s • q₂
  symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma leftCosetGraph_def (S : Set G) (K : Subgroup G) :
    leftCosetGraph S K =
      { Adj := fun q₁ q₂ ↦ q₁ ≠ q₂ ∧ ∃ s ∈ S, q₂ = s • q₁ ∨ q₁ = s • q₂
        symm := ⟨fun _ _ ⟨hne, s, hs, h⟩ ↦ ⟨hne.symm, s, hs, h.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp]
lemma leftCosetGraph_adj (S : Set G) (K : Subgroup G) {q₁ q₂ : G ⧸ K} :
    (leftCosetGraph S K).Adj q₁ q₂ ↔
      q₁ ≠ q₂ ∧ ∃ s ∈ S, q₂ = s • q₁ ∨ q₁ = s • q₂ :=
  Iff.rfl

/-- Canonical graph isomorphism between `leftCosetGraph S K` (on `G ⧸ K`) and
`SimpleGraph.cosetSchreier K S` (on right cosets `Quotient (QuotientGroup.rightRel K)`),
sending `gK ↦ Kg⁻¹`. -/
@[expose] def leftCosetGraphIsoCosetSchreier (S : Set G) (K : Subgroup G) :
    leftCosetGraph S K ≃g SimpleGraph.cosetSchreier K S where
  toEquiv :=
    { toFun := Quotient.lift (fun g : G ↦ Quotient.mk (QuotientGroup.rightRel K) g⁻¹)
        fun a b hab ↦ by
          change QuotientGroup.leftRel K a b at hab
          rw [QuotientGroup.leftRel_apply] at hab
          rw [Quotient.eq, QuotientGroup.rightRel_apply, inv_inv]
          simpa [mul_inv_rev] using Subgroup.inv_mem _ hab
      invFun := Quotient.lift (fun g : G ↦ (g⁻¹ : G) : G → G ⧸ K) fun a b hab ↦ by
        change QuotientGroup.rightRel K a b at hab
        rw [QuotientGroup.rightRel_apply] at hab
        rw [QuotientGroup.eq, inv_inv]
        simpa [mul_inv_rev] using Subgroup.inv_mem _ hab
      left_inv := fun q ↦ Quotient.inductionOn q fun g ↦ by
        change (((g⁻¹)⁻¹ : G) : G ⧸ K) = (g : G ⧸ K)
        rw [inv_inv]
      right_inv := fun q ↦ Quotient.inductionOn q fun g ↦ by
        change Quotient.mk (QuotientGroup.rightRel K) g⁻¹⁻¹ = Quotient.mk _ g
        rw [inv_inv] }
  map_rel_iff' {q₁ q₂} := Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦ by
    have hsmul_iff : ∀ (a b s : G),
        Quotient.mk (QuotientGroup.rightRel K) a⁻¹ =
          MulOpposite.op s • Quotient.mk (QuotientGroup.rightRel K) b⁻¹ ↔
        (b : G ⧸ K) = s • (a : G ⧸ K) := by
      intro a b s
      rw [QuotientGroup.op_smul_mk_rightRel, Quotient.eq, QuotientGroup.rightRel_apply, inv_inv]
      change b⁻¹ * s * a ∈ K ↔ (b : G ⧸ K) = ((s * a : G) : G ⧸ K)
      rw [QuotientGroup.eq, mul_assoc]
    have hne_iff :
        Quotient.mk (QuotientGroup.rightRel K) g₁⁻¹ ≠
          Quotient.mk (QuotientGroup.rightRel K) g₂⁻¹ ↔
        (g₁ : G ⧸ K) ≠ (g₂ : G ⧸ K) := by
      simp only [ne_eq, Quotient.eq, QuotientGroup.rightRel_apply, inv_inv, QuotientGroup.eq]
      constructor
      · intro h1 h2
        apply h1
        simpa [mul_inv_rev] using Subgroup.inv_mem _ h2
      · intro h1 h2
        apply h1
        simpa [mul_inv_rev] using Subgroup.inv_mem _ h2
    change (SimpleGraph.cosetSchreier K S).Adj
        (Quotient.mk (QuotientGroup.rightRel K) g₁⁻¹)
        (Quotient.mk (QuotientGroup.rightRel K) g₂⁻¹) ↔
      (leftCosetGraph S K).Adj (g₁ : G ⧸ K) (g₂ : G ⧸ K)
    rw [SimpleGraph.cosetSchreier_adj, leftCosetGraph_adj, hne_iff]
    refine and_congr_right' ⟨?_, ?_⟩
    · rintro ⟨s, hs, h | h⟩
      · exact ⟨s, hs, Or.inr ((hsmul_iff g₂ g₁ s).mp h)⟩
      · exact ⟨s, hs, Or.inl ((hsmul_iff g₁ g₂ s).mp h)⟩
    · rintro ⟨s, hs, h | h⟩
      · exact ⟨s, hs, Or.inr ((hsmul_iff g₁ g₂ s).mpr h)⟩
      · exact ⟨s, hs, Or.inl ((hsmul_iff g₂ g₁ s).mpr h)⟩

@[simp]
lemma leftCosetGraphIsoCosetSchreier_mk (S : Set G) (K : Subgroup G) (g : G) :
    leftCosetGraphIsoCosetSchreier S K (g : G ⧸ K) =
      Quotient.mk (QuotientGroup.rightRel K) g⁻¹ := rfl

/-- When `S` is finite, `leftCosetGraph S K` is locally finite. -/
@[expose, instance_reducible]
noncomputable def locallyFinite_leftCosetGraph {S : Set G} (hFin : S.Finite) (K : Subgroup G) :
    (leftCosetGraph S K).LocallyFinite := fun q ↦ by
  have hsub : (leftCosetGraph S K).neighborSet q ⊆
      (S.image fun s ↦ s • q) ∪ (S.image fun s ↦ s⁻¹ • q) := by
    intro q' hq'
    rcases (leftCosetGraph_adj S K).mp hq' with ⟨_, s, hs, h | h⟩
    · exact Or.inl ⟨s, hs, h.symm⟩
    · refine Or.inr ⟨s, hs, ?_⟩
      dsimp only
      rw [h, inv_smul_smul]
  exact ((hFin.image _).union (hFin.image _)).subset hsub |>.fintype

/-- When `Subgroup.closure S = ⊤`, `leftCosetGraph S K` is connected. -/
theorem connected_leftCosetGraph {S : Set G} (hGen : Subgroup.closure S = ⊤) (K : Subgroup G) :
    (leftCosetGraph S K).Connected :=
  ((leftCosetGraphIsoCosetSchreier S K).connected_iff).mpr
    (SimpleGraph.connected_cosetSchreier K hGen)

private lemma mem_finiteBoundarySubmodule_leftCosetGraph_iff (K : Subgroup G)
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤) (f : G ⧸ K → ZMod 2) :
    f ∈ finiteBoundarySubmodule (leftCosetGraph S K) ↔
      (Submodule.Quotient.mk f : (G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) ∈
        (quotCosetFiniteRepresentation G K).invariants := by
  rw [mem_finiteBoundarySubmodule_iff, Representation.mem_invariants]
  constructor
  · intro hE g
    change Submodule.Quotient.mk (cosetMulRepresentation G K g f) = Submodule.Quotient.mk f
    rw [Submodule.Quotient.eq, mem_cosetFiniteSubmodule_iff]
    have hg_mem : g ∈ Subgroup.closure S := by rw [hGen]; trivial
    refine Subgroup.closure_induction (p := fun g _ ↦
      (Function.support (cosetMulRepresentation G K g f - f)).Finite) ?_ ?_ ?_ ?_ hg_mem
    · intro s hs
      refine (hE.image Prod.snd).subset ?_
      intro q hq
      rw [Function.mem_support] at hq
      have hne : f (s⁻¹ • q) ≠ f q := sub_ne_zero.mp hq
      have hqne : s⁻¹ • q ≠ q := fun heq ↦ hne (congrArg f heq)
      refine ⟨(s⁻¹ • q, q), ⟨(leftCosetGraph_adj S K).mpr ⟨hqne, s, hs, ?_⟩, hne⟩, rfl⟩
      exact Or.inl (smul_inv_smul s q).symm
    · have hemp : Function.support (cosetMulRepresentation G K 1 f - f) = ∅ := by
        ext q; simp
      rw [hemp]; exact Set.finite_empty
    · intro a b _ _ ha hb
      refine (ha.union (hb.image (a • ·))).subset ?_
      intro q hq
      rw [Function.mem_support] at hq
      have hne : f ((a * b)⁻¹ • q) ≠ f q := sub_ne_zero.mp hq
      rw [mul_inv_rev, mul_smul] at hne
      by_cases h1 : f (a⁻¹ • q) = f q
      · refine Or.inr ⟨a⁻¹ • q, ?_, smul_inv_smul a q⟩
        rw [Function.mem_support]
        exact sub_ne_zero.mpr (h1 ▸ hne)
      · exact Or.inl (sub_ne_zero.mpr h1)
    · intro a _ ha
      refine (ha.image (a⁻¹ • ·)).subset ?_
      intro q hq
      rw [Function.mem_support] at hq
      have hne : f (a • q) ≠ f q := by simpa [cosetMulRepresentation_apply] using sub_ne_zero.mp hq
      refine ⟨a • q, ?_, inv_smul_smul a q⟩
      rw [Function.mem_support]
      exact sub_ne_zero.mpr (by simpa [inv_smul_smul] using hne.symm)
  · intro hinv
    have hstep (s : G) : {q : G ⧸ K | f (s⁻¹ • q) ≠ f q}.Finite := by
      have hs := hinv s
      change Submodule.Quotient.mk (cosetMulRepresentation G K s f) = Submodule.Quotient.mk f at hs
      rw [Submodule.Quotient.eq, mem_cosetFiniteSubmodule_iff] at hs
      convert hs using 1
      ext q
      simp [sub_eq_zero]
    refine (hFin.biUnion fun s _ ↦
      ((hstep s).image fun q ↦ (s⁻¹ • q, q)).union
        ((hstep s).image fun q ↦ (q, s⁻¹ • q))).subset ?_
    intro p ⟨hadj, hne⟩
    rcases p with ⟨q₁, q₂⟩
    dsimp only at hadj hne
    rcases (leftCosetGraph_adj S K).mp hadj with ⟨_, s, hs, h | h⟩
    · have hq1 : s⁻¹ • q₂ = q₁ := by rw [h, inv_smul_smul]
      refine Set.mem_biUnion hs (Or.inl ⟨q₂, ?_, ?_⟩)
      · change f (s⁻¹ • q₂) ≠ f q₂
        rwa [hq1]
      · exact Prod.ext hq1 rfl
    · have hq2 : s⁻¹ • q₁ = q₂ := by rw [h, inv_smul_smul]
      refine Set.mem_biUnion hs (Or.inr ⟨q₁, ?_, ?_⟩)
      · change f (s⁻¹ • q₁) ≠ f q₁
        rwa [hq2, ne_comm]
      · exact Prod.ext rfl hq2

/-- For any finite generating set `S` of `G` and any subgroup `K ≤ G`, `geomEndCount G K` equals
the combinatorial end count of `leftCosetGraph S K`. -/
theorem geomEndCount_eq_endCount_leftCosetGraph (K : Subgroup G) {S : Set G} (hFin : S.Finite)
    (hGen : Subgroup.closure S = ⊤) :
    geomEndCount G K = (leftCosetGraph S K).endCount := by
  let _ : (leftCosetGraph S K).LocallyFinite := locallyFinite_leftCosetGraph hFin K
  have : Fact (leftCosetGraph S K).Preconnected :=
    ⟨(connected_leftCosetGraph hGen K).preconnected⟩
  rw [endCount_eq_dimZ2_finiteBoundary (leftCosetGraph S K), geomEndCount_def]
  let φ : finiteBoundarySubmodule (leftCosetGraph S K) →ₗ[ZMod 2]
      (quotCosetFiniteRepresentation G K).invariants :=
    { toFun := fun f ↦ ⟨Submodule.Quotient.mk f.1,
        (mem_finiteBoundarySubmodule_leftCosetGraph_iff K hFin hGen f.1).mp f.2⟩
      map_add' := fun _ _ ↦ Subtype.ext rfl
      map_smul' := fun _ _ ↦ Subtype.ext rfl }
  have hφ_surj : Function.Surjective φ := by
    rintro ⟨q, hq⟩
    obtain ⟨f, rfl⟩ := (cosetFiniteSubmodule G K).mkQ_surjective q
    have hf := (mem_finiteBoundarySubmodule_leftCosetGraph_iff K hFin hGen f).mpr hq
    exact ⟨⟨f, hf⟩, Subtype.ext rfl⟩
  have hker : LinearMap.ker φ =
      (finiteSupportSubmodule (G ⧸ K)).comap
        (finiteBoundarySubmodule (leftCosetGraph S K)).subtype := by
    ext ⟨f, hf⟩
    simp only [φ, LinearMap.mem_ker, Subtype.ext_iff, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_zero, Submodule.Quotient.mk_eq_zero, Submodule.mem_comap,
      Submodule.coe_subtype]
    rfl
  let e : FiniteBoundaryQuot (leftCosetGraph S K) ≃ₗ[ZMod 2]
      (quotCosetFiniteRepresentation G K).invariants :=
    (Submodule.quotEquivOfEq _ _ hker.symm).trans (φ.quotKerEquivOfSurjective hφ_surj)
  exact (dimZ2_congr e).symm

/-- For a finitely generated group `G` and any subgroup `K ≤ G`, `geomEndCount G K` equals
`Group.pairEndCount G K`. -/
theorem geomEndCount_eq_pairEndCount [Group.FG G] (K : Subgroup G) :
    geomEndCount G K = Group.pairEndCount G K := by
  obtain ⟨S, hGen, hFin⟩ := Group.fg_iff.mp ‹Group.FG G›
  rw [geomEndCount_eq_endCount_leftCosetGraph K hFin hGen,
    (leftCosetGraphIsoCosetSchreier S K).endCount_eq,
    Group.pairEndCount_eq_endCount_cosetSchreier K hFin hGen]

end LeftCosetGraph

/-! ### 5. Commensurability Invariance of `tildeEndCount` -/

section Commensurability

/-- For the trivial subgroup $\bot \le G$, algebraic and geometric relative ends coincide:
$\widetilde{e}(G, \bot) = e(G, \bot)$. -/
theorem tildeEndCount_bot_eq_geomEndCount_bot (G : Type*) [Group G] :
    tildeEndCount G ⊥ = geomEndCount G ⊥ := by
  let pull : (G ⧸ (⊥ : Subgroup G) → ZMod 2) ≃ₗ[ZMod 2] (G → ZMod 2) :=
    { toFun := fun f x ↦ f (x : G ⧸ (⊥ : Subgroup G))
      invFun := fun f ↦ f ∘ QuotientGroup.quotientBot
      left_inv := fun f ↦ funext fun q ↦ Quotient.inductionOn q fun g ↦ by
        change f (((QuotientGroup.quotientBot (QuotientGroup.quotientBot.symm g) : G) :
          G ⧸ (⊥ : Subgroup G))) = f (g : G ⧸ (⊥ : Subgroup G))
        rw [QuotientGroup.quotientBot.apply_symm_apply]
      right_inv := fun f ↦ funext fun g ↦ by
        change f (QuotientGroup.quotientBot (QuotientGroup.quotientBot.symm g)) = f g
        rw [QuotientGroup.quotientBot.apply_symm_apply]
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hmem (f : G ⧸ (⊥ : Subgroup G) → ZMod 2) :
      pull f ∈ kFiniteSubmodule G ⊥ ↔ f ∈ cosetFiniteSubmodule G ⊥ :=
    cosetPullback_mem_kFiniteSubmodule_iff (⊥ : Subgroup G) f
  have hsub : Submodule.map pull.toLinearMap (cosetFiniteSubmodule G ⊥) =
      kFiniteSubmodule G ⊥ := by
    ext h
    simp only [Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hmem f).mpr hf
    · intro hh
      refine ⟨pull.symm h, ?_, pull.apply_symm_apply h⟩
      rw [← hmem, pull.apply_symm_apply]
      exact hh
  let qEquiv : ((G ⧸ (⊥ : Subgroup G) → ZMod 2) ⧸ cosetFiniteSubmodule G ⊥) ≃ₗ[ZMod 2]
      ((G → ZMod 2) ⧸ kFiniteSubmodule G ⊥) :=
    Submodule.Quotient.equiv (cosetFiniteSubmodule G ⊥) (kFiniteSubmodule G ⊥) pull hsub
  have hcomm (g : G) (x : (G ⧸ (⊥ : Subgroup G) → ZMod 2) ⧸ cosetFiniteSubmodule G ⊥) :
      qEquiv (quotCosetFiniteRepresentation G ⊥ g x) =
        quotKFiniteRepresentation G ⊥ g (qEquiv x) := by
    refine Quotient.inductionOn x fun f ↦ rfl
  let invEquiv : (quotCosetFiniteRepresentation G ⊥).invariants ≃ₗ[ZMod 2]
      (quotKFiniteRepresentation G ⊥).invariants :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨qEquiv x, fun g ↦ by rw [← hcomm, hx g]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨qEquiv.symm y, fun g ↦ qEquiv.injective (by
        rw [hcomm, qEquiv.apply_symm_apply, hy g])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (qEquiv.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (qEquiv.apply_symm_apply y)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (qEquiv.map_add _ _)
      map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (qEquiv.map_smul _ _) }
  rw [tildeEndCount_def, geomEndCount_def]
  exact (dimZ2_congr invEquiv).symm

variable {G : Type*} [Group G]

private lemma kFiniteSubmodule_le_of_isFiniteRelIndex {K K' : Subgroup G}
    (h : K'.IsFiniteRelIndex K) :
    kFiniteSubmodule G K ≤ kFiniteSubmodule G K' := by
  classical
  have : (K'.subgroupOf K).FiniteIndex := h.to_finiteIndex_subgroupOf
  have : Finite (K ⧸ K'.subgroupOf K) := Subgroup.finite_quotient_of_finiteIndex
  let _ : Fintype (K ⧸ K'.subgroupOf K) := Fintype.ofFinite _
  let T : Finset K := Finset.univ.image (Quotient.out : K ⧸ K'.subgroupOf K → K)
  intro f hf
  obtain ⟨F, hF⟩ := (mem_kFiniteSubmodule_iff K f).mp hf
  refine (mem_kFiniteSubmodule_iff K' f).mpr
    ⟨F.biUnion fun s ↦ T.image (fun t : K ↦ s * (t : G)), fun x hx ↦ ?_⟩
  obtain ⟨s, hsF, k, hkK, rfl⟩ := hF x hx
  let q : K ⧸ K'.subgroupOf K := (⟨k, hkK⟩ : K)
  let t : K := Quotient.out q
  have htT : t ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ q)
  have htk : (t⁻¹ * ⟨k, hkK⟩ : K) ∈ K'.subgroupOf K :=
    QuotientGroup.eq.mp (Quotient.out_eq' q)
  rw [Subgroup.mem_subgroupOf] at htk
  refine ⟨s * (t : G), Finset.mem_biUnion.mpr ⟨s, hsF, Finset.mem_image_of_mem _ htT⟩,
    (t : G)⁻¹ * k, htk, ?_⟩
  rw [mul_assoc, mul_inv_cancel_left]

/-- Commensurable subgroups of `G` define identical `K`-finite submodules `𝔉_K G`. -/
theorem kFiniteSubmodule_eq_of_commensurable {K K' : Subgroup G} (h : K.Commensurable K') :
    kFiniteSubmodule G K = kFiniteSubmodule G K' :=
  le_antisymm (kFiniteSubmodule_le_of_isFiniteRelIndex h.2)
    (kFiniteSubmodule_le_of_isFiniteRelIndex h.1)

/-- If $K$ and $K'$ are commensurable subgroups of $G$, then $\widetilde{e}(G, K) =
\widetilde{e}(G, K')$. -/
theorem tildeEndCount_eq_of_commensurable {K K' : Subgroup G} (h : K.Commensurable K') :
    tildeEndCount G K = tildeEndCount G K' := by
  have heq : kFiniteSubmodule G K = kFiniteSubmodule G K' :=
    kFiniteSubmodule_eq_of_commensurable h
  let qEquiv : ((G → ZMod 2) ⧸ kFiniteSubmodule G K) ≃ₗ[ZMod 2]
      ((G → ZMod 2) ⧸ kFiniteSubmodule G K') :=
    Submodule.quotEquivOfEq _ _ heq
  have hcomm (g : G) (x : (G → ZMod 2) ⧸ kFiniteSubmodule G K) :
      qEquiv (quotKFiniteRepresentation G K g x) =
        quotKFiniteRepresentation G K' g (qEquiv x) := by
    refine Quotient.inductionOn x fun f ↦ rfl
  let invEquiv : (quotKFiniteRepresentation G K).invariants ≃ₗ[ZMod 2]
      (quotKFiniteRepresentation G K').invariants :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨qEquiv x, fun g ↦ by rw [← hcomm, hx g]⟩
      invFun := fun ⟨y, hy⟩ ↦ ⟨qEquiv.symm y, fun g ↦ qEquiv.injective (by
        rw [hcomm, qEquiv.apply_symm_apply, hy g])⟩
      left_inv := fun ⟨x, _⟩ ↦ Subtype.ext (qEquiv.symm_apply_apply x)
      right_inv := fun ⟨y, _⟩ ↦ Subtype.ext (qEquiv.apply_symm_apply y)
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (qEquiv.map_add _ _)
      map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (qEquiv.map_smul _ _) }
  rw [tildeEndCount_def, tildeEndCount_def]
  exact dimZ2_congr invEquiv

/-- If $K \le G$ is finite, then $\widetilde{e}(G, K) = \widetilde{e}(G, \bot)$. -/
theorem tildeEndCount_eq_tildeEndCount_bot_of_finite (K : Subgroup G) [Finite K] :
    tildeEndCount G K = tildeEndCount G ⊥ :=
  tildeEndCount_eq_of_commensurable (Subgroup.Commensurable.bot_right_iff.mpr ‹Finite K›)

/-- If $G$ is finitely generated and $K \le G$ is finite, then $\widetilde{e}(G, K) = e(G)$. -/
theorem tildeEndCount_eq_groupEndCount_of_finite (K : Subgroup G) [Finite K] [Group.FG G] :
    tildeEndCount G K = Group.groupEndCount G := by
  rw [tildeEndCount_eq_tildeEndCount_bot_of_finite K, tildeEndCount_bot_eq_geomEndCount_bot G,
    geomEndCount_eq_pairEndCount ⊥, Group.groupEndCount_def]

end Commensurability

/-! ### 6. Finitely Generated Normal Subgroups -/

section NormalSubgroup

variable {G : Type*} [Group G]

private lemma pullback_mem_kFiniteSubmodule_iff_normal (K : Subgroup G) [K.Normal]
    (φ : G ⧸ K → ZMod 2) :
    (fun x : G ↦ φ (x : G ⧸ K)) ∈ kFiniteSubmodule G K ↔
      φ ∈ kFiniteSubmodule (G ⧸ K) ⊥ := by
  constructor
  · intro h
    have hcoset : φ ∈ cosetFiniteSubmodule G K :=
      (cosetPullback_mem_kFiniteSubmodule_iff K φ).mp h
    rw [mem_cosetFiniteSubmodule_iff] at hcoset
    rw [mem_kFiniteSubmodule_iff]
    classical
    refine ⟨hcoset.toFinset, fun q hq ↦ ⟨q, hcoset.mem_toFinset.mpr hq, 1, Subgroup.mem_bot.mpr rfl,
      (mul_one q).symm⟩⟩
  · intro h
    obtain ⟨F, hF⟩ := (mem_kFiniteSubmodule_iff (⊥ : Subgroup (G ⧸ K)) φ).mp h
    have hcoset : φ ∈ cosetFiniteSubmodule G K := by
      rw [mem_cosetFiniteSubmodule_iff]
      refine F.finite_toSet.subset fun q hq ↦ ?_
      obtain ⟨s, hs, k, hk, rfl⟩ := hF q hq
      rw [Subgroup.mem_bot] at hk
      simpa [hk] using hs
    exact (cosetPullback_mem_kFiniteSubmodule_iff K φ).mpr hcoset

/-- If $K \trianglelefteq G$ is a finitely generated normal subgroup, then
$\widetilde{e}(G, K) = \widetilde{e}(G/K, \bot)$. -/
theorem tildeEndCount_eq_tildeEndCount_quotient_of_normal (K : Subgroup G) [K.Normal]
    [Group.FG K] :
    tildeEndCount G K = tildeEndCount (G ⧸ K) ⊥ := by
  classical
  let pull : (G ⧸ K → ZMod 2) →ₗ[ZMod 2] (G → ZMod 2) :=
    { toFun := fun φ x ↦ φ (x : G ⧸ K)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hpull_eq (g : G) (φ : G ⧸ K → ZMod 2) :
      pull (leftMulRepresentation (G ⧸ K) (g : G ⧸ K) φ) =
        leftMulRepresentation G g (pull φ) := by
    ext x
    change φ ((QuotientGroup.mk' K g)⁻¹ * QuotientGroup.mk' K x) =
      φ (QuotientGroup.mk' K (g⁻¹ * x))
    rw [map_mul, map_inv]
  let qMap : ((G ⧸ K → ZMod 2) ⧸ kFiniteSubmodule (G ⧸ K) ⊥) →ₗ[ZMod 2]
      ((G → ZMod 2) ⧸ kFiniteSubmodule G K) :=
    (kFiniteSubmodule (G ⧸ K) ⊥).mapQ (kFiniteSubmodule G K) pull fun φ hφ ↦
      (pullback_mem_kFiniteSubmodule_iff_normal K φ).mpr hφ
  have hqMap_inj : Function.Injective qMap := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ, eq_bot_iff]
    intro q hq
    obtain ⟨φ, rfl⟩ := (kFiniteSubmodule (G ⧸ K) ⊥).mkQ_surjective q
    rw [Submodule.mem_bot, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    obtain ⟨ψ, hψ, hψφ⟩ := Submodule.mem_map.mp hq
    have hdiff : φ - ψ ∈ kFiniteSubmodule (G ⧸ K) ⊥ := by
      rw [← Submodule.Quotient.eq, ← Submodule.mkQ_apply, ← Submodule.mkQ_apply]
      exact hψφ.symm
    have hpψ : pull ψ ∈ kFiniteSubmodule G K := hψ
    have hpdiff : pull (φ - ψ) ∈ kFiniteSubmodule G K :=
      (pullback_mem_kFiniteSubmodule_iff_normal K (φ - ψ)).mpr hdiff
    rw [map_sub] at hpdiff
    have hpφ : pull φ ∈ kFiniteSubmodule G K := by
      simpa using (kFiniteSubmodule G K).add_mem hpdiff hpψ
    exact (pullback_mem_kFiniteSubmodule_iff_normal K φ).mp hpφ
  have hcomm (g : G) (q : (G ⧸ K → ZMod 2) ⧸ kFiniteSubmodule (G ⧸ K) ⊥) :
      qMap (quotKFiniteRepresentation (G ⧸ K) ⊥ (g : G ⧸ K) q) =
        quotKFiniteRepresentation G K g (qMap q) := by
    refine Quotient.inductionOn q fun φ ↦ ?_
    change Submodule.Quotient.mk (pull (leftMulRepresentation (G ⧸ K) (g : G ⧸ K) φ)) =
      Submodule.Quotient.mk (leftMulRepresentation G g (pull φ))
    rw [hpull_eq]
  let invMap : (quotKFiniteRepresentation (G ⧸ K) ⊥).invariants →ₗ[ZMod 2]
      (quotKFiniteRepresentation G K).invariants :=
    { toFun := fun ⟨q, hq⟩ ↦ ⟨qMap q, fun g ↦ by rw [← hcomm, hq (g : G ⧸ K)]⟩
      map_add' := fun ⟨_, _⟩ ⟨_, _⟩ ↦ Subtype.ext (qMap.map_add _ _)
      map_smul' := fun _ ⟨_, _⟩ ↦ Subtype.ext (qMap.map_smul _ _) }
  have hinvMap_inj : Function.Injective invMap := fun x y hxy ↦
    Subtype.ext (hqMap_inj (congrArg Subtype.val hxy))
  have hinvMap_surj : Function.Surjective invMap := by
    rintro ⟨z, hz⟩
    obtain ⟨f, rfl⟩ := (kFiniteSubmodule G K).mkQ_surjective z
    obtain ⟨T, hT_gen, hT_fin⟩ := Group.fg_iff.mp ‹Group.FG K›
    have ht_inv (t : K) : ∃ F : Finset G, ∀ x : G,
        f ((t : G)⁻¹ * x) ≠ f x → ∃ s ∈ F, ∃ k ∈ K, x = s * k := by
      have h := hz (t : G)
      change Submodule.Quotient.mk (leftMulRepresentation G (t : G) f) =
        Submodule.Quotient.mk f at h
      rw [Submodule.Quotient.eq, mem_kFiniteSubmodule_iff] at h
      obtain ⟨F, hF⟩ := h
      exact ⟨F, fun x hx ↦ hF x (sub_ne_zero.mpr hx)⟩
    choose F_t hF_t using ht_inv
    let B : Finset (G ⧸ K) := hT_fin.toFinset.biUnion fun t ↦
      (F_t t).image (QuotientGroup.mk : G → G ⧸ K)
    have hmk_one (k : K) : QuotientGroup.mk' K (k : G) = 1 := by
      rw [← MonoidHom.mem_ker, QuotientGroup.ker_mk']
      exact k.2
    have hconst_coset (q : G ⧸ K) (hqB : q ∉ B) (x y : G)
        (hx : (x : G ⧸ K) = q) (hy : (y : G ⧸ K) = q) : f y = f x := by
      have hyx_mem : y * x⁻¹ ∈ K := by
        have heq : QuotientGroup.mk' K y = QuotientGroup.mk' K x := hy.trans hx.symm
        rw [← QuotientGroup.ker_mk' K, MonoidHom.mem_ker, map_mul, map_inv, heq, mul_inv_cancel]
      let k₀ : K := ⟨y * x⁻¹, hyx_mem⟩
      have hk₀ : k₀ ∈ Subgroup.closure T := by rw [hT_gen]; trivial
      have hstep_gen (k : K) (hkT : k ∈ T) (x' : G) (hx' : (x' : G ⧸ K) = q) :
          f ((k : G) * x') = f x' := by
        have hkx'_coset : (((k : G) * x' : G) : G ⧸ K) = q := by
          change QuotientGroup.mk' K ((k : G) * x') = q
          rw [map_mul, hmk_one k, one_mul]
          exact hx'
        have hnot_mem' :
            (((k : G) * x' : G) : G ⧸ K) ∉
              (F_t k).image (QuotientGroup.mk : G → G ⧸ K) := by
          intro hmem
          apply hqB
          rw [← hkx'_coset]
          exact Finset.mem_biUnion.mpr ⟨k, hT_fin.mem_toFinset.mpr hkT, hmem⟩
        by_contra hne
        obtain ⟨s, hs, k', hk', hmul⟩ := hF_t k ((k : G) * x') (by
          rw [inv_mul_cancel_left]
          exact ne_comm.mp hne)
        apply hnot_mem'
        refine Finset.mem_image.mpr ⟨s, hs, ?_⟩
        rw [hmul]
        exact (QuotientGroup.eq.mpr (by simpa using hk')).symm
      have hall : ∀ (k : K), k ∈ Subgroup.closure T → ∀ x' : G, (x' : G ⧸ K) = q →
          f ((k : G) * x') = f x' := by
        intro k hk
        induction hk using Subgroup.closure_induction with
        | mem k hkT => exact hstep_gen k hkT
        | one => intro x' _; simp
        | mul a b _ _ iha ihb =>
          intro x' hx'
          have hbx' : (((b : G) * x' : G) : G ⧸ K) = q := by
            change QuotientGroup.mk' K ((b : G) * x') = q
            rw [map_mul, hmk_one b, one_mul]
            exact hx'
          change f (((a : G) * (b : G)) * x') = f x'
          rw [mul_assoc, iha ((b : G) * x') hbx', ihb x' hx']
        | inv a _ iha =>
          intro x' hx'
          have hax' : (((a⁻¹ : K) : G) * x' : G) = (a : G)⁻¹ * x' := rfl
          have hcoset : (((a : G)⁻¹ * x' : G) : G ⧸ K) = q := by
            change QuotientGroup.mk' K ((a : G)⁻¹ * x') = q
            rw [map_mul, map_inv, hmk_one a, inv_one, one_mul]
            exact hx'
          rw [hax']
          exact (iha ((a : G)⁻¹ * x') hcoset).symm.trans (by rw [mul_inv_cancel_left])
      have heq_y : f ((k₀ : G) * x) = f x := hall k₀ hk₀ x hx
      simpa [k₀] using heq_y
    let φ : G ⧸ K → ZMod 2 := fun q ↦ f (Quotient.out q)
    have hdiff_kfin : pull φ - f ∈ kFiniteSubmodule G K := by
      refine (mem_kFiniteSubmodule_iff K _).mpr ⟨B.image Quotient.out, fun x hx ↦ ?_⟩
      have hxB : (x : G ⧸ K) ∈ B := by
        by_contra hxnotB
        apply hx
        change φ (x : G ⧸ K) - f x = 0
        have heq := hconst_coset (x : G ⧸ K) hxnotB x (Quotient.out (x : G ⧸ K)) rfl
          (Quotient.out_eq' (x : G ⧸ K))
        rw [sub_eq_zero]
        exact heq
      refine ⟨Quotient.out (x : G ⧸ K), Finset.mem_image_of_mem _ hxB,
        (Quotient.out (x : G ⧸ K))⁻¹ * x,
        QuotientGroup.eq.mp (Quotient.out_eq' (x : G ⧸ K)),
        (mul_inv_cancel_left _ x).symm⟩
    have hmk_eq : Submodule.Quotient.mk (pull φ) = Submodule.Quotient.mk f :=
      (Submodule.Quotient.eq _).mpr hdiff_kfin
    have hφ_inv : (Submodule.Quotient.mk φ :
        (G ⧸ K → ZMod 2) ⧸ kFiniteSubmodule (G ⧸ K) ⊥) ∈
        (quotKFiniteRepresentation (G ⧸ K) ⊥).invariants := by
      rw [Representation.mem_invariants]
      intro q
      refine Quotient.inductionOn q fun g ↦ ?_
      change Submodule.Quotient.mk (leftMulRepresentation (G ⧸ K) (g : G ⧸ K) φ) =
        Submodule.Quotient.mk φ
      rw [Submodule.Quotient.eq, ← pullback_mem_kFiniteSubmodule_iff_normal K]
      change pull (leftMulRepresentation (G ⧸ K) (g : G ⧸ K) φ) - pull φ ∈ kFiniteSubmodule G K
      rw [hpull_eq, ← Submodule.Quotient.eq]
      change quotKFiniteRepresentation G K g (Submodule.Quotient.mk (pull φ)) =
        Submodule.Quotient.mk (pull φ)
      rw [hmk_eq]
      exact hz g
    refine ⟨⟨Submodule.Quotient.mk φ, hφ_inv⟩, Subtype.ext ?_⟩
    exact hmk_eq
  let e : (quotKFiniteRepresentation (G ⧸ K) ⊥).invariants ≃ₗ[ZMod 2]
      (quotKFiniteRepresentation G K).invariants :=
    LinearEquiv.ofBijective invMap ⟨hinvMap_inj, hinvMap_surj⟩
  rw [tildeEndCount_def, tildeEndCount_def]
  exact (dimZ2_congr e).symm

/-- If $G$ is finitely generated and $K \trianglelefteq G$ is a finitely generated normal subgroup,
then $\widetilde{e}(G, K) = e(G/K)$. -/
theorem tildeEndCount_eq_groupEndCount_quotient_of_normal (K : Subgroup G) [K.Normal]
    [Group.FG K] [Group.FG G] :
    tildeEndCount G K = Group.groupEndCount (G ⧸ K) := by
  have : Group.FG (G ⧸ K) := QuotientGroup.fg K
  rw [tildeEndCount_eq_tildeEndCount_quotient_of_normal K,
    tildeEndCount_bot_eq_geomEndCount_bot (G ⧸ K),
    geomEndCount_eq_pairEndCount (⊥ : Subgroup (G ⧸ K)),
    Group.groupEndCount_def]

end NormalSubgroup

end Papers.arxiv_1711_02251

end
