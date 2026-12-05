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
public import Papers.arxiv_1711_02251.RelativeEnds
public import Papers.arxiv_1711_02251.CosetGraph

import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.ContinuousOn
import Mathlib.Topology.Instances.ZMod

/-!
# Continuous Cocycle Superrigidity for Coinduced Actions (Theorem 1.1)

Formalization of Sections 4 and 5 (Theorem 1.1, Definitions 4.1--4.2, Lemma 4.3, Definition 5.1,
Lemma 5.2, and Propositions 5.3--5.4) of Yongle Jiang's *Continuous cocycle superrigidity for
coinduced actions and relative ends* (`arXiv:1711.02251v3`) under standard Lean axioms:

1. **Locality radius (Definition 4.1)**: `exists_cocycleLocalityRadius`,
   `cocycleLocalityRadius`, `cocycleLocalityRadius_spec`.
2. **Basepoint and finitely supported configurations (Definition 4.2)**:
   `baseConfig`, `baseConfig_smul`, `FinitelySupportedConfigs`,
   `smul_mem_finitelySupportedConfigs`, `configNorm`, `cosetNorm_le_configNorm`.
3. **Walk invariance for cocycle differences (Lemma 4.3)**: `cocycle_k_eqOn`,
   `cocycle_walk_eqOn`.
4. **Far elements and transfer map on finitely supported configurations (Definition 5.1,
   Lemma 5.2, Propositions 5.3--5.4)**: `cocycleAtBase`, `exists_far_element`,
   `cosetNorm_inv_eq`, `transferMapOnFinSupp`, `transferMapOnFinSupp_eq_of_far`,
   `cocycle_eq_transfer_on_finSupp`, `transferMapOnFinSupp_eqOn_ball`.
5. **Continuous cocycle superrigidity (Theorem 1.1) and non-vacuity**:
   `main_thm_1`, `main_thm_1_nonvacuous`.

## Source correspondence

* Section 1, Theorem 1.1 (L73–L75): `main_thm_1` (proved without the redundant assumptions
  `[Infinite G]`, `[MetrizableSpace X]`, `[ContinuousConstSMul K X]`, `[DiscreteTopology G]`,
  and `[Countable H]`).
* Section 4, Definition 4.1 (L252–L254): `exists_cocycleLocalityRadius`,
  `cocycleLocalityRadius`, `cocycleLocalityRadius_spec`.
* Section 4, Definition 4.2 (L256–L258): `baseConfig`, `baseConfig_smul`,
  `FinitelySupportedConfigs`, `smul_mem_finitelySupportedConfigs`, `configNorm`,
  `cosetNorm_le_configNorm`.
* Section 4, Lemma 4.3 (L260–L316): `cocycle_k_eqOn`, `cocycle_walk_eqOn`.
* Section 5, Definition 5.1 (L327–L331): `cocycleAtBase`, `exists_far_element`,
  `transferMapOnFinSupp`.
* Section 5, Lemma 5.2 (L335–L347): `transferMapOnFinSupp_eq_of_far`.
* Section 5, Proposition 5.3 (L351–L366): `cocycle_eq_transfer_on_finSupp`.
* Section 5, Proposition 5.4 (L369–L379): `transferMapOnFinSupp_eqOn_ball`.
* Section 5, Proof of Theorem 1.1 (L385–L404): `main_thm_1`.
-/

public section

namespace Papers.arxiv_1711_02251

open Filter Function Set TopologicalSpace
open scoped Pointwise

/-! ### 1. Cocycle Locality Radius (Definition 4.1) -/

section LocalityRadius

/-- Given a finite generating set `S` of `G` and a continuous cocycle `c` on `CoinducedSpace L X`
into a discrete group `H`, there exists a radius `L_rad` such that `c s y` depends only on the
restriction of `y` to `cosetBall S K L_rad K` for every `s ∈ S`. -/
theorem exists_cocycleLocalityRadius {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c) :
    ∃ L_rad : ℕ, ∀ s ∈ S, ∀ y z : CoinducedSpace L X,
      (∀ q ∈ cosetBall S K L_rad ((1 : G) : G ⧸ K), y q = z q) → c s y = c s z := by
  classical
  have hconn : (connerMihalikGraph S K).Connected := connerMihalikGraph_connected hGen
  let F : G → Finset (G ⧸ K) := fun s ↦ (hc.exists_finset_eqOn s).choose
  have hF_spec (s : G) : ∀ y z : CoinducedSpace L X,
      (∀ q ∈ F s, y q = z q) → c s y = c s z :=
    (hc.exists_finset_eqOn s).choose_spec
  let U : Finset (G ⧸ K) := hFin.toFinset.biUnion F
  let L_rad : ℕ := U.sup (cosetNorm S K)
  refine ⟨L_rad, fun s hs y z hyz ↦ hF_spec s y z fun q hq ↦ ?_⟩
  have hqU : q ∈ U := Finset.mem_biUnion.mpr ⟨s, hFin.mem_toFinset.mpr hs, hq⟩
  have hle : cosetNorm S K q ≤ L_rad := Finset.le_sup (f := cosetNorm S K) hqU
  exact hyz q ((mem_cosetBall_one_iff hconn).mpr hle)

/-- A locality radius `L_rad` for a continuous cocycle `c` with respect to a finite generating
set `S`. -/
noncomputable def cocycleLocalityRadius {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    (S : Set G) (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c) : ℕ :=
  (exists_cocycleLocalityRadius hFin hGen hc).choose

/-- Definitional specification of `cocycleLocalityRadius`: for each `s ∈ S`, `c s y` is
determined by the restriction of `y` to the closed ball of radius `cocycleLocalityRadius`. -/
theorem cocycleLocalityRadius_spec {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {S : Set G} (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    {s : G} (hs : s ∈ S) {y z : CoinducedSpace L X}
    (hyz : ∀ q ∈ cosetBall S K (cocycleLocalityRadius S hFin hGen hc) ((1 : G) : G ⧸ K),
      y q = z q) :
    c s y = c s z :=
  (exists_cocycleLocalityRadius hFin hGen hc).choose_spec s hs y z hyz

end LocalityRadius

/-! ### 2. Base Configuration and Configuration Norm (Definition 4.2) -/

section FinitelySupportedConfigs

/-- The constant configuration `overline{0}` at a point `x₀ : X` in `CoinducedSpace L X`. -/
def baseConfig {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    {X : Type*} (x₀ : X) : CoinducedSpace L X :=
  CoinducedSpace.const L x₀

/-- Definitional equation for `baseConfig`. -/
lemma baseConfig_def {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    {X : Type*} (x₀ : X) :
    baseConfig L x₀ = CoinducedSpace.const L x₀ := by rfl

/-- Evaluation of `baseConfig L x₀` at any coset yields `x₀`. -/
@[simp]
lemma baseConfig_apply {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    {X : Type*} (x₀ : X) (q : G ⧸ K) :
    baseConfig L x₀ q = x₀ := by rfl

/-- If `x₀` is fixed by `K`, then `baseConfig L x₀` is fixed by the coinduced `G`-action. -/
theorem baseConfig_smul {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    {X : Type*} [MulAction K X] {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀) (g : G) :
    g • baseConfig L x₀ = baseConfig L x₀ := by
  ext q
  rw [CoinducedSpace.smul_apply, baseConfig_apply, baseConfig_apply, hx₀]

/-- The set `Δ(overline{0})` of configurations agreeing with `x₀` at all but finitely many
cosets. -/
def FinitelySupportedConfigs {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} (x₀ : X) : Set (CoinducedSpace L X) :=
  { y : CoinducedSpace L X | { q : G ⧸ K | y q ≠ x₀ }.Finite }

/-- Definitional equation for `FinitelySupportedConfigs`. -/
lemma finitelySupportedConfigs_def {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} (x₀ : X) :
    FinitelySupportedConfigs L x₀ =
      { y : CoinducedSpace L X | { q : G ⧸ K | y q ≠ x₀ }.Finite } := by rfl

/-- Membership characterization for `FinitelySupportedConfigs`. -/
@[simp]
lemma mem_finitelySupportedConfigs_iff {G : Type*} [Group G] {K : Subgroup G}
    {L : CosetSection K} {X : Type*} {x₀ : X} {y : CoinducedSpace L X} :
    y ∈ FinitelySupportedConfigs L x₀ ↔ { q : G ⧸ K | y q ≠ x₀ }.Finite := by
  rfl

/-- The constant configuration `baseConfig L x₀` belongs to `FinitelySupportedConfigs L x₀`. -/
lemma baseConfig_mem_finitelySupportedConfigs {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} (x₀ : X) :
    baseConfig L x₀ ∈ FinitelySupportedConfigs L x₀ := by
  simp

/-- When `x₀` is `K`-fixed, `FinitelySupportedConfigs L x₀` is invariant under the coinduced
`G`-action. -/
theorem smul_mem_finitelySupportedConfigs {G : Type*} [Group G] {K : Subgroup G}
    {L : CosetSection K} {X : Type*} [MulAction K X] {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    {y : CoinducedSpace L X} (hy : y ∈ FinitelySupportedConfigs L x₀) (g : G) :
    g • y ∈ FinitelySupportedConfigs L x₀ := by
  rw [mem_finitelySupportedConfigs_iff] at hy ⊢
  refine (hy.image (g • ·)).subset fun q hq ↦ ?_
  rw [Set.mem_ofPred_eq, CoinducedSpace.smul_apply] at hq
  refine ⟨g⁻¹ • q, ?_, smul_inv_smul g q⟩
  intro heq
  apply hq
  rw [heq, hx₀]

/-- The configuration norm `‖y‖ := sup { |q| : y q ≠ x₀ }` of a configuration `y`. -/
noncomputable def configNorm {G : Type*} [Group G] (S : Set G) (K : Subgroup G)
    {L : CosetSection K} {X : Type*} (x₀ : X) (y : CoinducedSpace L X) : ℕ :=
  sSup (cosetNorm S K '' { q : G ⧸ K | y q ≠ x₀ })

/-- Definitional equation for `configNorm`. -/
lemma configNorm_def {G : Type*} [Group G] (S : Set G) (K : Subgroup G)
    {L : CosetSection K} {X : Type*} (x₀ : X) (y : CoinducedSpace L X) :
    configNorm S K x₀ y = sSup (cosetNorm S K '' { q : G ⧸ K | y q ≠ x₀ }) := by rfl

/-- For `y ∈ FinitelySupportedConfigs L x₀`, any coset where `y q ≠ x₀` has `cosetNorm` bounded
by `configNorm S K x₀ y`. -/
theorem cosetNorm_le_configNorm {G : Type*} [Group G] (S : Set G) {K : Subgroup G}
    {L : CosetSection K} {X : Type*} {x₀ : X} {y : CoinducedSpace L X}
    (hy : y ∈ FinitelySupportedConfigs L x₀) {q : G ⧸ K} (hq : y q ≠ x₀) :
    cosetNorm S K q ≤ configNorm S K x₀ y := by
  rw [configNorm_def]
  exact le_csSup ((hy.image (cosetNorm S K)).bddAbove) ⟨q, hq, rfl⟩

/-- If `y ∈ FinitelySupportedConfigs L x₀` and `configNorm S K x₀ y < cosetNorm S K q`, then
`y q = x₀`. -/
theorem eq_of_configNorm_lt {G : Type*} [Group G] {S : Set G} {K : Subgroup G}
    {L : CosetSection K} {X : Type*} {x₀ : X} {y : CoinducedSpace L X}
    (hy : y ∈ FinitelySupportedConfigs L x₀) {q : G ⧸ K}
    (hq : configNorm S K x₀ y < cosetNorm S K q) :
    y q = x₀ := by
  by_contra hne
  exact not_le_of_gt hq (cosetNorm_le_configNorm S hy hne)

/-- If `y q = x₀` whenever `r < cosetNorm S K q`, then `configNorm S K x₀ y ≤ r`. -/
theorem configNorm_le_of_forall_eq {G : Type*} [Group G] {S : Set G} {K : Subgroup G}
    {L : CosetSection K} {X : Type*} {x₀ : X} {y : CoinducedSpace L X} {r : ℕ}
    (h : ∀ q : G ⧸ K, r < cosetNorm S K q → y q = x₀) :
    configNorm S K x₀ y ≤ r := by
  rw [configNorm_def]
  by_cases hne : (cosetNorm S K '' { q : G ⧸ K | y q ≠ x₀ }).Nonempty
  · refine csSup_le hne ?_
    rintro _ ⟨q, hq, rfl⟩
    by_contra hgt
    exact hq (h q (not_le.mp hgt))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, csSup_empty]
    exact Nat.zero_le r

end FinitelySupportedConfigs

/-! ### 3. Walk Invariance for Cocycle Differences (Lemma 4.3) -/

section WalkInvariance

/-- If `G` and `K ≤ G` are finitely generated, there exists a finite symmetric generating set
`S` of `G` such that `K ≤ Subgroup.closure (S ∩ (K : Set G))`. -/
theorem exists_finite_symm_generating_set_with_subgroup {G : Type*} [Group G]
    [Group.FG G] (K : Subgroup G) [Group.FG K] :
    ∃ S : Set G, S.Finite ∧ S⁻¹ ⊆ S ∧ Subgroup.closure S = ⊤ ∧
      K ≤ Subgroup.closure (S ∩ (K : Set G)) := by
  obtain ⟨S₀, hS₀_gen, hS₀_fin⟩ := Group.fg_iff.mp ‹Group.FG G›
  obtain ⟨T₀, hT₀_gen, hT₀_fin⟩ := Group.fg_iff.mp ‹Group.FG K›
  let T : Set G := Subtype.val '' T₀
  have hT_fin : T.Finite := hT₀_fin.image _
  have hT_sub : T ⊆ (K : Set G) := by
    rintro x ⟨k, _, rfl⟩
    exact k.2
  have hT_gen : Subgroup.closure T = K := by
    change Subgroup.closure (K.subtype '' T₀) = K
    rw [← MonoidHom.map_closure, hT₀_gen, ← MonoidHom.range_eq_map, K.range_subtype]
  let U : Set G := S₀ ∪ T
  let S : Set G := U ∪ U⁻¹
  refine ⟨S, (hS₀_fin.union hT_fin).union (hS₀_fin.union hT_fin).inv, ?_, ?_, ?_⟩
  · intro x hx
    rw [Set.mem_inv] at hx
    rcases hx with h | h
    · exact Or.inr (Set.mem_inv.mpr (by simpa using h))
    · exact Or.inl (by simpa using h)
  · rw [eq_top_iff, ← hS₀_gen]
    exact Subgroup.closure_mono (Set.subset_union_left.trans Set.subset_union_left)
  · conv_lhs => rw [← hT_gen]
    refine Subgroup.closure_mono fun x hx ↦ ⟨?_, hT_sub hx⟩
    exact Or.inl (Or.inr hx)

private lemma smul_mem_cosetBall {G : Type*} [Group G] {S : Set G} {K : Subgroup G}
    {r : ℕ} (g : G) {q : G ⧸ K} (hq : q ∈ cosetBall S K r ((1 : G) : G ⧸ K)) :
    g • q ∈ cosetBall S K r (g : G ⧸ K) := by
  rw [mem_cosetBall_iff] at hq ⊢
  obtain ⟨p, hp⟩ := hq
  have hg1 : (g : G ⧸ K) = g • ((1 : G) : G ⧸ K) := by
    change (g : G ⧸ K) = ((g * 1 : G) : G ⧸ K)
    rw [mul_one]
  have hsrc : (connerMihalikGraph_smulIso S K g).toHom ((1 : G) : G ⧸ K) = (g : G ⧸ K) := by
    change connerMihalikGraph_smulIso S K g ((1 : G) : G ⧸ K) = (g : G ⧸ K)
    rw [connerMihalikGraph_smulIso_apply, ← hg1]
  have hdst : (connerMihalikGraph_smulIso S K g).toHom q = g • q :=
    connerMihalikGraph_smulIso_apply S K g q
  refine ⟨(p.map (connerMihalikGraph_smulIso S K g).toHom).copy hsrc hdst, ?_⟩
  simpa using hp

private lemma mk_mul_mem_eq {G : Type*} [Group G] {K : Subgroup G} (g : G)
    {k : G} (hk : k ∈ K) :
    ((g * k : G) : G ⧸ K) = (g : G ⧸ K) := by
  change Quotient.mk _ (g * k) = Quotient.mk _ g
  rw [QuotientGroup.eq]
  simpa using K.inv_mem hk

/-- For `k ∈ K` and any `g : G`, if `y` and `z` agree on `cosetBall S K L_rad (g : G ⧸ K)`, then
`c k (g⁻¹ • y) = c k (g⁻¹ • z)`. -/
theorem cocycle_k_eqOn {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [MulAction K X]
    {S : Set G} (hK : K ≤ Subgroup.closure (S ∩ (K : Set G)))
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c) {L_rad : ℕ}
    (hL : ∀ s ∈ S, ∀ y z : CoinducedSpace L X,
      (∀ q ∈ cosetBall S K L_rad ((1 : G) : G ⧸ K), y q = z q) → c s y = c s z)
    {k : G} (hk : k ∈ K) (g : G) {y z : CoinducedSpace L X}
    (hyz : ∀ q ∈ cosetBall S K L_rad (g : G ⧸ K), y q = z q) :
    c k (g⁻¹ • y) = c k (g⁻¹ • z) := by
  have hk_cl : k ∈ Subgroup.closure (S ∩ (K : Set G)) := hK hk
  have hcl_le : Subgroup.closure (S ∩ (K : Set G)) ≤ K :=
    (Subgroup.closure_le K).mpr Set.inter_subset_right
  revert g y z hyz
  refine Subgroup.closure_induction
    (p := fun k _ ↦ ∀ (g : G) {y z : CoinducedSpace L X},
      (∀ q ∈ cosetBall S K L_rad (g : G ⧸ K), y q = z q) →
      c k (g⁻¹ • y) = c k (g⁻¹ • z))
    ?_ ?_ ?_ ?_ hk_cl
  · intro t ht g y z hyz
    refine hL t ht.1 (g⁻¹ • y) (g⁻¹ • z) fun q hq ↦ ?_
    rw [CoinducedSpace.smul_apply, CoinducedSpace.smul_apply, inv_inv]
    congr 1
    exact hyz (g • q) (smul_mem_cosetBall g hq)
  · intro g y z _
    rw [hc.one, hc.one]
  · intro a b ha hb iha ihb g y z hyz
    have hbK : b ∈ K := hcl_le hb
    rw [hc.mul, hc.mul, ihb g hyz]
    congr 1
    have hsmul_y : b • (g⁻¹ • y) = (g * b⁻¹)⁻¹ • y := by
      rw [← mul_smul, mul_inv_rev, inv_inv]
    have hsmul_z : b • (g⁻¹ • z) = (g * b⁻¹)⁻¹ • z := by
      rw [← mul_smul, mul_inv_rev, inv_inv]
    rw [hsmul_y, hsmul_z]
    refine iha (g * b⁻¹) fun q hq ↦ hyz q ?_
    rwa [mk_mul_mem_eq g (K.inv_mem hbK)] at hq
  · intro a ha iha g y z hyz
    have haK : a ∈ K := hcl_le ha
    have heq_y : c a ((g * a)⁻¹ • y) * c a⁻¹ (g⁻¹ • y) = 1 := by
      have h1 := hc.one (g⁻¹ • y)
      rw [← mul_inv_cancel a, hc.mul, ← mul_smul, ← mul_inv_rev] at h1
      exact h1
    have heq_z : c a ((g * a)⁻¹ • z) * c a⁻¹ (g⁻¹ • z) = 1 := by
      have h1 := hc.one (g⁻¹ • z)
      rw [← mul_inv_cancel a, hc.mul, ← mul_smul, ← mul_inv_rev] at h1
      exact h1
    have hca : c a ((g * a)⁻¹ • y) = c a ((g * a)⁻¹ • z) := by
      refine iha (g * a) fun q hq ↦ hyz q ?_
      rwa [mk_mul_mem_eq g haK] at hq
    have hy_inv : c a⁻¹ (g⁻¹ • y) = (c a ((g * a)⁻¹ • y))⁻¹ :=
      eq_inv_of_mul_eq_one_right heq_y
    have hz_inv : c a⁻¹ (g⁻¹ • z) = (c a ((g * a)⁻¹ • z))⁻¹ :=
      eq_inv_of_mul_eq_one_right heq_z
    rw [hy_inv, hz_inv, hca]

/-- **Lemma 4.3**: along any walk `w` from `(g₀ : G ⧸ K)` to `(gₙ : G ⧸ K)`
in `connerMihalikGraph S K`, if `y` and `z` agree on the `L_rad`-neighborhood of `w.support`, then
`c gₙ⁻¹ y * (c g₀⁻¹ y)⁻¹ = c gₙ⁻¹ z * (c g₀⁻¹ z)⁻¹`. -/
theorem cocycle_walk_eqOn {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [TopologicalSpace X] [MulAction K X]
    {S : Set G} (hSymm : S⁻¹ ⊆ S) (hK : K ≤ Subgroup.closure (S ∩ (K : Set G)))
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c) {L_rad : ℕ}
    (hL : ∀ s ∈ S, ∀ y z : CoinducedSpace L X,
      (∀ q ∈ cosetBall S K L_rad ((1 : G) : G ⧸ K), y q = z q) → c s y = c s z)
    {q₀ qₙ : G ⧸ K} (w : (connerMihalikGraph S K).Walk q₀ qₙ)
    {g₀ gₙ : G} (hg₀ : (g₀ : G ⧸ K) = q₀) (hgₙ : (gₙ : G ⧸ K) = qₙ)
    {y z : CoinducedSpace L X}
    (hyz : ∀ q ∈ cosetNbhd S K L_rad { q | q ∈ w.support }, y q = z q) :
    c gₙ⁻¹ y * (c g₀⁻¹ y)⁻¹ = c gₙ⁻¹ z * (c g₀⁻¹ z)⁻¹ := by
  induction w generalizing g₀ with
  | @nil q =>
    have hmem : g₀⁻¹ * gₙ ∈ K := QuotientGroup.eq.mp (hg₀.trans hgₙ.symm)
    have hk : gₙ⁻¹ * g₀ ∈ K := by
      rw [show gₙ⁻¹ * g₀ = (g₀⁻¹ * gₙ)⁻¹ by group]
      exact K.inv_mem hmem
    have hrew (w₀ : CoinducedSpace L X) :
        c gₙ⁻¹ w₀ * (c g₀⁻¹ w₀)⁻¹ = c (gₙ⁻¹ * g₀) (g₀⁻¹ • w₀) := by
      conv_lhs => rw [show gₙ⁻¹ = (gₙ⁻¹ * g₀) * g₀⁻¹ by group]
      rw [hc.mul, mul_inv_cancel_right]
    rw [hrew y, hrew z]
    refine cocycle_k_eqOn hK hc hL hk g₀ fun q' hq' ↦ hyz q' ?_
    rw [hg₀, cosetBall_eq_cosetNbhd_singleton, mem_cosetNbhd_iff] at hq'
    rcases hq' with ⟨t, ht, p, hp⟩
    rw [mem_cosetNbhd_iff]
    exact ⟨t, by simpa using ht, p, hp⟩
  | @cons q₀ q₁ qₙ hadj w' ih =>
    obtain ⟨g₁', hg₁'⟩ := QuotientGroup.mk_surjective q₁
    have hadj' : (connerMihalikGraph S K).Adj (g₀ : G ⧸ K) (g₁' : G ⧸ K) := by
      rwa [hg₀, hg₁']
    obtain ⟨_, s, hs, k₀, hk₀, hmk⟩ :=
      (connerMihalikGraph_adj_mk_iff_exists_mul hSymm K).mp hadj'
    let g₁ : G := g₀ * k₀ * s
    have hg₁ : (g₁ : G ⧸ K) = q₁ := hmk.trans hg₁'
    have hyz' : ∀ q ∈ cosetNbhd S K L_rad { q | q ∈ w'.support }, y q = z q := by
      intro q hq
      rw [mem_cosetNbhd_iff] at hq
      rcases hq with ⟨t, ht, p, hp⟩
      change t ∈ w'.support at ht
      exact hyz q (mem_cosetNbhd_iff.mpr
        ⟨t, by simp only [Set.mem_ofPred_eq, SimpleGraph.Walk.support_cons,
          List.mem_cons]; exact Or.inr ht, p, hp⟩)
    have h_ih : c gₙ⁻¹ y * (c g₁⁻¹ y)⁻¹ = c gₙ⁻¹ z * (c g₁⁻¹ z)⁻¹ :=
      ih hg₁ hgₙ hyz'
    have hball_q₀ : ∀ q ∈ cosetBall S K L_rad (g₀ : G ⧸ K), y q = z q := fun q hq ↦ by
      rw [hg₀, cosetBall_eq_cosetNbhd_singleton, mem_cosetNbhd_iff] at hq
      rcases hq with ⟨t, ht, p, hp⟩
      exact hyz q (mem_cosetNbhd_iff.mpr ⟨t, by simp at ht; simp [ht], p, hp⟩)
    have hk₀_inv : c k₀⁻¹ (g₀⁻¹ • y) = c k₀⁻¹ (g₀⁻¹ • z) :=
      cocycle_k_eqOn hK hc hL (K.inv_mem hk₀) g₀ hball_q₀
    have hs_inv : s⁻¹ ∈ S := hSymm (by simpa using hs)
    have hcs_inv :
        c s⁻¹ ((k₀⁻¹ * g₀⁻¹) • y) = c s⁻¹ ((k₀⁻¹ * g₀⁻¹) • z) := by
      refine hL s⁻¹ hs_inv ((k₀⁻¹ * g₀⁻¹) • y) ((k₀⁻¹ * g₀⁻¹) • z) fun q hq ↦ ?_
      rw [CoinducedSpace.smul_apply, CoinducedSpace.smul_apply]
      congr 1
      have hinv : (k₀⁻¹ * g₀⁻¹)⁻¹ • q = (g₀ * k₀) • q := by
        simp only [mul_inv_rev, inv_inv]
      rw [hinv]
      refine hball_q₀ ((g₀ * k₀) • q) ?_
      have hsm := smul_mem_cosetBall (g₀ * k₀) hq
      rwa [mk_mul_mem_eq g₀ hk₀] at hsm
    have hstep (w₀ : CoinducedSpace L X) :
        c g₁⁻¹ w₀ * (c g₀⁻¹ w₀)⁻¹ =
          c s⁻¹ ((k₀⁻¹ * g₀⁻¹) • w₀) * c k₀⁻¹ (g₀⁻¹ • w₀) := by
      have hg₁_inv : g₁⁻¹ = s⁻¹ * (k₀⁻¹ * g₀⁻¹) := by simp [g₁, mul_assoc]
      rw [hg₁_inv, hc.mul, hc.mul, mul_assoc, mul_inv_cancel_right]
    have hstep_eq : c g₁⁻¹ y * (c g₀⁻¹ y)⁻¹ = c g₁⁻¹ z * (c g₀⁻¹ z)⁻¹ := by
      rw [hstep y, hstep z, hcs_inv, hk₀_inv]
    calc c gₙ⁻¹ y * (c g₀⁻¹ y)⁻¹
        = (c gₙ⁻¹ y * (c g₁⁻¹ y)⁻¹) * (c g₁⁻¹ y * (c g₀⁻¹ y)⁻¹) := by group
      _ = (c gₙ⁻¹ z * (c g₁⁻¹ z)⁻¹) * (c g₁⁻¹ z * (c g₀⁻¹ z)⁻¹) := by rw [h_ih, hstep_eq]
      _ = c gₙ⁻¹ z * (c g₀⁻¹ z)⁻¹ := by group

end WalkInvariance

/-! ### 4. Transfer Map on `Δ(overline{0})` (Def 5.1, Lem 5.2, Props 5.3–5.4) -/

section TransferMap

/-- The homomorphism `φ(g) := c g (baseConfig L x₀)` associated with a `K`-fixed point `x₀`. -/
def cocycleAtBase {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [MulAction K X]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X]
    (c : G → CoinducedSpace L X → H) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    (hc : IsContinuousCocycle c) : G →* H where
  toFun g := c g (baseConfig L x₀)
  map_one' := hc.one (baseConfig L x₀)
  map_mul' g₁ g₂ := by
    rw [hc.mul, baseConfig_smul L hx₀ g₂]

/-- Evaluation of `cocycleAtBase`. -/
@[simp]
lemma cocycleAtBase_apply {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [MulAction K X]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace X]
    (c : G → CoinducedSpace L X → H) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    (hc : IsContinuousCocycle c) (g : G) :
    cocycleAtBase c hx₀ hc g = c g (baseConfig L x₀) := by rfl

/-- When `K` is commensurated in `G` and `tildeEndCount G K = 1`, for any `R : ℕ` there exists
`g : G` such that both `|gK| > R` and `|g⁻¹K| > R`. -/
theorem exists_far_element {G : Type*} [Group G]
    {S : Set G} {K : Subgroup G}
    (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hEnd : tildeEndCount G K = 1) (R : ℕ) :
    ∃ g : G, R < cosetNorm S K (g : G ⧸ K) ∧ R < cosetNorm S K ((g⁻¹ : G) : G ⧸ K) := by
  classical
  by_contra hnone
  push Not at hnone
  have hLF : (connerMihalikGraph S K).LocallyFinite :=
    connerMihalikGraph_locallyFinite hComm hFin
  have hconn : (connerMihalikGraph S K).Connected := connerMihalikGraph_connected hGen
  have hB_fin : (cosetBall S K R ((1 : G) : G ⧸ K)).Finite :=
    finite_cosetBall hLF R ((1 : G) : G ⧸ K)
  let F₀ : Finset G := hB_fin.toFinset.image Quotient.out
  let F : Finset G := insert 1 (F₀ ∪ F₀.image (·⁻¹))
  have hcov : ∀ g : G, ∃ s ∈ F, ∃ t ∈ F, ∃ k ∈ K, g = s * k * t := fun g ↦ by
    by_cases hg : R < cosetNorm S K (g : G ⧸ K)
    · have hle : cosetNorm S K ((g⁻¹ : G) : G ⧸ K) ≤ R := hnone g hg
      have hmem : ((g⁻¹ : G) : G ⧸ K) ∈ hB_fin.toFinset :=
        hB_fin.mem_toFinset.mpr ((mem_cosetBall_one_iff hconn).mpr hle)
      let s := Quotient.out ((g⁻¹ : G) : G ⧸ K)
      have hsF₀ : s ∈ F₀ := Finset.mem_image_of_mem _ hmem
      have hs_invF : s⁻¹ ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hsF₀))
      have hk_mem : s⁻¹ * g⁻¹ ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' ((g⁻¹ : G) : G ⧸ K))
      refine ⟨1, Finset.mem_insert_self _ _, s⁻¹, hs_invF, g * s, ?_, by group⟩
      rw [show g * s = (s⁻¹ * g⁻¹)⁻¹ by group]
      exact K.inv_mem hk_mem
    · have hle : cosetNorm S K (g : G ⧸ K) ≤ R := not_lt.mp hg
      have hmem : (g : G ⧸ K) ∈ hB_fin.toFinset :=
        hB_fin.mem_toFinset.mpr ((mem_cosetBall_one_iff hconn).mpr hle)
      let s := Quotient.out (g : G ⧸ K)
      have hsF : s ∈ F :=
        Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hmem))
      have hk_mem : s⁻¹ * g ∈ K := QuotientGroup.eq.mp (Quotient.out_eq' (g : G ⧸ K))
      exact ⟨s, hsF, 1, Finset.mem_insert_self _ _, s⁻¹ * g, hk_mem, by group⟩
  have hfinIdx : K.FiniteIndex := finiteIndex_of_eq_biUnion_left_right K F hcov
  have h0 : tildeEndCount G K = 0 := (tildeEndCount_eq_zero_iff_finiteIndex K).mpr hfinIdx
  rw [hEnd] at h0
  exact absurd h0 (by decide)

private lemma cosetNorm_inv_le_of_walk {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ ⊆ S)
    {K : Subgroup G} {q₁ q₂ : G ⧸ K} (p : (connerMihalikGraph S K).Walk q₁ q₂)
    {g₁ g₂ : G} (hg₁ : (g₁ : G ⧸ K) = q₁) (hg₂ : (g₂ : G ⧸ K) = q₂) :
    ∃ p' : (connerMihalikGraph S K).Walk ((1 : G) : G ⧸ K) (((g₁⁻¹ * g₂)⁻¹ : G) : G ⧸ K),
      p'.length ≤ p.length := by
  induction p generalizing g₁ with
  | @nil q =>
    have hmem : g₁⁻¹ * g₂ ∈ K := QuotientGroup.eq.mp (hg₁.trans hg₂.symm)
    have hmk : (((g₁⁻¹ * g₂)⁻¹ : G) : G ⧸ K) = ((1 : G) : G ⧸ K) := by
      change Quotient.mk _ (g₁⁻¹ * g₂)⁻¹ = Quotient.mk _ 1
      rw [QuotientGroup.eq]
      simpa using hmem
    refine ⟨(SimpleGraph.Walk.nil (u := ((1 : G) : G ⧸ K))).copy rfl hmk.symm, ?_⟩
    rw [SimpleGraph.Walk.length_copy]
    exact Nat.zero_le _
  | @cons q₀ q₁ q₂ hadj p' ih =>
    obtain ⟨g₁', hg₁'⟩ := QuotientGroup.mk_surjective q₁
    have hadj' : (connerMihalikGraph S K).Adj (g₁ : G ⧸ K) (g₁' : G ⧸ K) := by
      rwa [hg₁, hg₁']
    obtain ⟨_, s, hs, k, hk, hmk⟩ :=
      (connerMihalikGraph_adj_mk_iff_exists_mul hSymm K).mp hadj'
    let m₁ : G := g₁ * k * s
    have hm₁ : (m₁ : G ⧸ K) = q₁ := hmk.trans hg₁'
    obtain ⟨w', hw'⟩ := ih hm₁ hg₂
    let a : G := (m₁⁻¹ * g₂)⁻¹
    let b : G := (g₁⁻¹ * g₂)⁻¹
    have hab_mul : ((a * 1 * s⁻¹ : G) : G ⧸ K) = (b : G ⧸ K) := by
      have heq : a * 1 * s⁻¹ = b * k := by simp [a, b, m₁, mul_assoc]
      rw [heq]
      exact mk_mul_mem_eq b hk
    by_cases heq : (a : G ⧸ K) = (b : G ⧸ K)
    · refine ⟨w'.copy rfl heq, ?_⟩
      rw [SimpleGraph.Walk.length_copy]
      exact hw'.trans (Nat.le_succ _)
    · have hadj_ab : (connerMihalikGraph S K).Adj (a : G ⧸ K) (b : G ⧸ K) :=
        (connerMihalikGraph_adj_mk_iff_exists_mul hSymm K).mpr
          ⟨heq, s⁻¹, hSymm (by simpa using hs), 1, K.one_mem, hab_mul⟩
      refine ⟨w'.concat hadj_ab, ?_⟩
      rw [SimpleGraph.Walk.length_concat]
      exact Nat.succ_le_succ hw'

/-- When `S` is a symmetric generating set of `G`, `|g⁻¹K| = |gK|` in `connerMihalikGraph S K`. -/
theorem cosetNorm_inv_eq {G : Type*} [Group G] {S : Set G} (hSymm : S⁻¹ ⊆ S)
    (hGen : Subgroup.closure S = ⊤) (K : Subgroup G) (g : G) :
    cosetNorm S K ((g⁻¹ : G) : G ⧸ K) = cosetNorm S K (g : G ⧸ K) := by
  have hconn := connerMihalikGraph_connected (K := K) hGen
  have hle : ∀ x : G, cosetNorm S K ((x⁻¹ : G) : G ⧸ K) ≤ cosetNorm S K (x : G ⧸ K) := fun x ↦ by
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_dist ((1 : G) : G ⧸ K) (x : G ⧸ K)
    obtain ⟨p', hp'⟩ := cosetNorm_inv_le_of_walk hSymm p rfl rfl
    have hinv : (((1⁻¹ * x)⁻¹ : G) : G ⧸ K) = ((x⁻¹ : G) : G ⧸ K) := by simp
    rw [cosetNorm_def, cosetNorm_def, ← hp, ← hinv]
    exact (SimpleGraph.dist_le p').trans hp'
  exact le_antisymm (hle g) (by simpa using hle g⁻¹)

private lemma cosetNorm_le_cosetNorm_mul_inv_add {G : Type*} [Group G] {S : Set G}
    {K : Subgroup G} (hconn : (connerMihalikGraph S K).Connected) (a b : G) :
    cosetNorm S K (a : G ⧸ K) ≤
      cosetNorm S K ((a * b⁻¹ : G) : G ⧸ K) + cosetNorm S K (b : G ⧸ K) := by
  rw [cosetNorm_def, cosetNorm_def, cosetNorm_def]
  have htri := hconn.dist_triangle
    (u := ((1 : G) : G ⧸ K)) (v := ((a * b⁻¹ : G) : G ⧸ K)) (w := (a : G ⧸ K))
  have h1 : ((a * b⁻¹ : G) : G ⧸ K) = (a * b⁻¹) • ((1 : G) : G ⧸ K) := by
    change ((a * b⁻¹ : G) : G ⧸ K) = ((a * b⁻¹ * 1 : G) : G ⧸ K)
    rw [mul_one]
  have h2 : (a : G ⧸ K) = (a * b⁻¹) • (b : G ⧸ K) := by
    change (a : G ⧸ K) = ((a * b⁻¹ * b : G) : G ⧸ K)
    rw [inv_mul_cancel_right]
  have hdist : (connerMihalikGraph S K).dist ((a * b⁻¹ : G) : G ⧸ K) (a : G ⧸ K) =
      (connerMihalikGraph S K).dist ((1 : G) : G ⧸ K) (b : G ⧸ K) := by
    rw [h1, h2, connerMihalikGraph_dist_smul]
  rwa [hdist] at htri

private lemma cosetNorm_inv_le_cosetNorm_mul_inv_add {G : Type*} [Group G] {S : Set G}
    {K : Subgroup G} (hconn : (connerMihalikGraph S K).Connected) (a b : G) :
    cosetNorm S K ((a⁻¹ : G) : G ⧸ K) ≤
      cosetNorm S K ((b⁻¹ : G) : G ⧸ K) + cosetNorm S K (((a * b⁻¹)⁻¹ : G) : G ⧸ K) := by
  rw [cosetNorm_def, cosetNorm_def, cosetNorm_def]
  have htri := hconn.dist_triangle
    (u := ((1 : G) : G ⧸ K)) (v := ((b⁻¹ : G) : G ⧸ K)) (w := ((a⁻¹ : G) : G ⧸ K))
  have h1 : ((b⁻¹ : G) : G ⧸ K) = b⁻¹ • ((1 : G) : G ⧸ K) := by
    change ((b⁻¹ : G) : G ⧸ K) = ((b⁻¹ * 1 : G) : G ⧸ K)
    rw [mul_one]
  have h2 : ((a⁻¹ : G) : G ⧸ K) = b⁻¹ • (((a * b⁻¹)⁻¹ : G) : G ⧸ K) := by
    change ((a⁻¹ : G) : G ⧸ K) = ((b⁻¹ * (a * b⁻¹)⁻¹ : G) : G ⧸ K)
    rw [mul_inv_rev, inv_inv, inv_mul_cancel_left]
  have hdist : (connerMihalikGraph S K).dist ((b⁻¹ : G) : G ⧸ K) ((a⁻¹ : G) : G ⧸ K) =
      (connerMihalikGraph S K).dist ((1 : G) : G ⧸ K) (((a * b⁻¹)⁻¹ : G) : G ⧸ K) := by
    rw [h1, h2, connerMihalikGraph_dist_smul]
  rwa [hdist] at htri

private noncomputable def farElementFor {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    (S : Set G) (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hEnd : tildeEndCount G K = 1) (x₀ : X)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    (y : CoinducedSpace L X) : G :=
  (exists_far_element hComm hFin hGen hEnd
    (escapeRadius S K (configNorm S K x₀ y + cocycleLocalityRadius S hFin hGen hc))).choose

private lemma farElementFor_spec {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    (S : Set G) (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hEnd : tildeEndCount G K = 1) (x₀ : X)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    (y : CoinducedSpace L X) :
    escapeRadius S K (configNorm S K x₀ y + cocycleLocalityRadius S hFin hGen hc) <
        cosetNorm S K ((farElementFor S hComm hFin hGen hEnd x₀ hc y : G) : G ⧸ K) ∧
      escapeRadius S K (configNorm S K x₀ y + cocycleLocalityRadius S hFin hGen hc) <
        cosetNorm S K (((farElementFor S hComm hFin hGen hEnd x₀ hc y)⁻¹ : G) : G ⧸ K) :=
  (exists_far_element hComm hFin hGen hEnd
    (escapeRadius S K (configNorm S K x₀ y + cocycleLocalityRadius S hFin hGen hc))).choose_spec

/-- **Definition 5.1**: the transfer map `b₀ : CoinducedSpace L X → H`,
defined on `FinitelySupportedConfigs L x₀` by `b₀(y) := c(g_y, y)⁻¹ φ(g_y)` for a chosen far
element `g_y` and equal to `1` outside `FinitelySupportedConfigs L x₀`. -/
noncomputable def transferMapOnFinSupp {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    (S : Set G) (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hEnd : tildeEndCount G K = 1) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    (y : CoinducedSpace L X) : H := by
  classical
  let g_y := farElementFor S hComm hFin hGen hEnd x₀ hc y
  exact if y ∈ FinitelySupportedConfigs L x₀ then
    (c g_y y)⁻¹ * cocycleAtBase c hx₀ hc g_y
  else 1

private lemma transferMapOnFinSupp_eq_of_mem {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {S : Set G} (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hGen : Subgroup.closure S = ⊤)
    (hEnd : tildeEndCount G K = 1) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    {y : CoinducedSpace L X} (hy : y ∈ FinitelySupportedConfigs L x₀) :
    transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc y =
      (c (farElementFor S hComm hFin hGen hEnd x₀ hc y) y)⁻¹ *
        cocycleAtBase c hx₀ hc (farElementFor S hComm hFin hGen hEnd x₀ hc y) := by
  classical
  change (if y ∈ FinitelySupportedConfigs L x₀ then
      (c (farElementFor S hComm hFin hGen hEnd x₀ hc y) y)⁻¹ *
        cocycleAtBase c hx₀ hc (farElementFor S hComm hFin hGen hEnd x₀ hc y)
    else 1) = _
  simp [hy]

/-- **Lemma 5.2**: for `y ∈ FinitelySupportedConfigs L x₀` and any `g : G` with
`min |gK| |g⁻¹K| > escapeRadius S K (‖y‖ + L_rad)`, `(c g y)⁻¹ * φ g = b₀ y`. -/
theorem transferMapOnFinSupp_eq_of_far {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {S : Set G} (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hSymm : S⁻¹ ⊆ S) (hGen : Subgroup.closure S = ⊤)
    (hK : K ≤ Subgroup.closure (S ∩ (K : Set G)))
    (hEnd : tildeEndCount G K = 1) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    {y : CoinducedSpace L X} (hy : y ∈ FinitelySupportedConfigs L x₀) {g : G}
    (hg : escapeRadius S K (configNorm S K x₀ y + cocycleLocalityRadius S hFin hGen hc) <
      min (cosetNorm S K (g : G ⧸ K)) (cosetNorm S K ((g⁻¹ : G) : G ⧸ K))) :
    (c g y)⁻¹ * cocycleAtBase c hx₀ hc g =
      transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc y := by
  let L_rad := cocycleLocalityRadius S hFin hGen hc
  let g_y := farElementFor S hComm hFin hGen hEnd x₀ hc y
  have hg_y := farElementFor_spec S hComm hFin hGen hEnd x₀ hc y
  have hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K := by
    have hSK_fin : (S ∩ (K : Set G)).Finite := hFin.inter_of_left _
    refine ⟨hSK_fin.toFinset, fun _ hx ↦ (hSK_fin.mem_toFinset.mp hx).1, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      intro x hx
      exact (hSK_fin.mem_toFinset.mp hx).2
    · simpa [hSK_fin.coe_toFinset] using hK
  have hg_inv :
      escapeRadius S K (configNorm S K x₀ y + L_rad) <
        cosetNorm S K ((g⁻¹ : G) : G ⧸ K) :=
    lt_of_lt_of_le hg (min_le_right _ _)
  obtain ⟨w, hw⟩ := escapeRadius_spec hComm hFin hGen hTK hEnd
    (configNorm S K x₀ y + L_rad) hg_inv hg_y.2
  have hconn := connerMihalikGraph_connected (K := K) hGen
  have hy_eq : ∀ q ∈ cosetNbhd S K L_rad { q | q ∈ w.support },
      y q = baseConfig L x₀ q := by
    intro q hq
    rw [mem_cosetNbhd_iff] at hq
    rcases hq with ⟨t, ht, p, hp⟩
    have hdist : (connerMihalikGraph S K).dist q t ≤ L_rad := (SimpleGraph.dist_le p).trans hp
    have htri := hconn.dist_triangle (u := ((1 : G) : G ⧸ K)) (v := q) (w := t)
    rw [← cosetNorm_def, ← cosetNorm_def] at htri
    have ht_gt : configNorm S K x₀ y + L_rad < cosetNorm S K t := hw t ht
    have hq_gt : configNorm S K x₀ y < cosetNorm S K q := by omega
    rw [baseConfig_apply]
    exact eq_of_configNorm_lt hy hq_gt
  have hwalk := cocycle_walk_eqOn hSymm hK hc
    (fun s hs y z hyz ↦ cocycleLocalityRadius_spec hFin hGen hc hs hyz) w
    (g₀ := g⁻¹) (gₙ := g_y⁻¹) rfl rfl hy_eq
  rw [inv_inv, inv_inv] at hwalk
  rw [transferMapOnFinSupp_eq_of_mem hComm hFin hGen hEnd hx₀ hc hy, cocycleAtBase_apply,
    cocycleAtBase_apply]
  calc (c g y)⁻¹ * c g (baseConfig L x₀)
      = (c g_y y)⁻¹ * (c g_y y * (c g y)⁻¹) * c g (baseConfig L x₀) := by group
    _ = (c g_y y)⁻¹ * (c g_y (baseConfig L x₀) * (c g (baseConfig L x₀))⁻¹) *
        c g (baseConfig L x₀) := by rw [hwalk]
    _ = (c g_y y)⁻¹ * c g_y (baseConfig L x₀) := by group

/-- **Proposition 5.3**: on `FinitelySupportedConfigs L x₀`, `c` is
cohomologous to `φ` via the transfer map `b₀`, i.e. `c g y = b₀ (g • y) * φ g * (b₀ y)⁻¹`. -/
theorem cocycle_eq_transfer_on_finSupp {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {S : Set G} (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hSymm : S⁻¹ ⊆ S) (hGen : Subgroup.closure S = ⊤)
    (hK : K ≤ Subgroup.closure (S ∩ (K : Set G)))
    (hEnd : tildeEndCount G K = 1) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    (g : G) {y : CoinducedSpace L X} (hy : y ∈ FinitelySupportedConfigs L x₀) :
    c g y =
      transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc (g • y) *
        cocycleAtBase c hx₀ hc g *
        (transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc y)⁻¹ := by
  let L_rad := cocycleLocalityRadius S hFin hGen hc
  let φ := cocycleAtBase c hx₀ hc
  let b₀ := transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc
  have hgy : g • y ∈ FinitelySupportedConfigs L x₀ :=
    smul_mem_finitelySupportedConfigs hx₀ hy g
  let R₁ := escapeRadius S K (configNorm S K x₀ (g • y) + L_rad)
  let R₂ := escapeRadius S K (configNorm S K x₀ y + L_rad)
  let M := max (cosetNorm S K (g : G ⧸ K)) (cosetNorm S K ((g⁻¹ : G) : G ⧸ K))
  obtain ⟨gt, hgt1, hgt2⟩ := exists_far_element hComm hFin hGen hEnd (max (R₁ + M) R₂)
  have hconn := connerMihalikGraph_connected (K := K) hGen
  have hgt_y :
      R₂ < min (cosetNorm S K (gt : G ⧸ K)) (cosetNorm S K ((gt⁻¹ : G) : G ⧸ K)) :=
    lt_min (lt_of_le_of_lt (le_max_right _ _) hgt1) (lt_of_le_of_lt (le_max_right _ _) hgt2)
  have htri1 := cosetNorm_le_cosetNorm_mul_inv_add hconn gt g
  have htri2 := cosetNorm_inv_le_cosetNorm_mul_inv_add hconn gt g
  have hgt1' : R₁ + M < cosetNorm S K (gt : G ⧸ K) :=
    lt_of_le_of_lt (le_max_left _ _) hgt1
  have hgt2' : R₁ + M < cosetNorm S K ((gt⁻¹ : G) : G ⧸ K) :=
    lt_of_le_of_lt (le_max_left _ _) hgt2
  have hM1 : cosetNorm S K (g : G ⧸ K) ≤ M := le_max_left _ _
  have hM2 : cosetNorm S K ((g⁻¹ : G) : G ⧸ K) ≤ M := le_max_right _ _
  have hgt_gy :
      R₁ < min (cosetNorm S K ((gt * g⁻¹ : G) : G ⧸ K))
        (cosetNorm S K (((gt * g⁻¹)⁻¹ : G) : G ⧸ K)) :=
    lt_min (by omega) (by omega)
  have hb₀_y : (c gt y)⁻¹ * φ gt = b₀ y :=
    transferMapOnFinSupp_eq_of_far hComm hFin hSymm hGen hK hEnd hx₀ hc hy hgt_y
  have hb₀_gy : (c (gt * g⁻¹) (g • y))⁻¹ * φ (gt * g⁻¹) = b₀ (g • y) :=
    transferMapOnFinSupp_eq_of_far hComm hFin hSymm hGen hK hEnd hx₀ hc hgy hgt_gy
  have hcoc : c gt y = c (gt * g⁻¹) (g • y) * c g y := by
    conv_lhs => rw [show gt = gt * g⁻¹ * g by group]
    exact hc.mul (gt * g⁻¹) g y
  have hc_gt : c gt y = φ gt * (b₀ y)⁻¹ := by
    calc c gt y = c gt y * ((c gt y)⁻¹ * φ gt) * (b₀ y)⁻¹ := by rw [hb₀_y]; group
      _ = φ gt * (b₀ y)⁻¹ := by group
  have hc_gtg_inv : (c (gt * g⁻¹) (g • y))⁻¹ = b₀ (g • y) * (φ (gt * g⁻¹))⁻¹ := by
    calc (c (gt * g⁻¹) (g • y))⁻¹
        = (c (gt * g⁻¹) (g • y))⁻¹ * φ (gt * g⁻¹) * (φ (gt * g⁻¹))⁻¹ := by group
      _ = b₀ (g • y) * (φ (gt * g⁻¹))⁻¹ := by rw [hb₀_gy]
  have hc_g : c g y = (c (gt * g⁻¹) (g • y))⁻¹ * c gt y := by
    rw [hcoc]; group
  rw [hc_g, hc_gtg_inv, hc_gt, map_mul, map_inv]
  dsimp only [b₀, φ]
  group

private def geodesicPosWalk {V : Type*} {Γ : SimpleGraph V} (γ : ℤ → V)
    (hadj : ∀ n : ℤ, Γ.Adj (γ n) (γ (n + 1))) :
    ∀ n : ℕ, Γ.Walk (γ 0) (γ (n : ℤ))
  | 0 => SimpleGraph.Walk.nil
  | n + 1 => (geodesicPosWalk γ hadj n).concat (hadj (n : ℤ))

private lemma mem_support_geodesicPosWalk {V : Type*} {Γ : SimpleGraph V} (γ : ℤ → V)
    (hadj : ∀ n : ℤ, Γ.Adj (γ n) (γ (n + 1))) (n : ℕ) {q : V}
    (hq : q ∈ (geodesicPosWalk γ hadj n).support) :
    ∃ k : ℕ, q = γ (k : ℤ) := by
  induction n with
  | zero =>
    change q ∈ (SimpleGraph.Walk.nil (u := γ 0)).support at hq
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    exact ⟨0, hq⟩
  | succ n ih =>
    change q ∈ ((geodesicPosWalk γ hadj n).concat (hadj (n : ℤ))).support at hq
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact ih h
    · exact ⟨n + 1, rfl⟩

private def geodesicNegWalk {V : Type*} {Γ : SimpleGraph V} (γ : ℤ → V)
    (hadj : ∀ n : ℤ, Γ.Adj (γ n) (γ (n + 1))) :
    ∀ n : ℕ, Γ.Walk (γ 0) (γ (-(n : ℤ)))
  | 0 => SimpleGraph.Walk.nil
  | n + 1 =>
    (geodesicNegWalk γ hadj n).concat (by
      have h := (hadj (-(n + 1 : ℤ))).symm
      rwa [show (-(n + 1 : ℤ)) + 1 = -(n : ℤ) by omega] at h)

private lemma mem_support_geodesicNegWalk {V : Type*} {Γ : SimpleGraph V} (γ : ℤ → V)
    (hadj : ∀ n : ℤ, Γ.Adj (γ n) (γ (n + 1))) (n : ℕ) {q : V}
    (hq : q ∈ (geodesicNegWalk γ hadj n).support) :
    ∃ k : ℕ, q = γ (-(k : ℤ)) := by
  induction n with
  | zero =>
    change q ∈ (SimpleGraph.Walk.nil (u := γ 0)).support at hq
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
    exact ⟨0, hq⟩
  | succ n ih =>
    change q ∈ ((geodesicNegWalk γ hadj n).concat _).support at hq
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hq
    rcases hq with h | rfl
    · exact ih h
    · exact ⟨n + 1, rfl⟩

/-- **Proposition 5.4**: on `FinitelySupportedConfigs L x₀`, `b₀` depends
only on the restriction to `cosetBall S K (3 * L_rad) K`. -/
theorem transferMapOnFinSupp_eqOn_ball {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {S : Set G} (hComm : Subgroup.Commensurable.commensurator K = ⊤)
    (hFin : S.Finite) (hSymm : S⁻¹ ⊆ S) (hGen : Subgroup.closure S = ⊤)
    (hK : K ≤ Subgroup.closure (S ∩ (K : Set G)))
    (hEnd : tildeEndCount G K = 1) {x₀ : X} (hx₀ : ∀ k : K, k • x₀ = x₀)
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c)
    {y' y : CoinducedSpace L X}
    (hy' : y' ∈ FinitelySupportedConfigs L x₀) (hy : y ∈ FinitelySupportedConfigs L x₀)
    (heq : ∀ q ∈ cosetBall S K (3 * cocycleLocalityRadius S hFin hGen hc) ((1 : G) : G ⧸ K),
      y' q = y q) :
    transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc y' =
      transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc y := by
  classical
  let L_rad := cocycleLocalityRadius S hFin hGen hc
  let φ := cocycleAtBase c hx₀ hc
  let b₀ := transferMapOnFinSupp S hComm hFin hGen hEnd hx₀ hc
  have hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K := by
    have hSK_fin : (S ∩ (K : Set G)).Finite := hFin.inter_of_left _
    refine ⟨hSK_fin.toFinset, fun _ hx ↦ (hSK_fin.mem_toFinset.mp hx).1, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      intro x hx
      exact (hSK_fin.mem_toFinset.mp hx).2
    · simpa [hSK_fin.coe_toFinset] using hK
  obtain ⟨γ, hγ0, hγ_dist, hγ_adj⟩ :=
    exists_biinfinite_geodesic hComm hFin hGen hTK hEnd
  let P_pos : Set (G ⧸ K) := cosetNbhd S K L_rad (γ '' { n : ℤ | 0 ≤ n })
  let P_neg : Set (G ⧸ K) := cosetNbhd S K L_rad (γ '' { n : ℤ | n ≤ 0 })
  have hinter : P_pos ∩ P_neg ⊆ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K) :=
    nbhd_geodesic_inter_subset_ball L_rad hγ0 hγ_dist
  let z : CoinducedSpace L X :=
    CoinducedSpace.ofFun fun q ↦ if q ∈ P_pos then y' q else if q ∈ P_neg then y q else x₀
  have hz_mem : z ∈ FinitelySupportedConfigs L x₀ := by
    rw [mem_finitelySupportedConfigs_iff]
    rw [mem_finitelySupportedConfigs_iff] at hy' hy
    refine (hy'.union hy).subset fun q hq ↦ ?_
    change (if q ∈ P_pos then y' q else if q ∈ P_neg then y q else x₀) ≠ x₀ at hq
    split_ifs at hq with h1 h2
    · exact Or.inl hq
    · exact Or.inr hq
    · exact absurd rfl hq
  have hz_pos : ∀ q ∈ P_pos, z q = y' q := fun q hq ↦ by
    change (if q ∈ P_pos then y' q else if q ∈ P_neg then y q else x₀) = y' q
    split_ifs
    rfl
  have hz_neg : ∀ q ∈ P_neg, z q = y q := fun q hq ↦ by
    change (if q ∈ P_pos then y' q else if q ∈ P_neg then y q else x₀) = y q
    split_ifs with h1
    · exact heq q (hinter ⟨h1, hq⟩)
    · rfl
  let n : ℕ := max
    (max (escapeRadius S K (configNorm S K x₀ y' + L_rad))
      (escapeRadius S K (configNorm S K x₀ z + L_rad)))
    (escapeRadius S K (configNorm S K x₀ y + L_rad)) + 1
  obtain ⟨g₁, hg₁⟩ := QuotientGroup.mk_surjective (γ (n : ℤ))
  have hnorm_g₁ : cosetNorm S K (g₁ : G ⧸ K) = n := by
    rw [cosetNorm_def, hg₁, ← hγ0, hγ_dist 0 n]
    omega
  have hnorm_g₁_inv : cosetNorm S K ((g₁⁻¹ : G) : G ⧸ K) = n := by
    rw [cosetNorm_inv_eq hSymm hGen, hnorm_g₁]
  let w₁ := geodesicPosWalk γ hγ_adj n
  have hw₁_sub : cosetNbhd S K L_rad { q | q ∈ w₁.support } ⊆ P_pos := by
    intro q hq
    rw [mem_cosetNbhd_iff] at hq
    rcases hq with ⟨t, ht, p, hp⟩
    obtain ⟨k, rfl⟩ := mem_support_geodesicPosWalk γ hγ_adj n ht
    exact mem_cosetNbhd_iff.mpr ⟨γ (k : ℤ), ⟨(k : ℤ), Int.natCast_nonneg k, rfl⟩, p, hp⟩
  have hcoc₁ : c g₁⁻¹ y' = c g₁⁻¹ z := by
    have hwalk := cocycle_walk_eqOn hSymm hK hc
      (fun s hs a b hab ↦ cocycleLocalityRadius_spec hFin hGen hc hs hab) w₁
      (g₀ := 1) (gₙ := g₁) hγ0.symm hg₁ (fun q hq ↦ (hz_pos q (hw₁_sub hq)).symm)
    simpa [hc.one] using hwalk
  have hb_y'_z : b₀ y' = b₀ z := by
    have hfar_y' :
        escapeRadius S K (configNorm S K x₀ y' + L_rad) <
          min (cosetNorm S K ((g₁⁻¹ : G) : G ⧸ K))
            (cosetNorm S K (((g₁⁻¹)⁻¹ : G) : G ⧸ K)) := by
      rw [inv_inv, hnorm_g₁_inv, hnorm_g₁, min_self]
      omega
    have hfar_z :
        escapeRadius S K (configNorm S K x₀ z + L_rad) <
          min (cosetNorm S K ((g₁⁻¹ : G) : G ⧸ K))
            (cosetNorm S K (((g₁⁻¹)⁻¹ : G) : G ⧸ K)) := by
      rw [inv_inv, hnorm_g₁_inv, hnorm_g₁, min_self]
      omega
    have h1 := transferMapOnFinSupp_eq_of_far hComm hFin hSymm hGen hK hEnd hx₀ hc hy' hfar_y'
    have h2 := transferMapOnFinSupp_eq_of_far hComm hFin hSymm hGen hK hEnd hx₀ hc hz_mem hfar_z
    dsimp only [b₀]
    rw [← h1, ← h2, hcoc₁]
  obtain ⟨g₂, hg₂⟩ := QuotientGroup.mk_surjective (γ (-(n : ℤ)))
  have hnorm_g₂ : cosetNorm S K (g₂ : G ⧸ K) = n := by
    rw [cosetNorm_def, hg₂, ← hγ0, hγ_dist 0 (-(n : ℤ))]
    omega
  have hnorm_g₂_inv : cosetNorm S K ((g₂⁻¹ : G) : G ⧸ K) = n := by
    rw [cosetNorm_inv_eq hSymm hGen, hnorm_g₂]
  let w₂ := geodesicNegWalk γ hγ_adj n
  have hw₂_sub : cosetNbhd S K L_rad { q | q ∈ w₂.support } ⊆ P_neg := by
    intro q hq
    rw [mem_cosetNbhd_iff] at hq
    rcases hq with ⟨t, ht, p, hp⟩
    obtain ⟨k, rfl⟩ := mem_support_geodesicNegWalk γ hγ_adj n ht
    exact mem_cosetNbhd_iff.mpr
      ⟨γ (-(k : ℤ)), ⟨-(k : ℤ), Int.neg_nonpos_of_nonneg (Int.natCast_nonneg k), rfl⟩, p, hp⟩
  have hcoc₂ : c g₂⁻¹ y = c g₂⁻¹ z := by
    have hwalk := cocycle_walk_eqOn hSymm hK hc
      (fun s hs a b hab ↦ cocycleLocalityRadius_spec hFin hGen hc hs hab) w₂
      (g₀ := 1) (gₙ := g₂) hγ0.symm hg₂ (fun q hq ↦ (hz_neg q (hw₂_sub hq)).symm)
    simpa [hc.one] using hwalk
  have hb_y_z : b₀ y = b₀ z := by
    have hfar_y :
        escapeRadius S K (configNorm S K x₀ y + L_rad) <
          min (cosetNorm S K ((g₂⁻¹ : G) : G ⧸ K))
            (cosetNorm S K (((g₂⁻¹)⁻¹ : G) : G ⧸ K)) := by
      rw [inv_inv, hnorm_g₂_inv, hnorm_g₂, min_self]
      omega
    have hfar_z :
        escapeRadius S K (configNorm S K x₀ z + L_rad) <
          min (cosetNorm S K ((g₂⁻¹ : G) : G ⧸ K))
            (cosetNorm S K (((g₂⁻¹)⁻¹ : G) : G ⧸ K)) := by
      rw [inv_inv, hnorm_g₂_inv, hnorm_g₂, min_self]
      omega
    have h1 := transferMapOnFinSupp_eq_of_far hComm hFin hSymm hGen hK hEnd hx₀ hc hy hfar_y
    have h2 := transferMapOnFinSupp_eq_of_far hComm hFin hSymm hGen hK hEnd hx₀ hc hz_mem hfar_z
    dsimp only [b₀]
    rw [← h1, ← h2, hcoc₂]
  exact hb_y'_z.trans hb_y_z.symm

end TransferMap

/-! ### 5. Continuous Cocycle Superrigidity (Theorem 1.1) -/

section MainTheorem

private lemma escapeRadius_mono {G : Type*} [Group G] {S : Set G} {K : Subgroup G}
    (hLF : (connerMihalikGraph S K).LocallyFinite)
    (hconn : (connerMihalikGraph S K).Connected)
    (h1 : (connerMihalikGraph S K).IsOneEnded) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) :
    escapeRadius S K r₁ ≤ escapeRadius S K r₂ := by
  have hB_sub : cosetBall S K r₁ ((1 : G) : G ⧸ K) ⊆ cosetBall S K r₂ ((1 : G) : G ⧸ K) := by
    intro q hq
    rw [mem_cosetBall_one_iff hconn] at hq ⊢
    exact hq.trans hr
  have hnon_sub : nonUnboundedSet S K r₁ ⊆ nonUnboundedSet S K r₂ := by
    intro q hq
    rw [mem_nonUnboundedSet_iff] at hq ⊢
    rintro ⟨C₂, hqC₂, hC₂_inf⟩
    apply hq
    refine ⟨C₂.hom hB_sub, C₂.subset_hom hB_sub hqC₂, ?_⟩
    exact hC₂_inf.mono (C₂.subset_hom hB_sub)
  have hne : (cosetNorm S K '' nonUnboundedSet S K r₁).Nonempty := by
    refine ⟨cosetNorm S K ((1 : G) : G ⧸ K), ((1 : G) : G ⧸ K), ?_, rfl⟩
    rw [mem_nonUnboundedSet_iff]
    rintro ⟨C, h1C, _⟩
    exact C.notMem_of_mem h1C ((mem_cosetBall_one_iff hconn).mpr (by simp))
  rw [escapeRadius_def, escapeRadius_def]
  exact csSup_le_csSup (bddAbove_cosetNorm_nonUnboundedSet hLF hconn h1 r₂) hne
    (Set.image_mono hnon_sub)

private lemma geodesicSegWalk_exists {V : Type*} {Γ : SimpleGraph V} {n : ℕ}
    (γ : Fin (n + 1) → V) (hadj : ∀ i : Fin n, Γ.Adj (γ i.castSucc) (γ i.succ)) :
    ∀ k : ℕ, ∀ hk : k ≤ n, ∃ w : Γ.Walk (γ 0) (γ ⟨k, Nat.lt_succ_of_le hk⟩),
      ∀ q ∈ w.support, ∃ i : Fin (n + 1), i.1 ≤ k ∧ q = γ i
  | 0, hk =>
    ⟨(SimpleGraph.Walk.nil (u := γ 0)).copy rfl
        (congrArg γ (Fin.ext rfl : (0 : Fin (n + 1)) = ⟨0, Nat.lt_succ_of_le hk⟩)),
      fun q hq ↦ by
        rw [SimpleGraph.Walk.support_copy] at hq
        change q ∈ (SimpleGraph.Walk.nil (u := γ 0)).support at hq
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hq
        exact ⟨0, le_rfl, hq⟩⟩
  | k + 1, hk => by
    obtain ⟨w, hw⟩ := geodesicSegWalk_exists γ hadj k (Nat.le_of_succ_le hk)
    refine ⟨w.concat (hadj ⟨k, hk⟩), fun q hq ↦ ?_⟩
    rw [SimpleGraph.Walk.support_concat, List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · obtain ⟨i, hik, rfl⟩ := hw q hq
      exact ⟨i, hik.trans (Nat.le_succ k), rfl⟩
    · exact ⟨⟨k + 1, Nat.lt_succ_of_le hk⟩, le_rfl, rfl⟩

/-- **Theorem 1.1**: let `G` be a finitely generated group and `K ≤ G` a
finitely generated commensurated subgroup with `tildeEndCount G K = 1` (which automatically
implies `Infinite G`). For any `K`-action on a compact space `X` having a `K`-fixed point, every
continuous cocycle `c : G → CoinducedSpace L X → H` into a discrete group `H` is trivial
(strictly generalizing the paper statement by omitting the redundant assumptions `[Infinite G]`,
`[MetrizableSpace X]`, `[ContinuousConstSMul K X]`, `[DiscreteTopology G]`, and `[Countable H]`).
-/
theorem main_thm_1 {G H X : Type*} [Group G] [Group.FG G]
    (K : Subgroup G) [Group.FG K] (hcomm : Subgroup.Commensurable.commensurator K = ⊤)
    (hend : tildeEndCount G K = 1) (L : CosetSection K)
    [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    (hfix : ∃ x₀ : X, ∀ k : K, k • x₀ = x₀)
    [TopologicalSpace G] [Group H] [TopologicalSpace H] [DiscreteTopology H]
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c) :
    IsTrivialCocycle c := by
  classical
  obtain ⟨x₀, hx₀⟩ := hfix
  obtain ⟨S, hFin, hSymm, hGen, hK⟩ := exists_finite_symm_generating_set_with_subgroup K
  let L_rad := cocycleLocalityRadius S hFin hGen hc
  let φ := cocycleAtBase c hx₀ hc
  let b₀ := transferMapOnFinSupp S hcomm hFin hGen hend hx₀ hc
  have hLF : (connerMihalikGraph S K).LocallyFinite :=
    connerMihalikGraph_locallyFinite hcomm hFin
  have hconn : (connerMihalikGraph S K).Connected := connerMihalikGraph_connected hGen
  have hTK : ∃ T : Finset G, (T : Set G) ⊆ S ∧ Subgroup.closure (T : Set G) = K := by
    have hSK_fin : (S ∩ (K : Set G)).Finite := hFin.inter_of_left _
    refine ⟨hSK_fin.toFinset, fun _ hx ↦ (hSK_fin.mem_toFinset.mp hx).1, le_antisymm ?_ ?_⟩
    · rw [Subgroup.closure_le]
      intro x hx
      exact (hSK_fin.mem_toFinset.mp hx).2
    · simpa [hSK_fin.coe_toFinset] using hK
  have h1 : (connerMihalikGraph S K).IsOneEnded :=
    connerMihalikGraph_isOneEnded hcomm hFin hGen hTK hend
  let trunc : CoinducedSpace L X → CoinducedSpace L X := fun y ↦
    CoinducedSpace.ofFun fun q ↦
      if q ∈ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K) then y q else x₀
  have htrunc_in (y : CoinducedSpace L X) {q : G ⧸ K}
      (hq : q ∈ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K)) : trunc y q = y q := by
    change (if q ∈ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K) then y q else x₀) = y q
    split_ifs
    rfl
  have htrunc_out (y : CoinducedSpace L X) {q : G ⧸ K}
      (hq : q ∉ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K)) : trunc y q = x₀ := by
    change (if q ∈ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K) then y q else x₀) = x₀
    split_ifs
    rfl
  let b : CoinducedSpace L X → H := fun y ↦ (b₀ (trunc y))⁻¹
  have htrunc_mem (y : CoinducedSpace L X) : trunc y ∈ FinitelySupportedConfigs L x₀ := by
    rw [mem_finitelySupportedConfigs_iff]
    refine (finite_cosetBall hLF (3 * L_rad) ((1 : G) : G ⧸ K)).subset fun q hq ↦ ?_
    change trunc y q ≠ x₀ at hq
    by_contra hnot
    exact hq (htrunc_out y hnot)
  have htrunc_norm (y : CoinducedSpace L X) : configNorm S K x₀ (trunc y) ≤ 3 * L_rad := by
    refine configNorm_le_of_forall_eq fun q hq ↦ ?_
    have hnot : q ∉ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K) := by
      rw [mem_cosetBall_one_iff hconn, not_le]
      exact hq
    exact htrunc_out y hnot
  have htrunc_cont : Continuous trunc := by
    rw [CoinducedSpace.continuous_iff]
    intro q
    by_cases hq : q ∈ cosetBall S K (3 * L_rad) ((1 : G) : G ⧸ K)
    · convert CoinducedSpace.continuous_eval (L := L) (X := X) q using 1
      ext y
      exact htrunc_in y hq
    · convert continuous_const (y := x₀) using 1
      ext y
      exact htrunc_out y hq
  have hb_cont : Continuous b := by
    obtain ⟨g₀, hg₀1, hg₀2⟩ := exists_far_element hcomm hFin hGen hend
      (escapeRadius S K (3 * L_rad + L_rad))
    have hb_eq : ∀ y : CoinducedSpace L X, b y = ((c g₀ (trunc y))⁻¹ * φ g₀)⁻¹ := fun y ↦ by
      have hle : configNorm S K x₀ (trunc y) + L_rad ≤ 3 * L_rad + L_rad :=
        Nat.add_le_add_right (htrunc_norm y) L_rad
      have hfar :
          escapeRadius S K (configNorm S K x₀ (trunc y) + L_rad) <
            min (cosetNorm S K (g₀ : G ⧸ K)) (cosetNorm S K ((g₀⁻¹ : G) : G ⧸ K)) :=
        lt_of_le_of_lt (escapeRadius_mono hLF hconn h1 hle) (lt_min hg₀1 hg₀2)
      have hb₀_eq := transferMapOnFinSupp_eq_of_far hcomm hFin hSymm hGen hK hend hx₀ hc
        (htrunc_mem y) hfar
      change (b₀ (trunc y))⁻¹ = ((c g₀ (trunc y))⁻¹ * φ g₀)⁻¹
      rw [hb₀_eq]
    have heq_fn : b = (fun h : H ↦ (h⁻¹ * φ g₀)⁻¹) ∘ (fun y ↦ c g₀ (trunc y)) := funext hb_eq
    rw [heq_fn]
    exact continuous_of_discreteTopology.comp ((hc.continuous_apply g₀).comp htrunc_cont)
  refine ⟨φ, b, hb_cont, fun g y ↦ ?_⟩
  let R_g := cosetNorm S K ((g⁻¹ : G) : G ⧸ K) + 3 * L_rad
  let y_tilde : CoinducedSpace L X :=
    CoinducedSpace.ofFun fun q ↦ if q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K) then y q else x₀
  have hy_tilde_in {q : G ⧸ K} (hq : q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K)) :
      y_tilde q = y q := by
    change (if q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K) then y q else x₀) = y q
    split_ifs
    rfl
  have hy_tilde_out {q : G ⧸ K} (hq : q ∉ cosetBall S K R_g ((1 : G) : G ⧸ K)) :
      y_tilde q = x₀ := by
    change (if q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K) then y q else x₀) = x₀
    split_ifs
    rfl
  have hy_tilde_mem : y_tilde ∈ FinitelySupportedConfigs L x₀ := by
    rw [mem_finitelySupportedConfigs_iff]
    refine (finite_cosetBall hLF R_g ((1 : G) : G ⧸ K)).subset fun q hq ↦ ?_
    change y_tilde q ≠ x₀ at hq
    by_contra hnot
    exact hq (hy_tilde_out hnot)
  have hc_eq : c g y = c g y_tilde := by
    obtain ⟨γ, hγ0, hγ_last, hγ_dist, hγ_adj⟩ := exists_geodesic_segment hGen g⁻¹
    obtain ⟨w, hw⟩ :=
      geodesicSegWalk_exists γ hγ_adj (cosetNorm S K ((g⁻¹ : G) : G ⧸ K)) le_rfl
    have hnbhd : ∀ q ∈ cosetNbhd S K L_rad { q | q ∈ w.support }, y q = y_tilde q := by
      intro q hq
      rw [mem_cosetNbhd_iff] at hq
      rcases hq with ⟨t, ht, p, hp⟩
      obtain ⟨i, _, rfl⟩ := hw t ht
      have hdist_t : cosetNorm S K (γ i) ≤ cosetNorm S K ((g⁻¹ : G) : G ⧸ K) := by
        rw [cosetNorm_def, ← hγ0, hγ_dist 0 i]
        change Nat.dist 0 i.1 ≤ _
        rw [Nat.dist_zero_left]
        exact Nat.le_of_lt_succ i.isLt
      have hdist_qt : (connerMihalikGraph S K).dist (γ i) q ≤ L_rad := by
        rw [SimpleGraph.dist_comm]
        exact (SimpleGraph.dist_le p).trans hp
      have htri := hconn.dist_triangle (u := ((1 : G) : G ⧸ K)) (v := γ i) (w := q)
      rw [← cosetNorm_def, ← cosetNorm_def] at htri
      have hq_le : cosetNorm S K q ≤ R_g := by omega
      have hq_ball : q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K) :=
        (mem_cosetBall_one_iff hconn).mpr hq_le
      exact (hy_tilde_in hq_ball).symm
    have hlast_eq : (⟨cosetNorm S K ((g⁻¹ : G) : G ⧸ K),
        Nat.lt_succ_self (cosetNorm S K ((g⁻¹ : G) : G ⧸ K))⟩ :
        Fin (cosetNorm S K ((g⁻¹ : G) : G ⧸ K) + 1)) =
        Fin.last (cosetNorm S K ((g⁻¹ : G) : G ⧸ K)) := rfl
    have hw_end : ((g⁻¹ : G) : G ⧸ K) = γ ⟨cosetNorm S K ((g⁻¹ : G) : G ⧸ K),
        Nat.lt_succ_self (cosetNorm S K ((g⁻¹ : G) : G ⧸ K))⟩ := by
      rw [hlast_eq, hγ_last]
    have hwalk := cocycle_walk_eqOn hSymm hK hc
      (fun s hs a b hab ↦ cocycleLocalityRadius_spec hFin hGen hc hs hab) w
      (g₀ := 1) (gₙ := g⁻¹) hγ0.symm hw_end hnbhd
    simpa [hc.one] using hwalk
  have h_by_tilde : b₀ y_tilde = b₀ (trunc y) := by
    refine transferMapOnFinSupp_eqOn_ball hcomm hFin hSymm hGen hK hend hx₀ hc
      hy_tilde_mem (htrunc_mem y) fun q hq ↦ ?_
    have hq_Rg : q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K) := by
      rw [mem_cosetBall_one_iff hconn] at hq ⊢
      exact hq.trans (Nat.le_add_left _ _)
    rw [hy_tilde_in hq_Rg, htrunc_in y hq]
  have h_bgy_tilde : b₀ (trunc (g • y)) = b₀ (g • y_tilde) := by
    refine transferMapOnFinSupp_eqOn_ball hcomm hFin hSymm hGen hK hend hx₀ hc
      (htrunc_mem (g • y)) (smul_mem_finitelySupportedConfigs hx₀ hy_tilde_mem g) fun q hq ↦ ?_
    have hginv_q : g⁻¹ • q ∈ cosetBall S K R_g ((1 : G) : G ⧸ K) :=
      smul_cosetBall_subset hconn g⁻¹ (3 * L_rad) (Set.smul_mem_smul_set hq)
    rw [htrunc_in (g • y) hq, CoinducedSpace.smul_apply, CoinducedSpace.smul_apply,
      hy_tilde_in hginv_q]
  calc c g y = c g y_tilde := hc_eq
    _ = b₀ (g • y_tilde) * φ g * (b₀ y_tilde)⁻¹ :=
      cocycle_eq_transfer_on_finSupp hcomm hFin hSymm hGen hK hend hx₀ hc g hy_tilde_mem
    _ = b₀ (trunc (g • y)) * φ g * (b₀ (trunc y))⁻¹ := by rw [← h_bgy_tilde, h_by_tilde]
    _ = (b (g • y))⁻¹ * φ g * b y := by simp [b]

end MainTheorem

/-! ### 6. Non-Vacuity Witness for Theorem 1.1 -/

section NonVacuity

private abbrev NVGroup1 : Type := Multiplicative (ℤ × ℤ) × FreeGroup (Fin 2)

private def nvFst1 : NVGroup1 →* Multiplicative (ℤ × ℤ) :=
  MonoidHom.fst (Multiplicative (ℤ × ℤ)) (FreeGroup (Fin 2))

private def nvK1 : Subgroup NVGroup1 := nvFst1.ker

private lemma nvK1_normal : nvK1.Normal := by
  dsimp only [nvK1]
  infer_instance

private def nvProjK1 : nvK1 →* FreeGroup (Fin 2) where
  toFun k := k.1.2
  map_one' := rfl
  map_mul' _ _ := rfl

private def nvHom1 : nvK1 →* Equiv.Perm (Fin 3) :=
  (FreeGroup.lift fun _ : Fin 2 ↦ Equiv.swap (1 : Fin 3) 2).comp nvProjK1

private lemma nvHom1_zero (k : nvK1) : nvHom1 k (0 : Fin 3) = 0 := by
  have hzero (w : FreeGroup (Fin 2)) :
      (FreeGroup.lift (fun _ : Fin 2 ↦ Equiv.swap (1 : Fin 3) 2) w) 0 = 0 := by
    induction w using FreeGroup.induction_on with
    | one => rfl
    | of _ => simp [Equiv.swap_apply_of_ne_of_ne]
    | inv_of _ _ =>
      simp only [map_inv, FreeGroup.lift_apply_of]
      have hsw : (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap (1 : Fin 3) 2 := rfl
      rw [hsw]
      decide
    | mul x y hx hy =>
      simp only [map_mul, Equiv.Perm.mul_apply] at hx hy ⊢
      rw [hy, hx]
  exact hzero k.1.2

private lemma nvHom1_nontrivial :
    ∃ (k : nvK1) (x : Fin 3), nvHom1 k x ≠ x := by
  refine ⟨⟨(1, FreeGroup.of 0), rfl⟩, 1, ?_⟩
  change (FreeGroup.lift (fun _ : Fin 2 ↦ Equiv.swap (1 : Fin 3) 2) (FreeGroup.of 0)) 1 ≠ 1
  rw [FreeGroup.lift_apply_of]
  decide

private lemma nv_fg_G1 : Group.FG NVGroup1 := by
  let φ : FreeGroup (Fin 2) →* Multiplicative (ℤ × ℤ) :=
    FreeGroup.lift fun i ↦ if i = 0 then Multiplicative.ofAdd (1, 0)
      else Multiplicative.ofAdd (0, 1)
  have hsurj : Function.Surjective φ := fun x ↦ by
    let a : ℤ := (Multiplicative.toAdd x).1
    let b : ℤ := (Multiplicative.toAdd x).2
    refine ⟨FreeGroup.of 0 ^ a * FreeGroup.of 1 ^ b, ?_⟩
    apply Multiplicative.toAdd.injective
    simp only [φ, map_mul, map_zpow, FreeGroup.lift_apply_of, ite_true,
      (by decide : (1 : Fin 2) ≠ 0), ite_false, toAdd_mul, toAdd_zpow, toAdd_ofAdd,
      smul_eq_mul, Prod.smul_mk]
    ext <;> simp [a, b]
  have _ : Group.FG (Multiplicative (ℤ × ℤ)) := Group.fg_of_surjective hsurj
  infer_instance

private lemma nv_fg_K1 : Group.FG nvK1 := by
  let ψ : FreeGroup (Fin 2) →* nvK1 :=
    { toFun := fun w ↦ ⟨(1, w), rfl⟩
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl }
  have hsurj : Function.Surjective ψ := fun ⟨⟨z, w⟩, hz⟩ ↦
    ⟨w, Subtype.ext (Prod.ext hz.symm rfl)⟩
  exact Group.fg_of_surjective hsurj

private lemma nv_comm1 : Subgroup.Commensurable.commensurator nvK1 = ⊤ := by
  have hnorm : nvK1.Normal := nvK1_normal
  rw [commensurator_eq_top_iff_exists_finset_mul_subset]
  intro g
  refine ⟨{g}, fun k hk ↦ ⟨g, Finset.mem_singleton_self g, g⁻¹ * k * g, ?_, by group⟩⟩
  simpa using hnorm.conj_mem k hk g⁻¹

private lemma nv_end1 : tildeEndCount NVGroup1 nvK1 = 1 := by
  have _ : nvK1.Normal := nvK1_normal
  have _ : Group.FG NVGroup1 := nv_fg_G1
  have _ : Group.FG nvK1 := nv_fg_K1
  have hsurj : Function.Surjective nvFst1 := fun z ↦ ⟨(z, 1), rfl⟩
  let e : NVGroup1 ⧸ nvK1 ≃* Multiplicative (ℤ × ℤ) :=
    QuotientGroup.quotientKerEquivOfSurjective nvFst1 hsurj
  rw [tildeEndCount_eq_groupEndCount_quotient_of_normal nvK1,
    MulEquiv.groupEndCount_eq e, Group.groupEndCount_intProd]

private lemma nonvacuous_cocycle_witness {G X H : Type*} [Group G] [Group.FG G]
    (K : Subgroup G) [Group.FG K] (hcomm : Subgroup.Commensurable.commensurator K = ⊤)
    (hend : tildeEndCount G K = 1) (hg₂ : ∃ g₂ : G, g₂ ∉ K)
    [TopologicalSpace X] [CompactSpace X] [DiscreteTopology X] [MulAction K X]
    {x₀ x₁ : X} (hxne : x₁ ≠ x₀) (hfix : ∀ k : K, k • x₀ = x₀)
    [TopologicalSpace G] [DiscreteTopology G]
    [Group H] [TopologicalSpace H] [DiscreteTopology H] {h₁ : H} (hh₁ : h₁ ≠ 1)
    (L : CosetSection K) :
    ∃ c : G → CoinducedSpace L X → H,
      (∃ g₁ g₂ y₁ y₂, c g₁ y₁ ≠ c g₂ y₂) ∧ IsContinuousCocycle c ∧ IsTrivialCocycle c := by
  classical
  let q₀ : G ⧸ K := ((1 : G) : G ⧸ K)
  let evalOne : X → H := fun x ↦ if x = x₀ then 1 else h₁
  let b₀ : CoinducedSpace L X → H := fun y ↦ evalOne (y q₀)
  let c : G → CoinducedSpace L X → H := fun g y ↦ (b₀ (g • y))⁻¹ * b₀ y
  have hc_cont : Continuous (Function.uncurry c) := by
    rw [continuous_prod_of_discrete_left]
    intro g
    have hb0 : Continuous b₀ :=
      (continuous_of_discreteTopology : Continuous evalOne).comp
        (CoinducedSpace.continuous_eval q₀)
    have hbg : Continuous (fun y : CoinducedSpace L X ↦ b₀ (g • y)) :=
      (continuous_of_discreteTopology :
        Continuous fun x : X ↦ evalOne (schreierCocycle L g (g⁻¹ • q₀) • x)).comp
        (CoinducedSpace.continuous_eval (g⁻¹ • q₀))
    exact (continuous_of_discreteTopology : Continuous fun p : H × H ↦ p.1⁻¹ * p.2).comp
      (hbg.prodMk hb0)
  have hc : IsContinuousCocycle c := ⟨hc_cont, fun s t y ↦ by
    dsimp only [c]
    rw [mul_smul, mul_assoc, mul_inv_cancel_left]⟩
  obtain ⟨g₂, hg₂K⟩ := hg₂
  let y₂ : CoinducedSpace L X := CoinducedSpace.ofFun fun q ↦ if q = q₀ then x₁ else x₀
  have hq₂ : g₂⁻¹ • q₀ ≠ q₀ := by
    intro heq
    have hmem : g₂⁻¹ ∈ K := by
      have hcos : ((1 : G) : G ⧸ K) = ((g₂⁻¹ : G) : G ⧸ K) := by
        simpa [q₀] using heq.symm
      simpa using QuotientGroup.eq.mp hcos
    exact hg₂K (by simpa using K.inv_mem hmem)
  have hgy₂_q0 : (g₂ • y₂) q₀ = x₀ := by
    rw [CoinducedSpace.smul_apply]
    have hy0 : y₂ (g₂⁻¹ • q₀) = x₀ := by
      change (if g₂⁻¹ • q₀ = q₀ then x₁ else x₀) = x₀
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hq₂
    rw [hy0, hfix]
  have hb₀_y₂ : b₀ y₂ = h₁ := by
    change (if y₂ q₀ = x₀ then 1 else h₁) = h₁
    have hyq0 : y₂ q₀ = x₁ := by
      change (if q₀ = q₀ then x₁ else x₀) = x₁
      exact ite_eq_left_iff.mpr fun h ↦ absurd rfl h
    rw [hyq0]
    exact ite_eq_right_iff.mpr fun h ↦ absurd h hxne
  have hb₀_gy₂ : b₀ (g₂ • y₂) = 1 :=
    ite_eq_left_iff.mpr fun h ↦ absurd hgy₂_q0 h
  have hne : c g₂ y₂ ≠ c 1 y₂ := by
    rw [hc.one y₂]
    change (b₀ (g₂ • y₂))⁻¹ * b₀ y₂ ≠ 1
    rw [hb₀_gy₂, hb₀_y₂, inv_one, one_mul]
    exact hh₁
  exact ⟨c, ⟨g₂, 1, y₂, y₂, hne⟩, hc, main_thm_1 K hcomm hend L ⟨x₀, hfix⟩ hc⟩

/-- Non-vacuity witness for `main_thm_1` on the non-abelian group
`G = Multiplicative (ℤ × ℤ) × FreeGroup (Fin 2)` and proper normal subgroup
`K = ker fst ≃* FreeGroup (Fin 2)`, with a nontrivial `K`-action on `Fin 3` fixing `0` and a
non-constant `Multiplicative (ZMod 2)`-valued continuous cocycle. -/
theorem main_thm_1_nonvacuous :
    ∃ (G H X : Type) (_ : Group G) (_ : Group.FG G) (K : Subgroup G) (_ : Group.FG K),
      (∃ a b : K, a * b ≠ b * a) ∧ K ≠ ⊥ ∧ K ≠ ⊤ ∧
      Subgroup.Commensurable.commensurator K = ⊤ ∧ tildeEndCount G K = 1 ∧
      ∃ (_ : TopologicalSpace X) (_ : CompactSpace X) (_ : MulAction K X) (x₀ : X),
        (∀ k : K, k • x₀ = x₀) ∧ (∃ (k : K) (x : X), k • x ≠ x) ∧
      ∃ (_ : TopologicalSpace G) (_ : Group H) (_ : TopologicalSpace H) (_ : DiscreteTopology H),
        ∀ L : CosetSection K,
          ∃ c : G → CoinducedSpace L X → H,
            (∃ g₁ g₂ y₁ y₂, c g₁ y₁ ≠ c g₂ y₂) ∧ IsContinuousCocycle c ∧ IsTrivialCocycle c := by
  let testHom : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift fun i ↦ if i = 0 then Equiv.swap (0 : Fin 3) 1 else Equiv.swap (1 : Fin 3) 2
  have hnonab : ∃ a b : nvK1, a * b ≠ b * a := by
    refine ⟨⟨(1, FreeGroup.of 0), rfl⟩, ⟨(1, FreeGroup.of 1), rfl⟩, fun heq ↦ ?_⟩
    have hval := congrArg (fun k : nvK1 ↦ testHom k.1.2 0) heq
    change (testHom (FreeGroup.of 0) * testHom (FreeGroup.of 1)) 0 =
      (testHom (FreeGroup.of 1) * testHom (FreeGroup.of 0)) 0 at hval
    simp only [testHom, Equiv.Perm.mul_apply, FreeGroup.lift_apply_of, ite_true,
      (by decide : (1 : Fin 2) ≠ 0), ite_false] at hval
    exact absurd hval (by decide)
  have hne_bot : nvK1 ≠ ⊥ := by
    intro hbot
    have ha : ((1, FreeGroup.of (0 : Fin 2)) : NVGroup1) ∈ nvK1 := rfl
    rw [hbot, Subgroup.mem_bot] at ha
    have hval := congrArg (fun g : NVGroup1 ↦ testHom g.2 0) ha
    change testHom (FreeGroup.of 0) 0 = testHom 1 0 at hval
    simp only [testHom, FreeGroup.lift_apply_of, ite_true, map_one, Equiv.Perm.one_apply] at hval
    exact absurd hval (by decide)
  let g₂ : NVGroup1 := (Multiplicative.ofAdd (1, 0), 1)
  have hg₂ : g₂ ∉ nvK1 := fun hmem ↦ by
    have h1 : ((1 : ℤ), (0 : ℤ)) ≠ (0, 0) := by decide
    exact h1 (Multiplicative.ofAdd.injective hmem)
  have hne_top : nvK1 ≠ ⊤ := fun htop ↦ hg₂ (htop.symm ▸ Subgroup.mem_top g₂)
  let topX : TopologicalSpace (Fin 3) := ⊥
  have compX : CompactSpace (Fin 3) := @Finite.compactSpace (Fin 3) topX inferInstance
  have discX : DiscreteTopology (Fin 3) := ⟨rfl⟩
  let actX : MulAction nvK1 (Fin 3) := MulAction.compHom (Fin 3) nvHom1
  let topG : TopologicalSpace NVGroup1 := ⊥
  have discG : DiscreteTopology NVGroup1 := ⟨rfl⟩
  have h₁ : Multiplicative.ofAdd (1 : ZMod 2) ≠ 1 := Multiplicative.ofAdd.injective.ne (by decide)
  refine ⟨NVGroup1, Multiplicative (ZMod 2), Fin 3, inferInstance, nv_fg_G1, nvK1, nv_fg_K1,
    hnonab, hne_bot, hne_top, nv_comm1, nv_end1,
    topX, compX, actX, (0 : Fin 3), nvHom1_zero, nvHom1_nontrivial,
    topG, inferInstance, inferInstance, inferInstance, fun L ↦ ?_⟩
  exact @nonvacuous_cocycle_witness NVGroup1 (Fin 3) (Multiplicative (ZMod 2))
    inferInstance nv_fg_G1 nvK1 nv_fg_K1 nv_comm1 nv_end1 ⟨g₂, hg₂⟩
    topX compX discX actX (0 : Fin 3) (1 : Fin 3) (by decide) nvHom1_zero
    topG discG inferInstance inferInstance inferInstance
    (Multiplicative.ofAdd (1 : ZMod 2)) h₁ L

end NonVacuity

end Papers.arxiv_1711_02251

end
