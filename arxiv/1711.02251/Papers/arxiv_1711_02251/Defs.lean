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

public import PaperLib.GroupTheory.GroupAction.Commensurating
public import Mathlib.Data.ZMod.Defs
public import Mathlib.GroupTheory.Commensurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.SetTheory.Cardinal.ENat
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.Group.Defs
public import Mathlib.Topology.Metrizable.Uniformity

import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Index

/-!
# Core Definitions and Section 2 Preliminaries for Coinduced Actions and Relative Ends

Foundational definitions and preliminary propositions for Yongle Jiang's
*Continuous cocycle superrigidity for coinduced actions and relative ends* (`arXiv:1711.02251v3`):

1. **Commensurated subgroups** (`commensurator_eq_top_iff_exists_finset_mul_subset`,
   `commensurator_eq_top_iff_exists_finset_left_mul_subset`): finite coset covering
   characterizations of `Comm_G(K) = G`.
2. **Coinduced actions** (`CosetSection`, `normalizedCosetSection`, `schreierCocycle`,
   `CoinducedSpace`, `ShiftSubspace`, `coinducedHomeomorphShiftSubspace`,
   `coinducedHomeomorphLift`, `fixedPoint_coinduced_iff`): Schreier cocycle, left shift
   conjugacy, lift independence, and fixed-point characterization.
3. **B. H. Neumann covering corollary** (`finiteIndex_of_eq_biUnion_left_right`): a group equal to
   a finite union `⋃ s ∈ F, ⋃ t ∈ F, sKt` implies `[G : K] < ∞`.
4. **Relative ends** (`dimZ2`, `leftMulRepresentation`, `leftMulRep`, `kFiniteSubmodule`,
   `kFiniteRepresentation`, `kFiniteRep`, `quotKFiniteRepresentation`, `quotKFiniteRep`,
   `tildeEndCount`, `cosetMulRepresentation`, `cosetMulRep`, `cosetFiniteSubmodule`,
   `quotCosetFiniteRepresentation`, `quotCosetFiniteRep`, `geomEndCount`): algebraic
   ($\widetilde{e}(G, K)$) and geometric ($e(G, K)$) relative end invariants.
5. **Continuous cocycles** (`IsContinuousCocycle`, `IsTrivialCocycle`): cocycle identity,
   triviality, and local dependence on finitely many cosets over compact spaces.

## Source correspondence

* Section 1 (`arXiv:1711.02251v3`, L60): `IsContinuousCocycle`, `IsTrivialCocycle`.
* Section 2, Proposition 2.1: `commensurator_eq_top_iff_exists_finset_mul_subset`.
* Section 2 (L123–L125): `CosetSection`, `schreierCocycle`, `CoinducedSpace`, `ShiftSubspace`,
  `coinducedHomeomorphShiftSubspace`, `coinducedHomeomorphLift`.
* Section 2, Proposition 2.2: `fixedPoint_coinduced_iff`,
  `exists_fixedPoint_coinduced_of_fixedPoint`.
* Section 2, Proposition 2.3: `finiteIndex_of_eq_biUnion_left_right`.
* Section 2 (L160–L167): `dimZ2`, `kFiniteSubmodule`, `tildeEndCount`,
  `cosetFiniteSubmodule`, `geomEndCount`.
* Section 4 (L250): `IsContinuousCocycle.exists_finset_eqOn`.
-/

public section

universe u v

open Filter Function Set TopologicalSpace
open scoped Pointwise Topology Uniformity

namespace Papers.arxiv_1711_02251

/-! ### 1. Commensurators and Finite Coset Coverings (Proposition 2.1) -/

section Commensurator

variable {G : Type*} [Group G]

private lemma isFiniteRelIndex_conj_of_forall_mul_finset (K : Subgroup G)
    (h : ∀ g : G, ∃ F : Finset G, ∀ k ∈ K, ∃ s ∈ F, ∃ k' ∈ K, k * g = s * k') (g : G) :
    (MulAut.conj g • K).IsFiniteRelIndex K := by
  classical
  obtain ⟨F, hF⟩ := h g
  let t : K → F := fun k ↦
    let hk := hF k.1 k.2
    ⟨hk.choose, hk.choose_spec.1⟩
  have ht_spec (k : K) : ∃ k' ∈ K, (k : G) * g = (t k : G) * k' :=
    (hF k.1 k.2).choose_spec.2
  let H : Subgroup K := (MulAut.conj g • K).subgroupOf K
  have hcoset (k₁ k₂ : K) (ht : t k₁ = t k₂) :
      (k₁ : K ⧸ H) = (k₂ : K ⧸ H) := by
    rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
    obtain ⟨k₁', hk₁', h₁⟩ := ht_spec k₁
    obtain ⟨k₂', hk₂', h₂⟩ := ht_spec k₂
    have ht_eq : (t k₁ : G) = (t k₂ : G) := congrArg Subtype.val ht
    have hmul : g⁻¹ * ((k₁ : G)⁻¹ * (k₂ : G)) * g = (k₁')⁻¹ * k₂' := by
      have h₁' : g⁻¹ * (k₁ : G)⁻¹ = (k₁')⁻¹ * (t k₁ : G)⁻¹ := by
        have := congrArg (·⁻¹) h₁
        simpa [mul_inv_rev] using this
      calc g⁻¹ * ((k₁ : G)⁻¹ * (k₂ : G)) * g
          = (g⁻¹ * (k₁ : G)⁻¹) * ((k₂ : G) * g) := by group
        _ = ((k₁')⁻¹ * (t k₁ : G)⁻¹) * ((t k₂ : G) * k₂') := by rw [h₁', h₂]
        _ = (k₁')⁻¹ * k₂' := by rw [ht_eq]; group
    rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    change (MulAut.conj g)⁻¹ ((k₁⁻¹ * k₂ : K) : G) ∈ K
    simp only [MulAut.conj_inv_apply, Subgroup.coe_mul, InvMemClass.coe_inv]
    rw [hmul]
    exact K.mul_mem (K.inv_mem hk₁') hk₂'
  let inj : (K ⧸ H) → F := fun q ↦ t (Quotient.out q)
  have hinj : Function.Injective inj := fun q₁ q₂ hq ↦ by
    have heq := hcoset (Quotient.out q₁) (Quotient.out q₂) hq
    simpa only [Quotient.out_eq'] using heq
  have : Finite (K ⧸ H) := Finite.of_injective inj hinj
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  exact Subgroup.finiteIndex_of_finite_quotient

private lemma isFiniteRelIndex_of_conj_isFiniteRelIndex (K : Subgroup G) (g : G)
    (h : (MulAut.conj g⁻¹ • K).IsFiniteRelIndex K) :
    K.IsFiniteRelIndex (MulAut.conj g • K) := by
  have : ((MulAut.conj g⁻¹ • K).subgroupOf K).FiniteIndex :=
    have := h
    inferInstance
  let _ : Finite (K ⧸ (MulAut.conj g⁻¹ • K).subgroupOf K) :=
    Subgroup.finite_quotient_of_finiteIndex
  let φ : ↥(MulAut.conj g • K) → K := fun x ↦
    ⟨g⁻¹ * (x : G) * g, by
      have hx := x.2
      rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hx
      change (MulAut.conj g)⁻¹ (x : G) ∈ K at hx
      simpa [MulAut.conj_inv_apply] using hx⟩
  let ψ : K → ↥(MulAut.conj g • K) := fun k ↦
    ⟨g * (k : G) * g⁻¹, ⟨k, k.2, by simp [MulAut.conj_apply]⟩⟩
  let eqv : ↥(MulAut.conj g • K) ≃ K :=
    { toFun := φ
      invFun := ψ
      left_inv := fun x ↦ by ext; simp [φ, ψ, mul_assoc]
      right_inv := fun k ↦ by ext; simp [φ, ψ, mul_assoc] }
  let H₁ : Subgroup ↥(MulAut.conj g • K) := K.subgroupOf (MulAut.conj g • K)
  let H₂ : Subgroup K := (MulAut.conj g⁻¹ • K).subgroupOf K
  let inj : (↥(MulAut.conj g • K) ⧸ H₁) → (K ⧸ H₂) :=
    Quotient.lift (fun a ↦ QuotientGroup.mk (φ a)) fun a b hab ↦ by
      rw [QuotientGroup.eq]
      have hab' : (a : G)⁻¹ * (b : G) ∈ K := by
        simpa [H₁, Subgroup.mem_subgroupOf] using QuotientGroup.leftRel_apply.mp hab
      rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change (MulAut.conj g⁻¹)⁻¹ (((φ a)⁻¹ * φ b : K) : G) ∈ K
      have heq : (MulAut.conj g⁻¹)⁻¹ (((φ a)⁻¹ * φ b : K) : G) = (a : G)⁻¹ * (b : G) := by
        simp only [φ, Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.conj_inv_apply, inv_inv]
        group
      rwa [heq]
  have hinj : Function.Injective inj := by
    intro q₁ q₂ hq
    induction q₁ using Quotient.inductionOn with
    | _ a =>
      induction q₂ using Quotient.inductionOn with
      | _ b =>
        dsimp only [inj] at hq
        rw [Quotient.lift_mk, Quotient.lift_mk, QuotientGroup.eq] at hq
        rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
        rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hq
        change (MulAut.conj g⁻¹)⁻¹ (((φ a)⁻¹ * φ b : K) : G) ∈ K at hq
        have heq : (MulAut.conj g⁻¹)⁻¹ (((φ a)⁻¹ * φ b : K) : G) = (a : G)⁻¹ * (b : G) := by
          simp only [φ, Subgroup.coe_mul, InvMemClass.coe_inv, MulAut.conj_inv_apply, inv_inv]
          group
        rw [heq] at hq
        exact hq
  have _ : Finite (↥(MulAut.conj g • K) ⧸ H₁) := Finite.of_injective inj hinj
  rw [Subgroup.isFiniteRelIndex_iff_finiteIndex]
  exact Subgroup.finiteIndex_of_finite_quotient

/-- **Proposition 2.1**: A subgroup `K` is commensurated in `G` (`Comm_G(K) = G`) if and only if
for every `g : G`, there is a finite subset `F ⊆ G` such that `K g ⊆ F K`. -/
theorem commensurator_eq_top_iff_exists_finset_mul_subset (K : Subgroup G) :
    Subgroup.Commensurable.commensurator K = ⊤ ↔
      ∀ g : G, ∃ F : Finset G, ∀ k ∈ K, ∃ s ∈ F, ∃ k' ∈ K, k * g = s * k' := by
  classical
  constructor
  · intro htop g
    have hg : g ∈ Subgroup.Commensurable.commensurator K := htop.symm ▸ Subgroup.mem_top g
    rw [Subgroup.Commensurable.commensurator_mem_iff] at hg
    have : (MulAut.conj g • K).IsFiniteRelIndex K := hg.1
    have hrel : ((MulAut.conj g • K).subgroupOf K).FiniteIndex := inferInstance
    let _ : Fintype (K ⧸ (MulAut.conj g • K).subgroupOf K) :=
      Subgroup.fintypeQuotientOfFiniteIndex
    let F : Finset G :=
      Finset.univ.image (fun q : K ⧸ (MulAut.conj g • K).subgroupOf K ↦
        ((Quotient.out q : K) : G) * g)
    refine ⟨F, fun k hk ↦ ?_⟩
    let kK : K := ⟨k, hk⟩
    let q : K ⧸ (MulAut.conj g • K).subgroupOf K := QuotientGroup.mk kK
    let r : K := Quotient.out q
    have hrq : (r : K ⧸ (MulAut.conj g • K).subgroupOf K) = q := Quotient.out_eq' q
    have hmem : r⁻¹ * kK ∈ (MulAut.conj g • K).subgroupOf K := QuotientGroup.eq.mp hrq
    rw [Subgroup.mem_subgroupOf, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
    change (MulAut.conj g)⁻¹ ((r⁻¹ * kK : K) : G) ∈ K at hmem
    simp only [MulAut.conj_inv_apply, Subgroup.coe_mul, InvMemClass.coe_inv] at hmem
    refine ⟨(r : G) * g, Finset.mem_image_of_mem _ (Finset.mem_univ q),
      g⁻¹ * ((r : G)⁻¹ * k) * g, hmem, ?_⟩
    group
  · intro h
    rw [eq_top_iff]
    intro g _
    rw [Subgroup.Commensurable.commensurator_mem_iff]
    exact ⟨isFiniteRelIndex_conj_of_forall_mul_finset K h g,
      isFiniteRelIndex_of_conj_isFiniteRelIndex K g
        (isFiniteRelIndex_conj_of_forall_mul_finset K h g⁻¹)⟩

/-- Symmetric characterization of `Comm_G(K) = G`: for every `g : G`, there is a finite subset
`F ⊆ G` such that `g K ⊆ K F`. -/
theorem commensurator_eq_top_iff_exists_finset_left_mul_subset (K : Subgroup G) :
    Subgroup.Commensurable.commensurator K = ⊤ ↔
      ∀ g : G, ∃ F : Finset G, ∀ k ∈ K, ∃ k' ∈ K, ∃ s ∈ F, g * k = k' * s := by
  classical
  rw [commensurator_eq_top_iff_exists_finset_mul_subset]
  constructor
  · intro h g
    obtain ⟨F, hF⟩ := h g⁻¹
    refine ⟨F.image (·⁻¹), fun k hk ↦ ?_⟩
    obtain ⟨s, hs, k', hk', hsk⟩ := hF k⁻¹ (K.inv_mem hk)
    refine ⟨(k')⁻¹, K.inv_mem hk', s⁻¹, Finset.mem_image_of_mem _ hs, ?_⟩
    have := congrArg (·⁻¹) hsk
    simpa [mul_inv_rev] using this
  · intro h g
    obtain ⟨F, hF⟩ := h g⁻¹
    refine ⟨F.image (·⁻¹), fun k hk ↦ ?_⟩
    obtain ⟨k', hk', s, hs, hks⟩ := hF k⁻¹ (K.inv_mem hk)
    refine ⟨s⁻¹, Finset.mem_image_of_mem _ hs, (k')⁻¹, K.inv_mem hk', ?_⟩
    have := congrArg (·⁻¹) hks
    simpa [mul_inv_rev] using this

end Commensurator

/-! ### 2. Coinduced Actions, Shift Conjugacy, and Fixed Points (Proposition 2.2) -/

section Coinduced

/-- A section `L : G ⧸ K → G` of the canonical quotient map `G → G ⧸ K`. -/
structure CosetSection {G : Type*} [Group G] (K : Subgroup G) where
  /-- The coset representative chosen for each left coset. -/
  toFun : G ⧸ K → G
  /-- Each chosen representative projects back to the original coset. -/
  coe_mk' : ∀ q : G ⧸ K, (toFun q : G ⧸ K) = q

instance {G : Type*} [Group G] (K : Subgroup G) :
    CoeFun (CosetSection K) (fun _ ↦ G ⧸ K → G) :=
  ⟨CosetSection.toFun⟩

@[simp]
lemma cosetSection_coe_mk {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    (q : G ⧸ K) : (L q : G ⧸ K) = q :=
  L.coe_mk' q

/-- The normalized left-coset section sending `(1 : G) : G ⧸ K` to `1 : G`, built on
`MulAction.cosetTransversal`. -/
@[expose] noncomputable def normalizedCosetSection {G : Type*} [Group G] (K : Subgroup G) :
    CosetSection K where
  toFun := MulAction.cosetTransversal K
  coe_mk' := MulAction.mk_cosetTransversal K

@[simp]
lemma normalizedCosetSection_one {G : Type*} [Group G] (K : Subgroup G) :
    normalizedCosetSection K ((1 : G) : G ⧸ K) = 1 :=
  MulAction.cosetTransversal_one K

/-- The Schreier cocycle `δ(g, q) = L(g • q)⁻¹ * g * L(q) ∈ K` associated with a coset section
`L : CosetSection K`. -/
@[expose] def schreierCocycle {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    (g : G) (q : G ⧸ K) : K :=
  ⟨(L (g • q))⁻¹ * (g * L q), by
    have h1 : ((g * L q : G) : G ⧸ K) = g • q := by
      change g • ((L q : G) : G ⧸ K) = g • q
      rw [cosetSection_coe_mk]
    exact QuotientGroup.eq.mp ((cosetSection_coe_mk L (g • q)).trans h1.symm)⟩

lemma schreierCocycle_coe {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    (g : G) (q : G ⧸ K) :
    (schreierCocycle L g q : G) = (L (g • q))⁻¹ * (g * L q) := rfl

@[simp]
lemma schreierCocycle_one {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    (q : G ⧸ K) : schreierCocycle L 1 q = 1 := by
  ext
  simp [schreierCocycle_coe]

lemma schreierCocycle_mul {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    (g₁ g₂ : G) (q : G ⧸ K) :
    schreierCocycle L (g₁ * g₂) q = schreierCocycle L g₁ (g₂ • q) * schreierCocycle L g₂ q := by
  ext
  simp [schreierCocycle_coe, mul_smul, mul_assoc]

lemma schreierCocycle_normalizedCosetSection {G : Type*} [Group G] (K : Subgroup G)
    (g : G) (q : G ⧸ K) :
    schreierCocycle (normalizedCosetSection K) g q = MulAction.cosetSchreierCocycle K g q :=
  rfl

/-- Configuration space `X^{G/K}` carrying the coinduced `G`-action associated with a coset
section `L : CosetSection K`. -/
@[expose] def CoinducedSpace {G : Type*} [Group G] {K : Subgroup G}
    (_L : CosetSection K) (X : Type*) : Type _ :=
  G ⧸ K → X

namespace CoinducedSpace

section Basic

variable {G : Type*} [Group G] {K : Subgroup G} {L : CosetSection K} {X : Type*}

/-- View an element of `CoinducedSpace L X` as a function `G ⧸ K → X`. -/
@[expose] def toFun (y : CoinducedSpace L X) : G ⧸ K → X := y

/-- Construct an element of `CoinducedSpace L X` from a function `G ⧸ K → X`. -/
@[expose] def ofFun (f : G ⧸ K → X) : CoinducedSpace L X := f

instance instCoeFun : CoeFun (CoinducedSpace L X) (fun _ ↦ G ⧸ K → X) := ⟨toFun⟩

@[simp] lemma toFun_ofFun (f : G ⧸ K → X) : toFun (L := L) (ofFun f) = f := rfl
@[simp] lemma ofFun_toFun (y : CoinducedSpace L X) : ofFun (toFun y) = y := rfl
@[simp] lemma ofFun_apply (f : G ⧸ K → X) (q : G ⧸ K) : ofFun (L := L) f q = f q := rfl
@[ext] lemma ext {y₁ y₂ : CoinducedSpace L X} (h : ∀ q : G ⧸ K, y₁ q = y₂ q) : y₁ = y₂ := funext h

/-- The constant configuration `q ↦ x₀` in `CoinducedSpace L X`. -/
@[expose] def const (L : CosetSection K) (x₀ : X) : CoinducedSpace L X := ofFun fun _ ↦ x₀

@[simp] lemma const_apply (x₀ : X) (q : G ⧸ K) : const L x₀ q = x₀ := rfl

instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (CoinducedSpace L X) :=
  inferInstanceAs (TopologicalSpace (G ⧸ K → X))

instance instUniformSpace [UniformSpace X] : UniformSpace (CoinducedSpace L X) :=
  inferInstanceAs (UniformSpace (G ⧸ K → X))

instance instCompactSpace [TopologicalSpace X] [CompactSpace X] :
    CompactSpace (CoinducedSpace L X) :=
  inferInstanceAs (CompactSpace (G ⧸ K → X))

instance instT2Space [TopologicalSpace X] [T2Space X] : T2Space (CoinducedSpace L X) :=
  inferInstanceAs (T2Space (G ⧸ K → X))

instance instSecondCountableTopology [Countable (G ⧸ K)] [TopologicalSpace X]
    [SecondCountableTopology X] : SecondCountableTopology (CoinducedSpace L X) :=
  inferInstanceAs (SecondCountableTopology (G ⧸ K → X))

instance instMetrizableSpace [Countable (G ⧸ K)] [TopologicalSpace X] [MetrizableSpace X] :
    MetrizableSpace (CoinducedSpace L X) := by
  let _ : UniformSpace X := pseudoMetrizableSpaceUniformity X
  have := pseudoMetrizableSpaceUniformity_countably_generated X
  have : (𝓤 (CoinducedSpace L X)).IsCountablyGenerated := by
    change (𝓤 (G ⧸ K → X)).IsCountablyGenerated
    rw [Pi.uniformity]
    exact inferInstance
  have := UniformSpace.pseudoMetrizableSpace (X := CoinducedSpace L X)
  exact PseudoMetrizableSpace.toMetrizableSpace

instance instMeasurableSpace [MeasurableSpace X] : MeasurableSpace (CoinducedSpace L X) :=
  inferInstanceAs (MeasurableSpace (G ⧸ K → X))

instance instBorelSpace [Countable (G ⧸ K)] [TopologicalSpace X] [SecondCountableTopology X]
    [MeasurableSpace X] [BorelSpace X] : BorelSpace (CoinducedSpace L X) :=
  inferInstanceAs (BorelSpace (G ⧸ K → X))

instance instAddCommGroup [AddCommGroup X] : AddCommGroup (CoinducedSpace L X) :=
  inferInstanceAs (AddCommGroup (G ⧸ K → X))

instance instIsTopologicalAddGroup [TopologicalSpace X] [AddCommGroup X]
    [IsTopologicalAddGroup X] : IsTopologicalAddGroup (CoinducedSpace L X) :=
  inferInstanceAs (IsTopologicalAddGroup (G ⧸ K → X))

lemma continuous_eval [TopologicalSpace X] (q : G ⧸ K) :
    Continuous (fun y : CoinducedSpace L X ↦ y q) :=
  continuous_apply q

lemma continuous_iff {α : Type*} [TopologicalSpace α] [TopologicalSpace X]
    {f : α → CoinducedSpace L X} : Continuous f ↔ ∀ q : G ⧸ K, Continuous (fun a ↦ f a q) :=
  continuous_pi_iff

@[simp] lemma zero_apply [AddCommGroup X] (q : G ⧸ K) : (0 : CoinducedSpace L X) q = 0 := rfl
@[simp] lemma add_apply [AddCommGroup X] (y₁ y₂ : CoinducedSpace L X) (q : G ⧸ K) :
    (y₁ + y₂) q = y₁ q + y₂ q := rfl
@[simp] lemma neg_apply [AddCommGroup X] (y : CoinducedSpace L X) (q : G ⧸ K) :
    (-y) q = -(y q) := rfl

/-- The coinduced `G`-action `(g • y) q = δ(g, g⁻¹ • q) • y (g⁻¹ • q)`. -/
instance instMulAction [MulAction K X] : MulAction G (CoinducedSpace L X) where
  smul g y := ofFun fun q ↦ schreierCocycle L g (g⁻¹ • q) • y (g⁻¹ • q)
  one_smul y := ext fun q ↦ by
    change schreierCocycle L 1 ((1 : G)⁻¹ • q) • y ((1 : G)⁻¹ • q) = y q
    simp
  mul_smul g₁ g₂ y := ext fun q ↦ by
    change schreierCocycle L (g₁ * g₂) ((g₁ * g₂)⁻¹ • q) • y ((g₁ * g₂)⁻¹ • q) =
      schreierCocycle L g₁ (g₁⁻¹ • q) •
        (schreierCocycle L g₂ (g₂⁻¹ • (g₁⁻¹ • q)) • y (g₂⁻¹ • (g₁⁻¹ • q)))
    have hq : (g₁ * g₂)⁻¹ • q = g₂⁻¹ • (g₁⁻¹ • q) := by
      rw [mul_inv_rev, mul_smul]
    have hq' : g₂ • ((g₁ * g₂)⁻¹ • q) = g₁⁻¹ • q := by
      rw [hq, smul_inv_smul]
    rw [schreierCocycle_mul, hq', mul_smul, ← hq]

@[simp]
lemma smul_apply [MulAction K X] (g : G) (y : CoinducedSpace L X) (q : G ⧸ K) :
    (g • y) q = schreierCocycle L g (g⁻¹ • q) • y (g⁻¹ • q) := rfl

instance instDistribMulAction [AddCommGroup X] [DistribMulAction K X] :
    DistribMulAction G (CoinducedSpace L X) where
  smul_zero g := ext fun q ↦ by simp [smul_zero]
  smul_add g y₁ y₂ := ext fun q ↦ by simp [smul_add]

instance instContinuousConstSMul [TopologicalSpace X] [MulAction K X] [ContinuousConstSMul K X] :
    ContinuousConstSMul G (CoinducedSpace L X) where
  continuous_const_smul g := continuous_pi fun q ↦
    (continuous_const_smul (schreierCocycle L g (g⁻¹ • q))).comp (continuous_eval (g⁻¹ • q))

end Basic

end CoinducedSpace

/-- The induced left-shift `K`-invariant subspace `Z = {z : G → X | ∀ g k, z (g k) = k⁻¹ • z g}`
equipped with left translation `(g • z) h = z (g⁻¹ h)`. -/
structure ShiftSubspace {G : Type*} [Group G] (K : Subgroup G) (X : Type*)
    [MulAction K X] where
  /-- Underlying map `G → X`. -/
  toFun : G → X
  /-- Right `K`-equivariance condition `z (g * k) = k⁻¹ • z g`. -/
  equivariant' : ∀ (g : G) (k : K), toFun (g * (k : G)) = k⁻¹ • toFun g

namespace ShiftSubspace

variable {G : Type*} [Group G] {K : Subgroup G} {X : Type*} [MulAction K X]

instance instCoeFun : CoeFun (ShiftSubspace K X) (fun _ ↦ G → X) := ⟨ShiftSubspace.toFun⟩

@[ext] lemma ext {z₁ z₂ : ShiftSubspace K X} (h : ∀ g : G, z₁ g = z₂ g) : z₁ = z₂ := by
  cases z₁; cases z₂; simp only [mk.injEq]; exact funext h

instance instTopologicalSpace [TopologicalSpace X] : TopologicalSpace (ShiftSubspace K X) :=
  TopologicalSpace.induced ShiftSubspace.toFun inferInstance

instance instMulAction : MulAction G (ShiftSubspace K X) where
  smul g z := ⟨fun h ↦ z (g⁻¹ * h), fun h k ↦ by
    have hmul : g⁻¹ * (h * (k : G)) = (g⁻¹ * h) * (k : G) := (mul_assoc _ _ _).symm
    rw [hmul, z.equivariant']⟩
  one_smul z := ext fun h ↦ by change z (1⁻¹ * h) = z h; rw [inv_one, one_mul]
  mul_smul g₁ g₂ z := ext fun h ↦ by
    change z ((g₁ * g₂)⁻¹ * h) = z (g₂⁻¹ * (g₁⁻¹ * h)); rw [mul_inv_rev, mul_assoc]

@[simp]
lemma smul_apply (g : G) (z : ShiftSubspace K X) (h : G) : (g • z) h = z (g⁻¹ * h) := rfl

end ShiftSubspace

/-- Canonical `G`-equivariant homeomorphism between `CoinducedSpace L X` and `ShiftSubspace K X`. -/
@[expose] def coinducedHomeomorphShiftSubspace {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) (X : Type*) [TopologicalSpace X] [MulAction K X]
    [ContinuousConstSMul K X] :
    CoinducedSpace L X ≃ₜ ShiftSubspace K X where
  toFun y :=
    { toFun := fun g ↦
        let k : K :=
          ⟨g⁻¹ * L (g : G ⧸ K), QuotientGroup.eq.mp (cosetSection_coe_mk L (g : G ⧸ K)).symm⟩
        k • y (g : G ⧸ K)
      equivariant' := fun g k ↦ by
        have hcos : ((g * (k : G) : G) : G ⧸ K) = (g : G ⧸ K) := by
          change Quotient.mk _ (g * (k : G)) = Quotient.mk _ g
          rw [QuotientGroup.eq]
          simp
        have hmem₁ : (g * (k : G))⁻¹ * L ((g * (k : G) : G) : G ⧸ K) ∈ K :=
          QuotientGroup.eq.mp (cosetSection_coe_mk L _).symm
        have hmem₀ : g⁻¹ * L (g : G ⧸ K) ∈ K :=
          QuotientGroup.eq.mp (cosetSection_coe_mk L _).symm
        have heq : (⟨(g * (k : G))⁻¹ * L ((g * (k : G) : G) : G ⧸ K), hmem₁⟩ : K) =
            k⁻¹ * ⟨g⁻¹ * L (g : G ⧸ K), hmem₀⟩ := by
          ext
          simp only [Subgroup.coe_mul, InvMemClass.coe_inv, hcos, mul_inv_rev, mul_assoc]
        change (⟨(g * (k : G))⁻¹ * L ((g * (k : G) : G) : G ⧸ K), hmem₁⟩ : K) •
            y ((g * (k : G) : G) : G ⧸ K) =
          k⁻¹ • (⟨g⁻¹ * L (g : G ⧸ K), hmem₀⟩ : K) • y (g : G ⧸ K)
        rw [heq, mul_smul, hcos] }
  invFun z := CoinducedSpace.ofFun fun q ↦ z (L q)
  left_inv y := CoinducedSpace.ext fun q ↦ by
    change (⟨(L q)⁻¹ * L ((L q : G ⧸ K)), _⟩ : K) • y (L q : G ⧸ K) = y q
    have hq : (L q : G ⧸ K) = q := cosetSection_coe_mk L q
    have hk : (⟨(L q)⁻¹ * L (L q : G ⧸ K),
        QuotientGroup.eq.mp (cosetSection_coe_mk L _).symm⟩ : K) = 1 := by
      ext; simp [hq]
    rw [hk, one_smul, hq]
  right_inv z := ShiftSubspace.ext fun g ↦ by
    let k : K := ⟨g⁻¹ * L (g : G ⧸ K), QuotientGroup.eq.mp (cosetSection_coe_mk L _).symm⟩
    change k • z (L (g : G ⧸ K)) = z g
    have hg : g = L (g : G ⧸ K) * (k⁻¹ : K) := by
      simp only [k, InvMemClass.coe_inv, mul_inv_rev, inv_inv]
      group
    conv_rhs => rw [hg]
    rw [z.equivariant', inv_inv]
  continuous_toFun := by
    rw [continuous_induced_rng]
    refine continuous_pi fun g ↦ ?_
    exact (continuous_const_smul _).comp (CoinducedSpace.continuous_eval (g : G ⧸ K))
  continuous_invFun := CoinducedSpace.continuous_iff.mpr fun q ↦
    (continuous_apply (L q)).comp continuous_induced_dom

lemma coinducedHomeomorphShiftSubspace_equivariant {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [TopologicalSpace X] [MulAction K X]
    [ContinuousConstSMul K X] (g : G) (y : CoinducedSpace L X) :
    coinducedHomeomorphShiftSubspace L X (g • y) =
      g • coinducedHomeomorphShiftSubspace L X y := by
  ext h
  dsimp [coinducedHomeomorphShiftSubspace]
  have hcos : g⁻¹ • (h : G ⧸ K) = ((g⁻¹ * h : G) : G ⧸ K) := rfl
  have hcos' : g • ((g⁻¹ * h : G) : G ⧸ K) = (h : G ⧸ K) := by
    rw [← hcos, smul_inv_smul]
  rw [← mul_smul]
  congr 1
  ext
  simp [schreierCocycle_coe, hcos', mul_assoc]

/-- `G`-equivariant homeomorphism conjugating coinduced actions for different coset sections. -/
@[expose] def coinducedHomeomorphLift {G : Type*} [Group G] {K : Subgroup G}
    (L₁ L₂ : CosetSection K) (X : Type*) [TopologicalSpace X] [MulAction K X]
    [ContinuousConstSMul K X] :
    CoinducedSpace L₁ X ≃ₜ CoinducedSpace L₂ X :=
  (coinducedHomeomorphShiftSubspace L₁ X).trans (coinducedHomeomorphShiftSubspace L₂ X).symm

lemma coinducedHomeomorphLift_equivariant {G : Type*} [Group G] {K : Subgroup G}
    (L₁ L₂ : CosetSection K) {X : Type*} [TopologicalSpace X] [MulAction K X]
    [ContinuousConstSMul K X] (g : G) (y : CoinducedSpace L₁ X) :
    coinducedHomeomorphLift L₁ L₂ X (g • y) = g • coinducedHomeomorphLift L₁ L₂ X y := by
  let φ₁ := coinducedHomeomorphShiftSubspace L₁ X
  let φ₂ := coinducedHomeomorphShiftSubspace L₂ X
  have h2 : ∀ z : ShiftSubspace K X, φ₂.symm (g • z) = g • φ₂.symm z := fun z ↦
    φ₂.injective (by
      rw [φ₂.apply_symm_apply, coinducedHomeomorphShiftSubspace_equivariant, φ₂.apply_symm_apply])
  dsimp only [coinducedHomeomorphLift, Homeomorph.trans_apply]
  rw [coinducedHomeomorphShiftSubspace_equivariant]
  exact h2 (φ₁ y)

/-- **Proposition 2.2**: The coinduced action `G ↷ CoinducedSpace L X` has a fixed point iff there
exists `x ∈ X` such that `δ(s, K) • x = δ(t, K) • x` whenever `sK = tK`. In particular, any
`K`-fixed point yields a `G`-fixed point. -/
theorem fixedPoint_coinduced_iff {G : Type*} [Group G] {K : Subgroup G} (L : CosetSection K)
    {X : Type*} [MulAction K X] :
    (∃ y : CoinducedSpace L X, ∀ g : G, g • y = y) ↔
      ∃ x : X, ∀ s t : G, (s : G ⧸ K) = (t : G ⧸ K) →
        schreierCocycle L s ((1 : G) : G ⧸ K) • x =
          schreierCocycle L t ((1 : G) : G ⧸ K) • x := by
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨y ((1 : G) : G ⧸ K), fun s t hst ↦ ?_⟩
    have hs : (s • y) (s : G ⧸ K) = y (s : G ⧸ K) := congrArg (fun z ↦ z (s : G ⧸ K)) (hy s)
    have ht : (t • y) (t : G ⧸ K) = y (t : G ⧸ K) := congrArg (fun z ↦ z (t : G ⧸ K)) (hy t)
    have hs' : s⁻¹ • (s : G ⧸ K) = ((1 : G) : G ⧸ K) := by
      change ((s⁻¹ * s : G) : G ⧸ K) = _
      simp
    have ht' : t⁻¹ • (t : G ⧸ K) = ((1 : G) : G ⧸ K) := by
      change ((t⁻¹ * t : G) : G ⧸ K) = _
      simp
    rw [CoinducedSpace.smul_apply, hs'] at hs
    rw [CoinducedSpace.smul_apply, ht'] at ht
    rw [hs, ht, hst]
  · rintro ⟨x, hx⟩
    let val : G ⧸ K → X := Quotient.lift (fun s ↦ schreierCocycle L s ((1 : G) : G ⧸ K) • x)
      fun s t hst ↦ hx s t (Quotient.sound hst)
    refine ⟨CoinducedSpace.ofFun val, fun g ↦ CoinducedSpace.ext fun q ↦ ?_⟩
    obtain ⟨s, rfl⟩ := QuotientGroup.mk_surjective q
    have hinv : g⁻¹ • (s : G ⧸ K) = ((g⁻¹ * s : G) : G ⧸ K) := rfl
    rw [CoinducedSpace.smul_apply, hinv]
    change schreierCocycle L g ((g⁻¹ * s : G) : G ⧸ K) •
        (schreierCocycle L (g⁻¹ * s) ((1 : G) : G ⧸ K) • x) =
      schreierCocycle L s ((1 : G) : G ⧸ K) • x
    have hact : ((g⁻¹ * s : G) : G ⧸ K) = (g⁻¹ * s) • ((1 : G) : G ⧸ K) := by
      change ((g⁻¹ * s : G) : G ⧸ K) = (((g⁻¹ * s) * 1 : G) : G ⧸ K)
      rw [mul_one]
    rw [hact, ← mul_smul, ← schreierCocycle_mul, mul_inv_cancel_left]

/-- Every `K`-fixed point in `X` induces a `G`-fixed point in `CoinducedSpace L X`. -/
theorem exists_fixedPoint_coinduced_of_fixedPoint {G : Type*} [Group G] {K : Subgroup G}
    (L : CosetSection K) {X : Type*} [MulAction K X] (x₀ : X) (hx₀ : ∀ k : K, k • x₀ = x₀) :
    ∃ y : CoinducedSpace L X, ∀ g : G, g • y = y :=
  (fixedPoint_coinduced_iff L).mpr ⟨x₀, fun s t _ ↦ by simp [hx₀]⟩

end Coinduced

/-! ### 3. B. H. Neumann Finite-Union Corollary (Proposition 2.3) -/

section NeumannDoubleCoset

/-- **Proposition 2.3**: If `G` is covered by finitely many two-sided translates `s K t` with
`s, t ∈ F`, then `[G : K] < ∞`. -/
theorem finiteIndex_of_eq_biUnion_left_right {G : Type*} [Group G] (K : Subgroup G)
    (F : Finset G) (hcov : ∀ g : G, ∃ s ∈ F, ∃ t ∈ F, ∃ k ∈ K, g = s * k * t) :
    K.FiniteIndex := by
  classical
  let H : F × F → Subgroup G := fun p ↦ MulAut.conj p.2.1⁻¹ • K
  let rep : F × F → G := fun p ↦ p.1.1 * p.2.1
  have hcover : ⋃ p ∈ (Finset.univ : Finset (F × F)), rep p • (H p : Set G) = Set.univ := by
    refine Set.eq_univ_iff_forall.mpr fun g ↦ ?_
    obtain ⟨s, hs, t, ht, k, hk, rfl⟩ := hcov g
    refine Set.mem_iUnion₂.mpr ⟨(⟨s, hs⟩, ⟨t, ht⟩), Finset.mem_univ _, ?_⟩
    rw [_root_.mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
    have hconj : (MulAut.conj (t⁻¹ : G))⁻¹ ((s * t)⁻¹ * (s * k * t)) = k := by
      simp only [MulAut.conj_inv_apply, inv_inv]
      group
    change (MulAut.conj (t⁻¹ : G))⁻¹ ((rep (⟨s, hs⟩, ⟨t, ht⟩))⁻¹ * (s * k * t)) ∈ K
    rw [show rep (⟨s, hs⟩, ⟨t, ht⟩) = s * t from rfl, hconj]
    exact hk
  obtain ⟨p, -, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover hcover
  have : (MulAut.conj p.2.1⁻¹ • K).FiniteIndex := hfin
  let _ : Finite (G ⧸ (MulAut.conj p.2.1⁻¹ • K)) :=
    Subgroup.finite_quotient_of_finiteIndex
  let φ : G ≃ G := (MulAut.conj p.2.1).toEquiv
  let e : (G ⧸ K) ≃ (G ⧸ (MulAut.conj p.2.1⁻¹ • K)) :=
    Quotient.congr φ.symm fun a b ↦ by
      simp only [QuotientGroup.leftRel_apply, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      change a⁻¹ * b ∈ K ↔
        (MulAut.conj p.2.1⁻¹)⁻¹ (((MulAut.conj p.2.1).symm a)⁻¹ *
          (MulAut.conj p.2.1).symm b) ∈ K
      have heq : (MulAut.conj p.2.1⁻¹)⁻¹ (((MulAut.conj p.2.1).symm a)⁻¹ *
          (MulAut.conj p.2.1).symm b) = a⁻¹ * b := by
        simp only [MulAut.conj_inv_apply, MulAut.conj_symm_apply, inv_inv]
        group
      rw [heq]
  have _ : Finite (G ⧸ K) := Finite.of_equiv _ e.symm
  exact Subgroup.finiteIndex_of_finite_quotient

end NeumannDoubleCoset

/-! ### 4. Relative End Invariants and Continuous Cocycles -/

section RelativeEndsDefs

/-- `ℕ∞`-valued dimension of a `ZMod 2`-vector space via `Cardinal.toENat`. -/
@[expose] noncomputable def dimZ2 (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] : ℕ∞ :=
  (Module.rank (ZMod 2) V).toENat

lemma dimZ2_def (V : Type*) [AddCommGroup V] [Module (ZMod 2) V] :
    dimZ2 V = (Module.rank (ZMod 2) V).toENat := rfl

lemma dimZ2_congr {V : Type u} {W : Type v} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (e : V ≃ₗ[ZMod 2] W) :
    dimZ2 V = dimZ2 W := by
  rw [dimZ2_def, dimZ2_def, ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) V),
    ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) W), e.lift_rank_eq]

lemma dimZ2_le_of_injective {V : Type u} {W : Type v} [AddCommGroup V] [Module (ZMod 2) V]
    [AddCommGroup W] [Module (ZMod 2) W] (f : V →ₗ[ZMod 2] W) (hf : Function.Injective f) :
    dimZ2 V ≤ dimZ2 W := by
  rw [dimZ2_def, dimZ2_def, ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) V),
    ← Cardinal.toENat_lift (c := Module.rank (ZMod 2) W)]
  exact OrderHomClass.mono Cardinal.toENat (f.lift_rank_le_of_injective hf)

/-- Left `G`-representation on `G → ZMod 2` by left translation `(g • f) x = f (g⁻¹ * x)`. -/
@[expose] noncomputable def leftMulRepresentation (G : Type u) [Group G] :
    Representation (ZMod 2) G (G → ZMod 2) where
  toFun g :=
    { toFun := fun f x ↦ f (g⁻¹ * x)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f x; simp
  map_mul' g₁ g₂ := by ext f x; simp [mul_inv_rev, mul_assoc]

@[simp]
lemma leftMulRepresentation_apply {G : Type u} [Group G] (g : G) (f : G → ZMod 2) (x : G) :
    leftMulRepresentation G g f x = f (g⁻¹ * x) := rfl

/-- Bundled `Rep (ZMod 2) G` object for `leftMulRepresentation G`. -/
@[expose] noncomputable def leftMulRep (G : Type u) [Group G] : Rep.{u} (ZMod 2) G :=
  Rep.of (leftMulRepresentation G)

/-- The `ZMod 2`-submodule `𝔉_K G` of `K`-finite subsets `A ⊆ G` (i.e. `A ⊆ F K` for a finite
`F ⊆ G`). -/
@[expose] def kFiniteSubmodule (G : Type u) [Group G] (K : Subgroup G) :
    Submodule (ZMod 2) (G → ZMod 2) where
  carrier := {f | ∃ F : Finset G, ∀ x : G, f x ≠ 0 → ∃ s ∈ F, ∃ k ∈ K, x = s * k}
  add_mem' := by
    rintro f₁ f₂ ⟨F₁, hF₁⟩ ⟨F₂, hF₂⟩
    classical
    refine ⟨F₁ ∪ F₂, fun x hx ↦ ?_⟩
    have h12 : f₁ x ≠ 0 ∨ f₂ x ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (by simp [h.1, h.2])
    rcases h12 with h1 | h2
    · obtain ⟨s, hs, k, hk, rfl⟩ := hF₁ x h1
      exact ⟨s, Finset.mem_union_left _ hs, k, hk, rfl⟩
    · obtain ⟨s, hs, k, hk, rfl⟩ := hF₂ x h2
      exact ⟨s, Finset.mem_union_right _ hs, k, hk, rfl⟩
  zero_mem' := ⟨∅, fun x hx ↦ absurd rfl hx⟩
  smul_mem' := by
    rintro a f ⟨F, hF⟩
    refine ⟨F, fun x hx ↦ hF x fun hf0 ↦ hx (by simp [hf0])⟩

@[simp]
lemma mem_kFiniteSubmodule_iff {G : Type u} [Group G] (K : Subgroup G) (f : G → ZMod 2) :
    f ∈ kFiniteSubmodule G K ↔
      ∃ F : Finset G, ∀ x : G, f x ≠ 0 → ∃ s ∈ F, ∃ k ∈ K, x = s * k :=
  Iff.rfl

/-- `kFiniteSubmodule G K` is invariant under left `G`-translation. -/
lemma leftMul_mem_kFiniteSubmodule {G : Type u} [Group G] (K : Subgroup G) (g : G)
    {f : G → ZMod 2} (hf : f ∈ kFiniteSubmodule G K) :
    leftMulRepresentation G g f ∈ kFiniteSubmodule G K := by
  classical
  obtain ⟨F, hF⟩ := hf
  refine ⟨F.image (g * ·), fun x hx ↦ ?_⟩
  obtain ⟨s, hs, k, hk, hxs⟩ := hF (g⁻¹ * x) hx
  refine ⟨g * s, Finset.mem_image_of_mem _ hs, k, hk, ?_⟩
  calc x = g * (g⁻¹ * x) := (mul_inv_cancel_left g x).symm
    _ = g * (s * k) := by rw [hxs]
    _ = (g * s) * k := (mul_assoc _ _ _).symm

/-- The `ZMod 2`-linear `G`-representation `𝔉_K G`. -/
@[expose] noncomputable def kFiniteRepresentation (G : Type u) [Group G] (K : Subgroup G) :
    Representation (ZMod 2) G (kFiniteSubmodule G K) where
  toFun g :=
    { toFun := fun f ↦ ⟨leftMulRepresentation G g f.1, leftMul_mem_kFiniteSubmodule K g f.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext ⟨f, hf⟩ x; simp
  map_mul' g₁ g₂ := by
    ext ⟨f, hf⟩ x
    change f ((g₁ * g₂)⁻¹ * x) = f (g₂⁻¹ * (g₁⁻¹ * x))
    rw [mul_inv_rev, mul_assoc]

/-- The `ZMod 2 [G]`-representation `𝔉_K G`. -/
@[expose] noncomputable def kFiniteRep (G : Type u) [Group G] (K : Subgroup G) :
    Rep.{u} (ZMod 2) G :=
  Rep.of (kFiniteRepresentation G K)

/-- The quotient `ZMod 2`-linear `G`-representation `𝔓G / 𝔉_K G`. -/
@[expose] noncomputable def quotKFiniteRepresentation (G : Type u) [Group G] (K : Subgroup G) :
    Representation (ZMod 2) G ((G → ZMod 2) ⧸ kFiniteSubmodule G K) where
  toFun g :=
    (kFiniteSubmodule G K).mapQ (kFiniteSubmodule G K) (leftMulRepresentation G g)
      fun _ hf ↦ leftMul_mem_kFiniteSubmodule K g hf
  map_one' := by
    apply Submodule.quot_hom_ext
    intro f
    simp
  map_mul' g₁ g₂ := by
    apply Submodule.quot_hom_ext
    intro f
    simp [map_mul]

/-- The quotient `ZMod 2 [G]`-representation `𝔓G / 𝔉_K G`. -/
@[expose] noncomputable def quotKFiniteRep (G : Type u) [Group G] (K : Subgroup G) :
    Rep.{u} (ZMod 2) G :=
  Rep.of (quotKFiniteRepresentation G K)

/-- The algebraic (filtered) end invariant `ẽ(G, K) = dim_{ℤ₂} (𝔓G / 𝔉_K G)^G`. -/
@[expose] noncomputable def tildeEndCount (G : Type u) [Group G] (K : Subgroup G) : ℕ∞ :=
  dimZ2 ((quotKFiniteRepresentation G K).invariants)

lemma tildeEndCount_def (G : Type u) [Group G] (K : Subgroup G) :
    tildeEndCount G K = dimZ2 ((quotKFiniteRepresentation G K).invariants) := rfl

/-- Left `G`-representation on `G ⧸ K → ZMod 2` by `(g • f) q = f (g⁻¹ • q)`. -/
@[expose] noncomputable def cosetMulRepresentation (G : Type u) [Group G] (K : Subgroup G) :
    Representation (ZMod 2) G (G ⧸ K → ZMod 2) where
  toFun g :=
    { toFun := fun f q ↦ f (g⁻¹ • q)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_one' := by ext f q; simp
  map_mul' g₁ g₂ := by ext f q; simp [mul_inv_rev, mul_smul]

@[simp]
lemma cosetMulRepresentation_apply {G : Type u} [Group G] (K : Subgroup G) (g : G)
    (f : G ⧸ K → ZMod 2) (q : G ⧸ K) :
    cosetMulRepresentation G K g f q = f (g⁻¹ • q) := rfl

/-- Bundled `Rep (ZMod 2) G` object for `cosetMulRepresentation G K`. -/
@[expose] noncomputable def cosetMulRep (G : Type u) [Group G] (K : Subgroup G) :
    Rep.{u} (ZMod 2) G :=
  Rep.of (cosetMulRepresentation G K)

/-- The `ZMod 2`-submodule `𝔉(G/K)` of finitely supported functions `G ⧸ K → ZMod 2`. -/
@[expose] def cosetFiniteSubmodule (G : Type u) [Group G] (K : Subgroup G) :
    Submodule (ZMod 2) (G ⧸ K → ZMod 2) where
  carrier := {f | (Function.support f).Finite}
  add_mem' := by
    intro f₁ f₂ hf₁ hf₂
    exact (hf₁.union hf₂).subset (Function.support_add f₁ f₂)
  zero_mem' := by simp
  smul_mem' := by
    intro a f hf
    exact hf.subset fun q hq ↦ by
      change a • f q ≠ 0 at hq
      intro hf0
      exact hq (by simp [hf0])

@[simp]
lemma mem_cosetFiniteSubmodule_iff {G : Type u} [Group G] (K : Subgroup G)
    (f : G ⧸ K → ZMod 2) :
    f ∈ cosetFiniteSubmodule G K ↔ (Function.support f).Finite :=
  Iff.rfl

lemma cosetMul_mem_cosetFiniteSubmodule {G : Type u} [Group G] (K : Subgroup G) (g : G)
    {f : G ⧸ K → ZMod 2} (hf : f ∈ cosetFiniteSubmodule G K) :
    cosetMulRepresentation G K g f ∈ cosetFiniteSubmodule G K := by
  have hsup :
      Function.support (cosetMulRepresentation G K g f) = (g • ·) '' Function.support f := by
    ext q
    simp only [Function.mem_support, cosetMulRepresentation_apply, ne_eq, Set.mem_image]
    exact ⟨fun h ↦ ⟨g⁻¹ • q, h, smul_inv_smul g q⟩,
      fun ⟨q', hq', hqq'⟩ ↦ by rwa [← hqq', inv_smul_smul]⟩
  rw [mem_cosetFiniteSubmodule_iff, hsup]
  exact hf.image _

/-- The quotient `ZMod 2`-linear `G`-representation `𝔓(G/K) / 𝔉(G/K)`. -/
@[expose] noncomputable def quotCosetFiniteRepresentation (G : Type u) [Group G] (K : Subgroup G) :
    Representation (ZMod 2) G ((G ⧸ K → ZMod 2) ⧸ cosetFiniteSubmodule G K) where
  toFun g :=
    (cosetFiniteSubmodule G K).mapQ (cosetFiniteSubmodule G K) (cosetMulRepresentation G K g)
      fun _ hf ↦ cosetMul_mem_cosetFiniteSubmodule K g hf
  map_one' := by
    apply Submodule.quot_hom_ext
    intro f
    simp
  map_mul' g₁ g₂ := by
    apply Submodule.quot_hom_ext
    intro f
    simp [map_mul]

/-- The quotient `ZMod 2 [G]`-representation `𝔓(G/K) / 𝔉(G/K)`. -/
@[expose] noncomputable def quotCosetFiniteRep (G : Type u) [Group G] (K : Subgroup G) :
    Rep.{u} (ZMod 2) G :=
  Rep.of (quotCosetFiniteRepresentation G K)

/-- The geometric relative end invariant `e(G, K) = dim_{ℤ₂} (𝔓(G/K) / 𝔉(G/K))^G`. -/
@[expose] noncomputable def geomEndCount (G : Type u) [Group G] (K : Subgroup G) : ℕ∞ :=
  dimZ2 ((quotCosetFiniteRepresentation G K).invariants)

lemma geomEndCount_def (G : Type u) [Group G] (K : Subgroup G) :
    geomEndCount G K = dimZ2 ((quotCosetFiniteRepresentation G K).invariants) := rfl

end RelativeEndsDefs

section Cocycles

/-- A map `c : G → Y → H` is a *continuous cocycle* for a `G`-action on `Y` if `Function.uncurry c`
is continuous on `G × Y` and `c (s * t) y = c s (t • y) * c t y` for all `s, t ∈ G`, `y ∈ Y`. -/
@[expose] def IsContinuousCocycle {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] (c : G → Y → H) : Prop :=
  Continuous (Function.uncurry c) ∧ ∀ (s t : G) (y : Y), c (s * t) y = c s (t • y) * c t y

lemma isContinuousCocycle_def {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] (c : G → Y → H) :
    IsContinuousCocycle c =
      (Continuous (Function.uncurry c) ∧
        ∀ (s t : G) (y : Y), c (s * t) y = c s (t • y) * c t y) := rfl

lemma IsContinuousCocycle.continuous {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] {c : G → Y → H}
    (hc : IsContinuousCocycle c) : Continuous (Function.uncurry c) := hc.1

lemma IsContinuousCocycle.continuous_apply {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] {c : G → Y → H}
    (hc : IsContinuousCocycle c) (g : G) : Continuous (c g) :=
  hc.1.comp (continuous_const.prodMk continuous_id)

lemma IsContinuousCocycle.mul {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] {c : G → Y → H}
    (hc : IsContinuousCocycle c) (s t : G) (y : Y) :
    c (s * t) y = c s (t • y) * c t y := hc.2 s t y

lemma IsContinuousCocycle.one {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace Y] {c : G → Y → H}
    (hc : IsContinuousCocycle c) (y : Y) : c 1 y = 1 := by
  have h := hc.mul 1 1 y
  rw [one_mul, one_smul] at h
  exact mul_eq_left.mp h.symm

/-- A continuous cocycle `c : G → Y → H` is *trivial* if there exist a group homomorphism
`φ : G →* H` and a continuous transfer map `b : Y → H` such that
`c s y = (b (s • y))⁻¹ * φ s * b y`. -/
@[expose] def IsTrivialCocycle {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace H] [TopologicalSpace Y] (c : G → Y → H) : Prop :=
  ∃ (φ : G →* H) (b : Y → H), Continuous b ∧
    ∀ (s : G) (y : Y), c s y = (b (s • y))⁻¹ * φ s * b y

lemma isTrivialCocycle_def {G H Y : Type*} [Group G] [Group H] [MulAction G Y]
    [TopologicalSpace H] [TopologicalSpace Y] (c : G → Y → H) :
    IsTrivialCocycle c =
      (∃ (φ : G →* H) (b : Y → H), Continuous b ∧
        ∀ (s : G) (y : Y), c s y = (b (s • y))⁻¹ * φ s * b y) := rfl

/-- Any continuous map from a compact product space `ι → X` to a discrete space `H` depends on
only finitely many coordinates. -/
theorem continuous_exists_finset_eqOn_of_compact_discrete {ι X H : Type*}
    [TopologicalSpace X] [CompactSpace X] [TopologicalSpace H] [DiscreteTopology H]
    (f : (ι → X) → H) (hf : Continuous f) :
    ∃ F : Finset ι, ∀ y z : ι → X, (∀ i ∈ F, y i = z i) → f y = f z := by
  classical
  have hcover : ∀ y : ι → X, ∃ (F : Finset ι) (U : ι → Set X),
      (∀ i ∈ F, IsOpen (U i)) ∧ (∀ i ∈ F, y i ∈ U i) ∧
      ∀ z : ι → X, (∀ i ∈ F, z i ∈ U i) → f z = f y := by
    intro y
    have hopen : IsOpen (f ⁻¹' {f y}) := (isOpen_discrete {f y}).preimage hf
    rw [isOpen_pi_iff] at hopen
    obtain ⟨F, U, hU, hyU⟩ := hopen y (Set.mem_singleton (f y))
    refine ⟨F, U, fun i hi ↦ (hU i hi).1, fun i hi ↦ (hU i hi).2, fun z hz ↦ ?_⟩
    exact Set.mem_singleton_iff.mp (hyU (fun i hi ↦ hz i hi))
  choose F_y U_y hU_open hyU hU_eq using hcover
  let B : (ι → X) → Set (ι → X) := fun y ↦ Set.pi (F_y y) (U_y y)
  have hB_open : ∀ y, IsOpen (B y) := fun y ↦
    isOpen_set_pi (F_y y).finite_toSet fun i hi ↦ hU_open y i hi
  have hB_mem : ∀ y, y ∈ B y := fun y i hi ↦ hyU y i hi
  have hB_eq : ∀ y z, z ∈ B y → f z = f y := fun y z hz ↦ hU_eq y z fun i hi ↦ hz i hi
  have huniv : (Set.univ : Set (ι → X)) ⊆ ⋃ y : ι → X, B y := fun y _ ↦
    Set.mem_iUnion.mpr ⟨y, hB_mem y⟩
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover B hB_open huniv
  refine ⟨t.biUnion F_y, fun y z hyz ↦ ?_⟩
  obtain ⟨w, hwt, hyw⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ y))
  have hzw : z ∈ B w := fun i hi ↦ by
    rw [← hyz i (Finset.mem_biUnion.mpr ⟨w, hwt, hi⟩)]
    exact hyw i hi
  exact (hB_eq w y hyw).trans (hB_eq w z hzw).symm

/-- A continuous cocycle `c : G → CoinducedSpace L X → H` into a discrete group `H` depends at each
`g : G` on only finitely many coset coordinates. -/
theorem IsContinuousCocycle.exists_finset_eqOn {G H X : Type*} [Group G] [Group H]
    {K : Subgroup G} {L : CosetSection K} [TopologicalSpace G] [TopologicalSpace H]
    [DiscreteTopology H] [TopologicalSpace X] [CompactSpace X] [MulAction K X]
    {c : G → CoinducedSpace L X → H} (hc : IsContinuousCocycle c) (g : G) :
    ∃ F : Finset (G ⧸ K), ∀ y z : CoinducedSpace L X, (∀ q ∈ F, y q = z q) → c g y = c g z :=
  continuous_exists_finset_eqOn_of_compact_discrete (c g) (hc.continuous_apply g)

end Cocycles

end Papers.arxiv_1711_02251

end
