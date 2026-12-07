module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadrian Andradi and Weng Kin Ho, "A Topological Scott Convergence Theorem", arXiv:1710.03115 (v4)
(LMCS Vol. 15, Issue 1, 2019, DOI: 10.23638/LMCS-15(1:29)2019),
https://arxiv.org/abs/1710.03115. Original paper copyright (c) 2017-2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Topology.Specialization

/-!
# Sup-Sober Spaces, the Scott Derivative, Lower Vietoris Topology, and $C$-Spaces

This module formalizes irreducible subsets and specialization-order least upper bounds (`SpecLUB`),
the irreducibly derived topology (`scottDerivative`), sup-sober $T_0$ spaces (`IsSupSober`) and
their fixed-point characterization under the Scott derivative, the lower Vietoris topology on
irreducible sets (`IrreducibleSet`) and the sobrification topology on
`TopologicalSpace.IrreducibleCloseds`, and Erné's directed-subset approximation theorem for
$C$-spaces (`IsCSpace`).

## Main declarations

- `Papers.arxiv_1710_03115.isIrreducible_iff_finset_inter_nonempty`,
  `Papers.arxiv_1710_03115.isIrreducible_iff_fin_inter_nonempty`,
  `Papers.arxiv_1710_03115.irreducibleSets`: finite-intersection characterizations of
  `IsIrreducible` and the collection $\mathcal{I}$ of all irreducible subsets.
- `Papers.arxiv_1710_03115.SpecLUB`: least upper bounds with respect to the specialization order
  $\leq_\tau$ on a $T_0$ space (`a ≤ b ↔ b ⤳ a`), together with uniqueness, closure invariance,
  generic-point compatibility, directed-set irreducibility
  (`isIrreducible_of_directedOn_of_spec`), the $\mathcal{ID}$ replacement equivalence on
  `Topology.WithUpperSet P` (`isIrreducible_withUpperSet_iff_directed`), and specialization-order
  compatibility on `WithUpperSet`, `WithScott`, and `WithUpper`.
- `Papers.arxiv_1710_03115.scottDerivative`,
  `Papers.arxiv_1710_03115.scottDerivative_withUpperSet_eq_scott`: the irreducibly derived
  topology $\tau_{\mathrm{SI}}$ on a $T_0$ space and its coincidence with the Scott topology on
  Alexandroff spaces $\mathrm{SI}(\mathrm{A} P) = \Sigma P$.
- `Papers.arxiv_1710_03115.IsSupSober`,
  `Papers.arxiv_1710_03115.isSupSober_iff_eq_scottDerivative`: sup-sober $T_0$ spaces, the
  fixed-point characterization $X$ is sup-sober iff $\tau = \tau_{\mathrm{SI}}$, and instances /
  constructors for quasi-sober $T_0$ spaces, $T_1$ spaces, upper spaces `WithUpper P`, and Scott
  spaces `WithScott P` of continuous posets.
- `Papers.arxiv_1710_03115.IrreducibleSet`,
  `Papers.arxiv_1710_03115.lowerVietorisDiamond`,
  `Papers.arxiv_1710_03115.instTopologicalSpaceIrreducibleSet`,
  `Papers.arxiv_1710_03115.isOpen_lowerVietoris_iff`,
  `Papers.arxiv_1710_03115.sobrificationTopology`,
  `Papers.arxiv_1710_03115.isOpen_sobrificationTopology_iff`: the lower Vietoris topology
  $\nu_{\mathcal{I}}$ on irreducible sets, exact characterization of open sets as $\diamond U$,
  and the induced sobrification topology on `TopologicalSpace.IrreducibleCloseds X`.
- `Papers.arxiv_1710_03115.IsCSpace`,
  `Papers.arxiv_1710_03115.exists_directed_subset_specLowerClosure_upperBounds_eq`,
  `Papers.arxiv_1710_03115.exists_directed_subset_specLowerClosure_specLUB_iff`,
  `Papers.arxiv_1710_03115.isCSpace_withScott_of_isContinuousPreorder`,
  `Papers.arxiv_1710_03115.isCSpace_withUpperSet`: $C$-spaces, Erné's directed-subset
  approximation of irreducible sets inside their specialization lower closures, and $C$-space
  theorems for continuous Scott spaces and Alexandroff upper-set spaces.

## Source correspondence

- `arXiv:1710.03115v4` (`submission.tex`):
  - Section 1 (line 187) and Section 2 (lines 217–233):
    `isIrreducible_iff_finset_inter_nonempty`, `isIrreducible_iff_fin_inter_nonempty`,
    `irreducibleSets`, `SpecLUB`, `isIrreducible_withUpperSet_iff_directed`, `scottDerivative`,
    `scottDerivative_withUpperSet_eq_scott`, `IsSupSober`, and
    Theorem 2.1
    (`isSupSober_iff_eq_scottDerivative`, `IsSupSober.of_quasiSober`, `IsSupSober.of_t1Space`,
    `isSupSober_withUpper`, `isSupSober_withScott_of_isContinuousPreorder`).
  - Section 4 (lines 431–437): `IrreducibleSet`, `lowerVietorisDiamond`,
    `instTopologicalSpaceIrreducibleSet`, `isOpen_lowerVietoris_iff`, `sobrificationTopology`,
    `isOpen_sobrificationTopology_iff`.
  - Section 4 (lines 503–516): `IsCSpace`, Proposition 4.7
    (`exists_directed_subset_specLowerClosure_upperBounds_eq`,
    `exists_directed_subset_specLowerClosure_specLUB_iff`),
    `isCSpace_withScott_of_isContinuousPreorder`, `isCSpace_withUpperSet`.
-/

public section

open Set TopologicalSpace Topology
open scoped Topology

namespace Papers.arxiv_1710_03115

/-- The Alexandroff upper-set topology on any partial order is $T_0$. -/
scoped instance instT0SpaceWithUpperSet {P : Type*} [PartialOrder P] :
    T0Space (Topology.WithUpperSet P) :=
  ⟨fun _ _ h ↦ Topology.WithUpperSet.ofUpperSet_inj.mp <|
    le_antisymm (Topology.WithUpperSet.ofUpperSet_le_ofUpperSet.mpr h.specializes')
      (Topology.WithUpperSet.ofUpperSet_le_ofUpperSet.mpr h.specializes)⟩

/-! ### 1. Irreducible Subsets and Specialization-Order Least Upper Bounds -/

section Irreducible

/-- The collection of all irreducible subsets of a topological space `X`. -/
@[expose]
def irreducibleSets (X : Type*) [TopologicalSpace X] : Set (Set X) :=
  {E : Set X | IsIrreducible E}

/-- Unfolding equation for `irreducibleSets`. -/
theorem irreducibleSets_def (X : Type*) [TopologicalSpace X] :
    irreducibleSets X = {E : Set X | IsIrreducible E} :=
  rfl

variable {X : Type*} [TopologicalSpace X]

/-- A subset `E` of a topological space `X` is irreducible if and only if `E` is nonempty and meets
every finite intersection of open sets that each meet `E`. -/
theorem isIrreducible_iff_finset_inter_nonempty {E : Set X} :
    IsIrreducible E ↔
      E.Nonempty ∧
        ∀ (ℱ : Finset (Set X)),
          (∀ U ∈ ℱ, IsOpen U) → (∀ U ∈ ℱ, (E ∩ U).Nonempty) → (E ∩ ⋂ U ∈ ℱ, U).Nonempty := by
  rw [isIrreducible_iff_sInter]
  constructor
  · intro h
    refine ⟨by simpa using h ∅ (by simp) (by simp), fun ℱ hopen hmeet ↦ ?_⟩
    simpa only [sInter_eq_biInter, Finset.mem_coe] using h ℱ hopen hmeet
  · rintro ⟨_, h⟩ ℱ hopen hmeet
    simpa only [sInter_eq_biInter, Finset.mem_coe] using h ℱ hopen hmeet

/-- Indexed finite-intersection characterization of `IsIrreducible`: a subset `E` is irreducible if
and only if `E` is nonempty and meets `⋂ i, U i` for every finite family `U : Fin n → Set X` of
open sets each meeting `E`. -/
theorem isIrreducible_iff_fin_inter_nonempty {E : Set X} :
    IsIrreducible E ↔
      E.Nonempty ∧
        ∀ (n : ℕ) (U : Fin n → Set X),
          (∀ i, IsOpen (U i)) → (∀ i, (E ∩ U i).Nonempty) → (E ∩ ⋂ i, U i).Nonempty := by
  classical
  rw [isIrreducible_iff_finset_inter_nonempty]
  refine and_congr_right fun _ ↦ ⟨fun h n U hopen hmeet ↦ ?_, fun h ℱ hopen hmeet ↦ ?_⟩
  · let ℱ : Finset (Set X) := Finset.univ.image U
    have hℱopen : ∀ V ∈ ℱ, IsOpen V := by
      intro V hV
      rcases Finset.mem_image.mp hV with ⟨i, _, rfl⟩
      exact hopen i
    have hℱmeet : ∀ V ∈ ℱ, (E ∩ V).Nonempty := by
      intro V hV
      rcases Finset.mem_image.mp hV with ⟨i, _, rfl⟩
      exact hmeet i
    obtain ⟨x, hxE, hxI⟩ := h ℱ hℱopen hℱmeet
    refine ⟨x, hxE, mem_iInter.mpr fun i ↦ ?_⟩
    exact mem_iInter₂.mp hxI (U i) (Finset.mem_image_of_mem U (Finset.mem_univ i))
  · let e := ℱ.equivFin
    let U : Fin ℱ.card → Set X := fun i ↦ (e.symm i).1
    have hUopen : ∀ i, IsOpen (U i) := fun i ↦ hopen _ (e.symm i).2
    have hUmeet : ∀ i, (E ∩ U i).Nonempty := fun i ↦ hmeet _ (e.symm i).2
    obtain ⟨x, hxE, hxI⟩ := h ℱ.card U hUopen hUmeet
    refine ⟨x, hxE, mem_iInter₂.mpr fun V hV ↦ ?_⟩
    have hxU := mem_iInter.mp hxI (e ⟨V, hV⟩)
    simpa [U] using hxU

@[simp, grind =]
theorem mem_irreducibleSets_iff {E : Set X} : E ∈ irreducibleSets X ↔ IsIrreducible E :=
  Iff.rfl

/-- Every singleton subset belongs to `irreducibleSets X`. -/
theorem singleton_mem_irreducibleSets (x : X) : ({x} : Set X) ∈ irreducibleSets X :=
  isIrreducible_singleton

/-- Every nonempty subset directed with respect to the specialization order (`b ⤳ a` for `a ≤_τ b`)
is irreducible. -/
theorem isIrreducible_of_directedOn_of_spec {D : Set X} (hne : D.Nonempty)
    (hdir : DirectedOn (fun a b ↦ b ⤳ a) D) : IsIrreducible D := by
  refine ⟨hne, fun U V hU hV ⟨x, hxD, hxU⟩ ⟨y, hyD, hyV⟩ ↦ ?_⟩
  obtain ⟨z, hzD, hzx, hzy⟩ := hdir x hxD y hyD
  exact ⟨z, hzD, hzx.mem_open hU hxU, hzy.mem_open hV hyV⟩

end Irreducible

section SpecLUB

variable {X : Type*} [TopologicalSpace X] [T0Space X]

/-- Least upper bound of `E : Set X` at `x : X` with respect to the specialization partial order
`specializationOrder X` (`a ≤ b ↔ b ⤳ a`). -/
@[expose]
def SpecLUB (E : Set X) (x : X) : Prop :=
  @IsLUB X (specializationOrder X).toLE E x

/-- Unfolding equation for `SpecLUB`. -/
theorem specLUB_def (E : Set X) (x : X) :
    SpecLUB E x = @IsLUB X (specializationOrder X).toLE E x :=
  rfl

/-- Explicit specialization-relation characterization of `SpecLUB`: `x` is the specialization least
upper bound of `E` if and only if `x` specializes to every `e ∈ E` and every point `y` specializing
to all elements of `E` specializes to `x`. -/
@[grind =]
theorem specLUB_iff {E : Set X} {x : X} :
    SpecLUB E x ↔ (∀ e ∈ E, x ⤳ e) ∧ ∀ y : X, (∀ e ∈ E, y ⤳ e) → y ⤳ x := by
  let _ : PartialOrder X := specializationOrder X
  exact Iff.rfl

/-- `SpecLUB E x` is equivalent to `IsLUB` in the `Specialization X` type synonym. -/
theorem specLUB_iff_isLUB_specialization {E : Set X} {x : X} :
    SpecLUB E x ↔ IsLUB (Specialization.toEquiv '' E) (Specialization.toEquiv x) := by
  rw [specLUB_iff, IsLUB, IsLeast, upperBounds, lowerBounds]
  constructor
  · rintro ⟨hub, hleast⟩
    refine ⟨?_, fun y hy ↦ hleast (Specialization.ofEquiv y) fun e he ↦ ?_⟩
    · rintro _ ⟨e, he, rfl⟩
      exact hub e he
    · exact hy ⟨e, he, rfl⟩
  · rintro ⟨hub, hleast⟩
    refine ⟨fun e he ↦ hub ⟨e, he, rfl⟩, fun y hy ↦ hleast ?_⟩
    rintro _ ⟨e, he, rfl⟩
    exact hy e he

/-- In a $T_0$ space, the specialization least upper bound of a subset `E` is unique when it
exists. -/
theorem SpecLUB.unique {E : Set X} {x y : X} (hx : SpecLUB E x) (hy : SpecLUB E y) : x = y :=
  @IsLUB.unique X (specializationOrder X) E x y hx hy

/-- Taking the topological closure of `E` preserves specialization least upper bounds. -/
@[simp]
theorem specLUB_closure_iff {E : Set X} {x : X} : SpecLUB (closure E) x ↔ SpecLUB E x := by
  simp only [specLUB_iff]
  have hub : ∀ z : X, (∀ e ∈ closure E, z ⤳ e) ↔ ∀ e ∈ E, z ⤳ e := fun z ↦ by
    constructor
    · exact fun h e he ↦ h e (subset_closure he)
    · intro h e he
      rw [specializes_iff_mem_closure]
      exact (isClosed_closure.closure_subset_iff.mpr fun a ha ↦ (h a ha).mem_closure) he
  rw [hub x]
  exact and_congr_right fun _ ↦ forall_congr' fun y ↦ imp_congr_left (hub y)

/-- A generic point `x` of `F` is the specialization least upper bound of `F`. -/
theorem isGenericPoint_specLUB {F : Set X} {x : X} (h : IsGenericPoint x F) :
    SpecLUB F x := by
  rw [specLUB_iff]
  exact ⟨fun _ he ↦ h.specializes he, fun _ hy ↦ hy x h.mem⟩

end SpecLUB

section OrderTopologies

variable {P : Type*} [PartialOrder P]

private lemma specializes_withScott_iff_le {a b : WithScott P} : a ⤳ b ↔ b ≤ a := by
  rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]

private lemma specializes_withUpper_iff_le {a b : WithUpper P} : a ⤳ b ↔ b ≤ a := by
  rw [specializes_iff_mem_closure, Topology.IsUpper.closure_singleton, mem_Iic]

/-- On `Topology.WithUpperSet P`, specialization least upper bounds coincide with order-theoretic
least upper bounds. -/
@[simp]
theorem specLUB_withUpperSet_iff {E : Set (WithUpperSet P)} {x : WithUpperSet P} :
    SpecLUB E x ↔ IsLUB E x := by
  simp only [specLUB_iff, IsLUB, IsLeast, upperBounds, lowerBounds, mem_ofPred_eq,
    Topology.IsUpperSet.specializes_iff_le]

/-- On `Topology.WithScott P`, specialization least upper bounds coincide with order-theoretic
least upper bounds. -/
@[simp]
theorem specLUB_withScott_iff {E : Set (WithScott P)} {x : WithScott P} :
    SpecLUB E x ↔ IsLUB E x := by
  simp only [specLUB_iff, IsLUB, IsLeast, upperBounds, lowerBounds, mem_ofPred_eq,
    specializes_withScott_iff_le]

/-- On `Topology.WithUpper P`, specialization least upper bounds coincide with order-theoretic
least upper bounds. -/
@[simp]
theorem specLUB_withUpper_iff {E : Set (WithUpper P)} {x : WithUpper P} :
    SpecLUB E x ↔ IsLUB E x := by
  simp only [specLUB_iff, IsLUB, IsLeast, upperBounds, lowerBounds, mem_ofPred_eq,
    specializes_withUpper_iff_le]

/-- **The $\mathcal{ID}$ Replacement Principle**: in the Alexandroff upper-set space
`Topology.WithUpperSet P` of a poset `P`, a subset `E` is irreducible if and only if `E` is
nonempty and upward-directed. -/
theorem isIrreducible_withUpperSet_iff_directed {E : Set (WithUpperSet P)} :
    IsIrreducible E ↔ E.Nonempty ∧ DirectedOn (· ≤ ·) E := by
  constructor
  · intro hE
    refine ⟨hE.nonempty, fun x hxE y hyE ↦ ?_⟩
    have hOx : IsOpen (Ici x) := Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici x)
    have hOy : IsOpen (Ici y) := Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici y)
    obtain ⟨z, hzE, hxz, hyz⟩ :=
      hE.isPreirreducible (Ici x) (Ici y) hOx hOy ⟨x, hxE, le_rfl⟩ ⟨y, hyE, le_rfl⟩
    exact ⟨z, hzE, hxz, hyz⟩
  · rintro ⟨hne, hdir⟩
    refine isIrreducible_of_directedOn_of_spec hne ?_
    intro x hx y hy
    obtain ⟨z, hz, hxz, hyz⟩ := hdir x hx y hy
    exact ⟨z, hz, Topology.IsUpperSet.specializes_iff_le.mpr hxz,
      Topology.IsUpperSet.specializes_iff_le.mpr hyz⟩

end OrderTopologies

/-! ### 2. The Irreducibly Derived Topology (Scott Derivative) -/

section ScottDerivative

/-- The *irreducibly derived topology* (or *Scott derivative*) $\tau_{\mathrm{SI}}$ of a $T_0$
topological space `(X, t)`: a subset `U` is open in `scottDerivative X` if `U` is open in `t` and
inaccessible by specialization suprema of irreducible subsets. -/
@[expose, instance_reducible]
def scottDerivative (X : Type*) [t : TopologicalSpace X] [T0Space X] : TopologicalSpace X where
  IsOpen U :=
    IsOpen[t] U ∧
      ∀ ⦃E : Set X⦄ ⦃x : X⦄, IsIrreducible E → SpecLUB E x → x ∈ U → (E ∩ U).Nonempty
  isOpen_univ := ⟨@isOpen_univ X t, fun _ _ hE _ _ ↦ by simpa only [inter_univ] using hE.nonempty⟩
  isOpen_inter U V hU hV :=
    ⟨@IsOpen.inter X t U V hU.1 hV.1, fun E x hE hx hxUV ↦
      hE.2 U V hU.1 hV.1 (hU.2 hE hx hxUV.1) (hV.2 hE hx hxUV.2)⟩
  isOpen_sUnion S hS :=
    ⟨@isOpen_sUnion X t S fun U hU ↦ (hS U hU).1, fun E x hE hx ⟨U, hUS, hxU⟩ ↦
      let ⟨e, heE, heU⟩ := (hS U hUS).2 hE hx hxU
      ⟨e, heE, mem_sUnion_of_mem heU hUS⟩⟩

/-- Characterization of open sets in `scottDerivative X`. -/
theorem isOpen_scottDerivative_iff {X : Type*} [t : TopologicalSpace X] [T0Space X] {U : Set X} :
    IsOpen[scottDerivative X] U ↔
      IsOpen[t] U ∧
        ∀ ⦃E : Set X⦄ ⦃x : X⦄, IsIrreducible E → SpecLUB E x → x ∈ U → (E ∩ U).Nonempty :=
  Iff.rfl

/-- Every set open in `scottDerivative X` is open in the original topology on `X`. -/
theorem isOpen_of_isOpen_scottDerivative {X : Type*} [t : TopologicalSpace X] [T0Space X]
    {U : Set X} (hU : IsOpen[scottDerivative X] U) : IsOpen[t] U :=
  hU.1

/-- `scottDerivative X` is coarser than the original topology `t` (`t ≤ scottDerivative X` in
Mathlib's topological lattice order, where `t₁ ≤ t₂` means `t₁` is finer than `t₂`). -/
theorem le_scottDerivative (X : Type*) [t : TopologicalSpace X] [T0Space X] :
    t ≤ scottDerivative X :=
  fun _ hU ↦ hU.1

/-- Characterization of closed sets in `scottDerivative X`: `F` is closed in `scottDerivative X` if
and only if `F` is closed in `t` and closed under specialization suprema of irreducible subsets. -/
theorem isClosed_scottDerivative_iff {X : Type*} [t : TopologicalSpace X] [T0Space X] {F : Set X} :
    IsClosed[scottDerivative X] F ↔
      IsClosed[t] F ∧ ∀ ⦃E : Set X⦄ ⦃x : X⦄, IsIrreducible E → SpecLUB E x → E ⊆ F → x ∈ F := by
  rw [← @isOpen_compl_iff X _ (scottDerivative X), isOpen_scottDerivative_iff,
    @isOpen_compl_iff X _ t]
  refine and_congr_right fun _ ↦ ⟨fun h E x hE hx hEF ↦ ?_, fun h E x hE hx hxFc ↦ ?_⟩
  · by_contra hxF
    obtain ⟨e, heE, heFc⟩ := h hE hx hxF
    exact heFc (hEF heE)
  · by_contra hdisj
    rw [not_nonempty_iff_eq_empty] at hdisj
    have hEF : E ⊆ F := fun e heE ↦ by
      by_contra heF
      exact eq_empty_iff_forall_notMem.mp hdisj e ⟨heE, heF⟩
    exact hxFc (h hE hx hEF)

/-- The Scott derivative of the Alexandroff upper-set topology on any poset `P` coincides with the
Scott topology: $\mathrm{SI}(\mathrm{A} P) = \Sigma P$. -/
theorem scottDerivative_withUpperSet_eq_scott (P : Type*) [PartialOrder P] :
    scottDerivative (WithUpperSet P) = Topology.scott (WithUpperSet P) univ := by
  refine TopologicalSpace.ext_iff.mpr fun U ↦ ?_
  have hscott :
      IsOpen[Topology.scott (WithUpperSet P) univ] U ↔
        IsUpperSet U ∧ DirSupInacc U := by
    change IsOpen (WithScott.ofScott ⁻¹' (WithUpperSet.toUpperSet ⁻¹' U)) ↔ _
    rw [Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), dirSupInaccOn_univ]
    rfl
  rw [isOpen_scottDerivative_iff, hscott, Topology.IsUpperSet.isOpen_iff_isUpperSet]
  refine and_congr_right fun _ ↦ ⟨fun h D hDne hDdir x hx hxU ↦ ?_, fun h E x hE hx hxU ↦ ?_⟩
  · have hDirr : IsIrreducible D := isIrreducible_withUpperSet_iff_directed.mpr ⟨hDne, hDdir⟩
    obtain ⟨d, hdD, hdU⟩ := h hDirr (specLUB_withUpperSet_iff.mpr hx) hxU
    exact ⟨d, hdD, hdU⟩
  · obtain ⟨hEne, hEdir⟩ := isIrreducible_withUpperSet_iff_directed.mp hE
    obtain ⟨e, heE, heU⟩ := h hEne hEdir (specLUB_withUpperSet_iff.mp hx) hxU
    exact ⟨e, heE, heU⟩

end ScottDerivative

/-! ### 3. Sup-Sober Spaces and Fixed-Point Characterization -/

section SupSober

/-- A $T_0$ space `X` is *sup-sober* if every irreducible closed subset `F` admitting a
specialization least upper bound is the closure of a unique singleton (`∃! x, IsGenericPoint x F`).
-/
class IsSupSober (X : Type*) [TopologicalSpace X] [T0Space X] : Prop where
  /-- Every irreducible closed set with a specialization supremum has a unique generic point. -/
  existsUnique_isGenericPoint :
    ∀ ⦃F : Set X⦄, IsIrreducible F → IsClosed F → (∃ x : X, SpecLUB F x) →
      ∃! x : X, IsGenericPoint x F

/-- Unfolding characterization of `IsSupSober`. -/
@[simp, grind =]
theorem isSupSober_iff {X : Type*} [TopologicalSpace X] [T0Space X] :
    IsSupSober X ↔
      ∀ ⦃F : Set X⦄, IsIrreducible F → IsClosed F → (∃ x : X, SpecLUB F x) →
        ∃! x : X, IsGenericPoint x F :=
  ⟨fun h ↦ h.existsUnique_isGenericPoint, fun h ↦ ⟨h⟩⟩

/-- Pointwise characterization of `IsSupSober`: `X` is sup-sober if and only if for every
irreducible closed set `F` and every specialization supremum `x` of `F`, `x` is a generic point of
`F` (`F = closure {x}`). -/
theorem isSupSober_iff_isGenericPoint_of_specLUB {X : Type*} [TopologicalSpace X] [T0Space X] :
    IsSupSober X ↔
      ∀ ⦃F : Set X⦄ ⦃x : X⦄, IsIrreducible F → IsClosed F → SpecLUB F x → IsGenericPoint x F := by
  rw [isSupSober_iff]
  constructor
  · intro h F x hFirr hFcl hx
    obtain ⟨y, hy, _⟩ := h hFirr hFcl ⟨x, hx⟩
    exact (isGenericPoint_specLUB hy).unique hx ▸ hy
  · intro h F hFirr hFcl ⟨x, hx⟩
    exact ⟨x, h hFirr hFcl hx, fun y hy ↦ hy.eq (h hFirr hFcl hx)⟩

/-- A $T_0$ space is sup-sober if and only if it is equal to its Scott derivative. -/
theorem isSupSober_iff_eq_scottDerivative {X : Type*} [t : TopologicalSpace X] [T0Space X] :
    IsSupSober X ↔ t = scottDerivative X := by
  rw [isSupSober_iff_isGenericPoint_of_specLUB]
  constructor
  · intro h
    refine le_antisymm (le_scottDerivative X) fun U hU ↦ ?_
    rw [isOpen_scottDerivative_iff]
    refine ⟨hU, fun E x hE hx hxU ↦ ?_⟩
    have hxcl : SpecLUB (closure E) x := specLUB_closure_iff.mpr hx
    have hgen : IsGenericPoint x (closure E) := h hE.closure isClosed_closure hxcl
    have hmeet_cl : (closure E ∩ U).Nonempty := (hgen.mem_open_set_iff hU).mp hxU
    exact closure_inter_open_nonempty_iff hU |>.mp hmeet_cl
  · intro heq F x hFirr hFcl hx
    have hFcl_sd : IsClosed[scottDerivative X] F := heq ▸ hFcl
    have hxF : x ∈ F :=
      (isClosed_scottDerivative_iff.mp hFcl_sd).2 hFirr hx Subset.rfl
    rw [isGenericPoint_def]
    refine Subset.antisymm (hFcl.closure_subset_iff.mpr (singleton_subset_iff.mpr hxF)) ?_
    intro y hyF
    exact ((specLUB_iff.mp hx).1 y hyF).mem_closure

/-- Every sober space (`[QuasiSober X] [T0Space X]`) is sup-sober. -/
theorem IsSupSober.of_quasiSober {X : Type*} [TopologicalSpace X] [QuasiSober X] [T0Space X] :
    IsSupSober X where
  existsUnique_isGenericPoint _ hFirr hFcl _ :=
    let ⟨x, hx⟩ := QuasiSober.sober hFirr hFcl
    ⟨x, hx, fun _ hy ↦ hy.eq hx⟩

/-- Every $T_1$ space is sup-sober. -/
theorem IsSupSober.of_t1Space {X : Type*} [TopologicalSpace X] [T1Space X] : IsSupSober X := by
  rw [isSupSober_iff_isGenericPoint_of_specLUB]
  intro F x hFirr _ hx
  rw [isGenericPoint_def, closure_singleton]
  obtain ⟨e₀, he₀⟩ := hFirr.nonempty
  have hxe₀ : x = e₀ := ((specLUB_iff.mp hx).1 e₀ he₀).eq
  refine Subset.antisymm (singleton_subset_iff.mpr (hxe₀ ▸ he₀)) fun y hyF ↦ ?_
  exact mem_singleton_iff.mpr ((specLUB_iff.mp hx).1 y hyF).eq.symm

/-- Every partial order equipped with its upper topology (`Topology.WithUpper P`) is sup-sober. -/
theorem isSupSober_withUpper (P : Type*) [PartialOrder P] : IsSupSober (WithUpper P) := by
  rw [isSupSober_iff_eq_scottDerivative]
  refine le_antisymm (le_scottDerivative (WithUpper P)) ?_
  change scottDerivative (WithUpper P) ≤ Topology.upper (WithUpper P)
  refine le_generateFrom fun U hU ↦ ?_
  rcases hU with ⟨a, rfl⟩
  rw [isOpen_scottDerivative_iff]
  refine ⟨isClosed_Iic.isOpen_compl, fun E x _ hx hxU ↦ ?_⟩
  have hxlub : IsLUB E x := specLUB_withUpper_iff.mp hx
  by_contra hdisj
  have hsub : E ⊆ Iic a := fun e heE ↦ by
    by_contra hea
    exact hdisj ⟨e, heE, hea⟩
  exact hxU (hxlub.2 hsub)

/-- `Topology.WithUpper P` is sup-sober for any partial order `P`. -/
scoped instance instIsSupSoberWithUpper {P : Type*} [PartialOrder P] : IsSupSober (WithUpper P) :=
  isSupSober_withUpper P

/-- The Scott topology on any continuous partial order (`Topology.WithScott P` with
`[Order.IsContinuousPreorder P]`) is sup-sober. -/
theorem isSupSober_withScott_of_isContinuousPreorder (P : Type*) [PartialOrder P]
    [Order.IsContinuousPreorder P] : IsSupSober (WithScott P) := by
  rw [isSupSober_iff_isGenericPoint_of_specLUB]
  intro F x hFirr hFcl hx
  have hxlub : IsLUB F x := specLUB_withScott_iff.mp hx
  obtain ⟨hne_wb, hdir_wb, hlub_wb⟩ := (Order.isContinuousPreorder_iff (P := WithScott P)).mp ‹_›
  have hFlower : IsLowerSet F := Topology.IsScott.isLowerSet_of_isClosed hFcl
  have hFdsc : DirSupClosed F := Topology.IsScott.dirSupClosed_of_isClosed hFcl
  let D : Set (WithScott P) := {z : WithScott P | ∃ y ∈ F, Order.WayBelow z y}
  have hDne : D.Nonempty := by
    obtain ⟨y₀, hy₀F⟩ := hFirr.nonempty
    obtain ⟨z₀, hz₀⟩ := hne_wb y₀
    exact ⟨z₀, y₀, hy₀F, hz₀⟩
  have hDsub : D ⊆ F := by
    rintro z ⟨y, hyF, hzy⟩
    exact hFlower hzy.le_of_preorder hyF
  have hDdir : DirectedOn (· ≤ ·) D := by
    rintro z₁ ⟨y₁, hy₁F, hz₁⟩ z₂ ⟨y₂, hy₂F, hz₂⟩
    obtain ⟨y, hyF, hyz₁, hyz₂⟩ :=
      hFirr.isPreirreducible (Order.wayBelowIoi z₁) (Order.wayBelowIoi z₂)
        (Topology.IsScott.isOpen_wayBelowIoi z₁) (Topology.IsScott.isOpen_wayBelowIoi z₂)
        ⟨y₁, hy₁F, hz₁⟩ ⟨y₂, hy₂F, hz₂⟩
    obtain ⟨w, hwy, hz₁w, hz₂w⟩ := hdir_wb y z₁ hyz₁ z₂ hyz₂
    exact ⟨w, ⟨y, hyF, hwy⟩, hz₁w, hz₂w⟩
  have hDlub : IsLUB D x := by
    refine ⟨fun z hz ↦ hxlub.1 (hDsub hz), fun u hu ↦ hxlub.2 fun y hyF ↦ ?_⟩
    exact (hlub_wb y).2 fun z hzy ↦ hu ⟨y, hyF, hzy⟩
  have hxF : x ∈ F := hFdsc hDsub hDne hDdir hDlub
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton]
  exact Subset.antisymm (fun y hyx ↦ hFlower hyx hxF) (fun y hyF ↦ hxlub.1 hyF)

/-- `Topology.WithScott P` is sup-sober for any continuous partial order `P`. -/
scoped instance instIsSupSoberWithScott {P : Type*} [PartialOrder P]
    [Order.IsContinuousPreorder P] :
    IsSupSober (WithScott P) :=
  isSupSober_withScott_of_isContinuousPreorder P

end SupSober

/-! ### 4. Lower Vietoris Topology on Irreducible Sets and Sobrification -/

section LowerVietoris

/-- Bundled type of irreducible subsets of a topological space `X`. -/
structure IrreducibleSet (X : Type*) [TopologicalSpace X] where
  /-- The underlying subset of `X`. -/
  carrier : Set X
  /-- Proof that `carrier` is irreducible. -/
  isIrreducible' : IsIrreducible carrier

/-- `SetLike` instance viewing each `IrreducibleSet X` as a subset of `X`. -/
scoped instance instSetLikeIrreducibleSet {X : Type*} [TopologicalSpace X] :
    SetLike (IrreducibleSet X) X where
  coe := IrreducibleSet.carrier
  coe_injective E₁ E₂ h := by cases E₁; cases E₂; congr

/-- Inclusion partial order on `IrreducibleSet X`. -/
scoped instance instPartialOrderIrreducibleSet {X : Type*} [TopologicalSpace X] :
    PartialOrder (IrreducibleSet X) :=
  PartialOrder.ofSetLike (IrreducibleSet X)

namespace IrreducibleSet

variable {X : Type*} [TopologicalSpace X]

/-- Every `E : IrreducibleSet X` is irreducible as a subset of `X`. -/
theorem isIrreducible (E : IrreducibleSet X) : IsIrreducible (E : Set X) :=
  E.isIrreducible'

/-- Every `E : IrreducibleSet X` is nonempty. -/
theorem nonempty (E : IrreducibleSet X) : (E : Set X).Nonempty :=
  E.isIrreducible.nonempty

@[simp]
theorem carrier_eq_coe (E : IrreducibleSet X) : E.carrier = (E : Set X) :=
  rfl

@[ext]
protected theorem ext {E₁ E₂ : IrreducibleSet X} (h : (E₁ : Set X) = E₂) : E₁ = E₂ :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set X) (hs : IsIrreducible s) : (mk s hs : Set X) = s :=
  rfl

@[simp]
theorem mem_mk {s : Set X} {hs : IsIrreducible s} {x : X} : x ∈ mk s hs ↔ x ∈ s :=
  Iff.rfl

/-- Singleton irreducible subset `{x}` as an element of `IrreducibleSet X`. -/
@[expose]
def singleton (x : X) : IrreducibleSet X :=
  ⟨{x}, isIrreducible_singleton⟩

/-- Unfolding equation for `IrreducibleSet.singleton`. -/
theorem singleton_def (x : X) : singleton x = ⟨{x}, isIrreducible_singleton⟩ :=
  rfl

@[simp]
theorem coe_singleton (x : X) : (singleton x : Set X) = {x} :=
  rfl

@[simp, grind =]
theorem mem_singleton_iff {x y : X} : y ∈ singleton x ↔ y = x :=
  Set.mem_singleton_iff

end IrreducibleSet

variable {X : Type*} [TopologicalSpace X]

/-- The lower Vietoris basic open operator $\diamond U = \{E \in \mathcal{I} \mid E \cap U \neq
\varnothing\}$ on `IrreducibleSet X`. -/
@[expose]
def lowerVietorisDiamond (U : Set X) : Set (IrreducibleSet X) :=
  {E : IrreducibleSet X | ((E : Set X) ∩ U).Nonempty}

/-- Unfolding equation for `lowerVietorisDiamond`. -/
theorem lowerVietorisDiamond_def (U : Set X) :
    lowerVietorisDiamond U = {E : IrreducibleSet X | ((E : Set X) ∩ U).Nonempty} :=
  rfl

@[simp, grind =]
theorem mem_lowerVietorisDiamond_iff {U : Set X} {E : IrreducibleSet X} :
    E ∈ lowerVietorisDiamond U ↔ ((E : Set X) ∩ U).Nonempty :=
  Iff.rfl

@[simp]
theorem lowerVietorisDiamond_univ :
    lowerVietorisDiamond (univ : Set X) = univ := by
  ext E
  simp [E.nonempty]

@[simp]
theorem lowerVietorisDiamond_empty :
    lowerVietorisDiamond (∅ : Set X) = ∅ := by
  ext E
  simp

/-- On irreducible sets, $\diamond(U \cap V) = \diamond U \cap \diamond V$ for open sets `U, V`. -/
theorem lowerVietorisDiamond_inter {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) :
    lowerVietorisDiamond (U ∩ V) = lowerVietorisDiamond U ∩ lowerVietorisDiamond V := by
  ext E
  simp only [mem_lowerVietorisDiamond_iff, mem_inter_iff]
  exact ⟨fun h ↦ ⟨h.mono (inter_subset_inter_right _ inter_subset_left),
    h.mono (inter_subset_inter_right _ inter_subset_right)⟩,
    fun ⟨hEU, hEV⟩ ↦ E.isIrreducible.isPreirreducible U V hU hV hEU hEV⟩

/-- $\diamond(\bigcup_0 \mathcal{U}) = \bigcup_{U \in \mathcal{U}} \diamond U$ for any family of
subsets $\mathcal{U}$. -/
theorem lowerVietorisDiamond_sUnion (𝒰 : Set (Set X)) :
    lowerVietorisDiamond (⋃₀ 𝒰) = ⋃ U ∈ 𝒰, lowerVietorisDiamond U := by
  ext E
  simp only [mem_lowerVietorisDiamond_iff, mem_iUnion, exists_prop]
  exact ⟨fun ⟨x, hxE, U, hU𝒰, hxU⟩ ↦ ⟨U, hU𝒰, x, hxE, hxU⟩,
    fun ⟨U, hU𝒰, x, hxE, hxU⟩ ↦ ⟨x, hxE, U, hU𝒰, hxU⟩⟩

/-- $\diamond(\bigcup i, U_i) = \bigcup i, \diamond(U_i)$ for any indexed family of subsets. -/
theorem lowerVietorisDiamond_iUnion {ι : Sort*} (U : ι → Set X) :
    lowerVietorisDiamond (⋃ i, U i) = ⋃ i, lowerVietorisDiamond (U i) := by
  ext E
  simp only [mem_lowerVietorisDiamond_iff, inter_iUnion, nonempty_iUnion, mem_iUnion]

/-- The *lower Vietoris topology* $\nu_{\mathcal{I}}$ on `IrreducibleSet X`, generated by sets of
the form `lowerVietorisDiamond U` for open `U : Set X`. -/
scoped instance instTopologicalSpaceIrreducibleSet : TopologicalSpace (IrreducibleSet X) :=
  TopologicalSpace.generateFrom {S | ∃ U : Set X, IsOpen U ∧ S = lowerVietorisDiamond U}

/-- Every `lowerVietorisDiamond U` for open `U : Set X` is open in the lower Vietoris topology. -/
theorem isOpen_lowerVietorisDiamond {U : Set X} (hU : IsOpen U) :
    IsOpen (lowerVietorisDiamond U) :=
  TopologicalSpace.GenerateOpen.basic _ ⟨U, hU, rfl⟩

/-- Exact characterization of open sets in the lower Vietoris topology $\nu_{\mathcal{I}}$ on
`IrreducibleSet X`: every open set is `lowerVietorisDiamond U` for some open `U : Set X`. -/
theorem isOpen_lowerVietoris_iff {S : Set (IrreducibleSet X)} :
    IsOpen S ↔ ∃ U : Set X, IsOpen U ∧ S = lowerVietorisDiamond U := by
  constructor
  · intro hS
    induction hS with
    | basic _ h => exact h
    | univ => exact ⟨univ, isOpen_univ, lowerVietorisDiamond_univ.symm⟩
    | inter S₁ S₂ _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨U₁, hU₁, rfl⟩
      rcases ih₂ with ⟨U₂, hU₂, rfl⟩
      exact ⟨U₁ ∩ U₂, hU₁.inter hU₂, (lowerVietorisDiamond_inter hU₁ hU₂).symm⟩
    | sUnion 𝒮 _ ih =>
      choose U hUopen hUeq using ih
      refine ⟨⋃ S : 𝒮, U S.1 S.2, isOpen_iUnion fun S : 𝒮 ↦ hUopen S.1 S.2, ?_⟩
      rw [lowerVietorisDiamond_iUnion, sUnion_eq_biUnion]
      ext E
      simp only [mem_iUnion, Subtype.exists]
      exact ⟨fun ⟨S, hS, hE⟩ ↦ ⟨S, hS, hUeq S hS ▸ hE⟩,
        fun ⟨S, hS, hE⟩ ↦ ⟨S, hS, hUeq S hS ▸ hE⟩⟩
  · rintro ⟨U, hU, rfl⟩
    exact isOpen_lowerVietorisDiamond hU

/-- Canonical inclusion of `TopologicalSpace.IrreducibleCloseds X` into `IrreducibleSet X`
forgetting closedness. -/
@[expose]
def toIrreducibleSet (F : IrreducibleCloseds X) : IrreducibleSet X :=
  ⟨F, F.isIrreducible⟩

/-- Unfolding equation for `toIrreducibleSet`. -/
theorem toIrreducibleSet_def (F : IrreducibleCloseds X) :
    toIrreducibleSet F = ⟨F, F.isIrreducible⟩ :=
  rfl

@[simp]
theorem coe_toIrreducibleSet (F : IrreducibleCloseds X) :
    (toIrreducibleSet F : Set X) = (F : Set X) :=
  rfl

/-- `toIrreducibleSet` is injective. -/
theorem toIrreducibleSet_injective :
    Function.Injective (toIrreducibleSet (X := X)) :=
  fun _ _ h ↦ SetLike.ext' (congrArg (fun E : IrreducibleSet X ↦ (E : Set X)) h)

end LowerVietoris

section Sobrification

/-- The *sobrification topology* $(X^S, \nu_{\mathcal{I}})$ on
`TopologicalSpace.IrreducibleCloseds X`, induced from the lower Vietoris topology on
`IrreducibleSet X` along `toIrreducibleSet`. -/
@[expose, instance_reducible]
def sobrificationTopology (X : Type*) [TopologicalSpace X] :
    TopologicalSpace (IrreducibleCloseds X) :=
  TopologicalSpace.induced toIrreducibleSet instTopologicalSpaceIrreducibleSet

/-- Exact characterization of open sets in `sobrificationTopology X`: the opens of the
sobrification are precisely `{F : IrreducibleCloseds X | ((F : Set X) ∩ U).Nonempty}` for open
`U : Set X`. -/
theorem isOpen_sobrificationTopology_iff {X : Type*} [TopologicalSpace X]
    {S : Set (IrreducibleCloseds X)} :
    IsOpen[sobrificationTopology X] S ↔
      ∃ U : Set X, IsOpen U ∧ S = {F : IrreducibleCloseds X | ((F : Set X) ∩ U).Nonempty} := by
  rw [isOpen_induced_iff]
  constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨U, hU, rfl⟩ := isOpen_lowerVietoris_iff.mp hT
    exact ⟨U, hU, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    exact ⟨lowerVietorisDiamond U, isOpen_lowerVietorisDiamond hU, rfl⟩

end Sobrification

/-! ### 5. $C$-Spaces and Erné's Directed-Subset Approximation of Irreducible Sets -/

section CSpace

/-- A $T_0$ space `X` is a *$C$-space* if for every open set `U` and every `x ∈ U`, there exists
`y ∈ U` such that `x` lies in the topological interior of the specialization principal upper set
`↑_τ y = {z : X | z ⤳ y}`. -/
class IsCSpace (X : Type*) [TopologicalSpace X] [T0Space X] : Prop where
  /-- Every open neighborhood of `x` contains `y` with `x ∈ interior {z | z ⤳ y}`. -/
  exists_mem_interior_specIci :
    ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U → ∃ y ∈ U, x ∈ interior {z : X | z ⤳ y}

/-- Unfolding characterization of `IsCSpace`. -/
@[simp, grind =]
theorem isCSpace_iff {X : Type*} [TopologicalSpace X] [T0Space X] :
    IsCSpace X ↔
      ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U → ∃ y ∈ U, x ∈ interior {z : X | z ⤳ y} :=
  ⟨fun h ↦ h.exists_mem_interior_specIci, fun h ↦ ⟨h⟩⟩

/-- **Erné's Lemma for $C$-Spaces**: in a $C$-space `X`, for every irreducible subset `E`, there
exists a nonempty specialization-directed subset `D` of the specialization lower closure
`↓_τ E = {z : X | ∃ e ∈ E, e ⤳ z}` having the exact same specialization upper bounds as `E`. -/
theorem exists_directed_subset_specLowerClosure_upperBounds_eq {X : Type*} [TopologicalSpace X]
    [T0Space X] [IsCSpace X] {E : Set X} (hE : IsIrreducible E) :
    ∃ D : Set X,
      D.Nonempty ∧
        DirectedOn (fun a b ↦ b ⤳ a) D ∧
        D ⊆ {z : X | ∃ e ∈ E, e ⤳ z} ∧
        (∀ u : X, (∀ d ∈ D, u ⤳ d) ↔ (∀ e ∈ E, u ⤳ e)) := by
  let D : Set X := {y : X | (E ∩ interior {z : X | z ⤳ y}).Nonempty}
  have hDne : D.Nonempty := by
    obtain ⟨e₀, he₀⟩ := hE.nonempty
    obtain ⟨y₀, -, hy₀⟩ := IsCSpace.exists_mem_interior_specIci isOpen_univ (mem_univ e₀)
    exact ⟨y₀, e₀, he₀, hy₀⟩
  have hDsub : D ⊆ {z : X | ∃ e ∈ E, e ⤳ z} := by
    rintro y ⟨e, heE, heInt⟩
    exact ⟨e, heE, interior_subset heInt⟩
  have hDdir : DirectedOn (fun a b ↦ b ⤳ a) D := by
    intro y₁ hy₁ y₂ hy₂
    obtain ⟨e, heE, he₁, he₂⟩ :=
      hE.isPreirreducible (interior {z : X | z ⤳ y₁}) (interior {z : X | z ⤳ y₂})
        isOpen_interior isOpen_interior hy₁ hy₂
    have hopen : IsOpen (interior {z : X | z ⤳ y₁} ∩ interior {z : X | z ⤳ y₂}) :=
      isOpen_interior.inter isOpen_interior
    obtain ⟨w, ⟨hw₁, hw₂⟩, hew⟩ := IsCSpace.exists_mem_interior_specIci hopen ⟨he₁, he₂⟩
    exact ⟨w, ⟨e, heE, hew⟩, interior_subset hw₁, interior_subset hw₂⟩
  have hDub : ∀ u : X, (∀ d ∈ D, u ⤳ d) ↔ (∀ e ∈ E, u ⤳ e) := fun u ↦ by
    constructor
    · intro hu e heE
      rw [specializes_iff_forall_open]
      intro U hU heU
      obtain ⟨d, hdU, hed⟩ := IsCSpace.exists_mem_interior_specIci hU heU
      have hdD : d ∈ D := ⟨e, heE, hed⟩
      exact (hu d hdD).mem_open hU hdU
    · intro hu d hdD
      obtain ⟨e, heE, ed⟩ := hDsub hdD
      exact (hu e heE).trans ed
  exact ⟨D, hDne, hDdir, hDsub, hDub⟩

/-- In a $C$-space `X`, every irreducible subset `E` admits a nonempty specialization-directed
subset `D` of its specialization lower closure `↓_τ E` having the exact same specialization least
upper bounds as `E`. -/
theorem exists_directed_subset_specLowerClosure_specLUB_iff {X : Type*} [TopologicalSpace X]
    [T0Space X] [IsCSpace X] {E : Set X} (hE : IsIrreducible E) :
    ∃ D : Set X,
      D.Nonempty ∧
        DirectedOn (fun a b ↦ b ⤳ a) D ∧
        D ⊆ {z : X | ∃ e ∈ E, e ⤳ z} ∧
        (∀ u : X, SpecLUB D u ↔ SpecLUB E u) := by
  obtain ⟨D, hDne, hDdir, hDsub, hDub⟩ :=
    exists_directed_subset_specLowerClosure_upperBounds_eq hE
  refine ⟨D, hDne, hDdir, hDsub, fun u ↦ ?_⟩
  simp only [specLUB_iff, hDub]

/-- The Scott space `Topology.WithScott P` of any continuous partial order `P` is a $C$-space. -/
theorem isCSpace_withScott_of_isContinuousPreorder (P : Type*) [PartialOrder P]
    [Order.IsContinuousPreorder P] : IsCSpace (WithScott P) where
  exists_mem_interior_specIci x U hU hxU := by
    obtain ⟨y, hyU, hyx⟩ := (Topology.IsScott.isOpen_iff_wayBelow.mp hU).2 x hxU
    refine ⟨y, hyU, mem_interior.mpr ⟨Order.wayBelowIoi y, ?_,
      Topology.IsScott.isOpen_wayBelowIoi y, hyx⟩⟩
    intro z hzy
    exact specializes_withScott_iff_le.mpr (Order.wayBelowIoi_subset_Ici y hzy)

/-- `Topology.WithScott P` is a $C$-space for any continuous partial order `P`. -/
scoped instance instIsCSpaceWithScott {P : Type*} [PartialOrder P] [Order.IsContinuousPreorder P] :
    IsCSpace (WithScott P) :=
  isCSpace_withScott_of_isContinuousPreorder P

/-- Every partial order equipped with its Alexandroff upper-set topology (`Topology.WithUpperSet P`)
is a $C$-space. -/
theorem isCSpace_withUpperSet (P : Type*) [PartialOrder P] : IsCSpace (WithUpperSet P) where
  exists_mem_interior_specIci x _ _ hxU := by
    have hset : {z : WithUpperSet P | z ⤳ x} = Ici x := by
      ext z
      exact Topology.IsUpperSet.specializes_iff_le
    refine ⟨x, hxU, ?_⟩
    rw [hset, (Topology.IsUpperSet.isOpen_iff_isUpperSet.mpr (IsUpperSet.Ici x)).interior_eq]
    exact le_rfl

/-- `Topology.WithUpperSet P` is a $C$-space for any partial order `P`. -/
scoped instance instIsCSpaceWithUpperSet {P : Type*} [PartialOrder P] : IsCSpace (WithUpperSet P) :=
  isCSpace_withUpperSet P

end CSpace

end Papers.arxiv_1710_03115
