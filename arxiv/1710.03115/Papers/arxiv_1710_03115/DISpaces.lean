module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadrian Andradi and Weng Kin Ho, "A Topological Scott Convergence Theorem", arXiv:1710.03115 (v4)
(LMCS Vol. 15, Issue 1, 2019, DOI: 10.23638/LMCS-15(1:29)2019),
https://arxiv.org/abs/1710.03115. Original paper copyright (c) 2017-2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_1710_03115.SupSober

/-!
# $\mathcal{DI}$ Spaces and Johnstone's Space $\Sigma \mathbb{J}$

This module formalizes $\mathcal{DI}$ spaces (`IsDISpace`), their general constructors for
$C$-spaces, Alexandroff upper-set spaces, Scott spaces of continuous posets, and $T_1$ spaces,
and a complete formalization of Johnstone's non-sober dcpo $\mathbb{J}$ (`Johnstone`) and its
Scott space $\Sigma \mathbb{J}$ (`Topology.WithScott Johnstone`).

## Main declarations

- `Papers.arxiv_1710_03115.IsDISpace`, `Papers.arxiv_1710_03115.isDISpace_iff`:
  $\mathcal{DI}$ $T_0$ spaces, where every irreducible subset admitting a specialization least
  upper bound is approximated by a nonempty specialization-directed subset of its specialization
  lower closure with the same specialization supremum.
- `Papers.arxiv_1710_03115.IsDISpace.of_isCSpace`,
  `Papers.arxiv_1710_03115.isDISpace_withUpperSet`,
  `Papers.arxiv_1710_03115.instIsDISpaceWithUpperSet`,
  `Papers.arxiv_1710_03115.isDISpace_withScott_of_isContinuousPreorder`,
  `Papers.arxiv_1710_03115.instIsDISpaceWithScott`,
  `Papers.arxiv_1710_03115.eq_singleton_of_nonempty_of_specLUB_t1Space`,
  `Papers.arxiv_1710_03115.IsDISpace.of_t1Space`: $\mathcal{DI}$ constructors and instances for
  $C$-spaces, Alexandroff spaces `Topology.WithUpperSet P`, continuous Scott spaces
  `Topology.WithScott P`, and $T_1$ spaces.
- `Papers.arxiv_1710_03115.Johnstone`, `Papers.arxiv_1710_03115.instPartialOrderJohnstone`,
  `Papers.arxiv_1710_03115.instNontrivialJohnstone`,
  `Papers.arxiv_1710_03115.instIsDirectedCompleteJohnstone`: Johnstone's poset
  $\mathbb{J} = \mathbb{N} \times (\mathbb{N} \cup \{\infty\})$ as a nontrivial dcpo.
- `Papers.arxiv_1710_03115.mem_of_isLUB_johnstone_coe`,
  `Papers.arxiv_1710_03115.mem_or_directed_column_of_isLUB_johnstone_top`,
  `Papers.arxiv_1710_03115.isDISpace_withScott_johnstone`,
  `Papers.arxiv_1710_03115.instIsDISpaceWithScottJohnstone`,
  `Papers.arxiv_1710_03115.isSupSober_withScott_johnstone`,
  `Papers.arxiv_1710_03115.instIsSupSoberWithScottJohnstone`: supremum classification on
  `Johnstone` showing that `Topology.WithScott Johnstone` is both a $\mathcal{DI}$ space and
  sup-sober.
- `Papers.arxiv_1710_03115.interior_Ici_withScott_johnstone_eq_empty`,
  `Papers.arxiv_1710_03115.not_isCSpace_withScott_johnstone`: every principal filter in
  `Topology.WithScott Johnstone` has empty Scott interior, so $\Sigma \mathbb{J}$ is not a
  $C$-space.
- `Papers.arxiv_1710_03115.not_wayBelow_johnstone_coe`,
  `Papers.arxiv_1710_03115.wayBelow_johnstone_top`,
  `Papers.arxiv_1710_03115.wayBelow_johnstone_iff`,
  `Papers.arxiv_1710_03115.setOf_exists_wayBelow_johnstone`,
  `Papers.arxiv_1710_03115.not_isOpen_scott_topLocus_johnstone`,
  `Papers.arxiv_1710_03115.not_isContinuousPreorder_johnstone`: exact determination of the
  way-below relation on `Johnstone`, showing $\twoheaduparrow \mathbb{J} = \{(m, \infty)\}$ is
  not Scott-open and `Johnstone` is not continuous.
- `Papers.arxiv_1710_03115.isIrreducible_univ_withScott_johnstone`,
  `Papers.arxiv_1710_03115.not_quasiSober_withScott_johnstone`: Johnstone's theorem that
  `Topology.WithScott Johnstone` is not sober (not quasi-sober).

## Source correspondence

- `arXiv:1710.03115v4` (`submission.tex`):
  - Section 4 (Definition 4.8, lines 509–511): `IsDISpace`, `isDISpace_iff`.
  - Section 4 (Examples 4.9, lines 513–524):
    - Item (1): `isDISpace_withUpperSet`, `instIsDISpaceWithUpperSet`.
    - Item (2): `IsDISpace.of_isCSpace`, `isDISpace_withScott_of_isContinuousPreorder`,
      `instIsDISpaceWithScott`.
    - Item (3): `eq_singleton_of_nonempty_of_specLUB_t1Space`, `IsDISpace.of_t1Space`.
    - Item (4): `Johnstone`, `instPartialOrderJohnstone`, `instIsDirectedCompleteJohnstone`,
      `mem_of_isLUB_johnstone_coe`, `mem_or_directed_column_of_isLUB_johnstone_top`,
      `isDISpace_withScott_johnstone`, `instIsDISpaceWithScottJohnstone`,
      `interior_Ici_withScott_johnstone_eq_empty`, `not_isCSpace_withScott_johnstone`.
  - Section 4 (Example on line 427) and Appendix (Table 1, line 719):
    `isSupSober_withScott_johnstone`, `instIsSupSoberWithScottJohnstone`,
    `wayBelow_johnstone_iff`, `setOf_exists_wayBelow_johnstone`,
    `not_isOpen_scott_topLocus_johnstone`, `not_isContinuousPreorder_johnstone`,
    `isIrreducible_univ_withScott_johnstone`, `not_quasiSober_withScott_johnstone`.
-/

public section

open Set TopologicalSpace Topology
open scoped Topology

universe u

namespace Papers.arxiv_1710_03115

/-! ### 1. $\mathcal{DI}$ Spaces and General Constructors -/

section DISpace

/-- A $T_0$ space `X` is a *$\mathcal{DI}$ space* if for every irreducible subset `E` admitting
a specialization least upper bound `s`, there exists a nonempty specialization-directed subset
`D` of the specialization lower closure `{z : X | ∃ e ∈ E, e ⤳ z}` with `SpecLUB D s`. -/
class IsDISpace (X : Type u) [TopologicalSpace X] [T0Space X] : Prop where
  /-- Every irreducible set with a specialization supremum is approximated by a nonempty
  specialization-directed subset of its specialization lower closure with the same supremum. -/
  exists_directed_subset_specLowerClosure :
    ∀ ⦃E : Set X⦄ ⦃s : X⦄, IsIrreducible E → SpecLUB E s →
      ∃ D : Set X, D.Nonempty ∧ DirectedOn (fun a b ↦ b ⤳ a) D ∧
        D ⊆ {z : X | ∃ e ∈ E, e ⤳ z} ∧ SpecLUB D s

/-- Unfolding characterization of `IsDISpace`. -/
@[simp, grind =]
theorem isDISpace_iff {X : Type u} [TopologicalSpace X] [T0Space X] :
    IsDISpace X ↔
      ∀ ⦃E : Set X⦄ ⦃s : X⦄, IsIrreducible E → SpecLUB E s →
        ∃ D : Set X, D.Nonempty ∧ DirectedOn (fun a b ↦ b ⤳ a) D ∧
          D ⊆ {z : X | ∃ e ∈ E, e ⤳ z} ∧ SpecLUB D s :=
  ⟨fun h ↦ h.exists_directed_subset_specLowerClosure, fun h ↦ ⟨h⟩⟩

/-- Every $C$-space (`[IsCSpace X]`) is a $\mathcal{DI}$ space. -/
theorem IsDISpace.of_isCSpace {X : Type u} [TopologicalSpace X] [T0Space X] [IsCSpace X] :
    IsDISpace X where
  exists_directed_subset_specLowerClosure _ _ hE hs := by
    obtain ⟨D, hDne, hDdir, hDsub, hDlub⟩ :=
      exists_directed_subset_specLowerClosure_specLUB_iff hE
    exact ⟨D, hDne, hDdir, hDsub, (hDlub _).mpr hs⟩

/-- Every poset equipped with the Alexandroff upper-set topology (`Topology.WithUpperSet P`) is a
$\mathcal{DI}$ space. -/
theorem isDISpace_withUpperSet (P : Type u) [PartialOrder P] : IsDISpace (WithUpperSet P) :=
  IsDISpace.of_isCSpace

/-- `Topology.WithUpperSet P` is a $\mathcal{DI}$ space for any partial order `P`. -/
scoped instance instIsDISpaceWithUpperSet {P : Type u} [PartialOrder P] :
    IsDISpace (WithUpperSet P) :=
  isDISpace_withUpperSet P

/-- Every Scott space `Topology.WithScott P` of a continuous partial order `P` is a $\mathcal{DI}$
space. -/
theorem isDISpace_withScott_of_isContinuousPreorder (P : Type u) [PartialOrder P]
    [Order.IsContinuousPreorder P] : IsDISpace (WithScott P) :=
  IsDISpace.of_isCSpace

/-- `Topology.WithScott P` is a $\mathcal{DI}$ space for any continuous partial order `P`. -/
scoped instance instIsDISpaceWithScott {P : Type u} [PartialOrder P]
    [Order.IsContinuousPreorder P] :
    IsDISpace (WithScott P) :=
  isDISpace_withScott_of_isContinuousPreorder P

/-- In a $T_1$ space, any nonempty subset admitting a specialization least upper bound `s` is the
singleton `{s}`. -/
theorem eq_singleton_of_nonempty_of_specLUB_t1Space {X : Type u} [TopologicalSpace X] [T1Space X]
    {E : Set X} {s : X} (hne : E.Nonempty) (hs : SpecLUB E s) : E = {s} := by
  obtain ⟨e₀, he₀⟩ := hne
  have hse₀ : s = e₀ := ((specLUB_iff.mp hs).1 e₀ he₀).eq
  refine Subset.antisymm (fun e he ↦ ?_) (singleton_subset_iff.mpr (hse₀ ▸ he₀))
  exact mem_singleton_iff.mpr ((specLUB_iff.mp hs).1 e he).eq.symm

/-- Every $T_1$ space is a $\mathcal{DI}$ space. -/
theorem IsDISpace.of_t1Space {X : Type u} [TopologicalSpace X] [T1Space X] : IsDISpace X where
  exists_directed_subset_specLowerClosure E s hE hs := by
    have hEeq : E = {s} := eq_singleton_of_nonempty_of_specLUB_t1Space hE.nonempty hs
    refine ⟨{s}, singleton_nonempty s, ?_, ?_, ?_⟩
    · intro a ha b hb
      rw [mem_singleton_iff] at ha hb
      rw [ha, hb]
      exact ⟨s, mem_singleton s, specializes_rfl, specializes_rfl⟩
    · intro z hz
      rw [mem_singleton_iff] at hz
      rw [hz]
      exact ⟨s, hEeq ▸ mem_singleton s, specializes_rfl⟩
    · rwa [← hEeq]

end DISpace

/-! ### 2. Johnstone's Poset $\mathbb{J}$ -/

section JohnstonePoset

/-- **Johnstone's poset** $\mathbb{J} = \mathbb{N} \times (\mathbb{N} \cup \{\infty\})$
(Johnstone 1981), with partial order `(m, a) ≤ (p, b)` iff `(m = p ∧ a ≤ b)` or
`(b = ⊤ ∧ a ≤ (p : WithTop ℕ))`. -/
@[ext]
structure Johnstone : Type where
  /-- Column index in `ℕ`. -/
  fst : ℕ
  /-- Row height in `WithTop ℕ` (`ℕ ∪ {∞}`). -/
  snd : WithTop ℕ
  deriving DecidableEq

namespace Johnstone

/-- The defining partial-order relation on `Johnstone`. -/
@[expose]
def leRel (x y : Johnstone) : Prop :=
  (x.fst = y.fst ∧ x.snd ≤ y.snd) ∨ (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ))

/-- Unfolding equation for `Johnstone.leRel`. -/
theorem leRel_def (x y : Johnstone) :
    leRel x y = ((x.fst = y.fst ∧ x.snd ≤ y.snd) ∨ (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ))) :=
  rfl

end Johnstone

/-- Partial-order instance on `Johnstone`. -/
scoped instance instPartialOrderJohnstone : PartialOrder Johnstone where
  le := Johnstone.leRel
  le_refl x := Or.inl ⟨rfl, le_rfl⟩
  le_trans x y z hxy hyz := by
    rcases hxy with ⟨h1, h2⟩ | ⟨hytop, hxy⟩
    · rcases hyz with ⟨h3, h4⟩ | ⟨hztop, hyz⟩
      · exact Or.inl ⟨h1.trans h3, h2.trans h4⟩
      · exact Or.inr ⟨hztop, h2.trans hyz⟩
    · rcases hyz with ⟨h3, h4⟩ | ⟨_, hyz⟩
      · rw [hytop, top_le_iff] at h4
        exact Or.inr ⟨h4, h3 ▸ hxy⟩
      · rw [hytop, top_le_iff] at hyz
        exact absurd hyz WithTop.coe_ne_top
  le_antisymm x y hxy hyx := by
    rcases hxy with ⟨h1, h2⟩ | ⟨hytop, _⟩
    · rcases hyx with ⟨_, h4⟩ | ⟨hxtop, _⟩
      · exact Johnstone.ext h1 (le_antisymm h2 h4)
      · exact Johnstone.ext h1 (le_antisymm h2 (hxtop ▸ le_top))
    · rcases hyx with ⟨h3, h4⟩ | ⟨_, hyx⟩
      · exact Johnstone.ext h3.symm (le_antisymm (hytop ▸ le_top) h4)
      · rw [hytop, top_le_iff] at hyx
        exact absurd hyx WithTop.coe_ne_top

namespace Johnstone

/-- Unfolding equation for `≤` on `Johnstone`. -/
theorem le_def (x y : Johnstone) :
    (x ≤ y) = ((x.fst = y.fst ∧ x.snd ≤ y.snd) ∨ (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ))) :=
  rfl

/-- Characterization of the partial order `≤` on `Johnstone`. -/
@[grind =]
theorem le_iff {x y : Johnstone} :
    x ≤ y ↔ (x.fst = y.fst ∧ x.snd ≤ y.snd) ∨ (y.snd = ⊤ ∧ x.snd ≤ (y.fst : WithTop ℕ)) :=
  Iff.rfl

end Johnstone

/-- `Johnstone` is nontrivial (`⟨0, 0⟩ ≠ ⟨0, ⊤⟩`). -/
scoped instance instNontrivialJohnstone : Nontrivial Johnstone :=
  ⟨⟨⟨0, (0 : ℕ)⟩, ⟨0, ⊤⟩, fun h ↦ WithTop.coe_ne_top (congrArg Johnstone.snd h)⟩⟩

namespace Johnstone

private lemma le_coe_iff {x : Johnstone} {m n : ℕ} :
    x ≤ ⟨m, (n : ℕ)⟩ ↔ x.fst = m ∧ x.snd ≤ (n : WithTop ℕ) := by
  rw [le_iff]
  simp

private lemma top_le_iff' {m : ℕ} {y : Johnstone} :
    ⟨m, ⊤⟩ ≤ y ↔ y = ⟨m, ⊤⟩ := by
  rw [le_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
    · rw [top_le_iff] at h2
      exact Johnstone.ext h1.symm h2
    · rw [top_le_iff] at h2
      exact absurd h2 WithTop.coe_ne_top
  · rintro rfl
    exact Or.inl ⟨rfl, le_rfl⟩

private lemma coe_le_top_iff {p k m : ℕ} :
    (⟨p, (k : ℕ)⟩ : Johnstone) ≤ ⟨m, ⊤⟩ ↔ p = m ∨ k ≤ m := by
  rw [le_iff]
  simp

private lemma le_of_top_mem_of_directed {D : Set Johnstone} (hdir : DirectedOn (· ≤ ·) D)
    {m : ℕ} (hm : ⟨m, ⊤⟩ ∈ D) : ∀ d ∈ D, d ≤ ⟨m, ⊤⟩ := by
  intro d hd
  obtain ⟨u, _, hmu, hdu⟩ := hdir ⟨m, ⊤⟩ hm d hd
  have hu : u = ⟨m, ⊤⟩ := top_le_iff'.mp hmu
  exact hu ▸ hdu

private lemma isLUB_column_of_unbounded {D : Set Johnstone} {m : ℕ}
    (hcol : ∀ d ∈ D, d.fst = m) (hunb : ∀ N : ℕ, ∃ n ≥ N, (⟨m, (n : ℕ)⟩ : Johnstone) ∈ D) :
    IsLUB D ⟨m, ⊤⟩ := by
  refine ⟨fun d hd ↦ Or.inl ⟨hcol d hd, le_top⟩, fun u hu ↦ ?_⟩
  rcases u with ⟨r, c⟩
  cases c with
  | top =>
    by_cases hrm : m = r
    · exact Or.inl ⟨hrm, le_rfl⟩
    · obtain ⟨n, hnr, hnD⟩ := hunb (r + 1)
      have hle : (⟨m, (n : ℕ)⟩ : Johnstone) ≤ ⟨r, ⊤⟩ := hu hnD
      rcases coe_le_top_iff.mp hle with hmr | hle'
      · exact absurd hmr hrm
      · omega
  | coe k =>
    obtain ⟨n, hnk, hnD⟩ := hunb (k + 1)
    have hle : (⟨m, (n : ℕ)⟩ : Johnstone) ≤ ⟨r, (k : ℕ)⟩ := hu hnD
    have hnk' : n ≤ k := WithTop.coe_le_coe.mp (le_coe_iff.mp hle).2
    omega

/-- The infinite column `{(m, n) | n : ℕ}` in `Johnstone` has least upper bound `(m, ⊤)`. -/
theorem isLUB_column (m : ℕ) :
    IsLUB {z : Johnstone | ∃ n : ℕ, z = ⟨m, (n : ℕ)⟩} ⟨m, ⊤⟩ := by
  refine isLUB_column_of_unbounded ?_ fun N ↦ ⟨N, le_rfl, N, rfl⟩
  rintro _ ⟨_, rfl⟩
  rfl

end Johnstone

/-- Every nonempty upward-directed subset of `Johnstone` admits a least upper bound: `Johnstone`
is a dcpo (`Order.IsDirectedComplete Johnstone`). -/
scoped instance instIsDirectedCompleteJohnstone : Order.IsDirectedComplete Johnstone where
  exists_isLUB D hne hdir := by
    by_cases htop : ∃ m : ℕ, (⟨m, ⊤⟩ : Johnstone) ∈ D
    · obtain ⟨m, hmD⟩ := htop
      exact ⟨⟨m, ⊤⟩, Johnstone.le_of_top_mem_of_directed hdir hmD, fun u hu ↦ hu hmD⟩
    · push Not at htop
      have hfin : ∀ d ∈ D, ∃ n : ℕ, d.snd = (n : ℕ) := by
        intro d hd
        cases h : d.snd with
        | top =>
          have : (⟨d.fst, ⊤⟩ : Johnstone) ∈ D := by
            have hd_eq : d = ⟨d.fst, ⊤⟩ := Johnstone.ext rfl h
            exact hd_eq ▸ hd
          exact absurd this (htop d.fst)
        | coe n => exact ⟨n, rfl⟩
      obtain ⟨d₀, hd₀D⟩ := hne
      have hcol : ∀ d ∈ D, d.fst = d₀.fst := by
        intro d hd
        obtain ⟨u, huD, hd₀u, hdu⟩ := hdir d₀ hd₀D d hd
        obtain ⟨k, hk⟩ := hfin u huD
        have hu_eq : u = ⟨u.fst, (k : ℕ)⟩ := Johnstone.ext rfl hk
        rw [hu_eq, Johnstone.le_coe_iff] at hd₀u hdu
        exact hdu.1.trans hd₀u.1.symm
      by_cases hbdd : ∃ N : ℕ, ∀ n : ℕ, (⟨d₀.fst, (n : ℕ)⟩ : Johnstone) ∈ D → n ≤ N
      · obtain ⟨N, hN⟩ := hbdd
        let S : Set ℕ := {n : ℕ | (⟨d₀.fst, (n : ℕ)⟩ : Johnstone) ∈ D}
        obtain ⟨n₀, hn₀⟩ := hfin d₀ hd₀D
        have hSne : S.Nonempty := ⟨n₀, by
          change (⟨d₀.fst, (n₀ : ℕ)⟩ : Johnstone) ∈ D
          have hd₀_eq : d₀ = ⟨d₀.fst, (n₀ : ℕ)⟩ := Johnstone.ext rfl hn₀
          exact hd₀_eq ▸ hd₀D⟩
        have hSbdd : BddAbove S := ⟨N, fun n hn ↦ hN n hn⟩
        let nmax : ℕ := sSup S
        have hnmax_mem : nmax ∈ S := Nat.sSup_mem hSne hSbdd
        have hnmax_le : ∀ n ∈ S, n ≤ nmax := fun n hn ↦ le_csSup hSbdd hn
        refine ⟨⟨d₀.fst, (nmax : ℕ)⟩, fun d hd ↦ ?_, fun u hu ↦ hu hnmax_mem⟩
        obtain ⟨n, hn⟩ := hfin d hd
        have hd_eq : d = ⟨d₀.fst, (n : ℕ)⟩ := Johnstone.ext (hcol d hd) hn
        have hnS : n ∈ S := by
          change (⟨d₀.fst, (n : ℕ)⟩ : Johnstone) ∈ D
          exact hd_eq ▸ hd
        rw [hd_eq, Johnstone.le_coe_iff]
        exact ⟨rfl, WithTop.coe_le_coe.mpr (hnmax_le n hnS)⟩
      · push Not at hbdd
        have hunb : ∀ N : ℕ, ∃ n ≥ N, (⟨d₀.fst, (n : ℕ)⟩ : Johnstone) ∈ D := by
          intro N
          obtain ⟨n, hnD, hlt⟩ := hbdd N
          exact ⟨n, le_of_lt hlt, hnD⟩
        exact ⟨⟨d₀.fst, ⊤⟩, Johnstone.isLUB_column_of_unbounded hcol hunb⟩

end JohnstonePoset

/-! ### 3. Properties of Johnstone's Space $\Sigma \mathbb{J}$ -/

section JohnstoneSpace

private lemma specializes_withScott_johnstone_iff {a b : WithScott Johnstone} :
    a ⤳ b ↔ b ≤ a := by
  rw [specializes_iff_mem_closure, Topology.IsScott.closure_singleton, mem_Iic]

/-- **Johnstone supremum property (finite case)**: if a subset `E : Set Johnstone` has least upper
bound `⟨m, (n : ℕ)⟩`, then `⟨m, (n : ℕ)⟩ ∈ E`. -/
theorem mem_of_isLUB_johnstone_coe {E : Set Johnstone} {m n : ℕ}
    (hlub : IsLUB E ⟨m, (n : ℕ)⟩) : (⟨m, (n : ℕ)⟩ : Johnstone) ∈ E := by
  by_contra hnot
  rcases n with _ | k
  · have hEempty : E = ∅ := by
      ext e
      simp only [mem_empty_iff_false, iff_false]
      intro he
      have hle : e ≤ ⟨m, (0 : ℕ)⟩ := hlub.1 he
      rw [Johnstone.le_iff] at hle
      rcases hle with ⟨h1, h2⟩ | ⟨htop, _⟩
      · cases h : e.snd with
        | top =>
          rw [h, top_le_iff] at h2
          exact absurd h2 WithTop.coe_ne_top
        | coe j =>
          rw [h] at h2
          have hj : j = 0 := Nat.eq_zero_of_le_zero (WithTop.coe_le_coe.mp h2)
          have he_eq : e = ⟨m, (0 : ℕ)⟩ := Johnstone.ext h1 (h.trans (congrArg _ hj))
          exact hnot (he_eq ▸ he)
      · exact WithTop.coe_ne_top htop
    have hub : (⟨m + 1, (0 : ℕ)⟩ : Johnstone) ∈ upperBounds E := by
      rw [hEempty]
      exact fun _ h ↦ absurd h (notMem_empty _)
    have hle : (⟨m, (0 : ℕ)⟩ : Johnstone) ≤ ⟨m + 1, (0 : ℕ)⟩ := hlub.2 hub
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨h1, _⟩ | ⟨htop, _⟩
    · dsimp only at h1
      omega
    · exact WithTop.coe_ne_top htop
  · have hub : (⟨m, (k : ℕ)⟩ : Johnstone) ∈ upperBounds E := by
      intro e he
      have hle : e ≤ ⟨m, ((k + 1 : ℕ) : WithTop ℕ)⟩ := hlub.1 he
      rw [Johnstone.le_iff] at hle
      rcases hle with ⟨h1, h2⟩ | ⟨htop, _⟩
      · cases h : e.snd with
        | top =>
          rw [h, top_le_iff] at h2
          exact absurd h2 WithTop.coe_ne_top
        | coe j =>
          rw [h] at h2
          have hjk : j ≤ k + 1 := WithTop.coe_le_coe.mp h2
          have hjne : j ≠ k + 1 := by
            intro heq
            have he_eq : e = ⟨m, ((k + 1 : ℕ) : WithTop ℕ)⟩ :=
              Johnstone.ext h1 (h.trans (congrArg _ heq))
            exact hnot (he_eq ▸ he)
          have hle_k : j ≤ k := Nat.le_of_lt_succ (lt_of_le_of_ne hjk hjne)
          exact Or.inl ⟨h1, h ▸ WithTop.coe_le_coe.mpr hle_k⟩
      · exact absurd htop WithTop.coe_ne_top
    have hle : (⟨m, ((k + 1 : ℕ) : WithTop ℕ)⟩ : Johnstone) ≤ ⟨m, (k : ℕ)⟩ := hlub.2 hub
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨_, h2⟩ | ⟨htop, _⟩
    · have : k + 1 ≤ k := WithTop.coe_le_coe.mp h2
      omega
    · exact WithTop.coe_ne_top htop

/-- **Johnstone supremum property (infinite case)**: if a subset `E : Set Johnstone` has least
upper bound `⟨m, ⊤⟩`, then either `⟨m, ⊤⟩ ∈ E` or the column slice
`D = {z : Johnstone | (∃ e ∈ E, z ≤ e) ∧ ∃ n : ℕ, z = ⟨m, (n : ℕ)⟩}` is nonempty, upward-directed,
and has least upper bound `⟨m, ⊤⟩`. -/
theorem mem_or_directed_column_of_isLUB_johnstone_top {E : Set Johnstone} {m : ℕ}
    (hlub : IsLUB E ⟨m, ⊤⟩) :
    (⟨m, ⊤⟩ : Johnstone) ∈ E ∨
      let D : Set Johnstone := {z : Johnstone | (∃ e ∈ E, z ≤ e) ∧ ∃ n : ℕ, z = ⟨m, (n : ℕ)⟩}
      D.Nonempty ∧ DirectedOn (· ≤ ·) D ∧ IsLUB D ⟨m, ⊤⟩ := by
  by_cases hmem : (⟨m, ⊤⟩ : Johnstone) ∈ E
  · exact Or.inl hmem
  · right
    let D : Set Johnstone := {z : Johnstone | (∃ e ∈ E, z ≤ e) ∧ ∃ n : ℕ, z = ⟨m, (n : ℕ)⟩}
    have hunb : ∀ N : ℕ, ∃ n ≥ N, (⟨m, (n : ℕ)⟩ : Johnstone) ∈ D := by
      intro N
      by_contra hbdd
      push Not at hbdd
      let r : ℕ := max m N + 1
      have hub : (⟨r, ⊤⟩ : Johnstone) ∈ upperBounds E := by
        intro e he
        have hle : e ≤ ⟨m, ⊤⟩ := hlub.1 he
        rw [Johnstone.le_iff] at hle
        rcases hle with ⟨h1, _⟩ | ⟨_, h2⟩
        · dsimp only at h1
          cases h : e.snd with
          | top =>
            have he_eq : e = ⟨m, ⊤⟩ := Johnstone.ext h1 h
            exact absurd (he_eq ▸ he) hmem
          | coe j =>
            have hjlt : j < N := by
              by_contra hge
              have hge' : N ≤ j := Nat.le_of_not_lt hge
              have he_eq : (⟨m, (j : ℕ)⟩ : Johnstone) = e := Johnstone.ext h1.symm h.symm
              have hjD : (⟨m, (j : ℕ)⟩ : Johnstone) ∈ D :=
                ⟨⟨e, he, he_eq.le⟩, j, rfl⟩
              exact hbdd j hge' hjD
            refine Or.inr ⟨rfl, ?_⟩
            dsimp only
            rw [h]
            have hjr : j ≤ r := by omega
            exact WithTop.coe_le_coe.mpr hjr
        · dsimp only at h2
          refine Or.inr ⟨rfl, ?_⟩
          dsimp only
          have hmr' : m ≤ r := by omega
          exact h2.trans (WithTop.coe_le_coe.mpr hmr')
      have hmr : (⟨m, ⊤⟩ : Johnstone) ≤ ⟨r, ⊤⟩ := hlub.2 hub
      rw [Johnstone.le_iff] at hmr
      rcases hmr with ⟨h1, _⟩ | ⟨_, h2⟩
      · dsimp only at h1
        omega
      · dsimp only at h2
        rw [top_le_iff] at h2
        exact WithTop.coe_ne_top h2
    obtain ⟨n₀, _, hn₀D⟩ := hunb 0
    have hDne : D.Nonempty := ⟨⟨m, (n₀ : ℕ)⟩, hn₀D⟩
    have hDdir : DirectedOn (· ≤ ·) D := by
      rintro x ⟨_, n₁, rfl⟩ y ⟨_, n₂, rfl⟩
      obtain ⟨n, hn, hnD⟩ := hunb (max n₁ n₂)
      refine ⟨⟨m, (n : ℕ)⟩, hnD,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr ((le_max_left n₁ n₂).trans hn)⟩,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr ((le_max_right n₁ n₂).trans hn)⟩⟩
    have hDlub : IsLUB D ⟨m, ⊤⟩ := by
      refine ⟨fun d ⟨_, _, hd⟩ ↦ hd ▸ Or.inl ⟨rfl, le_top⟩, fun u hu ↦ ?_⟩
      rcases u with ⟨r, c⟩
      cases c with
      | top =>
        by_cases hmr : m = r
        · exact Or.inl ⟨hmr, le_rfl⟩
        · obtain ⟨n, hnr, hnD⟩ := hunb (r + 1)
          have hle : (⟨m, (n : ℕ)⟩ : Johnstone) ≤ ⟨r, ⊤⟩ := hu hnD
          rw [Johnstone.le_iff] at hle
          rcases hle with ⟨h1, _⟩ | ⟨_, h2⟩
          · exact absurd h1 hmr
          · have : n ≤ r := WithTop.coe_le_coe.mp h2
            omega
      | coe k =>
        obtain ⟨n, hnk, hnD⟩ := hunb (k + 1)
        have hle : (⟨m, (n : ℕ)⟩ : Johnstone) ≤ ⟨r, (k : ℕ)⟩ := hu hnD
        rw [Johnstone.le_iff] at hle
        rcases hle with ⟨_, h2⟩ | ⟨htop, _⟩
        · have : n ≤ k := WithTop.coe_le_coe.mp h2
          omega
        · exact absurd htop WithTop.coe_ne_top
    exact ⟨hDne, hDdir, hDlub⟩

/-- Johnstone's space `Topology.WithScott Johnstone` is a $\mathcal{DI}$ space. -/
theorem isDISpace_withScott_johnstone : IsDISpace (WithScott Johnstone) where
  exists_directed_subset_specLowerClosure E s _ hs := by
    have hlub : IsLUB E s := specLUB_withScott_iff.mp hs
    obtain ⟨m, c⟩ := s
    cases c with
    | coe n =>
      have hsE : (WithScott.toScott ⟨m, (n : ℕ)⟩ : WithScott Johnstone) ∈ E :=
        mem_of_isLUB_johnstone_coe (m := m) (n := n) hlub
      refine ⟨{WithScott.toScott ⟨m, (n : ℕ)⟩}, singleton_nonempty _, ?_, ?_, ?_⟩
      · intro a ha b hb
        rw [mem_singleton_iff] at ha hb
        rw [ha, hb]
        exact ⟨WithScott.toScott ⟨m, (n : ℕ)⟩, mem_singleton _, specializes_rfl, specializes_rfl⟩
      · intro z hz
        rw [mem_singleton_iff] at hz
        exact ⟨WithScott.toScott ⟨m, (n : ℕ)⟩, hsE, hz ▸ specializes_rfl⟩
      · exact specLUB_withScott_iff.mpr isLUB_singleton
    | top =>
      rcases mem_or_directed_column_of_isLUB_johnstone_top (m := m) hlub with hsE | hcol
      · refine ⟨{WithScott.toScott ⟨m, ⊤⟩}, singleton_nonempty _, ?_, ?_, ?_⟩
        · intro a ha b hb
          rw [mem_singleton_iff] at ha hb
          rw [ha, hb]
          exact ⟨WithScott.toScott ⟨m, ⊤⟩, mem_singleton _, specializes_rfl, specializes_rfl⟩
        · intro z hz
          rw [mem_singleton_iff] at hz
          exact ⟨WithScott.toScott ⟨m, ⊤⟩, hsE, hz ▸ specializes_rfl⟩
        · exact specLUB_withScott_iff.mpr isLUB_singleton
      · obtain ⟨hDne, hDdir, hDlub⟩ := hcol
        let D : Set (WithScott Johnstone) :=
          {z : WithScott Johnstone | (∃ e ∈ E, z ≤ e) ∧
            ∃ n : ℕ, z = WithScott.toScott ⟨m, (n : ℕ)⟩}
        refine ⟨D, hDne, ?_, ?_, specLUB_withScott_iff.mpr hDlub⟩
        · intro a ha b hb
          obtain ⟨c, hcD, hac, hbc⟩ := hDdir a ha b hb
          exact ⟨c, hcD, specializes_withScott_johnstone_iff.mpr hac,
            specializes_withScott_johnstone_iff.mpr hbc⟩
        · rintro z ⟨⟨e, heE, hze⟩, _⟩
          exact ⟨e, heE, specializes_withScott_johnstone_iff.mpr hze⟩

/-- `Topology.WithScott Johnstone` is a $\mathcal{DI}$ space. -/
scoped instance instIsDISpaceWithScottJohnstone : IsDISpace (WithScott Johnstone) :=
  isDISpace_withScott_johnstone

/-- Johnstone's space `Topology.WithScott Johnstone` is sup-sober. -/
theorem isSupSober_withScott_johnstone : IsSupSober (WithScott Johnstone) := by
  rw [isSupSober_iff_isGenericPoint_of_specLUB]
  intro F s _ hFcl hs
  have hlub : IsLUB F s := specLUB_withScott_iff.mp hs
  have hFlower : IsLowerSet F := Topology.IsScott.isLowerSet_of_isClosed hFcl
  have hFdsc : DirSupClosed F := Topology.IsScott.dirSupClosed_of_isClosed hFcl
  have hsF : s ∈ F := by
    obtain ⟨m, c⟩ := s
    cases c with
    | coe n => exact mem_of_isLUB_johnstone_coe (m := m) (n := n) hlub
    | top =>
      rcases mem_or_directed_column_of_isLUB_johnstone_top (m := m) hlub with hsF | hcol
      · exact hsF
      · obtain ⟨hDne, hDdir, hDlub⟩ := hcol
        have hDsub :
            {z : WithScott Johnstone | (∃ e ∈ F, z ≤ e) ∧
              ∃ n : ℕ, z = WithScott.toScott ⟨m, (n : ℕ)⟩} ⊆ F := by
          rintro z ⟨⟨e, heF, hze⟩, _⟩
          exact hFlower hze heF
        exact hFdsc hDsub hDne hDdir hDlub
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton]
  exact Subset.antisymm (fun y hys ↦ hFlower hys hsF) (fun y hyF ↦ hlub.1 hyF)

/-- `Topology.WithScott Johnstone` is sup-sober. -/
scoped instance instIsSupSoberWithScottJohnstone : IsSupSober (WithScott Johnstone) :=
  isSupSober_withScott_johnstone

private lemma exists_coe_mem_of_isOpen_withScott_johnstone {U : Set (WithScott Johnstone)}
    (hU : IsOpen U) {p : ℕ} (hp : WithScott.toScott ⟨p, ⊤⟩ ∈ U) :
    ∃ n : ℕ, WithScott.toScott ⟨p, (n : ℕ)⟩ ∈ U := by
  have hUinacc : DirSupInacc U := by
    have := (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hU
    exact dirSupInaccOn_univ.mp this.2
  let C : Set (WithScott Johnstone) :=
    {z : WithScott Johnstone | ∃ n : ℕ, z = WithScott.toScott ⟨p, (n : ℕ)⟩}
  have hCne : C.Nonempty := ⟨WithScott.toScott ⟨p, (0 : ℕ)⟩, 0, rfl⟩
  have hCdir : DirectedOn (· ≤ ·) C := by
    rintro _ ⟨n₁, rfl⟩ _ ⟨n₂, rfl⟩
    refine ⟨WithScott.toScott ⟨p, (max n₁ n₂ : ℕ)⟩, ⟨max n₁ n₂, rfl⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩,
      Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩⟩
  have hClub : IsLUB C (WithScott.toScott ⟨p, ⊤⟩) := Johnstone.isLUB_column p
  obtain ⟨z, ⟨n, rfl⟩, hzU⟩ := hUinacc hCne hCdir hClub hp
  exact ⟨n, hzU⟩

/-- In Johnstone's space `Topology.WithScott Johnstone`, every principal upper set `Set.Ici x` has
empty Scott interior. -/
theorem interior_Ici_withScott_johnstone_eq_empty (x : WithScott Johnstone) :
    interior (Ici x) = ∅ := by
  refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
  have hU : IsOpen (interior (Ici x)) := isOpen_interior
  have hUup : IsUpperSet (interior (Ici x)) := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU
  let y' : Johnstone := WithScott.ofScott y
  have hytop : WithScott.toScott ⟨y'.fst, ⊤⟩ ∈ interior (Ici x) :=
    hUup (Or.inl ⟨rfl, le_top⟩ : y ≤ WithScott.toScott ⟨y'.fst, ⊤⟩) hy
  obtain ⟨n, hnU⟩ := exists_coe_mem_of_isOpen_withScott_johnstone hU hytop
  let x' : Johnstone := WithScott.ofScott x
  let q : ℕ := max x'.fst n + 1
  have hnq : n ≤ q := by omega
  have hle_q : (WithScott.toScott ⟨y'.fst, (n : ℕ)⟩ : WithScott Johnstone) ≤
      WithScott.toScott ⟨q, ⊤⟩ :=
    Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hnq⟩
  have hqtop : WithScott.toScott ⟨q, ⊤⟩ ∈ interior (Ici x) := hUup hle_q hnU
  obtain ⟨k, hkU⟩ := exists_coe_mem_of_isOpen_withScott_johnstone hU hqtop
  have hxk : x ≤ WithScott.toScott ⟨q, (k : ℕ)⟩ := interior_subset hkU
  rw [show (x ≤ WithScott.toScott ⟨q, (k : ℕ)⟩) = (x' ≤ ⟨q, (k : ℕ)⟩) from rfl,
    Johnstone.le_iff] at hxk
  rcases hxk with ⟨h1, _⟩ | ⟨htop, _⟩
  · dsimp only at h1
    omega
  · exact WithTop.coe_ne_top htop

/-- Johnstone's space `Topology.WithScott Johnstone` is not a $C$-space. -/
theorem not_isCSpace_withScott_johnstone : ¬ IsCSpace (WithScott Johnstone) := by
  intro hC
  let x₀ : WithScott Johnstone := WithScott.toScott ⟨0, (0 : ℕ)⟩
  obtain ⟨y, -, hxy⟩ := hC.exists_mem_interior_specIci isOpen_univ (mem_univ x₀)
  have hset : {z : WithScott Johnstone | z ⤳ y} = Ici y := by
    ext z
    exact specializes_withScott_johnstone_iff
  rw [hset, interior_Ici_withScott_johnstone_eq_empty y] at hxy
  exact notMem_empty x₀ hxy

/-- In `Johnstone`, no element is way below any finite-height element `⟨p, (n : ℕ)⟩`. -/
theorem not_wayBelow_johnstone_coe (x : Johnstone) (p n : ℕ) :
    ¬ Order.WayBelow x ⟨p, (n : ℕ)⟩ := by
  intro hwb
  let r₁ : ℕ := max p n + 1
  let r₂ : ℕ := max p n + 2
  have hcol_hit : ∀ r : ℕ, n ≤ r → x.fst = r := by
    intro r hnr
    let C : Set Johnstone := {z : Johnstone | ∃ j : ℕ, z = ⟨r, (j : ℕ)⟩}
    have hCne : C.Nonempty := ⟨⟨r, (0 : ℕ)⟩, 0, rfl⟩
    have hCdir : DirectedOn (· ≤ ·) C := by
      rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
      refine ⟨⟨r, (max j₁ j₂ : ℕ)⟩, ⟨max j₁ j₂, rfl⟩,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left j₁ j₂)⟩,
        Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right j₁ j₂)⟩⟩
    have hle : (⟨p, (n : ℕ)⟩ : Johnstone) ≤ ⟨r, ⊤⟩ :=
      Or.inr ⟨rfl, WithTop.coe_le_coe.mpr hnr⟩
    obtain ⟨d, ⟨j, rfl⟩, hxd⟩ :=
      (Order.wayBelow_iff.mp hwb) ⟨r, ⊤⟩ hCne hCdir (Johnstone.isLUB_column r) hle
    rw [Johnstone.le_iff] at hxd
    rcases hxd with ⟨h1, _⟩ | ⟨htop, _⟩
    · exact h1
    · exact absurd htop WithTop.coe_ne_top
  have h1 : x.fst = r₁ := hcol_hit r₁ (by omega)
  have h2 : x.fst = r₂ := hcol_hit r₂ (by omega)
  omega

/-- In `Johnstone`, `x` is way below `⟨m, ⊤⟩` whenever `x = ⟨m, (k : ℕ)⟩` for some `k : ℕ`. -/
theorem wayBelow_johnstone_top (m k : ℕ) :
    Order.WayBelow (⟨m, (k : ℕ)⟩ : Johnstone) ⟨m, ⊤⟩ := by
  rw [Order.wayBelow_iff]
  intro D u hDne hDdir hDlub hle
  have hu : u = ⟨m, ⊤⟩ := by
    rw [Johnstone.le_iff] at hle
    rcases hle with ⟨h1, h2⟩ | ⟨_, h2⟩
    · rw [top_le_iff] at h2
      exact Johnstone.ext h1.symm h2
    · rw [top_le_iff] at h2
      exact absurd h2 WithTop.coe_ne_top
  subst hu
  rcases mem_or_directed_column_of_isLUB_johnstone_top hDlub with hmD | hcol
  · exact ⟨⟨m, ⊤⟩, hmD, Or.inl ⟨rfl, le_top⟩⟩
  · obtain ⟨_, _, hClu⟩ := hcol
    let C : Set Johnstone :=
      {z : Johnstone | (∃ e ∈ D, z ≤ e) ∧ ∃ n : ℕ, z = ⟨m, (n : ℕ)⟩}
    by_contra hnone
    push Not at hnone
    have hub : (⟨m, (k : ℕ)⟩ : Johnstone) ∈ upperBounds C := by
      rintro z ⟨⟨e, heD, hze⟩, n, rfl⟩
      by_cases hnk : n ≤ k
      · exact Or.inl ⟨rfl, WithTop.coe_le_coe.mpr hnk⟩
      · have hkn : (⟨m, (k : ℕ)⟩ : Johnstone) ≤ ⟨m, (n : ℕ)⟩ :=
          Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_of_not_ge hnk)⟩
        exact absurd (hkn.trans hze) (hnone e heD)
    have htop_le : (⟨m, ⊤⟩ : Johnstone) ≤ ⟨m, (k : ℕ)⟩ := hClu.2 hub
    rw [Johnstone.le_iff] at htop_le
    rcases htop_le with ⟨_, h2⟩ | ⟨htop, _⟩
    · dsimp only at h2
      rw [top_le_iff] at h2
      exact WithTop.coe_ne_top h2
    · exact WithTop.coe_ne_top htop

/-- Exact characterization of `Order.WayBelow` in `Johnstone`: `x ≪ y` holds if and only if
`y = ⟨m, ⊤⟩` and `x = ⟨m, (k : ℕ)⟩` for some `m, k : ℕ` (so `x` lies strictly below `y` in the same
column). -/
theorem wayBelow_johnstone_iff {x y : Johnstone} :
    Order.WayBelow x y ↔ ∃ m k : ℕ, x = ⟨m, (k : ℕ)⟩ ∧ y = ⟨m, ⊤⟩ := by
  constructor
  · intro hwb
    rcases y with ⟨m, c⟩
    cases c with
    | coe n => exact absurd hwb (not_wayBelow_johnstone_coe x m n)
    | top =>
      let C : Set Johnstone := {z : Johnstone | ∃ j : ℕ, z = ⟨m, (j : ℕ)⟩}
      have hCne : C.Nonempty := ⟨⟨m, (0 : ℕ)⟩, 0, rfl⟩
      have hCdir : DirectedOn (· ≤ ·) C := by
        rintro _ ⟨j₁, rfl⟩ _ ⟨j₂, rfl⟩
        refine ⟨⟨m, (max j₁ j₂ : ℕ)⟩, ⟨max j₁ j₂, rfl⟩,
          Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left j₁ j₂)⟩,
          Or.inl ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right j₁ j₂)⟩⟩
      obtain ⟨d, ⟨j, rfl⟩, hxd⟩ :=
        (Order.wayBelow_iff.mp hwb) ⟨m, ⊤⟩ hCne hCdir (Johnstone.isLUB_column m) le_rfl
      rw [Johnstone.le_iff] at hxd
      rcases hxd with ⟨h1, h2⟩ | ⟨htop, _⟩
      · cases h : x.snd with
        | top =>
          rw [h, top_le_iff] at h2
          exact absurd h2 WithTop.coe_ne_top
        | coe k =>
          exact ⟨m, k, Johnstone.ext h1 h, rfl⟩
      · exact absurd htop WithTop.coe_ne_top
  · rintro ⟨m, k, rfl, rfl⟩
    exact wayBelow_johnstone_top m k

/-- In `Johnstone`, the way-above locus
$\twoheaduparrow \mathbb{J} = \{y \mid \exists x,\; x \ll y\}$ is precisely the set of top-row
elements `{(m, ⊤) | m : ℕ}`. -/
theorem setOf_exists_wayBelow_johnstone :
    {y : Johnstone | ∃ x : Johnstone, Order.WayBelow x y} =
      {y : Johnstone | ∃ m : ℕ, y = ⟨m, ⊤⟩} := by
  ext y
  simp only [mem_ofPred_eq, wayBelow_johnstone_iff]
  constructor
  · rintro ⟨_, m, _, _, rfl⟩
    exact ⟨m, rfl⟩
  · rintro ⟨m, rfl⟩
    exact ⟨⟨m, (0 : ℕ)⟩, m, 0, rfl, rfl⟩

/-- The top-row locus `{(m, ⊤) | m : ℕ}` (which equals $\twoheaduparrow \mathbb{J}$) is not
Scott-open in `Topology.WithScott Johnstone`. -/
theorem not_isOpen_scott_topLocus_johnstone :
    ¬ IsOpen ({y : WithScott Johnstone | ∃ m : ℕ, y = WithScott.toScott ⟨m, ⊤⟩}) := by
  intro hopen
  obtain ⟨n, hn⟩ := exists_coe_mem_of_isOpen_withScott_johnstone hopen ⟨0, rfl⟩
  rcases hn with ⟨m, hm⟩
  have hsnd : ((n : ℕ) : WithTop ℕ) = ⊤ := congrArg (fun z : WithScott Johnstone ↦
    (WithScott.ofScott z).snd) hm
  exact WithTop.coe_ne_top hsnd

/-- Johnstone's poset `Johnstone` is not a continuous poset
(`¬ Order.IsContinuousPreorder Johnstone`). -/
theorem not_isContinuousPreorder_johnstone : ¬ Order.IsContinuousPreorder Johnstone := by
  intro hcont
  obtain ⟨x, hx⟩ := hcont.nonempty_wayBelow ⟨0, (0 : ℕ)⟩
  exact not_wayBelow_johnstone_coe x 0 0 hx

/-- In Johnstone's space `Topology.WithScott Johnstone`, the whole space `Set.univ` is
irreducible. -/
theorem isIrreducible_univ_withScott_johnstone :
    IsIrreducible (univ : Set (WithScott Johnstone)) := by
  refine ⟨⟨WithScott.toScott ⟨0, ⊤⟩, trivial⟩, fun U V hU hV ⟨x, _, hxU⟩ ⟨y, _, hyV⟩ ↦ ?_⟩
  have hUup : IsUpperSet U := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hU
  have hVup : IsUpperSet V := Topology.IsScott.isUpperSet_of_isOpen (D := univ) hV
  let x' : Johnstone := WithScott.ofScott x
  let y' : Johnstone := WithScott.ofScott y
  have hxtop : WithScott.toScott ⟨x'.fst, ⊤⟩ ∈ U :=
    hUup (Or.inl ⟨rfl, le_top⟩ : x ≤ WithScott.toScott ⟨x'.fst, ⊤⟩) hxU
  have hytop : WithScott.toScott ⟨y'.fst, ⊤⟩ ∈ V :=
    hVup (Or.inl ⟨rfl, le_top⟩ : y ≤ WithScott.toScott ⟨y'.fst, ⊤⟩) hyV
  obtain ⟨n₁, hn₁U⟩ := exists_coe_mem_of_isOpen_withScott_johnstone hU hxtop
  obtain ⟨n₂, hn₂V⟩ := exists_coe_mem_of_isOpen_withScott_johnstone hV hytop
  let r : ℕ := max n₁ n₂
  have h1 : (WithScott.toScott ⟨x'.fst, (n₁ : ℕ)⟩ : WithScott Johnstone) ≤
      WithScott.toScott ⟨r, ⊤⟩ :=
    Or.inr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_left n₁ n₂)⟩
  have h2 : (WithScott.toScott ⟨y'.fst, (n₂ : ℕ)⟩ : WithScott Johnstone) ≤
      WithScott.toScott ⟨r, ⊤⟩ :=
    Or.inr ⟨rfl, WithTop.coe_le_coe.mpr (le_max_right n₁ n₂)⟩
  exact ⟨WithScott.toScott ⟨r, ⊤⟩, trivial, hUup h1 hn₁U, hVup h2 hn₂V⟩

/-- **Johnstone's Theorem** (1981): `Topology.WithScott Johnstone` is a dcpo whose Scott space is
not quasi-sober (`Set.univ` is irreducible and closed but has no generic point). -/
theorem not_quasiSober_withScott_johnstone : ¬ QuasiSober (WithScott Johnstone) := by
  intro hQS
  obtain ⟨x, hx⟩ := @QuasiSober.sober (WithScott Johnstone) _ hQS univ
    isIrreducible_univ_withScott_johnstone isClosed_univ
  rw [isGenericPoint_def, Topology.IsScott.closure_singleton] at hx
  let x' : Johnstone := WithScott.ofScott x
  let y : WithScott Johnstone := WithScott.toScott ⟨x'.fst + 1, ⊤⟩
  have hyIic : y ∈ Iic x := hx.symm ▸ mem_univ y
  have hle : (⟨x'.fst + 1, ⊤⟩ : Johnstone) ≤ x' := hyIic
  rw [Johnstone.le_iff] at hle
  rcases hle with ⟨h1, _⟩ | ⟨_, h2⟩
  · dsimp only at h1
    omega
  · dsimp only at h2
    rw [top_le_iff] at h2
    exact WithTop.coe_ne_top h2

end JohnstoneSpace

end Papers.arxiv_1710_03115
