module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. J. Nikmehr, S. M. Hosseini, "More on the
   Annihilator-Ideal Graph of a Commutative Ring", arXiv:1707.04697v1,
   https://arxiv.org/abs/1707.04697. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Ideal.Prod
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.RingTheory.Ideal.Maps
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Nakayama

/-!
# Annihilator-Ideal and Annihilating-Ideal Graphs of a Commutative Ring: Definitions & API

Foundational definitions and algebraic/graph-theoretic infrastructure for Nikmehr and Hosseini,
*More on the Annihilator-Ideal Graph of a Commutative Ring* (`arXiv:1707.04697v1`).

## Main declarations

- `Papers.arxiv_1707_04697.zeroDivisors`: the set $Z(R)$ of zero-divisors of a commutative ring
  $R$.
- `Papers.arxiv_1707_04697.annihilatingIdeals`: the set $\mathbb{A}(R)$ of ideals with nonzero
  annihilator.
- `Papers.arxiv_1707_04697.nonzeroAnnihilatingIdeals`: the set $\mathbb{A}(R)^* = \mathbb{A}(R)
  \setminus \{(0)\}$ of nonzero annihilating ideals.
- `Papers.arxiv_1707_04697.AnnihilatingIdealVertex`: subtype `↥(nonzeroAnnihilatingIdeals R)`.
- `Papers.arxiv_1707_04697.annihilatingIdealGraph`: the annihilating-ideal graph
  $\mathbb{AG}(R)$ on $\mathbb{A}(R)^*$ where distinct ideals $I, J$ are adjacent iff $IJ = (0)$.
- `Papers.arxiv_1707_04697.annihilatorIdealGraph`: the annihilator-ideal graph $A_I(R)$ on
  $\mathbb{A}(R)^*$ where distinct ideals $I, J$ are adjacent iff
  $\mathrm{Ann}_R(IJ) \neq \mathrm{Ann}_R(I) \cup \mathrm{Ann}_R(J)$.
- `Papers.arxiv_1707_04697.IsStarGraph`, `Papers.arxiv_1707_04697.IsStarTwoGraph`,
  `Papers.arxiv_1707_04697.IsStarInfGraph`, `Papers.arxiv_1707_04697.IsCompleteBipartiteTwoGe`,
  `Papers.arxiv_1707_04697.IsPathFour`, `Papers.arxiv_1707_04697.IsCycleFour`: graph-theoretic
  predicates.
- `Papers.arxiv_1707_04697.IsIndecomposableRing`,
  `Papers.arxiv_1707_04697.HasUniqueNonzeroProperIdeal`,
  `Papers.arxiv_1707_04697.IsZeroDivisorIdeal`: ring-theoretic predicates and structural API.

## Source correspondence

- Section 1 (`arXiv:1707.04697v1`, Introduction): definitions of $\mathbb{A}(R)$,
  $\mathbb{A}(R)^*$, $A_I(R)$, $\mathbb{AG}(R)$, star graphs, complete bipartite graphs, and ring
  conditions.
-/

@[expose] public section

universe u

namespace Papers.arxiv_1707_04697

section IdealGraphs

variable (R : Type*) [CommRing R]

/-- The set `𝔸(R)` of ideals of `R` having nonzero annihilator. -/
def annihilatingIdeals : Set (Ideal R) :=
  {I : Ideal R | I.annihilator ≠ ⊥}

/-- The set `𝔸(R)*` of nonzero ideals of `R` having nonzero annihilator. -/
def nonzeroAnnihilatingIdeals : Set (Ideal R) :=
  {I : Ideal R | I ≠ ⊥ ∧ I.annihilator ≠ ⊥}

/-- Vertex type of the annihilator-ideal and annihilating-ideal graphs of `R`. -/
abbrev AnnihilatingIdealVertex :=
  ↥(nonzeroAnnihilatingIdeals R)

variable {R}

/-- Membership in `annihilatingIdeals R` means having nonzero annihilator. -/
@[simp, grind =]
theorem mem_annihilatingIdeals_iff {I : Ideal R} :
    I ∈ annihilatingIdeals R ↔ I.annihilator ≠ ⊥ :=
  Iff.rfl

/-- Membership in `nonzeroAnnihilatingIdeals R` means being nonzero with nonzero annihilator. -/
@[simp, grind =]
theorem mem_nonzeroAnnihilatingIdeals_iff {I : Ideal R} :
    I ∈ nonzeroAnnihilatingIdeals R ↔ I ≠ ⊥ ∧ I.annihilator ≠ ⊥ :=
  Iff.rfl

/-- Every nonzero annihilating ideal belongs to `annihilatingIdeals R`. -/
theorem mem_annihilatingIdeals_of_mem_nonzero {I : Ideal R}
    (hI : I ∈ nonzeroAnnihilatingIdeals R) : I ∈ annihilatingIdeals R :=
  hI.2

/-- Every nonzero annihilating ideal is a proper ideal (`I ≠ ⊤`). -/
theorem ne_top_of_mem_nonzeroAnnihilatingIdeals {I : Ideal R}
    (hI : I ∈ nonzeroAnnihilatingIdeals R) : I ≠ ⊤ := by
  intro htop
  apply hI.2
  rw [htop]
  ext r
  simp only [Submodule.mem_annihilator, Submodule.mem_top, smul_eq_mul, forall_const,
    Ideal.mem_bot]
  exact ⟨fun h ↦ by simpa using h 1, fun h _ ↦ by simp [h]⟩

/-- The annihilator of a nonzero annihilating ideal is itself a nonzero annihilating ideal. -/
theorem annihilator_mem_nonzeroAnnihilatingIdeals {I : Ideal R}
    (hI : I ∈ nonzeroAnnihilatingIdeals R) :
    I.annihilator ∈ nonzeroAnnihilatingIdeals R := by
  refine ⟨hI.2, ?_⟩
  intro hbot
  apply hI.1
  rw [eq_bot_iff]
  intro x hx
  have : x ∈ I.annihilator.annihilator := by
    rw [Submodule.mem_annihilator]
    intro r hr
    rw [Submodule.mem_annihilator] at hr
    rw [smul_eq_mul, mul_comm]
    exact hr x hx
  rwa [hbot] at this

/-- Any nonzero subideal of a nonzero annihilating ideal is a nonzero annihilating ideal. -/
theorem mem_nonzeroAnnihilatingIdeals_of_le {I J : Ideal R}
    (hI : I ≠ ⊥) (hIJ : I ≤ J) (hJ : J ∈ nonzeroAnnihilatingIdeals R) :
    I ∈ nonzeroAnnihilatingIdeals R := by
  refine ⟨hI, ?_⟩
  intro hbot
  apply hJ.2
  rw [eq_bot_iff] at hbot ⊢
  exact fun r hr ↦ hbot (Submodule.annihilator_mono hIJ hr)

/-- A nonzero product `I * J` with `I ∈ nonzeroAnnihilatingIdeals R` is in
`nonzeroAnnihilatingIdeals R`. -/
theorem mul_mem_nonzeroAnnihilatingIdeals {I : Ideal R} (J : Ideal R)
    (hI : I ∈ nonzeroAnnihilatingIdeals R) (hIJ : I * J ≠ ⊥) :
    I * J ∈ nonzeroAnnihilatingIdeals R :=
  mem_nonzeroAnnihilatingIdeals_of_le hIJ Ideal.mul_le_left hI

/-- A nonzero intersection `I ⊓ J` with `I ∈ nonzeroAnnihilatingIdeals R` is in
`nonzeroAnnihilatingIdeals R`. -/
theorem inf_mem_nonzeroAnnihilatingIdeals {I : Ideal R} (J : Ideal R)
    (hI : I ∈ nonzeroAnnihilatingIdeals R) (hIJ : I ⊓ J ≠ ⊥) :
    I ⊓ J ∈ nonzeroAnnihilatingIdeals R :=
  mem_nonzeroAnnihilatingIdeals_of_le hIJ inf_le_left hI

/-- A principal ideal `Ideal.span {x}` belongs to `nonzeroAnnihilatingIdeals R` iff `x ≠ 0` and `x`
is annihilated by some nonzero element of `R`. -/
theorem span_singleton_mem_nonzeroAnnihilatingIdeals_iff {x : R} :
    Ideal.span {x} ∈ nonzeroAnnihilatingIdeals R ↔ x ≠ 0 ∧ ∃ y : R, y ≠ 0 ∧ x * y = 0 := by
  simp only [mem_nonzeroAnnihilatingIdeals_iff, ne_eq, Ideal.span_singleton_eq_bot]
  refine and_congr_right fun _ ↦ ?_
  change (Ideal.span {x}).annihilator ≠ ⊥ ↔ _
  rw [Submodule.ne_bot_iff]
  refine exists_congr fun y ↦ ?_
  rw [Submodule.mem_annihilator_span_singleton, smul_eq_mul, mul_comm, and_comm]

variable (R)

/-- The set `Z(R)` of zero-divisors of a commutative ring `R`: elements `x : R` for which there
exists `y ≠ 0` with `x * y = 0`. -/
def zeroDivisors : Set R :=
  {x : R | ∃ y : R, y ≠ 0 ∧ x * y = 0}

variable {R}

/-- A nonzero zero-divisor `x ∈ zeroDivisors R` generates a nonzero annihilating ideal. -/
theorem span_singleton_mem_nonzeroAnnihilatingIdeals_of_mem_zeroDivisors {x : R}
    (hx0 : x ≠ 0) (hx : x ∈ zeroDivisors R) :
    Ideal.span {x} ∈ nonzeroAnnihilatingIdeals R := by
  rw [span_singleton_mem_nonzeroAnnihilatingIdeals_iff]
  exact ⟨hx0, hx⟩

/-- Every element of a nonzero annihilating ideal belongs to `zeroDivisors R`. -/
theorem mem_zeroDivisors_of_mem_nonzeroAnnihilatingIdeals {I : Ideal R}
    (hI : I ∈ nonzeroAnnihilatingIdeals R) {x : R} (hx : x ∈ I) :
    x ∈ zeroDivisors R := by
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hI.2
  rw [Submodule.mem_annihilator] at hy
  exact ⟨y, hy0, mul_comm y x ▸ hy x hx⟩

/-- Every nontrivial commutative ring that is not an integral domain has a nonempty vertex set
`AnnihilatingIdealVertex R`. -/
theorem nonempty_nonzeroAnnihilatingIdeals_of_not_isDomain [Nontrivial R]
    (hnd : ¬ IsDomain R) : Nonempty (AnnihilatingIdealVertex R) := by
  have hnzd : ¬ NoZeroDivisors R := fun _ ↦ hnd (NoZeroDivisors.to_isDomain R)
  have hex : ∃ x y : R, x * y = 0 ∧ x ≠ 0 ∧ y ≠ 0 := by
    by_contra! hall
    apply hnzd
    refine ⟨fun {a b} hab ↦ ?_⟩
    by_contra! hne
    exact hne.2 (hall a b hab hne.1)
  obtain ⟨x, y, hxy, hx0, hy0⟩ := hex
  exact ⟨⟨Ideal.span {x}, span_singleton_mem_nonzeroAnnihilatingIdeals_iff.mpr ⟨hx0, y, hy0, hxy⟩⟩⟩

/-- For an integral domain `R`, the vertex set `AnnihilatingIdealVertex R` is empty. -/
instance instIsEmptyAnnihilatingIdealVertex [IsDomain R] :
    IsEmpty (AnnihilatingIdealVertex R) := by
  refine ⟨fun ⟨I, hI0, hIann⟩ ↦ ?_⟩
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hI0
  obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp hIann
  rw [Submodule.mem_annihilator] at hy
  have hmul : y * x = 0 := hy x hx
  rcases mul_eq_zero.mp hmul with rfl | rfl
  · exact hy0 rfl
  · exact hx0 rfl

variable (R)

/-- The annihilating-ideal graph `𝔸𝔾(R)` on `𝔸(R)*`: distinct vertices `I, J` are adjacent iff
`I * J = ⊥`. -/
def annihilatingIdealGraph : SimpleGraph (AnnihilatingIdealVertex R) where
  Adj I J := I ≠ J ∧ I.1 * J.1 = ⊥
  symm := ⟨fun _ _ ⟨hne, hmul⟩ ↦ ⟨hne.symm, mul_comm (_ : Ideal R) _ ▸ hmul⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- The annihilator-ideal graph `A_I(R)` on `𝔸(R)*`: distinct vertices `I, J` are adjacent iff
`Ann_R(I * J) ≠ Ann_R(I) ∪ Ann_R(J)`. -/
def annihilatorIdealGraph : SimpleGraph (AnnihilatingIdealVertex R) where
  Adj I J :=
    I ≠ J ∧ ((I.1 * J.1).annihilator : Set R) ≠
      (I.1.annihilator : Set R) ∪ (J.1.annihilator : Set R)
  symm := ⟨fun _ _ ⟨hne, hneSet⟩ ↦
    ⟨hne.symm, by rw [mul_comm, Set.union_comm]; exact hneSet⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

variable {R}

/-- Definitional unfolding of adjacency in `annihilatingIdealGraph R`. -/
theorem annihilatingIdealGraph_def (I J : AnnihilatingIdealVertex R) :
    (annihilatingIdealGraph R).Adj I J = (I ≠ J ∧ I.1 * J.1 = ⊥) :=
  rfl

/-- Equivalence unfolding adjacency in `annihilatingIdealGraph R`. -/
@[simp, grind =]
theorem annihilatingIdealGraph_adj {I J : AnnihilatingIdealVertex R} :
    (annihilatingIdealGraph R).Adj I J ↔ I ≠ J ∧ I.1 * J.1 = ⊥ :=
  Iff.rfl

/-- Adjacency in `annihilatingIdealGraph R` expressed via inequality of underlying ideals. -/
theorem annihilatingIdealGraph_adj_iff_val_ne {I J : AnnihilatingIdealVertex R} :
    (annihilatingIdealGraph R).Adj I J ↔ I.1 ≠ J.1 ∧ I.1 * J.1 = ⊥ := by
  rw [annihilatingIdealGraph_adj, ne_eq, Subtype.ext_iff]

/-- Definitional unfolding of adjacency in `annihilatorIdealGraph R`. -/
theorem annihilatorIdealGraph_def (I J : AnnihilatingIdealVertex R) :
    (annihilatorIdealGraph R).Adj I J =
      (I ≠ J ∧ ((I.1 * J.1).annihilator : Set R) ≠
        (I.1.annihilator : Set R) ∪ (J.1.annihilator : Set R)) :=
  rfl

/-- Equivalence unfolding adjacency in `annihilatorIdealGraph R`. -/
@[simp, grind =]
theorem annihilatorIdealGraph_adj {I J : AnnihilatingIdealVertex R} :
    (annihilatorIdealGraph R).Adj I J ↔
      I ≠ J ∧ ((I.1 * J.1).annihilator : Set R) ≠
        (I.1.annihilator : Set R) ∪ (J.1.annihilator : Set R) :=
  Iff.rfl

/-- Adjacency in `annihilatorIdealGraph R` expressed via inequality of underlying ideals. -/
theorem annihilatorIdealGraph_adj_iff_val_ne {I J : AnnihilatingIdealVertex R} :
    (annihilatorIdealGraph R).Adj I J ↔
      I.1 ≠ J.1 ∧ ((I.1 * J.1).annihilator : Set R) ≠
        (I.1.annihilator : Set R) ∪ (J.1.annihilator : Set R) := by
  rw [annihilatorIdealGraph_adj, ne_eq, Subtype.ext_iff]

end IdealGraphs

section GraphPredicates

/-- A simple graph `G` is a star graph iff there is a vertex `c` such that
`G = SimpleGraph.starGraph c`. -/
def IsStarGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ c : V, G = SimpleGraph.starGraph c

/-- A graph isomorphism preserves `IsStarGraph`. -/
theorem iso_isStarGraph_iff {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) : IsStarGraph G ↔ IsStarGraph H := by
  constructor <;> rintro ⟨c, hc⟩
  · refine ⟨e c, ?_⟩
    ext u v
    rw [SimpleGraph.starGraph_adj, ← e.symm.map_rel_iff,
      congrFun (congrFun (congrArg SimpleGraph.Adj hc) (e.symm u)) (e.symm v),
      SimpleGraph.starGraph_adj, e.symm.injective.ne_iff]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · exact ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩
    · exact ⟨fun h ↦ by rw [← h, e.apply_symm_apply], fun h ↦ by rw [h, e.symm_apply_apply]⟩
  · refine ⟨e.symm c, ?_⟩
    ext u v
    rw [SimpleGraph.starGraph_adj, ← e.map_rel_iff,
      congrFun (congrFun (congrArg SimpleGraph.Adj hc) (e u)) (e v),
      SimpleGraph.starGraph_adj, e.injective.ne_iff]
    refine and_congr_right fun _ ↦ or_congr ?_ ?_
    · exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩
    · exact ⟨fun h ↦ by rw [← h, e.symm_apply_apply], fun h ↦ by rw [h, e.apply_symm_apply]⟩

/-- A simple graph `G` is isomorphic to `K_{1, 1}` (a single edge on two vertices). -/
def IsStarTwoGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g completeBipartiteGraph Unit (ULift.{u} Unit))

/-- A simple graph `G` is isomorphic to `K_{1, ∞}` (a star graph with an infinite leaf part). -/
def IsStarInfGraph {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ W : Type u, Infinite W ∧ Nonempty (G ≃g completeBipartiteGraph Unit W)

/-- A simple graph `G` is isomorphic to a complete bipartite graph `K_{m, n}` with `m, n ≥ 2`
(allowing infinite cardinals). -/
def IsCompleteBipartiteTwoGe {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (A B : Type u), 2 ≤ ENat.card A ∧ 2 ≤ ENat.card B ∧ Nonempty (G ≃g completeBipartiteGraph A B)

/-- A simple graph `G` is isomorphic to the path graph `P_4`. -/
def IsPathFour {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.pathGraph 4)

/-- A simple graph `G` is isomorphic to the cycle graph `C_4`. -/
def IsCycleFour {V : Type*} (G : SimpleGraph V) : Prop :=
  Nonempty (G ≃g SimpleGraph.cycleGraph 4)

private noncomputable def starGraphIsoCompleteBipartite {V : Type u} (c : V) :
    SimpleGraph.starGraph c ≃g completeBipartiteGraph Unit {v : V // v ≠ c} := by
  classical
  exact
    { toFun := fun v ↦ if hv : v = c then Sum.inl () else Sum.inr ⟨v, hv⟩
      invFun := Sum.elim (fun _ ↦ c) Subtype.val
      left_inv := fun v ↦ by by_cases hv : v = c <;> simp [hv]
      right_inv := fun x ↦ by
        rcases x with ⟨⟩ | ⟨v, hv⟩
        · simp
        · simp [hv]
      map_rel_iff' := fun {u v} ↦ by
        rw [SimpleGraph.starGraph_adj]
        by_cases hu : u = c <;> by_cases hv : v = c
        · subst hu hv; simp
        · subst hu; simp [hv, Ne.symm hv]
        · subst hv; simp [hu]
        · simp [hu, hv] }

/-- A simple graph `G` is a star graph iff it is isomorphic to `completeBipartiteGraph Unit W`
for some leaf type `W`. -/
theorem isStarGraph_iff_exists_iso_completeBipartiteGraph {V : Type u} (G : SimpleGraph V) :
    IsStarGraph G ↔
      ∃ W : Type u, Nonempty (G ≃g completeBipartiteGraph Unit W) := by
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨{v : V // v ≠ c}, ⟨starGraphIsoCompleteBipartite c⟩⟩
  · rintro ⟨W, ⟨e⟩⟩
    let c : V := e.symm (Sum.inl ())
    refine ⟨c, ?_⟩
    ext u v
    rw [SimpleGraph.starGraph_adj, ← e.map_rel_iff]
    constructor
    · intro huv
      rcases hu : e u with ⟨⟩ | wu <;> rcases hv : e v with ⟨⟩ | wv
      · simp [hu, hv] at huv
      · refine ⟨fun h ↦ ?_, Or.inl (e.injective (by simp [c, hu]))⟩
        subst h; rw [hu] at hv; cases hv
      · refine ⟨fun h ↦ ?_, Or.inr (e.injective (by simp [c, hv]))⟩
        subst h; rw [hu] at hv; cases hv
      · simp [hu, hv] at huv
    · rintro ⟨hneuv, rfl | rfl⟩
      · have hne' : e v ≠ Sum.inl () := fun h ↦ hneuv (e.injective (by simp [c, h]))
        rcases hv : e v with ⟨⟩ | wv
        · exact absurd hv hne'
        · simp [c]
      · have hne' : e u ≠ Sum.inl () := fun h ↦ hneuv (e.injective (by simp [c, h]))
        rcases hu : e u with ⟨⟩ | wu
        · exact absurd hu hne'
        · simp [c]

/-- On a nontrivial vertex type, `G` is a star graph iff `G` is isomorphic to
`completeBipartiteGraph Unit W` with a nonempty leaf part `W`. -/
theorem nontrivial_and_isStarGraph_iff_exists_iso_completeBipartiteGraph
    {V : Type u} (G : SimpleGraph V) :
    Nontrivial V ∧ IsStarGraph G ↔
      ∃ W : Type u, Nonempty W ∧ Nonempty (G ≃g completeBipartiteGraph Unit W) := by
  constructor
  · rintro ⟨hnt, c, rfl⟩
    obtain ⟨v, hv⟩ := exists_ne c
    exact ⟨{x : V // x ≠ c}, ⟨⟨v, hv⟩⟩, ⟨starGraphIsoCompleteBipartite c⟩⟩
  · rintro ⟨W, ⟨w₀⟩, ⟨e⟩⟩
    have hne : e.symm (Sum.inr w₀) ≠ e.symm (Sum.inl ()) := fun h ↦ by
      have := e.symm.injective h
      simp at this
    exact ⟨⟨⟨_, _, hne⟩⟩,
      (isStarGraph_iff_exists_iso_completeBipartiteGraph G).mpr ⟨W, ⟨e⟩⟩⟩

/-- Every `K_{1, 1}` graph (`IsStarTwoGraph`) is a star graph. -/
theorem isStarGraph_of_isStarTwoGraph {V : Type u} {G : SimpleGraph V}
    (h : IsStarTwoGraph G) : IsStarGraph G :=
  (isStarGraph_iff_exists_iso_completeBipartiteGraph G).mpr ⟨ULift.{u} Unit, h⟩

/-- Every `K_{1, ∞}` graph (`IsStarInfGraph`) is a star graph. -/
theorem isStarGraph_of_isStarInfGraph {V : Type u} {G : SimpleGraph V}
    (h : IsStarInfGraph G) : IsStarGraph G := by
  obtain ⟨W, _, hiso⟩ := h
  exact (isStarGraph_iff_exists_iso_completeBipartiteGraph G).mpr ⟨W, hiso⟩

/-- Every star graph is acyclic. -/
theorem isStarGraph_isAcyclic {V : Type*} {G : SimpleGraph V}
    (h : IsStarGraph G) : G.IsAcyclic := by
  obtain ⟨c, rfl⟩ := h
  exact SimpleGraph.isAcyclic_starGraph c

/-- Every star graph has extended girth `⊤`. -/
theorem isStarGraph_egirth_eq_top {V : Type*} {G : SimpleGraph V}
    (h : IsStarGraph G) : G.egirth = ⊤ :=
  SimpleGraph.egirth_eq_top.mpr (isStarGraph_isAcyclic h)

private lemma exists_pair_of_card_eq_two {V : Type*} [Fintype V] (hcard : Fintype.card V = 2) :
    ∃ u v : V, u ≠ v ∧ ∀ x : V, x = u ∨ x = v := by
  classical
  obtain ⟨u, v, huv⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card V)
  refine ⟨u, v, huv, fun x ↦ ?_⟩
  by_contra! hne
  have h3 : 3 ≤ ({x, u, v} : Finset V).card := by
    rw [Finset.card_insert_of_notMem (by simp [hne]), Finset.card_pair huv]
  exact absurd (h3.trans (Finset.card_le_univ _)) (by omega)

/-- A simple graph satisfies `IsStarTwoGraph` iff it is the complete graph on `2` vertices. -/
theorem isStarTwoGraph_iff {V : Type u} (G : SimpleGraph V) :
    IsStarTwoGraph G ↔ ENat.card V = 2 ∧ G = ⊤ := by
  classical
  constructor
  · rintro ⟨e⟩
    have hcard : ENat.card V = ENat.card (Unit ⊕ ULift.{u} Unit) := ENat.card_congr e.toEquiv
    have h2 : ENat.card (Unit ⊕ ULift.{u} Unit) = 2 := by
      rw [ENat.card_eq_coe_fintype_card]
      rfl
    refine ⟨hcard.trans h2, ?_⟩
    ext u v
    rw [← e.map_rel_iff, SimpleGraph.top_adj]
    rcases hu : e u with ⟨⟩ | ⟨⟨⟩⟩ <;> rcases hv : e v with ⟨⟩ | ⟨⟨⟩⟩
    · simp [e.injective (hu.trans hv.symm)]
    · have huv : u ≠ v := fun h ↦ by subst h; rw [hu] at hv; cases hv
      simp [huv]
    · have huv : u ≠ v := fun h ↦ by subst h; rw [hu] at hv; cases hv
      simp [huv]
    · simp [e.injective (hu.trans hv.symm)]
  · rintro ⟨hcard, rfl⟩
    have hfin : Finite V := by
      rw [← ENat.card_lt_top, hcard]
      exact Batteries.compareOfLessAndEq_eq_lt.mp rfl
    let : Fintype V := Fintype.ofFinite V
    have hncard : Fintype.card V = 2 := by
      have := ENat.card_eq_coe_fintype_card (α := V)
      rw [hcard] at this
      exact Nat.cast_injective (R := ℕ∞) this.symm
    obtain ⟨u, v, huv, huniv⟩ := exists_pair_of_card_eq_two hncard
    refine ⟨{ toFun := fun x ↦ if x = u then Sum.inl () else Sum.inr (ULift.up ())
              invFun := Sum.elim (fun _ ↦ u) (fun _ ↦ v)
              left_inv := fun x ↦ by
                rcases huniv x with rfl | rfl
                · simp
                · simp [huv.symm]
              right_inv := fun x ↦ by
                rcases x with ⟨⟩ | ⟨⟨⟩⟩
                · simp
                · simp [huv.symm]
              map_rel_iff' := fun {a b} ↦ by
                rcases huniv a with rfl | rfl <;> rcases huniv b with rfl | rfl <;>
                  simp [huv, huv.symm] }⟩

/-- A simple graph satisfies `IsStarInfGraph` iff its vertex type is infinite and it is a star
graph. -/
theorem isStarInfGraph_iff {V : Type u} (G : SimpleGraph V) :
    IsStarInfGraph G ↔ Infinite V ∧ IsStarGraph G := by
  constructor
  · rintro ⟨W, hinf, ⟨e⟩⟩
    have hinfV : Infinite V := Equiv.infinite_iff e.toEquiv |>.mpr inferInstance
    exact ⟨hinfV, isStarGraph_of_isStarInfGraph ⟨W, hinf, ⟨e⟩⟩⟩
  · rintro ⟨hinfV, hstar⟩
    obtain ⟨W, ⟨e⟩⟩ := (isStarGraph_iff_exists_iso_completeBipartiteGraph G).mp hstar
    have hinfV' : Infinite (Unit ⊕ W) := Equiv.infinite_iff e.toEquiv.symm |>.mpr hinfV
    have hinfW' : Infinite W := by
      by_contra hnot
      rw [not_infinite_iff_finite] at hnot
      exact (not_finite_iff_infinite.mpr hinfV')
        (Finite.of_equiv (Option W)
          ⟨fun | none => Sum.inl () | some w => Sum.inr w,
           fun | Sum.inl _ => none | Sum.inr w => some w,
           fun | none => rfl | some _ => rfl,
           fun | Sum.inl () => rfl | Sum.inr _ => rfl⟩)
    exact ⟨W, hinfW', ⟨e⟩⟩

/-- Every star graph on a nontrivial vertex type is either `K_{1, 1}`, a finite star `K_{1, n}`
with `2 ≤ n`, or an infinite star `K_{1, ∞}`. -/
theorem isStarGraph_dichotomy {V : Type u} [Nontrivial V] {G : SimpleGraph V}
    (h : IsStarGraph G) :
    IsStarTwoGraph G ∨
      (∃ n : ℕ, 2 ≤ n ∧ Nonempty (G ≃g completeBipartiteGraph Unit (ULift.{u} (Fin n)))) ∨
      IsStarInfGraph G := by
  classical
  by_cases hinf : Infinite V
  · exact Or.inr (Or.inr ((isStarInfGraph_iff G).mpr ⟨hinf, h⟩))
  · rw [not_infinite_iff_finite] at hinf
    let : Fintype V := Fintype.ofFinite V
    obtain ⟨c, rfl⟩ := h
    have hcard : 2 ≤ Fintype.card V := Fintype.one_lt_card
    by_cases h2 : Fintype.card V = 2
    · left
      rw [isStarTwoGraph_iff]
      refine ⟨by rw [ENat.card_eq_coe_fintype_card, h2]; rfl, ?_⟩
      ext u v
      rw [SimpleGraph.starGraph_adj, SimpleGraph.top_adj]
      refine ⟨fun h ↦ h.1, fun huv ↦ ⟨huv, ?_⟩⟩
      obtain ⟨a, b, hab, huniv⟩ := exists_pair_of_card_eq_two h2
      rcases huniv c with rfl | rfl <;> rcases huniv u with rfl | rfl <;>
        rcases huniv v with rfl | rfl <;> simp_all
    · right; left
      have h3 : 3 ≤ Fintype.card V := by omega
      refine ⟨Fintype.card V - 1, by omega, ⟨?_⟩⟩
      have hcardW : Fintype.card {v : V // v ≠ c} = Fintype.card V - 1 := by
        rw [Fintype.card_subtype_compl]
        simp
      let eqW : {v : V // v ≠ c} ≃ ULift.{u} (Fin (Fintype.card V - 1)) :=
        (Fintype.equivFinOfCardEq hcardW).trans Equiv.ulift.symm
      exact
        { toFun := fun v ↦ if hv : v = c then Sum.inl () else Sum.inr (eqW ⟨v, hv⟩)
          invFun := Sum.elim (fun _ ↦ c) (fun i ↦ (eqW.symm i).1)
          left_inv := fun v ↦ by
            by_cases hv : v = c
            · simp [hv]
            · simp [hv]
          right_inv := fun x ↦ by
            rcases x with ⟨⟩ | i
            · simp
            · simp [(eqW.symm i).2]
          map_rel_iff' := by
            intro u v
            rw [SimpleGraph.starGraph_adj]
            by_cases hu : u = c <;> by_cases hv : v = c
            · subst hu hv; simp
            · subst hu; simp [hv, Ne.symm hv]
            · subst hv; simp [hu]
            · simp [hu, hv] }

/-- A graph on at least `3` vertices is not isomorphic to `K_{1, 1}`. -/
theorem isStarGraph_not_isStarTwoGraph_of_three_le_card {V : Type*} {G : SimpleGraph V}
    (hcard : 3 ≤ ENat.card V) : ¬ IsStarTwoGraph G := by
  rw [isStarTwoGraph_iff]
  rintro ⟨h2, _⟩
  rw [h2] at hcard
  exact absurd hcard (by decide)

/-- A graph on a finite vertex type is not isomorphic to `K_{1, ∞}`. -/
theorem isStarGraph_not_isStarInfGraph_of_finite {V : Type*} [Finite V] {G : SimpleGraph V} :
    ¬ IsStarInfGraph G := by
  rw [isStarInfGraph_iff]
  rintro ⟨hinf, _⟩
  exact not_finite V

private lemma walk_parity_of_coloring_fin2 {V : Type*} {G : SimpleGraph V}
    (col : G.Coloring (Fin 2)) {u v : V} (w : G.Walk u v) :
    (col u = col v → Even w.length) ∧ (col u ≠ col v → Odd w.length) := by
  induction w with
  | nil =>
    exact ⟨fun _ ↦ ⟨0, rfl⟩, fun h ↦ absurd rfl h⟩
  | @cons a b c hadj w ih =>
    have hne : col a ≠ col b := col.valid hadj
    rw [SimpleGraph.Walk.length_cons]
    constructor
    · intro hac
      have hbc : col b ≠ col c := fun h ↦ hne (hac.trans h.symm)
      obtain ⟨k, hk⟩ := ih.2 hbc
      exact ⟨k + 1, by omega⟩
    · intro hac
      have hbc : col b = col c := by
        rcases Fin.exists_fin_two.mp ⟨col a, rfl⟩ with ha | ha <;>
          rcases Fin.exists_fin_two.mp ⟨col b, rfl⟩ with hb | hb <;>
          rcases Fin.exists_fin_two.mp ⟨col c, rfl⟩ with hc | hc <;>
          omega
      obtain ⟨k, hk⟩ := ih.1 hbc
      exact ⟨k, by omega⟩

/-- Every complete bipartite graph `K_{m, n}` (`m, n ≥ 2`) is bipartite. -/
theorem isCompleteBipartiteTwoGe_isBipartite {V : Type*} {G : SimpleGraph V}
    (h : IsCompleteBipartiteTwoGe G) : G.IsBipartite := by
  obtain ⟨A, B, _, _, ⟨e⟩⟩ := h
  refine ⟨⟨fun v ↦ (e v).elim (fun _ ↦ 0) (fun _ ↦ 1), fun {u v} huv ↦ ?_⟩⟩
  rw [← e.map_rel_iff, completeBipartiteGraph_adj] at huv
  rcases huv with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
    rcases hu' : e u with a | b <;> rcases hv' : e v with a' | b' <;>
    simp_all

/-- Every complete bipartite graph `K_{m, n}` with `m, n ≥ 2` has extended girth `4`. -/
theorem isCompleteBipartiteTwoGe_egirth_eq_four {V : Type*} {G : SimpleGraph V}
    (h : IsCompleteBipartiteTwoGe G) : G.egirth = 4 := by
  classical
  obtain ⟨A, B, hA, hB, ⟨e⟩⟩ := h
  obtain ⟨col⟩ := isCompleteBipartiteTwoGe_isBipartite ⟨A, B, hA, hB, ⟨e⟩⟩
  obtain ⟨sA, hsA⟩ := Cardinal.exists_finset_eq_card <| Cardinal.ofNat_le_toENat.mp hA
  obtain ⟨a₁, a₂, ha, _⟩ := Finset.card_eq_two.mp hsA.symm
  obtain ⟨sB, hsB⟩ := Cardinal.exists_finset_eq_card <| Cardinal.ofNat_le_toENat.mp hB
  obtain ⟨b₁, b₂, hb, _⟩ := Finset.card_eq_two.mp hsB.symm
  let v₀ : V := e.symm (Sum.inl a₁)
  let v₁ : V := e.symm (Sum.inr b₁)
  let v₂ : V := e.symm (Sum.inl a₂)
  let v₃ : V := e.symm (Sum.inr b₂)
  have h01 : G.Adj v₀ v₁ := e.symm.map_rel_iff.mpr (by simp)
  have h12 : G.Adj v₁ v₂ := e.symm.map_rel_iff.mpr (by simp)
  have h23 : G.Adj v₂ v₃ := e.symm.map_rel_iff.mpr (by simp)
  have h30 : G.Adj v₃ v₀ := e.symm.map_rel_iff.mpr (by simp)
  let w : G.Walk v₀ v₀ := .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have h02 : v₀ ≠ v₂ := fun h ↦ ha (by simpa [v₀, v₂] using e.symm.injective h)
  have h13 : v₁ ≠ v₃ := fun h ↦ hb (by simpa [v₁, v₃] using e.symm.injective h)
  have h01' : v₀ ≠ v₁ := h01.ne
  have h03' : v₀ ≠ v₃ := h30.ne'
  have h12' : v₁ ≠ v₂ := h12.ne
  have h23' : v₂ ≠ v₃ := h23.ne
  have e_ne : ∀ (a b c d : V), a ≠ c → a ≠ d → s(a, b) ≠ s(c, d) :=
    fun a b c d hac had hmem ↦ (Sym2.mem_iff.mp (hmem ▸ Sym2.mem_mk_left a b)).elim hac had
  have hcyc : w.IsCycle := by
    refine
      { edges_nodup := ?_
        ne_nil := by simp [w]
        support_nodup := ?_ }
    · dsimp [w]
      rw [List.nodup_cons, List.nodup_cons, List.nodup_cons]
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_singleton, and_true]
      exact ⟨⟨e_ne v₀ v₁ v₁ v₂ h01' h02, e_ne v₀ v₁ v₂ v₃ h02 h03',
        fun h ↦ e_ne v₁ v₀ v₃ v₀ h13 h01'.symm (Sym2.eq_swap.trans h)⟩,
        ⟨e_ne v₁ v₂ v₂ v₃ h12' h13, e_ne v₁ v₂ v₃ v₀ h13 h01'.symm⟩,
        e_ne v₂ v₃ v₃ v₀ h23' h02.symm⟩
    · simp [w, h12', h13, h01'.symm, h23', h02.symm, h03'.symm]
  refine le_antisymm (hcyc.egirth_le_length.trans_eq (by simp [w])) ?_
  rw [SimpleGraph.le_egirth]
  intro u c hc
  by_contra! hlt
  have h3 : 3 ≤ c.length := hc.three_le_length
  have hlen3 : c.length = 3 := by
    have : c.length < 4 := ENat.natCast_lt_natCast.mp hlt
    omega
  obtain ⟨k, hk⟩ := (walk_parity_of_coloring_fin2 col c).1 rfl
  omega

/-- Every graph isomorphic to the `4`-cycle `C_4` has extended girth `4`. -/
theorem isCycleFour_egirth_eq_four {V : Type*} {G : SimpleGraph V}
    (h : IsCycleFour G) : G.egirth = 4 := by
  obtain ⟨e⟩ := h
  rw [e.egirth_eq]
  have h01 : (SimpleGraph.cycleGraph 4).Adj 0 1 := by decide
  have h12 : (SimpleGraph.cycleGraph 4).Adj 1 2 := by decide
  have h23 : (SimpleGraph.cycleGraph 4).Adj 2 3 := by decide
  have h30 : (SimpleGraph.cycleGraph 4).Adj 3 0 := by decide
  let w : (SimpleGraph.cycleGraph 4).Walk 0 0 :=
    .cons h01 (.cons h12 (.cons h23 (.cons h30 .nil)))
  have hed : w.edges.Nodup := by dsimp [w]; decide
  have hsup : w.support.tail.Nodup := by dsimp [w]; decide
  have hcyc : w.IsCycle :=
    { edges_nodup := hed
      ne_nil := by simp [w]
      support_nodup := hsup }
  refine le_antisymm (hcyc.egirth_le_length.trans_eq (by simp [w])) ?_
  rw [SimpleGraph.le_egirth]
  intro u c hc
  have h3 : 3 ≤ c.length := hc.three_le_length
  by_contra! hlt
  have hlen3 : c.length = 3 := by
    have : c.length < 4 := ENat.natCast_lt_natCast.mp hlt
    omega
  let col : (SimpleGraph.cycleGraph 4).Coloring (Fin 2) :=
    SimpleGraph.Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)
  obtain ⟨k, hk⟩ := (walk_parity_of_coloring_fin2 col c).1 rfl
  omega

/-- Every graph isomorphic to the `4`-path `P_4` is acyclic. -/
theorem isPathFour_isAcyclic {V : Type*} {G : SimpleGraph V}
    (h : IsPathFour G) : G.IsAcyclic := by
  obtain ⟨e⟩ := h
  rw [e.isAcyclic_iff]
  intro u w hw
  have h3 : 3 ≤ w.length := hw.three_le_length
  have hnodup : w.support.tail.Nodup := hw.support_nodup
  have hcard : w.support.tail.length ≤ Fintype.card (Fin 4) := hnodup.length_le_card
  have htail : w.support.tail.length = w.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support, Nat.add_sub_cancel]
  simp only [Fintype.card_fin] at hcard
  have hlen : w.length = 3 ∨ w.length = 4 := by omega
  rcases hlen with hlen3 | hlen4
  · let col : (SimpleGraph.pathGraph 4).Coloring (Fin 2) :=
      SimpleGraph.Coloring.mk (fun i : Fin 4 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩) (by decide)
    obtain ⟨k, hk⟩ := (walk_parity_of_coloring_fin2 col w).1 rfl
    omega
  · have hmem : ∀ x : Fin 4, x ∈ w.support.tail := by
      have hsub : w.support.tail.toFinset = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [List.toFinset_card_of_nodup hnodup, htail, hlen4, Fintype.card_fin]
      intro x
      rw [← List.mem_toFinset, hsub]
      exact Finset.mem_univ x
    have hadj0 : ∀ x : Fin 4, (SimpleGraph.pathGraph 4).Adj 0 x → x = 1 := by decide
    have hadj0' : ∀ x : Fin 4, (SimpleGraph.pathGraph 4).Adj x 0 → x = 1 := by decide
    rcases w with _ | ⟨h01, _ | ⟨h12, _ | ⟨h23, _ | ⟨h30, w4⟩⟩⟩⟩ <;> simp at hlen4
    rcases w4 with _ | ⟨_, _⟩
    · simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.mem_cons, List.not_mem_nil, or_false] at hmem
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.tail_cons,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
        and_true] at hnodup
      rcases hmem 0 with h0 | h0 | h0 | h0
      · rw [← h0] at h01 h12
        exact hnodup.2.1.2 ((hadj0 _ h12).trans (hadj0' _ h01).symm)
      · rw [← h0] at h12 h23
        exact hnodup.1.2.1 ((hadj0' _ h12).trans (hadj0 _ h23).symm)
      · rw [← h0] at h23 h30
        exact hnodup.2.1.2 ((hadj0' _ h23).trans (hadj0 _ h30).symm)
      · rw [← h0] at h01 h30
        exact hnodup.1.2.1 ((hadj0 _ h01).trans (hadj0' _ h30).symm)
    · simp at hlen4

end GraphPredicates

section RingPredicates

/-- A commutative ring `R` is indecomposable iff it is nontrivial and its only idempotents are
`0` and `1`. -/
def IsIndecomposableRing (R : Type*) [CommRing R] : Prop :=
  Nontrivial R ∧ ∀ e : R, IsIdempotentElem e → e = 0 ∨ e = 1

/-- A commutative ring `S` has a unique nonzero proper ideal (`∃! I : Ideal S, I ≠ ⊥ ∧ I ≠ ⊤`). -/
def HasUniqueNonzeroProperIdeal (S : Type*) [CommRing S] : Prop :=
  ∃! I : Ideal S, I ≠ ⊥ ∧ I ≠ ⊤

/-- The set of zero divisors `Z(R)` forms an ideal of `R`. -/
def IsZeroDivisorIdeal (R : Type*) [CommRing R] : Prop :=
  ∃ I : Ideal R, (I : Set R) = zeroDivisors R

/-- `RingEquiv` from `R` to `R ⧸ Ideal.span {1 - e} × R ⧸ Ideal.span {e}` induced by an
idempotent element `e : R`. -/
noncomputable def ringEquivProdOfIsIdempotentElem {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) :
    R ≃+* (R ⧸ Ideal.span {1 - e}) × (R ⧸ Ideal.span {e}) :=
  have hcop : IsCoprime (Ideal.span {1 - e}) (Ideal.span {e}) :=
    Ideal.isCoprime_iff_exists.mpr
      ⟨1 - e, Ideal.subset_span rfl, e, Ideal.subset_span rfl, sub_add_cancel 1 e⟩
  have hinf : Ideal.span {1 - e} ⊓ Ideal.span {e} = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Ideal.mem_inf, Ideal.mem_span_singleton, Ideal.mem_span_singleton] at hx
    obtain ⟨⟨a, rfl⟩, ⟨b, hb⟩⟩ := hx
    have h1 : (1 - e) * e = 0 := by
      rw [sub_mul, one_mul, he.eq, sub_self]
    have h2 : (1 - e) * a = (1 - e) * a * (1 - e) + (1 - e) * a * e := by
      rw [← mul_add, sub_add_cancel, mul_one]
    have h3 : (1 - e) * a * (1 - e) = 0 := by
      calc (1 - e) * a * (1 - e) = (e * b) * (1 - e) := by rw [hb]
        _ = b * ((1 - e) * e) := by ring
        _ = 0 := by rw [h1, mul_zero]
    have h4 : (1 - e) * a * e = 0 := by
      calc (1 - e) * a * e = a * ((1 - e) * e) := by ring
        _ = 0 := by rw [h1, mul_zero]
    rw [h2, h3, h4, add_zero, Ideal.mem_bot]
  (RingEquiv.quotientBot R).symm.trans
    ((Ideal.quotEquivOfEq hinf).symm.trans
      (Ideal.quotientInfEquivQuotientProd (Ideal.span {1 - e}) (Ideal.span {e}) hcop))

/-- If `e : R` is a nonzero idempotent, then `R ⧸ Ideal.span {1 - e}` is nontrivial. -/
theorem quotient_span_one_sub_nontrivial_of_isIdempotentElem {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (he0 : e ≠ 0) : Nontrivial (R ⧸ Ideal.span {1 - e}) := by
  rw [Ideal.Quotient.nontrivial_iff]
  intro htop
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at htop
  obtain ⟨a, ha⟩ := htop
  apply he0
  calc e = e * 1 := (mul_one e).symm
    _ = e * ((1 - e) * a) := by rw [← ha]
    _ = (e - e * e) * a := by ring
    _ = 0 := by rw [he.eq, sub_self, zero_mul]

/-- If `e : R` is an idempotent distinct from `1`, then `R ⧸ Ideal.span {e}` is nontrivial. -/
theorem quotient_span_nontrivial_of_isIdempotentElem {R : Type*} [CommRing R] {e : R}
    (he : IsIdempotentElem e) (he1 : e ≠ 1) : Nontrivial (R ⧸ Ideal.span {e}) := by
  have he' : IsIdempotentElem (1 - e) := by
    rw [IsIdempotentElem]
    calc (1 - e) * (1 - e) = 1 - 2 * e + e * e := by ring
      _ = 1 - 2 * e + e := by rw [he.eq]
      _ = 1 - e := by ring
  have he0 : 1 - e ≠ 0 := sub_ne_zero.mpr he1.symm
  have h1 : 1 - (1 - e) = e := sub_sub_cancel 1 e
  simpa [h1] using quotient_span_one_sub_nontrivial_of_isIdempotentElem he' he0

/-- A nontrivial commutative ring is indecomposable iff it is not isomorphic to a direct product
of two nontrivial commutative rings. -/
theorem isIndecomposableRing_iff_not_exists_ringEquiv_prod {R : Type u} [CommRing R]
    [Nontrivial R] :
    IsIndecomposableRing R ↔
      ¬ ∃ (R₁ R₂ : Type u) (_ : CommRing R₁) (_ : CommRing R₂),
        Nontrivial R₁ ∧ Nontrivial R₂ ∧ Nonempty (R ≃+* R₁ × R₂) := by
  constructor
  · rintro ⟨_, hind⟩ ⟨R₁, R₂, _, _, _, _, ⟨e⟩⟩
    let idem : R := e.symm (1, 0)
    have hidem : IsIdempotentElem idem := by
      rw [IsIdempotentElem, ← map_mul]
      simp [idem]
    rcases hind idem hidem with h0 | h1
    · have : (1 : R₁) = 0 := by
        have := congrArg Prod.fst (e.apply_symm_apply (1, 0))
        simp [idem, h0] at this
      exact one_ne_zero this
    · have : (0 : R₂) = 1 := by
        have := congrArg Prod.snd (e.apply_symm_apply (1, 0))
        simp [idem, h1] at this
      exact zero_ne_one this
  · intro hnot
    refine ⟨inferInstance, fun e he ↦ ?_⟩
    by_contra! hne
    obtain ⟨he0, he1⟩ := hne
    have hnt1 := quotient_span_one_sub_nontrivial_of_isIdempotentElem he he0
    have hnt2 := quotient_span_nontrivial_of_isIdempotentElem he he1
    exact hnot ⟨R ⧸ Ideal.span {1 - e}, R ⧸ Ideal.span {e}, inferInstance, inferInstance,
      hnt1, hnt2, ⟨ringEquivProdOfIsIdempotentElem he⟩⟩

/-- A nontrivial commutative ring with no nonzero proper ideals is a field. -/
theorem isField_of_no_nonzero_proper_ideals {F : Type*} [CommRing F] [Nontrivial F]
    (h : ∀ I : Ideal F, I = ⊥ ∨ I = ⊤) : IsField F := by
  refine
    { exists_pair_ne := exists_pair_ne F
      mul_comm := mul_comm
      mul_inv_cancel := fun {a} ha ↦ ?_ }
  have hspan0 : Ideal.span {a} ≠ ⊥ := by simpa using ha
  have hspantop : Ideal.span {a} = ⊤ := (h (Ideal.span {a})).resolve_left hspan0
  rw [Ideal.eq_top_iff_one, Ideal.mem_span_singleton] at hspantop
  obtain ⟨b, hb⟩ := hspantop
  exact ⟨b, hb.symm⟩

/-- Every commutative ring having a unique nonzero proper ideal is nontrivial. -/
theorem hasUniqueNonzeroProperIdeal_nontrivial {S : Type*} [CommRing S]
    (hS : HasUniqueNonzeroProperIdeal S) : Nontrivial S := by
  obtain ⟨I, ⟨_, hItop⟩, _⟩ := hS
  exact ⟨⟨0, 1, fun h01 ↦ hItop ((Ideal.eq_top_iff_one I).mpr (h01 ▸ I.zero_mem))⟩⟩

/-- If `S` has a unique nonzero proper ideal `I`, then `I * I = ⊥` and `I.annihilator = I`. -/
theorem hasUniqueNonzeroProperIdeal_sq_eq_bot {S : Type*} [CommRing S]
    (hS : HasUniqueNonzeroProperIdeal S) :
    ∃! I : Ideal S, I ≠ ⊥ ∧ I ≠ ⊤ ∧ I * I = ⊥ ∧ I.annihilator = I := by
  obtain ⟨I, ⟨hI0, hItop⟩, huniq⟩ := hS
  have hII : I * I = ⊥ := by
    by_contra hII0
    have hIItop : I * I ≠ ⊤ := fun htop ↦
      hItop (top_unique (htop ▸ Ideal.mul_le_left))
    have hIIeq : I * I = I := huniq (I * I) ⟨hII0, hIItop⟩
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hI0
    have hxII : x ∈ I * I := hIIeq.symm ▸ hx
    have hspanx : Ideal.span {x} = I := by
      refine huniq (Ideal.span {x}) ⟨by simpa using hx0, fun htop ↦ ?_⟩
      exact hItop (top_unique (htop ▸ Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx)))
    have hxsq : x ∈ Ideal.span {x ^ 2} := by
      have hmul : Ideal.span {x} * Ideal.span {x} = Ideal.span {x ^ 2} := by
        rw [Ideal.span_singleton_mul_span_singleton, sq]
      rw [← hmul, hspanx]
      exact hxII
    rw [Ideal.mem_span_singleton] at hxsq
    obtain ⟨r, hr⟩ := hxsq
    have hrx : (1 - r * x) * x = 0 := by
      calc (1 - r * x) * x = x - x ^ 2 * r := by ring
        _ = 0 := by rw [← hr, sub_self]
    have hunit : IsUnit (1 - r * x) := by
      rw [← Ideal.span_singleton_eq_top]
      by_contra hntop
      have hleI : Ideal.span {1 - r * x} ≤ I := by
        by_cases hbot : Ideal.span {1 - r * x} = ⊥
        · rw [hbot]; exact bot_le
        · rw [huniq (Ideal.span {1 - r * x}) ⟨hbot, hntop⟩]
      have h1mem : (1 : S) ∈ I := by
        have hsub : 1 - r * x ∈ I := hleI (Ideal.mem_span_singleton_self _)
        have hrxI : r * x ∈ I := I.mul_mem_left r hx
        simpa using I.add_mem hsub hrxI
      exact hItop (Ideal.eq_top_of_isUnit_mem I h1mem isUnit_one)
    exact hx0 (hunit.mul_right_eq_zero.mp hrx)
  have hann : I.annihilator = I := by
    have hann0 : I.annihilator ≠ ⊥ := by
      intro hbot
      apply hI0
      rw [eq_bot_iff]
      intro x hx
      rw [← hbot, Submodule.mem_annihilator]
      intro y hy
      rw [smul_eq_mul, ← Ideal.mem_bot, ← hII]
      exact Ideal.mul_mem_mul hx hy
    have hanntop : I.annihilator ≠ ⊤ := by
      intro htop
      apply hI0
      rw [eq_bot_iff]
      intro x hx
      have h1 : (1 : S) ∈ I.annihilator := htop ▸ Submodule.mem_top
      rw [Submodule.mem_annihilator] at h1
      have h1x : 1 * x = 0 := h1 x hx
      rw [one_mul] at h1x
      rw [Ideal.mem_bot]
      exact h1x
    exact huniq I.annihilator ⟨hann0, hanntop⟩
  exact ⟨I, ⟨hI0, hItop, hII, hann⟩, fun J ⟨hJ0, hJtop, _⟩ ↦ huniq J ⟨hJ0, hJtop⟩⟩

end RingPredicates

section RingEquivIso

/-- A ring isomorphism `e : R ≃+* S` commutes with ideal annihilators under `Ideal.map`. -/
theorem map_annihilator_eq {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) (I : Ideal R) :
    (I.map (e : R →+* S)).annihilator = I.annihilator.map (e : R →+* S) := by
  ext y
  rw [Submodule.mem_annihilator, Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
  constructor
  · intro hy
    refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
    rw [Submodule.mem_annihilator]
    intro x hx
    have h1 := hy (e x) (Ideal.mem_map_of_mem _ hx)
    rw [smul_eq_mul] at h1 ⊢
    apply e.injective
    rw [map_mul, e.apply_symm_apply, map_zero]
    exact h1
  · rintro ⟨r, hr, rfl⟩ z hz
    rw [Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    rw [Submodule.mem_annihilator] at hr
    have hrx : r * x = 0 := hr x hx
    rw [smul_eq_mul, ← map_mul, hrx, map_zero]

/-- A ring isomorphism `e : R ≃+* S` preserves and reflects membership in
`nonzeroAnnihilatingIdeals`. -/
theorem map_mem_nonzeroAnnihilatingIdeals_iff {R S : Type*} [CommRing R] [CommRing S]
    (e : R ≃+* S) {I : Ideal R} :
    I.map (e : R →+* S) ∈ nonzeroAnnihilatingIdeals S ↔ I ∈ nonzeroAnnihilatingIdeals R := by
  simp only [mem_nonzeroAnnihilatingIdeals_iff, map_annihilator_eq]
  have hinj : Function.Injective (Ideal.map (e : R →+* S)) := fun I₁ I₂ h ↦
    e.idealComapOrderIso.symm.injective
      ((e.idealComapOrderIso_symm_apply I₁).trans
        (h.trans (e.idealComapOrderIso_symm_apply I₂).symm))
  have hbot : (⊥ : Ideal R).map (e : R →+* S) = ⊥ := Ideal.map_bot
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun h ↦ h1 (by rw [h, hbot]), fun h ↦ h2 (by rw [h, hbot])⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun h ↦ h1 (hinj (h.trans hbot.symm)), fun h ↦ h2 (hinj (h.trans hbot.symm))⟩

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism `𝔸𝔾(R) ≃g 𝔸𝔾(S)`. -/
def ringEquivAnnihilatingIdealGraphIso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    annihilatingIdealGraph R ≃g annihilatingIdealGraph S where
  toFun I := ⟨I.1.map (e : R →+* S), (map_mem_nonzeroAnnihilatingIdeals_iff e).mpr I.2⟩
  invFun J := ⟨J.1.map (e.symm : S →+* R), (map_mem_nonzeroAnnihilatingIdeals_iff e.symm).mpr J.2⟩
  left_inv I := Subtype.ext (by simp)
  right_inv J := Subtype.ext (by simp [Ideal.map_map])
  map_rel_iff' {I J} := by
    change (annihilatingIdealGraph S).Adj ⟨I.1.map _, _⟩ ⟨J.1.map _, _⟩ ↔ _
    rw [annihilatingIdealGraph_adj_iff_val_ne, annihilatingIdealGraph_adj_iff_val_ne,
      ← Ideal.map_mul]
    have hinj : Function.Injective (Ideal.map (e : R →+* S)) := fun I₁ I₂ h ↦
      e.idealComapOrderIso.symm.injective
        ((e.idealComapOrderIso_symm_apply I₁).trans
          (h.trans (e.idealComapOrderIso_symm_apply I₂).symm))
    have hbot : (⊥ : Ideal R).map (e : R →+* S) = ⊥ := Ideal.map_bot
    constructor
    · rintro ⟨hne, hmul⟩
      refine ⟨fun h ↦ hne ?_, hinj (hmul.trans hbot.symm)⟩
      dsimp only
      rw [h]
    · rintro ⟨hne, hmul⟩
      exact ⟨fun h ↦ hne (hinj h), by rw [hmul, hbot]⟩

/-- A ring isomorphism `e : R ≃+* S` induces a graph isomorphism `A_I(R) ≃g A_I(S)`. -/
def ringEquivAnnihilatorIdealGraphIso {R S : Type*} [CommRing R] [CommRing S] (e : R ≃+* S) :
    annihilatorIdealGraph R ≃g annihilatorIdealGraph S where
  toFun I := ⟨I.1.map (e : R →+* S), (map_mem_nonzeroAnnihilatingIdeals_iff e).mpr I.2⟩
  invFun J := ⟨J.1.map (e.symm : S →+* R), (map_mem_nonzeroAnnihilatingIdeals_iff e.symm).mpr J.2⟩
  left_inv I := Subtype.ext (by simp)
  right_inv J := Subtype.ext (by simp [Ideal.map_map])
  map_rel_iff' {I J} := by
    change (annihilatorIdealGraph S).Adj ⟨I.1.map _, _⟩ ⟨J.1.map _, _⟩ ↔ _
    rw [annihilatorIdealGraph_adj_iff_val_ne, annihilatorIdealGraph_adj_iff_val_ne,
      ← Ideal.map_mul, map_annihilator_eq, map_annihilator_eq, map_annihilator_eq]
    have hinj : Function.Injective (Ideal.map (e : R →+* S)) := fun I₁ I₂ h ↦
      e.idealComapOrderIso.symm.injective
        ((e.idealComapOrderIso_symm_apply I₁).trans
          (h.trans (e.idealComapOrderIso_symm_apply I₂).symm))
    refine and_congr ⟨fun h heq ↦ h (by dsimp only; rw [heq]), fun h heq ↦ h (hinj heq)⟩ ?_
    have himg : ∀ K : Ideal R, ((K.map (e : R →+* S) : Ideal S) : Set S) = e '' (K : Set R) := by
      intro K
      ext y
      rw [SetLike.mem_coe, Ideal.mem_map_iff_of_surjective (e : R →+* S) e.surjective]
      rfl
    rw [himg, himg, himg, ← Set.image_union, e.injective.image_injective.ne_iff]

end RingEquivIso

end Papers.arxiv_1707_04697
