module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hadrian Andradi and Weng Kin Ho, "A Topological Scott Convergence Theorem", arXiv:1710.03115 (v2)
(LMCS Vol. 15, Issue 1, 2019, DOI: 10.23638/LMCS-15(1:29)2019),
https://arxiv.org/abs/1710.03115. Original paper copyright (c) 2017-2019 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.Order

/-!
# Nets, Net Convergence Relations, and Eventual Lower Bounds

This module formalizes Moore--Smith nets over nonempty upward-directed preordered types, net
convergence relations, the topology induced by a net convergence relation, topological net
convergence, Kelley's characterization of topological containment via net convergence, and
eventual lower bounds in preordered types.

## Main declarations

- `Papers.arxiv_1710_03115.Net`: universe-preserving nets in `X : Type u` indexed by nonempty
  upward-directed preordered types in `Type u`, with `Net.Eventually`, `Net.const`,
  `Net.constPUnit`, `Net.ofDirectedSet`, and `Net.IsSubnet`.
- `Papers.arxiv_1710_03115.SatisfiesConstants`, `Papers.arxiv_1710_03115.SatisfiesSubnets`:
  the constant-net and subnet axioms for net convergence relations.
- `Papers.arxiv_1710_03115.topConvergence`, `Papers.arxiv_1710_03115.inducedTopology`,
  `Papers.arxiv_1710_03115.IsTopologicalConvergence`: topological net convergence (and its
  equivalence to `Filter.Tendsto` along `Filter.atTop`), the topology induced by a net convergence
  relation, and topologicality of a net convergence relation (including preservation of constants
  and subnets).
- `Papers.arxiv_1710_03115.isOpen_subset_iff_topConvergence_le`,
  `Papers.arxiv_1710_03115.le_iff_topConvergence_le`,
  `Papers.arxiv_1710_03115.topConvergence_injective`,
  `Papers.arxiv_1710_03115.inducedTopology_topConvergence`: Kelley's characterization of
  topological containment and uniqueness of the inducing topology.
- `Papers.arxiv_1710_03115.eventualLowerBounds`: the lower set of eventual lower bounds of a net
  in a preordered type, together with subnet monotonicity, constant-net, directed-set, and finite
  upper-bound APIs.

## Source correspondence

- `arXiv:1710.03115v2` (`submission.tex`):
  - Section 2 (lines 234–258): `Net`, `Net.Eventually`, `Net.const`, `Net.constPUnit`,
    `Net.IsSubnet`, `SatisfiesConstants`, `SatisfiesSubnets`, `inducedTopology`, `topConvergence`,
    `IsTopologicalConvergence`, and Proposition 2.2
    (`isOpen_subset_iff_topConvergence_le`, `le_iff_topConvergence_le`,
    `topConvergence_injective`, `inducedTopology_topConvergence`).
  - Section 3 (line 267): `eventualLowerBounds` and `Net.ofDirectedSet`.
-/

public section

open Set Topology
open scoped Topology

universe u

namespace Papers.arxiv_1710_03115

/-- A net in `X` is a mapping from a nonempty upward-directed preordered type to `X`. -/
structure Net (X : Type u) : Type (u + 1) where
  /-- The index type of the net. -/
  Index : Type u
  /-- The preorder on the index type. -/
  preorder : Preorder Index
  /-- The index type is nonempty. -/
  nonempty : Nonempty Index
  /-- The index type is upward-directed. -/
  directed : @IsDirected Index preorder.le
  /-- The underlying map from the index type to `X`. -/
  toFun : Index → X

namespace Net

section Eventually

variable {X : Type u}

/-- A property `p` holds eventually along a net `n` if there exists an index `i₀` such that
`p (n.toFun i)` holds for all `i ≥ i₀`. -/
@[expose]
def Eventually (n : Net X) (p : X → Prop) : Prop :=
  ∃ i₀ : n.Index, ∀ i : n.Index, n.preorder.le i₀ i → p (n.toFun i)

/-- Definitional unfolding of `Net.Eventually`. -/
theorem eventually_def (n : Net X) (p : X → Prop) :
    n.Eventually p = ∃ i₀ : n.Index, ∀ i : n.Index, n.preorder.le i₀ i → p (n.toFun i) :=
  rfl

/-- Unfolding characterization of `Net.Eventually`. -/
@[simp, grind =]
theorem eventually_iff {n : Net X} {p : X → Prop} :
    n.Eventually p ↔ ∃ i₀ : n.Index, ∀ i : n.Index, n.preorder.le i₀ i → p (n.toFun i) :=
  Iff.rfl

/-- Pointwise implication preserves eventual truth along a net. -/
theorem Eventually.mono {n : Net X} {p q : X → Prop}
    (hp : n.Eventually p) (h : ∀ x, p x → q x) : n.Eventually q := by
  obtain ⟨i₀, hi₀⟩ := hp
  exact ⟨i₀, fun i hi ↦ h _ (hi₀ i hi)⟩

/-- Conjunction of two eventual properties holds eventually along a net. -/
theorem Eventually.and {n : Net X} {p q : X → Prop}
    (hp : n.Eventually p) (hq : n.Eventually q) : n.Eventually (fun x ↦ p x ∧ q x) := by
  let _ := n.preorder
  let _ := n.directed
  obtain ⟨i₁, hi₁⟩ := hp
  obtain ⟨i₂, hi₂⟩ := hq
  obtain ⟨i₀, h₁, h₂⟩ := directed_of (· ≤ ·) i₁ i₂
  exact ⟨i₀, fun i hi ↦ ⟨hi₁ i (h₁.trans hi), hi₂ i (h₂.trans hi)⟩⟩

/-- A constant proposition holds eventually along a net if and only if it holds. -/
theorem eventually_const {n : Net X} {p : Prop} : n.Eventually (fun _ ↦ p) ↔ p :=
  ⟨fun ⟨i₀, hi₀⟩ ↦ hi₀ i₀ (n.preorder.le_refl i₀),
   fun hp ↦ let ⟨i₀⟩ := n.nonempty; ⟨i₀, fun _ _ ↦ hp⟩⟩

/-- A finite family of eventual properties along a net holds eventually simultaneously. -/
theorem eventually_finset_forall {α : Type*} {n : Net X} {F : Finset α} {p : α → X → Prop}
    (h : ∀ a ∈ F, n.Eventually (p a)) : n.Eventually (fun x ↦ ∀ a ∈ F, p a x) := by
  classical
  induction F using Finset.induction with
  | empty =>
    exact let ⟨i₀⟩ := n.nonempty; ⟨i₀, fun _ _ _ ha ↦ absurd ha (Finset.notMem_empty _)⟩
  | insert a s _ ih =>
    have hpa : n.Eventually (p a) := h a (Finset.mem_insert_self a s)
    have hps : n.Eventually (fun x ↦ ∀ b ∈ s, p b x) :=
      ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)
    exact (hpa.and hps).mono fun x ⟨hax, hsx⟩ b hb ↦ by
      rcases Finset.mem_insert.mp hb with rfl | hbs
      · exact hax
      · exact hsx b hbs

end Eventually

section Const

variable {X : Type u}

/-- The constant net with value `x` indexed by a nonempty upward-directed preordered type `I`. -/
@[expose]
def const (x : X) (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I] : Net X where
  Index := I
  preorder := inferInstance
  nonempty := inferInstance
  directed := inferInstance
  toFun := fun _ ↦ x

/-- The index type of a constant net `Net.const x I` is `I`. -/
@[simp]
theorem const_index (x : X) (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    (const x I).Index = I :=
  rfl

/-- Every term of a constant net `Net.const x I` equals `x`. -/
@[simp]
theorem const_toFun (x : X) (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I] (i : I) :
    (const x I).toFun i = x :=
  rfl

/-- A property holds eventually along a constant net `Net.const x I` iff it holds at `x`. -/
@[simp high]
theorem eventually_const_iff {x : X} {I : Type u} [Preorder I] [Nonempty I] [IsDirectedOrder I]
    {p : X → Prop} : (const x I).Eventually p ↔ p x := by
  exact ⟨fun ⟨i₀, hi₀⟩ ↦ hi₀ i₀ ((const x I).preorder.le_refl i₀),
    fun hx ↦ let ⟨i₀⟩ := ‹Nonempty I›; ⟨i₀, fun _ _ ↦ hx⟩⟩

/-- The constant net with value `x` indexed by `PUnit.{u + 1}`. -/
@[expose]
def constPUnit (x : X) : Net X :=
  const x PUnit.{u + 1}

/-- Definitional unfolding of `Net.constPUnit`. -/
theorem constPUnit_def (x : X) : constPUnit x = const x PUnit.{u + 1} :=
  rfl

/-- The index type of `Net.constPUnit x` is `PUnit.{u + 1}`. -/
@[simp]
theorem constPUnit_index (x : X) : (constPUnit x).Index = PUnit.{u + 1} :=
  rfl

/-- Every term of `Net.constPUnit x` equals `x`. -/
@[simp]
theorem constPUnit_toFun (x : X) (i : PUnit.{u + 1}) : (constPUnit x).toFun i = x :=
  rfl

/-- A property holds eventually along `Net.constPUnit x` iff it holds at `x`. -/
@[simp high]
theorem eventually_constPUnit_iff {x : X} {p : X → Prop} :
    (constPUnit x).Eventually p ↔ p x :=
  eventually_const_iff

end Const

section DirectedSet

/-- The net associated to a nonempty upward-directed subset `D` of a preordered type `P`, indexed
by `D` with the subtype preorder and taking values via `Subtype.val`. -/
@[expose]
def ofDirectedSet {P : Type u} [Preorder P] (D : Set P) (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) : Net P where
  Index := D
  preorder := inferInstance
  nonempty := hne.to_subtype
  directed := hdir.isDirectedOrder
  toFun := Subtype.val

/-- The index type of `Net.ofDirectedSet D hne hdir` is `D`. -/
@[simp]
theorem ofDirectedSet_index {P : Type u} [Preorder P] (D : Set P) (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    (ofDirectedSet D hne hdir).Index = D :=
  rfl

/-- Evaluation of `Net.ofDirectedSet D hne hdir` at `i : D` is `i.1`. -/
@[simp]
theorem ofDirectedSet_toFun {P : Type u} [Preorder P] (D : Set P) (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) (i : D) :
    (ofDirectedSet D hne hdir).toFun i = i.1 :=
  rfl

/-- A property holds eventually along `Net.ofDirectedSet D hne hdir` iff there exists `x ∈ D` such
that it holds for all `y ∈ D` with `x ≤ y`. -/
theorem eventually_ofDirectedSet_iff {P : Type u} [Preorder P] {D : Set P} {hne : D.Nonempty}
    {hdir : DirectedOn (· ≤ ·) D} {p : P → Prop} :
    (ofDirectedSet D hne hdir).Eventually p ↔ ∃ x ∈ D, ∀ y ∈ D, x ≤ y → p y := by
  constructor
  · rintro ⟨⟨x, hx⟩, h⟩
    exact ⟨x, hx, fun y hy hxy ↦ h ⟨y, hy⟩ hxy⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨⟨x, hx⟩, fun ⟨y, hy⟩ hxy ↦ h y hy hxy⟩

end DirectedSet

section Subnet

variable {X : Type u}

/-- A net `n'` is a subnet of `n` if there is a map `g : n'.Index → n.Index` such that
`n'.toFun j = n.toFun (g j)` for all `j`, and for every `i : n.Index` there exists `j' : n'.Index`
such that `i ≤ g j` whenever `j' ≤ j`. -/
@[expose]
def IsSubnet (n' n : Net X) : Prop :=
  ∃ g : n'.Index → n.Index,
    (∀ j, n'.toFun j = n.toFun (g j)) ∧
      ∀ i : n.Index, ∃ j' : n'.Index, ∀ j : n'.Index, n'.preorder.le j' j → n.preorder.le i (g j)

/-- Definitional unfolding of `Net.IsSubnet`. -/
theorem isSubnet_def (n' n : Net X) :
    n'.IsSubnet n =
      (∃ g : n'.Index → n.Index,
        (∀ j, n'.toFun j = n.toFun (g j)) ∧
          ∀ i : n.Index, ∃ j' : n'.Index,
            ∀ j : n'.Index, n'.preorder.le j' j → n.preorder.le i (g j)) :=
  rfl

/-- Unfolding characterization of `Net.IsSubnet`. -/
@[grind =]
theorem isSubnet_iff {n' n : Net X} :
    n'.IsSubnet n ↔
      ∃ g : n'.Index → n.Index,
        (∀ j, n'.toFun j = n.toFun (g j)) ∧
          ∀ i : n.Index, ∃ j' : n'.Index,
            ∀ j : n'.Index, n'.preorder.le j' j → n.preorder.le i (g j) :=
  Iff.rfl

/-- Every net is a subnet of itself. -/
theorem IsSubnet.refl (n : Net X) : n.IsSubnet n :=
  ⟨id, fun _ ↦ rfl, fun i ↦ ⟨i, fun _ h ↦ h⟩⟩

/-- The subnet relation is transitive. -/
theorem IsSubnet.trans {n'' n' n : Net X} (h₁ : n''.IsSubnet n') (h₂ : n'.IsSubnet n) :
    n''.IsSubnet n := by
  obtain ⟨g₁, hcomp₁, hcof₁⟩ := h₁
  obtain ⟨g₂, hcomp₂, hcof₂⟩ := h₂
  refine ⟨g₂ ∘ g₁, fun k ↦ by rw [hcomp₁, hcomp₂]; rfl, fun i ↦ ?_⟩
  obtain ⟨j', hj'⟩ := hcof₂ i
  obtain ⟨k', hk'⟩ := hcof₁ j'
  exact ⟨k', fun k hk ↦ hj' (g₁ k) (hk' k hk)⟩

/-- Any property holding eventually along `n` also holds eventually along any subnet `n'` of `n`. -/
theorem IsSubnet.eventually {n' n : Net X} {p : X → Prop}
    (hsub : n'.IsSubnet n) (hp : n.Eventually p) : n'.Eventually p := by
  obtain ⟨g, hcomp, hcof⟩ := hsub
  obtain ⟨i₀, hi₀⟩ := hp
  obtain ⟨j', hj'⟩ := hcof i₀
  exact ⟨j', fun j hj ↦ by rw [hcomp j]; exact hi₀ (g j) (hj' j hj)⟩

end Subnet

end Net

section Convergence

variable {X : Type u}

/-- A net convergence relation `𝒞` satisfies the constant-net condition if every constant net at
`x` converges to `x`. -/
@[expose]
def SatisfiesConstants (𝒞 : Net X → X → Prop) : Prop :=
  ∀ (x : X) (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I], 𝒞 (Net.const x I) x

/-- Definitional unfolding of `SatisfiesConstants`. -/
theorem satisfiesConstants_def (𝒞 : Net X → X → Prop) :
    SatisfiesConstants 𝒞 =
      (∀ (x : X) (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I], 𝒞 (Net.const x I) x) :=
  rfl

/-- Unfolding characterization of `SatisfiesConstants`. -/
theorem satisfiesConstants_iff {𝒞 : Net X → X → Prop} :
    SatisfiesConstants 𝒞 ↔
      ∀ (x : X) (I : Type u) [Preorder I] [Nonempty I] [IsDirectedOrder I], 𝒞 (Net.const x I) x :=
  Iff.rfl

/-- A net convergence relation `𝒞` satisfies the subnet condition if every subnet of a
`𝒞`-convergent net `𝒞`-converges to the same limit. -/
@[expose]
def SatisfiesSubnets (𝒞 : Net X → X → Prop) : Prop :=
  ∀ ⦃n n' : Net X⦄ ⦃x : X⦄, 𝒞 n x → n'.IsSubnet n → 𝒞 n' x

/-- Definitional unfolding of `SatisfiesSubnets`. -/
theorem satisfiesSubnets_def (𝒞 : Net X → X → Prop) :
    SatisfiesSubnets 𝒞 = ∀ ⦃n n' : Net X⦄ ⦃x : X⦄, 𝒞 n x → n'.IsSubnet n → 𝒞 n' x :=
  rfl

/-- Unfolding characterization of `SatisfiesSubnets`. -/
theorem satisfiesSubnets_iff {𝒞 : Net X → X → Prop} :
    SatisfiesSubnets 𝒞 ↔ ∀ ⦃n n' : Net X⦄ ⦃x : X⦄, 𝒞 n x → n'.IsSubnet n → 𝒞 n' x :=
  Iff.rfl

/-- The topological net convergence relation associated to a topology `τ` on `X`: a net `n`
converges to `x` with respect to `τ` if `n` eventually lies in every `τ`-open neighborhood of
`x`. -/
@[expose]
def topConvergence (τ : TopologicalSpace X) (n : Net X) (x : X) : Prop :=
  ∀ U : Set X, IsOpen[τ] U → x ∈ U → n.Eventually (· ∈ U)

/-- Definitional unfolding of `topConvergence`. -/
theorem topConvergence_def (τ : TopologicalSpace X) (n : Net X) (x : X) :
    topConvergence τ n x = ∀ U : Set X, IsOpen[τ] U → x ∈ U → n.Eventually (· ∈ U) :=
  rfl

/-- Unfolding characterization of `topConvergence`. -/
theorem topConvergence_iff {τ : TopologicalSpace X} {n : Net X} {x : X} :
    topConvergence τ n x ↔ ∀ U : Set X, IsOpen[τ] U → x ∈ U → n.Eventually (· ∈ U) :=
  Iff.rfl

/-- Topological net convergence coincides with `Filter.Tendsto` along `Filter.atTop` to the
neighborhood filter. -/
theorem topConvergence_iff_tendsto {τ : TopologicalSpace X} {n : Net X} {x : X} :
    topConvergence τ n x ↔
      @Filter.Tendsto n.Index X n.toFun (@Filter.atTop n.Index n.preorder) (@nhds X τ x) := by
  let _ := τ
  let _ := n.preorder
  let _ := n.nonempty
  let _ := n.directed
  simp only [topConvergence_iff, tendsto_nhds, Filter.mem_atTop_sets, Set.mem_preimage,
    Net.eventually_iff]

/-- Every topological net convergence relation satisfies the constant-net condition. -/
theorem satisfiesConstants_topConvergence (τ : TopologicalSpace X) :
    SatisfiesConstants (topConvergence τ) := by
  intro x I _ _ _ U _ hxU
  exact Net.eventually_const_iff.mpr hxU

/-- Every topological net convergence relation satisfies the subnet condition. -/
theorem satisfiesSubnets_topConvergence (τ : TopologicalSpace X) :
    SatisfiesSubnets (topConvergence τ) := by
  intro n n' x hn hsub U hU hxU
  exact hsub.eventually (hn U hU hxU)

/-- The topology on `X` induced by a net convergence relation `𝒞`: a subset `U` is open iff
every net `𝒞`-converging to a point `x ∈ U` is eventually in `U`. -/
@[expose, instance_reducible]
def inducedTopology (𝒞 : Net X → X → Prop) : TopologicalSpace X where
  IsOpen U := ∀ (n : Net X) (x : X), 𝒞 n x → x ∈ U → n.Eventually (· ∈ U)
  isOpen_univ _ _ _ _ := Net.eventually_const.mpr trivial
  isOpen_inter _ _ hs ht n x hC hx := (hs n x hC hx.1).and (ht n x hC hx.2)
  isOpen_sUnion S hS n x hC hx := by
    obtain ⟨U, hUS, hxU⟩ := hx
    exact (hS U hUS n x hC hxU).mono fun _ hy ↦ ⟨U, hUS, hy⟩

/-- Open-set characterization for `inducedTopology`. -/
@[simp]
theorem isOpen_inducedTopology_iff {𝒞 : Net X → X → Prop} {U : Set X} :
    IsOpen[inducedTopology 𝒞] U ↔ ∀ (n : Net X) (x : X), 𝒞 n x → x ∈ U → n.Eventually (· ∈ U) :=
  Iff.rfl

/-- A net convergence relation `𝒞` on `X` is topological if it equals `topConvergence τ` for some
topology `τ` on `X`. -/
@[expose]
def IsTopologicalConvergence (𝒞 : Net X → X → Prop) : Prop :=
  ∃ τ : TopologicalSpace X, 𝒞 = topConvergence τ

/-- Definitional unfolding of `IsTopologicalConvergence`. -/
theorem isTopologicalConvergence_def (𝒞 : Net X → X → Prop) :
    IsTopologicalConvergence 𝒞 = ∃ τ : TopologicalSpace X, 𝒞 = topConvergence τ :=
  rfl

/-- Unfolding characterization of `IsTopologicalConvergence`. -/
theorem isTopologicalConvergence_iff {𝒞 : Net X → X → Prop} :
    IsTopologicalConvergence 𝒞 ↔ ∃ τ : TopologicalSpace X, 𝒞 = topConvergence τ :=
  Iff.rfl

/-- Every topological net convergence relation is topological. -/
theorem isTopologicalConvergence_topConvergence (τ : TopologicalSpace X) :
    IsTopologicalConvergence (topConvergence τ) :=
  ⟨τ, rfl⟩

/-- Every topological net convergence relation satisfies the constant-net condition. -/
theorem IsTopologicalConvergence.satisfiesConstants {𝒞 : Net X → X → Prop}
    (h : IsTopologicalConvergence 𝒞) : SatisfiesConstants 𝒞 := by
  obtain ⟨τ, rfl⟩ := h
  exact satisfiesConstants_topConvergence τ

/-- Every topological net convergence relation satisfies the subnet condition. -/
theorem IsTopologicalConvergence.satisfiesSubnets {𝒞 : Net X → X → Prop}
    (h : IsTopologicalConvergence 𝒞) : SatisfiesSubnets 𝒞 := by
  obtain ⟨τ, rfl⟩ := h
  exact satisfiesSubnets_topConvergence τ

/-- Every net convergence relation `𝒞` is contained in the topological convergence of its induced
topology. -/
theorem topConvergence_inducedTopology_of_rel {𝒞 : Net X → X → Prop} {n : Net X} {x : X}
    (h : 𝒞 n x) : topConvergence (inducedTopology 𝒞) n x :=
  fun _ hU hxU ↦ (isOpen_inducedTopology_iff.mp hU) n x h hxU

end Convergence

section ContainmentAndUniqueness

/-- Kelley's topological containment characterization: every `τ`-open set is `σ`-open iff every
net converging with respect to `σ` also converges with respect to `τ`. -/
theorem isOpen_subset_iff_topConvergence_le {X : Type u} (τ σ : TopologicalSpace X) :
    (∀ U : Set X, IsOpen[τ] U → IsOpen[σ] U) ↔
      (∀ (n : Net X) (x : X), topConvergence σ n x → topConvergence τ n x) := by
  constructor
  · intro h n x hσ U hU hxU
    exact hσ U (h U hU) hxU
  · intro hconv U hUτ
    by_contra hnotσ
    have hex : ∃ x ∈ U, ∀ V : Set X, IsOpen[σ] V → x ∈ V → (V ∩ Uᶜ).Nonempty := by
      by_contra hforall
      push Not at hforall
      apply hnotσ
      let _ := σ
      refine isOpen_iff_forall_mem_open.mpr fun x hxU ↦ ?_
      obtain ⟨V, hV, hxV, hVU⟩ := hforall x hxU
      refine ⟨V, fun y hyV ↦ ?_, hV, hxV⟩
      by_contra hyU
      exact (Set.eq_empty_iff_forall_notMem.mp hVU) y ⟨hyV, hyU⟩
    obtain ⟨x, hxU, hxmeet⟩ := hex
    let I : Type u := {p : Set X × X // IsOpen[σ] p.1 ∧ x ∈ p.1 ∧ p.2 ∈ p.1 ∩ Uᶜ}
    let preI : Preorder I :=
      { le := fun p q ↦ q.1.1 ⊆ p.1.1
        le_refl := fun _ ↦ Subset.rfl
        le_trans := fun _ _ _ hpq hqr ↦ hqr.trans hpq }
    obtain ⟨y₀, hy₀⟩ := hxmeet univ σ.isOpen_univ trivial
    have hneI : Nonempty I := ⟨⟨(univ, y₀), σ.isOpen_univ, trivial, hy₀⟩⟩
    have hdirI : @IsDirected I preI.le := by
      refine ⟨fun p q ↦ ?_⟩
      have hpqOpen : IsOpen[σ] (p.1.1 ∩ q.1.1) := σ.isOpen_inter _ _ p.2.1 q.2.1
      have hxpq : x ∈ p.1.1 ∩ q.1.1 := ⟨p.2.2.1, q.2.2.1⟩
      obtain ⟨y, hy⟩ := hxmeet (p.1.1 ∩ q.1.1) hpqOpen hxpq
      exact ⟨⟨(p.1.1 ∩ q.1.1, y), hpqOpen, hxpq, hy⟩,
        inter_subset_left, inter_subset_right⟩
    let n : Net X :=
      { Index := I
        preorder := preI
        nonempty := hneI
        directed := hdirI
        toFun := fun p ↦ p.1.2 }
    have hσn : topConvergence σ n x := by
      intro V hV hxV
      obtain ⟨y, hy⟩ := hxmeet V hV hxV
      refine ⟨⟨(V, y), hV, hxV, hy⟩, fun j hj ↦ ?_⟩
      exact hj j.2.2.2.1
    have hτn : topConvergence τ n x := hconv n x hσn
    obtain ⟨i₀, hi₀⟩ := hτn U hUτ hxU
    have hi₀U : i₀.1.2 ∈ U := hi₀ i₀ (preI.le_refl i₀)
    exact i₀.2.2.2.2 hi₀U

/-- Topological ordering characterization via net convergence: `σ ≤ τ` (`σ` is finer than `τ`) iff
every `σ`-convergent net is `τ`-convergent. -/
theorem le_iff_topConvergence_le {X : Type u} (τ σ : TopologicalSpace X) :
    σ ≤ τ ↔ ∀ (n : Net X) (x : X), topConvergence σ n x → topConvergence τ n x :=
  isOpen_subset_iff_topConvergence_le τ σ

/-- The map sending a topology on `X` to its topological net convergence relation is injective. -/
theorem topConvergence_injective {X : Type u} :
    Function.Injective (topConvergence (X := X)) := by
  intro τ σ h
  apply le_antisymm
  · exact (le_iff_topConvergence_le σ τ).mpr fun n x hnx ↦ by rw [← h]; exact hnx
  · exact (le_iff_topConvergence_le τ σ).mpr fun n x hnx ↦ by rw [h]; exact hnx

/-- The topology induced by the topological net convergence of `τ` equals `τ`. -/
theorem inducedTopology_topConvergence {X : Type u} (τ : TopologicalSpace X) :
    inducedTopology (topConvergence τ) = τ := by
  apply le_antisymm
  · intro U hU n x hnx hxU
    exact hnx U hU hxU
  · exact (le_iff_topConvergence_le (inducedTopology (topConvergence τ)) τ).mpr
      fun _ _ hnx ↦ topConvergence_inducedTopology_of_rel hnx

/-- A net convergence relation `𝒞` is topological iff it equals the topological convergence of
its induced topology `inducedTopology 𝒞`. -/
theorem isTopologicalConvergence_iff_eq_topConvergence_inducedTopology {X : Type u}
    (𝒞 : Net X → X → Prop) :
    IsTopologicalConvergence 𝒞 ↔ 𝒞 = topConvergence (inducedTopology 𝒞) := by
  constructor
  · rintro ⟨τ, rfl⟩
    rw [inducedTopology_topConvergence τ]
  · intro h
    exact ⟨inducedTopology 𝒞, h⟩

/-- A net convergence relation `𝒞` is topological iff `topConvergence (inducedTopology 𝒞) ≤ 𝒞`,
i.e., every net converging in `inducedTopology 𝒞` already `𝒞`-converges. -/
theorem isTopologicalConvergence_iff_topConvergence_inducedTopology_le {X : Type u}
    (𝒞 : Net X → X → Prop) :
    IsTopologicalConvergence 𝒞 ↔
      ∀ (n : Net X) (x : X), topConvergence (inducedTopology 𝒞) n x → 𝒞 n x := by
  rw [isTopologicalConvergence_iff_eq_topConvergence_inducedTopology]
  constructor
  · intro h n x hnx
    rw [h]
    exact hnx
  · intro h
    funext n x
    exact propext ⟨fun hc ↦ topConvergence_inducedTopology_of_rel hc, h n x⟩

end ContainmentAndUniqueness

section EventualLowerBounds

variable {P : Type u} [Preorder P]

/-- The set of eventual lower bounds of a net `n` in a preordered type `P`: elements `x : P` such
that `x ≤ n.toFun i` holds eventually along `n`. -/
@[expose]
def eventualLowerBounds (n : Net P) : Set P :=
  {x : P | n.Eventually (x ≤ ·)}

/-- Definitional unfolding of `eventualLowerBounds`. -/
theorem eventualLowerBounds_def (n : Net P) :
    eventualLowerBounds n = {x : P | n.Eventually (x ≤ ·)} :=
  rfl

/-- Membership characterization for `eventualLowerBounds`. -/
@[simp, grind =]
theorem mem_eventualLowerBounds_iff {n : Net P} {x : P} :
    x ∈ eventualLowerBounds n ↔ n.Eventually (x ≤ ·) :=
  Iff.rfl

/-- The set of eventual lower bounds of any net is a lower set. -/
theorem isLowerSet_eventualLowerBounds (n : Net P) : IsLowerSet (eventualLowerBounds n) := by
  intro x y hyx hx
  rw [mem_eventualLowerBounds_iff] at hx ⊢
  exact hx.mono fun _ hxz ↦ hyx.trans hxz

/-- If `n'` is a subnet of `n`, then every eventual lower bound of `n` is an eventual lower bound
of `n'`. -/
theorem eventualLowerBounds_subset_of_isSubnet {n' n : Net P} (hsub : n'.IsSubnet n) :
    eventualLowerBounds n ⊆ eventualLowerBounds n' := by
  intro x hx
  rw [mem_eventualLowerBounds_iff] at hx ⊢
  exact hsub.eventually hx

/-- The eventual lower bounds of a constant net at `x` form the principal lower set `Set.Iic x`. -/
@[simp]
theorem eventualLowerBounds_const (x : P) (I : Type u)
    [Preorder I] [Nonempty I] [IsDirectedOrder I] :
    eventualLowerBounds (Net.const x I) = Set.Iic x := by
  ext y
  simp

/-- Every element of a nonempty directed set `D` is an eventual lower bound of the net
`Net.ofDirectedSet D hne hdir`. -/
theorem subset_eventualLowerBounds_ofDirectedSet (D : Set P) (hne : D.Nonempty)
    (hdir : DirectedOn (· ≤ ·) D) :
    D ⊆ eventualLowerBounds (Net.ofDirectedSet D hne hdir) := by
  intro x hx
  rw [mem_eventualLowerBounds_iff, Net.eventually_ofDirectedSet_iff]
  exact ⟨x, hx, fun _ _ hxy ↦ hxy⟩

/-- If every element of a finset `N` is an eventual lower bound of `n`, then `n` is eventually in
`upperBounds (N : Set P)`. -/
theorem eventually_mem_upperBounds_of_finset_subset_eventualLowerBounds {n : Net P}
    {N : Finset P} (hN : (N : Set P) ⊆ eventualLowerBounds n) :
    n.Eventually (· ∈ upperBounds (N : Set P)) := by
  have h : ∀ a ∈ N, n.Eventually (a ≤ ·) := fun a ha ↦
    mem_eventualLowerBounds_iff.mp (hN ha)
  exact (Net.eventually_finset_forall h).mono fun _ hx _ ha ↦ hx _ ha

end EventualLowerBounds

end Papers.arxiv_1710_03115
