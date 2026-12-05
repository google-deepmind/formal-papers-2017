module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Diam
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Probability.Combinatorics.BinomialRandomGraph.Defs
public import Mathlib.Data.Set.Card
public import PaperLib.Combinatorics.GraphMinor.Subdivision.Basic
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.GraphBurning

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.ENat.Lattice
import PaperLib.Combinatorics.VertexSpan.Metric

/-!
# Core Definitions and Sparsity Hierarchy for `arXiv:1709.09152`

Formalizes the definitions from Section 2 (`main.tex:253-303`) and Section 5
(`main.tex:661-685`) of Jan Dreier, Philipp Kuinke, Ba Le Xuan, and Peter Rossmanith,
"Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic Application"
(`arXiv:1709.09152`), together with the implication from locally bounded treewidth to
nowhere density (`main.tex:302-303`).

## Main definitions

- `IsShallowTopologicalMinorModel`, `IsShallowTopologicalMinor`, `shallowCliqueNum`:
  $r$-shallow topological minor models, the relation $M \in G \topnab r$, and the shallow
  clique number $\omega(G \topnab r)$ (`\label{def:shallowtopminor+}`, `main.tex:253-271`).
- `topGrad`, `topGradClass`, `HasBoundedExpansion`: topological grad $\topgrad_r(G)$,
  class topological grad $\topgrad_r(\mathcal{G})$, and bounded expansion (`main.tex:273-288`).
- `HasLocallyBoundedTreewidth`, `IsNowhereDense`: locally bounded treewidth and nowhere
  density (`main.tex:290-300`).
- `IsOneTransitiveFraternalAugmentation`, `IsTransitiveFraternalAugmentation`: 1-step and
  iterated transitive fraternal augmentations on `Digraph` (`main.tex:661-677`).
- `IsCenteredColoring`, `IsPCenteredColoring`: centered and $p$-centered vertex colorings
  (Definition 7, `main.tex:679-685`).
- `edgeProb`, `IsSubpolynomial`: Erdős–Rényi edge probability $d/n \in [0, 1]$ and
  subpolynomial growth $d(n) = n^{o(1)}$.

## Main results

- `HasLocallyBoundedTreewidth.isNowhereDense`: every graph class of locally bounded
  treewidth is nowhere dense (`main.tex:302-303`).
- `isPCenteredColoring_iff_color_subset`: equivalence between `IsPCenteredColoring`
  and the connected-component color-subset formulation (`main.tex:679-685`).
-/

public section

open Filter SimpleGraph
open scoped ENNReal NNReal

namespace Papers.arxiv_1709_09152

/-! ### 1. Shallow Topological Minors and Shallow Clique Number -/

section ShallowTopologicalMinor

variable {W V U : Type*}

/-- An injective map `f : W → V` extends to an **$r$-shallow topological minor model** of `H`
in `G` (`\label{def:shallowtopminor+}`, `main.tex:253-267`) if there is a symmetrized family
of internally vertex-disjoint simple paths `P h` in `G` of length at most `2 * r + 1` between
`f u` and `f v` for each edge `H.Adj u v`, avoiding all other nails `f w`. -/
def IsShallowTopologicalMinorModel (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V)
    (f : W → V) : Prop :=
  Function.Injective f ∧
    ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
      (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).length ≤ 2 * r + 1) ∧
      (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
      ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
        s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
          (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂)

/-- A simple graph `H` is an **$r$-shallow topological minor** of `G` ($H \in G \topnab r$,
`\label{def:shallowtopminor+}`, `main.tex:253-267`) if there exists an injective map
`f : W → V` extending to an $r$-shallow topological minor model of `H` in `G`. -/
def IsShallowTopologicalMinor (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W → V, IsShallowTopologicalMinorModel r H G f

/-- Unfolding characterization of `IsShallowTopologicalMinorModel`. -/
theorem isShallowTopologicalMinorModel_iff (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V)
    (f : W → V) :
    IsShallowTopologicalMinorModel r H G f ↔
      Function.Injective f ∧
        ∃ P : ∀ ⦃u v : W⦄, H.Adj u v → G.Walk (f u) (f v),
          (∀ ⦃u v : W⦄ (h : H.Adj u v), P h.symm = (P h).reverse) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).IsPath) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v), (P h).length ≤ 2 * r + 1) ∧
          (∀ ⦃u v : W⦄ (h : H.Adj u v) (w : W), f w ∈ (P h).support → w = u ∨ w = v) ∧
          ∀ ⦃u₁ v₁ u₂ v₂ : W⦄ (h₁ : H.Adj u₁ v₁) (h₂ : H.Adj u₂ v₂),
            s(u₁, v₁) ≠ s(u₂, v₂) → ∀ z : V, z ∈ (P h₁).support → z ∈ (P h₂).support →
              (z = f u₁ ∨ z = f v₁) ∧ (z = f u₂ ∨ z = f v₂) :=
  Iff.rfl

/-- Unfolding characterization of `IsShallowTopologicalMinor`. -/
theorem isShallowTopologicalMinor_iff (r : ℕ) (H : SimpleGraph W) (G : SimpleGraph V) :
    IsShallowTopologicalMinor r H G ↔ ∃ f : W → V, IsShallowTopologicalMinorModel r H G f :=
  Iff.rfl

/-- Every $r$-shallow topological minor model is a topological minor model. -/
theorem IsShallowTopologicalMinorModel.isTopologicalMinorModel {r : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} {f : W → V} (h : IsShallowTopologicalMinorModel r H G f) :
    H.IsTopologicalMinorModel G f := by
  obtain ⟨hf, P, hsymm, hpath, _, havoid, hdisj⟩ := h
  exact ⟨hf, P, hsymm, hpath, havoid, hdisj⟩

/-- Every $r$-shallow topological minor is a topological minor. -/
theorem IsShallowTopologicalMinor.isTopologicalMinor {r : ℕ} {H : SimpleGraph W}
    {G : SimpleGraph V} (h : IsShallowTopologicalMinor r H G) :
    H.IsTopologicalMinor G :=
  let ⟨f, hf⟩ := h; ⟨f, hf.isTopologicalMinorModel⟩

/-- Monotonicity of $r$-shallow topological minor models in the depth parameter `r`. -/
theorem IsShallowTopologicalMinorModel.mono_depth {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {H : SimpleGraph W} {G : SimpleGraph V} {f : W → V}
    (h : IsShallowTopologicalMinorModel r₁ H G f) :
    IsShallowTopologicalMinorModel r₂ H G f := by
  obtain ⟨hf, P, hsymm, hpath, hlen, havoid, hdisj⟩ := h
  exact ⟨hf, P, hsymm, hpath, fun _ _ e ↦ (hlen e).trans (by omega), havoid, hdisj⟩

/-- Monotonicity of $r$-shallow topological minors in the depth parameter `r`. -/
theorem IsShallowTopologicalMinor.mono_depth {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsShallowTopologicalMinor r₁ H G) :
    IsShallowTopologicalMinor r₂ H G :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_depth hr⟩

/-- Monotonicity of $r$-shallow topological minor models in the host graph `G`. -/
theorem IsShallowTopologicalMinorModel.mono_right {r : ℕ} {H : SimpleGraph W}
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {f : W → V}
    (h : IsShallowTopologicalMinorModel r H G₁ f) :
    IsShallowTopologicalMinorModel r H G₂ f := by
  obtain ⟨hf, P, hsymm, hpath, hlen, havoid, hdisj⟩ := h
  refine ⟨hf, fun u v e ↦ (P e).mapLe hle, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v e
    dsimp only
    rw [hsymm e]
    simp [Walk.mapLe]
  · intro u v e
    exact (hpath e).mapLe hle
  · intro u v e
    simpa only [Walk.length_mapLe] using hlen e
  · intro u v e w hw
    have hsupp : ((P e).mapLe hle).support = (P e).support := by
      simp [Walk.mapLe, Walk.support_map]
    rw [hsupp] at hw
    exact havoid e w hw
  · intro u₁ v₁ u₂ v₂ e₁ e₂ hne z hz₁ hz₂
    have hsupp₁ : ((P e₁).mapLe hle).support = (P e₁).support := by
      simp [Walk.mapLe, Walk.support_map]
    have hsupp₂ : ((P e₂).mapLe hle).support = (P e₂).support := by
      simp [Walk.mapLe, Walk.support_map]
    rw [hsupp₁] at hz₁
    rw [hsupp₂] at hz₂
    exact hdisj e₁ e₂ hne z hz₁ hz₂

/-- Monotonicity of $r$-shallow topological minors in the host graph `G`. -/
theorem IsShallowTopologicalMinor.mono_right {r : ℕ} {H : SimpleGraph W}
    {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (h : IsShallowTopologicalMinor r H G₁) :
    IsShallowTopologicalMinor r H G₂ :=
  let ⟨f, hf⟩ := h; ⟨f, hf.mono_right hle⟩

/-- Pulling back an $r$-shallow topological minor along a subgraph copy `H' ⊑ H`. -/
theorem IsShallowTopologicalMinor.of_copy_left {r : ℕ} {H' : SimpleGraph U} {H : SimpleGraph W}
    {G : SimpleGraph V} (φ : H'.Copy H) (h : IsShallowTopologicalMinor r H G) :
    IsShallowTopologicalMinor r H' G := by
  obtain ⟨f, hf, P, hsymm, hpath, hlen, havoid, hdisj⟩ := h
  refine ⟨f ∘ φ, hf.comp φ.injective, fun u v e ↦ P (φ.toHom.map_rel e), ?_, ?_, ?_, ?_, ?_⟩
  · intro u v e; exact hsymm (φ.toHom.map_rel e)
  · intro u v e; exact hpath (φ.toHom.map_rel e)
  · intro u v e; exact hlen (φ.toHom.map_rel e)
  · intro u v e w hw
    rcases havoid (φ.toHom.map_rel e) (φ w) hw with hwu | hwv
    · exact Or.inl (φ.injective hwu)
    · exact Or.inr (φ.injective hwv)
  · intro u₁ v₁ u₂ v₂ e₁ e₂ hne z hz₁ hz₂
    have hne' : s(φ u₁, φ v₁) ≠ s(φ u₂, φ v₂) := by
      intro heq
      apply hne
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [φ.injective h1, φ.injective h2]
      · rw [φ.injective h1, φ.injective h2, Sym2.eq_swap]
    exact hdisj (φ.toHom.map_rel e₁) (φ.toHom.map_rel e₂) hne' z hz₁ hz₂

/-- Every subgraph copy `H ⊑ G` is a `0`-shallow (hence `r`-shallow) topological minor. -/
theorem isShallowTopologicalMinor_of_copy {r : ℕ} {H : SimpleGraph W} {G : SimpleGraph V}
    (φ : H.Copy G) : IsShallowTopologicalMinor r H G := by
  refine ⟨φ, φ.injective, fun u v e ↦ Walk.cons (φ.toHom.map_rel e) Walk.nil,
    ?_, ?_, ?_, ?_, ?_⟩
  · intro u v e; rfl
  · intro u v e
    refine Walk.IsPath.cons Walk.IsPath.nil ?_
    simp only [Walk.support_nil, List.mem_singleton]
    exact (φ.toHom.map_rel e).ne
  · intro u v e; simp
  · intro u v e w hw
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with hwu | hwv
    · exact Or.inl (φ.injective hwu)
    · exact Or.inr (φ.injective hwv)
  · intro u₁ v₁ u₂ v₂ e₁ e₂ _ z hz₁ hz₂
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at hz₁ hz₂
    exact ⟨hz₁, hz₂⟩

/-- `0`-shallow topological minors coincide with subgraph containment `H ⊑ G`. -/
theorem isShallowTopologicalMinor_zero_iff_isContained {H : SimpleGraph W}
    {G : SimpleGraph V} :
    IsShallowTopologicalMinor 0 H G ↔ H ⊑ G := by
  constructor
  · rintro ⟨f, hf, P, _, _, hlen, _, _⟩
    refine ⟨⟨⟨f, ?_⟩, hf⟩⟩
    intro u v e
    have hl : (P e).length ≤ 1 := by simpa using hlen e
    have hne : f u ≠ f v := fun h ↦ e.ne (hf h)
    have hadj_of_len : ∀ {a b : V} (q : G.Walk a b), a ≠ b → q.length ≤ 1 → G.Adj a b := by
      intro a b q hab hql
      cases q with
      | nil => exact absurd rfl hab
      | cons hadj tail =>
        cases tail with
        | nil => exact hadj
        | cons _ _ => simp at hql
    exact hadj_of_len (P e) hne hl
  · rintro ⟨φ⟩
    exact isShallowTopologicalMinor_of_copy φ

/-- An $r$-shallow topological minor on a finite vertex set has at most as many vertices as
a finite host graph. -/
theorem IsShallowTopologicalMinor.card_le [Fintype W] [Fintype V] {r : ℕ}
    {H : SimpleGraph W} {G : SimpleGraph V} (h : IsShallowTopologicalMinor r H G) :
    Fintype.card W ≤ Fintype.card V :=
  Fintype.card_le_of_injective _ h.choose_spec.1

/-- The **shallow clique number** $\omega(G \topnab r) = \max_{H \in G \topnab r} \omega(H)$
(`main.tex:269-271`), valued in `ℕ∞` to avoid totalized-supremum artifacts. -/
noncomputable def shallowCliqueNum (r : ℕ) (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (k : ℕ) (H : SimpleGraph (Fin k)) (_ : IsShallowTopologicalMinor r H G),
    (H.cliqueNum : ℕ∞)

/-- Equivalent characterization of `shallowCliqueNum r G` directly via complete graphs
$K_t \in G \topnab r$. -/
theorem shallowCliqueNum_eq_iSup_completeGraph (r : ℕ) (G : SimpleGraph V) :
    shallowCliqueNum r G =
      ⨆ (t : ℕ) (_ : IsShallowTopologicalMinor r (completeGraph (Fin t)) G), (t : ℕ∞) := by
  apply le_antisymm
  · refine iSup_le fun k ↦ iSup_le fun H ↦ iSup_le fun hHG ↦ ?_
    obtain ⟨s, hs⟩ := H.exists_isNClique_cliqueNum
    have hcard : Fintype.card s = H.cliqueNum := by rw [Fintype.card_coe, hs.card_eq]
    let e : Fin H.cliqueNum ≃ s := (Fintype.equivFinOfCardEq hcard).symm
    let φ : (completeGraph (Fin H.cliqueNum)).Copy H :=
      ⟨⟨fun i ↦ (e i).1, fun {i j} hij ↦
        hs.isClique (e i).2 (e j).2 (fun hval ↦ hij (e.injective (Subtype.ext hval)))⟩,
        fun i j hval ↦ e.injective (Subtype.ext hval)⟩
    have hK : IsShallowTopologicalMinor r (completeGraph (Fin H.cliqueNum)) G :=
      hHG.of_copy_left φ
    exact le_iSup₂_of_le H.cliqueNum hK le_rfl
  · refine iSup_le fun t ↦ iSup_le fun hKt ↦ ?_
    have hcn : (completeGraph (Fin t)).cliqueNum = t := by
      simp [SimpleGraph.cliqueNum_top]
    exact le_iSup_of_le t
      (le_iSup_of_le (completeGraph (Fin t)) (le_iSup_of_le hKt (by simp [hcn])))

end ShallowTopologicalMinor

/-! ### 2. Topological Grad, Bounded Expansion, Locally Bounded Treewidth, Nowhere Dense -/

section SparsityClasses

universe u

/-- The **topological grad** at depth `r` of a graph `G` (`main.tex:273-281`),
$\topgrad_r(G) = \max_{H \in G \topnab r, |V(H)| > 0} |E(H)| / |V(H)|$, valued in `ℝ≥0∞`. -/
noncomputable def topGrad (r : ℕ) {V : Type*} (G : SimpleGraph V) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (_ : 0 < k) (H : SimpleGraph (Fin k)) (_ : IsShallowTopologicalMinor r H G),
    ((by classical exact H.edgeFinset.card : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞)

/-- The **topological grad of a graph class** $\mathcal{G}$ at depth `r` (`main.tex:279-280`),
$\topgrad_r(\mathcal{G}) = \sup_{G \in \mathcal{G}} \topgrad_r(G) \in \mathbb{R}_{\ge 0}^\infty$. -/
noncomputable def topGradClass (r : ℕ)
    (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : ℝ≥0∞ :=
  ⨆ (V : Type u) (_ : Finite V) (G : SimpleGraph V) (_ : 𝒞 G), topGrad r G

/-- A graph class `𝒞` has **bounded expansion** (`main.tex:283-288`) if there exists a function
`f : ℕ → ℝ≥0` such that $\topgrad_r(\mathcal{G}) < f(r)$ for all $r \ge 0$. -/
def HasBoundedExpansion (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℝ≥0, ∀ r : ℕ, topGradClass r 𝒞 < (f r : ℝ≥0∞)

/-- Characterization of `HasBoundedExpansion` in terms of a uniform upper bound on edge density
of every finite nonempty $r$-shallow topological minor of graphs in `𝒞`. -/
theorem hasBoundedExpansion_iff_forall_le {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    HasBoundedExpansion 𝒞 ↔
      ∃ f : ℕ → ℝ≥0, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
        𝒞 G → topGrad r G ≤ (f r : ℝ≥0∞) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨f, fun r V hfin G hG ↦ ?_⟩
    have h1 : topGrad r G ≤ topGradClass r 𝒞 := by
      unfold topGradClass
      exact le_iSup_of_le V (le_iSup_of_le hfin (le_iSup_of_le G
        (le_iSup (f := fun _ : 𝒞 G ↦ topGrad r G) hG)))
    exact h1.trans (hf r).le
  · rintro ⟨f, hf⟩
    refine ⟨fun r ↦ f r + 1, fun r ↦ ?_⟩
    have hle : topGradClass r 𝒞 ≤ (f r : ℝ≥0∞) :=
      iSup_le fun V ↦ iSup_le fun _ ↦ iSup_le fun G ↦ iSup_le fun hG ↦ hf r G hG
    exact lt_of_le_of_lt hle (ENNReal.coe_lt_coe.mpr (lt_add_one (f r)))

/-- Every finite graph has finite `topGrad r G` bounded by the number of vertices. -/
theorem topGrad_le_card {V : Type*} [Fintype V] (r : ℕ) (G : SimpleGraph V) :
    topGrad r G ≤ (Fintype.card V : ℝ≥0∞) := by
  classical
  refine iSup_le fun k ↦ iSup_le fun hk ↦ iSup_le fun H ↦ iSup_le fun hHG ↦ ?_
  have hk_le : k ≤ Fintype.card V := by simpa using hHG.card_le
  have hedge : H.edgeFinset.card ≤ k * k := by
    calc H.edgeFinset.card ≤ k.choose 2 := by
          simpa using H.card_edgeFinset_le_card_choose_two
      _ ≤ k * k := by
          rw [Nat.choose_two_right]
          exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left k (Nat.sub_le k 1))
  have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hk_ne) (Or.inl (ENNReal.natCast_ne_top k))]
  calc (H.edgeFinset.card : ℝ≥0∞) ≤ ((k * k : ℕ) : ℝ≥0∞) := Nat.cast_le.mpr hedge
    _ = (k : ℝ≥0∞) * (k : ℝ≥0∞) := by push_cast; rfl
    _ ≤ (Fintype.card V : ℝ≥0∞) * (k : ℝ≥0∞) :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk_le) zero_le

/-- Upper bound on `topGrad r G` from a uniform bound on the edge count of every `k`-vertex
$r$-shallow topological minor. -/
theorem topGrad_le_of_forall_edgeFinset_le {V : Type*} {G : SimpleGraph V} {r : ℕ} {c : ℝ≥0}
    (hc : ∀ (k : ℕ) (_ : 0 < k) (H : SimpleGraph (Fin k)),
      IsShallowTopologicalMinor r H G →
        ((by classical exact H.edgeFinset.card : ℕ) : ℝ) ≤ (c : ℝ) * k) :
    topGrad r G ≤ (c : ℝ≥0∞) := by
  refine iSup_le fun k ↦ iSup_le fun hk ↦ iSup_le fun H ↦ iSup_le fun hHG ↦ ?_
  have hk_ne : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  rw [ENNReal.div_le_iff_le_mul (Or.inl hk_ne) (Or.inl (ENNReal.natCast_ne_top k))]
  have hreal := hc k hk H hHG
  have hnn : ((by classical exact H.edgeFinset.card : ℕ) : ℝ≥0) ≤ c * (k : ℝ≥0) := by
    exact_mod_cast hreal
  exact_mod_cast hnn

/-- A graph class `𝒞` has **locally bounded treewidth** (`main.tex:290-294`) if there exists
`f : ℕ → ℕ` such that for all `r ≥ 0`, every subgraph `H` of any finite `G ∈ 𝒞` with radius
at most `r` has `H.coe.treewidth ≤ f r`. -/
def HasLocallyBoundedTreewidth (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
    𝒞 G → ∀ H : G.Subgraph, H.coe.radius ≤ (r : ℕ∞) → H.coe.treewidth ≤ f r

/-- Characterization of `HasLocallyBoundedTreewidth 𝒞`. -/
theorem hasLocallyBoundedTreewidth_iff {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    HasLocallyBoundedTreewidth 𝒞 ↔
      ∃ f : ℕ → ℕ, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
        𝒞 G → ∀ H : G.Subgraph, H.coe.radius ≤ (r : ℕ∞) → H.coe.treewidth ≤ f r :=
  Iff.rfl

/-- A graph class `𝒞` is **nowhere dense** (`main.tex:296-300`) if there exists `f : ℕ → ℕ`
such that $\omega(G \topnab r) < f(r)$ for all finite `G ∈ 𝒞` and all `r ≥ 0`. -/
def IsNowhereDense (𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop) : Prop :=
  ∃ f : ℕ → ℕ, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
    𝒞 G → shallowCliqueNum r G < (f r : ℕ∞)

/-- Characterization of `IsNowhereDense 𝒞`. -/
theorem isNowhereDense_iff {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop} :
    IsNowhereDense 𝒞 ↔
      ∃ f : ℕ → ℕ, ∀ (r : ℕ) ⦃V : Type u⦄ [Finite V] (G : SimpleGraph V),
        𝒞 G → shallowCliqueNum r G < (f r : ℕ∞) :=
  Iff.rfl

private lemma subgraphCoeAdj_mk {V : Type*} {G : SimpleGraph V} (M : G.Subgraph)
    {a c : V} (ha : a ∈ M.verts) (hc : c ∈ M.verts) (h : M.Adj a c) :
    M.coe.Adj ⟨a, ha⟩ ⟨c, hc⟩ := h

private def liftSubgraphWalk {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) :
    ∀ {a b : V} (q : G.Walk a b),
      (∀ x y, s(x, y) ∈ q.edges → M.Adj x y) →
      (ha : a ∈ M.verts) → (hb : b ∈ M.verts) →
      M.coe.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, Walk.nil, _, _, _ => Walk.nil
  | a, _, @Walk.cons _ _ _ c _ _ q', hq, ha, hb =>
    Walk.cons
      (subgraphCoeAdj_mk M ha (M.edge_vert (hq a c (by simp)).symm) (hq a c (by simp)))
      (liftSubgraphWalk M q' (fun x y hxy ↦ hq x y (by simp [hxy])) _ hb)

private lemma liftSubgraphWalk_map {V : Type*} {G : SimpleGraph V} (M : G.Subgraph) :
    ∀ {a b : V} (q : G.Walk a b) (hq : ∀ x y, s(x, y) ∈ q.edges → M.Adj x y)
      (ha : a ∈ M.verts) (hb : b ∈ M.verts),
      (liftSubgraphWalk M q hq ha hb).map M.hom = q
  | _, _, Walk.nil, _, _, _ => rfl
  | _, _, @Walk.cons _ _ _ _ _ _ q', hq, ha, hb => by
    simp only [liftSubgraphWalk, Walk.map_cons]
    congr 1
    exact liftSubgraphWalk_map M q' _ _ hb

private lemma walk_split_edist_le {V : Type*} [DecidableEq V] {G : SimpleGraph V} {u v z : V}
    (p : G.Walk u v) (hz : z ∈ p.support) :
    G.edist u z ≤ (p.takeUntil z hz).length ∧
      G.edist z v ≤ (p.dropUntil z hz).length ∧
      (p.takeUntil z hz).length + (p.dropUntil z hz).length = p.length := by
  refine ⟨G.edist_le (p.takeUntil z hz), G.edist_le (p.dropUntil z hz), ?_⟩
  have hcat := p.take_spec hz
  have hlen := congrArg Walk.length hcat
  simpa only [Walk.length_append] using hlen

/-- Every graph class with locally bounded treewidth is nowhere dense (`main.tex:302-303`). -/
theorem HasLocallyBoundedTreewidth.isNowhereDense
    {𝒞 : ∀ ⦃V : Type u⦄, SimpleGraph V → Prop}
    (h𝒞 : HasLocallyBoundedTreewidth 𝒞) : IsNowhereDense 𝒞 := by
  classical
  obtain ⟨f, hf⟩ := h𝒞
  refine ⟨fun r ↦ f (3 * r + 1) + 2, fun r V _ G hG ↦ ?_⟩
  rw [shallowCliqueNum_eq_iSup_completeGraph]
  have hle : (⨆ (t : ℕ) (_ : IsShallowTopologicalMinor r (completeGraph (Fin t)) G),
      (t : ℕ∞)) ≤ ((f (3 * r + 1) + 1 : ℕ) : ℕ∞) := by
    refine iSup_le fun t ↦ iSup_le fun hKt ↦ ?_
    rcases Nat.eq_zero_or_pos t with rfl | ht
    · exact bot_le
    · obtain ⟨fn, hfn, P, hsymm, hpath, hlen, havoid, hdisj⟩ := hKt
      let i₀ : Fin t := ⟨0, ht⟩
      let verts : Set V :=
        {z | z = fn i₀ ∨ ∃ (u v : Fin t) (e : (completeGraph (Fin t)).Adj u v),
          z ∈ (P e).support}
      let adj : V → V → Prop := fun x y ↦
        ∃ (u v : Fin t) (e : (completeGraph (Fin t)).Adj u v), s(x, y) ∈ (P e).edges
      let M : G.Subgraph :=
        { verts := verts
          Adj := adj
          adj_sub := by
            rintro x y ⟨u, v, e, hmem⟩
            exact (P e).edges_subset_edgeSet hmem
          edge_vert := by
            rintro x y ⟨u, v, e, hmem⟩
            exact Or.inr ⟨u, v, e, Walk.fst_mem_support_of_mem_edges _ hmem⟩
          symm := ⟨fun x y ⟨u, v, e, hmem⟩ ↦ ⟨u, v, e, by rwa [Sym2.eq_swap]⟩⟩ }
      have hfn_mem : ∀ u : Fin t, fn u ∈ M.verts := by
        intro u
        by_cases hu : u = i₀
        · exact Or.inl (congrArg fn hu)
        · exact Or.inr ⟨u, i₀, hu, Walk.start_mem_support _⟩
      let liftWalk : ∀ ⦃u v : Fin t⦄ (e : (completeGraph (Fin t)).Adj u v),
          M.coe.Walk ⟨fn u, hfn_mem u⟩ ⟨fn v, hfn_mem v⟩ :=
        fun u v e ↦ liftSubgraphWalk M (P e) (fun x y hxy ↦ ⟨u, v, e, hxy⟩)
          (hfn_mem u) (hfn_mem v)
      have hlift_map : ∀ ⦃u v : Fin t⦄ (e : (completeGraph (Fin t)).Adj u v),
          (liftWalk e).map M.hom = P e :=
        fun u v e ↦ liftSubgraphWalk_map M (P e) (fun x y hxy ↦ ⟨u, v, e, hxy⟩)
          (hfn_mem u) (hfn_mem v)
      have hlift_len : ∀ ⦃u v : Fin t⦄ (e : (completeGraph (Fin t)).Adj u v),
          (liftWalk e).length = (P e).length := fun u v e ↦ by
        rw [← Walk.length_map M.hom (liftWalk e), hlift_map e]
        rfl
      have hlift_supp_map : ∀ ⦃u v : Fin t⦄ (e : (completeGraph (Fin t)).Adj u v),
          (liftWalk e).support.map Subtype.val = (P e).support := fun u v e ↦ by
        have hm := congrArg Walk.support (hlift_map e)
        rw [Walk.support_map] at hm
        exact hm
      have hlift_supp : ∀ ⦃u v : Fin t⦄ (e : (completeGraph (Fin t)).Adj u v) (z : M.verts),
          z ∈ (liftWalk e).support ↔ z.1 ∈ (P e).support := by
        intro u v e z
        rw [← hlift_supp_map e, List.mem_map]
        exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨w, hw, hweq⟩ ↦ Subtype.ext hweq ▸ hw⟩
      have htop_M : (completeGraph (Fin t)).IsTopologicalMinor M.coe := by
        refine ⟨fun u ↦ ⟨fn u, hfn_mem u⟩,
          IsTopologicalMinorModel.of_unsymmetrized
            (fun u v huv ↦ hfn (congrArg Subtype.val huv))
            liftWalk ?_ ?_ ?_⟩
        · intro u v e
          rw [Walk.isPath_def]
          have hnd := (hpath e).support_nodup
          rw [← hlift_supp_map e] at hnd
          exact List.Nodup.of_map _ hnd
        · intro u v e w hw
          exact havoid e w ((hlift_supp e ⟨fn w, hfn_mem w⟩).mp hw)
        · intro u₁ v₁ u₂ v₂ e₁ e₂ hne z hz₁ hz₂
          have hd := hdisj e₁ e₂ hne z.1 ((hlift_supp e₁ z).mp hz₁) ((hlift_supp e₂ z).mp hz₂)
          exact ⟨hd.1.imp Subtype.ext Subtype.ext, hd.2.imp Subtype.ext Subtype.ext⟩
      have hrad_M : M.coe.radius ≤ ((3 * r + 1 : ℕ) : ℕ∞) := by
        let center : M.verts := ⟨fn i₀, hfn_mem i₀⟩
        refine (M.coe.radius_le_eccent (u := center)).trans ?_
        rw [SimpleGraph.eccent_le_iff]
        intro z
        have hnail_dist : ∀ u : Fin t,
            M.coe.edist center ⟨fn u, hfn_mem u⟩ ≤ ((2 * r + 1 : ℕ) : ℕ∞) := by
          intro u
          by_cases hu : i₀ = u
          · subst hu; simp [center]
          · calc M.coe.edist center ⟨fn u, hfn_mem u⟩
                ≤ ((liftWalk hu).length : ℕ∞) := M.coe.edist_le (liftWalk hu)
              _ = ((P hu).length : ℕ∞) := by rw [hlift_len hu]
              _ ≤ ((2 * r + 1 : ℕ) : ℕ∞) := Nat.cast_le.mpr (hlen hu)
        rcases z.2 with hz0 | ⟨u, v, e, hze⟩
        · have hz_eq : z = center := Subtype.ext hz0
          rw [hz_eq]; simp
        · have hzm : z ∈ (liftWalk e).support := (hlift_supp e z).mpr hze
          obtain ⟨hd1, hd2, hsum⟩ := walk_split_edist_le (liftWalk e) hzm
          rw [hlift_len e] at hsum
          have hsum_le : ((liftWalk e).takeUntil z hzm).length +
              ((liftWalk e).dropUntil z hzm).length ≤ 2 * r + 1 :=
            hsum.le.trans (hlen e)
          rcases le_or_gt ((liftWalk e).takeUntil z hzm).length r with h1 | h1
          · calc M.coe.edist center z
                ≤ M.coe.edist center ⟨fn u, hfn_mem u⟩ +
                    M.coe.edist ⟨fn u, hfn_mem u⟩ z := M.coe.edist_triangle
              _ ≤ ((2 * r + 1 : ℕ) : ℕ∞) + (r : ℕ∞) :=
                  add_le_add (hnail_dist u) (hd1.trans (Nat.cast_le.mpr h1))
              _ = ((3 * r + 1 : ℕ) : ℕ∞) := by norm_cast; omega
          · have h2 : ((liftWalk e).dropUntil z hzm).length ≤ r := by omega
            calc M.coe.edist center z
                ≤ M.coe.edist center ⟨fn v, hfn_mem v⟩ +
                    M.coe.edist ⟨fn v, hfn_mem v⟩ z := M.coe.edist_triangle
              _ = M.coe.edist center ⟨fn v, hfn_mem v⟩ +
                    M.coe.edist z ⟨fn v, hfn_mem v⟩ := by
                  rw [M.coe.edist_comm (u := ⟨fn v, hfn_mem v⟩) (v := z)]
              _ ≤ ((2 * r + 1 : ℕ) : ℕ∞) + (r : ℕ∞) :=
                  add_le_add (hnail_dist v) (hd2.trans (Nat.cast_le.mpr h2))
              _ = ((3 * r + 1 : ℕ) : ℕ∞) := by norm_cast; omega
      have htw_M : M.coe.treewidth ≤ f (3 * r + 1) := hf (3 * r + 1) G hG M hrad_M
      have htw_Kt : (completeGraph (Fin t)).treewidth ≤ M.coe.treewidth :=
        htop_M.isMinor.treewidth_le
      rw [SimpleGraph.treewidth_completeGraph_fin] at htw_Kt
      have ht_le : t ≤ f (3 * r + 1) + 1 := by omega
      exact_mod_cast ht_le
  exact lt_of_le_of_lt hle (by exact_mod_cast Nat.lt_succ_self (f (3 * r + 1) + 1))

end SparsityClasses

/-! ### 3. Transitive Fraternal Augmentations and $p$-Centered Colorings -/

section AugmentationAndColoring

variable {V α : Type*}

/-- A directed graph `H` on `V` is a **1-transitive fraternal augmentation** of `D`
(`main.tex:661-671`) if `D ≤ H`, every directed path `x → z → y` (`x ≠ y`) in `D` yields
an arc `x → y` in `H` (transitivity), and every common-target pair `x → z` and `y → z`
(`x ≠ y`) in `D` yields `x → y` or `y → x` in `H` (fraternity). -/
def IsOneTransitiveFraternalAugmentation (D H : Digraph V) : Prop :=
  D ≤ H ∧
    (∀ x y z : V, x ≠ y → D.Adj x z → D.Adj z y → H.Adj x y) ∧
    (∀ x y z : V, x ≠ y → D.Adj x z → D.Adj y z → H.Adj x y ∨ H.Adj y x)

/-- Characterization of `IsOneTransitiveFraternalAugmentation`. -/
theorem isOneTransitiveFraternalAugmentation_iff (D H : Digraph V) :
    IsOneTransitiveFraternalAugmentation D H ↔
      D ≤ H ∧
        (∀ x y z : V, x ≠ y → D.Adj x z → D.Adj z y → H.Adj x y) ∧
        (∀ x y z : V, x ≠ y → D.Adj x z → D.Adj y z → H.Adj x y ∨ H.Adj y x) :=
  Iff.rfl

/-- A finite sequence `seq : Fin (n + 1) → Digraph V` is a **transitive fraternal
augmentation** of `D` (`main.tex:672-676`) if `seq 0 = D` and each `seq (i + 1)` is a
1-transitive fraternal augmentation of `seq i`. -/
def IsTransitiveFraternalAugmentation (D : Digraph V) {n : ℕ}
    (seq : Fin (n + 1) → Digraph V) : Prop :=
  seq 0 = D ∧
    ∀ i : Fin n, IsOneTransitiveFraternalAugmentation (seq i.castSucc) (seq i.succ)

/-- Every transitive fraternal augmentation sequence is monotone in the subgraph order. -/
theorem IsTransitiveFraternalAugmentation.mono {D : Digraph V} {n : ℕ}
    {seq : Fin (n + 1) → Digraph V} (h : IsTransitiveFraternalAugmentation D seq)
    {i j : Fin (n + 1)} (hij : i ≤ j) : seq i ≤ seq j := by
  induction n with
  | zero =>
    have : i = j := Fin.ext (by omega)
    subst this; exact le_rfl
  | succ m ih =>
    by_cases hj : j = Fin.last (m + 1)
    · subst hj
      by_cases hi : i = Fin.last (m + 1)
      · subst hi; exact le_rfl
      · have hi' : i.val ≤ m := Nat.lt_succ_iff.mp (Fin.val_lt_last hi)
        have hstep := (h.2 ⟨m, Nat.lt_succ_self m⟩).1
        have hpre : IsTransitiveFraternalAugmentation D (fun k : Fin (m + 1) ↦ seq k.castSucc) :=
          ⟨h.1, fun k ↦ h.2 k.castSucc⟩
        have hle := ih hpre (i := ⟨i.val, Nat.lt_succ_of_le hi'⟩) (j := Fin.last m) hi'
        exact hle.trans hstep
    · have hj' : j.val ≤ m := Nat.lt_succ_iff.mp (Fin.val_lt_last hj)
      have hi' : i.val ≤ m := le_trans hij hj'
      have hpre : IsTransitiveFraternalAugmentation D (fun k : Fin (m + 1) ↦ seq k.castSucc) :=
        ⟨h.1, fun k ↦ h.2 k.castSucc⟩
      exact ih hpre (i := ⟨i.val, Nat.lt_succ_of_le hi'⟩) (j := ⟨j.val, Nat.lt_succ_of_le hj'⟩) hij

/-- A **centered coloring** of `G`: every nonempty connected subgraph `H` of `G` has a color
appearing on a unique vertex of `H`. -/
def IsCenteredColoring (G : SimpleGraph V) (φ : V → α) : Prop :=
  ∀ H : G.Subgraph, H.Connected → ∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v

/-- Unfolding characterization of `IsCenteredColoring`. -/
theorem isCenteredColoring_iff (G : SimpleGraph V) (φ : V → α) :
    IsCenteredColoring G φ ↔
      ∀ H : G.Subgraph, H.Connected → ∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v :=
  Iff.rfl

/-- A **$p$-centered coloring** of `G` (Definition 7, `main.tex:679-685`): every connected
subgraph `H` of `G` either has a vertex of unique color or uses strictly more than `p`
colors. -/
def IsPCenteredColoring (G : SimpleGraph V) (p : ℕ) (φ : V → α) : Prop :=
  ∀ H : G.Subgraph, H.Connected →
    (∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v) ∨ (p : ℕ∞) < (φ '' H.verts).encard

/-- Unfolding characterization of `IsPCenteredColoring`. -/
theorem isPCenteredColoring_iff (G : SimpleGraph V) (p : ℕ) (φ : V → α) :
    IsPCenteredColoring G p φ ↔
      ∀ H : G.Subgraph, H.Connected →
        (∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v) ∨ (p : ℕ∞) < (φ '' H.verts).encard :=
  Iff.rfl

/-- Every full centered coloring is a `p`-centered coloring for every `p : ℕ`. -/
theorem IsCenteredColoring.isPCenteredColoring {G : SimpleGraph V} {φ : V → α}
    (h : IsCenteredColoring G φ) (p : ℕ) : IsPCenteredColoring G p φ :=
  fun H hH ↦ Or.inl (h H hH)

/-- Equivalence between `IsPCenteredColoring` and the paper's color-subset induced-subgraph
formulation (`main.tex:681-684`): every connected subgraph induced on vertices of at most `p`
colors has a color appearing exactly once. -/
theorem isPCenteredColoring_iff_color_subset (G : SimpleGraph V) (p : ℕ) (φ : V → α) :
    IsPCenteredColoring G p φ ↔
      ∀ (C : Set α), C.encard ≤ p →
        ∀ (H : G.Subgraph), H.Connected → H.IsInduced → H.verts ⊆ φ ⁻¹' C →
          ∃ v ∈ H.verts, ∀ w ∈ H.verts, φ w = φ v → w = v := by
  constructor
  · intro hφ C hC H hH _ hsub
    rcases hφ H hH with huniq | hgt
    · exact huniq
    · exfalso
      have hle : (φ '' H.verts).encard ≤ C.encard :=
        Set.encard_le_encard (Set.image_subset_iff.mpr hsub)
      exact not_lt_of_ge (hle.trans hC) hgt
  · intro h H hH
    by_cases hcard : (φ '' H.verts).encard ≤ p
    · left
      let Hind : G.Subgraph := Subgraph.induce ⊤ H.verts
      have hconn_ind : Hind.Connected := by
        rw [Subgraph.connected_iff]
        refine ⟨?_, hH.nonempty⟩
        rw [Subgraph.preconnected_iff]
        intro ⟨u, hu⟩ ⟨v, hv⟩
        let hom : H.coe →g Hind.coe :=
          { toFun := fun x ↦ ⟨x.1, x.2⟩
            map_rel' := fun {a b} hadj ↦ ⟨a.2, b.2, H.adj_sub hadj⟩ }
        exact (hH.preconnected.coe ⟨u, hu⟩ ⟨v, hv⟩).map hom
      have hisind : Hind.IsInduced := by
        intro u hu v hv hadj
        exact ⟨hu, hv, hadj⟩
      have hsub : Hind.verts ⊆ φ ⁻¹' (φ '' H.verts) := fun v hv ↦ ⟨v, hv, rfl⟩
      exact h (φ '' H.verts) hcard Hind hconn_ind hisind hsub
    · exact Or.inr (lt_of_not_ge hcard)

end AugmentationAndColoring

/-! ### 4. Erdős–Rényi Edge Probability and Subpolynomial Degree Growth -/

section ErdosRenyiSetup

/-- Clamped edge probability $d / n \in [0, 1]$ for the Erdős–Rényi random graph $G(n, d/n)$.
When `0 ≤ d ≤ n` and `0 < n`, its real value equals `d / n`. -/
noncomputable def edgeProb (d : ℝ) (n : ℕ) : unitInterval :=
  ⟨max 0 (min 1 (d / (n : ℝ))), le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

/-- When `0 ≤ d ≤ n`, the real value of `edgeProb d n` is `d / n`. -/
theorem coe_edgeProb {d : ℝ} {n : ℕ} (hd0 : 0 ≤ d) (hdn : d ≤ n) :
    (edgeProb d n : ℝ) = d / (n : ℝ) := by
  have h0 : 0 ≤ d / (n : ℝ) := div_nonneg hd0 (Nat.cast_nonneg n)
  have h1 : d / (n : ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · exact (div_le_one (Nat.cast_pos.mpr hn)).mpr hdn
  simp [edgeProb, min_eq_right h1, max_eq_right h0]

/-- Monotonicity of `edgeProb` in `d`. -/
theorem edgeProb_mono {d₁ d₂ : ℝ} (h : d₁ ≤ d₂) (n : ℕ) :
    (edgeProb d₁ n : ℝ) ≤ (edgeProb d₂ n : ℝ) := by
  simp only [edgeProb]
  exact max_le_max_left 0 (min_le_min_left 1 (div_le_div_of_nonneg_right h (Nat.cast_nonneg n)))

/-- Subpolynomial growth $d(n) = n^{o(1)}$ (`main.tex:481`): there exists a function
`g : ℕ → ℝ` tending to `0` at `∞` such that `d n ≤ (n : ℝ) ^ g n` eventually. -/
def IsSubpolynomial (d : ℕ → ℝ) : Prop :=
  ∃ g : ℕ → ℝ, Tendsto g atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop, d n ≤ (n : ℝ) ^ (g n)

/-- Characterization of `IsSubpolynomial d`. -/
theorem isSubpolynomial_iff {d : ℕ → ℝ} :
    IsSubpolynomial d ↔
      ∃ g : ℕ → ℝ, Tendsto g atTop (nhds 0) ∧ ∀ᶠ n : ℕ in atTop, d n ≤ (n : ℝ) ^ (g n) :=
  Iff.rfl

/-- Every `d(n) = n^{o(1)}` admits a strictly positive monotone decreasing upper exponent
`g : ℕ → ℝ` tending to `0` with `d n ≤ (n : ℝ) ^ (g n)` eventually (`main.tex:488-489`). -/
theorem IsSubpolynomial.exists_antitone_pos {d : ℕ → ℝ} (hd : IsSubpolynomial d) :
    ∃ g : ℕ → ℝ, Antitone g ∧ (∀ n, 0 < g n) ∧ Tendsto g atTop (nhds 0) ∧
      ∀ᶠ n : ℕ in atTop, d n ≤ (n : ℝ) ^ (g n) := by
  obtain ⟨g₀, hg₀_lim, hg₀_le⟩ := hd
  have hlt1 : ∀ᶠ m : ℕ in atTop, g₀ m < 1 :=
    hg₀_lim.eventually (Iio_mem_nhds zero_lt_one)
  rw [Filter.eventually_atTop] at hlt1
  obtain ⟨M, hM⟩ := hlt1
  have hbdd : ∀ n : ℕ, BddAbove (Set.range fun k : ℕ ↦ max (g₀ (n + k)) 0) := by
    intro n
    let B : ℝ := max 1 (Finset.sup' (Finset.range (M + 1)) ⟨0, by simp⟩
      (fun j ↦ max (g₀ j) 0))
    refine ⟨B, ?_⟩
    rintro _ ⟨k, rfl⟩
    by_cases hnk : n + k ≤ M
    · exact le_trans (Finset.le_sup' (f := fun j ↦ max (g₀ j) 0)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hnk))) (le_max_right _ _)
    · exact le_trans (max_le (hM (n + k) (by omega)).le zero_le_one) (le_max_left _ _)
  let s : ℕ → ℝ := fun n ↦ ⨆ k : ℕ, max (g₀ (n + k)) 0
  let g : ℕ → ℝ := fun n ↦ s n + 1 / ((n : ℝ) + 1)
  have hs_nonneg : ∀ n, 0 ≤ s n := fun n ↦
    le_trans (le_max_right (g₀ (n + 0)) 0) (le_ciSup (hbdd n) 0)
  have hle_s : ∀ n, g₀ n ≤ s n := fun n ↦
    le_trans (le_max_left (g₀ (n + 0)) 0) (le_ciSup (hbdd n) 0)
  have hg_anti : Antitone g := by
    intro n₁ n₂ hle
    refine add_le_add ?_ ?_
    · refine ciSup_le fun k ↦ ?_
      have hidx : n₂ + k = n₁ + ((n₂ - n₁) + k) := by omega
      rw [hidx]
      exact le_ciSup (hbdd n₁) ((n₂ - n₁) + k)
    · exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hg_pos : ∀ n, 0 < g n := fun n ↦ add_pos_of_nonneg_of_pos (hs_nonneg n) (by positivity)
  have hg_lim : Tendsto g atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε2 : 0 < ε / 2 := half_pos hε
    have hev : ∀ᶠ m : ℕ in atTop, g₀ m < ε / 2 :=
      hg₀_lim.eventually (Iio_mem_nhds hε2)
    rw [Filter.eventually_atTop] at hev
    obtain ⟨N₁, hN₁⟩ := hev
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (2 / ε)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (hg_pos n)]
    have hs_le : s n ≤ ε / 2 := ciSup_le fun k ↦
      max_le (hN₁ (n + k) (le_trans (le_max_left _ _) (le_trans hn (Nat.le_add_right n k)))).le
        hε2.le
    have hinv_lt : 1 / ((n : ℝ) + 1) < ε / 2 := by
      have hn2 : (N₂ : ℝ) ≤ n := Nat.cast_le.mpr (le_trans (le_max_right _ _) hn)
      have hgt : 2 / ε < (n : ℝ) + 1 := lt_of_lt_of_le hN₂ (by linarith)
      rw [div_lt_iff₀ (by positivity)]
      have hmul := (div_lt_iff₀ hε).mp hgt
      linarith
    linarith
  have hg_dom : ∀ᶠ n : ℕ in atTop, d n ≤ (n : ℝ) ^ (g n) := by
    filter_upwards [hg₀_le, Filter.eventually_ge_atTop 1] with n hdn hn1
    have hn_ge : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hg0_le_g : g₀ n ≤ g n := le_trans (hle_s n) (le_add_of_nonneg_right (by positivity))
    exact hdn.trans (Real.rpow_le_rpow_of_exponent_le hn_ge hg0_le_g)
  exact ⟨g, hg_anti, hg_pos, hg_lim, hg_dom⟩

end ErdosRenyiSetup

end Papers.arxiv_1709_09152
