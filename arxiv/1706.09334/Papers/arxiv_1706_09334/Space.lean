module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Nenzi, Luca Bortolussi,
   Vincenzo Ciancia, Michele Loreti, and Mieke Massink, "Qualitative and Quantitative Monitoring
   of Spatio-Temporal Properties with SSTL", arXiv:1706.09334v4,
   https://arxiv.org/abs/1706.09334v4, LMCS 14(4:2), 2018, doi:10.23638/LMCS-14(4:2)2018.
   Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md in this package.
-/

public import PaperLib.Combinatorics.WeightedGraph.Metric
public import PaperLib.Topology.Sets.CechClosure
public import Mathlib.Basic.ENNReal.Operations

import Mathlib.Data.Fintype.List
import Mathlib.Tactic.Linarith

/-!
# Spatial Models for SSTL: Weighted Undirected Graphs and Čech Closure Spaces

Formalizes the discrete spatial models of SSTL (`arXiv:1706.09334v4`, Sections 2.1–2.2):
finite weighted undirected graphs `WeightedSpace L` with positive symmetric edge weights,
shortest-path weighted extended distance `WeightedSpace.weightedEDist`, distance bands
$L^{\ell}_{[d_1, d_2]}$, the quasi-discrete Čech closure operator $\mathcal{C}_E$, and the
external boundary $B^+(A) = \mathcal{C}_E(A) \setminus A$.

## Main declarations

- `Papers.arxiv_1706_09334.WeightedSpace`: weighted undirected graph `(L, E, w)` with positive
  symmetric edge weights `SimpleGraph.IsPosEdgeWeight`.
- `Papers.arxiv_1706_09334.WeightedSpace.weightedEDist`: extended shortest-path weighted distance
  in `ℝ≥0∞` (returning `⊤` for unreachable pairs without assuming connectedness).
- `Papers.arxiv_1706_09334.WeightedSpace.distBand`,
  `Papers.arxiv_1706_09334.WeightedSpace.distBandFinset`: distance band $L^{\ell}_{[d_1, d_2]}$
  of locations reachable from $\ell$ at distance in $[d_1, d_2]$.
- `Papers.arxiv_1706_09334.WeightedSpace.cechClosureOp`,
  `Papers.arxiv_1706_09334.WeightedSpace.isCechClosureOp_cechClosureOp`: the quasi-discrete Čech
  closure operator induced by adjacency.
- `Papers.arxiv_1706_09334.WeightedSpace.externalBoundary`,
  `Papers.arxiv_1706_09334.WeightedSpace.externalBoundaryFinset`: external boundary $B^+(A)$ of a
  subset of locations, with $B^+(A) = \mathcal{C}_E(A) \setminus A$.
- `Papers.arxiv_1706_09334.WeightedSpace.exists_isPath_weight_eq_weightedDist`: attainment of
  shortest-path weight by a simple path on finite graphs.

## Source correspondence

- `background.tex`, Section 2.1 (Definitions 2.1–2.2, Remark 2.3, $L^\ell_{[d_1,d_2]}$):
  `WeightedSpace`, `WeightedSpace.weightedEDist`, `WeightedSpace.distBand`.
- `background.tex`, Section 2.2 (Definition 2.4, $B^+(A)$ and Čech closure spaces):
  `WeightedSpace.cechClosureOp`, `WeightedSpace.isCechClosureOp_cechClosureOp`,
  `WeightedSpace.externalBoundary`, `WeightedSpace.externalBoundary_eq_cechClosureOp_sdiff`.
-/

public section

namespace Papers.arxiv_1706_09334

open scoped ENNReal

/-- A weighted undirected spatial model on a type `L` of locations, consisting of a simple graph
`graph` and a positive symmetric edge weight `weight`. -/
@[ext]
structure WeightedSpace (L : Type*) where
  /-- The underlying undirected adjacency graph on locations. -/
  graph : SimpleGraph L
  /-- Edge weight (cost) function between locations. -/
  weight : L → L → ℝ
  /-- Positivity and symmetry of edge weights. -/
  posEdgeWeight : graph.IsPosEdgeWeight weight

namespace WeightedSpace

section Distance

variable {L : Type*} (G : WeightedSpace L)

/-- The extended weighted shortest-path distance between locations `ℓ` and `ℓ'` in `G`, defined as
the infimum of walk weights in `ℝ≥0∞` (equal to `⊤` when `ℓ` and `ℓ'` are unreachable). -/
@[expose] noncomputable def weightedEDist (ℓ ℓ' : L) : ℝ≥0∞ :=
  ⨅ p : G.graph.Walk ℓ ℓ', ENNReal.ofReal (p.weight G.weight)

lemma weightedEDist_def (ℓ ℓ' : L) :
    G.weightedEDist ℓ ℓ' = ⨅ p : G.graph.Walk ℓ ℓ', ENNReal.ofReal (p.weight G.weight) := rfl

/-- The weighted extended distance is at most `ENNReal.ofReal (p.weight G.weight)` for any walk
`p` from `ℓ` to `ℓ'`. -/
lemma weightedEDist_le_ofReal_weight {ℓ ℓ' : L} (p : G.graph.Walk ℓ ℓ') :
    G.weightedEDist ℓ ℓ' ≤ ENNReal.ofReal (p.weight G.weight) :=
  iInf_le (fun q : G.graph.Walk ℓ ℓ' ↦ ENNReal.ofReal (q.weight G.weight)) p

/-- For reachable locations `ℓ` and `ℓ'`, `weightedEDist` equals `ENNReal.ofReal` of
`SimpleGraph.weightedDist`. -/
theorem weightedEDist_eq_ofReal_weightedDist {ℓ ℓ' : L} (h : G.graph.Reachable ℓ ℓ') :
    G.weightedEDist ℓ ℓ' = ENNReal.ofReal (G.graph.weightedDist G.weight ℓ ℓ') := by
  have hnn : ∀ ⦃x y : L⦄, G.graph.Adj x y → 0 ≤ G.weight x y := fun _ _ hadj ↦
    G.posEdgeWeight.nonneg hadj
  refine le_antisymm ?_ ?_
  · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
    have hne : {r : ℝ | ∃ p : G.graph.Walk ℓ ℓ', p.weight G.weight = r}.Nonempty :=
      let ⟨p⟩ := h; ⟨p.weight G.weight, p, rfl⟩
    have hε' : (0 : ℝ) < ε := NNReal.coe_pos.mpr hε
    obtain ⟨_, ⟨p, rfl⟩, hp⟩ :=
      exists_lt_of_csInf_lt hne (lt_add_of_pos_right (G.graph.weightedDist G.weight ℓ ℓ') hε')
    have hwd : 0 ≤ G.graph.weightedDist G.weight ℓ ℓ' :=
      SimpleGraph.weightedDist_nonneg hnn ℓ ℓ'
    refine (G.weightedEDist_le_ofReal_weight p).trans ?_
    refine (ENNReal.ofReal_le_ofReal hp.le).trans_eq ?_
    rw [ENNReal.ofReal_add hwd hε'.le, ENNReal.ofReal_coe_nnreal]
  · refine le_iInf fun p ↦ ?_
    exact ENNReal.ofReal_le_ofReal (SimpleGraph.weightedDist_le_weight hnn p)

/-- Two locations have `weightedEDist = ⊤` if and only if they are not reachable in `G.graph`. -/
@[simp]
theorem weightedEDist_eq_top_iff {ℓ ℓ' : L} :
    G.weightedEDist ℓ ℓ' = ⊤ ↔ ¬ G.graph.Reachable ℓ ℓ' := by
  constructor
  · intro htop hreach
    rw [G.weightedEDist_eq_ofReal_weightedDist hreach] at htop
    exact ENNReal.ofReal_ne_top htop
  · intro hnot
    have : IsEmpty (G.graph.Walk ℓ ℓ') := ⟨fun p ↦ hnot ⟨p⟩⟩
    rw [weightedEDist_def, iInf_of_isEmpty]
    exact sInf_empty

/-- Two locations have finite `weightedEDist` if and only if they are reachable in `G.graph`. -/
theorem weightedEDist_lt_top_iff {ℓ ℓ' : L} :
    G.weightedEDist ℓ ℓ' < ⊤ ↔ G.graph.Reachable ℓ ℓ' := by
  rw [lt_top_iff_ne_top, ne_eq, G.weightedEDist_eq_top_iff, not_not]

/-- Distance from a location to itself is `0`. -/
@[simp, grind =]
theorem weightedEDist_self (ℓ : L) : G.weightedEDist ℓ ℓ = 0 := by
  rw [G.weightedEDist_eq_ofReal_weightedDist SimpleGraph.Reachable.rfl,
    SimpleGraph.weightedDist_self (fun _ _ h ↦ G.posEdgeWeight.nonneg h) ℓ, ENNReal.ofReal_zero]

/-- Weighted extended distance is symmetric. -/
theorem weightedEDist_comm (ℓ ℓ' : L) : G.weightedEDist ℓ ℓ' = G.weightedEDist ℓ' ℓ := by
  by_cases h : G.graph.Reachable ℓ ℓ'
  · have h' : G.graph.Reachable ℓ' ℓ := h.symm
    rw [G.weightedEDist_eq_ofReal_weightedDist h, G.weightedEDist_eq_ofReal_weightedDist h',
      SimpleGraph.weightedDist_symm G.posEdgeWeight.symm]
  · have h' : ¬ G.graph.Reachable ℓ' ℓ := fun hs ↦ h hs.symm
    rw [G.weightedEDist_eq_top_iff.mpr h, G.weightedEDist_eq_top_iff.mpr h']

/-- Triangle inequality for `weightedEDist`, holding without assuming connectedness. -/
theorem weightedEDist_triangle (ℓ₁ ℓ₂ ℓ₃ : L) :
    G.weightedEDist ℓ₁ ℓ₃ ≤ G.weightedEDist ℓ₁ ℓ₂ + G.weightedEDist ℓ₂ ℓ₃ := by
  by_cases h12 : G.graph.Reachable ℓ₁ ℓ₂
  · by_cases h23 : G.graph.Reachable ℓ₂ ℓ₃
    · rw [G.weightedEDist_eq_ofReal_weightedDist (h12.trans h23),
        G.weightedEDist_eq_ofReal_weightedDist h12,
        G.weightedEDist_eq_ofReal_weightedDist h23]
      have hnn : ∀ ⦃x y : L⦄, G.graph.Adj x y → 0 ≤ G.weight x y := fun _ _ h ↦
        G.posEdgeWeight.nonneg h
      rw [← ENNReal.ofReal_add (SimpleGraph.weightedDist_nonneg hnn ℓ₁ ℓ₂)
        (SimpleGraph.weightedDist_nonneg hnn ℓ₂ ℓ₃)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hne12 : {r : ℝ | ∃ p : G.graph.Walk ℓ₁ ℓ₂, p.weight G.weight = r}.Nonempty :=
        let ⟨p⟩ := h12; ⟨p.weight G.weight, p, rfl⟩
      have hne23 : {r : ℝ | ∃ q : G.graph.Walk ℓ₂ ℓ₃, q.weight G.weight = r}.Nonempty :=
        let ⟨q⟩ := h23; ⟨q.weight G.weight, q, rfl⟩
      have hstep1 : ∀ p : G.graph.Walk ℓ₁ ℓ₂,
          G.graph.weightedDist G.weight ℓ₁ ℓ₃ - p.weight G.weight ≤
            G.graph.weightedDist G.weight ℓ₂ ℓ₃ := by
        intro p
        refine le_csInf hne23 ?_
        rintro _ ⟨q, rfl⟩
        have hle := SimpleGraph.weightedDist_le_weight hnn (p.append q)
        rw [SimpleGraph.Walk.weight_append] at hle
        linarith
      have hstep2 : G.graph.weightedDist G.weight ℓ₁ ℓ₃ -
          G.graph.weightedDist G.weight ℓ₂ ℓ₃ ≤ G.graph.weightedDist G.weight ℓ₁ ℓ₂ := by
        refine le_csInf hne12 ?_
        rintro _ ⟨p, rfl⟩
        linarith [hstep1 p]
      linarith
    · rw [G.weightedEDist_eq_top_iff.mpr h23, add_top]
      exact le_top
  · rw [G.weightedEDist_eq_top_iff.mpr h12, top_add]
    exact le_top

/-- On a locally finite weighted graph, `weightedEDist` is `0` if and only if the two locations
coincide. -/
theorem weightedEDist_eq_zero_iff [G.graph.LocallyFinite] {ℓ ℓ' : L} :
    G.weightedEDist ℓ ℓ' = 0 ↔ ℓ = ℓ' := by
  constructor
  · intro h0
    by_cases hreach : G.graph.Reachable ℓ ℓ'
    · by_contra hne
      have hnb : (G.graph.neighborFinset ℓ).Nonempty := by
        obtain ⟨p⟩ := hreach
        cases p with
        | nil => exact absurd rfl hne
        | cons hadj _ => exact ⟨_, (G.graph.mem_neighborFinset ℓ _).mpr hadj⟩
      let r : ℝ := (G.graph.neighborFinset ℓ).inf' hnb (fun y ↦ G.weight ℓ y)
      have hr_pos : 0 < r := (Finset.lt_inf'_iff hnb).mpr fun y hy ↦
        G.posEdgeWeight.pos ((G.graph.mem_neighborFinset ℓ y).mp hy)
      have hne_set : {t : ℝ | ∃ p : G.graph.Walk ℓ ℓ', p.weight G.weight = t}.Nonempty :=
        let ⟨p⟩ := hreach; ⟨p.weight G.weight, p, rfl⟩
      have hr_le : r ≤ G.graph.weightedDist G.weight ℓ ℓ' := by
        refine le_csInf hne_set ?_
        rintro _ ⟨p, rfl⟩
        cases p with
        | nil => exact absurd rfl hne
        | cons hadj q =>
          have hr1 : r ≤ G.weight ℓ _ :=
            Finset.inf'_le (fun y ↦ G.weight ℓ y) ((G.graph.mem_neighborFinset ℓ _).mpr hadj)
          have hq : 0 ≤ q.weight G.weight :=
            q.weight_nonneg fun _ _ h' ↦ G.posEdgeWeight.nonneg h'
          rw [SimpleGraph.Walk.weight_cons]
          linarith
      rw [G.weightedEDist_eq_ofReal_weightedDist hreach, ENNReal.ofReal_eq_zero] at h0
      linarith
    · rw [G.weightedEDist_eq_top_iff.mpr hreach] at h0
      exact absurd h0 ENNReal.top_ne_zero
  · rintro rfl
    exact G.weightedEDist_self ℓ

/-- On a finite graph, every reachable pair of locations is joined by a simple path whose weight
attains `SimpleGraph.weightedDist`. -/
theorem exists_isPath_weight_eq_weightedDist [Finite L] {ℓ ℓ' : L}
    (hreach : G.graph.Reachable ℓ ℓ') :
    ∃ p : G.graph.Walk ℓ ℓ', p.IsPath ∧
      p.weight G.weight = G.graph.weightedDist G.weight ℓ ℓ' := by
  classical
  let _ : Fintype L := Fintype.ofFinite L
  let P : Set (G.graph.Walk ℓ ℓ') := {p : G.graph.Walk ℓ ℓ' | p.IsPath}
  have hp0 : hreach.some.bypass ∈ P := SimpleGraph.Walk.bypass_isPath _
  have hP_fin : P.Finite := by
    let Lnd : Set (List L) := {l : List L | l.Nodup}
    have hLnd_fin : Lnd.Finite :=
      (Set.finite_range fun l : {l : List L // l.Nodup} ↦ l.1).subset fun l hl ↦
        ⟨⟨l, hl⟩, rfl⟩
    exact (hLnd_fin.preimage SimpleGraph.Walk.support_injective.injOn).subset fun p hp ↦
      hp.support_nodup
  let W_fin : Finset ℝ := (hP_fin.image (SimpleGraph.Walk.weight G.weight)).toFinset
  have hW_ne : W_fin.Nonempty :=
    ⟨hreach.some.bypass.weight G.weight,
      (hP_fin.image _).mem_toFinset.mpr ⟨hreach.some.bypass, hp0, rfl⟩⟩
  obtain ⟨p_min, hp_min, hp_min_eq⟩ :=
    (hP_fin.image (SimpleGraph.Walk.weight G.weight)).mem_toFinset.mp (W_fin.min'_mem hW_ne)
  have hnn : ∀ ⦃x y : L⦄, G.graph.Adj x y → 0 ≤ G.weight x y := fun _ _ h ↦
    G.posEdgeWeight.nonneg h
  refine ⟨p_min, hp_min, le_antisymm ?_ (SimpleGraph.weightedDist_le_weight hnn p_min)⟩
  refine le_csInf ⟨hreach.some.bypass.weight G.weight, hreach.some.bypass, rfl⟩ ?_
  rintro _ ⟨q, rfl⟩
  have hmem : q.bypass.weight G.weight ∈ W_fin :=
    (hP_fin.image _).mem_toFinset.mpr ⟨q.bypass, SimpleGraph.Walk.bypass_isPath q, rfl⟩
  exact (show p_min.weight G.weight ≤ q.bypass.weight G.weight from
    hp_min_eq ▸ W_fin.min'_le _ hmem).trans (q.weight_bypass_le hnn)

end Distance

section SpatialOperators

variable {L : Type*} (G : WeightedSpace L)

/-- The distance band $L^{\ell}_{[d_1, d_2]}$ of locations reachable from `ℓ` at weighted
shortest-path distance in `[d₁, d₂]`. -/
@[expose] def distBand (ℓ : L) (d₁ d₂ : ℝ) : Set L :=
  {ℓ' : L | G.graph.Reachable ℓ ℓ' ∧
    d₁ ≤ G.graph.weightedDist G.weight ℓ ℓ' ∧
    G.graph.weightedDist G.weight ℓ ℓ' ≤ d₂}

lemma mem_distBand_iff {ℓ ℓ' : L} {d₁ d₂ : ℝ} :
    ℓ' ∈ G.distBand ℓ d₁ d₂ ↔
      G.graph.Reachable ℓ ℓ' ∧
        d₁ ≤ G.graph.weightedDist G.weight ℓ ℓ' ∧
        G.graph.weightedDist G.weight ℓ ℓ' ≤ d₂ := Iff.rfl

/-- Symmetry of distance band membership: `ℓ' ∈ G.distBand ℓ d₁ d₂ ↔ ℓ ∈ G.distBand ℓ' d₁ d₂`. -/
theorem mem_distBand_comm {ℓ ℓ' : L} {d₁ d₂ : ℝ} :
    ℓ' ∈ G.distBand ℓ d₁ d₂ ↔ ℓ ∈ G.distBand ℓ' d₁ d₂ := by
  simp only [mem_distBand_iff, SimpleGraph.weightedDist_symm G.posEdgeWeight.symm ℓ ℓ']
  exact ⟨fun ⟨hr, h1, h2⟩ ↦ ⟨hr.symm, h1, h2⟩, fun ⟨hr, h1, h2⟩ ↦ ⟨hr.symm, h1, h2⟩⟩

/-- When `d₂ ≥ 0`, the center `ℓ` lies in `G.distBand ℓ 0 d₂`. -/
@[simp]
theorem self_mem_distBand_zero {ℓ : L} {d₂ : ℝ} (hd₂ : 0 ≤ d₂) :
    ℓ ∈ G.distBand ℓ 0 d₂ := by
  refine ⟨SimpleGraph.Reachable.rfl, ?_, ?_⟩
  · rw [SimpleGraph.weightedDist_self (fun _ _ h ↦ G.posEdgeWeight.nonneg h)]
  · rw [SimpleGraph.weightedDist_self (fun _ _ h ↦ G.posEdgeWeight.nonneg h)]
    exact hd₂

/-- Monotonicity of `distBand` with respect to enlarging the interval `[d₁, d₂]`. -/
theorem distBand_subset_distBand {ℓ : L} {d₁ d₂ d₁' d₂' : ℝ} (h₁ : d₁' ≤ d₁) (h₂ : d₂ ≤ d₂') :
    G.distBand ℓ d₁ d₂ ⊆ G.distBand ℓ d₁' d₂' := fun _ ⟨hr, ha, hb⟩ ↦
  ⟨hr, h₁.trans ha, hb.trans h₂⟩

/-- Finset version of `distBand` on a finite location type. -/
@[expose] noncomputable def distBandFinset [Fintype L] (ℓ : L) (d₁ d₂ : ℝ) : Finset L :=
  (Set.toFinite (G.distBand ℓ d₁ d₂)).toFinset

@[simp]
lemma mem_distBandFinset [Fintype L] {ℓ ℓ' : L} {d₁ d₂ : ℝ} :
    ℓ' ∈ G.distBandFinset ℓ d₁ d₂ ↔ ℓ' ∈ G.distBand ℓ d₁ d₂ :=
  Set.Finite.mem_toFinset _

/-- Quasi-discrete Čech closure operator
$\mathcal{C}_E(A) = A \cup \{ \ell \mid \exists \ell' \in A,\; \ell' E \ell \}$
induced by the adjacency graph of `G`. -/
@[expose] def cechClosureOp (A : Set L) : Set L :=
  A ∪ {ℓ : L | ∃ ℓ' ∈ A, G.graph.Adj ℓ' ℓ}

lemma mem_cechClosureOp_iff {A : Set L} {ℓ : L} :
    ℓ ∈ G.cechClosureOp A ↔ ℓ ∈ A ∨ ∃ ℓ' ∈ A, G.graph.Adj ℓ' ℓ := Iff.rfl

/-- `G.cechClosureOp` is a Čech closure operator in the sense of
`TopologicalSpace.IsCechClosureOp`. -/
theorem isCechClosureOp_cechClosureOp :
    TopologicalSpace.IsCechClosureOp G.cechClosureOp := by
  rw [TopologicalSpace.isCechClosureOp_iff]
  refine ⟨?_, fun A ↦ Set.subset_union_left, fun A B ↦ ?_⟩
  · ext ℓ
    simp [cechClosureOp]
  · ext ℓ
    simp only [cechClosureOp, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · rintro ((hA | hB) | ⟨ℓ', hA | hB, hadj⟩)
      · exact Or.inl (Or.inl hA)
      · exact Or.inr (Or.inl hB)
      · exact Or.inl (Or.inr ⟨ℓ', hA, hadj⟩)
      · exact Or.inr (Or.inr ⟨ℓ', hB, hadj⟩)
    · rintro ((hA | ⟨ℓ', hA, hadj⟩) | (hB | ⟨ℓ', hB, hadj⟩))
      · exact Or.inl (Or.inl hA)
      · exact Or.inr ⟨ℓ', Or.inl hA, hadj⟩
      · exact Or.inl (Or.inr hB)
      · exact Or.inr ⟨ℓ', Or.inr hB, hadj⟩

/-- External boundary
$B^+(A) := \{\ell \in L \mid \ell \notin A \wedge \exists \ell' \in A,\, (\ell', \ell) \in E\}$
of a subset of locations `A`. -/
@[expose] def externalBoundary (A : Set L) : Set L :=
  {ℓ : L | ℓ ∉ A ∧ ∃ ℓ' ∈ A, G.graph.Adj ℓ' ℓ}

@[simp]
lemma mem_externalBoundary_iff {A : Set L} {ℓ : L} :
    ℓ ∈ G.externalBoundary A ↔ ℓ ∉ A ∧ ∃ ℓ' ∈ A, G.graph.Adj ℓ' ℓ := Iff.rfl

/-- The external boundary coincides with $\mathcal{C}_E(A) \setminus A$. -/
theorem externalBoundary_eq_cechClosureOp_sdiff (A : Set L) :
    G.externalBoundary A = G.cechClosureOp A \ A := by
  ext ℓ
  simp only [mem_externalBoundary_iff, Set.mem_sdiff, mem_cechClosureOp_iff]
  tauto

/-- Finset version of `externalBoundary` for a finite subset `A : Finset L`. -/
@[expose] noncomputable def externalBoundaryFinset [Fintype L] (A : Finset L) : Finset L :=
  (Set.toFinite (G.externalBoundary (A : Set L))).toFinset

@[simp]
lemma mem_externalBoundaryFinset [Fintype L] {A : Finset L} {ℓ : L} :
    ℓ ∈ G.externalBoundaryFinset A ↔ ℓ ∉ A ∧ ∃ ℓ' ∈ A, G.graph.Adj ℓ' ℓ := by
  simp [externalBoundaryFinset]

@[simp]
lemma coe_externalBoundaryFinset [Fintype L] (A : Finset L) :
    (G.externalBoundaryFinset A : Set L) = G.externalBoundary (A : Set L) := by
  ext ℓ
  simp

end SpatialOperators

end WeightedSpace

end Papers.arxiv_1706_09334
