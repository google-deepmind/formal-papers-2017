module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Henning Koehler, "Modular decomposition of
   transitive graphs and transitively orienting their complements", arXiv:1710.04333 (v1),
   https://arxiv.org/abs/1710.04333. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_04333.GraphOps

/-!
# Transitive Orientation of Complement Graphs

This module formalizes Section 4 of `arXiv:1710.04333v1` under standard Lean axioms, relating
Gallai's $P_3$-forcing relation on the undirected complement `ucc G` of a digraph's transitive
closure to the forcing relation on the undirected complement `ucmp G` of `G` itself:

1. **Forced orientation (`Forced`, `ForcedClosure`)**:
   direct and indirect edge-forcing relations $\Gamma$ and $\Gamma^*$ on ordered edge pairs,
   symmetry, arc reflexivity on loopless digraphs, converse (`Prod.swap` / `invEdge`) invariance,
   bridges to `SimpleGraph.ForcingAdj` and `SimpleGraph.SameEdgeClass`, and orientation propagation
   along any transitive orientation (`IsTransitiveOrientationGraph.adj_iff_of_forcedClosure`).
2. **Transfer of forcing from `ucc G` to `ucmp G`**:
   every direct forcing step in `ucc G` lifts to a forcing chain in `ucmp G` along a directed path
   in `G` (`forcedClosure_ucmp_of_forced_ucc`), hence indirect forcing transfers from `ucc G` to
   `ucmp G` (`forcedClosure_ucmp_of_forcedClosure_ucc`).
3. **Restriction of transitive orientations from `ucmp G` to `ucc G` and errata counterexamples**:
   intersecting any transitive orientation `O` of `ucmp G` with `ucc G` yields a transitive
   orientation `O ⊓ ucc G` of `ucc G` (`isTransitiveOrientationGraph_inf_ucc_of_ucmp`,
   `restrictTransitiveOrientationUcc`, `isTransitiveOrientationGraph_linearOrder_ucc_of_ucmp`),
   paired with genuine `Fin 3` counterexamples (`erratum_thm4_unrestricted_not_isOrientation` and
   `erratum_thm4_proof_forcing_consistent_not_transitive`) showing why restriction to `ucc G` is
   required and why forcing-consistency alone does not characterize transitivity on $K_3$.
4. **Transitive orientability transfer, linear-order intersection, and non-reversibility**:
   `isTransitivelyOrientable_ucc_of_ucmp`, `transitiveOrientationUccOfUcmp`, the two-linear-order
   corollary `exists_linearOrder_inter_tcl_of_isTransitivelyOrientable_ucmp`, and the `Fin 5`
   acyclic witness `exists_isAcyclic_isTransitivelyOrientable_ucc_not_ucmp` showing that `ucc G`
   may be transitively orientable when `ucmp G` is not.

## Source correspondence

- `md_transitive.tex`:
  - Definition 4 (`md_transitive.tex:764-768`): `Forced`, `ForcedClosure`,
    `IsUndirected.forced_iff`, `IsTransitiveOrientationGraph.adj_iff_of_forcedClosure`.
  - Lemma 2 (`\label{L:forcing}`, `md_transitive.tex:824-851`):
    `forcedClosure_ucmp_of_forced_ucc`, `forcedClosure_ucmp_of_forcedClosure_ucc`.
  - Theorem 4 (`\label{Th:to-tcc}`, `md_transitive.tex:855-862`):
    `isTransitiveOrientationGraph_inf_ucc_of_ucmp`, `restrictTransitiveOrientationUcc`,
    `isTransitiveOrientationGraph_linearOrder_ucc_of_ucmp`,
    `erratum_thm4_unrestricted_not_isOrientation`,
    `erratum_thm4_proof_forcing_consistent_not_transitive`.
  - Corollary 2 (`md_transitive.tex:866-874`) and Conclusion (`md_transitive.tex:928-933`):
    `isTransitivelyOrientable_ucc_of_ucmp`,
    `isComparabilityGraph_uccSimpleGraph_of_ucmpSimpleGraph`,
    `transitiveOrientationUccOfUcmp`,
    `linearizations_tcl_of_ucmp_orientation`,
    `exists_linearOrder_inter_tcl_of_isTransitivelyOrientable_ucmp`.
  - Example 8 (`\label{Ex:to-tcc}`, `md_transitive.tex:878-926`):
    `exists_isAcyclic_isTransitivelyOrientable_ucc_not_ucmp`.
-/

public section

namespace Papers.arxiv_1710_04333

open Digraph Relation SimpleGraph

section ForcingAndTransfer
variable {V : Type*}

/-! ### 1. Direct and Indirect Edge Forcing -/

/-- Direct edge-forcing relation $\Gamma$ on ordered pairs of vertices in a digraph `G`: two arcs
`e₁ = (a, b)` and `e₂ = (c, d)` of `G` directly force each other when either `a = c` and `b, d` are
unjoined in `G`, or `b = d` and `a, c` are unjoined in `G`. -/
def Forced (G : Digraph V) (e₁ e₂ : V × V) : Prop :=
  G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧
    ((e₁.1 = e₂.1 ∧ ¬ G.Adj e₁.2 e₂.2 ∧ ¬ G.Adj e₂.2 e₁.2) ∨
      (e₁.2 = e₂.2 ∧ ¬ G.Adj e₁.1 e₂.1 ∧ ¬ G.Adj e₂.1 e₁.1))

/-- Definitional unfolding of `Forced`. -/
lemma forced_def (G : Digraph V) (e₁ e₂ : V × V) :
    Forced G e₁ e₂ = (G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧
      ((e₁.1 = e₂.1 ∧ ¬ G.Adj e₁.2 e₂.2 ∧ ¬ G.Adj e₂.2 e₁.2) ∨
        (e₁.2 = e₂.2 ∧ ¬ G.Adj e₁.1 e₂.1 ∧ ¬ G.Adj e₂.1 e₁.1))) := by rfl

/-- Equivalence unfolding `Forced`. -/
@[grind =] theorem forced_iff {G : Digraph V} {e₁ e₂ : V × V} :
    Forced G e₁ e₂ ↔ G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧
      ((e₁.1 = e₂.1 ∧ ¬ G.Adj e₁.2 e₂.2 ∧ ¬ G.Adj e₂.2 e₁.2) ∨
        (e₁.2 = e₂.2 ∧ ¬ G.Adj e₁.1 e₂.1 ∧ ¬ G.Adj e₂.1 e₁.1)) := by rfl

/-- Simplified characterization of `Forced G e₁ e₂` when `G` is undirected. -/
theorem IsUndirected.forced_iff {G : Digraph V} (hG : IsUndirected G) {e₁ e₂ : V × V} :
    Forced G e₁ e₂ ↔ G.Adj e₁.1 e₁.2 ∧ G.Adj e₂.1 e₂.2 ∧
      ((e₁.1 = e₂.1 ∧ ¬ G.Adj e₁.2 e₂.2) ∨ (e₁.2 = e₂.2 ∧ ¬ G.Adj e₁.1 e₂.1)) := by
  rw [Papers.arxiv_1710_04333.forced_iff]
  simp [hG.adj_comm e₂.2 e₁.2, hG.adj_comm e₂.1 e₁.1]

/-- First arc membership from `Forced G e₁ e₂`. -/
theorem Forced.adj_left {G : Digraph V} {e₁ e₂ : V × V} (h : Forced G e₁ e₂) : G.Adj e₁.1 e₁.2 :=
  (forced_iff.mp h).1
/-- Second arc membership from `Forced G e₁ e₂`. -/
theorem Forced.adj_right {G : Digraph V} {e₁ e₂ : V × V} (h : Forced G e₁ e₂) : G.Adj e₂.1 e₂.2 :=
  (forced_iff.mp h).2.1

/-- Symmetry of the direct forcing relation `Forced G`. -/
@[symm] theorem Forced.symm {G : Digraph V} {e₁ e₂ : V × V} (h : Forced G e₁ e₂) :
    Forced G e₂ e₁ := by
  rcases forced_iff.mp h with ⟨h₁, h₂, ⟨heq, hn₁, hn₂⟩ | ⟨heq, hn₁, hn₂⟩⟩
  exacts [forced_iff.mpr ⟨h₂, h₁, .inl ⟨heq.symm, hn₂, hn₁⟩⟩,
    forced_iff.mpr ⟨h₂, h₁, .inr ⟨heq.symm, hn₂, hn₁⟩⟩]

/-- Commutativity equivalence for `Forced G`. -/
theorem forced_comm {G : Digraph V} {e₁ e₂ : V × V} : Forced G e₁ e₂ ↔ Forced G e₂ e₁ :=
  ⟨Forced.symm, Forced.symm⟩

/-- On a loopless digraph `G`, every arc `(a, b)` of `G` directly forces itself. -/
theorem Forced.refl_of_adj {G : Digraph V} (hG : G.IsLoopless) {a b : V} (hab : G.Adj a b) :
    Forced G (a, b) (a, b) :=
  forced_iff.mpr ⟨hab, hab, .inl ⟨rfl, hG.not_adj_self b, hG.not_adj_self b⟩⟩

/-- On an undirected digraph `G`, `Forced G` is invariant under reversing both ordered pairs. -/
theorem forced_swap_iff {G : Digraph V} (hG : IsUndirected G) {e₁ e₂ : V × V} :
    Forced G e₁.swap e₂.swap ↔ Forced G e₁ e₂ := by
  simp only [hG.forced_iff, Prod.fst_swap, Prod.snd_swap, hG.adj_comm e₁.2 e₁.1,
    hG.adj_comm e₂.2 e₂.1]
  exact and_congr_right fun _ ↦ and_congr_right fun _ ↦ or_comm

/-- Transitive closure $\Gamma^*$ of the direct forcing relation `Forced G`. -/
def ForcedClosure (G : Digraph V) (e₁ e₂ : V × V) : Prop := Relation.TransGen (Forced G) e₁ e₂
/-- Definitional unfolding of `ForcedClosure`. -/
lemma forcedClosure_def (G : Digraph V) (e₁ e₂ : V × V) :
    ForcedClosure G e₁ e₂ = Relation.TransGen (Forced G) e₁ e₂ := by rfl
/-- Equivalence unfolding `ForcedClosure`. -/
@[grind =] theorem forcedClosure_iff {G : Digraph V} {e₁ e₂ : V × V} :
    ForcedClosure G e₁ e₂ ↔ Relation.TransGen (Forced G) e₁ e₂ := by rfl

/-- One-step inclusion `Forced G e₁ e₂ → ForcedClosure G e₁ e₂`. -/
theorem Forced.forcedClosure {G : Digraph V} {e₁ e₂ : V × V} (h : Forced G e₁ e₂) :
    ForcedClosure G e₁ e₂ := forcedClosure_iff.mpr (.single h)

/-- Transitivity of `ForcedClosure G`. -/
@[trans] theorem ForcedClosure.trans {G : Digraph V} {e₁ e₂ e₃ : V × V}
    (h₁ : ForcedClosure G e₁ e₂) (h₂ : ForcedClosure G e₂ e₃) : ForcedClosure G e₁ e₃ :=
  forcedClosure_iff.mpr ((forcedClosure_iff.mp h₁).trans (forcedClosure_iff.mp h₂))

/-- Symmetry of `ForcedClosure G`. -/
@[symm] theorem ForcedClosure.symm {G : Digraph V} {e₁ e₂ : V × V}
    (h : ForcedClosure G e₁ e₂) : ForcedClosure G e₂ e₁ := by
  rw [forcedClosure_iff] at h ⊢
  induction h with
  | single hstep => exact .single hstep.symm
  | tail _ hstep ih => exact (TransGen.single hstep.symm).trans ih

/-- Commutativity equivalence for `ForcedClosure G`. -/
theorem forcedClosure_comm {G : Digraph V} {e₁ e₂ : V × V} :
    ForcedClosure G e₁ e₂ ↔ ForcedClosure G e₂ e₁ := ⟨ForcedClosure.symm, ForcedClosure.symm⟩

/-- On a loopless digraph `G`, every arc `(a, b)` of `G` indirectly forces itself. -/
theorem ForcedClosure.refl_of_adj {G : Digraph V} (hG : G.IsLoopless) {a b : V} (hab : G.Adj a b) :
    ForcedClosure G (a, b) (a, b) :=
  (Forced.refl_of_adj hG hab).forcedClosure

/-- On an undirected digraph `G`, `ForcedClosure G` is invariant under reversing both pairs. -/
theorem forcedClosure_swap_iff {G : Digraph V} (hG : IsUndirected G) {e₁ e₂ : V × V} :
    ForcedClosure G e₁.swap e₂.swap ↔ ForcedClosure G e₁ e₂ := by
  have haux : ∀ {p q : V × V}, ForcedClosure G p q → ForcedClosure G p.swap q.swap := by
    intro p q hpq; rw [forcedClosure_iff] at hpq ⊢
    induction hpq with
    | single h => exact .single ((forced_swap_iff hG).mpr h)
    | tail _ h ih => exact ih.tail ((forced_swap_iff hG).mpr h)
  exact ⟨fun h ↦ by simpa using haux h, haux⟩

/-- Canonical bridge from `Forced H.toDigraph` on ordered pairs to `SimpleGraph.ForcingAdj` on
unordered edges of `H`. -/
theorem Forced.toForcingAdj {H : SimpleGraph V} {a b c d : V}
    (hf : Forced H.toDigraph (a, b) (c, d)) :
    H.ForcingAdj ⟨s(a, b), H.mem_edgeSet.mpr hf.adj_left⟩
      ⟨s(c, d), H.mem_edgeSet.mpr hf.adj_right⟩ := by
  rcases ((isUndirected_toDigraph H).forced_iff.mp hf) with
    ⟨hab, hcd, ⟨rfl, hnbd⟩ | ⟨rfl, hnac⟩⟩
  · exact .inr ⟨b, a, d, hab.symm, hcd, hnbd, Sym2.eq_swap, rfl⟩
  · exact .inr ⟨a, b, c, hab, hcd.symm, hnac, rfl, Sym2.eq_swap⟩

/-- Canonical bridge from `ForcedClosure H.toDigraph` to `SimpleGraph.SameEdgeClass`. -/
theorem ForcedClosure.toSameEdgeClass {H : SimpleGraph V} {e₁ e₂ : V × V}
    (hfc : ForcedClosure H.toDigraph e₁ e₂) :
    ∃ (h₁ : s(e₁.1, e₁.2) ∈ H.edgeSet) (h₂ : s(e₂.1, e₂.2) ∈ H.edgeSet),
      H.SameEdgeClass ⟨s(e₁.1, e₁.2), h₁⟩ ⟨s(e₂.1, e₂.2), h₂⟩ := by
  rw [forcedClosure_iff] at hfc
  induction hfc with
  | @single q h =>
    exact ⟨H.mem_edgeSet.mpr h.adj_left, H.mem_edgeSet.mpr h.adj_right,
      (Forced.toForcingAdj h).sameEdgeClass⟩
  | @tail p q _ hstep ih =>
    obtain ⟨h₁, _, hsame⟩ := ih
    exact ⟨h₁, H.mem_edgeSet.mpr hstep.adj_right,
      H.sameEdgeClass_trans hsame (Forced.toForcingAdj hstep).sameEdgeClass⟩

/-- Any transitive orientation `O` of a loopless undirected digraph `H` respects one-step forcing
`Forced H`. -/
theorem IsTransitiveOrientationGraph.adj_of_forced {H O : Digraph V} (hl : H.IsLoopless)
    (hu : IsUndirected H) (hO : IsTransitiveOrientationGraph O H) {e₁ e₂ : V × V}
    (hf : Forced H e₁ e₂) (he₁ : O.Adj e₁.1 e₁.2) : O.Adj e₂.1 e₂.2 := by
  have hO' : O.IsTransitiveOrientationOf (uclSimpleGraph H) :=
    (isTransitiveOrientationGraph_iff_isTransitiveOrientationOf hl hu).mp hO
  rcases e₁ with ⟨a, b⟩; rcases e₂ with ⟨c, d⟩
  rcases (hu.forced_iff.mp hf) with ⟨_, hcd, ⟨rfl, hnbd⟩ | ⟨rfl, hnac⟩⟩
  · have had : (uclSimpleGraph H).Adj a d :=
      (uclSimpleGraph_adj H a d).mpr ⟨hl.ne_of_adj hcd, .inl hcd⟩
    exact (hO'.adj_or_adj_of_adj had).resolve_right fun hda ↦
      hnbd (hu.symm (hO.le (hO.isTransitive.trans hda he₁)))
  · have hcb : (uclSimpleGraph H).Adj c b :=
      (uclSimpleGraph_adj H c b).mpr ⟨hl.ne_of_adj hcd, .inl hcd⟩
    exact (hO'.adj_or_adj_of_adj hcb).resolve_right fun hbc ↦
      hnac (hO.le (hO.isTransitive.trans he₁ hbc))

/-- Any transitive orientation `O` of a loopless undirected digraph `H` orients indirectly forced
arcs consistently (`O.Adj e₁.1 e₁.2 ↔ O.Adj e₂.1 e₂.2`). -/
theorem IsTransitiveOrientationGraph.adj_iff_of_forcedClosure {H O : Digraph V}
    (hl : H.IsLoopless) (hu : IsUndirected H) (hO : IsTransitiveOrientationGraph O H)
    {e₁ e₂ : V × V} (hfc : ForcedClosure H e₁ e₂) : O.Adj e₁.1 e₁.2 ↔ O.Adj e₂.1 e₂.2 := by
  have hdir : ∀ {p q : V × V}, ForcedClosure H p q → O.Adj p.1 p.2 → O.Adj q.1 q.2 := by
    intro p q hpq; rw [forcedClosure_iff] at hpq
    induction hpq with
    | single h => exact hO.adj_of_forced hl hu h
    | tail _ h ih => exact fun hp ↦ hO.adj_of_forced hl hu h (ih hp)
  exact ⟨hdir hfc, hdir hfc.symm⟩

/-! ### 2. Forcing Transfer from `ucc G` to `ucmp G` -/

private theorem ucmp_adj_along_walk {G : Digraph V} {a b x w : V}
    (hax : (ucc G).Adj a x) (hbx : (ucc G).Adj b x)
    (haw : ReflTransGen G.Adj a w) (hwb : ReflTransGen G.Adj w b) : (ucmp G).Adj w x := by
  obtain ⟨hax_ne, hnax, _⟩ := (ucc_adj_iff_not_transGen G a x).mp hax
  obtain ⟨_, _, hnxb⟩ := (ucc_adj_iff_not_transGen G b x).mp hbx
  rw [ucmp_adj]
  refine ⟨?_, fun hwx ↦ ?_, fun hxw ↦ ?_⟩
  · rintro rfl; rcases reflTransGen_iff_eq_or_transGen.mp haw with rfl | htg
    exacts [hax_ne rfl, hnax htg]
  · rcases reflTransGen_iff_eq_or_transGen.mp haw with rfl | htg
    exacts [hnax (.single hwx), hnax (htg.tail hwx)]
  · rcases reflTransGen_iff_eq_or_transGen.mp hwb with rfl | htg
    exacts [hnxb (.single hxw), hnxb (.head hxw htg)]

private theorem forcedClosure_ucmp_of_transGen {G : Digraph V} {a b x : V}
    (hax : (ucc G).Adj a x) (hbx : (ucc G).Adj b x) (hab : TransGen G.Adj a b) :
    ForcedClosure (ucmp G) (a, x) (b, x) := by
  suffices ∀ {v : V}, TransGen G.Adj a v → ReflTransGen G.Adj v b →
      ForcedClosure (ucmp G) (a, x) (v, x) from this hab .refl
  intro v hav hvb; induction hav with
  | @single w haw =>
    refine ((forced_iff (G := ucmp G) (e₁ := (a, x)) (e₂ := (w, x))).mpr ⟨ucc_le_ucmp G hax,
      ucmp_adj_along_walk hax hbx (.single haw) hvb, .inr ⟨rfl, ?_, ?_⟩⟩).forcedClosure
    exacts [fun hu ↦ ((ucmp_adj G a w).mp hu).2.1 haw, fun hu ↦ ((ucmp_adj G w a).mp hu).2.2 haw]
  | @tail m w ham hmw ih =>
    have hmb : ReflTransGen G.Adj m b := (ReflTransGen.single hmw).trans hvb
    refine (ih hmb).trans ((forced_iff (G := ucmp G) (e₁ := (m, x)) (e₂ := (w, x))).mpr
      ⟨ucmp_adj_along_walk hax hbx ham.to_reflTransGen hmb,
        ucmp_adj_along_walk hax hbx (ham.tail hmw).to_reflTransGen hvb,
        .inr ⟨rfl, ?_, ?_⟩⟩).forcedClosure
    exacts [fun hu ↦ ((ucmp_adj G m w).mp hu).2.1 hmw, fun hu ↦ ((ucmp_adj G w m).mp hu).2.2 hmw]

/-- Every direct forcing step `(a, b) Γ (c, d)` in `ucc G` lifts to an indirect forcing chain
`(a, b) Γ* (c, d)` in `ucmp G`. -/
theorem forcedClosure_ucmp_of_forced_ucc {G : Digraph V} {e₁ e₂ : V × V}
    (hf : Forced (ucc G) e₁ e₂) : ForcedClosure (ucmp G) e₁ e₂ := by
  have hright : ∀ {a b x : V}, (ucc G).Adj a x → (ucc G).Adj b x → ¬ (ucc G).Adj a b →
      ForcedClosure (ucmp G) (a, x) (b, x) := by
    intro a b x hax hbx hnab
    rcases eq_or_ne a b with rfl | hne
    · exact ForcedClosure.refl_of_adj (isLoopless_ucmp G) (ucc_le_ucmp G hax)
    · have hor : TransGen G.Adj a b ∨ TransGen G.Adj b a := by
        by_contra hnor; rw [not_or] at hnor
        exact hnab ((ucc_adj_iff_not_transGen G a b).mpr ⟨hne, hnor.1, hnor.2⟩)
      exact hor.elim (forcedClosure_ucmp_of_transGen hax hbx)
        fun hba ↦ (forcedClosure_ucmp_of_transGen hbx hax hba).symm
  rcases e₁ with ⟨a, b⟩; rcases e₂ with ⟨c, d⟩
  rcases ((isUndirected_ucc G).forced_iff.mp hf) with ⟨hab, hcd, ⟨rfl, hnbd⟩ | ⟨rfl, hnac⟩⟩
  · rw [← forcedClosure_swap_iff (isUndirected_ucmp G)]
    exact hright ((isUndirected_ucc G).symm hab) ((isUndirected_ucc G).symm hcd) hnbd
  · exact hright hab hcd hnac

/-- Two arcs of `ucc G` that indirectly force each other in `ucc G` also indirectly force each
other in `ucmp G`. -/
theorem forcedClosure_ucmp_of_forcedClosure_ucc {G : Digraph V} {e₁ e₂ : V × V}
    (hfc : ForcedClosure (ucc G) e₁ e₂) : ForcedClosure (ucmp G) e₁ e₂ := by
  rw [forcedClosure_iff] at hfc; induction hfc with
  | single h => exact forcedClosure_ucmp_of_forced_ucc h
  | tail _ h ih => exact ih.trans (forcedClosure_ucmp_of_forced_ucc h)

/-! ### 3. Restriction of Transitive Orientations and Errata Counterexamples -/

/-- Intersecting a maximal orientation `O` of `H₂` with an undirected spanning subdigraph
`H₁ ≤ H₂` produces a maximal orientation `O ⊓ H₁` of `H₁`. -/
theorem IsOrientationGraph.inf_of_le {O H₁ H₂ : Digraph V} (hO : IsOrientationGraph O H₂)
    (hle : H₁ ≤ H₂) (hu₁ : IsUndirected H₁) : IsOrientationGraph (O ⊓ H₁) H₁ := by
  rw [isOrientationGraph_iff_forall] at hO ⊢
  refine ⟨inf_le_right, hO.2.1.anti inf_le_left, fun u v hne huv hnvu ↦ ?_⟩
  exact ⟨hO.2.2 hne (hle huv) fun hOvu ↦ hnvu ⟨hOvu, hu₁.symm huv⟩, huv⟩

/-- Restricting any transitive orientation `O` of `ucmp G` to `ucc G` yields a transitive
orientation `O ⊓ ucc G` of `ucc G`. -/
theorem isTransitiveOrientationGraph_inf_ucc_of_ucmp {G O : Digraph V}
    (hO : IsTransitiveOrientationGraph O (ucmp G)) :
    IsTransitiveOrientationGraph (O ⊓ ucc G) (ucc G) := by
  rw [isTransitiveOrientationGraph_def, isSimpleTransitive_iff]
  refine ⟨hO.isOrientationGraph.inf_of_le (ucc_le_ucmp G) (isUndirected_ucc G), ?_⟩
  intro x y z ⟨hOxy, huxy⟩ ⟨hOyz, huyz⟩ _
  refine ⟨hO.isTransitive.trans hOxy hOyz, ?_⟩
  by_contra hnxz
  have hf : Forced (ucc G) (x, y) (z, y) :=
    (isUndirected_ucc G).forced_iff.mpr ⟨huxy, (isUndirected_ucc G).symm huyz, .inr ⟨rfl, hnxz⟩⟩
  have hfc := forcedClosure_ucmp_of_forcedClosure_ucc hf.forcedClosure
  exact hO.isOriented.not_adj_symm hOyz
    ((hO.adj_iff_of_forcedClosure (isLoopless_ucmp G) (isUndirected_ucmp G) hfc).mp hOxy)

/-- Restricting a `SimpleGraph.TransitiveOrientation` of `ucmpSimpleGraph G` to `uccSimpleGraph G`.
-/
def restrictTransitiveOrientationUcc {G : Digraph V}
    (ρ : (ucmpSimpleGraph G).TransitiveOrientation) :
    (uccSimpleGraph G).TransitiveOrientation where
  toDigraph := ρ.toDigraph ⊓ ucc G
  isOrientationOf := by
    have hO : IsTransitiveOrientationGraph ρ.toDigraph (ucmp G) := by
      rw [isTransitiveOrientationGraph_iff_isTransitiveOrientationOf (isLoopless_ucmp G)
        (isUndirected_ucmp G), uclSimpleGraph_ucmp]
      exact ρ.isTransitiveOrientationOf
    have h := (isTransitiveOrientationGraph_iff_isTransitiveOrientationOf (isLoopless_ucc G)
      (isUndirected_ucc G)).mp (isTransitiveOrientationGraph_inf_ucc_of_ucmp hO)
    rw [uclSimpleGraph_ucc] at h; exact h.isOrientationOf
  isTransitive := by
    have hO : IsTransitiveOrientationGraph ρ.toDigraph (ucmp G) := by
      rw [isTransitiveOrientationGraph_iff_isTransitiveOrientationOf (isLoopless_ucmp G)
        (isUndirected_ucmp G), uclSimpleGraph_ucmp]
      exact ρ.isTransitiveOrientationOf
    exact (isTransitiveOrientationGraph_inf_ucc_of_ucmp hO).isTransitive

/-- Underlying digraph of `restrictTransitiveOrientationUcc ρ`. -/
@[simp] theorem restrictTransitiveOrientationUcc_toDigraph {G : Digraph V}
    (ρ : (ucmpSimpleGraph G).TransitiveOrientation) :
    (restrictTransitiveOrientationUcc ρ).toDigraph = ρ.toDigraph ⊓ ucc G := by rfl

/-- When a transitive orientation of `ucmp G` is represented by a linear order `L` restricted to
`ucmp G`, the same linear order `L` restricted to `ucc G` is a transitive orientation of `ucc G`. -/
theorem isTransitiveOrientationGraph_linearOrder_ucc_of_ucmp {G : Digraph V} {L : LinearOrder V}
    (hO : IsTransitiveOrientationGraph (ofLinearOrder L ⊓ ucmp G) (ucmp G)) :
    IsTransitiveOrientationGraph (ofLinearOrder L ⊓ ucc G) (ucc G) := by
  have h := isTransitiveOrientationGraph_inf_ucc_of_ucmp hO
  rwa [inf_assoc, inf_eq_right.mpr (ucc_le_ucmp G)] at h

/-- Genuine loopless acyclic `Fin 3` counterexample (`0 → 1 → 2`) demonstrating that an
unrestricted transitive orientation `O` (`0 → 2`) of `ucmp G` need not be an orientation of
`ucc G` (`ucc G = ⊥` while `O ≠ ⊥`). -/
theorem erratum_thm4_unrestricted_not_isOrientation :
    ∃ G O : Digraph (Fin 3),
      G.IsLoopless ∧ G.IsAcyclic ∧ ucc G = ⊥ ∧ O ≠ ⊥ ∧
        IsTransitiveOrientationGraph O (ucmp G) ∧ ¬ IsOrientationGraph O (ucc G) := by
  let G : Digraph (Fin 3) := ⟨fun u v ↦ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2)⟩
  let O : Digraph (Fin 3) := ⟨fun u v ↦ u = 0 ∧ v = 2⟩
  have hG_loop : G.IsLoopless := by
    intro v hv; rcases hv with ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> exact absurd h (by decide)
  have hG_acyc : G.IsAcyclic := by
    rw [isAcyclic_iff_exists_linearOrder]; refine ⟨inferInstance, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have htg02 : TransGen G.Adj 0 2 := (TransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr ⟨rfl, rfl⟩)
  have hucc_bot : ucc G = ⊥ := by
    ext u v; simp only [ucc_adj_iff_not_transGen, Digraph.bot_adj, iff_false, not_and]
    fin_cases u <;> fin_cases v <;> intro hne hn₁ hn₂
    exacts [hne rfl, hn₁ (.single (.inl ⟨rfl, rfl⟩)), hn₁ htg02, hn₂ (.single (.inl ⟨rfl, rfl⟩)),
      hne rfl, hn₁ (.single (.inr ⟨rfl, rfl⟩)), hn₂ htg02, hn₂ (.single (.inr ⟨rfl, rfl⟩)),
      hne rfl]
  have hO_ne : O ≠ ⊥ := fun h ↦ by have hadj : O.Adj 0 2 := ⟨rfl, rfl⟩; rw [h] at hadj; exact hadj
  have hO_ucmp : IsTransitiveOrientationGraph O (ucmp G) := by
    rw [isTransitiveOrientationGraph_def, isOrientationGraph_iff_forall, isSimpleTransitive_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · rintro u v ⟨rfl, rfl⟩; rw [ucmp_adj]; decide
    · rintro u v ⟨rfl, rfl⟩ ⟨h20, _⟩; exact absurd h20 (by decide)
    · intro u v hne huv hnvu; rw [ucmp_adj] at huv
      fin_cases u <;> fin_cases v <;>
        first | exact (hne rfl).elim | exact ⟨rfl, rfl⟩ | exact (hnvu ⟨rfl, rfl⟩).elim |
          (exfalso; revert huv; decide)
    · rintro a b c ⟨_, rfl⟩ ⟨h20, _⟩ _; exact absurd h20 (by decide)
  have hnO_ucc : ¬ IsOrientationGraph O (ucc G) := by
    rw [isOrientationGraph_iff_forall, hucc_bot]
    exact fun ⟨hle, _⟩ ↦ hle (⟨rfl, rfl⟩ : O.Adj 0 2)
  exact ⟨G, O, hG_loop, hG_acyc, hucc_bot, hO_ne, hO_ucmp, hnO_ucc⟩

/-- Genuine `Fin 3` counterexample (`H = (⊤ : SimpleGraph (Fin 3)).toDigraph` and the directed
3-cycle `O = cycTournamentFinThree`) showing that an orientation can satisfy forcing consistency on
all pairs in `ForcedClosure H` without being transitive. -/
theorem erratum_thm4_proof_forcing_consistent_not_transitive :
    ∃ H O : Digraph (Fin 3),
      H.IsLoopless ∧ IsUndirected H ∧ IsOrientationGraph O H ∧
        (∀ e₁ e₂ : Fin 3 × Fin 3, ForcedClosure H e₁ e₂ → (O.Adj e₁.1 e₁.2 ↔ O.Adj e₂.1 e₂.2)) ∧
        ¬ IsSimpleTransitive O := by
  let H : Digraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).toDigraph
  let O : Digraph (Fin 3) := cycTournamentFinThree
  have hH_or : IsOrientationGraph O H :=
    isOrientationGraph_toDigraph_iff.mpr isTournament_cycTournamentFinThree.isOrientationOf_top
  have hforced_eq : ∀ {e₁ e₂ : Fin 3 × Fin 3}, Forced H e₁ e₂ → e₁ = e₂ := by
    intro ⟨a, b⟩ ⟨c, d⟩ hf
    rcases ((isUndirected_toDigraph ⊤).forced_iff.mp hf) with
      ⟨_, _, ⟨rfl, hnbd⟩ | ⟨rfl, hnac⟩⟩
    · simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, Classical.not_not] at hnbd
      exact Prod.ext rfl hnbd
    · simp only [SimpleGraph.toDigraph_adj, SimpleGraph.top_adj, Classical.not_not] at hnac
      exact Prod.ext hnac rfl
  have hfc_eq : ∀ e₁ e₂ : Fin 3 × Fin 3,
      ForcedClosure H e₁ e₂ → (O.Adj e₁.1 e₁.2 ↔ O.Adj e₂.1 e₂.2) := by
    intro e₁ e₂ hfc; rw [forcedClosure_iff] at hfc
    have heq : e₁ = e₂ := by
      induction hfc with
      | single h => exact hforced_eq h
      | tail _ h ih => exact ih.trans (hforced_eq h)
    rw [heq]
  have hnot_tr : ¬ IsSimpleTransitive O := fun htr ↦ by
    rw [isSimpleTransitive_iff] at htr
    have h02 : cycTournamentFinThree.Adj 0 2 :=
      @htr 0 1 2 (by simp [cycTournamentFinThree_adj, O])
        (by simp [cycTournamentFinThree_adj, O]) (by decide)
    simp [cycTournamentFinThree_adj] at h02
  exact ⟨H, O, SimpleGraph.isLoopless_toDigraph ⊤, isUndirected_toDigraph ⊤,
    hH_or, hfc_eq, hnot_tr⟩

/-! ### 4. Complement Orientability Transfer, Linear Orders, and Non-Reversibility -/

/-- Transitive orientability of `ucmp G` implies transitive orientability of `ucc G`. -/
theorem isTransitivelyOrientable_ucc_of_ucmp {G : Digraph V}
    (h : IsTransitivelyOrientable (ucmp G)) : IsTransitivelyOrientable (ucc G) := by
  rw [isTransitivelyOrientable_def] at h ⊢; obtain ⟨O, hO⟩ := h
  exact ⟨O ⊓ ucc G, isTransitiveOrientationGraph_inf_ucc_of_ucmp hO⟩

/-- Comparability of `ucmpSimpleGraph G` implies comparability of `uccSimpleGraph G`. -/
theorem isComparabilityGraph_uccSimpleGraph_of_ucmpSimpleGraph {G : Digraph V}
    (h : (ucmpSimpleGraph G).IsComparabilityGraph) : (uccSimpleGraph G).IsComparabilityGraph :=
  isTransitivelyOrientable_ucc_iff.mp
    (isTransitivelyOrientable_ucc_of_ucmp (isTransitivelyOrientable_ucmp_iff.mpr h))

/-- Explicit map sending any transitive orientation of `ucmpSimpleGraph G` to a transitive
orientation of `uccSimpleGraph G`. -/
def transitiveOrientationUccOfUcmp {G : Digraph V} :
    (ucmpSimpleGraph G).TransitiveOrientation → (uccSimpleGraph G).TransitiveOrientation :=
  restrictTransitiveOrientationUcc
/-- Evaluation of `transitiveOrientationUccOfUcmp` on `ρ`. -/
@[simp] theorem transitiveOrientationUccOfUcmp_toDigraph {G : Digraph V}
    (ρ : (ucmpSimpleGraph G).TransitiveOrientation) :
    (transitiveOrientationUccOfUcmp ρ).toDigraph = ρ.toDigraph ⊓ ucc G := by rfl

/-- Given an acyclic digraph `G` and any transitive orientation `O` of `ucmp G`, the two merged
digraphs `tcl G ⊔ (O ⊓ ucc G)` and `tcl G ⊔ invGraph (O ⊓ ucc G)` are transitive tournaments whose
intersection equals `tcl G`. -/
theorem linearizations_tcl_of_ucmp_orientation {G O : Digraph V} (hG : G.IsAcyclic)
    (hO : IsTransitiveOrientationGraph O (ucmp G)) :
    (tcl G ⊔ (O ⊓ ucc G)).IsTournament ∧ (tcl G ⊔ (O ⊓ ucc G)).IsTransitive ∧
      (tcl G ⊔ invGraph (O ⊓ ucc G)).IsTournament ∧
      (tcl G ⊔ invGraph (O ⊓ ucc G)).IsTransitive ∧
      (tcl G ⊔ (O ⊓ ucc G)) ⊓ (tcl G ⊔ invGraph (O ⊓ ucc G)) = tcl G := by
  have hO' := isTransitiveOrientationGraph_inf_ucc_of_ucmp hO
  exact ⟨isTournament_tcl_sup_orientation hG hO', isTransitive_tcl_sup_orientation hG hO',
    isTournament_tcl_sup_invGraph_orientation hG hO',
    isTransitive_tcl_sup_invGraph_orientation hG hO', tcl_eq_inf_linearizations hO'⟩

/-- Every acyclic digraph `G` whose undirected complement `ucmp G` is transitively orientable has
its transitive closure `tcl G` represented as the intersection of two linear orders on `V`. -/
theorem exists_linearOrder_inter_tcl_of_isTransitivelyOrientable_ucmp {G : Digraph V}
    (hG : G.IsAcyclic) (h : IsTransitivelyOrientable (ucmp G)) :
    ∃ L₁ L₂ : LinearOrder V, ofLinearOrder L₁ ⊓ ofLinearOrder L₂ = tcl G ∧
      ∀ u v : V, (tcl G).Adj u v ↔ @LT.lt V L₁.toLT u v ∧ @LT.lt V L₂.toLT u v := by
  rw [isTransitivelyOrientable_def] at h; obtain ⟨O, hO⟩ := h
  obtain ⟨L₁, L₂, hL₁, hL₂, hiff⟩ :=
    exists_linearOrders_tcl_iff hG (isTransitiveOrientationGraph_inf_ucc_of_ucmp hO)
  exact ⟨L₁, L₂, by rw [hL₁, hL₂, tcl_eq_inf_linearizations
    (isTransitiveOrientationGraph_inf_ucc_of_ucmp hO)], hiff⟩

/-- Acyclic `Fin 5` witness showing that the converse of `isTransitivelyOrientable_ucc_of_ucmp`
fails: `ucc G` can be transitively orientable even when `ucmp G` contains an odd forcing 5-cycle
and is not transitively orientable. -/
theorem exists_isAcyclic_isTransitivelyOrientable_ucc_not_ucmp :
    ∃ G : Digraph (Fin 5),
      G.IsAcyclic ∧ IsTransitivelyOrientable (ucc G) ∧ ¬ IsTransitivelyOrientable (ucmp G) := by
  let G : Digraph (Fin 5) := ⟨fun u v ↦
    (u = 0 ∧ v = 2) ∨ (u = 0 ∧ v = 4) ∨ (u = 1 ∧ v = 3) ∨ (u = 1 ∧ v = 4) ∨ (u = 2 ∧ v = 3)⟩
  have hG_acyc : G.IsAcyclic := by
    rw [isAcyclic_iff_exists_linearOrder]; refine ⟨inferInstance, ?_⟩
    rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
  have htg_iff : ∀ u v : Fin 5, TransGen G.Adj u v ↔ G.Adj u v ∨ (u = 0 ∧ v = 3) := by
    intro u v; refine ⟨fun h ↦ ?_, fun h ↦ h.elim .single ?_⟩
    · induction h with
      | single hs => exact .inl hs
      | @tail m w _ hmw ih =>
        rcases ih with
            (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | ⟨rfl, rfl⟩ <;>
          rcases hmw with ⟨hm, hw⟩ | ⟨hm, hw⟩ | ⟨hm, hw⟩ | ⟨hm, hw⟩ | ⟨hm, hw⟩ <;>
          first | exact .inr ⟨rfl, hw⟩ | (exfalso; revert hm; decide)
    · rintro ⟨rfl, rfl⟩
      exact (TransGen.single (.inl ⟨rfl, rfl⟩)).tail (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩))))
  have hucc_orient : IsTransitivelyOrientable (ucc G) := by
    rw [isTransitivelyOrientable_def]
    let O : Digraph (Fin 5) := ⟨fun u v ↦
      (u = 0 ∧ v = 1) ∨ (u = 2 ∧ v = 1) ∨ (u = 2 ∧ v = 4) ∨ (u = 3 ∧ v = 4)⟩
    refine ⟨O, ?_⟩
    rw [isTransitiveOrientationGraph_def, isOrientationGraph_iff_forall, isSimpleTransitive_iff]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · intro u v huv; rw [ucc_adj_iff_not_transGen, htg_iff, htg_iff]
      rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
    · rintro u v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> decide
    · intro u v hne huv hnvu
      rw [ucc_adj_iff_not_transGen, htg_iff, htg_iff] at huv
      fin_cases u <;> fin_cases v <;>
        first | exact (hne rfl).elim | (exfalso; revert huv; decide) |
          (exfalso; revert hnvu; decide) | decide
    · rintro a b c (⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩) hbc _ <;> simp [O] at hbc
  have hnot_ucmp : ¬ IsTransitivelyOrientable (ucmp G) := by
    rw [isTransitivelyOrientable_def]; rintro ⟨O, hO⟩
    have hl := isLoopless_ucmp G; have hu := isUndirected_ucmp G
    have hf1 : Forced (ucmp G) (0, 1) (2, 1) := by rw [hu.forced_iff]; simp [ucmp_adj, G]
    have hf2 : Forced (ucmp G) (2, 1) (2, 4) := by rw [hu.forced_iff]; simp [ucmp_adj, G]
    have hf3 : Forced (ucmp G) (2, 4) (3, 4) := by rw [hu.forced_iff]; simp [ucmp_adj, G]
    have hf4 : Forced (ucmp G) (3, 4) (3, 0) := by rw [hu.forced_iff]; simp [ucmp_adj, G]
    have hf5 : Forced (ucmp G) (3, 0) (1, 0) := by rw [hu.forced_iff]; simp [ucmp_adj, G]
    have h01_iff_10 : O.Adj 0 1 ↔ O.Adj 1 0 :=
      (hO.adj_iff_of_forcedClosure hl hu
        ((((hf1.forcedClosure.trans hf2.forcedClosure).trans hf3.forcedClosure).trans
          hf4.forcedClosure).trans hf5.forcedClosure))
    have hedg : (ucmp G).Adj 0 1 := by simp [ucmp_adj, G]
    have hor := (isOrientationGraph_iff_forall.mp hO.isOrientationGraph)
    by_cases h01 : O.Adj 0 1
    · exact hO.isOriented.not_adj_symm h01 (h01_iff_10.mp h01)
    · have h10 : O.Adj 1 0 := hor.2.2 (by decide) ((isUndirected_ucmp G).symm hedg) h01
      exact h01 (h01_iff_10.mpr h10)
  exact ⟨G, hG_acyc, hucc_orient, hnot_ucmp⟩

end ForcingAndTransfer

end Papers.arxiv_1710_04333
