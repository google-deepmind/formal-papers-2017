module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Combinatorics.LocalGraphTopology.RootedBall
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# Labeled BGRW State Space and Markov Transition Kernel

Formalizes (under standard Lean axioms) the labeled Bernoulli Growth Random Walk (BGRW) state space
`Ω`, its product `σ`-algebra, graph transitions, Markov kernel `K_p`, canonical trajectory laws
`ℙ_{μ, p}` / `ℙ_{s₀, p}`, natural filtration, and Markov / strong Markov properties.

## Main declarations
- `BGRWState`, `encodeBGRW`, `instMeasurableSpaceBGRWState`, `BGRWState.moveTo`,
  `BGRWState.jumpTo`, `BGRWState.addLeafAtPos`, `BGRWState.ncard_verts_addLeafAtPos`.
- `bgrwKernel`, `ae_bgrwKernel_abs_distNat_sub_le_one`, `bgrwKernel_real_distNat_eq_add_one_ge`.
- `bgrwLaw`, `bgrwStateLaw`, `bgrwFiltration`, `bgrwLaw_inter_shift_eq_setLIntegral`,
  `bgrwLaw_real_inter_shift_eq_setIntegral`, `bgrwLaw_inter_shift_stopping_nat`,
  `bgrwLaw_real_inter_shift_stopping_nat`.

## Source correspondence
- `model.tex` (`arXiv:1709.10506`, §2): `BGRWState`, `bgrwKernel`
  (`\label{sec:markov-kernel}`), `bgrwLaw`, `bgrwStateLaw`.
- `nontrivialdistance_giulio.tex` (`arXiv:1709.10506`, line 92):
  `bgrwKernel_real_distNat_eq_add_one_ge` (`\label{eq:easyboundindicator}`).
-/

public section

namespace Papers.arxiv_1709_10506

open MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability
open scoped ENNReal NNReal

/-! ### Labeled BGRW state space -/
section StateSpace

/-- A state `(T, x) ∈ Ω` of the labeled BGRW: locally finite tree on `verts ⊆ ℕ` with infinite
complement `ℕ \ verts` and walker position `pos ∈ verts`. -/
structure BGRWState where
  /-- Vertex set `V(T) ⊆ ℕ`. -/
  verts : Set ℕ
  /-- Infinitely many natural numbers remain outside `V(T)`. -/
  compl_infinite : (Set.univ \ verts).Infinite
  /-- Simple graph structure on `verts`. -/
  graph : SimpleGraph verts
  /-- The underlying graph is a tree. -/
  isTree : graph.IsTree
  /-- Every vertex has finitely many neighbors. -/
  locallyFinite : graph.IsLocallyFinite
  /-- Current walker position in `verts`. -/
  pos : verts

/-- Natural-number label of the walker's current vertex `s.pos`. -/
@[expose] def BGRWState.posNat (s : BGRWState) : ℕ := s.pos.1
theorem BGRWState.posNat_def (s : BGRWState) : s.posNat = s.pos.1 := by rfl
@[simp, grind =] theorem BGRWState.posNat_mk (v : Set ℕ) (hc : (Set.univ \ v).Infinite)
    (g : SimpleGraph v) (ht : g.IsTree) (hlf : g.IsLocallyFinite) (p : v) :
    (BGRWState.mk v hc g ht hlf p).posNat = p.1 := by rfl
@[simp] theorem BGRWState.posNat_mem_verts (s : BGRWState) : s.posNat ∈ s.verts := s.pos.2
theorem BGRWState.verts_nonempty (s : BGRWState) : s.verts.Nonempty := ⟨s.posNat, s.pos.2⟩

/-- Adjacency lifted to `ℕ`: `u, v ∈ s.verts` and adjacent in `s.graph`. -/
def BGRWState.adjNat (s : BGRWState) (u v : ℕ) : Prop :=
  ∃ (hu : u ∈ s.verts) (hv : v ∈ s.verts), s.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩
theorem BGRWState.adjNat_def (s : BGRWState) (u v : ℕ) :
    s.adjNat u v = ∃ (hu : u ∈ s.verts) (hv : v ∈ s.verts), s.graph.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by rfl
@[simp, grind =] theorem BGRWState.adjNat_coe {s : BGRWState} (u v : s.verts) :
    s.adjNat u.1 v.1 ↔ s.graph.Adj u v := ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨u.2, v.2, h⟩⟩
theorem BGRWState.adjNat_mem_left {s : BGRWState} {u v : ℕ} (h : s.adjNat u v) : u ∈ s.verts := h.1
theorem BGRWState.adjNat_mem_right {s : BGRWState} {u v : ℕ} (h : s.adjNat u v) : v ∈ s.verts :=
  h.2.1
theorem BGRWState.adjNat_symm {s : BGRWState} {u v : ℕ} (h : s.adjNat u v) : s.adjNat v u :=
  ⟨h.2.1, h.1, h.2.2.symm⟩
theorem BGRWState.adjNat_comm {s : BGRWState} {u v : ℕ} : s.adjNat u v ↔ s.adjNat v u :=
  ⟨BGRWState.adjNat_symm, BGRWState.adjNat_symm⟩
@[simp] theorem BGRWState.not_adjNat_self (s : BGRWState) (u : ℕ) : ¬s.adjNat u u :=
  fun ⟨_, _, h⟩ ↦ s.graph.loopless.irrefl _ h
theorem BGRWState.adjNat_ne {s : BGRWState} {u v : ℕ} (h : s.adjNat u v) : u ≠ v :=
  fun heq ↦ s.not_adjNat_self u (heq ▸ h)

/-- Two BGRW states are equal iff they share vertex set, `ℕ`-adjacencies, and walker label. -/
@[ext] theorem BGRWState.ext {s₁ s₂ : BGRWState} (hverts : s₁.verts = s₂.verts)
    (hadj : ∀ u v : ℕ, s₁.adjNat u v ↔ s₂.adjNat u v) (hpos : s₁.posNat = s₂.posNat) : s₁ = s₂ := by
  cases s₁ with | mk v₁ hc₁ g₁ ht₁ hlf₁ p₁ =>
  cases s₂ with | mk v₂ hc₂ g₂ ht₂ hlf₂ p₂ =>
  dsimp only [BGRWState.posNat] at hverts hpos; subst hverts
  have hg : g₁ = g₂ := SimpleGraph.ext <| funext fun u ↦ funext fun v ↦ propext
    ⟨fun h ↦ ((hadj u.1 v.1).mp ⟨u.2, v.2, h⟩).2.2,
     fun h ↦ ((hadj u.1 v.1).mpr ⟨u.2, v.2, h⟩).2.2⟩
  subst hg; have hp : p₁ = p₂ := Subtype.ext hpos; subst hp; rfl

private lemma finite_setOf_adjNat (s : BGRWState) (u : ℕ) : {v : ℕ | s.adjNat u v}.Finite := by
  by_cases hu : u ∈ s.verts
  · exact ((s.locallyFinite ⟨u, hu⟩).image Subtype.val).subset fun v ⟨_, hv, h⟩ ↦ ⟨⟨v, hv⟩, h, rfl⟩
  · exact finite_empty.subset fun _ hv ↦ (hu hv.1).elim

/-- Finite set of neighbors of `u : ℕ` in `s` (`∅` when `u ∉ s.verts`). -/
noncomputable def BGRWState.neighborFinsetNat (s : BGRWState) (u : ℕ) : Finset ℕ :=
  (finite_setOf_adjNat s u).toFinset
theorem BGRWState.neighborFinsetNat_def (s : BGRWState) (u : ℕ) :
    (s.neighborFinsetNat u : Set ℕ) = {v : ℕ | s.adjNat u v} := by simp [neighborFinsetNat]
@[simp, grind =] theorem BGRWState.mem_neighborFinsetNat {s : BGRWState} {u v : ℕ} :
    v ∈ s.neighborFinsetNat u ↔ s.adjNat u v := by simp [BGRWState.neighborFinsetNat]
theorem BGRWState.mem_of_mem_neighborFinsetNat {s : BGRWState} {u v : ℕ}
    (h : v ∈ s.neighborFinsetNat u) : v ∈ s.verts := (s.mem_neighborFinsetNat.mp h).2.1
theorem BGRWState.neighborFinsetNat_of_not_mem {s : BGRWState} {u : ℕ} (hu : u ∉ s.verts) :
    s.neighborFinsetNat u = ∅ :=
  Finset.eq_empty_of_forall_notMem fun _ hv ↦ hu (s.mem_neighborFinsetNat.mp hv).1
/-- Degree `d_T(u)` of `u : ℕ` in `s` (`0` when `u ∉ s.verts`). -/
noncomputable def BGRWState.degNat (s : BGRWState) (u : ℕ) : ℕ := (s.neighborFinsetNat u).card
theorem BGRWState.degNat_def (s : BGRWState) (u : ℕ) :
    s.degNat u = (s.neighborFinsetNat u).card := by rfl
theorem BGRWState.degNat_of_not_mem {s : BGRWState} {u : ℕ} (hu : u ∉ s.verts) :
    s.degNat u = 0 := by simp [BGRWState.degNat, s.neighborFinsetNat_of_not_mem hu]
/-- Degree at the walker's current position `d_T(x)`. -/
noncomputable def BGRWState.degAtPos (s : BGRWState) : ℕ := s.degNat s.posNat
theorem BGRWState.degAtPos_def (s : BGRWState) : s.degAtPos = s.degNat s.posNat := by rfl
theorem BGRWState.card_neighborFinsetNat_posNat (s : BGRWState) :
    (s.neighborFinsetNat s.posNat).card = s.degAtPos := by rfl
/-- Graph distance `dist_T(u, v)` in `s` when `u, v ∈ s.verts`, and `0` otherwise. -/
noncomputable def BGRWState.distNat (s : BGRWState) (u v : ℕ) : ℕ :=
  @dite _ (u ∈ s.verts ∧ v ∈ s.verts) (Classical.dec _)
    (fun h ↦ s.graph.dist ⟨u, h.1⟩ ⟨v, h.2⟩) (fun _ ↦ 0)
theorem BGRWState.distNat_def (s : BGRWState) (u v : ℕ) :
    s.distNat u v = @dite _ (u ∈ s.verts ∧ v ∈ s.verts) (Classical.dec _)
      (fun h ↦ s.graph.dist ⟨u, h.1⟩ ⟨v, h.2⟩) (fun _ ↦ 0) := by rfl
theorem BGRWState.distNat_of_mem {s : BGRWState} {u v : ℕ} (hu : u ∈ s.verts) (hv : v ∈ s.verts) :
    s.distNat u v = s.graph.dist ⟨u, hu⟩ ⟨v, hv⟩ := by simp [BGRWState.distNat, hu, hv]
@[simp, grind =] theorem BGRWState.distNat_coe (s : BGRWState) (u v : s.verts) :
    s.distNat u.1 v.1 = s.graph.dist u v := s.distNat_of_mem u.2 v.2
theorem BGRWState.distNat_of_not_mem_left {s : BGRWState} {u v : ℕ} (hu : u ∉ s.verts) :
    s.distNat u v = 0 := by simp [BGRWState.distNat, hu]
theorem BGRWState.distNat_of_not_mem_right {s : BGRWState} {u v : ℕ} (hv : v ∉ s.verts) :
    s.distNat u v = 0 := by simp [BGRWState.distNat, hv]
@[simp, grind =] theorem BGRWState.distNat_self (s : BGRWState) (u : ℕ) : s.distNat u u = 0 := by
  by_cases hu : u ∈ s.verts <;> simp [BGRWState.distNat, hu]
theorem BGRWState.distNat_comm (s : BGRWState) (u v : ℕ) : s.distNat u v = s.distNat v u := by
  by_cases h : u ∈ s.verts ∧ v ∈ s.verts
  · rw [s.distNat_of_mem h.1 h.2, s.distNat_of_mem h.2 h.1, SimpleGraph.dist_comm]
  · simp [BGRWState.distNat, h, show ¬(v ∈ s.verts ∧ u ∈ s.verts) from fun ⟨a, b⟩ ↦ h ⟨b, a⟩]
theorem BGRWState.distNat_eq_zero_iff {s : BGRWState} {u v : ℕ} (hu : u ∈ s.verts)
    (hv : v ∈ s.verts) : s.distNat u v = 0 ↔ u = v := by
  rw [s.distNat_of_mem hu hv, s.isTree.connected.dist_eq_zero_iff, Subtype.mk.injEq]
theorem BGRWState.distNat_triangle {s : BGRWState} {u v w : ℕ} (hu : u ∈ s.verts)
    (hv : v ∈ s.verts) (hw : w ∈ s.verts) : s.distNat u w ≤ s.distNat u v + s.distNat v w := by
  rw [s.distNat_of_mem hu hw, s.distNat_of_mem hu hv, s.distNat_of_mem hv hw]
  exact s.isTree.connected.dist_triangle
@[simp, grind =] theorem BGRWState.distNat_eq_one_iff_adjNat {s : BGRWState} {u v : ℕ} :
    s.distNat u v = 1 ↔ s.adjNat u v := by
  by_cases hu : u ∈ s.verts <;> by_cases hv : v ∈ s.verts <;>
    simp [BGRWState.distNat, BGRWState.adjNat, hu, hv]
/-- Minimum fresh vertex `m = min(ℕ \ V(T))`. -/
noncomputable def BGRWState.freshVertex (s : BGRWState) : ℕ :=
  @Nat.find (fun n ↦ n ∈ Set.univ \ s.verts) (Classical.decPred _) s.compl_infinite.nonempty
theorem BGRWState.freshVertex_def (s : BGRWState) :
    s.freshVertex = @Nat.find (fun n ↦ n ∈ Set.univ \ s.verts) (Classical.decPred _)
      s.compl_infinite.nonempty := by rfl
@[simp] theorem BGRWState.freshVertex_not_mem_verts (s : BGRWState) : s.freshVertex ∉ s.verts :=
  (@Nat.find_spec _ (Classical.decPred _) s.compl_infinite.nonempty).2
theorem BGRWState.mem_verts_of_lt_freshVertex {s : BGRWState} {k : ℕ} (hk : k < s.freshVertex) :
    k ∈ s.verts :=
  by_contra fun h ↦ @Nat.find_min _ (Classical.decPred _) _ k hk ⟨trivial, h⟩
theorem BGRWState.freshVertex_le_of_not_mem {s : BGRWState} {k : ℕ} (hk : k ∉ s.verts) :
    s.freshVertex ≤ k :=
  @Nat.find_min' _ (Classical.decPred _) s.compl_infinite.nonempty k ⟨trivial, hk⟩
theorem BGRWState.freshVertex_eq_iff {s : BGRWState} {m : ℕ} :
    s.freshVertex = m ↔ m ∉ s.verts ∧ ∀ k < m, k ∈ s.verts :=
  ⟨fun h ↦ ⟨h ▸ s.freshVertex_not_mem_verts, fun _ hk ↦ s.mem_verts_of_lt_freshVertex (h ▸ hk)⟩,
   fun ⟨hm, hlt⟩ ↦ le_antisymm (s.freshVertex_le_of_not_mem hm)
     (not_lt.mp fun h ↦ s.freshVertex_not_mem_verts (hlt _ h))⟩
theorem BGRWState.freshVertex_ne_posNat (s : BGRWState) : s.freshVertex ≠ s.posNat :=
  fun h ↦ s.freshVertex_not_mem_verts (h ▸ s.pos.2)
/-- Predicate asserting that `s` has finitely many vertices. -/
@[expose] def IsFiniteBGRW (s : BGRWState) : Prop := s.verts.Finite
theorem isFiniteBGRW_def (s : BGRWState) : IsFiniteBGRW s = s.verts.Finite := rfl
@[simp, grind =] theorem isFiniteBGRW_iff {s : BGRWState} : IsFiniteBGRW s ↔ s.verts.Finite :=
  Iff.rfl
/-- Maximum vertex degree `Δ(T)` of `s` when `s` is finite, and `0` otherwise. -/
noncomputable def BGRWState.maxDeg (s : BGRWState) : ℕ :=
  @dite _ (IsFiniteBGRW s) (Classical.dec _) (fun h ↦ h.toFinset.sup s.degNat) (fun _ ↦ 0)
theorem BGRWState.maxDeg_def (s : BGRWState) :
    s.maxDeg = @dite _ (IsFiniteBGRW s) (Classical.dec _)
      (fun h ↦ h.toFinset.sup s.degNat) (fun _ ↦ 0) := by rfl
theorem BGRWState.degNat_le_maxDeg {s : BGRWState} (hs : IsFiniteBGRW s) {u : ℕ}
    (hu : u ∈ s.verts) : s.degNat u ≤ s.maxDeg := by
  simp only [BGRWState.maxDeg, hs, ↓reduceDIte]
  exact Finset.le_sup (f := s.degNat) (hs.mem_toFinset.mpr hu)
theorem BGRWState.maxDeg_le_iff {s : BGRWState} (hs : IsFiniteBGRW s) {k : ℕ} :
    s.maxDeg ≤ k ↔ ∀ u ∈ s.verts, s.degNat u ≤ k := by
  simp only [BGRWState.maxDeg, hs, ↓reduceDIte, Finset.sup_le_iff]
  exact ⟨fun h u hu ↦ h u (hs.mem_toFinset.mpr hu), fun h u hu ↦ h u (hs.mem_toFinset.mp hu)⟩

end StateSpace
/-! ### Product σ-algebra and measurability -/
section Measurability

/-- Product-space encoding `Ω → (ℕ → Bool) × ((ℕ × ℕ) → Bool) × ℕ`. -/
noncomputable def encodeBGRW (s : BGRWState) : (ℕ → Bool) × ((ℕ × ℕ) → Bool) × ℕ :=
  (fun u ↦ @decide (u ∈ s.verts) (Classical.dec _),
   fun e ↦ @decide (s.adjNat e.1 e.2) (Classical.dec _), s.posNat)
theorem encodeBGRW_def (s : BGRWState) :
    encodeBGRW s = (fun u ↦ @decide (u ∈ s.verts) (Classical.dec _),
      fun e ↦ @decide (s.adjNat e.1 e.2) (Classical.dec _), s.posNat) := by rfl
/-- `encodeBGRW` is injective. -/
theorem encodeBGRW_injective : Function.Injective encodeBGRW := fun _ _ h ↦
  BGRWState.ext (Set.ext fun u ↦ (@decide_eq_decide _ _ (Classical.dec _) (Classical.dec _)).mp
      (congrFun (congrArg Prod.fst h) u))
    (fun u v ↦ (@decide_eq_decide _ _ (Classical.dec _) (Classical.dec _)).mp
      (congrFun (congrArg (Prod.fst ∘ Prod.snd) h) (u, v)))
    (congrArg (Prod.snd ∘ Prod.snd) h)
/-- Product `σ`-algebra on `BGRWState` induced via `encodeBGRW`. -/
noncomputable instance instMeasurableSpaceBGRWState : MeasurableSpace BGRWState :=
  MeasurableSpace.comap encodeBGRW inferInstance
/-- Singletons in `BGRWState` are measurable. -/
instance instMeasurableSingletonClassBGRWState : MeasurableSingletonClass BGRWState where
  measurableSet_singleton s :=
    ⟨{encodeBGRW s}, measurableSet_singleton _, by ext t; simp [encodeBGRW_injective.eq_iff]⟩
theorem measurable_encodeBGRW : Measurable encodeBGRW := comap_measurable encodeBGRW
/-- Measurability criterion into `BGRWState` via `encodeBGRW`. -/
theorem measurable_to_bgrwState_iff {α : Type*} [MeasurableSpace α] {f : α → BGRWState} :
    Measurable f ↔ Measurable (encodeBGRW ∘ f) := by
  rw [measurable_iff_comap_le, instMeasurableSpaceBGRWState, MeasurableSpace.comap_comp,
    ← measurable_iff_comap_le]
theorem measurableSet_mem_verts (u : ℕ) : MeasurableSet {s : BGRWState | u ∈ s.verts} := by
  rw [show {s : BGRWState | u ∈ s.verts} = (fun s ↦ (encodeBGRW s).1 u) ⁻¹' {true} by
    ext s; simp [encodeBGRW, @decide_eq_true_eq _ (Classical.dec _)]]
  exact ((measurable_pi_apply u).comp measurable_encodeBGRW.fst) (measurableSet_singleton _)
theorem measurableSet_adjNat (u v : ℕ) : MeasurableSet {s : BGRWState | s.adjNat u v} := by
  rw [show {s : BGRWState | s.adjNat u v} = (fun s ↦ (encodeBGRW s).2.1 (u, v)) ⁻¹' {true} by
    ext s; simp [encodeBGRW, @decide_eq_true_eq _ (Classical.dec _)]]
  exact ((measurable_pi_apply (u, v)).comp measurable_encodeBGRW.snd.fst)
    (measurableSet_singleton _)
@[fun_prop] theorem measurable_posNat : Measurable BGRWState.posNat := measurable_encodeBGRW.snd.snd
@[fun_prop] theorem measurable_freshVertex : Measurable BGRWState.freshVertex :=
  measurable_to_countable' fun m ↦ by
    rw [show BGRWState.freshVertex ⁻¹' {m} = {s | m ∉ s.verts} ∩
        ⋂ k ∈ Finset.range m, {s | k ∈ s.verts} by ext s; simp [BGRWState.freshVertex_eq_iff]]
    exact (measurableSet_mem_verts m).compl.inter
      (Finset.measurableSet_biInter _ fun k _ ↦ measurableSet_mem_verts k)
theorem measurableSet_neighborFinsetNat_eq (u : ℕ) (F : Finset ℕ) :
    MeasurableSet {s : BGRWState | s.neighborFinsetNat u = F} := by
  rw [show {s : BGRWState | s.neighborFinsetNat u = F} =
      (⋂ v ∈ F, {s | s.adjNat u v}) ∩ ⋂ (v : ℕ) (_ : v ∉ F), {s | s.adjNat u v}ᶜ by
    ext s; simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, mem_compl_iff, Finset.ext_iff,
      BGRWState.mem_neighborFinsetNat]
    exact ⟨fun h ↦ ⟨fun v hv ↦ (h v).mpr hv, fun v hv h' ↦ hv ((h v).mp h')⟩,
      fun ⟨h₁, h₂⟩ v ↦ ⟨fun hv ↦ by_contra fun hn ↦ h₂ v hn hv, h₁ v⟩⟩]
  exact (Finset.measurableSet_biInter _ fun v _ ↦ measurableSet_adjNat u v).inter
    (MeasurableSet.iInter fun v ↦ MeasurableSet.iInter fun _ ↦ (measurableSet_adjNat u v).compl)

@[fun_prop] theorem measurable_neighborFinsetNat (u : ℕ) :
    Measurable (fun s : BGRWState ↦ s.neighborFinsetNat u) :=
  measurable_to_countable' fun F ↦ measurableSet_neighborFinsetNat_eq u F
@[fun_prop] theorem measurable_degNat (u : ℕ) : Measurable (fun s : BGRWState ↦ s.degNat u) :=
  measurable_to_countable' fun d ↦ by
    rw [show (fun s : BGRWState ↦ s.degNat u) ⁻¹' {d} =
        ⋃ (F : Finset ℕ) (_ : F.card = d), {s | s.neighborFinsetNat u = F} by
      ext s; simp [BGRWState.degNat]]
    exact MeasurableSet.iUnion fun F ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_neighborFinsetNat_eq u F
@[fun_prop] theorem measurable_degAtPos : Measurable BGRWState.degAtPos :=
  measurable_to_countable' fun d ↦ by
    rw [show BGRWState.degAtPos ⁻¹' {d} =
        ⋃ x : ℕ, {s | s.posNat = x} ∩ {s | s.degNat x = d} by ext s; simp [BGRWState.degAtPos]]
    exact MeasurableSet.iUnion fun x ↦ (measurable_posNat (measurableSet_singleton x)).inter
      (measurable_degNat x (measurableSet_singleton d))

private lemma measurableSet_listIsChain_adjNat :
    ∀ L : List ℕ, MeasurableSet {s : BGRWState | L.IsChain s.adjNat}
  | [] | [_] => by simp
  | a :: b :: r => by
    rw [show {s : BGRWState | (a :: b :: r).IsChain s.adjNat} =
        {s | s.adjNat a b} ∩ {s | (b :: r).IsChain s.adjNat} by ext s; simp]
    exact (measurableSet_adjNat a b).inter (measurableSet_listIsChain_adjNat (b :: r))
private lemma walk_of_isChain (s : BGRWState) :
    ∀ (L : List ℕ) {u v : ℕ} (hu : u ∈ s.verts) (hv : v ∈ s.verts),
      L.head? = some u → L.getLast? = some v → L.IsChain s.adjNat →
      ∃ p : s.graph.Walk ⟨u, hu⟩ ⟨v, hv⟩, p.length + 1 = L.length
  | [], _, _, _, _, hh, _, _ => by simp at hh
  | [_], _, _, _, _, hh, hl, _ => by
    simp only [List.head?_cons, List.getLast?_singleton, Option.some.injEq] at hh hl
    subst hh; subst hl; exact ⟨.nil, rfl⟩
  | _ :: b :: r, _, _, _, hv, hh, hl, hc => by
    simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
    rw [List.isChain_cons_cons] at hc
    obtain ⟨q, hq⟩ := walk_of_isChain s (b :: r) hc.1.2.1 hv rfl (by simpa using hl) hc.2
    exact ⟨.cons hc.1.2.2 q, by simp [hq]⟩
private lemma isChain_support_val (s : BGRWState) :
    ∀ {x y : s.verts} (p : s.graph.Walk x y), (p.support.map Subtype.val).IsChain s.adjNat
  | _, _, .nil => by simp
  | x, _, .cons h .nil => by simp [BGRWState.adjNat, x.2, h]
  | x, _, .cons h (.cons h' r) => by
    have ih := isChain_support_val s (.cons h' r)
    simp only [Walk.support_cons, List.map_cons] at ih ⊢
    exact List.isChain_cons_cons.mpr ⟨⟨x.2, _, h⟩, ih⟩

/-- Pairwise graph distance `s ↦ s.distNat u v` is measurable. -/
@[fun_prop] theorem measurable_distNat (u v : ℕ) :
    Measurable (fun s : BGRWState ↦ s.distNat u v) := by
  have hiff : ∀ (s : BGRWState) (hu : u ∈ s.verts) (hv : v ∈ s.verts) (k : ℕ),
      s.distNat u v ≤ k ↔ ∃ L : List ℕ, L.head? = some u ∧ L.getLast? = some v ∧
        L.length ≤ k + 1 ∧ L.IsChain s.adjNat := fun s hu hv k ↦ by
    rw [s.distNat_of_mem hu hv]; refine ⟨fun hd ↦ ?_, fun ⟨L, hh, hl, hlen, hc⟩ ↦ ?_⟩
    · obtain ⟨p, hp⟩ := s.isTree.connected.exists_walk_length_eq_dist ⟨u, hu⟩ ⟨v, hv⟩
      refine ⟨p.support.map Subtype.val, by cases p <;> simp, ?_, ?_, isChain_support_val s p⟩
      · rw [List.getLast?_map, List.getLast?_eq_some_getLast p.support_ne_nil]
        simp [Walk.getLast_support]
      · rw [List.length_map, Walk.length_support, hp]; omega
    · obtain ⟨p, hp⟩ := walk_of_isChain s L hu hv hh hl hc
      exact (SimpleGraph.dist_le p).trans (by omega)
  have hle : ∀ k : ℕ, MeasurableSet {s : BGRWState | s.distNat u v ≤ k} := fun k ↦ by
    have hmem := (measurableSet_mem_verts u).inter (measurableSet_mem_verts v)
    rw [show {s : BGRWState | s.distNat u v ≤ k} =
        ({s | u ∈ s.verts} ∩ {s | v ∈ s.verts})ᶜ ∪ (({s | u ∈ s.verts} ∩ {s | v ∈ s.verts}) ∩
          ⋃ (L : List ℕ) (_ : L.head? = some u ∧ L.getLast? = some v ∧ L.length ≤ k + 1),
            {s | L.IsChain s.adjNat}) by
      ext s; simp only [mem_ofPred_eq, mem_union, mem_compl_iff, mem_inter_iff, mem_iUnion,
        exists_prop]
      by_cases h : u ∈ s.verts ∧ v ∈ s.verts
      · simp only [h, not_true_eq_false, false_or, true_and, hiff s h.1 h.2 k]
        exact exists_congr fun _ ↦ by tauto
      · have h0 : s.distNat u v = 0 := by simp [BGRWState.distNat, h]
        simp [h, h0]]
    exact hmem.compl.union (hmem.inter (MeasurableSet.iUnion fun L ↦ MeasurableSet.iUnion fun _ ↦
      measurableSet_listIsChain_adjNat L))
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · simpa [Set.preimage] using hle 0
  · rw [show (fun s : BGRWState ↦ s.distNat u v) ⁻¹' {k + 1} =
        {s | s.distNat u v ≤ k + 1} \ {s | s.distNat u v ≤ k} by ext s; simp; omega]
    exact (hle (k + 1)).diff (hle k)
@[fun_prop] theorem measurable_distNat_posNat (y : ℕ) :
    Measurable (fun s : BGRWState ↦ s.distNat s.posNat y) :=
  measurable_to_countable' fun k ↦ by
    rw [show (fun s : BGRWState ↦ s.distNat s.posNat y) ⁻¹' {k} =
        ⋃ x : ℕ, {s | s.posNat = x} ∩ {s | s.distNat x y = k} by ext s; simp]
    exact MeasurableSet.iUnion fun x ↦ (measurable_posNat (measurableSet_singleton x)).inter
      (measurable_distNat x y (measurableSet_singleton k))

end Measurability
/-! ### Graph operations and BGRW transition kernel `K_p` -/
section Kernel

/-- Move the walker in `s` to `y ∈ s.verts` without changing the tree. -/
@[expose] def BGRWState.moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts) : BGRWState :=
  ⟨s.verts, s.compl_infinite, s.graph, s.isTree, s.locallyFinite, ⟨y, hy⟩⟩
theorem BGRWState.moveTo_def (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts) :
    s.moveTo y hy = ⟨s.verts, s.compl_infinite, s.graph, s.isTree, s.locallyFinite, ⟨y, hy⟩⟩ := rfl
@[simp, grind =] theorem BGRWState.verts_moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts) :
    (s.moveTo y hy).verts = s.verts := by rfl
@[simp, grind =] theorem BGRWState.posNat_moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts) :
    (s.moveTo y hy).posNat = y := by rfl
@[simp, grind =] theorem BGRWState.adjNat_moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts)
    (u v : ℕ) : (s.moveTo y hy).adjNat u v ↔ s.adjNat u v := by rfl
@[simp, grind =] theorem BGRWState.neighborFinsetNat_moveTo (s : BGRWState) (y : ℕ)
    (hy : y ∈ s.verts) (u : ℕ) :
    (s.moveTo y hy).neighborFinsetNat u = s.neighborFinsetNat u := by ext; simp
@[simp, grind =] theorem BGRWState.degNat_moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts)
    (u : ℕ) : (s.moveTo y hy).degNat u = s.degNat u := by simp [BGRWState.degNat]
@[simp, grind =] theorem BGRWState.distNat_moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts)
    (u v : ℕ) : (s.moveTo y hy).distNat u v = s.distNat u v := by rfl
@[simp, grind =] theorem BGRWState.freshVertex_moveTo (s : BGRWState) (y : ℕ) (hy : y ∈ s.verts) :
    (s.moveTo y hy).freshVertex = s.freshVertex := by rfl
@[grind =] theorem BGRWState.isFiniteBGRW_moveTo (s : BGRWState) (y : ℕ)
    (hy : y ∈ s.verts) : IsFiniteBGRW (s.moveTo y hy) ↔ IsFiniteBGRW s := by rfl
@[simp, grind =] theorem BGRWState.moveTo_posNat (s : BGRWState) :
    s.moveTo s.posNat s.pos.2 = s := by ext u v <;> rfl

/-- Totalized walker jump: moves to `y` when `y ∈ s.verts`, and stays at `s` otherwise. -/
noncomputable def BGRWState.jumpTo (s : BGRWState) (y : ℕ) : BGRWState :=
  @dite _ (y ∈ s.verts) (Classical.dec _) (fun hy ↦ s.moveTo y hy) (fun _ ↦ s)
theorem BGRWState.jumpTo_def (s : BGRWState) (y : ℕ) :
    s.jumpTo y = @dite _ (y ∈ s.verts) (Classical.dec _)
      (fun hy ↦ s.moveTo y hy) (fun _ ↦ s) := by rfl
theorem BGRWState.jumpTo_of_mem {s : BGRWState} {y : ℕ} (hy : y ∈ s.verts) :
    s.jumpTo y = s.moveTo y hy := by simp [BGRWState.jumpTo, hy]
theorem BGRWState.posNat_jumpTo_of_mem {s : BGRWState} {y : ℕ} (hy : y ∈ s.verts) :
    (s.jumpTo y).posNat = y := by simp [BGRWState.jumpTo, hy]
@[simp, grind =] theorem BGRWState.verts_jumpTo (s : BGRWState) (y : ℕ) :
    (s.jumpTo y).verts = s.verts := by by_cases hy : y ∈ s.verts <;> simp [BGRWState.jumpTo, hy]
@[simp, grind =] theorem BGRWState.adjNat_jumpTo (s : BGRWState) (y u v : ℕ) :
    (s.jumpTo y).adjNat u v ↔ s.adjNat u v := by
  by_cases hy : y ∈ s.verts <;> simp [BGRWState.jumpTo, hy]
@[simp, grind =] theorem BGRWState.distNat_jumpTo (s : BGRWState) (y u v : ℕ) :
    (s.jumpTo y).distNat u v = s.distNat u v := by
  by_cases hy : y ∈ s.verts <;> simp [BGRWState.jumpTo, hy]
@[fun_prop] theorem measurable_jumpTo (y : ℕ) : Measurable (fun s : BGRWState ↦ s.jumpTo y) := by
  rw [measurable_to_bgrwState_iff]
  have heq : (encodeBGRW ∘ fun s : BGRWState ↦ s.jumpTo y) = fun s ↦ ((encodeBGRW s).1,
      (encodeBGRW s).2.1, @ite _ (y ∈ s.verts) (Classical.dec _) y s.posNat) := by
    funext s; refine Prod.ext (funext fun _ ↦ by simp [encodeBGRW])
      (Prod.ext (funext fun _ ↦ by simp [encodeBGRW]) ?_)
    by_cases hy : y ∈ s.verts <;> simp [encodeBGRW, BGRWState.jumpTo, hy]
  rw [heq]; exact measurable_encodeBGRW.fst.prodMk (measurable_encodeBGRW.snd.fst.prodMk
    (Measurable.ite (measurableSet_mem_verts y) measurable_const measurable_posNat))

private noncomputable def insertLeafEquiv (s : BGRWState) :
    (s.verts ⊕ Unit) ≃ (insert s.freshVertex s.verts : Set ℕ) where
  toFun := Sum.elim (fun u ↦ ⟨u.1, mem_insert_of_mem _ u.2⟩)
    (fun _ ↦ ⟨s.freshVertex, mem_insert _ _⟩)
  invFun v := @dite _ (v.1 = s.freshVertex) (Classical.dec _) (fun _ ↦ .inr ())
    (fun hv ↦ .inl ⟨v.1, (mem_insert_iff.mp v.2).resolve_left hv⟩)
  left_inv := by
    rintro (u | ⟨⟩)
    · simp [show u.1 ≠ s.freshVertex from fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.2)]
    · simp
  right_inv v := by by_cases hv : v.1 = s.freshVertex <;> apply Subtype.ext <;> simp [hv]

private noncomputable def addLeafGraph (s : BGRWState) :
    SimpleGraph (insert s.freshVertex s.verts : Set ℕ) :=
  (SimpleGraph.attachTree s.graph (⊥ : SimpleGraph Unit) s.pos ()).map
    (insertLeafEquiv s).toEmbedding
private noncomputable def addLeafGraph_iso (s : BGRWState) :
    SimpleGraph.attachTree s.graph (⊥ : SimpleGraph Unit) s.pos () ≃g addLeafGraph s :=
  SimpleGraph.Iso.map (insertLeafEquiv s) _

private lemma addLeafGraph_adj_iff (s : BGRWState)
    (u v : (insert s.freshVertex s.verts : Set ℕ)) :
    (addLeafGraph s).Adj u v ↔ s.adjNat u.1 v.1 ∨
      (u.1 = s.freshVertex ∧ v.1 = s.posNat) ∨ (u.1 = s.posNat ∧ v.1 = s.freshVertex) := by
  have h := (addLeafGraph_iso s).symm.map_adj_iff (v := u) (w := v)
  rw [← h]; change (SimpleGraph.attachTree s.graph (⊥ : SimpleGraph Unit) s.pos ()).Adj
    ((insertLeafEquiv s).symm u) ((insertLeafEquiv s).symm v) ↔ _
  by_cases hu : u.1 = s.freshVertex <;> by_cases hv : v.1 = s.freshVertex
  · simp [insertLeafEquiv, hu, hv, s.freshVertex_ne_posNat]
  · have hna : ¬s.adjNat s.freshVertex v.1 := fun ha ↦ s.freshVertex_not_mem_verts ha.1
    simp [insertLeafEquiv, hu, hv, hna, Subtype.ext_iff, BGRWState.posNat]
  · have hna : ¬s.adjNat u.1 s.freshVertex := fun ha ↦ s.freshVertex_not_mem_verts ha.2.1
    simp [insertLeafEquiv, hu, hv, hna, Subtype.ext_iff, BGRWState.posNat]
  · simp [insertLeafEquiv, hu, hv,
      ← s.adjNat_coe ⟨u.1, (mem_insert_iff.mp u.2).resolve_left hu⟩
        ⟨v.1, (mem_insert_iff.mp v.2).resolve_left hv⟩]

/-- Attach fresh leaf `m = s.freshVertex` by an edge to `s.pos`, keeping the walker at `s.pos`. -/
noncomputable def BGRWState.addLeafAtPos (s : BGRWState) : BGRWState where
  verts := insert s.freshVertex s.verts
  compl_infinite := by
    rw [show univ \ insert s.freshVertex s.verts = (univ \ s.verts) \ {s.freshVertex} by
      ext; simp [and_comm]]
    exact s.compl_infinite.sdiff (finite_singleton _)
  graph := addLeafGraph s
  isTree := (addLeafGraph_iso s).isTree_iff.mp
    (SimpleGraph.isTree_attachTree s.isTree .of_subsingleton s.pos ())
  locallyFinite := (addLeafGraph_iso s).isLocallyFinite_iff.mp fun x ↦ by
    cases x with
    | inl u =>
      refine (((s.locallyFinite u).image Sum.inl).insert (.inr ())).subset fun w hw ↦ ?_
      cases w with
      | inl v => exact mem_insert_of_mem _ ⟨v, hw, rfl⟩ | inr _ => exact mem_insert _ _
    | inr _ =>
      refine (finite_singleton (.inl s.pos)).subset fun w hw ↦ ?_
      cases w with
      | inl v => rw [mem_neighborSet, SimpleGraph.attachTree_adj_inr_inl] at hw; simp [hw.2]
      | inr _ => exact hw.elim
  pos := ⟨s.posNat, mem_insert_of_mem _ s.pos.2⟩

@[simp, grind =] theorem BGRWState.verts_addLeafAtPos (s : BGRWState) :
    s.addLeafAtPos.verts = insert s.freshVertex s.verts := by rfl
@[simp, grind =] theorem BGRWState.posNat_addLeafAtPos (s : BGRWState) :
    s.addLeafAtPos.posNat = s.posNat := by rfl
@[grind =] theorem BGRWState.isFiniteBGRW_addLeafAtPos (s : BGRWState) :
    IsFiniteBGRW s.addLeafAtPos ↔ IsFiniteBGRW s :=
  ⟨fun h ↦ h.subset (subset_insert _ _), fun h ↦ h.insert _⟩
/-- Attaching a fresh leaf increases the vertex cardinality of a finite BGRW state by `1`. -/
theorem BGRWState.ncard_verts_addLeafAtPos {s : BGRWState} (hs : IsFiniteBGRW s) :
    s.addLeafAtPos.verts.ncard = s.verts.ncard + 1 :=
  Set.ncard_insert_of_notMem s.freshVertex_not_mem_verts hs
@[simp, grind =] theorem BGRWState.adjNat_addLeafAtPos (s : BGRWState) (u v : ℕ) :
    s.addLeafAtPos.adjNat u v ↔ s.adjNat u v ∨
      (u = s.freshVertex ∧ v = s.posNat) ∨ (u = s.posNat ∧ v = s.freshVertex) := by
  refine ⟨fun ⟨hu, hv, h⟩ ↦ (addLeafGraph_adj_iff s ⟨u, hu⟩ ⟨v, hv⟩).mp h, fun h ↦ ?_⟩
  have hm : u ∈ s.addLeafAtPos.verts ∧ v ∈ s.addLeafAtPos.verts := by
    rcases h with ha | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨mem_insert_of_mem _ ha.1, mem_insert_of_mem _ ha.2.1⟩
    · exact ⟨mem_insert _ _, mem_insert_of_mem _ s.pos.2⟩
    · exact ⟨mem_insert_of_mem _ s.pos.2, mem_insert _ _⟩
  exact ⟨hm.1, hm.2, (addLeafGraph_adj_iff s ⟨u, hm.1⟩ ⟨v, hm.2⟩).mpr h⟩
@[simp, grind =] theorem BGRWState.neighborFinsetNat_addLeafAtPos_freshVertex (s : BGRWState) :
    s.addLeafAtPos.neighborFinsetNat s.freshVertex = {s.posNat} := by
  ext v; simp only [BGRWState.mem_neighborFinsetNat, BGRWState.adjNat_addLeafAtPos,
    Finset.mem_singleton, s.freshVertex_ne_posNat, false_and, or_false, true_and]
  exact ⟨fun h ↦ h.elim (fun ha ↦ (s.freshVertex_not_mem_verts ha.1).elim) id, Or.inr⟩
@[simp, grind =] theorem BGRWState.neighborFinsetNat_addLeafAtPos_posNat (s : BGRWState) :
    s.addLeafAtPos.neighborFinsetNat s.posNat =
      insert s.freshVertex (s.neighborFinsetNat s.posNat) := by
  ext v; simp only [BGRWState.mem_neighborFinsetNat, BGRWState.adjNat_addLeafAtPos,
    Finset.mem_insert, s.freshVertex_ne_posNat.symm, false_and, true_and, false_or]; tauto
theorem BGRWState.neighborFinsetNat_addLeafAtPos_of_ne {s : BGRWState} {u : ℕ}
    (hum : u ≠ s.freshVertex) (hup : u ≠ s.posNat) :
    s.addLeafAtPos.neighborFinsetNat u = s.neighborFinsetNat u := by ext; simp [hum, hup]
@[simp, grind =] theorem BGRWState.degNat_addLeafAtPos_freshVertex (s : BGRWState) :
    s.addLeafAtPos.degNat s.freshVertex = 1 := by simp [BGRWState.degNat]
@[simp, grind =] theorem BGRWState.degNat_addLeafAtPos_posNat (s : BGRWState) :
    s.addLeafAtPos.degNat s.posNat = s.degAtPos + 1 := by
  have hnot : s.freshVertex ∉ s.neighborFinsetNat s.posNat :=
    fun h ↦ s.freshVertex_not_mem_verts (s.mem_of_mem_neighborFinsetNat h)
  rw [BGRWState.degNat_def, s.neighborFinsetNat_addLeafAtPos_posNat,
    Finset.card_insert_of_notMem hnot, s.card_neighborFinsetNat_posNat]
theorem BGRWState.degNat_addLeafAtPos_of_ne {s : BGRWState} {u : ℕ}
    (hum : u ≠ s.freshVertex) (hup : u ≠ s.posNat) :
    s.addLeafAtPos.degNat u = s.degNat u := by
  simp [BGRWState.degNat_def, s.neighborFinsetNat_addLeafAtPos_of_ne hum hup]

private noncomputable def embedAddLeaf (s : BGRWState) : s.graph ↪g s.addLeafAtPos.graph where
  toFun u := ⟨u.1, s.verts_addLeafAtPos ▸ mem_insert_of_mem _ u.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)
  map_rel_iff' {u v} := by
    change s.addLeafAtPos.graph.Adj ⟨u.1, _⟩ ⟨v.1, _⟩ ↔ s.graph.Adj u v
    rw [← s.addLeafAtPos.adjNat_coe, s.adjNat_addLeafAtPos, s.adjNat_coe]
    have hu : u.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ u.2)
    have hv : v.1 ≠ s.freshVertex := fun h ↦ s.freshVertex_not_mem_verts (h ▸ v.2)
    simp [hu, hv]

/-- Adding a leaf at `s.pos` preserves all pairwise distances between vertices of `s`. -/
theorem BGRWState.distNat_addLeafAtPos_of_mem {s : BGRWState} {u v : ℕ} (hu : u ∈ s.verts)
    (hv : v ∈ s.verts) : s.addLeafAtPos.distNat u v = s.distNat u v := by
  let e := embedAddLeaf s
  rw [s.distNat_of_mem hu hv, s.addLeafAtPos.distNat_of_mem (mem_insert_of_mem _ hu)
    (mem_insert_of_mem _ hv)]
  obtain ⟨p, hp_p, hp_l⟩ := s.isTree.connected.exists_path_of_dist ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨q, hq_p, hq_l⟩ :=
    s.addLeafAtPos.isTree.connected.exists_path_of_dist (e ⟨u, hu⟩) (e ⟨v, hv⟩)
  have heq : p.map e.toHom = q := Subtype.mk.inj
    ((s.addLeafAtPos.isTree.isAcyclic.subsingleton_path _ _).elim
      ⟨_, hp_p.map e.injective⟩ ⟨_, hq_p⟩)
  change s.addLeafAtPos.graph.dist (e ⟨u, hu⟩) (e ⟨v, hv⟩) = _
  rw [← hq_l, ← heq, Walk.length_map, hp_l]

/-- Distance from `s.freshVertex` to `u ∈ s.verts` in `s.addLeafAtPos` equals
`s.distNat s.posNat u + 1`. -/
theorem BGRWState.distNat_addLeafAtPos_freshVertex_left {s : BGRWState} {u : ℕ}
    (hu : u ∈ s.verts) : s.addLeafAtPos.distNat s.freshVertex u = s.distNat s.posNat u + 1 := by
  let e := embedAddLeaf s
  let m' : s.addLeafAtPos.verts := ⟨s.freshVertex, mem_insert _ _⟩
  have hadj : s.addLeafAtPos.graph.Adj m' (e s.pos) :=
    (s.addLeafAtPos.adjNat_coe m' (e s.pos)).mp
      ((s.adjNat_addLeafAtPos _ _).mpr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  obtain ⟨p, hp_p, hp_l⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨u, hu⟩
  obtain ⟨w, hw_p, hw_l⟩ := s.addLeafAtPos.isTree.connected.exists_path_of_dist m' (e ⟨u, hu⟩)
  have hnm : m' ∉ (p.map e.toHom).support := fun hm ↦ by
    rw [Walk.support_map, List.mem_map] at hm
    obtain ⟨v, _, hv⟩ := hm; exact s.freshVertex_not_mem_verts (Subtype.mk.inj hv ▸ v.2)
  have heq : Walk.cons hadj (p.map e.toHom) = w := Subtype.mk.inj
    ((s.addLeafAtPos.isTree.isAcyclic.subsingleton_path _ _).elim
      ⟨_, (Walk.cons_isPath_iff _ _).mpr ⟨hp_p.map e.injective, hnm⟩⟩ ⟨_, hw_p⟩)
  rw [s.addLeafAtPos.distNat_of_mem (s.verts_addLeafAtPos.symm ▸ mem_insert _ _)
      (s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hu),
    s.distNat_of_mem s.posNat_mem_verts hu]
  change s.addLeafAtPos.graph.dist m' (e ⟨u, hu⟩) = s.graph.dist s.pos ⟨u, hu⟩ + 1
  rw [← hw_l, ← heq, Walk.length_cons, Walk.length_map, hp_l]
theorem BGRWState.distNat_addLeafAtPos_freshVertex_right {s : BGRWState} {u : ℕ}
    (hu : u ∈ s.verts) : s.addLeafAtPos.distNat u s.freshVertex = s.distNat u s.posNat + 1 := by
  rw [s.addLeafAtPos.distNat_comm, s.distNat_addLeafAtPos_freshVertex_left hu, s.distNat_comm]

@[fun_prop] theorem measurable_addLeafAtPos : Measurable BGRWState.addLeafAtPos := by
  rw [measurable_to_bgrwState_iff]
  have heq : encodeBGRW ∘ BGRWState.addLeafAtPos = fun s : BGRWState ↦
      (fun u ↦ @ite _ (s.freshVertex = u ∨ u ∈ s.verts) (Classical.dec _) true false,
       fun e : ℕ × ℕ ↦ @ite _ (s.adjNat e.1 e.2 ∨ (s.freshVertex = e.1 ∧ s.posNat = e.2) ∨
         (s.posNat = e.1 ∧ s.freshVertex = e.2)) (Classical.dec _) true false, s.posNat) := by
    funext s
    refine Prod.ext (funext fun _ ↦ by simp [encodeBGRW, BGRWState.verts_addLeafAtPos, eq_comm])
      (Prod.ext (funext fun _ ↦ by simp [encodeBGRW, BGRWState.adjNat_addLeafAtPos, eq_comm]) rfl)
  rw [heq]
  refine Measurable.prodMk (measurable_pi_iff.mpr fun u ↦ Measurable.ite
      ((measurable_freshVertex (measurableSet_singleton u)).union (measurableSet_mem_verts u))
      measurable_const measurable_const)
    (Measurable.prodMk (measurable_pi_iff.mpr fun e ↦ Measurable.ite
      ((measurableSet_adjNat e.1 e.2).union
        (((measurable_freshVertex (measurableSet_singleton e.1)).inter
          (measurable_posNat (measurableSet_singleton e.2))).union
        ((measurable_posNat (measurableSet_singleton e.1)).inter
          (measurable_freshVertex (measurableSet_singleton e.2)))))
      measurable_const measurable_const) measurable_posNat)

/-- Clamp a real parameter `p` into `[0, 1]`. -/
def clampProb (p : ℝ) : ℝ := min 1 (max 0 p)
theorem clampProb_def (p : ℝ) : clampProb p = min 1 (max 0 p) := by rfl
theorem clampProb_nonneg (p : ℝ) : 0 ≤ clampProb p := le_min zero_le_one (le_max_left 0 p)
theorem clampProb_le_one (p : ℝ) : clampProb p ≤ 1 := min_le_left 1 (max 0 p)
theorem one_sub_clampProb_nonneg (p : ℝ) : 0 ≤ 1 - clampProb p :=
  sub_nonneg.mpr (clampProb_le_one p)
@[simp, grind =] theorem clampProb_eq_self {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    clampProb p = p := by rw [clampProb, max_eq_right hp0, min_eq_right hp1]

private noncomputable def bgrwStepMeasure (p : ℝ) (s : BGRWState) : Measure BGRWState :=
  (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
    ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) •
      Measure.dirac (s.addLeafAtPos.jumpTo y)) +
  if s.degAtPos = 0 then ENNReal.ofReal (1 - clampProb p) • Measure.dirac s
  else ∑ y ∈ s.neighborFinsetNat s.posNat,
    ENNReal.ofReal ((1 - clampProb p) / (s.degAtPos : ℝ)) • Measure.dirac (s.jumpTo y)

private lemma finset_sum_measure_apply {ι : Type*} (I : Finset ι) (ν : ι → Measure BGRWState)
    (A : Set BGRWState) : (∑ i ∈ I, ν i) A = ∑ i ∈ I, ν i A := by
  classical
  induction I using Finset.induction_on with
  | empty => simp | insert a J ha ih => simp [Finset.sum_insert ha, add_apply, ih]
private lemma lintegral_finset_sum_dirac {ι : Type*} (I : Finset ι) (w : ι → ℝ≥0∞)
    (g : ι → BGRWState) (f : BGRWState → ℝ≥0∞) :
    (∫⁻ s', f s' ∂∑ i ∈ I, w i • Measure.dirac (g i)) = ∑ i ∈ I, w i * f (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, ih, Finset.sum_insert ha]
private lemma integrable_finset_sum_dirac {E ι : Type*} [NormedAddCommGroup E] (I : Finset ι)
    (w : ι → ℝ) (g : ι → BGRWState) (f : BGRWState → E) :
    Integrable f (∑ i ∈ I, ENNReal.ofReal (w i) • Measure.dirac (g i)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih
private lemma integral_finset_sum_dirac {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (I : Finset ι) (w : ι → ℝ) (hw : ∀ i ∈ I, 0 ≤ w i) (g : ι → BGRWState)
    (f : BGRWState → E) :
    (∫ s', f s' ∂∑ i ∈ I, ENNReal.ofReal (w i) • Measure.dirac (g i)) = ∑ i ∈ I, w i • f (g i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (integrable_finset_sum_dirac J w g f), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a J)),
      ih (fun i hi ↦ hw i (Finset.mem_insert_of_mem hi)), Finset.sum_insert ha]

private lemma measurable_bgrwStepMeasure (p : ℝ) : Measurable (bgrwStepMeasure p) := by
  refine Measure.measurable_of_measurable_coe _ fun A hA ↦ ?_
  let τ : BGRWState → ℕ × ℕ × Finset ℕ :=
    fun s ↦ (s.posNat, s.freshVertex, s.neighborFinsetNat s.posNat)
  have hτ : Measurable τ := measurable_posNat.prodMk <| measurable_freshVertex.prodMk <|
    measurable_to_countable' fun F ↦ by
      rw [show (fun s : BGRWState ↦ s.neighborFinsetNat s.posNat) ⁻¹' {F} =
          ⋃ x : ℕ, {s | s.posNat = x} ∩ {s | s.neighborFinsetNat x = F} by ext s; simp]
      exact MeasurableSet.iUnion fun x ↦ (measurable_posNat (measurableSet_singleton x)).inter
        (measurableSet_neighborFinsetNat_eq x F)
  let g : ℕ × ℕ × Finset ℕ → BGRWState → ℝ≥0∞ := fun ⟨_, m, F⟩ s ↦
    (∑ y ∈ insert m F, ENNReal.ofReal (clampProb p / (F.card + 1 : ℝ)) *
      A.indicator 1 (s.addLeafAtPos.jumpTo y)) +
    if F.card = 0 then ENNReal.ofReal (1 - clampProb p) * A.indicator 1 s
    else ∑ y ∈ F, ENNReal.ofReal ((1 - clampProb p) / (F.card : ℝ)) * A.indicator 1 (s.jumpTo y)
  have hg : ∀ c, Measurable (g c) := fun ⟨_, m, F⟩ ↦ by
    refine (Finset.measurable_sum (insert m F) fun y _ ↦ measurable_const.mul
      ((measurable_const.indicator hA).comp
        ((measurable_jumpTo y).comp measurable_addLeafAtPos))).add ?_
    split_ifs
    · exact measurable_const.mul (measurable_const.indicator hA)
    · exact Finset.measurable_sum F fun y _ ↦ measurable_const.mul
        ((measurable_const.indicator hA).comp (measurable_jumpTo y))
  have heq : ∀ s, bgrwStepMeasure p s A = g (τ s) s := fun s ↦ by
    simp only [bgrwStepMeasure, add_apply, finset_sum_measure_apply, smul_apply,
      Measure.dirac_apply' _ hA, smul_eq_mul, g, τ, s.card_neighborFinsetNat_posNat,
      s.neighborFinsetNat_addLeafAtPos_posNat]
    congr 1; split_ifs <;> simp [Measure.dirac_apply' _ hA]
  intro S hS
  rw [show (fun s ↦ bgrwStepMeasure p s A) ⁻¹' S = ⋃ c, (τ ⁻¹' {c}) ∩ (g c ⁻¹' S) by
    ext s; simp only [mem_preimage, heq, mem_iUnion, mem_inter_iff, mem_singleton_iff]
    exact ⟨fun hs ↦ ⟨τ s, rfl, hs⟩, fun ⟨_, hc, hs⟩ ↦ hc ▸ hs⟩]
  exact MeasurableSet.iUnion fun c ↦ (hτ (measurableSet_singleton c)).inter (hg c hS)

/-- Markov transition kernel `K_p` of the Bernoulli Growth Random Walk. -/
noncomputable def bgrwKernel (p : ℝ) : Kernel BGRWState BGRWState where
  toFun := bgrwStepMeasure p
  measurable' := measurable_bgrwStepMeasure p

/-- Explicit one-step measure formula for `bgrwKernel p s`. -/
theorem bgrwKernel_apply (p : ℝ) (s : BGRWState) :
    bgrwKernel p s =
      (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) •
          Measure.dirac (s.addLeafAtPos.jumpTo y)) +
      if s.degAtPos = 0 then ENNReal.ofReal (1 - clampProb p) • Measure.dirac s
      else ∑ y ∈ s.neighborFinsetNat s.posNat,
        ENNReal.ofReal ((1 - clampProb p) / (s.degAtPos : ℝ)) • Measure.dirac (s.jumpTo y) := by rfl

/-- `bgrwKernel p` is a Markov kernel for every `p : ℝ`. -/
instance instIsMarkovKernelBgrwKernel (p : ℝ) : IsMarkovKernel (bgrwKernel p) where
  isProbabilityMeasure s := by
    refine ⟨?_⟩; rw [bgrwKernel_apply, add_apply, finset_sum_measure_apply]
    have hcard : (s.addLeafAtPos.neighborFinsetNat s.posNat).card = s.degAtPos + 1 := by
      rw [← BGRWState.degNat_def, s.degNat_addLeafAtPos_posNat]
    have h1 : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        (ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) •
          Measure.dirac (s.addLeafAtPos.jumpTo y)) univ) = ENNReal.ofReal (clampProb p) := by
      simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, indicator_of_mem,
        Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [← ENNReal.ofReal_natCast, Nat.cast_add, Nat.cast_one,
        ← ENNReal.ofReal_mul (by positivity), mul_div_cancel₀ _ (by positivity)]
    have h2 : (if s.degAtPos = 0 then ENNReal.ofReal (1 - clampProb p) • Measure.dirac s
        else ∑ y ∈ s.neighborFinsetNat s.posNat,
          ENNReal.ofReal ((1 - clampProb p) / (s.degAtPos : ℝ)) • Measure.dirac (s.jumpTo y))
        univ = ENNReal.ofReal (1 - clampProb p) := by
      split_ifs with hd
      · simp
      · have hd_pos : (0 : ℝ) < s.degAtPos := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
        rw [finset_sum_measure_apply]
        simp only [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, mem_univ,
          indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one, Finset.sum_const,
          s.card_neighborFinsetNat_posNat, nsmul_eq_mul]
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          mul_div_cancel₀ _ (ne_of_gt hd_pos)]
    rw [h1, h2, ← ENNReal.ofReal_add (clampProb_nonneg p) (one_sub_clampProb_nonneg p)]; simp

/-- Exact Lebesgue integral formula for `bgrwKernel p s`. -/
theorem lintegral_bgrwKernel (p : ℝ) (s : BGRWState) (f : BGRWState → ℝ≥0∞) :
    ∫⁻ s', f s' ∂bgrwKernel p s =
      (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) * f (s.addLeafAtPos.jumpTo y)) +
      if s.degAtPos = 0 then ENNReal.ofReal (1 - clampProb p) * f s
      else ∑ y ∈ s.neighborFinsetNat s.posNat,
        ENNReal.ofReal ((1 - clampProb p) / (s.degAtPos : ℝ)) * f (s.jumpTo y) := by
  rw [bgrwKernel_apply, lintegral_add_measure, lintegral_finset_sum_dirac]
  congr 1; split_ifs
  · rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  · exact lintegral_finset_sum_dirac _ _ _ _
/-- Every function into a normed space is integrable against `bgrwKernel p s`. -/
theorem integrable_bgrwKernel {E : Type*} [NormedAddCommGroup E] (p : ℝ) (s : BGRWState)
    (f : BGRWState → E) : Integrable f (bgrwKernel p s) := by
  rw [bgrwKernel_apply]; refine (integrable_finset_sum_dirac _ _ _ _).add_measure ?_
  split_ifs
  · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  · exact integrable_finset_sum_dirac _ _ _ _
/-- Exact Bochner integral formula for `bgrwKernel p s`. -/
theorem integral_bgrwKernel {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (p : ℝ) (s : BGRWState) (f : BGRWState → E) :
    ∫ s', f s' ∂bgrwKernel p s =
      (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        (clampProb p / (s.degAtPos + 1 : ℝ)) • f (s.addLeafAtPos.jumpTo y)) +
      if s.degAtPos = 0 then (1 - clampProb p) • f s
      else ∑ y ∈ s.neighborFinsetNat s.posNat,
        ((1 - clampProb p) / (s.degAtPos : ℝ)) • f (s.jumpTo y) := by
  rw [bgrwKernel_apply, integral_add_measure (integrable_finset_sum_dirac _ _ _ _)
    (by split_ifs
        · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
        · exact integrable_finset_sum_dirac _ _ _ _),
    integral_finset_sum_dirac _ _ (fun _ _ ↦ div_nonneg (clampProb_nonneg p) (by positivity))]
  congr 1; split_ifs
  · rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (one_sub_clampProb_nonneg p)]
  · exact integral_finset_sum_dirac _ _
      (fun _ _ ↦ div_nonneg (one_sub_clampProb_nonneg p) (Nat.cast_nonneg _)) _ _
/-- Real probability formula for `(bgrwKernel p s).real A` on measurable events `A`. -/
theorem bgrwKernel_real_apply (p : ℝ) (s : BGRWState) {A : Set BGRWState} (hA : MeasurableSet A) :
    (bgrwKernel p s).real A =
      (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
        (clampProb p / (s.degAtPos + 1 : ℝ)) * A.indicator 1 (s.addLeafAtPos.jumpTo y)) +
      if s.degAtPos = 0 then (1 - clampProb p) * A.indicator 1 s
      else ∑ y ∈ s.neighborFinsetNat s.posNat,
        ((1 - clampProb p) / (s.degAtPos : ℝ)) * A.indicator 1 (s.jumpTo y) := by
  rw [← integral_indicator_one hA, integral_bgrwKernel]; simp [smul_eq_mul]

/-- Almost surely under `bgrwKernel p s`, `distNat posNat y` changes by at most `1`. -/
theorem ae_bgrwKernel_abs_distNat_sub_le_one (p : ℝ) (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    ∀ᵐ s' ∂bgrwKernel p s,
      |(s'.distNat s'.posNat y : ℤ) - (s.distNat s.posNat y : ℤ)| ≤ 1 := by
  have hstep : ∀ {t : BGRWState} {z : ℕ}, t.adjNat t.posNat z → y ∈ t.verts →
      |(t.distNat z y : ℤ) - (t.distNat t.posNat y : ℤ)| ≤ 1 := fun {t z} hadj hyt ↦ by
    have h1 := t.distNat_triangle (t.adjNat_mem_right hadj) t.posNat_mem_verts hyt
    have h2 := t.distNat_triangle t.posNat_mem_verts (t.adjNat_mem_right hadj) hyt
    have ha1 : t.distNat t.posNat z = 1 := t.distNat_eq_one_iff_adjNat.mpr hadj
    have ha2 := t.distNat_eq_one_iff_adjNat.mpr (BGRWState.adjNat_symm hadj)
    rw [abs_le]; omega
  let Bad : Set BGRWState :=
    {s' | ¬|(s'.distNat s'.posNat y : ℤ) - (s.distNat s.posNat y : ℤ)| ≤ 1}
  have hm : MeasurableSet Bad := measurable_distNat_posNat y
    (show MeasurableSet {n : ℕ | ¬|(n : ℤ) - (s.distNat s.posNat y : ℤ)| ≤ 1} from trivial)
  rw [ae_iff, ← lintegral_indicator_one hm, lintegral_bgrwKernel]
  have h1 : (∑ z ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) *
        Bad.indicator 1 (s.addLeafAtPos.jumpTo z)) = 0 := Finset.sum_eq_zero fun z hz ↦ by
    have hle : |(s.addLeafAtPos.distNat z y : ℤ) - (s.distNat s.posNat y : ℤ)| ≤ 1 := by
      rw [← s.distNat_addLeafAtPos_of_mem s.posNat_mem_verts hy]
      exact hstep (s.addLeafAtPos.mem_neighborFinsetNat.mp hz) (mem_insert_of_mem _ hy)
    simp [Bad, s.addLeafAtPos.posNat_jumpTo_of_mem (s.addLeafAtPos.mem_of_mem_neighborFinsetNat hz),
      hle]
  rw [h1, zero_add]; split_ifs
  · simp [Bad]
  · exact Finset.sum_eq_zero fun z hz ↦ by
      simp [Bad, s.posNat_jumpTo_of_mem (s.mem_of_mem_neighborFinsetNat hz),
        hstep (s.mem_neighborFinsetNat.mp hz) hy]

private lemma card_neighbors_dist_inc_ge (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    s.degAtPos - 1 ≤ ((s.neighborFinsetNat s.posNat).filter
      fun z ↦ s.distNat z y = s.distNat s.posNat y + 1).card := by
  by_cases hxy : s.posNat = y
  · subst hxy
    have hall : (s.neighborFinsetNat s.posNat).filter
        (fun z ↦ s.distNat z s.posNat = s.distNat s.posNat s.posNat + 1) =
        s.neighborFinsetNat s.posNat := Finset.filter_eq_self.mpr fun z hz ↦ by
      rw [s.distNat_self, zero_add, s.distNat_eq_one_iff_adjNat]
      exact BGRWState.adjNat_symm (s.mem_neighborFinsetNat.mp hz)
    rw [hall, s.card_neighborFinsetNat_posNat]; omega
  · obtain ⟨q, hq_p, hq_l⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨y, hy⟩
    have hsub : s.neighborFinsetNat s.posNat \ {q.snd.1} ⊆
        (s.neighborFinsetNat s.posNat).filter fun z ↦ s.distNat z y = s.distNat s.posNat y + 1 := by
      intro z hz; rcases Finset.mem_sdiff.mp hz with ⟨hz_m, hz_ne⟩
      rw [Finset.mem_singleton] at hz_ne; refine Finset.mem_filter.mpr ⟨hz_m, ?_⟩
      obtain ⟨hp_m, hz_v, hadj0⟩ := s.mem_neighborFinsetNat.mp hz_m
      have hadj : s.graph.Adj s.pos ⟨z, hz_v⟩ :=
        (Subtype.ext s.posNat_def : (⟨s.posNat, hp_m⟩ : s.verts) = s.pos) ▸ hadj0
      have hns : (⟨z, hz_v⟩ : s.verts) ∉ q.support := fun hs ↦
        hz_ne (congrArg Subtype.val (s.isTree.isAcyclic.eq_snd_of_adj_start hq_p hadj hs))
      obtain ⟨r, hr_p, hr_l⟩ := s.isTree.connected.exists_path_of_dist ⟨z, hz_v⟩ ⟨y, hy⟩
      have hr_eq : r = Walk.cons hadj.symm q := Subtype.mk.inj
        ((s.isTree.isAcyclic.subsingleton_path ⟨z, hz_v⟩ ⟨y, hy⟩).elim ⟨r, hr_p⟩
          ⟨_, (Walk.cons_isPath_iff hadj.symm q).mpr ⟨hq_p, hns⟩⟩)
      rw [s.distNat_of_mem hz_v hy, BGRWState.posNat_def, s.distNat_coe s.pos ⟨y, hy⟩,
        ← hr_l, hr_eq, Walk.length_cons, hq_l]
    exact (Finset.le_card_sdiff {q.snd.1} _).trans (Finset.card_le_card hsub)

/-- One-step lower bound `p / 2` on the probability that `distNat posNat y` increases by `1`. -/
theorem bgrwKernel_real_distNat_eq_add_one_ge {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (s : BGRWState) {y : ℕ} (hy : y ∈ s.verts) :
    p / 2 ≤ (bgrwKernel p s).real {s' | s'.distNat s'.posNat y = s.distNat s.posNat y + 1} := by
  let E : Set BGRWState := {s' | s'.distNat s'.posNat y = s.distNat s.posNat y + 1}
  have hE : MeasurableSet E :=
    measurable_distNat_posNat y (measurableSet_singleton (s.distNat s.posNat y + 1))
  rw [bgrwKernel_real_apply p s hE, clampProb_eq_self hp0.le hp1]
  have hm_m : s.freshVertex ∈ s.addLeafAtPos.neighborFinsetNat s.posNat := by simp
  have hm_E : s.addLeafAtPos.jumpTo s.freshVertex ∈ E := by
    simp [E, s.addLeafAtPos.posNat_jumpTo_of_mem (s.addLeafAtPos.mem_of_mem_neighborFinsetNat hm_m),
      s.distNat_addLeafAtPos_freshVertex_left hy]
  have hsingle := Finset.single_le_sum
    (f := fun z ↦ (p / (s.degAtPos + 1 : ℝ)) * E.indicator 1 (s.addLeafAtPos.jumpTo z))
    (fun _ _ ↦ mul_nonneg (div_nonneg hp0.le (by positivity))
      (indicator_nonneg (fun _ _ ↦ zero_le_one) _)) hm_m
  rcases lt_trichotomy s.degAtPos 1 with hd0 | hd1 | hd2
  · have h0 : s.degAtPos = 0 := by omega
    have hnn : 0 ≤ (1 - p) * E.indicator 1 s :=
      mul_nonneg (sub_nonneg.mpr hp1) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hg := (show p / (s.degAtPos + 1 : ℝ) * E.indicator 1 (s.addLeafAtPos.jumpTo s.freshVertex)
        = p by simp [h0, hm_E]) ▸ hsingle
    rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h]; linarith
  · have hnn : 0 ≤ ∑ z ∈ s.neighborFinsetNat s.posNat,
        ((1 - p) / (s.degAtPos : ℝ)) * E.indicator 1 (s.jumpTo z) := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (div_nonneg (sub_nonneg.mpr hp1) (Nat.cast_nonneg _))
        (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    have hg := (show p / (s.degAtPos + 1 : ℝ) * E.indicator 1 (s.addLeafAtPos.jumpTo s.freshVertex)
        = p / 2 by simp [hd1, hm_E, one_add_one_eq_two]) ▸ hsingle
    rw [ite_eq_right_iff.mpr (by omega)]; linarith
  · rw [ite_eq_right_iff.mpr (by omega)]
    let F := (s.neighborFinsetNat s.posNat).filter fun z ↦ s.distNat z y = s.distNat s.posNat y + 1
    have hF_c : s.degAtPos - 1 ≤ F.card := card_neighbors_dist_inc_ge s hy
    have hm_nF : s.freshVertex ∉ F := fun h ↦
      s.freshVertex_not_mem_verts (s.mem_of_mem_neighborFinsetNat (Finset.mem_of_mem_filter _ h))
    have hsum_eq : ∀ (t : BGRWState) (c : ℝ),
        (∑ z ∈ t.neighborFinsetNat t.posNat, c * E.indicator 1 (t.jumpTo z)) =
          c * ((t.neighborFinsetNat t.posNat).filter
            fun z ↦ t.distNat z y = s.distNat s.posNat y + 1).card := fun t c ↦ by
      rw [← Finset.mul_sum, ← Finset.sum_boole]; congr 1; refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hpz := t.posNat_jumpTo_of_mem (t.mem_of_mem_neighborFinsetNat hz)
      by_cases h : t.distNat z y = s.distNat s.posNat y + 1 <;> simp [E, hpz, h]
    have hstay := hsum_eq s ((1 - p) / (s.degAtPos : ℝ))
    have hgrow_eq := s.posNat_addLeafAtPos ▸ hsum_eq s.addLeafAtPos (p / (s.degAtPos + 1 : ℝ))
    have hsub : insert s.freshVertex F ⊆ (s.addLeafAtPos.neighborFinsetNat s.posNat).filter
        fun z ↦ s.addLeafAtPos.distNat z y = s.distNat s.posNat y + 1 := fun z hz ↦ by
      rcases Finset.mem_insert.mp hz with rfl | hzF
      · exact Finset.mem_filter.mpr ⟨hm_m, s.distNat_addLeafAtPos_freshVertex_left hy⟩
      · rcases Finset.mem_filter.mp hzF with ⟨hnb, hd⟩
        exact Finset.mem_filter.mpr ⟨by simp [hnb],
          (s.distNat_addLeafAtPos_of_mem (s.mem_of_mem_neighborFinsetNat hnb) hy).trans hd⟩
    have hcard_le : (F.card : ℝ) + 1 ≤ ((s.addLeafAtPos.neighborFinsetNat s.posNat).filter
        fun z ↦ s.addLeafAtPos.distNat z y = s.distNat s.posNat y + 1).card := by
      have := Finset.card_le_card hsub; rw [Finset.card_insert_of_notMem hm_nF] at this
      exact_mod_cast this
    have hgrow : (p / (s.degAtPos + 1 : ℝ)) * ((F.card : ℝ) + 1) ≤ _ :=
      hgrow_eq ▸ mul_le_mul_of_nonneg_left hcard_le (div_nonneg hp0.le (by positivity))
    have hd_r : (2 : ℝ) ≤ s.degAtPos := by exact_mod_cast hd2
    have hF_r : (s.degAtPos : ℝ) - 1 ≤ F.card := by
      have h1 : ((s.degAtPos - 1 : ℕ) : ℝ) ≤ F.card := by exact_mod_cast hF_c
      rwa [Nat.cast_sub (by omega : 1 ≤ s.degAtPos), Nat.cast_one] at h1
    have hb1 : (1 / 2 : ℝ) ≤ ((F.card : ℝ) + 1) / (s.degAtPos + 1 : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hb2 : (1 / 2 : ℝ) ≤ (F.card : ℝ) / (s.degAtPos : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hpg : p * (1 / 2) ≤ (p / (s.degAtPos + 1 : ℝ)) * ((F.card : ℝ) + 1) :=
      (mul_le_mul_of_nonneg_left hb1 hp0.le).trans_eq (by ring)
    have hps : (1 - p) * (1 / 2) ≤ ((1 - p) / (s.degAtPos : ℝ)) * F.card :=
      (mul_le_mul_of_nonneg_left hb2 (sub_nonneg.mpr hp1)).trans_eq (by ring)
    linarith

end Kernel
/-! ### Trajectory laws, natural filtration, and Markov properties -/
section TrajectoryLaw

/-- Path law `ℙ_{μ, p}` on `ℕ → BGRWState` with initial law `μ` and parameter `p`. -/
noncomputable def bgrwLaw (μ : Measure BGRWState) (p : ℝ) : Measure (ℕ → BGRWState) :=
  TauCeti.Probability.markovChainLaw μ (bgrwKernel p)
/-- Path law `ℙ_{s₀, p}` started deterministically at `s₀ : BGRWState`. -/
noncomputable def bgrwStateLaw (s₀ : BGRWState) (p : ℝ) : Measure (ℕ → BGRWState) :=
  bgrwLaw (Measure.dirac s₀) p
theorem bgrwLaw_def (μ : Measure BGRWState) (p : ℝ) :
    bgrwLaw μ p = TauCeti.Probability.markovChainLaw μ (bgrwKernel p) := by rfl
theorem bgrwStateLaw_def (s₀ : BGRWState) (p : ℝ) :
    bgrwStateLaw s₀ p = bgrwLaw (Measure.dirac s₀) p := by rfl

/-- `bgrwLaw μ p` is a probability measure whenever `μ` is a probability measure. -/
instance instIsProbabilityMeasureBgrwLaw (μ : Measure BGRWState) [IsProbabilityMeasure μ]
    (p : ℝ) : IsProbabilityMeasure (bgrwLaw μ p) := by rw [bgrwLaw_def]; infer_instance
/-- `bgrwLaw μ p` is a finite measure whenever `μ` is a finite measure. -/
instance instIsFiniteMeasureBgrwLaw (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ) :
    IsFiniteMeasure (bgrwLaw μ p) := by rw [bgrwLaw_def]; infer_instance
/-- `bgrwStateLaw s₀ p` is a probability measure for every `s₀` and `p`. -/
instance instIsProbabilityMeasureBgrwStateLaw (s₀ : BGRWState) (p : ℝ) :
    IsProbabilityMeasure (bgrwStateLaw s₀ p) := by rw [bgrwStateLaw_def]; infer_instance

theorem bgrwLaw_map_eval_zero (μ : Measure BGRWState) (p : ℝ) :
    (bgrwLaw μ p).map (fun ω ↦ ω 0) = μ :=
  TauCeti.Probability.markovChainLaw_map_eval_zero μ (bgrwKernel p)
theorem bgrwStateLaw_ae_zero (s₀ : BGRWState) (p : ℝ) : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω 0 = s₀ :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (bgrwKernel p) s₀

/-- Natural filtration `ℱ_n = ⨆ i ≤ n, comap (fun ω ↦ ω i)` on `ℕ → BGRWState`. -/
noncomputable def bgrwFiltration : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → BGRWState)) :=
  Filtration.piLE (X := fun _ : ℕ ↦ BGRWState)
theorem bgrwFiltration_eq_iSup (n : ℕ) :
    bgrwFiltration n =
      ⨆ i ≤ n, MeasurableSpace.comap (fun ω : ℕ → BGRWState ↦ ω i) inferInstance := by
  rw [bgrwFiltration, Filtration.piLE_eq_comap_prefix]
  change _ = ⨆ i ≤ n, MeasurableSpace.comap (fun ω : ℕ → BGRWState ↦ ω i) inferInstance
  have hpi : (inferInstance : MeasurableSpace (Fin (n + 1) → BGRWState)) =
      ⨆ j : Fin (n + 1), MeasurableSpace.comap (fun u ↦ u j) inferInstance := rfl
  rw [hpi, MeasurableSpace.comap_iSup]
  refine le_antisymm (iSup_le fun j ↦ ?_) (iSup₂_le fun i hi ↦ ?_)
  · rw [MeasurableSpace.comap_comp]; exact le_iSup₂_of_le j.1 (Nat.lt_succ_iff.mp j.2) le_rfl
  · exact le_iSup_of_le (⟨i, Nat.lt_succ_of_le hi⟩ : Fin (n + 1))
      (by rw [MeasurableSpace.comap_comp]; rfl)
theorem adapted_bgrwFiltration : Adapted bgrwFiltration (fun n (ω : ℕ → BGRWState) ↦ ω n) :=
  Filtration.adapted_piLE

/-- One-step Markov property: `ℙ(A ∩ {ω (n+1) ∈ C}) = ∫⁻_A K_p(ω n, C)`. -/
theorem bgrwLaw_inter_eval_succ (μ : Measure BGRWState) [SFinite μ] (p : ℝ) (n : ℕ)
    {A : Set (ℕ → BGRWState)} (hA : MeasurableSet[bgrwFiltration n] A) {C : Set BGRWState}
    (hC : MeasurableSet C) :
    bgrwLaw μ p (A ∩ (fun ω ↦ ω (n + 1)) ⁻¹' C) =
      ∫⁻ ω in A, bgrwKernel p (ω n) C ∂bgrwLaw μ p :=
  Measure.markovChainLaw_inter_preimage_eval_succ μ (bgrwKernel p) n hA hC
/-- Fixed-time Markov property for events: `ℙ(A ∩ {ω (n + ·) ∈ B}) = ∫⁻_A ℙ_{ω n, p}(B)`. -/
theorem bgrwLaw_inter_shift_eq_setLIntegral (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ)
    (n : ℕ) {A : Set (ℕ → BGRWState)} (hA : MeasurableSet[bgrwFiltration n] A)
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) :
    bgrwLaw μ p (A ∩ (fun ω k ↦ ω (n + k)) ⁻¹' B) =
      ∫⁻ ω in A, bgrwStateLaw (ω n) p B ∂bgrwLaw μ p := by
  have hsh : (fun ω : ℕ → BGRWState ↦ fun k ↦ ω (n + k)) = (shift BGRWState)^[n] := by
    funext ω k; simp [shift_iterate_apply, Nat.add_comm]
  rw [hsh]; rw [bgrwFiltration, Filtration.piLE_eq_comap_prefix] at hA
  obtain ⟨A₀, hA₀, rfl⟩ := hA
  rw [inter_comm, ← Measure.restrict_apply (hB.preimage (measurable_shift_iterate n)),
    ← Measure.map_apply (measurable_shift_iterate n) hB]
  change ((markovChainLaw μ (bgrwKernel p)).restrict _).map (shift BGRWState)^[n] B = _
  rw [Measure.markovChainLaw_restrict_map_shift_iterate μ (bgrwKernel p) n hA₀,
    Measure.markovChainLaw_eq_comp, Measure.bind_apply hB (Kernel.aemeasurable _),
    lintegral_map (Kernel.measurable_coe _ hB) (measurable_pi_apply n)]
  simp [bgrwStateLaw, bgrwLaw]
/-- Real-valued fixed-time Markov property for events. -/
theorem bgrwLaw_real_inter_shift_eq_setIntegral (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ)
    (n : ℕ) {A : Set (ℕ → BGRWState)} (hA : MeasurableSet[bgrwFiltration n] A)
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) :
    (bgrwLaw μ p).real (A ∩ (fun ω k ↦ ω (n + k)) ⁻¹' B) =
      ∫ ω in A, (bgrwStateLaw (ω n) p).real B ∂bgrwLaw μ p := by
  have hmeas : Measurable (fun ω : ℕ → BGRWState ↦ bgrwStateLaw (ω n) p B) := by
    have : (fun s ↦ bgrwStateLaw s p B) = fun s ↦ (bgrwKernel p).markovChainKernel s B :=
      funext fun s ↦ by simp [bgrwStateLaw, bgrwLaw]
    exact (this ▸ Kernel.measurable_coe _ hB).comp (measurable_pi_apply n)
  rw [Measure.real, bgrwLaw_inter_shift_eq_setLIntegral μ p n hA hB,
    ← integral_toReal hmeas.aemeasurable
      (ae_of_all _ fun (ω : ℕ → BGRWState) ↦ measure_lt_top (bgrwStateLaw (ω n) p) B)]
  rfl
/-- Fixed-time Markov property for nonnegative measurable functions. -/
theorem setLIntegral_bgrwLaw_shift (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ) (n : ℕ)
    {A : Set (ℕ → BGRWState)} (hA : MeasurableSet[bgrwFiltration n] A)
    {f : (ℕ → BGRWState) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ ω in A, f (fun k ↦ ω (n + k)) ∂bgrwLaw μ p =
      ∫⁻ ω in A, (∫⁻ η, f η ∂bgrwStateLaw (ω n) p) ∂bgrwLaw μ p := by
  have hsh : (fun ω : ℕ → BGRWState ↦ f (fun k ↦ ω (n + k))) =
      fun ω ↦ f ((shift BGRWState)^[n] ω) := by
    funext ω; congr 1; funext k; simp [shift_iterate_apply, Nat.add_comm]
  rw [hsh]; rw [bgrwFiltration, Filtration.piLE_eq_comap_prefix] at hA
  obtain ⟨A₀, hA₀, rfl⟩ := hA
  rw [← lintegral_map hf (measurable_shift_iterate n)]
  change ∫⁻ η, f η ∂(((markovChainLaw μ (bgrwKernel p)).restrict _).map (shift BGRWState)^[n]) = _
  have hm : Measurable (fun s ↦ ∫⁻ η, f η ∂(bgrwKernel p).markovChainKernel s) :=
    (show Measurable (Function.uncurry fun (_ : BGRWState) η ↦ f η) from
      hf.comp measurable_snd).lintegral_kernel_prod_right
  rw [Measure.markovChainLaw_restrict_map_shift_iterate μ (bgrwKernel p) n hA₀,
    Measure.markovChainLaw_eq_comp, Measure.lintegral_bind (Kernel.aemeasurable _) hf.aemeasurable,
    lintegral_map hm (measurable_pi_apply n)]
  simp [bgrwStateLaw, bgrwLaw]
/-- One-step disintegration of `bgrwStateLaw s p` on shifted events `B`. -/
theorem bgrwStateLaw_shift_one (s : BGRWState) (p : ℝ) {B : Set (ℕ → BGRWState)}
    (hB : MeasurableSet B) :
    bgrwStateLaw s p ((fun ω k ↦ ω (1 + k)) ⁻¹' B) =
      ∫⁻ s', bgrwStateLaw s' p B ∂bgrwKernel p s := by
  have h1 := bgrwLaw_inter_shift_eq_setLIntegral (Measure.dirac s) p 1 MeasurableSet.univ hB
  simp only [univ_inter, Measure.restrict_univ] at h1
  rw [bgrwStateLaw_def, h1]
  have hmeas : Measurable (fun s' ↦ bgrwStateLaw s' p B) := by
    have : (fun s' ↦ bgrwStateLaw s' p B) = fun s' ↦ (bgrwKernel p).markovChainKernel s' B :=
      funext fun s' ↦ by simp [bgrwStateLaw, bgrwLaw]
    exact this ▸ Kernel.measurable_coe _ hB
  have hmap1 : (bgrwLaw (Measure.dirac s) p).map (fun ω ↦ ω 1) = bgrwKernel p s := by
    change (markovChainLaw (Measure.dirac s) (bgrwKernel p)).map (fun ω ↦ ω 1) = _
    rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
  rw [← hmap1, lintegral_map hmeas (measurable_pi_apply 1)]
/-- Strong Markov property for `WithTop ℕ`-valued stopping times of `bgrwFiltration`. -/
theorem bgrwLaw_inter_stoppedValue_shift (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ)
    {τ : (ℕ → BGRWState) → WithTop ℕ} (hτ : IsStoppingTime bgrwFiltration τ)
    {A : Set (ℕ → BGRWState)} (hA : MeasurableSet[hτ.measurableSpace] A)
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) :
    bgrwLaw μ p (A ∩ {ω | τ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift BGRWState)^[n]) τ ⁻¹' B) =
      ∫⁻ ω in A ∩ {ω | τ ω ≠ ⊤},
        bgrwStateLaw (stoppedValue (fun n ω ↦ ω n) τ ω) p B ∂bgrwLaw μ p :=
  Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate μ (bgrwKernel p) hτ hA hB

/-- Strong Markov property for finite (`ℕ`-valued) stopping times `τ : (ℕ → BGRWState) → ℕ`. -/
theorem bgrwLaw_inter_shift_stopping_nat (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ)
    {τ : (ℕ → BGRWState) → ℕ} {A : Set (ℕ → BGRWState)}
    (hA : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (A ∩ {ω | τ ω = k}))
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) :
    bgrwLaw μ p (A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B}) =
      ∫⁻ ω in A, bgrwStateLaw (ω (τ ω)) p B ∂bgrwLaw μ p := by
  let Ak (k : ℕ) : Set (ℕ → BGRWState) := A ∩ {ω | τ ω = k}
  have hAk_m : ∀ k, MeasurableSet (Ak k) := fun k ↦ bgrwFiltration.le k _ (hA k)
  have hdisj : Pairwise (Function.onFun Disjoint Ak) := fun i j hij ↦
    disjoint_left.mpr fun ω h1 h2 ↦ hij (h1.2.symm.trans h2.2)
  have hunionL : A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B} =
      ⋃ k : ℕ, Ak k ∩ (fun ω j ↦ ω (k + j)) ⁻¹' B := by
    ext ω; simp only [mem_inter_iff, mem_ofPred_eq, mem_iUnion, mem_preimage, Ak]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨τ ω, ⟨ha, rfl⟩, hb⟩, fun ⟨k, ⟨ha, hk⟩, hb⟩ ↦ ⟨ha, hk ▸ hb⟩⟩
  rw [hunionL, measure_iUnion (fun i j hij ↦ (hdisj hij).mono inter_subset_left inter_subset_left)
    fun k ↦ (hAk_m k).inter (hB.preimage (Measurable.of_eval fun j ↦ measurable_pi_apply (k + j)))]
  conv_rhs => rw [show A = ⋃ k : ℕ, Ak k by ext ω; simp [Ak]]
  rw [lintegral_iUnion hAk_m hdisj]
  refine tsum_congr fun k ↦ ?_
  rw [bgrwLaw_inter_shift_eq_setLIntegral μ p k (hA k) hB]
  exact setLIntegral_congr_fun (hAk_m k) fun ω hω ↦ by
    simp only [mem_inter_iff, mem_ofPred_eq] at hω; simp [hω.2]

/-- Real-valued strong Markov property for finite (`ℕ`-valued) stopping times. -/
theorem bgrwLaw_real_inter_shift_stopping_nat (μ : Measure BGRWState) [IsFiniteMeasure μ] (p : ℝ)
    {τ : (ℕ → BGRWState) → ℕ} {A : Set (ℕ → BGRWState)}
    (hA : ∀ k : ℕ, MeasurableSet[bgrwFiltration k] (A ∩ {ω | τ ω = k}))
    {B : Set (ℕ → BGRWState)} (hB : MeasurableSet B) :
    (bgrwLaw μ p).real (A ∩ {ω | (fun k ↦ ω (τ ω + k)) ∈ B}) =
      ∫ ω in A, (bgrwStateLaw (ω (τ ω)) p).real B ∂bgrwLaw μ p := by
  let Ak (k : ℕ) : Set (ℕ → BGRWState) := A ∩ {ω | τ ω = k}
  have hAk_m : ∀ k, MeasurableSet (Ak k) := fun k ↦ bgrwFiltration.le k _ (hA k)
  have hAm : MeasurableSet A :=
    (show A = ⋃ k : ℕ, Ak k by ext ω; simp [Ak]) ▸ MeasurableSet.iUnion hAk_m
  have hmeas_s : Measurable (fun s ↦ bgrwStateLaw s p B) :=
    (show (fun s ↦ bgrwStateLaw s p B) = fun s ↦ (bgrwKernel p).markovChainKernel s B from
      funext fun s ↦ by simp [bgrwStateLaw, bgrwLaw]) ▸ Kernel.measurable_coe _ hB
  let f' : (ℕ → BGRWState) → ℝ≥0∞ :=
    fun ω ↦ @ite _ (ω ∈ A) (Classical.dec _) (bgrwStateLaw (ω (τ ω)) p B) 0
  have hf'_m : Measurable f' := fun S hS ↦ by
    rw [show f' ⁻¹' S = (Aᶜ ∩ (fun _ ↦ (0 : ℝ≥0∞)) ⁻¹' S) ∪
        ⋃ k : ℕ, Ak k ∩ (fun ω ↦ bgrwStateLaw (ω k) p B) ⁻¹' S by
      ext ω; by_cases hω : ω ∈ A
      · simp only [f', hω, ↓reduceIte, mem_preimage, mem_union, mem_inter_iff, mem_compl_iff,
          not_true_eq_false, false_and, false_or, mem_iUnion, Ak, true_and]
        exact ⟨fun h ↦ ⟨τ ω, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk.symm ▸ h⟩
      · simp [f', hω, Ak]]
    exact (hAm.compl.inter (measurable_const hS)).union
      (MeasurableSet.iUnion fun k ↦ (hAk_m k).inter ((hmeas_s.comp (measurable_pi_apply k)) hS))
  have hae : (fun ω ↦ bgrwStateLaw (ω (τ ω)) p B) =ᵐ[(bgrwLaw μ p).restrict A] f' := by
    filter_upwards [ae_restrict_mem hAm] with ω hω; simp [f', hω]
  rw [Measure.real, bgrwLaw_inter_shift_stopping_nat μ p hA hB,
    ← integral_toReal (hf'_m.aemeasurable.congr hae.symm)
      (ae_of_all _ fun ω ↦ measure_lt_top (bgrwStateLaw (ω (τ ω)) p) B)]
  rfl

end TrajectoryLaw

end Papers.arxiv_1709_10506
