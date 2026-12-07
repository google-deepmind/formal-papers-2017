module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
"Reasoning About Bounds in Weighted Transition Systems", arXiv:1703.03346 (v6),
https://arxiv.org/abs/1703.03346 (Logical Methods in Computer Science 14(4:19), 2018,
DOI: 10.23638/LMCS-14(4:19)2018). Original paper copyright (c) 2017-2018 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1703_03346.Tableau
import Mathlib.Basic.Finite.Sigma

/-!
# Algorithm 1 Finite Model Construction and Tableau Model Soundness

This module formalizes Algorithm 1 and model soundness (repaired Lemma 5.5) from
Section 5 of *Reasoning About Bounds in Weighted Transition Systems* (Hansen, Larsen, Mardare, and
Pedersen, `arXiv:1703.03346v6`). From any tableau witness subtree `W : TableauWitness T`, it
constructs the
finite weighted transition system `tableauWTS W` over `WitnessState W` and proves that every
formula at the root of `T` is satisfied at `WitnessState.rootState W`.

## Main declarations

- `WeightedModalFormula.WitnessState`, `WeightedModalFormula.WitnessState.instFinite`,
  `WeightedModalFormula.WitnessState.rootState`, `WeightedModalFormula.WitnessState.label`,
  `WeightedModalFormula.WitnessState.trans`: states, finiteness, initial state, labeling, and
  transition relation built by Algorithm 1.
- `WeightedModalFormula.tableauWTS`: the finite weighted transition system
  $\mathcal{M}(\mathcal{T})$ generated from a witness subtree `W`.
- `WeightedModalFormula.root_intervals_consistent`: root interval consistency and compatibility
  along any witness subtree.
- `WeightedModalFormula.satisfies_tableauWTS`, `WeightedModalFormula.satisfies_tableauWTS_root`:
  Algorithm 1 model soundness (repaired Lemma 5.5).

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v6`) (Section 5):
  - Algorithm 1: `WitnessState`, `WitnessState.rootState`, `WitnessState.label`,
    `WitnessState.trans`, `tableauWTS`.
  - Lemma 5.5 (repaired): `satisfies_tableauWTS`, `satisfies_tableauWTS_root`.

## Formalization notes

None (all Section 5 statement discrepancies are documented and witnessed in `TableauExamples.lean`).
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedModalFormula

section TableauAndModel

/-- States of the finite WTS extracted from a witness subtree `W`: `rootState` is the
distinguished root state $s_{\mathcal{T}}$, and each modal child $i$ creates a state wrapping the
states of its sub-witness `ws i`. -/
inductive WitnessState {AP : Type*} : {T : Tableau AP} → TableauWitness T → Type _ where
  /-- State created at a consistent leaf node. -/
  | leafRoot {m : TableauNode AP} {h : m.IsConsistent} :
      WitnessState (.leaf h)
  /-- State wrapper for a unary `(∧)` step. -/
  | andState {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {c : Tableau AP}
      {w : TableauWitness c} (s : WitnessState w) :
      WitnessState (.andRule (m := m) (φ := φ) (ψ := ψ) w)
  /-- State wrapper for the left branch of `(¬∧)`. -/
  | negAndLeftState {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {l r : Tableau AP}
      {w : TableauWitness l} (s : WitnessState w) :
      WitnessState (.negAndLeft (m := m) (φ := φ) (ψ := ψ) (right := r) w)
  /-- State wrapper for the right branch of `(¬∧)`. -/
  | negAndRightState {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {l r : Tableau AP}
      {w : TableauWitness r} (s : WitnessState w) :
      WitnessState (.negAndRight (m := m) (φ := φ) (ψ := ψ) (left := l) w)
  /-- State wrapper when both branches of `(¬∧)` are present (model extraction follows the
  leftmost branch). -/
  | negAndBothState {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {l r : Tableau AP}
      {wl : TableauWitness l} {wr : TableauWitness r} (s : WitnessState wl) :
      WitnessState (.negAndBoth (m := m) (φ := φ) (ψ := ψ) wl wr)
  /-- State wrapper for a unary `(¬¬)` step. -/
  | negNegState {m : TableauNode AP} {φ : WeightedModalFormula AP} {c : Tableau AP}
      {w : TableauWitness c} (s : WitnessState w) :
      WitnessState (.negNegRule (m := m) (φ := φ) w)
  /-- State wrapper for the chosen modal cover branch at `modChoice`. -/
  | modChoiceState {m : TableauNode AP} {bs : List (Tableau AP)} {b : Tableau AP}
      {hb : b ∈ bs} {w : TableauWitness b} (s : WitnessState w) :
      WitnessState (.modChoice (m := m) hb w)
  /-- State created at a modal node `m` itself. -/
  | modRoot {m : TableauNode AP} {cover : List (ModalChild AP)}
      {children : List (Tableau AP)} {hcons : m.IsConsistent}
      {ws : (i : Fin children.length) → TableauWitness children[i]} :
      WitnessState (.modRule (cover := cover) hcons ws)
  /-- State belonging to the `i`-th modal successor subtree of a modal node. -/
  | modChild {m : TableauNode AP} {cover : List (ModalChild AP)}
      {children : List (Tableau AP)} {hcons : m.IsConsistent}
      {ws : (i : Fin children.length) → TableauWitness children[i]}
      (i : Fin children.length) (s : WitnessState (ws i)) :
      WitnessState (.modRule (cover := cover) hcons ws)

namespace WitnessState

variable {AP : Type*}

/-- Every `WitnessState W` is finite because `W` is a finite witness subtree. -/
instance instFinite {T : Tableau AP} (W : TableauWitness T) :
    Finite (WitnessState W) := by
  induction W with
  | leaf =>
    exact Finite.of_surjective (fun _ : PUnit ↦ .leafRoot) fun s ↦ by
      cases s; exact ⟨PUnit.unit, rfl⟩
  | andRule _ ih =>
    exact @Finite.of_surjective _ _ ih WitnessState.andState fun s ↦ by
      cases s with | andState s₀ => exact ⟨s₀, rfl⟩
  | negAndLeft _ ih =>
    exact @Finite.of_surjective _ _ ih WitnessState.negAndLeftState fun s ↦ by
      cases s with | negAndLeftState s₀ => exact ⟨s₀, rfl⟩
  | negAndRight _ ih =>
    exact @Finite.of_surjective _ _ ih WitnessState.negAndRightState fun s ↦ by
      cases s with | negAndRightState s₀ => exact ⟨s₀, rfl⟩
  | negAndBoth _ _ ihl _ =>
    exact @Finite.of_surjective _ _ ihl WitnessState.negAndBothState fun s ↦ by
      cases s with | negAndBothState s₀ => exact ⟨s₀, rfl⟩
  | negNegRule _ ih =>
    exact @Finite.of_surjective _ _ ih WitnessState.negNegState fun s ↦ by
      cases s with | negNegState s₀ => exact ⟨s₀, rfl⟩
  | modChoice _ _ ih =>
    exact @Finite.of_surjective _ _ ih WitnessState.modChoiceState fun s ↦ by
      cases s with | modChoiceState s₀ => exact ⟨s₀, rfl⟩
  | @modRule m cover children hcons ws ih =>
    let _ := ih
    let f : Option (Σ i : Fin children.length, WitnessState (ws i)) →
        WitnessState (.modRule (cover := cover) hcons ws)
      | none => .modRoot
      | some ⟨i, s⟩ => .modChild i s
    refine Finite.of_surjective f fun s ↦ ?_
    cases s with
    | modRoot => exact ⟨none, rfl⟩
    | modChild i s₀ => exact ⟨some ⟨i, s₀⟩, rfl⟩

/-- Distinguished initial state $s_{\mathcal{T}}$ of the extracted witness WTS. -/
@[expose] def rootState : {T : Tableau AP} → (W : TableauWitness T) → WitnessState W
  | _, .leaf _ => .leafRoot
  | _, .andRule w => .andState (rootState w)
  | _, .negAndLeft w => .negAndLeftState (rootState w)
  | _, .negAndRight w => .negAndRightState (rootState w)
  | _, .negAndBoth wl _ => .negAndBothState (rootState wl)
  | _, .negNegRule w => .negNegState (rootState w)
  | _, .modChoice _ w => .modChoiceState (rootState w)
  | _, .modRule _ _ => .modRoot

/-- Atomic labeling function $\ell$ of the extracted witness WTS. -/
@[expose] def label : {T : Tableau AP} → {W : TableauWitness T} → WitnessState W → Set AP
  | _, .leaf (m := m) _, .leafRoot => {p : AP | .atom p ∈ m.formulas}
  | _, .andRule _, .andState s => label s
  | _, .negAndLeft _, .negAndLeftState s => label s
  | _, .negAndRight _, .negAndRightState s => label s
  | _, .negAndBoth _ _, .negAndBothState s => label s
  | _, .negNegRule _, .negNegState s => label s
  | _, .modChoice _ _, .modChoiceState s => label s
  | _, .modRule (m := m) _ _, .modRoot => {p : AP | .atom p ∈ m.formulas}
  | _, .modRule _ _, .modChild _ s => label s

/-- Weighted transition relation $\rightarrow$ of the extracted witness WTS. -/
@[expose] noncomputable def trans :
    {T : Tableau AP} → {W : TableauWitness T} →
    WitnessState W → NNReal → WitnessState W → Prop
  | _, .leaf _, .leafRoot, _, .leafRoot => False
  | _, .andRule _, .andState s, r, .andState t => trans s r t
  | _, .negAndLeft _, .negAndLeftState s, r, .negAndLeftState t => trans s r t
  | _, .negAndRight _, .negAndRightState s, r, .negAndRightState t => trans s r t
  | _, .negAndBoth _ _, .negAndBothState s, r, .negAndBothState t => trans s r t
  | _, .negNegRule _, .negNegState s, r, .negNegState t => trans s r t
  | _, .modChoice _ _, .modChoiceState s, r, .modChoiceState t => trans s r t
  | _, .modRule _ _, .modRoot, _, .modRoot => False
  | _, .modRule (children := children) _ ws, .modRoot, r, .modChild i t =>
    t = rootState (ws i) ∧
    (r = (children[i]).root.intervalL.lowerVal ∨
      r = BoundInterval.algUpperWeight (children[i]).root.intervalL
        (children[i]).root.intervalM)
  | _, .modRule _ _, .modChild _ _, _, .modRoot => False
  | _, .modRule _ _, .modChild i s, r, .modChild j t =>
    ∃ h : i = j, trans (h ▸ s) r t

end WitnessState

/-- Finite weighted transition system $\mathcal{M}(\mathcal{T})$ extracted from a witness subtree
`W` of `T`. -/
@[expose] noncomputable def tableauWTS {AP : Type*} {T : Tableau AP} (W : TableauWitness T) :
    WeightedTransitionSystem AP (WitnessState W) where
  nonempty := ⟨WitnessState.rootState W⟩
  trans := WitnessState.trans
  label := WitnessState.label

section EmbeddingLemmas

variable {AP : Type*}

private lemma satisfies_lift_embedding {S₁ S₂ : Type*}
    {M₁ : WeightedTransitionSystem AP S₁} {M₂ : WeightedTransitionSystem AP S₂}
    (f : S₁ → S₂)
    (hlabel : ∀ s, M₂.label (f s) = M₁.label s)
    (htrans_iff : ∀ s r t₂, M₂.trans (f s) r t₂ ↔ ∃ t₁, f t₁ = t₂ ∧ M₁.trans s r t₁)
    (s : S₁) (φ : WeightedModalFormula AP) :
    Satisfies M₂ (f s) φ ↔ Satisfies M₁ s φ := by
  induction φ generalizing s with
  | atom p =>
    simp only [satisfies_atom, hlabel]
  | neg ψ ih =>
    simp only [satisfies_neg, ih]
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [satisfies_and, ih₁, ih₂]
  | L r ψ ih =>
    have htheta : M₂.theta (f s) (truthSet M₂ ψ) = M₁.theta s (truthSet M₁ ψ) := by
      ext w
      simp only [WeightedTransitionSystem.mem_theta_iff, mem_truthSet_iff]
      constructor
      · rintro ⟨t₂, ht₂, htr⟩
        obtain ⟨t₁, rfl, htr₁⟩ := (htrans_iff s w t₂).mp htr
        exact ⟨t₁, (ih t₁).mp ht₂, htr₁⟩
      · rintro ⟨t₁, ht₁, htr₁⟩
        exact ⟨f t₁, (ih t₁).mpr ht₁, (htrans_iff s w (f t₁)).mpr ⟨t₁, rfl, htr₁⟩⟩
    rw [satisfies_L_iff, satisfies_L_iff, htheta]
  | M r ψ ih =>
    have htheta : M₂.theta (f s) (truthSet M₂ ψ) = M₁.theta s (truthSet M₁ ψ) := by
      ext w
      simp only [WeightedTransitionSystem.mem_theta_iff, mem_truthSet_iff]
      constructor
      · rintro ⟨t₂, ht₂, htr⟩
        obtain ⟨t₁, rfl, htr₁⟩ := (htrans_iff s w t₂).mp htr
        exact ⟨t₁, (ih t₁).mp ht₂, htr₁⟩
      · rintro ⟨t₁, ht₁, htr₁⟩
        exact ⟨f t₁, (ih t₁).mpr ht₁, (htrans_iff s w (f t₁)).mpr ⟨t₁, rfl, htr₁⟩⟩
    rw [satisfies_M_iff, satisfies_M_iff, htheta]

/-- Every witness subtree of a valid tableau ensures root interval consistency and compatibility. -/
theorem root_intervals_consistent [DecidableEq AP] {b : Bool} {T : Tableau AP}
    (hval : Tableau.IsValidTableauAux b T) (W : TableauWitness T) :
    T.root.intervalL.IsConsistent ∧
      T.root.intervalM.IsConsistent ∧
      TableauNode.BoundsCompatible T.root.intervalL T.root.intervalM := by
  induction W generalizing b with
  | @leaf m hcons =>
    have hc := (TableauNode.isConsistent_iff m).mp hcons
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩
  | andRule w ih =>
    cases hval with
    | andRule _ hroot hvc =>
      have hc := ih hvc
      rw [hroot] at hc
      exact hc
  | negAndLeft w ih =>
    cases hval with
    | negAndRule _ hroot _ hvl _ =>
      have hc := ih hvl
      rw [hroot] at hc
      exact hc
  | negAndRight w ih =>
    cases hval with
    | negAndRule _ _ hroot _ hvr =>
      have hc := ih hvr
      rw [hroot] at hc
      exact hc
  | negAndBoth wl _ ihl _ =>
    cases hval with
    | negAndRule _ hroot _ hvl _ =>
      have hc := ihl hvl
      rw [hroot] at hc
      exact hc
  | negNegRule w ih =>
    cases hval with
    | negNegRule _ hroot hvc =>
      have hc := ih hvc
      rw [hroot] at hc
      exact hc
  | modChoice hb w ih =>
    cases hval with
    | modChoice _ _ _ hroots hvalid =>
      have hc := ih (hvalid _ hb)
      rw [hroots _ hb] at hc
      exact hc
  | @modRule m cover children hcons ws _ =>
    have hc := (TableauNode.isConsistent_iff m).mp hcons
    exact ⟨hc.2.1, hc.2.2.1, hc.2.2.2⟩

private lemma satisfies_tableauWTS_modRule_pos [DecidableEq AP]
    {m : TableauNode AP} {cover : List (ModalChild AP)} {children : List (Tableau AP)}
    (hcons : m.IsConsistent) (ws : (i : Fin children.length) → TableauWitness children[i])
    (hcover : IsValidModalCover m.formulas cover) (hlen_eq : cover.length = children.length)
    (hroots_c : ∀ i : Fin children.length,
      children[i].root = modalChildNode m.formulas (cover[i.1]'(by rw [hlen_eq]; exact i.2)))
    (hchild_iff : ∀ (i : Fin children.length) {θ : WeightedModalFormula AP},
      θ ∈ allModalTargets m.formulas →
      (Satisfies (tableauWTS (TableauWitness.modRule (cover := cover) hcons ws))
        (.modChild i (WitnessState.rootState (ws i))) θ ↔
        θ ∈ (cover[i.1]'(by rw [hlen_eq]; exact i.2)).targets))
    (hchild_int_cons : ∀ i : Fin children.length,
      let ci := cover[i.1]'(by rw [hlen_eq]; exact i.2)
      (buildIntervalL (subsetLPos m.formulas ci.targets) (modalChildLNeg ci)).IsConsistent ∧
      (buildIntervalM (subsetMPos m.formulas ci.targets) (modalChildMNeg ci)).IsConsistent ∧
      TableauNode.BoundsCompatible
        (buildIntervalL (subsetLPos m.formulas ci.targets) (modalChildLNeg ci))
        (buildIntervalM (subsetMPos m.formulas ci.targets) (modalChildMNeg ci)))
    {χ : WeightedModalFormula AP} (hχ : χ ∈ m.formulas) (hpos : IsPosModal χ) :
    Satisfies (tableauWTS (TableauWitness.modRule (cover := cover) hcons ws)) .modRoot χ := by
  let W0 := TableauWitness.modRule (cover := cover) hcons ws
  cases χ with
  | L r φ =>
    have hφ_pos : φ ∈ posModalTargets m.formulas := mem_posModalTargets_iff.mpr ⟨r, Or.inl hχ⟩
    have hφ_all : φ ∈ allModalTargets m.formulas := mem_allModalTargets_iff.mpr (Or.inl hφ_pos)
    obtain ⟨c, hc_cov, hφ_c⟩ := hcover.2.2.1 φ hφ_pos
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc_cov
    let i₀ : Fin children.length := ⟨idx, by rw [← hlen_eq]; exact hidx_lt⟩
    rw [satisfies_L_iff]
    have hsat_i₀ := (hchild_iff i₀ hφ_all).mpr hφ_c
    have htr_i₀ : (tableauWTS W0).trans .modRoot (children[i₀]).root.intervalL.lowerVal
        (.modChild i₀ (WitnessState.rootState (ws i₀))) := ⟨rfl, Or.inl rfl⟩
    refine ⟨⟨_, _, hsat_i₀, htr_i₀⟩, fun w ⟨t, ht_sat, htr⟩ ↦ ?_⟩
    cases t with
    | modRoot => exact False.elim htr
    | modChild j tj =>
      obtain ⟨rfl, hr_or⟩ := htr
      have hφ_Aj := (hchild_iff j hφ_all).mp ht_sat
      have hr_Lpos :
          r ∈ subsetLPos m.formulas (cover[j.1]'(by rw [hlen_eq]; exact j.2)).targets :=
        mem_subsetLPos_iff.mpr ⟨φ, hφ_Aj, hχ⟩
      have hr_le_low : (r : NNReal) ≤ (children[j]).root.intervalL.lowerVal := by
        rw [hroots_c j]; exact le_lowerVal_buildIntervalL hr_Lpos
      rcases hr_or with rfl | rfl
      · exact hr_le_low
      · exact hr_le_low.trans (BoundInterval.lowerVal_le_algUpperWeight _ _)
  | M r φ =>
    have hφ_pos : φ ∈ posModalTargets m.formulas := mem_posModalTargets_iff.mpr ⟨r, Or.inr hχ⟩
    have hφ_all : φ ∈ allModalTargets m.formulas := mem_allModalTargets_iff.mpr (Or.inl hφ_pos)
    obtain ⟨c, hc_cov, hφ_c⟩ := hcover.2.2.1 φ hφ_pos
    obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc_cov
    let i₀ : Fin children.length := ⟨idx, by rw [← hlen_eq]; exact hidx_lt⟩
    rw [satisfies_M_iff]
    have hsat_i₀ := (hchild_iff i₀ hφ_all).mpr hφ_c
    have htr_i₀ : (tableauWTS W0).trans .modRoot (children[i₀]).root.intervalL.lowerVal
        (.modChild i₀ (WitnessState.rootState (ws i₀))) := ⟨rfl, Or.inl rfl⟩
    refine ⟨⟨_, _, hsat_i₀, htr_i₀⟩, fun w ⟨t, ht_sat, htr⟩ ↦ ?_⟩
    cases t with
    | modRoot => exact False.elim htr
    | modChild j tj =>
      obtain ⟨rfl, hr_or⟩ := htr
      have hφ_Aj := (hchild_iff j hφ_all).mp ht_sat
      have hr_Mpos :
          r ∈ subsetMPos m.formulas (cover[j.1]'(by rw [hlen_eq]; exact j.2)).targets :=
        mem_subsetMPos_iff.mpr ⟨φ, hφ_Aj, hχ⟩
      obtain ⟨_, hIM_j, hcomp_j⟩ := hchild_int_cons j
      have hy_le_r : BoundInterval.algUpperWeight
          (children[j]).root.intervalL (children[j]).root.intervalM ≤ (r : NNReal) := by
        rw [hroots_c j]
        exact algUpperWeight_buildIntervalM_le_of_compatible hr_Mpos hIM_j hcomp_j
      rcases hr_or with rfl | rfl
      · exact (BoundInterval.lowerVal_le_algUpperWeight _ _).trans hy_le_r
      · exact hy_le_r
  | _ => simp at hpos

private lemma satisfies_tableauWTS_modRule_neg [DecidableEq AP]
    {m : TableauNode AP} {cover : List (ModalChild AP)} {children : List (Tableau AP)}
    (hcons : m.IsConsistent) (ws : (i : Fin children.length) → TableauWitness children[i])
    (hcover : IsValidModalCover m.formulas cover) (hlen_eq : cover.length = children.length)
    (hroots_c : ∀ i : Fin children.length,
      children[i].root = modalChildNode m.formulas (cover[i.1]'(by rw [hlen_eq]; exact i.2)))
    (hchild_iff : ∀ (i : Fin children.length) {θ : WeightedModalFormula AP},
      θ ∈ allModalTargets m.formulas →
      (Satisfies (tableauWTS (TableauWitness.modRule (cover := cover) hcons ws))
        (.modChild i (WitnessState.rootState (ws i))) θ ↔
        θ ∈ (cover[i.1]'(by rw [hlen_eq]; exact i.2)).targets))
    (hchild_int_cons : ∀ i : Fin children.length,
      let ci := cover[i.1]'(by rw [hlen_eq]; exact i.2)
      (buildIntervalL (subsetLPos m.formulas ci.targets) (modalChildLNeg ci)).IsConsistent ∧
      (buildIntervalM (subsetMPos m.formulas ci.targets) (modalChildMNeg ci)).IsConsistent ∧
      TableauNode.BoundsCompatible
        (buildIntervalL (subsetLPos m.formulas ci.targets) (modalChildLNeg ci))
        (buildIntervalM (subsetMPos m.formulas ci.targets) (modalChildMNeg ci)))
    {χ : WeightedModalFormula AP} (hχ : χ ∈ m.formulas) (hneg : IsNegModal χ) :
    Satisfies (tableauWTS (TableauWitness.modRule (cover := cover) hcons ws)) .modRoot χ := by
  let W0 := TableauWitness.modRule (cover := cover) hcons ws
  cases χ with
  | neg ψ =>
    cases ψ with
    | L r φ' =>
      have hφ'_neg : φ' ∈ negModalTargets m.formulas := mem_negModalTargets_iff.mpr ⟨r, Or.inl hχ⟩
      have hφ'_all : φ' ∈ allModalTargets m.formulas := mem_allModalTargets_iff.mpr (Or.inr hφ'_neg)
      rw [satisfies_neg, satisfies_L_iff]
      rintro ⟨⟨w₀, t, ht_sat, htr₀⟩, hbound⟩
      cases t with
      | modRoot => exact False.elim htr₀
      | modChild j₀ tj₀ =>
        obtain ⟨rfl, -⟩ := htr₀
        have hφ'_Aj₀ := (hchild_iff j₀ hφ'_all).mp ht_sat
        have htrig : ∃ c ∈ cover, φ' ∈ c.targets :=
          ⟨cover[j₀.1]'(by rw [hlen_eq]; exact j₀.2),
            List.getElem_mem (by rw [hlen_eq]; exact j₀.2), hφ'_Aj₀⟩
        obtain ⟨c, hc_cov, hwc⟩ := hcover.2.2.2.1 r φ' hχ htrig
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc_cov
        let j : Fin children.length := ⟨idx, by rw [← hlen_eq]; exact hidx_lt⟩
        have hφ'_Aj : φ' ∈ (cover[j.1]'(by rw [hlen_eq]; exact j.2)).targets :=
          (hcover.2.1 _ hc_cov).2.1 (r, φ') hwc |>.2
        have hj_sat := (hchild_iff j hφ'_all).mpr hφ'_Aj
        have hr_Lneg : r ∈ modalChildLNeg (cover[j.1]'(by rw [hlen_eq]; exact j.2)) :=
          mem_modalChildLNeg_iff.mpr ⟨φ', hwc⟩
        have hlow_mem : (children[j]).root.intervalL.lowerVal ∈
            (tableauWTS W0).theta .modRoot (truthSet (tableauWTS W0) φ') :=
          ⟨.modChild j (WitnessState.rootState (ws j)), hj_sat, ⟨rfl, Or.inl rfl⟩⟩
        have hr_le_low := hbound _ hlow_mem
        have hlow_lt_r : (children[j]).root.intervalL.lowerVal < (r : NNReal) := by
          rw [hroots_c j]
          exact lowerVal_buildIntervalL_lt_of_consistent hr_Lneg (hchild_int_cons j).1
        exact not_lt_of_ge hr_le_low hlow_lt_r
    | M r φ' =>
      have hφ'_neg : φ' ∈ negModalTargets m.formulas := mem_negModalTargets_iff.mpr ⟨r, Or.inr hχ⟩
      have hφ'_all : φ' ∈ allModalTargets m.formulas := mem_allModalTargets_iff.mpr (Or.inr hφ'_neg)
      rw [satisfies_neg, satisfies_M_iff]
      rintro ⟨⟨w₀, t, ht_sat, htr₀⟩, hbound⟩
      cases t with
      | modRoot => exact False.elim htr₀
      | modChild j₀ tj₀ =>
        obtain ⟨rfl, -⟩ := htr₀
        have hφ'_Aj₀ := (hchild_iff j₀ hφ'_all).mp ht_sat
        have htrig : ∃ c ∈ cover, φ' ∈ c.targets :=
          ⟨cover[j₀.1]'(by rw [hlen_eq]; exact j₀.2),
            List.getElem_mem (by rw [hlen_eq]; exact j₀.2), hφ'_Aj₀⟩
        obtain ⟨c, hc_cov, hwc⟩ := hcover.2.2.2.2 r φ' hχ htrig
        obtain ⟨idx, hidx_lt, rfl⟩ := List.getElem_of_mem hc_cov
        let j : Fin children.length := ⟨idx, by rw [← hlen_eq]; exact hidx_lt⟩
        have hφ'_Aj : φ' ∈ (cover[j.1]'(by rw [hlen_eq]; exact j.2)).targets :=
          (hcover.2.1 _ hc_cov).2.2 (r, φ') hwc |>.2
        have hj_sat := (hchild_iff j hφ'_all).mpr hφ'_Aj
        have hr_Mneg : r ∈ modalChildMNeg (cover[j.1]'(by rw [hlen_eq]; exact j.2)) :=
          mem_modalChildMNeg_iff.mpr ⟨φ', hwc⟩
        let yj := BoundInterval.algUpperWeight (children[j]).root.intervalL
          (children[j]).root.intervalM
        have hy_mem : yj ∈ (tableauWTS W0).theta .modRoot (truthSet (tableauWTS W0) φ') :=
          ⟨.modChild j (WitnessState.rootState (ws j)), hj_sat, ⟨rfl, Or.inr rfl⟩⟩
        have hy_le_r := hbound _ hy_mem
        have hr_lt_y : (r : NNReal) < yj := by
          dsimp only [yj]; rw [hroots_c j]
          exact lt_algUpperWeight_buildIntervalM_of_consistent hr_Mneg (hchild_int_cons j).2.1
        exact not_lt_of_ge hy_le_r hr_lt_y
    | _ => simp at hneg
  | _ => simp at hneg

private lemma satisfies_tableauWTS_modRule [DecidableEq AP]
    {m : TableauNode AP} {cover : List (ModalChild AP)} {children : List (Tableau AP)}
    (hcons : m.IsConsistent) (ws : (i : Fin children.length) → TableauWitness children[i])
    (hsat_bool : IsBooleanSaturated m.formulas)
    (hcover : IsValidModalCover m.formulas cover) (hlen_eq : cover.length = children.length)
    (hroots_c : ∀ i : Fin children.length,
      children[i].root = modalChildNode m.formulas (cover[i.1]'(by rw [hlen_eq]; exact i.2)))
    (hvalid_c : ∀ i : Fin children.length, Tableau.IsValidTableauAux true children[i])
    (ih : ∀ (i : Fin children.length), Tableau.IsValidTableauAux true children[i] →
      ∀ φ ∈ children[i].root.formulas,
        Satisfies (tableauWTS (ws i)) (WitnessState.rootState (ws i)) φ) :
    ∀ χ ∈ m.formulas,
      Satisfies (tableauWTS (TableauWitness.modRule (cover := cover) hcons ws)) .modRoot χ := by
  let W0 := TableauWitness.modRule (cover := cover) hcons ws
  have hlift_child : ∀ (i : Fin children.length) (χ : WeightedModalFormula AP),
      Satisfies (tableauWTS W0) (.modChild i (WitnessState.rootState (ws i))) χ ↔
        Satisfies (tableauWTS (ws i)) (WitnessState.rootState (ws i)) χ := by
    intro i χ
    refine satisfies_lift_embedding (WitnessState.modChild i) (fun _ ↦ rfl)
      (fun s r t₂ ↦ ?_) (WitnessState.rootState (ws i)) χ
    cases t₂ with
    | modRoot => exact ⟨fun h ↦ False.elim h, fun ⟨_, heq, _⟩ ↦ by cases heq⟩
    | modChild j t₁ =>
      constructor
      · intro h; rcases h with ⟨rfl, htr⟩; exact ⟨t₁, rfl, htr⟩
      · rintro ⟨_, heq, htr⟩; cases heq; exact ⟨rfl, htr⟩
  have hchild_iff : ∀ (i : Fin children.length) {θ : WeightedModalFormula AP},
      θ ∈ allModalTargets m.formulas →
      (Satisfies (tableauWTS W0) (.modChild i (WitnessState.rootState (ws i))) θ ↔
        θ ∈ (cover[i.1]'(by rw [hlen_eq]; exact i.2)).targets) := by
    intro i θ hθ_all
    rw [hlift_child i θ]
    have ih_i := ih i (hvalid_c i)
    rw [hroots_c i] at ih_i
    let ci := cover[i.1]'(by rw [hlen_eq]; exact i.2)
    by_cases hθA : θ ∈ ci.targets
    · exact ⟨fun _ ↦ hθA, fun _ ↦ ih_i θ (by simp [ci, hθA])⟩
    · have hmem_neg : .neg θ ∈ (modalChildNode m.formulas ci).formulas := by
        simp only [modalChildNode_formulas, mem_mintermFormulas_iff]
        exact Or.inr ⟨θ, hθ_all, hθA, rfl⟩
      have hnsat := ih_i (.neg θ) hmem_neg
      rw [satisfies_neg] at hnsat
      exact ⟨fun hs ↦ (hnsat hs).elim, fun h ↦ (hθA h).elim⟩
  have hchild_int_cons : ∀ i : Fin children.length,
      let ci := cover[i.1]'(by rw [hlen_eq]; exact i.2)
      (buildIntervalL (subsetLPos m.formulas ci.targets) (modalChildLNeg ci)).IsConsistent ∧
      (buildIntervalM (subsetMPos m.formulas ci.targets) (modalChildMNeg ci)).IsConsistent ∧
      TableauNode.BoundsCompatible
        (buildIntervalL (subsetLPos m.formulas ci.targets) (modalChildLNeg ci))
        (buildIntervalM (subsetMPos m.formulas ci.targets) (modalChildMNeg ci)) := by
    intro i
    have hc := root_intervals_consistent (hvalid_c i) (ws i)
    rw [hroots_c i] at hc
    exact hc
  intro χ hχ
  rcases hsat_bool χ hχ with hlit | hpos | hneg
  · cases χ with
    | atom p => exact hχ
    | neg ψ =>
      cases ψ with
      | atom p =>
        rw [satisfies_neg, satisfies_atom]
        exact fun hp ↦ ((TableauNode.isConsistent_iff m).mp hcons).1 p ⟨hp, hχ⟩
      | _ => simp at hlit
    | _ => simp at hlit
  · exact satisfies_tableauWTS_modRule_pos hcons ws hcover hlen_eq hroots_c hchild_iff
      hchild_int_cons hχ hpos
  · exact satisfies_tableauWTS_modRule_neg hcons ws hcover hlen_eq hroots_c hchild_iff
      hchild_int_cons hχ hneg

/-- Inductive truth invariant for `tableauWTS`: for any valid tableau `T` with witness subtree
`W`, `tableauWTS W` at `rootState W` satisfies every formula in `T.root.formulas`. -/
theorem satisfies_tableauWTS [DecidableEq AP] {b : Bool} {T : Tableau AP}
    (hval : Tableau.IsValidTableauAux b T) (W : TableauWitness T) :
    ∀ φ ∈ T.root.formulas, Satisfies (tableauWTS W) (WitnessState.rootState W) φ := by
  induction W generalizing b with
  | @leaf m hcons =>
    cases hval with
    | leaf hlit_all =>
      intro φ hφ
      have hlit := hlit_all φ hφ
      cases φ with
      | atom p => exact hφ
      | neg ψ =>
        cases ψ with
        | atom p =>
          rw [satisfies_neg, satisfies_atom]
          exact fun hp ↦ ((TableauNode.isConsistent_iff m).mp hcons).1 p ⟨hp, hφ⟩
        | _ => simp at hlit
      | _ => simp at hlit
  | @andRule m φ₁ φ₂ child w ih =>
    cases hval with
    | andRule hmem hroot hvc =>
      have ih' := ih hvc; rw [hroot] at ih'
      have hlift : ∀ χ, Satisfies (tableauWTS (.andRule (m := m) (φ := φ₁) (ψ := φ₂) w))
          (WitnessState.rootState (.andRule (m := m) (φ := φ₁) (ψ := φ₂) w)) χ ↔
          Satisfies (tableauWTS w) (WitnessState.rootState w) χ :=
        satisfies_lift_embedding WitnessState.andState (fun _ ↦ rfl)
          (fun _ _ t₂ ↦ by
            cases t₂ with
            | andState t₁ => exact ⟨fun h ↦ ⟨t₁, rfl, h⟩, fun ⟨_, ht, h⟩ ↦ by cases ht; exact h⟩)
          (WitnessState.rootState w)
      intro χ hχ; rw [hlift]
      by_cases heq : χ = .and φ₁ φ₂
      · subst heq; rw [satisfies_and]
        exact ⟨ih' φ₁ (Finset.mem_insert_self _ _),
          ih' φ₂ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))⟩
      · exact ih' χ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨heq, hχ⟩)))
  | @negAndLeft m φ₁ φ₂ left right w ih =>
    cases hval with
    | negAndRule hmem hroot _ hvl _ =>
      have ih' := ih hvl; rw [hroot] at ih'
      have hlift : ∀ χ, Satisfies
          (tableauWTS (.negAndLeft (m := m) (φ := φ₁) (ψ := φ₂) (right := right) w))
          (WitnessState.rootState
            (.negAndLeft (m := m) (φ := φ₁) (ψ := φ₂) (right := right) w)) χ ↔
          Satisfies (tableauWTS w) (WitnessState.rootState w) χ :=
        satisfies_lift_embedding WitnessState.negAndLeftState (fun _ ↦ rfl)
          (fun _ _ t₂ ↦ by
            cases t₂ with
            | negAndLeftState t₁ =>
              exact ⟨fun h ↦ ⟨t₁, rfl, h⟩, fun ⟨_, ht, h⟩ ↦ by cases ht; exact h⟩)
          (WitnessState.rootState w)
      intro χ hχ; rw [hlift]
      by_cases heq : χ = .neg (.and φ₁ φ₂)
      · subst heq; rw [satisfies_neg, satisfies_and]
        have hn1 := ih' (.neg φ₁) (Finset.mem_insert_self _ _)
        rw [satisfies_neg] at hn1; exact fun h ↦ hn1 h.1
      · exact ih' χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
  | @negAndRight m φ₁ φ₂ left right w ih =>
    cases hval with
    | negAndRule hmem _ hroot _ hvr =>
      have ih' := ih hvr; rw [hroot] at ih'
      have hlift : ∀ χ, Satisfies
          (tableauWTS (.negAndRight (m := m) (φ := φ₁) (ψ := φ₂) (left := left) w))
          (WitnessState.rootState
            (.negAndRight (m := m) (φ := φ₁) (ψ := φ₂) (left := left) w)) χ ↔
          Satisfies (tableauWTS w) (WitnessState.rootState w) χ :=
        satisfies_lift_embedding WitnessState.negAndRightState (fun _ ↦ rfl)
          (fun _ _ t₂ ↦ by
            cases t₂ with
            | negAndRightState t₁ =>
              exact ⟨fun h ↦ ⟨t₁, rfl, h⟩, fun ⟨_, ht, h⟩ ↦ by cases ht; exact h⟩)
          (WitnessState.rootState w)
      intro χ hχ; rw [hlift]
      by_cases heq : χ = .neg (.and φ₁ φ₂)
      · subst heq; rw [satisfies_neg, satisfies_and]
        have hn2 := ih' (.neg φ₂) (Finset.mem_insert_self _ _)
        rw [satisfies_neg] at hn2; exact fun h ↦ hn2 h.2
      · exact ih' χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
  | @negAndBoth m φ₁ φ₂ left right wl wr ihl _ =>
    cases hval with
    | negAndRule hmem hroot _ hvl _ =>
      have ih' := ihl hvl; rw [hroot] at ih'
      have hlift : ∀ χ, Satisfies
          (tableauWTS (.negAndBoth (m := m) (φ := φ₁) (ψ := φ₂) wl wr))
          (WitnessState.rootState (.negAndBoth (m := m) (φ := φ₁) (ψ := φ₂) wl wr)) χ ↔
          Satisfies (tableauWTS wl) (WitnessState.rootState wl) χ :=
        satisfies_lift_embedding WitnessState.negAndBothState (fun _ ↦ rfl)
          (fun _ _ t₂ ↦ by
            cases t₂ with
            | negAndBothState t₁ =>
              exact ⟨fun h ↦ ⟨t₁, rfl, h⟩, fun ⟨_, ht, h⟩ ↦ by cases ht; exact h⟩)
          (WitnessState.rootState wl)
      intro χ hχ; rw [hlift]
      by_cases heq : χ = .neg (.and φ₁ φ₂)
      · subst heq; rw [satisfies_neg, satisfies_and]
        have hn1 := ih' (.neg φ₁) (Finset.mem_insert_self _ _)
        rw [satisfies_neg] at hn1; exact fun h ↦ hn1 h.1
      · exact ih' χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
  | @negNegRule m φ₁ child w ih =>
    cases hval with
    | negNegRule hmem hroot hvc =>
      have ih' := ih hvc; rw [hroot] at ih'
      have hlift : ∀ χ, Satisfies (tableauWTS (.negNegRule (m := m) (φ := φ₁) w))
          (WitnessState.rootState (.negNegRule (m := m) (φ := φ₁) w)) χ ↔
          Satisfies (tableauWTS w) (WitnessState.rootState w) χ :=
        satisfies_lift_embedding WitnessState.negNegState (fun _ ↦ rfl)
          (fun _ _ t₂ ↦ by
            cases t₂ with
            | negNegState t₁ =>
              exact ⟨fun h ↦ ⟨t₁, rfl, h⟩, fun ⟨_, ht, h⟩ ↦ by cases ht; exact h⟩)
          (WitnessState.rootState w)
      intro χ hχ; rw [hlift]
      by_cases heq : χ = .neg (.neg φ₁)
      · subst heq; rw [satisfies_neg, satisfies_neg, not_not]
        exact ih' φ₁ (Finset.mem_insert_self _ _)
      · exact ih' χ (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨heq, hχ⟩))
  | @modChoice m bs b hb w ih =>
    cases hval with
    | modChoice _ _ _ hroots hvalid =>
      have ih' := ih (hvalid b hb); rw [hroots b hb] at ih'
      have hlift : ∀ χ, Satisfies (tableauWTS (.modChoice (m := m) hb w))
          (WitnessState.rootState (.modChoice (m := m) hb w)) χ ↔
          Satisfies (tableauWTS w) (WitnessState.rootState w) χ :=
        satisfies_lift_embedding WitnessState.modChoiceState (fun _ ↦ rfl)
          (fun _ _ t₂ ↦ by
            cases t₂ with
            | modChoiceState t₁ =>
              exact ⟨fun h ↦ ⟨t₁, rfl, h⟩, fun ⟨_, ht, h⟩ ↦ by cases ht; exact h⟩)
          (WitnessState.rootState w)
      intro χ hχ; rw [hlift]; exact ih' χ hχ
  | @modRule m cover children hcons ws ih =>
    cases hval with
    | modRule hsat_bool hcover hlen_eq hroots_c hvalid_c =>
      exact satisfies_tableauWTS_modRule hcons ws hsat_bool hcover hlen_eq hroots_c hvalid_c
        (fun i hv ↦ ih i hv)

/-- Model soundness of `tableauWTS`: if `T` is a valid tableau for `φ` with witness subtree `W`,
then `tableauWTS W` at `rootState W` satisfies `φ`. -/
theorem satisfies_tableauWTS_root [DecidableEq AP] {φ : WeightedModalFormula AP} {T : Tableau AP}
    (hT : T.IsTableauFor φ) (W : TableauWitness T) :
    Satisfies (tableauWTS W) (WitnessState.rootState W) φ := by
  have hall := satisfies_tableauWTS hT.2 W
  rw [hT.1] at hall
  exact hall φ (by simp)

/-- Every transition weight occurring in `tableauWTS W` for a valid tableau `T` is a nonnegative
rational number `q : NNRat`. -/
theorem exists_rat_trans_of_isValid [DecidableEq AP] {b : Bool} {T : Tableau AP}
    (hval : T.IsValidTableauAux b) (W : TableauWitness T)
    {s t : WitnessState W} {r : NNReal} (htr : (tableauWTS W).trans s r t) :
    ∃ q : NNRat, (q : NNReal) = r := by
  induction W generalizing b with
  | leaf =>
    cases s; cases t; exact False.elim htr
  | andRule w ih =>
    cases hval with
    | andRule _ _ hvc =>
      cases s with | andState s₀ => cases t with | andState t₀ => exact ih hvc htr
  | negAndLeft w ih =>
    cases hval with
    | negAndRule _ _ _ hvl _ =>
      cases s with | negAndLeftState s₀ => cases t with | negAndLeftState t₀ => exact ih hvl htr
  | negAndRight w ih =>
    cases hval with
    | negAndRule _ _ _ _ hvr =>
      cases s with | negAndRightState s₀ => cases t with | negAndRightState t₀ => exact ih hvr htr
  | negAndBoth wl _ ihl _ =>
    cases hval with
    | negAndRule _ _ _ hvl _ =>
      cases s with | negAndBothState s₀ => cases t with | negAndBothState t₀ => exact ihl hvl htr
  | negNegRule w ih =>
    cases hval with
    | negNegRule _ _ hvc =>
      cases s with | negNegState s₀ => cases t with | negNegState t₀ => exact ih hvc htr
  | modChoice hb w ih =>
    cases hval with
    | modChoice _ _ _ _ hvalid =>
      cases s with | modChoiceState s₀ => cases t with | modChoiceState t₀ =>
        exact ih (hvalid _ hb) htr
  | modRule _ ws ih =>
    cases hval with
    | modRule _ _ hlen hroots_c hvalid_c =>
      cases s with
      | modRoot =>
        cases t with
        | modRoot => exact False.elim htr
        | modChild i t₀ =>
          rcases htr with ⟨_, hr | hr⟩
          · rw [hr, hroots_c i, modalChildNode_intervalL]
            exact BoundInterval.exists_rat_lowerVal (isRational_buildIntervalL _ _)
          · rw [hr, hroots_c i, modalChildNode_intervalL, modalChildNode_intervalM]
            exact BoundInterval.exists_rat_algUpperWeight
              (isRational_buildIntervalL _ _) (isRational_buildIntervalM _ _)
      | modChild i s₀ =>
        cases t with
        | modRoot => exact False.elim htr
        | modChild j t₀ =>
          obtain ⟨rfl, hsub⟩ := htr
          exact ih i (hvalid_c i) hsub

end EmbeddingLemmas

end TableauAndModel

end WeightedModalFormula

end Papers.arxiv_1703_03346
