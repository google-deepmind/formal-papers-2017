module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Moses Ganardi, Markus Lohrey, "A universal
   tree balancing theorem", arXiv:1704.08705, https://arxiv.org/abs/1704.08705. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08705.SmallTreeDecomp
import Mathlib.Tactic.Linarith

/-!
# Binary Zone Embedding for Arbitrary `k`-Ordered Trees (Section 4.3)

Formalizes the combinatorial core of Section 4.3 (`Proposition 4.5`, `prop:hierarchical-def-arb`)
of `arXiv:1704.08705`:

* Embeds any `k`-ordered tree `T` of size `n` into a full binary tree `T.binEmbedTree` on
  `Option (Option A)` labels of size `n ≤ N' ≤ (2k + 1)n`, where each node `v ∈ Fin n` owns a
  connected zone of size `≤ 2k + 1` rooted at `T.binEmbedPhi v`.
* Proves exact ancestor and DFS-order preservation (`binEmbedTree_anc_iff`,
  `binEmbedTree_anc_phi`, `binEmbedTree_dfsLt_phi`), full-binarity (`binEmbedTree_isFullBinary`),
  and intrinsic zone-root, real-child-spine, and right-walk characterizations.
-/

public section

namespace Papers.arxiv_1704_08705

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-! ### Uniform full-binary zone embedding `T.binEmbedTree` -/

/-- Valid `(node, slot)` pairs of the full-binary zone embedding: every spine slot `2i`
(`0 ≤ i ≤ k`), plus leaf slot `2i + 1` whenever `T.succ v i = none`. -/
@[expose] def IsBinEmbedNode (T : KOrderedTree k A n) (p : Fin n × Fin (2 * k + 1)) : Prop :=
  p.2.val % 2 = 0 ∨ ∃ h : p.2.val / 2 < k, T.succ p.1 ⟨p.2.val / 2, h⟩ = none

theorem isBinEmbedNode_iff (T : KOrderedTree k A n) (p : Fin n × Fin (2 * k + 1)) :
    T.IsBinEmbedNode p ↔
      p.2.val % 2 = 0 ∨ ∃ h : p.2.val / 2 < k, T.succ p.1 ⟨p.2.val / 2, h⟩ = none := by rfl

/-- Encoded vertex finset of `T.binEmbedTree` inside `Fin (n * (2 * k + 1))` in lexicographic
`(node, slot)` order. -/
noncomputable def binEmbedCodes (T : KOrderedTree k A n) : Finset (Fin (n * (2 * k + 1))) :=
  let _ := Classical.decPred fun c : Fin (n * (2 * k + 1)) =>
    T.IsBinEmbedNode (finProdFinEquiv.symm c)
  Finset.univ.filter fun c => T.IsBinEmbedNode (finProdFinEquiv.symm c)

theorem mem_binEmbedCodes {T : KOrderedTree k A n} {c : Fin (n * (2 * k + 1))} :
    c ∈ T.binEmbedCodes ↔ T.IsBinEmbedNode (finProdFinEquiv.symm c) := by
  classical simp [binEmbedCodes]

/-- Strictly monotone enumeration of `T.binEmbedCodes`. -/
noncomputable def binEmbedEmb (T : KOrderedTree k A n) :
    Fin T.binEmbedCodes.card ↪o Fin (n * (2 * k + 1)) :=
  T.binEmbedCodes.orderEmbOfFin rfl

/-- Decode an index `idx : Fin T.binEmbedCodes.card` to `(owner, slot) : Fin n × Fin (2k + 1)`. -/
noncomputable def binEmbedNode (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) :
    Fin n × Fin (2 * k + 1) :=
  finProdFinEquiv.symm (T.binEmbedEmb idx)

/-- Zone owner `v ∈ Fin n` of a vertex in `T.binEmbedTree`. -/
@[expose] noncomputable def binEmbedOwner (T : KOrderedTree k A n)
    (idx : Fin T.binEmbedCodes.card) : Fin n :=
  (T.binEmbedNode idx).1

theorem binEmbedOwner_eq (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) :
    T.binEmbedOwner idx = (T.binEmbedNode idx).1 := by rfl

/-- Intra-zone slot `j : Fin (2k + 1)` of a vertex in `T.binEmbedTree`. -/
@[expose] noncomputable def binEmbedSlot (T : KOrderedTree k A n)
    (idx : Fin T.binEmbedCodes.card) : Fin (2 * k + 1) :=
  (T.binEmbedNode idx).2

theorem binEmbedSlot_eq (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) :
    T.binEmbedSlot idx = (T.binEmbedNode idx).2 := by rfl

theorem binEmbedNode_valid (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) :
    T.IsBinEmbedNode (T.binEmbedNode idx) :=
  mem_binEmbedCodes.mp (Finset.orderEmbOfFin_mem T.binEmbedCodes rfl idx)

theorem binEmbedNode_injective (T : KOrderedTree k A n) : Function.Injective T.binEmbedNode :=
  fun _ _ h => (T.binEmbedEmb).injective (finProdFinEquiv.symm.injective h)

theorem binEmbedNode_strictMono_lex (T : KOrderedTree k A n) :
    StrictMono (fun idx => finProdFinEquiv (T.binEmbedNode idx)) := by
  intro a b hab
  simp only [binEmbedNode, Equiv.apply_symm_apply]
  exact (OrderEmbedding.lt_iff_lt T.binEmbedEmb).mpr hab

theorem exists_binEmbedIdx (T : KOrderedTree k A n) {p : Fin n × Fin (2 * k + 1)}
    (hp : T.IsBinEmbedNode p) : ∃ idx : Fin T.binEmbedCodes.card, T.binEmbedNode idx = p := by
  have hmem : finProdFinEquiv p ∈ Set.range T.binEmbedEmb := by
    rw [binEmbedEmb, Finset.range_orderEmbOfFin]
    exact mem_binEmbedCodes.mpr (by simpa using hp)
  obtain ⟨idx, hidx⟩ := hmem
  exact ⟨idx, by simp [binEmbedNode, hidx]⟩

/-- Construct the unique index in `Fin T.binEmbedCodes.card` for a valid `(v, j)`. -/
noncomputable def binEmbedIdx (T : KOrderedTree k A n) (p : Fin n × Fin (2 * k + 1))
    (hp : T.IsBinEmbedNode p) : Fin T.binEmbedCodes.card :=
  Classical.choose (T.exists_binEmbedIdx hp)

theorem binEmbedNode_idx (T : KOrderedTree k A n) (p : Fin n × Fin (2 * k + 1))
    (hp : T.IsBinEmbedNode p) : T.binEmbedNode (T.binEmbedIdx p hp) = p :=
  Classical.choose_spec (T.exists_binEmbedIdx hp)

/-- Canonical embedding `φ : Fin n → Fin T.binEmbedCodes.card` mapping `v` to `(v, 0)`. -/
noncomputable def binEmbedPhi (T : KOrderedTree k A n) (v : Fin n) : Fin T.binEmbedCodes.card :=
  T.binEmbedIdx (v, ⟨0, by omega⟩) (Or.inl rfl)

theorem binEmbedNode_phi (T : KOrderedTree k A n) (v : Fin n) :
    T.binEmbedNode (T.binEmbedPhi v) = (v, ⟨0, by omega⟩) :=
  T.binEmbedNode_idx _ _

theorem binEmbedOwner_phi (T : KOrderedTree k A n) (v : Fin n) :
    T.binEmbedOwner (T.binEmbedPhi v) = v := by
  simp [binEmbedOwner, binEmbedNode_phi]

theorem binEmbedSlot_phi (T : KOrderedTree k A n) (v : Fin n) :
    T.binEmbedSlot (T.binEmbedPhi v) = ⟨0, by omega⟩ := by
  simp [binEmbedSlot, binEmbedNode_phi]

theorem binEmbedPhi_strictMono (T : KOrderedTree k A n) : StrictMono T.binEmbedPhi := by
  intro u v huv
  have hemb : T.binEmbedEmb (T.binEmbedPhi u) < T.binEmbedEmb (T.binEmbedPhi v) := by
    have hu : T.binEmbedEmb (T.binEmbedPhi u) = finProdFinEquiv (u, ⟨0, by omega⟩) := by
      have := T.binEmbedNode_phi u
      unfold binEmbedNode at this
      exact (Equiv.symm_apply_eq finProdFinEquiv).mp this
    have hv : T.binEmbedEmb (T.binEmbedPhi v) = finProdFinEquiv (v, ⟨0, by omega⟩) := by
      have := T.binEmbedNode_phi v
      unfold binEmbedNode at this
      exact (Equiv.symm_apply_eq finProdFinEquiv).mp this
    rw [hu, hv, Fin.lt_def]
    simp only [finProdFinEquiv, Equiv.coe_fn_mk, Fin.val_mk]
    have huv' : u.val < v.val := huv
    nlinarith
  exact (OrderEmbedding.lt_iff_lt T.binEmbedEmb).mp hemb

theorem binEmbedCodes_card_bounds (T : KOrderedTree k A n) :
    n ≤ T.binEmbedCodes.card ∧ T.binEmbedCodes.card ≤ (2 * k + 1) * n := by
  refine ⟨?_, ?_⟩
  · have := Fintype.card_le_of_injective T.binEmbedPhi T.binEmbedPhi_strictMono.injective
    simpa [Fintype.card_fin] using this
  · calc T.binEmbedCodes.card ≤ (Finset.univ : Finset (Fin (n * (2 * k + 1)))).card :=
          Finset.card_le_univ _
      _ = (2 * k + 1) * n := by simp [Fintype.card_fin, mul_comm]

/-- Explicit ancestor relation `BinAnc` on `Fin n × Fin (2k + 1)`. -/
@[expose] def BinAnc (T : KOrderedTree k A n) (p q : Fin n × Fin (2 * k + 1)) : Prop :=
  (p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2.val % 2 = 0 ∧ p.2.val < q.2.val))) ∨
  (p.2.val % 2 = 0 ∧ ∃ (i : Fin k) (c : Fin n),
    p.2.val ≤ 2 * i.val ∧ T.succ p.1 i = some c ∧ T.Anc c q.1)

theorem binAnc_iff (T : KOrderedTree k A n) (p q : Fin n × Fin (2 * k + 1)) :
    T.BinAnc p q ↔
      (p.1 = q.1 ∧ (p.2 = q.2 ∨ (p.2.val % 2 = 0 ∧ p.2.val < q.2.val))) ∨
      (p.2.val % 2 = 0 ∧ ∃ (i : Fin k) (c : Fin n),
        p.2.val ≤ 2 * i.val ∧ T.succ p.1 i = some c ∧ T.Anc c q.1) := by rfl

/-- Successor function of `T.binEmbedTree` on `Fin T.binEmbedCodes.card`. -/
noncomputable def binEmbedSucc (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card)
    (d : Fin 2) : Option (Fin T.binEmbedCodes.card) :=
  if h : (T.binEmbedNode idx).2.val % 2 = 0 ∧ (T.binEmbedNode idx).2.val < 2 * k then
    if d = 0 then
      match hs : T.succ (T.binEmbedNode idx).1 ⟨(T.binEmbedNode idx).2.val / 2, by omega⟩ with
      | some c => some (T.binEmbedPhi c)
      | none =>
          some (T.binEmbedIdx ((T.binEmbedNode idx).1, ⟨(T.binEmbedNode idx).2.val + 1, by omega⟩)
            (show T.IsBinEmbedNode ((T.binEmbedNode idx).1,
                ⟨(T.binEmbedNode idx).2.val + 1, by omega⟩) from
              Or.inr ⟨by dsimp; omega, by
                have hdiv : ((T.binEmbedNode idx).2.val + 1) / 2 =
                    (T.binEmbedNode idx).2.val / 2 := by omega
                simpa [hdiv] using hs⟩))
    else
      some (T.binEmbedIdx ((T.binEmbedNode idx).1, ⟨(T.binEmbedNode idx).2.val + 2, by omega⟩)
        (show T.IsBinEmbedNode ((T.binEmbedNode idx).1,
            ⟨(T.binEmbedNode idx).2.val + 2, by omega⟩) from Or.inl (by dsimp; omega)))
  else none

/-- Clean non-dependent characterization of `T.binEmbedSucc a d = some b`. -/
theorem binEmbedSucc_eq_some_iff (T : KOrderedTree k A n) {a b : Fin T.binEmbedCodes.card}
    {d : Fin 2} :
    T.binEmbedSucc a d = some b ↔
      ∃ (heven : (T.binEmbedNode a).2.val % 2 = 0) (hlt : (T.binEmbedNode a).2.val < 2 * k),
        (d = 0 ∧
          ((∃ c, T.succ (T.binEmbedNode a).1 ⟨(T.binEmbedNode a).2.val / 2, by omega⟩ = some c ∧
              b = T.binEmbedPhi c) ∨
           (T.succ (T.binEmbedNode a).1 ⟨(T.binEmbedNode a).2.val / 2, by omega⟩ = none ∧
              T.binEmbedNode b =
                ((T.binEmbedNode a).1, ⟨(T.binEmbedNode a).2.val + 1, by omega⟩)))) ∨
        (d = 1 ∧
          T.binEmbedNode b =
            ((T.binEmbedNode a).1, ⟨(T.binEmbedNode a).2.val + 2, by omega⟩)) := by
  unfold binEmbedSucc
  split_ifs with h hd
  · subst hd
    split
    · rename_i c hs
      simp only [Option.some.injEq]
      constructor
      · intro hb; exact ⟨h.1, h.2, Or.inl ⟨trivial, Or.inl ⟨c, hs, hb.symm⟩⟩⟩
      · rintro ⟨_, _, ⟨_, ⟨c', hc', hb⟩ | ⟨hnone, _⟩⟩ | ⟨h01, _⟩⟩
        · rw [Option.some.inj (hs.symm.trans hc'), hb]
        · rw [hs] at hnone; cases hnone
        · exact absurd h01 (by decide)
    · rename_i hs
      simp only [Option.some.injEq]
      constructor
      · intro hb; subst hb; exact ⟨h.1, h.2, Or.inl ⟨trivial, Or.inr ⟨hs, T.binEmbedNode_idx _ _⟩⟩⟩
      · rintro ⟨_, _, ⟨_, ⟨c', hc', _⟩ | ⟨_, hb⟩⟩ | ⟨h01, _⟩⟩
        · rw [hs] at hc'; cases hc'
        · apply T.binEmbedNode_injective; rw [T.binEmbedNode_idx, hb]
        · exact absurd h01 (by decide)
  · have hd1 : d = 1 := by fin_cases d <;> simp_all
    subst hd1
    simp only [Option.some.injEq]
    constructor
    · intro hb; subst hb; exact ⟨h.1, h.2, Or.inr ⟨trivial, T.binEmbedNode_idx _ _⟩⟩
    · rintro ⟨_, _, ⟨h10, _⟩ | ⟨_, hb⟩⟩
      · exact absurd h10 (by decide)
      · apply T.binEmbedNode_injective; rw [T.binEmbedNode_idx, hb]
  · simp only [false_iff]
    rintro ⟨heven, hlt, _⟩; exact h ⟨heven, hlt⟩

/-- Every `binEmbedSucc` edge strictly advances in the lex product `(T.ProperAnc, <)`. -/
private theorem binEmbedSucc_strict (T : KOrderedTree k A n) {a b : Fin T.binEmbedCodes.card}
    {d : Fin 2} (h : T.binEmbedSucc a d = some b) :
    T.ProperAnc (T.binEmbedOwner a) (T.binEmbedOwner b) ∨
    (T.binEmbedOwner a = T.binEmbedOwner b ∧ (T.binEmbedSlot a).val < (T.binEmbedSlot b).val) := by
  obtain ⟨_, hlt, ⟨_, ⟨c, hsc, rfl⟩ | ⟨_, hnb⟩⟩ | ⟨_, hnb⟩⟩ := T.binEmbedSucc_eq_some_iff.mp h
  · left; rw [binEmbedOwner_phi]; exact Relation.TransGen.single ⟨⟨_, by omega⟩, hsc⟩
  · right; simp [binEmbedOwner, binEmbedSlot, hnb]
  · right; simp [binEmbedOwner, binEmbedSlot, hnb]

/-- The full-binary zone embedding `T.binEmbedTree` of any `k`-ordered tree `T`, labeled over
`Option (Option A)`:
* `none` marks zone roots `(v, 0) = T.binEmbedPhi v`,
* `some none` marks spine nodes `(v, 2i)` that have a real child `T.succ v i ≠ none`,
* `some (some a)` records original labels `T.label v a` at zone roots `(v, 0)`. -/
noncomputable def binEmbedTree (T : KOrderedTree k A n) :
    KOrderedTree 2 (Option (Option A)) T.binEmbedCodes.card where
  size_pos := lt_of_lt_of_le T.size_pos T.binEmbedCodes_card_bounds.1
  succ := T.binEmbedSucc
  label idx o := match o with
    | none => (T.binEmbedSlot idx).val = 0
    | some none => (T.binEmbedSlot idx).val % 2 = 0 ∧
        ∃ h : (T.binEmbedSlot idx).val / 2 < k,
          (T.succ (T.binEmbedOwner idx) ⟨(T.binEmbedSlot idx).val / 2, h⟩).isSome
    | some (some a) => (T.binEmbedSlot idx).val = 0 ∧ T.label (T.binEmbedOwner idx) a
  root := T.binEmbedPhi T.root
  acyclic := by
    have htg : ∀ a b, Relation.TransGen (fun x y => ∃ d, T.binEmbedSucc x d = some y) a b →
        T.ProperAnc (T.binEmbedOwner a) (T.binEmbedOwner b) ∨
        (T.binEmbedOwner a = T.binEmbedOwner b ∧
          (T.binEmbedSlot a).val < (T.binEmbedSlot b).val) := by
      intro a b h
      induction h with
      | single he => obtain ⟨d, hd⟩ := he; exact T.binEmbedSucc_strict hd
      | tail _ he ih =>
          obtain ⟨d, hd⟩ := he
          rcases ih with h1 | ⟨heq1, hlt1⟩ <;>
            rcases T.binEmbedSucc_strict hd with h2 | ⟨heq2, hlt2⟩
          · exact Or.inl (T.properAnc_trans h1 h2)
          · exact Or.inl (heq2 ▸ h1)
          · exact Or.inl (heq1.symm ▸ h2)
          · exact Or.inr ⟨heq1.trans heq2, lt_trans hlt1 hlt2⟩
    intro a ha
    rcases htg a a ha with hpa | ⟨_, hlt⟩
    · exact T.acyclic _ hpa
    · exact lt_irrefl _ hlt
  edge_disjoint := by
    intro a d₁ d₂ b h1 h2
    by_contra hne
    have h01 : (d₁ = 0 ∧ d₂ = 1) ∨ (d₁ = 1 ∧ d₂ = 0) := by
      fin_cases d₁ <;> fin_cases d₂ <;> simp_all
    have hne_children : ∀ x, T.binEmbedSucc x 0 = some b → T.binEmbedSucc x 1 = some b → False := by
      intro x hx0 hx1
      obtain ⟨_, _, ⟨_, ⟨c, _, rfl⟩ | ⟨_, hnb0⟩⟩ | ⟨h01', _⟩⟩ := T.binEmbedSucc_eq_some_iff.mp hx0
      · obtain ⟨_, _, ⟨h10', _⟩ | ⟨_, hnb1⟩⟩ := T.binEmbedSucc_eq_some_iff.mp hx1
        · exact absurd h10' (by decide)
        · rw [binEmbedNode_phi] at hnb1
          have := congrArg (fun p => p.2.val) hnb1; dsimp at this; omega
      · obtain ⟨_, _, ⟨h10', _⟩ | ⟨_, hnb1⟩⟩ := T.binEmbedSucc_eq_some_iff.mp hx1
        · exact absurd h10' (by decide)
        · have := congrArg (fun p => p.2.val) (hnb0.symm.trans hnb1); dsimp at this; omega
      · exact absurd h01' (by decide)
    rcases h01 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne_children a h1 h2
    · exact hne_children a h2 h1
  root_no_parent := by
    intro a d h
    rcases T.binEmbedSucc_strict h with hpa | ⟨_, hlt⟩
    · rw [binEmbedOwner_phi] at hpa
      exact T.acyclic T.root (T.properAnc_of_anc_of_properAnc (T.root_anc _) hpa)
    · rw [binEmbedSlot_phi] at hlt; simp at hlt
  unique_parent := by
    intro b hbne
    set p := T.binEmbedNode b
    have hpv := T.binEmbedNode_valid b
    by_cases hj0 : p.2.val = 0
    · have hvne : p.1 ≠ T.root := by
        intro hr; apply hbne; apply T.binEmbedNode_injective
        rw [binEmbedNode_phi]; exact Prod.ext hr (Fin.ext hj0)
      obtain ⟨u, ⟨i, hui⟩, huniq⟩ := T.unique_parent p.1 hvne
      let a := T.binEmbedIdx (u, ⟨2 * i.val, by omega⟩) (Or.inl (by dsimp; omega))
      have ha_node : T.binEmbedNode a = (u, ⟨2 * i.val, by omega⟩) := T.binEmbedNode_idx _ _
      have ha_succ : T.binEmbedSucc a 0 = some b := by
        refine T.binEmbedSucc_eq_some_iff.mpr ⟨by rw [ha_node]; dsimp; omega,
          by rw [ha_node]; dsimp; omega, Or.inl ⟨rfl, Or.inl ⟨p.1, ?_, ?_⟩⟩⟩
        · have hi_eq :
              (⟨(T.binEmbedNode a).2.val / 2, by rw [ha_node]; dsimp; omega⟩ : Fin k) = i :=
            Fin.ext (by dsimp only; rw [ha_node]; dsimp; omega)
          rw [show (T.binEmbedNode a).1 = u from congrArg Prod.fst ha_node, hi_eq]; exact hui
        · apply T.binEmbedNode_injective; rw [binEmbedNode_phi]; exact Prod.ext rfl (Fin.ext hj0)
      refine ⟨a, ⟨0, ha_succ⟩, fun a' ⟨d', hd'⟩ => ?_⟩
      change T.binEmbedSucc a' d' = some b at hd'
      obtain ⟨heven, hlt, ⟨_, ⟨c, hsc, hb_eq⟩ | ⟨_, hnb⟩⟩ | ⟨_, hnb⟩⟩ :=
        T.binEmbedSucc_eq_some_iff.mp hd'
      · have hcp : c = p.1 := by
          have := congrArg (fun z => (T.binEmbedNode z).1) hb_eq
          rw [binEmbedNode_phi] at this; exact this.symm
        have hu' : (T.binEmbedNode a').1 = u := huniq _ ⟨_, hcp ▸ hsc⟩
        have hi' : (⟨(T.binEmbedNode a').2.val / 2, by omega⟩ : Fin k) = i :=
          T.edge_disjoint u _ i p.1 (hu' ▸ hcp ▸ hsc) hui
        apply T.binEmbedNode_injective; rw [ha_node]
        refine Prod.ext hu' (Fin.ext ?_)
        have := congrArg Fin.val hi'; dsimp only at this ⊢; omega
      · have := congrArg (fun z => z.2.val) hnb; change p.2.val = _ at this; dsimp at this; omega
      · have := congrArg (fun z => z.2.val) hnb; change p.2.val = _ at this; dsimp at this; omega
    · by_cases heven : p.2.val % 2 = 0
      · let a := T.binEmbedIdx (p.1, ⟨p.2.val - 2, by omega⟩) (Or.inl (by dsimp; omega))
        have ha_node : T.binEmbedNode a = (p.1, ⟨p.2.val - 2, by omega⟩) := T.binEmbedNode_idx _ _
        have ha_succ : T.binEmbedSucc a 1 = some b := by
          refine T.binEmbedSucc_eq_some_iff.mpr ⟨by rw [ha_node]; dsimp; omega,
            by rw [ha_node]; dsimp; omega, Or.inr ⟨rfl, ?_⟩⟩
          have hp2 : (T.binEmbedNode b).2.val = p.2.val := rfl
          exact Prod.ext (congrArg Prod.fst ha_node).symm
            (Fin.ext (by dsimp only; rw [ha_node]; dsimp; omega))
        refine ⟨a, ⟨1, ha_succ⟩, fun a' ⟨d', hd'⟩ => ?_⟩
        change T.binEmbedSucc a' d' = some b at hd'
        obtain ⟨_, _, ⟨_, ⟨c, _, hb_eq⟩ | ⟨_, hnb⟩⟩ | ⟨_, hnb⟩⟩ := T.binEmbedSucc_eq_some_iff.mp hd'
        · have := congrArg (fun z => (T.binEmbedNode z).2.val) hb_eq
          rw [binEmbedNode_phi] at this; change p.2.val = _ at this; dsimp at this; omega
        · have := congrArg (fun z => z.2.val) hnb; change p.2.val = _ at this; dsimp at this; omega
        · apply T.binEmbedNode_injective; rw [ha_node]
          refine Prod.ext (congrArg Prod.fst hnb).symm (Fin.ext ?_)
          have := congrArg (fun z => z.2.val) hnb
          change p.2.val = _ at this; dsimp only at this ⊢; omega
      · obtain ⟨hi_lt, hnone⟩ := hpv.resolve_left heven
        let a := T.binEmbedIdx (p.1, ⟨p.2.val - 1, by omega⟩) (Or.inl (by dsimp; omega))
        have ha_node : T.binEmbedNode a = (p.1, ⟨p.2.val - 1, by omega⟩) := T.binEmbedNode_idx _ _
        have ha_succ : T.binEmbedSucc a 0 = some b := by
          refine T.binEmbedSucc_eq_some_iff.mpr ⟨by rw [ha_node]; dsimp; omega,
            by rw [ha_node]; dsimp; omega, Or.inl ⟨rfl, Or.inr ⟨?_, ?_⟩⟩⟩
          · have hdiv : (⟨(T.binEmbedNode a).2.val / 2, by rw [ha_node]; dsimp; omega⟩ : Fin k) =
                ⟨p.2.val / 2, hi_lt⟩ := Fin.ext (by dsimp only; rw [ha_node]; dsimp; omega)
            have ha1 : (T.binEmbedNode a).1 = p.1 := by rw [ha_node]
            rw [ha1, hdiv]; exact hnone
          · have hp2 : (T.binEmbedNode b).2.val = p.2.val := rfl
            exact Prod.ext (congrArg Prod.fst ha_node).symm
              (Fin.ext (by dsimp only; rw [ha_node]; dsimp; omega))
        refine ⟨a, ⟨0, ha_succ⟩, fun a' ⟨d', hd'⟩ => ?_⟩
        change T.binEmbedSucc a' d' = some b at hd'
        obtain ⟨_, _, ⟨_, ⟨c, _, hb_eq⟩ | ⟨_, hnb⟩⟩ | ⟨_, hnb⟩⟩ := T.binEmbedSucc_eq_some_iff.mp hd'
        · have := congrArg (fun z => (T.binEmbedNode z).2.val) hb_eq
          rw [binEmbedNode_phi] at this; change p.2.val = _ at this; dsimp at this; omega
        · apply T.binEmbedNode_injective; rw [ha_node]
          refine Prod.ext (congrArg Prod.fst hnb).symm (Fin.ext ?_)
          have := congrArg (fun z => z.2.val) hnb
          change p.2.val = _ at this; dsimp only at this ⊢; omega
        · have := congrArg (fun z => z.2.val) hnb; change p.2.val = _ at this; dsimp at this; omega

theorem binEmbedTree_succ (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) (d : Fin 2) :
    T.binEmbedTree.succ idx d = T.binEmbedSucc idx d := by rfl

theorem binEmbedTree_label_iff (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card)
    (o : Option (Option A)) :
    T.binEmbedTree.label idx o ↔ match o with
      | none => (T.binEmbedSlot idx).val = 0
      | some none => (T.binEmbedSlot idx).val % 2 = 0 ∧
          ∃ h : (T.binEmbedSlot idx).val / 2 < k,
            (T.succ (T.binEmbedOwner idx) ⟨(T.binEmbedSlot idx).val / 2, h⟩).isSome
      | some (some a) => (T.binEmbedSlot idx).val = 0 ∧ T.label (T.binEmbedOwner idx) a := by
  rfl

theorem binEmbedTree_isFullBinary (T : KOrderedTree k A n) : T.binEmbedTree.IsFullBinary := by
  intro idx
  rw [binEmbedTree_succ, binEmbedTree_succ]
  by_cases h : (T.binEmbedNode idx).2.val % 2 = 0 ∧ (T.binEmbedNode idx).2.val < 2 * k
  · right
    have h0 : (T.binEmbedSucc idx 0).isSome := by
      cases hs : T.succ (T.binEmbedNode idx).1 ⟨(T.binEmbedNode idx).2.val / 2, by omega⟩ with
      | some c =>
          have hEq : T.binEmbedSucc idx 0 = some (T.binEmbedPhi c) :=
            T.binEmbedSucc_eq_some_iff.mpr ⟨h.1, h.2, Or.inl ⟨rfl, Or.inl ⟨c, hs, rfl⟩⟩⟩
          simp [hEq]
      | none =>
          let b := T.binEmbedIdx ((T.binEmbedNode idx).1,
            ⟨(T.binEmbedNode idx).2.val + 1, by omega⟩)
            (Or.inr ⟨by dsimp; omega, by
              have hdiv : ((T.binEmbedNode idx).2.val + 1) / 2 =
                  (T.binEmbedNode idx).2.val / 2 := by omega
              simpa [hdiv] using hs⟩)
          have hEq : T.binEmbedSucc idx 0 = some b :=
            T.binEmbedSucc_eq_some_iff.mpr
              ⟨h.1, h.2, Or.inl ⟨rfl, Or.inr ⟨hs, T.binEmbedNode_idx _ _⟩⟩⟩
          simp [hEq]
    have h1 : (T.binEmbedSucc idx 1).isSome := by
      let b := T.binEmbedIdx ((T.binEmbedNode idx).1, ⟨(T.binEmbedNode idx).2.val + 2, by omega⟩)
        (Or.inl (by dsimp; omega))
      have hEq : T.binEmbedSucc idx 1 = some b :=
        T.binEmbedSucc_eq_some_iff.mpr ⟨h.1, h.2, Or.inr ⟨rfl, T.binEmbedNode_idx _ _⟩⟩
      simp [hEq]
    exact ⟨h0, h1⟩
  · left
    intro d
    rw [binEmbedTree_succ]
    cases hs : T.binEmbedSucc idx d with
    | none => rfl
    | some b =>
        obtain ⟨heven, hlt, _⟩ := T.binEmbedSucc_eq_some_iff.mp hs
        exact absurd ⟨heven, hlt⟩ h

/-- Exact ancestor characterization of `T.binEmbedTree`. -/
theorem binEmbedTree_anc_iff (T : KOrderedTree k A n) (a b : Fin T.binEmbedCodes.card) :
    T.binEmbedTree.Anc a b ↔ T.BinAnc (T.binEmbedNode a) (T.binEmbedNode b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl ⟨rfl, Or.inl rfl⟩
    | @tail x y _ he ih =>
        obtain ⟨d, hd⟩ := he
        rw [binEmbedTree_succ] at hd
        obtain ⟨heven, hlt, ⟨_, ⟨c, hsc, rfl⟩ | ⟨_, hny⟩⟩ | ⟨_, hny⟩⟩ :=
          T.binEmbedSucc_eq_some_iff.mp hd
        · rw [binEmbedNode_phi]
          rcases ih with ⟨hp1, hp2 | ⟨hpe, hplt⟩⟩ | ⟨hpe, i, c', hle, hsc', hc'x⟩
          · exact Or.inr ⟨hp2.symm ▸ heven, ⟨(T.binEmbedNode x).2.val / 2, by omega⟩, c,
              by dsimp only; rw [hp2]; omega, hp1.symm ▸ hsc, T.anc_refl c⟩
          · exact Or.inr ⟨hpe, ⟨(T.binEmbedNode x).2.val / 2, by omega⟩, c, by dsimp only; omega,
              hp1.symm ▸ hsc, T.anc_refl c⟩
          · exact Or.inr ⟨hpe, i, c', hle, hsc',
              T.anc_trans hc'x (Relation.ReflTransGen.single ⟨_, hsc⟩)⟩
        · rw [hny]
          rcases ih with ⟨hp1, hp2 | ⟨hpe, hplt⟩⟩ | ⟨hpe, i, c', hle, hsc', hc'x⟩
          · exact Or.inl ⟨hp1, Or.inr ⟨hp2.symm ▸ heven, by rw [hp2]; dsimp; omega⟩⟩
          · exact Or.inl ⟨hp1, Or.inr ⟨hpe, by dsimp; omega⟩⟩
          · exact Or.inr ⟨hpe, i, c', hle, hsc', hc'x⟩
        · rw [hny]
          rcases ih with ⟨hp1, hp2 | ⟨hpe, hplt⟩⟩ | ⟨hpe, i, c', hle, hsc', hc'x⟩
          · exact Or.inl ⟨hp1, Or.inr ⟨hp2.symm ▸ heven, by rw [hp2]; dsimp; omega⟩⟩
          · exact Or.inl ⟨hp1, Or.inr ⟨hpe, by dsimp; omega⟩⟩
          · exact Or.inr ⟨hpe, i, c', hle, hsc', hc'x⟩
  · intro h
    have hwf := T.binEmbedTree.isAcyclic_iff_wf.mp T.binEmbedTree.acyclic
    induction a using hwf.induction with
    | h a ih =>
        by_cases hab : a = b
        · rw [hab]; exact T.binEmbedTree.anc_refl b
        · have hne : T.binEmbedNode a ≠ T.binEmbedNode b :=
            fun h' => hab (T.binEmbedNode_injective h')
          rcases h with ⟨h1, h2 | ⟨heven, hlt⟩⟩ | ⟨heven, i, c, hle, hsc, hcb⟩
          · exact absurd (Prod.ext h1 h2) hne
          · have hlt2k : (T.binEmbedNode a).2.val < 2 * k := by
              have := (T.binEmbedNode b).2.isLt; omega
            by_cases hnext : (T.binEmbedNode b).2.val = (T.binEmbedNode a).2.val + 1
            · have hb_odd : ¬ (T.binEmbedNode b).2.val % 2 = 0 := by omega
              obtain ⟨_, hnone⟩ := (T.binEmbedNode_valid b).resolve_left hb_odd
              have ha0 : T.binEmbedTree.succ a 0 = some b := by
                rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
                refine ⟨heven, hlt2k, Or.inl ⟨rfl, Or.inr ⟨?_, ?_⟩⟩⟩
                · have hdiv : (⟨(T.binEmbedNode a).2.val / 2, by omega⟩ : Fin k) =
                      ⟨(T.binEmbedNode b).2.val / 2, by omega⟩ := Fin.ext (by dsimp; omega)
                  rw [h1, hdiv]; exact hnone
                · exact Prod.ext h1.symm (Fin.ext hnext)
              exact Relation.ReflTransGen.single ⟨0, ha0⟩
            · let a' := T.binEmbedIdx ((T.binEmbedNode a).1, ⟨(T.binEmbedNode a).2.val + 2,
                by omega⟩) (Or.inl (by dsimp; omega))
              have ha'_node : T.binEmbedNode a' =
                  ((T.binEmbedNode a).1, ⟨(T.binEmbedNode a).2.val + 2, by omega⟩) :=
                T.binEmbedNode_idx _ _
              have ha1 : T.binEmbedTree.succ a 1 = some a' := by
                rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
                exact ⟨heven, hlt2k, Or.inr ⟨rfl, ha'_node⟩⟩
              have hbin' : T.BinAnc (T.binEmbedNode a') (T.binEmbedNode b) := by
                rw [ha'_node]
                left; refine ⟨h1, ?_⟩
                by_cases heq2 : (T.binEmbedNode a).2.val + 2 = (T.binEmbedNode b).2.val
                · exact Or.inl (Fin.ext heq2)
                · exact Or.inr ⟨by dsimp; omega, by dsimp; omega⟩
              exact T.binEmbedTree.anc_trans (Relation.ReflTransGen.single ⟨1, ha1⟩)
                (ih a' ⟨1, ha1⟩ hbin')
          · have hlt2k : (T.binEmbedNode a).2.val < 2 * k := by omega
            by_cases heqi : (T.binEmbedNode a).2.val = 2 * i.val
            · have ha0 : T.binEmbedTree.succ a 0 = some (T.binEmbedPhi c) := by
                rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
                refine ⟨heven, hlt2k, Or.inl ⟨rfl, Or.inl ⟨c, ?_, rfl⟩⟩⟩
                have hi_eq : (⟨(T.binEmbedNode a).2.val / 2, by omega⟩ : Fin k) = i :=
                  Fin.ext (by dsimp; omega)
                rw [hi_eq]; exact hsc
              have hbin' : T.BinAnc (T.binEmbedNode (T.binEmbedPhi c)) (T.binEmbedNode b) := by
                rw [binEmbedNode_phi]
                rcases Relation.reflTransGen_iff_eq_or_transGen.mp hcb with hcb_eq | hpa
                · left; refine ⟨hcb_eq.symm, ?_⟩
                  by_cases h0 : (T.binEmbedNode b).2.val = 0
                  · exact Or.inl (Fin.ext h0.symm)
                  · exact Or.inr ⟨by dsimp, by dsimp; omega⟩
                · obtain ⟨j, cj, hcj, hcjb⟩ := T.exists_first_child_of_properAnc hpa
                  exact Or.inr ⟨by dsimp, j, cj, by dsimp; omega, hcj, hcjb⟩
              exact T.binEmbedTree.anc_trans (Relation.ReflTransGen.single ⟨0, ha0⟩)
                (ih (T.binEmbedPhi c) ⟨0, ha0⟩ hbin')
            · let a' := T.binEmbedIdx ((T.binEmbedNode a).1, ⟨(T.binEmbedNode a).2.val + 2,
                by omega⟩) (Or.inl (by dsimp; omega))
              have ha'_node : T.binEmbedNode a' =
                  ((T.binEmbedNode a).1, ⟨(T.binEmbedNode a).2.val + 2, by omega⟩) :=
                T.binEmbedNode_idx _ _
              have ha1 : T.binEmbedTree.succ a 1 = some a' := by
                rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
                exact ⟨heven, hlt2k, Or.inr ⟨rfl, ha'_node⟩⟩
              have hbin' : T.BinAnc (T.binEmbedNode a') (T.binEmbedNode b) := by
                rw [ha'_node]
                exact Or.inr ⟨by dsimp; omega, i, c, by dsimp; omega, hsc, hcb⟩
              exact T.binEmbedTree.anc_trans (Relation.ReflTransGen.single ⟨1, ha1⟩)
                (ih a' ⟨1, ha1⟩ hbin')

theorem binEmbedTree_anc_phi (T : KOrderedTree k A n) (u v : Fin n) :
    T.binEmbedTree.Anc (T.binEmbedPhi u) (T.binEmbedPhi v) ↔ T.Anc u v := by
  rw [binEmbedTree_anc_iff, binEmbedNode_phi, binEmbedNode_phi]
  unfold BinAnc
  simp only [Nat.zero_mod, lt_self_iff_false, and_false, or_false, true_and, and_true, Nat.zero_le]
  constructor
  · rintro (rfl | ⟨i, c, hsc, hcv⟩)
    · exact T.anc_refl _
    · exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hsc⟩) hcv
  · intro huv
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp huv with rfl | hpa
    · exact Or.inl rfl
    · obtain ⟨i, c, hsc, hcv⟩ := T.exists_first_child_of_properAnc hpa
      exact Or.inr ⟨i, c, hsc, hcv⟩

theorem binEmbedTree_anc_owner (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) :
    T.binEmbedTree.Anc (T.binEmbedPhi (T.binEmbedOwner idx)) idx := by
  rw [binEmbedTree_anc_iff, binEmbedNode_phi]
  left; refine ⟨rfl, ?_⟩
  by_cases h0 : (T.binEmbedNode idx).2.val = 0
  · exact Or.inl (Fin.ext h0.symm)
  · exact Or.inr ⟨by dsimp, by dsimp; omega⟩

theorem binEmbedTree_owner_anc (T : KOrderedTree k A n) {a b : Fin T.binEmbedCodes.card}
    (h : T.binEmbedTree.Anc a b) : T.Anc (T.binEmbedOwner a) (T.binEmbedOwner b) := by
  rw [binEmbedTree_anc_iff] at h
  rcases h with ⟨h1, _⟩ | ⟨_, i, c, _, hsc, hcb⟩
  · change T.Anc (T.binEmbedNode a).1 (T.binEmbedNode b).1
    rw [h1]; exact T.anc_refl _
  · exact T.anc_trans (Relation.ReflTransGen.single ⟨i, hsc⟩) hcb

theorem binEmbedTree_dfsLt_phi (T : KOrderedTree k A n) (u v : Fin n) :
    T.binEmbedTree.DfsLt (T.binEmbedPhi u) (T.binEmbedPhi v) ↔ T.DfsLt u v := by
  constructor
  · intro h
    rcases h with hpa | ⟨p, d₁, d₂, c₁, c₂, hlt, h1, h2, ha1, ha2⟩
    · left
      have hne : u ≠ v := fun heq => T.binEmbedTree.acyclic _ (heq ▸ hpa)
      exact T.properAnc_iff.mpr ⟨(T.binEmbedTree_anc_phi u v).mp
        (Relation.TransGen.to_reflTransGen hpa), hne⟩
    · have hd01 : d₁ = 0 ∧ d₂ = 1 := by fin_cases d₁ <;> fin_cases d₂ <;> simp_all
      rcases hd01 with ⟨rfl, rfl⟩
      rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff] at h1 h2
      obtain ⟨heven, hlt2k, ⟨_, ⟨w₁, hsw1, rfl⟩ | ⟨_, hnc1⟩⟩ | ⟨h01, _⟩⟩ := h1
      · obtain ⟨_, _, ⟨h10, _⟩ | ⟨_, hnc2⟩⟩ := h2
        · exact absurd h10 (by decide)
        · have hw1u : T.Anc w₁ u := (T.binEmbedTree_anc_phi w₁ u).mp ha1
          rw [binEmbedTree_anc_iff, hnc2, binEmbedNode_phi] at ha2
          rcases ha2 with ⟨_, h2' | ⟨_, hlt'⟩⟩ | ⟨_, j, w₂, hle, hsw2, hw2v⟩
          · have := congrArg Fin.val h2'; dsimp at this; omega
          · dsimp at hlt'; omega
          · dsimp at hle
            exact Or.inr ⟨(T.binEmbedNode p).1, ⟨(T.binEmbedNode p).2.val / 2, by omega⟩, j,
              w₁, w₂, Fin.lt_def.mpr (by dsimp; omega), hsw1, hsw2, hw1u, hw2v⟩
      · rw [binEmbedTree_anc_iff, hnc1, binEmbedNode_phi] at ha1
        rcases ha1 with ⟨_, h2' | ⟨hodd, _⟩⟩ | ⟨hodd, _⟩
        · have := congrArg Fin.val h2'; dsimp at this; omega
        · dsimp at hodd; omega
        · dsimp at hodd; omega
      · exact absurd h01 (by decide)
  · intro h
    rcases h with hpa | ⟨w, i, j, c₁, c₂, hij, hi, hj, ha1, ha2⟩
    · left
      have hne : T.binEmbedPhi u ≠ T.binEmbedPhi v := fun heq =>
        (T.properAnc_iff.mp hpa).2 (T.binEmbedPhi_strictMono.injective heq)
      exact T.binEmbedTree.properAnc_iff.mpr
        ⟨(T.binEmbedTree_anc_phi u v).mpr (T.properAnc_iff.mp hpa).1, hne⟩
    · let p := T.binEmbedIdx (w, ⟨2 * i.val, by omega⟩) (Or.inl (by dsimp; omega))
      let p1 := T.binEmbedIdx (w, ⟨2 * i.val + 2, by omega⟩) (Or.inl (by dsimp; omega))
      have hp_node : T.binEmbedNode p = (w, ⟨2 * i.val, by omega⟩) := T.binEmbedNode_idx _ _
      have hp1_node : T.binEmbedNode p1 = (w, ⟨2 * i.val + 2, by omega⟩) := T.binEmbedNode_idx _ _
      have hp0 : T.binEmbedTree.succ p 0 = some (T.binEmbedPhi c₁) := by
        rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
        refine ⟨by rw [hp_node]; dsimp; omega, by rw [hp_node]; dsimp; omega,
          Or.inl ⟨rfl, Or.inl ⟨c₁, ?_, rfl⟩⟩⟩
        have hi_eq : (⟨(T.binEmbedNode p).2.val / 2, by rw [hp_node]; dsimp; omega⟩ : Fin k) = i :=
          Fin.ext (by dsimp only; rw [hp_node]; dsimp; omega)
        rw [show (T.binEmbedNode p).1 = w from congrArg Prod.fst hp_node, hi_eq]; exact hi
      have hp1 : T.binEmbedTree.succ p 1 = some p1 := by
        rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
        refine ⟨by rw [hp_node]; dsimp; omega, by rw [hp_node]; dsimp; omega, Or.inr ⟨rfl, ?_⟩⟩
        rw [hp1_node]; exact Prod.ext (congrArg Prod.fst hp_node).symm
          (Fin.ext (by dsimp only; rw [hp_node]))
      have hp1v : T.binEmbedTree.Anc p1 (T.binEmbedPhi v) := by
        rw [binEmbedTree_anc_iff, hp1_node, binEmbedNode_phi]
        exact Or.inr ⟨by dsimp; omega, j, c₂, by dsimp; omega, hj, ha2⟩
      exact Or.inr ⟨p, 0, 1, T.binEmbedPhi c₁, p1, by decide, hp0, hp1,
        (T.binEmbedTree_anc_phi c₁ u).mpr ha1, hp1v⟩

/-! ### Intrinsic zone-label and right-walk API -/

theorem binEmbedTree_label_none (T : KOrderedTree k A n) (idx : Fin T.binEmbedCodes.card) :
    T.binEmbedTree.label idx none ↔ idx = T.binEmbedPhi (T.binEmbedOwner idx) := by
  rw [binEmbedTree_label_iff]
  constructor
  · intro h0
    apply T.binEmbedNode_injective
    rw [binEmbedNode_phi]
    exact Prod.ext rfl (Fin.ext h0)
  · intro h; rw [h, binEmbedSlot_phi]

theorem binEmbedTree_label_some_some (T : KOrderedTree k A n) (v : Fin n) (a : A) :
    T.binEmbedTree.label (T.binEmbedPhi v) (some (some a)) ↔ T.label v a := by
  rw [binEmbedTree_label_iff]
  simp [binEmbedSlot_phi, binEmbedOwner_phi]

/-- Intrinsic same-zone criterion for edges of `T.binEmbedTree`: a child `w` of `y` in direction `d`
belongs to the same zone as `y` iff `d = 1` (spine step) or `y` is NOT marked `some none` (dummy
left leaf). -/
theorem binEmbedTree_succ_owner_eq_iff (T : KOrderedTree k A n)
    {y w : Fin T.binEmbedCodes.card} {d : Fin 2} (h : T.binEmbedTree.succ y d = some w) :
    T.binEmbedOwner w = T.binEmbedOwner y ↔ d = 1 ∨ ¬ T.binEmbedTree.label y (some none) := by
  rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff] at h
  obtain ⟨heven, hlt, ⟨rfl, ⟨c, hsc, rfl⟩ | ⟨hnone, hnw⟩⟩ | ⟨rfl, hnw⟩⟩ := h
  · rw [binEmbedOwner_phi]
    have hlab : T.binEmbedTree.label y (some none) :=
      (T.binEmbedTree_label_iff y (some none)).mpr
        ⟨heven, by change (T.binEmbedNode y).2.val / 2 < k; omega,
          by simp [binEmbedOwner, binEmbedSlot, hsc]⟩
    have hne : c ≠ T.binEmbedOwner y := fun heq => by
      have hsc' : T.succ (T.binEmbedOwner y) ⟨(T.binEmbedNode y).2.val / 2, by omega⟩ = some c :=
        hsc
      rw [← heq] at hsc'
      exact T.acyclic c (Relation.TransGen.single ⟨_, hsc'⟩)
    simp [hne, hlab]
  · have hown : T.binEmbedOwner w = T.binEmbedOwner y := by
      change (T.binEmbedNode w).1 = (T.binEmbedNode y).1; rw [hnw]
    have hnlab : ¬ T.binEmbedTree.label y (some none) := by
      rw [binEmbedTree_label_iff]
      rintro ⟨_, _, hsome⟩
      simp [binEmbedOwner, binEmbedSlot, hnone] at hsome
    simp [hown, hnlab]
  · have hown : T.binEmbedOwner w = T.binEmbedOwner y := by
      change (T.binEmbedNode w).1 = (T.binEmbedNode y).1; rw [hnw]
    simp [hown]

/-- `RightWalk T' m u v` holds iff `v` is reached from `u` by `m` consecutive right-child (`1`)
steps in the binary tree `T'`. -/
@[expose] def RightWalk {B : Type*} {N : ℕ} (T' : KOrderedTree 2 B N) :
    ℕ → Fin N → Fin N → Prop
  | 0, u, v => u = v
  | m + 1, u, v => ∃ w, T'.succ u 1 = some w ∧ RightWalk T' m w v

theorem rightWalk_zero {B : Type*} {N : ℕ} (T' : KOrderedTree 2 B N) (u v : Fin N) :
    RightWalk T' 0 u v ↔ u = v := by rfl

theorem rightWalk_succ {B : Type*} {N : ℕ} (T' : KOrderedTree 2 B N) (m : ℕ) (u v : Fin N) :
    RightWalk T' (m + 1) u v ↔ ∃ w, T'.succ u 1 = some w ∧ RightWalk T' m w v := by rfl

theorem rightWalk_binEmbedPhi (T : KOrderedTree k A n) (u : Fin n) {m : ℕ} (hm : m ≤ k) :
    ∀ s : Fin T.binEmbedCodes.card,
      RightWalk T.binEmbedTree m (T.binEmbedPhi u) s ↔
        T.binEmbedNode s = (u, ⟨2 * m, by omega⟩) := by
  induction m with
  | zero =>
      intro s
      simp only [RightWalk, mul_zero]
      constructor
      · rintro rfl; exact T.binEmbedNode_phi u
      · intro hs; apply T.binEmbedNode_injective; rw [binEmbedNode_phi, hs]
  | succ m ih =>
      intro s
      let mid := T.binEmbedIdx (u, ⟨2 * m, by omega⟩) (Or.inl (by dsimp; omega))
      let nxt := T.binEmbedIdx (u, ⟨2 * (m + 1), by omega⟩) (Or.inl (by dsimp; omega))
      have hmid_node : T.binEmbedNode mid = (u, ⟨2 * m, by omega⟩) := T.binEmbedNode_idx _ _
      have hnxt_node : T.binEmbedNode nxt = (u, ⟨2 * (m + 1), by omega⟩) := T.binEmbedNode_idx _ _
      have hmid_succ : T.binEmbedTree.succ mid 1 = some nxt := by
        rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
        refine ⟨by rw [hmid_node]; dsimp; omega, by rw [hmid_node]; dsimp; omega, Or.inr ⟨rfl, ?_⟩⟩
        rw [hnxt_node]
        exact Prod.ext (congrArg Prod.fst hmid_node).symm
          (Fin.ext (by dsimp only; rw [hmid_node]; dsimp; omega))
      have hwalk_snoc : ∀ (r : ℕ) (a b : Fin T.binEmbedCodes.card),
          RightWalk T.binEmbedTree (r + 1) a b ↔
            ∃ w, RightWalk T.binEmbedTree r a w ∧ T.binEmbedTree.succ w 1 = some b := by
        intro r
        induction r with
        | zero => intro a b; simp [RightWalk]
        | succ r ihr =>
            intro a b
            constructor
            · rintro ⟨w₁, hw1, hrest⟩
              obtain ⟨w₂, hw12, hw2b⟩ := (ihr w₁ b).mp hrest
              exact ⟨w₂, ⟨w₁, hw1, hw12⟩, hw2b⟩
            · rintro ⟨w₂, ⟨w₁, hw1, hw12⟩, hw2b⟩
              exact ⟨w₁, hw1, (ihr w₁ b).mpr ⟨w₂, hw12, hw2b⟩⟩
      rw [hwalk_snoc m]
      constructor
      · rintro ⟨w, hw, hws⟩
        have hwn := (ih (by omega) w).mp hw
        have hwm : w = mid := T.binEmbedNode_injective (hwn.trans hmid_node.symm)
        subst hwm
        have hs_eq := Option.some.inj (hws.symm.trans hmid_succ)
        rw [hs_eq, hnxt_node]
      · intro hs
        refine ⟨mid, (ih (by omega) mid).mpr hmid_node, ?_⟩
        rw [hmid_succ]
        congr 1; apply T.binEmbedNode_injective
        rw [hnxt_node, hs]

/-- Exact characterization of `T.succ u i = some v` inside `T.binEmbedTree`: take `i` right-child
steps from `T.binEmbedPhi u` to reach spine node `s = (u, 2i)`, then one left-child step. -/
theorem binEmbedTree_succ_phi_iff (T : KOrderedTree k A n) (u v : Fin n) (i : Fin k) :
    T.succ u i = some v ↔
      ∃ s : Fin T.binEmbedCodes.card,
        RightWalk T.binEmbedTree i.val (T.binEmbedPhi u) s ∧
        T.binEmbedTree.succ s 0 = some (T.binEmbedPhi v) := by
  let s₀ := T.binEmbedIdx (u, ⟨2 * i.val, by omega⟩) (Or.inl (by dsimp; omega))
  have hs0_node : T.binEmbedNode s₀ = (u, ⟨2 * i.val, by omega⟩) := T.binEmbedNode_idx _ _
  have hs0_walk : RightWalk T.binEmbedTree i.val (T.binEmbedPhi u) s₀ :=
    (T.rightWalk_binEmbedPhi u (le_of_lt i.isLt) s₀).mpr hs0_node
  constructor
  · intro hui
    refine ⟨s₀, hs0_walk, ?_⟩
    rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff]
    refine ⟨by rw [hs0_node]; dsimp; omega, by rw [hs0_node]; dsimp; omega,
      Or.inl ⟨rfl, Or.inl ⟨v, ?_, rfl⟩⟩⟩
    have hi_eq : (⟨(T.binEmbedNode s₀).2.val / 2, by rw [hs0_node]; dsimp; omega⟩ : Fin k) = i :=
      Fin.ext (by dsimp only; rw [hs0_node]; dsimp; omega)
    rw [show (T.binEmbedNode s₀).1 = u from congrArg Prod.fst hs0_node, hi_eq]; exact hui
  · rintro ⟨s, hwalk, hsucc⟩
    have hsn := (T.rightWalk_binEmbedPhi u (le_of_lt i.isLt) s).mp hwalk
    rw [binEmbedTree_succ, binEmbedSucc_eq_some_iff] at hsucc
    obtain ⟨_, _, ⟨_, ⟨c, hsc, hphi⟩ | ⟨_, hnb⟩⟩ | ⟨h01, _⟩⟩ := hsucc
    · have hi_eq : (⟨(T.binEmbedNode s).2.val / 2, by rw [hsn]; dsimp; omega⟩ : Fin k) = i :=
        Fin.ext (by dsimp only; rw [hsn]; dsimp; omega)
      rw [show (T.binEmbedNode s).1 = u from congrArg Prod.fst hsn, hi_eq] at hsc
      rw [hsc, T.binEmbedPhi_strictMono.injective hphi]
    · rw [binEmbedNode_phi] at hnb
      have := congrArg (fun p => p.2.val) hnb; dsimp at this; omega
    · exact absurd h01 (by decide)

theorem binEmbedTree_hasRealChild_iff (T : KOrderedTree k A n) (u : Fin n) (i : Fin k) :
    (T.succ u i).isSome ↔
      ∃ s : Fin T.binEmbedCodes.card,
        RightWalk T.binEmbedTree i.val (T.binEmbedPhi u) s ∧
        T.binEmbedTree.label s (some none) := by
  let s₀ := T.binEmbedIdx (u, ⟨2 * i.val, by omega⟩) (Or.inl (by dsimp; omega))
  have hs0_node : T.binEmbedNode s₀ = (u, ⟨2 * i.val, by omega⟩) := T.binEmbedNode_idx _ _
  have hs0_walk : RightWalk T.binEmbedTree i.val (T.binEmbedPhi u) s₀ :=
    (T.rightWalk_binEmbedPhi u (le_of_lt i.isLt) s₀).mpr hs0_node
  constructor
  · intro hs
    refine ⟨s₀, hs0_walk, ?_⟩
    rw [binEmbedTree_label_iff]
    simp only [binEmbedSlot, binEmbedOwner, hs0_node]
    refine ⟨by omega, by omega, ?_⟩
    have hi_eq : (⟨2 * i.val / 2, by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    rwa [hi_eq]
  · rintro ⟨s, hwalk, hlab⟩
    have hsn := (T.rightWalk_binEmbedPhi u (le_of_lt i.isLt) s).mp hwalk
    obtain ⟨_, hlt, hs⟩ := (T.binEmbedTree_label_iff s (some none)).mp hlab
    have hown : T.binEmbedOwner s = u := congrArg Prod.fst hsn
    have hslot : (T.binEmbedSlot s).val = 2 * i.val := congrArg (fun p => p.2.val) hsn
    have hi_eq : (⟨(T.binEmbedSlot s).val / 2, hlt⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
    rw [hown, hi_eq] at hs
    exact hs

/-- Two `k`-ordered trees with identical ancestor `OrderedStruct`s are equal. -/
theorem eq_of_toAncOrderedStruct_eq {T₁ T₂ : KOrderedTree k A n}
    (h : T₁.toAncOrderedStruct = T₂.toAncOrderedStruct) : T₁ = T₂ := by
  have hst : T₁.toAncStructure = T₂.toAncStructure := by injection h
  have hrel : ∀ {r} (R : TreeAncRel k A r) (xs : Fin r → Fin n),
      T₁.toAncStructure.RelMap R xs ↔ T₂.toAncStructure.RelMap R xs := by
    intro r R xs; rw [hst]
  have hsucc : ∀ u i, T₁.succ u i = T₂.succ u i := by
    intro u i
    cases h1 : T₁.succ u i with
    | none =>
        cases h2 : T₂.succ u i with
        | none => rfl
        | some v =>
            have hv := (hrel (.edge i) (fun j => if j = 0 then u else v)).mpr h2
            change T₁.succ u i = some v at hv
            rw [h1] at hv; cases hv
    | some v =>
        exact ((hrel (.edge i) (fun j => if j = 0 then u else v)).mp h1).symm
  have hlab : ∀ u a, T₁.label u a ↔ T₂.label u a := fun u a =>
    hrel (.label a) (fun _ => u)
  have hroot : T₁.root = T₂.root := by
    by_contra hne
    obtain ⟨u, i, hi⟩ := (T₂.unique_parent T₁.root hne).exists
    exact T₁.root_no_parent u i ((hsucc u i).trans hi)
  exact KOrderedTree.ext (funext fun u => funext fun i => hsucc u i)
    (funext fun u => funext fun a => propext (hlab u a)) hroot

end KOrderedTree

end Papers.arxiv_1704_08705
