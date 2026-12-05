module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
"Reasoning About Bounds in Weighted Transition Systems", arXiv:1703.03346 (v2),
https://arxiv.org/abs/1703.03346 (Logical Methods in Computer Science 14(4:19), 2018,
DOI: 10.23638/LMCS-14(4:19)2018). Original paper copyright (c) 2017-2018 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1703_03346.Completeness

/-!
# Tableau Intervals, Rules, Consistency, and Tableau Witness Trees

This module formalizes the tableau data structures, interval arithmetic, structural rule validity,
and witness subtrees from Section 5 of *Reasoning About Bounds in Weighted Transition Systems*
(Hansen, Larsen, Mardare, and Pedersen, `arXiv:1703.03346v2`).

## Main declarations

- `WeightedModalFormula.LowerEndpoint`, `WeightedModalFormula.UpperEndpoint`,
  `WeightedModalFormula.BoundInterval`, `WeightedModalFormula.BoundInterval.IsConsistent`:
  extended bound intervals $\lbag a, b \rbag$ and interval consistency.
- `WeightedModalFormula.buildIntervalL`, `WeightedModalFormula.buildIntervalM`: `(mod)` interval
  builders $\mathcal{I}^L_i$ and $\mathcal{I}^M_i$.
- `WeightedModalFormula.TableauNode`, `WeightedModalFormula.TableauNode.IsConsistent`: tableau
  nodes $\langle \Gamma, \mathcal{I}^L, \mathcal{I}^M \rangle$ and node consistency
  (Definition 5.3).
- `WeightedModalFormula.strictMinima`, `WeightedModalFormula.dedupModalEquiv`,
  `WeightedModalFormula.modMinimalTargets`: deduplicated minimal elements $\min(\mathcal{L}
  (\Gamma'))$ under semantic entailment.
- `WeightedModalFormula.ModalChild`, `WeightedModalFormula.IsValidModalCover`,
  `WeightedModalFormula.IsValidModalCoverSet`: successor truth-assignment and negative-witness
  specifications for the `(mod)` rule.
- `WeightedModalFormula.Tableau`, `WeightedModalFormula.Tableau.IsValidTableauAux`,
  `WeightedModalFormula.Tableau.IsValidTableau`, `WeightedModalFormula.Tableau.IsTableauFor`:
  tableau derivation trees built from `(∧)`, `(¬∧)`, `(¬¬)`, and `(mod)` (Table 2).
- `WeightedModalFormula.TableauWitness`, `WeightedModalFormula.Tableau.IsSuccessful`: witness
  subtrees and successful tableaux (Definition 5.4).

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v2`) (Section 5):
  - Intervals $\lbag a, b \rbag$, $\min(\mathcal{L}(\Gamma))$, $\uparrow_\Gamma(\varphi)$, and
    Table 2 (Table 2): `BoundInterval`, `strictMinima`, `dedupModalEquiv`, `buildIntervalL`,
    `buildIntervalM`, `ModalChild`, `Tableau`, `Tableau.IsValidTableau`, `Tableau.IsTableauFor`.
  - Definition 5.2 (tableau, modal node, terminal node): `Tableau.isModalRoot`,
    `Tableau.isTerminalRoot`.
  - Definition 5.3: `TableauNode.IsConsistent`.
  - Definition 5.4: `TableauWitness`, `Tableau.IsSuccessful`.

## Formalization notes

- Reflexivity in $\min(\Gamma)$ (`paper.tex` line 1617): `strictMinima` uses strict minimality
  ($\varphi_j \le \varphi_i \implies \varphi_i \le \varphi_j$) on $\mathcal{L}(\Gamma)$ rather
  than the irreflexive-looking comprehension $\{\varphi_i \in \Gamma \mid \nexists \varphi_j \in
  \Gamma, \varphi_j \le \varphi_i\}$ which is identically empty.
- Modal rule (`paper.tex` Table 2): each `(mod)` child specifies a complete minterm over
  $\Sigma_{\mathrm{mod}}(\Gamma)$ together with witnessed negative bounds (`ModalChild`), ensuring
  every triggered negative modality is witnessed by at least one successor while remaining
  compatible with all positive bounds. See `TableauExamples.lean` for formal counterexamples.
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedModalFormula

/-! ### Extended Bound Intervals and Node Consistency -/

section IntervalsAndNodes

/-- Lower endpoint of a tableau bound interval (`-∞` or `a ∈ ℝ≥0`). -/
inductive LowerEndpoint where
  /-- Negative infinity `-∞` (always open on the left). -/
  | negInf : LowerEndpoint
  /-- Nonnegative real endpoint `a ∈ ℝ≥0` (`closed = true` for `[` and `false` for `(`). -/
  | finite (val : NNReal) (closed : Bool) : LowerEndpoint

/-- Upper endpoint of a tableau bound interval (`+∞` or `b ∈ ℝ≥0`). -/
inductive UpperEndpoint where
  /-- Positive infinity `+∞` (always open on the right). -/
  | posInf : UpperEndpoint
  /-- Nonnegative real endpoint `b ∈ ℝ≥0` (`closed = true` for `]` and `false` for `)`). -/
  | finite (val : NNReal) (closed : Bool) : UpperEndpoint

/-- Extended interval $\lbag a, b \rbag$ used in tableau nodes $\langle \Gamma, \mathcal{I}^L,
\mathcal{I}^M \rangle$. -/
structure BoundInterval where
  /-- Left endpoint (`-∞` or `a ∈ ℝ≥0` with bracket flag). -/
  lower : LowerEndpoint
  /-- Right endpoint (`+∞` or `b ∈ ℝ≥0` with bracket flag). -/
  upper : UpperEndpoint

namespace BoundInterval

/-- Closed point interval `[0, 0]` used at the root of a tableau. -/
@[expose] def zeroClosed : BoundInterval :=
  ⟨.finite 0 true, .finite 0 true⟩

@[simp, grind =] lemma lower_zeroClosed : zeroClosed.lower = .finite 0 true := rfl
@[simp, grind =] lemma upper_zeroClosed : zeroClosed.upper = .finite 0 true := rfl

/-- Extended interval consistency: `a < b`, or `a = b` and both brackets are closed `[a, b]`. -/
@[expose] def IsConsistent (I : BoundInterval) : Prop :=
  match I.lower, I.upper with
  | .negInf, _ => True
  | _, .posInf => True
  | .finite a lc, .finite b uc => a < b ∨ (a = b ∧ lc = true ∧ uc = true)

lemma isConsistent_iff (I : BoundInterval) :
    I.IsConsistent ↔
      match I.lower, I.upper with
      | .negInf, _ => True
      | _, .posInf => True
      | .finite a lc, .finite b uc => a < b ∨ (a = b ∧ lc = true ∧ uc = true) :=
  Iff.rfl

@[simp] lemma isConsistent_finite (a b : NNReal) (lc uc : Bool) :
    (⟨.finite a lc, .finite b uc⟩ : BoundInterval).IsConsistent ↔
      a < b ∨ (a = b ∧ lc = true ∧ uc = true) :=
  Iff.rfl

@[simp] lemma isConsistent_posInf (l : LowerEndpoint) :
    (⟨l, .posInf⟩ : BoundInterval).IsConsistent ↔ True := by
  cases l <;> exact Iff.rfl

@[simp] lemma isConsistent_negInf (u : UpperEndpoint) :
    (⟨.negInf, u⟩ : BoundInterval).IsConsistent ↔ True :=
  Iff.rfl

lemma isConsistent_zeroClosed : zeroClosed.IsConsistent :=
  Or.inr ⟨rfl, rfl, rfl⟩

/-- Finite lower bound `a_i` of an extended interval (`0` on `-∞`). -/
@[expose] def lowerVal (I : BoundInterval) : NNReal :=
  match I.lower with
  | .negInf => 0
  | .finite a _ => a

@[simp, grind =] lemma lowerVal_negInf (u : UpperEndpoint) :
    (⟨.negInf, u⟩ : BoundInterval).lowerVal = 0 := rfl

@[simp, grind =] lemma lowerVal_finite (a : NNReal) (lc : Bool) (u : UpperEndpoint) :
    (⟨.finite a lc, u⟩ : BoundInterval).lowerVal = a := rfl

/-- Witness upper transition weight `y_i` associated with `(IL, IM)`
(`max {a_i, (d_i - c_i)/2 + c_i}` when `d_i ≠ ∞`, and `max {a_i, c_i + 1}` when `d_i = ∞`). -/
@[expose] noncomputable def algUpperWeight (IL IM : BoundInterval) : NNReal :=
  let a := IL.lowerVal
  let c := IM.lowerVal
  match IM.upper with
  | .posInf => max a (c + 1)
  | .finite d _ => max a ((d - c) / 2 + c)

lemma algUpperWeight_def (IL IM : BoundInterval) :
    algUpperWeight IL IM =
      match IM.upper with
      | .posInf => max IL.lowerVal (IM.lowerVal + 1)
      | .finite d _ => max IL.lowerVal ((d - IM.lowerVal) / 2 + IM.lowerVal) :=
  rfl

lemma lowerVal_le_algUpperWeight (IL IM : BoundInterval) :
    IL.lowerVal ≤ algUpperWeight IL IM := by
  unfold algUpperWeight
  cases IM.upper <;> exact le_max_left _ _

/-- Whether all finite endpoints of `I` are nonnegative rational numbers. -/
@[expose] def IsRational (I : BoundInterval) : Prop :=
  (∀ a lc, I.lower = .finite a lc → ∃ q : NNRat, (q : NNReal) = a) ∧
  (∀ b uc, I.upper = .finite b uc → ∃ q : NNRat, (q : NNReal) = b)

lemma isRational_zeroClosed : zeroClosed.IsRational :=
  ⟨fun _ _ h ↦ by cases h; exact ⟨0, by simp⟩, fun _ _ h ↦ by cases h; exact ⟨0, by simp⟩⟩

lemma exists_rat_lowerVal {I : BoundInterval} (hI : I.IsRational) :
    ∃ q : NNRat, (q : NNReal) = I.lowerVal := by
  cases hl : I.lower with
  | negInf => exact ⟨0, by simp [lowerVal, hl]⟩
  | finite a lc =>
    obtain ⟨q, rfl⟩ := hI.1 a lc hl
    exact ⟨q, by simp [lowerVal, hl]⟩

lemma exists_rat_algUpperWeight {IL IM : BoundInterval}
    (hL : IL.IsRational) (hM : IM.IsRational) :
    ∃ q : NNRat, (q : NNReal) = algUpperWeight IL IM := by
  obtain ⟨qa, hqa⟩ := exists_rat_lowerVal hL
  obtain ⟨qc, hqc⟩ := exists_rat_lowerVal hM
  cases hu : IM.upper with
  | posInf =>
    refine ⟨max qa (qc + 1), ?_⟩
    rw [algUpperWeight_def, hu, ← hqa, ← hqc]
    push_cast
    rfl
  | finite d uc =>
    obtain ⟨qd, hqd⟩ := hM.2 d uc hu
    refine ⟨max qa ((qd - qc) / 2 + qc), ?_⟩
    rw [algUpperWeight_def, hu, ← hqa, ← hqc, ← hqd]
    by_cases hcd : qc ≤ qd
    · have hcd' : ((qc : NNReal) : NNReal) ≤ (qd : NNReal) := NNRat.cast_le.mpr hcd
      have hsub : ((qd - qc : NNRat) : NNReal) = (qd : NNReal) - (qc : NNReal) := by
        rw [← NNReal.coe_inj, NNReal.coe_sub hcd']
        change (((qd - qc : NNRat) : ℚ) : ℝ) = ((qd : ℚ) : ℝ) - ((qc : ℚ) : ℝ)
        rw [NNRat.coe_sub hcd]
        push_cast
        rfl
      simp [hsub]
    · have hdc : qd ≤ qc := le_of_not_ge hcd
      have hsub1 : qd - qc = 0 := tsub_eq_zero_of_le hdc
      have hsub2 : (qd : NNReal) - (qc : NNReal) = 0 :=
        tsub_eq_zero_of_le (NNRat.cast_le.mpr hdc)
      simp [hsub1, hsub2]

end BoundInterval

/-- Construct lower-bound constraint interval $\mathcal{I}^L_i$ from finite sets $\mathbb{L}^+_i$
and $\mathbb{L}^-_i$. -/
@[expose] noncomputable def buildIntervalL (Lpos Lneg : Finset NNRat) : BoundInterval :=
  let low : LowerEndpoint :=
    if hpos : Lpos.Nonempty then .finite (Lpos.max' hpos : NNReal) true
    else .finite 0 true
  let up : UpperEndpoint :=
    if hneg : Lneg.Nonempty then .finite (Lneg.min' hneg : NNReal) false
    else .posInf
  ⟨low, up⟩

/-- Construct upper-bound constraint interval $\mathcal{I}^M_i$ from finite sets $\mathbb{M}^+_i$
and $\mathbb{M}^-_i$. -/
@[expose] noncomputable def buildIntervalM (Mpos Mneg : Finset NNRat) : BoundInterval :=
  let low : LowerEndpoint :=
    if hneg : Mneg.Nonempty then .finite (Mneg.max' hneg : NNReal) false
    else .finite 0 true
  let up : UpperEndpoint :=
    if hpos : Mpos.Nonempty then .finite (Mpos.min' hpos : NNReal) true
    else .posInf
  ⟨low, up⟩

lemma buildIntervalL_def (Lpos Lneg : Finset NNRat) :
    buildIntervalL Lpos Lneg =
      ⟨if hpos : Lpos.Nonempty then .finite (Lpos.max' hpos : NNReal) true else .finite 0 true,
        if hneg : Lneg.Nonempty then .finite (Lneg.min' hneg : NNReal) false else .posInf⟩ :=
  rfl

lemma buildIntervalM_def (Mpos Mneg : Finset NNRat) :
    buildIntervalM Mpos Mneg =
      ⟨if hneg : Mneg.Nonempty then .finite (Mneg.max' hneg : NNReal) false else .finite 0 true,
        if hpos : Mpos.Nonempty then .finite (Mpos.min' hpos : NNReal) true else .posInf⟩ :=
  rfl

lemma isRational_buildIntervalL (Lpos Lneg : Finset NNRat) :
    (buildIntervalL Lpos Lneg).IsRational := by
  constructor
  · intro a lc h
    unfold buildIntervalL at h
    dsimp only at h
    split_ifs at h with hp <;> cases h
    · exact ⟨Lpos.max' hp, rfl⟩
    · exact ⟨0, by simp⟩
  · intro b uc h
    unfold buildIntervalL at h
    dsimp only at h
    split_ifs at h with hn
    cases h
    exact ⟨Lneg.min' hn, rfl⟩

lemma isRational_buildIntervalM (Mpos Mneg : Finset NNRat) :
    (buildIntervalM Mpos Mneg).IsRational := by
  constructor
  · intro a lc h
    unfold buildIntervalM at h
    dsimp only at h
    split_ifs at h with hn <;> cases h
    · exact ⟨Mneg.max' hn, rfl⟩
    · exact ⟨0, by simp⟩
  · intro b uc h
    unfold buildIntervalM at h
    dsimp only at h
    split_ifs at h with hp
    cases h
    exact ⟨Mpos.min' hp, rfl⟩

/-- A tableau node $m = \langle \Gamma, \mathcal{I}^L, \mathcal{I}^M \rangle$. -/
structure TableauNode (AP : Type*) where
  /-- Finite set of formulae $\Gamma$. -/
  formulas : Finset (WeightedModalFormula AP)
  /-- Lower-bound weight constraint interval $\mathcal{I}^L$. -/
  intervalL : BoundInterval
  /-- Upper-bound weight constraint interval $\mathcal{I}^M$. -/
  intervalM : BoundInterval

namespace TableauNode

/-- Root node $\langle \{\varphi\}, [0, 0], [0, 0] \rangle$ of a tableau for $\varphi$. -/
@[expose] def rootNode {AP : Type*} (φ : WeightedModalFormula AP) : TableauNode AP :=
  ⟨{φ}, BoundInterval.zeroClosed, BoundInterval.zeroClosed⟩

/-- Compatibility of the lower bound $a$ of $\mathcal{I}^L$ with the upper bound $d$ of
$\mathcal{I}^M$: either $a < d$, or $a = d$ with $\lbag_1 = [$ and $\rbag_2 = ]$. -/
@[expose] def BoundsCompatible (IL IM : BoundInterval) : Prop :=
  match IL.lower, IM.upper with
  | .negInf, _ => True
  | _, .posInf => True
  | .finite a lc, .finite d uc => a < d ∨ (a = d ∧ lc = true ∧ uc = true)

lemma boundsCompatible_iff (IL IM : BoundInterval) :
    BoundsCompatible IL IM ↔
      match IL.lower, IM.upper with
      | .negInf, _ => True
      | _, .posInf => True
      | .finite a lc, .finite d uc => a < d ∨ (a = d ∧ lc = true ∧ uc = true) :=
  Iff.rfl

@[simp] lemma boundsCompatible_posInf (IL : BoundInterval) (l : LowerEndpoint) :
    BoundsCompatible IL ⟨l, .posInf⟩ ↔ True := by
  unfold BoundsCompatible
  cases IL.lower <;> exact Iff.rfl

/-- Consistency of a tableau node: no atomic proposition $p$ has both $p \in \Gamma$ and
$\neg p \in \Gamma$, both intervals $\mathcal{I}^L$ and $\mathcal{I}^M$ are consistent, and the
lower endpoint of $\mathcal{I}^L$ is compatible with the upper endpoint of $\mathcal{I}^M$. -/
@[expose] def IsConsistent {AP : Type*} (m : TableauNode AP) : Prop :=
  (∀ p : AP, ¬ (.atom p ∈ m.formulas ∧ .neg (.atom p) ∈ m.formulas)) ∧
  m.intervalL.IsConsistent ∧
  m.intervalM.IsConsistent ∧
  BoundsCompatible m.intervalL m.intervalM

lemma isConsistent_iff {AP : Type*} (m : TableauNode AP) :
    m.IsConsistent ↔
      (∀ p : AP, ¬ (.atom p ∈ m.formulas ∧ .neg (.atom p) ∈ m.formulas)) ∧
      m.intervalL.IsConsistent ∧
      m.intervalM.IsConsistent ∧
      BoundsCompatible m.intervalL m.intervalM :=
  Iff.rfl

@[simp, grind =] lemma rootNode_formulas {AP : Type*} (φ : WeightedModalFormula AP) :
    (rootNode φ).formulas = {φ} := rfl

@[simp, grind =] lemma rootNode_intervalL {AP : Type*} (φ : WeightedModalFormula AP) :
    (rootNode φ).intervalL = BoundInterval.zeroClosed := rfl

@[simp, grind =] lemma rootNode_intervalM {AP : Type*} (φ : WeightedModalFormula AP) :
    (rootNode φ).intervalM = BoundInterval.zeroClosed := rfl

lemma boundsCompatible_zeroClosed :
    BoundsCompatible BoundInterval.zeroClosed BoundInterval.zeroClosed :=
  Or.inr ⟨rfl, rfl, rfl⟩

end TableauNode

section IntervalBounds

lemma isConsistent_buildIntervalL_iff {Lpos Lneg : Finset NNRat} :
    (buildIntervalL Lpos Lneg).IsConsistent ↔
      ∀ b ∈ Lneg, (buildIntervalL Lpos Lneg).lowerVal < (b : NNReal) := by
  by_cases hneg : Lneg.Nonempty
  · by_cases hpos : Lpos.Nonempty
    · simp only [buildIntervalL, BoundInterval.IsConsistent, BoundInterval.lowerVal, hneg, hpos,
        ↓reduceDIte, Bool.false_eq_true, and_false, or_false]
      exact ⟨fun h b hb ↦ lt_of_lt_of_le h (NNRat.cast_le.mpr (Finset.min'_le _ _ hb)),
        fun h ↦ h _ (Finset.min'_mem _ hneg)⟩
    · simp only [buildIntervalL, BoundInterval.IsConsistent, BoundInterval.lowerVal, hneg, hpos,
        ↓reduceDIte, Bool.false_eq_true, and_false, or_false]
      exact ⟨fun h b hb ↦ lt_of_lt_of_le h (NNRat.cast_le.mpr (Finset.min'_le _ _ hb)),
        fun h ↦ h _ (Finset.min'_mem _ hneg)⟩
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hneg
    simp only [buildIntervalL, BoundInterval.IsConsistent, hemp, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, iff_true]
    split_ifs <;> trivial

lemma isConsistent_buildIntervalM_iff {Mpos Mneg : Finset NNRat} :
    (buildIntervalM Mpos Mneg).IsConsistent ↔
      ∀ (a : NNRat) (_ : a ∈ Mneg) (b : NNRat) (_ : b ∈ Mpos), (a : NNReal) < (b : NNReal) := by
  by_cases hneg : Mneg.Nonempty <;> by_cases hpos : Mpos.Nonempty
  · simp only [buildIntervalM, BoundInterval.IsConsistent, hneg, hpos, ↓reduceDIte,
      Bool.false_eq_true, false_and, and_false, or_false]
    exact ⟨fun h a ha b hb ↦ lt_of_le_of_lt (NNRat.cast_le.mpr (Finset.le_max' _ _ ha))
        (lt_of_lt_of_le h (NNRat.cast_le.mpr (Finset.min'_le _ _ hb))),
      fun h ↦ h _ (Finset.max'_mem _ hneg) _ (Finset.min'_mem _ hpos)⟩
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hpos
    simp [buildIntervalM, BoundInterval.IsConsistent, hneg, hemp]
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hneg
    simp only [buildIntervalM, BoundInterval.IsConsistent, hemp, hpos, ↓reduceDIte,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    rcases lt_or_eq_of_le (zero_le : (0 : NNReal) ≤ (Mpos.min' hpos : NNReal)) with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, rfl, rfl⟩
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hneg
    simp only [buildIntervalM, BoundInterval.IsConsistent, hemp, Finset.notMem_empty,
      IsEmpty.forall_iff, implies_true, iff_true]
    split_ifs <;> trivial

lemma boundsCompatible_buildInterval_iff {Lpos Lneg Mpos Mneg : Finset NNRat} :
    TableauNode.BoundsCompatible (buildIntervalL Lpos Lneg) (buildIntervalM Mpos Mneg) ↔
      ∀ b ∈ Mpos, (buildIntervalL Lpos Lneg).lowerVal ≤ (b : NNReal) := by
  by_cases hMpos : Mpos.Nonempty
  · by_cases hLpos : Lpos.Nonempty
    · simp only [buildIntervalL, buildIntervalM, TableauNode.BoundsCompatible,
        BoundInterval.lowerVal, hMpos, hLpos, ↓reduceDIte]
      constructor
      · intro h b hb
        have hmin : ((Lpos.max' hLpos : NNRat) : NNReal) ≤ ((Mpos.min' hMpos : NNRat) : NNReal) :=
          h.elim le_of_lt (fun ⟨heq, _⟩ ↦ heq.le)
        exact hmin.trans (NNRat.cast_le.mpr (Finset.min'_le _ _ hb))
      · intro h
        rcases lt_or_eq_of_le (h _ (Finset.min'_mem _ hMpos)) with hlt | heq
        · exact Or.inl hlt
        · exact Or.inr ⟨heq, trivial, trivial⟩
    · simp only [buildIntervalL, buildIntervalM, TableauNode.BoundsCompatible,
        BoundInterval.lowerVal, hMpos, hLpos, ↓reduceDIte, zero_le, implies_true, iff_true]
      rcases lt_or_eq_of_le (zero_le : (0 : NNReal) ≤ (Mpos.min' hMpos : NNReal)) with hlt | heq
      · exact Or.inl hlt
      · exact Or.inr ⟨heq, trivial, trivial⟩
  · have hemp := Finset.not_nonempty_iff_eq_empty.mp hMpos
    simp only [buildIntervalL, buildIntervalM, TableauNode.BoundsCompatible, hemp,
      Finset.notMem_empty, IsEmpty.forall_iff, implies_true, iff_true]
    split_ifs <;> trivial

lemma lowerVal_buildIntervalL_eq {Lpos Lneg : Finset NNRat} :
    (buildIntervalL Lpos Lneg).lowerVal =
      if h : Lpos.Nonempty then (Lpos.max' h : NNReal) else 0 := by
  unfold buildIntervalL BoundInterval.lowerVal
  split_ifs <;> rfl

lemma le_lowerVal_buildIntervalL {Lpos Lneg : Finset NNRat} {r : NNRat} (hr : r ∈ Lpos) :
    (r : NNReal) ≤ (buildIntervalL Lpos Lneg).lowerVal := by
  have hpos : Lpos.Nonempty := ⟨r, hr⟩
  unfold buildIntervalL BoundInterval.lowerVal
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  exact NNRat.cast_le.mpr (Finset.le_max' _ _ hr)

lemma lowerVal_buildIntervalL_lt_of_consistent {Lpos Lneg : Finset NNRat} {r : NNRat}
    (hr : r ∈ Lneg) (hcons : (buildIntervalL Lpos Lneg).IsConsistent) :
    (buildIntervalL Lpos Lneg).lowerVal < (r : NNReal) := by
  have hneg : Lneg.Nonempty := ⟨r, hr⟩
  have hmin_le : ((Lneg.min' hneg : NNRat) : NNReal) ≤ (r : NNReal) :=
    NNRat.cast_le.mpr (Finset.min'_le _ _ hr)
  unfold buildIntervalL BoundInterval.IsConsistent at hcons
  unfold buildIntervalL BoundInterval.lowerVal
  rw [dite_eq_left_of_eq_true (eq_true hneg)] at hcons
  by_cases hpos : Lpos.Nonempty
  · rw [dite_eq_left_of_eq_true (eq_true hpos)] at hcons ⊢
    rcases hcons with hlt | ⟨-, -, huc⟩
    · exact lt_of_lt_of_le hlt hmin_le
    · cases huc
  · rw [dite_eq_right_of_eq_false (eq_false hpos)] at hcons ⊢
    rcases hcons with hlt | ⟨-, -, huc⟩
    · exact lt_of_lt_of_le hlt hmin_le
    · cases huc

lemma algUpperWeight_buildIntervalM_le_of_compatible {Lpos Lneg Mpos Mneg : Finset NNRat}
    {r : NNRat} (hr : r ∈ Mpos)
    (hIM : (buildIntervalM Mpos Mneg).IsConsistent)
    (hcomp : TableauNode.BoundsCompatible (buildIntervalL Lpos Lneg)
      (buildIntervalM Mpos Mneg)) :
    BoundInterval.algUpperWeight (buildIntervalL Lpos Lneg) (buildIntervalM Mpos Mneg) ≤
      (r : NNReal) := by
  have hpos : Mpos.Nonempty := ⟨r, hr⟩
  have hd_le_r : ((Mpos.min' hpos : NNRat) : NNReal) ≤ (r : NNReal) :=
    NNRat.cast_le.mpr (Finset.min'_le _ _ hr)
  let d : NNReal := (Mpos.min' hpos : NNReal)
  have ha_le_d : (buildIntervalL Lpos Lneg).lowerVal ≤ d := by
    unfold buildIntervalL buildIntervalM TableauNode.BoundsCompatible at hcomp
    unfold buildIntervalL BoundInterval.lowerVal
    rw [dite_eq_left_of_eq_true (eq_true hpos)] at hcomp
    by_cases hLp : Lpos.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hLp)] at hcomp ⊢
      rcases hcomp with hlt | ⟨heq, -⟩
      · exact hlt.le
      · exact heq.le
    · rw [dite_eq_right_of_eq_false (eq_false hLp)] at hcomp ⊢
      exact zero_le
  have hc_le_d : (buildIntervalM Mpos Mneg).lowerVal ≤ d := by
    unfold buildIntervalM BoundInterval.IsConsistent at hIM
    unfold buildIntervalM BoundInterval.lowerVal
    rw [dite_eq_left_of_eq_true (eq_true hpos)] at hIM
    by_cases hMn : Mneg.Nonempty
    · rw [dite_eq_left_of_eq_true (eq_true hMn)] at hIM ⊢
      rcases hIM with hlt | ⟨_, hlc, -⟩
      · exact hlt.le
      · cases hlc
    · rw [dite_eq_right_of_eq_false (eq_false hMn)] at hIM ⊢
      exact zero_le
  have hmid_le_d : (d - (buildIntervalM Mpos Mneg).lowerVal) / 2 +
      (buildIntervalM Mpos Mneg).lowerVal ≤ d := by
    rw [← NNReal.coe_le_coe]
    push_cast [NNReal.coe_sub hc_le_d]
    have hcr : ((buildIntervalM Mpos Mneg).lowerVal : ℝ) ≤ (d : ℝ) := hc_le_d
    linarith
  have halg_eq : BoundInterval.algUpperWeight (buildIntervalL Lpos Lneg)
      (buildIntervalM Mpos Mneg) =
      max (buildIntervalL Lpos Lneg).lowerVal
        ((d - (buildIntervalM Mpos Mneg).lowerVal) / 2 +
          (buildIntervalM Mpos Mneg).lowerVal) := by
    unfold BoundInterval.algUpperWeight buildIntervalM
    rw [dite_eq_left_of_eq_true (eq_true hpos)]
  rw [halg_eq]
  exact (max_le ha_le_d hmid_le_d).trans hd_le_r

lemma lt_algUpperWeight_buildIntervalM_of_consistent {Lpos Lneg Mpos Mneg : Finset NNRat}
    {r : NNRat} (hr : r ∈ Mneg)
    (hIM : (buildIntervalM Mpos Mneg).IsConsistent) :
    (r : NNReal) <
      BoundInterval.algUpperWeight (buildIntervalL Lpos Lneg) (buildIntervalM Mpos Mneg) := by
  have hneg : Mneg.Nonempty := ⟨r, hr⟩
  let c : NNReal := (Mneg.max' hneg : NNReal)
  have hr_le_c : (r : NNReal) ≤ c := NNRat.cast_le.mpr (Finset.le_max' _ _ hr)
  have hlow_eq : (buildIntervalM Mpos Mneg).lowerVal = c := by
    unfold buildIntervalM BoundInterval.lowerVal
    rw [dite_eq_left_of_eq_true (eq_true hneg)]
  by_cases hpos : Mpos.Nonempty
  · let d : NNReal := (Mpos.min' hpos : NNReal)
    have hc_lt_d : c < d := by
      unfold buildIntervalM BoundInterval.IsConsistent at hIM
      rw [dite_eq_left_of_eq_true (eq_true hneg), dite_eq_left_of_eq_true (eq_true hpos)] at hIM
      rcases hIM with hlt | ⟨-, hlc, -⟩
      · exact hlt
      · cases hlc
    have halg_eq : BoundInterval.algUpperWeight (buildIntervalL Lpos Lneg)
        (buildIntervalM Mpos Mneg) =
        max (buildIntervalL Lpos Lneg).lowerVal ((d - c) / 2 + c) := by
      unfold BoundInterval.algUpperWeight
      rw [hlow_eq]
      unfold buildIntervalM
      rw [dite_eq_left_of_eq_true (eq_true hpos)]
    rw [halg_eq]
    have hc_lt_mid : c < (d - c) / 2 + c := by
      rw [← NNReal.coe_lt_coe]
      push_cast [NNReal.coe_sub hc_lt_d.le]
      have hlt_r : (c : ℝ) < (d : ℝ) := hc_lt_d
      linarith
    exact lt_of_le_of_lt hr_le_c (lt_of_lt_of_le hc_lt_mid (le_max_right _ _))
  · have halg_eq : BoundInterval.algUpperWeight (buildIntervalL Lpos Lneg)
        (buildIntervalM Mpos Mneg) =
        max (buildIntervalL Lpos Lneg).lowerVal (c + 1) := by
      unfold BoundInterval.algUpperWeight
      rw [hlow_eq]
      unfold buildIntervalM
      rw [dite_eq_right_of_eq_false (eq_false hpos)]
    rw [halg_eq]
    have hc_lt : c < c + 1 := lt_add_of_pos_right c one_pos
    exact lt_of_le_of_lt hr_le_c (lt_of_lt_of_le hc_lt (le_max_right _ _))

end IntervalBounds

end IntervalsAndNodes

/-! ### Semantic Preorder, Minimal Elements, and `(mod)` Children -/

section ModalChildren

/-- Semantic entailment preorder $\varphi \le \psi \iff \models \varphi \to \psi$ over state types
in the same universe as `AP`. -/
@[expose] def FormulaEntails.{v} {AP : Type v} (φ ψ : WeightedModalFormula AP) : Prop :=
  IsValid.{v, v} (imp φ ψ)

lemma formulaEntails_iff.{v} {AP : Type v} (φ ψ : WeightedModalFormula AP) :
    FormulaEntails φ ψ ↔ IsValid.{v, v} (imp φ ψ) :=
  Iff.rfl

lemma formulaEntails_refl.{v} {AP : Type v} (φ : WeightedModalFormula AP) :
    FormulaEntails φ φ :=
  fun _ _ _ ↦ satisfies_imp.mpr id

lemma formulaEntails_trans.{v} {AP : Type v} {φ ψ χ : WeightedModalFormula AP}
    (h₁ : FormulaEntails φ ψ) (h₂ : FormulaEntails ψ χ) : FormulaEntails φ χ :=
  fun S M s ↦ satisfies_imp.mpr fun hφ ↦
    (satisfies_imp.mp (h₂ S M s)) ((satisfies_imp.mp (h₁ S M s)) hφ)

lemma formulaEntails_iff_provable.{v} {AP : Type v} [Nonempty AP]
    (φ ψ : WeightedModalFormula AP) :
    FormulaEntails φ ψ ↔ Provable (imp φ ψ) :=
  (provable_iff_isValid.{0, v} (imp φ ψ)).symm

/-- Semantic equivalence $\models \varphi \leftrightarrow \psi$. -/
@[expose] def FormulaEquiv.{v} {AP : Type v} (φ ψ : WeightedModalFormula AP) : Prop :=
  FormulaEntails φ ψ ∧ FormulaEntails ψ φ

lemma formulaEquiv_iff.{v} {AP : Type v} (φ ψ : WeightedModalFormula AP) :
    FormulaEquiv φ ψ ↔ FormulaEntails φ ψ ∧ FormulaEntails ψ φ :=
  Iff.rfl

lemma formulaEquiv_refl.{v} {AP : Type v} (φ : WeightedModalFormula AP) :
    FormulaEquiv φ φ :=
  ⟨formulaEntails_refl φ, formulaEntails_refl φ⟩

lemma formulaEquiv_trans.{v} {AP : Type v} {φ ψ χ : WeightedModalFormula AP}
    (h₁ : FormulaEquiv φ ψ) (h₂ : FormulaEquiv ψ χ) : FormulaEquiv φ χ :=
  ⟨formulaEntails_trans h₁.1 h₂.1, formulaEntails_trans h₂.2 h₁.2⟩

/-- Deduplication $\mathcal{L}(\Gamma)$ of a list of formulae up to `FormulaEquiv`. -/
@[expose] noncomputable def dedupModalEquiv.{v} {AP : Type v} :
    List (WeightedModalFormula AP) → List (WeightedModalFormula AP)
  | [] => []
  | φ :: rest =>
    φ :: (dedupModalEquiv rest).filter
      (fun ψ ↦ @decide (¬ FormulaEquiv φ ψ) (Classical.propDecidable _))

@[simp] lemma dedupModalEquiv_nil.{v} {AP : Type v} :
    (dedupModalEquiv ([] : List (WeightedModalFormula AP))) = [] := rfl

lemma dedupModalEquiv_cons.{v} {AP : Type v}
    (φ : WeightedModalFormula AP) (rest : List (WeightedModalFormula AP)) :
    dedupModalEquiv (φ :: rest) =
      φ :: (dedupModalEquiv rest).filter
        (fun ψ ↦ @decide (¬ FormulaEquiv φ ψ) (Classical.propDecidable _)) := rfl

lemma dedupModalEquiv_cons_of_forall.{v} {AP : Type v}
    {φ : WeightedModalFormula AP} {rest : List (WeightedModalFormula AP)}
    (h : ∀ ψ ∈ dedupModalEquiv rest, ¬ FormulaEquiv φ ψ) :
    dedupModalEquiv (φ :: rest) = φ :: dedupModalEquiv rest := by
  rw [dedupModalEquiv_cons]
  congr 1
  exact List.filter_eq_self.mpr fun ψ hψ ↦ by simp [h ψ hψ]

/-- Minimal elements $\min(\Delta)$ of a list of formulae under strict semantic entailment
($\varphi \in \Delta$ such that every $\psi \in \Delta$ with $\psi \le \varphi$ also satisfies
$\varphi \le \psi$). -/
@[expose] noncomputable def strictMinima.{v} {AP : Type v}
    (Δ : List (WeightedModalFormula AP)) : List (WeightedModalFormula AP) :=
  by
    classical
    exact Δ.filter fun φ ↦ ∀ ψ ∈ Δ, FormulaEntails ψ φ → FormulaEntails φ ψ

lemma mem_strictMinima_iff.{v} {AP : Type v}
    {Δ : List (WeightedModalFormula AP)} {φ : WeightedModalFormula AP} :
    φ ∈ strictMinima Δ ↔ φ ∈ Δ ∧ ∀ ψ ∈ Δ, FormulaEntails ψ φ → FormulaEntails φ ψ := by
  classical
  simp [strictMinima]

/-- Deduplicated minimal elements $\min(\mathcal{L}(\Gamma'))$ under semantic entailment. -/
@[expose] noncomputable def modMinimalTargets.{v} {AP : Type v}
    (Γ' : List (WeightedModalFormula AP)) : List (WeightedModalFormula AP) :=
  strictMinima (dedupModalEquiv Γ')

lemma modMinimalTargets_def.{v} {AP : Type v} (Γ' : List (WeightedModalFormula AP)) :
    modMinimalTargets Γ' = strictMinima (dedupModalEquiv Γ') := rfl

/-- Predicate asserting that `φ` is a positive modal formula (`L_r ψ` or `M_r ψ`). -/
@[expose] def IsPosModal {AP : Type*} : WeightedModalFormula AP → Prop
  | .L _ _ => True
  | .M _ _ => True
  | _ => False

lemma isPosModal_iff {AP : Type*} (φ : WeightedModalFormula AP) :
    IsPosModal φ ↔ (∃ r ψ, φ = .L r ψ) ∨ (∃ r ψ, φ = .M r ψ) := by
  cases φ with
  | L r ψ => exact ⟨fun _ ↦ Or.inl ⟨r, ψ, rfl⟩, fun _ ↦ trivial⟩
  | M r ψ => exact ⟨fun _ ↦ Or.inr ⟨r, ψ, rfl⟩, fun _ ↦ trivial⟩
  | _ => simp [IsPosModal]

@[simp] lemma not_isPosModal_atom {AP : Type*} (p : AP) :
    ¬ IsPosModal (.atom p) := id
@[simp] lemma not_isPosModal_neg {AP : Type*} (φ : WeightedModalFormula AP) :
    ¬ IsPosModal (.neg φ) := id
@[simp] lemma not_isPosModal_and {AP : Type*} (φ ψ : WeightedModalFormula AP) :
    ¬ IsPosModal (.and φ ψ) := id
@[simp] lemma isPosModal_L {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    IsPosModal (.L r φ) := trivial
@[simp] lemma isPosModal_M {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    IsPosModal (.M r φ) := trivial

/-- Predicate asserting that `φ` is a negative modal formula (`¬ L_r ψ` or `¬ M_r ψ`). -/
@[expose] def IsNegModal {AP : Type*} : WeightedModalFormula AP → Prop
  | .neg (.L _ _) => True
  | .neg (.M _ _) => True
  | _ => False

lemma isNegModal_iff {AP : Type*} (φ : WeightedModalFormula AP) :
    IsNegModal φ ↔ (∃ r ψ, φ = .neg (.L r ψ)) ∨ (∃ r ψ, φ = .neg (.M r ψ)) := by
  cases φ with
  | neg ψ =>
    cases ψ with
    | L r χ => exact ⟨fun _ ↦ Or.inl ⟨r, χ, rfl⟩, fun _ ↦ trivial⟩
    | M r χ => exact ⟨fun _ ↦ Or.inr ⟨r, χ, rfl⟩, fun _ ↦ trivial⟩
    | _ => simp [IsNegModal]
  | _ => simp [IsNegModal]

@[simp] lemma not_isNegModal_atom {AP : Type*} (p : AP) :
    ¬ IsNegModal (.atom p) := id
@[simp] lemma not_isNegModal_and {AP : Type*} (φ ψ : WeightedModalFormula AP) :
    ¬ IsNegModal (.and φ ψ) := id
@[simp] lemma not_isNegModal_L {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    ¬ IsNegModal (.L r φ) := id
@[simp] lemma not_isNegModal_M {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    ¬ IsNegModal (.M r φ) := id
@[simp] lemma not_isNegModal_neg_atom {AP : Type*} (p : AP) :
    ¬ IsNegModal (.neg (.atom p)) := id
@[simp] lemma not_isNegModal_neg_neg {AP : Type*} (φ : WeightedModalFormula AP) :
    ¬ IsNegModal (.neg (.neg φ)) := id
@[simp] lemma not_isNegModal_neg_and {AP : Type*} (φ ψ : WeightedModalFormula AP) :
    ¬ IsNegModal (.neg (.and φ ψ)) := id
@[simp] lemma isNegModal_neg_L {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    IsNegModal (.neg (.L r φ)) := trivial
@[simp] lemma isNegModal_neg_M {AP : Type*} (r : NNRat) (φ : WeightedModalFormula AP) :
    IsNegModal (.neg (.M r φ)) := trivial

/-- Predicate asserting that every formula in `Γ` is a literal, a positive modality, or a negative
modality (so none of `(∧)`, `(¬∧)`, `(¬¬)` applies). -/
@[expose] def IsBooleanSaturated {AP : Type*} (Γ : Finset (WeightedModalFormula AP)) : Prop :=
  ∀ φ ∈ Γ, IsLiteral φ ∨ IsPosModal φ ∨ IsNegModal φ

lemma isBooleanSaturated_iff {AP : Type*} (Γ : Finset (WeightedModalFormula AP)) :
    IsBooleanSaturated Γ ↔ ∀ φ ∈ Γ, IsLiteral φ ∨ IsPosModal φ ∨ IsNegModal φ :=
  Iff.rfl

/-- Positive modal target subformulae $\{ \varphi_j \mid L_r \varphi_j \in \Gamma \text{ or }
M_r \varphi_j \in \Gamma \}$. -/
@[expose] def posModalTargets {AP : Type*} [DecidableEq AP] (Γ : Finset (WeightedModalFormula AP)) :
    Finset (WeightedModalFormula AP) :=
  Γ.biUnion fun χ ↦
    match χ with
    | .L _ φ => {φ}
    | .M _ φ => {φ}
    | _ => ∅

@[simp, grind =] lemma mem_posModalTargets_iff {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ : WeightedModalFormula AP} :
    φ ∈ posModalTargets Γ ↔ ∃ r : NNRat, .L r φ ∈ Γ ∨ .M r φ ∈ Γ := by
  simp only [posModalTargets, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hφ⟩
    cases χ with
    | L r ψ =>
      simp only [Finset.mem_singleton] at hφ
      exact ⟨r, Or.inl (hφ ▸ hχ)⟩
    | M r ψ =>
      simp only [Finset.mem_singleton] at hφ
      exact ⟨r, Or.inr (hφ ▸ hχ)⟩
    | _ => simp at hφ
  · rintro ⟨r, hL | hM⟩
    · exact ⟨.L r φ, hL, Finset.mem_singleton_self _⟩
    · exact ⟨.M r φ, hM, Finset.mem_singleton_self _⟩

/-- Negative modal target subformulae $\{ \varphi'_j \mid \neg L_r \varphi'_j \in \Gamma
\text{ or } \neg M_r \varphi'_j \in \Gamma \}$. -/
@[expose] def negModalTargets {AP : Type*} [DecidableEq AP] (Γ : Finset (WeightedModalFormula AP)) :
    Finset (WeightedModalFormula AP) :=
  Γ.biUnion fun χ ↦
    match χ with
    | .neg (.L _ φ) => {φ}
    | .neg (.M _ φ) => {φ}
    | _ => ∅

@[simp, grind =] lemma mem_negModalTargets_iff {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ : WeightedModalFormula AP} :
    φ ∈ negModalTargets Γ ↔ ∃ r : NNRat, .neg (.L r φ) ∈ Γ ∨ .neg (.M r φ) ∈ Γ := by
  simp only [negModalTargets, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hφ⟩
    cases χ with
    | neg ψ =>
      cases ψ with
      | L r ψ' =>
        simp only [Finset.mem_singleton] at hφ
        exact ⟨r, Or.inl (hφ ▸ hχ)⟩
      | M r ψ' =>
        simp only [Finset.mem_singleton] at hφ
        exact ⟨r, Or.inr (hφ ▸ hχ)⟩
      | _ => simp at hφ
    | _ => simp at hφ
  · rintro ⟨r, hL | hM⟩
    · exact ⟨.neg (.L r φ), hL, Finset.mem_singleton_self _⟩
    · exact ⟨.neg (.M r φ), hM, Finset.mem_singleton_self _⟩

/-- All modal target subformulae $\Sigma_{\mathrm{mod}}(\Gamma) = \Gamma'_+ \cup \Gamma'_-$. -/
@[expose] def allModalTargets {AP : Type*} [DecidableEq AP] (Γ : Finset (WeightedModalFormula AP)) :
    Finset (WeightedModalFormula AP) :=
  posModalTargets Γ ∪ negModalTargets Γ

@[simp, grind =] lemma mem_allModalTargets_iff {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {φ : WeightedModalFormula AP} :
    φ ∈ allModalTargets Γ ↔ φ ∈ posModalTargets Γ ∨ φ ∈ negModalTargets Γ :=
  Finset.mem_union

/-- Upward-closure weight set $\mathbb{L}^+_i = \{r \mid L_r \varphi_j \in \Gamma \text{ and }
\models \psi_i \to \varphi_j\}$. -/
@[expose] noncomputable def modalLPos.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) : Finset NNRat :=
  by
    classical
    exact Γ.biUnion fun χ ↦
      match χ with
      | .L r φ => if FormulaEntails ψ φ then {r} else ∅
      | _ => ∅

@[simp] lemma mem_modalLPos_iff.{v} {AP : Type v}
    {Γ : Finset (WeightedModalFormula AP)} {ψ : WeightedModalFormula AP} {r : NNRat} :
    r ∈ modalLPos Γ ψ ↔ ∃ φ, .L r φ ∈ Γ ∧ FormulaEntails ψ φ := by
  classical
  simp only [modalLPos, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | L q φ =>
      dsimp only at hr
      split_ifs at hr with hent
      · simp only [Finset.mem_singleton] at hr
        exact ⟨φ, hr ▸ hχ, hent⟩
      · simp at hr
    | _ => simp at hr
  · rintro ⟨φ, hL, hent⟩
    exact ⟨.L r φ, hL, by simp [hent]⟩

/-- Upward-closure weight set $\mathbb{M}^+_i = \{r \mid M_r \varphi_j \in \Gamma \text{ and }
\models \psi_i \to \varphi_j\}$. -/
@[expose] noncomputable def modalMPos.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) : Finset NNRat :=
  by
    classical
    exact Γ.biUnion fun χ ↦
      match χ with
      | .M r φ => if FormulaEntails ψ φ then {r} else ∅
      | _ => ∅

@[simp] lemma mem_modalMPos_iff.{v} {AP : Type v}
    {Γ : Finset (WeightedModalFormula AP)} {ψ : WeightedModalFormula AP} {r : NNRat} :
    r ∈ modalMPos Γ ψ ↔ ∃ φ, .M r φ ∈ Γ ∧ FormulaEntails ψ φ := by
  classical
  simp only [modalMPos, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | M q φ =>
      dsimp only at hr
      split_ifs at hr with hent
      · simp only [Finset.mem_singleton] at hr
        exact ⟨φ, hr ▸ hχ, hent⟩
      · simp at hr
    | _ => simp at hr
  · rintro ⟨φ, hM, hent⟩
    exact ⟨.M r φ, hM, by simp [hent]⟩

/-- Negative lower-bound weight set $\mathbb{L}^-_i = \{r \mid \neg L_r \varphi'_j \in \Gamma
\text{ and } \models \psi_i \to \varphi'_j\}$. -/
@[expose] noncomputable def modalLNeg.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) : Finset NNRat :=
  by
    classical
    exact Γ.biUnion fun χ ↦
      match χ with
      | .neg (.L r φ') => if FormulaEntails ψ φ' then {r} else ∅
      | _ => ∅

@[simp] lemma mem_modalLNeg_iff.{v} {AP : Type v}
    {Γ : Finset (WeightedModalFormula AP)} {ψ : WeightedModalFormula AP} {r : NNRat} :
    r ∈ modalLNeg Γ ψ ↔ ∃ φ', .neg (.L r φ') ∈ Γ ∧ FormulaEntails ψ φ' := by
  classical
  simp only [modalLNeg, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | neg θ =>
      cases θ with
      | L q φ' =>
        dsimp only at hr
        split_ifs at hr with hent
        · simp only [Finset.mem_singleton] at hr
          exact ⟨φ', hr ▸ hχ, hent⟩
        · simp at hr
      | _ => simp at hr
    | _ => simp at hr
  · rintro ⟨φ', hL, hent⟩
    exact ⟨.neg (.L r φ'), hL, by simp [hent]⟩

/-- Negative upper-bound weight set $\mathbb{M}^-_i = \{r \mid \neg M_r \varphi'_j \in \Gamma
\text{ and } \models \psi_i \to \varphi'_j\}$. -/
@[expose] noncomputable def modalMNeg.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) : Finset NNRat :=
  by
    classical
    exact Γ.biUnion fun χ ↦
      match χ with
      | .neg (.M r φ') => if FormulaEntails ψ φ' then {r} else ∅
      | _ => ∅

@[simp] lemma mem_modalMNeg_iff.{v} {AP : Type v}
    {Γ : Finset (WeightedModalFormula AP)} {ψ : WeightedModalFormula AP} {r : NNRat} :
    r ∈ modalMNeg Γ ψ ↔ ∃ φ', .neg (.M r φ') ∈ Γ ∧ FormulaEntails ψ φ' := by
  classical
  simp only [modalMNeg, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | neg θ =>
      cases θ with
      | M q φ' =>
        dsimp only at hr
        split_ifs at hr with hent
        · simp only [Finset.mem_singleton] at hr
          exact ⟨φ', hr ▸ hχ, hent⟩
        · simp at hr
      | _ => simp at hr
    | _ => simp at hr
  · rintro ⟨φ', hM, hent⟩
    exact ⟨.neg (.M r φ'), hM, by simp [hent]⟩

/-- Single-target child tableau node $\langle \{\psi_i\}, \mathcal{I}^L_i, \mathcal{I}^M_i \rangle$
built from entailment-based weight sets for a target formula $\psi_i$. -/
@[expose] noncomputable def modChildNode.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) : TableauNode AP :=
  ⟨{ψ}, buildIntervalL (modalLPos Γ ψ) (modalLNeg Γ ψ),
    buildIntervalM (modalMPos Γ ψ) (modalMNeg Γ ψ)⟩

@[simp] lemma modChildNode_formulas.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) :
    (modChildNode Γ ψ).formulas = {ψ} := rfl

@[simp] lemma modChildNode_intervalL.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) :
    (modChildNode Γ ψ).intervalL = buildIntervalL (modalLPos Γ ψ) (modalLNeg Γ ψ) := rfl

@[simp] lemma modChildNode_intervalM.{v} {AP : Type v}
    (Γ : Finset (WeightedModalFormula AP)) (ψ : WeightedModalFormula AP) :
    (modChildNode Γ ψ).intervalM = buildIntervalM (modalMPos Γ ψ) (modalMNeg Γ ψ) := rfl

/-- Positive lower-bound weight set for a successor truth-assignment $A \subseteq
\Sigma_{\mathrm{mod}}(\Gamma)$: $\mathbb{L}^+(Γ, A) = \{r \mid L_r \varphi \in \Gamma \text{ and }
\varphi \in A\}$. -/
@[expose] def subsetLPos {AP : Type*} [DecidableEq AP]
    (Γ A : Finset (WeightedModalFormula AP)) : Finset NNRat :=
  Γ.biUnion fun χ ↦
    match χ with
    | .L r φ => if φ ∈ A then {r} else ∅
    | _ => ∅

@[simp, grind =] lemma mem_subsetLPos_iff {AP : Type*} [DecidableEq AP]
    {Γ A : Finset (WeightedModalFormula AP)} {r : NNRat} :
    r ∈ subsetLPos Γ A ↔ ∃ φ ∈ A, .L r φ ∈ Γ := by
  simp only [subsetLPos, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | L q φ =>
      dsimp only at hr
      split_ifs at hr with hφA
      · simp only [Finset.mem_singleton] at hr
        exact ⟨φ, hφA, hr ▸ hχ⟩
      · simp at hr
    | _ => simp at hr
  · rintro ⟨φ, hφA, hL⟩
    exact ⟨.L r φ, hL, by simp [hφA]⟩

/-- Positive upper-bound weight set for a successor truth-assignment $A \subseteq
\Sigma_{\mathrm{mod}}(\Gamma)$: $\mathbb{M}^+(Γ, A) = \{r \mid M_r \varphi \in \Gamma \text{ and }
\varphi \in A\}$. -/
@[expose] def subsetMPos {AP : Type*} [DecidableEq AP]
    (Γ A : Finset (WeightedModalFormula AP)) : Finset NNRat :=
  Γ.biUnion fun χ ↦
    match χ with
    | .M r φ => if φ ∈ A then {r} else ∅
    | _ => ∅

@[simp, grind =] lemma mem_subsetMPos_iff {AP : Type*} [DecidableEq AP]
    {Γ A : Finset (WeightedModalFormula AP)} {r : NNRat} :
    r ∈ subsetMPos Γ A ↔ ∃ φ ∈ A, .M r φ ∈ Γ := by
  simp only [subsetMPos, Finset.mem_biUnion]
  constructor
  · rintro ⟨χ, hχ, hr⟩
    cases χ with
    | M q φ =>
      dsimp only at hr
      split_ifs at hr with hφA
      · simp only [Finset.mem_singleton] at hr
        exact ⟨φ, hφA, hr ▸ hχ⟩
      · simp at hr
    | _ => simp at hr
  · rintro ⟨φ, hφA, hM⟩
    exact ⟨.M r φ, hM, by simp [hφA]⟩

/-- Signed formula set
$A \cup \{\neg \chi \mid \chi \in \Sigma_{\mathrm{mod}}(\Gamma) \setminus A\}$ for a successor
truth-assignment $A \subseteq \Sigma_{\mathrm{mod}}(\Gamma)$. -/
@[expose] def mintermFormulas {AP : Type*} [DecidableEq AP]
    (Γ A : Finset (WeightedModalFormula AP)) : Finset (WeightedModalFormula AP) :=
  A ∪ (allModalTargets Γ \ A).image WeightedModalFormula.neg

@[simp, grind =] lemma mem_mintermFormulas_iff {AP : Type*} [DecidableEq AP]
    {Γ A : Finset (WeightedModalFormula AP)} {ψ : WeightedModalFormula AP} :
    ψ ∈ mintermFormulas Γ A ↔
      ψ ∈ A ∨ ∃ θ ∈ allModalTargets Γ, θ ∉ A ∧ ψ = .neg θ := by
  simp only [mintermFormulas, Finset.mem_union, Finset.mem_image, Finset.mem_sdiff]
  constructor
  · rintro (hA | ⟨θ, ⟨hθ, hnA⟩, rfl⟩)
    · exact Or.inl hA
    · exact Or.inr ⟨θ, hθ, hnA, rfl⟩
  · rintro (hA | ⟨θ, hθ, hnA, rfl⟩)
    · exact Or.inl hA
    · exact Or.inr ⟨θ, ⟨hθ, hnA⟩, rfl⟩

/-- Specification of a successor child under `(mod)`:
- `targets`: subset $A \subseteq \Sigma_{\mathrm{mod}}(\Gamma)$ of modal target subformulae true
  at this successor;
- `witnessL`: negative $L$-modalities `(r, φ')` in $\Gamma$ with `φ' ∈ targets` witnessed with
  transition weight `< r` by this successor;
- `witnessM`: negative $M$-modalities `(r, φ')` in $\Gamma$ with `φ' ∈ targets` witnessed with
  transition weight `> r` by this successor. -/
@[ext]
structure ModalChild (AP : Type*) where
  /-- Subset of modal target subformulae true at this successor. -/
  targets : Finset (WeightedModalFormula AP)
  /-- Negative $L$-modalities `(r, φ')` witnessed with weight `< r` by this successor. -/
  witnessL : Finset (NNRat × WeightedModalFormula AP)
  /-- Negative $M$-modalities `(r, φ')` witnessed with weight `> r` by this successor. -/
  witnessM : Finset (NNRat × WeightedModalFormula AP)
  deriving DecidableEq

/-- Upper-bound weights from negative $L$-witnesses assigned to a `ModalChild`. -/
@[expose] def modalChildLNeg {AP : Type*} (c : ModalChild AP) : Finset NNRat :=
  c.witnessL.image Prod.fst

/-- Lower-bound weights from negative $M$-witnesses assigned to a `ModalChild`. -/
@[expose] def modalChildMNeg {AP : Type*} (c : ModalChild AP) : Finset NNRat :=
  c.witnessM.image Prod.fst

@[simp, grind =] lemma mem_modalChildLNeg_iff {AP : Type*} {c : ModalChild AP} {r : NNRat} :
    r ∈ modalChildLNeg c ↔ ∃ φ' : WeightedModalFormula AP, (r, φ') ∈ c.witnessL := by
  simp only [modalChildLNeg, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hab, ha⟩ ↦ ⟨b, ha ▸ hab⟩, fun ⟨b, h⟩ ↦ ⟨r, b, h, rfl⟩⟩

@[simp, grind =] lemma mem_modalChildMNeg_iff {AP : Type*} {c : ModalChild AP} {r : NNRat} :
    r ∈ modalChildMNeg c ↔ ∃ φ' : WeightedModalFormula AP, (r, φ') ∈ c.witnessM := by
  simp only [modalChildMNeg, Finset.mem_image, Prod.exists]
  exact ⟨fun ⟨a, b, hab, ha⟩ ↦ ⟨b, ha ▸ hab⟩, fun ⟨b, h⟩ ↦ ⟨r, b, h, rfl⟩⟩

/-- Child tableau node generated by a `ModalChild` under `(mod)`. -/
@[expose] noncomputable def modalChildNode {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (c : ModalChild AP) : TableauNode AP :=
  ⟨mintermFormulas Γ c.targets,
    buildIntervalL (subsetLPos Γ c.targets) (modalChildLNeg c),
    buildIntervalM (subsetMPos Γ c.targets) (modalChildMNeg c)⟩

@[simp, grind =] lemma modalChildNode_formulas {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (c : ModalChild AP) :
    (modalChildNode Γ c).formulas = mintermFormulas Γ c.targets := rfl

@[simp, grind =] lemma modalChildNode_intervalL {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (c : ModalChild AP) :
    (modalChildNode Γ c).intervalL =
      buildIntervalL (subsetLPos Γ c.targets) (modalChildLNeg c) := rfl

@[simp, grind =] lemma modalChildNode_intervalM {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (c : ModalChild AP) :
    (modalChildNode Γ c).intervalM =
      buildIntervalM (subsetMPos Γ c.targets) (modalChildMNeg c) := rfl

/-- Local validity of a `ModalChild` with respect to a node formula set `Γ`. -/
@[expose] def IsValidModalChild {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (c : ModalChild AP) : Prop :=
  c.targets ⊆ allModalTargets Γ ∧
  (∀ p ∈ c.witnessL, .neg (.L p.1 p.2) ∈ Γ ∧ p.2 ∈ c.targets) ∧
  (∀ p ∈ c.witnessM, .neg (.M p.1 p.2) ∈ Γ ∧ p.2 ∈ c.targets)

lemma isValidModalChild_iff {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (c : ModalChild AP) :
    IsValidModalChild Γ c ↔
      c.targets ⊆ allModalTargets Γ ∧
      (∀ p ∈ c.witnessL, .neg (.L p.1 p.2) ∈ Γ ∧ p.2 ∈ c.targets) ∧
      (∀ p ∈ c.witnessM, .neg (.M p.1 p.2) ∈ Γ ∧ p.2 ∈ c.targets) :=
  Iff.rfl

/-- Validity of a list `cover` of `ModalChild` specifications at `Γ`: `cover` is duplicate-free,
every child is valid for `Γ`, every positive modal target is satisfied by at least one child, and
every triggered negative modality is witnessed by at least one child. -/
@[expose] def IsValidModalCover {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (cover : List (ModalChild AP)) : Prop :=
  cover.Nodup ∧
  (∀ c ∈ cover, IsValidModalChild Γ c) ∧
  (∀ φ ∈ posModalTargets Γ, ∃ c ∈ cover, φ ∈ c.targets) ∧
  (∀ r φ', .neg (.L r φ') ∈ Γ → (∃ c ∈ cover, φ' ∈ c.targets) →
    ∃ c ∈ cover, (r, φ') ∈ c.witnessL) ∧
  (∀ r φ', .neg (.M r φ') ∈ Γ → (∃ c ∈ cover, φ' ∈ c.targets) →
    ∃ c ∈ cover, (r, φ') ∈ c.witnessM)

/-- Finset version of `IsValidModalCover` used in `modChoice` completeness. -/
@[expose] def IsValidModalCoverSet {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (S : Finset (ModalChild AP)) : Prop :=
  (∀ c ∈ S, IsValidModalChild Γ c) ∧
  (∀ φ ∈ posModalTargets Γ, ∃ c ∈ S, φ ∈ c.targets) ∧
  (∀ r φ', .neg (.L r φ') ∈ Γ → (∃ c ∈ S, φ' ∈ c.targets) →
    ∃ c ∈ S, (r, φ') ∈ c.witnessL) ∧
  (∀ r φ', .neg (.M r φ') ∈ Γ → (∃ c ∈ S, φ' ∈ c.targets) →
    ∃ c ∈ S, (r, φ') ∈ c.witnessM)

lemma isValidModalCover_iff {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (cover : List (ModalChild AP)) :
    IsValidModalCover Γ cover ↔
      cover.Nodup ∧
      (∀ c ∈ cover, IsValidModalChild Γ c) ∧
      (∀ φ ∈ posModalTargets Γ, ∃ c ∈ cover, φ ∈ c.targets) ∧
      (∀ r φ', .neg (.L r φ') ∈ Γ → (∃ c ∈ cover, φ' ∈ c.targets) →
        ∃ c ∈ cover, (r, φ') ∈ c.witnessL) ∧
      (∀ r φ', .neg (.M r φ') ∈ Γ → (∃ c ∈ cover, φ' ∈ c.targets) →
        ∃ c ∈ cover, (r, φ') ∈ c.witnessM) :=
  Iff.rfl

lemma isValidModalCoverSet_iff {AP : Type*} [DecidableEq AP]
    (Γ : Finset (WeightedModalFormula AP)) (S : Finset (ModalChild AP)) :
    IsValidModalCoverSet Γ S ↔
      (∀ c ∈ S, IsValidModalChild Γ c) ∧
      (∀ φ ∈ posModalTargets Γ, ∃ c ∈ S, φ ∈ c.targets) ∧
      (∀ r φ', .neg (.L r φ') ∈ Γ → (∃ c ∈ S, φ' ∈ c.targets) →
        ∃ c ∈ S, (r, φ') ∈ c.witnessL) ∧
      (∀ r φ', .neg (.M r φ') ∈ Γ → (∃ c ∈ S, φ' ∈ c.targets) →
        ∃ c ∈ S, (r, φ') ∈ c.witnessM) :=
  Iff.rfl

lemma isValidModalCover_of_toFinset {AP : Type*} [DecidableEq AP]
    {Γ : Finset (WeightedModalFormula AP)} {cover : List (ModalChild AP)}
    (hnodup : cover.Nodup) (hS : IsValidModalCoverSet Γ cover.toFinset) :
    IsValidModalCover Γ cover := by
  refine ⟨hnodup, ?_, ?_, ?_, ?_⟩
  · intro c hc; exact hS.1 c (List.mem_toFinset.mpr hc)
  · intro φ hφ
    obtain ⟨c, hcS, hcφ⟩ := hS.2.1 φ hφ
    exact ⟨c, List.mem_toFinset.mp hcS, hcφ⟩
  · rintro r φ' hneg ⟨c, hc, hφ'⟩
    obtain ⟨c', hc'S, hw⟩ := hS.2.2.1 r φ' hneg ⟨c, List.mem_toFinset.mpr hc, hφ'⟩
    exact ⟨c', List.mem_toFinset.mp hc'S, hw⟩
  · rintro r φ' hneg ⟨c, hc, hφ'⟩
    obtain ⟨c', hc'S, hw⟩ := hS.2.2.2 r φ' hneg ⟨c, List.mem_toFinset.mpr hc, hφ'⟩
    exact ⟨c', List.mem_toFinset.mp hc'S, hw⟩

end ModalChildren

/-! ### Tableau Trees and Witness Subtrees -/

section TableauAndModel

/-- Finite tableau tree over `AP`, branching via:
- `leaf m`: leaf node where `m.formulas` contains only literals;
- `andRule m φ ψ child`: unary `(∧)` decomposition rule;
- `negAndRule m φ ψ left right`: binary `(¬∧)` branching rule;
- `negNegRule m φ child`: unary `(¬¬)` simplification rule;
- `modChoice m branches`: disjunctive resolution over all valid modal covers `cover` of a
  Boolean-saturated modal node `m`;
- `modRule m cover children`: modal node (`(mod)` rule applied with successor specification
  `cover` and `children`, all of which must be retained in any witness subtree). -/
inductive Tableau (AP : Type*) where
  /-- Leaf tableau node (purely literal formula set). -/
  | leaf (node : TableauNode AP) : Tableau AP
  /-- Unary `(∧)` rule decomposing `φ ∧ ψ`. -/
  | andRule (node : TableauNode AP) (φ ψ : WeightedModalFormula AP)
      (child : Tableau AP) : Tableau AP
  /-- Binary `(¬∧)` rule branching on `¬(φ ∧ ψ)` into `¬φ` and `¬ψ`. -/
  | negAndRule (node : TableauNode AP) (φ ψ : WeightedModalFormula AP)
      (left right : Tableau AP) : Tableau AP
  /-- Unary `(¬¬)` rule simplifying `¬¬φ` to `φ`. -/
  | negNegRule (node : TableauNode AP) (φ : WeightedModalFormula AP)
      (child : Tableau AP) : Tableau AP
  /-- Disjunctive choice of valid modal covers at a Boolean-saturated modal node. -/
  | modChoice (node : TableauNode AP) (branches : List (Tableau AP)) : Tableau AP
  /-- Modal node (`(mod)` rule applied with successor specs `cover` and `children`). -/
  | modRule (node : TableauNode AP) (cover : List (ModalChild AP))
      (children : List (Tableau AP)) : Tableau AP

namespace Tableau

variable {AP : Type*}

/-- Root `TableauNode` of a `Tableau`. -/
@[expose] def root : Tableau AP → TableauNode AP
  | .leaf m => m
  | .andRule m _ _ _ => m
  | .negAndRule m _ _ _ _ => m
  | .negNegRule m _ _ => m
  | .modChoice m _ => m
  | .modRule m _ _ => m

@[simp, grind =] lemma root_leaf (m : TableauNode AP) : (Tableau.leaf m).root = m := rfl
@[simp, grind =] lemma root_andRule (m : TableauNode AP) (φ ψ : WeightedModalFormula AP)
    (c : Tableau AP) : (Tableau.andRule m φ ψ c).root = m := rfl
@[simp, grind =] lemma root_negAndRule (m : TableauNode AP) (φ ψ : WeightedModalFormula AP)
    (l r : Tableau AP) : (Tableau.negAndRule m φ ψ l r).root = m := rfl
@[simp, grind =] lemma root_negNegRule (m : TableauNode AP) (φ : WeightedModalFormula AP)
    (c : Tableau AP) : (Tableau.negNegRule m φ c).root = m := rfl
@[simp, grind =] lemma root_modChoice (m : TableauNode AP) (bs : List (Tableau AP)) :
    (Tableau.modChoice m bs).root = m := rfl
@[simp, grind =] lemma root_modRule (m : TableauNode AP) (cover : List (ModalChild AP))
    (cs : List (Tableau AP)) : (Tableau.modRule m cover cs).root = m := rfl

/-- Whether the root of `T` is a modal node (`(mod)` rule applied). -/
@[expose] def isModalRoot : Tableau AP → Bool
  | .modRule _ _ _ => true
  | _ => false

@[simp] lemma isModalRoot_leaf (m : TableauNode AP) :
    (Tableau.leaf m).isModalRoot = false := rfl
@[simp] lemma isModalRoot_andRule (m : TableauNode AP) (φ ψ : WeightedModalFormula AP)
    (c : Tableau AP) : (Tableau.andRule m φ ψ c).isModalRoot = false := rfl
@[simp] lemma isModalRoot_negAndRule (m : TableauNode AP) (φ ψ : WeightedModalFormula AP)
    (l r : Tableau AP) : (Tableau.negAndRule m φ ψ l r).isModalRoot = false := rfl
@[simp] lemma isModalRoot_negNegRule (m : TableauNode AP) (φ : WeightedModalFormula AP)
    (c : Tableau AP) : (Tableau.negNegRule m φ c).isModalRoot = false := rfl
@[simp] lemma isModalRoot_modChoice (m : TableauNode AP) (bs : List (Tableau AP)) :
    (Tableau.modChoice m bs).isModalRoot = false := rfl
@[simp] lemma isModalRoot_modRule (m : TableauNode AP) (cover : List (ModalChild AP))
    (cs : List (Tableau AP)) : (Tableau.modRule m cover cs).isModalRoot = true := rfl

/-- Whether the root of `T` is a terminal node (either a modal node or a leaf node). -/
@[expose] def isTerminalRoot : Tableau AP → Bool
  | .leaf _ => true
  | .modRule _ _ _ => true
  | _ => false

@[simp] lemma isTerminalRoot_leaf (m : TableauNode AP) :
    (Tableau.leaf m).isTerminalRoot = true := rfl
@[simp] lemma isTerminalRoot_andRule (m : TableauNode AP) (φ ψ : WeightedModalFormula AP)
    (c : Tableau AP) : (Tableau.andRule m φ ψ c).isTerminalRoot = false := rfl
@[simp] lemma isTerminalRoot_negAndRule (m : TableauNode AP) (φ ψ : WeightedModalFormula AP)
    (l r : Tableau AP) : (Tableau.negAndRule m φ ψ l r).isTerminalRoot = false := rfl
@[simp] lemma isTerminalRoot_negNegRule (m : TableauNode AP) (φ : WeightedModalFormula AP)
    (c : Tableau AP) : (Tableau.negNegRule m φ c).isTerminalRoot = false := rfl
@[simp] lemma isTerminalRoot_modChoice (m : TableauNode AP) (bs : List (Tableau AP)) :
    (Tableau.modChoice m bs).isTerminalRoot = false := rfl
@[simp] lemma isTerminalRoot_modRule (m : TableauNode AP) (cover : List (ModalChild AP))
    (cs : List (Tableau AP)) : (Tableau.modRule m cover cs).isTerminalRoot = true := rfl

/-- Indexed structural validity predicate: `IsValidTableauAux true T` holds for standard tableau
trees (`leaf`, `(∧)`, `(¬∧)`, `(¬¬)`, and `modChoice`), while `IsValidTableauAux false T` holds
for individual `(mod)` branches inside `modChoice`. -/
inductive IsValidTableauAux [DecidableEq AP] : Bool → Tableau AP → Prop where
  /-- Valid leaf node (purely literal formula set). -/
  | leaf {m : TableauNode AP} (hlit : ∀ φ ∈ m.formulas, IsLiteral φ) :
      IsValidTableauAux true (.leaf m)
  /-- Valid `(∧)` rule application. -/
  | andRule {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {child : Tableau AP}
      (hmem : .and φ ψ ∈ m.formulas)
      (hroot : child.root =
        ⟨insert φ (insert ψ (m.formulas.erase (.and φ ψ))), m.intervalL, m.intervalM⟩)
      (hchild : IsValidTableauAux true child) :
      IsValidTableauAux true (.andRule m φ ψ child)
  /-- Valid `(¬∧)` rule application. -/
  | negAndRule {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {left right : Tableau AP}
      (hmem : .neg (.and φ ψ) ∈ m.formulas)
      (hleft : left.root =
        ⟨insert (.neg φ) (m.formulas.erase (.neg (.and φ ψ))), m.intervalL, m.intervalM⟩)
      (hright : right.root =
        ⟨insert (.neg ψ) (m.formulas.erase (.neg (.and φ ψ))), m.intervalL, m.intervalM⟩)
      (hvl : IsValidTableauAux true left) (hvr : IsValidTableauAux true right) :
      IsValidTableauAux true (.negAndRule m φ ψ left right)
  /-- Valid `(¬¬)` rule application. -/
  | negNegRule {m : TableauNode AP} {φ : WeightedModalFormula AP} {child : Tableau AP}
      (hmem : .neg (.neg φ) ∈ m.formulas)
      (hroot : child.root =
        ⟨insert φ (m.formulas.erase (.neg (.neg φ))), m.intervalL, m.intervalM⟩)
      (hchild : IsValidTableauAux true child) :
      IsValidTableauAux true (.negNegRule m φ child)
  /-- Valid disjunctive modal-cover choice node covering every valid modal cover set. -/
  | modChoice {m : TableauNode AP} {branches : List (Tableau AP)}
      (hsat : IsBooleanSaturated m.formulas)
      (hhas : ∃ φ ∈ m.formulas, IsPosModal φ ∨ IsNegModal φ)
      (hcomplete : ∀ S : Finset (ModalChild AP),
        IsValidModalCoverSet m.formulas S →
        ∃ T' ∈ branches, ∃ cover children,
          cover.toFinset = S ∧ T' = .modRule m cover children)
      (hroots : ∀ T' ∈ branches, T'.root = m)
      (hvalid : ∀ T' ∈ branches, IsValidTableauAux false T') :
      IsValidTableauAux true (.modChoice m branches)
  /-- Valid `(mod)` branch inside `modChoice`. -/
  | modRule {m : TableauNode AP} {cover : List (ModalChild AP)} {children : List (Tableau AP)}
      (hsat : IsBooleanSaturated m.formulas)
      (hcover : IsValidModalCover m.formulas cover)
      (hlen : cover.length = children.length)
      (hroots : ∀ i : Fin children.length,
        children[i].root = modalChildNode m.formulas (cover[i.1]'(by rw [hlen]; exact i.2)))
      (hvalid : ∀ i : Fin children.length, IsValidTableauAux true children[i]) :
      IsValidTableauAux false (.modRule m cover children)

/-- Structural validity of a top-level tableau (`IsValidTableauAux true`). -/
abbrev IsValidTableau [DecidableEq AP] (T : Tableau AP) : Prop :=
  IsValidTableauAux true T

/-- `T` is a valid tableau for `φ` if `T` is a valid tableau with root
`⟨{φ}, [0, 0], [0, 0]⟩`. -/
@[expose] def IsTableauFor [DecidableEq AP] (φ : WeightedModalFormula AP) (T : Tableau AP) : Prop :=
  T.root = TableauNode.rootNode φ ∧ T.IsValidTableau

lemma isTableauFor_iff [DecidableEq AP] (φ : WeightedModalFormula AP) (T : Tableau AP) :
    T.IsTableauFor φ ↔ T.root = TableauNode.rootNode φ ∧ T.IsValidTableau :=
  Iff.rfl

end Tableau

/-- Witness subtree $\mathcal{T}'$ certifying that a tableau $\mathcal{T}$ is successful: selects
a non-empty subset of branches at disjunctive nodes (where model extraction traverses the leftmost
selected branch), retains all children at modal nodes, preserves leaves, and requires every
terminal node in $\mathcal{T}'$ to be consistent. -/
inductive TableauWitness {AP : Type*} : Tableau AP → Type _ where
  /-- Consistent leaf node in $\mathcal{T}'$. -/
  | leaf {m : TableauNode AP} (hcons : m.IsConsistent) : TableauWitness (.leaf m)
  /-- Unary `(∧)` step in $\mathcal{T}'$. -/
  | andRule {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {child : Tableau AP}
      (w : TableauWitness child) : TableauWitness (.andRule m φ ψ child)
  /-- Left branch selected at `(¬∧)` in $\mathcal{T}'$. -/
  | negAndLeft {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {left right : Tableau AP}
      (w : TableauWitness left) : TableauWitness (.negAndRule m φ ψ left right)
  /-- Right branch selected at `(¬∧)` in $\mathcal{T}'$. -/
  | negAndRight {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {left right : Tableau AP}
      (w : TableauWitness right) : TableauWitness (.negAndRule m φ ψ left right)
  /-- Both branches selected at `(¬∧)` in $\mathcal{T}'$ (model extraction follows the leftmost). -/
  | negAndBoth {m : TableauNode AP} {φ ψ : WeightedModalFormula AP} {left right : Tableau AP}
      (wl : TableauWitness left) (wr : TableauWitness right) :
      TableauWitness (.negAndRule m φ ψ left right)
  /-- Unary `(¬¬)` step in $\mathcal{T}'$. -/
  | negNegRule {m : TableauNode AP} {φ : WeightedModalFormula AP} {child : Tableau AP}
      (w : TableauWitness child) : TableauWitness (.negNegRule m φ child)
  /-- Selected modal cover branch at `modChoice`. -/
  | modChoice {m : TableauNode AP} {branches : List (Tableau AP)} {b : Tableau AP}
      (hb : b ∈ branches) (w : TableauWitness b) : TableauWitness (.modChoice m branches)
  /-- Consistent modal node retaining witness subtrees for **every** child of `(mod)`. -/
  | modRule {m : TableauNode AP} {cover : List (ModalChild AP)}
      {children : List (Tableau AP)} (hcons : m.IsConsistent)
      (ws : (i : Fin children.length) → TableauWitness children[i]) :
      TableauWitness (.modRule m cover children)

/-- A tableau `T` is successful if it admits a witness subtree `TableauWitness T`. -/
@[expose] def Tableau.IsSuccessful {AP : Type*} (T : Tableau AP) : Prop :=
  Nonempty (TableauWitness T)

lemma Tableau.isSuccessful_iff {AP : Type*} (T : Tableau AP) :
    T.IsSuccessful ↔ Nonempty (TableauWitness T) :=
  Iff.rfl

end TableauAndModel

end WeightedModalFormula

end Papers.arxiv_1703_03346
