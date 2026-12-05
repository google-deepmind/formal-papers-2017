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

public import Papers.arxiv_1704_08705.Algebras
public import Papers.arxiv_1704_08705.FOMInterp
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder

/-!
# DLOGTIME-Uniform (= FO-Uniform) `TC⁰` and `(ℬ, 𝒜)`-`NC¹` Circuit Families

Formalizes FO-uniform (= DLOGTIME-uniform, by [BIS90, Theorems 4.1 & 5.3] and
[Imm99, Theorem 5.30]) constant-depth, polynomial-size unbounded fan-in threshold circuits
(`UniformTC0MultiFamily`, `UniformTC0Family`) and proves that every FOM formula over binary word
structures compiles directly into a DLOGTIME-uniform `TC⁰` circuit family
(`fomFormula_to_uniformTC0`). Also defines circuits with Boolean inputs over the
Boolean-multiplexer extension `(ℬ, 𝒜)` of any many-sorted algebra `𝒜` (`AlgInputCircuit`,
`UniformAlgNC1Family`, Section 6.1 of `arXiv:1704.08705`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage wordStructure WordRel)
open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Empty relational vocabulary (pure ordered FO on `(Fin n, ≤, BIT)` = DLOGTIME) -/

/-- Empty relational vocabulary: formulas over `emptyLanguage` use only built-in `=`, `≤`, `BIT`. -/
@[expose] def emptyLanguage : FirstOrder.Language where
  Functions _ := Empty
  Relations _ := Empty

instance (n : ℕ) : IsEmpty (emptyLanguage.Functions n) := inferInstanceAs (IsEmpty Empty)

instance : emptyLanguage.IsRelational := fun _ => inferInstance

/-- Canonical empty-vocabulary structure on `Fin n`. -/
@[instance_reducible, expose]
def emptyStructure (n : ℕ) : emptyLanguage.Structure (Fin n) where
  funMap f := f.elim
  RelMap r := r.elim

instance instEmptyStructure (n : ℕ) : emptyLanguage.Structure (Fin n) := emptyStructure n

/-- Binary word structure on `Fin n` defined by an input bit vector `x : Fin n → Bool`. -/
@[instance_reducible, expose]
def wordStructOfFun (n : ℕ) (x : Fin n → Bool) : (wordLanguage Bool).Structure (Fin n) where
  funMap f := f.elim
  RelMap := fun {_} R xs => match R with
    | .lt => xs 0 < xs 1
    | .letter b => x (xs 0) = b

/-- Wrap a bit vector `x : Fin n → Bool` (`n > 0`) as an `OrderedStruct (wordLanguage Bool)`. -/
@[expose] def wordOrderedStructOfFun {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    OrderedStruct (wordLanguage Bool) where
  size := n
  size_pos := hn
  input := wordStructOfFun n x

/-- Wrap a non-empty binary word `w : List Bool` as an `OrderedStruct (wordLanguage Bool)`. -/
@[expose] def wordOrderedStruct (w : List Bool) (hw : 0 < w.length) :
    OrderedStruct (wordLanguage Bool) where
  size := w.length
  size_pos := hw
  input := wordStructure w

theorem wordStructOfFun_eq_wordStructure (w : List Bool) :
    wordStructOfFun w.length (fun i => w[i]) = wordStructure w := by
  ext r f x
  · exact isEmptyElim f
  · cases f with
    | lt => exact (wordStructure.relMap_ltSymb w x).symm
    | letter b => exact (wordStructure.relMap_letterSymb w b x).symm

/-- Pad a tuple `v : Fin m → Fin n` with zeros to length `d ≥ m`. -/
@[expose] def padTuple {m d n : ℕ} (hn : 0 < n) (v : Fin m → Fin n) : Fin d → Fin n :=
  fun i => if hi : i.val < m then v ⟨i.val, hi⟩ else ⟨0, hn⟩

theorem padTuple_apply {m d n : ℕ} (hn : 0 < n) (v : Fin m → Fin n) (i : Fin d) :
    padTuple hn v i = if hi : i.val < m then v ⟨i.val, hi⟩ else ⟨0, hn⟩ := by rfl

theorem padTuple_apply_lt {m d n : ℕ} (hn : 0 < n) (v : Fin m → Fin n) {i : Fin d}
    (hi : i.val < m) : padTuple hn v i = v ⟨i.val, hi⟩ := by
  simp [padTuple, hi]

theorem padTuple_apply_ge {m d n : ℕ} (hn : 0 < n) (v : Fin m → Fin n) {i : Fin d}
    (hi : m ≤ i.val) : padTuple hn v i = ⟨0, hn⟩ := by
  simp [padTuple, Nat.not_lt.mpr hi]

theorem padTuple_injective {m d n : ℕ} (hn : 0 < n) (hmd : m ≤ d) :
    Function.Injective (padTuple (d := d) (m := m) hn) := by
  intro v₁ v₂ h
  funext i
  have hi := congrFun h ⟨i.val, lt_of_lt_of_le i.isLt hmd⟩
  simpa [padTuple, i.isLt] using hi

theorem padTuple_proj_eq {m d₁ d₂ n : ℕ} (hn : 0 < n) (hd : d₁ ≤ d₂) (v : Fin m → Fin n) :
    (fun i : Fin d₁ => padTuple (d := d₂) hn v ⟨i.val, lt_of_lt_of_le i.isLt hd⟩) =
      padTuple (d := d₁) hn v := by
  funext i
  by_cases hi : i.val < m <;> simp [padTuple, hi]

/-- FO formula expressing that `u : Fin d → Fin n` is zero in coordinates `≥ m`. -/
noncomputable def isZeroTailFOM (m d : ℕ) : FOMFormula emptyLanguage (Fin d) :=
  FOMFormula.iAnd fun i : Fin d => if m ≤ i.val then FOMFormula.isZero i else FOMFormula.top

theorem isFO_isZeroTailFOM (m d : ℕ) : FOMFormula.IsFO (isZeroTailFOM m d) :=
  FOMFormula.isFO_iAnd _ fun i => by
    by_cases hi : m ≤ i.val
    · simp [hi]
    · simp [hi]

theorem realize_isZeroTailFOM {n : ℕ} (m d : ℕ) (u : Fin d → Fin n) :
    (isZeroTailFOM m d).Realize u ↔ ∀ i : Fin d, m ≤ i.val → (u i).val = 0 := by
  simp only [isZeroTailFOM, FOMFormula.realize_iAnd]
  refine forall_congr' fun i => ?_
  by_cases hi : m ≤ i.val <;> simp [hi]

/-- FO formula expressing `u = padTuple (v ∘ f)` where `u : Fin d₁`, `v : Fin d₂`,
`f : Fin m₁ → Fin m₂`. -/
noncomputable def isPadMapFOM {m₁ m₂ : ℕ} (d₁ d₂ : ℕ) (h₁ : m₁ ≤ d₁) (h₂ : m₂ ≤ d₂)
    (f : Fin m₁ → Fin m₂) : FOMFormula emptyLanguage (Fin d₁ ⊕ Fin d₂) :=
  FOMFormula.and
    (FOMFormula.iAnd fun i : Fin m₁ =>
      FOMFormula.eq (.inl ⟨i.val, lt_of_lt_of_le i.isLt h₁⟩)
        (.inr ⟨(f i).val, lt_of_lt_of_le (f i).isLt h₂⟩))
    ((isZeroTailFOM m₁ d₁).relabel Sum.inl)

theorem isFO_isPadMapFOM {m₁ m₂ : ℕ} (d₁ d₂ : ℕ) (h₁ : m₁ ≤ d₁) (h₂ : m₂ ≤ d₂)
    (f : Fin m₁ → Fin m₂) : FOMFormula.IsFO (isPadMapFOM d₁ d₂ h₁ h₂ f) :=
  ⟨FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _,
    FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM m₁ d₁)⟩

theorem realize_isPadMapFOM {n : ℕ} (hn : 0 < n) {m₁ m₂ : ℕ} (d₁ d₂ : ℕ)
    (h₁ : m₁ ≤ d₁) (h₂ : m₂ ≤ d₂) (f : Fin m₁ → Fin m₂)
    (u : Fin d₁ → Fin n) (v : Fin m₂ → Fin n) :
    (isPadMapFOM d₁ d₂ h₁ h₂ f).Realize (Sum.elim u (padTuple (d := d₂) hn v)) ↔
      u = padTuple (d := d₁) hn (v ∘ f) := by
  simp only [isPadMapFOM, FOMFormula.realize_and, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
    FOMFormula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
  have htail : (isZeroTailFOM m₁ d₁).Realize
      (Sum.elim u (padTuple (d := d₂) hn v) ∘ (Sum.inl : Fin d₁ → Fin d₁ ⊕ Fin d₂)) ↔
      ∀ i : Fin d₁, m₁ ≤ i.val → (u i).val = 0 := realize_isZeroTailFOM m₁ d₁ u
  rw [htail]
  constructor
  · rintro ⟨heq, hzero⟩
    funext i
    by_cases hi : i.val < m₁
    · have h' := heq ⟨i.val, hi⟩
      simp only [padTuple, (f ⟨i.val, hi⟩).isLt, ↓reduceDIte] at h'
      simp [padTuple, hi, h']
    · simp only [padTuple, hi, ↓reduceDIte]
      exact Fin.ext (hzero i (Nat.le_of_not_lt hi))
  · rintro rfl
    refine ⟨fun i => ?_, fun i hi => by simp [padTuple_apply_ge hn _ hi]⟩
    simp [padTuple, i.isLt, (f i).isLt]

/-! ### Unbounded fan-in `TC⁰` circuits and DLOGTIME-uniform (= FO-uniform) `TC⁰` -/

/-- Gate kinds for unbounded fan-in threshold circuits (`TC⁰`). -/
inductive TC0GateKind : Type where
  /-- Boolean input gate `x_i`. -/
  | input : TC0GateKind
  /-- Boolean constant gate (`false` or `true`). -/
  | const (b : Bool) : TC0GateKind
  /-- Negation gate (negates the disjunction of its inputs; unary when fan-in is 1). -/
  | not : TC0GateKind
  /-- Unbounded fan-in conjunction `⋀`. -/
  | and : TC0GateKind
  /-- Unbounded fan-in disjunction `⋁`. -/
  | or : TC0GateKind
  /-- Unbounded fan-in strict majority gate `MAJ`. -/
  | maj : TC0GateKind
  deriving DecidableEq

/-- An unbounded fan-in threshold circuit on finite gate set `Gate` with `n` Boolean inputs,
explicitly layered to guarantee acyclicity and depth `≤ depth`. -/
structure TC0Circuit (Gate : Type) [Fintype Gate] [DecidableEq Gate] (n : ℕ) where
  /-- Maximum circuit depth. -/
  depth : ℕ
  /-- Topological layer of each gate (`0 ≤ level g ≤ depth`). -/
  level : Gate → Fin (depth + 1)
  /-- Gate type of each gate. -/
  kind : Gate → TC0GateKind
  /-- Input coordinate read by each input gate. -/
  inputPos : Gate → Fin n
  /-- Wire relation `edge g h`: `h` feeds into `g`. -/
  edge : Gate → Gate → Prop
  /-- Every wire goes strictly downward in layer (acyclicity + depth bound). -/
  level_lt : ∀ g h, edge g h → level h < level g

namespace TC0Circuit

variable {Gate : Type} [Fintype Gate] [DecidableEq Gate] {n : ℕ}

/-- Cardinality of a classical predicate on a finite type. -/
noncomputable def cardPred {α : Type*} [Fintype α] (P : α → Prop) : ℕ := by
  classical exact (Finset.univ.filter P).card

theorem cardPred_eq_filter_card {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    cardPred P = (Finset.univ.filter P).card := by
  unfold cardPred
  congr 1
  apply Finset.filter_congr_decidable

theorem cardPred_congr {α : Type*} [Fintype α] {P Q : α → Prop} (h : ∀ a, P a ↔ Q a) :
    cardPred P = cardPred Q := by
  classical
  rw [cardPred_eq_filter_card, cardPred_eq_filter_card]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact h a

/-- Layer-bounded evaluation helper for `TC0Circuit`. -/
noncomputable def evalAt (C : TC0Circuit Gate n) (x : Fin n → Bool) : ℕ → Gate → Bool
  | 0, g => match C.kind g with
      | .input => x (C.inputPos g)
      | .const b => b
      | .not => true
      | .and => true
      | .or => false
      | .maj => false
  | l + 1, g =>
      match C.kind g with
      | .input => x (C.inputPos g)
      | .const b => b
      | .not => @decide (¬ ∃ h, C.edge g h ∧ C.evalAt x l h = true) (Classical.propDecidable _)
      | .and => @decide (∀ h, C.edge g h → C.evalAt x l h = true) (Classical.propDecidable _)
      | .or => @decide (∃ h, C.edge g h ∧ C.evalAt x l h = true) (Classical.propDecidable _)
      | .maj => decide (cardPred (fun h => C.edge g h) <
          2 * cardPred (fun h => C.edge g h ∧ C.evalAt x l h = true))

theorem evalAt_eq_of_le (C : TC0Circuit Gate n) (x : Fin n → Bool) :
    ∀ (l₁ l₂ : ℕ) (g : Gate), (C.level g).val ≤ l₁ → (C.level g).val ≤ l₂ →
      C.evalAt x l₁ g = C.evalAt x l₂ g
  | 0, 0, _, _, _ => rfl
  | 0, l₂ + 1, g, h₁, _ => by
      have hno : ∀ h, ¬ C.edge g h := fun h he => by
        have := C.level_lt g h he; omega
      cases hk : C.kind g with
      | maj =>
          simp only [evalAt, hk]
          have h0 : cardPred (fun h => C.edge g h ∧ C.evalAt x l₂ h = true) = 0 := by
            classical
            rw [cardPred_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun h _ hh => hno h hh.1
          rw [h0]
          simp
      | _ => simp [evalAt, hk, hno]
  | l₁ + 1, 0, g, _, h₂ => by
      have hno : ∀ h, ¬ C.edge g h := fun h he => by
        have := C.level_lt g h he; omega
      cases hk : C.kind g with
      | maj =>
          simp only [evalAt, hk]
          have h0 : cardPred (fun h => C.edge g h ∧ C.evalAt x l₁ h = true) = 0 := by
            classical
            rw [cardPred_eq_filter_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            exact fun h _ hh => hno h hh.1
          rw [h0]
          simp
      | _ => simp [evalAt, hk, hno]
  | l₁ + 1, l₂ + 1, g, h₁, h₂ => by
      have hch : ∀ h, C.edge g h → C.evalAt x l₁ h = C.evalAt x l₂ h := fun h he => by
        have hlt : (C.level h).val < (C.level g).val := C.level_lt g h he
        exact C.evalAt_eq_of_le x l₁ l₂ h (by omega) (by omega)
      cases hk : C.kind g with
      | input => simp [evalAt, hk]
      | const b => simp [evalAt, hk]
      | not =>
          simp only [evalAt, hk, decide_eq_decide]
          exact not_congr (exists_congr fun h => and_congr_right fun he => by rw [hch h he])
      | and =>
          simp only [evalAt, hk, decide_eq_decide]
          exact forall_congr' fun h => imp_congr_right fun he => by rw [hch h he]
      | or =>
          simp only [evalAt, hk, decide_eq_decide]
          exact exists_congr fun h => and_congr_right fun he => by rw [hch h he]
      | maj =>
          simp only [evalAt, hk, decide_eq_decide]
          rw [cardPred_congr (fun h => and_congr_right fun he => by rw [hch h he])]

/-- Bottom-up value of gate `g` on Boolean input `x : Fin n → Bool`. -/
noncomputable def evalGate (C : TC0Circuit Gate n) (x : Fin n → Bool) (g : Gate) : Bool :=
  C.evalAt x (C.level g).val g

theorem evalGate_eq_evalAt (C : TC0Circuit Gate n) (x : Fin n → Bool) (g : Gate) {l : ℕ}
    (hl : (C.level g).val ≤ l) : C.evalGate x g = C.evalAt x l g :=
  C.evalAt_eq_of_le x (C.level g).val l g le_rfl hl

theorem evalGate_input (C : TC0Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .input) : C.evalGate x g = x (C.inputPos g) := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp [evalAt, hk]

theorem evalGate_const (C : TC0Circuit Gate n) (x : Fin n → Bool) {g : Gate} {b : Bool}
    (hk : C.kind g = .const b) : C.evalGate x g = b := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp [evalAt, hk]

theorem evalGate_not (C : TC0Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .not) :
    (C.evalGate x g = true) ↔ ¬ ∃ h, C.edge g h ∧ C.evalGate x h = true := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk, decide_eq_true_eq]
  refine not_congr (exists_congr fun h => and_congr_right fun he => ?_)
  have hlt : (C.level h).val ≤ (C.level g).val := Nat.le_of_lt (C.level_lt g h he)
  rw [C.evalGate_eq_evalAt x h hlt]

theorem evalGate_and (C : TC0Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .and) :
    (C.evalGate x g = true) ↔ ∀ h, C.edge g h → C.evalGate x h = true := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk, decide_eq_true_eq]
  refine forall_congr' fun h => imp_congr_right fun he => ?_
  have hlt : (C.level h).val ≤ (C.level g).val := Nat.le_of_lt (C.level_lt g h he)
  rw [C.evalGate_eq_evalAt x h hlt]

theorem evalGate_or (C : TC0Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .or) :
    (C.evalGate x g = true) ↔ ∃ h, C.edge g h ∧ C.evalGate x h = true := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk, decide_eq_true_eq]
  refine exists_congr fun h => and_congr_right fun he => ?_
  have hlt : (C.level h).val ≤ (C.level g).val := Nat.le_of_lt (C.level_lt g h he)
  rw [C.evalGate_eq_evalAt x h hlt]

theorem evalGate_maj (C : TC0Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .maj) :
    (C.evalGate x g = true) ↔
      cardPred (fun h => C.edge g h) <
        2 * cardPred (fun h => C.edge g h ∧ C.evalGate x h = true) := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk, decide_eq_true_eq]
  rw [cardPred_congr (fun h => and_congr_right fun he => by
    rw [← C.evalGate_eq_evalAt x h (Nat.le_of_lt (C.level_lt g h he))])]

/-- Subcircuit simulation: if a subset `S` of gates in `C₂` projects to `C₁` with matching levels,
kinds, inputs, and edges landing exclusively in the canonical embedding `emb`, then every gate in
`S` evaluates identically to its projection in `C₁`. -/
theorem evalGate_eq_of_embed {Gate₁ Gate₂ : Type} [Fintype Gate₁] [DecidableEq Gate₁]
    [Fintype Gate₂] [DecidableEq Gate₂] {n : ℕ}
    (C₁ : TC0Circuit Gate₁ n) (C₂ : TC0Circuit Gate₂ n) (x : Fin n → Bool)
    (S : Gate₂ → Prop) (proj : ∀ g₂, S g₂ → Gate₁) (emb : Gate₁ → Gate₂)
    (hemb_S : ∀ h, S (emb h))
    (hproj_emb : ∀ h, proj (emb h) (hemb_S h) = h)
    (hlevel : ∀ g₂ (hg : S g₂), (C₂.level g₂).val = (C₁.level (proj g₂ hg)).val)
    (hkind : ∀ g₂ (hg : S g₂), C₂.kind g₂ = C₁.kind (proj g₂ hg))
    (hinput : ∀ g₂ (hg : S g₂), C₂.inputPos g₂ = C₁.inputPos (proj g₂ hg))
    (hedge : ∀ g₂ (hg : S g₂) h₂,
      C₂.edge g₂ h₂ ↔ ∃ h₁, C₁.edge (proj g₂ hg) h₁ ∧ h₂ = emb h₁) :
    ∀ g₂ (hg : S g₂), C₂.evalGate x g₂ = C₁.evalGate x (proj g₂ hg) := by
  classical
  have hemb_inj : Function.Injective emb := fun h₁ h₂ heq => by
    have h1 := hproj_emb h₁
    have h2 := hproj_emb h₂
    rw [← h1, ← h2]
    congr 1
  have haux : ∀ (l : ℕ) g₂ (hg : S g₂), (C₁.level (proj g₂ hg)).val ≤ l →
      C₂.evalGate x g₂ = C₁.evalGate x (proj g₂ hg) := by
    intro l
    induction l with
    | zero =>
        intro g₂ hg hl
        have h1 : (C₁.level (proj g₂ hg)).val = 0 := by omega
        have h2 : (C₂.level g₂).val = 0 := (hlevel g₂ hg).trans h1
        simp only [TC0Circuit.evalGate, h1, h2, TC0Circuit.evalAt, hkind g₂ hg, hinput g₂ hg]
    | succ l ih =>
        intro g₂ hg hl
        have hch : ∀ h₁, C₁.edge (proj g₂ hg) h₁ →
            C₂.evalGate x (emb h₁) = C₁.evalGate x h₁ := fun h₁ he => by
          have hlt := C₁.level_lt _ _ he
          have h1 := ih (emb h₁) (hemb_S h₁) (by rw [hproj_emb]; omega)
          rwa [hproj_emb] at h1
        cases hk : C₁.kind (proj g₂ hg) with
        | input =>
            rw [C₂.evalGate_input x ((hkind g₂ hg).trans hk), C₁.evalGate_input x hk, hinput g₂ hg]
        | const b =>
            rw [C₂.evalGate_const x ((hkind g₂ hg).trans hk), C₁.evalGate_const x hk]
        | not =>
            rw [Bool.eq_iff_iff, C₂.evalGate_not x ((hkind g₂ hg).trans hk), C₁.evalGate_not x hk]
            refine not_congr ⟨fun ⟨h₂, he, hv⟩ => ?_, fun ⟨h₁, he, hv⟩ => ?_⟩
            · obtain ⟨h₁, he₁, rfl⟩ := (hedge g₂ hg h₂).mp he
              exact ⟨h₁, he₁, by rwa [hch h₁ he₁] at hv⟩
            · exact ⟨emb h₁, (hedge g₂ hg _).mpr ⟨h₁, he, rfl⟩, by rwa [hch h₁ he]⟩
        | and =>
            rw [Bool.eq_iff_iff, C₂.evalGate_and x ((hkind g₂ hg).trans hk), C₁.evalGate_and x hk]
            refine ⟨fun hAll h₁ he₁ => ?_, fun hAll h₂ he₂ => ?_⟩
            · have := hAll (emb h₁) ((hedge g₂ hg _).mpr ⟨h₁, he₁, rfl⟩)
              rwa [hch h₁ he₁] at this
            · obtain ⟨h₁, he₁, rfl⟩ := (hedge g₂ hg h₂).mp he₂
              rw [hch h₁ he₁]; exact hAll h₁ he₁
        | or =>
            rw [Bool.eq_iff_iff, C₂.evalGate_or x ((hkind g₂ hg).trans hk), C₁.evalGate_or x hk]
            refine ⟨fun ⟨h₂, he, hv⟩ => ?_, fun ⟨h₁, he, hv⟩ => ?_⟩
            · obtain ⟨h₁, he₁, rfl⟩ := (hedge g₂ hg h₂).mp he
              exact ⟨h₁, he₁, by rwa [hch h₁ he₁] at hv⟩
            · exact ⟨emb h₁, (hedge g₂ hg _).mpr ⟨h₁, he, rfl⟩, by rwa [hch h₁ he]⟩
        | maj =>
            rw [Bool.eq_iff_iff, C₂.evalGate_maj x ((hkind g₂ hg).trans hk), C₁.evalGate_maj x hk]
            simp only [cardPred_eq_filter_card]
            have htot : (Finset.univ.filter fun h₂ => C₂.edge g₂ h₂).card =
                (Finset.univ.filter fun h₁ => C₁.edge (proj g₂ hg) h₁).card :=
              (Finset.card_bij (fun h₁ _ => emb h₁)
                (fun h₁ hh => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
                  exact (hedge g₂ hg _).mpr ⟨h₁, hh, rfl⟩)
                (fun _ _ _ _ h => hemb_inj h)
                (fun h₂ hh => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
                  obtain ⟨h₁, he₁, rfl⟩ := (hedge g₂ hg h₂).mp hh
                  exact ⟨h₁, by simp [he₁], rfl⟩)).symm
            have htrue :
                (Finset.univ.filter fun h₂ => C₂.edge g₂ h₂ ∧ C₂.evalGate x h₂ = true).card =
                (Finset.univ.filter fun h₁ =>
                  C₁.edge (proj g₂ hg) h₁ ∧ C₁.evalGate x h₁ = true).card :=
              (Finset.card_bij (fun h₁ _ => emb h₁)
                (fun h₁ hh => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
                  exact ⟨(hedge g₂ hg _).mpr ⟨h₁, hh.1, rfl⟩,
                    by rw [hch h₁ hh.1]; exact hh.2⟩)
                (fun _ _ _ _ h => hemb_inj h)
                (fun h₂ hh => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
                  obtain ⟨h₁, he₁, rfl⟩ := (hedge g₂ hg h₂).mp hh.1
                  exact ⟨h₁, by
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                    exact ⟨he₁, by rw [← hch h₁ he₁]; exact hh.2⟩, rfl⟩)).symm
            rw [htot, htrue]
  exact fun g₂ hg => haux (C₁.level (proj g₂ hg)).val g₂ hg le_rfl

end TC0Circuit

/-- A DLOGTIME-uniform (= FO-uniform) `TC⁰` circuit family with `m` free position parameters:
constant depth `depth`, polynomial size `tags * n ^ dim`, pure ordered-FO (`IsFO`) direct
connection formulas on `(Fin n, ≤, BIT)`, computing `P n hn x v` at gate `(outTag, padTuple v)`. -/
structure UniformTC0MultiFamily (m : ℕ)
    (P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop) where
  /-- Constant circuit depth. -/
  depth : ℕ
  /-- Constant number of gate tags. -/
  tags : ℕ
  /-- Polynomial exponent for gate tuples. -/
  dim : ℕ
  /-- Tuple dimension is at least the number of free parameters. -/
  dim_ge : m ≤ dim
  /-- Designated output tag. -/
  outTag : Fin tags
  /-- The `n`-th circuit on gate set `Fin tags × (Fin dim → Fin n)`. -/
  circuit : ∀ n, 0 < n → TC0Circuit (Fin tags × (Fin dim → Fin n)) n
  /-- Constant depth across all input lengths. -/
  depth_eq : ∀ n hn, (circuit n hn).depth = depth
  /-- FO-uniform gate-kind predicates. -/
  kindFormula : Fin tags → TC0GateKind → FOMFormula emptyLanguage (Fin dim)
  kind_isFO : ∀ t k, FOMFormula.IsFO (kindFormula t k)
  kind_spec : ∀ n hn t k u, (circuit n hn).kind (t, u) = k ↔ (kindFormula t k).Realize u
  /-- FO-uniform input-wire predicate. -/
  inputFormula : Fin tags → FOMFormula emptyLanguage (Fin dim ⊕ Fin 1)
  input_isFO : ∀ t, FOMFormula.IsFO (inputFormula t)
  input_spec : ∀ n hn t u (i : Fin n),
    (circuit n hn).kind (t, u) = .input →
      ((circuit n hn).inputPos (t, u) = i ↔ (inputFormula t).Realize (Sum.elim u fun _ => i))
  /-- FO-uniform direct-connection predicate. -/
  edgeFormula : Fin tags → Fin tags → FOMFormula emptyLanguage (Fin dim ⊕ Fin dim)
  edge_isFO : ∀ t₁ t₂, FOMFormula.IsFO (edgeFormula t₁ t₂)
  edge_spec : ∀ n hn t₁ t₂ u₁ u₂,
    (circuit n hn).edge (t₁, u₁) (t₂, u₂) ↔ (edgeFormula t₁ t₂).Realize (Sum.elim u₁ u₂)
  /-- Exact functional correctness at the output gate `(outTag, padTuple v)`. -/
  computes : ∀ n hn x v,
    ((circuit n hn).evalGate x (outTag, padTuple (d := dim) hn v) = true) ↔ P n hn x v

/-- A decision problem on non-empty binary inputs belongs to DLOGTIME-uniform (= FO-uniform)
`TC⁰`. -/
@[expose] def InUniformTC0 (P : ∀ n, 0 < n → (Fin n → Bool) → Prop) : Prop :=
  Nonempty (UniformTC0MultiFamily 0 fun n hn x _ => P n hn x)

namespace UniformTC0MultiFamily

/-- Constant-depth 0-layer circuit for any pure ordered-FO predicate `φ` on `(Fin n, ≤, BIT)`. -/
noncomputable def ofPureFO {m : ℕ} (φ : FOMFormula emptyLanguage (Fin m)) (hφ : FOMFormula.IsFO φ) :
    UniformTC0MultiFamily m (fun _ _ _ v => φ.Realize v) where
  depth := 0
  tags := 1
  dim := m
  dim_ge := le_rfl
  outTag := 0
  circuit n hn :=
    { depth := 0
      level := fun _ => 0
      kind := fun g => .const (@decide (φ.Realize g.2) (Classical.propDecidable _))
      inputPos := fun _ => ⟨0, hn⟩
      edge := fun _ _ => False
      level_lt := fun _ _ h => h.elim }
  depth_eq _ _ := rfl
  kindFormula _ k := match k with
    | .const true => φ
    | .const false => φ.not
    | _ => .bot
  kind_isFO _ k := by
    cases k with
    | const b => cases b <;> exact hφ
    | _ => exact FOMFormula.isFO_bot
  kind_spec n _ _ k u := by
    cases k with
    | const b => cases b <;> simp
    | input | not | and | or | maj => simp
  inputFormula _ := .bot
  input_isFO _ := FOMFormula.isFO_bot
  input_spec _ _ _ _ _ h := by cases h
  edgeFormula _ _ := .bot
  edge_isFO _ _ := FOMFormula.isFO_bot
  edge_spec _ _ _ _ _ _ := by simp
  computes n hn x v := by
    have hp : padTuple (d := m) hn v = v := by
      funext i; exact padTuple_apply_lt hn v i.isLt
    rw [TC0Circuit.evalGate_const _ _ rfl, hp]
    simp

/-- Constant-depth 0-layer circuit reading input bit `x (v idx)`. -/
noncomputable def ofInput {m : ℕ} (idx : Fin m) :
    UniformTC0MultiFamily m (fun _ _ x v => x (v idx) = true) where
  depth := 0
  tags := 1
  dim := m
  dim_ge := le_rfl
  outTag := 0
  circuit n _ :=
    { depth := 0
      level := fun _ => 0
      kind := fun _ => .input
      inputPos := fun g => g.2 idx
      edge := fun _ _ => False
      level_lt := fun _ _ h => h.elim }
  depth_eq _ _ := rfl
  kindFormula _ k := if k = .input then .top else .bot
  kind_isFO _ k := by split_ifs <;> simp
  kind_spec _ _ _ k _ := by cases k <;> simp
  inputFormula _ := FOMFormula.eq (.inl idx) (.inr 0)
  input_isFO _ := FOMFormula.isFO_eq _ _
  input_spec _ _ _ _ _ _ := by simp
  edgeFormula _ _ := .bot
  edge_isFO _ _ := FOMFormula.isFO_bot
  edge_spec _ _ _ _ _ _ := by simp
  computes n hn x v := by
    rw [TC0Circuit.evalGate_input _ _ rfl]
    simp [padTuple_apply_lt hn v idx.isLt]

/-- Add a single uniform top layer on top of an existing `UniformTC0MultiFamily`. -/
noncomputable def addLayer {m m' : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    {Q : ∀ n, 0 < n → (Fin n → Bool) → (Fin m' → Fin n) → Prop}
    (F : UniformTC0MultiFamily m P)
    (topKind : TC0GateKind) (hne : topKind ≠ .input)
    (topEdge : FOMFormula emptyLanguage (Fin (max F.dim m') ⊕ Fin (max F.dim m')))
    (htopEdge : FOMFormula.IsFO topEdge)
    (hspec : ∀ n hn x (v : Fin m' → Fin n),
      (match topKind with
       | .input => False
       | .const b => b = true
       | .not => ¬ ∃ u, topEdge.Realize (Sum.elim (padTuple hn v) u) ∧
           (F.circuit n hn).evalGate x (F.outTag,
             fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩) = true
       | .and => ∀ u, topEdge.Realize (Sum.elim (padTuple hn v) u) →
           (F.circuit n hn).evalGate x (F.outTag,
             fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩) = true
       | .or => ∃ u, topEdge.Realize (Sum.elim (padTuple hn v) u) ∧
           (F.circuit n hn).evalGate x (F.outTag,
             fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩) = true
       | .maj =>
           TC0Circuit.cardPred (fun u => topEdge.Realize (Sum.elim (padTuple hn v) u)) <
             2 * TC0Circuit.cardPred (fun u => topEdge.Realize (Sum.elim (padTuple hn v) u) ∧
               (F.circuit n hn).evalGate x (F.outTag,
                 fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩) = true)) ↔
      Q n hn x v) :
    UniformTC0MultiFamily m' Q := by
  let D := max F.dim m'
  let toOld : Fin F.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩
  let tagEquiv : Fin (F.tags + 1) ≃ Option (Fin F.tags) := finSuccEquivLast
  let mkCirc : ∀ n, 0 < n → TC0Circuit (Fin (F.tags + 1) × (Fin D → Fin n)) n := fun n hn =>
    { depth := F.depth + 1
      level := fun g =>
        match tagEquiv g.1 with
        | none => Fin.last (F.depth + 1)
        | some s =>
            ⟨((F.circuit n hn).level (s, g.2 ∘ toOld)).val, by
              have hlt := ((F.circuit n hn).level (s, g.2 ∘ toOld)).isLt
              have hd := F.depth_eq n hn; omega⟩
      kind := fun g =>
        match tagEquiv g.1 with
        | none => topKind
        | some s => (F.circuit n hn).kind (s, g.2 ∘ toOld)
      inputPos := fun g =>
        match tagEquiv g.1 with
        | none => ⟨0, hn⟩
        | some s => (F.circuit n hn).inputPos (s, g.2 ∘ toOld)
      edge := fun g₁ g₂ =>
        match tagEquiv g₁.1, tagEquiv g₂.1 with
        | none, some s₂ => s₂ = F.outTag ∧ topEdge.Realize (Sum.elim g₁.2 g₂.2)
        | some s₁, some s₂ =>
            (F.circuit n hn).edge (s₁, g₁.2 ∘ toOld) (s₂, g₂.2 ∘ toOld) ∧
              ∀ i : Fin D, F.dim ≤ i.val → (g₂.2 i).val = 0
        | _, _ => False
      level_lt := fun g₁ g₂ he => by
        cases h1 : tagEquiv g₁.1 with
        | none =>
            cases h2 : tagEquiv g₂.1 with
            | none => simp [h1, h2] at he
            | some s₂ =>
                simp only [Fin.lt_def, Fin.val_last]
                have hlt := ((F.circuit n hn).level (s₂, g₂.2 ∘ toOld)).isLt
                have hd := F.depth_eq n hn; omega
        | some s₁ =>
            cases h2 : tagEquiv g₂.1 with
            | none => simp [h1, h2] at he
            | some s₂ =>
                simp only [h1, h2] at he ⊢
                exact (F.circuit n hn).level_lt _ _ he.1 }
  refine
    { depth := F.depth + 1
      tags := F.tags + 1
      dim := D
      dim_ge := Nat.le_max_right _ _
      outTag := tagEquiv.symm none
      circuit := mkCirc
      depth_eq := fun _ _ => rfl
      kindFormula := fun t k =>
        match tagEquiv t with
        | none => if k = topKind then .top else .bot
        | some s => (F.kindFormula s k).relabel toOld
      kind_isFO := fun t k => by
        cases tagEquiv t with
        | none => dsimp only; split_ifs <;> simp
        | some s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s k)
      kind_spec := fun n hn t k u => by
        simp only [mkCirc]
        cases tagEquiv t with
        | none =>
            by_cases hk : k = topKind
            · subst hk; simp
            · simp [hk, Ne.symm hk]
        | some s =>
            simp only [FOMFormula.realize_relabel]
            exact F.kind_spec n hn s k (u ∘ toOld)
      inputFormula := fun t =>
        match tagEquiv t with
        | none => .bot
        | some s => (F.inputFormula s).relabel (Sum.map toOld id)
      input_isFO := fun t => by
        cases tagEquiv t with
        | none => exact FOMFormula.isFO_bot
        | some s => exact FOMFormula.isFO_relabel _ _ (F.input_isFO s)
      input_spec := fun n hn t u i hk => by
        simp only [mkCirc] at hk ⊢
        cases h : tagEquiv t with
        | none => simp only [h] at hk; exact absurd hk hne
        | some s =>
            simp only [h] at hk
            simp only [FOMFormula.realize_relabel]
            have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.map toOld id) =
                Sum.elim (u ∘ toOld) (fun _ => i) := by funext z; cases z <;> rfl
            rw [hcomp]
            exact F.input_spec n hn s (u ∘ toOld) i hk
      edgeFormula := fun t₁ t₂ =>
        match tagEquiv t₁, tagEquiv t₂ with
        | none, some s₂ => if s₂ = F.outTag then topEdge else .bot
        | some s₁, some s₂ =>
            FOMFormula.and ((F.edgeFormula s₁ s₂).relabel (Sum.map toOld toOld))
              ((isZeroTailFOM F.dim D).relabel Sum.inr)
        | _, _ => .bot
      edge_isFO := fun t₁ t₂ => by
        cases tagEquiv t₁ with
        | none =>
            cases tagEquiv t₂ with
            | none => exact FOMFormula.isFO_bot
            | some s₂ => dsimp only; split_ifs <;> [exact htopEdge; exact FOMFormula.isFO_bot]
        | some s₁ =>
            cases tagEquiv t₂ with
            | none => exact FOMFormula.isFO_bot
            | some s₂ =>
                exact ⟨FOMFormula.isFO_relabel _ _ (F.edge_isFO s₁ s₂),
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM F.dim D)⟩
      edge_spec := fun n hn t₁ t₂ u₁ u₂ => by
        simp only [mkCirc]
        cases tagEquiv t₁ with
        | none =>
            cases tagEquiv t₂ with
            | none => simp
            | some s₂ => by_cases hs : s₂ = F.outTag <;> simp [hs]
        | some s₁ =>
            cases tagEquiv t₂ with
            | none => simp
            | some s₂ =>
                simp only [FOMFormula.realize_and, FOMFormula.realize_relabel]
                have hcomp : (Sum.elim u₁ u₂ ∘ Sum.map toOld toOld) =
                    Sum.elim (u₁ ∘ toOld) (u₂ ∘ toOld) := by funext z; cases z <;> rfl
                rw [hcomp]
                exact and_congr (F.edge_spec n hn s₁ s₂ (u₁ ∘ toOld) (u₂ ∘ toOld))
                  (realize_isZeroTailFOM F.dim D u₂).symm
      computes := fun n hn x v => ?_ }
  classical
  have hold : ∀ (s : Fin F.tags) (u : Fin D → Fin n),
      (mkCirc n hn).evalGate x (tagEquiv.symm (some s), u) =
        (F.circuit n hn).evalGate x (s, u ∘ toOld) := by
    let S : Fin (F.tags + 1) × (Fin D → Fin n) → Prop := fun g => ∃ s, tagEquiv g.1 = some s
    let proj : ∀ g, S g → Fin F.tags × (Fin F.dim → Fin n) :=
      fun g hg => (Classical.choose hg, g.2 ∘ toOld)
    let emb : Fin F.tags × (Fin F.dim → Fin n) → Fin (F.tags + 1) × (Fin D → Fin n) :=
      fun h => (tagEquiv.symm (some h.1), padTuple (d := D) hn h.2)
    have hpt : ∀ g (hg : S g), tagEquiv g.1 = some (proj g hg).1 := fun g hg =>
      Classical.choose_spec hg
    have hsim := TC0Circuit.evalGate_eq_of_embed (F.circuit n hn) (mkCirc n hn) x S proj emb
      (fun h => ⟨h.1, by simp [emb]⟩)
      (fun h => Prod.ext (by
        have h1 := hpt (emb h) ⟨h.1, by simp [emb]⟩
        simp only [emb, Equiv.apply_symm_apply] at h1
        injection h1 with h1'; exact h1'.symm)
        (funext fun i => padTuple_apply_lt hn h.2 i.isLt))
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg h₂ => by
        rcases h₂ with ⟨t₂, u₂⟩
        simp only [mkCirc, hpt g hg]
        cases ht₂ : tagEquiv t₂ with
        | none =>
            exact ⟨False.elim, fun ⟨_, _, heq⟩ => by
              have := congrArg tagEquiv (Prod.mk.inj heq).1; simp [ht₂] at this⟩
        | some s₂ =>
            constructor
            · rintro ⟨he, hzero⟩
              refine ⟨(s₂, u₂ ∘ toOld), he, Prod.ext (tagEquiv.injective (by simp [ht₂, emb])) ?_⟩
              dsimp only [emb]
              funext i
              by_cases hi : i.val < F.dim
              · rw [padTuple_apply_lt hn _ hi]; rfl
              · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                exact Fin.ext (hzero i (Nat.le_of_not_lt hi))
            · rintro ⟨⟨s₂', w⟩, he, heq⟩
              have hs2 : s₂ = s₂' := by
                have := congrArg tagEquiv (Prod.mk.inj heq).1
                simp only [ht₂, Equiv.apply_symm_apply] at this
                injection this
              subst hs2
              have hu2 : u₂ = padTuple (d := D) hn w := (Prod.mk.inj heq).2
              subst hu2
              have hp : padTuple (d := D) hn w ∘ toOld = w :=
                funext fun i => padTuple_apply_lt hn w i.isLt
              exact ⟨by rwa [hp], fun i hi => by simp [padTuple_apply_ge hn w hi]⟩)
    intro s u
    have hS : S (tagEquiv.symm (some s), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toOld) := Prod.ext (by
      have h2 := hpt _ hS
      simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; exact h2'.symm) rfl
    rwa [hpr] at h1
  have htop_edge : ∀ g₂ : Fin (F.tags + 1) × (Fin D → Fin n),
      (mkCirc n hn).edge (tagEquiv.symm none, padTuple (d := D) hn v) g₂ ↔
        ∃ u : Fin D → Fin n, topEdge.Realize (Sum.elim (padTuple (d := D) hn v) u) ∧
          g₂ = (tagEquiv.symm (some F.outTag), u) := by
    rintro ⟨t₂, u₂⟩
    simp only [mkCirc, Equiv.apply_symm_apply]
    cases ht₂ : tagEquiv t₂ with
    | none =>
        exact ⟨False.elim, fun ⟨_, _, heq⟩ => by
          have := congrArg tagEquiv (Prod.mk.inj heq).1; simp [ht₂] at this⟩
    | some s₂ =>
        constructor
        · rintro ⟨rfl, he⟩
          exact ⟨u₂, he, Prod.ext (tagEquiv.injective (by simp [ht₂])) rfl⟩
        · rintro ⟨_, he, heq⟩
          have hs2 : s₂ = F.outTag := by
            have := congrArg tagEquiv (Prod.mk.inj heq).1
            simp only [ht₂, Equiv.apply_symm_apply] at this; injection this
          have hu2 : u₂ = _ := (Prod.mk.inj heq).2
          exact ⟨hs2, hu2 ▸ he⟩
  have hval_old : ∀ u : Fin D → Fin n,
      (mkCirc n hn).evalGate x (tagEquiv.symm (some F.outTag), u) =
        (F.circuit n hn).evalGate x (F.outTag, u ∘ toOld) := fun u => hold F.outTag u
  rw [← hspec n hn x v]
  cases topKind with
  | input => exact absurd rfl hne
  | const b => rw [(mkCirc n hn).evalGate_const x (b := b) (by simp [mkCirc])]
  | not =>
      rw [(mkCirc n hn).evalGate_not x (by simp [mkCirc])]
      refine not_congr ⟨fun ⟨g₂, he, hv⟩ => ?_, fun ⟨u, heu, hv⟩ => ?_⟩
      · obtain ⟨u, heu, rfl⟩ := (htop_edge g₂).mp he
        exact ⟨u, heu, by rwa [hval_old] at hv⟩
      · exact ⟨_, (htop_edge _).mpr ⟨u, heu, rfl⟩, by rwa [hval_old]⟩
  | and =>
      rw [(mkCirc n hn).evalGate_and x (by simp [mkCirc])]
      refine ⟨fun hAll u heu => ?_, fun hAll g₂ he => ?_⟩
      · have := hAll _ ((htop_edge _).mpr ⟨u, heu, rfl⟩)
        rwa [hval_old] at this
      · obtain ⟨u, heu, rfl⟩ := (htop_edge g₂).mp he
        rw [hval_old]; exact hAll u heu
  | or =>
      rw [(mkCirc n hn).evalGate_or x (by simp [mkCirc])]
      refine ⟨fun ⟨g₂, he, hv⟩ => ?_, fun ⟨u, heu, hv⟩ => ?_⟩
      · obtain ⟨u, heu, rfl⟩ := (htop_edge g₂).mp he
        exact ⟨u, heu, by rwa [hval_old] at hv⟩
      · exact ⟨_, (htop_edge _).mpr ⟨u, heu, rfl⟩, by rwa [hval_old]⟩
  | maj =>
      rw [(mkCirc n hn).evalGate_maj x (by simp [mkCirc])]
      simp only [TC0Circuit.cardPred_eq_filter_card]
      have htot :
          (Finset.univ.filter fun g₂ =>
            (mkCirc n hn).edge (tagEquiv.symm none, padTuple (d := D) hn v) g₂).card =
          (Finset.univ.filter fun u : Fin D → Fin n =>
            topEdge.Realize (Sum.elim (padTuple (d := D) hn v) u)).card :=
        (Finset.card_bij (fun u _ => (tagEquiv.symm (some F.outTag), u))
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact (htop_edge _).mpr ⟨u, hu, rfl⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
          (fun g₂ hg₂ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₂
            obtain ⟨u, heu, rfl⟩ := (htop_edge g₂).mp hg₂
            exact ⟨u, by simp [heu], rfl⟩)).symm
      have htrue :
          (Finset.univ.filter fun g₂ =>
            (mkCirc n hn).edge (tagEquiv.symm none, padTuple (d := D) hn v) g₂ ∧
              (mkCirc n hn).evalGate x g₂ = true).card =
          (Finset.univ.filter fun u : Fin D → Fin n =>
            topEdge.Realize (Sum.elim (padTuple (d := D) hn v) u) ∧
              (F.circuit n hn).evalGate x (F.outTag, u ∘ toOld) = true).card :=
        (Finset.card_bij (fun u _ => (tagEquiv.symm (some F.outTag), u))
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
            exact ⟨(htop_edge _).mpr ⟨u, hu.1, rfl⟩, by rw [hval_old]; exact hu.2⟩)
          (fun _ _ _ _ h => (Prod.mk.inj h).2)
          (fun g₂ hg₂ => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg₂
            obtain ⟨u, heu, rfl⟩ := (htop_edge g₂).mp hg₂.1
            exact ⟨u, by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨heu, by rw [← hval_old]; exact hg₂.2⟩, rfl⟩)).symm
      rw [htot, htrue]
      rfl

/-- Relabel free parameters of a `UniformTC0MultiFamily`. -/
noncomputable def relabel {m m' : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (f : Fin m → Fin m') (F : UniformTC0MultiFamily m P) :
    UniformTC0MultiFamily m' (fun n hn x v => P n hn x (v ∘ f)) :=
  F.addLayer .or (by decide)
    ((isPadMapFOM (max F.dim m') (max F.dim m') (F.dim_ge.trans (Nat.le_max_left _ _))
      (Nat.le_max_right _ _) f).relabel Sum.swap)
    (FOMFormula.isFO_relabel _ _ (isFO_isPadMapFOM _ _ _ _ f))
    (fun n hn x v => by
      simp only [FOMFormula.realize_relabel]
      have hswap : ∀ u : Fin (max F.dim m') → Fin n,
          (Sum.elim (padTuple (d := max F.dim m') hn v) u ∘ Sum.swap) =
            Sum.elim u (padTuple (d := max F.dim m') hn v) := fun u => by
        funext z; cases z <;> rfl
      simp_rw [hswap, realize_isPadMapFOM hn]
      constructor
      · rintro ⟨_, rfl, hval⟩
        rwa [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes] at hval
      · intro hP
        refine ⟨padTuple (d := max F.dim m') hn (v ∘ f), rfl, ?_⟩
        rwa [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes])

/-- Negate a `UniformTC0MultiFamily`. -/
noncomputable def neg {m : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F : UniformTC0MultiFamily m P) :
    UniformTC0MultiFamily m (fun n hn x v => ¬ P n hn x v) :=
  F.addLayer .not (by decide)
    (FOMFormula.iAnd fun i : Fin (max F.dim m) => FOMFormula.eq (.inl i) (.inr i))
    (FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _)
    (fun n hn x v => by
      simp only [FOMFormula.realize_iAnd, FOMFormula.realize_eq, Sum.elim_inl, Sum.elim_inr]
      refine not_congr ⟨?_, ?_⟩
      · rintro ⟨u, hu, hval⟩
        have hproj : (fun i : Fin F.dim =>
            u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩) =
            padTuple (d := F.dim) hn v := by
          funext i
          rw [← hu ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩]
          exact congrFun (padTuple_proj_eq hn (Nat.le_max_left F.dim m) v) i
        rwa [hproj, F.computes] at hval
      · intro hP
        refine ⟨padTuple (d := max F.dim m) hn v, fun _ => rfl, ?_⟩
        rwa [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes])

/-- Conjoin two `UniformTC0MultiFamily` circuits via disjoint union of tags and an `and` gate. -/
noncomputable def conj {m : ℕ}
    {P Q : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F : UniformTC0MultiFamily m P) (G : UniformTC0MultiFamily m Q) :
    UniformTC0MultiFamily m (fun n hn x v => P n hn x v ∧ Q n hn x v) := by
  let D := max F.dim G.dim
  have hDm : m ≤ D := F.dim_ge.trans (Nat.le_max_left _ _)
  let toF : Fin F.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩
  let toG : Fin G.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right _ _)⟩
  let dMax := max F.depth G.depth
  -- Tag layout: `0 .. F.tags - 1` = `F`, `F.tags .. F.tags + G.tags - 1` = `G`, `last` = top `and`
  let tagEquiv : Fin (F.tags + G.tags + 1) ≃ (Fin F.tags ⊕ Fin G.tags) ⊕ Unit :=
    (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  -- Build the combined circuit
  let mkCirc : ∀ n, 0 < n → TC0Circuit (Fin (F.tags + G.tags + 1) × (Fin D → Fin n)) n :=
    fun n hn =>
      { depth := dMax + 1
        level := fun g =>
          match tagEquiv g.1 with
          | .inl (.inl s) =>
              ⟨((F.circuit n hn).level (s, g.2 ∘ toF)).val, by
                have hlt := ((F.circuit n hn).level (s, g.2 ∘ toF)).isLt
                have hd := F.depth_eq n hn; omega⟩
          | .inl (.inr s) =>
              ⟨((G.circuit n hn).level (s, g.2 ∘ toG)).val, by
                have hlt := ((G.circuit n hn).level (s, g.2 ∘ toG)).isLt
                have hd := G.depth_eq n hn; omega⟩
          | .inr () => Fin.last (dMax + 1)
        kind := fun g =>
          match tagEquiv g.1 with
          | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ toF)
          | .inl (.inr s) => (G.circuit n hn).kind (s, g.2 ∘ toG)
          | .inr () => .and
        inputPos := fun g =>
          match tagEquiv g.1 with
          | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ toF)
          | .inl (.inr s) => (G.circuit n hn).inputPos (s, g.2 ∘ toG)
          | .inr () => ⟨0, hn⟩
        edge := fun g₁ g₂ =>
          match tagEquiv g₁.1, tagEquiv g₂.1 with
          | .inl (.inl s₁), .inl (.inl s₂) =>
              (F.circuit n hn).edge (s₁, g₁.2 ∘ toF) (s₂, g₂.2 ∘ toF) ∧
                ∀ i : Fin D, F.dim ≤ i.val → (g₂.2 i).val = 0
          | .inl (.inr s₁), .inl (.inr s₂) =>
              (G.circuit n hn).edge (s₁, g₁.2 ∘ toG) (s₂, g₂.2 ∘ toG) ∧
                ∀ i : Fin D, G.dim ≤ i.val → (g₂.2 i).val = 0
          | .inr (), .inl (.inl s₂) => s₂ = F.outTag ∧ g₁.2 = g₂.2
          | .inr (), .inl (.inr s₂) => s₂ = G.outTag ∧ g₁.2 = g₂.2
          | _, _ => False
        level_lt := fun g₁ g₂ he => by
          cases h1 : tagEquiv g₁.1 with
          | inl ab₁ =>
              cases ab₁ with
              | inl s₁ =>
                  cases h2 : tagEquiv g₂.1 with
                  | inl ab₂ =>
                      cases ab₂ with
                      | inl s₂ =>
                          simp only [h1, h2] at he ⊢
                          exact (F.circuit n hn).level_lt _ _ he.1
                      | inr _ => simp [h1, h2] at he
                  | inr _ => simp [h1, h2] at he
              | inr s₁ =>
                  cases h2 : tagEquiv g₂.1 with
                  | inl ab₂ =>
                      cases ab₂ with
                      | inl _ => simp [h1, h2] at he
                      | inr s₂ =>
                          simp only [h1, h2] at he ⊢
                          exact (G.circuit n hn).level_lt _ _ he.1
                  | inr _ => simp [h1, h2] at he
          | inr u₁ =>
              cases h2 : tagEquiv g₂.1 with
              | inl ab₂ =>
                  cases ab₂ with
                  | inl s₂ =>
                      simp only [Fin.lt_def, Fin.val_last]
                      have hlt := ((F.circuit n hn).level (s₂, g₂.2 ∘ toF)).isLt
                      have hd := F.depth_eq n hn; omega
                  | inr s₂ =>
                      simp only [Fin.lt_def, Fin.val_last]
                      have hlt := ((G.circuit n hn).level (s₂, g₂.2 ∘ toG)).isLt
                      have hd := G.depth_eq n hn; omega
              | inr _ => simp [h1, h2] at he }
  refine
    { depth := dMax + 1
      tags := F.tags + G.tags + 1
      dim := D
      dim_ge := hDm
      outTag := tagEquiv.symm (.inr ())
      circuit := mkCirc
      depth_eq := fun _ _ => rfl
      kindFormula := fun t k =>
        match tagEquiv t with
        | .inl (.inl s) => (F.kindFormula s k).relabel toF
        | .inl (.inr s) => (G.kindFormula s k).relabel toG
        | .inr () => if k = .and then .top else .bot
      kind_isFO := fun t k => by
        cases h : tagEquiv t with
        | inl ab =>
            cases ab with
            | inl s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s k)
            | inr s => exact FOMFormula.isFO_relabel _ _ (G.kind_isFO s k)
        | inr _ => dsimp only; split_ifs <;> simp
      kind_spec := fun n hn t k u => by
        simp only [mkCirc]
        cases h : tagEquiv t with
        | inl ab =>
            cases ab with
            | inl s =>
                simp only [FOMFormula.realize_relabel]
                exact F.kind_spec n hn s k (u ∘ toF)
            | inr s =>
                simp only [FOMFormula.realize_relabel]
                exact G.kind_spec n hn s k (u ∘ toG)
        | inr _ =>
            by_cases hk : k = .and
            · subst hk; simp
            · simp [hk, Ne.symm hk]
      inputFormula := fun t =>
        match tagEquiv t with
        | .inl (.inl s) => (F.inputFormula s).relabel (Sum.map toF id)
        | .inl (.inr s) => (G.inputFormula s).relabel (Sum.map toG id)
        | .inr () => .bot
      input_isFO := fun t => by
        cases h : tagEquiv t with
        | inl ab =>
            cases ab with
            | inl s => exact FOMFormula.isFO_relabel _ _ (F.input_isFO s)
            | inr s => exact FOMFormula.isFO_relabel _ _ (G.input_isFO s)
        | inr _ => exact FOMFormula.isFO_bot
      input_spec := fun n hn t u i hk => by
        simp only [mkCirc] at hk ⊢
        cases h : tagEquiv t with
        | inl ab =>
            cases ab with
            | inl s =>
                simp only [h] at hk
                simp only [FOMFormula.realize_relabel]
                have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.map toF id) =
                    Sum.elim (u ∘ toF) (fun _ => i) := by funext z; cases z <;> rfl
                rw [hcomp]
                exact F.input_spec n hn s (u ∘ toF) i hk
            | inr s =>
                simp only [h] at hk
                simp only [FOMFormula.realize_relabel]
                have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.map toG id) =
                    Sum.elim (u ∘ toG) (fun _ => i) := by funext z; cases z <;> rfl
                rw [hcomp]
                exact G.input_spec n hn s (u ∘ toG) i hk
        | inr _ => simp [h] at hk
      edgeFormula := fun t₁ t₂ =>
        match tagEquiv t₁, tagEquiv t₂ with
        | .inl (.inl s₁), .inl (.inl s₂) =>
            FOMFormula.and ((F.edgeFormula s₁ s₂).relabel (Sum.map toF toF))
              ((isZeroTailFOM F.dim D).relabel Sum.inr)
        | .inl (.inr s₁), .inl (.inr s₂) =>
            FOMFormula.and ((G.edgeFormula s₁ s₂).relabel (Sum.map toG toG))
              ((isZeroTailFOM G.dim D).relabel Sum.inr)
        | .inr (), .inl (.inl s₂) =>
            if s₂ = F.outTag then
              FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (.inl i) (.inr i)
            else .bot
        | .inr (), .inl (.inr s₂) =>
            if s₂ = G.outTag then
              FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (.inl i) (.inr i)
            else .bot
        | _, _ => .bot
      edge_isFO := fun t₁ t₂ => by
        cases tagEquiv t₁ with
        | inl ab₁ =>
            cases ab₁ with
            | inl s₁ =>
                cases tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl s₂ =>
                        exact ⟨FOMFormula.isFO_relabel _ _ (F.edge_isFO s₁ s₂),
                          FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM F.dim D)⟩
                    | inr _ => exact FOMFormula.isFO_bot
                | inr _ => exact FOMFormula.isFO_bot
            | inr s₁ =>
                cases tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl _ => exact FOMFormula.isFO_bot
                    | inr s₂ =>
                        exact ⟨FOMFormula.isFO_relabel _ _ (G.edge_isFO s₁ s₂),
                          FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM G.dim D)⟩
                | inr _ => exact FOMFormula.isFO_bot
        | inr _ =>
            cases tagEquiv t₂ with
            | inl ab₂ =>
                cases ab₂ <;> dsimp only <;> split_ifs
                · exact FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
                · exact FOMFormula.isFO_bot
                · exact FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
                · exact FOMFormula.isFO_bot
            | inr _ => exact FOMFormula.isFO_bot
      edge_spec := fun n hn t₁ t₂ u₁ u₂ => by
        simp only [mkCirc]
        cases h1 : tagEquiv t₁ with
        | inl ab₁ =>
            cases ab₁ with
            | inl s₁ =>
                cases h2 : tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl s₂ =>
                        simp only [FOMFormula.realize_and, FOMFormula.realize_relabel]
                        have hcomp : (Sum.elim u₁ u₂ ∘ Sum.map toF toF) =
                            Sum.elim (u₁ ∘ toF) (u₂ ∘ toF) := by funext z; cases z <;> rfl
                        rw [hcomp]
                        exact and_congr (F.edge_spec n hn s₁ s₂ (u₁ ∘ toF) (u₂ ∘ toF))
                          (realize_isZeroTailFOM F.dim D u₂).symm
                    | inr _ => simp
                | inr _ => simp
            | inr s₁ =>
                cases h2 : tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl _ => simp
                    | inr s₂ =>
                        simp only [FOMFormula.realize_and, FOMFormula.realize_relabel]
                        have hcomp : (Sum.elim u₁ u₂ ∘ Sum.map toG toG) =
                            Sum.elim (u₁ ∘ toG) (u₂ ∘ toG) := by funext z; cases z <;> rfl
                        rw [hcomp]
                        exact and_congr (G.edge_spec n hn s₁ s₂ (u₁ ∘ toG) (u₂ ∘ toG))
                          (realize_isZeroTailFOM G.dim D u₂).symm
                | inr _ => simp
        | inr _ =>
            cases h2 : tagEquiv t₂ with
            | inl ab₂ =>
                cases ab₂ with
                | inl s₂ =>
                    by_cases hs : s₂ = F.outTag
                    · simp [hs, funext_iff]
                    · simp [hs]
                | inr s₂ =>
                    by_cases hs : s₂ = G.outTag
                    · simp [hs, funext_iff]
                    · simp [hs]
            | inr _ => simp
      computes := fun n hn x v => ?_ }
  classical
  -- Prove embedded `F` and `G` subcircuits preserve evaluation via `evalGate_eq_of_embed`
  have hF : ∀ (s : Fin F.tags) (u : Fin D → Fin n),
      (mkCirc n hn).evalGate x (tagEquiv.symm (.inl (.inl s)), u) =
        (F.circuit n hn).evalGate x (s, u ∘ toF) := by
    let S : Fin (F.tags + G.tags + 1) × (Fin D → Fin n) → Prop :=
      fun g => ∃ s, tagEquiv g.1 = .inl (.inl s)
    let proj : ∀ g, S g → Fin F.tags × (Fin F.dim → Fin n) :=
      fun g hg => (Classical.choose hg, g.2 ∘ toF)
    let emb : Fin F.tags × (Fin F.dim → Fin n) →
        Fin (F.tags + G.tags + 1) × (Fin D → Fin n) :=
      fun h => (tagEquiv.symm (.inl (.inl h.1)), padTuple (d := D) hn h.2)
    have hproj_tag : ∀ g (hg : S g), tagEquiv g.1 = .inl (.inl (proj g hg).1) :=
      fun g hg => Classical.choose_spec hg
    have hsim := TC0Circuit.evalGate_eq_of_embed (F.circuit n hn) (mkCirc n hn) x S proj emb
      (fun h => ⟨h.1, by simp [emb]⟩)
      (fun h => Prod.ext (by
        have h1 := hproj_tag (emb h) ⟨h.1, by simp [emb]⟩
        simp only [emb, Equiv.apply_symm_apply] at h1
        injection h1 with h1'; injection h1' with h1''; exact h1''.symm)
        (funext fun i => padTuple_apply_lt hn h.2 i.isLt))
      (fun g hg => by simp only [mkCirc, hproj_tag g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hproj_tag g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hproj_tag g hg]; rfl)
      (fun g hg h₂ => by
        rcases h₂ with ⟨t₂, u₂⟩
        simp only [mkCirc, hproj_tag g hg]
        cases ht₂ : tagEquiv t₂ with
        | inl ab =>
            cases ab with
            | inl s₂ =>
                constructor
                · rintro ⟨he, hz⟩
                  refine ⟨(s₂, u₂ ∘ toF), he, Prod.ext (tagEquiv.injective (by simp [ht₂, emb])) ?_⟩
                  dsimp only [emb]
                  funext i
                  by_cases hi : i.val < F.dim
                  · rw [padTuple_apply_lt hn _ hi]; rfl
                  · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                    exact Fin.ext (hz i (Nat.le_of_not_lt hi))
                · rintro ⟨⟨s₂', w⟩, he, heq⟩
                  have hs2 : s₂ = s₂' := by
                    have := congrArg tagEquiv (Prod.mk.inj heq).1
                    simp only [ht₂, Equiv.apply_symm_apply] at this
                    injection this with h'; injection h'
                  subst hs2
                  have hu2 : u₂ = padTuple (d := D) hn w := (Prod.mk.inj heq).2
                  subst hu2
                  have hp : padTuple (d := D) hn w ∘ toF = w :=
                    funext fun i => padTuple_apply_lt hn w i.isLt
                  exact ⟨by rwa [hp], fun i hi => by simp [padTuple_apply_ge hn w hi]⟩
            | inr _ =>
                exact ⟨False.elim, fun ⟨_, _, heq⟩ => by
                  have := congrArg tagEquiv (Prod.mk.inj heq).1; simp [ht₂] at this⟩
        | inr _ =>
            exact ⟨False.elim, fun ⟨_, _, heq⟩ => by
              have := congrArg tagEquiv (Prod.mk.inj heq).1; simp [ht₂] at this⟩)
    intro s u
    have hS : S (tagEquiv.symm (.inl (.inl s)), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toF) := Prod.ext (by
      have h2 := hproj_tag _ hS
      simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
    rwa [hpr] at h1
  have hG : ∀ (s : Fin G.tags) (u : Fin D → Fin n),
      (mkCirc n hn).evalGate x (tagEquiv.symm (.inl (.inr s)), u) =
        (G.circuit n hn).evalGate x (s, u ∘ toG) := by
    let S : Fin (F.tags + G.tags + 1) × (Fin D → Fin n) → Prop :=
      fun g => ∃ s, tagEquiv g.1 = .inl (.inr s)
    let proj : ∀ g, S g → Fin G.tags × (Fin G.dim → Fin n) :=
      fun g hg => (Classical.choose hg, g.2 ∘ toG)
    let emb : Fin G.tags × (Fin G.dim → Fin n) →
        Fin (F.tags + G.tags + 1) × (Fin D → Fin n) :=
      fun h => (tagEquiv.symm (.inl (.inr h.1)), padTuple (d := D) hn h.2)
    have hproj_tag : ∀ g (hg : S g), tagEquiv g.1 = .inl (.inr (proj g hg).1) :=
      fun g hg => Classical.choose_spec hg
    have hsim := TC0Circuit.evalGate_eq_of_embed (G.circuit n hn) (mkCirc n hn) x S proj emb
      (fun h => ⟨h.1, by simp [emb]⟩)
      (fun h => Prod.ext (by
        have h1 := hproj_tag (emb h) ⟨h.1, by simp [emb]⟩
        simp only [emb, Equiv.apply_symm_apply] at h1
        injection h1 with h1'; injection h1' with h1''; exact h1''.symm)
        (funext fun i => padTuple_apply_lt hn h.2 i.isLt))
      (fun g hg => by simp only [mkCirc, hproj_tag g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hproj_tag g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hproj_tag g hg]; rfl)
      (fun g hg h₂ => by
        rcases h₂ with ⟨t₂, u₂⟩
        simp only [mkCirc, hproj_tag g hg]
        cases ht₂ : tagEquiv t₂ with
        | inl ab =>
            cases ab with
            | inl _ =>
                exact ⟨False.elim, fun ⟨_, _, heq⟩ => by
                  have := congrArg tagEquiv (Prod.mk.inj heq).1; simp [ht₂] at this⟩
            | inr s₂ =>
                constructor
                · rintro ⟨he, hz⟩
                  refine ⟨(s₂, u₂ ∘ toG), he, Prod.ext (tagEquiv.injective (by simp [ht₂, emb])) ?_⟩
                  dsimp only [emb]
                  funext i
                  by_cases hi : i.val < G.dim
                  · rw [padTuple_apply_lt hn _ hi]; rfl
                  · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                    exact Fin.ext (hz i (Nat.le_of_not_lt hi))
                · rintro ⟨⟨s₂', w⟩, he, heq⟩
                  have hs2 : s₂ = s₂' := by
                    have := congrArg tagEquiv (Prod.mk.inj heq).1
                    simp only [ht₂, Equiv.apply_symm_apply] at this
                    injection this with h'; injection h'
                  subst hs2
                  have hu2 : u₂ = padTuple (d := D) hn w := (Prod.mk.inj heq).2
                  subst hu2
                  have hp : padTuple (d := D) hn w ∘ toG = w :=
                    funext fun i => padTuple_apply_lt hn w i.isLt
                  exact ⟨by rwa [hp], fun i hi => by simp [padTuple_apply_ge hn w hi]⟩
        | inr _ =>
            exact ⟨False.elim, fun ⟨_, _, heq⟩ => by
              have := congrArg tagEquiv (Prod.mk.inj heq).1; simp [ht₂] at this⟩)
    intro s u
    have hS : S (tagEquiv.symm (.inl (.inr s)), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toG) := Prod.ext (by
      have h2 := hproj_tag _ hS
      simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
    rwa [hpr] at h1
  -- Evaluate the top `and` gate
  have hk_top : (mkCirc n hn).kind (tagEquiv.symm (.inr ()), padTuple (d := D) hn v) = .and := by
    simp [mkCirc]
  rw [(mkCirc n hn).evalGate_and x hk_top]
  have hpF : padTuple (d := D) hn v ∘ toF = padTuple (d := F.dim) hn v := by
    funext i
    by_cases hi : i.val < m
    · exact (padTuple_apply_lt hn v hi).trans (padTuple_apply_lt hn v hi).symm
    · exact (padTuple_apply_ge hn v (Nat.le_of_not_lt hi)).trans
        (padTuple_apply_ge hn v (Nat.le_of_not_lt hi)).symm
  have hpG : padTuple (d := D) hn v ∘ toG = padTuple (d := G.dim) hn v := by
    funext i
    by_cases hi : i.val < m
    · exact (padTuple_apply_lt hn v hi).trans (padTuple_apply_lt hn v hi).symm
    · exact (padTuple_apply_ge hn v (Nat.le_of_not_lt hi)).trans
        (padTuple_apply_ge hn v (Nat.le_of_not_lt hi)).symm
  constructor
  · intro hAll
    have h1 := hAll (tagEquiv.symm (.inl (.inl F.outTag)), padTuple (d := D) hn v)
      (by simp [mkCirc])
    have h2 := hAll (tagEquiv.symm (.inl (.inr G.outTag)), padTuple (d := D) hn v)
      (by simp [mkCirc])
    rw [hF, hpF, F.computes] at h1
    rw [hG, hpG, G.computes] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hP, hQ⟩ ⟨t₂, u₂⟩ he
    simp only [mkCirc, Equiv.apply_symm_apply] at he
    cases ht₂ : tagEquiv t₂ with
    | inl ab =>
        cases ab with
        | inl s₂ =>
            simp only [ht₂] at he
            rcases he with ⟨rfl, rfl⟩
            have : t₂ = tagEquiv.symm (.inl (.inl F.outTag)) := tagEquiv.injective (by simp [ht₂])
            subst this
            rw [hF, hpF, F.computes]
            exact hP
        | inr s₂ =>
            simp only [ht₂] at he
            rcases he with ⟨rfl, rfl⟩
            have : t₂ = tagEquiv.symm (.inl (.inr G.outTag)) := tagEquiv.injective (by simp [ht₂])
            subst this
            rw [hG, hpG, G.computes]
            exact hQ
    | inr _ => simp [ht₂] at he

private noncomputable def appendEdgeFOM (m k D : ℕ) (hm : m ≤ D) :
    FOMFormula emptyLanguage (Fin D ⊕ Fin D) :=
  FOMFormula.and
    (FOMFormula.iAnd fun i : Fin m =>
      FOMFormula.eq (.inl ⟨i.val, lt_of_lt_of_le i.isLt hm⟩)
        (.inr ⟨i.val, lt_of_lt_of_le i.isLt hm⟩))
    ((isZeroTailFOM (m + k) D).relabel Sum.inr)

private theorem isFO_appendEdgeFOM (m k D : ℕ) (hm : m ≤ D) :
    FOMFormula.IsFO (appendEdgeFOM m k D hm) :=
  ⟨FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _,
    FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM (m + k) D)⟩

private theorem realize_appendEdgeFOM {n : ℕ} (hn : 0 < n) {m k D : ℕ} (hmk : m + k ≤ D)
    (v : Fin m → Fin n) (u : Fin D → Fin n) :
    (appendEdgeFOM m k D (Nat.le_trans (Nat.le_add_right m k) hmk)).Realize
      (Sum.elim (padTuple (d := D) hn v) u) ↔
    ∃ xs : Fin k → Fin n, u = padTuple (d := D) hn (Fin.append v xs) := by
  simp only [appendEdgeFOM, FOMFormula.realize_and, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
    FOMFormula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
  have htail : (isZeroTailFOM (m + k) D).Realize
      (Sum.elim (padTuple (d := D) hn v) u ∘ (Sum.inr : Fin D → Fin D ⊕ Fin D)) ↔
      ∀ i : Fin D, m + k ≤ i.val → (u i).val = 0 := realize_isZeroTailFOM _ _ u
  rw [htail]
  constructor
  · rintro ⟨hmatch, hzero⟩
    refine ⟨fun j => u ⟨m + j.val, lt_of_lt_of_le (Nat.add_lt_add_left j.isLt m) hmk⟩, ?_⟩
    funext i
    by_cases hi : i.val < m
    · rw [padTuple_apply_lt hn _ (by omega)]
      have h1 := hmatch ⟨i.val, hi⟩
      rw [padTuple_apply_lt hn v hi] at h1
      have : (⟨i.val, by omega⟩ : Fin (m + k)) = Fin.castAdd k ⟨i.val, hi⟩ := rfl
      rw [this, Fin.append_left, h1]
    · by_cases hik : i.val < m + k
      · rw [padTuple_apply_lt hn _ hik]
        let j : Fin k := ⟨i.val - m, by omega⟩
        have : (⟨i.val, hik⟩ : Fin (m + k)) = Fin.natAdd m j := Fin.ext (by dsimp [j]; omega)
        rw [this, Fin.append_right]
        exact congrArg u (Fin.ext (by dsimp [j]; omega))
      · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hik)]
        exact Fin.ext (hzero i (Nat.le_of_not_lt hik))
  · rintro ⟨xs, rfl⟩
    refine ⟨fun i => ?_, fun i hi => by simp [padTuple_apply_ge hn _ hi]⟩
    have hi' : i.val < m + k := by omega
    simp only [padTuple, i.isLt, hi', ↓reduceDIte]
    have : (⟨i.val, hi'⟩ : Fin (m + k)) = Fin.castAdd k i := rfl
    rw [this, Fin.append_left]

private theorem fin_append_eq_snoc {m : ℕ} {α : Type*} (v : Fin m → α) (a : α) :
    Fin.append v (fun _ : Fin 1 => a) = Fin.snoc v a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · have : Fin.last m = Fin.natAdd m (0 : Fin 1) := Fin.ext rfl
    rw [this, Fin.append_right, ← this, Fin.snoc_last]
  · have : Fin.castSucc j = Fin.castAdd 1 j := Fin.ext rfl
    rw [this, Fin.append_left, ← this, Fin.snoc_castSucc]

/-- Existential quantification via a single unbounded fan-in `or` layer. -/
noncomputable def ex {m : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + 1) → Fin n) → Prop}
    (F : UniformTC0MultiFamily (m + 1) P) :
    UniformTC0MultiFamily m (fun n hn x v => ∃ a : Fin n, P n hn x (Fin.snoc v a)) :=
  let D := max F.dim m
  have h1 : m + 1 ≤ D := F.dim_ge.trans (Nat.le_max_left _ _)
  F.addLayer .or (by decide)
    (appendEdgeFOM m 1 D (Nat.le_trans (Nat.le_add_right m 1) h1))
    (isFO_appendEdgeFOM m 1 D _)
    (fun n hn x v => by
      simp_rw [realize_appendEdgeFOM hn h1]
      constructor
      · rintro ⟨_, ⟨xs, rfl⟩, hval⟩
        rw [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes] at hval
        have hxs : (fun _ : Fin 1 => xs 0) = xs := funext fun j => by rw [Fin.eq_zero j]
        exact ⟨xs 0, by rwa [← fin_append_eq_snoc, hxs]⟩
      · rintro ⟨a, hP⟩
        refine ⟨padTuple (d := D) hn (Fin.snoc v a), ⟨fun _ => a, by rw [fin_append_eq_snoc]⟩, ?_⟩
        rw [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes]
        exact hP)

/-- Universal quantification via a single unbounded fan-in `and` layer. -/
noncomputable def all {m : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + 1) → Fin n) → Prop}
    (F : UniformTC0MultiFamily (m + 1) P) :
    UniformTC0MultiFamily m (fun n hn x v => ∀ a : Fin n, P n hn x (Fin.snoc v a)) :=
  let D := max F.dim m
  have h1 : m + 1 ≤ D := F.dim_ge.trans (Nat.le_max_left _ _)
  F.addLayer .and (by decide)
    (appendEdgeFOM m 1 D (Nat.le_trans (Nat.le_add_right m 1) h1))
    (isFO_appendEdgeFOM m 1 D _)
    (fun n hn x v => by
      simp_rw [realize_appendEdgeFOM hn h1]
      constructor
      · intro hAll a
        have hval := hAll (padTuple (d := D) hn (Fin.snoc v a))
          ⟨fun _ => a, by rw [fin_append_eq_snoc]⟩
        rwa [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes] at hval
      · rintro hAll _ ⟨xs, rfl⟩
        rw [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes]
        have : xs = fun _ : Fin 1 => xs 0 := funext fun j => by rw [Fin.eq_zero j]
        rw [this, fin_append_eq_snoc]
        exact hAll (xs 0))

/-- `k`-tuple strict majority quantifier via a single unbounded fan-in `maj` layer. -/
noncomputable def maj {m k : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin (m + k) → Fin n) → Prop}
    (F : UniformTC0MultiFamily (m + k) P) :
    UniformTC0MultiFamily m (fun n hn x v =>
      n ^ k < 2 * TC0Circuit.cardPred (fun xs : Fin k → Fin n =>
        P n hn x (Fin.append v xs))) :=
  let D := max F.dim m
  have hmk : m + k ≤ D := F.dim_ge.trans (Nat.le_max_left _ _)
  have hmD : m ≤ D := Nat.le_trans (Nat.le_add_right m k) hmk
  F.addLayer .maj (by decide)
    (appendEdgeFOM m k D hmD)
    (isFO_appendEdgeFOM m k D hmD)
    (fun n hn x v => by
      classical
      simp only [TC0Circuit.cardPred_eq_filter_card]
      have hinj : ∀ xs₁ xs₂ : Fin k → Fin n,
          padTuple (d := D) hn (Fin.append v xs₁) = padTuple (d := D) hn (Fin.append v xs₂) →
          xs₁ = xs₂ := fun xs₁ xs₂ h => by
        have happ := padTuple_injective hn hmk h
        funext j
        simpa [Fin.append_right] using congrFun happ (Fin.natAdd m j)
      have htot :
          (Finset.univ.filter fun u : Fin D → Fin n =>
            (appendEdgeFOM m k D hmD).Realize (Sum.elim (padTuple (d := D) hn v) u)).card =
            n ^ k := by
        have hbij :
            (Finset.univ.filter fun u : Fin D → Fin n =>
              (appendEdgeFOM m k D hmD).Realize (Sum.elim (padTuple (d := D) hn v) u)).card =
            (Finset.univ : Finset (Fin k → Fin n)).card :=
          (Finset.card_bij (fun xs _ => padTuple (d := D) hn (Fin.append v xs))
            (fun xs _ => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]
              exact (realize_appendEdgeFOM hn hmk v _).mpr ⟨xs, rfl⟩)
            (fun xs₁ _ xs₂ _ h => hinj xs₁ xs₂ h)
            (fun u hu => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
              obtain ⟨xs, rfl⟩ := (realize_appendEdgeFOM hn hmk v u).mp hu
              exact ⟨xs, Finset.mem_univ _, rfl⟩)).symm
        rw [hbij]; simp [Finset.card_univ]
      have htrue :
          (Finset.univ.filter fun u : Fin D → Fin n =>
            (appendEdgeFOM m k D hmD).Realize (Sum.elim (padTuple (d := D) hn v) u) ∧
            (F.circuit n hn).evalGate x (F.outTag,
              fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩) = true).card =
          (Finset.univ.filter fun xs : Fin k → Fin n => P n hn x (Fin.append v xs)).card :=
        (Finset.card_bij (fun xs _ => padTuple (d := D) hn (Fin.append v xs))
          (fun xs hxs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs ⊢
            exact ⟨(realize_appendEdgeFOM hn hmk v _).mpr ⟨xs, rfl⟩,
              by rw [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes]; exact hxs⟩)
          (fun xs₁ _ xs₂ _ h => hinj xs₁ xs₂ h)
          (fun u hu => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
            obtain ⟨xs, rfl⟩ := (realize_appendEdgeFOM hn hmk v u).mp hu.1
            refine ⟨xs, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have h2 := hu.2
            rwa [padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes] at h2)).symm
      rw [htot, htrue])

end UniformTC0MultiFamily

end Papers.arxiv_1704_08705
