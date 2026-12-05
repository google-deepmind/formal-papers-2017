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

public import Papers.arxiv_1704_08705.AlgCircuits

/-!
# DLOGTIME-Uniform (= FO-Uniform) Boolean `NC¹` Circuits and Combinators

Defines fan-in-2 layered Boolean circuits (`BoolNC1Circuit`), DLOGTIME-uniform (= FO-uniform)
logarithmic-depth polynomial-size Boolean circuit families (`UniformBoolNC1MultiFamily`),
embedding into `(ℬ, 𝒜)`-circuits (`BoolNC1Circuit.toAlgCircuit`,
`UniformBoolNC1MultiFamily.toUniformAlgNC1Family`), and core Boolean combinators (`ofPureFO`,
`ofInput`, `addUnaryLayer`, `neg`, `relabel`, `binOp`, `conj`, `disj`) used in `FOMToNC1.lean` to
prove `FOM ⊆ DLOGTIME-uniform NC¹`.
-/

public section

namespace Papers.arxiv_1704_08705

open Cslib.Logic.FO.Ordered (lexEquiv lexRank)

/-! ### Fan-in-2 Boolean `NC¹` circuits -/

/-- Gate kinds for bounded fan-in-2 Boolean circuits (`NC¹`). -/
inductive BoolNC1GateKind : Type where
  /-- Boolean input gate `x_i`. -/
  | input : BoolNC1GateKind
  /-- Boolean constant gate (`false` or `true`). -/
  | const (b : Bool) : BoolNC1GateKind
  /-- Unary negation gate (`!child 0`). -/
  | not : BoolNC1GateKind
  /-- Binary conjunction gate (`child 0 && child 1`). -/
  | and : BoolNC1GateKind
  /-- Binary disjunction gate (`child 0 || child 1`). -/
  | or : BoolNC1GateKind
  deriving DecidableEq

/-- A fan-in-2 Boolean circuit on finite gate set `Gate` with `n` Boolean inputs, explicitly
layered to guarantee acyclicity and depth `≤ depth`. -/
structure BoolNC1Circuit (Gate : Type) [Fintype Gate] [DecidableEq Gate] (n : ℕ) where
  /-- Maximum circuit depth. -/
  depth : ℕ
  /-- Topological layer of each gate (`0 ≤ level g ≤ depth`). -/
  level : Gate → Fin (depth + 1)
  /-- Gate kind of each gate. -/
  kind : Gate → BoolNC1GateKind
  /-- Input coordinate read by each input gate. -/
  inputPos : Gate → Fin n
  /-- Left (`0`) and right (`1`) child pointers. -/
  child : Gate → Fin 2 → Gate
  /-- Active left child strictly decreases layer. -/
  level_lt_left : ∀ g, (kind g = .not ∨ kind g = .and ∨ kind g = .or) →
    level (child g 0) < level g
  /-- Active right child strictly decreases layer. -/
  level_lt_right : ∀ g, (kind g = .and ∨ kind g = .or) →
    level (child g 1) < level g

namespace BoolNC1Circuit

variable {Gate : Type} [Fintype Gate] [DecidableEq Gate] {n : ℕ}

/-- Layer-bounded evaluation helper for `BoolNC1Circuit`. -/
def evalAt (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) : ℕ → Gate → Bool
  | 0, g => match C.kind g with
      | .input => x (C.inputPos g)
      | .const b => b
      | .not => false
      | .and => false
      | .or => false
  | l + 1, g => match C.kind g with
      | .input => x (C.inputPos g)
      | .const b => b
      | .not => !(C.evalAt x l (C.child g 0))
      | .and => C.evalAt x l (C.child g 0) && C.evalAt x l (C.child g 1)
      | .or => C.evalAt x l (C.child g 0) || C.evalAt x l (C.child g 1)

theorem evalAt_eq_of_le (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) :
    ∀ (l₁ l₂ : ℕ) (g : Gate), (C.level g).val ≤ l₁ → (C.level g).val ≤ l₂ →
      C.evalAt x l₁ g = C.evalAt x l₂ g
  | 0, 0, _, _, _ => rfl
  | 0, l₂ + 1, g, h₁, _ => by
      cases hk : C.kind g with
      | input => simp [evalAt, hk]
      | const b => simp [evalAt, hk]
      | not => have := C.level_lt_left g (Or.inl hk); omega
      | and => have := C.level_lt_left g (Or.inr (Or.inl hk)); omega
      | or => have := C.level_lt_left g (Or.inr (Or.inr hk)); omega
  | l₁ + 1, 0, g, _, h₂ => by
      cases hk : C.kind g with
      | input => simp [evalAt, hk]
      | const b => simp [evalAt, hk]
      | not => have := C.level_lt_left g (Or.inl hk); omega
      | and => have := C.level_lt_left g (Or.inr (Or.inl hk)); omega
      | or => have := C.level_lt_left g (Or.inr (Or.inr hk)); omega
  | l₁ + 1, l₂ + 1, g, h₁, h₂ => by
      cases hk : C.kind g with
      | input => simp [evalAt, hk]
      | const b => simp [evalAt, hk]
      | not =>
          have hlt := C.level_lt_left g (Or.inl hk)
          simp only [evalAt, hk]
          rw [C.evalAt_eq_of_le x l₁ l₂ (C.child g 0) (by omega) (by omega)]
      | and =>
          have hlt0 := C.level_lt_left g (Or.inr (Or.inl hk))
          have hlt1 := C.level_lt_right g (Or.inl hk)
          simp only [evalAt, hk]
          rw [C.evalAt_eq_of_le x l₁ l₂ (C.child g 0) (by omega) (by omega),
            C.evalAt_eq_of_le x l₁ l₂ (C.child g 1) (by omega) (by omega)]
      | or =>
          have hlt0 := C.level_lt_left g (Or.inr (Or.inr hk))
          have hlt1 := C.level_lt_right g (Or.inr hk)
          simp only [evalAt, hk]
          rw [C.evalAt_eq_of_le x l₁ l₂ (C.child g 0) (by omega) (by omega),
            C.evalAt_eq_of_le x l₁ l₂ (C.child g 1) (by omega) (by omega)]

/-- Bottom-up value of gate `g` on Boolean input `x : Fin n → Bool`. -/
def evalGate (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) (g : Gate) : Bool :=
  C.evalAt x (C.level g).val g

theorem evalGate_eq_evalAt (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) (g : Gate) {l : ℕ}
    (hl : (C.level g).val ≤ l) : C.evalGate x g = C.evalAt x l g :=
  C.evalAt_eq_of_le x (C.level g).val l g le_rfl hl

theorem evalGate_input (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .input) : C.evalGate x g = x (C.inputPos g) := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp [evalAt, hk]

theorem evalGate_const (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) {g : Gate} {b : Bool}
    (hk : C.kind g = .const b) : C.evalGate x g = b := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp [evalAt, hk]

theorem evalGate_not (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .not) : C.evalGate x g = !(C.evalGate x (C.child g 0)) := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk]
  rw [C.evalGate_eq_evalAt x (C.child g 0) (Nat.le_of_lt (C.level_lt_left g (Or.inl hk)))]

theorem evalGate_and (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .and) :
    C.evalGate x g = (C.evalGate x (C.child g 0) && C.evalGate x (C.child g 1)) := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk]
  rw [C.evalGate_eq_evalAt x (C.child g 0) (Nat.le_of_lt (C.level_lt_left g (Or.inr (Or.inl hk)))),
    C.evalGate_eq_evalAt x (C.child g 1) (Nat.le_of_lt (C.level_lt_right g (Or.inl hk)))]

theorem evalGate_or (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) {g : Gate}
    (hk : C.kind g = .or) :
    C.evalGate x g = (C.evalGate x (C.child g 0) || C.evalGate x (C.child g 1)) := by
  rw [C.evalGate_eq_evalAt x g (Nat.le_succ _)]
  simp only [evalAt, hk]
  rw [C.evalGate_eq_evalAt x (C.child g 0) (Nat.le_of_lt (C.level_lt_left g (Or.inr (Or.inr hk)))),
    C.evalGate_eq_evalAt x (C.child g 1) (Nat.le_of_lt (C.level_lt_right g (Or.inr hk)))]

/-- Subcircuit simulation for fan-in-2 Boolean circuits. -/
theorem evalGate_eq_of_embed {Gate₁ Gate₂ : Type} [Fintype Gate₁] [DecidableEq Gate₁]
    [Fintype Gate₂] [DecidableEq Gate₂]
    (C₁ : BoolNC1Circuit Gate₁ n) (C₂ : BoolNC1Circuit Gate₂ n) (x : Fin n → Bool)
    (S : Gate₂ → Prop) (proj : ∀ g₂, S g₂ → Gate₁) (emb : Gate₁ → Gate₂)
    (hemb_S : ∀ h, S (emb h))
    (hproj_emb : ∀ h, proj (emb h) (hemb_S h) = h)
    (hlevel : ∀ g₂ (hg : S g₂), (C₂.level g₂).val = (C₁.level (proj g₂ hg)).val)
    (hkind : ∀ g₂ (hg : S g₂), C₂.kind g₂ = C₁.kind (proj g₂ hg))
    (hinput : ∀ g₂ (hg : S g₂), C₂.inputPos g₂ = C₁.inputPos (proj g₂ hg))
    (hchild0 : ∀ g₂ (hg : S g₂),
      (C₁.kind (proj g₂ hg) = .not ∨ C₁.kind (proj g₂ hg) = .and ∨ C₁.kind (proj g₂ hg) = .or) →
      C₂.child g₂ 0 = emb (C₁.child (proj g₂ hg) 0))
    (hchild1 : ∀ g₂ (hg : S g₂),
      (C₁.kind (proj g₂ hg) = .and ∨ C₁.kind (proj g₂ hg) = .or) →
      C₂.child g₂ 1 = emb (C₁.child (proj g₂ hg) 1)) :
    ∀ g₂ (hg : S g₂), C₂.evalGate x g₂ = C₁.evalGate x (proj g₂ hg) := by
  have haux : ∀ (l : ℕ) g₂ (hg : S g₂), (C₁.level (proj g₂ hg)).val ≤ l →
      C₂.evalGate x g₂ = C₁.evalGate x (proj g₂ hg) := by
    intro l
    induction l with
    | zero =>
        intro g₂ hg hl
        have h1 : (C₁.level (proj g₂ hg)).val = 0 := by omega
        have h2 : (C₂.level g₂).val = 0 := (hlevel g₂ hg).trans h1
        simp only [evalGate, h1, h2, evalAt, hkind g₂ hg, hinput g₂ hg]
    | succ l ih =>
        intro g₂ hg hl
        cases hk : C₁.kind (proj g₂ hg) with
        | input =>
            rw [C₂.evalGate_input x ((hkind g₂ hg).trans hk), C₁.evalGate_input x hk, hinput g₂ hg]
        | const b =>
            rw [C₂.evalGate_const x ((hkind g₂ hg).trans hk), C₁.evalGate_const x hk]
        | not =>
            have hlt := C₁.level_lt_left (proj g₂ hg) (Or.inl hk)
            rw [C₂.evalGate_not x ((hkind g₂ hg).trans hk), C₁.evalGate_not x hk,
              hchild0 g₂ hg (Or.inl hk)]
            have h0 := ih (emb (C₁.child (proj g₂ hg) 0)) (hemb_S _) (by rw [hproj_emb]; omega)
            rw [hproj_emb] at h0
            rw [h0]
        | and =>
            have hlt0 := C₁.level_lt_left (proj g₂ hg) (Or.inr (Or.inl hk))
            have hlt1 := C₁.level_lt_right (proj g₂ hg) (Or.inl hk)
            rw [C₂.evalGate_and x ((hkind g₂ hg).trans hk), C₁.evalGate_and x hk,
              hchild0 g₂ hg (Or.inr (Or.inl hk)), hchild1 g₂ hg (Or.inl hk)]
            have h0 := ih (emb (C₁.child (proj g₂ hg) 0)) (hemb_S _) (by rw [hproj_emb]; omega)
            have h1 := ih (emb (C₁.child (proj g₂ hg) 1)) (hemb_S _) (by rw [hproj_emb]; omega)
            rw [hproj_emb] at h0 h1
            rw [h0, h1]
        | or =>
            have hlt0 := C₁.level_lt_left (proj g₂ hg) (Or.inr (Or.inr hk))
            have hlt1 := C₁.level_lt_right (proj g₂ hg) (Or.inr hk)
            rw [C₂.evalGate_or x ((hkind g₂ hg).trans hk), C₁.evalGate_or x hk,
              hchild0 g₂ hg (Or.inr (Or.inr hk)), hchild1 g₂ hg (Or.inr hk)]
            have h0 := ih (emb (C₁.child (proj g₂ hg) 0)) (hemb_S _) (by rw [hproj_emb]; omega)
            have h1 := ih (emb (C₁.child (proj g₂ hg) 1)) (hemb_S _) (by rw [hproj_emb]; omega)
            rw [hproj_emb] at h0 h1
            rw [h0, h1]
  exact fun g₂ hg => haux (C₁.level (proj g₂ hg)).val g₂ hg le_rfl

/-- Embed any fan-in-2 Boolean circuit as a Boolean-sorted circuit over `(ℬ, 𝒜)`. -/
@[expose] def toAlgCircuit {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (C : BoolNC1Circuit Gate n) : AlgInputCircuit σ Gate n where
  depth := C.depth
  level := C.level
  gateSort := fun _ => none
  gateLabel := fun g => match C.kind g with
    | .input => .inl (C.inputPos g)
    | .const b => .inr (.bConst b)
    | .not => .inr .bNot
    | .and => .inr .bAnd
    | .or => .inr .bOr
  child := fun g p => if hp : p.val < 2 then C.child g ⟨p.val, hp⟩ else C.child g 0
  sort_ok := fun g => by cases C.kind g <;> rfl
  child_ok := fun g op hl i => by
    cases hk : C.kind g <;> simp only [hk] at hl
    · cases hl
    · cases hl; exact i.elim0
    · cases hl
      have hi1 : i.val < 1 := by simpa [boolExtSignature_arity_bNot] using i.isLt
      have hi2 : i.val < 2 := by omega
      refine ⟨?_, rfl⟩
      rw [dite_eq_left hi2]
      have h0 : (⟨i.val, hi2⟩ : Fin 2) = 0 := Fin.ext (show i.val = 0 by omega)
      rw [h0]
      exact C.level_lt_left g (Or.inl hk)
    · cases hl
      have hi2 : i.val < 2 := by simpa [boolExtSignature_arity_bAnd] using i.isLt
      refine ⟨?_, rfl⟩
      rw [dite_eq_left hi2]
      by_cases hi0 : i.val = 0
      · have h0 : (⟨i.val, hi2⟩ : Fin 2) = 0 := Fin.ext hi0
        rw [h0]; exact C.level_lt_left g (Or.inr (Or.inl hk))
      · have h1 : (⟨i.val, hi2⟩ : Fin 2) = 1 := Fin.ext (show i.val = 1 by omega)
        rw [h1]; exact C.level_lt_right g (Or.inl hk)
    · cases hl
      have hi2 : i.val < 2 := by simpa [boolExtSignature_arity_bOr] using i.isLt
      refine ⟨?_, rfl⟩
      rw [dite_eq_left hi2]
      by_cases hi0 : i.val = 0
      · have h0 : (⟨i.val, hi2⟩ : Fin 2) = 0 := Fin.ext hi0
        rw [h0]; exact C.level_lt_left g (Or.inr (Or.inr hk))
      · have h1 : (⟨i.val, hi2⟩ : Fin 2) = 1 := Fin.ext (show i.val = 1 by omega)
        rw [h1]; exact C.level_lt_right g (Or.inr hk)

theorem toAlgCircuit_depth {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (C : BoolNC1Circuit Gate n) : (C.toAlgCircuit σ).depth = C.depth := by rfl

theorem toAlgCircuit_level {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (C : BoolNC1Circuit Gate n) (g : Gate) : (C.toAlgCircuit σ).level g = C.level g := by rfl

theorem toAlgCircuit_gateSort {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (C : BoolNC1Circuit Gate n) (g : Gate) : (C.toAlgCircuit σ).gateSort g = none := by rfl

theorem toAlgCircuit_gateLabel {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (C : BoolNC1Circuit Gate n) (g : Gate) :
    (C.toAlgCircuit σ).gateLabel g = match C.kind g with
      | .input => .inl (C.inputPos g)
      | .const b => .inr (.bConst b)
      | .not => .inr .bNot
      | .and => .inr .bAnd
      | .or => .inr .bOr := by rfl

theorem toAlgCircuit_child {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (C : BoolNC1Circuit Gate n) (g : Gate) (p : Fin (max 3 σ.maxRank)) :
    (C.toAlgCircuit σ).child g p =
      if hp : p.val < 2 then C.child g ⟨p.val, hp⟩ else C.child g 0 := by rfl

theorem toAlgCircuit_gateLabel_input {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (C : BoolNC1Circuit Gate n) {g : Gate} (hk : C.kind g = .input) :
    (C.toAlgCircuit σ).gateLabel g = .inl (C.inputPos g) := by
  simp only [toAlgCircuit, hk]

theorem toAlgCircuit_gateLabel_const {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (C : BoolNC1Circuit Gate n) {g : Gate} {b : Bool}
    (hk : C.kind g = .const b) :
    (C.toAlgCircuit σ).gateLabel g = .inr (.bConst b) := by
  simp only [toAlgCircuit, hk]

theorem toAlgCircuit_gateLabel_not {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (C : BoolNC1Circuit Gate n) {g : Gate} (hk : C.kind g = .not) :
    (C.toAlgCircuit σ).gateLabel g = .inr .bNot := by
  simp only [toAlgCircuit, hk]

theorem toAlgCircuit_gateLabel_and {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (C : BoolNC1Circuit Gate n) {g : Gate} (hk : C.kind g = .and) :
    (C.toAlgCircuit σ).gateLabel g = .inr .bAnd := by
  simp only [toAlgCircuit, hk]

theorem toAlgCircuit_gateLabel_or {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (C : BoolNC1Circuit Gate n) {g : Gate} (hk : C.kind g = .or) :
    (C.toAlgCircuit σ).gateLabel g = .inr .bOr := by
  simp only [toAlgCircuit, hk]

theorem toAlgCircuit_child_lt {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (C : BoolNC1Circuit Gate n) (g : Gate)
    (p : Fin (max 3 σ.maxRank)) (hp : p.val < 2) :
    (C.toAlgCircuit σ).child g p = C.child g ⟨p.val, hp⟩ := by
  simp only [toAlgCircuit, hp, ↓reduceDIte]

theorem evalGate_toAlgCircuit {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (𝒜 : SortedAlgebra σ) (C : BoolNC1Circuit Gate n) (x : Fin n → Bool) (g : Gate) :
    ((C.toAlgCircuit σ).evalGate 𝒜 x g : Bool) = C.evalGate x g := by
  have haux : ∀ (l : ℕ) (g : Gate), (C.level g).val ≤ l →
      ((C.toAlgCircuit σ).evalGate 𝒜 x g : Bool) = C.evalGate x g := by
    intro l
    induction l with
    | zero =>
        intro g hl
        have hlv : (C.level g).val = 0 := by omega
        cases hk : C.kind g with
        | input =>
            have h1 := (C.toAlgCircuit σ).evalGate_input 𝒜 x (g := g) (i := C.inputPos g)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_input x hk]; rfl
        | const b =>
            have h1 := (C.toAlgCircuit σ).evalGate_op 𝒜 x (g := g) (op := .bConst b)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_const x hk]; rfl
        | not => have := C.level_lt_left g (Or.inl hk); omega
        | and => have := C.level_lt_left g (Or.inr (Or.inl hk)); omega
        | or => have := C.level_lt_left g (Or.inr (Or.inr hk)); omega
    | succ l ih =>
        intro g hl
        cases hk : C.kind g with
        | input =>
            have h1 := (C.toAlgCircuit σ).evalGate_input 𝒜 x (g := g) (i := C.inputPos g)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_input x hk]; rfl
        | const b =>
            have h1 := (C.toAlgCircuit σ).evalGate_op 𝒜 x (g := g) (op := .bConst b)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_const x hk]; rfl
        | not =>
            have hlt := C.level_lt_left g (Or.inl hk)
            have h1 := (C.toAlgCircuit σ).evalGate_op 𝒜 x (g := g) (op := .bNot)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_not x hk]
            have h0 := ih (C.child g 0) (by omega)
            change (!((C.toAlgCircuit σ).evalGate 𝒜 x (C.child g 0) : Bool)) = _
            rw [h0]
        | and =>
            have hlt0 := C.level_lt_left g (Or.inr (Or.inl hk))
            have hlt1 := C.level_lt_right g (Or.inl hk)
            have h1 := (C.toAlgCircuit σ).evalGate_op 𝒜 x (g := g) (op := .bAnd)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_and x hk]
            have h0 := ih (C.child g 0) (by omega)
            have h1' := ih (C.child g 1) (by omega)
            change (((C.toAlgCircuit σ).evalGate 𝒜 x (C.child g 0) : Bool) &&
              ((C.toAlgCircuit σ).evalGate 𝒜 x (C.child g 1) : Bool)) = _
            rw [h0, h1']
        | or =>
            have hlt0 := C.level_lt_left g (Or.inr (Or.inr hk))
            have hlt1 := C.level_lt_right g (Or.inr hk)
            have h1 := (C.toAlgCircuit σ).evalGate_op 𝒜 x (g := g) (op := .bOr)
              (by simp [toAlgCircuit, hk]) rfl
            rw [h1, C.evalGate_or x hk]
            have h0 := ih (C.child g 0) (by omega)
            have h1' := ih (C.child g 1) (by omega)
            change (((C.toAlgCircuit σ).evalGate 𝒜 x (C.child g 0) : Bool) ||
              ((C.toAlgCircuit σ).evalGate 𝒜 x (C.child g 1) : Bool)) = _
            rw [h0, h1']
  exact haux (C.level g).val g le_rfl

end BoolNC1Circuit

/-! ### DLOGTIME-uniform (= FO-uniform) Boolean `NC¹` families -/

/-- A DLOGTIME-uniform (= FO-uniform) Boolean `NC¹` circuit family with `m` free position
parameters: fan-in `≤ 2`, logarithmic depth `≤ depthSlope * log₂ n + depthConst`, polynomial size
`tags * n ^ dim`, and pure ordered-FO (`IsFO`) direct-connection formulas on `(Fin n, ≤, BIT)`. -/
structure UniformBoolNC1MultiFamily (m : ℕ)
    (P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop) where
  /-- Constant number of gate tags. -/
  tags : ℕ
  /-- Polynomial exponent for gate tuples. -/
  dim : ℕ
  /-- Tuple dimension is at least the number of free parameters. -/
  dim_ge : m ≤ dim
  /-- Designated output tag. -/
  outTag : Fin tags
  /-- Multiplicative slope in the logarithmic depth bound. -/
  depthSlope : ℕ
  /-- Additive constant in the logarithmic depth bound. -/
  depthConst : ℕ
  /-- The `n`-th fan-in-2 circuit on gate set `Fin tags × (Fin dim → Fin n)`. -/
  circuit : ∀ n, 0 < n → BoolNC1Circuit (Fin tags × (Fin dim → Fin n)) n
  /-- Logarithmic depth bound. -/
  depth_le : ∀ n hn, (circuit n hn).depth ≤ depthSlope * Nat.log 2 n + depthConst
  /-- FO-uniform gate-kind predicates. -/
  kindFormula : Fin tags → BoolNC1GateKind → FOMFormula emptyLanguage (Fin dim)
  kind_isFO : ∀ t k, FOMFormula.IsFO (kindFormula t k)
  kind_spec : ∀ n hn t k u, (circuit n hn).kind (t, u) = k ↔ (kindFormula t k).Realize u
  /-- FO-uniform input-wire predicate. -/
  inputFormula : Fin tags → FOMFormula emptyLanguage (Fin dim ⊕ Fin 1)
  input_isFO : ∀ t, FOMFormula.IsFO (inputFormula t)
  input_spec : ∀ n hn t u (i : Fin n),
    (circuit n hn).kind (t, u) = .input →
      ((circuit n hn).inputPos (t, u) = i ↔ (inputFormula t).Realize (Sum.elim u fun _ => i))
  /-- FO-uniform child pointer predicates. -/
  childFormula : Fin tags → Fin tags → Fin 2 → FOMFormula emptyLanguage (Fin dim ⊕ Fin dim)
  child_isFO : ∀ t₁ t₂ p, FOMFormula.IsFO (childFormula t₁ t₂ p)
  child_spec : ∀ n hn t₁ t₂ p u₁ u₂,
    (circuit n hn).child (t₁, u₁) p = (t₂, u₂) ↔ (childFormula t₁ t₂ p).Realize (Sum.elim u₁ u₂)
  /-- Functional correctness at `(outTag, padTuple v)`. -/
  computes : ∀ n hn x v,
    ((circuit n hn).evalGate x (outTag, padTuple (d := dim) hn v) = true) ↔ P n hn x v

/-- A decision problem on non-empty binary inputs belongs to DLOGTIME-uniform `NC¹`. -/
@[expose] def InUniformNC1 (P : ∀ n, 0 < n → (Fin n → Bool) → Prop) : Prop :=
  Nonempty (UniformBoolNC1MultiFamily 0 fun n hn x _ => P n hn x)

namespace UniformBoolNC1MultiFamily

/-- Lift a closed `UniformBoolNC1MultiFamily 0 P` to a `UniformAlgNC1Family σ none`. -/
noncomputable def toUniformAlgNC1Family {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin 0 → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily 0 P) : UniformAlgNC1Family σ none where
  tags := F.tags
  dim := F.dim
  depthSlope := F.depthSlope
  depthConst := F.depthConst
  circuit n hn := (F.circuit n hn).toAlgCircuit σ
  depth_le := F.depth_le
  outGate _ hn := (F.outTag, fun _ => ⟨0, hn⟩)
  out_sort _ _ := rfl
  sortFormula _ s := if s = none then .top else .bot
  sort_isFO _ s := by split_ifs <;> simp
  sort_spec _ _ _ s _ := by cases s <;> simp [BoolNC1Circuit.toAlgCircuit]
  inputFormula t := FOMFormula.and ((F.kindFormula t .input).relabel Sum.inl) (F.inputFormula t)
  input_isFO t := ⟨FOMFormula.isFO_relabel _ _ (F.kind_isFO t .input), F.input_isFO t⟩
  input_spec n hn t u i := by
    simp only [BoolNC1Circuit.toAlgCircuit, FOMFormula.realize_and, FOMFormula.realize_relabel]
    have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.inl) = u := by funext j; rfl
    rw [hcomp, ← F.kind_spec n hn t .input u]
    cases hk : (F.circuit n hn).kind (t, u) with
    | input =>
        simp only [Sum.inl.injEq, true_and]
        exact F.input_spec n hn t u i hk
    | const _ | not | and | or => simp
  opFormula t op := match op with
    | .bConst b => F.kindFormula t (.const b)
    | .bNot => F.kindFormula t .not
    | .bAnd => F.kindFormula t .and
    | .bOr => F.kindFormula t .or
    | _ => .bot
  op_isFO t op := by
    cases op with
    | bConst b => exact F.kind_isFO t (.const b)
    | bNot => exact F.kind_isFO t .not
    | bAnd => exact F.kind_isFO t .and
    | bOr => exact F.kind_isFO t .or
    | _ => exact FOMFormula.isFO_bot
  op_spec n hn t op u := by
    simp only [BoolNC1Circuit.toAlgCircuit]
    cases op with
    | bConst b =>
        rw [← F.kind_spec n hn t (.const b) u]
        cases (F.circuit n hn).kind (t, u) <;> simp
    | bNot =>
        rw [← F.kind_spec n hn t .not u]
        cases (F.circuit n hn).kind (t, u) <;> simp
    | bAnd =>
        rw [← F.kind_spec n hn t .and u]
        cases (F.circuit n hn).kind (t, u) <;> simp
    | bOr =>
        rw [← F.kind_spec n hn t .or u]
        cases (F.circuit n hn).kind (t, u) <;> simp
    | algOp _ => cases (F.circuit n hn).kind (t, u) <;> simp
    | mux _ => cases (F.circuit n hn).kind (t, u) <;> simp
  childFormula t₁ t₂ p :=
    if hp : p.val < 2 then F.childFormula t₁ t₂ ⟨p.val, hp⟩ else F.childFormula t₁ t₂ 0
  child_isFO t₁ t₂ p := by
    by_cases hp : p.val < 2
    · simp only [hp, ↓reduceDIte]; exact F.child_isFO t₁ t₂ ⟨p.val, hp⟩
    · simp only [hp, ↓reduceDIte]; exact F.child_isFO t₁ t₂ 0
  child_spec n hn t₁ t₂ p u₁ u₂ := by
    simp only [BoolNC1Circuit.toAlgCircuit]
    by_cases hp : p.val < 2
    · simp only [hp, ↓reduceDIte]; exact F.child_spec n hn t₁ t₂ ⟨p.val, hp⟩ u₁ u₂
    · simp only [hp, ↓reduceDIte]; exact F.child_spec n hn t₁ t₂ 0 u₁ u₂
  outFormula t :=
    if t = F.outTag then FOMFormula.iAnd fun i : Fin F.dim => FOMFormula.isZero i else .bot
  out_isFO t := by
    split_ifs
    · exact FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_isZero _
    · exact FOMFormula.isFO_bot
  out_spec n hn t u := by
    by_cases ht : t = F.outTag
    · subst ht
      simp [funext_iff, Fin.ext_iff, eq_comm]
    · simp [ht, Ne.symm ht]

theorem eval_toUniformAlgNC1Family {S : Type*} [Fintype S] [DecidableEq S]
    {σ : SortedSignature S} (𝒜 : SortedAlgebra σ)
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin 0 → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily 0 P) {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    ((F.toUniformAlgNC1Family σ).eval 𝒜 hn x = true) ↔ P n hn x Fin.elim0 := by
  have hp : (fun _ : Fin F.dim => (⟨0, hn⟩ : Fin n)) = padTuple (d := F.dim) hn Fin.elim0 := by
    funext i; simp [padTuple_apply]
  have hev : (F.toUniformAlgNC1Family σ).eval 𝒜 hn x =
      ((F.circuit n hn).toAlgCircuit σ).evalGate 𝒜 x (F.outTag, fun _ => ⟨0, hn⟩) := rfl
  rw [hev, BoolNC1Circuit.evalGate_toAlgCircuit, hp]
  exact F.computes n hn x Fin.elim0

/-- Depth-0 `NC¹` family for any pure ordered-FO predicate `φ` on `(Fin n, ≤, BIT)`. -/
noncomputable def ofPureFO {m : ℕ} (φ : FOMFormula emptyLanguage (Fin m))
    (hφ : FOMFormula.IsFO φ) :
    UniformBoolNC1MultiFamily m (fun _ _ _ v => φ.Realize v) where
  tags := 1
  dim := m
  dim_ge := le_rfl
  outTag := 0
  depthSlope := 0
  depthConst := 0
  circuit n hn :=
    { depth := 0
      level := fun _ => 0
      kind := fun g => .const (@decide (φ.Realize g.2) (Classical.propDecidable _))
      inputPos := fun _ => ⟨0, hn⟩
      child := fun g _ => g
      level_lt_left := fun _ h => by rcases h with h | h | h <;> simp at h
      level_lt_right := fun _ h => by rcases h with h | h <;> simp at h }
  depth_le _ _ := Nat.zero_le _
  kindFormula _ k := match k with
    | .const true => φ
    | .const false => φ.not
    | _ => .bot
  kind_isFO _ k := by
    cases k with
    | const b => cases b <;> exact hφ
    | _ => exact FOMFormula.isFO_bot
  kind_spec _ _ _ k _ := by
    cases k with
    | const b => cases b <;> simp
    | input | not | and | or => simp
  inputFormula _ := .bot
  input_isFO _ := FOMFormula.isFO_bot
  input_spec _ _ _ _ _ h := by cases h
  childFormula _ _ _ := FOMFormula.iAnd fun i : Fin m => FOMFormula.eq (.inl i) (.inr i)
  child_isFO _ _ _ := FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  child_spec _ _ t₁ t₂ _ u₁ u₂ := by
    have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
    subst ht
    simp [funext_iff]
  computes n hn x v := by
    have hp : padTuple (d := m) hn v = v := funext fun i => padTuple_apply_lt hn v i.isLt
    rw [BoolNC1Circuit.evalGate_const _ _ rfl, hp]
    simp

/-- Depth-0 `NC¹` family reading input bit `x (v idx)`. -/
noncomputable def ofInput {m : ℕ} (idx : Fin m) :
    UniformBoolNC1MultiFamily m (fun _ _ x v => x (v idx) = true) where
  tags := 1
  dim := m
  dim_ge := le_rfl
  outTag := 0
  depthSlope := 0
  depthConst := 0
  circuit _ _ :=
    { depth := 0
      level := fun _ => 0
      kind := fun _ => .input
      inputPos := fun g => g.2 idx
      child := fun g _ => g
      level_lt_left := fun _ h => by rcases h with h | h | h <;> simp at h
      level_lt_right := fun _ h => by rcases h with h | h <;> simp at h }
  depth_le _ _ := Nat.zero_le _
  kindFormula _ k := if k = .input then .top else .bot
  kind_isFO _ k := by split_ifs <;> simp
  kind_spec _ _ _ k _ := by cases k <;> simp
  inputFormula _ := FOMFormula.eq (.inl idx) (.inr 0)
  input_isFO _ := FOMFormula.isFO_eq _ _
  input_spec _ _ _ _ _ _ := by simp
  childFormula _ _ _ := FOMFormula.iAnd fun i : Fin m => FOMFormula.eq (.inl i) (.inr i)
  child_isFO _ _ _ := FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _
  child_spec _ _ t₁ t₂ _ u₁ u₂ := by
    have ht : t₁ = t₂ := Subsingleton.elim t₁ t₂
    subst ht
    simp [funext_iff]
  computes n hn x v := by
    rw [BoolNC1Circuit.evalGate_input _ _ rfl]
    simp [padTuple_apply_lt hn v idx.isLt]

/-- Add a single uniform unary (`not` or wire-copy via `and g g`) layer on top of `F`, with an
FO-definable coordinate map `mapFn : (Fin D → Fin n) → (Fin D → Fin n)`. -/
noncomputable def addUnaryLayer {m m' : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    {Q : ∀ n, 0 < n → (Fin n → Bool) → (Fin m' → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily m P) (isNot : Bool)
    (mapFn : ∀ n, 0 < n → (Fin (max F.dim m') → Fin n) → (Fin (max F.dim m') → Fin n))
    (mapFormula : FOMFormula emptyLanguage (Fin (max F.dim m') ⊕ Fin (max F.dim m')))
    (hmap_isFO : FOMFormula.IsFO mapFormula)
    (hmap_spec : ∀ n hn u₁ u₂,
      mapFn n hn u₁ = u₂ ↔ mapFormula.Realize (Sum.elim u₁ u₂))
    (hspec : ∀ n hn x (v : Fin m' → Fin n),
      let u := mapFn n hn (padTuple (d := max F.dim m') hn v)
      let b := (F.circuit n hn).evalGate x (F.outTag,
        fun i => u ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩)
      ((if isNot then !b else b) = true) ↔ Q n hn x v) :
    UniformBoolNC1MultiFamily m' Q := by
  let D := max F.dim m'
  let toOld : Fin F.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩
  let tagEquiv : Fin (F.tags + 1) ≃ Option (Fin F.tags) := finSuccEquivLast
  let topKind : BoolNC1GateKind := if isNot then .not else .and
  let mkCirc : ∀ n, 0 < n → BoolNC1Circuit (Fin (F.tags + 1) × (Fin D → Fin n)) n := fun n hn =>
    { depth := (F.circuit n hn).depth + 1
      level := fun g =>
        match tagEquiv g.1 with
        | none => Fin.last ((F.circuit n hn).depth + 1)
        | some s => Fin.castSucc ((F.circuit n hn).level (s, g.2 ∘ toOld))
      kind := fun g =>
        match tagEquiv g.1 with
        | none => topKind
        | some s => (F.circuit n hn).kind (s, g.2 ∘ toOld)
      inputPos := fun g =>
        match tagEquiv g.1 with
        | none => ⟨0, hn⟩
        | some s => (F.circuit n hn).inputPos (s, g.2 ∘ toOld)
      child := fun g p =>
        match tagEquiv g.1 with
        | none => (tagEquiv.symm (some F.outTag), mapFn n hn g.2)
        | some s =>
            let ch := (F.circuit n hn).child (s, g.2 ∘ toOld) p
            (tagEquiv.symm (some ch.1), padTuple (d := D) hn ch.2)
      level_lt_left := fun g h => by
        cases h1 : tagEquiv g.1 with
        | none =>
            simp only [Equiv.apply_symm_apply]
            exact Fin.castSucc_lt_last _
        | some s =>
            simp only [h1, Equiv.apply_symm_apply] at h ⊢
            have hp : padTuple (d := D) hn ((F.circuit n hn).child (s, g.2 ∘ toOld) 0).2 ∘ toOld =
                ((F.circuit n hn).child (s, g.2 ∘ toOld) 0).2 :=
              funext fun i => padTuple_apply_lt hn _ i.isLt
            rw [hp]
            exact Fin.castSucc_lt_castSucc_iff.mpr ((F.circuit n hn).level_lt_left _ h)
      level_lt_right := fun g h => by
        cases h1 : tagEquiv g.1 with
        | none =>
            simp only [Equiv.apply_symm_apply]
            exact Fin.castSucc_lt_last _
        | some s =>
            simp only [h1, Equiv.apply_symm_apply] at h ⊢
            have hp : padTuple (d := D) hn ((F.circuit n hn).child (s, g.2 ∘ toOld) 1).2 ∘ toOld =
                ((F.circuit n hn).child (s, g.2 ∘ toOld) 1).2 :=
              funext fun i => padTuple_apply_lt hn _ i.isLt
            rw [hp]
            exact Fin.castSucc_lt_castSucc_iff.mpr ((F.circuit n hn).level_lt_right _ h) }
  refine
    { tags := F.tags + 1
      dim := D
      dim_ge := Nat.le_max_right _ _
      outTag := tagEquiv.symm none
      depthSlope := F.depthSlope
      depthConst := F.depthConst + 1
      circuit := mkCirc
      depth_le := fun n hn => by
        have := F.depth_le n hn; dsimp only [mkCirc]; omega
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
        | none =>
            simp only [h] at hk
            cases isNot <;> simp [topKind] at hk
        | some s =>
            simp only [h] at hk
            simp only [FOMFormula.realize_relabel]
            have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.map toOld id) =
                Sum.elim (u ∘ toOld) (fun _ => i) := by funext z; cases z <;> rfl
            rw [hcomp]
            exact F.input_spec n hn s (u ∘ toOld) i hk
      childFormula := fun t₁ t₂ p =>
        match tagEquiv t₁, tagEquiv t₂ with
        | none, some s₂ => if s₂ = F.outTag then mapFormula else .bot
        | some s₁, some s₂ =>
            FOMFormula.and ((F.childFormula s₁ s₂ p).relabel (Sum.map toOld toOld))
              ((isZeroTailFOM F.dim D).relabel Sum.inr)
        | _, _ => .bot
      child_isFO := fun t₁ t₂ p => by
        cases tagEquiv t₁ with
        | none =>
            cases tagEquiv t₂ with
            | none => exact FOMFormula.isFO_bot
            | some s₂ => dsimp only; split_ifs <;> [exact hmap_isFO; exact FOMFormula.isFO_bot]
        | some s₁ =>
            cases tagEquiv t₂ with
            | none => exact FOMFormula.isFO_bot
            | some s₂ =>
                exact ⟨FOMFormula.isFO_relabel _ _ (F.child_isFO s₁ s₂ p),
                  FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM F.dim D)⟩
      child_spec := fun n hn t₁ t₂ p u₁ u₂ => by
        simp only [mkCirc]
        cases h1 : tagEquiv t₁ with
        | none =>
            cases h2 : tagEquiv t₂ with
            | none =>
                simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                intro ht; have := congrArg tagEquiv ht; simp [h2] at this
            | some s₂ =>
                dsimp only
                by_cases hs : s₂ = F.outTag
                · subst hs
                  have ht : tagEquiv.symm (some F.outTag) = t₂ :=
                    tagEquiv.injective (by simp [h2])
                  simp only [↓reduceIte, Prod.mk.injEq, ht, true_and]
                  exact hmap_spec n hn u₁ u₂
                · simp only [hs, ↓reduceIte, Prod.mk.injEq, FOMFormula.realize_bot, iff_false,
                    not_and]
                  intro ht _
                  have := congrArg tagEquiv ht
                  simp only [Equiv.apply_symm_apply, h2, Option.some.injEq] at this
                  exact hs this.symm
        | some s₁ =>
            cases h2 : tagEquiv t₂ with
            | none =>
                simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
            | some s₂ =>
                simp only [Prod.mk.injEq, FOMFormula.realize_and, FOMFormula.realize_relabel]
                have hcomp : (Sum.elim u₁ u₂ ∘ Sum.map toOld toOld) =
                    Sum.elim (u₁ ∘ toOld) (u₂ ∘ toOld) := by funext z; cases z <;> rfl
                rw [hcomp, realize_isZeroTailFOM, ← F.child_spec n hn s₁ s₂ p (u₁ ∘ toOld)
                  (u₂ ∘ toOld)]
                constructor
                · rintro ⟨ht, hu⟩
                  have hs : ((F.circuit n hn).child (s₁, u₁ ∘ toOld) p).1 = s₂ := by
                    have := congrArg tagEquiv ht
                    simpa [h2] using this
                  refine ⟨Prod.ext hs ?_, fun i hi => by
                    rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                  funext i
                  have hci := congrFun hu (toOld i)
                  simp only [padTuple_apply, toOld, i.isLt, ↓reduceDIte] at hci
                  exact hci
                · rintro ⟨hch, hzero⟩
                  have h1' : ((F.circuit n hn).child (s₁, u₁ ∘ toOld) p).1 = s₂ :=
                    (Prod.mk.inj hch).1
                  have h2' : ((F.circuit n hn).child (s₁, u₁ ∘ toOld) p).2 = u₂ ∘ toOld :=
                    (Prod.mk.inj hch).2
                  refine ⟨tagEquiv.injective (by simp [h1', h2]), ?_⟩
                  funext i
                  by_cases hi : i.val < F.dim
                  · rw [h2', padTuple_apply_lt hn _ hi]; rfl
                  · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                    exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
      computes := fun n hn x v => ?_ }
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
    have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F.circuit n hn) (mkCirc n hn) x S proj emb
      (fun h => ⟨h.1, by simp [emb]⟩)
      (fun h => Prod.ext (by
        have h1 := hpt (emb h) ⟨h.1, by simp [emb]⟩
        simp only [emb, Equiv.apply_symm_apply] at h1; injection h1 with h1'; exact h1'.symm)
        (funext fun i => padTuple_apply_lt hn h.2 i.isLt))
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
    intro s u
    have hS : S (tagEquiv.symm (some s), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toOld) := Prod.ext (by
      have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; exact h2'.symm) rfl
    rwa [hpr] at h1
  have hsp := hspec n hn x v
  dsimp only at hsp
  rw [← hsp]
  cases isNot with
  | true =>
      rw [(mkCirc n hn).evalGate_not x (by simp [mkCirc, topKind])]
      simp only [mkCirc, Equiv.apply_symm_apply, ↓reduceIte]
      rw [hold F.outTag (mapFn n hn (padTuple (d := D) hn v))]
      rfl
  | false =>
      rw [(mkCirc n hn).evalGate_and x (by simp [mkCirc, topKind])]
      simp only [mkCirc, Equiv.apply_symm_apply, Bool.and_self, Bool.false_eq_true, ↓reduceIte]
      rw [hold F.outTag (mapFn n hn (padTuple (d := D) hn v))]
      rfl

/-- Negate a `UniformBoolNC1MultiFamily` (adds depth 1). -/
noncomputable def neg {m : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily m P) :
    UniformBoolNC1MultiFamily m (fun n hn x v => ¬ P n hn x v) :=
  F.addUnaryLayer true (fun _ _ u => u)
    (FOMFormula.iAnd fun i : Fin (max F.dim m) => FOMFormula.eq (.inl i) (.inr i))
    (FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _)
    (fun _ _ _ _ => by simp [funext_iff])
    (fun n hn x v => by
      dsimp only
      rw [padTuple_proj_eq hn (Nat.le_max_left _ _)]
      have hc := F.computes n hn x v
      cases h : (F.circuit n hn).evalGate x (F.outTag, padTuple (d := F.dim) hn v) <;>
        simp [h] at hc ⊢ <;> tauto)

/-- Relabel free parameters of a `UniformBoolNC1MultiFamily` (adds depth 1). -/
noncomputable def relabel {m m' : ℕ}
    {P : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (f : Fin m → Fin m') (F : UniformBoolNC1MultiFamily m P) :
    UniformBoolNC1MultiFamily m' (fun n hn x v => P n hn x (v ∘ f)) :=
  let D := max F.dim m'
  have hmD : m ≤ D := F.dim_ge.trans (Nat.le_max_left _ _)
  have hm'D : m' ≤ D := Nat.le_max_right _ _
  F.addUnaryLayer false
    (fun _ hn u => padTuple (d := D) hn fun i : Fin m =>
      u ⟨(f i).val, lt_of_lt_of_le (f i).isLt hm'D⟩)
    (FOMFormula.and
      (FOMFormula.iAnd fun i : Fin m =>
        FOMFormula.eq (.inr ⟨i.val, lt_of_lt_of_le i.isLt hmD⟩)
          (.inl ⟨(f i).val, lt_of_lt_of_le (f i).isLt hm'D⟩))
      ((isZeroTailFOM m D).relabel Sum.inr))
    ⟨FOMFormula.isFO_iAnd _ fun _ => FOMFormula.isFO_eq _ _,
      FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM m D)⟩
    (fun _ hn u₁ u₂ => by
      simp only [FOMFormula.realize_and, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
        FOMFormula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
      have htail : (isZeroTailFOM m D).Realize
          (Sum.elim u₁ u₂ ∘ (Sum.inr : Fin D → Fin D ⊕ Fin D)) ↔
          ∀ i : Fin D, m ≤ i.val → (u₂ i).val = 0 := realize_isZeroTailFOM m D u₂
      rw [htail]
      constructor
      · rintro rfl
        refine ⟨fun i => by simp [padTuple_apply, i.isLt],
          fun i hi => by simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
      · rintro ⟨heq, hzero⟩
        funext i
        by_cases hi : i.val < m
        · simp only [padTuple_apply, hi, ↓reduceDIte]
          exact (heq ⟨i.val, hi⟩).symm
        · simp only [padTuple_apply, hi, ↓reduceDIte]
          exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm)
    (fun n hn x v => by
      dsimp only
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hv : (fun i : Fin m => padTuple (d := D) hn v
          ⟨(f i).val, lt_of_lt_of_le (f i).isLt hm'D⟩) = v ∘ f := by
        funext i; simp [padTuple_apply, (f i).isLt]
      rw [hv, padTuple_proj_eq hn (Nat.le_max_left _ _), F.computes])

/-- Binary `and` (`isAnd = true`) or `or` (`isAnd = false`) of two `UniformBoolNC1MultiFamily`s
(adds depth 1). -/
noncomputable def binOp {m : ℕ} (isAnd : Bool)
    {P Q : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily m P) (G : UniformBoolNC1MultiFamily m Q) :
    UniformBoolNC1MultiFamily m
      (fun n hn x v => if isAnd then P n hn x v ∧ Q n hn x v else P n hn x v ∨ Q n hn x v) := by
  let D := max F.dim G.dim
  have hDm : m ≤ D := F.dim_ge.trans (Nat.le_max_left _ _)
  let toF : Fin F.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_left _ _)⟩
  let toG : Fin G.dim → Fin D := fun i => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.le_max_right _ _)⟩
  let topKind : BoolNC1GateKind := if isAnd then .and else .or
  let tagEquiv : Fin (F.tags + G.tags + 1) ≃ (Fin F.tags ⊕ Fin G.tags) ⊕ Unit :=
    (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).trans
      (Equiv.sumCongr finSumFinEquiv.symm (Equiv.refl _))
  let mkCirc : ∀ n, 0 < n → BoolNC1Circuit (Fin (F.tags + G.tags + 1) × (Fin D → Fin n)) n :=
    fun n hn =>
      let dM := max (F.circuit n hn).depth (G.circuit n hn).depth
      { depth := dM + 1
        level := fun g =>
          match tagEquiv g.1 with
          | .inl (.inl s) =>
              ⟨((F.circuit n hn).level (s, g.2 ∘ toF)).val, by
                have := ((F.circuit n hn).level (s, g.2 ∘ toF)).isLt; omega⟩
          | .inl (.inr s) =>
              ⟨((G.circuit n hn).level (s, g.2 ∘ toG)).val, by
                have := ((G.circuit n hn).level (s, g.2 ∘ toG)).isLt; omega⟩
          | .inr () => Fin.last (dM + 1)
        kind := fun g =>
          match tagEquiv g.1 with
          | .inl (.inl s) => (F.circuit n hn).kind (s, g.2 ∘ toF)
          | .inl (.inr s) => (G.circuit n hn).kind (s, g.2 ∘ toG)
          | .inr () => topKind
        inputPos := fun g =>
          match tagEquiv g.1 with
          | .inl (.inl s) => (F.circuit n hn).inputPos (s, g.2 ∘ toF)
          | .inl (.inr s) => (G.circuit n hn).inputPos (s, g.2 ∘ toG)
          | .inr () => ⟨0, hn⟩
        child := fun g p =>
          match tagEquiv g.1 with
          | .inl (.inl s) =>
              let ch := (F.circuit n hn).child (s, g.2 ∘ toF) p
              (tagEquiv.symm (.inl (.inl ch.1)), padTuple (d := D) hn ch.2)
          | .inl (.inr s) =>
              let ch := (G.circuit n hn).child (s, g.2 ∘ toG) p
              (tagEquiv.symm (.inl (.inr ch.1)), padTuple (d := D) hn ch.2)
          | .inr () =>
              if p = 0 then (tagEquiv.symm (.inl (.inl F.outTag)), g.2)
              else (tagEquiv.symm (.inl (.inr G.outTag)), g.2)
        level_lt_left := fun g h => by
          cases h1 : tagEquiv g.1 with
          | inl ab =>
              cases ab with
              | inl s =>
                  simp only [h1, Equiv.apply_symm_apply] at h ⊢
                  rw [Fin.lt_def]
                  have hp : padTuple (d := D) hn ((F.circuit n hn).child (s, g.2 ∘ toF) 0).2 ∘ toF =
                      ((F.circuit n hn).child (s, g.2 ∘ toF) 0).2 :=
                    funext fun i => padTuple_apply_lt hn _ i.isLt
                  dsimp only
                  rw [hp]
                  exact (F.circuit n hn).level_lt_left _ h
              | inr s =>
                  simp only [h1, Equiv.apply_symm_apply] at h ⊢
                  rw [Fin.lt_def]
                  have hp : padTuple (d := D) hn ((G.circuit n hn).child (s, g.2 ∘ toG) 0).2 ∘ toG =
                      ((G.circuit n hn).child (s, g.2 ∘ toG) 0).2 :=
                    funext fun i => padTuple_apply_lt hn _ i.isLt
                  dsimp only
                  rw [hp]
                  exact (G.circuit n hn).level_lt_left _ h
          | inr _ =>
              simp only [↓reduceIte, Equiv.apply_symm_apply, Fin.lt_def, Fin.val_last]
              have := ((F.circuit n hn).level (F.outTag, g.2 ∘ toF)).isLt; omega
        level_lt_right := fun g h => by
          cases h1 : tagEquiv g.1 with
          | inl ab =>
              cases ab with
              | inl s =>
                  simp only [h1, Equiv.apply_symm_apply] at h ⊢
                  rw [Fin.lt_def]
                  have hp : padTuple (d := D) hn ((F.circuit n hn).child (s, g.2 ∘ toF) 1).2 ∘ toF =
                      ((F.circuit n hn).child (s, g.2 ∘ toF) 1).2 :=
                    funext fun i => padTuple_apply_lt hn _ i.isLt
                  dsimp only
                  rw [hp]
                  exact (F.circuit n hn).level_lt_right _ h
              | inr s =>
                  simp only [h1, Equiv.apply_symm_apply] at h ⊢
                  rw [Fin.lt_def]
                  have hp : padTuple (d := D) hn ((G.circuit n hn).child (s, g.2 ∘ toG) 1).2 ∘ toG =
                      ((G.circuit n hn).child (s, g.2 ∘ toG) 1).2 :=
                    funext fun i => padTuple_apply_lt hn _ i.isLt
                  dsimp only
                  rw [hp]
                  exact (G.circuit n hn).level_lt_right _ h
          | inr _ =>
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              simp only [h10, ↓reduceIte, Equiv.apply_symm_apply, Fin.lt_def, Fin.val_last]
              have := ((G.circuit n hn).level (G.outTag, g.2 ∘ toG)).isLt; omega }
  refine
    { tags := F.tags + G.tags + 1
      dim := D
      dim_ge := hDm
      outTag := tagEquiv.symm (.inr ())
      depthSlope := max F.depthSlope G.depthSlope
      depthConst := max F.depthConst G.depthConst + 1
      circuit := mkCirc
      depth_le := fun n hn => by
        have hF := F.depth_le n hn
        have hG := G.depth_le n hn
        have h1 : F.depthSlope * Nat.log 2 n ≤ max F.depthSlope G.depthSlope * Nat.log 2 n :=
          Nat.mul_le_mul_right _ (Nat.le_max_left _ _)
        have h2 : G.depthSlope * Nat.log 2 n ≤ max F.depthSlope G.depthSlope * Nat.log 2 n :=
          Nat.mul_le_mul_right _ (Nat.le_max_right _ _)
        dsimp only [mkCirc]
        omega
      kindFormula := fun t k =>
        match tagEquiv t with
        | .inl (.inl s) => (F.kindFormula s k).relabel toF
        | .inl (.inr s) => (G.kindFormula s k).relabel toG
        | .inr () => if k = topKind then .top else .bot
      kind_isFO := fun t k => by
        cases tagEquiv t with
        | inl ab =>
            cases ab with
            | inl s => exact FOMFormula.isFO_relabel _ _ (F.kind_isFO s k)
            | inr s => exact FOMFormula.isFO_relabel _ _ (G.kind_isFO s k)
        | inr _ => dsimp only; split_ifs <;> simp
      kind_spec := fun n hn t k u => by
        simp only [mkCirc]
        cases tagEquiv t with
        | inl ab =>
            cases ab with
            | inl s =>
                simp only [FOMFormula.realize_relabel]; exact F.kind_spec n hn s k (u ∘ toF)
            | inr s =>
                simp only [FOMFormula.realize_relabel]; exact G.kind_spec n hn s k (u ∘ toG)
        | inr _ =>
            by_cases hk : k = topKind
            · subst hk; simp
            · simp [hk, Ne.symm hk]
      inputFormula := fun t =>
        match tagEquiv t with
        | .inl (.inl s) => (F.inputFormula s).relabel (Sum.map toF id)
        | .inl (.inr s) => (G.inputFormula s).relabel (Sum.map toG id)
        | .inr () => .bot
      input_isFO := fun t => by
        cases tagEquiv t with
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
                rw [hcomp]; exact F.input_spec n hn s (u ∘ toF) i hk
            | inr s =>
                simp only [h] at hk
                simp only [FOMFormula.realize_relabel]
                have hcomp : ((Sum.elim u fun _ : Fin 1 => i) ∘ Sum.map toG id) =
                    Sum.elim (u ∘ toG) (fun _ => i) := by funext z; cases z <;> rfl
                rw [hcomp]; exact G.input_spec n hn s (u ∘ toG) i hk
        | inr _ => simp only [h] at hk; cases isAnd <;> simp [topKind] at hk
      childFormula := fun t₁ t₂ p =>
        match tagEquiv t₁, tagEquiv t₂ with
        | .inl (.inl s₁), .inl (.inl s₂) =>
            FOMFormula.and ((F.childFormula s₁ s₂ p).relabel (Sum.map toF toF))
              ((isZeroTailFOM F.dim D).relabel Sum.inr)
        | .inl (.inr s₁), .inl (.inr s₂) =>
            FOMFormula.and ((G.childFormula s₁ s₂ p).relabel (Sum.map toG toG))
              ((isZeroTailFOM G.dim D).relabel Sum.inr)
        | .inr (), .inl (.inl s₂) =>
            if p = 0 ∧ s₂ = F.outTag then
              FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (.inl i) (.inr i)
            else .bot
        | .inr (), .inl (.inr s₂) =>
            if p ≠ 0 ∧ s₂ = G.outTag then
              FOMFormula.iAnd fun i : Fin D => FOMFormula.eq (.inl i) (.inr i)
            else .bot
        | _, _ => .bot
      child_isFO := fun t₁ t₂ p => by
        cases tagEquiv t₁ with
        | inl ab₁ =>
            cases ab₁ with
            | inl s₁ =>
                cases tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl s₂ =>
                        exact ⟨FOMFormula.isFO_relabel _ _ (F.child_isFO s₁ s₂ p),
                          FOMFormula.isFO_relabel _ _ (isFO_isZeroTailFOM F.dim D)⟩
                    | inr _ => exact FOMFormula.isFO_bot
                | inr _ => exact FOMFormula.isFO_bot
            | inr s₁ =>
                cases tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl _ => exact FOMFormula.isFO_bot
                    | inr s₂ =>
                        exact ⟨FOMFormula.isFO_relabel _ _ (G.child_isFO s₁ s₂ p),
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
      child_spec := fun n hn t₁ t₂ p u₁ u₂ => by
        simp only [mkCirc]
        cases h1 : tagEquiv t₁ with
        | inl ab₁ =>
            cases ab₁ with
            | inl s₁ =>
                cases h2 : tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl s₂ =>
                        simp only [Prod.mk.injEq, FOMFormula.realize_and,
                          FOMFormula.realize_relabel]
                        have hcomp : (Sum.elim u₁ u₂ ∘ Sum.map toF toF) =
                            Sum.elim (u₁ ∘ toF) (u₂ ∘ toF) := by funext z; cases z <;> rfl
                        rw [hcomp, realize_isZeroTailFOM,
                          ← F.child_spec n hn s₁ s₂ p (u₁ ∘ toF) (u₂ ∘ toF)]
                        constructor
                        · rintro ⟨ht, hu⟩
                          have hs : ((F.circuit n hn).child (s₁, u₁ ∘ toF) p).1 = s₂ := by
                            have := congrArg tagEquiv ht
                            simp only [Equiv.apply_symm_apply, h2] at this
                            injection this with h'; injection h'
                          refine ⟨Prod.ext hs ?_, fun i hi => by
                            rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                          funext i
                          have hci := congrFun hu (toF i)
                          simp only [padTuple_apply, toF, i.isLt, ↓reduceDIte] at hci
                          exact hci
                        · rintro ⟨hch, hzero⟩
                          have h1' := (Prod.mk.inj hch).1
                          have h2' := (Prod.mk.inj hch).2
                          refine ⟨tagEquiv.injective (by simp [h1', h2]), ?_⟩
                          funext i
                          by_cases hi : i.val < F.dim
                          · rw [h2', padTuple_apply_lt hn _ hi]; rfl
                          · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                            exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
                    | inr _ =>
                        simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                        intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                | inr _ =>
                    simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
            | inr s₁ =>
                cases h2 : tagEquiv t₂ with
                | inl ab₂ =>
                    cases ab₂ with
                    | inl _ =>
                        simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                        intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                    | inr s₂ =>
                        simp only [Prod.mk.injEq, FOMFormula.realize_and,
                          FOMFormula.realize_relabel]
                        have hcomp : (Sum.elim u₁ u₂ ∘ Sum.map toG toG) =
                            Sum.elim (u₁ ∘ toG) (u₂ ∘ toG) := by funext z; cases z <;> rfl
                        rw [hcomp, realize_isZeroTailFOM,
                          ← G.child_spec n hn s₁ s₂ p (u₁ ∘ toG) (u₂ ∘ toG)]
                        constructor
                        · rintro ⟨ht, hu⟩
                          have hs : ((G.circuit n hn).child (s₁, u₁ ∘ toG) p).1 = s₂ := by
                            have := congrArg tagEquiv ht
                            simp only [Equiv.apply_symm_apply, h2] at this
                            injection this with h'; injection h'
                          refine ⟨Prod.ext hs ?_, fun i hi => by
                            rw [← hu]; simp [padTuple_apply, Nat.not_lt.mpr hi]⟩
                          funext i
                          have hci := congrFun hu (toG i)
                          simp only [padTuple_apply, toG, i.isLt, ↓reduceDIte] at hci
                          exact hci
                        · rintro ⟨hch, hzero⟩
                          have h1' := (Prod.mk.inj hch).1
                          have h2' := (Prod.mk.inj hch).2
                          refine ⟨tagEquiv.injective (by simp [h1', h2]), ?_⟩
                          funext i
                          by_cases hi : i.val < G.dim
                          · rw [h2', padTuple_apply_lt hn _ hi]; rfl
                          · rw [padTuple_apply_ge hn _ (Nat.le_of_not_lt hi)]
                            exact Fin.ext (hzero i (Nat.le_of_not_lt hi)).symm
                | inr _ =>
                    simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                    intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
        | inr _ =>
            cases h2 : tagEquiv t₂ with
            | inl ab₂ =>
                cases ab₂ with
                | inl s₂ =>
                    dsimp only
                    by_cases hp : p = 0
                    · subst hp
                      by_cases hs : s₂ = F.outTag
                      · subst hs
                        have ht : tagEquiv.symm (.inl (.inl F.outTag)) = t₂ :=
                          tagEquiv.injective (by simp [h2])
                        simp [ht, funext_iff]
                      · simp only [↓reduceIte, true_and, hs, Prod.mk.injEq, FOMFormula.realize_bot,
                          iff_false, not_and]
                        intro ht _; have := congrArg tagEquiv ht
                        simp only [Equiv.apply_symm_apply, h2] at this
                        injection this with h'; injection h' with h''; exact hs h''.symm
                    · simp only [hp, ↓reduceIte, false_and, Prod.mk.injEq, FOMFormula.realize_bot,
                        iff_false, not_and]
                      intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                | inr s₂ =>
                    dsimp only
                    by_cases hp : p = 0
                    · subst hp
                      simp only [↓reduceIte, ne_eq, not_true_eq_false, false_and, Prod.mk.injEq,
                        FOMFormula.realize_bot, iff_false, not_and]
                      intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
                    · by_cases hs : s₂ = G.outTag
                      · subst hs
                        have ht : tagEquiv.symm (.inl (.inr G.outTag)) = t₂ :=
                          tagEquiv.injective (by simp [h2])
                        simp [hp, ht, funext_iff]
                      · simp only [hp, ↓reduceIte, ne_eq, not_false_eq_true, true_and, hs,
                          Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                        intro ht _; have := congrArg tagEquiv ht
                        simp only [Equiv.apply_symm_apply, h2] at this
                        injection this with h'; injection h' with h''; exact hs h''.symm
            | inr _ =>
                dsimp only
                split_ifs <;>
                · simp only [Prod.mk.injEq, FOMFormula.realize_bot, iff_false, not_and]
                  intro ht _; have := congrArg tagEquiv ht; simp [h2] at this
      computes := fun n hn x v => ?_ }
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
    have hpt : ∀ g (hg : S g), tagEquiv g.1 = .inl (.inl (proj g hg).1) :=
      fun g hg => Classical.choose_spec hg
    have hsim := BoolNC1Circuit.evalGate_eq_of_embed (F.circuit n hn) (mkCirc n hn) x S proj emb
      (fun h => ⟨h.1, by simp [emb]⟩)
      (fun h => Prod.ext (by
        have h1 := hpt (emb h) ⟨h.1, by simp [emb]⟩
        simp only [emb, Equiv.apply_symm_apply] at h1
        injection h1 with h1'; injection h1' with h1''; exact h1''.symm)
        (funext fun i => padTuple_apply_lt hn h.2 i.isLt))
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
    intro s u
    have hS : S (tagEquiv.symm (.inl (.inl s)), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toF) := Prod.ext (by
      have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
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
    have hpt : ∀ g (hg : S g), tagEquiv g.1 = .inl (.inr (proj g hg).1) :=
      fun g hg => Classical.choose_spec hg
    have hsim := BoolNC1Circuit.evalGate_eq_of_embed (G.circuit n hn) (mkCirc n hn) x S proj emb
      (fun h => ⟨h.1, by simp [emb]⟩)
      (fun h => Prod.ext (by
        have h1 := hpt (emb h) ⟨h.1, by simp [emb]⟩
        simp only [emb, Equiv.apply_symm_apply] at h1
        injection h1 with h1'; injection h1' with h1''; exact h1''.symm)
        (funext fun i => padTuple_apply_lt hn h.2 i.isLt))
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg => by simp only [mkCirc, hpt g hg]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
      (fun g hg _ => by simp only [mkCirc, hpt g hg, emb]; rfl)
    intro s u
    have hS : S (tagEquiv.symm (.inl (.inr s)), u) := ⟨s, by simp⟩
    have h1 := hsim _ hS
    have hpr : proj _ hS = (s, u ∘ toG) := Prod.ext (by
      have h2 := hpt _ hS; simp only [Equiv.apply_symm_apply] at h2
      injection h2 with h2'; injection h2' with h2''; exact h2''.symm) rfl
    rwa [hpr] at h1
  have hpF : padTuple (d := D) hn v ∘ toF = padTuple (d := F.dim) hn v :=
    padTuple_proj_eq hn (Nat.le_max_left _ _) v
  have hpG : padTuple (d := D) hn v ∘ toG = padTuple (d := G.dim) hn v :=
    padTuple_proj_eq hn (Nat.le_max_right _ _) v
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  cases isAnd with
  | true =>
      rw [(mkCirc n hn).evalGate_and x (by simp [mkCirc, topKind])]
      simp only [mkCirc, Equiv.apply_symm_apply, ↓reduceIte, h10, Bool.and_eq_true]
      rw [hF, hG, hpF, hpG, F.computes, G.computes]
  | false =>
      rw [(mkCirc n hn).evalGate_or x (by simp [mkCirc, topKind])]
      simp only [mkCirc, Equiv.apply_symm_apply, ↓reduceIte, h10, Bool.or_eq_true,
        Bool.false_eq_true]
      rw [hF, hG, hpF, hpG, F.computes, G.computes]

/-- Conjunction of two `UniformBoolNC1MultiFamily`s. -/
noncomputable def conj {m : ℕ}
    {P Q : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily m P) (G : UniformBoolNC1MultiFamily m Q) :
    UniformBoolNC1MultiFamily m (fun n hn x v => P n hn x v ∧ Q n hn x v) :=
  F.binOp true G

/-- Disjunction of two `UniformBoolNC1MultiFamily`s. -/
noncomputable def disj {m : ℕ}
    {P Q : ∀ n, 0 < n → (Fin n → Bool) → (Fin m → Fin n) → Prop}
    (F : UniformBoolNC1MultiFamily m P) (G : UniformBoolNC1MultiFamily m Q) :
    UniformBoolNC1MultiFamily m (fun n hn x v => P n hn x v ∨ Q n hn x v) :=
  F.binOp false G

end UniformBoolNC1MultiFamily

end Papers.arxiv_1704_08705
