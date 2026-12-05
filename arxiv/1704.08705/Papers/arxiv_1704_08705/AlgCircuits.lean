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
public import Papers.arxiv_1704_08705.UniformTC0

/-!
# Circuits with Boolean Inputs over `(ℬ, 𝒜)` and DLOGTIME-Uniform `𝒜-NC¹`

Defines fixed-fan-in layered circuits with Boolean inputs over the Boolean-multiplexer extension
`(ℬ, 𝒜)` of any many-sorted algebra `𝒜` (`AlgInputCircuit`) and DLOGTIME-uniform (= FO-uniform)
logarithmic-depth polynomial-size `𝒜-NC¹` circuit families (`UniformAlgNC1Family`, Section 6.1).
-/

public section

namespace Papers.arxiv_1704_08705

/-- A circuit with `n` Boolean input gates over the Boolean-multiplexer extension `(ℬ, 𝒜)` of an
`S`-sorted signature `σ`, explicitly layered to guarantee acyclicity and depth `≤ depth`. -/
structure AlgInputCircuit {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S)
    (Gate : Type) [Fintype Gate] [DecidableEq Gate] (n : ℕ) where
  /-- Maximum circuit depth. -/
  depth : ℕ
  /-- Topological layer of each gate. -/
  level : Gate → Fin (depth + 1)
  /-- Sort of each gate (`none` = Boolean, `some s` = sort `s`). -/
  gateSort : Gate → Option S
  /-- Gate label: Boolean input gate `inl i` or `(ℬ, 𝒜)` operation gate `inr op`. -/
  gateLabel : Gate → Fin n ⊕ BoolExtOp σ
  /-- Fixed-fan-in child pointers (fan-in bounded by constant `max 3 σ.maxRank`). -/
  child : Gate → Fin (max 3 σ.maxRank) → Gate
  /-- Gate sort matches its label. -/
  sort_ok : ∀ g, match gateLabel g with
    | .inl _ => gateSort g = none
    | .inr op => gateSort g = (boolExtSignature σ).outSort op
  /-- Every active child has strictly smaller layer and matching argument sort. -/
  child_ok : ∀ g op, gateLabel g = .inr op →
    ∀ i : Fin ((boolExtSignature σ).arity op),
      let j : Fin (max 3 σ.maxRank) := ⟨i.val, by
        have := i.isLt
        cases op with
        | algOp f =>
            exact lt_of_lt_of_le this ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))
        | bConst _ => exact i.elim0
        | bNot => exact lt_of_lt_of_le this (by simp [boolExtSignature])
        | bAnd => exact lt_of_lt_of_le this (by simp [boolExtSignature])
        | bOr => exact lt_of_lt_of_le this (by simp [boolExtSignature])
        | mux _ => exact lt_of_lt_of_le this (Nat.le_max_left _ _)⟩
      level (child g j) < level g ∧
        gateSort (child g j) = (boolExtSignature σ).argSort op i

namespace AlgInputCircuit

variable {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
  {Gate : Type} [Fintype Gate] [DecidableEq Gate] {n : ℕ}

theorem arity_le_max3 (op : BoolExtOp σ) :
    (boolExtSignature σ).arity op ≤ max 3 σ.maxRank := by
  cases op with
  | algOp f => exact (σ.arity_le_maxRank f).trans (Nat.le_max_right _ _)
  | bConst _ => exact Nat.zero_le _
  | bNot => exact (by decide : 1 ≤ 3).trans (Nat.le_max_left _ _)
  | bAnd => exact (by decide : 2 ≤ 3).trans (Nat.le_max_left _ _)
  | bOr => exact (by decide : 2 ≤ 3).trans (Nat.le_max_left _ _)
  | mux _ => exact Nat.le_max_left _ _

/-- Layer-bounded bottom-up evaluation of an `AlgInputCircuit` over `(ℬ, 𝒜)`. -/
noncomputable def evalAt (C : AlgInputCircuit σ Gate n) (𝒜 : SortedAlgebra σ) (x : Fin n → Bool) :
    ℕ → (g : Gate) → (boolExtAlgebra 𝒜).Carrier (C.gateSort g)
  | 0, g =>
      match hl : C.gateLabel g with
      | .inl i =>
          have hs : C.gateSort g = none := by have := C.sort_ok g; rwa [hl] at this
          SortedCircuit.castSort (boolExtAlgebra 𝒜) hs.symm (x i)
      | .inr op =>
          have hs : C.gateSort g = (boolExtSignature σ).outSort op := by
            have := C.sort_ok g; rwa [hl] at this
          SortedCircuit.castSort (boolExtAlgebra 𝒜) hs.symm <|
            (boolExtAlgebra 𝒜).evalOp op fun _ =>
              ((boolExtAlgebra 𝒜).nonemptyCarrier _).some
  | l + 1, g =>
      match hl : C.gateLabel g with
      | .inl i =>
          have hs : C.gateSort g = none := by have := C.sort_ok g; rwa [hl] at this
          SortedCircuit.castSort (boolExtAlgebra 𝒜) hs.symm (x i)
      | .inr op =>
          have hs : C.gateSort g = (boolExtSignature σ).outSort op := by
            have := C.sort_ok g; rwa [hl] at this
          SortedCircuit.castSort (boolExtAlgebra 𝒜) hs.symm <|
            (boolExtAlgebra 𝒜).evalOp op fun i =>
              let j : Fin (max 3 σ.maxRank) := ⟨i.val, lt_of_lt_of_le i.isLt (arity_le_max3 op)⟩
              SortedCircuit.castSort (boolExtAlgebra 𝒜) (C.child_ok g op hl i).2
                (C.evalAt 𝒜 x l (C.child g j))

theorem evalAt_eq_of_le (C : AlgInputCircuit σ Gate n) (𝒜 : SortedAlgebra σ) (x : Fin n → Bool) :
    ∀ (l₁ l₂ : ℕ) (g : Gate), (C.level g).val ≤ l₁ → (C.level g).val ≤ l₂ →
      C.evalAt 𝒜 x l₁ g = C.evalAt 𝒜 x l₂ g
  | 0, 0, _, _, _ => rfl
  | 0, l₂ + 1, g, h₁, _ => by
      simp only [evalAt]
      split
      · rfl
      · rename_i op hl
        congr 1
        congr 1
        funext i
        have hlt := (C.child_ok g op hl i).1
        omega
  | l₁ + 1, 0, g, _, h₂ => by
      simp only [evalAt]
      split
      · rfl
      · rename_i op hl
        congr 1
        congr 1
        funext i
        have hlt := (C.child_ok g op hl i).1
        omega
  | l₁ + 1, l₂ + 1, g, h₁, h₂ => by
      simp only [evalAt]
      split
      · rfl
      · rename_i op hl
        congr 1
        congr 1
        funext i
        have hlt : (C.level (C.child g ⟨i.val, lt_of_lt_of_le i.isLt (arity_le_max3 op)⟩)).val <
            (C.level g).val := (C.child_ok g op hl i).1
        rw [C.evalAt_eq_of_le 𝒜 x l₁ l₂ _ (by omega) (by omega)]

/-- Value of gate `g` in `C` over `(ℬ, 𝒜)` on Boolean input `x : Fin n → Bool`. -/
noncomputable def evalGate (C : AlgInputCircuit σ Gate n) (𝒜 : SortedAlgebra σ) (x : Fin n → Bool)
    (g : Gate) : (boolExtAlgebra 𝒜).Carrier (C.gateSort g) :=
  C.evalAt 𝒜 x (C.level g).val g

theorem evalGate_eq_evalAt (C : AlgInputCircuit σ Gate n) (𝒜 : SortedAlgebra σ)
    (x : Fin n → Bool) (g : Gate) {l : ℕ} (hl : (C.level g).val ≤ l) :
    C.evalGate 𝒜 x g = C.evalAt 𝒜 x l g :=
  C.evalAt_eq_of_le 𝒜 x (C.level g).val l g le_rfl hl

theorem evalGate_input (C : AlgInputCircuit σ Gate n) (𝒜 : SortedAlgebra σ)
    (x : Fin n → Bool) {g : Gate} {i : Fin n} (hl : C.gateLabel g = .inl i)
    (hs : C.gateSort g = none) :
    C.evalGate 𝒜 x g = SortedCircuit.castSort (boolExtAlgebra 𝒜) hs.symm (x i) := by
  rw [C.evalGate_eq_evalAt 𝒜 x g (Nat.le_succ _)]
  simp only [evalAt]
  split
  · rename_i i' h'
    have hii : i' = i := Sum.inl.inj (h'.symm.trans hl)
    subst hii; rfl
  · rename_i op h'
    cases h'.symm.trans hl

theorem evalGate_op (C : AlgInputCircuit σ Gate n) (𝒜 : SortedAlgebra σ)
    (x : Fin n → Bool) {g : Gate} {op : BoolExtOp σ} (hl : C.gateLabel g = .inr op)
    (hs : C.gateSort g = (boolExtSignature σ).outSort op) :
    C.evalGate 𝒜 x g =
      SortedCircuit.castSort (boolExtAlgebra 𝒜) hs.symm
        ((boolExtAlgebra 𝒜).evalOp op fun i =>
          SortedCircuit.castSort (boolExtAlgebra 𝒜) (C.child_ok g op hl i).2
            (C.evalGate 𝒜 x (C.child g ⟨i.val, lt_of_lt_of_le i.isLt (arity_le_max3 op)⟩))) := by
  rw [C.evalGate_eq_evalAt 𝒜 x g (Nat.le_succ _)]
  simp only [evalAt]
  split
  · rename_i i' h'
    cases h'.symm.trans hl
  · rename_i op' h'
    have hop : op' = op := Sum.inr.inj (h'.symm.trans hl)
    subst hop
    congr 2
    funext i
    congr 1
    have hlt := (C.child_ok g op' h' i).1
    exact (C.evalGate_eq_evalAt 𝒜 x _ (Nat.le_of_lt hlt)).symm

end AlgInputCircuit

/-- A DLOGTIME-uniform (= FO-uniform) `𝒜-NC¹` circuit family over `(ℬ, 𝒜)` (Section 6.1):
constant fan-in (`≤ max 3 σ.maxRank`), polynomial size `tags * n ^ dim`, logarithmic depth
`O(log n)`, and pure ordered-FO (`IsFO`) direct-connection formulas on `(Fin n, ≤, BIT)`. -/
structure UniformAlgNC1Family {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (s₀ : Option S) where
  /-- Constant number of gate tags. -/
  tags : ℕ
  /-- Polynomial exponent for gate tuples. -/
  dim : ℕ
  /-- Multiplicative slope in the logarithmic depth bound. -/
  depthSlope : ℕ
  /-- Additive constant in the logarithmic depth bound. -/
  depthConst : ℕ
  /-- The `n`-th circuit on gate set `Fin tags × (Fin dim → Fin n)`. -/
  circuit : ∀ n, 0 < n → AlgInputCircuit σ (Fin tags × (Fin dim → Fin n)) n
  /-- Logarithmic depth bound. -/
  depth_le : ∀ n hn, (circuit n hn).depth ≤ depthSlope * Nat.log 2 n + depthConst
  /-- Output gate at length `n`. -/
  outGate : ∀ n, 0 < n → Fin tags × (Fin dim → Fin n)
  /-- Output gate has sort `s₀`. -/
  out_sort : ∀ n hn, (circuit n hn).gateSort (outGate n hn) = s₀
  /-- FO-uniform sort predicates. -/
  sortFormula : Fin tags → Option S → FOMFormula emptyLanguage (Fin dim)
  sort_isFO : ∀ t s, FOMFormula.IsFO (sortFormula t s)
  sort_spec : ∀ n hn t s u, (circuit n hn).gateSort (t, u) = s ↔ (sortFormula t s).Realize u
  /-- FO-uniform input-gate predicates. -/
  inputFormula : Fin tags → FOMFormula emptyLanguage (Fin dim ⊕ Fin 1)
  input_isFO : ∀ t, FOMFormula.IsFO (inputFormula t)
  input_spec : ∀ n hn t u (i : Fin n),
    (circuit n hn).gateLabel (t, u) = .inl i ↔ (inputFormula t).Realize (Sum.elim u fun _ => i)
  /-- FO-uniform operation-gate predicates. -/
  opFormula : Fin tags → BoolExtOp σ → FOMFormula emptyLanguage (Fin dim)
  op_isFO : ∀ t op, FOMFormula.IsFO (opFormula t op)
  op_spec : ∀ n hn t op u,
    (circuit n hn).gateLabel (t, u) = .inr op ↔ (opFormula t op).Realize u
  /-- FO-uniform direct-connection (child pointer) predicates. -/
  childFormula : Fin tags → Fin tags → Fin (max 3 σ.maxRank) →
    FOMFormula emptyLanguage (Fin dim ⊕ Fin dim)
  child_isFO : ∀ t₁ t₂ p, FOMFormula.IsFO (childFormula t₁ t₂ p)
  child_spec : ∀ n hn t₁ t₂ p u₁ u₂,
    (circuit n hn).child (t₁, u₁) p = (t₂, u₂) ↔ (childFormula t₁ t₂ p).Realize (Sum.elim u₁ u₂)
  /-- FO-uniform output-gate predicate. -/
  outFormula : Fin tags → FOMFormula emptyLanguage (Fin dim)
  out_isFO : ∀ t, FOMFormula.IsFO (outFormula t)
  out_spec : ∀ n hn t u, outGate n hn = (t, u) ↔ (outFormula t).Realize u

/-- Evaluate a `UniformAlgNC1Family` on a Boolean input `x : Fin n → Bool` over algebra `𝒜`. -/
@[expose] noncomputable def UniformAlgNC1Family.eval {S : Type*} [Fintype S] [DecidableEq S]
    {σ : SortedSignature S} {s₀ : Option S} (F : UniformAlgNC1Family σ s₀) (𝒜 : SortedAlgebra σ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) : (boolExtAlgebra 𝒜).Carrier s₀ :=
  SortedCircuit.castSort (boolExtAlgebra 𝒜) (F.out_sort n hn)
    ((F.circuit n hn).evalGate 𝒜 x (F.outGate n hn))

theorem UniformAlgNC1Family.eval_eq {S : Type*} [Fintype S] [DecidableEq S]
    {σ : SortedSignature S} {s₀ : Option S} (F : UniformAlgNC1Family σ s₀) (𝒜 : SortedAlgebra σ)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    F.eval 𝒜 hn x = SortedCircuit.castSort (boolExtAlgebra 𝒜) (F.out_sort n hn)
      ((F.circuit n hn).evalGate 𝒜 x (F.outGate n hn)) := by rfl

end Papers.arxiv_1704_08705
