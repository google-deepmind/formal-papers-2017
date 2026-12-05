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

/-!
# Semiring Algebra and 16-Form Linear Term Functions

Defines the ranked alphabet `semiringSig C` of expressions over a finite constant set `C` with
binary addition `+` and binary multiplication `·`, its algebra `semiringAlgebra val` over any
semiring `(R, +, ·)` without assuming `0`, `1`, or commutativity of `+` or `·`
(`[AddSemigroup R] [Semigroup R] [Distrib R]`), and the exact 16-form linear term function
representation `x ↦ c₁? + (a? · x · b?) + c₂?` closed under all operations of `ℱ(R)` (Theorem 6.3).
-/

public section

namespace Papers.arxiv_1704_08705

section SemiringLinFunc

/-- Ranked alphabet of semiring expressions with finite constant set `C` and binary operations
addition `+` (`.inr 0`) and multiplication `·` (`.inr 1`). -/
@[expose] def semiringSig (C : Type*) [Fintype C] [DecidableEq C] : RankedAlphabet where
  Sym := C ⊕ Fin 2
  rank
    | .inl _ => 0
    | .inr ⟨0, _⟩ => 2
    | .inr ⟨1, _⟩ => 2

namespace SemiringSym

variable {C : Type*} [Fintype C] [DecidableEq C]

/-- Constant symbol `c ∈ C` (rank 0). -/
abbrev const (c : C) : (semiringSig C).Sym := .inl c

/-- Binary addition `+` (rank 2). -/
abbrev add : (semiringSig C).Sym := .inr ⟨0, by decide⟩

/-- Binary multiplication `·` (rank 2). -/
abbrev mul : (semiringSig C).Sym := .inr ⟨1, by decide⟩

end SemiringSym

theorem semiringSig_rank_const {C : Type*} [Fintype C] [DecidableEq C] (c : C) :
    (semiringSig C).rank (SemiringSym.const c) = 0 := by rfl

theorem semiringSig_rank_add (C : Type*) [Fintype C] [DecidableEq C] :
    (semiringSig C).rank SemiringSym.add = 2 := by rfl

theorem semiringSig_rank_mul (C : Type*) [Fintype C] [DecidableEq C] :
    (semiringSig C).rank SemiringSym.mul = 2 := by rfl

theorem semiringSig_sym_cases {C : Type*} [Fintype C] [DecidableEq C] (f : (semiringSig C).Sym) :
    (∃ c, f = SemiringSym.const c) ∨ f = SemiringSym.add ∨ f = SemiringSym.mul := by
  rcases f with c | ⟨k, hk⟩
  · exact Or.inl ⟨c, rfl⟩
  · match k, hk with
    | 0, _ => exact Or.inr (Or.inl rfl)
    | 1, _ => exact Or.inr (Or.inr rfl)

/-- Semiring algebra on `(R, +, ·)` interpreting constants via `val : C → R`. -/
@[expose] def semiringAlgebra {R C : Type*} [AddSemigroup R] [Semigroup R]
    [Fintype C] [DecidableEq C] [Nonempty C] (val : C → R) : Algebra (semiringSig C) where
  Carrier := R
  nonemptyCarrier := ⟨val (Classical.arbitrary C)⟩
  evalSym
    | .inl c, _ => val c
    | .inr ⟨0, _⟩, args => args ⟨0, Nat.zero_lt_two⟩ + args ⟨1, Nat.one_lt_two⟩
    | .inr ⟨1, _⟩, args => args ⟨0, Nat.zero_lt_two⟩ * args ⟨1, Nat.one_lt_two⟩

theorem semiringAlgebra_evalSym_const {R C : Type*} [AddSemigroup R] [Semigroup R]
    [Fintype C] [DecidableEq C] [Nonempty C] (val : C → R) (c : C)
    (args : Fin ((semiringSig C).rank (SemiringSym.const c)) → R) :
    (semiringAlgebra val).evalSym (SemiringSym.const c) args = val c := by rfl

theorem semiringAlgebra_evalSym_add {R C : Type*} [AddSemigroup R] [Semigroup R]
    [Fintype C] [DecidableEq C] [Nonempty C] (val : C → R)
    (args : Fin ((semiringSig C).rank SemiringSym.add) → R) :
    (semiringAlgebra val).evalSym SemiringSym.add args =
      args ⟨0, Nat.zero_lt_two⟩ + args ⟨1, Nat.one_lt_two⟩ := by rfl

theorem semiringAlgebra_evalSym_mul {R C : Type*} [AddSemigroup R] [Semigroup R]
    [Fintype C] [DecidableEq C] [Nonempty C] (val : C → R)
    (args : Fin ((semiringSig C).rank SemiringSym.mul) → R) :
    (semiringAlgebra val).evalSym SemiringSym.mul args =
      args ⟨0, Nat.zero_lt_two⟩ * args ⟨1, Nat.one_lt_two⟩ := by rfl

theorem semiringSym_add_ne_mul {C : Type*} [Fintype C] [DecidableEq C] :
    (SemiringSym.add : (semiringSig C).Sym) ≠ SemiringSym.mul := by
  intro h; cases h

theorem semiringSym_const_ne_add {C : Type*} [Fintype C] [DecidableEq C] (c : C) :
    SemiringSym.const c ≠ SemiringSym.add := by
  intro h; cases h

theorem semiringSym_const_ne_mul {C : Type*} [Fintype C] [DecidableEq C] (c : C) :
    SemiringSym.const c ≠ SemiringSym.mul := by
  intro h; cases h

/-- Left-multiplication by an optional semiring element. -/
@[expose] def optMulL {R : Type*} [Mul R] (a : Option R) (x : R) : R :=
  match a with
  | none => x
  | some a' => a' * x

/-- Right-multiplication by an optional semiring element. -/
@[expose] def optMulR {R : Type*} [Mul R] (x : R) (b : Option R) : R :=
  match b with
  | none => x
  | some b' => x * b'

/-- Left-addition of an optional semiring element. -/
@[expose] def optAddL {R : Type*} [Add R] (c : Option R) (x : R) : R :=
  match c with
  | none => x
  | some c' => c' + x

/-- Right-addition of an optional semiring element. -/
@[expose] def optAddR {R : Type*} [Add R] (x : R) (c : Option R) : R :=
  match c with
  | none => x
  | some c' => x + c'

/-- Product of two optional semiring elements (monoid product on `Option R` with `none` as unit). -/
@[expose] def optMul {R : Type*} [Mul R] (u v : Option R) : Option R :=
  match u, v with
  | none, x => x
  | x, none => x
  | some u', some v' => some (u' * v')

/-- Sum of two optional semiring elements (monoid sum on `Option R` with `none` as unit). -/
@[expose] def optAdd {R : Type*} [Add R] (u v : Option R) : Option R :=
  match u, v with
  | none, x => x
  | x, none => x
  | some u', some v' => some (u' + v')

/-- Scale an optional element on the left by an optional multiplier. -/
@[expose] def optScaleL {R : Type*} [Mul R] (a v : Option R) : Option R :=
  v.map (optMulL a)

/-- Scale an optional element on the right by an optional multiplier. -/
@[expose] def optScaleR {R : Type*} [Mul R] (v b : Option R) : Option R :=
  v.map (fun y => optMulR y b)

/-- Evaluate a 16-form linear term function `x ↦ c₁? + (a? · x · b?) + c₂?` in a semiring
`(R, +, ·)` without `0`, `1`, or commutativity of `+` or `·`. -/
@[expose] def evalSemiringLin {R : Type*} [AddSemigroup R] [Semigroup R]
    (a b c₁ c₂ : Option R) (x : R) : R :=
  optAddR (optAddL c₁ (optMulR (optMulL a x) b)) c₂

theorem optMul_isSome {R : Type*} [Mul R] (u v : Option R) :
    (optMul u v).isSome = (u.isSome || v.isSome) := by
  cases u <;> cases v <;> rfl

theorem optAdd_isSome {R : Type*} [Add R] (u v : Option R) :
    (optAdd u v).isSome = (u.isSome || v.isSome) := by
  cases u <;> cases v <;> rfl

theorem optScaleL_isSome {R : Type*} [Mul R] (a v : Option R) :
    (optScaleL a v).isSome = v.isSome := by
  cases v <;> rfl

theorem optScaleR_isSome {R : Type*} [Mul R] (v b : Option R) :
    (optScaleR v b).isSome = v.isSome := by
  cases v <;> rfl

theorem optMulL_none {R : Type*} [Mul R] (x : R) : optMulL none x = x := by rfl
theorem optMulL_some {R : Type*} [Mul R] (a x : R) : optMulL (some a) x = a * x := by rfl
theorem optMulR_none {R : Type*} [Mul R] (x : R) : optMulR x none = x := by rfl
theorem optMulR_some {R : Type*} [Mul R] (x b : R) : optMulR x (some b) = x * b := by rfl
theorem optAddL_none {R : Type*} [Add R] (x : R) : optAddL none x = x := by rfl
theorem optAddL_some {R : Type*} [Add R] (c x : R) : optAddL (some c) x = c + x := by rfl
theorem optAddR_none {R : Type*} [Add R] (x : R) : optAddR x none = x := by rfl
theorem optAddR_some {R : Type*} [Add R] (x c : R) : optAddR x (some c) = x + c := by rfl
theorem optMul_none_left {R : Type*} [Mul R] (v : Option R) : optMul none v = v := by rfl
theorem optMul_none_right {R : Type*} [Mul R] (u : Option R) : optMul u none = u := by
  cases u <;> rfl
theorem optMul_some {R : Type*} [Mul R] (u v : R) : optMul (some u) (some v) = some (u * v) := by
  rfl
theorem optAdd_none_left {R : Type*} [Add R] (v : Option R) : optAdd none v = v := by rfl
theorem optAdd_none_right {R : Type*} [Add R] (u : Option R) : optAdd u none = u := by
  cases u <;> rfl
theorem optAdd_some {R : Type*} [Add R] (u v : R) : optAdd (some u) (some v) = some (u + v) := by
  rfl
theorem optScaleL_none {R : Type*} [Mul R] (a : Option R) : optScaleL a none = none := by rfl
theorem optScaleL_some {R : Type*} [Mul R] (a : Option R) (v : R) :
    optScaleL a (some v) = some (optMulL a v) := by rfl
theorem optScaleR_none {R : Type*} [Mul R] (b : Option R) : optScaleR none b = none := by rfl
theorem optScaleR_some {R : Type*} [Mul R] (v : R) (b : Option R) :
    optScaleR (some v) b = some (optMulR v b) := by rfl

private theorem optMulL_optMulL {R : Type*} [Semigroup R] (a₂ a₁ : Option R) (x : R) :
    optMulL a₂ (optMulL a₁ x) = optMulL (optMul a₂ a₁) x := by
  cases a₂ <;> cases a₁ <;> simp [optMulL, optMul, mul_assoc]

private theorem optMulR_optMulR {R : Type*} [Semigroup R] (x : R) (b₁ b₂ : Option R) :
    optMulR (optMulR x b₁) b₂ = optMulR x (optMul b₁ b₂) := by
  cases b₁ <;> cases b₂ <;> simp [optMulR, optMul, mul_assoc]

private theorem optMulL_optMulR_comm {R : Type*} [Semigroup R] (a : Option R) (x : R)
    (b : Option R) :
    optMulL a (optMulR x b) = optMulR (optMulL a x) b := by
  cases a <;> cases b <;> simp [optMulL, optMulR, mul_assoc]

private theorem optMulL_optAddL {R : Type*} [Mul R] [Add R] [LeftDistribClass R]
    (a c : Option R) (x : R) :
    optMulL a (optAddL c x) = optAddL (optScaleL a c) (optMulL a x) := by
  cases a <;> cases c <;> simp [optMulL, optAddL, optScaleL, left_distrib]

private theorem optMulL_optAddR {R : Type*} [Mul R] [Add R] [LeftDistribClass R]
    (a : Option R) (x : R) (c : Option R) :
    optMulL a (optAddR x c) = optAddR (optMulL a x) (optScaleL a c) := by
  cases a <;> cases c <;> simp [optMulL, optAddR, optScaleL, left_distrib]

private theorem optMulR_optAddL {R : Type*} [Mul R] [Add R] [RightDistribClass R]
    (c : Option R) (x : R) (b : Option R) :
    optMulR (optAddL c x) b = optAddL (optScaleR c b) (optMulR x b) := by
  cases b <;> cases c <;> simp [optMulR, optAddL, optScaleR, right_distrib]

private theorem optMulR_optAddR {R : Type*} [Mul R] [Add R] [RightDistribClass R]
    (x : R) (c b : Option R) :
    optMulR (optAddR x c) b = optAddR (optMulR x b) (optScaleR c b) := by
  cases b <;> cases c <;> simp [optMulR, optAddR, optScaleR, right_distrib]

private theorem optAddL_optAddL {R : Type*} [AddSemigroup R] (u v : Option R) (x : R) :
    optAddL u (optAddL v x) = optAddL (optAdd u v) x := by
  cases u <;> cases v <;> simp [optAddL, optAdd, add_assoc]

private theorem optAddR_optAddR {R : Type*} [AddSemigroup R] (x : R) (u v : Option R) :
    optAddR (optAddR x u) v = optAddR x (optAdd u v) := by
  cases u <;> cases v <;> simp [optAddR, optAdd, add_assoc]

private theorem optAddL_optAddR_comm {R : Type*} [AddSemigroup R] (u : Option R) (x : R)
    (v : Option R) :
    optAddL u (optAddR x v) = optAddR (optAddL u x) v := by
  cases u <;> cases v <;> simp [optAddL, optAddR, add_assoc]

/-! ### Generator and composition closure lemmas for `evalSemiringLin` -/

theorem evalSemiringLin_add_left {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLin none none none (some y) x = x + y := rfl

theorem evalSemiringLin_add_right {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLin none none (some y) none x = y + x := rfl

theorem evalSemiringLin_mul_left {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLin none (some y) none none x = x * y := rfl

theorem evalSemiringLin_mul_right {R : Type*} [AddSemigroup R] [Semigroup R] (y x : R) :
    evalSemiringLin (some y) none none none x = y * x := rfl

/-- Composition `p ∘ q` of two 16-form linear term functions over any semiring `(R, +, ·)`
without `0`, `1`, or commutativity of `+` or `·`. -/
theorem evalSemiringLin_comp {R : Type*} [AddSemigroup R] [Semigroup R]
    [LeftDistribClass R] [RightDistribClass R]
    (a₂ b₂ c₁₂ c₂₂ a₁ b₁ c₁₁ c₂₁ : Option R) (x : R) :
    evalSemiringLin a₂ b₂ c₁₂ c₂₂ (evalSemiringLin a₁ b₁ c₁₁ c₂₁ x) =
      evalSemiringLin
        (optMul a₂ a₁)
        (optMul b₁ b₂)
        (optAdd c₁₂ (optScaleR (optScaleL a₂ c₁₁) b₂))
        (optAdd (optScaleR (optScaleL a₂ c₂₁) b₂) c₂₂) x := by
  unfold evalSemiringLin
  rw [optMulL_optAddR, optMulL_optAddL, optMulL_optMulR_comm, optMulL_optMulL]
  rw [optMulR_optAddR, optMulR_optAddL, optMulR_optMulR]
  rw [optAddL_optAddR_comm, optAddL_optAddL, optAddR_optAddR]

end SemiringLinFunc

end Papers.arxiv_1704_08705
