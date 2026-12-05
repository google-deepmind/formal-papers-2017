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

public import Mathlib.Computability.Language
public import Papers.arxiv_1704_08705.Algebras

/-!
# Regular Expression Algebra and Kleene Linear Term Functions

Defines the ranked alphabet `regExpSig α` of regular expressions over a finite alphabet `α`
(letters `a ∈ α`, constants `∅` and `ε`, unary Kleene star `*`, binary union `+`, and binary
concatenation `·`), its standard algebra `regExpAlgebra α` over Mathlib's `Language α`, and the
Kleene algebra identity `(†)` showing that every linear term function over `Language α` has one of
the two normal forms `a * x * b + c` (type `V₁`) or `α * (a * x * b + c)∗ * γ + δ` (type `V₂`),
closed under all operations of `ℱ(Reg(α))` (Theorem 6.2).
-/

public section

namespace Papers.arxiv_1704_08705

open scoped Computability

section RegExpKleene

/-- Ranked alphabet of regular expressions over a finite alphabet `α`:
- `.inl a`: letter `a ∈ α` (rank 0)
- `.inr 0`: empty language `∅` (rank 0)
- `.inr 1`: empty word `ε` (rank 0)
- `.inr 2`: Kleene star `∗` (rank 1)
- `.inr 3`: union `+` (rank 2)
- `.inr 4`: concatenation `·` (rank 2). -/
@[expose] def regExpSig (α : Type*) [Fintype α] [DecidableEq α] : RankedAlphabet where
  Sym := α ⊕ Fin 5
  rank
    | .inl _ => 0
    | .inr ⟨0, _⟩ => 0
    | .inr ⟨1, _⟩ => 0
    | .inr ⟨2, _⟩ => 1
    | .inr ⟨3, _⟩ => 2
    | .inr ⟨4, _⟩ => 2

namespace RegExpSym

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Letter symbol `a ∈ α` (rank 0). -/
abbrev letter (a : α) : (regExpSig α).Sym := .inl a

/-- Empty-language constant `∅` (rank 0). -/
abbrev empty : (regExpSig α).Sym := .inr ⟨0, by decide⟩

/-- Empty-word constant `ε` (rank 0). -/
abbrev eps : (regExpSig α).Sym := .inr ⟨1, by decide⟩

/-- Unary Kleene star `∗` (rank 1). -/
abbrev star : (regExpSig α).Sym := .inr ⟨2, by decide⟩

/-- Binary union `+` (rank 2). -/
abbrev union : (regExpSig α).Sym := .inr ⟨3, by decide⟩

/-- Binary concatenation `·` (rank 2). -/
abbrev concat : (regExpSig α).Sym := .inr ⟨4, by decide⟩

end RegExpSym

theorem regExpSig_rank_letter {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    (regExpSig α).rank (RegExpSym.letter a) = 0 := by rfl
theorem regExpSig_rank_empty (α : Type*) [Fintype α] [DecidableEq α] :
    (regExpSig α).rank RegExpSym.empty = 0 := by rfl
theorem regExpSig_rank_eps (α : Type*) [Fintype α] [DecidableEq α] :
    (regExpSig α).rank RegExpSym.eps = 0 := by rfl
theorem regExpSig_rank_star (α : Type*) [Fintype α] [DecidableEq α] :
    (regExpSig α).rank RegExpSym.star = 1 := by rfl
theorem regExpSig_rank_union (α : Type*) [Fintype α] [DecidableEq α] :
    (regExpSig α).rank RegExpSym.union = 2 := by rfl
theorem regExpSig_rank_concat (α : Type*) [Fintype α] [DecidableEq α] :
    (regExpSig α).rank RegExpSym.concat = 2 := by rfl

theorem regExpSig_sym_cases {α : Type*} [Fintype α] [DecidableEq α] (f : (regExpSig α).Sym) :
    (∃ a, f = RegExpSym.letter a) ∨ f = RegExpSym.empty ∨ f = RegExpSym.eps ∨
    f = RegExpSym.star ∨ f = RegExpSym.union ∨ f = RegExpSym.concat := by
  rcases f with a | ⟨k, hk⟩
  · exact Or.inl ⟨a, rfl⟩
  · match k, hk with
    | 0, _ => exact Or.inr (Or.inl rfl)
    | 1, _ => exact Or.inr (Or.inr (Or.inl rfl))
    | 2, _ => exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    | 3, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    | 4, _ => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

/-- The regular-language algebra `Reg(α)` on Mathlib's `Language α` over `regExpSig α`. -/
@[expose] def regExpAlgebra (α : Type*) [Fintype α] [DecidableEq α] : Algebra (regExpSig α) where
  Carrier := Language α
  nonemptyCarrier := ⟨0⟩
  evalSym
    | .inl a, _ => { [a] }
    | .inr ⟨0, _⟩, _ => 0
    | .inr ⟨1, _⟩, _ => 1
    | .inr ⟨2, _⟩, args => (args ⟨0, Nat.zero_lt_one⟩)∗
    | .inr ⟨3, _⟩, args => args ⟨0, Nat.zero_lt_two⟩ + args ⟨1, Nat.one_lt_two⟩
    | .inr ⟨4, _⟩, args => args ⟨0, Nat.zero_lt_two⟩ * args ⟨1, Nat.one_lt_two⟩

theorem regExpAlgebra_evalSym_letter {α : Type*} [Fintype α] [DecidableEq α] (a : α)
    (args : Fin ((regExpSig α).rank (RegExpSym.letter a)) → Language α) :
    (regExpAlgebra α).evalSym (RegExpSym.letter a) args = ({ [a] } : Language α) := by rfl
theorem regExpAlgebra_evalSym_empty {α : Type*} [Fintype α] [DecidableEq α]
    (args : Fin ((regExpSig α).rank RegExpSym.empty) → Language α) :
    (regExpAlgebra α).evalSym RegExpSym.empty args = (0 : Language α) := by rfl
theorem regExpAlgebra_evalSym_eps {α : Type*} [Fintype α] [DecidableEq α]
    (args : Fin ((regExpSig α).rank RegExpSym.eps) → Language α) :
    (regExpAlgebra α).evalSym RegExpSym.eps args = (1 : Language α) := by rfl
theorem regExpAlgebra_evalSym_star {α : Type*} [Fintype α] [DecidableEq α]
    (args : Fin ((regExpSig α).rank RegExpSym.star) → Language α) :
    (regExpAlgebra α).evalSym RegExpSym.star args = (args ⟨0, Nat.zero_lt_one⟩)∗ := by rfl
theorem regExpAlgebra_evalSym_union {α : Type*} [Fintype α] [DecidableEq α]
    (args : Fin ((regExpSig α).rank RegExpSym.union) → Language α) :
    (regExpAlgebra α).evalSym RegExpSym.union args =
      args ⟨0, Nat.zero_lt_two⟩ + args ⟨1, Nat.one_lt_two⟩ := by rfl
theorem regExpAlgebra_evalSym_concat {α : Type*} [Fintype α] [DecidableEq α]
    (args : Fin ((regExpSig α).rank RegExpSym.concat) → Language α) :
    (regExpAlgebra α).evalSym RegExpSym.concat args =
      args ⟨0, Nat.zero_lt_two⟩ * args ⟨1, Nat.one_lt_two⟩ := by rfl

/-- Kleene algebra identity `(†)` from Theorem 6.2:
`(α * β∗ * γ + δ)∗ = δ∗ * α * (β + γ * δ∗ * α)∗ * γ * δ∗ + δ∗`. -/
theorem kleene_dagger {K : Type*} [KleeneAlgebra K] (α β γ δ : K) :
    (α * β∗ * γ + δ)∗ = δ∗ * α * (β + γ * δ∗ * α)∗ * γ * δ∗ + δ∗ := by
  let L := (α * β∗ * γ + δ)∗
  let M := (β + γ * δ∗ * α)∗
  let R := δ∗ * α * M * γ * δ∗ + δ∗
  have hδ_le_L : δ∗ ≤ L := kstar_mono (by rw [add_eq_sup]; exact le_sup_right)
  have habg_le_L : α * β∗ * γ ≤ L := le_trans (by rw [add_eq_sup]; exact le_sup_left) le_kstar
  have hL_mul_L : L * L ≤ L := le_of_eq (kstar_mul_kstar _)
  have hβ_le_M : β∗ ≤ M := kstar_mono (by rw [add_eq_sup]; exact le_sup_left)
  have hgda_le_M : γ * δ∗ * α ≤ M := le_trans (by rw [add_eq_sup]; exact le_sup_right) le_kstar
  have hM_mul_M : M * M ≤ M := le_of_eq (kstar_mul_kstar _)
  have h1_le_δs : (1 : K) ≤ δ∗ := one_le_kstar
  have h1_le_βs : (1 : K) ≤ β∗ := one_le_kstar
  have hle_left : ∀ x y : K, x ≤ x + y := fun x y => by rw [add_eq_sup]; exact le_sup_left
  have hle_right : ∀ x y : K, y ≤ x + y := fun x y => by rw [add_eq_sup]; exact le_sup_right
  apply le_antisymm
  · refine kstar_le_of_mul_le_right (le_trans h1_le_δs (hle_right _ _)) ?_
    rw [add_mul]
    refine add_le ?_ ?_
    · rw [mul_add]
      refine add_le ?_ ?_
      · have h1 : α * β∗ * γ * (δ∗ * α * M * γ * δ∗) =
            (1 * α) * (β∗ * (γ * δ∗ * α) * M) * γ * δ∗ := by simp only [one_mul, mul_assoc]
        have h2 : (1 * α) * (β∗ * (γ * δ∗ * α) * M) * γ * δ∗ ≤
            (δ∗ * α) * (M * M * M) * γ * δ∗ := by gcongr
        have h3 : M * M * M ≤ M := (by gcongr : M * M * M ≤ M * M).trans hM_mul_M
        have h4 : (δ∗ * α) * (M * M * M) * γ * δ∗ ≤ δ∗ * α * M * γ * δ∗ := by gcongr
        exact le_trans (h1 ▸ h2.trans h4) (hle_left _ _)
      · have h1 : α * β∗ * γ * δ∗ = (1 * α) * β∗ * γ * δ∗ := by simp only [one_mul]
        have h2 : (1 * α) * β∗ * γ * δ∗ ≤ (δ∗ * α) * M * γ * δ∗ := by gcongr
        exact le_trans (h1 ▸ h2) (hle_left _ _)
    · rw [mul_add]
      refine add_le ?_ ?_
      · have h1 : δ * (δ∗ * α * M * γ * δ∗) = (δ * δ∗) * α * M * γ * δ∗ := by
          simp only [mul_assoc]
        have h2 : (δ * δ∗) * α * M * γ * δ∗ ≤ δ∗ * α * M * γ * δ∗ := by
          have := mul_kstar_le_kstar (a := δ); gcongr
        exact le_trans (h1 ▸ h2) (hle_left _ _)
      · exact le_trans mul_kstar_le_kstar (hle_right _ _)
  · refine add_le ?_ hδ_le_L
    have hcore : δ∗ * α * M ≤ L * α * β∗ := by
      refine mul_kstar_le ?_ ?_
      · have h1 : δ∗ * α = δ∗ * α * 1 := (mul_one _).symm
        exact h1 ▸ by gcongr
      · rw [mul_add]
        refine add_le ?_ ?_
        · have h1 : L * α * β∗ * β = L * α * (β∗ * β) := by simp only [mul_assoc]
          have h2 : β∗ * β ≤ β∗ := kstar_mul_le_kstar
          exact h1 ▸ by gcongr
        · have h1 : L * α * β∗ * (γ * δ∗ * α) = (L * (α * β∗ * γ) * δ∗) * α * 1 := by
            simp only [mul_one, mul_assoc]
          have h2 : L * (α * β∗ * γ) * δ∗ ≤ L := by
            have h2a : L * (α * β∗ * γ) * δ∗ ≤ L * L * L := by gcongr
            exact h2a.trans ((by gcongr : L * L * L ≤ L * L).trans hL_mul_L)
          exact h1 ▸ by gcongr
    have hstep : δ∗ * α * M * γ * δ∗ ≤ (L * (α * β∗ * γ)) * δ∗ := by
      have h1 : (L * α * β∗) * γ * δ∗ = (L * (α * β∗ * γ)) * δ∗ := by simp only [mul_assoc]
      exact h1 ▸ by gcongr
    have hfin : (L * (α * β∗ * γ)) * δ∗ ≤ L := by
      have h1 : (L * (α * β∗ * γ)) * δ∗ ≤ (L * L) * L := by gcongr
      exact h1.trans ((by gcongr : L * L * L ≤ L * L).trans hL_mul_L)
    exact hstep.trans hfin

/-- Evaluation of a `V₁` linear term function `x ↦ a * x * b + c` on `Language α`. -/
@[expose] def evalRegV1 {α : Type*} (a b c : Language α) : Language α → Language α :=
  fun x => a * x * b + c

/-- Evaluation of a `V₂` linear term function `x ↦ p * (a * x * b + c)∗ * q + d` on
`Language α`. -/
@[expose] def evalRegV2 {α : Type*} (a b c p q d : Language α) : Language α → Language α :=
  fun x => p * (a * x * b + c)∗ * q + d

/-! ### Closure identities for `evalRegV1` and `evalRegV2` under `ℱ(Reg(α))` -/

theorem evalRegV2_star_ctx {α : Type*} (x : Language α) :
    evalRegV2 (1 : Language α) 1 0 1 1 0 x = x∗ := by
  simp [evalRegV2]

theorem evalRegV1_union_left {α : Type*} (y x : Language α) :
    evalRegV1 (1 : Language α) 1 y x = x + y := by
  simp [evalRegV1]

theorem evalRegV1_union_right {α : Type*} (y x : Language α) :
    evalRegV1 (1 : Language α) 1 y x = y + x := by
  simp [evalRegV1, sup_comm]

theorem evalRegV1_concat_left {α : Type*} (y x : Language α) :
    evalRegV1 (1 : Language α) y 0 x = x * y := by
  simp [evalRegV1]

theorem evalRegV1_concat_right {α : Type*} (y x : Language α) :
    evalRegV1 y (1 : Language α) 0 x = y * x := by
  simp [evalRegV1]

/-- Composition `p ∘ q` with `p ∈ V₁` and `q ∈ V₁` stays in `V₁`. -/
theorem evalRegV1_comp_v1 {α : Type*} (a₂ b₂ c₂ a₁ b₁ c₁ x : Language α) :
    evalRegV1 a₂ b₂ c₂ (evalRegV1 a₁ b₁ c₁ x) =
      evalRegV1 (a₂ * a₁) (b₁ * b₂) ((a₂ * c₁) * b₂ + c₂) x := by
  simp only [evalRegV1, mul_add, add_mul, mul_assoc, add_assoc]

/-- Composition `p ∘ q` with `p ∈ V₁` and `q ∈ V₂` lands in `V₂`. -/
theorem evalRegV1_comp_v2 {α : Type*} (a₂ b₂ c₂ a₁ b₁ c₁ p₁ q₁ d₁ x : Language α) :
    evalRegV1 a₂ b₂ c₂ (evalRegV2 a₁ b₁ c₁ p₁ q₁ d₁ x) =
      evalRegV2 a₁ b₁ c₁ (a₂ * p₁) (q₁ * b₂) ((a₂ * d₁) * b₂ + c₂) x := by
  simp only [evalRegV1, evalRegV2, mul_add, add_mul, mul_assoc, add_assoc]

/-- Composition `p ∘ q` with `p ∈ V₂` and `q ∈ V₁` lands in `V₂`. -/
theorem evalRegV2_comp_v1 {α : Type*} (a₂ b₂ c₂ p₂ q₂ d₂ a₁ b₁ c₁ x : Language α) :
    evalRegV2 a₂ b₂ c₂ p₂ q₂ d₂ (evalRegV1 a₁ b₁ c₁ x) =
      evalRegV2 (a₂ * a₁) (b₁ * b₂) ((a₂ * c₁) * b₂ + c₂) p₂ q₂ d₂ x := by
  simp only [evalRegV1, evalRegV2, mul_add, add_mul, mul_assoc, add_assoc]

/-- Composition `p ∘ q` with `p ∈ V₂` and `q ∈ V₂` lands in `V₂` via `kleene_dagger`. -/
theorem evalRegV2_comp_v2 {α : Type*} (a₂ b₂ c₂ p₂ q₂ d₂ a₁ b₁ c₁ p₁ q₁ d₁ x : Language α) :
    evalRegV2 a₂ b₂ c₂ p₂ q₂ d₂ (evalRegV2 a₁ b₁ c₁ p₁ q₁ d₁ x) =
      let p' := a₂ * p₁
      let q' := q₁ * b₂
      let d' := (a₂ * d₁) * b₂ + c₂
      let s := d'∗
      let t := s * p'
      evalRegV2 a₁ b₁ (c₁ + q' * t) (p₂ * t) ((q' * s) * q₂) ((p₂ * s) * q₂ + d₂) x := by
  simp only [evalRegV2]
  have hinner : a₂ * (p₁ * (a₁ * x * b₁ + c₁)∗ * q₁ + d₁) * b₂ + c₂ =
      (a₂ * p₁) * (a₁ * x * b₁ + c₁)∗ * (q₁ * b₂) + ((a₂ * d₁) * b₂ + c₂) := by
    simp only [mul_add, add_mul, mul_assoc, add_assoc]
  rw [hinner, kleene_dagger]
  simp only [mul_add, add_mul, mul_assoc, add_assoc]

end RegExpKleene

end Papers.arxiv_1704_08705
