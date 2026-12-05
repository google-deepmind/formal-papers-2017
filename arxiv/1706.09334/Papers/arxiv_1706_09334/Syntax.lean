module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Nenzi, Luca Bortolussi,
   Vincenzo Ciancia, Michele Loreti, and Mieke Massink, "Qualitative and Quantitative Monitoring
   of Spatio-Temporal Properties with SSTL", arXiv:1706.09334v4,
   https://arxiv.org/abs/1706.09334v4, LMCS 14(4:2), 2018, doi:10.23638/LMCS-14(4:2)2018.
   Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md in this package.
-/

public import Mathlib.Basic.Real.Basic

/-!
# SSTL Syntax and Derived Modal Operators

Formalizes the syntax of Signal Spatio-Temporal Logic (`arXiv:1706.09334v4`, Section 2.3 and
Section 3.2), including atomic predicates, Boolean connectives, the time-bounded until operator
$\mathcal{U}_{[t_1, t_2]}$, the bounded somewhere operator $\diamonddiamond_{[d_1, d_2]}$, and the
bounded surrounded operator $\mathcal{S}_{[d_1, d_2]}$, together with derived operators
($\bot$, $\vee$, $\to$, $\mathcal{F}$, $\mathcal{G}$, $\boxbox$), the until count $u(\varphi)$,
and time-grid alignment predicates for discretized quantitative monitoring.

## Main declarations

- `Papers.arxiv_1706_09334.Formula`: inductive SSTL formula AST parameterized by atomic proposition
  type `α`.
- `Papers.arxiv_1706_09334.Formula.bot`, `Papers.arxiv_1706_09334.Formula.or`,
  `Papers.arxiv_1706_09334.Formula.implies`: derived Boolean connectives.
- `Papers.arxiv_1706_09334.Formula.eventually`, `Papers.arxiv_1706_09334.Formula.always`: derived
  temporal modalities $\mathcal{F}_{[t_1, t_2]}$ and $\mathcal{G}_{[t_1, t_2]}$.
- `Papers.arxiv_1706_09334.Formula.everywhere`: derived spatial modality $\boxbox_{[d_1, d_2]}$.
- `Papers.arxiv_1706_09334.Formula.untilCount`: number $u(\varphi)$ of temporal until operators
  occurring in $\varphi$.
- `Papers.arxiv_1706_09334.Formula.GridAligned`: predicate asserting every temporal until interval
  $[t_1, t_2]$ in $\varphi$ is aligned to a nonnegative integer grid of step $h$.

## Source correspondence

- `background.tex`, Section 2.3 (STL syntax, derived $\mathcal{F}_{[t_1,t_2]}$ and
  $\mathcal{G}_{[t_1,t_2]}$): `Formula.eventually`, `Formula.always`.
- `SSTL.tex`, Section 3.2 (SSTL syntax and derived $\boxbox_{[d_1,d_2]}$):
  `Formula`, `Formula.everywhere`.
- `algo.tex`, Section 4.2 (Proposition 4.3, $u(\varphi)$) and `appendix.tex` ($t_j = k_j h$):
  `Formula.untilCount`, `Formula.GridAligned`.
-/

public section

namespace Papers.arxiv_1706_09334

/-- Syntax of Signal Spatio-Temporal Logic (SSTL) formulas over atomic proposition type `α`. -/
inductive Formula (α : Type*) : Type _
  | atom (a : α) : Formula α
  | top : Formula α
  | neg (φ : Formula α) : Formula α
  | and (φ₁ φ₂ : Formula α) : Formula α
  | untilOp (t₁ t₂ : ℝ) (φ₁ φ₂ : Formula α) : Formula α
  | somewhere (d₁ d₂ : ℝ) (φ : Formula α) : Formula α
  | surrounded (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α) : Formula α

namespace Formula

variable {α : Type*}

/-- Derived falsum `⊥ := ¬ ⊤`. -/
@[expose] def bot : Formula α := neg top

/-- Derived disjunction `φ₁ ∨ φ₂ := ¬ (¬ φ₁ ∧ ¬ φ₂)`. -/
@[expose] def or (φ₁ φ₂ : Formula α) : Formula α := neg (and (neg φ₁) (neg φ₂))

/-- Derived implication `φ₁ → φ₂ := (¬ φ₁) ∨ φ₂`. -/
@[expose] def implies (φ₁ φ₂ : Formula α) : Formula α := or (neg φ₁) φ₂

/-- Derived temporal eventually modality
$\mathcal{F}_{[t_1, t_2]} \varphi := \top \mathbin{\mathcal{U}_{[t_1, t_2]}} \varphi$. -/
@[expose] def eventually (t₁ t₂ : ℝ) (φ : Formula α) : Formula α := untilOp t₁ t₂ top φ

/-- Derived temporal always modality
$\mathcal{G}_{[t_1, t_2]} \varphi := \neg \mathcal{F}_{[t_1, t_2]} \neg \varphi$. -/
@[expose] def always (t₁ t₂ : ℝ) (φ : Formula α) : Formula α := neg (eventually t₁ t₂ (neg φ))

/-- Derived spatial everywhere modality
$\boxbox_{[d_1, d_2]} \varphi := \neg \diamonddiamond_{[d_1, d_2]} \neg \varphi$. -/
@[expose] def everywhere (d₁ d₂ : ℝ) (φ : Formula α) : Formula α := neg (somewhere d₁ d₂ (neg φ))

lemma bot_def : (bot : Formula α) = neg top := rfl

lemma or_def (φ₁ φ₂ : Formula α) : or φ₁ φ₂ = neg (and (neg φ₁) (neg φ₂)) := rfl

lemma implies_def (φ₁ φ₂ : Formula α) : implies φ₁ φ₂ = or (neg φ₁) φ₂ := rfl

lemma eventually_def (t₁ t₂ : ℝ) (φ : Formula α) :
    eventually t₁ t₂ φ = untilOp t₁ t₂ top φ := rfl

lemma always_def (t₁ t₂ : ℝ) (φ : Formula α) :
    always t₁ t₂ φ = neg (eventually t₁ t₂ (neg φ)) := rfl

lemma everywhere_def (d₁ d₂ : ℝ) (φ : Formula α) :
    everywhere d₁ d₂ φ = neg (somewhere d₁ d₂ (neg φ)) := rfl

/-- Number $u(\varphi)$ of temporal `untilOp` operators appearing in `φ`. -/
@[expose] def untilCount : Formula α → ℕ
  | atom _ => 0
  | top => 0
  | neg φ => φ.untilCount
  | and φ₁ φ₂ => φ₁.untilCount + φ₂.untilCount
  | untilOp _ _ φ₁ φ₂ => φ₁.untilCount + φ₂.untilCount + 1
  | somewhere _ _ φ => φ.untilCount
  | surrounded _ _ φ₁ φ₂ => φ₁.untilCount + φ₂.untilCount

@[simp]
lemma untilCount_atom (a : α) : (atom a).untilCount = 0 := rfl

@[simp]
lemma untilCount_top : (top : Formula α).untilCount = 0 := rfl

@[simp]
lemma untilCount_neg (φ : Formula α) : (neg φ).untilCount = φ.untilCount := rfl

@[simp]
lemma untilCount_and (φ₁ φ₂ : Formula α) :
    (and φ₁ φ₂).untilCount = φ₁.untilCount + φ₂.untilCount := rfl

@[simp]
lemma untilCount_untilOp (t₁ t₂ : ℝ) (φ₁ φ₂ : Formula α) :
    (untilOp t₁ t₂ φ₁ φ₂).untilCount = φ₁.untilCount + φ₂.untilCount + 1 := rfl

@[simp]
lemma untilCount_somewhere (d₁ d₂ : ℝ) (φ : Formula α) :
    (somewhere d₁ d₂ φ).untilCount = φ.untilCount := rfl

@[simp]
lemma untilCount_surrounded (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α) :
    (surrounded d₁ d₂ φ₁ φ₂).untilCount = φ₁.untilCount + φ₂.untilCount := rfl

@[simp]
lemma untilCount_eventually (t₁ t₂ : ℝ) (φ : Formula α) :
    (eventually t₁ t₂ φ).untilCount = φ.untilCount + 1 := by
  simp [eventually]

@[simp]
lemma untilCount_always (t₁ t₂ : ℝ) (φ : Formula α) :
    (always t₁ t₂ φ).untilCount = φ.untilCount + 1 := by
  simp [always]

@[simp]
lemma untilCount_everywhere (d₁ d₂ : ℝ) (φ : Formula α) :
    (everywhere d₁ d₂ φ).untilCount = φ.untilCount := rfl

/-- Predicate stating that every temporal `untilOp` interval `[t₁, t₂]` in `φ` has endpoints of
the form `k₁ * h`, `k₂ * h` for integers `0 ≤ k₁ ≤ k₂`. -/
@[expose] def GridAligned (h : ℝ) : Formula α → Prop
  | atom _ => True
  | top => True
  | neg φ => φ.GridAligned h
  | and φ₁ φ₂ => φ₁.GridAligned h ∧ φ₂.GridAligned h
  | untilOp t₁ t₂ φ₁ φ₂ =>
      (∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ t₁ = (k₁ : ℝ) * h ∧ t₂ = (k₂ : ℝ) * h) ∧
        φ₁.GridAligned h ∧ φ₂.GridAligned h
  | somewhere _ _ φ => φ.GridAligned h
  | surrounded _ _ φ₁ φ₂ => φ₁.GridAligned h ∧ φ₂.GridAligned h

@[simp]
lemma gridAligned_atom (h : ℝ) (a : α) : (atom a).GridAligned h := trivial

@[simp]
lemma gridAligned_top (h : ℝ) : (top : Formula α).GridAligned h := trivial

@[simp]
lemma gridAligned_neg_iff (h : ℝ) (φ : Formula α) :
    (neg φ).GridAligned h ↔ φ.GridAligned h := Iff.rfl

@[simp]
lemma gridAligned_and_iff (h : ℝ) (φ₁ φ₂ : Formula α) :
    (and φ₁ φ₂).GridAligned h ↔ φ₁.GridAligned h ∧ φ₂.GridAligned h := Iff.rfl

@[simp]
lemma gridAligned_untilOp_iff (h : ℝ) (t₁ t₂ : ℝ) (φ₁ φ₂ : Formula α) :
    (untilOp t₁ t₂ φ₁ φ₂).GridAligned h ↔
      (∃ k₁ k₂ : ℕ, k₁ ≤ k₂ ∧ t₁ = (k₁ : ℝ) * h ∧ t₂ = (k₂ : ℝ) * h) ∧
        φ₁.GridAligned h ∧ φ₂.GridAligned h := Iff.rfl

@[simp]
lemma gridAligned_somewhere_iff (h : ℝ) (d₁ d₂ : ℝ) (φ : Formula α) :
    (somewhere d₁ d₂ φ).GridAligned h ↔ φ.GridAligned h := Iff.rfl

@[simp]
lemma gridAligned_surrounded_iff (h : ℝ) (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α) :
    (surrounded d₁ d₂ φ₁ φ₂).GridAligned h ↔ φ₁.GridAligned h ∧ φ₂.GridAligned h := Iff.rfl

@[simp]
lemma gridAligned_everywhere_iff (h : ℝ) (d₁ d₂ : ℝ) (φ : Formula α) :
    (everywhere d₁ d₂ φ).GridAligned h ↔ φ.GridAligned h := Iff.rfl

end Formula

end Papers.arxiv_1706_09334
