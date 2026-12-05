module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Härmel Nestra, "Alignment Elimination from
   Adams' Grammars", arXiv:1706.06497, https://arxiv.org/abs/1706.06497. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Rel
public import Mathlib.Data.List.Infix
public import Mathlib.Order.Basic
import Mathlib.Tactic.Cases

/-!
# Core Definitions for Adams' Grammars (`PEG^>`)

Formalizes the syntax, binary-relation toolkit, operation states, big-step parsing semantics,
height-indexed derivations, semantic equivalence, and syntactic predicates for Adams' indentation
extension of parsing expression grammars (`PEG^>`) from Härmel Nestra, *Alignment Elimination
from Adams' Grammars* (`arXiv:1706.06497`, Sections 1 and 2.1–2.3).

## Main definitions

* `Papers.arxiv_1706_06497.IsRelPlus`: the class `ℜ⁺(ℕ)` of binary relations on `ℕ` whose
  codomain (image of `ℕ`) is all of `ℕ`.
* `Papers.arxiv_1706_06497.Expr`: parsing expressions of `PEG^>` (the 7 standard PEG operators
  plus indentation, token position, and alignment).
* `Papers.arxiv_1706_06497.AdamsGrammar`: a `PEG^>` grammar `(N, T, d, s)`.
* `Papers.arxiv_1706_06497.State`: parsing operation states `(w, I, b)` with pointwise order
  `State.le` (`(w', I', b') ≤ (w, I, b)` iff `w' <:+ w`, `I' ⊆ I`, and `b' → b`).
* `Papers.arxiv_1706_06497.Parse`: the inductive big-step parsing semantics
  `e, t ⊢_g s → o` (`main.tex:466-532`).
* `Papers.arxiv_1706_06497.SemEquiv`: semantic equivalence `p ~_g q` (`main.tex:654-661`).
-/

public section

namespace Papers.arxiv_1706_06497

/-! ### Binary relations on `ℕ` (`main.tex:370-390`) -/

/-- A binary relation `r : SetRel ℕ ℕ` belongs to `ℜ⁺(ℕ)` (`main.tex:388-389`) iff every natural
number has at least one preimage under `r`, equivalently `r.cod = Set.univ` (or `r.image univ =
univ`). -/
def IsRelPlus (r : SetRel ℕ ℕ) : Prop :=
  r.cod = Set.univ

/-- Characterization of `IsRelPlus r` via existence of preimages (`main.tex:388-389`). -/
theorem isRelPlus_iff {r : SetRel ℕ ℕ} :
    IsRelPlus r ↔ ∀ x : ℕ, ∃ y : ℕ, (y, x) ∈ r := by
  simp only [IsRelPlus, Set.eq_univ_iff_forall, SetRel.mem_cod]

/-- Characterization of `IsRelPlus r` via `r.image Set.univ = Set.univ` (`main.tex:389`). -/
theorem isRelPlus_iff_image_univ {r : SetRel ℕ ℕ} :
    IsRelPlus r ↔ r.image Set.univ = Set.univ := by
  rw [isRelPlus_iff, Set.eq_univ_iff_forall]
  simp only [SetRel.mem_image, Set.mem_univ, true_and]

/-- Characterization of `IsRelPlus r` via nonemptiness of `r⁻¹({x})` (`main.tex:388`). -/
theorem isRelPlus_iff_inv_image_singleton_nonempty {r : SetRel ℕ ℕ} :
    IsRelPlus r ↔ ∀ x : ℕ, (r.inv.image {x}).Nonempty := by
  rw [isRelPlus_iff]
  constructor
  · intro h x
    obtain ⟨y, hy⟩ := h x
    exact ⟨y, SetRel.mem_image.mpr ⟨x, Set.mem_singleton x, SetRel.mem_inv.mpr hy⟩⟩
  · intro h x
    obtain ⟨y, hy⟩ := h x
    obtain ⟨x', hx', hxy⟩ := SetRel.mem_image.mp hy
    rw [Set.mem_singleton_iff.mp hx'] at hxy
    exact ⟨y, SetRel.mem_inv.mp hxy⟩

/-- The strict greater-than relation `>` on `ℕ` (`main.tex:375`). -/
def gtRel : SetRel ℕ ℕ :=
  {p | p.1 > p.2}

/-- The greater-than-or-equal relation `≥` on `ℕ` (`main.tex:430`). -/
def geRel : SetRel ℕ ℕ :=
  {p | p.1 ≥ p.2}

/-- The universal (relaxed) relation `⊛` on `ℕ` (`main.tex:379`). -/
def relaxedRel : SetRel ℕ ℕ :=
  Set.univ

/-- Membership characterization for `gtRel`. -/
@[simp]
theorem mem_gtRel {p : ℕ × ℕ} : p ∈ gtRel ↔ p.1 > p.2 := by rfl

/-- Membership characterization for `geRel`. -/
@[simp]
theorem mem_geRel {p : ℕ × ℕ} : p ∈ geRel ↔ p.1 ≥ p.2 := by rfl

/-- Membership characterization for `relaxedRel`. -/
@[simp]
theorem mem_relaxedRel {p : ℕ × ℕ} : p ∈ relaxedRel ↔ True := by rfl

/-- The identity relation `△` belongs to `ℜ⁺(ℕ)`. -/
theorem isRelPlus_id : IsRelPlus (SetRel.id : SetRel ℕ ℕ) := by
  rw [isRelPlus_iff]
  intro x
  exact ⟨x, SetRel.mem_id.mpr rfl⟩

/-- The strict greater-than relation `>` belongs to `ℜ⁺(ℕ)`. -/
theorem isRelPlus_gtRel : IsRelPlus gtRel := by
  rw [isRelPlus_iff]
  intro x
  exact ⟨x + 1, Nat.lt_succ_self x⟩

/-- The `≥` relation belongs to `ℜ⁺(ℕ)`. -/
theorem isRelPlus_geRel : IsRelPlus geRel := by
  rw [isRelPlus_iff]
  intro x
  exact ⟨x, Nat.le_refl x⟩

/-- The universal relation `⊛` belongs to `ℜ⁺(ℕ)`. -/
theorem isRelPlus_relaxedRel : IsRelPlus relaxedRel := by
  rw [isRelPlus_iff]
  intro x
  exact ⟨0, trivial⟩

/-- `ℜ⁺(ℕ)` is closed under relational composition. -/
theorem IsRelPlus.comp {r s : SetRel ℕ ℕ} (hr : IsRelPlus r) (hs : IsRelPlus s) :
    IsRelPlus (SetRel.comp r s) := by
  rw [isRelPlus_iff] at hr hs ⊢
  intro x
  obtain ⟨y, hy⟩ := hs x
  obtain ⟨z, hz⟩ := hr y
  exact ⟨z, SetRel.prodMk_mem_comp hz hy⟩

/-- For `r ∈ ℜ⁺(ℕ)` and any `I : Set ℕ`, `I ⊆ r.image (r.inv.image I)`. -/
theorem subset_image_inv_image_of_isRelPlus {r : SetRel ℕ ℕ} (hr : IsRelPlus r) (I : Set ℕ) :
    I ⊆ r.image (r.inv.image I) := by
  intro x hx
  obtain ⟨y, hy⟩ := isRelPlus_iff.mp hr x
  exact SetRel.mem_image.mpr
    ⟨y, SetRel.mem_image.mpr ⟨x, hx, SetRel.mem_inv.mpr hy⟩, hy⟩

/-- For `r ∈ ℜ⁺(ℕ)` and any `I : Set ℕ`, `I ∩ r.image (r.inv.image I) = I`. -/
theorem inter_image_inv_image_of_isRelPlus {r : SetRel ℕ ℕ} (hr : IsRelPlus r) (I : Set ℕ) :
    I ∩ r.image (r.inv.image I) = I :=
  Set.inter_eq_left.mpr (subset_image_inv_image_of_isRelPlus hr I)

/-- For `r ∈ ℜ⁺(ℕ)`, `r.inv.image I` is nonempty whenever `I` is nonempty. -/
theorem inv_image_nonempty_of_isRelPlus {r : SetRel ℕ ℕ} (hr : IsRelPlus r) {I : Set ℕ}
    (hI : I.Nonempty) : (r.inv.image I).Nonempty := by
  obtain ⟨x, hx⟩ := hI
  obtain ⟨y, hy⟩ := isRelPlus_iff.mp hr x
  exact ⟨y, SetRel.mem_image.mpr ⟨x, hx, SetRel.mem_inv.mpr hy⟩⟩

/-- If `I' ⊆ r.inv.image I` and `I'` is nonempty, then `I ∩ r.image I'` is nonempty. -/
theorem inter_image_nonempty_of_subset_inv_image {r : SetRel ℕ ℕ} {I I' : Set ℕ}
    (hsub : I' ⊆ r.inv.image I) (hI' : I'.Nonempty) : (I ∩ r.image I').Nonempty := by
  obtain ⟨y, hy⟩ := hI'
  obtain ⟨x, hx, hxy⟩ := SetRel.mem_image.mp (hsub hy)
  exact ⟨x, hx, SetRel.mem_image.mpr ⟨y, hy, SetRel.mem_inv.mp hxy⟩⟩

/-- Forward relational image of a relational composition:
`(SetRel.comp r s).image I = s.image (r.image I)`. Note that
`SetRel.comp r s = {(x, z) | ∃ y, (x, y) ∈ r ∧ (y, z) ∈ s}` (`main.tex:386`), so `r` applies
first and `s` second. -/
theorem setRel_comp_image (r s : SetRel ℕ ℕ) (I : Set ℕ) :
    (SetRel.comp r s).image I = s.image (r.image I) := by
  ext z
  simp only [SetRel.mem_image, SetRel.mem_comp]
  constructor
  · rintro ⟨x, hx, y, hxy, hyz⟩
    exact ⟨y, ⟨x, hx, hxy⟩, hyz⟩
  · rintro ⟨y, ⟨x, hx, hxy⟩, hyz⟩
    exact ⟨x, hx, y, hxy, hyz⟩

/-- Meet-semilattice axiom for indentation relations (`main.tex:630, 636-638`):
`I ∩ r.image J ⊆ r.image (r.inv.image I ∩ J)`. -/
theorem inter_image_subset_image_inv_image_inter (r : SetRel ℕ ℕ) (I J : Set ℕ) :
    I ∩ r.image J ⊆ r.image (r.inv.image I ∩ J) := by
  rintro x ⟨hxI, hxJ⟩
  obtain ⟨y, hyJ, hyx⟩ := SetRel.mem_image.mp hxJ
  exact SetRel.mem_image.mpr
    ⟨y, ⟨SetRel.mem_image.mpr ⟨x, hxI, SetRel.mem_inv.mpr hyx⟩, hyJ⟩, hyx⟩

/-! ### Parsing expressions and Adams' grammars (`main.tex:262-287, 391-435`) -/

/-- Parsing expressions `ℰ_G` of an Adams' grammar (`PEG^>`) over non-terminal type `N` and
terminal type `T` (`main.tex:275-287, 396-403`). -/
inductive Expr (N T : Type*) : Type _
  /-- Empty string expression `ε`. -/
  | eps : Expr N T
  /-- Terminal symbol `a ∈ T`. -/
  | term (a : T) : Expr N T
  /-- Non-terminal symbol `X ∈ N`. -/
  | nonterm (x : N) : Expr N T
  /-- Concatenation (sequence) `p q`. -/
  | seq (p q : Expr N T) : Expr N T
  /-- Ordered choice `p / q`. -/
  | choice (p q : Expr N T) : Expr N T
  /-- Negation (negative lookahead) `!p`. -/
  | not (p : Expr N T) : Expr N T
  /-- Greedy repetition `p*`. -/
  | star (p : Expr N T) : Expr N T
  /-- Indentation `p^r` for `r ∈ ℜ(ℕ)`. -/
  | indent (r : SetRel ℕ ℕ) (p : Expr N T) : Expr N T
  /-- Token position `p_s` for `s ∈ ℜ(ℕ)`. -/
  | pos (s : SetRel ℕ ℕ) (p : Expr N T) : Expr N T
  /-- Alignment `¦p¦`. -/
  | align (p : Expr N T) : Expr N T

/-- Canonical always-failing expression `F = !ε` (`main.tex:1149-1150`). -/
def failExpr {N T : Type*} : Expr N T :=
  .not .eps

/-- Structural size of a parsing expression. -/
def Expr.size {N T : Type*} : Expr N T → ℕ
  | .eps => 1
  | .term _ => 1
  | .nonterm _ => 1
  | .seq p q => p.size + q.size + 1
  | .choice p q => p.size + q.size + 1
  | .not p => p.size + 1
  | .star p => p.size + 1
  | .indent _ p => p.size + 1
  | .pos _ p => p.size + 1
  | .align p => p.size + 1

@[simp] theorem Expr.size_eps {N T : Type*} : (Expr.eps : Expr N T).size = 1 := by rfl
@[simp] theorem Expr.size_term {N T : Type*} (a : T) :
    (Expr.term a : Expr N T).size = 1 := by rfl
@[simp] theorem Expr.size_nonterm {N T : Type*} (x : N) :
    (Expr.nonterm x : Expr N T).size = 1 := by rfl
@[simp] theorem Expr.size_seq {N T : Type*} (p q : Expr N T) :
    (Expr.seq p q).size = p.size + q.size + 1 := by rfl
@[simp] theorem Expr.size_choice {N T : Type*} (p q : Expr N T) :
    (Expr.choice p q).size = p.size + q.size + 1 := by rfl
@[simp] theorem Expr.size_not {N T : Type*} (p : Expr N T) :
    (Expr.not p).size = p.size + 1 := by rfl
@[simp] theorem Expr.size_star {N T : Type*} (p : Expr N T) :
    (Expr.star p).size = p.size + 1 := by rfl
@[simp] theorem Expr.size_indent {N T : Type*} (r : SetRel ℕ ℕ) (p : Expr N T) :
    (Expr.indent r p).size = p.size + 1 := by rfl
@[simp] theorem Expr.size_pos {N T : Type*} (s : SetRel ℕ ℕ) (p : Expr N T) :
    (Expr.pos s p).size = p.size + 1 := by rfl
@[simp] theorem Expr.size_align {N T : Type*} (p : Expr N T) :
    (Expr.align p).size = p.size + 1 := by rfl

/-- Map non-terminal symbols in a parsing expression along `f : N₁ → N₂`. -/
def Expr.mapNT {N₁ N₂ T : Type*} (f : N₁ → N₂) : Expr N₁ T → Expr N₂ T
  | .eps => .eps
  | .term a => .term a
  | .nonterm x => .nonterm (f x)
  | .seq p q => .seq (p.mapNT f) (q.mapNT f)
  | .choice p q => .choice (p.mapNT f) (q.mapNT f)
  | .not p => .not (p.mapNT f)
  | .star p => .star (p.mapNT f)
  | .indent r p => .indent r (p.mapNT f)
  | .pos s p => .pos s (p.mapNT f)
  | .align p => .align (p.mapNT f)

@[simp] theorem Expr.mapNT_eps {N₁ N₂ T : Type*} (f : N₁ → N₂) :
    (Expr.eps : Expr N₁ T).mapNT f = .eps := by rfl
@[simp] theorem Expr.mapNT_term {N₁ N₂ T : Type*} (f : N₁ → N₂) (a : T) :
    (Expr.term a : Expr N₁ T).mapNT f = .term a := by rfl
@[simp] theorem Expr.mapNT_nonterm {N₁ N₂ T : Type*} (f : N₁ → N₂) (x : N₁) :
    (Expr.nonterm x : Expr N₁ T).mapNT f = .nonterm (f x) := by rfl
@[simp] theorem Expr.mapNT_seq {N₁ N₂ T : Type*} (f : N₁ → N₂) (p q : Expr N₁ T) :
    (Expr.seq p q).mapNT f = .seq (p.mapNT f) (q.mapNT f) := by rfl
@[simp] theorem Expr.mapNT_choice {N₁ N₂ T : Type*} (f : N₁ → N₂) (p q : Expr N₁ T) :
    (Expr.choice p q).mapNT f = .choice (p.mapNT f) (q.mapNT f) := by rfl
@[simp] theorem Expr.mapNT_not {N₁ N₂ T : Type*} (f : N₁ → N₂) (p : Expr N₁ T) :
    (Expr.not p).mapNT f = .not (p.mapNT f) := by rfl
@[simp] theorem Expr.mapNT_star {N₁ N₂ T : Type*} (f : N₁ → N₂) (p : Expr N₁ T) :
    (Expr.star p).mapNT f = .star (p.mapNT f) := by rfl
@[simp] theorem Expr.mapNT_indent {N₁ N₂ T : Type*} (f : N₁ → N₂) (r : SetRel ℕ ℕ)
    (p : Expr N₁ T) : (Expr.indent r p).mapNT f = .indent r (p.mapNT f) := by rfl
@[simp] theorem Expr.mapNT_pos {N₁ N₂ T : Type*} (f : N₁ → N₂) (s : SetRel ℕ ℕ)
    (p : Expr N₁ T) : (Expr.pos s p).mapNT f = .pos s (p.mapNT f) := by rfl
@[simp] theorem Expr.mapNT_align {N₁ N₂ T : Type*} (f : N₁ → N₂) (p : Expr N₁ T) :
    (Expr.align p).mapNT f = .align (p.mapNT f) := by rfl

/-- Subexpression relation: `Expr.Subexpr q p` holds when `q` occurs as a subexpression of `p`. -/
inductive Expr.Subexpr {N T : Type*} : Expr N T → Expr N T → Prop
  /-- Every expression is a subexpression of itself. -/
  | refl (p : Expr N T) : Expr.Subexpr p p
  /-- Subexpression of the left child of a concatenation. -/
  | seq_left {r p q : Expr N T} : Expr.Subexpr r p → Expr.Subexpr r (.seq p q)
  /-- Subexpression of the right child of a concatenation. -/
  | seq_right {r p q : Expr N T} : Expr.Subexpr r q → Expr.Subexpr r (.seq p q)
  /-- Subexpression of the left branch of a choice. -/
  | choice_left {r p q : Expr N T} : Expr.Subexpr r p → Expr.Subexpr r (.choice p q)
  /-- Subexpression of the right branch of a choice. -/
  | choice_right {r p q : Expr N T} : Expr.Subexpr r q → Expr.Subexpr r (.choice p q)
  /-- Subexpression of the body of a negation. -/
  | not_body {r p : Expr N T} : Expr.Subexpr r p → Expr.Subexpr r (.not p)
  /-- Subexpression of the body of a repetition. -/
  | star_body {r p : Expr N T} : Expr.Subexpr r p → Expr.Subexpr r (.star p)
  /-- Subexpression of the body of an indentation. -/
  | indent_body {r p : Expr N T} {rel : SetRel ℕ ℕ} :
      Expr.Subexpr r p → Expr.Subexpr r (.indent rel p)
  /-- Subexpression of the body of a position operator. -/
  | pos_body {r p : Expr N T} {rel : SetRel ℕ ℕ} :
      Expr.Subexpr r p → Expr.Subexpr r (.pos rel p)
  /-- Subexpression of the body of an alignment. -/
  | align_body {r p : Expr N T} : Expr.Subexpr r p → Expr.Subexpr r (.align p)

/-- Transitivity of `Expr.Subexpr`. -/
theorem Expr.Subexpr.trans {N T : Type*} {a b c : Expr N T}
    (hab : a.Subexpr b) (hbc : b.Subexpr c) : a.Subexpr c := by
  induction hbc with
  | refl => exact hab
  | seq_left _ ih => exact .seq_left ih
  | seq_right _ ih => exact .seq_right ih
  | choice_left _ ih => exact .choice_left ih
  | choice_right _ ih => exact .choice_right ih
  | not_body _ ih => exact .not_body ih
  | star_body _ ih => exact .star_body ih
  | indent_body _ ih => exact .indent_body ih
  | pos_body _ ih => exact .pos_body ih
  | align_body _ ih => exact .align_body ih

/-- An Adams' grammar (`PEG^>`) `G = (N, T, d, s)` (`main.tex:262-274, 432-435`). -/
@[ext]
structure AdamsGrammar (N T : Type*) where
  /-- Production function `d : N → ℰ_G` mapping each non-terminal to its replacement expression. -/
  prod : N → Expr N T
  /-- Start expression `s ∈ ℰ_G`. -/
  start : Expr N T

/-! ### Syntactic predicates on expressions and grammars -/

/-- Atomic parsing expressions: `ε`, terminals `a`, and non-terminals `X` (`main.tex:1179-1181`). -/
inductive Expr.IsAtom {N T : Type*} : Expr N T → Prop
  /-- Empty string `ε` is atomic. -/
  | eps : Expr.IsAtom .eps
  /-- Terminal `a` is atomic. -/
  | term (a : T) : Expr.IsAtom (.term a)
  /-- Non-terminal `X` is atomic. -/
  | nonterm (x : N) : Expr.IsAtom (.nonterm x)

/-- An expression is repetition-free (contains no `p*`) (`main.tex:1132`). -/
inductive Expr.RepFree {N T : Type*} : Expr N T → Prop
  /-- `ε` is repetition-free. -/
  | eps : Expr.RepFree .eps
  /-- Terminal `a` is repetition-free. -/
  | term (a : T) : Expr.RepFree (.term a)
  /-- Non-terminal `X` is repetition-free. -/
  | nonterm (x : N) : Expr.RepFree (.nonterm x)
  /-- Concatenation of repetition-free expressions is repetition-free. -/
  | seq {p q : Expr N T} : p.RepFree → q.RepFree → Expr.RepFree (.seq p q)
  /-- Choice of repetition-free expressions is repetition-free. -/
  | choice {p q : Expr N T} : p.RepFree → q.RepFree → Expr.RepFree (.choice p q)
  /-- Negation of a repetition-free expression is repetition-free. -/
  | not {p : Expr N T} : p.RepFree → Expr.RepFree (.not p)
  /-- Indentation of a repetition-free expression is repetition-free. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} : p.RepFree → Expr.RepFree (.indent r p)
  /-- Token position of a repetition-free expression is repetition-free. -/
  | pos (s : SetRel ℕ ℕ) {p : Expr N T} : p.RepFree → Expr.RepFree (.pos s p)
  /-- Alignment of a repetition-free expression is repetition-free. -/
  | align {p : Expr N T} : p.RepFree → Expr.RepFree (.align p)

/-- An expression is alignment-free (contains no `¦p¦`) (`main.tex:1317`). -/
inductive Expr.AlignFree {N T : Type*} : Expr N T → Prop
  /-- `ε` is alignment-free. -/
  | eps : Expr.AlignFree .eps
  /-- Terminal `a` is alignment-free. -/
  | term (a : T) : Expr.AlignFree (.term a)
  /-- Non-terminal `X` is alignment-free. -/
  | nonterm (x : N) : Expr.AlignFree (.nonterm x)
  /-- Concatenation of alignment-free expressions is alignment-free. -/
  | seq {p q : Expr N T} : p.AlignFree → q.AlignFree → Expr.AlignFree (.seq p q)
  /-- Choice of alignment-free expressions is alignment-free. -/
  | choice {p q : Expr N T} : p.AlignFree → q.AlignFree → Expr.AlignFree (.choice p q)
  /-- Negation of an alignment-free expression is alignment-free. -/
  | not {p : Expr N T} : p.AlignFree → Expr.AlignFree (.not p)
  /-- Repetition of an alignment-free expression is alignment-free. -/
  | star {p : Expr N T} : p.AlignFree → Expr.AlignFree (.star p)
  /-- Indentation of an alignment-free expression is alignment-free. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} : p.AlignFree → Expr.AlignFree (.indent r p)
  /-- Token position of an alignment-free expression is alignment-free. -/
  | pos (s : SetRel ℕ ℕ) {p : Expr N T} : p.AlignFree → Expr.AlignFree (.pos s p)

/-- An expression is position-free (contains no `p_s`). -/
inductive Expr.PosFree {N T : Type*} : Expr N T → Prop
  /-- `ε` is position-free. -/
  | eps : Expr.PosFree .eps
  /-- Terminal `a` is position-free. -/
  | term (a : T) : Expr.PosFree (.term a)
  /-- Non-terminal `X` is position-free. -/
  | nonterm (x : N) : Expr.PosFree (.nonterm x)
  /-- Concatenation of position-free expressions is position-free. -/
  | seq {p q : Expr N T} : p.PosFree → q.PosFree → Expr.PosFree (.seq p q)
  /-- Choice of position-free expressions is position-free. -/
  | choice {p q : Expr N T} : p.PosFree → q.PosFree → Expr.PosFree (.choice p q)
  /-- Negation of a position-free expression is position-free. -/
  | not {p : Expr N T} : p.PosFree → Expr.PosFree (.not p)
  /-- Repetition of a position-free expression is position-free. -/
  | star {p : Expr N T} : p.PosFree → Expr.PosFree (.star p)
  /-- Indentation of a position-free expression is position-free. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} : p.PosFree → Expr.PosFree (.indent r p)
  /-- Alignment of a position-free expression is position-free. -/
  | align {p : Expr N T} : p.PosFree → Expr.PosFree (.align p)

/-- Position operators in `e` occur only directly on terminals `a_r` (`main.tex:1331-1332`). -/
inductive Expr.PosOnlyOnTerm {N T : Type*} : Expr N T → Prop
  /-- `ε` has position operators only on terminals. -/
  | eps : Expr.PosOnlyOnTerm .eps
  /-- Terminal `a` has position operators only on terminals. -/
  | term (a : T) : Expr.PosOnlyOnTerm (.term a)
  /-- Non-terminal `X` has position operators only on terminals. -/
  | nonterm (x : N) : Expr.PosOnlyOnTerm (.nonterm x)
  /-- Concatenation preserves `PosOnlyOnTerm`. -/
  | seq {p q : Expr N T} : p.PosOnlyOnTerm → q.PosOnlyOnTerm → Expr.PosOnlyOnTerm (.seq p q)
  /-- Choice preserves `PosOnlyOnTerm`. -/
  | choice {p q : Expr N T} :
      p.PosOnlyOnTerm → q.PosOnlyOnTerm → Expr.PosOnlyOnTerm (.choice p q)
  /-- Negation preserves `PosOnlyOnTerm`. -/
  | not {p : Expr N T} : p.PosOnlyOnTerm → Expr.PosOnlyOnTerm (.not p)
  /-- Repetition preserves `PosOnlyOnTerm`. -/
  | star {p : Expr N T} : p.PosOnlyOnTerm → Expr.PosOnlyOnTerm (.star p)
  /-- Indentation preserves `PosOnlyOnTerm`. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} : p.PosOnlyOnTerm → Expr.PosOnlyOnTerm (.indent r p)
  /-- Position operator applied directly to a terminal `a`. -/
  | pos_term (s : SetRel ℕ ℕ) (a : T) : Expr.PosOnlyOnTerm (.pos s (.term a))
  /-- Alignment preserves `PosOnlyOnTerm`. -/
  | align {p : Expr N T} : p.PosOnlyOnTerm → Expr.PosOnlyOnTerm (.align p)

/-- Every indentation relation occurring in `e` belongs to `ℜ⁺(ℕ)`. -/
inductive Expr.AllIndentRelPlus {N T : Type*} : Expr N T → Prop
  /-- `ε` satisfies `AllIndentRelPlus`. -/
  | eps : Expr.AllIndentRelPlus .eps
  /-- Terminal `a` satisfies `AllIndentRelPlus`. -/
  | term (a : T) : Expr.AllIndentRelPlus (.term a)
  /-- Non-terminal `X` satisfies `AllIndentRelPlus`. -/
  | nonterm (x : N) : Expr.AllIndentRelPlus (.nonterm x)
  /-- Concatenation preserves `AllIndentRelPlus`. -/
  | seq {p q : Expr N T} :
      p.AllIndentRelPlus → q.AllIndentRelPlus → Expr.AllIndentRelPlus (.seq p q)
  /-- Choice preserves `AllIndentRelPlus`. -/
  | choice {p q : Expr N T} :
      p.AllIndentRelPlus → q.AllIndentRelPlus → Expr.AllIndentRelPlus (.choice p q)
  /-- Negation preserves `AllIndentRelPlus`. -/
  | not {p : Expr N T} : p.AllIndentRelPlus → Expr.AllIndentRelPlus (.not p)
  /-- Repetition preserves `AllIndentRelPlus`. -/
  | star {p : Expr N T} : p.AllIndentRelPlus → Expr.AllIndentRelPlus (.star p)
  /-- Indentation `p^r` requires `IsRelPlus r`. -/
  | indent {r : SetRel ℕ ℕ} {p : Expr N T} :
      IsRelPlus r → p.AllIndentRelPlus → Expr.AllIndentRelPlus (.indent r p)
  /-- Token position preserves `AllIndentRelPlus`. -/
  | pos (s : SetRel ℕ ℕ) {p : Expr N T} :
      p.AllIndentRelPlus → Expr.AllIndentRelPlus (.pos s p)
  /-- Alignment preserves `AllIndentRelPlus`. -/
  | align {p : Expr N T} : p.AllIndentRelPlus → Expr.AllIndentRelPlus (.align p)

/-- Every indentation and position relation occurring in `e` belongs to `ℜ⁺(ℕ)`. -/
inductive Expr.AllRelPlus {N T : Type*} : Expr N T → Prop
  /-- `ε` satisfies `AllRelPlus`. -/
  | eps : Expr.AllRelPlus .eps
  /-- Terminal `a` satisfies `AllRelPlus`. -/
  | term (a : T) : Expr.AllRelPlus (.term a)
  /-- Non-terminal `X` satisfies `AllRelPlus`. -/
  | nonterm (x : N) : Expr.AllRelPlus (.nonterm x)
  /-- Concatenation preserves `AllRelPlus`. -/
  | seq {p q : Expr N T} : p.AllRelPlus → q.AllRelPlus → Expr.AllRelPlus (.seq p q)
  /-- Choice preserves `AllRelPlus`. -/
  | choice {p q : Expr N T} : p.AllRelPlus → q.AllRelPlus → Expr.AllRelPlus (.choice p q)
  /-- Negation preserves `AllRelPlus`. -/
  | not {p : Expr N T} : p.AllRelPlus → Expr.AllRelPlus (.not p)
  /-- Repetition preserves `AllRelPlus`. -/
  | star {p : Expr N T} : p.AllRelPlus → Expr.AllRelPlus (.star p)
  /-- Indentation `p^r` requires `IsRelPlus r`. -/
  | indent {r : SetRel ℕ ℕ} {p : Expr N T} :
      IsRelPlus r → p.AllRelPlus → Expr.AllRelPlus (.indent r p)
  /-- Token position `p_s` requires `IsRelPlus s`. -/
  | pos {s : SetRel ℕ ℕ} {p : Expr N T} :
      IsRelPlus s → p.AllRelPlus → Expr.AllRelPlus (.pos s p)
  /-- Alignment preserves `AllRelPlus`. -/
  | align {p : Expr N T} : p.AllRelPlus → Expr.AllRelPlus (.align p)

/-- `AllRelPlus` implies `AllIndentRelPlus`. -/
theorem Expr.AllRelPlus.toIndent {N T : Type*} {e : Expr N T} (h : e.AllRelPlus) :
    e.AllIndentRelPlus := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm x
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ih => exact .not ih
  | star _ ih => exact .star ih
  | indent hr _ ih => exact .indent hr ih
  | pos _ _ ih => exact .pos _ ih
  | align _ ih => exact .align ih

/-- `mapNT` preserves `RepFree`. -/
theorem Expr.RepFree.mapNT {N₁ N₂ T : Type*} {f : N₁ → N₂} {e : Expr N₁ T}
    (h : e.RepFree) : (e.mapNT f).RepFree := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm (f x)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ih => exact .not ih
  | indent r _ ih => exact .indent r ih
  | pos s _ ih => exact .pos s ih
  | align _ ih => exact .align ih

/-- `mapNT` preserves `AllIndentRelPlus`. -/
theorem Expr.AllIndentRelPlus.mapNT {N₁ N₂ T : Type*} {f : N₁ → N₂} {e : Expr N₁ T}
    (h : e.AllIndentRelPlus) : (e.mapNT f).AllIndentRelPlus := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm (f x)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ih => exact .not ih
  | star _ ih => exact .star ih
  | indent hr _ ih => exact .indent hr ih
  | pos _ _ ih => exact .pos _ ih
  | align _ ih => exact .align ih

/-- `mapNT` preserves `AllRelPlus`. -/
theorem Expr.AllRelPlus.mapNT {N₁ N₂ T : Type*} {f : N₁ → N₂} {e : Expr N₁ T}
    (h : e.AllRelPlus) : (e.mapNT f).AllRelPlus := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm (f x)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ih => exact .not ih
  | star _ ih => exact .star ih
  | indent hr _ ih => exact .indent hr ih
  | pos hs _ ih => exact .pos hs ih
  | align _ ih => exact .align ih

/-- `mapNT` preserves `AlignFree`. -/
theorem Expr.AlignFree.mapNT {N₁ N₂ T : Type*} {f : N₁ → N₂} {e : Expr N₁ T}
    (h : e.AlignFree) : (e.mapNT f).AlignFree := by
  induction h with
  | eps => exact .eps
  | term a => exact .term a
  | nonterm x => exact .nonterm (f x)
  | seq _ _ ihp ihq => exact .seq ihp ihq
  | choice _ _ ihp ihq => exact .choice ihp ihq
  | not _ ih => exact .not ih
  | star _ ih => exact .star ih
  | indent r _ ih => exact .indent r ih
  | pos s _ ih => exact .pos s ih

/-- Every negation `!p` occurring in `e` is applied to an atomic expression `p` (`main.tex:1134`).
-/
inductive Expr.AtomsNegated {N T : Type*} : Expr N T → Prop
  /-- `ε` satisfies `AtomsNegated`. -/
  | eps : Expr.AtomsNegated .eps
  /-- Terminal `a` satisfies `AtomsNegated`. -/
  | term (a : T) : Expr.AtomsNegated (.term a)
  /-- Non-terminal `X` satisfies `AtomsNegated`. -/
  | nonterm (x : N) : Expr.AtomsNegated (.nonterm x)
  /-- Concatenation preserves `AtomsNegated`. -/
  | seq {p q : Expr N T} : p.AtomsNegated → q.AtomsNegated → Expr.AtomsNegated (.seq p q)
  /-- Choice preserves `AtomsNegated`. -/
  | choice {p q : Expr N T} : p.AtomsNegated → q.AtomsNegated → Expr.AtomsNegated (.choice p q)
  /-- Negation `!p` requires `p.IsAtom`. -/
  | not {p : Expr N T} : p.IsAtom → p.AtomsNegated → Expr.AtomsNegated (.not p)
  /-- Repetition preserves `AtomsNegated`. -/
  | star {p : Expr N T} : p.AtomsNegated → Expr.AtomsNegated (.star p)
  /-- Indentation preserves `AtomsNegated`. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} : p.AtomsNegated → Expr.AtomsNegated (.indent r p)
  /-- Token position preserves `AtomsNegated`. -/
  | pos (s : SetRel ℕ ℕ) {p : Expr N T} : p.AtomsNegated → Expr.AtomsNegated (.pos s p)
  /-- Alignment preserves `AtomsNegated`. -/
  | align {p : Expr N T} : p.AtomsNegated → Expr.AtomsNegated (.align p)

/-- `failExpr` is repetition-free. -/
theorem failExpr_repFree {N T : Type*} : (failExpr : Expr N T).RepFree :=
  .not .eps

/-- `failExpr` is alignment-free. -/
theorem failExpr_alignFree {N T : Type*} : (failExpr : Expr N T).AlignFree :=
  .not .eps

/-- `failExpr` is position-free. -/
theorem failExpr_posFree {N T : Type*} : (failExpr : Expr N T).PosFree :=
  .not .eps

/-- `failExpr` has all indentation relations in `ℜ⁺(ℕ)`. -/
theorem failExpr_allIndentRelPlus {N T : Type*} : (failExpr : Expr N T).AllIndentRelPlus :=
  .not .eps

/-- `failExpr` has all indentation and position relations in `ℜ⁺(ℕ)`. -/
theorem failExpr_allRelPlus {N T : Type*} : (failExpr : Expr N T).AllRelPlus :=
  .not .eps

/-- `failExpr` has all negations applied to atoms. -/
theorem failExpr_atomsNegated {N T : Type*} : (failExpr : Expr N T).AtomsNegated :=
  .not .eps .eps

/-- A grammar is repetition-free if every production and the start expression are
repetition-free. -/
def AdamsGrammar.RepFree {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).RepFree) ∧ g.start.RepFree

/-- Characterization of `AdamsGrammar.RepFree`. -/
theorem AdamsGrammar.repFree_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.RepFree ↔ (∀ x, (g.prod x).RepFree) ∧ g.start.RepFree :=
  Iff.rfl

/-- A grammar is alignment-free if every production and the start expression are alignment-free. -/
def AdamsGrammar.AlignFree {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).AlignFree) ∧ g.start.AlignFree

/-- Characterization of `AdamsGrammar.AlignFree`. -/
theorem AdamsGrammar.alignFree_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.AlignFree ↔ (∀ x, (g.prod x).AlignFree) ∧ g.start.AlignFree :=
  Iff.rfl

/-- A grammar is position-free if every production and the start expression are position-free. -/
def AdamsGrammar.PosFree {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).PosFree) ∧ g.start.PosFree

/-- Characterization of `AdamsGrammar.PosFree`. -/
theorem AdamsGrammar.posFree_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.PosFree ↔ (∀ x, (g.prod x).PosFree) ∧ g.start.PosFree :=
  Iff.rfl

/-- A grammar has position operators only directly on terminals. -/
def AdamsGrammar.PosOnlyOnTerm {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).PosOnlyOnTerm) ∧ g.start.PosOnlyOnTerm

/-- Characterization of `AdamsGrammar.PosOnlyOnTerm`. -/
theorem AdamsGrammar.posOnlyOnTerm_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.PosOnlyOnTerm ↔ (∀ x, (g.prod x).PosOnlyOnTerm) ∧ g.start.PosOnlyOnTerm :=
  Iff.rfl

/-- Every indentation relation in `g`'s productions lies in `ℜ⁺(ℕ)`. -/
def AdamsGrammar.AllIndentRelPlus {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  ∀ x, (g.prod x).AllIndentRelPlus

/-- Characterization of `AdamsGrammar.AllIndentRelPlus`. -/
theorem AdamsGrammar.allIndentRelPlus_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.AllIndentRelPlus ↔ ∀ x, (g.prod x).AllIndentRelPlus :=
  Iff.rfl

/-- Every indentation and position relation in `g`'s productions and start expression lies in
`ℜ⁺(ℕ)`. -/
def AdamsGrammar.AllRelPlus {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).AllRelPlus) ∧ g.start.AllRelPlus

/-- Characterization of `AdamsGrammar.AllRelPlus`. -/
theorem AdamsGrammar.allRelPlus_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.AllRelPlus ↔ (∀ x, (g.prod x).AllRelPlus) ∧ g.start.AllRelPlus :=
  Iff.rfl

/-- `AdamsGrammar.AllRelPlus` implies `AdamsGrammar.AllIndentRelPlus`. -/
theorem AdamsGrammar.AllRelPlus.toIndent {N T : Type*} {g : AdamsGrammar N T}
    (h : g.AllRelPlus) : g.AllIndentRelPlus :=
  fun x ↦ (h.1 x).toIndent

/-- Every negation in `g`'s productions and start expression is applied to an atom. -/
def AdamsGrammar.AtomsNegated {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).AtomsNegated) ∧ g.start.AtomsNegated

/-- Characterization of `AdamsGrammar.AtomsNegated`. -/
theorem AdamsGrammar.atomsNegated_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.AtomsNegated ↔ (∀ x, (g.prod x).AtomsNegated) ∧ g.start.AtomsNegated :=
  Iff.rfl

/-! ### Operation states and pointwise order (`main.tex:450-457, 587-593`) -/

/-- Operation state `(w, I, b) ∈ T* × ℘(ℕ) × 𝔹` of `PEG^>` parsing (`main.tex:450-456`), where
each token in `w` carries its terminal symbol and column number (`a^i`). -/
@[ext]
structure State (T : Type*) where
  /-- Remaining input string of column-annotated terminals. -/
  input : List (T × ℕ)
  /-- Current set of indentation baseline candidates. -/
  indents : Set ℕ
  /-- Current alignment flag (`true` means the next terminal must be aligned). -/
  aligned : Bool

/-- Pointwise partial order on `State T` (`main.tex:587-592`):
`s' ≤ s` (written `s ⩾ s'` in the paper) iff `s'.input <:+ s.input`, `s'.indents ⊆ s.indents`,
and `s'.aligned ≤ s.aligned` (i.e. `s'.aligned = true → s.aligned = true`). -/
instance instPartialOrderState (T : Type*) : PartialOrder (State T) where
  le s₁ s₂ := s₁.input <:+ s₂.input ∧ s₁.indents ⊆ s₂.indents ∧ (s₁.aligned ≤ s₂.aligned)
  le_refl s := ⟨List.suffix_refl s.input, Set.Subset.rfl, le_rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨h₁₂.1.trans h₂₃.1, h₁₂.2.1.trans h₂₃.2.1, le_trans h₁₂.2.2 h₂₃.2.2⟩
  le_antisymm s₁ s₂ h₁₂ h₂₁ := by
    ext1
    · obtain ⟨u, hu⟩ := h₁₂.1
      obtain ⟨v, hv⟩ := h₂₁.1
      have hlen : s₁.input.length = s₂.input.length := by
        have h1 : s₁.input.length ≤ s₂.input.length := by
          rw [← hu, List.length_append]; omega
        have h2 : s₂.input.length ≤ s₁.input.length := by
          rw [← hv, List.length_append]; omega
        omega
      have hu0 : u = [] := by
        have := congrArg List.length hu
        rw [List.length_append] at this
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hu0, List.nil_append] at hu
      exact hu
    · exact Set.Subset.antisymm h₁₂.2.1 h₂₁.2.1
    · exact le_antisymm h₁₂.2.2 h₂₁.2.2

/-- Characterization of `s₁ ≤ s₂` on `State T`. -/
theorem state_le_iff {T : Type*} {s₁ s₂ : State T} :
    s₁ ≤ s₂ ↔ s₁.input <:+ s₂.input ∧ s₁.indents ⊆ s₂.indents ∧ s₁.aligned ≤ s₂.aligned :=
  Iff.rfl

/-- Applying an alignment flag `b` to a parsing outcome (`main.tex:528-530`). -/
def alignOutcome {T : Type*} (b : Bool) : Option (State T) → Option (State T)
  | none => none
  | some s' => some ⟨s'.input, s'.indents, b && s'.aligned⟩

@[simp] theorem alignOutcome_none {T : Type*} (b : Bool) :
    alignOutcome (T := T) b none = none := by rfl

@[simp] theorem alignOutcome_some {T : Type*} (b : Bool) (s' : State T) :
    alignOutcome b (some s') = some ⟨s'.input, s'.indents, b && s'.aligned⟩ := by rfl

/-- Applying an outer indentation restriction `(I, r)` to a parsing outcome (`main.tex:516-519`). -/
def indentOutcome {T : Type*} (r : SetRel ℕ ℕ) (I : Set ℕ) :
    Option (State T) → Option (State T)
  | none => none
  | some s' => some ⟨s'.input, I ∩ r.image s'.indents, s'.aligned⟩

@[simp] theorem indentOutcome_none {T : Type*} (r : SetRel ℕ ℕ) (I : Set ℕ) :
    indentOutcome (T := T) r I none = none := by rfl

@[simp] theorem indentOutcome_some {T : Type*} (r : SetRel ℕ ℕ) (I : Set ℕ) (s' : State T) :
    indentOutcome r I (some s') = some ⟨s'.input, I ∩ r.image s'.indents, s'.aligned⟩ := by rfl

/-! ### Big-step parsing semantics (`main.tex:466-532`) -/

/-- Terminal match condition at token mode `t` and state `(w, I, b)` (`main.tex:468-478`):
`TermMatch t a s i w' I'` holds iff `s.input = (a, i) :: w'` and the column `i` satisfies the
alignment or token-mode constraint, yielding updated baseline candidate set `I'`. -/
def TermMatch {T : Type*} (t : SetRel ℕ ℕ) (a : T) (s : State T)
    (i : ℕ) (w' : List (T × ℕ)) (I' : Set ℕ) : Prop :=
  s.input = (a, i) :: w' ∧
    ((s.aligned = false ∧ i ∈ t.inv.image s.indents ∧ I' = s.indents ∩ t.image {i}) ∨
     (s.aligned = true ∧ i ∈ s.indents ∧ I' = {i}))

/-- Characterization of `TermMatch`. -/
theorem termMatch_iff {T : Type*} {t : SetRel ℕ ℕ} {a : T} {s : State T}
    {i : ℕ} {w' : List (T × ℕ)} {I' : Set ℕ} :
    TermMatch t a s i w' I' ↔
      s.input = (a, i) :: w' ∧
        ((s.aligned = false ∧ i ∈ t.inv.image s.indents ∧ I' = s.indents ∩ t.image {i}) ∨
         (s.aligned = true ∧ i ∈ s.indents ∧ I' = {i})) :=
  Iff.rfl

/-- Inductive big-step parsing relation `e, t ⊢_g s → o` of `PEG^>` (`main.tex:466-532`). -/
inductive Parse {N T : Type*} (g : AdamsGrammar N T) :
    Expr N T → SetRel ℕ ℕ → State T → Option (State T) → Prop
  /-- Clause 1: empty string `ε` always succeeds without changing state. -/
  | eps (t : SetRel ℕ ℕ) (s : State T) :
      Parse g .eps t s (some s)
  /-- Clause 2 (success): terminal `a` succeeds when `TermMatch t a s i w' I'`. -/
  | term_succ {t : SetRel ℕ ℕ} {a : T} {s : State T} {i : ℕ} {w' : List (T × ℕ)} {I' : Set ℕ}
      (h : TermMatch t a s i w' I') :
      Parse g (.term a) t s (some ⟨w', I', false⟩)
  /-- Clause 2 (failure): terminal `a` fails when no `i, w', I'` satisfy `TermMatch`. -/
  | term_fail {t : SetRel ℕ ℕ} {a : T} {s : State T}
      (h : ¬ ∃ i w' I', TermMatch t a s i w' I') :
      Parse g (.term a) t s none
  /-- Clause 3: non-terminal `X` delegates to its production `g.prod X`. -/
  | nonterm {x : N} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (h : Parse g (g.prod x) t s o) :
      Parse g (.nonterm x) t s o
  /-- Clause 4 (success of first operand): concatenation `p q`. -/
  | seq_succ {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T} {o : Option (State T)}
      (hp : Parse g p t s (some s')) (hq : Parse g q t s' o) :
      Parse g (.seq p q) t s o
  /-- Clause 4 (failure of first operand): concatenation `p q`. -/
  | seq_fail {p q : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : Parse g p t s none) :
      Parse g (.seq p q) t s none
  /-- Clause 5 (first branch succeeds): ordered choice `p / q`. -/
  | choice_left {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      (hp : Parse g p t s (some s')) :
      Parse g (.choice p q) t s (some s')
  /-- Clause 5 (first branch fails): ordered choice `p / q`. -/
  | choice_right {p q : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (hp : Parse g p t s none) (hq : Parse g q t s o) :
      Parse g (.choice p q) t s o
  /-- Clause 6 (body fails): negation `!p` succeeds with unchanged state. -/
  | not_succ {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : Parse g p t s none) :
      Parse g (.not p) t s (some s)
  /-- Clause 6 (body succeeds): negation `!p` fails. -/
  | not_fail {p : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      (hp : Parse g p t s (some s')) :
      Parse g (.not p) t s none
  /-- Clause 7 (body fails): repetition `p*` succeeds with unchanged state. -/
  | star_fail {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : Parse g p t s none) :
      Parse g (.star p) t s (some s)
  /-- Clause 7 (body succeeds): repetition `p*` continues parsing `p*`. -/
  | star_step {p : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T} {o : Option (State T)}
      (hp : Parse g p t s (some s')) (hr : Parse g (.star p) t s' o) :
      Parse g (.star p) t s o
  /-- Clause 8 (body succeeds): indentation `p^r`. -/
  | indent_succ {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w w' : List (T × ℕ)} {I I' : Set ℕ} {b b' : Bool}
      (hp : Parse g p t ⟨w, r.inv.image I, b⟩ (some ⟨w', I', b'⟩)) :
      Parse g (.indent r p) t ⟨w, I, b⟩ (some ⟨w', I ∩ r.image I', b'⟩)
  /-- Clause 8 (body fails): indentation `p^r`. -/
  | indent_fail {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w : List (T × ℕ)} {I : Set ℕ} {b : Bool}
      (hp : Parse g p t ⟨w, r.inv.image I, b⟩ none) :
      Parse g (.indent r p) t ⟨w, I, b⟩ none
  /-- Clause 9: token position `p_s`. -/
  | pos {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (hp : Parse g p r s o) :
      Parse g (.pos r p) t s o
  /-- Clause 10 (body succeeds): alignment `¦p¦`. -/
  | align_succ {p : Expr N T} {t : SetRel ℕ ℕ}
      {w w' : List (T × ℕ)} {I I' : Set ℕ} {b b' : Bool}
      (hp : Parse g p t ⟨w, I, true⟩ (some ⟨w', I', b'⟩)) :
      Parse g (.align p) t ⟨w, I, b⟩ (some ⟨w', I', b && b'⟩)
  /-- Clause 10 (body fails): alignment `¦p¦`. -/
  | align_fail {p : Expr N T} {t : SetRel ℕ ℕ}
      {w : List (T × ℕ)} {I : Set ℕ} {b : Bool}
      (hp : Parse g p t ⟨w, I, true⟩ none) :
      Parse g (.align p) t ⟨w, I, b⟩ none

/-- Height-indexed big-step parsing relation `ParseSized g n e t s o`, recording an upper bound
`n` on the derivation tree height for strong induction on derivation trees. -/
inductive ParseSized {N T : Type*} (g : AdamsGrammar N T) :
    ℕ → Expr N T → SetRel ℕ ℕ → State T → Option (State T) → Prop
  /-- Empty string `ε` at height `0`. -/
  | eps (t : SetRel ℕ ℕ) (s : State T) :
      ParseSized g 0 .eps t s (some s)
  /-- Terminal success at height `0`. -/
  | term_succ {t : SetRel ℕ ℕ} {a : T} {s : State T} {i : ℕ} {w' : List (T × ℕ)} {I' : Set ℕ}
      (h : TermMatch t a s i w' I') :
      ParseSized g 0 (.term a) t s (some ⟨w', I', false⟩)
  /-- Terminal failure at height `0`. -/
  | term_fail {t : SetRel ℕ ℕ} {a : T} {s : State T}
      (h : ¬ ∃ i w' I', TermMatch t a s i w' I') :
      ParseSized g 0 (.term a) t s none
  /-- Non-terminal step. -/
  | nonterm {n : ℕ} {x : N} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
      (h : ParseSized g n (g.prod x) t s o) :
      ParseSized g (n + 1) (.nonterm x) t s o
  /-- Concatenation success step. -/
  | seq_succ {n₁ n₂ : ℕ} {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T} {o : Option (State T)}
      (hp : ParseSized g n₁ p t s (some s')) (hq : ParseSized g n₂ q t s' o) :
      ParseSized g (max n₁ n₂ + 1) (.seq p q) t s o
  /-- Concatenation failure step. -/
  | seq_fail {n : ℕ} {p q : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : ParseSized g n p t s none) :
      ParseSized g (n + 1) (.seq p q) t s none
  /-- Choice left-success step. -/
  | choice_left {n : ℕ} {p q : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      (hp : ParseSized g n p t s (some s')) :
      ParseSized g (n + 1) (.choice p q) t s (some s')
  /-- Choice right step. -/
  | choice_right {n₁ n₂ : ℕ} {p q : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      {o : Option (State T)}
      (hp : ParseSized g n₁ p t s none) (hq : ParseSized g n₂ q t s o) :
      ParseSized g (max n₁ n₂ + 1) (.choice p q) t s o
  /-- Negation success step. -/
  | not_succ {n : ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : ParseSized g n p t s none) :
      ParseSized g (n + 1) (.not p) t s (some s)
  /-- Negation failure step. -/
  | not_fail {n : ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      (hp : ParseSized g n p t s (some s')) :
      ParseSized g (n + 1) (.not p) t s none
  /-- Repetition termination step. -/
  | star_fail {n : ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      (hp : ParseSized g n p t s none) :
      ParseSized g (n + 1) (.star p) t s (some s)
  /-- Repetition iteration step. -/
  | star_step {n₁ n₂ : ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s s' : State T}
      {o : Option (State T)}
      (hp : ParseSized g n₁ p t s (some s')) (hr : ParseSized g n₂ (.star p) t s' o) :
      ParseSized g (max n₁ n₂ + 1) (.star p) t s o
  /-- Indentation success step. -/
  | indent_succ {n : ℕ} {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w w' : List (T × ℕ)} {I I' : Set ℕ} {b b' : Bool}
      (hp : ParseSized g n p t ⟨w, r.inv.image I, b⟩ (some ⟨w', I', b'⟩)) :
      ParseSized g (n + 1) (.indent r p) t ⟨w, I, b⟩ (some ⟨w', I ∩ r.image I', b'⟩)
  /-- Indentation failure step. -/
  | indent_fail {n : ℕ} {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w : List (T × ℕ)} {I : Set ℕ} {b : Bool}
      (hp : ParseSized g n p t ⟨w, r.inv.image I, b⟩ none) :
      ParseSized g (n + 1) (.indent r p) t ⟨w, I, b⟩ none
  /-- Token position step. -/
  | pos {n : ℕ} {r : SetRel ℕ ℕ} {p : Expr N T} {t : SetRel ℕ ℕ} {s : State T}
      {o : Option (State T)}
      (hp : ParseSized g n p r s o) :
      ParseSized g (n + 1) (.pos r p) t s o
  /-- Alignment success step. -/
  | align_succ {n : ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w w' : List (T × ℕ)} {I I' : Set ℕ} {b b' : Bool}
      (hp : ParseSized g n p t ⟨w, I, true⟩ (some ⟨w', I', b'⟩)) :
      ParseSized g (n + 1) (.align p) t ⟨w, I, b⟩ (some ⟨w', I', b && b'⟩)
  /-- Alignment failure step. -/
  | align_fail {n : ℕ} {p : Expr N T} {t : SetRel ℕ ℕ}
      {w : List (T × ℕ)} {I : Set ℕ} {b : Bool}
      (hp : ParseSized g n p t ⟨w, I, true⟩ none) :
      ParseSized g (n + 1) (.align p) t ⟨w, I, b⟩ none

/-- Every height-indexed derivation yields a `Parse` derivation. -/
theorem ParseSized.toParse {N T : Type*} {g : AdamsGrammar N T} {n : ℕ}
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (h : ParseSized g n e t s o) : Parse g e t s o := by
  induction h with
  | eps => exact .eps _ _
  | term_succ h => exact .term_succ h
  | term_fail h => exact .term_fail h
  | nonterm _ ih => exact .nonterm ih
  | seq_succ _ _ ihp ihq => exact .seq_succ ihp ihq
  | seq_fail _ ih => exact .seq_fail ih
  | choice_left _ ih => exact .choice_left ih
  | choice_right _ _ ihp ihq => exact .choice_right ihp ihq
  | not_succ _ ih => exact .not_succ ih
  | not_fail _ ih => exact .not_fail ih
  | star_fail _ ih => exact .star_fail ih
  | star_step _ _ ihp ihr => exact .star_step ihp ihr
  | indent_succ _ ih => exact .indent_succ ih
  | indent_fail _ ih => exact .indent_fail ih
  | pos _ ih => exact .pos ih
  | align_succ _ ih => exact .align_succ ih
  | align_fail _ ih => exact .align_fail ih

/-- Every `Parse` derivation has some finite derivation height. -/
theorem Parse.exists_parseSized {N T : Type*} {g : AdamsGrammar N T}
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)}
    (h : Parse g e t s o) : ∃ n, ParseSized g n e t s o := by
  induction h with
  | eps => exact ⟨0, .eps _ _⟩
  | term_succ h => exact ⟨0, .term_succ h⟩
  | term_fail h => exact ⟨0, .term_fail h⟩
  | nonterm _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .nonterm hn⟩
  | seq_succ _ _ ihp ihq =>
    obtain ⟨n₁, h₁⟩ := ihp; obtain ⟨n₂, h₂⟩ := ihq; exact ⟨_, .seq_succ h₁ h₂⟩
  | seq_fail _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .seq_fail hn⟩
  | choice_left _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .choice_left hn⟩
  | choice_right _ _ ihp ihq =>
    obtain ⟨n₁, h₁⟩ := ihp; obtain ⟨n₂, h₂⟩ := ihq; exact ⟨_, .choice_right h₁ h₂⟩
  | not_succ _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .not_succ hn⟩
  | not_fail _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .not_fail hn⟩
  | star_fail _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .star_fail hn⟩
  | star_step _ _ ihp ihr =>
    obtain ⟨n₁, h₁⟩ := ihp; obtain ⟨n₂, h₂⟩ := ihr; exact ⟨_, .star_step h₁ h₂⟩
  | indent_succ _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .indent_succ hn⟩
  | indent_fail _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .indent_fail hn⟩
  | pos _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .pos hn⟩
  | align_succ _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .align_succ hn⟩
  | align_fail _ ih => obtain ⟨n, hn⟩ := ih; exact ⟨_, .align_fail hn⟩

/-- `Parse` holds iff `ParseSized` holds at some height `n`. -/
theorem parse_iff_exists_parseSized {N T : Type*} {g : AdamsGrammar N T}
    {e : Expr N T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g e t s o ↔ ∃ n, ParseSized g n e t s o :=
  ⟨Parse.exists_parseSized, fun ⟨_, hn⟩ ↦ hn.toParse⟩

/-- `failExpr` (`!ε`) always fails in any grammar, token mode, and state. -/
theorem parse_failExpr_iff {N T : Type*} {g : AdamsGrammar N T} {t : SetRel ℕ ℕ}
    {s : State T} {o : Option (State T)} :
    Parse g failExpr t s o ↔ o = none := by
  constructor
  · intro h
    cases h with
    | not_succ hp => cases hp
    | not_fail _ => rfl
  · rintro rfl
    exact .not_fail (.eps t s)

/-- `Parse` inversion for `ε`. -/
theorem parse_eps_iff {N T : Type*} {g : AdamsGrammar N T} {t : SetRel ℕ ℕ}
    {s : State T} {o : Option (State T)} :
    Parse g .eps t s o ↔ o = some s := by
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact .eps t s

/-- `Parse` inversion for non-terminals. -/
theorem parse_nonterm_iff {N T : Type*} {g : AdamsGrammar N T} {x : N} {t : SetRel ℕ ℕ}
    {s : State T} {o : Option (State T)} :
    Parse g (.nonterm x) t s o ↔ Parse g (g.prod x) t s o := by
  constructor
  · intro h; cases h with | nonterm hp => exact hp
  · exact .nonterm

/-- `Parse` inversion for concatenation `p q`. -/
theorem parse_seq_iff {N T : Type*} {g : AdamsGrammar N T} {p q : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g (.seq p q) t s o ↔
      (∃ s', Parse g p t s (some s') ∧ Parse g q t s' o) ∨
      (Parse g p t s none ∧ o = none) := by
  constructor
  · intro h
    cases h with
    | seq_succ hp hq => exact Or.inl ⟨_, hp, hq⟩
    | seq_fail hp => exact Or.inr ⟨hp, rfl⟩
  · rintro (⟨s', hp, hq⟩ | ⟨hp, rfl⟩)
    · exact .seq_succ hp hq
    · exact .seq_fail hp

/-- `Parse` inversion for ordered choice `p / q`. -/
theorem parse_choice_iff {N T : Type*} {g : AdamsGrammar N T} {p q : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g (.choice p q) t s o ↔
      (∃ s', Parse g p t s (some s') ∧ o = some s') ∨
      (Parse g p t s none ∧ Parse g q t s o) := by
  constructor
  · intro h
    cases h with
    | choice_left hp => exact Or.inl ⟨_, hp, rfl⟩
    | choice_right hp hq => exact Or.inr ⟨hp, hq⟩
  · rintro (⟨s', hp, rfl⟩ | ⟨hp, hq⟩)
    · exact .choice_left hp
    · exact .choice_right hp hq

/-- `Parse` inversion for negation `!p`. -/
theorem parse_not_iff {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g (.not p) t s o ↔
      (Parse g p t s none ∧ o = some s) ∨
      ((∃ s', Parse g p t s (some s')) ∧ o = none) := by
  constructor
  · intro h
    cases h with
    | not_succ hp => exact Or.inl ⟨hp, rfl⟩
    | not_fail hp => exact Or.inr ⟨⟨_, hp⟩, rfl⟩
  · rintro (⟨hp, rfl⟩ | ⟨⟨s', hp⟩, rfl⟩)
    · exact .not_succ hp
    · exact .not_fail hp

/-- `Parse` inversion for token position `p_r`. -/
theorem parse_pos_iff {N T : Type*} {g : AdamsGrammar N T} {r : SetRel ℕ ℕ} {p : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g (.pos r p) t s o ↔ Parse g p r s o := by
  constructor
  · intro h; cases h with | pos hp => exact hp
  · exact .pos

/-- `Parse` inversion for indentation `p^r`. -/
theorem parse_indent_iff {N T : Type*} {g : AdamsGrammar N T} {r : SetRel ℕ ℕ} {p : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g (.indent r p) t s o ↔
      ∃ o', Parse g p t ⟨s.input, r.inv.image s.indents, s.aligned⟩ o' ∧
        o = indentOutcome r s.indents o' := by
  rcases s with ⟨w, I, b⟩
  constructor
  · intro h
    cases h with
    | indent_succ hp => exact ⟨some _, hp, rfl⟩
    | indent_fail hp => exact ⟨none, hp, rfl⟩
  · rintro ⟨o', hp, rfl⟩
    cases o' with
    | none => exact .indent_fail hp
    | some s' => rcases s' with ⟨w', I', b'⟩; exact .indent_succ hp

/-- `Parse` inversion for alignment `¦p¦`. -/
theorem parse_align_iff {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T}
    {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g (.align p) t s o ↔
      ∃ o', Parse g p t ⟨s.input, s.indents, true⟩ o' ∧ o = alignOutcome s.aligned o' := by
  rcases s with ⟨w, I, b⟩
  constructor
  · intro h
    cases h with
    | align_succ hp => exact ⟨some _, hp, rfl⟩
    | align_fail hp => exact ⟨none, hp, rfl⟩
  · rintro ⟨o', hp, rfl⟩
    cases o' with
    | none => exact .align_fail hp
    | some s' => rcases s' with ⟨w', I', b'⟩; exact .align_succ hp

/-- Uniqueness of `TermMatch` results for a given token mode, terminal, and state. -/
theorem TermMatch.unique {T : Type*} {t : SetRel ℕ ℕ} {a : T} {s : State T}
    {i₁ i₂ : ℕ} {w₁ w₂ : List (T × ℕ)} {I₁ I₂ : Set ℕ}
    (h₁ : TermMatch t a s i₁ w₁ I₁) (h₂ : TermMatch t a s i₂ w₂ I₂) :
    i₁ = i₂ ∧ w₁ = w₂ ∧ I₁ = I₂ := by
  have hw : (a, i₁) :: w₁ = (a, i₂) :: w₂ := h₁.1.symm.trans h₂.1
  injection hw with hhd htl
  injection hhd with _ hi
  subst hi htl
  refine ⟨rfl, rfl, ?_⟩
  rcases h₁.2 with ⟨hb₁, _, hI₁⟩ | ⟨hb₁, _, hI₁⟩ <;>
    rcases h₂.2 with ⟨hb₂, _, hI₂⟩ | ⟨hb₂, _, hI₂⟩
  · rw [hI₁, hI₂]
  · rw [hb₁] at hb₂; cases hb₂
  · rw [hb₁] at hb₂; cases hb₂
  · rw [hI₁, hI₂]

/-- Conservative grammar extension preserves parsing semantics on embedded expressions
(`main.tex:1277-1278`). -/
theorem parse_mapNT_iff {N₁ N₂ T : Type*} (f : N₁ → N₂)
    (g₁ : AdamsGrammar N₁ T) (g₂ : AdamsGrammar N₂ T)
    (hprod : ∀ x, g₂.prod (f x) = (g₁.prod x).mapNT f)
    {e : Expr N₁ T} {t : SetRel ℕ ℕ} {s : State T} {o : Option (State T)} :
    Parse g₂ (e.mapNT f) t s o ↔ Parse g₁ e t s o := by
  constructor
  · intro h
    generalize heq : e.mapNT f = e₂ at h
    induction h generalizing e with
    | eps =>
      cases e <;> simp only [Expr.mapNT] at heq <;> cases heq
      exact .eps _ _
    | term_succ hm =>
      cases e <;> simp only [Expr.mapNT] at heq <;> cases heq
      exact .term_succ hm
    | term_fail hm =>
      cases e <;> simp only [Expr.mapNT] at heq <;> cases heq
      exact .term_fail hm
    | nonterm _ ih =>
      cases e with
      | nonterm x =>
        simp only [Expr.mapNT] at heq
        injection heq with hx
        subst hx
        exact .nonterm (ih (hprod x).symm)
      | eps | term _ | seq _ _ | choice _ _ | not _ | star _ | indent _ _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | seq_succ _ _ ihp ihq =>
      cases e with
      | seq p q =>
        simp only [Expr.mapNT] at heq
        injection heq with hp hq
        exact .seq_succ (ihp hp) (ihq hq)
      | eps | term _ | nonterm _ | choice _ _ | not _ | star _ | indent _ _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | seq_fail _ ihp =>
      cases e with
      | seq p q =>
        simp only [Expr.mapNT] at heq
        injection heq with hp _
        exact .seq_fail (ihp hp)
      | eps | term _ | nonterm _ | choice _ _ | not _ | star _ | indent _ _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | choice_left _ ihp =>
      cases e with
      | choice p q =>
        simp only [Expr.mapNT] at heq
        injection heq with hp _
        exact .choice_left (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | not _ | star _ | indent _ _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | choice_right _ _ ihp ihq =>
      cases e with
      | choice p q =>
        simp only [Expr.mapNT] at heq
        injection heq with hp hq
        exact .choice_right (ihp hp) (ihq hq)
      | eps | term _ | nonterm _ | seq _ _ | not _ | star _ | indent _ _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | not_succ _ ihp =>
      cases e with
      | not p =>
        simp only [Expr.mapNT] at heq
        injection heq with hp
        exact .not_succ (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | star _ | indent _ _ | pos _ _
      | align _ => simp only [Expr.mapNT] at heq; cases heq
    | not_fail _ ihp =>
      cases e with
      | not p =>
        simp only [Expr.mapNT] at heq
        injection heq with hp
        exact .not_fail (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | star _ | indent _ _ | pos _ _
      | align _ => simp only [Expr.mapNT] at heq; cases heq
    | star_fail _ ihp =>
      cases e with
      | star p =>
        simp only [Expr.mapNT] at heq
        injection heq with hp
        exact .star_fail (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | indent _ _ | pos _ _
      | align _ => simp only [Expr.mapNT] at heq; cases heq
    | star_step _ _ ihp ihr =>
      cases e with
      | star p =>
        simp only [Expr.mapNT] at heq
        injection heq with hp
        exact .star_step (ihp hp) (ihr (by simp only [Expr.mapNT, hp]))
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | indent _ _ | pos _ _
      | align _ => simp only [Expr.mapNT] at heq; cases heq
    | indent_succ _ ihp =>
      cases e with
      | indent r p =>
        simp only [Expr.mapNT] at heq
        injection heq with hr hp
        subst hr
        exact .indent_succ (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | star _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | indent_fail _ ihp =>
      cases e with
      | indent r p =>
        simp only [Expr.mapNT] at heq
        injection heq with hr hp
        subst hr
        exact .indent_fail (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | star _ | pos _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | pos _ ihp =>
      cases e with
      | pos r p =>
        simp only [Expr.mapNT] at heq
        injection heq with hr hp
        subst hr
        exact .pos (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | star _ | indent _ _ | align _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | align_succ _ ihp =>
      cases e with
      | align p =>
        simp only [Expr.mapNT] at heq
        injection heq with hp
        exact .align_succ (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | star _ | indent _ _ | pos _ _ =>
        simp only [Expr.mapNT] at heq; cases heq
    | align_fail _ ihp =>
      cases e with
      | align p =>
        simp only [Expr.mapNT] at heq
        injection heq with hp
        exact .align_fail (ihp hp)
      | eps | term _ | nonterm _ | seq _ _ | choice _ _ | not _ | star _ | indent _ _ | pos _ _ =>
        simp only [Expr.mapNT] at heq; cases heq
  · intro h
    induction h with
    | eps => exact .eps _ _
    | term_succ hm => exact .term_succ hm
    | term_fail hm => exact .term_fail hm
    | nonterm _ ih =>
      simp only [Expr.mapNT_nonterm]
      exact .nonterm (by rw [hprod]; exact ih)
    | seq_succ _ _ ihp ihq => exact .seq_succ ihp ihq
    | seq_fail _ ihp => exact .seq_fail ihp
    | choice_left _ ihp => exact .choice_left ihp
    | choice_right _ _ ihp ihq => exact .choice_right ihp ihq
    | not_succ _ ihp => exact .not_succ ihp
    | not_fail _ ihp => exact .not_fail ihp
    | star_fail _ ihp => exact .star_fail ihp
    | star_step _ _ ihp ihr => exact .star_step ihp ihr
    | indent_succ _ ihp => exact .indent_succ ihp
    | indent_fail _ ihp => exact .indent_fail ihp
    | pos _ ihp => exact .pos ihp
    | align_succ _ ihp => exact .align_succ ihp
    | align_fail _ ihp => exact .align_fail ihp

/-! ### Semantic equivalence, consumption classes, and disjoint choices (`main.tex:654-661`) -/

/-- Semantic equivalence `p ~_g q` (`main.tex:654-661`): `p` and `q` have identical parsing
outcomes for every token mode `t ∈ ℜ⁺(ℕ)` and every operation state `s` and outcome `o`. -/
def SemEquiv {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) : Prop :=
  ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ (s : State T) (o : Option (State T)),
    Parse g p t s o ↔ Parse g q t s o

/-- Characterization of `SemEquiv`. -/
theorem semEquiv_iff {N T : Type*} {g : AdamsGrammar N T} {p q : Expr N T} :
    SemEquiv g p q ↔
      ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ (s : State T) (o : Option (State T)),
        Parse g p t s o ↔ Parse g q t s o :=
  Iff.rfl

/-- Reflexivity of `SemEquiv`. -/
theorem SemEquiv.refl {N T : Type*} {g : AdamsGrammar N T} (p : Expr N T) :
    SemEquiv g p p :=
  fun _ _ _ _ ↦ Iff.rfl

/-- Symmetry of `SemEquiv`. -/
theorem SemEquiv.symm {N T : Type*} {g : AdamsGrammar N T} {p q : Expr N T}
    (h : SemEquiv g p q) : SemEquiv g q p :=
  fun t ht s o ↦ (h t ht s o).symm

/-- Transitivity of `SemEquiv`. -/
theorem SemEquiv.trans {N T : Type*} {g : AdamsGrammar N T} {p q r : Expr N T}
    (hpq : SemEquiv g p q) (hqr : SemEquiv g q r) : SemEquiv g p r :=
  fun t ht s o ↦ (hpq t ht s o).trans (hqr t ht s o)

/-- Congruence of `SemEquiv` under concatenation. -/
theorem SemEquiv.seq {N T : Type*} {g : AdamsGrammar N T} {p₁ p₂ q₁ q₂ : Expr N T}
    (hp : SemEquiv g p₁ p₂) (hq : SemEquiv g q₁ q₂) :
    SemEquiv g (.seq p₁ q₁) (.seq p₂ q₂) := by
  intro t ht s o
  simp only [parse_seq_iff, hp t ht, hq t ht]

/-- Congruence of `SemEquiv` under ordered choice. -/
theorem SemEquiv.choice {N T : Type*} {g : AdamsGrammar N T} {p₁ p₂ q₁ q₂ : Expr N T}
    (hp : SemEquiv g p₁ p₂) (hq : SemEquiv g q₁ q₂) :
    SemEquiv g (.choice p₁ q₁) (.choice p₂ q₂) := by
  intro t ht s o
  simp only [parse_choice_iff, hp t ht, hq t ht]

/-- Congruence of `SemEquiv` under negation. -/
theorem SemEquiv.not {N T : Type*} {g : AdamsGrammar N T} {p₁ p₂ : Expr N T}
    (hp : SemEquiv g p₁ p₂) : SemEquiv g (.not p₁) (.not p₂) := by
  intro t ht s o
  simp only [parse_not_iff, hp t ht]

/-- Congruence of `SemEquiv` under indentation. -/
theorem SemEquiv.indent {N T : Type*} {g : AdamsGrammar N T} {r : SetRel ℕ ℕ}
    {p₁ p₂ : Expr N T} (hp : SemEquiv g p₁ p₂) :
    SemEquiv g (.indent r p₁) (.indent r p₂) := by
  intro t ht s o
  simp only [parse_indent_iff, hp t ht]

/-- Congruence of `SemEquiv` under token position for `r ∈ ℜ⁺(ℕ)`. -/
theorem SemEquiv.pos {N T : Type*} {g : AdamsGrammar N T} {r : SetRel ℕ ℕ}
    (hr : IsRelPlus r) {p₁ p₂ : Expr N T} (hp : SemEquiv g p₁ p₂) :
    SemEquiv g (.pos r p₁) (.pos r p₂) := by
  intro t _ s o
  simp only [parse_pos_iff, hp r hr]

/-- Congruence of `SemEquiv` under alignment. -/
theorem SemEquiv.align {N T : Type*} {g : AdamsGrammar N T} {p₁ p₂ : Expr N T}
    (hp : SemEquiv g p₁ p₂) : SemEquiv g (.align p₁) (.align p₂) := by
  intro t ht s o
  simp only [parse_align_iff, hp t ht]

/-- Congruence of `SemEquiv` under repetition `p*`. -/
theorem SemEquiv.star {N T : Type*} {g : AdamsGrammar N T} {p₁ p₂ : Expr N T}
    (hp : SemEquiv g p₁ p₂) : SemEquiv g (.star p₁) (.star p₂) := by
  have hdir : ∀ {a b : Expr N T}, SemEquiv g a b →
      ∀ t, IsRelPlus t → ∀ s o, Parse g (.star a) t s o → Parse g (.star b) t s o := by
    intro a b hab t ht s o h
    generalize heq : Expr.star a = e at h
    induction h with
    | star_fail hpa =>
      injection heq with ha
      subst ha
      exact .star_fail ((hab _ ht _ _).mp hpa)
    | star_step hpa _ _ ihr =>
      injection heq with ha
      subst ha
      exact .star_step ((hab _ ht _ _).mp hpa) (ihr ht rfl)
    | eps | term_succ | term_fail | nonterm | seq_succ | seq_fail | choice_left
    | choice_right | not_succ | not_fail | indent_succ | indent_fail | pos
    | align_succ | align_fail => cases heq
  intro t ht s o
  exact ⟨hdir hp t ht s o, hdir hp.symm t ht s o⟩

/-- An expression `p` is zero-consuming in `g` if every successful parse under a token mode
`t ∈ ℜ⁺(ℕ)` leaves the state unchanged (`main.tex:828-829`). -/
def ZeroConsuming {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) : Prop :=
  ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ s s' : State T, Parse g p t s (some s') → s' = s

/-- Characterization of `ZeroConsuming`. -/
theorem zeroConsuming_iff {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T} :
    ZeroConsuming g p ↔
      ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ s s' : State T, Parse g p t s (some s') → s' = s :=
  Iff.rfl

/-- An expression `p` is strictly consuming in `g` if every successful parse under a token mode
`t ∈ ℜ⁺(ℕ)` strictly changes the state (`main.tex:831-832`). -/
def PosConsuming {N T : Type*} (g : AdamsGrammar N T) (p : Expr N T) : Prop :=
  ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ s s' : State T, Parse g p t s (some s') → s' ≠ s

/-- Characterization of `PosConsuming`. -/
theorem posConsuming_iff {N T : Type*} {g : AdamsGrammar N T} {p : Expr N T} :
    PosConsuming g p ↔
      ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ s s' : State T, Parse g p t s (some s') → s' ≠ s :=
  Iff.rfl

/-- A choice `p / q` is disjoint in `g` if `p` and `q` cannot both succeed in the same state and
token mode `t ∈ ℜ⁺(ℕ)` (`main.tex:1135-1137`). -/
def IsDisjointChoice {N T : Type*} (g : AdamsGrammar N T) (p q : Expr N T) : Prop :=
  ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ s s₁ s₂ : State T,
    Parse g p t s (some s₁) → Parse g q t s (some s₂) → False

/-- Characterization of `IsDisjointChoice`. -/
theorem isDisjointChoice_iff {N T : Type*} {g : AdamsGrammar N T} {p q : Expr N T} :
    IsDisjointChoice g p q ↔
      ∀ t : SetRel ℕ ℕ, IsRelPlus t → ∀ s s₁ s₂ : State T,
        Parse g p t s (some s₁) → Parse g q t s (some s₂) → False :=
  Iff.rfl

/-- All choice subexpressions of `e` are disjoint in `g`. -/
inductive Expr.DisjointChoices {N T : Type*} (g : AdamsGrammar N T) : Expr N T → Prop
  /-- `ε` has disjoint choices. -/
  | eps : Expr.DisjointChoices g .eps
  /-- Terminal `a` has disjoint choices. -/
  | term (a : T) : Expr.DisjointChoices g (.term a)
  /-- Non-terminal `X` has disjoint choices. -/
  | nonterm (x : N) : Expr.DisjointChoices g (.nonterm x)
  /-- Concatenation preserves `DisjointChoices`. -/
  | seq {p q : Expr N T} :
      p.DisjointChoices g → q.DisjointChoices g → Expr.DisjointChoices g (.seq p q)
  /-- Choice requires `IsDisjointChoice g p q` and recursive `DisjointChoices`. -/
  | choice {p q : Expr N T} :
      IsDisjointChoice g p q → p.DisjointChoices g → q.DisjointChoices g →
        Expr.DisjointChoices g (.choice p q)
  /-- Negation preserves `DisjointChoices`. -/
  | not {p : Expr N T} : p.DisjointChoices g → Expr.DisjointChoices g (.not p)
  /-- Repetition preserves `DisjointChoices`. -/
  | star {p : Expr N T} : p.DisjointChoices g → Expr.DisjointChoices g (.star p)
  /-- Indentation preserves `DisjointChoices`. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} :
      p.DisjointChoices g → Expr.DisjointChoices g (.indent r p)
  /-- Token position preserves `DisjointChoices`. -/
  | pos (s : SetRel ℕ ℕ) {p : Expr N T} :
      p.DisjointChoices g → Expr.DisjointChoices g (.pos s p)
  /-- Alignment preserves `DisjointChoices`. -/
  | align {p : Expr N T} : p.DisjointChoices g → Expr.DisjointChoices g (.align p)

/-- All choice subexpressions in `g`'s productions and start expression are disjoint in `g`. -/
def AdamsGrammar.DisjointChoices {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).DisjointChoices g) ∧ g.start.DisjointChoices g

/-- Characterization of `AdamsGrammar.DisjointChoices`. -/
theorem AdamsGrammar.disjointChoices_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.DisjointChoices ↔ (∀ x, (g.prod x).DisjointChoices g) ∧ g.start.DisjointChoices g :=
  Iff.rfl

/-- An expression `e` has split concatenations in `g` iff for every concatenation `p q` occurring
in `e`, the left operand `p` is either zero-consuming or strictly consuming in `g`
(`main.tex:818-835, 1240-1250`). -/
inductive Expr.SplitConcat {N T : Type*} (g : AdamsGrammar N T) : Expr N T → Prop
  /-- `ε` has split concatenations. -/
  | eps : Expr.SplitConcat g .eps
  /-- Terminal `a` has split concatenations. -/
  | term (a : T) : Expr.SplitConcat g (.term a)
  /-- Non-terminal `X` has split concatenations. -/
  | nonterm (x : N) : Expr.SplitConcat g (.nonterm x)
  /-- Concatenation `p q` requires `ZeroConsuming g p ∨ PosConsuming g p`. -/
  | seq {p q : Expr N T} :
      (ZeroConsuming g p ∨ PosConsuming g p) →
      p.SplitConcat g → q.SplitConcat g → Expr.SplitConcat g (.seq p q)
  /-- Choice preserves `SplitConcat`. -/
  | choice {p q : Expr N T} :
      p.SplitConcat g → q.SplitConcat g → Expr.SplitConcat g (.choice p q)
  /-- Negation preserves `SplitConcat`. -/
  | not {p : Expr N T} : p.SplitConcat g → Expr.SplitConcat g (.not p)
  /-- Repetition preserves `SplitConcat`. -/
  | star {p : Expr N T} : p.SplitConcat g → Expr.SplitConcat g (.star p)
  /-- Indentation preserves `SplitConcat`. -/
  | indent (r : SetRel ℕ ℕ) {p : Expr N T} : p.SplitConcat g → Expr.SplitConcat g (.indent r p)
  /-- Token position preserves `SplitConcat`. -/
  | pos (s : SetRel ℕ ℕ) {p : Expr N T} : p.SplitConcat g → Expr.SplitConcat g (.pos s p)
  /-- Alignment preserves `SplitConcat`. -/
  | align {p : Expr N T} : p.SplitConcat g → Expr.SplitConcat g (.align p)

/-- A grammar `g` has split concatenations iff every production and start expression has split
concatenations in `g`. -/
def AdamsGrammar.SplitConcat {N T : Type*} (g : AdamsGrammar N T) : Prop :=
  (∀ x, (g.prod x).SplitConcat g) ∧ g.start.SplitConcat g

/-- Characterization of `AdamsGrammar.SplitConcat`. -/
theorem AdamsGrammar.splitConcat_iff {N T : Type*} {g : AdamsGrammar N T} :
    g.SplitConcat ↔ (∀ x, (g.prod x).SplitConcat g) ∧ g.start.SplitConcat g :=
  Iff.rfl

/-- `failExpr` has split concatenations in any grammar. -/
theorem failExpr_splitConcat {N T : Type*} (g : AdamsGrammar N T) :
    (failExpr : Expr N T).SplitConcat g :=
  .not .eps

end Papers.arxiv_1706_06497

end
