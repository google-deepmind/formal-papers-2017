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

public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.ModelTheory.Syntax
public import Mathlib.Logic.Relation
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith

/-!
# Many-Sorted Algebras, Terms, Contexts, Ordered Trees, and Circuits

Formalizes the algebraic and graph-theoretic preliminaries of Ganardi and Lohrey,
*A universal tree balancing theorem* (`arXiv:1704.08705`, Sections 2.1–2.3, 5, and 6.1):

* Many-sorted signatures, many-sorted algebras, ranked alphabets, terms `T(Σ)`, contexts `C(Σ)`,
  context substitution/composition, and unary linear term functions `t^𝒜 : A → A`.
* The two-sorted free term-and-context algebra `𝒜(Σ)` (Section 5, Definition 5.1) and the derived
  two-sorted algebra `ℱ(𝒜)` of elements and linear term functions (Section 5, Definition 5.3).
* Boolean-multiplexer extensions `(ℬ, 𝒜)` (Section 6.1).
* `k`-ordered graphs, dags, rooted trees (with ancestor relation and depth-first left-to-right
  order), and many-sorted circuits with optional copy gates and bottom-up evaluation.
-/

public section

namespace Papers.arxiv_1704_08705

/-! ### Section 2.1: Many-sorted signatures, algebras, terms, and contexts -/

/-- A finite `S`-sorted signature: finitely many function symbols, each with input sorts and an
output sort. -/
structure SortedSignature (S : Type*) [Fintype S] [DecidableEq S] where
  /-- The finite type of function symbols. -/
  Op : Type*
  /-- Finiteness of the set of function symbols. -/
  [fintypeOp : Fintype Op]
  /-- Decidable equality on function symbols. -/
  [decEqOp : DecidableEq Op]
  /-- The rank (arity) of each function symbol. -/
  arity : Op → ℕ
  /-- The sort of each argument position of a function symbol. -/
  argSort : (f : Op) → Fin (arity f) → S
  /-- The output sort of a function symbol. -/
  outSort : Op → S

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) : Fintype σ.Op :=
  σ.fintypeOp

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) : DecidableEq σ.Op :=
  σ.decEqOp

namespace SortedSignature

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- The maximal rank of a function symbol in an `S`-sorted signature. -/
@[expose] def maxRank (σ : SortedSignature S) : ℕ :=
  Finset.univ.sup σ.arity

/-- Every function symbol has arity at most `Σ.maxRank`. -/
theorem arity_le_maxRank (σ : SortedSignature S) (f : σ.Op) : σ.arity f ≤ σ.maxRank :=
  Finset.le_sup (f := σ.arity) (Finset.mem_univ f)

end SortedSignature

/-- An `S`-sorted algebra over an `S`-sorted signature `Σ`, with non-empty carrier sets `Carrier s`
and interpretations `evalOp f` of every function symbol. -/
structure SortedAlgebra {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) where
  /-- The `S`-sorted domain family. -/
  Carrier : S → Type*
  /-- Every sort has a non-empty carrier. -/
  [nonemptyCarrier : ∀ s, Nonempty (Carrier s)]
  /-- Interpretation of each function symbol. -/
  evalOp : (f : σ.Op) → ((i : Fin (σ.arity f)) → Carrier (σ.argSort f i)) → Carrier (σ.outSort f)

instance {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (𝒜 : SortedAlgebra σ) (s : S) : Nonempty (𝒜.Carrier s) :=
  𝒜.nonemptyCarrier s

/-- A homomorphism between two `S`-sorted algebras over the same signature `Σ`. -/
structure SortedAlgebraHom {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (𝒜 ℬ : SortedAlgebra σ) where
  /-- The family of maps on each sort. -/
  toFun : ∀ s, 𝒜.Carrier s → ℬ.Carrier s
  /-- Preservation of every operation. -/
  map_op : ∀ (f : σ.Op) (args : (i : Fin (σ.arity f)) → 𝒜.Carrier (σ.argSort f i)),
    toFun (σ.outSort f) (𝒜.evalOp f args) = ℬ.evalOp f (fun i => toFun (σ.argSort f i) (args i))

/-- Inductively defined `S`-sorted terms over a many-sorted signature `Σ`. -/
inductive SortedTerm {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    S → Type _ where
  /-- Application of a function symbol `f` to well-sorted subterms. -/
  | app (f : σ.Op) (args : (i : Fin (σ.arity f)) → SortedTerm σ (σ.argSort f i)) :
      SortedTerm σ (σ.outSort f)

namespace SortedTerm

variable {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}

/-- Number of nodes (function symbol occurrences) in a sorted term. -/
@[expose] def size : {s : S} → SortedTerm σ s → ℕ
  | _, .app _ args => 1 + ∑ i, (args i).size

/-- Height (longest root-to-leaf path length in edges) of a sorted term. -/
@[expose] def depth : {s : S} → SortedTerm σ s → ℕ
  | _, .app f args =>
      if σ.arity f = 0 then 0 else 1 + Finset.univ.sup fun i => (args i).depth

/-- Value of a sorted term in a many-sorted algebra `𝒜`. -/
@[expose] def eval (𝒜 : SortedAlgebra σ) : {s : S} → SortedTerm σ s → 𝒜.Carrier s
  | _, .app f args => 𝒜.evalOp f fun i => (args i).eval 𝒜

theorem size_app (f : σ.Op) (args : (i : Fin (σ.arity f)) → SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).size = 1 + ∑ i, (args i).size := by rfl

theorem depth_app (f : σ.Op) (args : (i : Fin (σ.arity f)) → SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).depth =
      if σ.arity f = 0 then 0 else 1 + Finset.univ.sup fun i => (args i).depth := by rfl

theorem eval_app (𝒜 : SortedAlgebra σ) (f : σ.Op)
    (args : (i : Fin (σ.arity f)) → SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).eval 𝒜 = 𝒜.evalOp f fun i => (args i).eval 𝒜 := by rfl

/-- Every sorted term has size at least `1`. -/
theorem size_pos {s : S} (t : SortedTerm σ s) : 0 < t.size := by
  cases t
  simp only [size]
  omega

/-- Evaluation of sorted terms commutes with homomorphisms. -/
theorem map_eval {𝒜 ℬ : SortedAlgebra σ} (h : SortedAlgebraHom 𝒜 ℬ) :
    ∀ {s : S} (t : SortedTerm σ s), h.toFun s (t.eval 𝒜) = t.eval ℬ
  | _, .app f args => by
      simp only [eval, h.map_op]
      congr 1
      funext i
      exact map_eval h (args i)

end SortedTerm

/-- A finite ranked alphabet (a single-sorted signature). -/
structure RankedAlphabet where
  /-- The finite type of function symbols. -/
  Sym : Type*
  /-- Finiteness of `Sym`. -/
  [fintypeSym : Fintype Sym]
  /-- Decidable equality on `Sym`. -/
  [decEqSym : DecidableEq Sym]
  /-- The rank (arity) of each symbol. -/
  rank : Sym → ℕ

instance (σ : RankedAlphabet) : Fintype σ.Sym := σ.fintypeSym

instance (σ : RankedAlphabet) : DecidableEq σ.Sym := σ.decEqSym

namespace RankedAlphabet

/-- The maximal rank of a symbol in a ranked alphabet. -/
@[expose] def maxRank (σ : RankedAlphabet) : ℕ :=
  Finset.univ.sup σ.rank

/-- Every symbol has rank at most `Σ.maxRank`. -/
theorem rank_le_maxRank (σ : RankedAlphabet) (f : σ.Sym) : σ.rank f ≤ σ.maxRank :=
  Finset.le_sup (f := σ.rank) (Finset.mem_univ f)

/-- View a ranked alphabet as a single-sorted (`Unit`-sorted) signature. -/
@[expose] def toSortedSignature (σ : RankedAlphabet) : SortedSignature Unit where
  Op := σ.Sym
  arity := σ.rank
  argSort _ _ := ()
  outSort _ := ()

end RankedAlphabet

/-- A single-sorted algebra over a ranked alphabet `Σ`. -/
structure Algebra (σ : RankedAlphabet) where
  /-- The non-empty carrier set `A`. -/
  Carrier : Type*
  /-- Non-emptiness of `Carrier`. -/
  [nonemptyCarrier : Nonempty Carrier]
  /-- Interpretation `f^𝒜 : A^r → A` of each symbol `f` of rank `r`. -/
  evalSym : (f : σ.Sym) → (Fin (σ.rank f) → Carrier) → Carrier

instance {σ : RankedAlphabet} (𝒜 : Algebra σ) : Nonempty 𝒜.Carrier := 𝒜.nonemptyCarrier

/-- Terms `T(Σ)` over a ranked alphabet `Σ`. -/
inductive Term (σ : RankedAlphabet) : Type _ where
  /-- Application `f(t₁, …, tᵣ)`. -/
  | node (f : σ.Sym) (args : Fin (σ.rank f) → Term σ) : Term σ

namespace Term

variable {σ : RankedAlphabet}

/-- Number of nodes `|t|` of a term `t ∈ T(Σ)`. -/
@[expose] def size : Term σ → ℕ
  | .node _ args => 1 + ∑ i, (args i).size

/-- Depth (maximal edge-length of a root-to-leaf path) of a term `t ∈ T(Σ)`. -/
@[expose] def depth : Term σ → ℕ
  | .node f args =>
      if σ.rank f = 0 then 0 else 1 + Finset.univ.sup fun i => (args i).depth

/-- Value `t^𝒜 ∈ A` of a term `t ∈ T(Σ)` in an algebra `𝒜` over `Σ`. -/
@[expose] def eval (𝒜 : Algebra σ) : Term σ → 𝒜.Carrier
  | .node f args => 𝒜.evalSym f fun i => (args i).eval 𝒜

theorem size_node (f : σ.Sym) (args : Fin (σ.rank f) → Term σ) :
    (Term.node f args).size = 1 + ∑ i, (args i).size := by rfl

theorem eval_node (𝒜 : Algebra σ) (f : σ.Sym) (args : Fin (σ.rank f) → Term σ) :
    (Term.node f args).eval 𝒜 = 𝒜.evalSym f fun i => (args i).eval 𝒜 := by rfl

/-- Every term has positive size. -/
theorem size_pos (t : Term σ) : 0 < t.size := by
  cases t
  simp only [size]
  omega

/-- Decidable equality on terms over a ranked alphabet. -/
instance decidableEq : DecidableEq (Term σ)
  | .node f args, .node g args' =>
    if h : f = g then by
      subst h
      let inst (i : Fin (σ.rank f)) : Decidable (args i = args' i) := decidableEq (args i) (args' i)
      exact decidable_of_iff (∀ i, args i = args' i) (by simp [funext_iff])
    else isFalse fun heq => by cases heq; exact h rfl

end Term

/-- Contexts `C(Σ)` (terms over `Σ` with a single distinguished parameter leaf `x`). -/
inductive Context (σ : RankedAlphabet) : Type _ where
  /-- The trivial context consisting solely of the parameter leaf `x`. -/
  | hole : Context σ
  /-- A symbol `f` applied to a subcontext at argument index `idx` and terms at all other
  indices. -/
  | node (f : σ.Sym) (idx : Fin (σ.rank f))
      (sub : Context σ)
      (others : {j : Fin (σ.rank f) // j ≠ idx} → Term σ) : Context σ

namespace Context

variable {σ : RankedAlphabet}

/-- Replace the unique hole `x` of a context `s ∈ C(Σ)` by a term `t ∈ T(Σ)`, yielding `s(t)`. -/
@[expose] def substTerm : Context σ → Term σ → Term σ
  | .hole, t => t
  | .node f idx sub others, t =>
      .node f fun j => if h : j = idx then sub.substTerm t else others ⟨j, h⟩

/-- Compose two contexts `s, c ∈ C(Σ)` by replacing the hole of `s` by `c`, yielding `s(c)`. -/
@[expose] def comp : Context σ → Context σ → Context σ
  | .hole, c => c
  | .node f idx sub others, c => .node f idx (sub.comp c) others

/-- The linear term function `c^𝒜 : A → A` induced by a context `c ∈ C(Σ)` over `𝒜`. -/
@[expose] def eval (𝒜 : Algebra σ) : Context σ → 𝒜.Carrier → 𝒜.Carrier
  | .hole, a => a
  | .node f idx sub others, a =>
      𝒜.evalSym f fun j =>
        if h : j = idx then sub.eval 𝒜 a else (others ⟨j, h⟩).eval 𝒜

/-- Number of `Σ`-nodes (excluding the hole) in a context. -/
@[expose] def size : Context σ → ℕ
  | .hole => 0
  | .node _ _ sub others => 1 + sub.size + ∑ j, (others j).size

/-- Context `hole` acts as the identity on terms. -/
@[simp] theorem substTerm_hole (t : Term σ) : (Context.hole : Context σ).substTerm t = t := rfl

theorem substTerm_node (f : σ.Sym) (idx : Fin (σ.rank f)) (sub : Context σ)
    (others : {j : Fin (σ.rank f) // j ≠ idx} → Term σ) (t : Term σ) :
    (Context.node f idx sub others).substTerm t =
      .node f fun j => if h : j = idx then sub.substTerm t else others ⟨j, h⟩ := by rfl

/-- Context `hole` is a left identity for composition. -/
@[simp] theorem comp_hole_left (c : Context σ) : (Context.hole : Context σ).comp c = c := rfl

theorem comp_node (f : σ.Sym) (idx : Fin (σ.rank f)) (sub : Context σ)
    (others : {j : Fin (σ.rank f) // j ≠ idx} → Term σ) (c : Context σ) :
    (Context.node f idx sub others).comp c = .node f idx (sub.comp c) others := by rfl

/-- Context `hole` is a right identity for composition. -/
@[simp] theorem comp_hole_right (c : Context σ) : c.comp Context.hole = c := by
  induction c with
  | hole => rfl
  | node f idx sub others ih => simp [comp, ih]

/-- Context composition is associative. -/
theorem comp_assoc (c₁ c₂ c₃ : Context σ) : (c₁.comp c₂).comp c₃ = c₁.comp (c₂.comp c₃) := by
  induction c₁ with
  | hole => rfl
  | node f idx sub others ih => simp [comp, ih]

/-- Substituting a term into a composite context agrees with iterated substitution. -/
theorem substTerm_comp (c₁ c₂ : Context σ) (t : Term σ) :
    (c₁.comp c₂).substTerm t = c₁.substTerm (c₂.substTerm t) := by
  induction c₁ with
  | hole => rfl
  | node f idx sub others ih =>
      simp only [comp, substTerm]
      congr 1
      funext j
      split_ifs <;> simp [ih]

/-- Evaluating `c(t)` applies the linear term function `c^𝒜` to `t^𝒜`. -/
theorem eval_substTerm (𝒜 : Algebra σ) (c : Context σ) (t : Term σ) :
    (c.substTerm t).eval 𝒜 = c.eval 𝒜 (t.eval 𝒜) := by
  induction c with
  | hole => rfl
  | node f idx sub others ih =>
      simp only [substTerm, Term.eval, eval]
      congr 1
      funext j
      split_ifs
      · exact ih
      · rfl

/-- Evaluating a composite context `c₁(c₂)` is function composition `c₁^𝒜 ∘ c₂^𝒜`. -/
theorem eval_comp (𝒜 : Algebra σ) (c₁ c₂ : Context σ) (a : 𝒜.Carrier) :
    (c₁.comp c₂).eval 𝒜 a = c₁.eval 𝒜 (c₂.eval 𝒜 a) := by
  induction c₁ with
  | hole => rfl
  | node f idx sub others ih =>
      simp only [comp, eval]
      congr 1
      funext j
      split_ifs
      · exact ih
      · rfl

/-- Size is additive under `substTerm`. -/
theorem size_substTerm (c : Context σ) (t : Term σ) :
    (c.substTerm t).size = c.size + t.size := by
  induction c with
  | hole => simp [substTerm, size]
  | node f idx sub others ih =>
      simp only [substTerm, Term.size, size]
      have hsum :
          (∑ j : Fin (σ.rank f),
              (if h : j = idx then sub.substTerm t else others ⟨j, h⟩).size) =
            (sub.substTerm t).size + ∑ j : {j : Fin (σ.rank f) // j ≠ idx}, (others j).size := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ idx)]
        simp only [dite_true]
        congr 1
        refine Finset.sum_bij (fun j hj => ⟨j, (Finset.mem_erase.mp hj).1⟩)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => congrArg Subtype.val h)
          (fun b _ => ⟨b.1, Finset.mem_erase.mpr ⟨b.2, Finset.mem_univ _⟩, rfl⟩)
          (fun j hj => by simp [(Finset.mem_erase.mp hj).1])
      rw [hsum, ih]
      omega

/-- Every `Context Σ` is inhabited by `hole`. -/
instance : Inhabited (Context σ) := ⟨.hole⟩

end Context

/-! ### Section 5 (Definitions 5.1 & 5.3): The two-sorted algebras `𝒜(Σ)` and `ℱ(𝒜)` -/

/-- The two sorts of the term-and-context algebras `𝒜(Σ)` and `ℱ(𝒜)`. -/
inductive TslpSort : Type where
  /-- The sort of terms `T(Σ)` (resp. algebra elements `A`). -/
  | term : TslpSort
  /-- The sort of contexts `C(Σ)` (resp. linear term functions `𝒜[x]`). -/
  | ctx : TslpSort
  deriving DecidableEq

instance : Fintype TslpSort where
  elems := {.term, .ctx}
  complete := fun | .term => by simp | .ctx => by simp

/-- Operations of the two-sorted signature of `𝒜(Σ)` and `ℱ(𝒜)`:
* `termOp f : term^r → term` for `f ∈ Σ` of rank `r`,
* `ctxOp f i : term^(r-1) → ctx` for `f ∈ Σ` of rank `r ≥ 1` and `i : Fin r`,
* `sub : ctx × term → term`,
* `comp : ctx × ctx → ctx`. -/
inductive TslpOp (σ : RankedAlphabet) : Type _ where
  /-- Original symbol `f : T^r → T`. -/
  | termOp (f : σ.Sym) : TslpOp σ
  /-- Context-forming symbol `f̂ᵢ : T^(r-1) → C` with hole at position `idx`. -/
  | ctxOp (f : σ.Sym) (idx : Fin (σ.rank f)) : TslpOp σ
  /-- Substitution `sub : C × T → T`. -/
  | sub : TslpOp σ
  /-- Context composition `∘ : C × C → C`. -/
  | comp : TslpOp σ
  deriving DecidableEq

instance (σ : RankedAlphabet) : Fintype (TslpOp σ) :=
  let e : TslpOp σ ≃ σ.Sym ⊕ (Σ f : σ.Sym, Fin (σ.rank f)) ⊕ Unit ⊕ Unit :=
    { toFun := fun
        | .termOp f => .inl f
        | .ctxOp f i => .inr (.inl ⟨f, i⟩)
        | .sub => .inr (.inr (.inl ()))
        | .comp => .inr (.inr (.inr ()))
      invFun := fun
        | .inl f => .termOp f
        | .inr (.inl ⟨f, i⟩) => .ctxOp f i
        | .inr (.inr (.inl ())) => .sub
        | .inr (.inr (.inr ())) => .comp
      left_inv := fun | .termOp _ => rfl | .ctxOp _ _ => rfl | .sub => rfl | .comp => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr (.inl ())) => rfl
        | .inr (.inr (.inr ())) => rfl }
  Fintype.ofEquiv _ e.symm

/-- The two-sorted signature underlying both `𝒜(Σ)` and `ℱ(𝒜)`. -/
@[expose] def tslpSignature (σ : RankedAlphabet) : SortedSignature TslpSort where
  Op := TslpOp σ
  arity := fun
    | .termOp f => σ.rank f
    | .ctxOp f _ => σ.rank f - 1
    | .sub => 2
    | .comp => 2
  argSort := fun
    | .termOp _, _ => .term
    | .ctxOp _ _, _ => .term
    | .sub, i => if i.val = 0 then .ctx else .term
    | .comp, _ => .ctx
  outSort := fun
    | .termOp _ => .term
    | .ctxOp _ _ => .ctx
    | .sub => .term
    | .comp => .ctx

theorem tslpSignature_arity_termOp (σ : RankedAlphabet) (f : σ.Sym) :
    (tslpSignature σ).arity (.termOp f) = σ.rank f := by rfl

theorem tslpSignature_arity_ctxOp (σ : RankedAlphabet) (f : σ.Sym) (idx : Fin (σ.rank f)) :
    (tslpSignature σ).arity (.ctxOp f idx) = σ.rank f - 1 := by rfl

theorem tslpSignature_arity_sub (σ : RankedAlphabet) :
    (tslpSignature σ).arity .sub = 2 := by rfl

theorem tslpSignature_arity_comp (σ : RankedAlphabet) :
    (tslpSignature σ).arity .comp = 2 := by rfl

theorem tslpSignature_argSort_termOp (σ : RankedAlphabet) (f : σ.Sym)
    (i : Fin ((tslpSignature σ).arity (.termOp f))) :
    (tslpSignature σ).argSort (.termOp f) i = .term := by rfl

theorem tslpSignature_argSort_ctxOp (σ : RankedAlphabet) (f : σ.Sym) (idx : Fin (σ.rank f))
    (i : Fin ((tslpSignature σ).arity (.ctxOp f idx))) :
    (tslpSignature σ).argSort (.ctxOp f idx) i = .term := by rfl

theorem tslpSignature_argSort_sub (σ : RankedAlphabet) (i : Fin ((tslpSignature σ).arity .sub)) :
    (tslpSignature σ).argSort .sub i = if i.val = 0 then .ctx else .term := by rfl

theorem tslpSignature_argSort_comp (σ : RankedAlphabet) (i : Fin ((tslpSignature σ).arity .comp)) :
    (tslpSignature σ).argSort .comp i = .ctx := by rfl

theorem tslpSignature_outSort_termOp (σ : RankedAlphabet) (f : σ.Sym) :
    (tslpSignature σ).outSort (.termOp f) = .term := by rfl

theorem tslpSignature_outSort_ctxOp (σ : RankedAlphabet) (f : σ.Sym) (idx : Fin (σ.rank f)) :
    (tslpSignature σ).outSort (.ctxOp f idx) = .ctx := by rfl

theorem tslpSignature_outSort_sub (σ : RankedAlphabet) :
    (tslpSignature σ).outSort .sub = .term := by rfl

theorem tslpSignature_outSort_comp (σ : RankedAlphabet) :
    (tslpSignature σ).outSort .comp = .ctx := by rfl

/-- Map an index `j ≠ idx` in `Fin r` to its compressed index in `Fin (r - 1)`. -/
@[expose] def eraseIdx {r : ℕ} (idx : Fin r) (j : Fin r) (hj : j ≠ idx) : Fin (r - 1) :=
  if h : j.val < idx.val then
    ⟨j.val, by omega⟩
  else
    ⟨j.val - 1, by
      have hne : j.val ≠ idx.val := fun heq => hj (Fin.ext heq)
      omega⟩

theorem eraseIdx_val_of_lt {r : ℕ} {idx j : Fin r} (hj : j ≠ idx) (h : j.val < idx.val) :
    (eraseIdx idx j hj).val = j.val := by
  simp [eraseIdx, h]

theorem eraseIdx_val_of_gt {r : ℕ} {idx j : Fin r} (hj : j ≠ idx) (h : idx.val < j.val) :
    (eraseIdx idx j hj).val = j.val - 1 := by
  simp [eraseIdx, Nat.not_lt.mpr (Nat.le_of_lt h)]

/-- Definition 5.1: The two-sorted free term-and-context algebra `𝒜(Σ)` with sorts `T(Σ)` and
`C(Σ)`. -/
@[expose] def freeTermContextAlgebra (σ : RankedAlphabet) [Nonempty (Term σ)] :
    SortedAlgebra (tslpSignature σ) where
  Carrier := fun
    | .term => Term σ
    | .ctx => Context σ
  nonemptyCarrier := fun
    | .term => inferInstance
    | .ctx => ⟨.hole⟩
  evalOp := fun
    | .termOp f, args => .node f args
    | .ctxOp f idx, args =>
        .node f idx .hole fun j => args (eraseIdx idx j.1 j.2)
    | .sub, args => (args ⟨0, Nat.zero_lt_two⟩).substTerm (args ⟨1, Nat.one_lt_two⟩)
    | .comp, args => (args ⟨0, Nat.zero_lt_two⟩).comp (args ⟨1, Nat.one_lt_two⟩)

theorem freeTermContextAlgebra_evalOp_termOp (σ : RankedAlphabet) [Nonempty (Term σ)] (f : σ.Sym)
    (args : (i : Fin ((tslpSignature σ).arity (.termOp f))) →
      (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort (.termOp f) i)) :
    (freeTermContextAlgebra σ).evalOp (.termOp f) args = .node f args := by rfl

theorem freeTermContextAlgebra_evalOp_ctxOp (σ : RankedAlphabet) [Nonempty (Term σ)] (f : σ.Sym)
    (idx : Fin (σ.rank f))
    (args : (i : Fin ((tslpSignature σ).arity (.ctxOp f idx))) →
      (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort (.ctxOp f idx) i)) :
    (freeTermContextAlgebra σ).evalOp (.ctxOp f idx) args =
      .node f idx .hole fun j => args (eraseIdx idx j.1 j.2) := by rfl

theorem freeTermContextAlgebra_evalOp_sub (σ : RankedAlphabet) [Nonempty (Term σ)]
    (args : (i : Fin ((tslpSignature σ).arity .sub)) →
      (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort .sub i)) :
    (freeTermContextAlgebra σ).evalOp .sub args =
      (args ⟨0, Nat.zero_lt_two⟩).substTerm (args ⟨1, Nat.one_lt_two⟩) := by rfl

theorem freeTermContextAlgebra_evalOp_comp (σ : RankedAlphabet) [Nonempty (Term σ)]
    (args : (i : Fin ((tslpSignature σ).arity .comp)) →
      (freeTermContextAlgebra σ).Carrier ((tslpSignature σ).argSort .comp i)) :
    (freeTermContextAlgebra σ).evalOp .comp args =
      (args ⟨0, Nat.zero_lt_two⟩).comp (args ⟨1, Nat.one_lt_two⟩) := by rfl

/-- The set `𝒜[x]` of unary linear term functions `t^𝒜 : A → A` (for `t ∈ C(Σ)`). -/
@[ext] structure LinearTermFunc {σ : RankedAlphabet} (𝒜 : Algebra σ) where
  /-- The underlying unary function on the carrier of `𝒜`. -/
  toFun : 𝒜.Carrier → 𝒜.Carrier
  /-- Witness that `toFun` is realized by a context `c ∈ C(Σ)`. -/
  exists_context : ∃ c : Context σ, c.eval 𝒜 = toFun

namespace LinearTermFunc

variable {σ : RankedAlphabet} {𝒜 : Algebra σ}

/-- The identity linear term function, realized by `Context.hole`. -/
@[expose] def id (𝒜 : Algebra σ) : LinearTermFunc 𝒜 where
  toFun := _root_.id
  exists_context := ⟨.hole, rfl⟩

/-- The linear term function of a context `c ∈ C(Σ)`. -/
@[expose] def ofContext (𝒜 : Algebra σ) (c : Context σ) : LinearTermFunc 𝒜 where
  toFun := c.eval 𝒜
  exists_context := ⟨c, rfl⟩

/-- Composition of two linear term functions is again a linear term function. -/
@[expose] def comp (p q : LinearTermFunc 𝒜) : LinearTermFunc 𝒜 where
  toFun := p.toFun ∘ q.toFun
  exists_context := by
    obtain ⟨c₁, hc₁⟩ := p.exists_context
    obtain ⟨c₂, hc₂⟩ := q.exists_context
    refine ⟨c₁.comp c₂, funext fun a => ?_⟩
    rw [Context.eval_comp, hc₁, hc₂]
    rfl

/-- Applying `f^𝒜` with a hole at `idx` and fixed arguments `args` yields a linear term function
provided `Term Σ` is nonempty (or on terms/elements when `𝒜` is generated, wait: for an arbitrary
algebra `𝒜`, `f^𝒜(a₁, …, x, …, aᵣ)` uses parameters from `A`! See Definition 5.3). -/
instance : Nonempty (LinearTermFunc 𝒜) := ⟨id 𝒜⟩

end LinearTermFunc

/-- Generalized linear term functions `𝒜[x]` allowing arbitrary carrier elements from `A` in the
non-hole argument slots, matching Definition 5.3 (`f̂ᵢ : A^(r-1) → 𝒜[x]`). -/
inductive AlgebraLinearFunc {σ : RankedAlphabet} (𝒜 : Algebra σ) :
    (𝒜.Carrier → 𝒜.Carrier) → Prop where
  /-- The identity function `x ↦ x`. -/
  | id : AlgebraLinearFunc 𝒜 _root_.id
  /-- One-step context `x ↦ f^𝒜(a₁, …, x, …, aᵣ)` with `aⱼ ∈ A`. -/
  | single (f : σ.Sym) (idx : Fin (σ.rank f))
      (others : {j : Fin (σ.rank f) // j ≠ idx} → 𝒜.Carrier) :
      AlgebraLinearFunc 𝒜 fun a =>
        𝒜.evalSym f fun j => if h : j = idx then a else others ⟨j, h⟩
  /-- Closure under composition. -/
  | comp {p q : 𝒜.Carrier → 𝒜.Carrier} :
      AlgebraLinearFunc 𝒜 p → AlgebraLinearFunc 𝒜 q → AlgebraLinearFunc 𝒜 (p ∘ q)

/-- The carrier `𝒜[x]` of Definition 5.3: unary linear term functions over `𝒜` (allowing carrier
parameters from `A`, closed under `f̂ᵢ` and composition). -/
@[ext] structure LinearFuncElem {σ : RankedAlphabet} (𝒜 : Algebra σ) where
  /-- The underlying unary mapping `A → A`. -/
  toFun : 𝒜.Carrier → 𝒜.Carrier
  /-- Proof that `toFun` is a linear term function over `𝒜`. -/
  isLinear : AlgebraLinearFunc 𝒜 toFun

namespace LinearFuncElem

variable {σ : RankedAlphabet} {𝒜 : Algebra σ}

/-- The identity linear function `x ↦ x`. -/
@[expose] def id (𝒜 : Algebra σ) : LinearFuncElem 𝒜 :=
  ⟨_root_.id, .id⟩

/-- Every context `c ∈ C(Σ)` evaluates to an element of `LinearFuncElem 𝒜`. -/
theorem isLinear_context_eval (𝒜 : Algebra σ) (c : Context σ) :
    AlgebraLinearFunc 𝒜 (c.eval 𝒜) := by
  induction c with
  | hole => exact .id
  | node f idx sub others ih =>
      have h1 :
          AlgebraLinearFunc 𝒜 fun a =>
            𝒜.evalSym f fun j => if h : j = idx then a else (others ⟨j, h⟩).eval 𝒜 :=
        .single f idx (fun j => (others j).eval 𝒜)
      have heq :
          (Context.node f idx sub others).eval 𝒜 =
            (fun a => 𝒜.evalSym f fun j =>
              if h : j = idx then a else (others ⟨j, h⟩).eval 𝒜) ∘ sub.eval 𝒜 := by
        funext a
        rfl
      rw [heq]
      exact .comp h1 ih

/-- Embed a context `c ∈ C(Σ)` into `LinearFuncElem 𝒜`. -/
@[expose] def ofContext (𝒜 : Algebra σ) (c : Context σ) : LinearFuncElem 𝒜 :=
  ⟨c.eval 𝒜, isLinear_context_eval 𝒜 c⟩

instance : Nonempty (LinearFuncElem 𝒜) := ⟨id 𝒜⟩

end LinearFuncElem

/-- Definition 5.3: For an algebra `𝒜` over `Σ`, the two-sorted algebra `ℱ(𝒜)` extends `𝒜` by
the sort `𝒜[x]` (`LinearFuncElem 𝒜`) with operations `f^𝒜`, `f̂ᵢ`, `sub`, and `∘`. -/
@[expose] def linearFuncAlgebra {σ : RankedAlphabet} (𝒜 : Algebra σ) :
    SortedAlgebra (tslpSignature σ) where
  Carrier := fun
    | .term => 𝒜.Carrier
    | .ctx => LinearFuncElem 𝒜
  nonemptyCarrier := fun
    | .term => inferInstance
    | .ctx => inferInstance
  evalOp := fun
    | .termOp f, args => 𝒜.evalSym f args
    | .ctxOp f idx, args =>
        ⟨fun a => 𝒜.evalSym f fun j =>
            if h : j = idx then a else args (eraseIdx idx j h),
         .single f idx fun j => args (eraseIdx idx j.1 j.2)⟩
    | .sub, args => (args ⟨0, Nat.zero_lt_two⟩).toFun (args ⟨1, Nat.one_lt_two⟩)
    | .comp, args =>
        ⟨(args ⟨0, Nat.zero_lt_two⟩).toFun ∘ (args ⟨1, Nat.one_lt_two⟩).toFun,
         .comp (args ⟨0, Nat.zero_lt_two⟩).isLinear (args ⟨1, Nat.one_lt_two⟩).isLinear⟩

/-- Canonical evaluation homomorphism `𝒜(Σ) → ℱ(𝒜)` mapping terms to their values in `𝒜` and
contexts to their induced linear term functions. -/
@[expose] def tslpEvalHom {σ : RankedAlphabet} (𝒜 : Algebra σ) [Nonempty (Term σ)] :
    SortedAlgebraHom (freeTermContextAlgebra σ) (linearFuncAlgebra 𝒜) where
  toFun := fun
    | .term, t => t.eval 𝒜
    | .ctx, c => LinearFuncElem.ofContext 𝒜 c
  map_op := fun f args => by
    cases f with
    | termOp g => rfl
    | ctxOp g idx =>
        apply LinearFuncElem.ext
        funext a
        simp only [freeTermContextAlgebra, linearFuncAlgebra, LinearFuncElem.ofContext]
        rfl
    | sub =>
        exact Context.eval_substTerm 𝒜 (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩)
    | comp =>
        apply LinearFuncElem.ext
        funext a
        exact Context.eval_comp 𝒜 (args ⟨0, Nat.zero_lt_two⟩) (args ⟨1, Nat.one_lt_two⟩) a

/-! ### Section 6.1: Boolean-multiplexer extension `(ℬ, 𝒜)` -/

/-- Operations of the Boolean-multiplexer extension `(ℬ, 𝒜)` of an `S`-sorted algebra `𝒜`. -/
inductive BoolExtOp {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) : Type _ where
  /-- An original operation from `Σ`. -/
  | algOp (f : σ.Op) : BoolExtOp σ
  /-- Boolean constant (`false` or `true`). -/
  | bConst (b : Bool) : BoolExtOp σ
  /-- Boolean negation `¬`. -/
  | bNot : BoolExtOp σ
  /-- Boolean conjunction `∧`. -/
  | bAnd : BoolExtOp σ
  /-- Boolean disjunction `∨`. -/
  | bOr : BoolExtOp σ
  /-- Multiplexer `mp_s : {0, 1} × A_s × A_s → A_s` with `mp_s(b, d₀, d₁) = d_b`. -/
  | mux (s : S) : BoolExtOp σ

/-- Equivalence encoding `BoolExtOp σ` as a finite sum for `DecidableEq` and `Fintype`. -/
def boolExtOpEquiv {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    BoolExtOp σ ≃ σ.Op ⊕ Bool ⊕ Fin 3 ⊕ S where
  toFun := fun
    | .algOp f => .inl f
    | .bConst b => .inr (.inl b)
    | .bNot => .inr (.inr (.inl 0))
    | .bAnd => .inr (.inr (.inl 1))
    | .bOr => .inr (.inr (.inl 2))
    | .mux s => .inr (.inr (.inr s))
  invFun := fun
    | .inl f => .algOp f
    | .inr (.inl b) => .bConst b
    | .inr (.inr (.inl 0)) => .bNot
    | .inr (.inr (.inl 1)) => .bAnd
    | .inr (.inr (.inl 2)) => .bOr
    | .inr (.inr (.inr s)) => .mux s
  left_inv := fun
    | .algOp _ => rfl | .bConst _ => rfl | .bNot => rfl
    | .bAnd => rfl | .bOr => rfl | .mux _ => rfl
  right_inv := fun
    | .inl _ => rfl
    | .inr (.inl _) => rfl
    | .inr (.inr (.inl 0)) => rfl
    | .inr (.inr (.inl 1)) => rfl
    | .inr (.inr (.inl 2)) => rfl
    | .inr (.inr (.inr _)) => rfl

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    DecidableEq (BoolExtOp σ) :=
  (boolExtOpEquiv σ).decidableEq

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    Fintype (BoolExtOp σ) :=
  Fintype.ofEquiv _ (boolExtOpEquiv σ).symm

/-- The `(Option S)`-sorted signature of `(ℬ, 𝒜)` (`none` = Boolean sort, `some s` = sort `s`). -/
@[expose] def boolExtSignature {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : SortedSignature (Option S) where
  Op := BoolExtOp σ
  arity := fun
    | .algOp f => σ.arity f
    | .bConst _ => 0
    | .bNot => 1
    | .bAnd => 2
    | .bOr => 2
    | .mux _ => 3
  argSort := fun
    | .algOp f, i => some (σ.argSort f i)
    | .bConst _, i => i.elim0
    | .bNot, _ => none
    | .bAnd, _ => none
    | .bOr, _ => none
    | .mux s, i => if i.val = 0 then none else some s
  outSort := fun
    | .algOp f => some (σ.outSort f)
    | .bConst _ => none
    | .bNot => none
    | .bAnd => none
    | .bOr => none
    | .mux s => some s

theorem boolExtSignature_arity_algOp {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (f : σ.Op) : (boolExtSignature σ).arity (.algOp f) = σ.arity f := by rfl
theorem boolExtSignature_arity_bConst {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (b : Bool) : (boolExtSignature σ).arity (.bConst b) = 0 := by rfl
theorem boolExtSignature_arity_bNot {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : (boolExtSignature σ).arity .bNot = 1 := by rfl
theorem boolExtSignature_arity_bAnd {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : (boolExtSignature σ).arity .bAnd = 2 := by rfl
theorem boolExtSignature_arity_bOr {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : (boolExtSignature σ).arity .bOr = 2 := by rfl
theorem boolExtSignature_arity_mux {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (s : S) : (boolExtSignature σ).arity (.mux s) = 3 := by rfl
theorem boolExtSignature_argSort_algOp {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (f : σ.Op) (i : Fin ((boolExtSignature σ).arity (.algOp f))) :
    (boolExtSignature σ).argSort (.algOp f) i = some (σ.argSort f i) := by rfl
theorem boolExtSignature_argSort_bNot {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (i : Fin ((boolExtSignature σ).arity .bNot)) :
    (boolExtSignature σ).argSort .bNot i = none := by rfl
theorem boolExtSignature_argSort_bAnd {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (i : Fin ((boolExtSignature σ).arity .bAnd)) :
    (boolExtSignature σ).argSort .bAnd i = none := by rfl
theorem boolExtSignature_argSort_bOr {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (i : Fin ((boolExtSignature σ).arity .bOr)) :
    (boolExtSignature σ).argSort .bOr i = none := by rfl
theorem boolExtSignature_argSort_mux {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (s : S) (i : Fin ((boolExtSignature σ).arity (.mux s))) :
    (boolExtSignature σ).argSort (.mux s) i = if i.val = 0 then none else some s := by rfl
theorem boolExtSignature_outSort_algOp {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (f : σ.Op) :
    (boolExtSignature σ).outSort (.algOp f) = some (σ.outSort f) := by rfl
theorem boolExtSignature_outSort_bConst {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (b : Bool) : (boolExtSignature σ).outSort (.bConst b) = none := by rfl
theorem boolExtSignature_outSort_bNot {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : (boolExtSignature σ).outSort .bNot = none := by rfl
theorem boolExtSignature_outSort_bAnd {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : (boolExtSignature σ).outSort .bAnd = none := by rfl
theorem boolExtSignature_outSort_bOr {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : (boolExtSignature σ).outSort .bOr = none := by rfl
theorem boolExtSignature_outSort_mux {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) (s : S) : (boolExtSignature σ).outSort (.mux s) = some s := by rfl

/-- The extended algebra `(ℬ, 𝒜)` (Section 6.1). -/
@[expose] def boolExtAlgebra {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}
    (𝒜 : SortedAlgebra σ) : SortedAlgebra (boolExtSignature σ) where
  Carrier := fun
    | none => Bool
    | some s => 𝒜.Carrier s
  nonemptyCarrier := fun
    | none => ⟨false⟩
    | some s => 𝒜.nonemptyCarrier s
  evalOp := fun
    | .algOp f, args => 𝒜.evalOp f args
    | .bConst b, _ => b
    | .bNot, args => !(args ⟨0, Nat.zero_lt_one⟩)
    | .bAnd, args => (args ⟨0, Nat.zero_lt_two⟩) && (args ⟨1, Nat.one_lt_two⟩)
    | .bOr, args => (args ⟨0, Nat.zero_lt_two⟩) || (args ⟨1, Nat.one_lt_two⟩)
    | .mux _, args =>
        cond (args ⟨0, Nat.zero_lt_succ 2⟩) (args ⟨2, Nat.lt_succ_self 2⟩)
          (args ⟨1, Nat.succ_lt_succ Nat.zero_lt_two⟩)

/-! ### Section 2.2: `k`-ordered graphs, dags, and trees -/

/-- Relation symbols for a `k`-ordered graph with node label alphabet `A`: binary edge relations
`E₁, …, Eₖ` and unary label predicates `Pₐ` (`a ∈ A`). -/
inductive GraphRel (k : ℕ) (A : Type*) : ℕ → Type _ where
  /-- The `i`-th binary edge relation `Eᵢ`. -/
  | edge (i : Fin k) : GraphRel k A 2
  /-- The unary node-label relation `Pₐ`. -/
  | label (a : A) : GraphRel k A 1
  deriving DecidableEq

/-- First-order relational vocabulary of `k`-ordered graphs with label alphabet `A`. -/
@[expose] def graphLanguage (k : ℕ) (A : Type*) : FirstOrder.Language where
  Functions _ := Empty
  Relations := GraphRel k A

instance (k : ℕ) (A : Type*) (n : ℕ) : IsEmpty ((graphLanguage k A).Functions n) :=
  inferInstanceAs (IsEmpty Empty)

instance (k : ℕ) (A : Type*) : (graphLanguage k A).IsRelational := fun _ => inferInstance

/-- Relation symbols for the ancestor representation of a `k`-ordered tree: `E₁, …, Eₖ`, `Pₐ`,
and the binary ancestor relation `⪯`. -/
inductive TreeAncRel (k : ℕ) (A : Type*) : ℕ → Type _ where
  /-- The `i`-th binary edge relation `Eᵢ`. -/
  | edge (i : Fin k) : TreeAncRel k A 2
  /-- The unary node-label relation `Pₐ`. -/
  | label (a : A) : TreeAncRel k A 1
  /-- The binary ancestor relation `u ⪯ v`. -/
  | anc : TreeAncRel k A 2
  deriving DecidableEq

/-- First-order relational vocabulary of `k`-ordered trees in ancestor representation. -/
@[expose] def treeAncLanguage (k : ℕ) (A : Type*) : FirstOrder.Language where
  Functions _ := Empty
  Relations := TreeAncRel k A

instance (k : ℕ) (A : Type*) (n : ℕ) : IsEmpty ((treeAncLanguage k A).Functions n) :=
  inferInstanceAs (IsEmpty Empty)

instance (k : ℕ) (A : Type*) : (treeAncLanguage k A).IsRelational := fun _ => inferInstance

/-- A `k`-ordered graph on `Fin n` (`n > 0`): each node `u` has at most one `i`-th successor
`succ u i : Option (Fin n)`, and carries a set of labels `label u a`. -/
@[ext] structure KOrderedGraph (k : ℕ) (A : Type*) (n : ℕ) where
  /-- Non-emptiness of the vertex set. -/
  size_pos : 0 < n
  /-- Partial `i`-th successor map (`succ u i = some v` iff `(u, v) ∈ Eᵢ`). -/
  succ : Fin n → Fin k → Option (Fin n)
  /-- Unary label predicates `Pₐ(u)`. -/
  label : Fin n → A → Prop

namespace KOrderedGraph

variable {k n : ℕ} {A : Type*}

/-- Underlying edge relation `∃ i, succ u i = some v`. -/
@[expose] def Edge (G : KOrderedGraph k A n) (u v : Fin n) : Prop :=
  ∃ i : Fin k, G.succ u i = some v

theorem edge_iff (G : KOrderedGraph k A n) (u v : Fin n) :
    G.Edge u v ↔ ∃ i : Fin k, G.succ u i = some v := by rfl

/-- Follow an address string `ρ ∈ (Fin k)*` from a starting node `u`. -/
@[expose] def follow (G : KOrderedGraph k A n) : Fin n → List (Fin k) → Option (Fin n)
  | u, [] => some u
  | u, d :: ρ => match G.succ u d with
      | none => none
      | some v => G.follow v ρ

/-- Following the empty address string returns the starting node. -/
@[simp] theorem follow_nil (G : KOrderedGraph k A n) (u : Fin n) : G.follow u [] = some u := rfl

theorem follow_cons (G : KOrderedGraph k A n) (u : Fin n) (d : Fin k) (ρ : List (Fin k)) :
    G.follow u (d :: ρ) = match G.succ u d with | none => none | some v => G.follow v ρ := by rfl

theorem follow_cons_some (G : KOrderedGraph k A n) {u v : Fin n} {d : Fin k}
    (h : G.succ u d = some v) (ρ : List (Fin k)) :
    G.follow u (d :: ρ) = G.follow v ρ := by
  simp only [follow, h]

theorem follow_cons_none (G : KOrderedGraph k A n) {u : Fin n} {d : Fin k}
    (h : G.succ u d = none) (ρ : List (Fin k)) :
    G.follow u (d :: ρ) = none := by
  simp only [follow, h]

theorem follow_singleton (G : KOrderedGraph k A n) (u : Fin n) (d : Fin k) :
    G.follow u [d] = G.succ u d := by
  simp only [follow]
  cases G.succ u d <;> rfl

/-- Following a concatenated address string composes `follow`. -/
theorem follow_append (G : KOrderedGraph k A n) (u : Fin n) (ρ₁ ρ₂ : List (Fin k)) :
    G.follow u (ρ₁ ++ ρ₂) = (G.follow u ρ₁).bind (fun v => G.follow v ρ₂) := by
  induction ρ₁ generalizing u with
  | nil => rfl
  | cons d ρ₁ ih =>
      simp only [List.cons_append, follow]
      cases G.succ u d with
      | none => rfl
      | some v => exact ih v

/-- View a `k`-ordered graph as a first-order `graphLanguage k A`-structure on `Fin n`. -/
@[instance_reducible, expose]
def toStructure (G : KOrderedGraph k A n) : (graphLanguage k A).Structure (Fin n) where
  funMap f := f.elim
  RelMap := fun {r} R xs => match r, R with
    | _, .edge i => G.succ (xs 0) i = some (xs 1)
    | _, .label a => G.label (xs 0) a

/-- Acyclicity of a `k`-ordered graph (defining a `k`-ordered dag): no non-empty directed cycle. -/
@[expose] def IsAcyclic (G : KOrderedGraph k A n) : Prop :=
  ∀ u : Fin n, ¬ Relation.TransGen G.Edge u u

/-- Every acyclic `k`-ordered graph admits a topological height/depth bound on directed paths. -/
theorem isAcyclic_iff_wf (G : KOrderedGraph k A n) :
    G.IsAcyclic ↔ WellFounded (fun v u => G.Edge u v) := by
  classical
  constructor
  · intro hacyc
    have hlt : ∀ u v, Relation.TransGen G.Edge u v →
        (Finset.univ.filter fun w => Relation.TransGen G.Edge v w).card <
          (Finset.univ.filter fun w => Relation.TransGen G.Edge u w).card := by
      intro u v huv
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun w hw => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
        exact Relation.TransGen.trans huv hw
      · have hv : v ∈ Finset.univ.filter fun w => Relation.TransGen G.Edge u w := by
          simp [huv]
        rw [← heq] at hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        exact hacyc v hv
    exact Subrelation.wf (fun {v u} h => hlt u v (Relation.TransGen.single h))
      (InvImage.wf (fun u => (Finset.univ.filter fun w => Relation.TransGen G.Edge u w).card)
        Nat.lt_wfRel.wf)
  · intro hwf u hu
    have hrev : ∀ v, Relation.TransGen G.Edge u v →
        Relation.TransGen (fun a b => G.Edge b a) v u := by
      intro v huv
      induction huv with
      | single h => exact Relation.TransGen.single h
      | tail _ h ih => exact Relation.TransGen.head h ih
    exact hwf.transGen.irrefl.irrefl u (hrev u hu)

/-- Maximum edge-length of a directed path starting at `u` in an acyclic `k`-ordered graph. -/
noncomputable def nodeDepth (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (u : Fin n) : ℕ :=
  (G.isAcyclic_iff_wf.mp hG).fix
    (fun u rec => Finset.univ.sup fun i : Fin k =>
      match h : G.succ u i with
      | none => 0
      | some v => 1 + rec v ⟨i, h⟩) u

/-- Unfolding equation for `nodeDepth`. -/
theorem nodeDepth_eq (G : KOrderedGraph k A n) (hG : G.IsAcyclic) (u : Fin n) :
    G.nodeDepth hG u =
      Finset.univ.sup fun i : Fin k =>
        match G.succ u i with
        | none => 0
        | some v => 1 + G.nodeDepth hG v := by
  unfold nodeDepth
  rw [WellFounded.fix_eq]
  congr 1
  funext i
  split
  · rename_i h; simp [h]
  · rename_i v h; simp [h]

/-- If `v` is a child of `u`, then `nodeDepth v < nodeDepth u`. -/
theorem nodeDepth_lt_of_succ (G : KOrderedGraph k A n) (hG : G.IsAcyclic)
    {u v : Fin n} {i : Fin k} (h : G.succ u i = some v) :
    G.nodeDepth hG v < G.nodeDepth hG u := by
  have hle : 1 + G.nodeDepth hG v ≤ G.nodeDepth hG u := by
    rw [G.nodeDepth_eq hG u]
    have hsup := Finset.le_sup (f := fun j : Fin k =>
      match G.succ u j with | none => 0 | some w => 1 + G.nodeDepth hG w) (Finset.mem_univ i)
    simpa only [h] using hsup
  exact Nat.lt_of_succ_le (by rw [Nat.succ_eq_add_one, Nat.add_comm]; exact hle)

/-- Maximal path length (depth) of an acyclic `k`-ordered graph. -/
noncomputable def dagDepth (G : KOrderedGraph k A n) (hG : G.IsAcyclic) : ℕ :=
  Finset.univ.sup (G.nodeDepth hG)

/-- `dagDepth` is the supremum of `nodeDepth` over all nodes. -/
theorem dagDepth_eq_sup (G : KOrderedGraph k A n) (hG : G.IsAcyclic) :
    G.dagDepth hG = Finset.univ.sup (G.nodeDepth hG) := by rfl

/-- Any valid path from `u` has length at most `nodeDepth u`. -/
theorem length_le_nodeDepth_of_follow (G : KOrderedGraph k A n) (hG : G.IsAcyclic)
    {u v : Fin n} {ρ : List (Fin k)} (h : G.follow u ρ = some v) :
    ρ.length ≤ G.nodeDepth hG u := by
  induction ρ generalizing u with
  | nil => simp
  | cons d ρ ih =>
      simp only [follow] at h
      cases hs : G.succ u d with
      | none => simp [hs] at h
      | some w =>
          rw [hs] at h
          have h1 := ih h
          have h2 := G.nodeDepth_lt_of_succ hG hs
          simp only [List.length_cons]
          omega

/-- Any valid path in an acyclic `k`-ordered graph has length at most `dagDepth`. -/
theorem length_le_dagDepth_of_follow (G : KOrderedGraph k A n) (hG : G.IsAcyclic)
    {u v : Fin n} {ρ : List (Fin k)} (h : G.follow u ρ = some v) :
    ρ.length ≤ G.dagDepth hG :=
  (G.length_le_nodeDepth_of_follow hG h).trans
    (Finset.le_sup (f := G.nodeDepth hG) (Finset.mem_univ u))

end KOrderedGraph

/-- A `k`-ordered rooted tree on `Fin n` (`n > 0`): an acyclic `k`-ordered graph with a unique
root from which every node is reachable, pairwise disjoint edge relations `Eᵢ`, and every non-root
node having a unique parent. -/
@[ext] structure KOrderedTree (k : ℕ) (A : Type*) (n : ℕ) extends KOrderedGraph k A n where
  /-- The root node of the tree. -/
  root : Fin n
  /-- The graph is acyclic. -/
  acyclic : toKOrderedGraph.IsAcyclic
  /-- The edge relations `E₁, …, Eₖ` are pairwise disjoint. -/
  edge_disjoint : ∀ u i j v, succ u i = some v → succ u j = some v → i = j
  /-- The root has no parent. -/
  root_no_parent : ∀ u i, succ u i ≠ some root
  /-- Every non-root node has a unique parent. -/
  unique_parent : ∀ v, v ≠ root → ∃! u, toKOrderedGraph.Edge u v

namespace KOrderedTree

variable {k n : ℕ} {A : Type*}

/-- The ancestor relation `u ⪯_T v` (reflexive-transitive closure of `Edge`). -/
@[expose] def Anc (T : KOrderedTree k A n) (u v : Fin n) : Prop :=
  Relation.ReflTransGen T.Edge u v

/-- The proper ancestor relation `u ≺_T v` (transitive closure of `Edge`). -/
@[expose] def ProperAnc (T : KOrderedTree k A n) (u v : Fin n) : Prop :=
  Relation.TransGen T.Edge u v

/-- `Anc` is reflexive. -/
theorem anc_refl (T : KOrderedTree k A n) (u : Fin n) : T.Anc u u :=
  Relation.ReflTransGen.refl

/-- `Anc` is transitive. -/
theorem anc_trans (T : KOrderedTree k A n) {u v w : Fin n}
    (h₁ : T.Anc u v) (h₂ : T.Anc v w) : T.Anc u w :=
  Relation.ReflTransGen.trans h₁ h₂

/-- `Anc` is antisymmetric. -/
theorem anc_antisymm (T : KOrderedTree k A n) {u v : Fin n}
    (h₁ : T.Anc u v) (h₂ : T.Anc v u) : u = v := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp h₁ with rfl | h1
  · rfl
  · rcases Relation.reflTransGen_iff_eq_or_transGen.mp h₂ with rfl | h2
    · rfl
    · exact False.elim (T.acyclic u (Relation.TransGen.trans h1 h2))

/-- The root is an ancestor of every node. -/
theorem root_anc (T : KOrderedTree k A n) (v : Fin n) : T.Anc T.root v := by
  classical
  have hwf : WellFounded (fun u w => T.Edge u w) := by
    have hlt : ∀ u w, T.Edge u w →
        (Finset.univ.filter fun x => T.Anc x u).card <
          (Finset.univ.filter fun x => T.Anc x w).card := by
      intro u w huw
      apply Finset.card_lt_card
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨fun x hx => ?_, fun heq => ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        exact T.anc_trans hx (Relation.ReflTransGen.single huw)
      · have hw : w ∈ Finset.univ.filter fun x => T.Anc x w := by
          simp [T.anc_refl]
        rw [← heq] at hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hw with rfl | h
        · exact T.acyclic u (Relation.TransGen.single huw)
        · exact T.acyclic w (Relation.TransGen.tail h huw)
    exact Subrelation.wf (fun {u w} h => hlt u w h)
      (InvImage.wf (fun w => (Finset.univ.filter fun x => T.Anc x w).card) Nat.lt_wfRel.wf)
  induction v using hwf.induction with
  | h v ih =>
      by_cases hv : v = T.root
      · subst hv; exact T.anc_refl _
      · obtain ⟨u, hu, _⟩ := T.unique_parent v hv
        exact T.anc_trans (ih u hu) (Relation.ReflTransGen.single hu)

/-- Ancestors of any node `v` are linearly ordered by `Anc`. -/
theorem anc_total_of_anc (T : KOrderedTree k A n) {a b v : Fin n}
    (ha : T.Anc a v) (hb : T.Anc b v) : T.Anc a b ∨ T.Anc b a := by
  induction hb with
  | refl => exact Or.inl ha
  | tail hbc hcv ihb =>
      rename_i c w
      rcases Relation.ReflTransGen.cases_tail ha with rfl | ⟨d, had, hdw⟩
      · exact Or.inr (Relation.ReflTransGen.tail hbc hcv)
      · have hne : w ≠ T.root := by
          rintro rfl
          obtain ⟨i, hi⟩ := hcv
          exact T.root_no_parent c i hi
        obtain ⟨_, _, huniq⟩ := T.unique_parent w hne
        have hdc : d = c := (huniq d hdw).trans (huniq c hcv).symm
        subst hdc
        exact ihb had

/-- Depth-first (left-to-right) strict order `v <_{DFS} w` (Section 2.2): `v` is a proper
ancestor of `w`, or at some common ancestor `u`, the `i`-th child is an ancestor of `v` and the
`j`-th child is an ancestor of `w` with `i < j`. -/
@[expose] def DfsLt (T : KOrderedTree k A n) (v w : Fin n) : Prop :=
  T.ProperAnc v w ∨
    ∃ (u : Fin n) (i j : Fin k) (c₁ c₂ : Fin n),
      i < j ∧ T.succ u i = some c₁ ∧ T.succ u j = some c₂ ∧ T.Anc c₁ v ∧ T.Anc c₂ w

theorem dfsLt_iff (T : KOrderedTree k A n) (v w : Fin n) :
    T.DfsLt v w ↔ T.ProperAnc v w ∨
      ∃ (u : Fin n) (i j : Fin k) (c₁ c₂ : Fin n),
        i < j ∧ T.succ u i = some c₁ ∧ T.succ u j = some c₂ ∧ T.Anc c₁ v ∧ T.Anc c₂ w := by rfl

/-- The ancestor-representation first-order structure `(T, ⪯_T)` on `Fin n`. -/
@[instance_reducible, expose]
def toAncStructure (T : KOrderedTree k A n) :
    (treeAncLanguage k A).Structure (Fin n) where
  funMap f := f.elim
  RelMap := fun {r} R xs => match r, R with
    | _, .edge i => T.succ (xs 0) i = some (xs 1)
    | _, .label a => T.label (xs 0) a
    | _, .anc => T.Anc (xs 0) (xs 1)

end KOrderedTree

/-! ### Section 2.3: Circuits over many-sorted signatures (with optional copy gates) -/

/-- Gate label for a circuit over `Σ`, optionally allowing copy gates. -/
inductive CircuitLabel {S : Type*} [Fintype S] [DecidableEq S]
    (σ : SortedSignature S) : Type _ where
  /-- A gate labelled by a function symbol `f ∈ Σ`. -/
  | op (f : σ.Op) : CircuitLabel σ
  /-- A copy gate (arity 1, copies the value of its unique successor). -/
  | copy : CircuitLabel σ

/-- Equivalence encoding `CircuitLabel σ` as `Option σ.Op` for `DecidableEq` and `Fintype`. -/
def circuitLabelEquiv {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    CircuitLabel σ ≃ Option σ.Op where
  toFun := fun | .copy => none | .op f => some f
  invFun := fun | none => .copy | some f => .op f
  left_inv := fun | .copy => rfl | .op _ => rfl
  right_inv := fun | none => rfl | some _ => rfl

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    DecidableEq (CircuitLabel σ) :=
  (circuitLabelEquiv σ).decidableEq

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    Fintype (CircuitLabel σ) :=
  Fintype.ofEquiv (Option σ.Op) (circuitLabelEquiv σ).symm

/-- A circuit over an `S`-sorted signature `Σ` (possibly with copy gates), represented as a
`k`-ordered dag on `Fin n` (`k = max 1 Σ.maxRank`) with a sort assignment, gate labels, and a
distinguished output gate `out` (Section 2.3). -/
structure SortedCircuit {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) where
  /-- Number of gates `|𝒞|`. -/
  size : ℕ
  /-- Underlying `k`-ordered graph with gate labels (`k = max 1 Σ.maxRank`). -/
  graph : KOrderedGraph (max 1 σ.maxRank) (CircuitLabel σ) size
  /-- The circuit graph is acyclic. -/
  acyclic : graph.IsAcyclic
  /-- Sort of each gate. -/
  gateSort : Fin size → S
  /-- Unique gate label function. -/
  gateLabel : Fin size → CircuitLabel σ
  /-- Compatibility between `gateLabel` and the unary label predicates on `graph`. -/
  label_iff : ∀ v l, graph.label v l ↔ gateLabel v = l
  /-- Well-typedness of every gate and its successors. -/
  wellTyped : ∀ v,
    match gateLabel v with
    | .op f =>
        gateSort v = σ.outSort f ∧
        (∀ i : Fin (max 1 σ.maxRank),
          if h : i.val < σ.arity f then
            ∃ w, graph.succ v i = some w ∧ gateSort w = σ.argSort f ⟨i.val, h⟩
          else
            graph.succ v i = none)
    | .copy =>
        (∃ w, graph.succ v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some w ∧
          gateSort w = gateSort v) ∧
        (∀ i : Fin (max 1 σ.maxRank), i.val ≠ 0 → graph.succ v i = none)
  /-- Distinguished output gate `v_out`. -/
  out : Fin size

namespace SortedCircuit

variable {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}

/-- Predicate stating that a circuit contains no copy gates. -/
@[expose] def CopyFree (C : SortedCircuit σ) : Prop :=
  ∀ v, C.gateLabel v ≠ .copy

/-- The depth of a circuit: maximal path length in its underlying dag. -/
noncomputable def depth (C : SortedCircuit σ) : ℕ :=
  C.graph.dagDepth C.acyclic

/-- Circuit depth equals the dag depth of its underlying graph. -/
theorem depth_eq_dagDepth (C : SortedCircuit σ) :
    C.depth = C.graph.dagDepth C.acyclic := by rfl

/-- Helper casting a value across an equality of sorts. -/
@[expose] def castSort (𝒜 : SortedAlgebra σ) {s₁ s₂ : S} (h : s₁ = s₂)
    (x : 𝒜.Carrier s₁) : 𝒜.Carrier s₂ :=
  h ▸ x

@[simp] theorem castSort_rfl (𝒜 : SortedAlgebra σ) {s : S} (x : 𝒜.Carrier s) :
    castSort 𝒜 rfl x = x := rfl

theorem map_castSort {𝒜 ℬ : SortedAlgebra σ} (h : SortedAlgebraHom 𝒜 ℬ) {s₁ s₂ : S} (hs : s₁ = s₂)
    (x : 𝒜.Carrier s₁) :
    h.toFun s₂ (castSort 𝒜 hs x) = castSort ℬ hs (h.toFun s₁ x) := by
  subst hs; rfl

private theorem wellTyped_op_sort (C : SortedCircuit σ) {v : Fin C.size} {f : σ.Op}
    (hl : C.gateLabel v = .op f) : C.gateSort v = σ.outSort f := by
  have h := C.wellTyped v
  rw [hl] at h
  exact h.1

private theorem wellTyped_op_child (C : SortedCircuit σ) {v : Fin C.size} {f : σ.Op}
    (hl : C.gateLabel v = .op f) (i : Fin (σ.arity f)) :
    ∃ w, C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
        ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some w ∧
      C.gateSort w = σ.argSort f i := by
  have h := C.wellTyped v
  rw [hl] at h
  have hi := h.2 ⟨i.val, lt_of_lt_of_le i.isLt
    ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
  rwa [dite_eq_left i.isLt] at hi

private theorem wellTyped_copy_child (C : SortedCircuit σ) {v : Fin C.size}
    (hl : C.gateLabel v = .copy) :
    ∃ w, C.graph.succ v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some w ∧
      C.gateSort w = C.gateSort v := by
  have h := C.wellTyped v
  rw [hl] at h
  exact h.1

/-- Step function for well-founded bottom-up evaluation of a circuit gate. -/
private noncomputable def evalGateStep (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ)
    (v : Fin C.size) (rec : ∀ w, C.graph.Edge v w → 𝒜.Carrier (C.gateSort w)) :
    𝒜.Carrier (C.gateSort v) :=
  match hl : C.gateLabel v with
  | .op f =>
      castSort 𝒜 (C.wellTyped_op_sort hl).symm <| 𝒜.evalOp f fun i =>
        castSort 𝒜 (Classical.choose_spec (C.wellTyped_op_child hl i)).2
          (rec (Classical.choose (C.wellTyped_op_child hl i))
            ⟨_, (Classical.choose_spec (C.wellTyped_op_child hl i)).1⟩)
  | .copy =>
      castSort 𝒜 (Classical.choose_spec (C.wellTyped_copy_child hl)).2
        (rec (Classical.choose (C.wellTyped_copy_child hl))
          ⟨_, (Classical.choose_spec (C.wellTyped_copy_child hl)).1⟩)

/-- Bottom-up evaluation of every gate `v` of a circuit `C` in an `S`-sorted algebra `𝒜`. -/
noncomputable def evalGate (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) :
    (v : Fin C.size) → 𝒜.Carrier (C.gateSort v) :=
  (C.graph.isAcyclic_iff_wf.mp C.acyclic).fix (C.evalGateStep 𝒜)

/-- The value of a circuit `C` over `𝒜` is the value of its output gate. -/
noncomputable def eval (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) :
    𝒜.Carrier (C.gateSort C.out) :=
  C.evalGate 𝒜 C.out

/-- Circuit evaluation equals gate evaluation at `C.out`. -/
theorem eval_eq_evalGate (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) :
    C.eval 𝒜 = C.evalGate 𝒜 C.out := by rfl

/-- Unfolding equation for `evalGate` at an operator gate. -/
theorem evalGate_op (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) (v : Fin C.size)
    (f : σ.Op) (hl : C.gateLabel v = .op f)
    (hsort : C.gateSort v = σ.outSort f)
    (w : Fin (σ.arity f) → Fin C.size)
    (hsucc : ∀ i : Fin (σ.arity f),
      C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
        ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some (w i))
    (hwsort : ∀ i : Fin (σ.arity f), C.gateSort (w i) = σ.argSort f i) :
    C.evalGate 𝒜 v =
      castSort 𝒜 hsort.symm (𝒜.evalOp f fun i => castSort 𝒜 (hwsort i) (C.evalGate 𝒜 (w i))) := by
  have hcast : ∀ {s : S} {x y : Fin C.size} (hxy : x = y)
      (hx : C.gateSort x = s) (hy : C.gateSort y = s),
      castSort 𝒜 hx (C.evalGate 𝒜 x) = castSort 𝒜 hy (C.evalGate 𝒜 y) := by
    rintro _ _ _ rfl _ _; rfl
  unfold evalGate
  rw [WellFounded.fix_eq]
  unfold evalGateStep
  split
  · rename_i f' h
    have hff : f' = f := by
      have := h.symm.trans hl
      injection this
    subst hff
    congr 2
    funext i
    have hweq : Classical.choose (C.wellTyped_op_child h i) = w i :=
      Option.some.inj ((Classical.choose_spec (C.wellTyped_op_child h i)).1.symm.trans (hsucc i))
    exact hcast hweq _ _
  · rename_i h
    cases h.symm.trans hl

/-- Unfolding equation for `evalGate` at a copy gate. -/
theorem evalGate_copy (C : SortedCircuit σ) (𝒜 : SortedAlgebra σ) (v w : Fin C.size)
    (hl : C.gateLabel v = .copy)
    (hsucc : C.graph.succ v ⟨0, Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _)⟩ = some w)
    (hwsort : C.gateSort w = C.gateSort v) :
    C.evalGate 𝒜 v = castSort 𝒜 hwsort (C.evalGate 𝒜 w) := by
  have hcast : ∀ {s : S} {x y : Fin C.size} (hxy : x = y)
      (hx : C.gateSort x = s) (hy : C.gateSort y = s),
      castSort 𝒜 hx (C.evalGate 𝒜 x) = castSort 𝒜 hy (C.evalGate 𝒜 y) := by
    rintro _ _ _ rfl _ _; rfl
  unfold evalGate
  rw [WellFounded.fix_eq]
  unfold evalGateStep
  split
  · rename_i f h
    cases h.symm.trans hl
  · rename_i h
    have hweq : Classical.choose (C.wellTyped_copy_child h) = w :=
      Option.some.inj ((Classical.choose_spec (C.wellTyped_copy_child h)).1.symm.trans hsucc)
    exact hcast hweq _ _

/-- Circuit evaluation commutes with homomorphisms of many-sorted algebras. -/
theorem map_evalGate {𝒜 ℬ : SortedAlgebra σ} (h : SortedAlgebraHom 𝒜 ℬ)
    (C : SortedCircuit σ) (v : Fin C.size) :
    h.toFun (C.gateSort v) (C.evalGate 𝒜 v) = C.evalGate ℬ v := by
  induction v using (C.graph.isAcyclic_iff_wf.mp C.acyclic).induction with
  | h v ih =>
      have hwt := C.wellTyped v
      cases hl : C.gateLabel v with
      | op f =>
          rw [hl] at hwt
          rcases hwt with ⟨hsort, hsucc⟩
          let w : Fin (σ.arity f) → Fin C.size := fun i =>
            Classical.choose (by
              have hi := hsucc ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
              rwa [dite_eq_left i.isLt] at hi)
          have hw : ∀ i,
              C.graph.succ v ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩ = some (w i) ∧
              C.gateSort (w i) = σ.argSort f i := fun i =>
            Classical.choose_spec (by
              have hi := hsucc ⟨i.val, lt_of_lt_of_le i.isLt
                ((σ.arity_le_maxRank f).trans (Nat.le_max_right _ _))⟩
              rwa [dite_eq_left i.isLt] at hi)
          rw [C.evalGate_op 𝒜 v f hl hsort w (fun i => (hw i).1) (fun i => (hw i).2),
            C.evalGate_op ℬ v f hl hsort w (fun i => (hw i).1) (fun i => (hw i).2),
            map_castSort, h.map_op]
          congr 2
          funext i
          rw [map_castSort, ih (w i) ⟨_, (hw i).1⟩]
      | copy =>
          rw [hl] at hwt
          obtain ⟨w, hsw, hws⟩ := hwt.1
          rw [C.evalGate_copy 𝒜 v w hl hsw hws, C.evalGate_copy ℬ v w hl hsw hws,
            map_castSort, ih w ⟨_, hsw⟩]

/-- Circuit output evaluation commutes with homomorphisms. -/
theorem map_eval {𝒜 ℬ : SortedAlgebra σ} (h : SortedAlgebraHom 𝒜 ℬ) (C : SortedCircuit σ) :
    h.toFun (C.gateSort C.out) (C.eval 𝒜) = C.eval ℬ :=
  C.map_evalGate h C.out

end SortedCircuit

/-- A normal-form tree straight-line program (TSLP) over `Σ`, represented as a copy-free circuit
over the two-sorted algebra `𝒜(Σ)` whose output gate has sort `TslpSort.term` (Section 5). -/
structure NormalFormTSLP (σ : RankedAlphabet) where
  /-- The underlying circuit over `tslpSignature Σ`. -/
  circuit : SortedCircuit (tslpSignature σ)
  /-- No copy gates appear in a normal-form TSLP. -/
  copyFree : circuit.CopyFree
  /-- The output gate evaluates to a term (sort `TslpSort.term`). -/
  out_sort : circuit.gateSort circuit.out = .term

namespace NormalFormTSLP

variable {σ : RankedAlphabet}

/-- The term `t ∈ T(Σ)` generated by a normal-form TSLP. -/
noncomputable def evalTerm (G : NormalFormTSLP σ) [Nonempty (Term σ)] : Term σ :=
  SortedCircuit.castSort (freeTermContextAlgebra σ) G.out_sort
    (G.circuit.eval (freeTermContextAlgebra σ))

/-- Evaluating a TSLP directly in `ℱ(𝒜)` produces the value of its generated term in `𝒜`. -/
theorem eval_linearFuncAlgebra (𝒜 : Algebra σ) (G : NormalFormTSLP σ) [Nonempty (Term σ)] :
    (SortedCircuit.castSort (linearFuncAlgebra 𝒜) G.out_sort
      (G.circuit.eval (linearFuncAlgebra 𝒜)) : 𝒜.Carrier) = G.evalTerm.eval 𝒜 := by
  have h := G.circuit.map_eval (tslpEvalHom 𝒜)
  have hcast := SortedCircuit.map_castSort (tslpEvalHom 𝒜) G.out_sort
    (G.circuit.eval (freeTermContextAlgebra σ))
  rw [h] at hcast
  exact hcast.symm

end NormalFormTSLP

end Papers.arxiv_1704_08705
