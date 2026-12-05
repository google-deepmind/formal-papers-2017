/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Pritish Kamath, Toniann Pitassi,
   Thomas Watson, "Query-to-Communication Lifting for P^{NP}", lipics-ccc-2017-12, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2017.12. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Communication.Lifting.Density
public import CslibFrontier.Computability.Communication.Lifting.Gadget
public import CslibFrontier.Computability.Communication.Lifting.Partition
public import CslibFrontier.Computability.Communication.Nondeterministic.Basic
public import CslibFrontier.Computability.Communication.Nondeterministic.PartitionCover
public import CslibFrontier.Computability.Communication.Protocol
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import PaperLib.Computability.CommunicationComplexity.DensityRestoringPartition
public import PaperLib.Computability.CommunicationComplexity.MonochromaticCover
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Query-to-Communication Lifting for `P^NP`

This module defines the query complexity models (`P^NP` decision trees, conjunction decision lists),
communication complexity models (`P^NP` communication protocols, rectangle decision lists, product
distributions), blockwise-density and deficiency tools, the odd-max-bit function `OMB`, the lifted
index-gadget composition `f ∘ IND_m^n`, the `∀·US` matrix function used in the product-method
separation, and Conjecture 7 from Göös, Kamath, Pitassi, and Watson (CCC 2017).

Canonical shared carriers from `CslibFrontier` and `PaperLib` are reused directly:
* `Cslib.Communication.Lifting.ind` for the `n`-fold index gadget `IND_m^n`;
* `Cslib.Communication.Lifting.IsDense` and `PaperLib.CommunicationComplexity.IsGammaDense` for
  blockwise density;
* `PaperLib.Communication.IsMonochromaticRectangle` for monochromatic rectangles;
* `Cslib.Communication.Protocol` and `Cslib.Communication.Nondeterministic` for deterministic and
  nondeterministic communication complexity.

## Main definitions

* `Papers.«lipics-ccc-2017-12».Conjunction`, `DNF`, `PNPDTree`, `pnpdt`, `pnpdtPartial`:
  width-bounded conjunctions, DNFs, and `P^NP` decision trees.
* `Papers.«lipics-ccc-2017-12».ConjunctionDL`, `dldt`, `dldtPartial`:
  Rivest conjunction decision lists and their width complexity `DL^dt`.
* `Papers.«lipics-ccc-2017-12».oddMaxBit`: the odd-max-bit function `OMB_n`.
* `Papers.«lipics-ccc-2017-12».PNPProtocol`, `pnpcc`, `pnpccPartial`:
  `P^NP` communication protocols and their complexity `P^{NPcc}`.
* `Papers.«lipics-ccc-2017-12».RectangleDL`, `dlcc`, `dlccPartial`:
  rectangle decision lists (rectangle overlays) and their complexity `DL^cc`.
* `Papers.«lipics-ccc-2017-12».ProductDist`: product probability distributions on `X × Y`.
* `Papers.«lipics-ccc-2017-12».IsBlockwiseDense`, `deficiency`:
  `δ`-blockwise density (Definition 12) and log-size deficiency `D_∞(B)` (Definition 13).
* `Papers.«lipics-ccc-2017-12».liftedFun`, `uniqueRowOne`, `Conjecture7`:
  lifted functions, the `∀·US` matrix function, and the lossless `P^NP` lifting conjecture.
-/

public section

namespace Papers.lipics_ccc_2017_12

open Finset
open PaperLib

/-! ### Boolean literals, conjunctions, and DNFs -/

/-- A literal on `n` boolean variables specifies a coordinate `var : Fin n` and a required boolean
value `val : Bool` (`val = true` for `x_i`, `val = false` for `¬x_i`). -/
@[ext]
structure Literal (n : ℕ) where
  /-- Coordinate index queried by the literal. -/
  var : Fin n
  /-- Required boolean value at `var`. -/
  val : Bool
  deriving DecidableEq

/-- A conjunction of literals on `n` boolean variables, represented as a `Finset` of literals.
Its width is its cardinality `#C.lits`. -/
@[ext]
structure Conjunction (n : ℕ) where
  /-- The finite set of literals forming the conjunction. -/
  lits : Finset (Literal n)
  deriving DecidableEq

/-- The width (number of literals) of a conjunction. -/
@[expose] def Conjunction.width {n : ℕ} (C : Conjunction n) : ℕ := C.lits.card

/-- Evaluation of a conjunction `C` on `x : Fin n → Bool`. The empty conjunction accepts every
input. -/
@[expose] def Conjunction.eval {n : ℕ} (C : Conjunction n) (x : Fin n → Bool) : Bool :=
  decide (∀ l ∈ C.lits, x l.var = l.val)

/-- The empty conjunction accepting every input. -/
@[expose] def Conjunction.empty (n : ℕ) : Conjunction n := ⟨∅⟩

@[simp]
theorem Conjunction.eval_eq_true {n : ℕ} (C : Conjunction n) (x : Fin n → Bool) :
    C.eval x = true ↔ ∀ l ∈ C.lits, x l.var = l.val := by
  simp [Conjunction.eval]

@[simp]
theorem Conjunction.eval_empty {n : ℕ} (x : Fin n → Bool) :
    (Conjunction.empty n).eval x = true := by
  simp [Conjunction.empty]

@[simp]
theorem Conjunction.width_empty (n : ℕ) : (Conjunction.empty n).width = 0 := by
  simp [Conjunction.empty, Conjunction.width]

/-- The conjunction fixing every coordinate `i ∈ I` to `γ i`. -/
@[expose] def Conjunction.ofSubcube {n : ℕ} (I : Finset (Fin n)) (γ : Fin n → Bool) :
    Conjunction n :=
  ⟨I.image fun i => ⟨i, γ i⟩⟩

theorem Conjunction.eval_ofSubcube_eq_true {n : ℕ} (I : Finset (Fin n)) (γ x : Fin n → Bool) :
    (Conjunction.ofSubcube I γ).eval x = true ↔ ∀ i ∈ I, x i = γ i := by
  simp [Conjunction.ofSubcube, Conjunction.eval]

theorem Conjunction.width_ofSubcube {n : ℕ} (I : Finset (Fin n)) (γ : Fin n → Bool) :
    (Conjunction.ofSubcube I γ).width = I.card := by
  unfold Conjunction.width Conjunction.ofSubcube
  refine Finset.card_image_of_injective _ ?_
  intro i j hij
  exact congrArg Literal.var hij

/-- Union (logical AND) of two conjunctions. -/
@[expose] def Conjunction.and {n : ℕ} (C₁ C₂ : Conjunction n) : Conjunction n :=
  ⟨C₁.lits ∪ C₂.lits⟩

theorem Conjunction.eval_and {n : ℕ} (C₁ C₂ : Conjunction n) (x : Fin n → Bool) :
    (C₁.and C₂).eval x = (C₁.eval x && C₂.eval x) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, Conjunction.eval_eq_true, Conjunction.and, Finset.mem_union]
  exact ⟨fun h => ⟨fun l hl => h l (Or.inl hl), fun l hl => h l (Or.inr hl)⟩,
    fun ⟨h₁, h₂⟩ l hl => hl.elim (h₁ l) (h₂ l)⟩

theorem Conjunction.width_and_le {n : ℕ} (C₁ C₂ : Conjunction n) :
    (C₁.and C₂).width ≤ C₁.width + C₂.width :=
  Finset.card_union_le C₁.lits C₂.lits

/-- A DNF formula on `n` boolean variables is a finite list of conjunctions (terms). -/
@[ext]
structure DNF (n : ℕ) where
  /-- The terms (conjunctions) in the disjunction. -/
  terms : List (Conjunction n)
  deriving DecidableEq

/-- A DNF has width at most `k` when every term has width at most `k`. -/
@[expose] def DNF.HasWidth {n : ℕ} (D : DNF n) (k : ℕ) : Prop :=
  ∀ C ∈ D.terms, C.width ≤ k

/-- Evaluation of a DNF on `x : Fin n → Bool`. -/
@[expose] def DNF.eval {n : ℕ} (D : DNF n) (x : Fin n → Bool) : Bool :=
  D.terms.any (fun C => C.eval x)

theorem DNF.eval_eq_true_iff {n : ℕ} (D : DNF n) (x : Fin n → Bool) :
    D.eval x = true ↔ ∃ C ∈ D.terms, C.eval x = true := by
  simp [DNF.eval]

theorem DNF.eval_eq_false_iff {n : ℕ} (D : DNF n) (x : Fin n → Bool) :
    D.eval x = false ↔ ∀ C ∈ D.terms, C.eval x = false := by
  simp only [DNF.eval, List.any_eq_false, Bool.not_eq_true]

/-! ### `P^NP` decision trees (`P^{NPdt}`) -/

/-- A `P^NP` decision tree on `n` boolean inputs (Section 1): each internal node queries a DNF
`query` of declared width `width` (charged at cost `width`, with `width ≥ 1` on queries of
positive width; width `0` is allowed at cost `0`), branching on the outcome `false`/`true`. -/
inductive PNPDTree (n : ℕ) where
  /-- Output leaf returning a boolean value. -/
  | leaf (out : Bool) : PNPDTree n
  /-- Oracle query node evaluating a DNF `query` of width at most `width` at cost `width`. -/
  | node (width : ℕ) (query : DNF n) (hwidth : query.HasWidth width)
      (onFalse onTrue : PNPDTree n) : PNPDTree n

/-- Evaluation of a `P^NP` decision tree on input `x : Fin n → Bool`. -/
@[expose] def PNPDTree.eval {n : ℕ} : PNPDTree n → (Fin n → Bool) → Bool
  | .leaf b, _ => b
  | .node _ D _ t₀ t₁, x => if D.eval x then t₁.eval x else t₀.eval x

/-- Cost incurred by a `P^NP` decision tree on a specific input `x : Fin n → Bool` (sum of widths
of the queries made on input `x`). -/
@[expose] def PNPDTree.costOn {n : ℕ} : PNPDTree n → (Fin n → Bool) → ℕ
  | .leaf _, _ => 0
  | .node k D _ t₀ t₁, x => k + if D.eval x then t₁.costOn x else t₀.costOn x

/-- Overall worst-case cost of a `P^NP` decision tree: maximum of `costOn x` over all inputs `x`. -/
def PNPDTree.cost {n : ℕ} (T : PNPDTree n) : ℕ :=
  Finset.univ.sup (fun x => T.costOn x)

@[simp]
theorem PNPDTree.eval_leaf {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (PNPDTree.leaf b).eval x = b := rfl

@[simp]
theorem PNPDTree.eval_node {n : ℕ} (k : ℕ) (D : DNF n) (h : D.HasWidth k)
    (t₀ t₁ : PNPDTree n) (x : Fin n → Bool) :
    (PNPDTree.node k D h t₀ t₁).eval x = if D.eval x then t₁.eval x else t₀.eval x := rfl

@[simp]
theorem PNPDTree.costOn_leaf {n : ℕ} (b : Bool) (x : Fin n → Bool) :
    (PNPDTree.leaf b).costOn x = 0 := rfl

@[simp]
theorem PNPDTree.costOn_node {n : ℕ} (k : ℕ) (D : DNF n) (h : D.HasWidth k)
    (t₀ t₁ : PNPDTree n) (x : Fin n → Bool) :
    (PNPDTree.node k D h t₀ t₁).costOn x =
      k + if D.eval x then t₁.costOn x else t₀.costOn x := rfl

theorem PNPDTree.costOn_le_cost {n : ℕ} (T : PNPDTree n) (x : Fin n → Bool) :
    T.costOn x ≤ T.cost :=
  Finset.le_sup (f := fun x => T.costOn x) (Finset.mem_univ x)

theorem PNPDTree.cost_le_iff {n : ℕ} (T : PNPDTree n) (c : ℕ) :
    T.cost ≤ c ↔ ∀ x : Fin n → Bool, T.costOn x ≤ c := by
  simp [PNPDTree.cost]

/-- A `P^NP` decision tree `T` computes a partial function `f : (Fin n → Bool) → Bool` on domain
`Dom ⊆ {0, 1}^n` when `T.eval x = f x` for all `x ∈ Dom`. -/
@[expose] def PNPDTree.ComputesOn {n : ℕ} (T : PNPDTree n) (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) : Prop :=
  ∀ x ∈ Dom, T.eval x = f x

/-- Existence of a `P^NP` decision tree of cost at most `c` computing `f` on domain `Dom`. -/
@[expose] def HasPNPDTreeOn {n : ℕ} (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool)
    (c : ℕ) : Prop :=
  ∃ T : PNPDTree n, T.ComputesOn Dom f ∧ T.cost ≤ c

/-- The `P^NP` query complexity `P^{NPdt}(f)` of a partial boolean function `f` on domain `Dom`.
Every boolean function on `Fin n → Bool` admits a tree of cost `n`, so the minimum is attained. -/
@[expose] noncomputable def pnpdtPartial {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {c : ℕ | HasPNPDTreeOn Dom f c}

/-- The `P^NP` query complexity `P^{NPdt}(f)` of a total boolean function `f : {0, 1}^n → {0, 1}`
(Section 1). -/
@[expose] noncomputable def pnpdt {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  pnpdtPartial Set.univ f

/-! ### Conjunction decision lists (`DL^dt`) -/

/-- A Rivest conjunction decision list on `n` variables (Section 1.3): a sequence
`(C_1, ℓ_1), …, (C_L, ℓ_L)` with a final default label `default` (representing the final empty
conjunction `(C_L, ℓ_L)` accepting every input). -/
@[ext]
structure ConjunctionDL (n : ℕ) where
  /-- Ordered list of `(conjunction, label)` rules before the fallback empty conjunction. -/
  rules : List (Conjunction n × Bool)
  /-- Label of the final empty conjunction accepting all remaining inputs. -/
  default : Bool

/-- Width of a conjunction decision list: maximum width of its conjunctions. -/
@[expose] def ConjunctionDL.HasWidth {n : ℕ} (L : ConjunctionDL n) (k : ℕ) : Prop :=
  ∀ r ∈ L.rules, r.1.width ≤ k

/-- Evaluation of a conjunction decision list on input `x : Fin n → Bool`: finds the first rule
whose conjunction accepts `x` and outputs its label, or `L.default` if none accepts `x`. -/
@[expose] def ConjunctionDL.eval {n : ℕ} (L : ConjunctionDL n) (x : Fin n → Bool) : Bool :=
  match L.rules.find? (fun r => r.1.eval x) with
  | some r => r.2
  | none => L.default

theorem ConjunctionDL.eval_nil {n : ℕ} (d : Bool) (x : Fin n → Bool) :
    (ConjunctionDL.mk [] d).eval x = d := rfl

theorem ConjunctionDL.eval_cons {n : ℕ} (r : Conjunction n × Bool)
    (rs : List (Conjunction n × Bool)) (d : Bool) (x : Fin n → Bool) :
    (ConjunctionDL.mk (r :: rs) d).eval x =
      if r.1.eval x then r.2 else (ConjunctionDL.mk rs d).eval x := by
  unfold ConjunctionDL.eval
  cases h : r.1.eval x <;> simp [List.find?, h]

/-- Existence of a width-`k` conjunction decision list computing `f` on domain `Dom`. -/
@[expose] def HasConjunctionDLOn {n : ℕ} (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool)
    (k : ℕ) : Prop :=
  ∃ L : ConjunctionDL n, L.HasWidth k ∧ ∀ x ∈ Dom, L.eval x = f x

/-- Conjunction decision list width `DL^dt(f)` on domain `Dom`. -/
@[expose] noncomputable def dldtPartial {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) : ℕ :=
  sInf {k : ℕ | HasConjunctionDLOn Dom f k}

/-- Conjunction decision list width `DL^dt(f)` of a total boolean function `f : {0, 1}^n → {0, 1}`
(Section 1.3). -/
@[expose] noncomputable def dldt {n : ℕ} (f : (Fin n → Bool) → Bool) : ℕ :=
  dldtPartial Set.univ f

/-! ### Odd-max-bit function `OMB` (Example 1) -/

/-- The odd-max-bit function `OMB_n : {0, 1}^n → {0, 1}` (Example 1): returns `true` iff
`x ≠ 0^n` and the largest 1-indexed coordinate `i ∈ {1, …, n}` (equivalently `i.val + 1`) with
`x i = true` is odd. -/
def oddMaxBit (n : ℕ) (x : Fin n → Bool) : Bool :=
  let ones := Finset.univ.filter (fun i : Fin n => x i = true)
  if h : ones.Nonempty then decide ((ones.max' h).val % 2 = 0) else false

theorem oddMaxBit_eq_true_iff {n : ℕ} {x : Fin n → Bool} :
    oddMaxBit n x = true ↔
      ∃ i : Fin n, x i = true ∧ (∀ j : Fin n, i < j → x j = false) ∧ i.val % 2 = 0 := by
  unfold oddMaxBit
  set ones := Finset.univ.filter (fun i : Fin n => x i = true)
  by_cases h : ones.Nonempty
  · rw [dite_eq_left h, decide_eq_true_eq]
    constructor
    · intro hpar
      refine ⟨ones.max' h, ?_, ?_, hpar⟩
      · exact (Finset.mem_filter.mp (Finset.max'_mem ones h)).2
      · intro j hj
        by_contra hjt
        have hjt' : x j = true := by cases hx : x j <;> simp_all
        have hjmem : j ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjt'⟩
        exact not_le_of_gt hj (Finset.le_max' ones j hjmem)
    · rintro ⟨i, hxi, hmax, hpar⟩
      have himem : i ∈ ones := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩
      have heq : ones.max' h = i := by
        apply le_antisymm
        · refine Finset.max'_le ones h i (fun j hj => ?_)
          by_contra hlt
          have hgt : i < j := lt_of_not_ge hlt
          have _ := hmax j hgt
          have hjt := (Finset.mem_filter.mp hj).2
          simp_all
        · exact Finset.le_max' ones i himem
      rw [heq]
      exact hpar
  · rw [dite_eq_right h]
    constructor
    · intro hf; exact absurd hf (by decide)
    · rintro ⟨i, hxi, -, -⟩
      exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hxi⟩⟩ h

/-! ### `P^NP` communication protocols (`P^{NPcc}`) and rectangle decision lists (`DL^cc`) -/

/-- A combinatorial rectangle `A × B ⊆ X × Y` represented by its two sides. -/
@[ext]
structure Rect (X Y : Type*) where
  /-- Alice's side of the rectangle. -/
  alice : Set X
  /-- Bob's side of the rectangle. -/
  bob : Set Y

/-- Membership of `(x, y)` in rectangle `R`. -/
@[expose] def Rect.Mem {X Y : Type*} (R : Rect X Y) (x : X) (y : Y) : Prop :=
  x ∈ R.alice ∧ y ∈ R.bob

/-- The full rectangle `Set.univ × Set.univ`. -/
@[expose] def Rect.univ (X Y : Type*) : Rect X Y := ⟨Set.univ, Set.univ⟩

/-- Intersection of two rectangles. -/
@[expose] def Rect.inter {X Y : Type*} (R₁ R₂ : Rect X Y) : Rect X Y :=
  ⟨R₁.alice ∩ R₂.alice, R₁.bob ∩ R₂.bob⟩

@[simp]
theorem Rect.mem_univ {X Y : Type*} (x : X) (y : Y) : (Rect.univ X Y).Mem x y :=
  ⟨Set.mem_univ x, Set.mem_univ y⟩

@[simp]
theorem Rect.mem_inter {X Y : Type*} (R₁ R₂ : Rect X Y) (x : X) (y : Y) :
    (R₁.inter R₂).Mem x y ↔ R₁.Mem x y ∧ R₂.Mem x y := by
  simp only [Rect.inter, Rect.Mem, Set.mem_inter_iff]
  tauto

/-- An oracle query of cost `k` (`k ≥ 1`) in a `P^NP` communication protocol (Section 1): a union
`⋃ i : Fin (2 ^ k), R i` of `2 ^ k` rectangles. -/
@[ext]
structure RectUnion (X Y : Type*) (k : ℕ) where
  /-- The `2 ^ k` rectangles forming the union. -/
  rects : Fin (2 ^ k) → Rect X Y

/-- Predicate evaluated by a rectangle-union oracle query at `(x, y)`. -/
@[expose] def RectUnion.Mem {X Y : Type*} {k : ℕ} (U : RectUnion X Y k) (x : X) (y : Y) : Prop :=
  ∃ i : Fin (2 ^ k), (U.rects i).Mem x y

/-- A `P^NP` communication protocol on `X × Y` (Section 1): each internal node queries a union
of `2 ^ k` rectangles at cost `k` (`k ≥ 1`), branching on membership. -/
inductive PNPProtocol (X Y : Type*) where
  /-- Output leaf returning a boolean value. -/
  | leaf (out : Bool) : PNPProtocol X Y
  /-- Oracle query node of cost `k ≥ 1` evaluating membership in a union of `2 ^ k` rectangles. -/
  | node (k : ℕ) (hk : 1 ≤ k) (query : RectUnion X Y k)
      (onFalse onTrue : PNPProtocol X Y) : PNPProtocol X Y

/-- Evaluation of a `P^NP` communication protocol on `(x, y)`. -/
noncomputable def PNPProtocol.eval {X Y : Type*} : PNPProtocol X Y → X → Y → Bool
  | .leaf b, _, _ => b
  | .node _ _ U p₀ p₁, x, y =>
      by classical exact if U.Mem x y then p₁.eval x y else p₀.eval x y

/-- Cost of a `P^NP` communication protocol on input `(x, y)`. -/
noncomputable def PNPProtocol.costOn {X Y : Type*} : PNPProtocol X Y → X → Y → ℕ
  | .leaf _, _, _ => 0
  | .node k _ U p₀ p₁, x, y =>
      by classical exact k + if U.Mem x y then p₁.costOn x y else p₀.costOn x y

/-- Maximum path cost of a `P^NP` communication protocol over all root-to-leaf paths (equals the
supremum over `(x, y)` on reachable paths; we also define `cost` directly as worst-case input cost
over finite `X, Y`). -/
noncomputable def PNPProtocol.cost {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PNPProtocol X Y) : ℕ :=
  Finset.univ.sup (fun p : X × Y => P.costOn p.1 p.2)

@[simp]
theorem PNPProtocol.eval_leaf {X Y : Type*} (b : Bool) (x : X) (y : Y) :
    (PNPProtocol.leaf b : PNPProtocol X Y).eval x y = b := by
  simp [PNPProtocol.eval]

@[simp]
theorem PNPProtocol.costOn_leaf {X Y : Type*} (b : Bool) (x : X) (y : Y) :
    (PNPProtocol.leaf b : PNPProtocol X Y).costOn x y = 0 := by
  simp [PNPProtocol.costOn]

theorem PNPProtocol.eval_node {X Y : Type*} (k : ℕ) (hk : 1 ≤ k) (U : RectUnion X Y k)
    (p₀ p₁ : PNPProtocol X Y) (x : X) (y : Y) [Decidable (U.Mem x y)] :
    (PNPProtocol.node k hk U p₀ p₁).eval x y =
      if U.Mem x y then p₁.eval x y else p₀.eval x y := by
  rw [PNPProtocol.eval]
  by_cases h : U.Mem x y <;> simp [h]

theorem PNPProtocol.costOn_node {X Y : Type*} (k : ℕ) (hk : 1 ≤ k) (U : RectUnion X Y k)
    (p₀ p₁ : PNPProtocol X Y) (x : X) (y : Y) [Decidable (U.Mem x y)] :
    (PNPProtocol.node k hk U p₀ p₁).costOn x y =
      k + if U.Mem x y then p₁.costOn x y else p₀.costOn x y := by
  rw [PNPProtocol.costOn]
  by_cases h : U.Mem x y <;> simp [h]

theorem PNPProtocol.costOn_le_cost {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PNPProtocol X Y) (x : X) (y : Y) : P.costOn x y ≤ P.cost :=
  Finset.le_sup (f := fun p : X × Y => P.costOn p.1 p.2) (Finset.mem_univ (x, y))

theorem PNPProtocol.cost_le_iff {X Y : Type*} [Fintype X] [Fintype Y]
    (P : PNPProtocol X Y) (c : ℕ) :
    P.cost ≤ c ↔ ∀ x y, P.costOn x y ≤ c := by
  simp [PNPProtocol.cost]

/-- Existence of a `P^NP` communication protocol of cost at most `c` computing `F` on `Dom`. -/
@[expose] def HasPNPProtocolOn {X Y : Type*} [Fintype X] [Fintype Y]
    (Dom : Set (X × Y)) (F : X → Y → Bool) (c : ℕ) : Prop :=
  ∃ P : PNPProtocol X Y, (∀ x y, (x, y) ∈ Dom → P.eval x y = F x y) ∧ P.cost ≤ c

/-- The `P^NP` communication complexity `P^{NPcc}(F)` of a partial two-party function `F` on
domain `Dom` (Section 1). -/
@[expose] noncomputable def pnpccPartial {X Y : Type*} [Fintype X] [Fintype Y]
    (Dom : Set (X × Y)) (F : X → Y → Bool) : ℕ :=
  sInf {c : ℕ | HasPNPProtocolOn Dom F c}

/-- The `P^NP` communication complexity `P^{NPcc}(F)` of a total two-party function
`F : X → Y → Bool` (Section 1). -/
@[expose] noncomputable def pnpcc {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) : ℕ :=
  pnpccPartial Set.univ F

/-- A rectangle decision list (rectangle overlay) of cost `k` on `X × Y` (Section 1.3):
a sequence `(R_1, ℓ_1), …, (R_{2^k}, ℓ_{2^k})` where the last rectangle `R_{2^k}` contains every
input `(x, y) ∈ X × Y`. -/
@[ext]
structure RectangleDL (X Y : Type*) (k : ℕ) where
  /-- The `2 ^ k` rectangles in priority order. -/
  rect : Fin (2 ^ k) → Rect X Y
  /-- The boolean label of each rectangle. -/
  label : Fin (2 ^ k) → Bool
  /-- The final rectangle covers all of `X × Y`. -/
  last_covers : ∀ x y, (rect ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩).Mem x y

/-- The least index `i ∈ Fin (2 ^ k)` whose rectangle contains `(x, y)`. -/
noncomputable def RectangleDL.firstIdx {X Y : Type*} {k : ℕ}
    (L : RectangleDL X Y k) (x : X) (y : Y) : Fin (2 ^ k) := by
  classical
  have hex : ∃ n : ℕ, ∃ h : n < 2 ^ k, (L.rect ⟨n, h⟩).Mem x y :=
    ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos, L.last_covers x y⟩
  exact ⟨Nat.find hex, (Nat.find_spec hex).1⟩

theorem RectangleDL.mem_firstIdx {X Y : Type*} {k : ℕ}
    (L : RectangleDL X Y k) (x : X) (y : Y) :
    (L.rect (L.firstIdx x y)).Mem x y := by
  classical
  unfold RectangleDL.firstIdx
  set hex : ∃ n : ℕ, ∃ h : n < 2 ^ k, (L.rect ⟨n, h⟩).Mem x y :=
    ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos, L.last_covers x y⟩
  exact (Nat.find_spec hex).2

theorem RectangleDL.firstIdx_le_of_mem {X Y : Type*} {k : ℕ}
    (L : RectangleDL X Y k) {x : X} {y : Y} {i : Fin (2 ^ k)}
    (hi : (L.rect i).Mem x y) : L.firstIdx x y ≤ i := by
  classical
  unfold RectangleDL.firstIdx
  exact Nat.find_min' _ ⟨i.isLt, hi⟩

theorem RectangleDL.firstIdx_eq_iff {X Y : Type*} {k : ℕ}
    (L : RectangleDL X Y k) {x : X} {y : Y} {i : Fin (2 ^ k)} :
    L.firstIdx x y = i ↔
      (L.rect i).Mem x y ∧ ∀ j : Fin (2 ^ k), j < i → ¬(L.rect j).Mem x y := by
  constructor
  · rintro rfl
    refine ⟨L.mem_firstIdx x y, fun j hj hmem => ?_⟩
    exact not_le_of_gt hj (L.firstIdx_le_of_mem hmem)
  · rintro ⟨hi, hprev⟩
    apply le_antisymm
    · exact L.firstIdx_le_of_mem hi
    · by_contra hlt
      exact hprev (L.firstIdx x y) (lt_of_not_ge hlt) (L.mem_firstIdx x y)

/-- Evaluation of a rectangle decision list on `(x, y)`: outputs the label of the first rectangle
containing `(x, y)`. -/
noncomputable def RectangleDL.eval {X Y : Type*} {k : ℕ}
    (L : RectangleDL X Y k) (x : X) (y : Y) : Bool :=
  L.label (L.firstIdx x y)

/-- Existence of a cost-`k` rectangle decision list computing `F` on domain `Dom`. -/
def HasRectangleDLOn {X Y : Type*} (Dom : Set (X × Y)) (F : X → Y → Bool) (k : ℕ) : Prop :=
  ∃ L : RectangleDL X Y k, ∀ x y, (x, y) ∈ Dom → L.eval x y = F x y

/-- Rectangle decision list complexity `DL^cc(F)` of a partial function `F` on domain `Dom`
(Section 1.3). -/
noncomputable def dlccPartial {X Y : Type*} (Dom : Set (X × Y)) (F : X → Y → Bool) : ℕ :=
  sInf {k : ℕ | HasRectangleDLOn Dom F k}

/-- Rectangle decision list complexity `DL^cc(F)` of a total two-party function `F : X → Y → Bool`
(Section 1.3). -/
noncomputable def dlcc {X Y : Type*} (F : X → Y → Bool) : ℕ :=
  dlccPartial Set.univ F

/-! ### Product distributions (Section 1.2 & Section 2) -/

/-- A product probability distribution `μ = μ_X × μ_Y` over finite sets `X × Y` (Section 1.2). -/
@[ext]
structure ProductDist (X Y : Type*) [Fintype X] [Fintype Y] where
  /-- Alice's marginal distribution `μ_X`. -/
  left : X → ℝ
  /-- Bob's marginal distribution `μ_Y`. -/
  right : Y → ℝ
  /-- Nonnegativity of `μ_X`. -/
  left_nonneg : ∀ x, 0 ≤ left x
  /-- Nonnegativity of `μ_Y`. -/
  right_nonneg : ∀ y, 0 ≤ right y
  /-- Normalization `∑ x, μ_X(x) = 1`. -/
  left_sum : ∑ x : X, left x = 1
  /-- Normalization `∑ y, μ_Y(y) = 1`. -/
  right_sum : ∑ y : Y, right y = 1

/-- Marginal weight `μ_X(A)` of a subset `A ⊆ X`. -/
noncomputable def ProductDist.leftWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) : ℝ := by
  classical exact ∑ x : X, if x ∈ A then μ.left x else 0

/-- Marginal weight `μ_Y(B)` of a subset `B ⊆ Y`. -/
noncomputable def ProductDist.rightWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (B : Set Y) : ℝ := by
  classical exact ∑ y : Y, if y ∈ B then μ.right y else 0

/-- Product weight `μ(A × B) = μ_X(A) · μ_Y(B)` of a rectangle `A × B`. -/
noncomputable def ProductDist.rectWeight {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) (B : Set Y) : ℝ :=
  μ.leftWeight A * μ.rightWeight B

theorem ProductDist.leftWeight_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) : 0 ≤ μ.leftWeight A := by
  classical
  unfold ProductDist.leftWeight
  exact Finset.sum_nonneg fun x _ => by split_ifs <;> [exact μ.left_nonneg x; exact le_rfl]

theorem ProductDist.rightWeight_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (B : Set Y) : 0 ≤ μ.rightWeight B := by
  classical
  unfold ProductDist.rightWeight
  exact Finset.sum_nonneg fun y _ => by split_ifs <;> [exact μ.right_nonneg y; exact le_rfl]

theorem ProductDist.rectWeight_nonneg {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) (B : Set Y) : 0 ≤ μ.rectWeight A B :=
  mul_nonneg (μ.leftWeight_nonneg A) (μ.rightWeight_nonneg B)

theorem ProductDist.leftWeight_univ {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) : μ.leftWeight Set.univ = 1 := by
  classical
  unfold ProductDist.leftWeight
  simpa using μ.left_sum

theorem ProductDist.rightWeight_univ {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) : μ.rightWeight Set.univ = 1 := by
  classical
  unfold ProductDist.rightWeight
  simpa using μ.right_sum

theorem ProductDist.leftWeight_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) : μ.leftWeight A ≤ 1 := by
  classical
  rw [← μ.leftWeight_univ]
  unfold ProductDist.leftWeight
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases hA : x ∈ A <;> simp [hA, μ.left_nonneg x]

theorem ProductDist.rightWeight_le_one {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (B : Set Y) : μ.rightWeight B ≤ 1 := by
  classical
  rw [← μ.rightWeight_univ]
  unfold ProductDist.rightWeight
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases hB : y ∈ B <;> simp [hB, μ.right_nonneg y]

theorem ProductDist.leftWeight_sdiff {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) {A₁ A₂ : Set X} (h : A₂ ⊆ A₁) :
    μ.leftWeight (A₁ \ A₂) = μ.leftWeight A₁ - μ.leftWeight A₂ := by
  classical
  unfold ProductDist.leftWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h2 : x ∈ A₂
  · have h1 : x ∈ A₁ := h h2
    simp [h1, h2]
  · by_cases h1 : x ∈ A₁ <;> simp [h1, h2]

theorem ProductDist.rightWeight_sdiff {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) {B₁ B₂ : Set Y} (h : B₂ ⊆ B₁) :
    μ.rightWeight (B₁ \ B₂) = μ.rightWeight B₁ - μ.rightWeight B₂ := by
  classical
  unfold ProductDist.rightWeight
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h2 : y ∈ B₂
  · have h1 : y ∈ B₁ := h h2
    simp [h1, h2]
  · by_cases h1 : y ∈ B₁ <;> simp [h1, h2]

theorem ProductDist.leftWeight_mono {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) {A₁ A₂ : Set X} (h : A₁ ⊆ A₂) :
    μ.leftWeight A₁ ≤ μ.leftWeight A₂ := by
  classical
  unfold ProductDist.leftWeight
  refine Finset.sum_le_sum fun x _ => ?_
  by_cases h1 : x ∈ A₁
  · simp [h1, h h1]
  · by_cases h2 : x ∈ A₂ <;> simp [h1, h2, μ.left_nonneg x]

theorem ProductDist.rightWeight_mono {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) {B₁ B₂ : Set Y} (h : B₁ ⊆ B₂) :
    μ.rightWeight B₁ ≤ μ.rightWeight B₂ := by
  classical
  unfold ProductDist.rightWeight
  refine Finset.sum_le_sum fun y _ => ?_
  by_cases h1 : y ∈ B₁
  · simp [h1, h h1]
  · by_cases h2 : y ∈ B₂ <;> simp [h1, h2, μ.right_nonneg y]

/-! ### Index gadget lifting, blockwise density, and deficiency (Sections 1.1 & 3.2) -/

/-- Lifted boolean function `f ∘ IND_m^n : ([m]^n) × (({0, 1}^m)^n) → {0, 1}` using the canonical
index gadget `Cslib.Communication.Lifting.ind` (Section 1.1). -/
@[expose] def liftedFun {n m : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) : Bool :=
  f (Cslib.Communication.Lifting.ind x y)

/-- Definition 12 (Blockwise-density): `A ⊆ [m]^n` is `δ`-dense when `A` is nonempty and for every
nonempty `I ⊆ [n]` and every assignment `α : Fin n → Fin m`, the fraction of `x ∈ A` agreeing with
`α` on `I` is at most `m ^ (-δ · |I|)` (equivalently `H_∞(x_I) ≥ δ · |I| log₂ m`).
Equivalence with `Cslib.Communication.Lifting.IsDense (m ^ δ) Finset.univ A` and
`PaperLib.CommunicationComplexity.IsGammaDense` is established below. -/
@[expose] def IsBlockwiseDense {n m : ℕ} (δ : ℝ) (A : Finset (Fin n → Fin m)) : Prop :=
  A.Nonempty ∧ Cslib.Communication.Lifting.IsDense ((m : ℝ) ^ δ) Finset.univ A

theorem isBlockwiseDense_iff_isGammaDense {n m : ℕ} [NeZero m] {δ : ℝ}
    {A : Finset (Fin n → Fin m)} (hA : A.Nonempty) :
    IsBlockwiseDense δ A ↔
      PaperLib.CommunicationComplexity.IsGammaDense m δ Finset.univ
        (PaperLib.CommunicationComplexity.flatProjPMF A hA Finset.univ) := by
  rw [PaperLib.CommunicationComplexity.isGammaDense_flatProjPMF_iff_isDense hA]
  simp [IsBlockwiseDense, hA]

/-- Definition 13 (Deficiency): for `B ⊆ ({0, 1}^m)^n`, `D_∞(B) := m * n - log₂ |B|`. -/
@[expose] noncomputable def deficiency {n m : ℕ} (B : Finset (Fin n → Fin m → Bool)) : ℝ :=
  (m * n : ℝ) - Real.logb 2 (B.card : ℝ)

theorem deficiency_le_iff {n m : ℕ} {B : Finset (Fin n → Fin m → Bool)} (hB : B.Nonempty)
    {d : ℝ} :
    deficiency B ≤ d ↔ (2 : ℝ) ^ ((m * n : ℝ) - d) ≤ (B.card : ℝ) := by
  unfold deficiency
  have hpos : (0 : ℝ) < (B.card : ℝ) := Nat.cast_pos.mpr hB.card_pos
  rw [sub_le_comm, Real.le_logb_iff_rpow_le one_lt_two hpos]

/-- Coordinate restriction `B^{i, V} = {y ∈ B : y i ∈ V}` (Section 3.4). -/
@[expose] noncomputable def restrictCoord {n m : ℕ} (B : Finset (Fin n → Fin m → Bool)) (i : Fin n)
    (V : Set (Fin m → Bool)) : Finset (Fin n → Fin m → Bool) := by
  classical exact B.filter (fun y => y i ∈ V)

/-- Projection of `B ⊆ ({0, 1}^m)^n` onto coordinates `I ⊆ Fin n` (Section 3.4). -/
@[expose] noncomputable def projBob {n m : ℕ} (B : Finset (Fin n → Fin m → Bool))
    (I : Finset (Fin n)) : Finset (I → Fin m → Bool) := by
  classical exact B.image (fun y i => y i.1)

/-- Prefix projection of `B ⊆ ({0, 1}^m)^(n + 1)` onto the first `n` coordinates
(`B_{[n]}` in Section 3.4). -/
@[expose] noncomputable def projInit {n m : ℕ} (B : Finset (Fin (n + 1) → Fin m → Bool)) :
    Finset (Fin n → Fin m → Bool) := by
  classical exact B.image (fun y i => y i.castSucc)

/-- Deficiency of a projection onto `I` relative to `({0, 1}^m)^I` (Section 3.4). -/
@[expose] noncomputable def deficiencyOn {n m : ℕ} (I : Finset (Fin n))
    (B : Finset (I → Fin m → Bool)) : ℝ :=
  (m * I.card : ℝ) - Real.logb 2 (B.card : ℝ)

/-! ### Conjecture 7 and the `∀·US` matrix function (Sections 1.4 & 4) -/

/-- Conjecture 7 (Section 1.4): existence of a polynomial gadget size `m(n) = n^{Θ(1)}` such that
`P^{NPcc}(f ∘ IND_{m(n)}^n) = P^{NPdt}(f) · Θ(log n)` for all `n ≥ 2` and
`f : {0, 1}^n → {0, 1}`. -/
@[expose] def Conjecture7 : Prop :=
  ∃ (d : ℕ) (c₁ c₂ : ℝ), 1 ≤ d ∧ 0 < c₁ ∧ 0 < c₂ ∧
    ∀ (n : ℕ), 2 ≤ n → ∀ (f : (Fin n → Bool) → Bool),
      c₁ * (pnpdt f : ℝ) * Real.logb 2 n ≤ (pnpcc (liftedFun (m := n ^ d) f) : ℝ) ∧
      (pnpcc (liftedFun (m := n ^ d) f) : ℝ) ≤ c₂ * (pnpdt f : ℝ) * Real.logb 2 n

/-- The `∀·US` matrix function `f : {0, 1}^{s × s} → {0, 1}` (Section 4): interpreting an `s²`-bit
input as an `s × s` boolean matrix `M`, returns `true` iff every row of `M` contains a unique
`true` entry. -/
@[expose] def uniqueRowOneMatrix (s : ℕ) (M : Fin s → Fin s → Bool) : Bool :=
  decide (∀ i : Fin s, (Finset.univ.filter fun j : Fin s => M i j = true).card = 1)

/-- Flat `s * s`-bit version of `uniqueRowOneMatrix` using `finProdFinEquiv`. -/
@[expose] def uniqueRowOne (s : ℕ) (x : Fin (s * s) → Bool) : Bool :=
  uniqueRowOneMatrix s (fun i j => x (finProdFinEquiv (i, j)))

theorem uniqueRowOneMatrix_eq_true_iff {s : ℕ} {M : Fin s → Fin s → Bool} :
    uniqueRowOneMatrix s M = true ↔
      ∀ i : Fin s, ∃! j : Fin s, M i j = true := by
  unfold uniqueRowOneMatrix
  rw [decide_eq_true_eq]
  refine forall_congr' fun i => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨j, hj⟩
    refine ⟨j, ?_, ?_⟩
    · have : j ∈ Finset.univ.filter (fun k : Fin s => M i k = true) := by rw [hj]; simp
      exact (Finset.mem_filter.mp this).2
    · intro k hk
      have : k ∈ Finset.univ.filter (fun k : Fin s => M i k = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
      rw [hj, Finset.mem_singleton] at this
      exact this
  · rintro ⟨j, hj, huniq⟩
    refine ⟨j, Finset.ext fun k => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hk => huniq k hk, fun hk => hk ▸ hj⟩

/-! ### Semantic API lemmas for opaque definitions -/

theorem RectangleDL.eval_eq_label_firstIdx {X Y : Type*} {k : ℕ}
    (L : RectangleDL X Y k) (x : X) (y : Y) :
    L.eval x y = L.label (L.firstIdx x y) := by
  rfl

theorem hasRectangleDLOn_iff {X Y : Type*} (Dom : Set (X × Y)) (F : X → Y → Bool) (k : ℕ) :
    HasRectangleDLOn Dom F k ↔
      ∃ L : RectangleDL X Y k, ∀ x y, (x, y) ∈ Dom → L.eval x y = F x y := by
  rfl

theorem dlcc_eq_dlccPartial {X Y : Type*} (F : X → Y → Bool) :
    dlcc F = dlccPartial Set.univ F := by
  rfl

theorem dlccPartial_le_of_hasRectangleDLOn {X Y : Type*} {Dom : Set (X × Y)} {F : X → Y → Bool}
    {k : ℕ} (h : HasRectangleDLOn Dom F k) : dlccPartial Dom F ≤ k :=
  Nat.sInf_le h

theorem hasRectangleDLOn_dlccPartial_of_exists {X Y : Type*} {Dom : Set (X × Y)}
    {F : X → Y → Bool} (hex : ∃ k, HasRectangleDLOn Dom F k) :
    HasRectangleDLOn Dom F (dlccPartial Dom F) :=
  Nat.sInf_mem (s := {k : ℕ | HasRectangleDLOn Dom F k}) hex

theorem hasRectangleDLOn_of_fintype {X Y : Type*} [Fintype X]
    (Dom : Set (X × Y)) (F : X → Y → Bool) :
    HasRectangleDLOn Dom F (Nat.clog 2 (Fintype.card X + 1)) := by
  classical
  set k := Nat.clog 2 (Fintype.card X + 1)
  have hle : Fintype.card X + 1 ≤ 2 ^ k := Nat.le_pow_clog Nat.one_lt_two _
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let rects : Fin (2 ^ k) → Rect X Y := fun i =>
    if hi : i.val < Fintype.card X then
      ⟨{e.symm ⟨i.val, hi⟩}, {y | F (e.symm ⟨i.val, hi⟩) y = true}⟩
    else Rect.univ X Y
  let labels : Fin (2 ^ k) → Bool := fun i => decide (i.val < Fintype.card X)
  have hlast : ∀ x y, (rects ⟨2 ^ k - 1, Nat.sub_lt (Nat.two_pow_pos k) Nat.one_pos⟩).Mem x y := by
    intro x y
    have hnot : ¬(2 ^ k - 1 < Fintype.card X) := by omega
    simp [rects, hnot]
  refine ⟨⟨rects, labels, hlast⟩, fun x y _ => ?_⟩
  let L : RectangleDL X Y k := ⟨rects, labels, hlast⟩
  by_cases hF : F x y = true
  · have hlt : (e x).val < 2 ^ k := by omega
    let i : Fin (2 ^ k) := ⟨(e x).val, hlt⟩
    have hmem : (L.rect i).Mem x y := by
      have h1 : i.val < Fintype.card X := (e x).isLt
      simp [L, rects, i, h1, Rect.Mem, hF]
    have hprev : ∀ j : Fin (2 ^ k), j < i → ¬(L.rect j).Mem x y := by
      intro j hj hjm
      have hjlt : j.val < Fintype.card X := lt_trans hj (e x).isLt
      simp only [L, rects, hjlt, dite_true, Rect.Mem, Set.mem_singleton_iff] at hjm
      have heq : (⟨j.val, hjlt⟩ : Fin (Fintype.card X)) = e x := by
        simpa using congrArg e hjm.1.symm
      have hval : j.val = (e x).val := congrArg Fin.val heq
      exact ne_of_lt hj (Fin.ext hval)
    have hidx : L.firstIdx x y = i := (L.firstIdx_eq_iff).2 ⟨hmem, hprev⟩
    rw [RectangleDL.eval_eq_label_firstIdx, hidx]
    simp [labels, i, hF]
  · have hF' : F x y = false := Bool.eq_false_iff.mpr hF
    have hlt : Fintype.card X < 2 ^ k := by omega
    let i : Fin (2 ^ k) := ⟨Fintype.card X, hlt⟩
    have hmem : (L.rect i).Mem x y := by simp [L, rects, i]
    have hprev : ∀ j : Fin (2 ^ k), j < i → ¬(L.rect j).Mem x y := by
      intro j hj hjm
      have hjlt : j.val < Fintype.card X := hj
      simp only [L, rects, hjlt, dite_true, Rect.Mem, Set.mem_singleton_iff,
        Set.mem_ofPred_eq] at hjm
      rw [← hjm.1] at hjm
      exact hF hjm.2
    have hidx : L.firstIdx x y = i := (L.firstIdx_eq_iff).2 ⟨hmem, hprev⟩
    rw [RectangleDL.eval_eq_label_firstIdx, hidx]
    simp [labels, i, hF']

theorem hasRectangleDLOn_dlccPartial {X Y : Type*} [Finite X]
    (Dom : Set (X × Y)) (F : X → Y → Bool) :
    HasRectangleDLOn Dom F (dlccPartial Dom F) := by
  have : Fintype X := Fintype.ofFinite X
  exact hasRectangleDLOn_dlccPartial_of_exists ⟨_, hasRectangleDLOn_of_fintype Dom F⟩

theorem hasRectangleDLOn_dlcc {X Y : Type*} [Finite X] (F : X → Y → Bool) :
    HasRectangleDLOn Set.univ F (dlcc F) :=
  hasRectangleDLOn_dlccPartial Set.univ F

theorem pnpdtPartial_le_of_hasPNPDTreeOn {n : ℕ} {Dom : Set (Fin n → Bool)}
    {f : (Fin n → Bool) → Bool} {c : ℕ} (h : HasPNPDTreeOn Dom f c) :
    pnpdtPartial Dom f ≤ c :=
  Nat.sInf_le h

theorem hasPNPDTreeOn_of_n {n : ℕ} (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    HasPNPDTreeOn Dom f n := by
  have aux : ∀ (m : ℕ), m ≤ n → ∀ (g : (Fin n → Bool) → Bool),
      (∀ x y, (∀ i : Fin n, i.val < m → x i = y i) → g x = g y) →
      ∃ T : PNPDTree n, (∀ x, T.eval x = g x) ∧ T.cost ≤ m := by
    intro m
    induction m with
    | zero =>
      intro _ g hg
      refine ⟨PNPDTree.leaf (g (fun _ => false)), fun x => ?_, ?_⟩
      · exact (hg x (fun _ => false) (fun i hi => absurd hi (Nat.not_lt_zero _))).symm
      · rw [PNPDTree.cost_le_iff]; intro _; simp
    | succ m ih =>
      intro hm g hg
      let g₀ : (Fin n → Bool) → Bool := fun x => g (Function.update x ⟨m, hm⟩ false)
      let g₁ : (Fin n → Bool) → Bool := fun x => g (Function.update x ⟨m, hm⟩ true)
      have hg₀ : ∀ x y, (∀ i : Fin n, i.val < m → x i = y i) → g₀ x = g₀ y := by
        intro x y hxy
        apply hg
        intro i hi
        by_cases him : i = ⟨m, hm⟩
        · subst him; simp
        · have : i.val < m := by
            have hne : i.val ≠ m := fun h => him (Fin.ext h)
            omega
          simp [him, hxy i this]
      have hg₁ : ∀ x y, (∀ i : Fin n, i.val < m → x i = y i) → g₁ x = g₁ y := by
        intro x y hxy
        apply hg
        intro i hi
        by_cases him : i = ⟨m, hm⟩
        · subst him; simp
        · have : i.val < m := by
            have hne : i.val ≠ m := fun h => him (Fin.ext h)
            omega
          simp [him, hxy i this]
      obtain ⟨t₀, ht₀e, ht₀c⟩ := ih (Nat.le_of_succ_le hm) g₀ hg₀
      obtain ⟨t₁, ht₁e, ht₁c⟩ := ih (Nat.le_of_succ_le hm) g₁ hg₁
      let D : DNF n := ⟨[⟨{⟨⟨m, hm⟩, true⟩}⟩]⟩
      have hD : D.HasWidth 1 := by
        intro C hC
        simp only [D, List.mem_singleton] at hC
        subst hC
        simp [Conjunction.width]
      refine ⟨PNPDTree.node 1 D hD t₀ t₁, fun x => ?_, ?_⟩
      · have hDeval : D.eval x = x ⟨m, hm⟩ := by
          simp [D, DNF.eval, Conjunction.eval]
        rw [PNPDTree.eval_node, hDeval]
        cases hx : x ⟨m, hm⟩
        · simp only [Bool.false_eq_true, ↓reduceIte, ht₀e, g₀]
          congr 1; funext i; by_cases hi : i = ⟨m, hm⟩ <;> simp [hi, hx]
        · simp only [↓reduceIte, ht₁e, g₁]
          congr 1; funext i; by_cases hi : i = ⟨m, hm⟩ <;> simp [hi, hx]
      · rw [PNPDTree.cost_le_iff] at ht₀c ht₁c ⊢
        intro x
        rw [PNPDTree.costOn_node]
        split_ifs <;> have := ht₁c x <;> have := ht₀c x <;> omega
  obtain ⟨T, hTe, hTc⟩ := aux n le_rfl f (fun x y h => by
    congr 1; funext i; exact h i i.isLt)
  exact ⟨T, fun x _ => hTe x, hTc⟩

theorem hasPNPDTreeOn_pnpdtPartial {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    HasPNPDTreeOn Dom f (pnpdtPartial Dom f) :=
  Nat.sInf_mem (s := {c : ℕ | HasPNPDTreeOn Dom f c}) ⟨n, hasPNPDTreeOn_of_n Dom f⟩

theorem hasPNPDTreeOn_pnpdt {n : ℕ} (f : (Fin n → Bool) → Bool) :
    HasPNPDTreeOn Set.univ f (pnpdt f) :=
  hasPNPDTreeOn_pnpdtPartial Set.univ f

theorem dldtPartial_le_of_hasConjunctionDLOn {n : ℕ} {Dom : Set (Fin n → Bool)}
    {f : (Fin n → Bool) → Bool} {k : ℕ} (h : HasConjunctionDLOn Dom f k) :
    dldtPartial Dom f ≤ k :=
  Nat.sInf_le h

theorem hasConjunctionDLOn_of_n {n : ℕ} (Dom : Set (Fin n → Bool)) (f : (Fin n → Bool) → Bool) :
    HasConjunctionDLOn Dom f n := by
  classical
  let xs : List (Fin n → Bool) := (Finset.univ : Finset (Fin n → Bool)).toList
  let rules : List (Conjunction n × Bool) :=
    xs.map fun y => (Conjunction.ofSubcube Finset.univ y, f y)
  refine ⟨⟨rules, false⟩, ?_, fun x _ => ?_⟩
  · intro r hr
    rcases List.mem_map.mp hr with ⟨y, _, rfl⟩
    rw [Conjunction.width_ofSubcube, Finset.card_univ, Fintype.card_fin]
  · have hmem : (Conjunction.ofSubcube Finset.univ x, f x) ∈ rules :=
      List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩
    have hisSome : (rules.find? (fun r => r.1.eval x)).isSome :=
      List.find?_isSome.mpr
        ⟨_, hmem, (Conjunction.eval_ofSubcube_eq_true Finset.univ x x).2 fun _ _ => rfl⟩
    obtain ⟨r, hr⟩ := Option.isSome_iff_exists.mp hisSome
    have hrmem := List.mem_of_find?_eq_some hr
    have hreval := List.find?_some hr
    rcases List.mem_map.mp hrmem with ⟨y, _, rfl⟩
    have hxy : x = y := funext fun i =>
      (Conjunction.eval_ofSubcube_eq_true Finset.univ y x).1 hreval i (Finset.mem_univ i)
    rw [ConjunctionDL.eval, hr, hxy]

theorem hasConjunctionDLOn_dldtPartial {n : ℕ} (Dom : Set (Fin n → Bool))
    (f : (Fin n → Bool) → Bool) :
    HasConjunctionDLOn Dom f (dldtPartial Dom f) :=
  Nat.sInf_mem (s := {k : ℕ | HasConjunctionDLOn Dom f k}) ⟨n, hasConjunctionDLOn_of_n Dom f⟩

theorem hasConjunctionDLOn_dldt {n : ℕ} (f : (Fin n → Bool) → Bool) :
    HasConjunctionDLOn Set.univ f (dldt f) :=
  hasConjunctionDLOn_dldtPartial Set.univ f

theorem pnpccPartial_le_of_hasPNPProtocolOn {X Y : Type*} [Fintype X] [Fintype Y]
    {Dom : Set (X × Y)} {F : X → Y → Bool} {c : ℕ} (h : HasPNPProtocolOn Dom F c) :
    pnpccPartial Dom F ≤ c :=
  Nat.sInf_le h

theorem hasPNPProtocolOn_of_fintype {X Y : Type*} [Fintype X] [Fintype Y]
    (Dom : Set (X × Y)) (F : X → Y → Bool) :
    HasPNPProtocolOn Dom F (max 1 (Nat.clog 2 (Fintype.card X))) := by
  classical
  set k := max 1 (Nat.clog 2 (Fintype.card X))
  have hk1 : 1 ≤ k := le_max_left _ _
  have hle : Fintype.card X ≤ 2 ^ k :=
    (Nat.le_pow_clog Nat.one_lt_two _).trans
      (Nat.pow_le_pow_right Nat.zero_lt_two (le_max_right _ _))
  let e : X ≃ Fin (Fintype.card X) := Fintype.equivFin X
  let U : RectUnion X Y k := ⟨fun i =>
    if hi : i.val < Fintype.card X then
      ⟨{e.symm ⟨i.val, hi⟩}, {y | F (e.symm ⟨i.val, hi⟩) y = true}⟩
    else ⟨∅, ∅⟩⟩
  let P : PNPProtocol X Y :=
    PNPProtocol.node k hk1 U (PNPProtocol.leaf false) (PNPProtocol.leaf true)
  refine ⟨P, fun x y _ => ?_, ?_⟩
  · rw [PNPProtocol.eval_node]
    have hiff : U.Mem x y ↔ F x y = true := by
      constructor
      · rintro ⟨i, hi⟩
        by_cases hlt : i.val < Fintype.card X
        · simp only [U, hlt, dite_true, Rect.Mem, Set.mem_singleton_iff, Set.mem_ofPred_eq] at hi
          rw [hi.1]; exact hi.2
        · simp [U, hlt, Rect.Mem] at hi
      · intro hF
        refine ⟨⟨(e x).val, lt_of_lt_of_le (e x).isLt hle⟩, ?_⟩
        simp [U, (e x).isLt, Rect.Mem, hF]
    by_cases hF : F x y = true
    · simp [hiff.2 hF, hF]
    · have hF' : F x y = false := Bool.eq_false_iff.mpr hF
      simp [mt hiff.1 hF, hF']
  · rw [PNPProtocol.cost_le_iff]
    intro x y
    rw [PNPProtocol.costOn_node]
    split_ifs <;> simp

theorem hasPNPProtocolOn_pnpccPartial {X Y : Type*} [Fintype X] [Fintype Y]
    (Dom : Set (X × Y)) (F : X → Y → Bool) :
    HasPNPProtocolOn Dom F (pnpccPartial Dom F) :=
  Nat.sInf_mem (s := {c : ℕ | HasPNPProtocolOn Dom F c}) ⟨_, hasPNPProtocolOn_of_fintype Dom F⟩

theorem hasPNPProtocolOn_pnpcc {X Y : Type*} [Fintype X] [Fintype Y]
    (F : X → Y → Bool) :
    HasPNPProtocolOn Set.univ F (pnpcc F) :=
  hasPNPProtocolOn_pnpccPartial Set.univ F

theorem ProductDist.rectWeight_eq_mul {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) (B : Set Y) :
    μ.rectWeight A B = μ.leftWeight A * μ.rightWeight B := by
  rfl

theorem ProductDist.leftWeight_eq_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (A : Set X) [DecidablePred (· ∈ A)] :
    μ.leftWeight A = ∑ x : X, if x ∈ A then μ.left x else 0 := by
  classical
  unfold ProductDist.leftWeight
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ A <;> simp [h]

theorem ProductDist.rightWeight_eq_sum {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) (B : Set Y) [DecidablePred (· ∈ B)] :
    μ.rightWeight B = ∑ y : Y, if y ∈ B then μ.right y else 0 := by
  classical
  unfold ProductDist.rightWeight
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : y ∈ B <;> simp [h]

theorem ProductDist.leftWeight_empty {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) : μ.leftWeight ∅ = 0 := by
  classical
  simp [ProductDist.leftWeight]

theorem ProductDist.rightWeight_empty {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : ProductDist X Y) : μ.rightWeight ∅ = 0 := by
  classical
  simp [ProductDist.rightWeight]

theorem Conjunction.width_eq_card {n : ℕ} (C : Conjunction n) :
    C.width = C.lits.card := rfl

theorem Conjunction.eval_eq_false_iff {n : ℕ} (C : Conjunction n) (x : Fin n → Bool) :
    C.eval x = false ↔ ∃ l ∈ C.lits, x l.var ≠ l.val := by
  rw [Bool.eq_false_iff, ne_eq, Conjunction.eval_eq_true]
  push Not
  rfl

theorem Conjunction.eval_eq_decide {n : ℕ} (C : Conjunction n) (x : Fin n → Bool) :
    C.eval x = decide (∀ l ∈ C.lits, x l.var = l.val) := rfl

theorem DNF.eval_eq_any {n : ℕ} (D : DNF n) (x : Fin n → Bool) :
    D.eval x = D.terms.any (fun C => C.eval x) := rfl

theorem ConjunctionDL.eval_eq_match {n : ℕ} (L : ConjunctionDL n) (x : Fin n → Bool) :
    L.eval x =
      match L.rules.find? (fun r => r.1.eval x) with
      | some r => r.2
      | none => L.default := rfl

theorem ConjunctionDL.eval_of_find?_eq_some {n : ℕ} {L : ConjunctionDL n} {x : Fin n → Bool}
    {r : Conjunction n × Bool} (hr : L.rules.find? (fun r => r.1.eval x) = some r) :
    L.eval x = r.2 := by
  rw [ConjunctionDL.eval_eq_match, hr]

theorem ConjunctionDL.eval_of_find?_eq_none {n : ℕ} {L : ConjunctionDL n} {x : Fin n → Bool}
    (hr : L.rules.find? (fun r => r.1.eval x) = none) :
    L.eval x = L.default := by
  rw [ConjunctionDL.eval_eq_match, hr]

theorem dldt_eq_dldtPartial {n : ℕ} (f : (Fin n → Bool) → Bool) :
    dldt f = dldtPartial Set.univ f := rfl

theorem pnpdt_eq_pnpdtPartial {n : ℕ} (f : (Fin n → Bool) → Bool) :
    pnpdt f = pnpdtPartial Set.univ f := rfl

theorem pnpcc_eq_pnpccPartial {X Y : Type*} [Fintype X] [Fintype Y] (F : X → Y → Bool) :
    pnpcc F = pnpccPartial Set.univ F := rfl

theorem Rect.mem_iff {X Y : Type*} (R : Rect X Y) (x : X) (y : Y) :
    R.Mem x y ↔ x ∈ R.alice ∧ y ∈ R.bob := Iff.rfl

theorem RectUnion.mem_iff {X Y : Type*} {k : ℕ} (U : RectUnion X Y k) (x : X) (y : Y) :
    U.Mem x y ↔ ∃ i : Fin (2 ^ k), (U.rects i).Mem x y := Iff.rfl

theorem liftedFun_apply {n m : ℕ} (f : (Fin n → Bool) → Bool)
    (x : Fin n → Fin m) (y : Fin n → Fin m → Bool) :
    liftedFun f x y = f (Cslib.Communication.Lifting.ind x y) := rfl

theorem deficiency_eq_sub_logb {n m : ℕ} (B : Finset (Fin n → Fin m → Bool)) :
    deficiency B = (m * n : ℝ) - Real.logb 2 (B.card : ℝ) := rfl

end Papers.lipics_ccc_2017_12
