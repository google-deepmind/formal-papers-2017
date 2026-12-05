module

public import Papers.arxiv_1704_01866.Syntax
public import Mathlib.Computability.Primrec.List
public import TauCeti.Computability.Primrec.Bitwise

/-!
# Canonical Gödel Numbering of Formulas (`Coding`)

Equips `Papers.arxiv_1704_01866.Formula ℕ` with a canonical `Encodable` and `Primcodable` Gödel
numbering (`Formula.encodeFormula`, `Formula.ofNatFormula`) together with primitive-recursive
code-level operations on standard intuitionistic formulas and inquisitive resolutions (`isStdCode`,
`isIntAxiomCode`, `isHilbertProof`, `resCodes`).

This infrastructure supports the constructive proof of decidability of $\mathsf{InqI}$ in
`Papers.arxiv_1704_01866.Decidability` (Section 4.2, Corollary 4.11).

## Main declarations

- `Papers.arxiv_1704_01866.Formula.encodeFormula`,
  `Papers.arxiv_1704_01866.Formula.ofNatFormula`: Gödel encoding and decoding of `Formula ℕ`.
- `Papers.arxiv_1704_01866.Formula.instEncodable`,
  `Papers.arxiv_1704_01866.Formula.instPrimcodable`: `Encodable` and `Primcodable` instances on
  `Formula ℕ`.
- `Papers.arxiv_1704_01866.Decidability.isStdCode`,
  `Papers.arxiv_1704_01866.Decidability.isIntAxiomCode`,
  `Papers.arxiv_1704_01866.Decidability.isHilbertProof`: primitive-recursive Hilbert proof verifier
  for `IntProvable ∅` on standard formula codes, with soundness (`isHilbertProof_sound`) and
  completeness (`isHilbertProof_complete`).
- `Papers.arxiv_1704_01866.Decidability.impResCodes`,
  `Papers.arxiv_1704_01866.Decidability.resCodes`: primitive-recursive computation of the
  resolution codes of any formula code (`resCodes_encodeFormula`, `primrec_resCodes`).

## Source correspondence

Supports `QDilL_arXiv.tex` (`arXiv:1704.01866v1`), Section 4.2, Corollary 4.11 (line 1779).
-/

@[expose] public section

namespace Papers.arxiv_1704_01866

/-! ### Canonical Gödel Numbering of `Formula ℕ` -/

namespace Formula

/-- Canonical injective encoding `Formula ℕ → ℕ` using tag mod 6 and Cantor pairing:
- `0` ↦ `.bot`
- `6 * p + 1` ↦ `.var p`
- `6 * Nat.pair a b + 2` ↦ `.and`
- `6 * Nat.pair a b + 3` ↦ `.lor`
- `6 * Nat.pair a b + 4` ↦ `.imp`
- `6 * Nat.pair a b + 5` ↦ `.lori` -/
def encodeFormula : Formula ℕ → ℕ
  | .bot => 0
  | .var p => 6 * p + 1
  | .and φ ψ => 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 2
  | .lor φ ψ => 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 3
  | .imp φ ψ => 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 4
  | .lori φ ψ => 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 5

@[grind =] lemma encodeFormula_bot : (Formula.bot : Formula ℕ).encodeFormula = 0 := rfl
@[grind =] lemma encodeFormula_var (p : ℕ) : (Formula.var p).encodeFormula = 6 * p + 1 := rfl
@[grind =] lemma encodeFormula_and (φ ψ : Formula ℕ) :
    (Formula.and φ ψ).encodeFormula = 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 2 := rfl
@[grind =] lemma encodeFormula_lor (φ ψ : Formula ℕ) :
    (Formula.lor φ ψ).encodeFormula = 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 3 := rfl
@[grind =] lemma encodeFormula_imp (φ ψ : Formula ℕ) :
    (Formula.imp φ ψ).encodeFormula = 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 4 := rfl
@[grind =] lemma encodeFormula_lori (φ ψ : Formula ℕ) :
    (Formula.lori φ ψ).encodeFormula = 6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 5 := rfl

/-- Canonical decoder `ℕ → Formula ℕ` inverting `encodeFormula`. -/
def ofNatFormula (n : ℕ) : Formula ℕ :=
  if hn : n = 0 then .bot
  else
    have _h1 : (n / 6).unpair.1 < n := by have := Nat.unpair_left_le (n / 6); omega
    have _h2 : (n / 6).unpair.2 < n := by have := Nat.unpair_right_le (n / 6); omega
    let r := n % 6
    if r == 0 then .bot
    else if r == 1 then .var (n / 6)
    else if r == 2 then .and (ofNatFormula (n / 6).unpair.1) (ofNatFormula (n / 6).unpair.2)
    else if r == 3 then .lor (ofNatFormula (n / 6).unpair.1) (ofNatFormula (n / 6).unpair.2)
    else if r == 4 then .imp (ofNatFormula (n / 6).unpair.1) (ofNatFormula (n / 6).unpair.2)
    else .lori (ofNatFormula (n / 6).unpair.1) (ofNatFormula (n / 6).unpair.2)
termination_by n

/-- `ofNatFormula` is a left inverse to `encodeFormula`. -/
theorem ofNatFormula_encodeFormula (φ : Formula ℕ) : ofNatFormula φ.encodeFormula = φ := by
  induction φ with
  | bot =>
    unfold encodeFormula ofNatFormula
    rfl
  | var p =>
    unfold encodeFormula ofNatFormula
    have h1 : (6 * p + 1) % 6 = 1 := by omega
    have h2 : (6 * p + 1) / 6 = p := by omega
    simp [h1, h2]
  | and φ ψ ih₁ ih₂ =>
    conv_lhs => unfold encodeFormula ofNatFormula
    have h1 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 2) % 6 = 2 := by omega
    have h2 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 2) / 6 =
        Nat.pair φ.encodeFormula ψ.encodeFormula := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | lor φ ψ ih₁ ih₂ =>
    conv_lhs => unfold encodeFormula ofNatFormula
    have h1 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 3) % 6 = 3 := by omega
    have h2 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 3) / 6 =
        Nat.pair φ.encodeFormula ψ.encodeFormula := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ =>
    conv_lhs => unfold encodeFormula ofNatFormula
    have h1 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 4) % 6 = 4 := by omega
    have h2 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 4) / 6 =
        Nat.pair φ.encodeFormula ψ.encodeFormula := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]
  | lori φ ψ ih₁ ih₂ =>
    conv_lhs => unfold encodeFormula ofNatFormula
    have h1 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 5) % 6 = 5 := by omega
    have h2 : (6 * Nat.pair φ.encodeFormula ψ.encodeFormula + 5) / 6 =
        Nat.pair φ.encodeFormula ψ.encodeFormula := by omega
    simp [h1, h2, Nat.unpair_pair, ih₁, ih₂]

/-- `encodeFormula` is injective. -/
theorem encodeFormula_injective : Function.Injective encodeFormula :=
  Function.LeftInverse.injective ofNatFormula_encodeFormula

/-- Canonical `Encodable (Formula ℕ)` instance via `encodeFormula`. -/
instance instEncodable : Encodable (Formula ℕ) where
  encode := encodeFormula
  decode n := if (ofNatFormula n).encodeFormula = n then some (ofNatFormula n) else none
  encodek φ := by simp [ofNatFormula_encodeFormula]

/-- Helper testing whether `n` lies in the range of `encodeFormula`. -/
private def isValidCode (n : ℕ) : Bool :=
  if hn : n = 0 then true
  else
    have _h1 : (n / 6).unpair.1 < n := by have := Nat.unpair_left_le (n / 6); omega
    have _h2 : (n / 6).unpair.2 < n := by have := Nat.unpair_right_le (n / 6); omega
    let r := n % 6
    if r == 0 then false
    else if r == 1 then true
    else isValidCode (n / 6).unpair.1 && isValidCode (n / 6).unpair.2
termination_by n

private lemma binary_code_iff {n tag : ℕ} (hr : n % 6 = tag) :
    ((ofNatFormula (n / 6).unpair.1).encodeFormula = (n / 6).unpair.1 ∧
      (ofNatFormula (n / 6).unpair.2).encodeFormula = (n / 6).unpair.2) ↔
      6 * Nat.pair (ofNatFormula (n / 6).unpair.1).encodeFormula
        (ofNatFormula (n / 6).unpair.2).encodeFormula + tag = n := by
  have hdiv : 6 * (n / 6) + tag = n := by rw [← hr]; exact Nat.div_add_mod n 6
  constructor
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Nat.pair_unpair]
    exact hdiv
  · intro heq
    have hp : Nat.pair (ofNatFormula (n / 6).unpair.1).encodeFormula
        (ofNatFormula (n / 6).unpair.2).encodeFormula = n / 6 := by omega
    have hu := congrArg Nat.unpair hp
    rw [Nat.unpair_pair] at hu
    exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩

private theorem isValidCode_eq_decide (n : ℕ) :
    isValidCode n = decide ((ofNatFormula n).encodeFormula = n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    unfold isValidCode ofNatFormula
    by_cases hn : n = 0
    · subst hn; simp [encodeFormula]
    · simp only [hn, ↓reduceDIte]
      have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
      have h1 : (n / 6).unpair.1 < n := by have := Nat.unpair_left_le (n / 6); omega
      have h2 : (n / 6).unpair.2 < n := by have := Nat.unpair_right_le (n / 6); omega
      rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)
        with hr | hr | hr | hr | hr | hr
      · simp only [hr, show (0 == 0) = true from rfl, ↓reduceIte, encodeFormula]
        exact (decide_eq_false (Ne.symm hn)).symm
      · have hdiv : 6 * (n / 6) + 1 = n := by rw [← hr]; exact Nat.div_add_mod n 6
        simp [hr, encodeFormula, hdiv]
      · simp only [hr, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          show (2 == 2) = true from rfl, Bool.false_eq_true, ↓reduceIte, ih _ h1, ih _ h2,
          encodeFormula]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        exact binary_code_iff hr
      · simp only [hr, show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
          show (3 == 2) = false from rfl, show (3 == 3) = true from rfl, Bool.false_eq_true,
          ↓reduceIte, ih _ h1, ih _ h2, encodeFormula]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        exact binary_code_iff hr
      · simp only [hr, show (4 == 0) = false from rfl, show (4 == 1) = false from rfl,
          show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
          show (4 == 4) = true from rfl, Bool.false_eq_true, ↓reduceIte, ih _ h1, ih _ h2,
          encodeFormula]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        exact binary_code_iff hr
      · simp only [hr, show (5 == 0) = false from rfl, show (5 == 1) = false from rfl,
          show (5 == 2) = false from rfl, show (5 == 3) = false from rfl,
          show (5 == 4) = false from rfl, Bool.false_eq_true, ↓reduceIte, ih _ h1, ih _ h2,
          encodeFormula]
        rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
          decide_eq_true_eq]
        exact binary_code_iff hr

private theorem primrec_isValidCode : Primrec isValidCode := by
  let g : Unit → List Bool → Option Bool := fun _ l ↦
    let n := l.length
    let q := n / 6
    let r := n % 6
    some (bif n == 0 then true
      else bif r == 0 then false
      else bif r == 1 then true
      else (l[q.unpair.1]?.getD false) && (l[q.unpair.2]?.getD false))
  have hg : Primrec₂ g := by
    have hlen : Primrec fun p : Unit × List Bool ↦ p.2.length :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec fun p : Unit × List Bool ↦ p.2.length / 6 :=
      Primrec.nat_div.comp hlen (Primrec.const 6)
    have hr : Primrec fun p : Unit × List Bool ↦ p.2.length % 6 :=
      Primrec.nat_mod.comp hlen (Primrec.const 6)
    have hb1 : Primrec fun p : Unit × List Bool ↦ (p.2[(p.2.length / 6).unpair.1]?).getD false :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.const false)
    have hb2 : Primrec fun p : Unit × List Bool ↦ (p.2[(p.2.length / 6).unpair.2]?).getD false :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
        (Primrec.const false)
    exact (Primrec.option_some.comp
      (Primrec.cond (Primrec.beq.comp hlen (Primrec.const 0)) (Primrec.const true)
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 0)) (Primrec.const false)
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 1)) (Primrec.const true)
        (Primrec.and.comp hb1 hb2))))).to₂
  have h2 := Primrec.nat_strong_rec (fun (_ : Unit) (n : ℕ) ↦ isValidCode n) hg fun _ n ↦ by
    simp only [g, List.length_map, List.length_range]
    congr 1
    conv_rhs => unfold isValidCode
    by_cases hn : n = 0
    · subst hn; rfl
    · simp only [hn, ↓reduceDIte]
      have h0b : (n == 0) = false := beq_eq_false_iff_ne.mpr hn
      have h1 : (n / 6).unpair.1 < n := by have := Nat.unpair_left_le (n / 6); omega
      have h2 : (n / 6).unpair.2 < n := by have := Nat.unpair_right_le (n / 6); omega
      have hmod : n % 6 < 6 := Nat.mod_lt n (by decide)
      rcases (by omega : n % 6 = 0 ∨ n % 6 = 1 ∨ n % 6 = 2 ∨ n % 6 = 3 ∨ n % 6 = 4 ∨ n % 6 = 5)
        with hr | hr | hr | hr | hr | hr <;> simp [h0b, hr, h1, h2]
  exact h2.comp (Primrec.const ()) Primrec.id

/-- Canonical `Primcodable (Formula ℕ)` instance via `encodeFormula`. -/
instance instPrimcodable : Primcodable (Formula ℕ) where
  prim := by
    have h : Primrec fun n : ℕ ↦
        Encodable.encode (@Encodable.decode (Formula ℕ) instEncodable n) := by
      have h1 : Primrec fun n : ℕ ↦ bif isValidCode n then n + 1 else 0 :=
        Primrec.cond primrec_isValidCode Primrec.succ (Primrec.const 0)
      refine h1.of_eq fun n ↦ ?_
      change (bif isValidCode n then n + 1 else 0) =
        Encodable.encode (if (ofNatFormula n).encodeFormula = n then some (ofNatFormula n)
          else none)
      rw [isValidCode_eq_decide]
      by_cases hvalid : (ofNatFormula n).encodeFormula = n
      · rw [decide_eq_true hvalid, Bool.cond_true]
        simp only [hvalid, ↓reduceIte]
        change n + 1 = (ofNatFormula n).encodeFormula + 1
        exact congrArg (· + 1) hvalid.symm
      · simp [hvalid]
    exact Primrec.nat_iff.mp h

/-- Every propositional variable occurring in `ψ : Formula ℕ` is strictly bounded by
`ψ.encodeFormula + 1`. -/
theorem var_lt_encodeFormula_succ (ψ : Formula ℕ) :
    ∀ p ∈ ψ.varSet, p < ψ.encodeFormula + 1 := by
  induction ψ with
  | bot => intro _ h; exact h.elim
  | var q =>
    intro p hp; rw [Formula.varSet_var, Set.mem_singleton_iff] at hp; subst hp
    unfold Formula.encodeFormula; omega
  | and a b iha ihb | lor a b iha ihb | imp a b iha ihb | lori a b iha ihb =>
    intro p hp
    rcases hp with h | h
    · have h1 := iha p h; have h2 := Nat.left_le_pair a.encodeFormula b.encodeFormula
      unfold Formula.encodeFormula; omega
    · have h1 := ihb p h; have h2 := Nat.right_le_pair a.encodeFormula b.encodeFormula
      unfold Formula.encodeFormula; omega

end Formula

/-! ### Primitive-Recursive Proof Checking and Resolution Codes -/

namespace Decidability

/-- Helper: `Primrec` for `List.all` on a `Primrec` list and `Primrec₂` predicate. -/
theorem primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).all (p a) := by
  have h : Primrec fun a ↦ (f a).foldr (fun b acc ↦ p a b && acc) true := by
    have hrev := Primrec.list_foldl (f := fun a ↦ (f a).reverse) (g := fun _ ↦ true)
      (h := fun a (x : Bool × β) ↦ p a x.2 && x.1)
      (Primrec.list_reverse.comp hf) (Primrec.const true)
      (Primrec.and.comp (hp.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).to₂
    refine hrev.of_eq fun a ↦ ?_
    induction (f a) with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldr_cons, ih]
  refine h.of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons x xs ih => simp [List.all_cons, ih]

/-- Helper: `Primrec` for `List.any` on a `Primrec` list and `Primrec₂` predicate. -/
theorem primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α → β → Bool} (hf : Primrec f) (hp : Primrec₂ p) :
    Primrec fun a ↦ (f a).any (p a) := by
  have h := primrec_list_all hf (Primrec.not.comp hp).to₂
  refine (Primrec.not.comp h).of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.all_cons, List.any_cons, Bool.not_and, Bool.not_not] at ih ⊢
    rw [ih]

/-- Helper: `Primrec` for `List.flatMap` on a `Primrec` list and `Primrec₂` function. -/
theorem primrec_list_flatMap {α β γ : Type*} [Primcodable α] [Primcodable β]
    [Primcodable γ] {f : α → List β} {g : α → β → List γ} (hf : Primrec f) (hg : Primrec₂ g) :
    Primrec fun a ↦ (f a).flatMap (g a) := by
  have h : Primrec fun a ↦ ((f a).map (g a)).flatten := by
    have hmap := Primrec.list_map hf hg
    have hflat : Primrec (List.flatten : List (List γ) → List γ) := by
      have hrec := Primrec.list_foldl (f := fun l : List (List γ) ↦ l.reverse)
        (g := fun _ ↦ ([] : List γ))
        (h := fun (_ : List (List γ)) (p : List γ × List γ) ↦ p.2 ++ p.1)
        Primrec.list_reverse (Primrec.const [])
        (Primrec.list_append.comp (Primrec.snd.comp Primrec.snd)
          (Primrec.fst.comp Primrec.snd)).to₂
      refine hrec.of_eq fun l ↦ ?_
      induction l with
      | nil => rfl
      | cons x xs ih => simp [List.reverse_cons, ih]
    exact hflat.comp hmap
  refine h.of_eq fun a ↦ ?_
  induction (f a) with
  | nil => rfl
  | cons x xs ih => simp [ih]

/-- Check whether `c : ℕ` is the code of a standard `IntFormula ℕ` (no `.lori`, i.e., tag ≠ 5). -/
def isStdCode (c : ℕ) : Bool :=
  if hc : c = 0 then true
  else
    have _h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
    have _h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
    let r := c % 6
    if r == 0 then false
    else if r == 1 then true
    else if r == 5 then false
    else isStdCode (c / 6).unpair.1 && isStdCode (c / 6).unpair.2
termination_by c

/-- Code of `⊥`. -/
def codeBot : ℕ := 0

/-- Code of `a ∧ b` given codes `a` and `b`. -/
def codeAnd (a b : ℕ) : ℕ := 6 * Nat.pair a b + 2

/-- Code of `a ∨ b` given codes `a` and `b`. -/
def codeOr (a b : ℕ) : ℕ := 6 * Nat.pair a b + 3

/-- Code of `a → b` given codes `a` and `b`. -/
def codeImp (a b : ℕ) : ℕ := 6 * Nat.pair a b + 4

/-- Check whether code `c` is an instance of one of the 9 intuitionistic Hilbert axioms of
`IntProvable` (over standard formula codes). -/
def isIntAxiomCode (c : ℕ) : Bool :=
  isStdCode c &&
  bif c % 6 == 4 then
    let lhs := (c / 6).unpair.1
    let rhs := (c / 6).unpair.2
    (lhs == codeBot) ||
    (lhs % 6 == 2 && (lhs / 6).unpair.1 == rhs) ||
    (lhs % 6 == 2 && (lhs / 6).unpair.2 == rhs) ||
    (rhs % 6 == 3 && (rhs / 6).unpair.1 == lhs) ||
    (rhs % 6 == 3 && (rhs / 6).unpair.2 == lhs) ||
    (rhs % 6 == 4 && (rhs / 6).unpair.2 == lhs) ||
    (rhs % 6 == 4 && (rhs / 6).unpair.2 == codeAnd lhs (rhs / 6).unpair.1) ||
    (lhs % 6 == 4 && (lhs / 6).unpair.2 % 6 == 4 &&
      let a := (lhs / 6).unpair.1
      let b := ((lhs / 6).unpair.2 / 6).unpair.1
      let d := ((lhs / 6).unpair.2 / 6).unpair.2
      rhs == codeImp (codeImp a b) (codeImp a d)) ||
    (lhs % 6 == 4 && rhs % 6 == 4 && (rhs / 6).unpair.1 % 6 == 4 &&
      let a := (lhs / 6).unpair.1
      let d := (lhs / 6).unpair.2
      let b := ((rhs / 6).unpair.1 / 6).unpair.1
      let d' := ((rhs / 6).unpair.1 / 6).unpair.2
      d == d' && (rhs / 6).unpair.2 == codeImp (codeOr a b) d)
  else false

/-- Check whether step `i` in `pf : List ℕ` is either an intuitionistic axiom or obtained by
modus ponens from earlier steps `j, k < i`. -/
def isHilbertStep (pf : List ℕ) (i : ℕ) : Bool :=
  let c := (pf[i]?).getD 0
  isIntAxiomCode c ||
  (List.range i).any fun j ↦
    (List.range i).any fun k ↦
      (pf[k]?).getD 0 == codeImp ((pf[j]?).getD 0) c

/-- Check whether `pf : List ℕ` is a valid Hilbert derivation in `IntProvable ∅` whose last entry
is `target`. -/
def isHilbertProof (target : ℕ) (pf : List ℕ) : Bool :=
  isStdCode target &&
  decide (pf ≠ []) &&
  ((pf[pf.length - 1]?).getD 0 == target) &&
  (List.range pf.length).all (isHilbertStep pf)

/-- Code-level helper matching `Formula.impResLists` under `encodeFormula`. -/
def impResCodes : List ℕ → List ℕ → List ℕ
  | [], _ => [codeImp codeBot codeBot]
  | [a], ys => ys.map (codeImp a)
  | a :: a' :: xs, ys =>
    ys.flatMap fun b ↦ (impResCodes (a' :: xs) ys).map (codeAnd (codeImp a b))

/-- Code-level duplicate-free union matching `Formula.listUnion` under `encodeFormula`. -/
def unionCodes (r₁ r₂ : List ℕ) : List ℕ :=
  r₁ ++ r₂.filter fun x ↦ !(r₁.any (· == x))

/-- Code-level list of resolutions matching `φ.resolutions.map encodeFormula`. -/
def resCodes (c : ℕ) : List ℕ :=
  if hc : c = 0 then [0]
  else
    have _h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
    have _h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
    let r := c % 6
    if r == 0 then [0]
    else if r == 1 then [c]
    else if r == 2 then
      (resCodes (c / 6).unpair.1).flatMap fun a ↦ (resCodes (c / 6).unpair.2).map (codeAnd a)
    else if r == 3 then
      (resCodes (c / 6).unpair.1).flatMap fun a ↦ (resCodes (c / 6).unpair.2).map (codeOr a)
    else if r == 4 then
      impResCodes (resCodes (c / 6).unpair.1) (resCodes (c / 6).unpair.2)
    else
      unionCodes (resCodes (c / 6).unpair.1) (resCodes (c / 6).unpair.2)
termination_by c

private theorem impResCodes_eq (xs ys : List (Formula ℕ)) :
    impResCodes (xs.map Formula.encodeFormula) (ys.map Formula.encodeFormula) =
      (Formula.impResLists xs ys).map Formula.encodeFormula := by
  induction xs with
  | nil => rfl
  | cons a r ih =>
    cases r with
    | nil =>
      simp only [List.map_cons, List.map_nil, impResCodes, Formula.impResLists_singleton,
        List.map_map]
      rfl
    | cons a' r' =>
      simp only [List.map_cons, impResCodes, Formula.impResLists_cons_cons, List.map_flatMap,
        List.flatMap_map]
      congr 1; funext b
      rw [← List.map_cons, ih, List.map_map, List.map_map]
      rfl

private theorem unionCodes_eq (xs ys : List (Formula ℕ)) :
    unionCodes (xs.map Formula.encodeFormula) (ys.map Formula.encodeFormula) =
      (Formula.listUnion xs ys).map Formula.encodeFormula := by
  rw [Formula.map_listUnion_eq Formula.encodeFormula_injective]
  unfold unionCodes
  congr 1
  refine List.filter_congr fun x _ ↦ ?_
  congr 1
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  simp only [beq_iff_eq]
  exact ⟨fun ⟨z, hz, hzx⟩ ↦ hzx ▸ hz, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- `resCodes` computes the exact codes of `φ.resolutions`. -/
theorem resCodes_encodeFormula (φ : Formula ℕ) :
    resCodes φ.encodeFormula = φ.resolutions.map Formula.encodeFormula := by
  induction φ with
  | bot =>
    unfold Formula.encodeFormula resCodes
    rfl
  | var p =>
    unfold Formula.encodeFormula resCodes
    have hm : (6 * p + 1) % 6 = 1 := by omega
    simp [hm, Formula.encodeFormula]
  | and ψ χ ih₁ ih₂ =>
    conv_lhs => unfold Formula.encodeFormula resCodes
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 2 ≠ 0 := by omega
    have hm : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 2) % 6 = 2 := by omega
    have hd : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 2) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hm, show (2 == 0) = false from rfl,
      show (2 == 1) = false from rfl, show (2 == 2) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, hd, Nat.unpair_pair, ih₁, ih₂,
      Formula.resolutions_and, List.map_flatMap, List.flatMap_map]
    congr 1; funext a; rw [List.map_map, List.map_map]; rfl
  | lor ψ χ ih₁ ih₂ =>
    conv_lhs => unfold Formula.encodeFormula resCodes
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 3 ≠ 0 := by omega
    have hm : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 3) % 6 = 3 := by omega
    have hd : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 3) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hm, show (3 == 0) = false from rfl,
      show (3 == 1) = false from rfl, show (3 == 2) = false from rfl,
      show (3 == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte, hd, Nat.unpair_pair,
      ih₁, ih₂, Formula.resolutions_lor, List.map_flatMap, List.flatMap_map]
    congr 1; funext a; rw [List.map_map, List.map_map]; rfl
  | imp ψ χ ih₁ ih₂ =>
    conv_lhs => unfold Formula.encodeFormula resCodes
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 4 ≠ 0 := by omega
    have hm : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 4) % 6 = 4 := by omega
    have hd : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 4) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hm, show (4 == 0) = false from rfl,
      show (4 == 1) = false from rfl, show (4 == 2) = false from rfl,
      show (4 == 3) = false from rfl, show (4 == 4) = true from rfl,
      Bool.false_eq_true, ↓reduceIte, hd, Nat.unpair_pair, ih₁, ih₂,
      Formula.resolutions_imp, impResCodes_eq]
  | lori ψ χ ih₁ ih₂ =>
    conv_lhs => unfold Formula.encodeFormula resCodes
    have h0 : 6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 5 ≠ 0 := by omega
    have hm : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 5) % 6 = 5 := by omega
    have hd : (6 * Nat.pair ψ.encodeFormula χ.encodeFormula + 5) / 6 =
        Nat.pair ψ.encodeFormula χ.encodeFormula := by omega
    simp only [h0, ↓reduceDIte, hm, show (5 == 0) = false from rfl,
      show (5 == 1) = false from rfl, show (5 == 2) = false from rfl,
      show (5 == 3) = false from rfl, show (5 == 4) = false from rfl,
      Bool.false_eq_true, ↓reduceIte, hd, Nat.unpair_pair, ih₁, ih₂,
      Formula.resolutions_lori, unionCodes_eq]

private theorem isStdCode_iff (c : ℕ) :
    isStdCode c = true ↔
      (Formula.ofNatFormula c).encodeFormula = c ∧ (Formula.ofNatFormula c).IsStandard := by
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    unfold isStdCode Formula.ofNatFormula
    by_cases hc : c = 0
    · subst hc; simp [Formula.encodeFormula, Formula.isStandard_bot]
    · simp only [hc, ↓reduceDIte]
      have hmod : c % 6 < 6 := Nat.mod_lt c (by decide)
      have hdiv : 6 * (c / 6) + c % 6 = c := Nat.div_add_mod c 6
      have h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
      have h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
      rcases (by omega : c % 6 = 0 ∨ c % 6 = 1 ∨ c % 6 = 2 ∨ c % 6 = 3 ∨ c % 6 = 4 ∨ c % 6 = 5)
        with hr | hr | hr | hr | hr | hr
      · simp only [hr, show (0 == 0) = true from rfl, ↓reduceIte, Bool.false_eq_true,
          Formula.encodeFormula, Formula.isStandard_bot, and_true, false_iff]
        exact Ne.symm hc
      · simp only [hr, show (1 == 0) = false from rfl, show (1 == 1) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, Formula.encodeFormula, Formula.isStandard_var,
          and_true, true_iff]
        omega
      · simp only [hr, show (2 == 0) = false from rfl, show (2 == 1) = false from rfl,
          show (2 == 5) = false from rfl, show (2 == 2) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ih _ h1, ih _ h2,
          Formula.encodeFormula, Formula.isStandard_and]
        constructor
        · rintro ⟨⟨he1, hs1⟩, ⟨he2, hs2⟩⟩
          exact ⟨by rw [he1, he2, Nat.pair_unpair]; omega, hs1, hs2⟩
        · rintro ⟨he, hs1, hs2⟩
          have hp : Nat.pair (Formula.ofNatFormula (c / 6).unpair.1).encodeFormula
              (Formula.ofNatFormula (c / 6).unpair.2).encodeFormula = c / 6 := by omega
          have hu := congrArg Nat.unpair hp; rw [Nat.unpair_pair] at hu
          exact ⟨⟨congrArg Prod.fst hu, hs1⟩, ⟨congrArg Prod.snd hu, hs2⟩⟩
      · simp only [hr, show (3 == 0) = false from rfl, show (3 == 1) = false from rfl,
          show (3 == 5) = false from rfl, show (3 == 2) = false from rfl,
          show (3 == 3) = true from rfl, Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true,
          ih _ h1, ih _ h2, Formula.encodeFormula, Formula.isStandard_lor]
        constructor
        · rintro ⟨⟨he1, hs1⟩, ⟨he2, hs2⟩⟩
          exact ⟨by rw [he1, he2, Nat.pair_unpair]; omega, hs1, hs2⟩
        · rintro ⟨he, hs1, hs2⟩
          have hp : Nat.pair (Formula.ofNatFormula (c / 6).unpair.1).encodeFormula
              (Formula.ofNatFormula (c / 6).unpair.2).encodeFormula = c / 6 := by omega
          have hu := congrArg Nat.unpair hp; rw [Nat.unpair_pair] at hu
          exact ⟨⟨congrArg Prod.fst hu, hs1⟩, ⟨congrArg Prod.snd hu, hs2⟩⟩
      · simp only [hr, show (4 == 0) = false from rfl, show (4 == 1) = false from rfl,
          show (4 == 5) = false from rfl, show (4 == 2) = false from rfl,
          show (4 == 3) = false from rfl, show (4 == 4) = true from rfl,
          Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, ih _ h1, ih _ h2,
          Formula.encodeFormula, Formula.isStandard_imp]
        constructor
        · rintro ⟨⟨he1, hs1⟩, ⟨he2, hs2⟩⟩
          exact ⟨by rw [he1, he2, Nat.pair_unpair]; omega, hs1, hs2⟩
        · rintro ⟨he, hs1, hs2⟩
          have hp : Nat.pair (Formula.ofNatFormula (c / 6).unpair.1).encodeFormula
              (Formula.ofNatFormula (c / 6).unpair.2).encodeFormula = c / 6 := by omega
          have hu := congrArg Nat.unpair hp; rw [Nat.unpair_pair] at hu
          exact ⟨⟨congrArg Prod.fst hu, hs1⟩, ⟨congrArg Prod.snd hu, hs2⟩⟩
      · simp [hr, Formula.isStandard_lori]

private theorem isStdCode_encodeFormula_of_isStandard {α : Formula ℕ} (hα : α.IsStandard) :
    isStdCode α.encodeFormula = true := by
  rw [isStdCode_iff, Formula.ofNatFormula_encodeFormula]; exact ⟨rfl, hα⟩

private theorem ofNatFormula_codeImp {a b : ℕ}
    (ha : (Formula.ofNatFormula a).encodeFormula = a)
    (hb : (Formula.ofNatFormula b).encodeFormula = b) :
    Formula.ofNatFormula (codeImp a b) =
      .imp (Formula.ofNatFormula a) (Formula.ofNatFormula b) := by
  have h1 : codeImp a b =
      (Formula.imp (Formula.ofNatFormula a) (Formula.ofNatFormula b)).encodeFormula := by
    simp [codeImp, Formula.encodeFormula, ha, hb]
  rw [h1, Formula.ofNatFormula_encodeFormula]

private lemma ofNatFormula_tag2 {x : ℕ} (hm : x % 6 = 2) :
    Formula.ofNatFormula x =
      .and (Formula.ofNatFormula (x / 6).unpair.1) (Formula.ofNatFormula (x / 6).unpair.2) := by
  have hx0 : x ≠ 0 := by omega
  conv_lhs => unfold Formula.ofNatFormula
  simp [hx0, hm]

private lemma ofNatFormula_tag3 {x : ℕ} (hm : x % 6 = 3) :
    Formula.ofNatFormula x =
      .lor (Formula.ofNatFormula (x / 6).unpair.1) (Formula.ofNatFormula (x / 6).unpair.2) := by
  have hx0 : x ≠ 0 := by omega
  conv_lhs => unfold Formula.ofNatFormula
  simp [hx0, hm]

private lemma ofNatFormula_tag4 {x : ℕ} (hm : x % 6 = 4) :
    Formula.ofNatFormula x =
      .imp (Formula.ofNatFormula (x / 6).unpair.1) (Formula.ofNatFormula (x / 6).unpair.2) := by
  have hx0 : x ≠ 0 := by omega
  conv_lhs => unfold Formula.ofNatFormula
  simp [hx0, hm]

private lemma encode_unpair_of_tag4 {x : ℕ} (hm : x % 6 = 4)
    (hx : (Formula.ofNatFormula x).encodeFormula = x) :
    (Formula.ofNatFormula (x / 6).unpair.1).encodeFormula = (x / 6).unpair.1 ∧
    (Formula.ofNatFormula (x / 6).unpair.2).encodeFormula = (x / 6).unpair.2 := by
  have hx' : 6 * Nat.pair (Formula.ofNatFormula (x / 6).unpair.1).encodeFormula
      (Formula.ofNatFormula (x / 6).unpair.2).encodeFormula + 4 = x := by
    simpa [ofNatFormula_tag4 hm, Formula.encodeFormula] using hx
  have hp : Nat.pair (Formula.ofNatFormula (x / 6).unpair.1).encodeFormula
      (Formula.ofNatFormula (x / 6).unpair.2).encodeFormula = x / 6 := by omega
  have hu := congrArg Nat.unpair hp; rw [Nat.unpair_pair] at hu
  exact ⟨congrArg Prod.fst hu, congrArg Prod.snd hu⟩

private theorem isIntAxiomCode_sound {c : ℕ} (h : isIntAxiomCode c = true) :
    IntProvable (∅ : Set (IntFormula ℕ)) (Formula.ofNatFormula c).toIntFormula := by
  unfold isIntAxiomCode at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hstd, hax⟩
  obtain ⟨hc_eq, _⟩ := (isStdCode_iff c).mp hstd
  have hmod4 : c % 6 = 4 := by
    cases hm : (c % 6 == 4)
    · simp [hm] at hax
    · exact beq_iff_eq.mp hm
  have hm4b : (c % 6 == 4) = true := beq_iff_eq.mpr hmod4
  rw [hm4b, Bool.cond_true] at hax
  obtain ⟨hlhs_eq, hrhs_eq⟩ := encode_unpair_of_tag4 hmod4 hc_eq
  rw [ofNatFormula_tag4 hmod4, Formula.toIntFormula_imp]
  set lhs := (c / 6).unpair.1
  set rhs := (c / 6).unpair.2
  simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hax
  rcases hax with (((((((h | h) | h) | h) | h) | h) | h) | h) | h
  · rw [h]
    have hbot : Formula.ofNatFormula codeBot = .bot := by unfold Formula.ofNatFormula codeBot; rfl
    rw [hbot]; exact .axEFQ _
  · rw [ofNatFormula_tag2 h.1, Formula.toIntFormula_and, ← h.2]; exact .axC1 _ _
  · rw [ofNatFormula_tag2 h.1, Formula.toIntFormula_and, ← h.2]; exact .axC2 _ _
  · rw [ofNatFormula_tag3 h.1, Formula.toIntFormula_lor, ← h.2]; exact .axD1 _ _
  · rw [ofNatFormula_tag3 h.1, Formula.toIntFormula_lor, ← h.2]; exact .axD2 _ _
  · rw [ofNatFormula_tag4 h.1, Formula.toIntFormula_imp, ← h.2]; exact .axI1 _ _
  · obtain ⟨hr1, _⟩ := encode_unpair_of_tag4 h.1 hrhs_eq
    have hand : Formula.ofNatFormula (codeAnd lhs (rhs / 6).unpair.1) =
        .and (Formula.ofNatFormula lhs) (Formula.ofNatFormula (rhs / 6).unpair.1) := by
      have h1 : codeAnd lhs (rhs / 6).unpair.1 =
          (Formula.and (Formula.ofNatFormula lhs)
            (Formula.ofNatFormula (rhs / 6).unpair.1)).encodeFormula := by
        simp [codeAnd, Formula.encodeFormula, hlhs_eq, hr1]
      rw [h1, Formula.ofNatFormula_encodeFormula]
    rw [ofNatFormula_tag4 h.1, h.2, hand]; exact .axC3 _ _
  · obtain ⟨⟨hlm, hl2m⟩, hr_eq⟩ := h
    obtain ⟨ha_eq, hl2_eq⟩ := encode_unpair_of_tag4 hlm hlhs_eq
    obtain ⟨hb_eq, hd_eq⟩ := encode_unpair_of_tag4 hl2m hl2_eq
    have h1 := ofNatFormula_codeImp ha_eq hb_eq
    have h2 := ofNatFormula_codeImp ha_eq hd_eq
    have h3 : Formula.ofNatFormula rhs =
        .imp (.imp (Formula.ofNatFormula (lhs / 6).unpair.1)
                   (Formula.ofNatFormula ((lhs / 6).unpair.2 / 6).unpair.1))
             (.imp (Formula.ofNatFormula (lhs / 6).unpair.1)
                   (Formula.ofNatFormula ((lhs / 6).unpair.2 / 6).unpair.2)) := by
      rw [hr_eq, ofNatFormula_codeImp
        (by rw [h1]; simp [codeImp, Formula.encodeFormula, ha_eq, hb_eq])
        (by rw [h2]; simp [codeImp, Formula.encodeFormula, ha_eq, hd_eq]), h1, h2]
    rw [ofNatFormula_tag4 hlm, ofNatFormula_tag4 hl2m, h3]; exact .axI2 _ _ _
  · have hlm : lhs % 6 = 4 := h.1.1.1
    have hrm : rhs % 6 = 4 := h.1.1.2
    have hr1m : (rhs / 6).unpair.1 % 6 = 4 := h.1.2
    have hd_eq := h.2.1
    have hr2_eq := h.2.2
    obtain ⟨ha_eq, hd1_eq⟩ := encode_unpair_of_tag4 hlm hlhs_eq
    obtain ⟨hr1_eq, _⟩ := encode_unpair_of_tag4 hrm hrhs_eq
    obtain ⟨hb_eq, _⟩ := encode_unpair_of_tag4 hr1m hr1_eq
    have hor : Formula.ofNatFormula
        (codeOr (lhs / 6).unpair.1 ((rhs / 6).unpair.1 / 6).unpair.1) =
        .lor (Formula.ofNatFormula (lhs / 6).unpair.1)
             (Formula.ofNatFormula ((rhs / 6).unpair.1 / 6).unpair.1) := by
      have h1 : codeOr (lhs / 6).unpair.1 ((rhs / 6).unpair.1 / 6).unpair.1 =
          (Formula.lor (Formula.ofNatFormula (lhs / 6).unpair.1)
            (Formula.ofNatFormula ((rhs / 6).unpair.1 / 6).unpair.1)).encodeFormula := by
        simp [codeOr, Formula.encodeFormula, ha_eq, hb_eq]
      rw [h1, Formula.ofNatFormula_encodeFormula]
    have hr2 : Formula.ofNatFormula (rhs / 6).unpair.2 =
        .imp (.lor (Formula.ofNatFormula (lhs / 6).unpair.1)
                   (Formula.ofNatFormula ((rhs / 6).unpair.1 / 6).unpair.1))
             (Formula.ofNatFormula (lhs / 6).unpair.2) := by
      rw [hr2_eq, ofNatFormula_codeImp
        (by rw [hor]; simp [codeOr, Formula.encodeFormula, ha_eq, hb_eq]) hd1_eq, hor]
    rw [ofNatFormula_tag4 hlm, ofNatFormula_tag4 hrm, ofNatFormula_tag4 hr1m, hr2, ← hd_eq]
    exact .axD3 _ _ _

/-- Soundness of `isHilbertProof`: any checked derivation witnesses `IntProvable ∅ α`. -/
theorem isHilbertProof_sound {α : IntFormula ℕ} {pf : List ℕ}
    (h : isHilbertProof (Formula.ofIntFormula α).encodeFormula pf = true) :
    IntProvable (∅ : Set (IntFormula ℕ)) α := by
  unfold isHilbertProof at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨_, hne⟩, hlast⟩, hall⟩ := h
  have hlen : 0 < pf.length := List.length_pos_of_ne_nil hne
  have hstep : ∀ i < pf.length,
      (Formula.ofNatFormula (pf[i]?.getD 0)).encodeFormula = (pf[i]?.getD 0) ∧
      IntProvable (∅ : Set (IntFormula ℕ)) (Formula.ofNatFormula (pf[i]?.getD 0)).toIntFormula := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      have hsi := hall i hi
      simp only [isHilbertStep, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        beq_iff_eq] at hsi
      rcases hsi with hax | ⟨j, hj, k, hk, hmp⟩
      · have hstd : isStdCode (pf[i]?.getD 0) = true := by
          unfold isIntAxiomCode at hax
          exact ((Bool.and_eq_true _ _).mp hax).1
        exact ⟨((isStdCode_iff _).mp hstd).1, isIntAxiomCode_sound hax⟩
      · obtain ⟨_, hj_prov⟩ := ih j hj (hj.trans hi)
        obtain ⟨hk_eq, hk_prov⟩ := ih k hk (hk.trans hi)
        have hfk : Formula.ofNatFormula (pf[k]?.getD 0) =
            .imp (Formula.ofNatFormula (pf[j]?.getD 0))
                 (Formula.ofNatFormula (pf[i]?.getD 0)) := by
          rw [hmp]
          have hm : (codeImp (pf[j]?.getD 0) (pf[i]?.getD 0)) % 6 = 4 := by
            unfold codeImp; omega
          have hd : (codeImp (pf[j]?.getD 0) (pf[i]?.getD 0)) / 6 =
              Nat.pair (pf[j]?.getD 0) (pf[i]?.getD 0) := by
            unfold codeImp; omega
          rw [ofNatFormula_tag4 hm, hd, Nat.unpair_pair]
        have hci_eq : (Formula.ofNatFormula (pf[i]?.getD 0)).encodeFormula = (pf[i]?.getD 0) := by
          have hk' : 6 * Nat.pair (Formula.ofNatFormula (pf[j]?.getD 0)).encodeFormula
              (Formula.ofNatFormula (pf[i]?.getD 0)).encodeFormula + 4 =
              6 * Nat.pair (pf[j]?.getD 0) (pf[i]?.getD 0) + 4 := by
            change _ = codeImp (pf[j]?.getD 0) (pf[i]?.getD 0)
            rw [← hmp]; simpa [hfk, Formula.encodeFormula] using hk_eq
          have hp : Nat.pair (Formula.ofNatFormula (pf[j]?.getD 0)).encodeFormula
              (Formula.ofNatFormula (pf[i]?.getD 0)).encodeFormula =
              Nat.pair (pf[j]?.getD 0) (pf[i]?.getD 0) := by omega
          exact (Nat.pair_eq_pair.mp hp).2
        rw [hfk, Formula.toIntFormula_imp] at hk_prov
        exact ⟨hci_eq, .mp hk_prov hj_prov⟩
  have hprov := (hstep (pf.length - 1) (by omega)).2
  rw [hlast, Formula.ofNatFormula_encodeFormula, Formula.toIntFormula_ofIntFormula] at hprov
  exact hprov

/-- Completeness of `isHilbertProof`: every theorem of `IntProvable ∅` has a finite code proof. -/
theorem isHilbertProof_complete {α : IntFormula ℕ}
    (h : IntProvable (∅ : Set (IntFormula ℕ)) α) :
    ∃ pf : List ℕ, isHilbertProof (Formula.ofIntFormula α).encodeFormula pf = true := by
  have hax_pf : ∀ (β : IntFormula ℕ),
      (let c := (Formula.ofIntFormula β).encodeFormula
       bif c % 6 == 4 then
         let lhs := (c / 6).unpair.1
         let rhs := (c / 6).unpair.2
         (lhs == codeBot) ||
         (lhs % 6 == 2 && (lhs / 6).unpair.1 == rhs) ||
         (lhs % 6 == 2 && (lhs / 6).unpair.2 == rhs) ||
         (rhs % 6 == 3 && (rhs / 6).unpair.1 == lhs) ||
         (rhs % 6 == 3 && (rhs / 6).unpair.2 == lhs) ||
         (rhs % 6 == 4 && (rhs / 6).unpair.2 == lhs) ||
         (rhs % 6 == 4 && (rhs / 6).unpair.2 == codeAnd lhs (rhs / 6).unpair.1) ||
         (lhs % 6 == 4 && (lhs / 6).unpair.2 % 6 == 4 &&
           let a := (lhs / 6).unpair.1
           let b := ((lhs / 6).unpair.2 / 6).unpair.1
           let d := ((lhs / 6).unpair.2 / 6).unpair.2
           rhs == codeImp (codeImp a b) (codeImp a d)) ||
         (lhs % 6 == 4 && rhs % 6 == 4 && (rhs / 6).unpair.1 % 6 == 4 &&
           let a := (lhs / 6).unpair.1
           let d := (lhs / 6).unpair.2
           let b := ((rhs / 6).unpair.1 / 6).unpair.1
           let d' := ((rhs / 6).unpair.1 / 6).unpair.2
           d == d' && (rhs / 6).unpair.2 == codeImp (codeOr a b) d)
       else false) = true →
      ∃ pf : List ℕ, isHilbertProof (Formula.ofIntFormula β).encodeFormula pf = true := by
    intro β hbody
    refine ⟨[(Formula.ofIntFormula β).encodeFormula], ?_⟩
    have hstd := isStdCode_encodeFormula_of_isStandard (Formula.isStandard_ofIntFormula β)
    have hax : isIntAxiomCode (Formula.ofIntFormula β).encodeFormula = true := by
      unfold isIntAxiomCode
      rw [hstd, Bool.true_and]
      exact hbody
    unfold isHilbertProof isHilbertStep
    simp [hstd, hax]
  have hm_imp : ∀ x y : ℕ, (6 * Nat.pair x y + 4) % 6 = 4 := fun _ _ ↦ by omega
  have hd_imp : ∀ x y : ℕ, (6 * Nat.pair x y + 4) / 6 = Nat.pair x y := fun _ _ ↦ by omega
  have hm_and : ∀ x y : ℕ, (6 * Nat.pair x y + 2) % 6 = 2 := fun _ _ ↦ by omega
  have hd_and : ∀ x y : ℕ, (6 * Nat.pair x y + 2) / 6 = Nat.pair x y := fun _ _ ↦ by omega
  have hm_or : ∀ x y : ℕ, (6 * Nat.pair x y + 3) % 6 = 3 := fun _ _ ↦ by omega
  have hd_or : ∀ x y : ℕ, (6 * Nat.pair x y + 3) / 6 = Nat.pair x y := fun _ _ ↦ by omega
  induction h with
  | hyp hm => exact hm.elim
  | @mp φ ψ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨pf₁, hpf₁⟩
    rcases ih₂ with ⟨pf₂, hpf₂⟩
    let cψ := (Formula.ofIntFormula ψ).encodeFormula
    let cφ := (Formula.ofIntFormula φ).encodeFormula
    let cimp := (Formula.ofIntFormula (φ.imp ψ)).encodeFormula
    have h1 : isStdCode cψ = true :=
      isStdCode_encodeFormula_of_isStandard (Formula.isStandard_ofIntFormula ψ)
    unfold isHilbertProof at hpf₁ hpf₂
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true,
      List.mem_range] at hpf₁ hpf₂
    obtain ⟨⟨⟨_, hne₁⟩, hlast₁⟩, hall₁⟩ := hpf₁
    obtain ⟨⟨⟨_, hne₂⟩, hlast₂⟩, hall₂⟩ := hpf₂
    have hlen₁ : 0 < pf₁.length := List.length_pos_of_ne_nil hne₁
    have hlen₂ : 0 < pf₂.length := List.length_pos_of_ne_nil hne₂
    refine ⟨pf₁ ++ pf₂ ++ [cψ], ?_⟩
    unfold isHilbertProof
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, List.all_eq_true, List.mem_range]
    have hlast_new : (pf₁ ++ pf₂ ++ [cψ])[(pf₁ ++ pf₂ ++ [cψ]).length - 1]?.getD 0 = cψ := by
      simp only [List.length_append, List.length_singleton, Nat.add_sub_cancel]
      rw [List.getElem?_append_right (by simp), List.length_append, Nat.sub_self]
      rfl
    refine ⟨⟨⟨h1, by simp⟩, hlast_new⟩, fun i hi ↦ ?_⟩
    simp only [isHilbertStep, Bool.or_eq_true, List.any_eq_true, List.mem_range, beq_iff_eq]
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hi1 : i < pf₁.length
    · have hget : (pf₁ ++ pf₂ ++ [cψ])[i]? = pf₁[i]? := by
        rw [List.append_assoc, List.getElem?_append_left hi1]
      rw [hget]
      have hsi := hall₁ i hi1
      simp only [isHilbertStep, Bool.or_eq_true, List.any_eq_true, List.mem_range,
        beq_iff_eq] at hsi
      rcases hsi with hax | ⟨j, hj, k, hk, hmp⟩
      · exact Or.inl hax
      · refine Or.inr ⟨j, hj, k, hk, ?_⟩
        rw [List.append_assoc, List.getElem?_append_left (hj.trans hi1),
          List.getElem?_append_left (hk.trans hi1)]
        exact hmp
    · by_cases hi2 : i < pf₁.length + pf₂.length
      · have hi2_len : i < (pf₁ ++ pf₂).length := by simpa using hi2
        have hi2' : i - pf₁.length < pf₂.length := by omega
        have hget : (pf₁ ++ pf₂ ++ [cψ])[i]? = pf₂[i - pf₁.length]? := by
          rw [List.getElem?_append_left hi2_len, List.getElem?_append_right (by omega)]
        rw [hget]
        have hsi := hall₂ (i - pf₁.length) hi2'
        simp only [isHilbertStep, Bool.or_eq_true, List.any_eq_true, List.mem_range,
          beq_iff_eq] at hsi
        rcases hsi with hax | ⟨j, hj, k, hk, hmp⟩
        · exact Or.inl hax
        · refine Or.inr ⟨pf₁.length + j, by omega, pf₁.length + k, by omega, ?_⟩
          have hj2 : pf₁.length + j < (pf₁ ++ pf₂).length := by simp; omega
          have hk2 : pf₁.length + k < (pf₁ ++ pf₂).length := by simp; omega
          have hget_j2 : (pf₁ ++ pf₂ ++ [cψ])[pf₁.length + j]? = pf₂[j]? := by
            rw [List.getElem?_append_left hj2, List.getElem?_append_right (by omega),
              Nat.add_sub_cancel_left]
          have hget_k2 : (pf₁ ++ pf₂ ++ [cψ])[pf₁.length + k]? = pf₂[k]? := by
            rw [List.getElem?_append_left hk2, List.getElem?_append_right (by omega),
              Nat.add_sub_cancel_left]
          rw [hget_j2, hget_k2]
          exact hmp
      · have hieq : i = pf₁.length + pf₂.length := by omega
        subst hieq
        have hget : (pf₁ ++ pf₂ ++ [cψ])[pf₁.length + pf₂.length]? = some cψ := by
          rw [List.getElem?_append_right (by simp), List.length_append, Nat.sub_self]
          rfl
        rw [hget, Option.getD_some]
        refine Or.inr ⟨pf₁.length + (pf₂.length - 1), by omega, pf₁.length - 1, by omega, ?_⟩
        have hj_len : pf₁.length + (pf₂.length - 1) < (pf₁ ++ pf₂).length := by simp; omega
        have hget_j : (pf₁ ++ pf₂ ++ [cψ])[pf₁.length + (pf₂.length - 1)]?.getD 0 = cφ := by
          rw [List.getElem?_append_left hj_len, List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left]
          exact hlast₂
        have hget_k : (pf₁ ++ pf₂ ++ [cψ])[pf₁.length - 1]?.getD 0 = cimp := by
          rw [List.append_assoc, List.getElem?_append_left (by omega)]
          exact hlast₁
        rw [hget_j, hget_k]
        rfl
  | axI1 φ ψ =>
    exact hax_pf _ (by simp [Formula.encodeFormula, hm_imp, hd_imp, Nat.unpair_pair])
  | axI2 φ ψ χ =>
    exact hax_pf _ (by simp [Formula.encodeFormula, codeImp, hm_imp, hd_imp, Nat.unpair_pair])
  | axC1 φ ψ =>
    exact hax_pf _
      (by simp [Formula.encodeFormula, hm_imp, hd_imp, hm_and, hd_and, Nat.unpair_pair])
  | axC2 φ ψ =>
    exact hax_pf _
      (by simp [Formula.encodeFormula, hm_imp, hd_imp, hm_and, hd_and, Nat.unpair_pair])
  | axC3 φ ψ =>
    exact hax_pf _ (by simp [Formula.encodeFormula, codeAnd, hm_imp, hd_imp, Nat.unpair_pair])
  | axD1 φ ψ =>
    exact hax_pf _ (by simp [Formula.encodeFormula, hm_imp, hd_imp, hm_or, hd_or, Nat.unpair_pair])
  | axD2 φ ψ =>
    exact hax_pf _ (by simp [Formula.encodeFormula, hm_imp, hd_imp, hm_or, hd_or, Nat.unpair_pair])
  | axD3 φ ψ χ =>
    exact hax_pf _
      (by simp [Formula.encodeFormula, codeImp, codeOr, hm_imp, hd_imp, Nat.unpair_pair])
  | axEFQ φ =>
    exact hax_pf _ (by simp [Formula.encodeFormula, codeBot, hm_imp, hd_imp, Nat.unpair_pair])

/-! #### Primitive Recursiveness of `isStdCode`, `isIntAxiomCode`, `isHilbertProof`, `resCodes` -/

/-- `isStdCode` is primitive recursive. -/
theorem primrec_isStdCode : Primrec isStdCode := by
  let g : Unit → List Bool → Option Bool := fun _ l ↦
    let c := l.length; let q := c / 6; let r := c % 6
    some (bif c == 0 then true
      else bif r == 0 then false
      else bif r == 1 then true
      else bif r == 5 then false
      else (l[q.unpair.1]?.getD false) && (l[q.unpair.2]?.getD false))
  have hg : Primrec₂ g := by
    have hc : Primrec fun p : Unit × List Bool ↦ p.2.length :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec fun p : Unit × List Bool ↦ p.2.length / 6 :=
      Primrec.nat_div.comp hc (Primrec.const 6)
    have hr : Primrec fun p : Unit × List Bool ↦ p.2.length % 6 :=
      Primrec.nat_mod.comp hc (Primrec.const 6)
    have hb1 := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
      (Primrec.const false)
    have hb2 := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
      (Primrec.const false)
    exact (Primrec.option_some.comp
      (Primrec.cond (Primrec.beq.comp hc (Primrec.const 0)) (Primrec.const true)
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 0)) (Primrec.const false)
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 1)) (Primrec.const true)
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 5)) (Primrec.const false)
        (Primrec.and.comp hb1 hb2)))))).to₂
  have h2 := Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) ↦ isStdCode c) hg fun _ c ↦ by
    simp only [g, List.length_map, List.length_range]
    congr 1
    conv_rhs => unfold isStdCode
    by_cases hc : c = 0
    · subst hc; rfl
    · simp only [hc, ↓reduceDIte]
      have h0b : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      have h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
      have h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
      have hmod : c % 6 < 6 := Nat.mod_lt c (by decide)
      rcases (by omega : c % 6 = 0 ∨ c % 6 = 1 ∨ c % 6 = 2 ∨ c % 6 = 3 ∨ c % 6 = 4 ∨ c % 6 = 5)
        with hr | hr | hr | hr | hr | hr <;> simp [h0b, hr, h1, h2]
  exact h2.comp (Primrec.const ()) Primrec.id

private theorem primrec_codeAnd : Primrec₂ codeAnd :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd)) (Primrec.const 2)).to₂

private theorem primrec_codeOr : Primrec₂ codeOr :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd)) (Primrec.const 3)).to₂

private theorem primrec_codeImp : Primrec₂ codeImp :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 6)
    (Primrec₂.natPair.comp Primrec.fst Primrec.snd)) (Primrec.const 4)).to₂

/-- `isIntAxiomCode` is primitive recursive. -/
theorem primrec_isIntAxiomCode : Primrec isIntAxiomCode := by
  have hdiv6 : Primrec fun n : ℕ ↦ n / 6 := Primrec.nat_div.comp Primrec.id (Primrec.const 6)
  have hmod6 : Primrec fun n : ℕ ↦ n % 6 := Primrec.nat_mod.comp Primrec.id (Primrec.const 6)
  have hlhs : Primrec fun c : ℕ ↦ (c / 6).unpair.1 := Primrec.fst.comp (Primrec.unpair.comp hdiv6)
  have hrhs : Primrec fun c : ℕ ↦ (c / 6).unpair.2 := Primrec.snd.comp (Primrec.unpair.comp hdiv6)
  have hlhs1 := hlhs.comp hlhs
  have hlhs2 := hrhs.comp hlhs
  have hrhs1 := hlhs.comp hrhs
  have hrhs2 := hrhs.comp hrhs
  have hEFQ := Primrec.beq.comp hlhs (Primrec.const codeBot)
  have hC1 := Primrec.and.comp (Primrec.beq.comp (hmod6.comp hlhs) (Primrec.const 2))
    (Primrec.beq.comp hlhs1 hrhs)
  have hC2 := Primrec.and.comp (Primrec.beq.comp (hmod6.comp hlhs) (Primrec.const 2))
    (Primrec.beq.comp hlhs2 hrhs)
  have hD1 := Primrec.and.comp (Primrec.beq.comp (hmod6.comp hrhs) (Primrec.const 3))
    (Primrec.beq.comp hrhs1 hlhs)
  have hD2 := Primrec.and.comp (Primrec.beq.comp (hmod6.comp hrhs) (Primrec.const 3))
    (Primrec.beq.comp hrhs2 hlhs)
  have hI1 := Primrec.and.comp (Primrec.beq.comp (hmod6.comp hrhs) (Primrec.const 4))
    (Primrec.beq.comp hrhs2 hlhs)
  have hC3 := Primrec.and.comp (Primrec.beq.comp (hmod6.comp hrhs) (Primrec.const 4))
    (Primrec.beq.comp hrhs2 (primrec_codeAnd.comp hlhs hrhs1))
  have hI2 := Primrec.and.comp
    (Primrec.and.comp (Primrec.beq.comp (hmod6.comp hlhs) (Primrec.const 4))
      (Primrec.beq.comp (hmod6.comp hlhs2) (Primrec.const 4)))
    (Primrec.beq.comp hrhs (primrec_codeImp.comp
      (primrec_codeImp.comp hlhs1 (hlhs.comp hlhs2))
      (primrec_codeImp.comp hlhs1 (hrhs.comp hlhs2))))
  have hD3 := Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp (Primrec.beq.comp (hmod6.comp hlhs) (Primrec.const 4))
        (Primrec.beq.comp (hmod6.comp hrhs) (Primrec.const 4)))
      (Primrec.beq.comp (hmod6.comp hrhs1) (Primrec.const 4)))
    (Primrec.and.comp (Primrec.beq.comp hlhs2 (hrhs.comp hrhs1))
      (Primrec.beq.comp hrhs2
        (primrec_codeImp.comp (primrec_codeOr.comp hlhs1 (hlhs.comp hrhs1)) hlhs2)))
  have hall := Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
    (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp (Primrec.or.comp
      hEFQ hC1) hC2) hD1) hD2) hI1) hC3) hI2) hD3
  exact Primrec.and.comp primrec_isStdCode
    (Primrec.cond (Primrec.beq.comp hmod6 (Primrec.const 4)) hall (Primrec.const false))

private theorem primrec_isHilbertStep : Primrec₂ isHilbertStep := by
  have hmp_inner : Primrec₂ fun (r : (List ℕ × ℕ) × ℕ) (k : ℕ) ↦
      (r.1.1[k]?).getD 0 == codeImp ((r.1.1[r.2]?).getD 0) ((r.1.1[r.1.2]?).getD 0) := by
    have hpf : Primrec fun s : ((List ℕ × ℕ) × ℕ) × ℕ ↦ s.1.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hk := Primrec.option_getD.comp (Primrec.list_getElem?.comp hpf Primrec.snd)
      (Primrec.const 0)
    have hj := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hpf (Primrec.snd.comp Primrec.fst)) (Primrec.const 0)
    have hi := Primrec.option_getD.comp
      (Primrec.list_getElem?.comp hpf (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const 0)
    exact (Primrec.beq.comp hk (primrec_codeImp.comp hj hi)).to₂
  have hmp_outer : Primrec₂ fun (q : List ℕ × ℕ) (j : ℕ) ↦
      (List.range q.2).any fun k ↦
        (q.1[k]?).getD 0 == codeImp ((q.1[j]?).getD 0) ((q.1[q.2]?).getD 0) :=
    (primrec_list_any (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) hmp_inner).to₂
  have hmp : Primrec fun q : List ℕ × ℕ ↦
      (List.range q.2).any fun j ↦
        (List.range q.2).any fun k ↦
          (q.1[k]?).getD 0 == codeImp ((q.1[j]?).getD 0) ((q.1[q.2]?).getD 0) :=
    primrec_list_any (Primrec.list_range.comp Primrec.snd) hmp_outer
  have hc : Primrec fun q : List ℕ × ℕ ↦ (q.1[q.2]?).getD 0 :=
    Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd)
      (Primrec.const 0)
  exact (Primrec.or.comp (primrec_isIntAxiomCode.comp hc) hmp).to₂

/-- `isHilbertProof` is primitive recursive. -/
theorem primrec_isHilbertProof : Primrec₂ isHilbertProof := by
  have hne : Primrec fun p : ℕ × List ℕ ↦ decide (p.2 ≠ []) :=
    (PrimrecPred.not (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.const 0))).decide.of_eq fun p ↦ by simp
  have hlast : Primrec fun p : ℕ × List ℕ ↦ (p.2[p.2.length - 1]?).getD 0 == p.1 := by
    have hidx : Primrec fun p : ℕ × List ℕ ↦ p.2.length - 1 :=
      Primrec.nat_sub.comp (Primrec.list_length.comp Primrec.snd) (Primrec.const 1)
    have hval : Primrec fun p : ℕ × List ℕ ↦ (p.2[p.2.length - 1]?).getD 0 :=
      Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.snd hidx) (Primrec.const 0)
    exact Primrec.beq.comp hval Primrec.fst
  have hsteps : Primrec fun p : ℕ × List ℕ ↦
      (List.range p.2.length).all (isHilbertStep p.2) :=
    primrec_list_all (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (primrec_isHilbertStep.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂
  exact (Primrec.and.comp (Primrec.and.comp
    (Primrec.and.comp (primrec_isStdCode.comp Primrec.fst) hne) hlast) hsteps).to₂

private theorem primrec_impResCodes : Primrec₂ impResCodes := by
  let stepSome : (((List ℕ × List ℕ) × (Bool × List ℕ) × ℕ)) → Bool × List ℕ := fun q ↦
    let ys := q.1.2
    let started := q.2.1.1
    let rs := q.2.1.2
    let a := q.2.2
    bif started then (true, ys.flatMap fun b ↦ rs.map (codeAnd (codeImp a b)))
    else (true, ys.map (codeImp a))
  have hstepSome : Primrec₂ fun (p : List ℕ × List ℕ) (x : (Bool × List ℕ) × ℕ) ↦
      stepSome (p, x) := by
    have hys : Primrec fun q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ ↦ q.1.2 :=
      Primrec.snd.comp Primrec.fst
    have hst : Primrec fun q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ ↦ q.2.1.1 :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
    have hrs : Primrec fun q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ ↦ q.2.1.2 :=
      Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
    have ha : Primrec fun q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ ↦ q.2.2 :=
      Primrec.snd.comp Primrec.snd
    have hfalse : Primrec fun q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ ↦
        (true, q.1.2.map (codeImp q.2.2)) :=
      Primrec.pair (Primrec.const true)
        (Primrec.list_map hys (primrec_codeImp.comp (ha.comp Primrec.fst) Primrec.snd).to₂)
    have hinner : Primrec₂ fun (q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ) (b : ℕ) ↦
        q.2.1.2.map (codeAnd (codeImp q.2.2 b)) :=
      (Primrec.list_map (hrs.comp Primrec.fst)
        (primrec_codeAnd.comp
          (primrec_codeImp.comp (ha.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.snd.comp Primrec.fst))
          Primrec.snd).to₂).to₂
    have htrue : Primrec fun q : (List ℕ × List ℕ) × (Bool × List ℕ) × ℕ ↦
        (true, q.1.2.flatMap fun b ↦ q.2.1.2.map (codeAnd (codeImp q.2.2 b))) :=
      Primrec.pair (Primrec.const true) (primrec_list_flatMap hys hinner)
    exact (Primrec.cond hst htrue hfalse).to₂
  have hrev : Primrec fun p : List ℕ × List ℕ ↦
      (p.1.reverse.foldl (fun (acc : Bool × List ℕ) (a : ℕ) ↦ stepSome (p, (acc, a)))
        (false, [codeImp codeBot codeBot])).2 :=
    Primrec.snd.comp (Primrec.list_foldl (Primrec.list_reverse.comp Primrec.fst)
      (Primrec.const (false, [codeImp codeBot codeBot])) hstepSome)
  refine hrev.to₂.of_eq fun xs ys ↦ ?_
  have hlemma : ∀ (l : List ℕ),
      l.reverse.foldl (fun (acc : Bool × List ℕ) (a : ℕ) ↦ stepSome ((xs, ys), (acc, a)))
        (false, [codeImp codeBot codeBot]) =
      match l with
      | [] => (false, [codeImp codeBot codeBot])
      | _ :: _ => (true, impResCodes l ys) := by
    intro l
    induction l with
    | nil => rfl
    | cons a r ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih]
      cases r <;> rfl
  rw [hlemma xs]
  cases xs <;> rfl

private theorem primrec_unionCodes : Primrec₂ unionCodes := by
  have hfilter : Primrec fun p : List ℕ × List ℕ ↦
      p.2.filter fun x ↦ !(p.1.any (· == x)) := by
    have hpred : Primrec₂ fun (p : List ℕ × List ℕ) (x : ℕ) ↦ !(p.1.any (· == x)) :=
      (Primrec.not.comp (primrec_list_any (Primrec.fst.comp Primrec.fst)
        (Primrec.beq.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂)).to₂
    have hrev := Primrec.list_foldl
      (f := fun p : List ℕ × List ℕ ↦ p.2.reverse)
      (g := fun _ ↦ ([] : List ℕ))
      (h := fun (p : List ℕ × List ℕ) (acc_x : List ℕ × ℕ) ↦
        bif !(p.1.any (· == acc_x.2)) then acc_x.2 :: acc_x.1 else acc_x.1)
      (Primrec.list_reverse.comp Primrec.snd) (Primrec.const [])
      (Primrec.cond (hpred.comp Primrec.fst (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.snd)).to₂
    refine hrev.of_eq fun p ↦ ?_
    induction p.2 with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
        List.filter_cons]
      cases !(p.1.any (· == x)) <;> rfl
  exact (Primrec.list_append.comp Primrec.fst hfilter).to₂

/-- `resCodes` is primitive recursive. -/
theorem primrec_resCodes : Primrec resCodes := by
  let g : Unit → List (List ℕ) → Option (List ℕ) := fun _ hist ↦
    let c := hist.length; let q := c / 6; let r := c % 6
    let r1 := (hist[q.unpair.1]?).getD []
    let r2 := (hist[q.unpair.2]?).getD []
    some (bif c == 0 then [0]
      else bif r == 0 then [0]
      else bif r == 1 then [c]
      else bif r == 2 then r1.flatMap fun a ↦ r2.map (codeAnd a)
      else bif r == 3 then r1.flatMap fun a ↦ r2.map (codeOr a)
      else bif r == 4 then impResCodes r1 r2
      else unionCodes r1 r2)
  have hg : Primrec₂ g := by
    have hc : Primrec fun p : Unit × List (List ℕ) ↦ p.2.length :=
      Primrec.list_length.comp Primrec.snd
    have hq : Primrec fun p : Unit × List (List ℕ) ↦ p.2.length / 6 :=
      Primrec.nat_div.comp hc (Primrec.const 6)
    have hr : Primrec fun p : Unit × List (List ℕ) ↦ p.2.length % 6 :=
      Primrec.nat_mod.comp hc (Primrec.const 6)
    have hr1 : Primrec fun p : Unit × List (List ℕ) ↦
        (p.2[(p.2.length / 6).unpair.1]?).getD [] :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.fst.comp (Primrec.unpair.comp hq)))
        (Primrec.const [])
    have hr2 : Primrec fun p : Unit × List (List ℕ) ↦
        (p.2[(p.2.length / 6).unpair.2]?).getD [] :=
      Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.snd.comp (Primrec.unpair.comp hq)))
        (Primrec.const [])
    have hb0 : Primrec fun _ : Unit × List (List ℕ) ↦ ([0] : List ℕ) := Primrec.const [0]
    have hb1 : Primrec fun p : Unit × List (List ℕ) ↦ [p.2.length] :=
      Primrec.list_cons.comp hc (Primrec.const [])
    have hb2 := primrec_list_flatMap
      (g := fun (p : Unit × List (List ℕ)) (a : ℕ) ↦
        ((p.2[(p.2.length / 6).unpair.2]?).getD []).map (codeAnd a))
      hr1 (Primrec.list_map (hr2.comp Primrec.fst)
        (primrec_codeAnd.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    have hb3 := primrec_list_flatMap
      (g := fun (p : Unit × List (List ℕ)) (a : ℕ) ↦
        ((p.2[(p.2.length / 6).unpair.2]?).getD []).map (codeOr a))
      hr1 (Primrec.list_map (hr2.comp Primrec.fst)
        (primrec_codeOr.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
    have hb4 := primrec_impResCodes.comp hr1 hr2
    have hb5 := primrec_unionCodes.comp hr1 hr2
    exact (Primrec.option_some.comp
      (Primrec.cond (Primrec.beq.comp hc (Primrec.const 0)) hb0
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 0)) hb0
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 1)) hb1
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 2)) hb2
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 3)) hb3
      (Primrec.cond (Primrec.beq.comp hr (Primrec.const 4)) hb4 hb5))))))).to₂
  have h2 := Primrec.nat_strong_rec (fun (_ : Unit) (c : ℕ) ↦ resCodes c) hg fun _ c ↦ by
    simp only [g, List.length_map, List.length_range]
    congr 1
    conv_rhs => unfold resCodes
    by_cases hc : c = 0
    · subst hc; rfl
    · simp only [hc, ↓reduceDIte]
      have h0b : (c == 0) = false := beq_eq_false_iff_ne.mpr hc
      have h1 : (c / 6).unpair.1 < c := by have := Nat.unpair_left_le (c / 6); omega
      have h2 : (c / 6).unpair.2 < c := by have := Nat.unpair_right_le (c / 6); omega
      have hmod : c % 6 < 6 := Nat.mod_lt c (by decide)
      rcases (by omega : c % 6 = 0 ∨ c % 6 = 1 ∨ c % 6 = 2 ∨ c % 6 = 3 ∨ c % 6 = 4 ∨ c % 6 = 5)
        with hr | hr | hr | hr | hr | hr <;> simp [h0b, hr, h1, h2]
  exact h2.comp (Primrec.const ()) Primrec.id

end Decidability
end Papers.arxiv_1704_01866
