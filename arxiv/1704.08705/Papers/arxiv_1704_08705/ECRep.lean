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

public import Papers.arxiv_1704_08705.TermAncRep
public import Papers.arxiv_1704_08705.TupleBitFO
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Extended Connection Representation and Tree Ancestor-to-EC Conversion (Lemma 3.2)

Formalizes the extended connection representation (`ec(G)`) of a `k`-ordered graph `G` (Section 3.1
of `arXiv:1704.08705`):

* `liftEmpty`: lifts any pure numeric `FOMFormula emptyLanguage α` (such as the tuple arithmetic
  formulas from `TupleBitFO`) into `FOMFormula L α` for an arbitrary relational language `L`.
* `ECRel`, `ecLanguage`, `KOrderedGraph.withMarked`, `addrCode`, `ecMaxLen`,
  `KOrderedGraph.toECStructure`, and `KOrderedGraph.toECOrderedStruct`.
* Address-code combinatorics (`addrCode_bounds`, `addrCode_testBit_lt`, `addrCode_injective`,
  `addrCode_lt_of_length_le_ecMaxLen`, `addrCode_lt_pow_dim`, `addrCode_decode_iff`) and uniform
  chunking of `O(log n)`-length paths into `O(1)` atomic EC-or-edge steps (`ec_step_bound`).
* **Lemma 3.2 (`lem:anc-to-ec`)**: converting a `k`-ordered tree from ancestor representation to
  EC-representation is FOM-computable (`ancToECInterp`, `ancToECInterp_map`,
  `anc_to_ec_fomComputable`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

/-! ### Lifting `emptyLanguage` numeric FOM formulas to arbitrary vocabularies `L` -/

section LiftEmpty

private def liftEmptyTerm {L : FirstOrder.Language} {α : Type*} :
    (relOrderedLanguage emptyLanguage).Term α → (relOrderedLanguage L).Term α
  | .var a => .var a
  | .func f _ => match f with | .inl f => f.elim | .inr f => f.elim

private theorem realize_liftEmptyTerm {L : FirstOrder.Language} {n : ℕ} [L.Structure (Fin n)]
    {α : Type*} (v : α → Fin n) (t : (relOrderedLanguage emptyLanguage).Term α) :
    (liftEmptyTerm (L := L) t).realize v = t.realize v := by
  cases t with
  | var a => rfl
  | func f _ => cases f with | inl f => exact f.elim | inr f => exact f.elim

private def liftEmptyBounded {L : FirstOrder.Language} {α : Type*} :
    {m : ℕ} → (relOrderedLanguage emptyLanguage).BoundedFormula α m →
      (relOrderedLanguage L).BoundedFormula α m
  | _, .falsum => .falsum
  | _, .equal t₁ t₂ => .equal (liftEmptyTerm t₁) (liftEmptyTerm t₂)
  | _, .rel R ts =>
      match R with
      | .inl r => r.elim
      | .inr r => .rel (.inr r) fun i => liftEmptyTerm (ts i)
  | _, .imp φ ψ => .imp (liftEmptyBounded φ) (liftEmptyBounded ψ)
  | _, .all φ => .all (liftEmptyBounded φ)

private theorem realize_liftEmptyBounded {L : FirstOrder.Language} {n : ℕ} [L.Structure (Fin n)]
    {α : Type*} (v : α → Fin n) :
    ∀ {m : ℕ} (φ : (relOrderedLanguage emptyLanguage).BoundedFormula α m) (xs : Fin m → Fin n),
      (liftEmptyBounded (L := L) φ).Realize v xs ↔ φ.Realize v xs
  | _, .falsum, _ => Iff.rfl
  | _, .equal t₁ t₂, xs => by
      simp only [liftEmptyBounded, BoundedFormula.Realize, realize_liftEmptyTerm]
  | _, .rel R ts, xs => by
      cases R with
      | inl r => exact r.elim
      | inr r =>
          simp only [liftEmptyBounded, BoundedFormula.Realize, realize_liftEmptyTerm]
          rfl
  | _, .imp φ ψ, xs => by
      simp only [liftEmptyBounded, BoundedFormula.realize_imp,
        realize_liftEmptyBounded v φ xs, realize_liftEmptyBounded v ψ xs]
  | _, .all φ, xs => by
      simp only [liftEmptyBounded, BoundedFormula.realize_all]
      exact forall_congr' fun a => realize_liftEmptyBounded v φ (Fin.snoc xs a)

private def liftEmptyAux {L : FirstOrder.Language} :
    {Γ : List ℕ} → {α : Type} →
      Cslib.Logic.FO.Operator.Formula (relOrderedLanguage emptyLanguage) majShape Γ α →
      Γ = [] →
      FOMFormula L α
  | _, _, .ofFO φ, _ => .ofFO (liftEmptyBounded φ)
  | _, _, .rel r _, hΓ => nomatch (hΓ ▸ r)
  | _, _, .neg φ, hΓ => .neg (liftEmptyAux φ hΓ)
  | _, _, .conj φ ψ, hΓ => .conj (liftEmptyAux φ hΓ) (liftEmptyAux ψ hΓ)
  | _, _, .ex φ, hΓ => .ex (liftEmptyAux φ hΓ)
  | _, _, .op m body _, hΓ =>
      .op m (fun i => liftEmptyAux (body i) (by subst hΓ; rfl)) Fin.elim0

/-- Lift any pure-numeric `FOMFormula emptyLanguage α` into `FOMFormula L α`. -/
def liftEmpty {L : FirstOrder.Language} {α : Type}
    (φ : FOMFormula emptyLanguage α) : FOMFormula L α :=
  liftEmptyAux φ rfl

theorem isFO_liftEmpty {L : FirstOrder.Language} {α : Type}
    (φ : FOMFormula emptyLanguage α) (h : FOMFormula.IsFO φ) :
    FOMFormula.IsFO (liftEmpty (L := L) φ) := by
  have haux : ∀ {Γ : List ℕ} {β : Type}
      (ψ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage emptyLanguage) majShape Γ β)
      (hΓ : Γ = []),
      FOMFormula.IsFO ψ → FOMFormula.IsFO (liftEmptyAux (L := L) ψ hΓ) := by
    intro Γ β ψ
    induction ψ with
    | ofFO _ => intro _ _; trivial
    | rel r _ => intro hΓ _; exact nomatch (hΓ ▸ r)
    | neg _ ih => intro hΓ hψ; exact ih hΓ hψ
    | conj _ _ ih₁ ih₂ => intro hΓ hψ; exact ⟨ih₁ hΓ hψ.1, ih₂ hΓ hψ.2⟩
    | ex _ ih => intro hΓ hψ; exact ih hΓ hψ
    | op _ _ _ _ => intro _ hψ; exact hψ.elim
  exact haux φ rfl h

theorem realize_liftEmpty {L : FirstOrder.Language} {n : ℕ} [L.Structure (Fin n)]
    {α : Type} (φ : FOMFormula emptyLanguage α) (v : α → Fin n) :
    (liftEmpty (L := L) φ).Realize v ↔ φ.Realize v := by
  have haux : ∀ {Γ : List ℕ} {β : Type}
      (ψ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage emptyLanguage) majShape Γ β)
      (hΓ : Γ = []) (w : β → Fin n),
      (liftEmptyAux (L := L) ψ hΓ).Realize w ↔
        FOMFormula.Realize (L := emptyLanguage)
          (cast (congrArg (fun Γ' =>
            Cslib.Logic.FO.Operator.Formula (relOrderedLanguage emptyLanguage) majShape Γ' β) hΓ) ψ)
          w := by
    intro Γ β ψ
    induction ψ with
    | ofFO f =>
        intro hΓ w
        subst hΓ
        exact realize_liftEmptyBounded (L := L) w f Fin.elim0
    | rel r _ => intro hΓ _; exact nomatch (hΓ ▸ r)
    | neg _ ih => intro hΓ w; subst hΓ; exact not_congr (ih rfl w)
    | conj _ _ ih₁ ih₂ => intro hΓ w; subst hΓ; exact and_congr (ih₁ rfl w) (ih₂ rfl w)
    | ex _ ih =>
        intro hΓ w; subst hΓ
        exact exists_congr fun a => ih rfl (Option.elim · a w)
    | op m body _ ih =>
        intro hΓ w
        subst hΓ
        classical
        change Fintype.card (Fin n) ^ m < 2 * (Finset.univ.filter fun xs : Fin m → Fin n =>
            (liftEmptyAux (L := L) (body ⟨0, Nat.zero_lt_one⟩) rfl).Realize
              (Sum.elim w xs)).card ↔
          Fintype.card (Fin n) ^ m < 2 * (Finset.univ.filter fun xs : Fin m → Fin n =>
            FOMFormula.Realize (L := emptyLanguage) (body ⟨0, Nat.zero_lt_one⟩)
              (Sum.elim w xs)).card
        refine iff_of_eq (congrArg (fun c => Fintype.card (Fin n) ^ m < 2 * c)
          (congrArg Finset.card ?_))
        ext xs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ih ⟨0, Nat.zero_lt_one⟩ rfl (Sum.elim w xs)
  exact haux φ rfl v

end LiftEmpty

/-! ### EC-representation vocabulary and address-string encoding -/

/-- Relation symbols for the extended connection representation `ec(G)` of a `k`-ordered graph `G`:
ordered edges `E₁, …, Eₖ`, node labels `Pₐ`, and the ternary EC relation `ec(u, c, v)`. -/
inductive ECRel (k : ℕ) (A : Type*) : ℕ → Type _ where
  /-- The `i`-th binary edge relation `Eᵢ`. -/
  | edge (i : Fin k) : ECRel k A 2
  /-- The unary node-label relation `Pₐ`. -/
  | label (a : A) : ECRel k A 1
  /-- Ternary extended-connection relation `ec(u, code(ρ), v)`. -/
  | ec : ECRel k A 3
  deriving DecidableEq

/-- First-order relational vocabulary of `k`-ordered graphs in EC-representation. -/
@[expose] def ecLanguage (k : ℕ) (A : Type*) : FirstOrder.Language where
  Functions _ := Empty
  Relations := ECRel k A

instance (k : ℕ) (A : Type*) (n : ℕ) : IsEmpty ((ecLanguage k A).Functions n) :=
  inferInstanceAs (IsEmpty Empty)

instance (k : ℕ) (A : Type*) : (ecLanguage k A).IsRelational := fun _ => inferInstance

/-- Adjoin a distinguished-node unary predicate (`none` marks `v₀`, `some a` preserves `label a`)
to a `k`-ordered graph, representing a pointed graph `(G, v₀)` or a circuit with output gate. -/
@[expose] def KOrderedGraph.withMarked {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (v₀ : Fin n) : KOrderedGraph k (Option A) n where
  size_pos := G.size_pos
  succ := G.succ
  label u
    | none => u = v₀
    | some a => G.label u a

theorem KOrderedGraph.withMarked_succ {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (v₀ u : Fin n) (d : Fin k) : (G.withMarked v₀).succ u d = G.succ u d := by rfl

theorem KOrderedGraph.withMarked_label_none {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (v₀ u : Fin n) : (G.withMarked v₀).label u none ↔ u = v₀ := by rfl

theorem KOrderedGraph.withMarked_label_some {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    (v₀ u : Fin n) (a : A) : (G.withMarked v₀).label u (some a) ↔ G.label u a := by rfl

/-- Canonical binary-packed natural-number code of an address string `ρ ∈ (Fin k)*`:
`0` for `[]`, and `2^(|ρ|·b) + ∑_{j < |ρ|} ρ[j] · 2^(j·b)` for `ρ ≠ []`, where `b = bitWidth k`. -/
@[expose] def addrCode (k : ℕ) (ρ : List (Fin k)) : ℕ :=
  if ρ.isEmpty then 0
  else 2 ^ (ρ.length * bitWidth k) +
    ∑ j : Fin ρ.length, (ρ[j.val]).val * 2 ^ (j.val * bitWidth k)

/-- Maximum address-string length stored in `ec(G)` on an `n`-node `k`-ordered graph:
`0` if `n ≤ 1`, else `(⌊log₂(n - 1)⌋ - 1) / bitWidth k`. Every address string of length
`≤ ecMaxLen k n` has `addrCode k ρ < n`. -/
@[expose] def ecMaxLen (k n : ℕ) : ℕ :=
  if n ≤ 1 then 0 else (Nat.log 2 (n - 1) - 1) / bitWidth k

theorem ecMaxLen_eq (k n : ℕ) :
    ecMaxLen k n = if n ≤ 1 then 0 else (Nat.log 2 (n - 1) - 1) / bitWidth k := by rfl

theorem fin_lt_two_pow_bitWidth {k : ℕ} (d : Fin k) : d.val < 2 ^ bitWidth k := by
  by_cases hk : 2 ≤ k
  · exact lt_of_lt_of_le d.isLt (le_two_pow_bitWidth hk)
  · have : k = 1 := by have := d.isLt; omega
    subst this; have : d.val = 0 := Nat.lt_one_iff.mp d.isLt
    simp [bitWidth_eq]

theorem testBit_eq_false_of_lt {m i : ℕ} (h : m < 2 ^ i) : m.testBit i = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  rfl

@[simp] theorem addrCode_nil (k : ℕ) : addrCode k [] = 0 := rfl

private theorem sum_digits_lt_pow {b : ℕ} :
    ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < 2 ^ b) →
      ∑ j : Fin s, f j * 2 ^ (j.val * b) < 2 ^ (s * b)
  | 0, _, _ => by simp
  | s + 1, f, hf => by
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      have ih := sum_digits_lt_pow (b := b) (fun j : Fin s => f j.castSucc) (fun j => hf j.castSucc)
      have hlast : f (Fin.last s) + 1 ≤ 2 ^ b := hf (Fin.last s)
      have hpow : 2 ^ ((s + 1) * b) = 2 ^ b * 2 ^ (s * b) := by
        rw [Nat.add_mul, one_mul, pow_add, mul_comm]
      rw [hpow]
      have hmul : (f (Fin.last s) + 1) * 2 ^ (s * b) ≤ 2 ^ b * 2 ^ (s * b) :=
        Nat.mul_le_mul_right _ hlast
      have : (f (Fin.last s) + 1) * 2 ^ (s * b) = f (Fin.last s) * 2 ^ (s * b) + 2 ^ (s * b) := by
        ring
      simp only [Fin.val_castSucc]
      omega

theorem addrCode_bounds {k : ℕ} {ρ : List (Fin k)} (hρ : ρ ≠ []) :
    2 ^ (ρ.length * bitWidth k) ≤ addrCode k ρ ∧
      addrCode k ρ < 2 ^ (ρ.length * bitWidth k + 1) := by
  have hne : ρ.isEmpty = false := by cases ρ with | nil => exact absurd rfl hρ | cons _ _ => rfl
  simp only [addrCode, hne, Bool.false_eq_true, ↓reduceIte]
  have hsum : ∑ j : Fin ρ.length, (ρ[j.val]).val * 2 ^ (j.val * bitWidth k) <
      2 ^ (ρ.length * bitWidth k) :=
    sum_digits_lt_pow (fun j => (ρ[j.val]).val) (fun j => fin_lt_two_pow_bitWidth _)
  rw [pow_succ, mul_two]
  omega

theorem addrCode_pos_of_ne_nil {k : ℕ} {ρ : List (Fin k)} (hρ : ρ ≠ []) :
    0 < addrCode k ρ := by
  have h1 := (addrCode_bounds hρ).1
  have h2 : 0 < 2 ^ (ρ.length * bitWidth k) := Nat.pow_pos (by decide)
  omega

theorem addrCode_eq_zero_iff {k : ℕ} {ρ : List (Fin k)} :
    addrCode k ρ = 0 ↔ ρ = [] := by
  constructor
  · intro h; by_contra hne; have := addrCode_pos_of_ne_nil hne; omega
  · rintro rfl; rfl

theorem testBit_sum_digits {b : ℕ} :
    ∀ {s : ℕ} (f : Fin s → ℕ), (∀ j, f j < 2 ^ b) →
      ∀ (j : Fin s) (t : ℕ), t < b →
        (∑ i : Fin s, f i * 2 ^ (i.val * b)).testBit (j.val * b + t) = (f j).testBit t
  | 0, _, _, j, _, _ => j.elim0
  | s + 1, f, hf, j, t, ht => by
      rw [Fin.sum_univ_castSucc, Fin.val_last]
      simp only [Fin.val_castSucc]
      have hlo_lt : ∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b) < 2 ^ (s * b) :=
        sum_digits_lt_pow (fun i => f i.castSucc) (fun i => hf i.castSucc)
      by_cases hlast : j.val = s
      · have hj : j = Fin.last s := Fin.ext hlast
        subst hj
        simp only [Fin.val_last]
        have hge : s * b ≤ s * b + t := Nat.le_add_right _ _
        have hsub : s * b + t - s * b = t := Nat.add_sub_cancel_left _ _
        have hdiv : (∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b)) / 2 ^ (s * b) = 0 :=
          Nat.div_eq_of_lt hlo_lt
        rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
        have hmul_div :
            ((∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b)) + f (Fin.last s) * 2 ^ (s * b)) /
              2 ^ (s * b + t) = f (Fin.last s) / 2 ^ t := by
          rw [pow_add, ← Nat.div_div_eq_div_mul,
            Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2)), hdiv, zero_add]
        rw [hmul_div]
      · have hjlt : j.val < s := by have := j.isLt; omega
        have hpos_lt : j.val * b + t < s * b := by
          have : (j.val + 1) * b ≤ s * b := Nat.mul_le_mul_right b (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hterm : ((∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b)) +
            f (Fin.last s) * 2 ^ (s * b)).testBit (j.val * b + t) =
            (∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b)).testBit (j.val * b + t) := by
          have hpow : 2 ^ (s * b) =
            2 ^ (s * b - (j.val * b + t) - 1) * 2 * 2 ^ (j.val * b + t) := by
            rw [← pow_succ, ← pow_add]; congr 1; omega
          rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
          have hdiv :
              ((∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b)) + f (Fin.last s) * 2 ^ (s * b)) /
                2 ^ (j.val * b + t) =
              (∑ i : Fin s, f i.castSucc * 2 ^ (i.val * b)) / 2 ^ (j.val * b + t) +
                f (Fin.last s) * 2 ^ (s * b - (j.val * b + t) - 1) * 2 := by
            rw [hpow, ← mul_assoc, ← mul_assoc,
              Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
          rw [hdiv, Nat.add_mul_mod_self_right]
        rw [hterm]
        exact testBit_sum_digits (fun i : Fin s => f i.castSucc) (fun i => hf i.castSucc)
          ⟨j.val, hjlt⟩ t ht

theorem addrCode_testBit_lt {k : ℕ} {ρ : List (Fin k)} (j : Fin ρ.length) {t : ℕ}
    (ht : t < bitWidth k) :
    (addrCode k ρ).testBit (j.val * bitWidth k + t) = (ρ[j.val]).val.testBit t := by
  have hρ : ρ ≠ [] := by intro h; subst h; exact j.elim0
  have hne : ρ.isEmpty = false := by cases ρ with | nil => exact absurd rfl hρ | cons _ _ => rfl
  simp only [addrCode, hne, Bool.false_eq_true, ↓reduceIte]
  set b := bitWidth k
  have hpos_lt : j.val * b + t < ρ.length * b := by
    have : (j.val + 1) * b ≤ ρ.length * b := Nat.mul_le_mul_right b j.isLt
    rw [Nat.add_mul, one_mul] at this; omega
  have hlo : (2 ^ (ρ.length * b) +
      ∑ i : Fin ρ.length, (ρ[i.val]).val * 2 ^ (i.val * b)).testBit (j.val * b + t) =
      (∑ i : Fin ρ.length, (ρ[i.val]).val * 2 ^ (i.val * b)).testBit (j.val * b + t) := by
    have hpow : 2 ^ (ρ.length * b) =
        2 ^ (ρ.length * b - (j.val * b + t) - 1) * 2 * 2 ^ (j.val * b + t) := by
      rw [← pow_succ, ← pow_add]; congr 1; omega
    rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, add_comm]
    have hdiv :
        ((∑ i : Fin ρ.length, (ρ[i.val]).val * 2 ^ (i.val * b)) + 2 ^ (ρ.length * b)) /
          2 ^ (j.val * b + t) =
        (∑ i : Fin ρ.length, (ρ[i.val]).val * 2 ^ (i.val * b)) / 2 ^ (j.val * b + t) +
          2 ^ (ρ.length * b - (j.val * b + t) - 1) * 2 := by
      rw [hpow, Nat.add_mul_div_right _ _ (Nat.pow_pos (by decide : 0 < 2))]
    rw [hdiv, Nat.add_mul_mod_self_right]
  rw [hlo]
  exact testBit_sum_digits (fun i : Fin ρ.length => (ρ[i.val]).val)
    (fun i => fin_lt_two_pow_bitWidth _) j t ht

theorem addrCode_testBit_top {k : ℕ} {ρ : List (Fin k)} (hρ : ρ ≠ []) :
    (addrCode k ρ).testBit (ρ.length * bitWidth k) = true := by
  obtain ⟨hle, hlt⟩ := addrCode_bounds hρ
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hdiv : addrCode k ρ / 2 ^ (ρ.length * bitWidth k) = 1 := by
    rw [pow_succ, mul_two] at hlt
    exact Nat.div_eq_of_lt_le (by simpa using hle) (by simpa [two_mul] using hlt)
  simp [hdiv]

theorem addrCode_testBit_gt {k : ℕ} {ρ : List (Fin k)} {p : ℕ}
    (hp : ρ.length * bitWidth k < p) :
    (addrCode k ρ).testBit p = false := by
  by_cases hρ : ρ = []
  · subst hρ; simp [addrCode]
  · have hlt := (addrCode_bounds hρ).2
    have hle : 2 ^ (ρ.length * bitWidth k + 1) ≤ 2 ^ p :=
      Nat.pow_le_pow_right (by decide) hp
    exact testBit_eq_false_of_lt (lt_of_lt_of_le hlt hle)

theorem addrCode_log {k : ℕ} {ρ : List (Fin k)} (hρ : ρ ≠ []) :
    Nat.log 2 (addrCode k ρ) = ρ.length * bitWidth k := by
  obtain ⟨hle, hlt⟩ := addrCode_bounds hρ
  exact (Nat.log_eq_iff (Or.inr ⟨by decide, by have := addrCode_pos_of_ne_nil hρ; omega⟩)).mpr
    ⟨hle, hlt⟩

theorem addrCode_injective (k : ℕ) : Function.Injective (addrCode k) := by
  intro ρ₁ ρ₂ heq
  by_cases h1 : ρ₁ = []
  · subst h1
    exact ((addrCode_eq_zero_iff).mp heq.symm).symm
  · have h2 : ρ₂ ≠ [] := fun h => h1 ((addrCode_eq_zero_iff).mp (heq.trans (by simp [h])))
    have hlog : ρ₁.length * bitWidth k = ρ₂.length * bitWidth k := by
      rw [← addrCode_log h1, ← addrCode_log h2, heq]
    have hlen : ρ₁.length = ρ₂.length :=
      Nat.eq_of_mul_eq_mul_right (bitWidth_pos k) hlog
    refine List.ext_getElem hlen fun i hi₁ hi₂ => Fin.ext (Nat.eq_of_testBit_eq fun t => ?_)
    by_cases ht : t < bitWidth k
    · have hb1 := addrCode_testBit_lt (k := k) (ρ := ρ₁) ⟨i, hi₁⟩ ht
      have hb2 := addrCode_testBit_lt (k := k) (ρ := ρ₂) ⟨i, hi₂⟩ ht
      rw [← hb1, ← hb2, heq]
    · have hlt1 : (ρ₁[i]'hi₁).val < 2 ^ t :=
        lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
      have hlt2 : (ρ₂[i]'hi₂).val < 2 ^ t :=
        lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
      rw [testBit_eq_false_of_lt hlt1, testBit_eq_false_of_lt hlt2]

private theorem ecMaxLen_mul_le {k n m : ℕ} (hpos : 0 < m) (hlen : m ≤ ecMaxLen k n) :
    2 ≤ n ∧ m * bitWidth k ≤ Nat.log 2 (n - 1) - 1 ∧ 1 ≤ Nat.log 2 (n - 1) := by
  have hb := bitWidth_pos k
  have hge1 : 1 ≤ ecMaxLen k n := le_trans hpos hlen
  have hn2 : 2 ≤ n := by
    by_contra h; unfold ecMaxLen at hge1; simp [show n ≤ 1 by omega] at hge1
  unfold ecMaxLen at hlen
  simp only [show ¬ n ≤ 1 by omega, ↓reduceIte] at hlen
  have hmul : m * bitWidth k ≤ Nat.log 2 (n - 1) - 1 :=
    (Nat.le_div_iff_mul_le hb).mp hlen
  have hlog_ge : 1 ≤ Nat.log 2 (n - 1) := by
    have : 1 ≤ m * bitWidth k := Nat.mul_pos hpos hb; omega
  exact ⟨hn2, hmul, hlog_ge⟩

theorem addrCode_lt_of_length_le_ecMaxLen {k n : ℕ} (hn : 0 < n) {ρ : List (Fin k)}
    (hlen : ρ.length ≤ ecMaxLen k n) :
    addrCode k ρ < n := by
  by_cases hρ : ρ = []
  · subst hρ; simpa using hn
  · have hpos : 0 < ρ.length := List.length_pos_iff.mpr hρ
    obtain ⟨hn2, hmul, hlog_ge⟩ := ecMaxLen_mul_le hpos hlen
    have hexp : ρ.length * bitWidth k + 1 ≤ Nat.log 2 (n - 1) := by omega
    have hlt := (addrCode_bounds hρ).2
    have hpow : 2 ^ (ρ.length * bitWidth k + 1) ≤ 2 ^ Nat.log 2 (n - 1) :=
      Nat.pow_le_pow_right (by decide) hexp
    have hlog_le : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
    omega

/-- Dimension constant `(c + d) * bitWidth k + 1` so that `addrCode k ρ < n ^ D` holds for every
`n ≥ 2` and every path `ρ` of length `≤ c * Nat.log 2 n + d`. -/
@[expose] def addrTupleDim (k c d : ℕ) : ℕ :=
  (c + d) * bitWidth k + 1

theorem addrTupleDim_eq (k c d : ℕ) : addrTupleDim k c d = (c + d) * bitWidth k + 1 := by rfl

theorem addrTupleDim_pos (k c d : ℕ) : 0 < addrTupleDim k c d := by
  unfold addrTupleDim; omega

theorem addrCode_lt_pow_dim {k n c d : ℕ} (hn : 2 ≤ n) {ρ : List (Fin k)}
    (hlen : ρ.length ≤ c * Nat.log 2 n + d) :
    addrCode k ρ < n ^ addrTupleDim k c d := by
  by_cases hρ : ρ = []
  · subst hρ; exact Nat.pow_pos (by omega)
  · have hlt := (addrCode_bounds hρ).2
    have hb := bitWidth_pos k
    have hexp : ρ.length * bitWidth k + 1 ≤
        (c * bitWidth k) * Nat.log 2 n + (d * bitWidth k + 1) := by
      have : ρ.length * bitWidth k ≤ (c * Nat.log 2 n + d) * bitWidth k :=
        Nat.mul_le_mul_right _ hlen
      linarith
    have h1 : 2 ^ (ρ.length * bitWidth k + 1) ≤
        2 ^ ((c * bitWidth k) * Nat.log 2 n + (d * bitWidth k + 1)) :=
      Nat.pow_le_pow_right (by decide) hexp
    have h2 : 2 ^ ((c * bitWidth k) * Nat.log 2 n + (d * bitWidth k + 1)) =
        (2 ^ Nat.log 2 n) ^ (c * bitWidth k) * 2 ^ (d * bitWidth k + 1) := by
      rw [pow_add, mul_comm (c * bitWidth k), pow_mul]
    have h3 : (2 ^ Nat.log 2 n) ^ (c * bitWidth k) ≤ n ^ (c * bitWidth k) :=
      Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
    have h4 : 2 ^ (d * bitWidth k + 1) ≤ n ^ (d * bitWidth k + 1) :=
      Nat.pow_le_pow_left hn _
    have h5 : n ^ (c * bitWidth k) * n ^ (d * bitWidth k + 1) = n ^ addrTupleDim k c d := by
      rw [← pow_add]; congr 1; unfold addrTupleDim; ring
    calc addrCode k ρ < 2 ^ (ρ.length * bitWidth k + 1) := hlt
      _ ≤ n ^ addrTupleDim k c d := by
          rw [← h5]
          exact h1.trans (h2 ▸ Nat.mul_le_mul h3 h4)

/-- Bit-level characterization of a positive integer `x` being `addrCode k ρ` for a non-empty
address string `ρ` of length `s = h / bitWidth k ≥ 1` with `h = Nat.log 2 x`. -/
theorem exists_addrCode_of_bits {k x h : ℕ} (hhi : 2 ^ h ≤ x ∧ x < 2 ^ (h + 1))
    (hh_pos : 0 < h) (hdiv : h % bitWidth k = 0)
    (hdig : ∀ j : ℕ, j < h / bitWidth k →
      ∃ d : Fin k, ∀ t : ℕ, t < bitWidth k → x.testBit (j * bitWidth k + t) = d.val.testBit t) :
    ∃ ρ : List (Fin k), ρ.length = h / bitWidth k ∧ addrCode k ρ = x := by
  classical
  set b := bitWidth k
  have hb : 0 < b := bitWidth_pos k
  set s := h / b
  have hs_mul : s * b = h := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hdiv)
  have hs_pos : 0 < s := by
    by_contra h0
    have hs0 : s = 0 := Nat.eq_zero_of_not_pos h0
    rw [hs0, zero_mul] at hs_mul; omega
  let dFun : Fin s → Fin k := fun j => Classical.choose (hdig j.val j.isLt)
  have hdFun : ∀ (j : Fin s) (t : ℕ), t < b →
      x.testBit (j.val * b + t) = (dFun j).val.testBit t :=
    fun j t ht => Classical.choose_spec (hdig j.val j.isLt) t ht
  let ρ : List (Fin k) := List.ofFn dFun
  have hρ_len : ρ.length = s := List.length_ofFn
  have hρ_ne : ρ ≠ [] := List.length_pos_iff.mp (hρ_len ▸ hs_pos)
  refine ⟨ρ, hρ_len, Nat.eq_of_testBit_eq fun p => ?_⟩
  rcases lt_trichotomy p h with hlt | rfl | hgt
  · have hj_lt : p / b < s := by
      have : p / b < h / b := (Nat.div_lt_iff_lt_mul hb).mpr (by rw [hs_mul]; exact hlt)
      exact this
    have ht_lt : p % b < b := Nat.mod_lt p hb
    have hp_eq : p = (p / b) * b + p % b := by
      have := Nat.div_add_mod p b; rw [mul_comm]; omega
    rw [hp_eq]
    have h1 := addrCode_testBit_lt (k := k) (ρ := ρ) ⟨p / b, hρ_len.symm ▸ hj_lt⟩ ht_lt
    have hget : ρ[p / b]'(hρ_len.symm ▸ hj_lt) = dFun ⟨p / b, hj_lt⟩ := by simp [ρ]
    rw [h1, hget, ← hdFun ⟨p / b, hj_lt⟩ (p % b) ht_lt]
  · rw [← hs_mul, ← hρ_len, addrCode_testBit_top hρ_ne]
    rw [hρ_len, hs_mul, Nat.testBit_eq_decide_div_mod_eq]
    have hdiv1 : x / 2 ^ p = 1 := by
      rw [pow_succ, mul_two] at hhi
      exact Nat.div_eq_of_lt_le (by simpa using hhi.1) (by simpa [two_mul] using hhi.2)
    simp [hdiv1]
  · rw [addrCode_testBit_gt (by rw [hρ_len, hs_mul]; exact hgt)]
    have hle : 2 ^ (h + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by decide) hgt
    exact (testBit_eq_false_of_lt (lt_of_lt_of_le hhi.2 hle)).symm

/-- Number of atomic EC-or-edge steps sufficient to follow any path of length
`≤ c * Nat.log 2 n + d` in an `n`-node `k`-ordered graph (valid for ALL `n ≥ 1`). -/
@[expose] def ecStepBudget (k c d : ℕ) : ℕ :=
  c * (2 * bitWidth k + 1) + d

/-- Any path of length `s ≤ c * Nat.log 2 n + d` (`n ≥ 1`) splits into at most
`ecStepBudget k c d` slices, each of length `≤ max 1 (ecMaxLen k n)`. -/
theorem ec_step_bound {k n c d s : ℕ} (hn : 0 < n) (hs : s ≤ c * Nat.log 2 n + d) :
    s ≤ ecStepBudget k c d * max 1 (ecMaxLen k n) := by
  set b := bitWidth k
  have hb : 0 < b := bitWidth_pos k
  by_cases hn1 : n = 1
  · subst hn1
    have hlog : Nat.log 2 1 = 0 := by decide
    rw [hlog, mul_zero, zero_add] at hs
    have h1 : 1 ≤ max 1 (ecMaxLen k 1) := le_max_left _ _
    have h2 : d ≤ ecStepBudget k c d := by unfold ecStepBudget; omega
    calc s ≤ d := hs
      _ ≤ ecStepBudget k c d := h2
      _ = ecStepBudget k c d * 1 := (mul_one _).symm
      _ ≤ ecStepBudget k c d * max 1 (ecMaxLen k 1) := Nat.mul_le_mul_left _ h1
  · have hn2 : 2 ≤ n := by omega
    set hmax := Nat.log 2 (n - 1)
    have hlog_le : Nat.log 2 n ≤ hmax + 1 := by
      have h1 : n - 1 < 2 ^ (hmax + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
      have h2 : n ≤ 2 ^ (hmax + 1) := by omega
      by_cases heq : n = 2 ^ (hmax + 1)
      · rw [heq, Nat.log_pow (by decide)]
      · have hlt : n < 2 ^ (hmax + 1) := lt_of_le_of_ne h2 heq
        have := Nat.log_lt_of_lt_pow (by omega) hlt; omega
    by_cases hsmall : hmax ≤ 2 * b
    · have h1 : 1 ≤ max 1 (ecMaxLen k n) := le_max_left _ _
      have hs' : s ≤ ecStepBudget k c d := by
        unfold ecStepBudget
        have : c * Nat.log 2 n ≤ c * (2 * bitWidth k + 1) := Nat.mul_le_mul_left c (by omega)
        omega
      exact hs'.trans (by simpa using Nat.mul_le_mul_left (ecStepBudget k c d) h1)
    · have hbig : 2 * b + 1 ≤ hmax := by omega
      have hL_eq : ecMaxLen k n = (hmax - 1) / b := by
        unfold ecMaxLen; simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]; rfl
      set L := ecMaxLen k n
      have hL2 : 2 ≤ L := by
        rw [show L = (hmax - 1) / b from hL_eq]
        exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
      have hdiv_mod : L * b + (hmax - 1) % b = hmax - 1 := by
        rw [show L = (hmax - 1) / b from hL_eq, mul_comm]; exact Nat.div_add_mod _ _
      have hmod_lt : (hmax - 1) % b < b := Nat.mod_lt _ hb
      have hhmax_le : Nat.log 2 n ≤ (2 * b) * L := by
        have h2b : 2 * b ≤ L * b := Nat.mul_le_mul_right b hL2
        have hmul : (2 * b) * L = L * b + L * b := by ring
        omega
      have hmax_ge : L ≤ max 1 L := le_max_right _ _
      have hmul1 : c * Nat.log 2 n ≤ c * (2 * b + 1) * L := by
        have h1 : c * Nat.log 2 n ≤ c * ((2 * b) * L) := Nat.mul_le_mul_left c hhmax_le
        have h2 : c * (2 * b) ≤ c * (2 * b + 1) := Nat.mul_le_mul_left c (by omega)
        calc c * Nat.log 2 n ≤ c * (2 * b) * L := by rwa [mul_assoc]
          _ ≤ c * (2 * b + 1) * L := Nat.mul_le_mul_right L h2
      have hd_le : d ≤ d * L := by
        have : 1 ≤ L := by omega
        simpa using Nat.mul_le_mul_left d this
      calc s ≤ c * Nat.log 2 n + d := hs
        _ ≤ c * (2 * b + 1) * L + d * L := Nat.add_le_add hmul1 hd_le
        _ = ecStepBudget k c d * L := by unfold ecStepBudget; ring
        _ ≤ ecStepBudget k c d * max 1 L := Nat.mul_le_mul_left _ hmax_ge

/-! ### EC-representation `Structure` and `OrderedStruct` of a `k`-ordered graph -/

namespace KOrderedGraph

variable {k n : ℕ} {A : Type*}

/-- First-order `ecLanguage k A`-structure representing `ec(G)` on `Fin n`. -/
@[instance_reducible, expose]
def toECStructure (G : KOrderedGraph k A n) : (ecLanguage k A).Structure (Fin n) where
  funMap f := f.elim
  RelMap := fun {r} R xs => match r, R with
    | _, .edge i => G.succ (xs 0) i = some (xs 1)
    | _, .label a => G.label (xs 0) a
    | _, .ec =>
        ∃ ρ : List (Fin k), ρ.length ≤ ecMaxLen k n ∧
          addrCode k ρ = (xs 1).val ∧ G.follow (xs 0) ρ = some (xs 2)

/-- `OrderedStruct` packaging `ec(G)` on `Fin n`. -/
@[expose] def toECOrderedStruct (G : KOrderedGraph k A n) : OrderedStruct (ecLanguage k A) where
  size := n
  size_pos := G.size_pos
  input := G.toECStructure

end KOrderedGraph

theorem realize_ecEdge {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    {α : Type} (i : Fin k) (u v : α) (env : α → Fin n) :
    (FOMFormula.inputRel (L := ecLanguage k A) (ECRel.edge i)
      (fun j : Fin 2 => if j.val = 0 then u else v)).Realize (inst := G.toECStructure) env ↔
      G.succ (env u) i = some (env v) := by
  let _ := G.toECStructure
  exact FOMFormula.realize_inputRel (L := ecLanguage k A) (ECRel.edge i)
    (fun j : Fin 2 => if j.val = 0 then u else v) env

theorem realize_ecLabel {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    {α : Type} (a : A) (u : α) (env : α → Fin n) :
    (FOMFormula.inputRel (L := ecLanguage k A) (ECRel.label a) fun _ => u).Realize
      (inst := G.toECStructure) env ↔
      G.label (env u) a := by
  let _ := G.toECStructure
  exact FOMFormula.realize_inputRel (L := ecLanguage k A) (ECRel.label a) (fun _ => u) env

theorem realize_ecRel {k n : ℕ} {A : Type*} (G : KOrderedGraph k A n)
    {α : Type} (u c v : α) (env : α → Fin n) :
    (FOMFormula.inputRel (L := ecLanguage k A) ECRel.ec
      (fun j : Fin 3 => if j.val = 0 then u else if j.val = 1 then c else v)).Realize
        (inst := G.toECStructure) env ↔
      ∃ ρ : List (Fin k), ρ.length ≤ ecMaxLen k n ∧
        addrCode k ρ = (env c).val ∧ G.follow (env u) ρ = some (env v) := by
  let _ := G.toECStructure
  exact FOMFormula.realize_inputRel (L := ecLanguage k A) ECRel.ec
    (fun j : Fin 3 => if j.val = 0 then u else if j.val = 1 then c else v) env

/-! ### Pure `IsFO` single-element EC-address formulas -/

section SingleElemAddrFO

variable {L : FirstOrder.Language} [L.IsRelational]

/-- Pure `IsFO` formula expressing `(v y).val = (v x).val + c` for a compile-time constant `c`,
valid for all `n ≥ 1`. -/
def addConstFOM {α : Type} : ℕ → α → α → FOMFormula L α
  | 0, x, y => FOMFormula.eq x y
  | c + 1, x, y =>
      FOMFormula.ex (FOMFormula.and (addConstFOM c (some x) none) (FOMFormula.isSucc none (some y)))

omit [L.IsRelational] in
theorem isFO_addConstFOM {α : Type} : ∀ (c : ℕ) (x y : α),
    FOMFormula.IsFO (addConstFOM (L := L) c x y)
  | 0, _, _ => FOMFormula.isFO_eq _ _
  | c + 1, x, _ => ⟨isFO_addConstFOM c (some x) none, FOMFormula.isFO_isSucc _ _⟩

omit [L.IsRelational] in
theorem realize_addConstFOM {n : ℕ} [L.Structure (Fin n)] {α : Type} :
    ∀ (c : ℕ) (x y : α) (v : α → Fin n),
      (addConstFOM (L := L) c x y).Realize v ↔ (v y).val = (v x).val + c
  | 0, _, _, _ => by simp [addConstFOM, Fin.ext_iff, eq_comm]
  | c + 1, x, _, v => by
      simp only [addConstFOM, FOMFormula.realize_ex, FOMFormula.realize_and,
        realize_addConstFOM c, FOMFormula.realize_isSucc, Option.elim_some, Option.elim_none]
      constructor
      · rintro ⟨z, h1, h2⟩; omega
      · intro h
        exact ⟨⟨(v x).val + c, by omega⟩, rfl, by dsimp; omega⟩

/-- Pure `IsFO` formula asserting that the `bitWidth k` bits of `x` starting at bit-offset `jb`
equal `d : Fin k` (provided `jb + bitWidth k ≤ n`). -/
noncomputable def hasDigitAtFOM {α : Type} (k : ℕ) (d : Fin k) (x jb : α) : FOMFormula L α :=
  FOMFormula.iAnd fun t : Fin (bitWidth k) =>
    FOMFormula.ex (FOMFormula.and (addConstFOM t.val (some jb) none)
      (if d.val.testBit t.val then FOMFormula.bit (some x) none
       else FOMFormula.not (FOMFormula.bit (some x) none)))

omit [L.IsRelational] in
theorem isFO_hasDigitAtFOM {α : Type} (k : ℕ) (d : Fin k) (x jb : α) :
    FOMFormula.IsFO (hasDigitAtFOM (L := L) k d x jb) :=
  FOMFormula.isFO_iAnd _ fun t =>
    ⟨isFO_addConstFOM t.val _ _, by
      split_ifs <;> exact FOMFormula.isFO_bit _ _⟩

omit [L.IsRelational] in
theorem realize_hasDigitAtFOM {n : ℕ} [L.Structure (Fin n)] {α : Type} (k : ℕ) (d : Fin k)
    (x jb : α) (v : α → Fin n) (hbd : (v jb).val + bitWidth k ≤ n) :
    (hasDigitAtFOM (L := L) k d x jb).Realize v ↔
      ∀ t : ℕ, t < bitWidth k → (v x).val.testBit ((v jb).val + t) = d.val.testBit t := by
  simp only [hasDigitAtFOM, FOMFormula.realize_iAnd, FOMFormula.realize_ex, FOMFormula.realize_and,
    realize_addConstFOM, Option.elim_some, Option.elim_none]
  constructor
  · intro h t ht
    obtain ⟨pos, hpos, hb⟩ := h ⟨t, ht⟩
    rw [← hpos]
    cases hdt : d.val.testBit t
    · simp only [hdt, Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_not,
        FOMFormula.realize_bit, Option.elim_some, Option.elim_none] at hb
      exact Bool.eq_false_iff.mpr hb
    · simp only [hdt, ↓reduceIte, FOMFormula.realize_bit, Option.elim_some, Option.elim_none] at hb
      exact hb
  · intro h t
    refine ⟨⟨(v jb).val + t.val, by have := t.isLt; omega⟩, rfl, ?_⟩
    have ht := h t.val t.isLt
    cases hdt : d.val.testBit t.val
    · simp only [Bool.false_eq_true, ↓reduceIte, FOMFormula.realize_not,
        FOMFormula.realize_bit, Option.elim_some, Option.elim_none]
      rw [ht, hdt]; simp
    · simp only [↓reduceIte, FOMFormula.realize_bit, Option.elim_some, Option.elim_none]
      rw [ht, hdt]

/-- Pure `IsFO` formula asserting that `x` is `addrCode k ρ` for a non-empty address string `ρ`
of length `1 ≤ |ρ| ≤ ecMaxLen k n` with highest bit `h = |ρ| · bitWidth k`. -/
noncomputable def isValidNonEmptyECAddrWithHighFOM {α : Type} (k : ℕ) (x h : α) : FOMFormula L α :=
  FOMFormula.and (FOMFormula.not (FOMFormula.isZero x))
    (FOMFormula.and (FOMFormula.highestBitFOM x h)
      (FOMFormula.and (FOMFormula.not (FOMFormula.isZero h))
        (FOMFormula.and
          (FOMFormula.ex (FOMFormula.and (FOMFormula.isMax none)
            (FOMFormula.ex (FOMFormula.and (FOMFormula.highestBitFOM (some none) none)
              (FOMFormula.lt (some (some h)) none)))))
          (FOMFormula.and
            (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
              (FOMFormula.modNatEqFOM (bitWidth k) (some h) none)))
            (FOMFormula.all (FOMFormula.imp
              (FOMFormula.and (FOMFormula.lt none (some h))
                (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
                  (FOMFormula.modNatEqFOM (bitWidth k) (some none) none))))
              (FOMFormula.iOr fun d : Fin k => hasDigitAtFOM k d (some x) none)))))))

theorem isFO_isValidNonEmptyECAddrWithHighFOM {α : Type} (k : ℕ) (x h : α) :
    FOMFormula.IsFO (isValidNonEmptyECAddrWithHighFOM (L := L) k x h) :=
  ⟨FOMFormula.isFO_isZero _,
    ⟨FOMFormula.isFO_highestBitFOM _ _,
      ⟨FOMFormula.isFO_isZero _,
        ⟨⟨FOMFormula.isFO_isMax _, ⟨FOMFormula.isFO_highestBitFOM _ _, FOMFormula.isFO_lt _ _⟩⟩,
          ⟨⟨FOMFormula.isFO_isZero _, FOMFormula.isFO_modNatEqFOM _ _ _⟩,
            ⟨⟨FOMFormula.isFO_lt _ _, ⟨FOMFormula.isFO_isZero _,
              FOMFormula.isFO_modNatEqFOM _ _ _⟩⟩,
              FOMFormula.isFO_iOr _ fun d => isFO_hasDigitAtFOM k d _ _⟩⟩⟩⟩⟩⟩

theorem realize_isValidNonEmptyECAddrWithHighFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {α : Type} (k : ℕ) (x h : α) (v : α → Fin n) :
    (isValidNonEmptyECAddrWithHighFOM (L := L) k x h).Realize v ↔
      ∃ ρ : List (Fin k), ρ ≠ [] ∧ ρ.length ≤ ecMaxLen k n ∧
        addrCode k ρ = (v x).val ∧ (v h).val = ρ.length * bitWidth k := by
  have hb := bitWidth_pos k
  simp only [isValidNonEmptyECAddrWithHighFOM, FOMFormula.realize_and, FOMFormula.realize_not,
    FOMFormula.realize_isZero, FOMFormula.realize_highestBitFOM hn, FOMFormula.realize_ex,
    FOMFormula.realize_isMax, FOMFormula.realize_lt, FOMFormula.realize_modNatEqFOM hn hb,
    FOMFormula.realize_all, FOMFormula.realize_imp, FOMFormula.realize_iOr,
    Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨hx0, hhi, hh0, ⟨mx, hmx, hmax, hhmax, hh_lt⟩, ⟨z0, hz0, hmod⟩, hdig⟩
    have hn2 : 2 ≤ n := by omega
    have hhmax_eq : hmax.val = Nat.log 2 (n - 1) := by
      have h1 : 2 ^ hmax.val ≤ n - 1 ∧ n - 1 < 2 ^ (hmax.val + 1) := by omega
      exact ((Nat.log_eq_iff (Or.inr ⟨by decide, by omega⟩)).mpr h1).symm
    have hmod0 : (v h).val % bitWidth k = 0 := by omega
    have hdig' : ∀ j : ℕ, j < (v h).val / bitWidth k →
        ∃ d : Fin k, ∀ t : ℕ, t < bitWidth k →
          (v x).val.testBit (j * bitWidth k + t) = d.val.testBit t := by
      intro j hj
      have hjb_lt_h : j * bitWidth k < (v h).val := by
        have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
        have : (j + 1) * bitWidth k ≤ ((v h).val / bitWidth k) * bitWidth k :=
          Nat.mul_le_mul_right _ hj
        rw [Nat.add_mul, one_mul] at this; omega
      have hjb_lt_n : j * bitWidth k < n := lt_trans hjb_lt_h (v h).isLt
      have hjb_bd : j * bitWidth k + bitWidth k ≤ n := by
        have := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
        have : (j + 1) * bitWidth k ≤ (v h).val := by
          calc (j + 1) * bitWidth k ≤ ((v h).val / bitWidth k) * bitWidth k :=
                Nat.mul_le_mul_right _ hj
            _ = (v h).val := this
        rw [Nat.add_mul, one_mul] at this
        have := (v h).isLt; omega
      obtain ⟨d, hd⟩ := hdig ⟨j * bitWidth k, hjb_lt_n⟩
        ⟨hjb_lt_h, ⟨⟨0, hn⟩, rfl, by simp [Nat.mul_mod_left]⟩⟩
      refine ⟨d, ?_⟩
      exact (realize_hasDigitAtFOM k d (some x) none (Option.elim · ⟨j * bitWidth k, hjb_lt_n⟩ v)
        hjb_bd).mp hd
    obtain ⟨ρ, hlen, hcode⟩ := exists_addrCode_of_bits hhi (by omega) hmod0 hdig'
    have hmul : ρ.length * bitWidth k = (v h).val := by
      rw [hlen]; exact Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hmod0)
    have hρne : ρ ≠ [] := by
      intro hnil; rw [hnil, List.length_nil, zero_mul] at hmul; omega
    have hle_max : ρ.length ≤ ecMaxLen k n := by
      unfold ecMaxLen
      simp only [show ¬ n ≤ 1 by omega, ↓reduceIte]
      exact (Nat.le_div_iff_mul_le hb).mpr (by omega)
    exact ⟨ρ, hρne, hle_max, hcode, hmul.symm⟩
  · rintro ⟨ρ, hρne, hlen, hcode, hh⟩
    have hpos : 0 < ρ.length := List.length_pos_iff.mpr hρne
    obtain ⟨hn2, hmul_le, hlog_pos⟩ := ecMaxLen_mul_le hpos hlen
    have hlog_lt : Nat.log 2 (n - 1) < n := by
      have h1 : 2 ^ Nat.log 2 (n - 1) ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
      have h2 : Nat.log 2 (n - 1) < 2 ^ Nat.log 2 (n - 1) := Nat.lt_two_pow_self
      omega
    have hbounds := addrCode_bounds hρne
    refine ⟨by have := addrCode_pos_of_ne_nil hρne; omega,
      ⟨by rw [← hcode, hh]; exact hbounds.1, by rw [← hcode, hh]; exact hbounds.2⟩,
      by have : 0 < ρ.length * bitWidth k := Nat.mul_pos hpos hb; omega,
      ⟨⟨n - 1, by omega⟩, rfl, ⟨Nat.log 2 (n - 1), hlog_lt⟩,
        ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by decide) (n - 1)⟩,
        by change (v h).val < Nat.log 2 (n - 1); omega⟩,
      ⟨⟨0, hn⟩, rfl, by rw [hh]; exact (Nat.mul_mod_left _ _).symm⟩, ?_⟩
    intro jb ⟨hjb_lt, z0, hz0, hjb_mod⟩
    have hjb_div : jb.val % bitWidth k = 0 := by omega
    set j := jb.val / bitWidth k
    have hj_mul : j * bitWidth k = jb.val := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hjb_div)
    have hj_lt : j < ρ.length := by
      by_contra hge; push Not at hge
      have : ρ.length * bitWidth k ≤ j * bitWidth k := Nat.mul_le_mul_right _ hge
      omega
    have hjb_bd : jb.val + bitWidth k ≤ n := by
      have : (j + 1) * bitWidth k ≤ ρ.length * bitWidth k := Nat.mul_le_mul_right _ hj_lt
      rw [Nat.add_mul, one_mul, hj_mul] at this
      have := (v h).isLt; omega
    refine ⟨ρ[j]'hj_lt, ?_⟩
    rw [realize_hasDigitAtFOM k _ (some x) none (Option.elim · jb v) hjb_bd]
    intro t ht
    simp only [Option.elim_some, Option.elim_none, ← hcode, ← hj_mul]
    exact addrCode_testBit_lt (k := k) (ρ := ρ) ⟨j, hj_lt⟩ ht

/-- Pure `IsFO` formula asserting that `x` is a valid non-empty EC address code
(`1 ≤ |ρ| ≤ ecMaxLen`). -/
noncomputable def isValidNonEmptyECAddrFOM {α : Type} (k : ℕ) (x : α) : FOMFormula L α :=
  FOMFormula.ex (isValidNonEmptyECAddrWithHighFOM k (some x) none)

theorem isFO_isValidNonEmptyECAddrFOM {α : Type} (k : ℕ) (x : α) :
    FOMFormula.IsFO (isValidNonEmptyECAddrFOM (L := L) k x) :=
  isFO_isValidNonEmptyECAddrWithHighFOM k _ _

theorem realize_isValidNonEmptyECAddrFOM {n : ℕ} (hn : 0 < n) [L.Structure (Fin n)]
    {α : Type} (k : ℕ) (x : α) (v : α → Fin n) :
    (isValidNonEmptyECAddrFOM (L := L) k x).Realize v ↔
      ∃ ρ : List (Fin k), ρ ≠ [] ∧ ρ.length ≤ ecMaxLen k n ∧ addrCode k ρ = (v x).val := by
  simp only [isValidNonEmptyECAddrFOM, FOMFormula.realize_ex,
    realize_isValidNonEmptyECAddrWithHighFOM hn, Option.elim_some, Option.elim_none]
  constructor
  · rintro ⟨_, ρ, hne, hle, hcode, _⟩; exact ⟨ρ, hne, hle, hcode⟩
  · rintro ⟨ρ, hne, hle, hcode⟩
    have hlt := addrCode_lt_of_length_le_ecMaxLen hn hle
    have hbound := (addrCode_bounds hne).1
    have hlt_n : ρ.length * bitWidth k < n :=
      lt_trans (Nat.lt_two_pow_self) (lt_of_le_of_lt hbound hlt)
    exact ⟨⟨ρ.length * bitWidth k, hlt_n⟩, ρ, hne, hle, hcode, rfl⟩

end SingleElemAddrFO

/-! ### Lemma 3.2 (`lem:anc-to-ec`): Ancestor representation `→` EC-representation for trees -/

section AncToEC

variable {k : ℕ} {A : Type*}

private noncomputable def ancInterval {n : ℕ} (T : KOrderedTree k A n) (u v : Fin n) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun w : Fin n => T.Anc u w ∧ T.Anc w v

private theorem mem_ancInterval {n : ℕ} (T : KOrderedTree k A n) {u v w : Fin n} :
    w ∈ ancInterval T u v ↔ T.Anc u w ∧ T.Anc w v := by
  classical
  simp [ancInterval]

private theorem tree_path_interval_card {n : ℕ} (T : KOrderedTree k A n)
    {u v : Fin n} {ρ : List (Fin k)} (hfol : T.follow u ρ = some v) :
    T.Anc u v ∧ (ancInterval T u v).card = ρ.length + 1 := by
  induction ρ generalizing u with
  | nil =>
      simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
      subst hfol
      refine ⟨T.anc_refl u, ?_⟩
      have hset : ancInterval T u u = {u} := by
        ext w; simp only [mem_ancInterval, Finset.mem_singleton]
        exact ⟨fun ⟨h1, h2⟩ => (T.anc_antisymm h1 h2).symm, fun h => h ▸ ⟨T.anc_refl _,
          T.anc_refl _⟩⟩
      rw [hset, Finset.card_singleton]; rfl
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons] at hfol
      cases hs : T.succ u d with
      | none => simp [hs] at hfol
      | some c =>
          rw [hs] at hfol
          obtain ⟨hanc_cv, hcard_cv⟩ := ih hfol
          have hedge : T.Edge u c := ⟨d, hs⟩
          have hanc_uv : T.Anc u v := T.anc_trans (Relation.ReflTransGen.single hedge) hanc_cv
          refine ⟨hanc_uv, ?_⟩
          have hset : ancInterval T u v = insert u (ancInterval T c v) := by
            ext w
            simp only [mem_ancInterval, Finset.mem_insert]
            constructor
            · rintro ⟨huw, hwv⟩
              by_cases hwu : w = u
              · exact Or.inl hwu
              · right; refine ⟨?_, hwv⟩
                rcases T.anc_total_of_anc hanc_cv hwv with hcw | hwc
                · exact hcw
                · have hne_c : c ≠ T.root := fun h => T.root_no_parent u d (h ▸ hs)
                  rcases Relation.ReflTransGen.cases_tail hwc with rfl | ⟨p, hwp, hpc⟩
                  · exact T.anc_refl _
                  · obtain ⟨_, _, huniq⟩ := T.unique_parent c hne_c
                    have hpu : p = u := (huniq p hpc).trans (huniq u hedge).symm
                    subst hpu
                    exact absurd (T.anc_antisymm huw hwp).symm hwu
            · rintro (rfl | ⟨hcw, hwv⟩)
              · exact ⟨T.anc_refl w, hanc_uv⟩
              · exact ⟨T.anc_trans (Relation.ReflTransGen.single hedge) hcw, hwv⟩
          have hu_not_mem : u ∉ ancInterval T c v := by
            rw [mem_ancInterval]; rintro ⟨hcu, _⟩
            exact T.acyclic u (Relation.TransGen.head' hedge hcu)
          rw [hset, Finset.card_insert_of_notMem hu_not_mem, hcard_cv, List.length_cons]

private theorem tree_follow_iff_interval_steps {n : ℕ} (T : KOrderedTree k A n)
    (u v : Fin n) (ρ : List (Fin k)) :
    T.follow u ρ = some v ↔
      T.Anc u v ∧
      (ancInterval T u v).card = ρ.length + 1 ∧
      ∀ (i : Fin ρ.length), ∃ x y : Fin n,
        T.Anc u x ∧ T.Anc x v ∧
        (ancInterval T u x).card = i.val + 1 ∧
        T.succ x (ρ[i.val]) = some y ∧ T.Anc y v := by
  constructor
  · intro hfol
    obtain ⟨hanc, hcard⟩ := tree_path_interval_card T hfol
    refine ⟨hanc, hcard, fun i => ?_⟩
    have hsplit : ρ = ρ.take i.val ++ [ρ[i.val]'(i.isLt)] ++ ρ.drop (i.val + 1) := by
      calc ρ = ρ.take i.val ++ ρ.drop i.val := (List.take_append_drop i.val ρ).symm
        _ = ρ.take i.val ++ [ρ[i.val]'(i.isLt)] ++ ρ.drop (i.val + 1) := by
            rw [List.drop_eq_getElem_cons i.isLt, List.append_assoc, List.singleton_append]
    rw [hsplit, KOrderedGraph.follow_append, KOrderedGraph.follow_append] at hfol
    cases h1 : T.follow u (ρ.take i.val) with
    | none => simp [h1] at hfol
    | some x =>
        rw [h1] at hfol; simp only [Option.bind_some] at hfol
        cases h2 : T.succ x (ρ[i.val]) with
        | none => simp [KOrderedGraph.follow_cons, h2] at hfol
        | some y =>
            simp only [KOrderedGraph.follow_cons, h2] at hfol
            obtain ⟨hux, hcx⟩ := tree_path_interval_card T h1
            obtain ⟨hyv, _⟩ := tree_path_interval_card T hfol
            have hxv : T.Anc x v := T.anc_trans (Relation.ReflTransGen.single ⟨_, h2⟩) hyv
            refine ⟨x, y, hux, hxv, ?_, h2, hyv⟩
            rw [hcx, List.length_take, Nat.min_eq_left (Nat.le_of_lt i.isLt)]
  · rintro ⟨hanc, hcard, hsteps⟩
    have hprefix : ∀ (m : ℕ), m ≤ ρ.length →
        ∃ x : Fin n, T.follow u (ρ.take m) = some x ∧ T.Anc x v ∧
          (ancInterval T u x).card = m + 1 := by
      intro m hm
      induction m with
      | zero =>
          refine ⟨u, by simp, hanc, ?_⟩
          exact (tree_path_interval_card T (ρ := []) rfl).2
      | succ m ih =>
          obtain ⟨xm, hfol_m, hxm_v, hcard_m⟩ := ih (by omega)
          have huxm : T.Anc u xm := (tree_path_interval_card T hfol_m).1
          obtain ⟨x, y, hux, hxv, hcard_x, hsucc, hyv⟩ := hsteps ⟨m, hm⟩
          dsimp only at hcard_x
          have hx_eq : x = xm := by
            by_contra hne
            rcases T.anc_total_of_anc hxv hxm_v with hxxm | hxmx
            · have hss : ancInterval T u x ⊂ ancInterval T u xm := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun w hw => ?_, fun heq => ?_⟩
                · rw [mem_ancInterval] at hw ⊢
                  exact ⟨hw.1, T.anc_trans hw.2 hxxm⟩
                · have hmem : xm ∈ ancInterval T u xm :=
                    (mem_ancInterval T).mpr ⟨huxm, T.anc_refl _⟩
                  rw [← heq, mem_ancInterval] at hmem
                  exact hne (T.anc_antisymm hxxm hmem.2)
              have := Finset.card_lt_card hss; omega
            · have hss : ancInterval T u xm ⊂ ancInterval T u x := by
                rw [Finset.ssubset_iff_subset_ne]
                refine ⟨fun w hw => ?_, fun heq => ?_⟩
                · rw [mem_ancInterval] at hw ⊢
                  exact ⟨hw.1, T.anc_trans hw.2 hxmx⟩
                · have hmem : x ∈ ancInterval T u x :=
                    (mem_ancInterval T).mpr ⟨hux, T.anc_refl _⟩
                  rw [← heq, mem_ancInterval] at hmem
                  exact hne (T.anc_antisymm hmem.2 hxmx)
              have := Finset.card_lt_card hss; omega
          subst hx_eq
          have htake : ρ.take (m + 1) = ρ.take m ++ [ρ[m]'hm] :=
            List.take_succ_eq_append_getElem hm
          have hfol_succ : T.follow u (ρ.take (m + 1)) = some y := by
            rw [htake, KOrderedGraph.follow_append, hfol_m]; simp [KOrderedGraph.follow_cons, hsucc]
          refine ⟨y, hfol_succ, hyv, ?_⟩
          have hcard_y := (tree_path_interval_card T hfol_succ).2
          rwa [List.length_take, Nat.min_eq_left hm] at hcard_y
    obtain ⟨xs, hfol_s, hxs_v, hcard_s⟩ := hprefix ρ.length le_rfl
    rw [List.take_length] at hfol_s
    have hsub : ancInterval T u xs ⊆ ancInterval T u v := fun w hw => by
      rw [mem_ancInterval] at hw ⊢
      exact ⟨hw.1, T.anc_trans hw.2 hxs_v⟩
    have heq_set := Finset.eq_of_subset_of_card_le hsub (by omega)
    have hv_mem : v ∈ ancInterval T u xs := by
      rw [heq_set, mem_ancInterval]; exact ⟨hanc, T.anc_refl _⟩
    have hvxs : T.Anc v xs := ((mem_ancInterval T).mp hv_mem).2
    have hxv_eq : xs = v := T.anc_antisymm hxs_v hvxs
    rwa [← hxv_eq]

private noncomputable def ancIntervalCardEqFOM {α : Type} (u v c : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.countEq1
    (FOMFormula.and
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun j : Fin 2 => if j.val = 0 then some u else none))
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun j : Fin 2 => if j.val = 0 then none else some v)))
    c

private theorem realize_ancIntervalCardEqFOM {n : ℕ} (T : KOrderedTree k A n)
    {α : Type} (u v c : α) (env : α → Fin n) :
    (ancIntervalCardEqFOM (k := k) (A := A) u v c).Realize (inst := T.toAncStructure) env ↔
      (ancInterval T (env u) (env v)).card = (env c).val := by
  classical
  let _ := T.toAncStructure
  unfold ancIntervalCardEqFOM
  rw [FOMFormula.realize_countEq1 T.size_pos]
  refine iff_of_eq (congrArg (· = (env c).val) (congrArg Finset.card ?_))
  ext w
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and, mem_ancInterval]
  have h1 := FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc
    (fun j : Fin 2 => if j.val = 0 then some u else none) (Option.elim · w env)
  have h2 := FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc
    (fun j : Fin 2 => if j.val = 0 then none else some v) (Option.elim · w env)
  exact and_congr h1 h2

/-- FOM formula defining the ternary EC relation `ec(u, c, v)` from the ancestor representation
of a `k`-ordered tree (Lemma 3.2). -/
noncomputable def treeECFormula {α : Type} (u c v : α) :
    FOMFormula (treeAncLanguage k A) α :=
  FOMFormula.or
    (FOMFormula.and (FOMFormula.isZero c) (FOMFormula.eq u v))
    (FOMFormula.ex (FOMFormula.and
      (isValidNonEmptyECAddrWithHighFOM k (some c) none)
      (FOMFormula.and
        (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
          (fun j : Fin 2 => if j.val = 0 then some u else some v))
        (FOMFormula.and
          (FOMFormula.ex (FOMFormula.and (FOMFormula.divNatEqFOM (bitWidth k) (some none) none)
            (FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some none) none)
              (ancIntervalCardEqFOM (some (some (some u))) (some (some (some v))) none)))))
          (FOMFormula.all (FOMFormula.imp
            (FOMFormula.and (FOMFormula.lt none (some none))
              (FOMFormula.ex (FOMFormula.and (FOMFormula.isZero none)
                (FOMFormula.modNatEqFOM (bitWidth k) (some none) none))))
            (FOMFormula.ex (FOMFormula.and (FOMFormula.divNatEqFOM (bitWidth k) (some none) none)
              (FOMFormula.ex (FOMFormula.and (FOMFormula.isSucc (some none) none)
                (FOMFormula.ex (FOMFormula.ex (FOMFormula.and
                  (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                    (fun j : Fin 2 => if j.val = 0 then
                      some (some (some (some (some (some u))))) else some none))
                  (FOMFormula.and
                    (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                      (fun j : Fin 2 => if j.val = 0 then some none else
                        some (some (some (some (some (some v)))))))
                    (FOMFormula.and
                      (ancIntervalCardEqFOM
                        (some (some (some (some (some (some u)))))) (some none)
                        (some (some none)))
                      (FOMFormula.and
                        (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
                          (fun j : Fin 2 => if j.val = 0 then none else
                            some (some (some (some (some (some v)))))))
                        (FOMFormula.iOr fun d : Fin k =>
                          FOMFormula.and
                            (hasDigitAtFOM k d
                              (some (some (some (some (some (some c))))))
                              (some (some (some (some none)))))
                            (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge d)
                              (fun j : Fin 2 =>
                                if j.val = 0 then some none else none)))))))))))))))))))

theorem realize_treeECFormula {n : ℕ} (T : KOrderedTree k A n)
    {α : Type} (u c v : α) (env : α → Fin n) :
    (treeECFormula (k := k) (A := A) u c v).Realize (inst := T.toAncStructure) env ↔
      ∃ ρ : List (Fin k), ρ.length ≤ ecMaxLen k n ∧
        addrCode k ρ = (env c).val ∧ T.follow (env u) ρ = some (env v) := by
  classical
  let _ := T.toAncStructure
  have hb := bitWidth_pos k
  have hn := T.size_pos
  have hrel_anc : ∀ {β : Type} (a b : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) TreeAncRel.anc
        (fun j : Fin 2 => if j.val = 0 then a else b)).Realize f ↔ T.Anc (f a) (f b) :=
    fun a b f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) TreeAncRel.anc _ f
  have hrel_edge : ∀ {β : Type} (d : Fin k) (a b : β) (f : β → Fin n),
      (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge d)
        (fun j : Fin 2 => if j.val = 0 then a else b)).Realize f ↔
        T.succ (f a) d = some (f b) :=
    fun d a b f => FOMFormula.realize_inputRel (L := treeAncLanguage k A) (TreeAncRel.edge d) _ f
  unfold treeECFormula
  simp only [FOMFormula.realize_or, FOMFormula.realize_and, FOMFormula.realize_isZero,
    FOMFormula.realize_eq, FOMFormula.realize_ex, FOMFormula.realize_all, FOMFormula.realize_imp,
    FOMFormula.realize_lt, FOMFormula.realize_isSucc, FOMFormula.realize_iOr,
    realize_isValidNonEmptyECAddrWithHighFOM hn, FOMFormula.realize_divNatEqFOM hn hb,
    FOMFormula.realize_modNatEqFOM hn hb, realize_ancIntervalCardEqFOM T,
    hrel_anc, hrel_edge, Option.elim_some, Option.elim_none]
  constructor
  · rintro (⟨hc0, huv⟩ | ⟨h, ⟨ρ, hρne, hlen, hcode, hh⟩, hanc, ⟨s, hs, s1, hs1, hcard⟩, hsteps⟩)
    · exact ⟨[], Nat.zero_le _, hc0.symm, by simp [huv]⟩
    · refine ⟨ρ, hlen, hcode, (tree_follow_iff_interval_steps T (env u) (env v) ρ).mpr ?_⟩
      have hs_eq : s.val = ρ.length := by rw [hs, hh, Nat.mul_div_cancel _ hb]
      refine ⟨hanc, by omega, fun i => ?_⟩
      have hjb_lt_h : i.val * bitWidth k < h.val := by
        rw [hh]; exact Nat.mul_lt_mul_of_pos_right i.isLt hb
      have hjb_lt_n : i.val * bitWidth k < n := lt_trans hjb_lt_h h.isLt
      have hjb_bd : i.val * bitWidth k + bitWidth k ≤ n := by
        have : (i.val + 1) * bitWidth k ≤ ρ.length * bitWidth k := Nat.mul_le_mul_right _ i.isLt
        rw [Nat.add_mul, one_mul] at this
        have := h.isLt; omega
      obtain ⟨qi, hqi, qi1, hqi1, x, y, hux, hxv, hcx, hyv, d, hdig, hsucc⟩ :=
        hsteps ⟨i.val * bitWidth k, hjb_lt_n⟩
          ⟨hjb_lt_h, ⟨⟨0, hn⟩, rfl, by simp [Nat.mul_mod_left]⟩⟩
      have hqi_eq : qi.val = i.val := by rw [hqi]; exact Nat.mul_div_cancel _ hb
      have hd_eq : d = ρ[i.val] := by
        have hbits := (realize_hasDigitAtFOM k d _ _ _ hjb_bd).mp hdig
        apply Fin.ext
        refine Nat.eq_of_testBit_eq fun t => ?_
        by_cases ht : t < bitWidth k
        · have h1 := hbits t ht
          simp only [Option.elim_some, Option.elim_none] at h1
          rw [← h1, ← hcode]
          exact addrCode_testBit_lt (k := k) (ρ := ρ) i ht
        · have hlt1 : d.val < 2 ^ t :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
          have hlt2 : (ρ[i.val]).val < 2 ^ t :=
            lt_of_lt_of_le (fin_lt_two_pow_bitWidth _) (Nat.pow_le_pow_right (by decide) (by omega))
          rw [testBit_eq_false_of_lt hlt1, testBit_eq_false_of_lt hlt2]
      refine ⟨x, y, hux, hxv, by omega, hd_eq ▸ hsucc, hyv⟩
  · rintro ⟨ρ, hlen, hcode, hfol⟩
    by_cases hρ : ρ = []
    · subst hρ; left
      simp only [addrCode_nil, KOrderedGraph.follow_nil, Option.some.injEq] at hcode hfol
      exact ⟨hcode.symm, hfol⟩
    · right
      obtain ⟨hanc, hcard, hsteps⟩ := (tree_follow_iff_interval_steps T (env u) (env v) ρ).mp hfol
      have hlt_n := addrCode_lt_of_length_le_ecMaxLen hn hlen
      have hpow_le := (addrCode_bounds hρ).1
      have hh_lt : ρ.length * bitWidth k < n :=
        lt_trans Nat.lt_two_pow_self (lt_of_le_of_lt hpow_le hlt_n)
      have hs1_lt : ρ.length + 1 < n := by
        have h1 : ρ.length + 1 < 2 ^ (ρ.length + 1) := Nat.lt_two_pow_self
        have h2 : ρ.length + 1 ≤ ρ.length * bitWidth k + 1 :=
          Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hb) 1
        have h3 : 2 ^ (ρ.length * bitWidth k + 1) ≤ n - 1 := by
          obtain ⟨hn2, hmul, hlog1⟩ := ecMaxLen_mul_le (List.length_pos_iff.mpr hρ) hlen
          exact (Nat.pow_le_pow_right (by decide) (by omega)).trans
            (Nat.pow_log_le_self 2 (by omega))
        have h4 : 2 ^ (ρ.length + 1) ≤ 2 ^ (ρ.length * bitWidth k + 1) :=
          Nat.pow_le_pow_right (by decide) h2
        omega
      refine ⟨⟨ρ.length * bitWidth k, hh_lt⟩, ⟨ρ, hρ, hlen, hcode, rfl⟩, hanc,
        ⟨⟨ρ.length, by omega⟩, by dsimp; exact (Nat.mul_div_cancel _ hb).symm,
          ⟨ρ.length + 1, hs1_lt⟩, rfl, hcard⟩, ?_⟩
      intro jb ⟨hjb_lt, z0, hz0, hjb_mod⟩
      have hjb_div : jb.val % bitWidth k = 0 := by omega
      set i := jb.val / bitWidth k
      have hi_mul : i * bitWidth k = jb.val := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hjb_div)
      have hi_lt : i < ρ.length := by
        change jb.val < ρ.length * bitWidth k at hjb_lt
        by_contra hge; push Not at hge
        have : ρ.length * bitWidth k ≤ i * bitWidth k := Nat.mul_le_mul_right _ hge
        omega
      obtain ⟨x, y, hux, hxv, hcx, hsucc, hyv⟩ := hsteps ⟨i, hi_lt⟩
      have hjb_bd : jb.val + bitWidth k ≤ n := by
        have : (i + 1) * bitWidth k ≤ ρ.length * bitWidth k := Nat.mul_le_mul_right _ hi_lt
        rw [Nat.add_mul, one_mul, hi_mul] at this; omega
      refine ⟨⟨i, by omega⟩, rfl, ⟨i + 1, by omega⟩, rfl, x, y, hux, hxv, hcx, hyv,
        ρ[i]'hi_lt, ?_, hsucc⟩
      rw [realize_hasDigitAtFOM k _ _ _ _ hjb_bd]
      intro t ht
      simp only [Option.elim_some, Option.elim_none, ← hcode, ← hi_mul]
      exact addrCode_testBit_lt (k := k) (ρ := ρ) ⟨i, hi_lt⟩ ht

/-- `1`-dimensional FOM interpretation converting any `k`-ordered tree from ancestor representation
to EC-representation (`ec(T)`). -/
noncomputable def ancToECInterp (k : ℕ) (A : Type*) :
    FOMInterp (treeAncLanguage k A) (ecLanguage k A) 1 where
  domain := .top
  rel {r} R := match r, R with
    | _, .edge i =>
        FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i)
          (fun j : Fin 2 => if j.val = 0 then (0, 0) else (1, 0))
    | _, .label a =>
        FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) fun _ => (0, 0)
    | _, .ec => treeECFormula (0, 0) (1, 0) (2, 0)

theorem ancToECInterp_map {n : ℕ} (T : KOrderedTree k A n) :
    ∃ hpos : 0 < (ancToECInterp k A).card T.toAncOrderedStruct,
      (ancToECInterp k A).mapOfPos T.toAncOrderedStruct hpos =
        T.toKOrderedGraph.toECOrderedStruct := by
  let _ : (treeAncLanguage k A).Structure (Fin n) := T.toAncStructure
  have hunrank : ∃ h : (ancToECInterp k A).card T.toAncOrderedStruct = n,
      ∀ i, (ancToECInterp k A).unrank T.toAncOrderedStruct i = fun _ => Fin.cast h i :=
    FOMInterp.unrank_eq_of_strictMono (M := T.toAncOrderedStruct) (fun v _ => v)
      (fun _ => by simp [ancToECInterp, FOMFormula.realize_top])
      (fun x _ => ⟨x 0, funext fun j => Subsingleton.elim j 0 ▸ rfl⟩)
      (fun u v huv => by
        have hlr : ∀ a : Fin T.toAncOrderedStruct.size, lexRank (fun _ : Fin 1 => a) = a.val :=
          fun a => by simp [lexRank_apply]
        change lexRank (fun _ : Fin 1 => u) < lexRank (fun _ : Fin 1 => v)
        rw [hlr, hlr]; exact Fin.lt_def.mp huv)
  obtain ⟨hc, hu⟩ := hunrank
  refine ⟨hc.symm ▸ T.size_pos, OrderedStruct.ext hc fun {r} R x => ?_⟩
  have hux : ∀ j : Fin r, (ancToECInterp k A).unrank T.toAncOrderedStruct (x j) 0 =
      Fin.cast hc (x j) := fun j => congrFun (hu (x j)) 0
  let env : Fin r × Fin 1 → Fin n :=
    fun p => (ancToECInterp k A).unrank T.toAncOrderedStruct (x p.1) p.2
  cases R with
  | edge i =>
      change (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.edge i) _).Realize env ↔
        T.succ (Fin.cast hc (x 0)) i = some (Fin.cast hc (x 1))
      refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
        (TreeAncRel.edge i) _ env).trans ?_
      change T.succ (env (0, 0)) i = some (env (1, 0)) ↔
        T.succ (Fin.cast hc (x 0)) i = some (Fin.cast hc (x 1))
      simp only [env, hux 0, hux 1]
  | label a =>
      change (FOMFormula.inputRel (L := treeAncLanguage k A) (TreeAncRel.label a) _).Realize env ↔
        T.label (Fin.cast hc (x 0)) a
      refine (FOMFormula.realize_inputRel (L := treeAncLanguage k A)
        (TreeAncRel.label a) _ env).trans ?_
      change T.label (env (0, 0)) a ↔ T.label (Fin.cast hc (x 0)) a
      simp only [env, hux 0]
  | ec =>
      change (treeECFormula (k := k) (A := A) (0, 0) (1, 0) (2, 0)).Realize env ↔
        ∃ ρ : List (Fin k), ρ.length ≤ ecMaxLen k n ∧
          addrCode k ρ = (Fin.cast hc (x 1)).val ∧
          T.follow (Fin.cast hc (x 0)) ρ = some (Fin.cast hc (x 2))
      refine (realize_treeECFormula T (0, 0) (1, 0) (2, 0) env).trans ?_
      simp only [env, hux 0, hux 1, hux 2]

/-- **Lemma 3.2 (`lem:anc-to-ec`)**: Converting the ancestor representation of any `k`-ordered
tree `T` into its EC-representation `ec(T)` is FOM-computable. -/
theorem anc_to_ec_fomComputable (k : ℕ) (A : Type*) :
    FOMComputableOn
      (fun M : OrderedStruct (treeAncLanguage k A) =>
        ∃ T : KOrderedTree k A M.size, M = T.toAncOrderedStruct)
      (fun _M hM => (Classical.choose hM).toKOrderedGraph.toECOrderedStruct) := by
  refine FOMComputableOn.of_interp (ancToECInterp k A)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      rw [heq]; exact (ancToECInterp_map (Classical.choose hM)).1)
    (fun M hM => by
      have heq := Classical.choose_spec hM
      obtain ⟨hpos, hm⟩ := ancToECInterp_map (Classical.choose hM)
      have hcast : ∀ {M₁ M₂ : OrderedStruct (treeAncLanguage k A)} (h : M₁ = M₂)
          (h1 : 0 < (ancToECInterp k A).card M₁) (h2 : 0 < (ancToECInterp k A).card M₂),
          (ancToECInterp k A).mapOfPos M₁ h1 = (ancToECInterp k A).mapOfPos M₂ h2 := by
        rintro _ _ rfl _ _; rfl
      exact (hcast heq _ hpos).trans hm)

end AncToEC

end Papers.arxiv_1704_08705
