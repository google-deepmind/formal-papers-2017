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
public import Papers.arxiv_1704_08705.FOM
public import CslibFrontier.Logics.SecondOrder.WordMSO.FirstOrder

/-!
# Parenthesized Term Strings and Ordered Trees (Combinatorial Core for Lemma 3.1)

Develops the combinatorial correspondence between a many-sorted term `t : SortedTerm σ s`, its
parenthesized token string `t.toTokens`, and its canonical ordered tree `t.toTree`:

* Block-offset algebra (`blockStart`, `blockDecomp`) for flattened finite families of lists.
* `SortedTermToken`, `SortedTerm.toTokens`, `SortedTerm.toTree`, `SortedTerm.symPos`, and
  `SortedTerm.tokSpan`.
* Parenthesis balance and unique matching-parenthesis characterization (`toTokens_paren_balance`,
  `toTokens_matchParen`), token-event classification (`classify_toTokens`), ancestor and
  sibling-order characterizations (`anc_iff_symPos_in_span`, `properAnc_symPos_bounds`,
  `edge_iff_cover`, `nodeSucc_eq_iff_card_lt`, `siblingLt_symPos_le`,
  `siblingLt_or_of_incomparable`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage wordStructure WordRel)

/-! ### Generic block-offset algebra for flattening finite families of lists -/

/-- Prefix sum of block sizes strictly before index `i`. -/
@[expose] def blockStart {r : ℕ} (L : Fin r → ℕ) (i : Fin r) : ℕ :=
  ∑ j : Fin r, if j.val < i.val then L j else 0

private theorem blockStart_add_self {r : ℕ} (L : Fin r → ℕ) (i : Fin r) :
    blockStart L i + L i = ∑ j : Fin r, if j.val ≤ i.val then L j else 0 := by
  have h1 : (∑ j : Fin r, if j.val ≤ i.val then L j else 0) =
      ∑ j : Fin r, ((if j.val < i.val then L j else 0) + (if j = i then L j else 0)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < i.val
    · simp [hlt, Nat.le_of_lt hlt, show j ≠ i from fun h => by subst h; omega]
    · by_cases heq : j = i
      · subst heq; simp
      · simp [hlt, heq, show ¬ j.val ≤ i.val from fun h => heq (Fin.ext (by omega))]
  rw [h1, Finset.sum_add_distrib]; simp [blockStart]

theorem blockStart_add_le_sum {r : ℕ} (L : Fin r → ℕ) (i : Fin r) :
    blockStart L i + L i ≤ ∑ j : Fin r, L j := by
  rw [blockStart_add_self]
  exact Finset.sum_le_sum fun j _ => by split_ifs <;> omega

theorem blockStart_add_lt_sum {r : ℕ} (L : Fin r → ℕ) (i : Fin r) {off : ℕ} (hoff : off < L i) :
    blockStart L i + off < ∑ j : Fin r, L j :=
  lt_of_lt_of_le (Nat.add_lt_add_left hoff _) (blockStart_add_le_sum L i)

theorem blockStart_le_of_lt {r : ℕ} (L : Fin r → ℕ) {i₁ i₂ : Fin r} (h : i₁ < i₂) :
    blockStart L i₁ + L i₁ ≤ blockStart L i₂ := by
  rw [blockStart_add_self]
  refine Finset.sum_le_sum fun j _ => ?_
  by_cases hj : j.val ≤ i₁.val
  · simp [hj, lt_of_le_of_lt hj h]
  · simp [hj]

theorem blockStart_inj {r : ℕ} (L : Fin r → ℕ) {i₁ i₂ : Fin r} {o₁ o₂ : ℕ}
    (ho₁ : o₁ < L i₁) (ho₂ : o₂ < L i₂)
    (heq : blockStart L i₁ + o₁ = blockStart L i₂ + o₂) :
    i₁ = i₂ ∧ o₁ = o₂ := by
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := blockStart_le_of_lt L hlt; omega
  · exact ⟨rfl, by omega⟩
  · have := blockStart_le_of_lt L hgt; omega

theorem blockStart_lt_of_lt {r : ℕ} (L : Fin r → ℕ) {i₁ i₂ : Fin r} {o₁ o₂ : ℕ}
    (ho₁ : o₁ < L i₁) (h : i₁ < i₂) :
    blockStart L i₁ + o₁ < blockStart L i₂ + o₂ := by
  have := blockStart_le_of_lt L h; omega

/-- Decompose an index `idx < ∑ j, L j` into its unique `(i, off)` block coordinates. -/
def blockDecomp : ∀ {r : ℕ} (L : Fin r → ℕ) (idx : ℕ), idx < ∑ j : Fin r, L j →
    Σ i : Fin r, Fin (L i)
  | 0, _, _, h => by simp at h
  | r + 1, L, idx, h =>
      if h0 : idx < L 0 then
        ⟨0, ⟨idx, h0⟩⟩
      else
        let sub := blockDecomp (fun j : Fin r => L j.succ) (idx - L 0) (by
          rw [Fin.sum_univ_succ] at h; omega)
        ⟨sub.1.succ, sub.2⟩

theorem blockStart_blockDecomp :
    ∀ {r : ℕ} (L : Fin r → ℕ) (idx : ℕ) (h : idx < ∑ j : Fin r, L j),
      blockStart L (blockDecomp L idx h).1 + (blockDecomp L idx h).2.val = idx
  | 0, _, _, h => by simp at h
  | r + 1, L, idx, h => by
      by_cases h0 : idx < L 0
      · have hbd : blockDecomp L idx h = ⟨0, ⟨idx, h0⟩⟩ := by simp [blockDecomp, h0]
        rw [hbd]; simp [blockStart]
      · have h' : idx - L 0 < ∑ j : Fin r, L j.succ := by rw [Fin.sum_univ_succ] at h; omega
        have ih := blockStart_blockDecomp (fun j : Fin r => L j.succ) (idx - L 0) h'
        have hbd : blockDecomp L idx h =
            ⟨(blockDecomp (fun j : Fin r => L j.succ) (idx - L 0) h').1.succ,
             (blockDecomp (fun j : Fin r => L j.succ) (idx - L 0) h').2⟩ := by
          simp [blockDecomp, h0]
        rw [hbd]; dsimp only
        have hbs : ∀ k : Fin r,
            blockStart L k.succ = L 0 + blockStart (fun j : Fin r => L j.succ) k := fun k => by
          unfold blockStart; rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
        rw [hbs]; omega

theorem blockDecomp_eq_iff {r : ℕ} (L : Fin r → ℕ) {idx : ℕ} (h : idx < ∑ j : Fin r, L j)
    (i : Fin r) (off : Fin (L i)) :
    blockDecomp L idx h = ⟨i, off⟩ ↔ blockStart L i + off.val = idx := by
  refine ⟨fun heq => by have h1 := blockStart_blockDecomp L idx h; rwa [heq] at h1, fun hsum => ?_⟩
  have ⟨hi, ho⟩ := blockStart_inj L (blockDecomp L idx h).2.isLt off.isLt
    ((blockStart_blockDecomp L idx h).trans hsum.symm)
  cases hbd : blockDecomp L idx h with
  | mk i' off' =>
      rw [hbd] at hi ho; subst hi
      exact Sigma.ext rfl (heq_of_eq (Fin.ext ho))

theorem length_flatten_ofFn {α : Type*} :
    ∀ {r : ℕ} (f : Fin r → List α), (List.ofFn f).flatten.length = ∑ i : Fin r, (f i).length
  | 0, _ => by simp
  | r + 1, f => by
      rw [List.ofFn_succ, List.flatten_cons, List.length_append, Fin.sum_univ_succ,
        length_flatten_ofFn (fun i : Fin r => f i.succ)]

theorem getElem_flatten_ofFn {α : Type*} :
    ∀ {r : ℕ} (f : Fin r → List α) (i : Fin r) (off : ℕ) (hoff : off < (f i).length)
      (hbd : blockStart (fun j => (f j).length) i + off < (List.ofFn f).flatten.length),
      (List.ofFn f).flatten[blockStart (fun j => (f j).length) i + off]'hbd = (f i)[off]'hoff
  | 0, _, i, _, _, _ => i.elim0
  | r + 1, f, i, off, hoff, hbd => by
      revert hoff hbd
      refine Fin.cases ?_ (fun i' => ?_) i
      · intro hoff hbd
        have hbs : blockStart (fun j => (f j).length) (0 : Fin (r + 1)) = 0 := by simp [blockStart]
        simp only [List.ofFn_succ, List.flatten_cons]
        rw [List.getElem_append_left (by omega)]
        congr 1; omega
      · intro hoff hbd
        have hbs : blockStart (fun j => (f j).length) i'.succ =
            (f 0).length + blockStart (fun j : Fin r => (f j.succ).length) i' := by
          unfold blockStart; rw [Fin.sum_univ_succ]
          simp only [Fin.val_zero, Fin.val_succ, Nat.zero_lt_succ, ↓reduceIte, Nat.succ_lt_succ_iff]
        simp only [List.ofFn_succ, List.flatten_cons]
        rw [List.getElem_append_right (by rw [hbs]; omega)]
        have hbd' : blockStart (fun j : Fin r => (f j.succ).length) i' + off <
            (List.ofFn (fun j : Fin r => f j.succ)).flatten.length := by
          rw [length_flatten_ofFn]; exact blockStart_add_lt_sum _ i' hoff
        have ih := getElem_flatten_ofFn (fun j : Fin r => f j.succ) i' off hoff hbd'
        convert ih using 2; omega

/-! ### Tree structure helpers: ancestor `OrderedStruct`, sibling order, and isomorphisms -/

namespace KOrderedTree

variable {k n n₁ n₂ : ℕ} {A : Type*}

/-- Ancestor-representation `OrderedStruct` of an arbitrary `k`-ordered tree. -/
@[expose] def toAncOrderedStruct (T : KOrderedTree k A n) :
    OrderedStruct (treeAncLanguage k A) where
  size := n
  size_pos := T.size_pos
  input := T.toAncStructure

theorem toAncStructure_eq_of_toAncOrderedStruct_eq {T₁ T₂ : KOrderedTree k A n}
    (h : T₁.toAncOrderedStruct = T₂.toAncOrderedStruct) :
    T₁.toAncStructure = T₂.toAncStructure := by
  rw [toAncOrderedStruct, toAncOrderedStruct, OrderedStruct.mk.injEq] at h; exact eq_of_heq h.2

/-- Sibling left-to-right order: `v` lies in an earlier child subtree of some common ancestor
than `w`. -/
@[expose] def SiblingLt (T : KOrderedTree k A n) (v w : Fin n) : Prop :=
  ∃ (u : Fin n) (i j : Fin k) (c₁ c₂ : Fin n),
    i < j ∧ T.succ u i = some c₁ ∧ T.succ u j = some c₂ ∧ T.Anc c₁ v ∧ T.Anc c₂ w

/-- Isomorphism between two `k`-ordered trees (bijection preserving successors and labels). -/
structure Iso (T₁ : KOrderedTree k A n₁) (T₂ : KOrderedTree k A n₂) where
  /-- Bijection on vertex sets. -/
  toEquiv : Fin n₁ ≃ Fin n₂
  /-- Preservation of ordered edges. -/
  map_succ : ∀ u i v, T₁.succ u i = some v ↔ T₂.succ (toEquiv u) i = some (toEquiv v)
  /-- Preservation of node labels. -/
  map_label : ∀ u a, T₁.label u a ↔ T₂.label (toEquiv u) a

namespace Iso

theorem map_edge {T₁ : KOrderedTree k A n₁} {T₂ : KOrderedTree k A n₂} (e : Iso T₁ T₂)
    {u v : Fin n₁} : T₁.Edge u v ↔ T₂.Edge (e.toEquiv u) (e.toEquiv v) :=
  exists_congr fun i => e.map_succ u i v

theorem map_anc {T₁ : KOrderedTree k A n₁} {T₂ : KOrderedTree k A n₂} (e : Iso T₁ T₂)
    {u v : Fin n₁} : T₁.Anc u v ↔ T₂.Anc (e.toEquiv u) (e.toEquiv v) := by
  refine ⟨fun h => by induction h with
    | refl => exact .refl
    | tail _ hst ih => exact .tail ih (e.map_edge.mp hst), fun h => ?_⟩
  have hgen : ∀ a b, T₂.Anc a b → T₁.Anc (e.toEquiv.symm a) (e.toEquiv.symm b) := fun a b hab => by
    induction hab with
    | refl => exact .refl
    | tail _ hst ih =>
        refine .tail ih ?_
        rwa [e.map_edge, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  simpa only [Equiv.symm_apply_apply] using hgen _ _ h

theorem map_properAnc {T₁ : KOrderedTree k A n₁} {T₂ : KOrderedTree k A n₂} (e : Iso T₁ T₂)
    {u v : Fin n₁} : T₁.ProperAnc u v ↔ T₂.ProperAnc (e.toEquiv u) (e.toEquiv v) := by
  have hp : ∀ {m} (T : KOrderedTree k A m) {a b}, T.ProperAnc a b ↔ T.Anc a b ∧ a ≠ b :=
    fun T => ⟨fun h => ⟨Relation.TransGen.to_reflTransGen h, fun heq => T.acyclic _ (heq ▸ h)⟩,
      fun ⟨h, hne⟩ => (Relation.reflTransGen_iff_eq_or_transGen.mp h).resolve_left hne.symm⟩
  rw [hp T₁, hp T₂, e.map_anc, ne_eq, ne_eq, e.toEquiv.injective.eq_iff]

theorem map_siblingLt {T₁ : KOrderedTree k A n₁} {T₂ : KOrderedTree k A n₂} (e : Iso T₁ T₂)
    {u v : Fin n₁} : T₁.SiblingLt u v ↔ T₂.SiblingLt (e.toEquiv u) (e.toEquiv v) := by
  refine ⟨fun ⟨w, i, j, c₁, c₂, hij, h1, h2, ha1, ha2⟩ =>
    ⟨e.toEquiv w, i, j, e.toEquiv c₁, e.toEquiv c₂, hij, (e.map_succ w i c₁).mp h1,
      (e.map_succ w j c₂).mp h2, e.map_anc.mp ha1, e.map_anc.mp ha2⟩,
    fun ⟨w, i, j, c₁, c₂, hij, h1, h2, ha1, ha2⟩ =>
    ⟨e.toEquiv.symm w, i, j, e.toEquiv.symm c₁, e.toEquiv.symm c₂, hij,
      by rwa [e.map_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
      by rwa [e.map_succ, Equiv.apply_symm_apply, Equiv.apply_symm_apply],
      by rwa [e.map_anc, Equiv.apply_symm_apply],
      by rwa [e.map_anc, Equiv.apply_symm_apply]⟩⟩

end Iso

end KOrderedTree

/-! ### Parenthesized token strings and ordered ancestor trees for `SortedTerm` -/

/-- Token alphabet for representing a sorted term as a parenthesized string over `σ`. -/
inductive SortedTermToken {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    Type _ where
  /-- A function symbol `f ∈ Σ`. -/
  | op (f : σ.Op) : SortedTermToken σ
  /-- Opening parenthesis `(`. -/
  | lparen : SortedTermToken σ
  /-- Closing parenthesis `)`. -/
  | rparen : SortedTermToken σ

/-- Equivalence encoding `SortedTermToken σ` as `σ.Op ⊕ Bool` for `DecidableEq` and `Fintype`. -/
def sortedTermTokenEquiv {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    SortedTermToken σ ≃ σ.Op ⊕ Bool where
  toFun := fun | .op f => .inl f | .lparen => .inr false | .rparen => .inr true
  invFun := fun | .inl f => .op f | .inr false => .lparen | .inr true => .rparen
  left_inv := fun | .op _ => rfl | .lparen => rfl | .rparen => rfl
  right_inv := fun | .inl _ => rfl | .inr false => rfl | .inr true => rfl

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    DecidableEq (SortedTermToken σ) :=
  (sortedTermTokenEquiv σ).decidableEq

instance {S : Type*} [Fintype S] [DecidableEq S] (σ : SortedSignature S) :
    Fintype (SortedTermToken σ) :=
  Fintype.ofEquiv _ (sortedTermTokenEquiv σ).symm

/-- Wrap any non-empty word `w : List A` over a finite alphabet as an `OrderedStruct`. -/
@[expose] def listWordOrderedStruct {A : Type*} (w : List A) (hw : 0 < w.length) :
    OrderedStruct (wordLanguage A) where
  size := w.length
  size_pos := hw
  input := wordStructure w

namespace SortedTerm

variable {S : Type*} [Fintype S] [DecidableEq S] {σ : SortedSignature S}

/-- Parenthesized string representation of a sorted term: `f` for constants (`arity f = 0`),
and `f(t₁⋯tᵣ)` for compound terms (`arity f > 0`). -/
@[expose] def toTokens : {s : S} → SortedTerm σ s → List (SortedTermToken σ)
  | _, .app f args =>
      if σ.arity f = 0 then
        [.op f]
      else
        [.op f, .lparen] ++ (List.ofFn fun i => (args i).toTokens).flatten ++ [.rparen]

theorem toTokens_app (f : σ.Op) (args : (i : Fin (σ.arity f)) → SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).toTokens =
      if σ.arity f = 0 then [.op f]
      else [.op f, .lparen] ++ (List.ofFn fun i => (args i).toTokens).flatten ++ [.rparen] := by rfl

theorem toTokens_length_pos {s : S} (t : SortedTerm σ s) : 0 < t.toTokens.length := by
  cases t with
  | app f args => unfold toTokens; split_ifs <;> simp

theorem toTokens_length_eq_of_arity_zero {f : σ.Op} (hf : σ.arity f = 0)
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).toTokens.length = 1 := by
  simp [toTokens, hf]

theorem toTokens_length_eq_of_arity_pos {f : σ.Op} (hf : σ.arity f ≠ 0)
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).toTokens.length = 3 + ∑ i, (args i).toTokens.length := by
  simp only [toTokens, hf, ↓reduceIte, List.length_append, List.length_cons, List.length_nil,
    length_flatten_ofFn]
  omega

theorem size_le_toTokens_length : ∀ {s : S} (t : SortedTerm σ s), t.size ≤ t.toTokens.length
  | _, .app f args => by
      by_cases hf : σ.arity f = 0
      · have h0 : ∑ i : Fin (σ.arity f), (args i).size = 0 :=
          Finset.sum_eq_zero fun i _ => absurd i.isLt (by omega)
        simp only [size, toTokens, hf, ↓reduceIte, h0, List.length_cons, List.length_nil]
        omega
      · rw [size, toTokens_length_eq_of_arity_pos hf]
        have hsum : (∑ i, (args i).size) ≤ ∑ i, (args i).toTokens.length :=
          Finset.sum_le_sum fun i _ => size_le_toTokens_length (args i)
        omega

theorem toTokens_length_le_three_mul_size :
    ∀ {s : S} (t : SortedTerm σ s), t.toTokens.length ≤ 3 * t.size
  | _, .app f args => by
      by_cases hf : σ.arity f = 0
      · simp [toTokens, hf, size]
      · rw [toTokens_length_eq_of_arity_pos hf, size]
        have hsum : (∑ i, (args i).toTokens.length) ≤ ∑ i, 3 * (args i).size :=
          Finset.sum_le_sum fun i _ => toTokens_length_le_three_mul_size (args i)
        rw [← Finset.mul_sum] at hsum
        omega

theorem toTokens_length_le_size_cube {s : S} (t : SortedTerm σ s) :
    t.toTokens.length ≤ t.size ^ 3 := by
  by_cases h1 : t.size = 1
  · cases t with
    | app f args =>
        have hf : σ.arity f = 0 := by
          by_contra hne
          have h0 : 0 < σ.arity f := Nat.pos_of_ne_zero hne
          have hpos := (args ⟨0, h0⟩).size_pos
          have hsum := Finset.single_le_sum (f := fun i => (args i).size)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, h0⟩)
          simp only [size] at h1; omega
        rw [toTokens_length_eq_of_arity_zero hf, h1]; decide
  · have h2 : 2 ≤ t.size := by have := t.size_pos; omega
    have h3 : 3 * t.size ≤ t.size ^ 3 := by
      have hsq : 3 ≤ t.size * t.size := by nlinarith
      calc 3 * t.size ≤ (t.size * t.size) * t.size := Nat.mul_le_mul_right t.size hsq
        _ = t.size ^ 3 := by ring
    exact (toTokens_length_le_three_mul_size t).trans h3

/-- Word structure of the parenthesized token string of `t`. -/
@[expose] def toWordOrderedStruct {s : S} (t : SortedTerm σ s) :
    OrderedStruct (wordLanguage (SortedTermToken σ)) :=
  listWordOrderedStruct t.toTokens t.toTokens_length_pos

/-- Embed node `v` of child `args i` into `Fin (SortedTerm.app f args).size`. -/
@[expose] def childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) : Fin (SortedTerm.app f args).size :=
  ⟨1 + blockStart (fun j => (args j).size) i + v.val, by
    have := blockStart_add_lt_sum (fun j => (args j).size) i v.isLt
    simp only [size]; omega⟩
theorem childNode_val {f : σ.Op} (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) :
    (childNode args i v).val = 1 + blockStart (fun j => (args j).size) i + v.val := by rfl

private theorem childNode_ne_zero {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) :
    (childNode args i v).val ≠ 0 := by
  dsimp [childNode]; omega

private theorem blockDecomp_childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size)
    (h : (childNode args i v).val - 1 < ∑ j, (args j).size) :
    blockDecomp (fun j => (args j).size) ((childNode args i v).val - 1) h = ⟨i, v⟩ :=
  (blockDecomp_eq_iff (fun j => (args j).size) h i v).mpr (by dsimp [childNode]; omega)

private theorem eq_zero_or_exists_childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (v : Fin (SortedTerm.app f args).size) :
    v = ⟨0, size_pos _⟩ ∨
      ∃ (i : Fin (σ.arity f)) (w : Fin (args i).size), v = childNode args i w := by
  by_cases hv : v.val = 0
  · exact Or.inl (Fin.ext hv)
  · have hlt : v.val - 1 < ∑ j, (args j).size := by
      have := v.isLt; simp only [size] at this; omega
    let p := blockDecomp (fun j => (args j).size) (v.val - 1) hlt
    have hp := blockStart_blockDecomp (fun j => (args j).size) (v.val - 1) hlt
    exact Or.inr ⟨p.1, p.2, Fin.ext (by dsimp [childNode, p]; omega)⟩

private theorem childNode_inj {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    {i₁ i₂ : Fin (σ.arity f)} {v₁ : Fin (args i₁).size} {v₂ : Fin (args i₂).size}
    (h : childNode args i₁ v₁ = childNode args i₂ v₂) :
    ∃ hi : i₁ = i₂, hi ▸ v₁ = v₂ := by
  have hv : blockStart (fun j => (args j).size) i₁ + v₁.val =
      blockStart (fun j => (args j).size) i₂ + v₂.val := by
    have := congrArg Fin.val h; dsimp [childNode] at this; omega
  obtain ⟨hi, ho⟩ := blockStart_inj (fun j => (args j).size) v₁.isLt v₂.isLt hv
  subst hi; exact ⟨rfl, Fin.ext ho⟩

private theorem childNode_lt_iff {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    {i₁ i₂ : Fin (σ.arity f)} {v₁ : Fin (args i₁).size} {v₂ : Fin (args i₂).size} :
    (childNode args i₁ v₁).val < (childNode args i₂ v₂).val ↔
      i₁ < i₂ ∨ (∃ hi : i₁ = i₂, (hi ▸ v₁).val < v₂.val) := by
  dsimp [childNode]
  rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
  · have := blockStart_lt_of_lt (fun j => (args j).size) v₁.isLt (o₂ := v₂.val) hlt
    exact ⟨fun _ => Or.inl hlt, fun _ => by omega⟩
  · simp
  · have := blockStart_lt_of_lt (fun j => (args j).size) v₂.isLt (o₂ := v₁.val) hgt
    exact ⟨fun h => by omega, fun h => by
      rcases h with h | ⟨rfl, _⟩
      · exact absurd (lt_trans hgt h) (lt_irrefl _)
      · exact absurd rfl (ne_of_gt hgt)⟩

/-- Operator label of the `v`-th node (in DFS pre-order) of a sorted term. -/
def nodeOp : {s : S} → (t : SortedTerm σ s) → Fin t.size → σ.Op
  | _, .app f args, v =>
      if hv : v.val = 0 then f
      else
        let d := blockDecomp (fun i => (args i).size) (v.val - 1) (by
          have := v.isLt; simp only [size] at this; omega)
        (args d.1).nodeOp d.2

theorem nodeOp_root {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).nodeOp ⟨0, size_pos _⟩ = f := by rfl

private theorem dite_childNode_blockDecomp {α : Type*} {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size)
    (z : α) (g : (Σ j : Fin (σ.arity f), Fin (args j).size) → α) :
    (if _ : (childNode args i v).val = 0 then z
     else g (blockDecomp (fun j => (args j).size) ((childNode args i v).val - 1)
       (by have := (childNode args i v).isLt; simp only [size] at this; omega))) =
      g ⟨i, v⟩ := by
  have hne := childNode_ne_zero args i v
  simp only [hne, ↓reduceDIte]
  rw [blockDecomp_childNode args i v]

theorem nodeOp_childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) :
    (SortedTerm.app f args).nodeOp (childNode args i v) = (args i).nodeOp v := by
  conv_lhs => unfold nodeOp
  exact dite_childNode_blockDecomp args i v f fun d => (args d.1).nodeOp d.2

/-- `i`-th child of node `v` (in DFS pre-order) of a sorted term. -/
def nodeSucc : {s : S} → (t : SortedTerm σ s) → Fin t.size → Fin σ.maxRank → Option (Fin t.size)
  | _, .app f args, v, d =>
      if hv : v.val = 0 then
        if hd : d.val < σ.arity f then
          some (childNode args ⟨d.val, hd⟩ ⟨0, (args ⟨d.val, hd⟩).size_pos⟩)
        else none
      else
        let p := blockDecomp (fun i => (args i).size) (v.val - 1) (by
          have := v.isLt; simp only [size] at this; omega)
        ((args p.1).nodeSucc p.2 d).map (childNode args p.1)

theorem nodeSucc_root {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i)) (d : Fin σ.maxRank) :
    (SortedTerm.app f args).nodeSucc ⟨0, size_pos _⟩ d =
      if hd : d.val < σ.arity f then
        some (childNode args ⟨d.val, hd⟩ ⟨0, (args ⟨d.val, hd⟩).size_pos⟩)
      else none := by rfl

theorem nodeSucc_childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) (d : Fin σ.maxRank) :
    (SortedTerm.app f args).nodeSucc (childNode args i v) d =
      ((args i).nodeSucc v d).map (childNode args i) := by
  conv_lhs => unfold nodeSucc
  exact dite_childNode_blockDecomp args i v _ fun p =>
    ((args p.1).nodeSucc p.2 d).map (childNode args p.1)

theorem nodeSucc_lt : ∀ {s : S} (t : SortedTerm σ s) {u v : Fin t.size} {d : Fin σ.maxRank},
    t.nodeSucc u d = some v → u.val < v.val
  | _, .app f args, u, v, d, h => by
      rcases eq_zero_or_exists_childNode args u with rfl | ⟨i, u₀, rfl⟩
      · rw [nodeSucc_root] at h
        split_ifs at h with hd
        injection h with hv; rw [← hv]; dsimp [childNode]; omega
      · rw [nodeSucc_childNode, Option.map_eq_some_iff] at h
        obtain ⟨w, hw, rfl⟩ := h
        have hlt := nodeSucc_lt (args i) hw; dsimp [childNode]; omega

theorem nodeSucc_edge_disjoint :
    ∀ {s : S} (t : SortedTerm σ s) (u : Fin t.size) (i j : Fin σ.maxRank) (v : Fin t.size),
      t.nodeSucc u i = some v → t.nodeSucc u j = some v → i = j
  | _, .app f args, u, i, j, v, hi, hj => by
      rcases eq_zero_or_exists_childNode args u with rfl | ⟨idx, u₀, rfl⟩
      · rw [nodeSucc_root] at hi hj
        split_ifs at hi hj with hdi hdj
        injection hi with hvi; injection hj with hvj
        obtain ⟨heq, _⟩ := childNode_inj args (hvi.trans hvj.symm)
        exact Fin.ext (Fin.mk.inj heq)
      · rw [nodeSucc_childNode, Option.map_eq_some_iff] at hi hj
        obtain ⟨wi, hwi, hvi⟩ := hi; obtain ⟨wj, hwj, hvj⟩ := hj
        obtain ⟨_, hweq⟩ := childNode_inj args (hvi.trans hvj.symm); subst hweq
        exact nodeSucc_edge_disjoint (args idx) u₀ i j wi hwi hwj

theorem nodeSucc_unique_parent :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size), v.val ≠ 0 →
      ∃! u : Fin t.size, ∃ d : Fin σ.maxRank, t.nodeSucc u d = some v
  | _, .app f args, v, hv => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, v₀, rfl⟩
      · exact absurd rfl hv
      · by_cases hv0 : v₀.val = 0
        · have hv0_eq : v₀ = ⟨0, (args i).size_pos⟩ := Fin.ext hv0; subst hv0_eq
          refine ⟨⟨0, size_pos _⟩,
            ⟨⟨i.val, lt_of_lt_of_le i.isLt (σ.arity_le_maxRank f)⟩, ?_⟩, ?_⟩
          · rw [nodeSucc_root]; simp [i.isLt]
          · rintro u ⟨d, hud⟩
            rcases eq_zero_or_exists_childNode args u with rfl | ⟨iu, u₀, rfl⟩
            · rfl
            · rw [nodeSucc_childNode, Option.map_eq_some_iff] at hud
              obtain ⟨w, hw, heq⟩ := hud; obtain ⟨hi, hweq⟩ := childNode_inj args heq; subst hi
              have := nodeSucc_lt (args iu) hw; have : w.val = 0 := congrArg Fin.val hweq; omega
        · obtain ⟨u₀, ⟨d₀, hd₀⟩, huniq⟩ := nodeSucc_unique_parent (args i) v₀ hv0
          refine ⟨childNode args i u₀, ⟨d₀, by rw [nodeSucc_childNode, hd₀]; rfl⟩, ?_⟩
          rintro u' ⟨d', hd'⟩
          rcases eq_zero_or_exists_childNode args u' with rfl | ⟨iu, u₀', rfl⟩
          · rw [nodeSucc_root] at hd'
            split_ifs at hd' with hdd
            injection hd' with heq; obtain ⟨hi, h0⟩ := childNode_inj args heq; subst hi
            exact absurd (congrArg Fin.val h0).symm hv0
          · rw [nodeSucc_childNode, Option.map_eq_some_iff] at hd'
            obtain ⟨w, hw, heq⟩ := hd'; obtain ⟨hi, hweq⟩ := childNode_inj args heq
            subst hi; subst hweq; rw [huniq u₀' ⟨d', hw⟩]

/-- The canonical `σ.maxRank`-ordered rooted tree of a sorted term `t`, indexed in DFS pre-order. -/
@[expose] def toTree {s : S} (t : SortedTerm σ s) : KOrderedTree σ.maxRank σ.Op t.size where
  size_pos := t.size_pos
  succ := t.nodeSucc
  label v f := t.nodeOp v = f
  root := ⟨0, t.size_pos⟩
  acyclic := fun u hu => by
    have hlt : ∀ a b, Relation.TransGen (fun x y => ∃ d, t.nodeSucc x d = some y) a b →
        a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => obtain ⟨d, hd⟩ := h; exact nodeSucc_lt t hd
      | tail _ h ih => obtain ⟨d, hd⟩ := h; exact lt_trans ih (nodeSucc_lt t hd)
    exact Nat.lt_irrefl u.val (hlt u u hu)
  edge_disjoint := nodeSucc_edge_disjoint t
  root_no_parent u i h := by have := nodeSucc_lt t h; dsimp at this; omega
  unique_parent v hv := nodeSucc_unique_parent t v (fun h => hv (Fin.ext h))

/-- Ancestor-representation `OrderedStruct` of a sorted term `t`. -/
@[expose] def toAncOrderedStruct {s : S} (t : SortedTerm σ s) :
    OrderedStruct (treeAncLanguage σ.maxRank σ.Op) :=
  t.toTree.toAncOrderedStruct

/-- Position in `t.toTokens` of the `.op` token for node `v : Fin t.size`. -/
def symPos : {s : S} → (t : SortedTerm σ s) → Fin t.size → Fin t.toTokens.length
  | _, .app f args, v =>
      if hv : v.val = 0 then ⟨0, toTokens_length_pos _⟩
      else
        let p := blockDecomp (fun i => (args i).size) (v.val - 1) (by
          have := v.isLt; simp only [size] at this; omega)
        have hf : σ.arity f ≠ 0 := by intro h0; exact absurd p.1.isLt (by omega)
        ⟨2 + blockStart (fun i => (args i).toTokens.length) p.1 + ((args p.1).symPos p.2).val, by
          rw [toTokens_length_eq_of_arity_pos hf]
          have := blockStart_add_lt_sum (fun i => (args i).toTokens.length) p.1
            ((args p.1).symPos p.2).isLt
          omega⟩

/-- Length of the contiguous token slice in `t.toTokens` occupied by the subtree rooted at `v`. -/
def tokSpan : {s : S} → (t : SortedTerm σ s) → Fin t.size → ℕ
  | _, .app f args, v =>
      if hv : v.val = 0 then (SortedTerm.app f args).toTokens.length
      else
        let p := blockDecomp (fun i => (args i).size) (v.val - 1) (by
          have := v.isLt; simp only [size] at this; omega)
        (args p.1).tokSpan p.2

private theorem symPos_root {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i)) :
    ((SortedTerm.app f args).symPos ⟨0, size_pos _⟩).val = 0 := rfl

private theorem tokSpan_root {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i)) :
    (SortedTerm.app f args).tokSpan ⟨0, size_pos _⟩ = (SortedTerm.app f args).toTokens.length := rfl

private theorem symPos_childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) :
    ((SortedTerm.app f args).symPos (childNode args i v)).val =
      2 + blockStart (fun j => (args j).toTokens.length) i + ((args i).symPos v).val := by
  conv_lhs => unfold symPos
  exact congrArg Fin.val (dite_childNode_blockDecomp args i v _ fun p =>
    (⟨2 + blockStart (fun j => (args j).toTokens.length) p.1 + ((args p.1).symPos p.2).val, by
      have hf : σ.arity f ≠ 0 := by intro h0; exact absurd p.1.isLt (by omega)
      rw [toTokens_length_eq_of_arity_pos hf]
      have := blockStart_add_lt_sum (fun j => (args j).toTokens.length) p.1
        ((args p.1).symPos p.2).isLt
      omega⟩ : Fin (SortedTerm.app f args).toTokens.length))

private theorem tokSpan_childNode {f : σ.Op}
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (v : Fin (args i).size) :
    (SortedTerm.app f args).tokSpan (childNode args i v) = (args i).tokSpan v := by
  conv_lhs => unfold tokSpan
  exact dite_childNode_blockDecomp args i v _ fun p => (args p.1).tokSpan p.2

theorem tokSpan_pos : ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size), 0 < t.tokSpan v
  | _, .app f args, v => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · exact toTokens_length_pos _
      · rw [tokSpan_childNode]; exact tokSpan_pos (args i) w

theorem tokSpan_eq_one_of_arity_zero :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size), σ.arity (t.nodeOp v) = 0 → t.tokSpan v = 1
  | _, .app f args, v, h => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · rw [tokSpan_root]; exact toTokens_length_eq_of_arity_zero h args
      · rw [nodeOp_childNode] at h; rw [tokSpan_childNode]
        exact tokSpan_eq_one_of_arity_zero (args i) w h

theorem tokSpan_ge_four_of_arity_pos :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size), 0 < σ.arity (t.nodeOp v) → 4 ≤ t.tokSpan v
  | _, .app f args, v, h => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · rw [tokSpan_root, toTokens_length_eq_of_arity_pos (by exact Nat.ne_of_gt h)]
        have h0 := (args ⟨0, h⟩).toTokens_length_pos
        have hsum := Finset.single_le_sum (f := fun i => (args i).toTokens.length)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, h⟩)
        omega
      · rw [nodeOp_childNode] at h; rw [tokSpan_childNode]
        exact tokSpan_ge_four_of_arity_pos (args i) w h

theorem symPos_add_tokSpan_le :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size),
      (t.symPos v).val + t.tokSpan v ≤ t.toTokens.length
  | _, .app f args, v => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · rw [symPos_root, tokSpan_root]; omega
      · rw [symPos_childNode, tokSpan_childNode]
        have hf : σ.arity f ≠ 0 := fun h0 => absurd i.isLt (by omega)
        rw [toTokens_length_eq_of_arity_pos hf]
        have ih := symPos_add_tokSpan_le (args i) w
        have hbs := blockStart_add_le_sum (fun j => (args j).toTokens.length) i
        omega

theorem symPos_strictMono : ∀ {s : S} (t : SortedTerm σ s), StrictMono t.symPos
  | _, .app f args => fun u v huv => by
      rcases eq_zero_or_exists_childNode args u with rfl | ⟨iu, ou, rfl⟩ <;>
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨iv, ov, rfl⟩
      · exact absurd huv (lt_irrefl _)
      · apply Fin.lt_def.mpr; rw [symPos_root, symPos_childNode]; omega
      · exact absurd (Fin.lt_def.mp huv) (by dsimp [childNode]; omega)
      · apply Fin.lt_def.mpr
        rw [symPos_childNode, symPos_childNode]
        rcases (childNode_lt_iff args).mp (Fin.lt_def.mp huv) with hlt | ⟨heq, hov⟩
        · have := blockStart_lt_of_lt (fun j => (args j).toTokens.length)
            ((args iu).symPos ou).isLt (o₂ := ((args iv).symPos ov).val) hlt
          omega
        · subst heq; dsimp only at hov
          have ih := Fin.lt_def.mp (symPos_strictMono (args iu) (Fin.lt_def.mpr hov))
          omega

private theorem getElem_toTokens_child {f : σ.Op} (hf : σ.arity f ≠ 0)
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (off : ℕ) (hoff : off < (args i).toTokens.length)
    (hbd : 2 + blockStart (fun j => (args j).toTokens.length) i + off <
      (SortedTerm.app f args).toTokens.length) :
    (SortedTerm.app f args).toTokens[
        2 + blockStart (fun j => (args j).toTokens.length) i + off]'hbd =
      (args i).toTokens[off]'hoff := by
  have h1 : (SortedTerm.app f args).toTokens =
      ([.op f, .lparen] ++ (List.ofFn fun j => (args j).toTokens).flatten) ++ [.rparen] := by
    simp [toTokens, hf]
  have hflat : blockStart (fun j => (args j).toTokens.length) i + off <
      (List.ofFn fun j => (args j).toTokens).flatten.length := by
    rw [length_flatten_ofFn]; exact blockStart_add_lt_sum _ i hoff
  have hleft : 2 + blockStart (fun j => (args j).toTokens.length) i + off <
      ([SortedTermToken.op f, .lparen] ++
        (List.ofFn fun j => (args j).toTokens).flatten).length := by
    rw [List.length_append, List.length_cons, List.length_cons, List.length_nil]; omega
  simp_rw [h1]
  rw [List.getElem_append_left hleft,
    List.getElem_append_right (by simp only [List.length_cons, List.length_nil]; omega)]
  convert getElem_flatten_ofFn (fun j => (args j).toTokens) i off hoff hflat using 2
  simp only [List.length_cons, List.length_nil]; omega

theorem getElem_toTokens_symPos :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size),
      t.toTokens[(t.symPos v).val]'(t.symPos v).isLt = .op (t.nodeOp v)
  | _, .app f args, v => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · simp only [symPos_root, nodeOp_root]; unfold toTokens; split_ifs <;> rfl
      · have hf : σ.arity f ≠ 0 := fun h0 => absurd i.isLt (by omega)
        simp only [symPos_childNode, nodeOp_childNode]
        exact (getElem_toTokens_child hf args i _ ((args i).symPos w).isLt _).trans
          (getElem_toTokens_symPos (args i) w)

theorem getElem_toTokens_lparen :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size) (har : 0 < σ.arity (t.nodeOp v)),
      have hlt : (t.symPos v).val + 1 < t.toTokens.length := by
        have := tokSpan_ge_four_of_arity_pos t v har
        have := symPos_add_tokSpan_le t v; omega
      t.toTokens[(t.symPos v).val + 1]'hlt = .lparen
  | _, .app f args, v, har => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · have hf : σ.arity f ≠ 0 := Nat.ne_of_gt har
        simp only [symPos_root]; simp [toTokens, hf]
      · have hf : σ.arity f ≠ 0 := fun h0 => absurd i.isLt (by omega)
        rw [nodeOp_childNode] at har
        have hsub : ((args i).symPos w).val + 1 < (args i).toTokens.length := by
          have := tokSpan_ge_four_of_arity_pos (args i) w har
          have := symPos_add_tokSpan_le (args i) w; omega
        have heq : ((SortedTerm.app f args).symPos (childNode args i w)).val + 1 =
            2 + blockStart (fun j => (args j).toTokens.length) i +
              (((args i).symPos w).val + 1) := by
          rw [symPos_childNode]; omega
        simp_rw [heq]
        exact (getElem_toTokens_child hf args i _ hsub _).trans
          (getElem_toTokens_lparen (args i) w har)

theorem getElem_toTokens_rparen :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size), 0 < σ.arity (t.nodeOp v) →
      have hlt : (t.symPos v).val + t.tokSpan v - 1 < t.toTokens.length := by
        have := tokSpan_pos t v; have := symPos_add_tokSpan_le t v; omega
      t.toTokens[(t.symPos v).val + t.tokSpan v - 1]'hlt = .rparen
  | _, .app f args, v, har => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · have hf : σ.arity f ≠ 0 := Nat.ne_of_gt har
        have h1 : (SortedTerm.app f args).toTokens =
            ([.op f, .lparen] ++ (List.ofFn fun j => (args j).toTokens).flatten) ++ [.rparen] := by
          simp [toTokens, hf]
        simp only [symPos_root, tokSpan_root]
        simp_rw [h1]
        rw [List.getElem_append_right (by simp)]
        simp
      · have hf : σ.arity f ≠ 0 := fun h0 => absurd i.isLt (by omega)
        rw [nodeOp_childNode] at har
        have hsp_pos := tokSpan_pos (args i) w
        have hsub : ((args i).symPos w).val + (args i).tokSpan w - 1 <
            (args i).toTokens.length := by
          have := symPos_add_tokSpan_le (args i) w; omega
        have heq : ((SortedTerm.app f args).symPos (childNode args i w)).val +
            (SortedTerm.app f args).tokSpan (childNode args i w) - 1 =
            2 + blockStart (fun j => (args j).toTokens.length) i +
              (((args i).symPos w).val + (args i).tokSpan w - 1) := by
          rw [symPos_childNode, tokSpan_childNode]; omega
        simp_rw [heq]
        exact (getElem_toTokens_child hf args i _ hsub _).trans
          (getElem_toTokens_rparen (args i) w har)

/-- Classify every token position in `t.toTokens` as either `(v, op)`, `(v, lparen)`, or
`(v, rparen)`. -/
theorem classify_toTokens :
    ∀ {s : S} (t : SortedTerm σ s) (pos : Fin t.toTokens.length),
      (∃ v : Fin t.size, t.symPos v = pos ∧
          t.toTokens[pos.val]'pos.isLt = .op (t.nodeOp v)) ∨
      (∃ v : Fin t.size, 0 < σ.arity (t.nodeOp v) ∧ (t.symPos v).val + 1 = pos.val ∧
          t.toTokens[pos.val]'pos.isLt = .lparen) ∨
      (∃ v : Fin t.size, 0 < σ.arity (t.nodeOp v) ∧
          (t.symPos v).val + t.tokSpan v - 1 = pos.val ∧
          t.toTokens[pos.val]'pos.isLt = .rparen)
  | _, .app f args, pos => by
      by_cases hf : σ.arity f = 0
      · have hlen := toTokens_length_eq_of_arity_zero hf args
        have hp0 : pos.val = 0 := by have := pos.isLt; omega
        left
        refine ⟨⟨0, size_pos _⟩, Fin.ext (by rw [symPos_root, hp0]), ?_⟩
        have h0 := getElem_toTokens_symPos (SortedTerm.app f args) ⟨0, size_pos _⟩
        simpa only [symPos_root, hp0] using h0
      · have hpos_ar : 0 < σ.arity ((SortedTerm.app f args).nodeOp ⟨0, size_pos _⟩) := by
          rw [nodeOp_root]; omega
        have hlen := toTokens_length_eq_of_arity_pos hf args
        by_cases hp0 : pos.val = 0
        · left
          refine ⟨⟨0, size_pos _⟩, Fin.ext (by rw [symPos_root, hp0]), ?_⟩
          have h0 := getElem_toTokens_symPos (SortedTerm.app f args) ⟨0, size_pos _⟩
          simpa only [symPos_root, hp0] using h0
        · by_cases hp1 : pos.val = 1
          · right; left
            refine ⟨⟨0, size_pos _⟩, hpos_ar, by rw [symPos_root]; omega, ?_⟩
            have hlp := getElem_toTokens_lparen (SortedTerm.app f args) ⟨0, size_pos _⟩ hpos_ar
            simpa only [symPos_root, hp1] using hlp
          · by_cases hplast : pos.val = (SortedTerm.app f args).toTokens.length - 1
            · right; right
              refine ⟨⟨0, size_pos _⟩, hpos_ar, by rw [symPos_root, tokSpan_root]; omega, ?_⟩
              have hrp := getElem_toTokens_rparen (SortedTerm.app f args) ⟨0, size_pos _⟩ hpos_ar
              simpa only [symPos_root, tokSpan_root, zero_add, hplast] using hrp
            · have hmid : pos.val - 2 < ∑ i, (args i).toTokens.length := by have := pos.isLt; omega
              let q := blockDecomp (fun i => (args i).toTokens.length) (pos.val - 2) hmid
              have hqsum : blockStart (fun i => (args i).toTokens.length) q.1 + q.2.val =
                  pos.val - 2 :=
                blockStart_blockDecomp (fun i => (args i).toTokens.length) (pos.val - 2) hmid
              have hpos_eq : pos.val =
                  2 + blockStart (fun i => (args i).toTokens.length) q.1 + q.2.val := by omega
              have hget_eq : (SortedTerm.app f args).toTokens[pos.val]'pos.isLt =
                  (args q.1).toTokens[q.2.val]'q.2.isLt := by
                simp_rw [hpos_eq]
                exact getElem_toTokens_child hf args q.1 q.2.val q.2.isLt _
              rcases classify_toTokens (args q.1) q.2 with
                ⟨v₀, hpos0, htok0⟩ | ⟨v₀, har0, hpos0, htok0⟩ | ⟨v₀, har0, hpos0, htok0⟩
              · left
                refine ⟨childNode args q.1 v₀, Fin.ext ?_, ?_⟩
                · rw [symPos_childNode, hpos0]; omega
                · rw [hget_eq, htok0, nodeOp_childNode]
              · right; left
                refine ⟨childNode args q.1 v₀, by rwa [nodeOp_childNode], ?_, ?_⟩
                · rw [symPos_childNode]; omega
                · rw [hget_eq, htok0]
              · right; right
                have hts_pos := tokSpan_pos (args q.1) v₀
                refine ⟨childNode args q.1 v₀, by rwa [nodeOp_childNode], ?_, ?_⟩
                · rw [symPos_childNode, tokSpan_childNode]; omega
                · rw [hget_eq, htok0]

theorem exists_symPos_of_op {s : S} (t : SortedTerm σ s) (pos : Fin t.toTokens.length) (g : σ.Op)
    (htok : t.toTokens[pos.val]'pos.isLt = .op g) : ∃ v : Fin t.size, t.symPos v = pos := by
  rcases classify_toTokens t pos with ⟨v, hv, _⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩ <;>
    first | exact ⟨v, hv⟩ | (rw [h] at htok; cases htok)

theorem exists_lparen_of_getElem {s : S} (t : SortedTerm σ s) (pos : Fin t.toTokens.length)
    (htok : t.toTokens[pos.val]'pos.isLt = .lparen) :
    ∃ v : Fin t.size, 0 < σ.arity (t.nodeOp v) ∧ (t.symPos v).val + 1 = pos.val := by
  rcases classify_toTokens t pos with ⟨_, _, h⟩ | ⟨v, har, hv, _⟩ | ⟨_, _, _, h⟩ <;>
    first | exact ⟨v, har, hv⟩ | (rw [h] at htok; cases htok)

theorem exists_rparen_of_getElem {s : S} (t : SortedTerm σ s) (pos : Fin t.toTokens.length)
    (htok : t.toTokens[pos.val]'pos.isLt = .rparen) :
    ∃ v : Fin t.size, 0 < σ.arity (t.nodeOp v) ∧
      (t.symPos v).val + t.tokSpan v - 1 = pos.val := by
  rcases classify_toTokens t pos with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨v, har, hv, _⟩ <;>
    first | exact ⟨v, har, hv⟩ | (rw [h] at htok; cases htok)

/-! ### Parenthesis balance and characterization of `Anc`, `Edge`, `succ`, `SiblingLt` -/

/-- Number of occurrences of token `tok` in `w` at indices `r` with `a ≤ r ≤ b`. -/
def tokCount {A : Type*} [DecidableEq A] (w : List A) (tok : A) (a b : ℕ) : ℕ :=
  (Finset.univ.filter fun r : Fin w.length => a ≤ r.val ∧ r.val ≤ b ∧ w[r.val] = tok).card

private theorem tokCount_split {A : Type*} [DecidableEq A] (w : List A) (tok : A)
    {a m b : ℕ} (h1 : a ≤ m) (h2 : m ≤ b) :
    tokCount w tok a b = tokCount w tok a m + tokCount w tok (m + 1) b := by
  unfold tokCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1; ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    by_cases hrm : r.val ≤ m
    · exact ⟨fun ⟨ha, _, ht⟩ => Or.inl ⟨ha, hrm, ht⟩, fun h => by
        rcases h with ⟨ha, _, ht⟩ | ⟨hm1, _, _⟩
        · exact ⟨ha, le_trans hrm h2, ht⟩
        · omega⟩
    · exact ⟨fun ⟨_, hb, ht⟩ => Or.inr ⟨by omega, hb, ht⟩, fun h => by
        rcases h with ⟨_, hm, _⟩ | ⟨hm1, hb, ht⟩
        · omega
        · exact ⟨by omega, hb, ht⟩⟩
  · rw [Finset.disjoint_left]; intro r hL hR
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hL hR; omega

private theorem tokCount_single {A : Type*} [DecidableEq A] (w : List A) (tok : A)
    {i : ℕ} (hi : i < w.length) :
    tokCount w tok i i = if w[i]'hi = tok then 1 else 0 := by
  unfold tokCount
  split_ifs with h
  · have : (Finset.univ.filter fun r : Fin w.length =>
        i ≤ r.val ∧ r.val ≤ i ∧ w[r.val] = tok) = {⟨i, hi⟩} := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.ext_iff]
      constructor
      · intro ⟨h1, h2, _⟩; omega
      · intro hr; subst hr; exact ⟨le_rfl, le_rfl, h⟩
    rw [this, Finset.card_singleton]
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _ ⟨h1, h2, heq⟩
    have hr : r.val = i := by omega
    subst hr; exact h heq

private theorem tokCount_append_left {A : Type*} [DecidableEq A] (u v : List A) (tok : A)
    {a b : ℕ} (hb : b < u.length) :
    tokCount (u ++ v) tok a b = tokCount u tok a b := by
  unfold tokCount
  refine Finset.card_bij (fun r hr => ⟨r.val, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨hr.1, hr.2.1, ?_⟩
      simpa only [List.getElem_append_left (by omega : r.val < u.length)] using hr.2.2)
    (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨r.val, by simp; omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, hr.1, hr.2.1, true_and]
      rw [List.getElem_append_left r.isLt]; exact hr.2.2)

private theorem tokCount_append_right {A : Type*} [DecidableEq A] (u v : List A) (tok : A)
    {a b : ℕ} (ha : u.length ≤ a) (hab : a ≤ b) :
    tokCount (u ++ v) tok a b = tokCount v tok (a - u.length) (b - u.length) := by
  unfold tokCount
  refine Finset.card_bij (fun r hr => ⟨r.val - u.length, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have := r.isLt; simp only [List.length_append] at this; omega⟩)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨by omega, by omega, ?_⟩
      simpa only [List.getElem_append_right (by omega : u.length ≤ r.val)] using hr.2.2)
    (fun r₁ hr₁ r₂ hr₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have := Fin.mk.inj h; exact Fin.ext (by omega))
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      refine ⟨⟨u.length + r.val, by simp⟩, ?_, Fin.ext (by simp)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by omega, ?_⟩
      rw [List.getElem_append_right (by omega)]
      simpa only [Nat.add_sub_cancel_left] using hr.2.2)

private theorem paren_balance_flatten_ofFn {m : ℕ} (ws : Fin m → List (SortedTermToken σ))
    (hws : ∀ i,
      tokCount (ws i) .lparen 0 ((ws i).length - 1) =
        tokCount (ws i) .rparen 0 ((ws i).length - 1) ∧
      ∀ r < (ws i).length, tokCount (ws i) .rparen 0 r ≤ tokCount (ws i) .lparen 0 r) :
    tokCount (List.ofFn ws).flatten .lparen 0 ((List.ofFn ws).flatten.length - 1) =
      tokCount (List.ofFn ws).flatten .rparen 0 ((List.ofFn ws).flatten.length - 1) ∧
    (∀ r < (List.ofFn ws).flatten.length,
      tokCount (List.ofFn ws).flatten .rparen 0 r ≤
        tokCount (List.ofFn ws).flatten .lparen 0 r) := by
  induction m with
  | zero => simp [tokCount]
  | succ m ih =>
      rw [List.ofFn_succ, List.flatten_cons]
      let u := ws 0
      let v := (List.ofFn fun i : Fin m => ws i.succ).flatten
      have hu := hws 0
      have hv := ih (fun i => ws i.succ) (fun i => hws i.succ)
      change tokCount (u ++ v) .lparen 0 ((u ++ v).length - 1) =
          tokCount (u ++ v) .rparen 0 ((u ++ v).length - 1) ∧
        ∀ r < (u ++ v).length, tokCount (u ++ v) .rparen 0 r ≤ tokCount (u ++ v) .lparen 0 r
      constructor
      · by_cases hu0 : u.length = 0
        · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
          rw [hu_nil, List.nil_append]; exact hv.1
        · by_cases hv0 : v.length = 0
          · have hv_nil : v = [] := List.eq_nil_of_length_eq_zero hv0
            rw [hv_nil, List.append_nil]; exact hu.1
          · rw [tokCount_split (u ++ v) .lparen (m := u.length - 1) (by omega) (by simp; omega),
              tokCount_split (u ++ v) .rparen (m := u.length - 1) (by omega) (by simp; omega),
              tokCount_append_left u v .lparen (by omega),
              tokCount_append_left u v .rparen (by omega)]
            have hadd : u.length - 1 + 1 = u.length := by omega
            rw [hadd, tokCount_append_right u v .lparen le_rfl (by simp; omega),
              tokCount_append_right u v .rparen le_rfl (by simp; omega), Nat.sub_self]
            have hsub : (u ++ v).length - 1 - u.length = v.length - 1 := by simp; omega
            rw [hsub]
            exact congrArg₂ (· + ·) hu.1 hv.1
      · intro r hr
        by_cases hru : r < u.length
        · rw [tokCount_append_left u v .rparen hru, tokCount_append_left u v .lparen hru]
          exact hu.2 r hru
        · by_cases hu0 : u.length = 0
          · have hu_nil : u = [] := List.eq_nil_of_length_eq_zero hu0
            rw [hu_nil, List.nil_append] at hr ⊢; exact hv.2 r hr
          · rw [tokCount_split (u ++ v) .rparen (m := u.length - 1) (by omega) (by omega),
              tokCount_split (u ++ v) .lparen (m := u.length - 1) (by omega) (by omega),
              tokCount_append_left u v .rparen (by omega),
              tokCount_append_left u v .lparen (by omega)]
            have hadd : u.length - 1 + 1 = u.length := by omega
            rw [hadd, tokCount_append_right u v .rparen le_rfl (by omega),
              tokCount_append_right u v .lparen le_rfl (by omega), Nat.sub_self]
            have hr' : r - u.length < v.length := by rw [List.length_append] at hr; omega
            have h1 : tokCount u .lparen 0 (u.length - 1) = tokCount u .rparen 0 (u.length - 1) :=
              hu.1
            have h2 : tokCount v .rparen 0 (r - u.length) ≤ tokCount v .lparen 0 (r - u.length) :=
              hv.2 (r - u.length) hr'
            omega

/-- Global parenthesis balance of `t.toTokens`: every prefix has `≥` as many `(` as `)`, and the
whole word has equal counts. -/
theorem toTokens_paren_balance : ∀ {s : S} (t : SortedTerm σ s),
    tokCount t.toTokens .lparen 0 (t.toTokens.length - 1) =
      tokCount t.toTokens .rparen 0 (t.toTokens.length - 1) ∧
    (∀ r < t.toTokens.length,
      tokCount t.toTokens .rparen 0 r ≤ tokCount t.toTokens .lparen 0 r)
  | _, .app f args => by
      by_cases hf : σ.arity f = 0
      · have hw : (SortedTerm.app f args).toTokens = [.op f] := by simp [toTokens, hf]
        rw [hw]
        refine ⟨by simp [tokCount], fun r hr => ?_⟩
        have hr0 : r = 0 := by simp at hr; omega
        subst hr0; simp [tokCount_single]
      · let body := (List.ofFn fun i => (args i).toTokens).flatten
        have hb := paren_balance_flatten_ofFn (fun i => (args i).toTokens)
          (fun i => toTokens_paren_balance (args i))
        have hw : (SortedTerm.app f args).toTokens =
            ([.op f, .lparen] ++ body) ++ [.rparen] := by simp [toTokens, hf, body]
        have hlen_pos : 0 < body.length := by
          have : 0 < σ.arity f := Nat.pos_of_ne_zero hf
          have h0 := (args ⟨0, this⟩).toTokens_length_pos
          have hsum := Finset.single_le_sum (f := fun i => (args i).toTokens.length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, this⟩)
          dsimp [body]; rw [length_flatten_ofFn]; omega
        have hbody_count : ∀ tok r, r < body.length →
            tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 2 (2 + r) =
              tokCount body tok 0 r := fun tok r hr => by
          rw [tokCount_append_left _ _ tok (by simp; omega),
            tokCount_append_right [.op f, .lparen] body tok (by simp) (by omega)]
          simp
        have hpref01 : ∀ tok, tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 0 1 =
            (if tok = .op f then 1 else 0) + (if tok = .lparen then 1 else 0) := fun tok => by
          rw [tokCount_split _ tok (m := 0) le_rfl (by omega),
            tokCount_single _ tok (by simp), tokCount_single _ tok (by simp)]
          simp [eq_comm]
        have hlast : ∀ tok, tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok
            (2 + body.length) (2 + body.length) = if tok = .rparen then 1 else 0 := fun tok => by
          have hlt1 : 2 + body.length <
              (([SortedTermToken.op f, .lparen] ++ body) ++ [SortedTermToken.rparen]).length := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          have hle1 : ([SortedTermToken.op f, .lparen] ++ body).length ≤ 2 + body.length := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          rw [tokCount_single _ tok hlt1, List.getElem_append_right hle1]
          simp [eq_comm]
        have hsplit_full : ∀ tok, tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 0
            (2 + body.length) =
            tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 0 1 +
            tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 2 (2 + (body.length - 1)) +
            tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok
              (2 + body.length) (2 + body.length) := fun tok => by
          rw [tokCount_split _ tok (m := 2 + (body.length - 1)) (by omega) (by omega),
            tokCount_split _ tok (m := 1) (by omega) (by omega)]
          have : 2 + (body.length - 1) + 1 = 2 + body.length := by omega
          rw [this]
        have hfull_eq : tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) .lparen 0
            (2 + body.length) =
            tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) .rparen 0 (2 + body.length) := by
          rw [hsplit_full .lparen, hsplit_full .rparen, hpref01 .lparen, hpref01 .rparen,
            hbody_count .lparen (body.length - 1) (by omega),
            hbody_count .rparen (body.length - 1) (by omega),
            hlast .lparen, hlast .rparen]
          have hb1 : tokCount body .lparen 0 (body.length - 1) =
              tokCount body .rparen 0 (body.length - 1) := hb.1
          simp [hb1]; omega
        rw [hw]
        constructor
        · have htot : (([SortedTermToken.op f, .lparen] ++ body) ++
              [SortedTermToken.rparen]).length - 1 = 2 + body.length := by
            simp only [List.length_append, List.length_cons, List.length_nil]; omega
          rw [htot]; exact hfull_eq
        · intro r hr
          simp only [List.length_append, List.length_cons, List.length_nil] at hr
          by_cases hr0 : r = 0
          · subst hr0; simp [tokCount_single]
          · by_cases hr1 : r = 1
            · subst hr1; rw [hpref01 .rparen, hpref01 .lparen]; simp
            · by_cases hrlast : r = 2 + body.length
              · subst hrlast; exact le_of_eq hfull_eq.symm
              · have hr2 : 2 ≤ r ∧ r - 2 < body.length := by omega
                have hsp : ∀ tok, tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 0 r =
                    tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 0 1 +
                    tokCount (([.op f, .lparen] ++ body) ++ [.rparen]) tok 2 (2 + (r - 2)) :=
                  fun tok => by
                    rw [tokCount_split _ tok (m := 1) (by omega) (by omega)]
                    have : 2 + (r - 2) = r := by omega
                    rw [this]
                rw [hsp .rparen, hsp .lparen, hpref01 .rparen, hpref01 .lparen,
                  hbody_count .rparen (r - 2) hr2.2, hbody_count .lparen (r - 2) hr2.2]
                have hle : tokCount body .rparen 0 (r - 2) ≤ tokCount body .lparen 0 (r - 2) :=
                  hb.2 (r - 2) hr2.2
                simp; omega

private theorem tokCount_child_slice {f : σ.Op} (hf : σ.arity f ≠ 0)
    (args : ∀ i : Fin (σ.arity f), SortedTerm σ (σ.argSort f i))
    (i : Fin (σ.arity f)) (tok : SortedTermToken σ) {a b : ℕ}
    (hb : b < (args i).toTokens.length) :
    let off := 2 + blockStart (fun j => (args j).toTokens.length) i
    tokCount (SortedTerm.app f args).toTokens tok (off + a) (off + b) =
      tokCount (args i).toTokens tok a b := by
  intro off
  unfold tokCount
  have hlen := toTokens_length_eq_of_arity_pos hf args
  refine Finset.card_bij (fun r hr => ⟨r.val - off, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr; omega⟩)
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      refine ⟨by omega, by omega, ?_⟩
      have hr_sub : r.val - off < (args i).toTokens.length := by omega
      have hreq : r.val = 2 + blockStart (fun j => (args j).toTokens.length) i + (r.val - off) := by
        dsimp [off]; omega
      have hget : (SortedTerm.app f args).toTokens[r.val]'r.isLt =
          (args i).toTokens[r.val - off]'hr_sub := by
        have hch := getElem_toTokens_child hf args i (r.val - off) hr_sub (by omega)
        convert hch using 2
      exact hget.symm.trans hr.2.2)
    (fun r₁ hr₁ r₂ hr₂ h => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      have := Fin.mk.inj h; exact Fin.ext (by omega))
    (fun r hr => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
      have hlt : off + r.val < (SortedTerm.app f args).toTokens.length := by
        rw [hlen]
        have := blockStart_add_lt_sum (fun j => (args j).toTokens.length) i r.isLt
        dsimp [off]; omega
      refine ⟨⟨off + r.val, hlt⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by omega, by omega, ?_⟩
      exact (getElem_toTokens_child hf args i r.val r.isLt _).trans hr.2.2)

/-- Exact matching-parenthesis characterization of `tokSpan`: for every compound node `v`
(`σ.arity (nodeOp t v) > 0`), `q = symPos t v + tokSpan t v - 1` is the unique position
`q > symPos t v` where `(` and `)` first return to equal count on `[symPos t v + 1, q]`. -/
theorem toTokens_matchParen :
    ∀ {s : S} (t : SortedTerm σ s) (v : Fin t.size), 0 < σ.arity (t.nodeOp v) →
      let p := (t.symPos v).val
      let q := p + t.tokSpan v - 1
      p + 1 < q ∧ q < t.toTokens.length ∧
      tokCount t.toTokens .lparen (p + 1) q = tokCount t.toTokens .rparen (p + 1) q ∧
      ∀ r, p + 1 ≤ r → r < q →
        tokCount t.toTokens .rparen (p + 1) r < tokCount t.toTokens .lparen (p + 1) r
  | _, .app f args, v, har => by
      rcases eq_zero_or_exists_childNode args v with rfl | ⟨i, w, rfl⟩
      · rw [nodeOp_root] at har
        have hf : σ.arity f ≠ 0 := Nat.ne_of_gt har
        have hlen := toTokens_length_eq_of_arity_pos hf args
        have hsum_pos : 0 < ∑ j, (args j).toTokens.length := by
          have h0 := (args ⟨0, har⟩).toTokens_length_pos
          have := Finset.single_le_sum (f := fun j => (args j).toTokens.length)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ ⟨0, har⟩)
          omega
        dsimp only
        rw [symPos_root, tokSpan_root, zero_add]
        have hbal := toTokens_paren_balance (SortedTerm.app f args)
        have htok0 : ∀ tok, tok ≠ .op f →
            tokCount (SortedTerm.app f args).toTokens tok 0 0 = 0 := fun tok hne => by
          rw [tokCount_single _ tok (toTokens_length_pos _)]
          have h0 : (SortedTerm.app f args).toTokens[0]'(toTokens_length_pos _) = .op f := by
            simp [toTokens, hf]
          simp [h0, Ne.symm hne]
        refine ⟨by omega, by omega, ?_, ?_⟩
        · have hspL := tokCount_split (SortedTerm.app f args).toTokens .lparen
            (a := 0) (m := 0) (b := (SortedTerm.app f args).toTokens.length - 1) le_rfl (by omega)
          have hspR := tokCount_split (SortedTerm.app f args).toTokens .rparen
            (a := 0) (m := 0) (b := (SortedTerm.app f args).toTokens.length - 1) le_rfl (by omega)
          rw [htok0 .lparen (fun h => by cases h), zero_add] at hspL
          rw [htok0 .rparen (fun h => by cases h), zero_add] at hspR
          simp only [zero_add] at hspL hspR ⊢
          rw [← hspL, ← hspR, hbal.1]
        · intro r hr1 hrq
          let body := (List.ofFn fun j => (args j).toTokens).flatten
          have hbody_len : body.length = ∑ j, (args j).toTokens.length := length_flatten_ofFn _
          have hw : (SortedTerm.app f args).toTokens =
              ([.op f, .lparen] ++ body) ++ [.rparen] := by simp [toTokens, hf, body]
          have htok1 : ∀ tok, tokCount (SortedTerm.app f args).toTokens tok 1 1 =
              if tok = .lparen then 1 else 0 := fun tok => by
            rw [tokCount_single _ tok (by omega)]; simp [hw, eq_comm]
          by_cases hr1' : r = 1
          · subst hr1'; rw [htok1 .rparen, htok1 .lparen]; simp
          · have hr2 : 2 ≤ r ∧ r - 2 < body.length := by omega
            have hsp' : ∀ tok, tokCount (SortedTerm.app f args).toTokens tok 1 r =
                tokCount (SortedTerm.app f args).toTokens tok 1 1 +
                tokCount body tok 0 (r - 2) := fun tok => by
              rw [tokCount_split _ tok (m := 1) le_rfl (by omega)]
              congr 1
              rw [hw, tokCount_append_left _ _ tok (by simp; omega),
                tokCount_append_right [.op f, .lparen] body tok (by simp) (by omega)]
              simp
            have hbody_pref : tokCount body .rparen 0 (r - 2) ≤ tokCount body .lparen 0 (r - 2) :=
              (paren_balance_flatten_ofFn (fun j => (args j).toTokens)
                (fun j => toTokens_paren_balance (args j))).2 (r - 2) hr2.2
            rw [hsp' .rparen, hsp' .lparen, htok1 .rparen, htok1 .lparen]
            simp; omega
      · have hf : σ.arity f ≠ 0 := fun h0 => absurd i.isLt (by omega)
        rw [nodeOp_childNode] at har
        have ih := toTokens_matchParen (args i) w har
        let off := 2 + blockStart (fun j => (args j).toTokens.length) i
        dsimp only at ih ⊢
        rw [symPos_childNode, tokSpan_childNode]
        have hqeq : off + ((args i).symPos w).val + (args i).tokSpan w - 1 =
            off + (((args i).symPos w).val + (args i).tokSpan w - 1) := by omega
        have hpeq : off + ((args i).symPos w).val + 1 =
            off + (((args i).symPos w).val + 1) := by omega
        have hlen := toTokens_length_eq_of_arity_pos hf args
        have hbs := blockStart_add_le_sum (fun j => (args j).toTokens.length) i
        refine ⟨by omega, by omega, ?_, ?_⟩
        · change tokCount _ _ (off + ((args i).symPos w).val + 1) _ = _
          rw [hpeq, hqeq, tokCount_child_slice hf args i .lparen ih.2.1,
            tokCount_child_slice hf args i .rparen ih.2.1]
          exact ih.2.2.1
        · intro r hr1 hrq
          have hr_eq : r = off + (r - off) := by omega
          have hr_lt : r - off < (args i).toTokens.length := by omega
          change tokCount _ _ (off + ((args i).symPos w).val + 1) r <
            tokCount _ _ (off + ((args i).symPos w).val + 1) r
          rw [hpeq, hr_eq, tokCount_child_slice hf args i .rparen hr_lt,
            tokCount_child_slice hf args i .lparen hr_lt]
          exact ih.2.2.2 (r - off) (by omega) (by omega)

/-- Characterization of `toTree.Anc u v` in terms of `symPos` and `tokSpan`. -/
theorem anc_iff_symPos_in_span :
    ∀ {s : S} (t : SortedTerm σ s) (u v : Fin t.size),
      t.toTree.Anc u v ↔
        (t.symPos u).val ≤ (t.symPos v).val ∧ (t.symPos v).val < (t.symPos u).val + t.tokSpan u
  | _, .app f args, u, v => by
      rcases eq_zero_or_exists_childNode args u with rfl | ⟨iu, ou, rfl⟩
      · change (SortedTerm.app f args).toTree.Anc (SortedTerm.app f args).toTree.root v ↔ _
        simp only [KOrderedTree.root_anc, true_iff, symPos_root, tokSpan_root, zero_add]
        exact ⟨Nat.zero_le _, ((SortedTerm.app f args).symPos v).isLt⟩
      · rcases eq_zero_or_exists_childNode args v with rfl | ⟨iv, ov, rfl⟩
        · have hno :
              ¬ (SortedTerm.app f args).toTree.Anc (childNode args iu ou) ⟨0, size_pos _⟩ := by
            intro hanc
            rcases Relation.reflTransGen_iff_eq_or_transGen.mp hanc with heq | htr
            · exact childNode_ne_zero args iu ou (congrArg Fin.val heq).symm
            · cases htr with
              | single h => obtain ⟨d, hd⟩ := h; exact toTree _ |>.root_no_parent _ d hd
              | tail _ h => obtain ⟨d, hd⟩ := h; exact toTree _ |>.root_no_parent _ d hd
          rw [symPos_childNode, symPos_root]; simp [hno]
        · have hanc_child : (SortedTerm.app f args).toTree.Anc (childNode args iu ou)
              (childNode args iv ov) ↔
              ∃ hi : iu = iv, (args iu).toTree.Anc ou (hi ▸ ov) := by
            constructor
            · intro hanc
              have hgen : ∀ y, (SortedTerm.app f args).toTree.Anc (childNode args iu ou) y →
                  ∃ w, y = childNode args iu w ∧ (args iu).toTree.Anc ou w := by
                intro y hy
                induction hy with
                | refl => exact ⟨ou, rfl, Relation.ReflTransGen.refl⟩
                | tail _ hxy ih =>
                    obtain ⟨w, rfl, houw⟩ := ih; obtain ⟨d, hd⟩ := hxy
                    change (SortedTerm.app f args).nodeSucc (childNode args iu w) d = some _ at hd
                    rw [nodeSucc_childNode, Option.map_eq_some_iff] at hd
                    obtain ⟨w', hw', rfl⟩ := hd
                    exact ⟨w', rfl, Relation.ReflTransGen.tail houw ⟨d, hw'⟩⟩
              obtain ⟨w, hweq, houw⟩ := hgen _ hanc
              obtain ⟨hi, hwo⟩ := childNode_inj args hweq.symm; subst hi; subst hwo
              exact ⟨rfl, houw⟩
            · rintro ⟨hi, hanc⟩
              subst hi; dsimp only at hanc
              induction hanc with
              | refl => exact Relation.ReflTransGen.refl
              | tail _ hst ih =>
                  obtain ⟨d, hd⟩ := hst
                  refine Relation.ReflTransGen.tail ih ⟨d, ?_⟩
                  change (args iu).nodeSucc _ d = some _ at hd
                  change (SortedTerm.app f args).nodeSucc (childNode args iu _) d = some _
                  rw [nodeSucc_childNode, hd]; rfl
          rw [hanc_child, symPos_childNode, symPos_childNode, tokSpan_childNode]
          constructor
          · rintro ⟨hi, hanc⟩
            subst hi; dsimp only at hanc
            have hih := (anc_iff_symPos_in_span (args iu) ou ov).mp hanc; omega
          · intro ⟨hle, hlt⟩
            have hi : iu = iv := by
              rcases lt_trichotomy iu iv with h1 | h1 | h1
              · have hbs := blockStart_le_of_lt (fun j => (args j).toTokens.length) h1
                have hsp := symPos_add_tokSpan_le (args iu) ou; omega
              · exact h1
              · have hbs := blockStart_le_of_lt (fun j => (args j).toTokens.length) h1
                have hsp := ((args iv).symPos ov).isLt; omega
            subst hi
            exact ⟨rfl, (anc_iff_symPos_in_span (args iu) ou ov).mpr (by omega)⟩

/-- Strict token-interval nesting for proper ancestors: `u ≺ v` implies `arity(u) > 0`,
`symPos u + 1 < symPos v`, and `symPos v + tokSpan v ≤ symPos u + tokSpan u - 1`. -/
theorem properAnc_symPos_bounds :
    ∀ {s : S} (t : SortedTerm σ s) {u v : Fin t.size}, t.toTree.ProperAnc u v →
      0 < σ.arity (t.nodeOp u) ∧
      (t.symPos u).val + 1 < (t.symPos v).val ∧
      (t.symPos v).val + t.tokSpan v ≤ (t.symPos u).val + t.tokSpan u - 1
  | _, .app f args, u, v, huv => by
      have hanc := Relation.TransGen.to_reflTransGen huv
      have hne : u ≠ v := fun h => by subst h; exact (SortedTerm.app f args).toTree.acyclic u huv
      rcases eq_zero_or_exists_childNode args u with rfl | ⟨iu, ou, rfl⟩
      · rcases eq_zero_or_exists_childNode args v with rfl | ⟨iv, ov, rfl⟩
        · exact absurd rfl hne
        · have hf : σ.arity f ≠ 0 := fun h0 => absurd iv.isLt (by omega)
          have hlen := toTokens_length_eq_of_arity_pos hf args
          have hsp_v := symPos_add_tokSpan_le (args iv) ov
          have hbs := blockStart_add_le_sum (fun j => (args j).toTokens.length) iv
          rw [nodeOp_root, symPos_root, tokSpan_root, symPos_childNode, tokSpan_childNode]
          exact ⟨by omega, by omega, by omega⟩
      · rcases eq_zero_or_exists_childNode args v with rfl | ⟨iv, ov, rfl⟩
        · have h1 := (anc_iff_symPos_in_span (SortedTerm.app f args) _ _).mp hanc
          rw [symPos_childNode, symPos_root] at h1; omega
        · have h1 := (anc_iff_symPos_in_span (SortedTerm.app f args) _ _).mp hanc
          rw [symPos_childNode, symPos_childNode, tokSpan_childNode] at h1
          have hi : iu = iv := by
            rcases lt_trichotomy iu iv with hlt | heq | hgt
            · have := blockStart_le_of_lt (fun j => (args j).toTokens.length) hlt
              have := symPos_add_tokSpan_le (args iu) ou; omega
            · exact heq
            · have := blockStart_le_of_lt (fun j => (args j).toTokens.length) hgt
              have := ((args iv).symPos ov).isLt; omega
          subst hi
          have hanc_sub : (args iu).toTree.Anc ou ov :=
            (anc_iff_symPos_in_span (args iu) ou ov).mpr (by omega)
          have hne_sub : ou ≠ ov := fun h => hne (by rw [h])
          have hprop : (args iu).toTree.ProperAnc ou ov :=
            (Relation.reflTransGen_iff_eq_or_transGen.mp hanc_sub).resolve_left hne_sub.symm
          obtain ⟨har', hlt', hle'⟩ := properAnc_symPos_bounds (args iu) hprop
          have hsp_pos := tokSpan_pos (args iu) ou
          rw [nodeOp_childNode, symPos_childNode, symPos_childNode, tokSpan_childNode,
            tokSpan_childNode]
          exact ⟨har', by omega, by omega⟩

/-- Helper: `v` is a child of `u` in `t.toTree` iff `u ≺ v` and no node lies strictly between
`u` and `v`. -/
theorem edge_iff_cover {s : S} (t : SortedTerm σ s) (u v : Fin t.size) :
    t.toTree.Edge u v ↔
      t.toTree.ProperAnc u v ∧ ¬ ∃ z, t.toTree.ProperAnc u z ∧ t.toTree.ProperAnc z v := by
  constructor
  · intro huv
    refine ⟨Relation.TransGen.single huv, ?_⟩
    rintro ⟨z, huz, hzv⟩
    have hvne : v ≠ t.toTree.root := by
      intro h; subst h; obtain ⟨d, hd⟩ := huv; exact t.toTree.root_no_parent u d hd
    cases hzv with
    | single hzv1 =>
        obtain ⟨_, _, huniq⟩ := t.toTree.unique_parent v hvne
        have hzu : z = u := (huniq z hzv1).trans (huniq u huv).symm
        rw [hzu] at huz; exact t.toTree.acyclic u huz
    | tail hzw hwv =>
        rename_i w
        obtain ⟨_, _, huniq⟩ := t.toTree.unique_parent v hvne
        have hwu : w = u := (huniq w hwv).trans (huniq u huv).symm
        rw [hwu] at hzw; exact t.toTree.acyclic u (Relation.TransGen.trans huz hzw)
  · rintro ⟨huv, hcov⟩
    cases huv with
    | single h1 => exact h1
    | tail huz hzv => exact False.elim (hcov ⟨_, huz, Relation.TransGen.single hzv⟩)

/-- The `d`-th child of `u` is the unique child `v` of `u` with exactly `d` smaller children of `u`
(ordered by `symPos`, i.e., DFS order). -/
theorem nodeSucc_eq_iff_card_lt {s : S} (t : SortedTerm σ s) (u v : Fin t.size)
    (d : Fin σ.maxRank) :
    t.nodeSucc u d = some v ↔
      t.toTree.Edge u v ∧
      (Finset.univ.filter fun w : Fin t.size =>
        (∃ d' : Fin σ.maxRank, t.nodeSucc u d' = some w) ∧
          (t.symPos w).val < (t.symPos v).val).card = d.val := by
  classical
  have hedge_rank : ∀ (d₁ d₂ : Fin σ.maxRank) (w₁ w₂ : Fin t.size),
      t.nodeSucc u d₁ = some w₁ → t.nodeSucc u d₂ = some w₂ →
      (d₁ < d₂ ↔ (t.symPos w₁).val < (t.symPos w₂).val) := by
    intro d₁ d₂ w₁ w₂ h1 h2
    have hlt_iff : ∀ {s' : S} (t' : SortedTerm σ s') (u' w₁' w₂' : Fin t'.size)
        (d₁' d₂' : Fin σ.maxRank),
        t'.nodeSucc u' d₁' = some w₁' → t'.nodeSucc u' d₂' = some w₂' →
        (d₁' < d₂' ↔ w₁'.val < w₂'.val) := by
      intro s' t'
      induction t' with
      | app f args ih =>
          intro u' w₁' w₂' d₁' d₂' h1' h2'
          rcases eq_zero_or_exists_childNode args u' with rfl | ⟨i, u₀, rfl⟩
          · rw [nodeSucc_root] at h1' h2'
            split_ifs at h1' h2' with hd1 hd2
            injection h1' with hw1; injection h2' with hw2
            rw [← hw1, ← hw2, childNode_lt_iff]
            exact ⟨fun hd => Or.inl hd, fun h => by
              rcases h with h | ⟨heq, hlt⟩
              · exact h
              · have hd : d₁' = d₂' := Fin.ext (Fin.mk.inj heq); subst hd; simp at hlt⟩
          · rw [nodeSucc_childNode, Option.map_eq_some_iff] at h1' h2'
            obtain ⟨c₁, hc1, rfl⟩ := h1'; obtain ⟨c₂, hc2, rfl⟩ := h2'
            simpa only [childNode, add_lt_add_iff_left] using ih i u₀ c₁ c₂ d₁' d₂' hc1 hc2
    exact (hlt_iff t u w₁ w₂ d₁ d₂ h1 h2).trans
      ⟨fun h => Fin.lt_def.mp (symPos_strictMono t (Fin.lt_def.mpr h)),
       fun h => Fin.lt_def.mp ((symPos_strictMono t).lt_iff_lt.mp (Fin.lt_def.mpr h))⟩
  have hprefix : ∀ (d' : Fin σ.maxRank),
      (∃ w, t.nodeSucc u d' = some w) ↔ d'.val < σ.arity (t.nodeOp u) := by
    intro d'
    have haux : ∀ {s' : S} (t' : SortedTerm σ s') (u' : Fin t'.size) (d' : Fin σ.maxRank),
        (∃ w, t'.nodeSucc u' d' = some w) ↔ d'.val < σ.arity (t'.nodeOp u') := by
      intro s' t'
      induction t' with
      | app f args ih =>
          intro u' d'
          rcases eq_zero_or_exists_childNode args u' with rfl | ⟨i, u₀, rfl⟩
          · rw [nodeSucc_root, nodeOp_root]; split_ifs with h <;> simp [h]
          · rw [nodeSucc_childNode, nodeOp_childNode]
            exact ⟨fun ⟨_, hw⟩ => by
                obtain ⟨c, hc, _⟩ := Option.map_eq_some_iff.mp hw; exact (ih i u₀ d').mp ⟨c, hc⟩,
              fun h => by
                obtain ⟨c, hc⟩ := (ih i u₀ d').mpr h
                exact ⟨childNode args i c, by rw [hc]; rfl⟩⟩
    exact haux t u d'
  have hcard : ∀ (d₀ : Fin σ.maxRank) (v₀ : Fin t.size), t.nodeSucc u d₀ = some v₀ →
      (Finset.univ.filter fun w : Fin t.size =>
        (∃ d' : Fin σ.maxRank, t.nodeSucc u d' = some w) ∧
          (t.symPos w).val < (t.symPos v₀).val).card = d₀.val := by
    intro d₀ v₀ hv₀
    have hd0_lt : d₀.val < σ.arity (t.nodeOp u) := (hprefix d₀).mp ⟨v₀, hv₀⟩
    refine (Finset.card_bij
      (fun w hw => (Classical.choose (Finset.mem_filter.mp hw).2.1).val)
      (fun w hw => by
        have hw' := (Finset.mem_filter.mp hw).2
        exact Finset.mem_range.mpr
          ((hedge_rank _ d₀ w v₀ (Classical.choose_spec hw'.1) hv₀).mpr hw'.2))
      (fun w₁ hw₁ w₂ hw₂ h => by
        have h1 := Classical.choose_spec (Finset.mem_filter.mp hw₁).2.1
        have h2 := Classical.choose_spec (Finset.mem_filter.mp hw₂).2.1
        rw [Fin.ext h] at h1; exact Option.some.inj (h1.symm.trans h2))
      (fun j hj => by
        have hj' := Finset.mem_range.mp hj
        let dj : Fin σ.maxRank := ⟨j, lt_trans hj' d₀.isLt⟩
        obtain ⟨w, hw⟩ := (hprefix dj).mpr (lt_trans hj' hd0_lt)
        refine ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨dj, hw⟩,
          (hedge_rank dj d₀ w v₀ hw hv₀).mp hj'⟩, ?_⟩
        exact congrArg Fin.val (nodeSucc_edge_disjoint t u _ dj w
          (Classical.choose_spec (⟨dj, hw⟩ : ∃ d', t.nodeSucc u d' = some w)) hw))).trans
      (Finset.card_range d₀.val)
  exact ⟨fun h => ⟨⟨d, h⟩, hcard d v h⟩, fun ⟨⟨d', hd'⟩, hc⟩ => by
    have : d' = d := Fin.ext ((hcard d' v hd').symm.trans hc); rwa [← this]⟩

/-- If `SiblingLt u v`, then `u`'s entire token interval precedes `v`'s first token. -/
theorem siblingLt_symPos_le {s : S} (t : SortedTerm σ s) {u v : Fin t.size}
    (h : t.toTree.SiblingLt u v) :
    (t.symPos u).val + t.tokSpan u ≤ (t.symPos v).val := by
  obtain ⟨w, i, j, c₁, c₂, hij, hc1, hc2, ha1, ha2⟩ := h
  have h1 : ∀ {s' : S} (t' : SortedTerm σ s') (w' c₁' c₂' : Fin t'.size) (i' j' : Fin σ.maxRank),
      i' < j' → t'.nodeSucc w' i' = some c₁' → t'.nodeSucc w' j' = some c₂' →
      (t'.symPos c₁').val + t'.tokSpan c₁' ≤ (t'.symPos c₂').val := by
    intro s' t'
    induction t' with
    | app f args ih =>
        intro w' c₁' c₂' i' j' hij' h1' h2'
        rcases eq_zero_or_exists_childNode args w' with rfl | ⟨idx, w₀, rfl⟩
        · rw [nodeSucc_root] at h1' h2'
          split_ifs at h1' h2' with hi' hj'
          injection h1' with hc1'; injection h2' with hc2'
          rw [← hc1', ← hc2', symPos_childNode, tokSpan_childNode, symPos_childNode]
          have hle := blockStart_le_of_lt (fun a => (args a).toTokens.length)
            (i₁ := ⟨i'.val, hi'⟩) (i₂ := ⟨j'.val, hj'⟩) hij'
          have hsp1 := symPos_add_tokSpan_le (args ⟨i'.val, hi'⟩) ⟨0, (args _).size_pos⟩
          omega
        · rw [nodeSucc_childNode, Option.map_eq_some_iff] at h1' h2'
          obtain ⟨x₁, hx1, rfl⟩ := h1'; obtain ⟨x₂, hx2, rfl⟩ := h2'
          rw [symPos_childNode, tokSpan_childNode, symPos_childNode]
          have := ih idx w₀ x₁ x₂ i' j' hij' hx1 hx2; omega
  have hc12 := h1 t w c₁ c₂ i j hij hc1 hc2
  have hu_le : (t.symPos u).val + t.tokSpan u ≤ (t.symPos c₁).val + t.tokSpan c₁ := by
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp ha1 with rfl | htr
    · exact le_rfl
    · have := (properAnc_symPos_bounds t htr).2.2; omega
  have hv_ge : (t.symPos c₂).val ≤ (t.symPos v).val :=
    ((anc_iff_symPos_in_span t c₂ v).mp ha2).1
  omega

/-- Any two `Anc`-incomparable nodes in `t.toTree` are ordered by `SiblingLt`. -/
theorem siblingLt_or_of_incomparable {s : S} (t : SortedTerm σ s) {u v : Fin t.size}
    (huv : ¬ t.toTree.Anc u v) (hvu : ¬ t.toTree.Anc v u) :
    t.toTree.SiblingLt u v ∨ t.toTree.SiblingLt v u := by
  classical
  let S_ca := Finset.univ.filter fun w : Fin t.size => t.toTree.Anc w u ∧ t.toTree.Anc w v
  have hne : S_ca.Nonempty := ⟨t.toTree.root, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, t.toTree.root_anc u, t.toTree.root_anc v⟩⟩
  obtain ⟨w, hw_mem, hw_max⟩ := S_ca.exists_max_image (fun x : Fin t.size => x.val) hne
  obtain ⟨hwu, hwv⟩ := (Finset.mem_filter.mp hw_mem).2
  have hwu_p : t.toTree.ProperAnc w u :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hwu).resolve_left (fun h => huv (h.symm ▸ hwv))
  have hwv_p : t.toTree.ProperAnc w v :=
    (Relation.reflTransGen_iff_eq_or_transGen.mp hwv).resolve_left (fun h => hvu (h.symm ▸ hwu))
  have hfirst : ∀ {a b : Fin t.size}, t.toTree.ProperAnc a b →
      ∃ c, t.toTree.Edge a c ∧ t.toTree.Anc c b := fun h => by
    induction h with
    | single h => exact ⟨_, h, Relation.ReflTransGen.refl⟩
    | tail _ hst ih =>
        obtain ⟨c, hac, hcb⟩ := ih; exact ⟨c, hac, Relation.ReflTransGen.tail hcb hst⟩
  obtain ⟨c₁, ⟨i, hi⟩, hc1u⟩ := hfirst hwu_p
  obtain ⟨c₂, ⟨j, hj⟩, hc2v⟩ := hfirst hwv_p
  have hij_ne : i ≠ j := by
    intro heq; subst heq
    have hc_eq : c₁ = c₂ := Option.some.inj (hi.symm.trans hj); subst hc_eq
    have := hw_max c₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc1u, hc2v⟩)
    have := nodeSucc_lt t hi; omega
  rcases lt_trichotomy i j with hlt | heq | hgt
  · exact Or.inl ⟨w, i, j, c₁, c₂, hlt, hi, hj, hc1u, hc2v⟩
  · exact absurd heq hij_ne
  · exact Or.inr ⟨w, j, i, c₂, c₁, hgt, hj, hi, hc2v, hc1u⟩

theorem tokCount_eq_card {A : Type*} [DecidableEq A] (w : List A) (tok : A) (a b : ℕ) :
    tokCount w tok a b =
      (Finset.univ.filter fun r : Fin w.length => a ≤ r.val ∧ r.val ≤ b ∧ w[r.val] = tok).card := by
  rfl
theorem toTree_root {s : S} (t : SortedTerm σ s) : t.toTree.root = ⟨0, t.size_pos⟩ := by rfl
theorem toTree_succ {s : S} (t : SortedTerm σ s) (u : Fin t.size) (d : Fin σ.maxRank) :
    t.toTree.succ u d = t.nodeSucc u d := by rfl
theorem toTree_label {s : S} (t : SortedTerm σ s) (v : Fin t.size) (f : σ.Op) :
    t.toTree.label v f ↔ t.nodeOp v = f := by rfl
theorem toTree_edge {s : S} (t : SortedTerm σ s) (u v : Fin t.size) :
    t.toTree.Edge u v ↔ ∃ d : Fin σ.maxRank, t.nodeSucc u d = some v := by rfl
theorem symPos_zero_val {s : S} (t : SortedTerm σ s) : (t.symPos ⟨0, t.size_pos⟩).val = 0 := by
  cases t; rfl

end SortedTerm

end Papers.arxiv_1704_08705
