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

public import Papers.arxiv_1704_08705.TupleEnc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Guarded Graph Transductions in EC-Representation (Lemma 3.7)

Formalizes FOM-computable `m`-dimensional guarded graph transductions (`GuardedGraphTransduction`,
`GuardedGraphTransduction.apply`) and **Lemma 3.7 (`lem:guarded`)**: for every FOM-computable
guarded graph transduction `I`, the mapping `ec(G) ↦ ec(I(G))` is FOM-computable
(`guardedTransduction_ec_fomComputable`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt)

/-! ### Guarded graph transductions and Lemma 3.7 (`lem:guarded`) -/

section GuardedTransduction

/-- An `m`-dimensional FOM-computable guarded graph transduction mapping valid `k`-ordered
`A`-labelled graphs `G` (given in EC-representation) to `k'`-ordered `B`-labelled graphs `I(G)`
whose node set is a subset of `V(G)^m × Fin c` (Section 3.2). -/
structure GuardedGraphTransduction (k : ℕ) (A : Type*) (k' : ℕ) (B : Type*) (m c : ℕ) where
  /-- Precondition selecting valid source graphs (defaults to all `k`-ordered graphs). -/
  Valid : ∀ {n : ℕ}, KOrderedGraph k A n → Prop := fun _ => True
  /-- FOM formula defining the active nodes `(u, a) ∈ V(G)^m × Fin c`. -/
  dom : Fin c → FOMFormula (ecLanguage k A) (Fin m)
  /-- FOM formula defining the `d`-th edge relation `((u, a), (v, b)) ∈ E_d^{I(G)}`. -/
  edge : Fin k' → Fin c → Fin c → FOMFormula (ecLanguage k A) (Fin m ⊕ Fin m)
  /-- FOM formula defining the node label predicate `P_b` on `(u, a)`. -/
  label : B → Fin c → FOMFormula (ecLanguage k A) (Fin m)
  /-- Non-emptiness of `I(G)` on valid source graphs. -/
  nonempty : ∀ {n : ℕ} (G : KOrderedGraph k A n), Valid G →
    ∃ u : Fin m → Fin n, ∃ a : Fin c, ((dom a).Realize (inst := G.toECStructure) u)
  /-- Color encodability: holds automatically whenever `2 ≤ n` or `c ≤ n` (in particular whenever
  only color `0` is active on 1-node graphs). -/
  color_encodable : ∀ {n : ℕ} (G : KOrderedGraph k A n), Valid G →
    2 ≤ n ∨ ∀ u : Fin m → Fin n, ∀ a : Fin c, ((dom a).Realize (inst := G.toECStructure) u) →
      a.val = 0
  /-- Every edge connects active nodes. -/
  edge_dom : ∀ {n : ℕ} (G : KOrderedGraph k A n), Valid G →
    ∀ (d : Fin k') (a b : Fin c) (u v : Fin m → Fin n),
      ((edge d a b).Realize (inst := G.toECStructure) (Sum.elim u v)) →
      ((dom a).Realize (inst := G.toECStructure) u ∧
        (dom b).Realize (inst := G.toECStructure) v)
  /-- Functionality of each ordered edge relation `E_d^{I(G)}`. -/
  edge_func : ∀ {n : ℕ} (G : KOrderedGraph k A n), Valid G →
    ∀ (d : Fin k') (a b₁ b₂ : Fin c) (u v₁ v₂ : Fin m → Fin n),
      ((edge d a b₁).Realize (inst := G.toECStructure) (Sum.elim u v₁)) →
      ((edge d a b₂).Realize (inst := G.toECStructure) (Sum.elim u v₂)) →
      v₁ = v₂ ∧ b₁ = b₂
  /-- Guardedness: every edge `((u, a), (v, b))` is witnessed by a connector `γ : Connector k m`. -/
  guarded : ∀ {n : ℕ} (G : KOrderedGraph k A n), Valid G →
    ∀ (d : Fin k') (a b : Fin c) (u v : Fin m → Fin n),
      ((edge d a b).Realize (inst := G.toECStructure) (Sum.elim u v)) →
      ∃ γ : Connector k m, γ.Connects G u v

namespace GuardedGraphTransduction

variable {k : ℕ} {A : Type*} {k' : ℕ} {B : Type*} {m c : ℕ}

/-- Active `(lexRank u, a)` indices in `Fin (n ^ m * c)` for a source graph `G`. -/
private noncomputable def activeCodes (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) : Finset (Fin (n ^ m * c)) := by
  classical
  let _ := G.toECStructure
  exact Finset.univ.filter fun p : Fin (n ^ m * c) =>
    let qa := finProdFinEquiv.symm p
    (T.dom qa.2).Realize (lexEquiv.symm qa.1)

/-- Number of nodes of `T.apply G hV`. -/
noncomputable def outSize (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) : ℕ :=
  (T.activeCodes G).card

theorem outSize_pos (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G) : 0 < T.outSize G := by
  classical
  obtain ⟨u, a, hua⟩ := T.nonempty G hV
  refine Finset.card_pos.mpr ⟨finProdFinEquiv (lexEquiv u, a), ?_⟩
  unfold activeCodes
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
  exact hua

theorem outSize_le (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) : T.outSize G ≤ c * n ^ m := by
  unfold outSize
  have h := Finset.card_le_univ (T.activeCodes G)
  simpa only [Fintype.card_fin, mul_comm] using h

/-- Canonical lexicographic unranking of output nodes of `T.apply G hV` to
`(u, a) ∈ V(G)^m × Fin c`. -/
noncomputable def unrankNode (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (i : Fin (T.outSize G)) :
    (Fin m → Fin n) × Fin c :=
  let qa := finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl i)
  (lexEquiv.symm qa.1, qa.2)

theorem realize_dom_unrankNode (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (i : Fin (T.outSize G)) :
    (T.dom (T.unrankNode G i).2).Realize (inst := G.toECStructure) (T.unrankNode G i).1 := by
  classical
  have hmem := Finset.orderEmbOfFin_mem (T.activeCodes G) rfl i
  unfold activeCodes at hmem
  exact (Finset.mem_filter.mp hmem).2

theorem exists_unrankNode_eq (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) {u : Fin m → Fin n} {a : Fin c}
    (hdom : (T.dom a).Realize (inst := G.toECStructure) u) :
    ∃ i : Fin (T.outSize G), T.unrankNode G i = (u, a) := by
  classical
  have hmem : finProdFinEquiv (lexEquiv u, a) ∈ T.activeCodes G := by
    unfold activeCodes
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.symm_apply_apply]
    exact hdom
  have hcoe : finProdFinEquiv (lexEquiv u, a) ∈ ((T.activeCodes G : Finset _) : Set _) :=
    Finset.mem_coe.mpr hmem
  rw [← Finset.range_orderEmbOfFin (T.activeCodes G) rfl] at hcoe
  obtain ⟨i, hi⟩ := Set.mem_range.mp hcoe
  refine ⟨i, ?_⟩
  unfold unrankNode
  dsimp only
  rw [hi, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

theorem unrankNode_injective (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) : Function.Injective (T.unrankNode G) := by
  intro i j hij
  unfold unrankNode at hij
  dsimp only at hij
  have h1 : lexEquiv.symm (finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl i)).1 =
      lexEquiv.symm (finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl j)).1 :=
    congrArg Prod.fst hij
  have h2 : (finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl i)).2 =
      (finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl j)).2 :=
    congrArg (Prod.snd : (Fin m → Fin n) × Fin c → Fin c) hij
  have hp : finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl i) =
      finProdFinEquiv.symm ((T.activeCodes G).orderEmbOfFin rfl j) :=
    Prod.ext (lexEquiv.symm.injective h1) h2
  exact ((T.activeCodes G).orderEmbOfFin rfl).injective (finProdFinEquiv.symm.injective hp)

/-- The output `k'`-ordered `B`-labelled graph `I(G)` produced by `T` on a valid graph `G`. -/
noncomputable def apply (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G) :
    KOrderedGraph k' B (T.outSize G) where
  size_pos := T.outSize_pos G hV
  succ i d := by
    classical
    let _ := G.toECStructure
    exact if h : ∃ j : Fin (T.outSize G),
        (T.edge d (T.unrankNode G i).2 (T.unrankNode G j).2).Realize
          (Sum.elim (T.unrankNode G i).1 (T.unrankNode G j).1)
      then some (Classical.choose h) else none
  label i b :=
    let _ := G.toECStructure
    (T.label b (T.unrankNode G i).2).Realize (T.unrankNode G i).1

theorem apply_succ_iff (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G)
    (i j : Fin (T.outSize G)) (d : Fin k') :
    (T.apply G hV).succ i d = some j ↔
      ((T.edge d (T.unrankNode G i).2 (T.unrankNode G j).2).Realize (inst := G.toECStructure)
         (Sum.elim (T.unrankNode G i).1 (T.unrankNode G j).1)) := by
  classical
  let _ := G.toECStructure
  unfold apply
  dsimp only
  constructor
  · intro h
    split_ifs at h with hex
    injection h with hj; subst hj
    exact Classical.choose_spec hex
  · intro hedge
    have hex : ∃ j' : Fin (T.outSize G),
        (T.edge d (T.unrankNode G i).2 (T.unrankNode G j').2).Realize
          (Sum.elim (T.unrankNode G i).1 (T.unrankNode G j').1) := ⟨j, hedge⟩
    rw [dite_eq_left hex]
    congr 1
    have hsp := Classical.choose_spec hex
    obtain ⟨hv, hb⟩ := T.edge_func G hV d _ _ _ _ _ _ hsp hedge
    exact T.unrankNode_injective G (Prod.ext hv hb)

theorem apply_label_iff (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G)
    (i : Fin (T.outSize G)) (b : B) :
    (T.apply G hV).label i b ↔
      ((T.label b (T.unrankNode G i).2).Realize
        (inst := G.toECStructure) (T.unrankNode G i).1) := Iff.rfl

/-- Base `(m + bitWidth c)`-dimensional FOM interpretation defining the node domain of `I(G)`. -/
private noncomputable def baseInterp (T : GuardedGraphTransduction k A k' B m c) :
    FOMInterp (ecLanguage k A) emptyLanguage (m + bitWidth c) where
  domain :=
    FOMFormula.iOr fun a : Fin c =>
      FOMFormula.and
        (isColorTupleFOM c a fun j => Fin.natAdd m j)
        ((T.dom a).relabel fun j => Fin.castAdd (bitWidth c) j)
  rel {_} R := Empty.elim R

private theorem interp_unrank (T : GuardedGraphTransduction k A k' B m c)
    {L' : FirstOrder.Language}
    (I : FOMInterp (ecLanguage k A) L' (m + bitWidth c))
    (hdomI : I.domain = T.baseInterp.domain)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G) :
    ∃ h : I.card G.toECOrderedStruct = T.outSize G,
      ∀ i : Fin (I.card G.toECOrderedStruct),
        I.unrank G.toECOrderedStruct i =
          Fin.append (T.unrankNode G (Fin.cast h i)).1
            (colorTuple n G.size_pos c (T.unrankNode G (Fin.cast h i)).2) := by
  let _ := G.toECStructure
  let f : Fin (T.outSize G) → (Fin (m + bitWidth c) → Fin n) := fun i =>
    Fin.append (T.unrankNode G i).1 (colorTuple n G.size_pos c (T.unrankNode G i).2)
  have hdom : ∀ i : Fin (T.outSize G), T.baseInterp.domain.Realize (f i) := by
    intro i
    simp only [baseInterp, FOMFormula.realize_iOr, FOMFormula.realize_and,
      FOMFormula.realize_relabel]
    refine ⟨(T.unrankNode G i).2, ?_, ?_⟩
    · by_cases hn2 : 2 ≤ n
      · rw [realize_isColorTupleFOM_of_ge_two hn2]
        funext j; simp [f]
      · have hn1 : n = 1 := by have := G.size_pos; omega
        have hall0 := (T.color_encodable G hV).resolve_left hn2
        subst hn1
        rw [realize_isColorTupleFOM_of_eq_one]
        exact hall0 _ _ (T.realize_dom_unrankNode G i)
    · have hcomp : (f i ∘ Fin.castAdd (bitWidth c)) = (T.unrankNode G i).1 := by
        funext j; simp [f]
      rw [hcomp]
      exact T.realize_dom_unrankNode G i
  have hsurj : ∀ x : Fin (m + bitWidth c) → Fin n,
      T.baseInterp.domain.Realize x → ∃ i, f i = x := by
    intro x hx
    simp only [baseInterp, FOMFormula.realize_iOr, FOMFormula.realize_and,
      FOMFormula.realize_relabel] at hx
    obtain ⟨a, hcol, hda⟩ := hx
    let u : Fin m → Fin n := x ∘ Fin.castAdd (bitWidth c)
    obtain ⟨i, hi⟩ := T.exists_unrankNode_eq G (u := u) (a := a) hda
    refine ⟨i, ?_⟩
    funext idx
    refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
    · simp only [f, hi, Fin.append_left]; rfl
    · simp only [f, hi, Fin.append_right]
      by_cases hn2 : 2 ≤ n
      · have hcol' := (realize_isColorTupleFOM_of_ge_two hn2 c a _ x).mp hcol
        exact (congrFun hcol' j).symm
      · have hn1 : n = 1 := by have := G.size_pos; omega
        subst hn1
        exact Subsingleton.elim _ _
  have hmono : StrictMono fun i : Fin (T.outSize G) => lexRank (f i) := by
    intro i₁ i₂ hlt
    have hlt_emb : ((T.activeCodes G).orderEmbOfFin rfl i₁).val <
        ((T.activeCodes G).orderEmbOfFin rfl i₂).val :=
      Fin.lt_def.mp (((T.activeCodes G).orderEmbOfFin rfl).strictMono hlt)
    have hprod_val : ∀ p : Fin (n ^ m) × Fin c,
        (finProdFinEquiv p).val = p.1.val * c + p.2.val := fun p => by
      change p.2.val + c * p.1.val = p.1.val * c + p.2.val; ring
    have he1 : finProdFinEquiv
        (lexEquiv (T.unrankNode G i₁).1, (T.unrankNode G i₁).2) =
        (T.activeCodes G).orderEmbOfFin rfl i₁ := by
      unfold unrankNode; dsimp only
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    have he2 : finProdFinEquiv
        (lexEquiv (T.unrankNode G i₂).1, (T.unrankNode G i₂).2) =
        (T.activeCodes G).orderEmbOfFin rfl i₂ := by
      unfold unrankNode; dsimp only
      rw [Equiv.apply_symm_apply, Prod.mk.eta, Equiv.apply_symm_apply]
    rw [← he1, ← he2, hprod_val, hprod_val] at hlt_emb
    simp only [f, lexRank_finAppend]
    by_cases hn2 : 2 ≤ n
    · by_cases hu_eq : lexRank (T.unrankNode G i₁).1 = lexRank (T.unrankNode G i₂).1
      · change lexRank (T.unrankNode G i₁).1 * c + (T.unrankNode G i₁).2.val <
            lexRank (T.unrankNode G i₂).1 * c + (T.unrankNode G i₂).2.val at hlt_emb
        rw [hu_eq] at hlt_emb
        have ha_lt : (T.unrankNode G i₁).2 < (T.unrankNode G i₂).2 :=
          Fin.lt_def.mpr (by omega)
        rw [hu_eq]
        have hcol_lt : lexRank (colorTuple n G.size_pos c (T.unrankNode G i₁).2) <
            lexRank (colorTuple n G.size_pos c (T.unrankNode G i₂).2) :=
          strictMono_lexRank_colorTuple (c := c) hn2 ha_lt
        omega
      · change lexRank (T.unrankNode G i₁).1 * c + (T.unrankNode G i₁).2.val <
            lexRank (T.unrankNode G i₂).1 * c + (T.unrankNode G i₂).2.val at hlt_emb
        have hu_lt : lexRank (T.unrankNode G i₁).1 < lexRank (T.unrankNode G i₂).1 := by
          have h1 := (T.unrankNode G i₁).2.isLt
          have h2 := (T.unrankNode G i₂).2.isLt
          by_contra hge
          have hgt : lexRank (T.unrankNode G i₂).1 + 1 ≤ lexRank (T.unrankNode G i₁).1 := by
            omega
          have hmul := Nat.mul_le_mul_right c hgt
          rw [Nat.add_mul, one_mul] at hmul; omega
        have htail := lexRank_lt (colorTuple n G.size_pos c (T.unrankNode G i₁).2)
        have hmul : (lexRank (T.unrankNode G i₁).1 + 1) * n ^ bitWidth c ≤
            lexRank (T.unrankNode G i₂).1 * n ^ bitWidth c :=
          Nat.mul_le_mul_right _ hu_lt
        rw [Nat.add_mul, one_mul] at hmul; omega
    · exfalso
      have hn1 : n = 1 := by have := G.size_pos; omega
      have hall0 := (T.color_encodable G hV).resolve_left hn2
      subst hn1
      have h1 := hall0 _ _ (T.realize_dom_unrankNode G i₁)
      have h2 := hall0 _ _ (T.realize_dom_unrankNode G i₂)
      have hl1 : lexRank (T.unrankNode G i₁).1 = 0 := by
        have := lexRank_lt (T.unrankNode G i₁).1
        simp only [one_pow, Nat.lt_one_iff] at this; exact this
      have hl2 : lexRank (T.unrankNode G i₂).1 = 0 := by
        have := lexRank_lt (T.unrankNode G i₂).1
        simp only [one_pow, Nat.lt_one_iff] at this; exact this
      change lexRank (T.unrankNode G i₁).1 * c + (T.unrankNode G i₁).2.val <
          lexRank (T.unrankNode G i₂).1 * c + (T.unrankNode G i₂).2.val at hlt_emb
      rw [hl1, hl2, h1, h2] at hlt_emb; simp at hlt_emb
  have hdom' : ∀ i, (let _ := G.toECOrderedStruct.input; I.domain.Realize (f i)) := fun i => by
    rw [hdomI]; exact hdom i
  have hsurj' : ∀ x, (let _ := G.toECOrderedStruct.input; I.domain.Realize x) → ∃ i, f i = x :=
    fun x hx => hsurj x (by rw [hdomI] at hx; exact hx)
  exact FOMInterp.unrank_eq_of_strictMono (I := I) (M := G.toECOrderedStruct) f hdom' hsurj' hmono

/-- Dimension constant for guarded EC path/connector/color tuple packing. -/
@[expose] def guardedDim (k k' m c : ℕ) : ℕ :=
  let dLen := m + Nat.log 2 c + 2
  max (m + bitWidth c)
    (max (addrTupleDim k' m dLen)
      (max (addrTupleDim c m dLen) (connTupleDim k m m dLen)))

theorem guardedDim_pos (k k' m c : ℕ) : 0 < guardedDim k k' m c :=
  lt_of_lt_of_le (addrTupleDim_pos k' m _) (le_trans (le_max_left _ _) (le_max_right _ _))

/-- FOM formula for the target EC relation `ec(x, z, y)` of `T.apply G hV` on `T.baseInterp`
domain tuples (Lemma 3.7, `lem:guarded`). -/
private noncomputable def guardedECFormula (T : GuardedGraphTransduction k A k' B m c) :
    FOMFormula (ecLanguage k A) (Fin 3 × Fin (m + bitWidth c)) :=
  let dB := m + bitWidth c
  let dLen := m + Nat.log 2 c + 2
  let D := guardedDim k k' m c
  let qC := Fintype.card (Connector k m)
  let hleB : dB ≤ D := le_max_left _ _
  let hDC : connTupleDim k m m dLen ≤ D :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  let xHead : Fin m → Fin 3 × Fin dB := fun j => (0, Fin.castAdd (bitWidth c) j)
  let xCol : Fin (bitWidth c) → Fin 3 × Fin dB := fun j => (0, Fin.natAdd m j)
  let yHead : Fin m → Fin 3 × Fin dB := fun j => (2, Fin.castAdd (bitWidth c) j)
  let yCol : Fin (bitWidth c) → Fin 3 × Fin dB := fun j => (2, Fin.natAdd m j)
  -- Convert `z` to its rank `rC : Fin dB` and zero-padded `rD : Fin D`
  FOMFormula.exs dB (FOMFormula.exs D (FOMFormula.and
    (T.baseInterp.rankFormula.relabel
      (Sum.elim (fun j => Sum.inl (Sum.inl (1, j))) (fun j => Sum.inl (Sum.inr j))))
    (FOMFormula.and
      (tuplePadEqL dB D hleB (fun j => Sum.inl (Sum.inr j)) Sum.inr)
      (FOMFormula.or
        -- Case `rD = 0` (`ρ' = []`): `x = y`
        (FOMFormula.and (tupleIsZeroL D Sum.inr)
          (FOMFormula.iAnd fun j : Fin dB =>
            FOMFormula.eq (Sum.inl (Sum.inl (0, j))) (Sum.inl (Sum.inl (2, j)))))
        -- Case `rD > 0` (`ρ' ≠ []` of length `s ≥ 1`):
        -- Guess `hρ, sLen, s1, gCode, hg, aCode, ha : Fin D`
        (FOMFormula.and (FOMFormula.not (tupleIsZeroL D Sum.inr))
          (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
            (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
              -- Bindings outside-in:
              -- `rD`(7), `hρ`(6), `sLen`(5), `s1`(4), `gCode`(3), `hg`(2), `aCode`(1), `ha`(0)
              (FOMFormula.and
                -- (1) `rD` is a valid `k'`-address with bit-length `hρ = bitWidth k' * sLen`
                (isValidTupleAddrWithHighL k' D
                  (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))
                  (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))
                (FOMFormula.and
                  (tupleMulConstL D (bitWidth k')
                    (fun i => .inl (.inl (.inl (.inl (.inl (.inr i))))))
                    (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))
                  (FOMFormula.and
                    -- (2) `2 ^ (hρ + 1) < N`, equivalently `s ≤ ecMaxLen k' N`
                    (FOMFormula.exs D (FOMFormula.exs dB (FOMFormula.exs dB (FOMFormula.exs D
                      -- `h1` (3), `zPow` (2), `rPow` (1), `rPowD` (0)
                      (FOMFormula.and
                        (tupleSuccL D
                          (fun i => .inl (.inl (.inl (.inl
                            (.inl (.inl (.inl (.inl (.inl (.inl (.inr i)))))))))))
                          (fun i => .inl (.inl (.inl (.inr i)))))
                        (FOMFormula.and
                          (T.baseInterp.domain.relabel fun j => .inl (.inl (.inr j)))
                          (FOMFormula.and
                            (T.baseInterp.rankFormula.relabel
                              (Sum.elim (fun j => .inl (.inl (.inr j))) (fun j => .inl (.inr j))))
                            (FOMFormula.and
                              (tuplePadEqL dB D hleB (fun j => .inl (.inr j)) Sum.inr)
                              (tupleIsPow2L D Sum.inr
                                (fun i => .inl (.inl (.inl (.inr i)))))))))))))
                    (FOMFormula.and
                      -- (3) `s1 = sLen + 1`, `gCode` has length `sLen`, `aCode` has length `s1`
                      (tupleSuccL D
                        (fun i => .inl (.inl (.inl (.inl (.inl (.inr i))))))
                        (fun i => .inl (.inl (.inl (.inl (.inr i))))))
                      (FOMFormula.and
                        (isValidTupleAddrWithHighL qC D
                          (fun i => .inl (.inl (.inl (.inr i))))
                          (fun i => .inl (.inl (.inr i))))
                        (FOMFormula.and
                          (tupleMulConstL D (bitWidth qC)
                            (fun i => .inl (.inl (.inl (.inl (.inl (.inr i))))))
                            (fun i => .inl (.inl (.inr i))))
                          (FOMFormula.and
                            (isValidTupleAddrWithHighL c D (fun i => .inl (.inr i)) Sum.inr)
                            (FOMFormula.and
                              (tupleMulConstL D (bitWidth c)
                                (fun i => .inl (.inl (.inl (.inl (.inr i))))) Sum.inr)
                              (FOMFormula.and
                                -- (4) Endpoint colors `aCode[0]` and `aCode[s]`
                                (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.and
                                  (tupleIsZeroL D (fun i => .inl (.inr i)))
                                  (FOMFormula.and
                                    (tupleMulConstL D (bitWidth c)
                                      (fun i => .inl (.inl (.inl (.inl
                                        (.inl (.inl (.inl (.inr i))))))))
                                      Sum.inr)
                                    (FOMFormula.and
                                      (FOMFormula.iOr fun a0 : Fin c =>
                                        FOMFormula.and
                                          (isColorTupleFOM c a0 fun j =>
                                            .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
                                              (.inl (.inl (.inl (xCol j))))))))))))
                                          (tupleHasDigitAtL c D a0
                                            (fun i => .inl (.inl (.inl (.inr i))))
                                            (fun i => .inl (.inr i))))
                                      (FOMFormula.iOr fun aS : Fin c =>
                                        FOMFormula.and
                                          (isColorTupleFOM c aS fun j =>
                                            .inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
                                              (.inl (.inl (.inl (yCol j))))))))))))
                                          (tupleHasDigitAtL c D aS
                                            (fun i => .inl (.inl (.inl (.inr i))))
                                            Sum.inr)))))))
                                (FOMFormula.and
                                  -- (5) Connector sequence connects `xHead` to `yHead` (Lemma 3.6)
                                  (FOMFormula.exs (connTupleDim k m m dLen)
                                    (FOMFormula.exs (connTupleDim k m m dLen)
                                      (FOMFormula.and
                                        (tuplePadEqL (connTupleDim k m m dLen) D hDC
                                          (fun i => .inl (.inr i))
                                          (fun i => .inl (.inl (.inl (.inl (.inl (.inr i)))))))
                                        (FOMFormula.and
                                          (tuplePadEqL (connTupleDim k m m dLen) D hDC
                                            Sum.inr
                                            (fun i => .inl (.inl (.inl (.inl
                                              (.inl (.inl (.inl (.inr i)))))))))
                                          (connectorsExistFOM k m m dLen
                                            (fun j => .inl (.inl (.inl (.inl (.inl (.inl (.inl
                                              (.inl (.inl (.inl (.inl (xHead j))))))))))))
                                            (fun j => .inl (.inl (.inl (.inl (.inl (.inl (.inl
                                              (.inl (.inl (.inl (.inl (yHead j))))))))))))
                                            (fun i => .inl (.inr i)) Sum.inr)))))
                                  -- (6) For every `t < sLen`, edge `E_{ρ'[t]}` holds at step `t`
                                  (FOMFormula.alls D (FOMFormula.imp
                                    (FOMFormula.tupleLt Sum.inr
                                      (fun i => .inl (.inl (.inl (.inl (.inl (.inl (.inr i))))))))
                                    (FOMFormula.exs D (FOMFormula.exs D (FOMFormula.exs D
                                      (FOMFormula.exs D (FOMFormula.exs (connTupleDim k m m dLen)
                                        (FOMFormula.exs (connTupleDim k m m dLen)
                                          (FOMFormula.exs (connTupleDim k m m dLen)
                                            (FOMFormula.exs m (FOMFormula.exs m
                                              -- Bindings inside `alls t`:
                                              -- `t`(9), `t1`(8), `tbK`(7), `tbC`(6), `t1bC`(5),
                                              -- `gDC`(4), `tDC`(3), `t1DC`(2), `vt`(1), `vt1`(0)
                                              (let vT := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inl (.inl (.inr i)))))))))
                                               let vT1 := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inl (.inr i))))))))
                                               let vTbK := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inr i)))))))
                                               let vTbC := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inr i))))))
                                               let vT1bC := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inr i)))))
                                               let vGDC := fun i => .inl (.inl (.inl (.inl
                                                 (.inr i))))
                                               let vTDC := fun i => .inl (.inl (.inl (.inr i)))
                                               let vT1DC := fun i => .inl (.inl (.inr i))
                                               let vGCode := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
                                                   (.inr i)))))))))))))
                                               let vRD := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
                                                   (.inl (.inl (.inl (.inl (.inr i)))))))))))))))))
                                               let vACode := fun i => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inl (.inl (.inl (.inl
                                                   (.inr i)))))))))))
                                               let vXHead := fun j => .inl (.inl (.inl (.inl (.inl
                                                 (.inl (.inl (.inl (.inl (.inl (.inl (.inl (.inl
                                                   (.inl (.inl (.inl (.inl (.inl (.inl
                                                     (xHead j)))))))))))))))))))
                                               let edgeCheck :=
                                                 FOMFormula.iOr fun d' : Fin k' =>
                                                   FOMFormula.iOr fun atC : Fin c =>
                                                     FOMFormula.iOr fun at1C : Fin c =>
                                                       FOMFormula.and
                                                         (tupleHasDigitAtL k' D d' vRD vTbK)
                                                         (FOMFormula.and
                                                           (tupleHasDigitAtL c D atC vACode vTbC)
                                                           (FOMFormula.and
                                                             (tupleHasDigitAtL c D at1C vACode
                                                               vT1bC)
                                                             ((T.edge d' atC at1C).relabel
                                                               (Sum.elim (fun j => .inl (.inr j))
                                                                 Sum.inr))))
                                               let stepTail :=
                                                 FOMFormula.and
                                                   (connectorsAtFOM k m m dLen vXHead
                                                     (fun j => .inl (.inr j)) vGDC vTDC)
                                                   (FOMFormula.and
                                                     (connectorsAtFOM k m m dLen vXHead
                                                       Sum.inr vGDC vT1DC)
                                                     edgeCheck)
                                               FOMFormula.and
                                                 (tupleSuccL D vT vT1)
                                                 (FOMFormula.and
                                                   (tupleMulConstL D (bitWidth k') vT vTbK)
                                                   (FOMFormula.and
                                                     (tupleMulConstL D (bitWidth c) vT vTbC)
                                                     (FOMFormula.and
                                                       (tupleMulConstL D (bitWidth c) vT1 vT1bC)
                                                       (FOMFormula.and
                                                         (tuplePadEqL (connTupleDim k m m dLen)
                                                           D hDC vGDC vGCode)
                                                         (FOMFormula.and
                                                           (tuplePadEqL (connTupleDim k m m dLen)
                                                             D hDC vTDC vT)
                                                           (FOMFormula.and
                                                             (tuplePadEqL (connTupleDim k m m dLen)
                                                               D hDC vT1DC vT1)
                                                             stepTail))))))))))))))))))))
                                               ))))))))))))))))))))

/-- FOM interpretation mapping `G.toECOrderedStruct` to `(T.apply G hV).toECOrderedStruct`
(Lemma 3.7, `lem:guarded`). -/
noncomputable def ecInterp (T : GuardedGraphTransduction k A k' B m c) :
    FOMInterp (ecLanguage k A) (ecLanguage k' B) (m + bitWidth c) where
  domain := T.baseInterp.domain
  rel {r} R := match r, R with
    | _, .edge d =>
        FOMFormula.iOr fun a : Fin c =>
          FOMFormula.iOr fun b : Fin c =>
            FOMFormula.and
              (isColorTupleFOM c a fun j => (0, Fin.natAdd m j))
              (FOMFormula.and
                (isColorTupleFOM c b fun j => (1, Fin.natAdd m j))
                ((T.edge d a b).relabel
                  (Sum.elim (fun j => (0, Fin.castAdd (bitWidth c) j))
                    (fun j => (1, Fin.castAdd (bitWidth c) j)))))
    | _, .label b =>
        FOMFormula.iOr fun a : Fin c =>
          FOMFormula.and
            (isColorTupleFOM c a fun j => (0, Fin.natAdd m j))
            ((T.label b a).relabel fun j => (0, Fin.castAdd (bitWidth c) j))
    | _, .ec => T.guardedECFormula

/-- Path characterization in `T.apply G hV` via connector sequences and color sequences. -/
private theorem apply_follow_iff_connectors (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G)
    (i j : Fin (T.outSize G)) (ρ' : List (Fin k')) :
    (T.apply G hV).follow i ρ' = some j ↔
      ∃ (γs : List (Connector k m)) (as : List (Fin c))
        (_hγ : γs.length = ρ'.length) (_ha : as.length = ρ'.length + 1),
        as[0]'(by omega) = (T.unrankNode G i).2 ∧
        as[ρ'.length]'(by omega) = (T.unrankNode G j).2 ∧
        Connector.followList G (T.unrankNode G i).1 γs = some (T.unrankNode G j).1 ∧
        ∀ t : Fin ρ'.length,
          ∃ (vt vt1 : Fin m → Fin n),
            Connector.followList G (T.unrankNode G i).1 (γs.take t.val) = some vt ∧
            Connector.followList G (T.unrankNode G i).1 (γs.take (t.val + 1)) = some vt1 ∧
            ((T.edge (ρ'[t.val]) (as[t.val]'(by omega)) (as[t.val + 1]'(by omega))).Realize
              (inst := G.toECStructure)
               (Sum.elim vt vt1)) := by
  let _ := G.toECStructure
  induction ρ' generalizing i with
  | nil =>
      simp only [KOrderedGraph.follow_nil, Option.some.injEq]
      constructor
      · rintro rfl
        refine ⟨[], [(T.unrankNode G i).2], rfl, rfl, rfl, rfl, rfl, fun t => t.elim0⟩
      · rintro ⟨γs, as, hγ, ha, ha0, haS, hfol, _⟩
        have hγ0 : γs = [] := List.eq_nil_of_length_eq_zero hγ
        subst hγ0
        simp only [Connector.followList_nil, Option.some.injEq] at hfol
        have hcol : (T.unrankNode G i).2 = (T.unrankNode G j).2 := ha0.symm.trans haS
        exact T.unrankNode_injective G (Prod.ext hfol hcol)
  | cons d rest ih =>
      simp only [KOrderedGraph.follow_cons]
      constructor
      · intro h
        cases hs : (T.apply G hV).succ i d with
        | none => simp [hs] at h
        | some mid =>
            simp only [hs] at h
            obtain ⟨γs', as', hγ', ha', ha0', haS', hfol', hstep'⟩ := (ih mid).mp h
            have hedge := (T.apply_succ_iff G hV i mid d).mp hs
            obtain ⟨γ₀, hγ₀⟩ := T.guarded G hV d _ _ _ _ hedge
            have hstep0 : γ₀.step G (T.unrankNode G i).1 = some (T.unrankNode G mid).1 :=
              (Connector.step_eq_some_iff G γ₀ _ _).mpr hγ₀
            refine ⟨γ₀ :: γs', (T.unrankNode G i).2 :: as', by simp [hγ'], by simp [ha'],
              rfl, by simpa using haS', ?_, ?_⟩
            · simp only [Connector.followList_cons, hstep0, Option.bind_some]; exact hfol'
            · rintro ⟨t_val, ht_lt⟩
              cases t_val with
              | zero =>
                  refine ⟨(T.unrankNode G i).1, (T.unrankNode G mid).1, rfl, ?_, ?_⟩
                  · simp only [List.take_succ_cons, List.take_zero, Connector.followList_cons,
                      Connector.followList_nil, hstep0, Option.bind_some]
                  · simpa [ha0'] using hedge
              | succ t' =>
                  obtain ⟨vt, vt1, hvt, hvt1, het⟩ :=
                    hstep' ⟨t', by simp only [List.length_cons] at ht_lt; omega⟩
                  refine ⟨vt, vt1, ?_, ?_, ?_⟩
                  · simp only [List.take_succ_cons, Connector.followList_cons, hstep0,
                      Option.bind_some]; exact hvt
                  · simp only [List.take_succ_cons, Connector.followList_cons, hstep0,
                      Option.bind_some]; exact hvt1
                  · simpa using het
      · rintro ⟨γs, as, hγ, ha, ha0, haS, hfol, hstep⟩
        cases γs with
        | nil => simp at hγ
        | cons γ₀ γs' =>
            cases as with
            | nil => simp at ha
            | cons a₀ as' =>
                cases as' with
                | nil => simp at ha
                | cons a₁ as'' =>
                    have h0 := hstep ⟨0, by simp⟩
                    obtain ⟨v0, v1, hv0, hv1, he0⟩ := h0
                    simp only [List.take_zero, Connector.followList_nil, Option.some.injEq] at hv0
                    subst hv0
                    simp only [List.take_succ_cons, List.take_zero, Connector.followList_cons,
                      Connector.followList_nil] at hv1
                    cases hst0 : γ₀.step G (T.unrankNode G i).1 with
                    | none => simp [hst0] at hv1
                    | some w1 =>
                        simp only [hst0, Option.bind_some, Option.some.injEq] at hv1
                        subst hv1
                        simp only [List.getElem_cons_zero] at ha0
                        simp only [List.getElem_cons_zero, List.getElem_cons_succ, ha0] at he0
                        have hdom1 := (T.edge_dom G hV d _ a₁ _ w1 he0).2
                        obtain ⟨mid, hmid⟩ := T.exists_unrankNode_eq G hdom1
                        have hsucc : (T.apply G hV).succ i d = some mid :=
                          (T.apply_succ_iff G hV i mid d).mpr (by rw [hmid]; exact he0)
                        rw [hsucc]
                        dsimp only
                        refine (ih mid).mpr ⟨γs', a₁ :: as'', by simp at hγ; omega,
                          by simp only [List.length_cons] at ha ⊢; omega, by simp [hmid],
                          by simpa [List.getElem_cons_succ] using haS, ?_, ?_⟩
                        · simp only [Connector.followList_cons, hst0, Option.bind_some] at hfol
                          rw [hmid]; exact hfol
                        · intro t'
                          obtain ⟨vt, vt1, hvt, hvt1, het⟩ := hstep ⟨t'.val + 1, by
                            simp only [List.length_cons]; exact Nat.succ_lt_succ t'.isLt⟩
                          simp only [List.take_succ_cons, Connector.followList_cons, hst0,
                            Option.bind_some] at hvt hvt1
                          refine ⟨vt, vt1, by rw [hmid]; exact hvt, by rw [hmid]; exact hvt1, ?_⟩
                          simpa only [List.getElem_cons_succ] using het

/-- **Lemma 3.7 (`lem:guarded`) — semantic soundness**: `T.ecInterp` maps `G.toECOrderedStruct`
to `(T.apply G hV).toECOrderedStruct` for every valid source graph `G`. -/
theorem ecInterp_map (T : GuardedGraphTransduction k A k' B m c)
    {n : ℕ} (G : KOrderedGraph k A n) (hV : T.Valid G) :
    ∃ hpos : 0 < T.ecInterp.card G.toECOrderedStruct,
      T.ecInterp.mapOfPos G.toECOrderedStruct hpos = (T.apply G hV).toECOrderedStruct := by
  classical
  let _ := G.toECStructure
  have hn := G.size_pos
  obtain ⟨hc, hu⟩ := T.interp_unrank T.baseInterp rfl G hV
  obtain ⟨hcE, huE⟩ := T.interp_unrank T.ecInterp rfl G hV
  have hbase_card_eq :
      T.ecInterp.card G.toECOrderedStruct = T.baseInterp.card G.toECOrderedStruct :=
    hcE.trans hc.symm
  have hbase_unrank_eq : ∀ i, T.ecInterp.unrank G.toECOrderedStruct i =
      T.baseInterp.unrank G.toECOrderedStruct (Fin.cast hbase_card_eq i) := fun i => by
    rw [huE i, hu (Fin.cast hbase_card_eq i)]; rfl
  have hpos : 0 < T.ecInterp.card G.toECOrderedStruct := by
    rw [hcE]; exact T.outSize_pos G hV
  refine ⟨hpos, OrderedStruct.ext hcE fun {r} R x => ?_⟩
  let x' : Fin r → Fin (T.outSize G) := fun p => Fin.cast hcE (x p)
  let env : Fin r × Fin (m + bitWidth c) → Fin n :=
    fun q => T.ecInterp.unrank G.toECOrderedStruct (x q.1) q.2
  have hunr : ∀ p : Fin r,
      (fun j => env (p, j)) =
        Fin.append (T.unrankNode G (x' p)).1
          (colorTuple n hn c (T.unrankNode G (x' p)).2) := fun p => huE (x p)
  have hcol_iff : ∀ (p : Fin r) (a : Fin c),
      (isColorTupleFOM (L := ecLanguage k A) c a (fun j => (p, Fin.natAdd m j))).Realize env ↔
      a = (T.unrankNode G (x' p)).2 := by
    intro p a
    by_cases hn2 : 2 ≤ n
    · rw [realize_isColorTupleFOM_of_ge_two hn2]
      have hfun : (fun j => env (p, Fin.natAdd m j)) =
          colorTuple n hn c (T.unrankNode G (x' p)).2 := by
        funext j; rw [congrFun (hunr p) (Fin.natAdd m j), Fin.append_right]
      rw [hfun]
      constructor
      · intro heq
        have hrk : lexRank (colorTuple n hn c (T.unrankNode G (x' p)).2) =
            lexRank (colorTuple n hn c a) := congrArg lexRank heq
        exact ((strictMono_lexRank_colorTuple (c := c) hn2).injective hrk).symm
      · rintro rfl; rfl
    · have hn1 : n = 1 := by omega
      have hall0 := (T.color_encodable G hV).resolve_left hn2
      subst hn1
      rw [realize_isColorTupleFOM_of_eq_one]
      have h0 := hall0 _ _ (T.realize_dom_unrankNode G (x' p))
      exact ⟨fun ha => Fin.ext (ha.trans h0.symm), fun heq => heq ▸ h0⟩
  cases R with
  | edge d =>
      have hrel_eq : T.ecInterp.rel (ECRel.edge d) =
          FOMFormula.iOr fun a : Fin c =>
            FOMFormula.iOr fun b : Fin c =>
              FOMFormula.and
                (isColorTupleFOM c a fun j => (0, Fin.natAdd m j))
                (FOMFormula.and
                  (isColorTupleFOM c b fun j => (1, Fin.natAdd m j))
                  ((T.edge d a b).relabel
                    (Sum.elim (fun j => (0, Fin.castAdd (bitWidth c) j))
                      (fun j => (1, Fin.castAdd (bitWidth c) j))))) := rfl
      change (T.ecInterp.rel (ECRel.edge d)).Realize env ↔
        (T.apply G hV).succ (x' 0) d = some (x' 1)
      rw [hrel_eq, T.apply_succ_iff G hV (x' 0) (x' 1) d]
      simp only [FOMFormula.realize_iOr, FOMFormula.realize_and, FOMFormula.realize_relabel]
      have hcomp : (env ∘ Sum.elim (fun j => (0, Fin.castAdd (bitWidth c) j))
            (fun j => (1, Fin.castAdd (bitWidth c) j))) =
          Sum.elim (T.unrankNode G (x' 0)).1 (T.unrankNode G (x' 1)).1 := by
        funext s; cases s with
        | inl j =>
            change env (0, Fin.castAdd (bitWidth c) j) = (T.unrankNode G (x' 0)).1 j
            rw [congrFun (hunr 0) (Fin.castAdd (bitWidth c) j), Fin.append_left]
        | inr j =>
            change env (1, Fin.castAdd (bitWidth c) j) = (T.unrankNode G (x' 1)).1 j
            rw [congrFun (hunr 1) (Fin.castAdd (bitWidth c) j), Fin.append_left]
      constructor
      · rintro ⟨a, b, ha, hb, hedge⟩
        have ha' : a = (T.unrankNode G (x' 0)).2 := (hcol_iff 0 a).mp ha
        have hb' : b = (T.unrankNode G (x' 1)).2 := (hcol_iff 1 b).mp hb
        subst ha'; subst hb'
        rwa [hcomp] at hedge
      · intro hedge
        refine ⟨(T.unrankNode G (x' 0)).2, (T.unrankNode G (x' 1)).2,
          (hcol_iff 0 _).mpr rfl, (hcol_iff 1 _).mpr rfl, ?_⟩
        rwa [hcomp]
  | label b =>
      have hrel_eq : T.ecInterp.rel (ECRel.label b) =
          FOMFormula.iOr fun a : Fin c =>
            FOMFormula.and
              (isColorTupleFOM c a fun j => (0, Fin.natAdd m j))
              ((T.label b a).relabel fun j => (0, Fin.castAdd (bitWidth c) j)) := rfl
      change (T.ecInterp.rel (ECRel.label b)).Realize env ↔ (T.apply G hV).label (x' 0) b
      rw [hrel_eq, T.apply_label_iff G hV (x' 0) b]
      simp only [FOMFormula.realize_iOr, FOMFormula.realize_and, FOMFormula.realize_relabel]
      have hcomp : (env ∘ fun j => (0, Fin.castAdd (bitWidth c) j)) =
          (T.unrankNode G (x' 0)).1 := by
        funext j
        change env (0, Fin.castAdd (bitWidth c) j) = (T.unrankNode G (x' 0)).1 j
        rw [congrFun (hunr 0) (Fin.castAdd (bitWidth c) j), Fin.append_left]
      constructor
      · rintro ⟨a, ha, hlab⟩
        have ha' : a = (T.unrankNode G (x' 0)).2 := (hcol_iff 0 a).mp ha
        subst ha'
        rwa [hcomp] at hlab
      · intro hlab
        refine ⟨(T.unrankNode G (x' 0)).2, (hcol_iff 0 _).mpr rfl, ?_⟩
        rwa [hcomp]
  | ec =>
      change T.guardedECFormula.Realize env ↔
        ∃ ρ' : List (Fin k'), ρ'.length ≤ ecMaxLen k' (T.outSize G) ∧
          addrCode k' ρ' = (x' 1).val ∧ (T.apply G hV).follow (x' 0) ρ' = some (x' 2)
      let env0 : Fin 3 × Fin (m + bitWidth c) → Fin n := env
      let dB := m + bitWidth c
      let dLen := m + Nat.log 2 c + 2
      let D := guardedDim k k' m c
      let DC := connTupleDim k m m dLen
      let qC := Fintype.card (Connector k m)
      have hD : 0 < D := guardedDim_pos k k' m c
      have hleB : dB ≤ D := le_max_left _ _
      have hDC : DC ≤ D :=
        le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hDk' : addrTupleDim k' m dLen ≤ D :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hDc : addrTupleDim c m dLen ≤ D :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hDqC : addrTupleDim qC m dLen ≤ D :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hDC
      have hN_le : T.outSize G ≤ n ^ dB := by
        rw [← hc]
        exact (Finset.card_le_univ _).trans (by simp only [Fintype.card_fin]; exact le_rfl)
      have hc_pos : 0 < c := by
        obtain ⟨_, a, _⟩ := T.nonempty G hV; exact Nat.pos_of_ne_zero (by have := a.isLt; omega)
      have hbk' := bitWidth_pos k'
      have hbc := bitWidth_pos c
      have hbqC := bitWidth_pos qC
      have hcol_lift : ∀ {β : Type} (f : β → Fin n) (p : Fin 3) (a : Fin c)
          (g : Fin (bitWidth c) → β), (∀ j, f (g j) = env (p, Fin.natAdd m j)) →
          ((isColorTupleFOM (L := ecLanguage k A) c a g).Realize f ↔
            a = (T.unrankNode G (x' p)).2) := fun f p a g hfg => by
        rw [← hcol_iff p a]
        by_cases hn2 : 2 ≤ n
        · rw [realize_isColorTupleFOM_of_ge_two hn2, realize_isColorTupleFOM_of_ge_two hn2]
          simp only [hfg]
        · have hn1 : n = 1 := by omega
          subst hn1
          rw [realize_isColorTupleFOM_of_eq_one, realize_isColorTupleFOM_of_eq_one]
      let xC : Fin 3 → Fin (T.ecInterp.card G.toECOrderedStruct) := x
      have hrank_iff : ∀ rC : Fin dB → Fin n,
          T.baseInterp.rankFormula.Realize
            (Sum.elim (fun j => env0 (1, j)) rC) ↔ (x' 1).val = lexRank rC := fun rC => by
        have h1 : (fun j => env0 (1, j)) =
            T.baseInterp.unrank G.toECOrderedStruct (Fin.cast hbase_card_eq (xC 1)) :=
          funext fun j => congrFun (hbase_unrank_eq (xC 1)) j
        rw [h1]
        exact T.baseInterp.realize_rankFormula G.toECOrderedStruct (Fin.cast hbase_card_eq (xC 1))
          rC
      have h0_eq : ∀ j : Fin m, env0 (0, Fin.castAdd (bitWidth c) j) =
          (T.unrankNode G (x' 0)).1 j := fun j => by
        change env (0, _) = _; rw [congrFun (hunr 0) _, Fin.append_left]
      have h2_eq : ∀ j : Fin m, env0 (2, Fin.castAdd (bitWidth c) j) =
          (T.unrankNode G (x' 2)).1 j := fun j => by
        change env (2, _) = _; rw [congrFun (hunr 2) _, Fin.append_left]
      unfold guardedECFormula
      simp only [FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
        realize_tuplePadEqL (L := ecLanguage k A) hn, FOMFormula.realize_or,
        realize_tupleIsZeroL hn, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
        FOMFormula.realize_not, Sum.elim_inl, Sum.elim_inr]
      constructor
      · rintro ⟨rC, rD, hrC, hrD, hcases⟩
        have hcomp_rk : (Sum.elim (Sum.elim env0 rC) rD ∘
            Sum.elim (fun j => Sum.inl (Sum.inl (1, j))) (fun j => Sum.inl (Sum.inr j))) =
            Sum.elim (fun j => env0 (1, j)) rC := by
          funext s; cases s <;> rfl
        rw [hcomp_rk] at hrC
        have hx1_eq : (x' 1).val = lexRank rC := (hrank_iff rC).mp hrC
        have hrD_eq : rD = padTupleLeft hn dB D hleB rC :=
          (realize_tuplePadEqL (L := ecLanguage k A) hn dB D hleB _ _ _).mp hrD
        have hrD_rk : lexRank rD = (x' 1).val := by
          rw [hrD_eq, lexRank_padTupleLeft, hx1_eq]
        rcases hcases with ⟨hrD0, heqxy⟩ | ⟨hrDne, hρ, sLen, s1, gCode, hg, aCode, ha,
            hvalρ, hmulρ, hbdN, hs1, hvalG, hmulG, hvalA, hmulA, hendCol, hconnEx, hsteps⟩
        · have hx1_0 : (x' 1).val = 0 := hrD_rk.symm.trans hrD0
          have hxy : x' 0 = x' 2 := by
            have hunr_eq : T.ecInterp.unrank G.toECOrderedStruct (xC 0) =
                T.ecInterp.unrank G.toECOrderedStruct (xC 2) := funext fun j => heqxy j
            have hx02 : xC 0 = xC 2 := T.ecInterp.unrank_injective hunr_eq
            exact congrArg (Fin.cast hcE) hx02
          exact ⟨[], Nat.zero_le _, hx1_0.symm, by rw [hxy]; rfl⟩
        · have hrD_pos : 0 < lexRank rD := Nat.pos_of_ne_zero hrDne
          have hρ_spec := (realize_isValidTupleAddrWithHighL hn k' D _ _ _).mp hvalρ
          obtain ⟨ρ', hρ'_code, hρ'_high⟩ := hρ_spec
          simp only [Sum.elim_inl, Sum.elim_inr] at hρ'_code hρ'_high
          change addrCode k' ρ' = lexRank rD at hρ'_code
          change lexRank hρ = ρ'.length * bitWidth k' at hρ'_high
          have hρ'_ne : ρ' ≠ [] := by
            intro h0; rw [h0, addrCode_nil] at hρ'_code; omega
          have hρ'_pos : 1 ≤ ρ'.length := List.length_pos_iff.mpr hρ'_ne
          rw [realize_tupleMulConstL hn] at hmulρ
          simp only [Sum.elim_inl, Sum.elim_inr] at hmulρ
          change lexRank hρ = bitWidth k' * lexRank sLen at hmulρ
          have hs_eq : lexRank sLen = ρ'.length :=
            Nat.eq_of_mul_eq_mul_right hbk' (by rw [← hρ'_high, hmulρ, mul_comm])
          have hρ'_le_ec : ρ'.length ≤ ecMaxLen k' (T.outSize G) := by
            simp only [realize_tupleSuccL, realize_tupleIsPow2L hn,
              Sum.elim_inl, Sum.elim_inr] at hbdN
            obtain ⟨h1, zPow, rPow, rPowD, hh1, hzDom, hzRk, hrPowD, hpow2⟩ := hbdN
            change lexRank h1 = lexRank hρ + 1 at hh1
            have hzDom' : (let _ := G.toECOrderedStruct.input;
                T.baseInterp.domain.Realize zPow) := hzDom
            obtain ⟨iPow, hiPow⟩ := FOMInterp.exists_unrank_eq (I := T.baseInterp)
              (M := G.toECOrderedStruct) hzDom'
            have hzRk' : iPow.val = lexRank rPow := by
              have hzRk0 : (let _ := G.toECOrderedStruct.input;
                  T.baseInterp.rankFormula.Realize
                    (Sum.elim (T.baseInterp.unrank G.toECOrderedStruct iPow) rPow)) := by
                rw [hiPow]
                have hcomp : (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                    (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ)
                      sLen) s1) gCode) hg) aCode) ha) h1) zPow) rPow) rPowD ∘
                    Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j)))
                      (fun j => Sum.inl (Sum.inr j))) = Sum.elim zPow rPow := by
                  funext s; cases s <;> rfl
                rwa [hcomp] at hzRk
              exact (T.baseInterp.realize_rankFormula G.toECOrderedStruct iPow rPow).mp hzRk0
            have hrPowD_rk : lexRank rPowD = lexRank rPow := by
              have h := (realize_tuplePadEqL (L := ecLanguage k A) hn dB D hleB _ _ _).mp hrPowD
              simp only [Sum.elim_inl, Sum.elim_inr] at h
              change rPowD = padTupleLeft hn dB D hleB rPow at h; rw [h, lexRank_padTupleLeft]
            change lexRank rPowD = 2 ^ lexRank h1 at hpow2
            rw [hh1, hρ'_high] at hpow2
            have hi_lt : iPow.val < T.outSize G := hc ▸ iPow.isLt
            exact (le_ecMaxLen_iff_two_pow_lt hρ'_pos).mpr (by omega)
          have hρ'_le_log : ρ'.length ≤ m * Nat.log 2 n + (m + Nat.log 2 c + 1) :=
            hρ'_le_ec.trans (ecMaxLen_le_of_le_mul_pow hn hc_pos (T.outSize_le G))
          rw [realize_tupleSuccL] at hs1
          simp only [Sum.elim_inl, Sum.elim_inr] at hs1
          change lexRank s1 = lexRank sLen + 1 at hs1
          obtain ⟨gRaw, hgRaw_code, hgRaw_high⟩ :=
            (realize_isValidTupleAddrWithHighL hn qC D _ _ _).mp hvalG
          simp only [Sum.elim_inl, Sum.elim_inr] at hgRaw_code hgRaw_high
          change addrCode qC gRaw = lexRank gCode at hgRaw_code
          change lexRank hg = gRaw.length * bitWidth qC at hgRaw_high
          rw [realize_tupleMulConstL hn] at hmulG
          simp only [Sum.elim_inl, Sum.elim_inr] at hmulG
          change lexRank hg = bitWidth qC * lexRank sLen at hmulG
          have hgRaw_len : gRaw.length = ρ'.length :=
            Nat.eq_of_mul_eq_mul_right hbqC (by rw [← hgRaw_high, hmulG, hs_eq, mul_comm])
          let γs : List (Connector k m) := gRaw.map (connectorEquiv k m).symm
          have hγs_len : γs.length = ρ'.length := by simp [γs, hgRaw_len]
          have hγs_code : addrCode qC (γs.map (connectorEquiv k m)) = lexRank gCode := by
            have : γs.map (connectorEquiv k m) = gRaw := by simp [γs]
            rw [this, hgRaw_code]
          obtain ⟨as, has_code, has_high⟩ :=
            (realize_isValidTupleAddrWithHighL hn c D _ _ _).mp hvalA
          simp only [Sum.elim_inl, Sum.elim_inr] at has_code has_high
          change addrCode c as = lexRank aCode at has_code
          change lexRank ha = as.length * bitWidth c at has_high
          rw [realize_tupleMulConstL hn] at hmulA
          simp only [Sum.elim_inl, Sum.elim_inr] at hmulA
          change lexRank ha = bitWidth c * lexRank s1 at hmulA
          have has_len : as.length = ρ'.length + 1 :=
            Nat.eq_of_mul_eq_mul_right hbc (by rw [← has_high, hmulA, hs1, hs_eq, mul_comm])
          simp only [FOMFormula.realize_and, realize_tupleMulConstL hn, FOMFormula.realize_iOr,
            Sum.elim_inl, Sum.elim_inr] at hendCol
          obtain ⟨z0, sbC, hz0, hsbC, ⟨a0, ha0_col, ha0_dig⟩, ⟨aS, haS_col, haS_dig⟩⟩ := hendCol
          change lexRank z0 = 0 at hz0
          change lexRank sbC = bitWidth c * lexRank sLen at hsbC
          have ha0_eq_x : a0 = (T.unrankNode G (x' 0)).2 := by
            refine (hcol_lift _ 0 a0 _ ?_).mp ha0_col; intro _; rfl
          have haS_eq_y : aS = (T.unrankNode G (x' 2)).2 := by
            refine (hcol_lift _ 2 aS _ ?_).mp haS_col; intro _; rfl
          have ha_bd : ∀ r < as.length, r * bitWidth c + bitWidth c ≤ n ^ D := fun r hr => by
            have h1 : (r + 1) * bitWidth c ≤ as.length * bitWidth c := Nat.mul_le_mul_right _ hr
            have h2 : lexRank ha < n ^ D := lexRank_lt ha
            rw [Nat.add_mul, one_mul] at h1; omega
          have hget_a : ∀ (pos : Fin D → Fin n) (r : ℕ) (hr : r < as.length) (a' : Fin c),
              lexRank pos = r * bitWidth c →
              (∀ b < bitWidth c, (lexRank aCode).testBit (lexRank pos + b) = a'.val.testBit b) →
              as[r]'hr = a' := by
            intro pos r hr a' hpos hbits
            apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
            by_cases hb : b < bitWidth c
            · have h1 := hbits b hb
              rw [hpos, ← has_code, addrCode_testBit_lt (k := c) (ρ := as) ⟨r, hr⟩ hb] at h1
              exact h1
            · have h1 : (as[r]'hr).val < 2 ^ b :=
                lt_of_lt_of_le (fin_lt_two_pow_bitWidth _)
                  (Nat.pow_le_pow_right (by decide) (by omega))
              have h2 : a'.val < 2 ^ b :=
                lt_of_lt_of_le (fin_lt_two_pow_bitWidth _)
                  (Nat.pow_le_pow_right (by decide) (by omega))
              rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
          have ha0_get : as[0]'(by omega) = (T.unrankNode G (x' 0)).2 := by
            have hbits := (realize_tupleHasDigitAtL hn c D a0 _ _ _
              (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank z0 + _ ≤ _;
                  have := ha_bd 0 (by omega); omega)).mp ha0_dig
            rw [← ha0_eq_x]
            exact hget_a z0 0 (by omega) a0 (by omega) fun b hb => by
              simpa only [Sum.elim_inl, Sum.elim_inr] using hbits b hb
          have haS_get : as[ρ'.length]'(by omega) = (T.unrankNode G (x' 2)).2 := by
            have hbits := (realize_tupleHasDigitAtL hn c D aS _ _ _
              (by simp only [Sum.elim_inr]; change lexRank sbC + _ ≤ _;
                  have := ha_bd ρ'.length (by omega); rw [hsbC, hs_eq, mul_comm]; exact this)).mp
              haS_dig
            rw [← haS_eq_y]
            exact hget_a sbC ρ'.length (by omega) aS (by rw [hsbC, hs_eq, mul_comm]) fun b hb => by
              simpa only [Sum.elim_inl, Sum.elim_inr] using hbits b hb
          obtain ⟨gDC, sDC, hgDC, hsDC, hconn⟩ := hconnEx
          have hgDC_rk : lexRank gDC = lexRank gCode := by
            have : gCode = padTupleLeft hn DC D hDC gDC := hgDC
            rw [this, lexRank_padTupleLeft]
          have hsDC_rk : lexRank sDC = γs.length := by
            have : sLen = padTupleLeft hn DC D hDC sDC := hsDC
            rw [hγs_len, ← hs_eq, this, lexRank_padTupleLeft]
          have hfol_all : Connector.followList G (T.unrankNode G (x' 0)).1 γs =
              some (T.unrankNode G (x' 2)).1 := by
            have h1 := (realize_connectorsExistFOM G
              (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0, Fin.castAdd (bitWidth c) j))))))))))))
              (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inl (Sum.inl (Sum.inl (Sum.inl (2, Fin.castAdd (bitWidth c) j))))))))))))
              (fun i => Sum.inl (Sum.inr i)) Sum.inr
              (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ) sLen) s1) gCode) hg) aCode) ha)
                gDC) sDC)
              (by omega : γs.length ≤ m * Nat.log 2 n + dLen)
              (by simpa only [Sum.elim_inl, Sum.elim_inr, hgDC_rk] using hγs_code)
              (by simpa only [Sum.elim_inl, Sum.elim_inr] using hsDC_rk)).mp hconn
            simpa only [Sum.elim_inl, Sum.elim_inr, h0_eq, h2_eq] using h1
          refine ⟨ρ', hρ'_le_ec, hρ'_code.trans hrD_rk,
            (T.apply_follow_iff_connectors G hV (x' 0) (x' 2) ρ').mpr
              ⟨γs, as, hγs_len, has_len, ha0_get, haS_get, hfol_all, fun t => ?_⟩⟩
          have ht_lt_nD : t.val < n ^ D := lt_of_lt_of_le (by omega : t.val < lexRank sLen)
            (le_of_lt (lexRank_lt sLen))
          obtain ⟨tt, htt⟩ := exists_lexRank_eq (D := D) (n := n) t.val ht_lt_nD
          simp only [FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_tupleLt,
            Sum.elim_inl, Sum.elim_inr] at hsteps
          have hst := hsteps tt (by change lexRank tt < lexRank sLen; omega)
          simp only [FOMFormula.realize_exs, FOMFormula.realize_and, realize_tupleSuccL,
            realize_tupleMulConstL hn, realize_tuplePadEqL (L := ecLanguage k A) hn,
            FOMFormula.realize_iOr, FOMFormula.realize_relabel, Sum.elim_inl, Sum.elim_inr] at hst
          obtain ⟨t1, tbK, tbC, t1bC, gDC', tDC, t1DC, vt, vt1, ht1, htbK, htbC, ht1bC,
            hgDC', htDC, ht1DC, hat0, hat1, d', atC, at1C, hdDig, haDig, ha1Dig, hedge⟩ := hst
          change lexRank t1 = lexRank tt + 1 at ht1
          change lexRank tbK = bitWidth k' * lexRank tt at htbK
          change lexRank tbC = bitWidth c * lexRank tt at htbC
          change lexRank t1bC = bitWidth c * lexRank t1 at ht1bC
          have hgDC'_rk : lexRank gDC' = lexRank gCode := by
            have : gCode = padTupleLeft hn DC D hDC gDC' := hgDC'
            rw [this, lexRank_padTupleLeft]
          have htDC_rk : lexRank tDC = t.val := by
            have : tt = padTupleLeft hn DC D hDC tDC := htDC
            rw [← htt, this, lexRank_padTupleLeft]
          have ht1DC_rk : lexRank t1DC = t.val + 1 := by
            have : t1 = padTupleLeft hn DC D hDC t1DC := ht1DC
            rw [← htt, ← ht1, this, lexRank_padTupleLeft]
          -- Recover `vt = followList (γs.take t)` and `vt1 = followList (γs.take (t + 1))`
          have htr0 := (realize_connectorsAtFOM G
            (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inl (Sum.inl (0, Fin.castAdd (bitWidth c) j))))))))))))))))))))
            (fun j => Sum.inl (Sum.inr j))
            (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
            (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
            (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
              (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ) sLen) s1) gCode) hg) aCode) ha)
                tt) t1) tbK) tbC) t1bC) gDC') tDC) t1DC) vt) vt1)
            (by omega : γs.length ≤ m * Nat.log 2 n + dLen)
            (by simpa only [Sum.elim_inl, Sum.elim_inr, hgDC'_rk] using hγs_code)
            (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank tDC ≤ _; omega)).mp hat0
          have htr1 := (realize_connectorsAtFOM G
            (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
              (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                (Sum.inl (Sum.inl (0, Fin.castAdd (bitWidth c) j))))))))))))))))))))
            Sum.inr
            (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
            (fun i => Sum.inl (Sum.inl (Sum.inr i)))
            (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
              (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ) sLen) s1) gCode) hg) aCode) ha)
                tt) t1) tbK) tbC) t1bC) gDC') tDC) t1DC) vt) vt1)
            (by omega : γs.length ≤ m * Nat.log 2 n + dLen)
            (by simpa only [Sum.elim_inl, Sum.elim_inr, hgDC'_rk] using hγs_code)
            (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank t1DC ≤ _; omega)).mp hat1
          simp only [Sum.elim_inl, Sum.elim_inr, h0_eq] at htr0 htr1
          have hfl_pre : ∀ (r : ℕ) (hr : r ≤ γs.length) (w : Fin m → Fin n),
              (∀ j : Fin m, G.follow ((T.unrankNode G (x' 0)).1
                  (Connector.traceBack (γs.take r) j).1)
                  (Connector.traceBack (γs.take r) j).2 = some (w j)) →
              Connector.followList G (T.unrankNode G (x' 0)).1 (γs.take r) = some w := by
            intro r _ w hw
            have hfl_w' : ∃ w₀, Connector.followList G (T.unrankNode G (x' 0)).1 (γs.take r) =
                some w₀ := by
              have hsp : γs = γs.take r ++ γs.drop r := (List.take_append_drop r γs).symm
              rw [hsp, Connector.followList_append] at hfol_all
              cases hf : Connector.followList G (T.unrankNode G (x' 0)).1 (γs.take r) with
              | none => simp [hf] at hfol_all
              | some w₀ => exact ⟨w₀, rfl⟩
            obtain ⟨w₀, hw₀⟩ := hfl_w'
            have hweq : w₀ = w := by
              funext j
              have h1 := ((Connector.followList_eq_some_iff_traces G (γs.take r) _ w₀).mp hw₀).2 j
              exact Option.some.inj (h1.symm.trans (hw j))
            rwa [← hweq]
          have hvt_fl : Connector.followList G (T.unrankNode G (x' 0)).1 (γs.take t.val) =
              some vt := hfl_pre t.val (by omega) vt (by
                simpa only [show lexRank (fun i => tDC i) = t.val from htDC_rk] using htr0)
          have hvt1_fl : Connector.followList G (T.unrankNode G (x' 0)).1 (γs.take (t.val + 1)) =
              some vt1 := hfl_pre (t.val + 1) (by omega) vt1 (by
                simpa only [show lexRank (fun i => t1DC i) = t.val + 1 from ht1DC_rk] using htr1)
          -- Match digits `d' = ρ'[t]`, `atC = as[t]`, `at1C = as[t + 1]`
          have hd_eq : ρ'[t.val] = d' := by
            have hbd : lexRank tbK + bitWidth k' ≤ n ^ D := by
              have h1 : (t.val + 1) * bitWidth k' ≤ ρ'.length * bitWidth k' :=
                Nat.mul_le_mul_right _ t.isLt
              have h2 : lexRank hρ < n ^ D := lexRank_lt hρ
              rw [Nat.add_mul, one_mul] at h1; rw [htbK, htt, mul_comm]; omega
            have hbits := (realize_tupleHasDigitAtL hn k' D d' _ _ _
              (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd)).mp hdDig
            apply Fin.ext; refine Nat.eq_of_testBit_eq fun b => ?_
            by_cases hb : b < bitWidth k'
            · have h1 := hbits b hb
              simp only [Sum.elim_inl, Sum.elim_inr] at h1
              change (lexRank rD).testBit (lexRank tbK + b) = d'.val.testBit b at h1
              rw [← hρ'_code, show lexRank tbK = t.val * bitWidth k' by rw [htbK, htt, mul_comm],
                addrCode_testBit_lt (k := k') (ρ := ρ') t hb] at h1
              exact h1
            · have h1 : (ρ'[t.val]).val < 2 ^ b :=
                lt_of_lt_of_le (fin_lt_two_pow_bitWidth _)
                  (Nat.pow_le_pow_right (by decide) (by omega))
              have h2 : d'.val < 2 ^ b :=
                lt_of_lt_of_le (fin_lt_two_pow_bitWidth _)
                  (Nat.pow_le_pow_right (by decide) (by omega))
              rw [testBit_eq_false_of_lt h1, testBit_eq_false_of_lt h2]
          have hat_eq : as[t.val]'(by omega) = atC := by
            have hbd : lexRank tbC + bitWidth c ≤ n ^ D := by
              have := ha_bd t.val (by omega); rw [htbC, htt, mul_comm]; exact this
            have hbits := (realize_tupleHasDigitAtL hn c D atC _ _ _
              (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd)).mp haDig
            exact hget_a tbC t.val (by omega) atC (by rw [htbC, htt, mul_comm]) fun b hb => by
              simpa only [Sum.elim_inl, Sum.elim_inr] using hbits b hb
          have hat1_eq : as[t.val + 1]'(by omega) = at1C := by
            have hbd : lexRank t1bC + bitWidth c ≤ n ^ D := by
              have := ha_bd (t.val + 1) (by omega); rw [ht1bC, ht1, htt, mul_comm]; exact this
            have hbits := (realize_tupleHasDigitAtL hn c D at1C _ _ _
              (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd)).mp ha1Dig
            exact hget_a t1bC (t.val + 1) (by omega) at1C (by rw [ht1bC, ht1, htt, mul_comm])
              fun b hb => by simpa only [Sum.elim_inl, Sum.elim_inr] using hbits b hb
          refine ⟨vt, vt1, hvt_fl, hvt1_fl, ?_⟩
          rw [hd_eq, hat_eq, hat1_eq]
          convert hedge using 1
          funext s; cases s <;> rfl
      · rintro ⟨ρ', hρ'_le_ec, hρ'_code, hfol⟩
        have hx1_lt : (x' 1).val < n ^ dB := lt_of_lt_of_le (x' 1).isLt hN_le
        obtain ⟨rC, hrC_rk⟩ := exists_lexRank_eq (D := dB) (n := n) (x' 1).val hx1_lt
        let rD : Fin D → Fin n := padTupleLeft hn dB D hleB rC
        have hrD_rk : lexRank rD = (x' 1).val := by rw [lexRank_padTupleLeft, hrC_rk]
        refine ⟨rC, rD, ?_, (realize_tuplePadEqL (L := ecLanguage k A) hn dB D hleB _ _ _).mpr rfl,
          ?_⟩
        · have hcomp_rk : (Sum.elim (Sum.elim env0 rC) rD ∘
              Sum.elim (fun j => Sum.inl (Sum.inl (1, j))) (fun j => Sum.inl (Sum.inr j))) =
              Sum.elim (fun j => env0 (1, j)) rC := by funext s; cases s <;> rfl
          rw [hcomp_rk]; exact (hrank_iff rC).mpr hrC_rk.symm
        · by_cases hρ0 : ρ' = []
          · left
            subst hρ0
            simp only [KOrderedGraph.follow_nil, Option.some.injEq] at hfol
            refine ⟨by rw [hrD_rk, ← hρ'_code, addrCode_nil], fun j => ?_⟩
            change env (0, j) = env (2, j)
            rw [congrFun (hunr 0) j, congrFun (hunr 2) j, hfol]
          · right
            have hρ'_pos : 1 ≤ ρ'.length := List.length_pos_iff.mpr hρ0
            have hrD_pos : 0 < lexRank rD := by
              rw [hrD_rk, ← hρ'_code]; exact addrCode_pos_of_ne_nil hρ0
            obtain ⟨γs, as, hγs_len, has_len, ha0_get, haS_get, hfol_all, hsteps⟩ :=
              (T.apply_follow_iff_connectors G hV (x' 0) (x' 2) ρ').mp hfol
            have hpow_lt_N : 2 ^ (ρ'.length * bitWidth k' + 1) < T.outSize G :=
              (le_ecMaxLen_iff_two_pow_lt hρ'_pos).mp hρ'_le_ec
            have hn2 : 2 ≤ n := by
              by_cases hn2' : 2 ≤ n
              · exact hn2'
              · exfalso
                have hn1 : n = 1 := by omega
                have hall0 := (T.color_encodable G hV).resolve_left hn2'
                have hN1 : T.outSize G ≤ 1 := by
                  subst hn1
                  have hsub : T.activeCodes G ⊆ {finProdFinEquiv (⟨0, by simp⟩, ⟨0, hc_pos⟩)} := by
                    intro p hp
                    rw [Finset.mem_singleton]
                    have hmem := (Finset.mem_filter.mp hp).2
                    have ha0 := hall0 _ _ hmem
                    apply finProdFinEquiv.symm.injective
                    rw [Equiv.symm_apply_apply]
                    exact Prod.ext (Fin.ext (by
                      have hlt := (finProdFinEquiv.symm p).1.isLt
                      simp only [one_pow, Nat.lt_one_iff] at hlt; exact hlt)) (Fin.ext ha0)
                  exact (Finset.card_le_card hsub).trans (by simp)
                have : 4 ≤ 2 ^ (ρ'.length * bitWidth k' + 1) :=
                  calc 4 = 2 ^ 2 := by decide
                    _ ≤ 2 ^ (ρ'.length * bitWidth k' + 1) :=
                        Nat.pow_le_pow_right (by decide)
                          (by have := Nat.mul_pos hρ'_pos hbk'; omega)
                omega
            have hρ'_le_log : ρ'.length ≤ m * Nat.log 2 n + (m + Nat.log 2 c + 1) :=
              hρ'_le_ec.trans (ecMaxLen_le_of_le_mul_pow hn hc_pos (T.outSize_le G))
            have hD_ge_pow : n ^ dB ≤ n ^ D := Nat.pow_le_pow_right hn hleB
            have hρ_bits_lt : ρ'.length * bitWidth k' + 1 < n ^ D :=
              lt_of_lt_of_le (lt_trans Nat.lt_two_pow_self hpow_lt_N) (hN_le.trans hD_ge_pow)
            have hs1_lt : ρ'.length + 1 < n ^ D := by
              have : ρ'.length ≤ ρ'.length * bitWidth k' := Nat.le_mul_of_pos_right _ hbk'
              omega
            have hg_code_lt : addrCode qC (γs.map (connectorEquiv k m)) < n ^ DC :=
              lt_of_lt_of_le (addrCode_lt_pow_dim (k := qC) hn2 (by simp [hγs_len]; omega :
                  (γs.map (connectorEquiv k m)).length ≤ m * Nat.log 2 n + dLen))
                (Nat.pow_le_pow_right hn (le_trans (le_max_left _ _) (le_max_right _ _)))
            have hhg_lt : γs.length * bitWidth qC < n ^ D := by
              have hne : γs.map (connectorEquiv k m) ≠ [] :=
                List.length_pos_iff.mp (by simp [hγs_len]; omega)
              have h1 := (addrCode_bounds hne).1
              simp only [List.length_map] at h1
              exact lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self h1)
                (le_of_lt (lt_of_lt_of_le hg_code_lt (Nat.pow_le_pow_right hn hDC)))
            have ha_code_lt : addrCode c as < n ^ D :=
              lt_of_lt_of_le (addrCode_lt_pow_dim (k := c) hn2 (by omega :
                  as.length ≤ m * Nat.log 2 n + dLen))
                (Nat.pow_le_pow_right hn hDc)
            have hha_lt : as.length * bitWidth c < n ^ D := by
              have hne : as ≠ [] := List.length_pos_iff.mp (by omega)
              exact lt_of_lt_of_le (lt_of_lt_of_le Nat.lt_two_pow_self (addrCode_bounds hne).1)
                (le_of_lt ha_code_lt)
            obtain ⟨hρ, hhρ_rk⟩ := exists_lexRank_eq (D := D) (n := n)
              (ρ'.length * bitWidth k') (by omega)
            obtain ⟨sLen, hsLen_rk⟩ := exists_lexRank_eq (D := D) (n := n) ρ'.length (by omega)
            obtain ⟨s1, hs1_rk⟩ := exists_lexRank_eq (D := D) (n := n) (ρ'.length + 1) hs1_lt
            obtain ⟨gDC, hgDC_rk⟩ := exists_lexRank_eq (D := DC) (n := n)
              (addrCode qC (γs.map (connectorEquiv k m))) hg_code_lt
            let gCode : Fin D → Fin n := padTupleLeft hn DC D hDC gDC
            have hgCode_rk : lexRank gCode = addrCode qC (γs.map (connectorEquiv k m)) := by
              rw [lexRank_padTupleLeft, hgDC_rk]
            obtain ⟨hg, hhg_rk⟩ := exists_lexRank_eq (D := D) (n := n)
              (γs.length * bitWidth qC) hhg_lt
            obtain ⟨aCode, haCode_rk⟩ := exists_lexRank_eq (D := D) (n := n)
              (addrCode c as) ha_code_lt
            obtain ⟨ha, hha_rk⟩ := exists_lexRank_eq (D := D) (n := n)
              (as.length * bitWidth c) hha_lt
            refine ⟨by change lexRank rD ≠ 0; omega,
              hρ, sLen, s1, gCode, hg, aCode, ha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · exact (realize_isValidTupleAddrWithHighL hn k' D _ _ _).mpr
                ⟨ρ', by simpa only [Sum.elim_inl, Sum.elim_inr, hrD_rk] using hρ'_code,
                  by simpa only [Sum.elim_inl, Sum.elim_inr] using hhρ_rk⟩
            · rw [realize_tupleMulConstL hn]; simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank hρ = bitWidth k' * lexRank sLen
              rw [hhρ_rk, hsLen_rk, mul_comm]
            · simp only [realize_tupleSuccL, realize_tupleIsPow2L hn, Sum.elim_inl, Sum.elim_inr]
              obtain ⟨h1, hh1_rk⟩ := exists_lexRank_eq (D := D) (n := n)
                (ρ'.length * bitWidth k' + 1) hρ_bits_lt
              let iPow : Fin (T.baseInterp.card G.toECOrderedStruct) :=
                ⟨2 ^ (ρ'.length * bitWidth k' + 1), hc.symm ▸ hpow_lt_N⟩
              let zPow : Fin dB → Fin n := T.baseInterp.unrank G.toECOrderedStruct iPow
              obtain ⟨rPow, hrPow_rk⟩ := exists_lexRank_eq (D := dB) (n := n)
                (2 ^ (ρ'.length * bitWidth k' + 1)) (lt_of_lt_of_le hpow_lt_N hN_le)
              let rPowD := padTupleLeft hn dB D hleB rPow
              refine ⟨h1, zPow, rPow, rPowD, by change lexRank h1 = lexRank hρ + 1; omega, ?_, ?_,
                (realize_tuplePadEqL (L := ecLanguage k A) hn dB D hleB _ _ _).mpr rfl, ?_⟩
              · exact FOMInterp.realize_domain_unrank (I := T.baseInterp)
                  (M := G.toECOrderedStruct) iPow
              · have h1' : T.baseInterp.rankFormula.Realize (Sum.elim zPow rPow) :=
                  (T.baseInterp.realize_rankFormula G.toECOrderedStruct iPow rPow).mpr hrPow_rk.symm
                have hcomp : (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                    (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ)
                      sLen) s1) gCode) hg) aCode) ha) h1) zPow) rPow) rPowD ∘
                    Sum.elim (fun j => Sum.inl (Sum.inl (Sum.inr j)))
                      (fun j => Sum.inl (Sum.inr j))) = Sum.elim zPow rPow := by
                  funext s; cases s <;> rfl
                rw [hcomp]; exact h1'
              · change lexRank rPowD = 2 ^ lexRank h1
                rw [lexRank_padTupleLeft, hrPow_rk, hh1_rk]
            · rw [realize_tupleSuccL]; simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank s1 = lexRank sLen + 1; omega
            · exact (realize_isValidTupleAddrWithHighL hn qC D _ _ _).mpr
                ⟨γs.map (connectorEquiv k m),
                  by simpa only [Sum.elim_inl, Sum.elim_inr] using hgCode_rk.symm,
                  by simpa only [Sum.elim_inl, Sum.elim_inr, List.length_map] using hhg_rk⟩
            · rw [realize_tupleMulConstL hn]; simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank hg = bitWidth qC * lexRank sLen
              rw [hhg_rk, hsLen_rk, hγs_len, mul_comm]
            · exact (realize_isValidTupleAddrWithHighL hn c D _ _ _).mpr
                ⟨as, by simpa only [Sum.elim_inl, Sum.elim_inr] using haCode_rk.symm,
                  by simpa only [Sum.elim_inl, Sum.elim_inr] using hha_rk⟩
            · rw [realize_tupleMulConstL hn]; simp only [Sum.elim_inl, Sum.elim_inr]
              change lexRank ha = bitWidth c * lexRank s1
              rw [hha_rk, hs1_rk, has_len, mul_comm]
            · simp only [FOMFormula.realize_and, realize_tupleMulConstL hn, FOMFormula.realize_iOr,
                Sum.elim_inl, Sum.elim_inr]
              let z0 : Fin D → Fin n := fun _ => ⟨0, hn⟩
              have hz0_rk : lexRank z0 = 0 := by simp [z0, lexRank_apply]
              have hsbC_lt : ρ'.length * bitWidth c < n ^ D := by
                have : ρ'.length * bitWidth c < as.length * bitWidth c :=
                  Nat.mul_lt_mul_of_pos_right (by omega) hbc
                omega
              obtain ⟨sbC, hsbC_rk⟩ := exists_lexRank_eq (D := D) (n := n)
                (ρ'.length * bitWidth c) hsbC_lt
              have hbd0 : lexRank z0 + bitWidth c ≤ n ^ D := by
                have : 1 * bitWidth c ≤ as.length * bitWidth c := Nat.mul_le_mul_right _ (by omega)
                omega
              have hbdS : lexRank sbC + bitWidth c ≤ n ^ D := by
                have : (ρ'.length + 1) * bitWidth c ≤ as.length * bitWidth c :=
                  Nat.mul_le_mul_right _ (by omega)
                rw [Nat.add_mul, one_mul] at this; omega
              refine ⟨z0, sbC, hz0_rk,
                (by
                  change lexRank sbC = bitWidth c * lexRank sLen
                  rw [hsbC_rk, hsLen_rk, mul_comm]),
                ⟨(T.unrankNode G (x' 0)).2, by refine (hcol_lift _ 0 _ _ ?_).mpr rfl; intro _; rfl,
                  ?_⟩,
                ⟨(T.unrankNode G (x' 2)).2, by refine (hcol_lift _ 2 _ _ ?_).mpr rfl; intro _; rfl,
                  ?_⟩⟩
              · rw [realize_tupleHasDigitAtL hn c D _ _ _ _
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd0)]
                intro b hb; simp only [Sum.elim_inl, Sum.elim_inr, haCode_rk, hz0_rk, zero_add]
                simpa [ha0_get] using addrCode_testBit_lt (k := c) (ρ := as) ⟨0, by omega⟩ hb
              · rw [realize_tupleHasDigitAtL hn c D _ _ _ _
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbdS)]
                intro b hb; simp only [Sum.elim_inl, Sum.elim_inr, haCode_rk, hsbC_rk]
                simpa [haS_get] using
                  addrCode_testBit_lt (k := c) (ρ := as) ⟨ρ'.length, by omega⟩ hb
            · have hs_lt_DC : ρ'.length < n ^ DC := by
                have hle1 : ρ'.length * bitWidth k + 1 ≤
                    (m * bitWidth k) * Nat.log 2 n + (dLen * bitWidth k + 1) := by
                  have := Nat.mul_le_mul_right (bitWidth k) (by omega :
                    ρ'.length ≤ m * Nat.log 2 n + dLen)
                  linarith
                have h2a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) hle1
                have h3a : 2 ^ ((m * bitWidth k) * Nat.log 2 n + (dLen * bitWidth k + 1)) =
                    (2 ^ Nat.log 2 n) ^ (m * bitWidth k) * 2 ^ (dLen * bitWidth k + 1) := by
                  rw [pow_add, mul_comm (m * bitWidth k), pow_mul]
                have h4a : (2 ^ Nat.log 2 n) ^ (m * bitWidth k) ≤ n ^ (m * bitWidth k) :=
                  Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
                have h5a : 2 ^ (dLen * bitWidth k + 1) ≤ n ^ (dLen * bitWidth k + 1) :=
                  Nat.pow_le_pow_left hn2 _
                have h6a : n ^ (m * bitWidth k) * n ^ (dLen * bitWidth k + 1) =
                    n ^ addrTupleDim k m dLen := by
                  rw [← pow_add]; congr 1; rw [addrTupleDim_eq]; ring
                have h1a : 2 ^ (ρ'.length * bitWidth k + 1) ≤ n ^ addrTupleDim k m dLen := by
                  rw [← h6a]; exact h2a.trans (h3a ▸ Nat.mul_le_mul h4a h5a)
                have h2 : ρ'.length < n ^ addrTupleDim k m dLen :=
                  lt_of_le_of_lt (Nat.le_mul_of_pos_right _ (bitWidth_pos k))
                    (lt_of_lt_of_le (lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self) h1a)
                exact lt_of_lt_of_le h2 (Nat.pow_le_pow_right hn (le_max_left _ _))
              obtain ⟨sDC, hsDC_rk⟩ := exists_lexRank_eq (D := DC) (n := n) ρ'.length hs_lt_DC
              have hsLen_pad : sLen = padTupleLeft hn DC D hDC sDC := by
                apply lexEquiv.injective; apply Fin.ext
                change lexRank sLen = lexRank (padTupleLeft hn DC D hDC sDC)
                rw [lexRank_padTupleLeft, hsLen_rk, hsDC_rk]
              refine ⟨gDC, sDC, rfl, hsLen_pad, ?_⟩
              rw [realize_connectorsExistFOM G
                (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                  (Sum.inl (Sum.inl (Sum.inl (Sum.inl (0, Fin.castAdd (bitWidth c) j))))))))))))
                (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                  (Sum.inl (Sum.inl (Sum.inl (Sum.inl (2, Fin.castAdd (bitWidth c) j))))))))))))
                (fun i => Sum.inl (Sum.inr i)) Sum.inr
                (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                  (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ) sLen) s1) gCode) hg) aCode) ha)
                  gDC) sDC)
                (by omega : γs.length ≤ m * Nat.log 2 n + dLen)
                (by simpa only [Sum.elim_inl, Sum.elim_inr] using hgDC_rk.symm)
                (by simpa only [Sum.elim_inl, Sum.elim_inr, hγs_len] using hsDC_rk)]
              simpa only [Sum.elim_inl, Sum.elim_inr, h0_eq, h2_eq] using hfol_all
            · simp only [FOMFormula.realize_alls, FOMFormula.realize_imp,
                FOMFormula.realize_tupleLt, Sum.elim_inl, Sum.elim_inr]
              intro tt htt
              change lexRank tt < lexRank sLen at htt
              have ht_lt : lexRank tt < ρ'.length := by omega
              obtain ⟨vt, vt1, hvt_fl, hvt1_fl, hedge⟩ := hsteps ⟨lexRank tt, ht_lt⟩
              have ht1_lt_DC : lexRank tt + 1 < n ^ DC := by
                have h1 : (lexRank tt + 1) * bitWidth k + 1 ≤
                    (m * bitWidth k) * Nat.log 2 n + (dLen * bitWidth k + 1) := by
                  have := Nat.mul_le_mul_right (bitWidth k) (by omega :
                    lexRank tt + 1 ≤ m * Nat.log 2 n + dLen)
                  linarith
                have h2a := Nat.pow_le_pow_right (by decide : 1 ≤ 2) h1
                have h3a : 2 ^ ((m * bitWidth k) * Nat.log 2 n + (dLen * bitWidth k + 1)) =
                    (2 ^ Nat.log 2 n) ^ (m * bitWidth k) * 2 ^ (dLen * bitWidth k + 1) := by
                  rw [pow_add, mul_comm (m * bitWidth k), pow_mul]
                have h4a : (2 ^ Nat.log 2 n) ^ (m * bitWidth k) ≤ n ^ (m * bitWidth k) :=
                  Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega)) _
                have h5a : 2 ^ (dLen * bitWidth k + 1) ≤ n ^ (dLen * bitWidth k + 1) :=
                  Nat.pow_le_pow_left hn2 _
                have h6a : n ^ (m * bitWidth k) * n ^ (dLen * bitWidth k + 1) =
                    n ^ addrTupleDim k m dLen := by
                  rw [← pow_add]; congr 1; rw [addrTupleDim_eq]; ring
                have h7a : (lexRank tt + 1) < n ^ addrTupleDim k m dLen := by
                  have hle0 : lexRank tt + 1 ≤ (lexRank tt + 1) * bitWidth k :=
                    Nat.le_mul_of_pos_right _ (bitWidth_pos k)
                  calc lexRank tt + 1 < 2 ^ ((lexRank tt + 1) * bitWidth k + 1) :=
                        lt_of_le_of_lt (by omega) Nat.lt_two_pow_self
                    _ ≤ n ^ addrTupleDim k m dLen := by
                        rw [← h6a]; exact h2a.trans (h3a ▸ Nat.mul_le_mul h4a h5a)
                exact lt_of_lt_of_le h7a (Nat.pow_le_pow_right hn (le_max_left _ _))
              obtain ⟨tDC, htDC_rk⟩ := exists_lexRank_eq (D := DC) (n := n) (lexRank tt) (by omega)
              obtain ⟨t1DC, ht1DC_rk⟩ :=
                exists_lexRank_eq (D := DC) (n := n) (lexRank tt + 1) ht1_lt_DC
              let t1 : Fin D → Fin n := padTupleLeft hn DC D hDC t1DC
              have ht1_rk : lexRank t1 = lexRank tt + 1 := by rw [lexRank_padTupleLeft, ht1DC_rk]
              have htt_pad : tt = padTupleLeft hn DC D hDC tDC := by
                apply lexEquiv.injective; apply Fin.ext
                change lexRank tt = lexRank (padTupleLeft hn DC D hDC tDC)
                rw [lexRank_padTupleLeft, htDC_rk]
              have htbK_lt : lexRank tt * bitWidth k' < n ^ D := by
                have := Nat.mul_lt_mul_of_pos_right ht_lt hbk'; omega
              have htbC_lt : lexRank tt * bitWidth c < n ^ D := by
                have := Nat.mul_lt_mul_of_pos_right (by omega : lexRank tt < as.length) hbc; omega
              have ht1bC_lt : (lexRank tt + 1) * bitWidth c < n ^ D := by
                have := Nat.mul_lt_mul_of_pos_right (by omega : lexRank tt + 1 < as.length) hbc
                omega
              obtain ⟨tbK, htbK_rk⟩ :=
                exists_lexRank_eq (D := D) (n := n) (lexRank tt * bitWidth k') htbK_lt
              obtain ⟨tbC, htbC_rk⟩ :=
                exists_lexRank_eq (D := D) (n := n) (lexRank tt * bitWidth c) htbC_lt
              obtain ⟨t1bC, ht1bC_rk⟩ :=
                exists_lexRank_eq (D := D) (n := n) ((lexRank tt + 1) * bitWidth c) ht1bC_lt
              simp only [FOMFormula.realize_exs, FOMFormula.realize_and, realize_tupleSuccL,
                realize_tupleMulConstL hn, realize_tuplePadEqL (L := ecLanguage k A) hn,
                FOMFormula.realize_iOr, FOMFormula.realize_relabel, Sum.elim_inl, Sum.elim_inr]
              refine ⟨t1, tbK, tbC, t1bC, gDC, tDC, t1DC, vt, vt1,
                by change lexRank t1 = lexRank tt + 1; exact ht1_rk,
                by change lexRank tbK = bitWidth k' * lexRank tt; rw [htbK_rk, mul_comm],
                by change lexRank tbC = bitWidth c * lexRank tt; rw [htbC_rk, mul_comm],
                by change lexRank t1bC = bitWidth c * lexRank t1; rw [ht1bC_rk, ht1_rk, mul_comm],
                rfl, htt_pad, rfl, ?_, ?_,
                ρ'[lexRank tt]'ht_lt, as[lexRank tt]'(by omega), as[lexRank tt + 1]'(by omega),
                ?_, ?_, ?_, ?_⟩
              · rw [realize_connectorsAtFOM G
                  (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                      (Sum.inl (Sum.inl (0, Fin.castAdd (bitWidth c) j))))))))))))))))))))
                  (fun j => Sum.inl (Sum.inr j))
                  (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
                  (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
                  (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                    (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                      (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ) sLen) s1) gCode) hg) aCode) ha)
                      tt) t1) tbK) tbC) t1bC) gDC) tDC) t1DC) vt) vt1)
                  (by omega : γs.length ≤ m * Nat.log 2 n + dLen)
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hgDC_rk.symm)
                  (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank tDC ≤ _; omega)]
                simp only [Sum.elim_inl, Sum.elim_inr, h0_eq]
                rw [show lexRank (fun i => tDC i) = lexRank tt from htDC_rk]
                exact ((Connector.followList_eq_some_iff_traces G _ _ vt).mp hvt_fl).2
              · rw [realize_connectorsAtFOM G
                  (fun j => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                    (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl
                      (Sum.inl (Sum.inl (0, Fin.castAdd (bitWidth c) j))))))))))))))))))))
                  Sum.inr
                  (fun i => Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))))
                  (fun i => Sum.inl (Sum.inl (Sum.inr i)))
                  (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                    (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim (Sum.elim
                      (Sum.elim (Sum.elim (Sum.elim env0 rC) rD) hρ) sLen) s1) gCode) hg) aCode) ha)
                      tt) t1) tbK) tbC) t1bC) gDC) tDC) t1DC) vt) vt1)
                  (by omega : γs.length ≤ m * Nat.log 2 n + dLen)
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hgDC_rk.symm)
                  (by simp only [Sum.elim_inl, Sum.elim_inr]; change lexRank t1DC ≤ _; omega)]
                simp only [Sum.elim_inl, Sum.elim_inr, h0_eq]
                rw [show lexRank (fun i => t1DC i) = lexRank tt + 1 from ht1DC_rk]
                exact ((Connector.followList_eq_some_iff_traces G _ _ vt1).mp hvt1_fl).2
              · have hbd : lexRank tbK + bitWidth k' ≤ n ^ D := by
                  have h1 : (lexRank tt + 1) * bitWidth k' ≤ ρ'.length * bitWidth k' :=
                    Nat.mul_le_mul_right _ ht_lt
                  rw [Nat.add_mul, one_mul] at h1; omega
                rw [realize_tupleHasDigitAtL hn k' D _ _ _ _
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd)]
                intro b hb; simp only [Sum.elim_inl, Sum.elim_inr, hrD_rk, ← hρ'_code, htbK_rk]
                exact addrCode_testBit_lt (k := k') (ρ := ρ') ⟨lexRank tt, ht_lt⟩ hb
              · have hbd : lexRank tbC + bitWidth c ≤ n ^ D := by
                  have h1 : (lexRank tt + 1) * bitWidth c ≤ as.length * bitWidth c :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; omega
                rw [realize_tupleHasDigitAtL hn c D _ _ _ _
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd)]
                intro b hb; simp only [Sum.elim_inl, Sum.elim_inr, haCode_rk, htbC_rk]
                exact addrCode_testBit_lt (k := c) (ρ := as) ⟨lexRank tt, by omega⟩ hb
              · have hbd : lexRank t1bC + bitWidth c ≤ n ^ D := by
                  have h1 : (lexRank tt + 1 + 1) * bitWidth c ≤ as.length * bitWidth c :=
                    Nat.mul_le_mul_right _ (by omega)
                  rw [Nat.add_mul, one_mul] at h1; omega
                rw [realize_tupleHasDigitAtL hn c D _ _ _ _
                  (by simpa only [Sum.elim_inl, Sum.elim_inr] using hbd)]
                intro b hb; simp only [Sum.elim_inl, Sum.elim_inr, haCode_rk, ht1bC_rk]
                exact addrCode_testBit_lt (k := c) (ρ := as) ⟨lexRank tt + 1, by omega⟩ hb
              · convert hedge using 1; funext s; cases s <;> rfl

/-- **Lemma 3.7 (`lem:guarded`)**: For every FOM-computable guarded graph transduction `T`, the
mapping `ec(G) ↦ ec(T(G))` is FOM-computable on all valid `k`-ordered graphs `G`. -/
theorem guardedTransduction_ec_fomComputable (T : GuardedGraphTransduction k A k' B m c) :
    FOMComputableOn
      (fun M : OrderedStruct (ecLanguage k A) =>
        ∃ (n : ℕ) (G : KOrderedGraph k A n) (_hV : T.Valid G), M = G.toECOrderedStruct)
      (fun _M hM =>
        let G := Classical.choose (Classical.choose_spec hM)
        let hV := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
        (T.apply G hV).toECOrderedStruct) := by
  refine FOMComputableOn.of_interp T.ecInterp (fun M hM => ?_) (fun M hM => ?_)
  · let G := Classical.choose (Classical.choose_spec hM)
    let hV := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
    have hMeq : M = G.toECOrderedStruct :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
    rw [hMeq]
    exact (T.ecInterp_map G hV).1
  · let G := Classical.choose (Classical.choose_spec hM)
    let hV := Classical.choose (Classical.choose_spec (Classical.choose_spec hM))
    have hMeq : M = G.toECOrderedStruct :=
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec hM))
    obtain ⟨hpos', hmap'⟩ := T.ecInterp_map G hV
    have hcast : ∀ {M₁ M₂ : OrderedStruct (ecLanguage k A)} (h : M₁ = M₂)
        (h1 : 0 < T.ecInterp.card M₁) (h2 : 0 < T.ecInterp.card M₂),
        T.ecInterp.mapOfPos M₁ h1 = T.ecInterp.mapOfPos M₂ h2 := by
      rintro _ _ rfl _ _; rfl
    exact (hcast hMeq _ hpos').trans hmap'

end GuardedGraphTransduction

end GuardedTransduction

end Papers.arxiv_1704_08705
