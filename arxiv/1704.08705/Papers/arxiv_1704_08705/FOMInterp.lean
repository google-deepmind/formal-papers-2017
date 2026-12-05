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

public import Papers.arxiv_1704_08705.FOM
public import Mathlib.Data.Finset.Sort
public import CslibFrontier.Logics.FirstOrder.Ordered.Tuple.Flatten

/-!
# FOM Interpretations, Automatic Numeric Pullback, and Composition

Formalizes `k`-dimensional FOM interpretations (`FOMInterp`) between relational vocabularies,
the automatic FOM definability of target `BIT` via exact tuple counting (`rankFormula`,
`bitFormula`, formalizing [BIS90, Theorem 11.2]), full pullback of arbitrary FOM formulas
including majority quantifiers (`onFormula`), and closure of `FOMComputableOn` under composition
(Section 2.4 of `arXiv:1704.08705`).
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.FO.Ordered (lexEquiv lexRank lexRank_apply lexRank_lt
  flattenTuple flattenTuple_apply flattenTuple_finProdFinEquiv
  flattenTuple_finProdFinEquiv_apply lexRank_flattenTuple lexRank_comp_lt_lexRank_comp_iff)

/-- A `k`-dimensional FOM interpretation from `L` to `L'`: defines a subset of `k`-tuples as the
target universe (ordered lexicographically) and each target relation on blocks of `k` variables. -/
structure FOMInterp (L L' : FirstOrder.Language) (k : ℕ) where
  /-- Domain formula selecting tuples in `V(I(𝒢)) ⊆ V(𝒢)^k`. -/
  domain : FOMFormula L (Fin k)
  /-- Relation formulas defining each `r`-ary target relation on `r` blocks of `k` variables. -/
  rel : ∀ {r}, L'.Relations r → FOMFormula L (Fin r × Fin k)

namespace FOMInterp

variable {L L' L'' : FirstOrder.Language} {k l : ℕ}

/-- Lexicographic ranks of the domain tuples of `I` in `M`. -/
noncomputable def domainRanks (I : FOMInterp L L' k) (M : OrderedStruct L) :
    Finset (Fin (M.size ^ k)) :=
  let _ := M.input
  let _ := Classical.decPred fun r : Fin (M.size ^ k) => I.domain.Realize (lexEquiv.symm r)
  Finset.univ.filter fun r => I.domain.Realize (lexEquiv.symm r)

/-- Size of the interpreted domain `|I(M)|`. -/
@[expose] noncomputable def card (I : FOMInterp L L' k) (M : OrderedStruct L) : ℕ :=
  (I.domainRanks M).card

/-- Definitional equality relating `card` and `(domainRanks M).card`. -/
theorem card_eq (I : FOMInterp L L' k) (M : OrderedStruct L) :
    (I.domainRanks M).card = I.card M := rfl

/-- The `i`-th domain tuple of `I` in `M` in lexicographic order. -/
noncomputable def unrank (I : FOMInterp L L' k) (M : OrderedStruct L) (i : Fin (I.card M)) :
    Fin k → Fin M.size :=
  lexEquiv.symm ((I.domainRanks M).orderEmbOfFin (I.card_eq M) i)

private theorem mem_domainRanks {I : FOMInterp L L' k} {M : OrderedStruct L}
    {r : Fin (M.size ^ k)} :
    r ∈ I.domainRanks M ↔ let _ := M.input; I.domain.Realize (lexEquiv.symm r) := by
  classical
  simp [domainRanks]

theorem realize_domain_unrank {I : FOMInterp L L' k} {M : OrderedStruct L}
    (i : Fin (I.card M)) : let _ := M.input; I.domain.Realize (I.unrank M i) :=
  mem_domainRanks.mp (Finset.orderEmbOfFin_mem _ (I.card_eq M) i)

theorem lexEquiv_unrank {I : FOMInterp L L' k} {M : OrderedStruct L} (i : Fin (I.card M)) :
    lexEquiv (I.unrank M i) = (I.domainRanks M).orderEmbOfFin (I.card_eq M) i :=
  lexEquiv.apply_symm_apply _

theorem strictMono_lexRank_unrank {I : FOMInterp L L' k} {M : OrderedStruct L} :
    StrictMono fun i : Fin (I.card M) => lexRank (I.unrank M i) := by
  intro i j hij
  change lexEquiv (I.unrank M i) < lexEquiv (I.unrank M j)
  rw [lexEquiv_unrank, lexEquiv_unrank]
  exact (OrderEmbedding.lt_iff_lt _).mpr hij

theorem unrank_injective {I : FOMInterp L L' k} {M : OrderedStruct L} :
    Function.Injective (I.unrank M) :=
  fun _ _ h => strictMono_lexRank_unrank.injective (congrArg lexRank h)

theorem exists_unrank_eq {I : FOMInterp L L' k} {M : OrderedStruct L}
    {x : Fin k → Fin M.size} (hx : let _ := M.input; I.domain.Realize x) :
    ∃ i : Fin (I.card M), I.unrank M i = x := by
  have hr : lexEquiv x ∈ Set.range ((I.domainRanks M).orderEmbOfFin (I.card_eq M)) := by
    rw [Finset.range_orderEmbOfFin]
    exact mem_domainRanks.mpr (by rwa [Equiv.symm_apply_apply])
  obtain ⟨i, hi⟩ := hr
  exact ⟨i, lexEquiv.injective ((lexEquiv_unrank i).trans hi)⟩

/-- Rank of a domain tuple in `I(M)`. -/
noncomputable def rank (I : FOMInterp L L' k) (M : OrderedStruct L)
    (x : Fin k → Fin M.size) (hx : let _ := M.input; I.domain.Realize x) : Fin (I.card M) :=
  (exists_unrank_eq hx).choose

@[simp] theorem unrank_rank {I : FOMInterp L L' k} {M : OrderedStruct L}
    {x : Fin k → Fin M.size} (hx : let _ := M.input; I.domain.Realize x) :
    I.unrank M (I.rank M x hx) = x :=
  (exists_unrank_eq hx).choose_spec

@[simp] theorem rank_unrank {I : FOMInterp L L' k} {M : OrderedStruct L} (i : Fin (I.card M)) :
    I.rank M (I.unrank M i) (realize_domain_unrank i) = i :=
  unrank_injective (unrank_rank _)

/-- The rank `i.val` equals the number of domain tuples lexicographically before `unrank i`. -/
theorem card_filter_lt_unrank {I : FOMInterp L L' k} {M : OrderedStruct L}
    (i : Fin (I.card M)) :
    let _ := M.input
    let _ := Classical.decPred fun y : Fin k → Fin M.size =>
      I.domain.Realize y ∧ lexRank y < lexRank (I.unrank M i)
    (Finset.univ.filter fun y : Fin k → Fin M.size =>
      I.domain.Realize y ∧ lexRank y < lexRank (I.unrank M i)).card = i.val := by
  classical
  let _ := M.input
  have h :
      (Finset.univ.filter fun y : Fin k → Fin M.size =>
        I.domain.Realize y ∧ lexRank y < lexRank (I.unrank M i)) =
      (Finset.Iio i).image (I.unrank M) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Finset.mem_Iio]
    refine ⟨fun ⟨hy, hlt⟩ => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ := exists_unrank_eq hy
      exact ⟨j, strictMono_lexRank_unrank.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨realize_domain_unrank j, strictMono_lexRank_unrank hj⟩
  have hcard :
      (Finset.univ.filter fun y : Fin k → Fin M.size =>
        I.domain.Realize y ∧ lexRank y < lexRank (I.unrank M i)).card = i.val := by
    rw [h, Finset.card_image_of_injective _ unrank_injective, Fin.card_Iio]
  convert hcard

/-- Uniqueness of increasing enumerations of the domain tuples. -/
theorem unrank_eq_of_strictMono {I : FOMInterp L L' k} {M : OrderedStruct L} {m : ℕ}
    (g : Fin m → Fin k → Fin M.size)
    (hdom : ∀ i, let _ := M.input; I.domain.Realize (g i))
    (hsurj : ∀ x, (let _ := M.input; I.domain.Realize x) → ∃ i, g i = x)
    (hmono : StrictMono fun i => lexRank (g i)) :
    ∃ h : I.card M = m, ∀ i, I.unrank M i = g (Fin.cast h i) := by
  classical
  have hf : StrictMono fun i => lexEquiv (g i) := fun _ _ hij => Fin.lt_def.mpr (hmono hij)
  have hs : I.domainRanks M = Finset.univ.image fun i => lexEquiv (g i) := by
    ext r
    simp only [mem_domainRanks, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hr
      obtain ⟨i, hi⟩ := hsurj _ hr
      exact ⟨i, by rw [hi, Equiv.apply_symm_apply]⟩
    · rintro ⟨i, rfl⟩
      rw [Equiv.symm_apply_apply]
      exact hdom i
  have hcard : I.card M = m := by
    rw [← I.card_eq M, hs, Finset.card_image_of_injective _ hf.injective, Finset.card_univ,
      Fintype.card_fin]
  refine ⟨hcard, fun i => ?_⟩
  have hu := Finset.orderEmbOfFin_unique (s := I.domainRanks M) (I.card_eq M)
    (fun i => by rw [hs]; exact Finset.mem_image_of_mem _ (Finset.mem_univ _))
    (hf.comp (Fin.cast_strictMono hcard))
  exact lexEquiv.injective ((lexEquiv_unrank i).trans (congrFun hu i).symm)

/-- An FOM interpretation is admissible if every source structure yields a non-empty domain. -/
@[expose] def Admissible (I : FOMInterp L L' k) : Prop :=
  ∀ M : OrderedStruct L, 0 < I.card M

/-- The interpreted target `L'`-structure on `Fin (I.card M)`. -/
@[instance_reducible, expose]
def targetStructure [L'.IsRelational] (I : FOMInterp L L' k) (M : OrderedStruct L) :
    L'.Structure (Fin (I.card M)) where
  funMap f := isEmptyElim f
  RelMap R x :=
    let _ := M.input
    (I.rel R).Realize fun p => I.unrank M (x p.1) p.2

/-- Image of `M` under `I` given `0 < I.card M`. -/
@[expose] noncomputable def mapOfPos [L'.IsRelational] (I : FOMInterp L L' k)
    (M : OrderedStruct L) (hpos : 0 < I.card M) : OrderedStruct L' where
  size := I.card M
  size_pos := hpos
  input := I.targetStructure M

/-- Image of `M` under an admissible FOM interpretation `I`. -/
@[expose] noncomputable def map [L'.IsRelational] (I : FOMInterp L L' k) (hI : I.Admissible)
    (M : OrderedStruct L) : OrderedStruct L' :=
  I.mapOfPos M (hI M)

/-- Canonical FOM definition of target `rank(x) = lexRank r` on domain tuples `x`. -/
noncomputable def rankFormula [L.IsRelational] (I : FOMInterp L L' k) :
    FOMFormula L (Fin k ⊕ Fin k) :=
  FOMFormula.countEq k
    (FOMFormula.and (I.domain.relabel Sum.inr)
      (FOMFormula.tupleLt (fun i => .inr i) (fun i => .inl i)))

theorem realize_rankFormula [L.IsRelational] (I : FOMInterp L L' k) (M : OrderedStruct L)
    (i : Fin (I.card M)) (r : Fin k → Fin M.size) :
    (let _ := M.input; I.rankFormula.Realize (Sum.elim (I.unrank M i) r)) ↔
      i.val = lexRank r := by
  let _ := M.input
  classical
  unfold rankFormula
  rw [FOMFormula.realize_countEq M.size_pos]
  have hcard :
      (Finset.univ.filter fun z : Fin k → Fin M.size =>
        (FOMFormula.and (I.domain.relabel Sum.inr)
          (FOMFormula.tupleLt (fun i => .inr i) (fun i => .inl i))).Realize
          (Sum.elim (I.unrank M i) z)).card = i.val := by
    convert card_filter_lt_unrank (I := I) (M := M) i using 2
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
      FOMFormula.realize_relabel, FOMFormula.realize_tupleLt, Sum.elim_inr, Sum.elim_inl]
    rfl
  rw [hcard]

/-- Automatic FOM definition of target `BIT(rank x, rank y)` using `rankFormula` + `tupleBitFOM`
(formalizing [BIS90, Theorem 11.2] for arbitrary FOM domain interpretations). -/
noncomputable def bitFormula [L.IsRelational] (I : FOMInterp L L' k) :
    FOMFormula L (Fin 2 × Fin k) :=
  FOMFormula.exs (2 * k) (
    FOMFormula.and
      (I.rankFormula.relabel (Sum.elim (fun j => .inl (0, j))
        (fun j => .inr (finProdFinEquiv (0, j)))))
      (FOMFormula.and
        (I.rankFormula.relabel (Sum.elim (fun j => .inl (1, j))
          (fun j => .inr (finProdFinEquiv (1, j)))))
        ((FOMFormula.tupleBitFOM k).relabel fun p => .inr (finProdFinEquiv p))))

theorem realize_bitFormula [L.IsRelational] (I : FOMInterp L L' k) (M : OrderedStruct L)
    (v : Fin 2 → Fin (I.card M)) :
    (let _ := M.input; I.bitFormula.Realize fun p => I.unrank M (v p.1) p.2) ↔
      (v 0).val.testBit (v 1).val = true := by
  let _ := M.input
  unfold bitFormula
  simp only [FOMFormula.realize_exs, FOMFormula.realize_and, FOMFormula.realize_relabel,
    FOMFormula.realize_tupleBitFOM M.size_pos]
  constructor
  · rintro ⟨w, hr0, hr1, hbit⟩
    let r0 : Fin k → Fin M.size := fun j => w (finProdFinEquiv (0, j))
    let r1 : Fin k → Fin M.size := fun j => w (finProdFinEquiv (1, j))
    have h0 : (v 0).val = lexRank r0 := by
      have hcomp :
          Sum.elim (fun p : Fin 2 × Fin k => I.unrank M (v p.1) p.2) w ∘
            Sum.elim (fun j => Sum.inl (0, j)) (fun j => Sum.inr (finProdFinEquiv (0, j))) =
          Sum.elim (I.unrank M (v 0)) r0 := by funext x; cases x <;> rfl
      rw [hcomp] at hr0
      exact (I.realize_rankFormula M (v 0) r0).mp hr0
    have h1 : (v 1).val = lexRank r1 := by
      have hcomp :
          Sum.elim (fun p : Fin 2 × Fin k => I.unrank M (v p.1) p.2) w ∘
            Sum.elim (fun j => Sum.inl (1, j)) (fun j => Sum.inr (finProdFinEquiv (1, j))) =
          Sum.elim (I.unrank M (v 1)) r1 := by funext x; cases x <;> rfl
      rw [hcomp] at hr1
      exact (I.realize_rankFormula M (v 1) r1).mp hr1
    rw [h0, h1]
    exact hbit
  · intro hbit
    have hcard_le : I.card M ≤ M.size ^ k := by
      rw [← I.card_eq M]
      simpa only [Fintype.card_fin] using Finset.card_le_univ (I.domainRanks M)
    have hlt0 : (v 0).val < M.size ^ k := lt_of_lt_of_le (v 0).isLt hcard_le
    have hlt1 : (v 1).val < M.size ^ k := lt_of_lt_of_le (v 1).isLt hcard_le
    let r0 : Fin k → Fin M.size := lexEquiv.symm ⟨(v 0).val, hlt0⟩
    let r1 : Fin k → Fin M.size := lexEquiv.symm ⟨(v 1).val, hlt1⟩
    have hr0 : (v 0).val = lexRank r0 :=
      (congrArg Fin.val (lexEquiv.apply_symm_apply ⟨(v 0).val, hlt0⟩)).symm
    have hr1 : (v 1).val = lexRank r1 :=
      (congrArg Fin.val (lexEquiv.apply_symm_apply ⟨(v 1).val, hlt1⟩)).symm
    let w : Fin (2 * k) → Fin M.size := fun idx =>
      let p := finProdFinEquiv.symm idx
      if p.1 = 0 then r0 p.2 else r1 p.2
    have hw_apply : ∀ (b : Fin 2) (j : Fin k),
        w (finProdFinEquiv (b, j)) = if b = 0 then r0 j else r1 j := fun b j => by
      simp only [w, Equiv.symm_apply_apply]
    refine ⟨w, ?_, ?_, ?_⟩
    · have hcomp :
          Sum.elim (fun p : Fin 2 × Fin k => I.unrank M (v p.1) p.2) w ∘
            Sum.elim (fun j => Sum.inl (0, j)) (fun j => Sum.inr (finProdFinEquiv (0, j))) =
          Sum.elim (I.unrank M (v 0)) r0 := by
        funext x; cases x with | inl j => rfl | inr j => simp [hw_apply]
      rw [hcomp]
      exact (I.realize_rankFormula M (v 0) r0).mpr hr0
    · have hcomp :
          Sum.elim (fun p : Fin 2 × Fin k => I.unrank M (v p.1) p.2) w ∘
            Sum.elim (fun j => Sum.inl (1, j)) (fun j => Sum.inr (finProdFinEquiv (1, j))) =
          Sum.elim (I.unrank M (v 1)) r1 := by
        funext x; cases x with | inl j => rfl | inr j => simp [hw_apply]
      rw [hcomp]
      exact (I.realize_rankFormula M (v 1) r1).mpr hr1
    · have hw0 : (fun i => (Sum.elim (fun p : Fin 2 × Fin k => I.unrank M (v p.1) p.2) w ∘
          fun p : Fin 2 × Fin k => Sum.inr (finProdFinEquiv p)) (0, i)) = r0 := by
        funext i; simp [hw_apply]
      have hw1 : (fun i => (Sum.elim (fun p : Fin 2 × Fin k => I.unrank M (v p.1) p.2) w ∘
          fun p : Fin 2 × Fin k => Sum.inr (finProdFinEquiv p)) (1, i)) = r1 := by
        funext i; simp [hw_apply]
      rw [hw0, hw1, ← hr0, ← hr1]
      exact hbit

/-- Helper for pulling back an atomic relation formula along `I`. -/
private noncomputable def pullbackRel [L.IsRelational]
    (I : FOMInterp L L' k) {β : Type} :
    {l : ℕ} → (relOrderedLanguage L').Relations l → (Fin l → β) → FOMFormula L (β × Fin k)
  | _, .inl R', vars => (I.rel R').relabel fun p => (vars p.1, p.2)
  | _, .inr .le, vars => FOMFormula.tupleLe (fun j => (vars 0, j)) (fun j => (vars 1, j))
  | _, .inr .bit, vars => I.bitFormula.relabel fun p => (vars p.1, p.2)

/-- Pull back a relational FO bounded formula along `I`, automatically translating `≤`, `BIT`,
equality, and quantifiers into FOM formulas over the source structure. -/
private noncomputable def pullbackBoundedFO [L.IsRelational] [L'.IsRelational]
    (I : FOMInterp L L' k) {α : Type} :
    {m : ℕ} → (relOrderedLanguage L').BoundedFormula α m →
      FOMFormula L ((α ⊕ Fin m) × Fin k)
  | _, .falsum => .bot
  | _, .equal t₁ t₂ =>
      let v₁ := Cslib.Logic.FO.termVar t₁
      let v₂ := Cslib.Logic.FO.termVar t₂
      FOMFormula.iAnd fun j : Fin k => FOMFormula.eq (v₁, j) (v₂, j)
  | _, .rel R ts => I.pullbackRel R (fun i => Cslib.Logic.FO.termVar (ts i))
  | _, .imp φ ψ => FOMFormula.imp (I.pullbackBoundedFO φ) (I.pullbackBoundedFO ψ)
  | _, .all φ =>
      FOMFormula.alls k (FOMFormula.imp (I.domain.relabel Sum.inr)
        ((I.pullbackBoundedFO φ).relabel fun p =>
          match p.1 with
          | .inl a => .inl (.inl a, p.2)
          | .inr i => Fin.lastCases (.inr p.2) (fun j => .inl (.inr j, p.2)) i))

private theorem realize_pullbackBoundedFO [L.IsRelational] [L'.IsRelational]
    (I : FOMInterp L L' k) (M : OrderedStruct L) {α : Type} :
    ∀ {m : ℕ} (φ : (relOrderedLanguage L').BoundedFormula α m)
      (v : α → Fin (I.card M)) (xs : Fin m → Fin (I.card M)),
      (let _ := M.input; (I.pullbackBoundedFO φ).Realize
        fun p => I.unrank M (Sum.elim v xs p.1) p.2) ↔
      (let _ := I.targetStructure M; φ.Realize v xs)
  | _, .falsum, _, _ => by simp [pullbackBoundedFO, BoundedFormula.Realize]
  | _, .equal t₁ t₂, v, xs => by
      let _ := M.input
      let _ := I.targetStructure M
      simp only [pullbackBoundedFO, FOMFormula.realize_iAnd, FOMFormula.realize_eq,
        BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar]
      constructor
      · intro h
        exact unrank_injective (funext h)
      · intro h j
        rw [h]
  | _, .rel R ts, v, xs => by
      let _ := M.input
      let _ := I.targetStructure M
      cases R with
      | inl R' =>
          simp only [pullbackBoundedFO, pullbackRel, FOMFormula.realize_relabel,
            BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar]
          rfl
      | inr R' =>
          cases R' with
          | le =>
              simp only [pullbackBoundedFO, pullbackRel, FOMFormula.realize_tupleLe,
                BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar]
              exact strictMono_lexRank_unrank.le_iff_le
          | bit =>
              simp only [pullbackBoundedFO, pullbackRel, FOMFormula.realize_relabel,
                BoundedFormula.Realize, Cslib.Logic.FO.realize_termVar]
              exact I.realize_bitFormula M (fun i => Sum.elim v xs (Cslib.Logic.FO.termVar (ts i)))
  | _, .imp φ ψ, v, xs => by
      simp only [pullbackBoundedFO, FOMFormula.realize_imp, BoundedFormula.realize_imp,
        I.realize_pullbackBoundedFO M φ v xs, I.realize_pullbackBoundedFO M ψ v xs]
  | m, .all φ, v, xs => by
      let _ := M.input
      let _ := I.targetStructure M
      simp only [pullbackBoundedFO, FOMFormula.realize_alls, FOMFormula.realize_imp,
        FOMFormula.realize_relabel, BoundedFormula.realize_all]
      constructor
      · intro h a
        have ha := h (I.unrank M a) (realize_domain_unrank a)
        refine (I.realize_pullbackBoundedFO M φ v (Fin.snoc xs a)).mp ?_
        convert ha using 1
        funext ⟨b, j⟩
        cases b with
        | inl a' => rfl
        | inr i =>
            refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp
      · intro h x hx
        have hx' : I.domain.Realize x := hx
        obtain ⟨a, rfl⟩ := exists_unrank_eq hx'
        have ha := (I.realize_pullbackBoundedFO M φ v (Fin.snoc xs a)).mpr (h a)
        convert ha using 1
        funext ⟨b, j⟩
        cases b with
        | inl a' => rfl
        | inr i =>
            refine Fin.lastCases ?_ (fun i' => ?_) i <;> simp

/-- Structural-recursion helper for pulling back any `FOMFormula` along `I`. -/
private noncomputable def onFormulaAux [L.IsRelational] [L'.IsRelational] (I : FOMInterp L L' k) :
    {Γ : List ℕ} → {α : Type} →
      Cslib.Logic.FO.Operator.Formula (relOrderedLanguage L') majShape Γ α →
      Γ = [] → FOMFormula L (α × Fin k)
  | _, _, .ofFO φ, _ =>
      (I.pullbackBoundedFO φ).relabel fun p => (Sum.elim id Fin.elim0 p.1, p.2)
  | _, _, .rel r _, hΓ => by subst hΓ; exact nomatch r
  | _, _, .neg φ, hΓ => .neg (I.onFormulaAux φ hΓ)
  | _, _, .conj φ ψ, hΓ => .conj (I.onFormulaAux φ hΓ) (I.onFormulaAux ψ hΓ)
  | _, _, .ex φ, hΓ =>
      FOMFormula.exs k (FOMFormula.and (I.domain.relabel Sum.inr)
        ((I.onFormulaAux φ hΓ).relabel fun p =>
          match p.1 with
          | none => .inr p.2
          | some a => .inl (a, p.2)))
  | _, α, .op m body _, hΓ =>
      let ψ : FOMFormula L ((α × Fin k) ⊕ Fin (m * k)) :=
        (I.onFormulaAux (body ⟨0, Nat.zero_lt_one⟩) (by simpa [majShape_binder] using hΓ)).relabel
          fun p =>
            match p.1 with
            | .inl a => .inl (a, p.2)
            | .inr j => .inr (finProdFinEquiv (j, p.2))
      let inDom : FOMFormula L ((α × Fin k) ⊕ Fin (m * k)) :=
        FOMFormula.iAnd fun j : Fin m =>
          I.domain.relabel fun c => .inr (finProdFinEquiv (j, c))
      let yesPred := FOMFormula.and inDom ψ
      let noPred := FOMFormula.and inDom (FOMFormula.not ψ)
      let allYes : FOMFormula L (α × Fin k) :=
        FOMFormula.alls (m * k) (FOMFormula.imp inDom ψ)
      let bothPos : FOMFormula L (α × Fin k) :=
        FOMFormula.exs (2 * (m * k)) (
          FOMFormula.and
            ((FOMFormula.countEq (m * k) noPred).relabel
              (Sum.elim Sum.inl (fun j => .inr (finProdFinEquiv (0, j)))))
            (FOMFormula.and
              ((FOMFormula.countEq (m * k) yesPred).relabel
                (Sum.elim Sum.inl (fun j => .inr (finProdFinEquiv (1, j)))))
              (FOMFormula.tupleLt (fun j => .inr (finProdFinEquiv (0, j)))
                (fun j => .inr (finProdFinEquiv (1, j))))))
      FOMFormula.or allYes bothPos

/-- Pull back ANY FOM formula `φ : FOMFormula L' α` along `I : FOMInterp L L' k` (automatically
pulling back input relations, `≤`, `BIT`, quantifiers, AND tuple majority quantifiers!). -/
noncomputable def onFormula [L.IsRelational] [L'.IsRelational] (I : FOMInterp L L' k)
    {α : Type} (φ : FOMFormula L' α) : FOMFormula L (α × Fin k) :=
  I.onFormulaAux φ rfl

private theorem realize_onFormulaAux [L.IsRelational] [L'.IsRelational] (I : FOMInterp L L' k)
    (M : OrderedStruct L) (hpos : 0 < I.card M) {Γ : List ℕ} {α : Type}
    (φ : Cslib.Logic.FO.Operator.Formula (relOrderedLanguage L') majShape Γ α) :
    ∀ (hΓ : Γ = []) (v : α → Fin (I.card M)),
      (let _ := M.input; (I.onFormulaAux φ hΓ).Realize fun p => I.unrank M (v p.1) p.2) ↔
      (let _ := I.targetStructure M; FOMFormula.Realize (hΓ ▸ φ) v) := by
  induction φ with
  | ofFO φ =>
      intro hΓ v
      subst hΓ
      let _ := M.input
      let _ := I.targetStructure M
      simp only [onFormulaAux, FOMFormula.realize_relabel]
      have harg :
          ((fun p : _ × Fin k => I.unrank M (v p.1) p.2) ∘
            fun p : (_ ⊕ Fin 0) × Fin k => (Sum.elim id Fin.elim0 p.1, p.2)) =
          fun p : (_ ⊕ Fin 0) × Fin k => I.unrank M (Sum.elim v Fin.elim0 p.1) p.2 := by
        funext ⟨b, c⟩; cases b with | inl _ => rfl | inr i => exact i.elim0
      rw [harg]
      exact (I.realize_pullbackBoundedFO M φ v Fin.elim0).trans Iff.rfl
  | rel r _ =>
      intro hΓ _
      subst hΓ
      exact nomatch r
  | neg φ ih =>
      intro hΓ v
      subst hΓ
      exact not_congr (ih rfl v)
  | conj φ ψ ihφ ihψ =>
      intro hΓ v
      subst hΓ
      exact and_congr (ihφ rfl v) (ihψ rfl v)
  | ex φ ih =>
      intro hΓ v
      subst hΓ
      let _ := M.input
      let _ := I.targetStructure M
      simp only [onFormulaAux, FOMFormula.realize_exs, FOMFormula.realize_and,
        FOMFormula.realize_relabel]
      change (∃ x, I.domain.Realize x ∧ _) ↔
        ∃ a : Fin (I.card M), FOMFormula.Realize φ (Option.elim · a v)
      constructor
      · rintro ⟨x, hx, hφ⟩
        obtain ⟨a, rfl⟩ := exists_unrank_eq hx
        refine ⟨a, (ih rfl (Option.elim · a v)).mp ?_⟩
        convert hφ using 1
        funext ⟨o, j⟩
        cases o <;> rfl
      · rintro ⟨a, hφ⟩
        refine ⟨I.unrank M a, realize_domain_unrank a, ?_⟩
        have h' := (ih rfl (Option.elim · a v)).mpr hφ
        convert h' using 1
        funext ⟨o, j⟩
        cases o <;> rfl
  | op m body args ih =>
      rename_i Γ α
      intro hΓ v
      subst hΓ
      let _ := M.input
      let _ := I.targetStructure M
      classical
      let b0 : FOMFormula L' (α ⊕ Fin m) := body ⟨0, Nat.zero_lt_one⟩
      have hbody : ∀ (xs : Fin m → Fin (I.card M)),
          FOMFormula.Realize
            ((I.onFormulaAux b0 rfl).relabel fun p =>
              match p.1 with
              | Sum.inl a => Sum.inl (a, p.2)
              | Sum.inr j => Sum.inr (finProdFinEquiv (j, p.2)))
            (Sum.elim (fun p : α × Fin k => I.unrank M (v p.1) p.2)
              (flattenTuple fun j => I.unrank M (xs j))) ↔
          b0.Realize (Sum.elim v xs) := by
        intro xs
        rw [FOMFormula.realize_relabel]
        have hfun :
            (Sum.elim (fun p : α × Fin k => I.unrank M (v p.1) p.2)
              (flattenTuple fun j => I.unrank M (xs j)) ∘
              fun p : (α ⊕ Fin m) × Fin k =>
                match p.1 with
                | Sum.inl a => Sum.inl (a, p.2)
                | Sum.inr j => Sum.inr (finProdFinEquiv (j, p.2))) =
            fun p => I.unrank M (Sum.elim v xs p.1) p.2 := by
          funext ⟨b, c⟩
          cases b with
          | inl a => rfl
          | inr j => simp [flattenTuple_finProdFinEquiv_apply]
        have hih : (I.onFormulaAux b0 rfl).Realize
            (fun p => I.unrank M (Sum.elim v xs p.1) p.2) ↔ b0.Realize (Sum.elim v xs) :=
          ih ⟨0, Nat.zero_lt_one⟩ rfl (Sum.elim v xs)
        exact (Iff.of_eq (congrArg (FOMFormula.Realize (I.onFormulaAux b0 rfl)) hfun)).trans hih
      set ψ : FOMFormula L ((α × Fin k) ⊕ Fin (m * k)) :=
        (I.onFormulaAux b0 rfl).relabel fun p =>
          match p.1 with
          | Sum.inl a => Sum.inl (a, p.2)
          | Sum.inr j => Sum.inr (finProdFinEquiv (j, p.2))
      set inDom : FOMFormula L ((α × Fin k) ⊕ Fin (m * k)) :=
        FOMFormula.iAnd fun j : Fin m =>
          I.domain.relabel fun c => .inr (finProdFinEquiv (j, c))
      let vv : α × Fin k → Fin M.size := fun p => I.unrank M (v p.1) p.2
      have hcard_yes :
          (Finset.univ.filter fun z : Fin (m * k) → Fin M.size =>
            (FOMFormula.and inDom ψ).Realize (Sum.elim vv z)).card =
          (Finset.univ.filter fun xs : Fin m → Fin (I.card M) =>
            b0.Realize (Sum.elim v xs)).card := by
        refine Finset.card_bij
          (fun z hz => fun j => I.rank M (fun c => z (finProdFinEquiv (j, c))) (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
              inDom, FOMFormula.realize_iAnd, FOMFormula.realize_relabel, Function.comp_def,
              Sum.elim_inr] at hz
            exact hz.1 j))
          (fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
              inDom, FOMFormula.realize_iAnd, FOMFormula.realize_relabel, Function.comp_def,
              Sum.elim_inr] at hz ⊢
            have hflat :
                flattenTuple (fun j => I.unrank M (I.rank M
                  (fun c => z (finProdFinEquiv (j, c))) (hz.1 j))) = z := by
              funext idx
              rw [← Equiv.apply_symm_apply finProdFinEquiv idx, flattenTuple_finProdFinEquiv_apply]
              exact congrFun (unrank_rank (hz.1 (finProdFinEquiv.symm idx).1))
                (finProdFinEquiv.symm idx).2
            have h2 := hz.2
            rw [← hflat] at h2
            exact (hbody _).mp h2)
          (fun z₁ hz₁ z₂ hz₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
              inDom, FOMFormula.realize_iAnd, FOMFormula.realize_relabel, Function.comp_def,
              Sum.elim_inr] at hz₁ hz₂
            funext idx
            have h1 := congrArg (fun f => I.unrank M (f (finProdFinEquiv.symm idx).1)
              (finProdFinEquiv.symm idx).2) heq
            dsimp only at h1
            rw [congrFun (unrank_rank (hz₁.1 _)) _, congrFun (unrank_rank (hz₂.1 _)) _,
              Equiv.apply_symm_apply] at h1
            exact h1)
          (fun xs hxs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs
            refine ⟨flattenTuple fun j => I.unrank M (xs j), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
                inDom, FOMFormula.realize_iAnd, FOMFormula.realize_relabel, Function.comp_def,
                Sum.elim_inr]
              refine ⟨fun j => ?_, (hbody xs).mpr hxs⟩
              simpa only [flattenTuple_finProdFinEquiv_apply] using
                realize_domain_unrank (xs j)
            · funext j
              apply unrank_injective
              rw [unrank_rank]
              funext c
              exact flattenTuple_finProdFinEquiv_apply _ (j, c))
      have hcard_no :
          (Finset.univ.filter fun z : Fin (m * k) → Fin M.size =>
            (FOMFormula.and inDom (FOMFormula.not ψ)).Realize (Sum.elim vv z)).card =
          (Finset.univ.filter fun xs : Fin m → Fin (I.card M) =>
            ¬ b0.Realize (Sum.elim v xs)).card := by
        refine Finset.card_bij
          (fun z hz => fun j => I.rank M (fun c => z (finProdFinEquiv (j, c))) (by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
              inDom, FOMFormula.realize_iAnd, FOMFormula.realize_relabel, Function.comp_def,
              Sum.elim_inr] at hz
            exact hz.1 j))
          (fun z hz => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
              FOMFormula.realize_not, inDom, FOMFormula.realize_iAnd,
              FOMFormula.realize_relabel, Function.comp_def, Sum.elim_inr] at hz ⊢
            have hflat :
                flattenTuple (fun j => I.unrank M (I.rank M
                  (fun c => z (finProdFinEquiv (j, c))) (hz.1 j))) = z := by
              funext idx
              rw [← Equiv.apply_symm_apply finProdFinEquiv idx, flattenTuple_finProdFinEquiv_apply]
              exact congrFun (unrank_rank (hz.1 (finProdFinEquiv.symm idx).1))
                (finProdFinEquiv.symm idx).2
            have h2 := hz.2
            rw [← hflat] at h2
            exact fun h => h2 ((hbody _).mpr h))
          (fun z₁ hz₁ z₂ hz₂ heq => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
              inDom, FOMFormula.realize_iAnd, FOMFormula.realize_relabel, Function.comp_def,
              Sum.elim_inr] at hz₁ hz₂
            funext idx
            have h1 := congrArg (fun f => I.unrank M (f (finProdFinEquiv.symm idx).1)
              (finProdFinEquiv.symm idx).2) heq
            dsimp only at h1
            rw [congrFun (unrank_rank (hz₁.1 _)) _, congrFun (unrank_rank (hz₂.1 _)) _,
              Equiv.apply_symm_apply] at h1
            exact h1)
          (fun xs hxs => by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxs
            refine ⟨flattenTuple fun j => I.unrank M (xs j), ?_, ?_⟩
            · simp only [Finset.mem_filter, Finset.mem_univ, true_and, FOMFormula.realize_and,
                FOMFormula.realize_not, inDom, FOMFormula.realize_iAnd,
                FOMFormula.realize_relabel, Function.comp_def, Sum.elim_inr]
              refine ⟨fun j => ?_, fun h => hxs ((hbody xs).mp h)⟩
              simpa only [flattenTuple_finProdFinEquiv_apply] using
                realize_domain_unrank (xs j)
            · funext j
              apply unrank_injective
              rw [unrank_rank]
              funext c
              exact flattenTuple_finProdFinEquiv_apply _ (j, c))
      set cyes := (Finset.univ.filter fun xs : Fin m → Fin (I.card M) =>
        b0.Realize (Sum.elim v xs)).card
      set cno := (Finset.univ.filter fun xs : Fin m → Fin (I.card M) =>
        ¬ b0.Realize (Sum.elim v xs)).card
      have htot : cyes + cno = (I.card M) ^ m := by
        have h := Finset.card_filter_add_card_filter_not
          (s := (Finset.univ : Finset (Fin m → Fin (I.card M))))
          (p := fun xs => b0.Realize (Sum.elim v xs))
        simpa only [Finset.card_univ, Fintype.card_pi, Fintype.card_fin, Finset.prod_const,
          cyes, cno] using h
      have hcard_le : (I.card M) ^ m ≤ M.size ^ (m * k) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left (by
          rw [← I.card_eq M]
          simpa only [Fintype.card_fin] using Finset.card_le_univ (I.domainRanks M)) m
      have hrhs :
          FOMFormula.Realize (Cslib.Logic.FO.Operator.Formula.op m body args) v ↔ cno < cyes := by
        have hmaj : FOMFormula.Realize (Cslib.Logic.FO.Operator.Formula.op m body args) v ↔
            (FOMFormula.maj m b0).Realize v := by
          have : body = fun _ => b0 := funext fun i => by
            have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by
              have hlt : i.val < 1 := i.isLt
              exact Nat.lt_one_iff.mp hlt)
            rw [hi]
          have hargs : args = Fin.elim0 := funext fun i => i.elim0
          simp only [FOMFormula.maj_eq, ← this, ← hargs]
        rw [hmaj, FOMFormula.realize_maj]
        change (I.card M) ^ m < 2 * cyes ↔ cno < cyes
        omega
      rw [hrhs]
      unfold onFormulaAux
      dsimp only
      rw [FOMFormula.realize_or]
      change ((FOMFormula.alls (m * k) (FOMFormula.imp inDom ψ)).Realize vv ∨
          (FOMFormula.exs (2 * (m * k)) (
            FOMFormula.and
              ((FOMFormula.countEq (m * k) (FOMFormula.and inDom (FOMFormula.not ψ))).relabel
                (Sum.elim Sum.inl (fun j => .inr (finProdFinEquiv (0, j)))))
              (FOMFormula.and
                ((FOMFormula.countEq (m * k) (FOMFormula.and inDom ψ)).relabel
                  (Sum.elim Sum.inl (fun j => .inr (finProdFinEquiv (1, j)))))
                (FOMFormula.tupleLt (fun j => .inr (finProdFinEquiv (0, j)))
                  (fun j => .inr (finProdFinEquiv (1, j))))))).Realize vv) ↔ cno < cyes
      simp only [FOMFormula.realize_alls, FOMFormula.realize_imp, FOMFormula.realize_exs,
        FOMFormula.realize_and, FOMFormula.realize_relabel, FOMFormula.realize_tupleLt,
        Sum.elim_inr]
      have hall_iff :
          (∀ z : Fin (m * k) → Fin M.size,
            inDom.Realize (Sum.elim vv z) → ψ.Realize (Sum.elim vv z)) ↔ cno = 0 := by
        rw [← hcard_no, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        simp only [Finset.mem_univ, true_implies, FOMFormula.realize_and, FOMFormula.realize_not,
          not_and, not_not]
      rw [hall_iff]
      constructor
      · rintro (hcno0 | ⟨w, hno, hyes, hlt⟩)
        · have : 0 < (I.card M) ^ m := Nat.pow_pos hpos
          omega
        · let r0 : Fin (m * k) → Fin M.size := fun j => w (finProdFinEquiv (0, j))
          let r1 : Fin (m * k) → Fin M.size := fun j => w (finProdFinEquiv (1, j))
          have hcomp0 : Sum.elim vv w ∘ Sum.elim Sum.inl
              (fun j => Sum.inr (finProdFinEquiv (0, j))) = Sum.elim vv r0 := by
            funext x; cases x <;> rfl
          have hcomp1 : Sum.elim vv w ∘ Sum.elim Sum.inl
              (fun j => Sum.inr (finProdFinEquiv (1, j))) = Sum.elim vv r1 := by
            funext x; cases x <;> rfl
          rw [hcomp0, FOMFormula.realize_countEq M.size_pos, hcard_no] at hno
          rw [hcomp1, FOMFormula.realize_countEq M.size_pos, hcard_yes] at hyes
          change lexRank r0 < lexRank r1 at hlt
          rw [← hno, ← hyes] at hlt
          exact hlt
      · intro hlt
        by_cases hcno0 : cno = 0
        · exact Or.inl hcno0
        · right
          have hcno_lt : cno < M.size ^ (m * k) := by omega
          have hcyes_lt : cyes < M.size ^ (m * k) := by omega
          let r0 : Fin (m * k) → Fin M.size := lexEquiv.symm ⟨cno, hcno_lt⟩
          let r1 : Fin (m * k) → Fin M.size := lexEquiv.symm ⟨cyes, hcyes_lt⟩
          have hr0 : lexRank r0 = cno :=
            congrArg Fin.val (lexEquiv.apply_symm_apply ⟨cno, hcno_lt⟩)
          have hr1 : lexRank r1 = cyes :=
            congrArg Fin.val (lexEquiv.apply_symm_apply ⟨cyes, hcyes_lt⟩)
          let w : Fin (2 * (m * k)) → Fin M.size := fun idx =>
            let p := finProdFinEquiv.symm idx
            if p.1 = 0 then r0 p.2 else r1 p.2
          have hw_apply : ∀ (b : Fin 2) (j : Fin (m * k)),
              w (finProdFinEquiv (b, j)) = if b = 0 then r0 j else r1 j := fun b j => by
            simp only [w, Equiv.symm_apply_apply]
          refine ⟨w, ?_, ?_, ?_⟩
          · have hcomp0 : Sum.elim vv w ∘ Sum.elim Sum.inl
                (fun j => Sum.inr (finProdFinEquiv (0, j))) = Sum.elim vv r0 := by
              funext x; cases x with | inl j => rfl | inr j => simp [hw_apply]
            rw [hcomp0, FOMFormula.realize_countEq M.size_pos, hcard_no, hr0]
          · have hcomp1 : Sum.elim vv w ∘ Sum.elim Sum.inl
                (fun j => Sum.inr (finProdFinEquiv (1, j))) = Sum.elim vv r1 := by
              funext x; cases x with | inl j => rfl | inr j => simp [hw_apply]
            rw [hcomp1, FOMFormula.realize_countEq M.size_pos, hcard_yes, hr1]
          · have hw0 : (fun i => w (finProdFinEquiv (0, i))) = r0 := by funext i; simp [hw_apply]
            have hw1 : (fun i => w (finProdFinEquiv (1, i))) = r1 := by funext i; simp [hw_apply]
            rw [hw0, hw1, hr0, hr1]
            exact hlt

/-- Truth preservation for pulling back any FOM formula along `I` (whenever `0 < I.card M`). -/
theorem realize_onFormula [L.IsRelational] [L'.IsRelational] (I : FOMInterp L L' k)
    (M : OrderedStruct L) (hpos : 0 < I.card M) {α : Type} (φ : FOMFormula L' α)
    (v : α → Fin (I.card M)) :
    (let _ := M.input; (I.onFormula φ).Realize fun p => I.unrank M (v p.1) p.2) ↔
    (let _ := I.targetStructure M; φ.Realize v) :=
  I.realize_onFormulaAux M hpos φ rfl v

/-- Composition of two FOM interpretations `J ∘ I` (dimension `l * k`), automatically certifying
and pulling back all numeric predicates and majority quantifiers. -/
noncomputable def comp [L.IsRelational] [L'.IsRelational]
    (J : FOMInterp L' L'' l) (I : FOMInterp L L' k) : FOMInterp L L'' (l * k) where
  domain :=
    FOMFormula.and
      (FOMFormula.iAnd fun j : Fin l => I.domain.relabel fun i => finProdFinEquiv (j, i))
      ((I.onFormula J.domain).relabel finProdFinEquiv)
  rel R :=
    (I.onFormula (J.rel R)).relabel fun p => (p.1.1, finProdFinEquiv (p.1.2, p.2))

/-- Unranking of the composite interpretation `J.comp I` matches iterated unranking. -/
theorem exists_unrank_comp [L.IsRelational] [L'.IsRelational]
    (J : FOMInterp L' L'' l) (I : FOMInterp L L' k) (M : OrderedStruct L) (hpos : 0 < I.card M) :
    ∃ h : (J.comp I).card M = J.card (I.mapOfPos M hpos),
      ∀ i, (J.comp I).unrank M i =
        flattenTuple fun j => I.unrank M (J.unrank (I.mapOfPos M hpos) (Fin.cast h i) j) := by
  let _ := M.input
  have hdom : ∀ i : Fin (J.card (I.mapOfPos M hpos)),
      (J.comp I).domain.Realize
        (flattenTuple fun j => I.unrank M (J.unrank (I.mapOfPos M hpos) i j)) := by
    intro i
    simp only [comp, FOMFormula.realize_and, FOMFormula.realize_iAnd, FOMFormula.realize_relabel]
    refine ⟨fun j => ?_, ?_⟩
    · have : (flattenTuple (fun j' => I.unrank M (J.unrank (I.mapOfPos M hpos) i j')) ∘
          fun c => finProdFinEquiv (j, c)) = I.unrank M (J.unrank (I.mapOfPos M hpos) i j) := by
        funext c; exact flattenTuple_finProdFinEquiv_apply _ (j, c)
      rw [this]
      exact realize_domain_unrank _
    · have : (flattenTuple (fun j' => I.unrank M (J.unrank (I.mapOfPos M hpos) i j')) ∘
          finProdFinEquiv) = fun p => I.unrank M (J.unrank (I.mapOfPos M hpos) i p.1) p.2 := by
        funext ⟨j, c⟩; exact flattenTuple_finProdFinEquiv_apply _ (j, c)
      rw [this]
      exact (I.realize_onFormula M hpos J.domain _).mpr (realize_domain_unrank i)
  have hsurj : ∀ x : Fin (l * k) → Fin M.size, (J.comp I).domain.Realize x →
      ∃ i, flattenTuple (fun j => I.unrank M (J.unrank (I.mapOfPos M hpos) i j)) = x := by
    intro x hx
    simp only [comp, FOMFormula.realize_and, FOMFormula.realize_iAnd,
      FOMFormula.realize_relabel] at hx
    obtain ⟨hb, hJ⟩ := hx
    let r : Fin l → Fin (I.card M) := fun j => I.rank M (fun c => x (finProdFinEquiv (j, c))) (hb j)
    have hr : (x ∘ finProdFinEquiv) = fun p => I.unrank M (r p.1) p.2 := by
      funext ⟨j, c⟩
      exact (congrFun (unrank_rank (hb j)) c).symm
    rw [hr, I.realize_onFormula M hpos J.domain r] at hJ
    obtain ⟨i, hi⟩ := exists_unrank_eq (I := J) (M := I.mapOfPos M hpos) hJ
    refine ⟨i, ?_⟩
    rw [hi]
    exact (congrArg flattenTuple (funext fun j => unrank_rank (hb j))).trans
      (flattenTuple_finProdFinEquiv x)
  have hφ : StrictMono fun r : Fin (I.card M) => lexEquiv (I.unrank M r) :=
    fun _ _ h => Fin.lt_def.mpr (strictMono_lexRank_unrank h)
  have hmono : StrictMono fun i : Fin (J.card (I.mapOfPos M hpos)) =>
      lexRank (flattenTuple fun j => I.unrank M (J.unrank (I.mapOfPos M hpos) i j)) := by
    intro i i' h
    simp only [lexRank_flattenTuple]
    exact (lexRank_comp_lt_lexRank_comp_iff hφ _ _).mpr (strictMono_lexRank_unrank h)
  exact unrank_eq_of_strictMono _ hdom hsurj hmono

/-- The composite interpretation produces the iterated image structure. -/
theorem map_comp [L.IsRelational] [L'.IsRelational] [L''.IsRelational]
    (J : FOMInterp L' L'' l) (I : FOMInterp L L' k) (M : OrderedStruct L)
    (hI : 0 < I.card M) (hJ : 0 < J.card (I.mapOfPos M hI)) :
    let hJI : 0 < (J.comp I).card M := (J.exists_unrank_comp I M hI).1.symm ▸ hJ
    (J.comp I).mapOfPos M hJI = J.mapOfPos (I.mapOfPos M hI) hJ := by
  obtain ⟨hc, hu⟩ := J.exists_unrank_comp I M hI
  apply OrderedStruct.ext hc
  intro r R x
  dsimp only [mapOfPos] at x
  let _ := M.input
  change FOMFormula.Realize ((I.onFormula (J.rel R)).relabel _) _ ↔ _
  rw [FOMFormula.realize_relabel]
  have harg :
      ((fun p : Fin r × Fin (l * k) => (J.comp I).unrank M (x p.1) p.2) ∘
        fun p : (Fin r × Fin l) × Fin k => (p.1.1, finProdFinEquiv (p.1.2, p.2))) =
      fun p : (Fin r × Fin l) × Fin k =>
        I.unrank M (J.unrank (I.mapOfPos M hI) (Fin.cast hc (x p.1.1)) p.1.2) p.2 := by
    funext ⟨⟨a, j⟩, c⟩
    simp only [Function.comp_apply, hu, flattenTuple_finProdFinEquiv_apply]
  rw [harg]
  let v' : Fin r × Fin l → Fin (I.card M) := fun p =>
    J.unrank (I.mapOfPos M hI) (Fin.cast hc (x p.1)) p.2
  exact I.realize_onFormula M hI (J.rel R) v'

/-- Identity `1`-dimensional FOM interpretation. -/
@[expose] def id (L : FirstOrder.Language) : FOMInterp L L 1 where
  domain := .top
  rel R := FOMFormula.inputRel R fun i => (i, 0)

theorem map_id [L.IsRelational] (M : OrderedStruct L) :
    ∃ h : 0 < (FOMInterp.id L).card M, (FOMInterp.id L).mapOfPos M h = M := by
  have hu : ∃ h : (FOMInterp.id L).card M = M.size,
      ∀ i, (FOMInterp.id L).unrank M i = fun _ => Fin.cast h i :=
    unrank_eq_of_strictMono (fun i _ => i)
      (fun _ => by let _ := M.input; simp [FOMInterp.id])
      (fun x _ => ⟨x 0, funext fun i => congrArg x (Subsingleton.elim 0 i)⟩)
      (fun _ _ h => by simpa [lexRank_apply] using h)
  obtain ⟨hc, hunrank⟩ := hu
  refine ⟨hc.symm ▸ M.size_pos, OrderedStruct.ext hc fun R x => ?_⟩
  dsimp only [mapOfPos] at x
  let _ := M.input
  change (FOMFormula.inputRel R _).Realize _ ↔ _
  rw [FOMFormula.realize_inputRel]
  refine iff_of_eq (congrArg (RelMap R) (funext fun i => ?_))
  rw [hunrank]
  rfl

/-- Make any `FOMInterp` total/admissible by falling back to the single zero tuple whenever the
original domain is empty (leaving all non-empty images completely unchanged). -/
@[expose] noncomputable def makeAdmissible (I : FOMInterp L L' k) : FOMInterp L L' k where
  domain := FOMFormula.or I.domain
    (FOMFormula.and (FOMFormula.not (FOMFormula.exs k (I.domain.relabel Sum.inr)))
      (FOMFormula.iAnd fun i : Fin k => FOMFormula.isZero i))
  rel := I.rel

theorem makeAdmissible_admissible (I : FOMInterp L L' k) : I.makeAdmissible.Admissible := by
  intro M
  let _ := M.input
  by_cases h : ∃ x : Fin k → Fin M.size, I.domain.Realize x
  · obtain ⟨x, hx⟩ := h
    have hmem : lexEquiv x ∈ I.makeAdmissible.domainRanks M := by
      rw [mem_domainRanks]
      change I.makeAdmissible.domain.Realize (lexEquiv.symm (lexEquiv x))
      simp only [makeAdmissible, FOMFormula.realize_or, Equiv.symm_apply_apply]
      exact Or.inl hx
    exact Finset.card_pos.mpr ⟨lexEquiv x, hmem⟩
  · let z : Fin k → Fin M.size := fun _ => ⟨0, M.size_pos⟩
    have hmem : lexEquiv z ∈ I.makeAdmissible.domainRanks M := by
      rw [mem_domainRanks]
      change I.makeAdmissible.domain.Realize (lexEquiv.symm (lexEquiv z))
      simp only [makeAdmissible, FOMFormula.realize_or, FOMFormula.realize_and,
        FOMFormula.realize_not, FOMFormula.realize_exs, FOMFormula.realize_relabel,
        FOMFormula.realize_iAnd, FOMFormula.realize_isZero, Equiv.symm_apply_apply]
      exact Or.inr ⟨h, fun _ => rfl⟩
    exact Finset.card_pos.mpr ⟨lexEquiv z, hmem⟩

theorem map_makeAdmissible_eq [L'.IsRelational] (I : FOMInterp L L' k) (M : OrderedStruct L)
    (hpos : 0 < I.card M) :
    I.makeAdmissible.map I.makeAdmissible_admissible M = I.mapOfPos M hpos := by
  let _ := M.input
  have hex : ∃ x : Fin k → Fin M.size, I.domain.Realize x :=
    ⟨I.unrank M ⟨0, hpos⟩, realize_domain_unrank _⟩
  have hdom : ∀ x : Fin k → Fin M.size, I.makeAdmissible.domain.Realize x ↔ I.domain.Realize x := by
    intro x
    simp only [makeAdmissible, FOMFormula.realize_or, FOMFormula.realize_and,
      FOMFormula.realize_not, FOMFormula.realize_exs, FOMFormula.realize_relabel]
    tauto
  have hranks : I.makeAdmissible.domainRanks M = I.domainRanks M := by
    ext r
    simp only [mem_domainRanks, hdom]
  have hc : I.makeAdmissible.card M = I.card M := by
    rw [← I.makeAdmissible.card_eq M, ← I.card_eq M, hranks]
  apply OrderedStruct.ext hc
  intro r R x
  dsimp only [map, mapOfPos] at x
  have hu : ∀ i : Fin (I.makeAdmissible.card M),
      I.makeAdmissible.unrank M i = I.unrank M (Fin.cast hc i) := by
    intro i
    apply lexEquiv.injective
    rw [lexEquiv_unrank, lexEquiv_unrank]
    have h1 := Finset.orderEmbOfFin_unique (s := I.domainRanks M) (I.card_eq M)
      (fun j => by
        rw [← hranks]
        exact Finset.orderEmbOfFin_mem (I.makeAdmissible.domainRanks M)
          (I.makeAdmissible.card_eq M) (Fin.cast hc.symm j))
      ((Finset.orderEmbOfFin (I.makeAdmissible.domainRanks M)
        (I.makeAdmissible.card_eq M)).strictMono.comp (Fin.cast_strictMono hc.symm))
    have h2 := congrFun h1 (Fin.cast hc i)
    simpa only [Function.comp_apply, Fin.cast_cast, Fin.cast_eq_self] using h2
  change (I.rel R).Realize (fun p => I.makeAdmissible.unrank M (x p.1) p.2) ↔
    (I.rel R).Realize (fun p => I.unrank M (Fin.cast hc (x p.1)) p.2)
  simp_rw [hu]

end FOMInterp

/-- A function `f` on ordered structures satisfying precondition `P` is **FOM-computable** if there
exists a `k`-dimensional admissible FOM interpretation `I` such that `I.map hI M = f M hM` for all
`M` satisfying `P M` (Section 2.4). -/
@[expose] def FOMComputableOn {L L' : FirstOrder.Language} [L'.IsRelational]
    (P : OrderedStruct L → Prop) (f : ∀ M, P M → OrderedStruct L') : Prop :=
  ∃ (k : ℕ) (I : FOMInterp L L' k) (hI : I.Admissible), ∀ M (hM : P M), I.map hI M = f M hM

/-- A total function `f : OrderedStruct L → OrderedStruct L'` is **FOM-computable**. -/
@[expose] def FOMComputable {L L' : FirstOrder.Language} [L'.IsRelational]
    (f : OrderedStruct L → OrderedStruct L') : Prop :=
  FOMComputableOn (fun _ => True) (fun M _ => f M)

/-- Construct `FOMComputableOn` from an `FOMInterp` that is non-empty on all valid inputs. -/
theorem FOMComputableOn.of_interp {L L' : FirstOrder.Language} [L'.IsRelational]
    {P : OrderedStruct L → Prop} {f : ∀ M, P M → OrderedStruct L'}
    {k : ℕ} (I : FOMInterp L L' k)
    (hpos : ∀ M, P M → 0 < I.card M)
    (heq : ∀ M (hM : P M), I.mapOfPos M (hpos M hM) = f M hM) :
    FOMComputableOn P f :=
  ⟨k, I.makeAdmissible, I.makeAdmissible_admissible, fun M hM =>
    (I.map_makeAdmissible_eq M (hpos M hM)).trans (heq M hM)⟩

/-- Identity is FOM-computable. -/
theorem FOMComputableOn.id {L : FirstOrder.Language} [L.IsRelational]
    (P : OrderedStruct L → Prop) : FOMComputableOn P (fun M _ => M) := by
  refine FOMComputableOn.of_interp (FOMInterp.id L) (fun M _ => (FOMInterp.map_id M).1) ?_
  intro M _
  exact (FOMInterp.map_id M).2

/-- **Composition of FOM-computable functions**: if `f` is FOM-computable on `P` landing in `Q` and
`g` is FOM-computable on `Q`, then `g ∘ f` is FOM-computable on `P`. -/
theorem FOMComputableOn.comp {L L' L'' : FirstOrder.Language}
    [L.IsRelational] [L'.IsRelational] [L''.IsRelational]
    {P : OrderedStruct L → Prop} {Q : OrderedStruct L' → Prop}
    {f : ∀ M, P M → OrderedStruct L'} {g : ∀ N, Q N → OrderedStruct L''}
    (hf : FOMComputableOn P f) (hPQ : ∀ M (hM : P M), Q (f M hM))
    (hg : FOMComputableOn Q g) :
    FOMComputableOn P (fun M hM => g (f M hM) (hPQ M hM)) := by
  obtain ⟨k, I, hI, hfI⟩ := hf
  obtain ⟨l, J, hJ, hgJ⟩ := hg
  refine FOMComputableOn.of_interp (J.comp I) (fun M _ => ?_) (fun M hM => ?_)
  · have h1 := hI M
    have h2 := hJ (I.map hI M)
    exact (J.exists_unrank_comp I M h1).1.symm ▸ h2
  · have h := J.map_comp I M (hI M) (hJ (I.map hI M))
    dsimp only at h
    exact h.trans (by
      have hfm : I.mapOfPos M (hI M) = f M hM := hfI M hM
      have hgm := hgJ (f M hM) (hPQ M hM)
      simpa only [FOMInterp.map, hfm] using hgm)

end Papers.arxiv_1704_08705
