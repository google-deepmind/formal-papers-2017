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

public import Papers.arxiv_1704_08705.TermTokens
public import Papers.arxiv_1704_08705.ECFollow
public import Papers.arxiv_1704_08705.FOMToTC0
import Mathlib.Tactic.Linarith

/-!
# Fixed-Width Binary Encoding of Finite-Alphabet Words and DLOGTIME-Uniform `TC⁰` Lift

Provides a canonical fixed-width binary encoding `encodeWordBits A w` of any non-empty word `w`
over a finite alphabet `A`, a 1-dimensional FOM decoding interpretation `decodeWordBitsInterp A`
recovering `listWordOrderedStruct w hw` from `wordStructOfFun _ (encodeWordBits A w)`, and a
generic lift (`FOMComputableOn.toUniformTC0StructTransform`) compiling any FOM-computable
transformation on `wordLanguage A` into explicit DLOGTIME-uniform `TC⁰` circuit families
(`UniformTC0MultiFamily`) via `FOMToTC0`.
-/

public section

namespace Papers.arxiv_1704_08705

open FirstOrder Language Structure
open Cslib.Logic.WordMSO (wordLanguage WordRel wordStructure)
open Cslib.Logic.FO.Ordered (lexRank lexRank_apply)

section BinaryWordFOM

/-- Fixed bit width `≥ 2` used to encode symbols of a finite alphabet `A` as binary blocks. -/
@[expose] def wordBitWidth (A : Type*) [Fintype A] : ℕ :=
  max 2 (bitWidth (Fintype.card A))

theorem two_le_wordBitWidth (A : Type*) [Fintype A] : 2 ≤ wordBitWidth A :=
  le_max_left _ _

theorem wordBitWidth_pos (A : Type*) [Fintype A] : 0 < wordBitWidth A :=
  lt_of_lt_of_le (by decide) (two_le_wordBitWidth A)

theorem lt_two_pow_wordBitWidth {A : Type*} [Fintype A] (a : A) :
    (Fintype.equivFin A a).val < 2 ^ wordBitWidth A := by
  by_cases hc : Fintype.card A ≤ 1
  · have hlt : (Fintype.equivFin A a).val < 1 := lt_of_lt_of_le (Fintype.equivFin A a).isLt hc
    have hpow : 1 ≤ 2 ^ wordBitWidth A := Nat.one_le_pow _ _ (by decide)
    omega
  · have h2 : 2 ≤ Fintype.card A := by omega
    calc (Fintype.equivFin A a).val
        < Fintype.card A := (Fintype.equivFin A a).isLt
      _ ≤ 2 ^ bitWidth (Fintype.card A) := le_two_pow_bitWidth h2
      _ ≤ 2 ^ wordBitWidth A := Nat.pow_le_pow_right (by decide) (le_max_right _ _)

/-- Fixed-width binary encoding of a word `w : List A` as a Boolean string of length
`w.length * wordBitWidth A`. -/
@[expose] noncomputable def encodeWordBits (A : Type*) [Fintype A] (w : List A) :
    Fin (w.length * wordBitWidth A) → Bool := fun i =>
  let q : Fin w.length := ⟨i.val / wordBitWidth A,
    (Nat.div_lt_iff_lt_mul (wordBitWidth_pos A)).mpr i.isLt⟩
  (Fintype.equivFin A (w.get q)).val.testBit (i.val % wordBitWidth A)

/-- Wrap a non-empty Boolean input string `x : Fin n → Bool` as an `OrderedStruct`. -/
@[expose] def boolWordOrderedStruct {n : ℕ} (hn : 0 < n) (x : Fin n → Bool) :
    OrderedStruct (wordLanguage Bool) where
  size := n
  size_pos := hn
  input := wordStructOfFun n x

/-- 1-dimensional FOM interpretation decoding a fixed-width binary-encoded word over `A` back into
`listWordOrderedStruct w hw`. -/
noncomputable def decodeWordBitsInterp (A : Type*) [Fintype A] :
    FOMInterp (wordLanguage Bool) (wordLanguage A) 1 where
  domain := FOMFormula.ex (tupleMulConstL (L := wordLanguage Bool) 1 (wordBitWidth A)
    (fun _ => none) (fun _ => some 0))
  rel {r} R := match r, R with
    | _, .lt => FOMFormula.lt (0, 0) (1, 0)
    | _, .letter a =>
        FOMFormula.iAnd fun b : Fin (wordBitWidth A) =>
          FOMFormula.ex (FOMFormula.and
            (tupleAddConstL (L := wordLanguage Bool) 1 b.val
              (fun _ => some (0, 0)) (fun _ => none))
            (FOMFormula.inputRel (L := wordLanguage Bool)
              (WordRel.letter ((Fintype.equivFin A a).val.testBit b.val)) fun _ => none))

private theorem lexRank_fin1 {n : ℕ} (x : Fin 1 → Fin n) : lexRank x = (x 0).val := by
  simp [lexRank_apply]

theorem decodeWordBitsInterp_map (A : Type*) [Fintype A] (w : List A) (hw : 0 < w.length) :
    let hn : 0 < w.length * wordBitWidth A := Nat.mul_pos hw (wordBitWidth_pos A)
    let M := boolWordOrderedStruct hn (encodeWordBits A w)
    ∃ hpos : 0 < (decodeWordBitsInterp A).card M,
      (decodeWordBitsInterp A).mapOfPos M hpos = listWordOrderedStruct w hw := by
  intro hn M
  let _ : (wordLanguage Bool).Structure (Fin M.size) := M.input
  have hBpos : 0 < wordBitWidth A := wordBitWidth_pos A
  have hdom : ∀ x : Fin 1 → Fin M.size,
      (decodeWordBitsInterp A).domain.Realize x ↔
        ∃ q : Fin w.length, (x 0).val = q.val * wordBitWidth A := by
    intro x
    simp only [decodeWordBitsInterp, FOMFormula.realize_ex, realize_tupleMulConstL M.size_pos,
      lexRank_fin1, Option.elim_none, Option.elim_some]
    constructor
    · rintro ⟨q, hq⟩
      have hqlt : q.val < w.length := by
        have hlt : (x 0).val < w.length * wordBitWidth A := (x 0).isLt
        rw [hq, mul_comm] at hlt
        exact (Nat.mul_lt_mul_right hBpos).mp hlt
      exact ⟨⟨q.val, hqlt⟩, by rw [hq, mul_comm]⟩
    · rintro ⟨q, hq⟩
      have hqlt : q.val < M.size :=
        lt_of_lt_of_le q.isLt (Nat.le_mul_of_pos_right _ hBpos)
      exact ⟨⟨q.val, hqlt⟩, by dsimp; rw [hq, mul_comm]⟩
  obtain ⟨hc, hunr⟩ := FOMInterp.unrank_eq_of_strictMono (I := decodeWordBitsInterp A) (M := M)
    (fun q : Fin w.length => fun _ : Fin 1 =>
      (⟨q.val * wordBitWidth A, Nat.mul_lt_mul_of_pos_right q.isLt hBpos⟩ : Fin M.size))
    (fun q => (hdom _).mpr ⟨q, rfl⟩)
    (fun x hx => by
      obtain ⟨q, hq⟩ := (hdom x).mp hx
      refine ⟨q, funext fun j => ?_⟩
      rw [Subsingleton.elim j 0]; exact Fin.ext hq.symm)
    (fun q₁ q₂ hlt => by
      dsimp only
      rw [lexRank_fin1, lexRank_fin1]
      exact Nat.mul_lt_mul_of_pos_right hlt hBpos)
  have hc' : (decodeWordBitsInterp A).card M = w.length := hc
  refine ⟨hc'.symm ▸ hw, OrderedStruct.ext hc' fun {r} R x => ?_⟩
  let x' : Fin r → Fin w.length := fun p => Fin.cast hc' (x p)
  let env : Fin r × Fin 1 → Fin M.size :=
    fun p => (decodeWordBitsInterp A).unrank M (x p.1) p.2
  have hux : ∀ p : Fin r, (env (p, 0)).val = (x' p).val * wordBitWidth A := fun p =>
    congrArg Fin.val (congrFun (hunr (x p)) 0)
  cases R with
  | lt =>
      have hrhs : @RelMap (wordLanguage A) (Fin w.length) (listWordOrderedStruct w hw).input 2
          WordRel.lt (Fin.cast hc' ∘ x) ↔ (x' 0).val < (x' 1).val :=
        wordStructure.relMap_ltSymb w (Fin.cast hc' ∘ x)
      refine Iff.trans ?_ hrhs.symm
      have hlhs : @RelMap (wordLanguage A) (Fin ((decodeWordBitsInterp A).card M))
          ((decodeWordBitsInterp A).targetStructure M) 2 WordRel.lt x ↔
          (env (0, 0)).val < (env (1, 0)).val := by
        change (FOMFormula.lt (L := wordLanguage Bool) (0, 0) (1, 0)).Realize env ↔ _
        rw [FOMFormula.realize_lt]; rfl
      refine hlhs.trans ?_
      rw [hux 0, hux 1]
      exact Nat.mul_lt_mul_right hBpos
  | letter a =>
      have hrhs : @RelMap (wordLanguage A) (Fin w.length) (listWordOrderedStruct w hw).input 1
          (WordRel.letter a) (Fin.cast hc' ∘ x) ↔ w.get (x' 0) = a :=
        wordStructure.relMap_letterSymb w a (Fin.cast hc' ∘ x)
      refine Iff.trans ?_ hrhs.symm
      change ((decodeWordBitsInterp A).rel (WordRel.letter a)).Realize env ↔ w.get (x' 0) = a
      simp only [decodeWordBitsInterp, FOMFormula.realize_iAnd, FOMFormula.realize_ex,
        FOMFormula.realize_and, realize_tupleAddConstL, lexRank_fin1, Option.elim_some,
        Option.elim_none, hux 0]
      constructor
      · intro hall
        apply (Fintype.equivFin A).injective
        apply Fin.ext
        refine Nat.eq_of_testBit_eq fun k => ?_
        by_cases hk : k < wordBitWidth A
        · obtain ⟨z, hz, hbit⟩ := hall ⟨k, hk⟩
          have hbit' : encodeWordBits A w z = (Fintype.equivFin A a).val.testBit k :=
            (FOMFormula.realize_inputRel (L := wordLanguage Bool)
              (WordRel.letter ((Fintype.equivFin A a).val.testBit k)) _ _).mp hbit
          have hdiv : z.val / wordBitWidth A = (x' 0).val := by
            rw [hz, mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt hk, add_zero]
          have hmod : z.val % wordBitWidth A = k := by
            rw [hz, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
          unfold encodeWordBits at hbit'
          dsimp only at hbit'
          have hqeq : (⟨z.val / wordBitWidth A,
              (Nat.div_lt_iff_lt_mul hBpos).mpr z.isLt⟩ : Fin w.length) = x' 0 :=
            Fin.ext hdiv
          rw [hqeq, hmod] at hbit'
          exact hbit'
        · have h1 : (Fintype.equivFin A (w.get (x' 0))).val.testBit k = false :=
            Nat.testBit_lt_two_pow ((lt_two_pow_wordBitWidth (w.get (x' 0))).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
          have h2 : (Fintype.equivFin A a).val.testBit k = false :=
            Nat.testBit_lt_two_pow ((lt_two_pow_wordBitWidth a).trans_le
              (Nat.pow_le_pow_right (by decide) (by omega)))
          rw [h1, h2]
      · intro heq b
        have hzlt : (x' 0).val * wordBitWidth A + b.val < w.length * wordBitWidth A := by
          have h1 : ((x' 0).val + 1) * wordBitWidth A ≤ w.length * wordBitWidth A :=
            Nat.mul_le_mul_right _ (x' 0).isLt
          rw [Nat.add_mul, one_mul] at h1
          have := b.isLt; omega
        refine ⟨⟨(x' 0).val * wordBitWidth A + b.val, hzlt⟩, rfl, ?_⟩
        refine (FOMFormula.realize_inputRel (L := wordLanguage Bool)
          (WordRel.letter ((Fintype.equivFin A a).val.testBit b.val)) _ _).mpr ?_
        change encodeWordBits A w ⟨(x' 0).val * wordBitWidth A + b.val, hzlt⟩ =
          (Fintype.equivFin A a).val.testBit b.val
        unfold encodeWordBits
        dsimp only
        have hdiv : ((x' 0).val * wordBitWidth A + b.val) / wordBitWidth A = (x' 0).val := by
          rw [mul_comm, Nat.mul_add_div hBpos, Nat.div_eq_of_lt b.isLt, add_zero]
        have hmod : ((x' 0).val * wordBitWidth A + b.val) % wordBitWidth A = b.val := by
          rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt b.isLt]
        have hqeq : (⟨((x' 0).val * wordBitWidth A + b.val) / wordBitWidth A,
            (Nat.div_lt_iff_lt_mul hBpos).mpr hzlt⟩ : Fin w.length) = x' 0 := Fin.ext hdiv
        rw [hqeq, hmod, heq]

/-- DLOGTIME-uniform `TC⁰` computability of a structure transformation on fixed-width
binary-encoded non-empty words over a finite alphabet `A`: a `dim`-dimensional interpretation `I`
realizing `f`, together with explicit `UniformTC0MultiFamily` circuits computing `I.domain` and
every target relation `I.rel R`. -/
structure UniformTC0StructTransform (A : Type*) [Fintype A] (L' : FirstOrder.Language)
    [L'.IsRelational] (P : List A → Prop) (f : ∀ w, 0 < w.length → P w → OrderedStruct L') where
  /-- Tuple dimension of the interpretation. -/
  dim : ℕ
  /-- Underlying interpretation from binary words to `L'`-structures. -/
  interp : FOMInterp (wordLanguage Bool) L' dim
  /-- Non-emptiness of the interpreted domain on valid inputs. -/
  card_pos : ∀ w (hw : 0 < w.length) (_hP : P w),
    0 < interp.card (boolWordOrderedStruct (Nat.mul_pos hw (wordBitWidth_pos A))
      (encodeWordBits A w))
  /-- Exact semantic agreement with `f`. -/
  map_eq : ∀ w (hw : 0 < w.length) (hP : P w),
    interp.mapOfPos (boolWordOrderedStruct (Nat.mul_pos hw (wordBitWidth_pos A))
      (encodeWordBits A w)) (card_pos w hw hP) = f w hw hP
  /-- DLOGTIME-uniform `TC⁰` circuit family deciding the domain predicate. -/
  domCircuit : UniformTC0MultiFamily dim (fun n _ x v =>
    let _ := wordStructOfFun n x
    interp.domain.Realize v)
  /-- DLOGTIME-uniform `TC⁰` circuit family deciding each target relation `R`. -/
  relCircuit : ∀ {r : ℕ} (R : L'.Relations r),
    UniformTC0MultiFamily (r * dim) (fun n _ x v =>
      let _ := wordStructOfFun n x
      (interp.rel R).Realize (fun p => v (finProdFinEquiv p)))

/-- Any `FOMComputableOn` transformation from `wordLanguage A` to a relational language `L'`
automatically yields an explicit DLOGTIME-uniform `TC⁰` structure transformation on
binary-encoded words (via `decodeWordBitsInterp` and `UniformTC0MultiFamily.ofFOMFormula`). -/
theorem FOMComputableOn.toUniformTC0StructTransform {A : Type*} [Fintype A]
    {L' : FirstOrder.Language} [L'.IsRelational]
    {Q : OrderedStruct (wordLanguage A) → Prop} {g : ∀ M, Q M → OrderedStruct L'}
    (hg : FOMComputableOn Q g)
    {P : List A → Prop} {f : ∀ w, 0 < w.length → P w → OrderedStruct L'}
    (hPQ : ∀ w (hw : 0 < w.length), P w → Q (listWordOrderedStruct w hw))
    (hfg : ∀ w (hw : 0 < w.length) (hP : P w),
      g (listWordOrderedStruct w hw) (hPQ w hw hP) = f w hw hP) :
    Nonempty (UniformTC0StructTransform A L' P f) := by
  obtain ⟨d, I, hIpos, hImap⟩ := hg
  let J : FOMInterp (wordLanguage Bool) L' (d * 1) := I.comp (decodeWordBitsInterp A)
  have hpos : ∀ w (hw : 0 < w.length) (_hP : P w),
      0 < J.card (boolWordOrderedStruct (Nat.mul_pos hw (wordBitWidth_pos A))
        (encodeWordBits A w)) := by
    intro w hw hP
    obtain ⟨hp1, hm1⟩ := decodeWordBitsInterp_map A w hw
    have hcard := (I.exists_unrank_comp (decodeWordBitsInterp A) _ hp1).1
    rw [hcard, hm1]
    exact hIpos (listWordOrderedStruct w hw)
  have hmap : ∀ w (hw : 0 < w.length) (hP : P w),
      J.mapOfPos (boolWordOrderedStruct (Nat.mul_pos hw (wordBitWidth_pos A))
        (encodeWordBits A w)) (hpos w hw hP) = f w hw hP := by
    intro w hw hP
    obtain ⟨hp1, hm1⟩ := decodeWordBitsInterp_map A w hw
    have hp2 : 0 < I.card ((decodeWordBitsInterp A).mapOfPos _ hp1) := by
      rw [hm1]; exact hIpos _
    have hmc := I.map_comp (decodeWordBitsInterp A) _ hp1 hp2
    have hcast : ∀ {M₁ M₂ : OrderedStruct (wordLanguage A)} (h : M₁ = M₂)
        (h1 : 0 < I.card M₁) (h2 : 0 < I.card M₂),
        I.mapOfPos M₁ h1 = I.mapOfPos M₂ h2 := by rintro _ _ rfl _ _; rfl
    exact hmc.trans ((hcast hm1 hp2 (hIpos _)).trans
      ((hImap _ (hPQ w hw hP)).trans (hfg w hw hP)))
  refine ⟨{
    dim := d * 1
    interp := J
    card_pos := hpos
    map_eq := hmap
    domCircuit := UniformTC0MultiFamily.ofFOMFormula J.domain
    relCircuit := fun {r} R =>
      let F := UniformTC0MultiFamily.ofFOMFormula ((J.rel R).relabel finProdFinEquiv)
      { F with
        computes := fun n hn x v => (F.computes n hn x v).trans (by
          let _ := wordStructOfFun n x
          rw [FOMFormula.realize_relabel]
          rfl) } }⟩

end BinaryWordFOM

end Papers.arxiv_1704_08705
