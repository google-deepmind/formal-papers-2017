module

public import Papers.arxiv_1704_08136.AlgorithmEncoding

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Complexity Witnesses for Sudoku Rectangle Completion

Deterministic polynomial-time (`Computability.ComputableInPolyTime`) witnesses on `Turing.FinTM2`
for the Sudoku rectangle decision procedure `decideSudokuRect` and completion solver
`completeSudokuRect` defined in `Papers.arxiv_1704_08136.AlgorithmEncoding`.

## Main declarations

- `Papers.arxiv_1704_08136.computableInPolyTime_decideSudokuRect`: `FinTM2` polynomial-time
  witness for `decideSudokuRect` under `encodeSudokuRect` and `encodeBool`.
- `Papers.arxiv_1704_08136.computableInPolyTime_completeSudokuRect`: `FinTM2` polynomial-time
  witness for `completeSudokuRect` under `encodeSudokuRect` and `encodeSudokuCompletion`.

## Source correspondence

Corresponds to Section 4 (Theorem 4) of `main.tex` (`arXiv:1704.08136v1`), certifying
polynomial-time computability on `Turing.FinTM2` for the decision and completion algorithms.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Computability

section Complexity

private abbrev eList : List Bool → List Bool := id
private abbrev ePair : ℕ × List Bool → List (Unit ⊕ Bool) := encodeProdList unaryUnit eList
private abbrev RowBlkArg := ((ℕ × ℕ) × ℕ) × List Bool
private abbrev eRowBlk :=
  encodeProdList (encodeProdList (encodeProdList unaryUnit unaryUnit) unaryUnit) eList

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) :=
  computableInPolyTime_const ea eb b

private lemma plift {α β γ αΓ βΓ γΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α → γ}
    (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eb) ec (fun p ↦ f p.1) :=
  pfst.comp hf

private lemma plift2 {α β₁ β₂ γ αΓ β₁Γ β₂Γ γΓ : Type} [Finite αΓ] [Finite β₁Γ] [Finite β₂Γ]
    {ea : α → List αΓ} {eb₁ : β₁ → List β₁Γ} {eb₂ : β₂ → List β₂Γ} {ec : γ → List γΓ}
    {f : α → γ} (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea eb₁) eb₂) ec (fun p ↦ f p.1.1) := by
  let _ := Fintype.ofFinite αΓ; let _ := Fintype.ofFinite β₁Γ
  let _ : Finite (αΓ ⊕ β₁Γ) := Finite.of_fintype _
  exact pfst.comp (pfst.comp hf)

private lemma pliftE {α αΓ γ γΓ : Type} [Finite αΓ] {ea : α → List αΓ} {ec : γ → List γΓ}
    {f : α → γ} (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea eList) ec (fun p ↦ f p.1) :=
  plift hf

private lemma plift1U {α αΓ γ γΓ : Type} [Finite αΓ] {ea : α → List αΓ} {ec : γ → List γΓ}
    {f : α → γ} (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList ea unaryUnit) ec (fun p ↦ f p.1) :=
  plift hf

private lemma plift2U {α αΓ γ γΓ : Type} [Finite αΓ] {ea : α → List αΓ} {ec : γ → List γΓ}
    {f : α → γ} (hf : ComputableInPolyTime ea ec f) :
    ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit) ec
      (fun p ↦ f p.1.1) :=
  plift2 hf

private lemma cip_transfer {α α' β β' αΓ βΓ : Type}
    {ea : α → List αΓ} {ea' : α' → List αΓ} {eb : β → List βΓ} {eb' : β' → List βΓ}
    {f : α → β} {g : α' → β'} {h : α → α'}
    (hg : ComputableInPolyTime ea' eb' g) (hin : ∀ x, ea x = ea' (h x))
    (hout : ∀ x, eb (f x) = eb' (g (h x))) : ComputableInPolyTime ea eb f := by
  rcases computableInPolyTime_iff.mp hg with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa [hin a, hout a] using M.outputsFun (h a) }⟩

private lemma cip_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma cip_sub {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x - g x) :=
  (hf.prodMk hg).comp computableInPolyTime_sub_unary

private lemma cip_mul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma cip_div {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x / g x) :=
  (hf.prodMk hg).comp computableInPolyTime_div_unary

private lemma cip_mod {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x % g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mod_unary

private lemma cip_lt {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x < g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_lt_unary

private lemma cip_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma cip_getD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea eList L) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma cip_get3D {α αΓ : Type} {ea : α → List αΓ} {n i j s : α → ℕ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea eList L) (hn : ComputableInPolyTime ea unaryUnit n)
    (hi : ComputableInPolyTime ea unaryUnit i) (hj : ComputableInPolyTime ea unaryUnit j)
    (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ (L x).getD ((i x * n x + j x) * n x + s x) false) :=
  cip_getD hL (cip_add (cip_mul (cip_add (cip_mul hi hn) hj) hn) hs)

private lemma cip_append {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea eList f) (hg : ComputableInPolyTime ea eList g) :
    ComputableInPolyTime ea eList (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma cip_cons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {L : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b) (hL : ComputableInPolyTime ea eList L) :
    ComputableInPolyTime ea eList (fun x ↦ b x :: L x) :=
  (hb.prodMk hL).comp computableInPolyTime_list_cons

private lemma cip_rectNumRows {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k : α → ℕ} {grid : α → List Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hgrid : ComputableInPolyTime ea eList grid) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ rectNumRows (k x) (grid x)) := by
  let _ := Fintype.ofFinite αΓ
  let _ : Finite (αΓ ⊕ Unit) := Finite.of_fintype _
  let _ : Finite ((αΓ ⊕ Unit) ⊕ Unit) := Finite.of_fintype _
  have hn := cip_mul hk hk
  have hn1 := plift1U hn
  have hinner := cip_get3D (plift2U hgrid) (plift1U hn1) (plift1U psnd) (pconst 0) psnd
  exact (hn.count_lt (hn1.exists_lt hinner)).of_eq fun _ ↦ rfl

private lemma cip_isAvailBlk {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k l r b s : α → ℕ} {grid : α → List Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hgrid : ComputableInPolyTime ea eList grid)
    (hl : ComputableInPolyTime ea unaryUnit l) (hr : ComputableInPolyTime ea unaryUnit r)
    (hb : ComputableInPolyTime ea unaryUnit b) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ isAvailBlk (k x) (grid x) (l x) (r x) (b x) (s x)) := by
  let _ := Fintype.ofFinite αΓ
  let _ : Finite (αΓ ⊕ Unit) := Finite.of_fintype _
  let _ : Finite ((αΓ ⊕ Unit) ⊕ Unit) := Finite.of_fintype _
  have hk2 := plift2U hk
  have hn2 := cip_mul hk2 hk2
  have hrow := cip_add (cip_mul (plift2U hl) hk2) (plift1U psnd)
  have hcol := cip_add (cip_mul (plift2U hb) hk2) psnd
  have hget := cip_get3D (plift2U hgrid) hn2 hrow hcol (plift2U hs)
  exact (hr.exists_lt ((plift1U hk).exists_lt hget)).not.of_eq fun _ ↦ rfl

private lemma cip_availBlkRank {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k l r b s : α → ℕ} {grid : α → List Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hgrid : ComputableInPolyTime ea eList grid)
    (hl : ComputableInPolyTime ea unaryUnit l) (hr : ComputableInPolyTime ea unaryUnit r)
    (hb : ComputableInPolyTime ea unaryUnit b) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea unaryUnit
      (fun x ↦ availBlkRank (k x) (grid x) (l x) (r x) (b x) (s x)) := by
  let _ := Fintype.ofFinite αΓ
  let _ : Finite (αΓ ⊕ Unit) := Finite.of_fintype _
  exact (hs.count_lt (cip_isAvailBlk (plift1U hk) (plift1U hgrid) (plift1U hl) (plift1U hr)
    (plift1U hb) psnd)).of_eq fun _ ↦ rfl

private lemma cip_notInCol {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k c s : α → ℕ} {grid : α → List Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hgrid : ComputableInPolyTime ea eList grid)
    (hc : ComputableInPolyTime ea unaryUnit c) (hs : ComputableInPolyTime ea unaryUnit s) :
    ComputableInPolyTime ea encodeBool (fun x ↦ notInCol (k x) (grid x) (c x) (s x)) := by
  let _ := Fintype.ofFinite αΓ
  let _ : Finite (αΓ ⊕ Unit) := Finite.of_fintype _
  have hn := cip_mul hk hk
  exact (hn.exists_lt (cip_get3D (plift1U hgrid) (plift1U hn) psnd (plift1U hc)
    (plift1U hs))).not.of_eq fun _ ↦ rfl

private lemma cip_stage1Adj {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k l r b : α → ℕ} {grid : α → List Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hgrid : ComputableInPolyTime ea eList grid)
    (hl : ComputableInPolyTime ea unaryUnit l) (hr : ComputableInPolyTime ea unaryUnit r)
    (hb : ComputableInPolyTime ea unaryUnit b) :
    ComputableInPolyTime ea eList (fun x ↦ stage1Adj (k x) (grid x) (l x) (r x) (b x)) := by
  let _ := Fintype.ofFinite αΓ
  let _ : Finite (αΓ ⊕ Unit) := Finite.of_fintype _
  let _ : Finite ((αΓ ⊕ Unit) ⊕ Unit) := Finite.of_fintype _
  have hd := cip_sub hk hr
  have hN1 := cip_mul hk hd
  have hk1 := plift1U hk
  have hn1 := cip_mul hk1 hk1
  have hN1_1 := plift1U hN1
  have hj1 := cip_div (cip_div psnd hN1_1) (plift1U hd)
  have hv1 := cip_mod psnd hN1_1
  have hk2 := plift1U hk1; have hg2 := plift2U hgrid
  have hl2 := plift2U hl; have hr2 := plift2U hr; have hb2 := plift2U hb
  have havail := cip_isAvailBlk hk2 hg2 hl2 hr2 hb2 psnd
  have hrank := cip_eq (cip_availBlkRank hk2 hg2 hl2 hr2 hb2 psnd) (plift1U hv1)
  have hncol := cip_notInCol hk2 hg2 (cip_add (cip_mul hb2 hk2) (plift1U hj1)) psnd
  exact ((cip_mul hN1 hN1).build_bool_list (hn1.exists_lt ((havail.and hrank).and hncol))).of_eq
    fun _ ↦ rfl

private lemma cip_decideGrid :
    ComputableInPolyTime ePair encodeBool (fun p : ℕ × List Bool ↦ decideGrid p.1 p.2) := by
  have hk : ComputableInPolyTime ePair unaryUnit Prod.fst := pfst
  have hgrid : ComputableInPolyTime ePair eList Prod.snd := psnd
  have hm := cip_rectNumRows hk hgrid
  have hl := cip_div hm hk
  have hr := cip_mod hm hk
  have hN1 := cip_mul (plift1U hk) (cip_sub (plift1U hk) (plift1U hr))
  have hadj := cip_stage1Adj (plift1U hk) (plift1U hgrid) (plift1U hl) (plift1U hr) psnd
  exact ((cip_lt (pconst 0) hk).and
    (hk.forall_lt ((hN1.prodMk hadj).comp computableInPolyTime_bipHasPerfectMatch))).of_eq
    fun ⟨_, _⟩ ↦ rfl

private lemma cip_copyGrid {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k : α → ℕ} {grid : α → List Bool}
    (hk : ComputableInPolyTime ea unaryUnit k) (hgrid : ComputableInPolyTime ea eList grid) :
    ComputableInPolyTime ea eList (fun x ↦ copyGrid (k x) (grid x)) := by
  let _ := Fintype.ofFinite αΓ
  let _ : Finite (αΓ ⊕ Unit) := Finite.of_fintype _
  have hn := cip_mul hk hk
  exact ((cip_mul (cip_mul hn hn) hn).build_bool_list (cip_getD (plift1U hgrid) psnd)).of_eq
    fun _ ↦ rfl

private lemma hkRow : ComputableInPolyTime eRowBlk unaryUnit (fun x : RowBlkArg ↦ x.1.1.1) := by
  let _ := Fintype.ofFinite (Unit ⊕ Unit)
  exact pliftE (plift1U (pfst : ComputableInPolyTime
    (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.fst))

private lemma hlRow : ComputableInPolyTime eRowBlk unaryUnit (fun x : RowBlkArg ↦ x.1.1.2) := by
  let _ := Fintype.ofFinite (Unit ⊕ Unit)
  exact pliftE (plift1U (psnd : ComputableInPolyTime
    (encodeProdList unaryUnit unaryUnit) unaryUnit Prod.snd))

private lemma hrRow : ComputableInPolyTime eRowBlk unaryUnit (fun x : RowBlkArg ↦ x.1.2) := by
  let _ := Fintype.ofFinite (Unit ⊕ Unit)
  exact pliftE psnd

private lemma hgRow : ComputableInPolyTime eRowBlk eList (fun x : RowBlkArg ↦ x.2) := psnd

private lemma cip_stage1BlockAssignRows :
    ComputableInPolyTime (encodeProdList eRowBlk unaryUnit) eList
      (fun q : RowBlkArg × ℕ ↦
        stage1BlockAssignRows q.1.1.1.1 q.1.2 q.1.1.1.2 q.1.1.2 q.2) := by
  let _ : Finite ((Unit ⊕ Unit) ⊕ Unit) := Finite.of_fintype _
  let _ : Finite (((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) := Finite.of_fintype _
  let _ : Finite ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit) := Finite.of_fintype _
  let _ : Finite (((((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit) ⊕ Unit) := Finite.of_fintype _
  have hk := plift1U hkRow; have hl := plift1U hlRow; have hr := plift1U hrRow
  have hg := plift1U hgRow; have hb : ComputableInPolyTime (encodeProdList eRowBlk unaryUnit)
    unaryUnit (fun q : RowBlkArg × ℕ ↦ q.2) := psnd
  have hd := cip_sub hk hr
  have hN1 := cip_mul hk hd
  have hmat := (hN1.prodMk (cip_stage1Adj hk hg hl hr hb)).comp computableInPolyTime_bipMaxMatch
  have hk1 := plift1U hk; have hn1 := cip_mul hk1 hk1
  have hj1 := cip_div psnd hn1; have hs1 := cip_mod psnd hn1
  have hd1 := plift1U hd; have hN1_1 := plift1U hN1
  have hrk1 := cip_availBlkRank hk1 (plift1U hg) (plift1U hl) (plift1U hr) (plift1U hb) hs1
  have hidx2 := cip_add
    (cip_mul (cip_add (cip_mul (plift1U hj1) (plift1U hd1)) psnd) (plift1U hN1_1))
    (plift1U hrk1)
  exact ((cip_mul hk (cip_mul hk hk)).build_bool_list
    ((cip_isAvailBlk hk1 (plift1U hg) (plift1U hl) (plift1U hr) (plift1U hb) hs1).and
      (hd1.exists_lt (cip_getD (plift2U hmat) hidx2)))).of_eq
    fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦ rfl

private lemma cip_stage1AssignGrid :
    ComputableInPolyTime eRowBlk eList
      (fun x : RowBlkArg ↦ stage1AssignGrid x.1.1.1 x.2 x.1.1.2 x.1.2) :=
  (hkRow.build_flatMap_bool cip_stage1BlockAssignRows).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl

private lemma cip_stage2Step :
    ComputableInPolyTime (encodeProdList (encodeProdList eRowBlk unaryUnit) eList) eList
      (fun q : (RowBlkArg × ℕ) × List Bool ↦
        stage2Step q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2) := by
  let _ : Finite (((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) := Finite.of_fintype _
  let _ : Finite ((((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit) := Finite.of_fintype _
  let _ : Finite (((((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) ⊕ Unit) ⊕ Bool) := Finite.of_fintype _
  let enc := encodeProdList (encodeProdList eRowBlk unaryUnit) eList
  have hk : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.1.1) := plift (plift1U hkRow)
  have hl : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.1.2) := plift (plift1U hlRow)
  have hr : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1.2) := plift (plift1U hrRow)
  have ht : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.2) := plift psnd
  have hst : ComputableInPolyTime enc eList (fun q ↦ q.2) := psnd
  have hn := cip_mul hk hk; have hn2 := cip_mul hn hn
  have hrow := cip_add (cip_add (cip_mul hl hk) hr) ht
  have hcurr := hn2.build_bool_list (cip_getD (plift1U hst) psnd)
  have hmat := (hn.prodMk hcurr).comp computableInPolyTime_bipMaxMatch
  have hnextA := hn2.build_bool_list
    ((cip_getD (plift1U hst) psnd).and (cip_getD (plift1U hmat) psnd).not)
  have hn1 := plift1U hn
  have hij := cip_div psnd hn1; have hs := cip_mod psnd hn1
  have hi := cip_div hij hn1; have hj := cip_mod hij hn1
  have hnextG := (cip_mul hn2 hn).build_bool_list (ComputableInPolyTime.ite
    (cip_eq hi (plift1U hrow))
    (cip_getD (plift1U hmat) (cip_add (cip_mul hj hn1) hs))
    (cip_getD (plift1U hst) (cip_add (plift1U hn2) psnd)))
  exact (cip_append hnextA hnextG).of_eq fun ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩ ↦ rfl

private lemma cip_completeRowBlock :
    ComputableInPolyTime eRowBlk eList
      (fun x : RowBlkArg ↦ completeRowBlock x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  let _ : Finite (((Unit ⊕ Unit) ⊕ Unit) ⊕ Bool) := Finite.of_fintype _
  have hk := hkRow; have hr := hrRow; have hg := hgRow
  have hn := cip_mul hk hk; have hn2 := cip_mul hn hn
  have hinit := cip_append cip_stage1AssignGrid (cip_copyGrid hk hg)
  let S : Polynomial ℕ := Polynomial.X ^ 4 + Polynomial.X ^ 6
  have hiter := (cip_sub hk hr).iterate_unary hinit cip_stage2Step S
    fun ⟨⟨⟨k, l'⟩, r'⟩, grid⟩ j _ ↦ ?_
  · exact ((cip_mul hn2 hn).build_bool_list
      (cip_getD (plift1U hiter) (cip_add (plift1U hn2) psnd))).of_eq
      fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  · have hk_le : k ≤ (eRowBlk (((k, l'), r'), grid)).length := by
      simp only [eRowBlk, length_encodeProdList, length_unaryUnit]; omega
    have hlen : (iterUnary (fun q ↦ stage2Step q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.2 q.2)
        (fun x ↦ stage1AssignGrid x.1.1.1 x.2 x.1.1.2 x.1.2 ++ copyGrid x.1.1.1 x.2)
        (((k, l'), r'), grid) j).length = k ^ 4 + k ^ 6 := by
      cases j with
      | zero => rw [iterUnary_zero]; simp
      | succ j' => rw [iterUnary_succ]; simp
    rw [hlen]; simp only [S, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    exact Nat.add_le_add (Nat.pow_le_pow_left hk_le 4) (Nat.pow_le_pow_left hk_le 6)

private lemma cip_completeRawGrid :
    ComputableInPolyTime ePair eList (fun p : ℕ × List Bool ↦ completeRawGrid p.1 p.2) := by
  let _ : Finite ((Unit ⊕ Bool) ⊕ Unit) := Finite.of_fintype _
  have hk : ComputableInPolyTime ePair unaryUnit Prod.fst := pfst
  have hg : ComputableInPolyTime ePair eList Prod.snd := psnd
  have hm := cip_rectNumRows hk hg
  have hl := cip_div hm hk
  have hr := cip_mod hm hk
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList ePair unaryUnit) eList) eList
      (fun q : ((ℕ × List Bool) × ℕ) × List Bool ↦
        completeRowBlock q.1.1.1 (rectNumRows q.1.1.1 q.1.1.2 / q.1.1.1 + q.1.2)
          (if decide (q.1.2 = 0) then rectNumRows q.1.1.1 q.1.1.2 % q.1.1.1 else 0) q.2) := by
    let enc := encodeProdList (encodeProdList ePair unaryUnit) eList
    have hk' : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) := pliftE (plift1U hk)
    have hl' := cip_add (pliftE (plift1U hl)) (pliftE psnd)
    have hr' := ComputableInPolyTime.ite
      (cip_eq (pliftE psnd) (pconst 0)) (pliftE (plift1U hr)) (pconst 0)
    exact ((((hk'.prodMk hl').prodMk hr').prodMk psnd).comp cip_completeRowBlock).of_eq
      fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  let S : Polynomial ℕ := Polynomial.X ^ 6
  have hiter : ComputableInPolyTime ePair eList
      (fun p : ℕ × List Bool ↦ iterUnary
        (fun q ↦ completeRowBlock q.1.1.1 (rectNumRows q.1.1.1 q.1.1.2 / q.1.1.1 + q.1.2)
          (if decide (q.1.2 = 0) then rectNumRows q.1.1.1 q.1.1.2 % q.1.1.1 else 0) q.2)
        (fun x ↦ copyGrid x.1 x.2) p (p.1 - rectNumRows p.1 p.2 / p.1)) := by
    refine (cip_sub hk hl).iterate_unary (cip_copyGrid hk hg) hstep S fun ⟨k, grid⟩ j _ ↦ ?_
    have hk_le : k ≤ (ePair (k, grid)).length := by
      simp only [ePair, length_encodeProdList, length_unaryUnit]; omega
    have hlen : (iterUnary
        (fun q ↦ completeRowBlock q.1.1.1 (rectNumRows q.1.1.1 q.1.1.2 / q.1.1.1 + q.1.2)
          (if decide (q.1.2 = 0) then rectNumRows q.1.1.1 q.1.1.2 % q.1.1.1 else 0) q.2)
        (fun x : ℕ × List Bool ↦ copyGrid x.1 x.2) (k, grid) j).length = k ^ 6 := by
      cases j with
      | zero => rw [iterUnary_zero]; simp
      | succ j' => rw [iterUnary_succ]; simp
    rw [hlen]; simp only [S, Polynomial.eval_pow, Polynomial.eval_X]
    exact Nat.pow_le_pow_left hk_le 6
  refine hiter.of_eq fun ⟨k, grid⟩ ↦ ?_
  have heq : ∀ j, iterUnary
      (fun q ↦ completeRowBlock q.1.1.1 (rectNumRows q.1.1.1 q.1.1.2 / q.1.1.1 + q.1.2)
        (if decide (q.1.2 = 0) then rectNumRows q.1.1.1 q.1.1.2 % q.1.1.1 else 0) q.2)
      (fun x ↦ copyGrid x.1 x.2) (k, grid) j =
      iterUnary (fun q ↦ completeRowBlock q.1.1.1.1.1 (q.1.1.1.1.2 + q.1.2)
        (if decide (q.1.2 = 0) then q.1.1.1.2 else 0) q.2)
        (fun x ↦ copyGrid x.1.1.1 x.2)
        (((k, rectNumRows k grid / k), rectNumRows k grid % k), grid) j := fun j ↦ by
    induction j with
    | zero => rw [iterUnary_zero, iterUnary_zero]
    | succ j ih => rw [iterUnary_succ, iterUnary_succ, ih]
  exact heq (k - rectNumRows k grid / k)

private lemma cip_normalizeCellBools :
    ComputableInPolyTime ePair eList (fun p : ℕ × List Bool ↦ normalizeCellBools p.1 p.2) := by
  have hk : ComputableInPolyTime ePair unaryUnit Prod.fst := pfst
  have hL : ComputableInPolyTime ePair eList Prod.snd := psnd
  have hn := cip_mul hk hk
  have hn1 := plift1U hn
  have hL1 := plift1U hL
  have hij := cip_div psnd hn1; have hs := cip_mod psnd hn1
  have hget2 := cip_getD (plift1U hL1) (cip_add (cip_mul (plift1U hij) (plift1U hn1)) psnd)
  have hb1 := (cip_getD hL1 (cip_add (cip_mul hij hn1) hs)).and (hs.exists_lt hget2).not
  have hb2 := (cip_eq hs (pconst 0)).and (hn1.exists_lt hget2).not
  exact ((cip_mul (cip_mul hn hn) hn).build_bool_list (hb1.or hb2)).of_eq fun ⟨_, _⟩ ↦ rfl

/-- `decideSudokuRect` is computable in polynomial time on `FinTM2` under `encodeSudokuRect` and
`encodeBool`. -/
theorem computableInPolyTime_decideSudokuRect :
    ComputableInPolyTime encodeSudokuRect encodeBool decideSudokuRect :=
  cip_transfer cip_decideGrid (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- `completeSudokuRect` is computable in polynomial time on `FinTM2` under `encodeSudokuRect`
and `encodeSudokuCompletion`. -/
theorem computableInPolyTime_completeSudokuRect :
    ComputableInPolyTime encodeSudokuRect encodeSudokuCompletion completeSudokuRect := by
  have hcg : ComputableInPolyTime ePair eList (fun p : ℕ × List Bool ↦ completeGrid p.1 p.2) :=
    ComputableInPolyTime.ite cip_decideGrid
      (cip_cons (pconst true) ((pfst.prodMk cip_completeRawGrid).comp cip_normalizeCellBools))
      (pconst [false])
  refine cip_transfer (pfst.prodMk hcg) (fun _ ↦ rfl) fun ⟨k, R⟩ ↦ ?_
  rw [encodeSudokuCompletion_def, completeSudokuRect_def, completeGrid_def]
  dsimp only
  cases hdec : decideGrid k (rectToBools k R)
  · simp
  · simp [matrixToBools_boolsToMatrix_eq_normalizeCellBools]

end Complexity

end Papers.arxiv_1704_08136
