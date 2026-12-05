module

public import Papers.arxiv_1704_08136.BipartiteMatchingDefs

import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Polynomial-Time Complexity Bounds for Unit-Capacity Bipartite Matching

Deterministic polynomial-time (`Computability.ComputableInPolyTime`) witnesses on `Turing.FinTM2`
for the unit-capacity bipartite matching predicates and augmenting-path solver defined in
`Papers.arxiv_1704_08136.BipartiteMatchingDefs`.

## Main declarations

- `Papers.arxiv_1704_08136.computableInPolyTime_bipMaxMatch`: `FinTM2` polynomial-time witness
  for `bipMaxMatch` under `encodeProdList unaryUnit (id : List Bool → List Bool)`.
- `Papers.arxiv_1704_08136.computableInPolyTime_isValidBipMatch`: `FinTM2` polynomial-time
  witness for `isValidBipMatch`.
- `Papers.arxiv_1704_08136.computableInPolyTime_isPerfectBipMatch`: `FinTM2` polynomial-time
  witness for `isPerfectBipMatch`.
- `Papers.arxiv_1704_08136.computableInPolyTime_bipHasPerfectMatch`: `FinTM2` polynomial-time
  witness for `bipHasPerfectMatch`.

## Source correspondence

Supports Section 4 of `arXiv:1704.08136v1` (*Sudoku Rectangle Completion* by Mohammad Mahdian and
Ebadollah S. Mahmoodian), certifying polynomial-time computability of the unit-capacity bipartite
matching subroutine.
-/

@[expose] public section

namespace Papers.arxiv_1704_08136

open Computability

section Complexity

private abbrev eList : List Bool → List Bool := id
private abbrev eGraph : ℕ × List Bool → List (Unit ⊕ Bool) := encodeProdList unaryUnit eList
private abbrev BfsArg := ((ℕ × List Bool) × List Bool) × List Bool
private abbrev eBfsArg := encodeProdList (encodeProdList eGraph eList) eList
private abbrev AugArg := ((ℕ × List Bool) × List Bool) × List Bool
private abbrev eAugArg :=
  encodeProdList (encodeProdList (encodeProdList unaryUnit eList) eList) eList

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst :=
  computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ] {ea : α → List αΓ}
    {eb : β → List βΓ} : ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd :=
  computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma cip_add {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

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

private lemma cip_eq {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma cip_getD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea eList L) (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma cip_get2D {α αΓ : Type} {ea : α → List αΓ} {N u v : α → ℕ} {L : α → List Bool}
    (hL : ComputableInPolyTime ea eList L) (hN : ComputableInPolyTime ea unaryUnit N)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (u x * N x + v x) false) :=
  cip_getD hL (cip_add (cip_mul hu hN) hv)

private lemma cip_append {α αΓ : Type} {ea : α → List αΓ} {f g : α → List Bool}
    (hf : ComputableInPolyTime ea eList f) (hg : ComputableInPolyTime ea eList g) :
    ComputableInPolyTime ea eList (fun x ↦ f x ++ g x) :=
  (hf.prodMk hg).comp computableInPolyTime_list_append

private lemma cip_replicate {α αΓ : Type} {ea : α → List αΓ} {n : α → ℕ} {b : α → Bool}
    (hn : ComputableInPolyTime ea unaryUnit n) (hb : ComputableInPolyTime ea encodeBool b) :
    ComputableInPolyTime ea eList (fun x ↦ List.replicate (n x) (b x)) :=
  (hn.prodMk hb).comp computableInPolyTime_list_replicate

private lemma cip_bfsInit :
    ComputableInPolyTime (encodeProdList unaryUnit eList) eList
      (fun p : ℕ × List Bool ↦ bfsInit p.1 p.2) := by
  have hN : ComputableInPolyTime (encodeProdList unaryUnit eList) unaryUnit Prod.fst := pfst
  have hmat : ComputableInPolyTime (encodeProdList unaryUnit eList) eList Prod.snd := psnd
  have hvisL := hN.build_bool_list ((pfst.comp hN).exists_lt
    (cip_get2D ((pfst.comp pfst).comp hmat) ((pfst.comp pfst).comp hN) (pfst.comp psnd) psnd)).not
  exact (cip_append hvisL (cip_append (cip_replicate hN (pconst false))
    (cip_replicate (cip_mul hN hN) (pconst false)))).of_eq fun ⟨_, _⟩ ↦
      (bfsInit_def _ _).symm

private lemma cip_bfsEdge {α αΓ : Type} {ea : α → List αΓ}
    {N u v : α → ℕ} {adj mat st : α → List Bool}
    (hN : ComputableInPolyTime ea unaryUnit N) (hadj : ComputableInPolyTime ea eList adj)
    (hmat : ComputableInPolyTime ea eList mat) (hst : ComputableInPolyTime ea eList st)
    (hu : ComputableInPolyTime ea unaryUnit u) (hv : ComputableInPolyTime ea unaryUnit v) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ (st x).getD (u x) false && (adj x).getD (u x * N x + v x) false &&
        !((mat x).getD (u x * N x + v x) false)) :=
  ((cip_getD hst hu).and (cip_get2D hadj hN hu hv)).and (cip_get2D hmat hN hu hv).not

private lemma cip_bfsNextVisR :
    ComputableInPolyTime eBfsArg eList
      (fun p : BfsArg ↦ bfsNextVisR p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hN : ComputableInPolyTime eBfsArg unaryUnit (fun p : BfsArg ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hadj : ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hmat : ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ p.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ p.2) := psnd
  have hinner := cip_bfsEdge ((pfst.comp pfst).comp hN) ((pfst.comp pfst).comp hadj)
    ((pfst.comp pfst).comp hmat) ((pfst.comp pfst).comp hst) psnd (pfst.comp psnd)
  exact (hN.build_bool_list ((cip_getD (pfst.comp hst) (cip_add (pfst.comp hN) psnd)).or
    ((pfst.comp hN).exists_lt hinner))).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦
      (bfsNextVisR_def _ _ _ _).symm

private lemma cip_bfsNextPredR :
    ComputableInPolyTime eBfsArg eList
      (fun p : BfsArg ↦ bfsNextPredR p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hN : ComputableInPolyTime eBfsArg unaryUnit (fun p : BfsArg ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have hadj : ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hmat : ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ p.1.2) := pfst.comp psnd
  have hst : ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ p.2) := psnd
  have hN1 : ComputableInPolyTime (encodeProdList eBfsArg unaryUnit) unaryUnit
      (fun q : BfsArg × ℕ ↦ q.1.1.1.1) := pfst.comp hN
  have hv := cip_div psnd hN1; have hu := cip_mod psnd hN1
  have heq := cip_bfsEdge hN1 (pfst.comp hadj) (pfst.comp hmat) (pfst.comp hst) hu hv
  have hinner := cip_bfsEdge (pfst.comp hN1) ((pfst.comp pfst).comp hadj)
    ((pfst.comp pfst).comp hmat) ((pfst.comp pfst).comp hst) psnd (pfst.comp hv)
  exact ((cip_mul hN hN).build_bool_list (ComputableInPolyTime.ite
    (cip_getD (pfst.comp hst) (cip_add hN1 hv))
    (cip_getD (pfst.comp hst) (cip_add (cip_mul (pconst 2) hN1) psnd))
    (heq.and (hu.exists_lt hinner).not))).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦
      (bfsNextPredR_def _ _ _ _).symm

private lemma cip_bfsNextVisL :
    ComputableInPolyTime (encodeProdList eBfsArg eList) eList
      (fun p : BfsArg × List Bool ↦ bfsNextVisL p.1.1.1.1 p.1.1.2 p.1.2 p.2) := by
  let enc := encodeProdList eBfsArg eList
  have hN : ComputableInPolyTime enc unaryUnit (fun p : BfsArg × List Bool ↦ p.1.1.1.1) :=
    ((pfst.comp pfst).comp pfst).comp pfst
  have hmat : ComputableInPolyTime enc eList (fun p : BfsArg × List Bool ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hst : ComputableInPolyTime enc eList (fun p : BfsArg × List Bool ↦ p.1.2) := pfst.comp psnd
  have hnv : ComputableInPolyTime enc eList (fun p : BfsArg × List Bool ↦ p.2) := psnd
  have hinner := (cip_getD ((pfst.comp pfst).comp hnv) psnd).and
    (cip_get2D ((pfst.comp pfst).comp hmat) ((pfst.comp pfst).comp hN) (pfst.comp psnd) psnd)
  exact (hN.build_bool_list
    ((cip_getD (pfst.comp hst) psnd).or ((pfst.comp hN).exists_lt hinner))).of_eq
    fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦ (bfsNextVisL_def _ _ _ _).symm

private lemma cip_bfsRound :
    ComputableInPolyTime eBfsArg eList (fun p : BfsArg ↦ bfsRound p.1.1.1 p.1.1.2 p.1.2 p.2) :=
  (cip_append (((computableInPolyTime_id _).prodMk cip_bfsNextVisR).comp cip_bfsNextVisL)
    (cip_append cip_bfsNextVisR cip_bfsNextPredR)).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦
      (bfsRound_def _ _ _ _).symm

private lemma cip_bfsRun :
    ComputableInPolyTime (encodeProdList eGraph eList) eList
      (fun p : (ℕ × List Bool) × List Bool ↦ bfsRun p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList eGraph eList
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hinit : ComputableInPolyTime enc eList (fun p ↦ bfsInit p.1.1 p.2) :=
    ((hN.prodMk psnd).comp cip_bfsInit).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) eList) eList
      (fun q : (((ℕ × List Bool) × List Bool) × ℕ) × List Bool ↦
        bfsRound q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2) :=
    (((pfst.comp pfst).prodMk psnd).comp cip_bfsRound).of_eq fun ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ ↦ rfl
  let S : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.X * Polynomial.X
  refine (hN.iterate_unary hinit hstep S fun ⟨⟨N, adj⟩, mat⟩ j _ ↦ ?_).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ (bfsRun_def _ _ _).symm
  have hN_le : N ≤ (enc ((N, adj), mat)).length := by
    simp only [enc, length_encodeProdList, length_unaryUnit]; omega
  have hlen : (iterUnary (fun q ↦ bfsRound q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.2)
      (fun q ↦ bfsInit q.1.1 q.2) ((N, adj), mat) j).length = 2 * N + N * N := by
    cases j <;> [rw [iterUnary_zero]; rw [iterUnary_succ]] <;> simp <;> omega
  rw [hlen]; simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]; have hN2 := Nat.mul_le_mul hN_le hN_le; omega

private lemma cip_isAugTarget :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit eList) eList) unaryUnit)
      encodeBool (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦
        q.1.2.getD (q.1.1.1 + q.2) false &&
          !((List.range q.1.1.1).any fun u ↦ q.1.1.2.getD (u * q.1.1.1 + q.2) false)) := by
  let enc := encodeProdList (encodeProdList (encodeProdList unaryUnit eList) eList) unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
  have hmat : ComputableInPolyTime enc eList (fun q ↦ q.1.1.2) := (pfst.comp pfst).comp psnd
  exact (cip_getD (pfst.comp psnd) (cip_add hN psnd)).and
    (hN.exists_lt (cip_get2D (pfst.comp hmat) (pfst.comp hN) psnd (pfst.comp psnd))).not

private lemma cip_hasAugTarget :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit eList) eList) encodeBool
      (fun p : (ℕ × List Bool) × List Bool ↦ hasAugTarget p.1.1 p.1.2 p.2) :=
  ((pfst.comp pfst).exists_lt cip_isAugTarget).of_eq fun ⟨⟨_, _⟩, _⟩ ↦
    (hasAugTarget_def _ _ _).symm

private lemma cip_findAugTarget :
    ComputableInPolyTime (encodeProdList (encodeProdList unaryUnit eList) eList) unaryUnit
      (fun p : (ℕ × List Bool) × List Bool ↦ findAugTarget p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList (encodeProdList unaryUnit eList) eList
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hpred : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
      encodeBool (fun r : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ ↦
        r.1.1.2.getD (r.1.1.1.1 + r.2) false &&
          !((List.range r.1.1.1.1).any fun u ↦ r.1.1.1.2.getD (u * r.1.1.1.1 + r.2) false)) :=
    ((pfst.comp pfst).prodMk psnd).comp cip_isAugTarget
  exact (hN.count_lt ((psnd.comp computableInPolyTime_succ_unary).exists_lt hpred).not).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ (findAugTarget_def _ _ _).symm

private lemma cip_augmentInit :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeProdList unaryUnit eList) eList) unaryUnit) eList
      (fun p : ((ℕ × List Bool) × List Bool) × ℕ ↦ augmentInit p.1.1.1 p.2 p.1.1.2) := by
  let enc := encodeProdList (encodeProdList (encodeProdList unaryUnit eList) eList) unaryUnit
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.1) := (pfst.comp pfst).comp pfst
  exact (cip_append (hN.build_bool_list (cip_eq psnd (pfst.comp psnd)))
    ((pfst.comp pfst).comp psnd)).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ (augmentInit_def _ _ _).symm

private lemma cip_predLookup {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N v u : α → ℕ} {bfs : α → List Bool} (hbfs : ComputableInPolyTime ea eList bfs)
    (hN : ComputableInPolyTime ea unaryUnit N) (hv : ComputableInPolyTime ea unaryUnit v)
    (hu : ComputableInPolyTime ea unaryUnit u) :
    ComputableInPolyTime ea encodeBool
      (fun x ↦ (bfs x).getD (2 * N x + (v x * N x + u x)) false) :=
  cip_getD hbfs (cip_add (cip_mul (pconst 2) hN) (cip_add (cip_mul hv hN) hu))

private lemma cip_augmentStep :
    ComputableInPolyTime eAugArg eList
      (fun p : AugArg ↦ augmentStep p.1.1.1 p.1.1.2 p.1.2 p.2) := by
  have hN : ComputableInPolyTime eAugArg unaryUnit (fun p : AugArg ↦ p.1.1.1) :=
    (pfst.comp pfst).comp pfst
  have horig : ComputableInPolyTime eAugArg eList (fun p : AugArg ↦ p.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hbfs : ComputableInPolyTime eAugArg eList (fun p : AugArg ↦ p.1.2) := pfst.comp psnd
  have haug : ComputableInPolyTime eAugArg eList (fun p : AugArg ↦ p.2) := psnd
  let encU := encodeProdList (encodeProdList (encodeProdList eAugArg unaryUnit) unaryUnit) unaryUnit
  have hN_u : ComputableInPolyTime encU unaryUnit (fun r : ((AugArg × ℕ) × ℕ) × ℕ ↦
      r.1.1.1.1.1.1) := (pfst.comp pfst).comp (pfst.comp hN)
  have hv_u : ComputableInPolyTime encU unaryUnit (fun r : ((AugArg × ℕ) × ℕ) × ℕ ↦ r.1.2) :=
    pfst.comp psnd
  have hw_u : ComputableInPolyTime encU unaryUnit (fun r : ((AugArg × ℕ) × ℕ) × ℕ ↦ r.1.1.2) :=
    (pfst.comp pfst).comp psnd
  have hcur := ((cip_getD ((pfst.comp pfst).comp (pfst.comp haug)) hv_u).and
    (cip_predLookup ((pfst.comp pfst).comp (pfst.comp hbfs)) hN_u hv_u psnd)).and
    (cip_get2D ((pfst.comp pfst).comp (pfst.comp horig)) hN_u psnd hw_u)
  let encIdx := encodeProdList eAugArg unaryUnit
  have hN_i : ComputableInPolyTime encIdx unaryUnit (fun q : AugArg × ℕ ↦ q.1.1.1.1) :=
    pfst.comp hN
  have ha := cip_div psnd hN_i; have hb := cip_mod psnd hN_i
  have hN_iv : ComputableInPolyTime (encodeProdList encIdx unaryUnit) unaryUnit
      (fun r : (AugArg × ℕ) × ℕ ↦ r.1.1.1.1.1) := pfst.comp hN_i
  have ha_iv : ComputableInPolyTime (encodeProdList encIdx unaryUnit) unaryUnit
      (fun r : (AugArg × ℕ) × ℕ ↦ r.1.2 / r.1.1.1.1.1) := pfst.comp ha
  have hadd := (cip_getD (pfst.comp haug) hb).and (cip_predLookup (pfst.comp hbfs) hN_i hb ha)
  have hrem := hN_i.exists_lt ((cip_getD ((pfst.comp pfst).comp haug) psnd).and
    (cip_predLookup ((pfst.comp pfst).comp hbfs) hN_iv psnd ha_iv))
  exact (cip_append
    (hN.build_bool_list ((pfst.comp hN).exists_lt (((pfst.comp pfst).comp hN).exists_lt hcur)))
    ((cip_mul hN hN).build_bool_list
      (hadd.or ((cip_getD (pfst.comp haug) (cip_add hN_i psnd)).and hrem.not)))).of_eq
    fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ (augmentStep_def _ _ _ _).symm

private lemma cip_extractAugMat :
    ComputableInPolyTime (encodeProdList unaryUnit eList) eList
      (fun p : ℕ × List Bool ↦ extractAugMat p.1 p.2) :=
  ((cip_mul pfst pfst).build_bool_list
    (cip_getD (pfst.comp psnd) (cip_add (pfst.comp pfst) psnd))).of_eq fun ⟨_, _⟩ ↦
      (extractAugMat_def _ _).symm

private lemma cip_bipAugmentOnce :
    ComputableInPolyTime (encodeProdList eGraph eList) eList
      (fun p : (ℕ × List Bool) × List Bool ↦ bipAugmentOnce p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList eGraph eList
  have hN : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1) := pfst.comp pfst
  have hmat : ComputableInPolyTime enc eList (fun p ↦ p.2) := psnd
  have hcond := (((hN.prodMk hmat).prodMk cip_bfsRun).comp cip_hasAugTarget).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  have hv₀ := (((hN.prodMk hmat).prodMk cip_bfsRun).comp cip_findAugTarget).of_eq
    fun ⟨⟨_, _⟩, _⟩ ↦ rfl
  let encAug := encodeProdList (encodeProdList (encodeProdList unaryUnit eList) eList) unaryUnit
  have haugRun : ComputableInPolyTime encAug eList
      (fun x : ((ℕ × List Bool) × List Bool) × ℕ ↦
        iterUnary (fun q ↦ augmentStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2)
          (fun q ↦ augmentInit q.1.1.1 q.2 q.1.1.2) x x.1.1.1) := by
    have hbound : ComputableInPolyTime encAug unaryUnit (fun x ↦ x.1.1.1) :=
      pfst.comp (pfst.comp pfst)
    have hstep : ComputableInPolyTime (encodeProdList (encodeProdList encAug unaryUnit) eList)
        eList (fun q : ((((ℕ × List Bool) × List Bool) × ℕ) × ℕ) × List Bool ↦
          augmentStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.2) :=
      ((((pfst.comp pfst).comp pfst).prodMk psnd).comp cip_augmentStep).of_eq
        fun ⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩, _⟩ ↦ rfl
    let S : Polynomial ℕ := Polynomial.C 2 * Polynomial.X + Polynomial.X * Polynomial.X
    refine hbound.iterate_unary cip_augmentInit hstep S fun ⟨⟨⟨N, mat⟩, bfs⟩, v₀⟩ j _ ↦ ?_
    have hN_le : N ≤ (encAug (((N, mat), bfs), v₀)).length := by
      simp only [encAug, length_encodeProdList, length_unaryUnit]; omega
    have hmat_le : mat.length ≤ (encAug (((N, mat), bfs), v₀)).length := by
      simp only [encAug, length_encodeProdList, id_eq]; omega
    have hN2 := Nat.mul_le_mul hN_le hN_le
    simp only [S, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    cases j <;> [rw [iterUnary_zero]; rw [iterUnary_succ]] <;> simp <;> omega
  exact (ComputableInPolyTime.ite hcond
    ((hN.prodMk ((((hN.prodMk hmat).prodMk cip_bfsRun).prodMk hv₀).comp haugRun)).comp
      cip_extractAugMat) hmat).of_eq fun ⟨⟨_, _⟩, _⟩ ↦ (bipAugmentOnce_def _ _ _).symm

/-- `bipMaxMatch` is computable in polynomial time on `FinTM2` under
`encodeProdList unaryUnit (id : List Bool → List Bool)`. -/
theorem computableInPolyTime_bipMaxMatch :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun p ↦ bipMaxMatch p.1 p.2) := by
  have hN : ComputableInPolyTime eGraph unaryUnit Prod.fst := pfst
  have hstep : ComputableInPolyTime (encodeProdList (encodeProdList eGraph unaryUnit) eList) eList
      (fun q : ((ℕ × List Bool) × ℕ) × List Bool ↦ bipAugmentOnce q.1.1.1 q.1.1.2 q.2) :=
    (((pfst.comp pfst).prodMk psnd).comp cip_bipAugmentOnce).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  let S : Polynomial ℕ := Polynomial.X * Polynomial.X
  have hlen : ∀ (p : ℕ × List Bool) (j : ℕ),
      (iterUnary (fun q ↦ bipAugmentOnce q.1.1.1 q.1.1.2 q.2)
        (fun x ↦ List.replicate (x.1 * x.1) false) p j).length = p.1 * p.1 := fun ⟨N, adj⟩ j ↦ by
    induction j with
    | zero => rw [iterUnary_zero]; simp
    | succ k ih =>
      rw [iterUnary_succ, bipAugmentOnce_def]; dsimp only; split_ifs
      · simp
      · exact ih
  refine (hN.iterate_unary (cip_replicate (cip_mul hN hN) (pconst false)) hstep S
    fun ⟨N, adj⟩ j _ ↦ ?_).of_eq fun ⟨_, _⟩ ↦ (bipMaxMatch_def _ _).symm
  rw [hlen (N, adj) j]
  have hN_le : N ≤ (eGraph (N, adj)).length := by
    simp only [eGraph, length_encodeProdList, length_unaryUnit]; omega
  simpa only [S, Polynomial.eval_mul, Polynomial.eval_X] using Nat.mul_le_mul hN_le hN_le

private lemma cip_pairUnique {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {N : α → ℕ} (g : α → ℕ → ℕ → Bool) (hN : ComputableInPolyTime ea unaryUnit N)
    (hg : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun q : (α × ℕ) × ℕ ↦ g q.1.1 q.1.2 q.2)) :
    ComputableInPolyTime ea encodeBool
      (fun p ↦ (List.range (N p)).all (fun i ↦ (List.range (N p)).all (fun j₁ ↦
        (List.range (N p)).all (fun j₂ ↦ !(g p i j₁ && g p i j₂) || decide (j₁ = j₂))))) := by
  let _ := Fintype.ofFinite αΓ
  let enc1 := encodeProdList ea unaryUnit; let enc2 := encodeProdList enc1 unaryUnit
  let enc3 := encodeProdList enc2 unaryUnit
  have hN1 : ComputableInPolyTime enc1 unaryUnit (fun q : α × ℕ ↦ N q.1) := pfst.comp hN
  have hN2 : ComputableInPolyTime enc2 unaryUnit (fun q : (α × ℕ) × ℕ ↦ N q.1.1) := pfst.comp hN1
  have hp1 : ComputableInPolyTime enc3 (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      (fun r : ((α × ℕ) × ℕ) × ℕ ↦ ((r.1.1.1, r.1.1.2), r.1.2)) :=
    ((pfst.comp pfst).prodMk (pfst.comp psnd)).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  have hp2 : ComputableInPolyTime enc3 (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      (fun r : ((α × ℕ) × ℕ) × ℕ ↦ ((r.1.1.1, r.1.1.2), r.2)) :=
    ((pfst.comp pfst).prodMk psnd).of_eq fun ⟨⟨⟨_, _⟩, _⟩, _⟩ ↦ rfl
  exact hN.forall_lt (hN1.forall_lt (hN2.forall_lt
    (((hp1.comp hg).and (hp2.comp hg)).not.or (cip_eq (pfst.comp psnd) psnd))))

/-- `isValidBipMatch` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_isValidBipMatch :
    ComputableInPolyTime
      (encodeProdList (encodeProdList unaryUnit (id : List Bool → List Bool))
        (id : List Bool → List Bool))
      encodeBool (fun p ↦ isValidBipMatch p.1.1 p.1.2 p.2) := by
  let enc := encodeProdList eGraph eList
  have hN : ComputableInPolyTime enc unaryUnit (fun p : (ℕ × List Bool) × List Bool ↦ p.1.1) :=
    pfst.comp pfst
  have hadj : ComputableInPolyTime enc eList (fun p : (ℕ × List Bool) × List Bool ↦ p.1.2) :=
    pfst.comp psnd
  have hmat : ComputableInPolyTime enc eList (fun p : (ℕ × List Bool) × List Bool ↦ p.2) := psnd
  have hN1 : ComputableInPolyTime (encodeProdList enc unaryUnit) unaryUnit
      (fun q : ((ℕ × List Bool) × List Bool) × ℕ ↦ q.1.1.1) := pfst.comp hN
  have hN2 : ComputableInPolyTime (encodeProdList (encodeProdList enc unaryUnit) unaryUnit)
      unaryUnit (fun r : (((ℕ × List Bool) × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1) := pfst.comp hN1
  have hadj2 := cip_get2D ((pfst.comp pfst).comp hadj) hN2 (pfst.comp psnd) psnd
  have hmat2 := cip_get2D ((pfst.comp pfst).comp hmat) hN2 (pfst.comp psnd) psnd
  have hmat2' := cip_get2D ((pfst.comp pfst).comp hmat) hN2 psnd (pfst.comp psnd)
  have h1 := cip_eq (hmat.comp (computableInPolyTime_length eList)) (cip_mul hN hN)
  have h2 := hN.forall_lt (hN1.forall_lt (hmat2.not.or hadj2))
  have h3 := cip_pairUnique (fun p u v ↦ p.2.getD (u * p.1.1 + v) false) hN hmat2
  have h4 := cip_pairUnique (fun p v u ↦ p.2.getD (u * p.1.1 + v) false) hN hmat2'
  exact (((h1.and h2).and h3).and h4).of_eq fun ⟨⟨N, adj⟩, mat⟩ ↦ by
    rw [isValidBipMatch_def]; rfl

/-- `isPerfectBipMatch` is computable in polynomial time on `FinTM2`. -/
theorem computableInPolyTime_isPerfectBipMatch :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodeBool (fun p ↦ isPerfectBipMatch p.1 p.2) := by
  let enc := encodeProdList unaryUnit eList
  have hN : ComputableInPolyTime enc unaryUnit Prod.fst := pfst
  have hmat : ComputableInPolyTime enc eList Prod.snd := psnd
  have hm1 := cip_get2D ((pfst.comp pfst).comp hmat) ((pfst.comp pfst).comp hN)
    (pfst.comp psnd) psnd
  have hm2 := cip_get2D ((pfst.comp pfst).comp hmat) ((pfst.comp pfst).comp hN)
    psnd (pfst.comp psnd)
  have h1 := cip_eq (hmat.comp (computableInPolyTime_length eList)) (cip_mul hN hN)
  have h2 := cip_pairUnique (fun p u v ↦ p.2.getD (u * p.1 + v) false) hN hm1
  have h3 := cip_pairUnique (fun p v u ↦ p.2.getD (u * p.1 + v) false) hN hm2
  have h4 := hN.forall_lt ((pfst.comp hN).exists_lt hm1)
  have h5 := hN.forall_lt ((pfst.comp hN).exists_lt hm2)
  exact ((((h1.and h2).and h3).and h4).and h5).of_eq fun ⟨N, mat⟩ ↦ by
    rw [isPerfectBipMatch_def]; rfl

/-- `bipHasPerfectMatch` is computable in polynomial time on `FinTM2` under
`encodeProdList unaryUnit (id : List Bool → List Bool)`. -/
theorem computableInPolyTime_bipHasPerfectMatch :
    ComputableInPolyTime (encodeProdList unaryUnit (id : List Bool → List Bool))
      encodeBool (fun p ↦ bipHasPerfectMatch p.1 p.2) :=
  ((pfst.prodMk computableInPolyTime_bipMaxMatch).comp
    computableInPolyTime_isPerfectBipMatch).of_eq fun ⟨_, _⟩ ↦
      (bipHasPerfectMatch_def _ _).symm

end Complexity

end Papers.arxiv_1704_08136
