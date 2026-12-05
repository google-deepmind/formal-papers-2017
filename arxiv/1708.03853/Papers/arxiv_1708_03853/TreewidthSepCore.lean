module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neeldhara Misra, I. Vinod Reddy, "The
   Parameterized Complexity of Happy Colorings", arXiv:1708.03853v1,
   https://arxiv.org/abs/1708.03853v1. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import CslibFrontier.Computability.Complexity.Problems.Graph
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Option
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Unary
public import Papers.arxiv_1708_03853.Defs
public import Papers.arxiv_1708_03853.FPTFramework

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.Lists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeLoops
import Mathlib.Tactic.Linarith
import Papers.arxiv_1708_03853.NPCompleteness

/-!
# Split-Graph Vertex Separator Algorithm and Polynomial-Time Bound

Defines the unit-capacity split-graph augmenting-path vertex-separator oracle `findVertexSep`
and proves that it is computable in polynomial time when the separator bound `k` is encoded in
unary (`computableInPolyTime_findVertexSep`).

## Main definitions

* `Papers.«arxiv-1708.03853».findVertexSep`:
  unit-capacity split-graph augmenting-path oracle for bounded vertex separators.

## Main results

* `Papers.«arxiv-1708.03853».computableInPolyTime_findVertexSep`:
  `findVertexSep` is computable in polynomial time in `(G, U, A, B)` and unary `k`.
-/

namespace Papers.arxiv_1708_03853

open Cslib.Complexity Turing.MultiTapeTM

public section

/-! ### 2. Split-graph unit-capacity augmenting-path separator oracle -/

/-- Whether split-graph node `x` is a source (`x = 2i` with `U[i] ∈ A`). -/
@[expose]
def isSource (U A : List ℕ) (x : ℕ) : Bool :=
  decide (x % 2 = 0) && A.any fun a => decide (a = U.getD (x / 2) 0)

theorem isSource_eq_and (U A : List ℕ) (x : ℕ) :
    isSource U A x = (decide (x % 2 = 0) && A.any fun a => decide (a = U.getD (x / 2) 0)) :=
  rfl

/-- Whether split-graph node `x` is a sink (`x = 2i + 1` with `U[i] ∈ B`). -/
@[expose]
def isSink (U B : List ℕ) (x : ℕ) : Bool :=
  decide (x % 2 = 1) && B.any fun b => decide (b = U.getD (x / 2) 0)

theorem isSink_eq_and (U B : List ℕ) (x : ℕ) :
    isSink U B x = (decide (x % 2 = 1) && B.any fun b => decide (b = U.getD (x / 2) 0)) :=
  rfl

/-- Directed arc predicate of the unit-capacity vertex-splitting network on `G[U]`. -/
@[expose]
def splitArc (G : Graph) (U A B : List ℕ) (x y : ℕ) : Bool :=
  if decide (x % 2 = 0) then
    decide (y = x + 1)
  else
    let i := x / 2
    let j := y / 2
    let u := U.getD i 0
    let v := U.getD j 0
    decide (y % 2 = 0) && decide (i ≠ j) && G.adjBool u v &&
      !(B.any fun b => decide (b = u)) && !(A.any fun a => decide (a = v))

theorem splitArc_eq_ite (G : Graph) (U A B : List ℕ) (x y : ℕ) :
    splitArc G U A B x y =
      if decide (x % 2 = 0) then decide (y = x + 1)
      else
        let i := x / 2; let j := y / 2; let u := U.getD i 0; let v := U.getD j 0
        decide (y % 2 = 0) && decide (i ≠ j) && G.adjBool u v &&
          !(B.any fun b => decide (b = u)) && !(A.any fun a => decide (a = v)) :=
  rfl

/-- Complete list of directed arcs in the vertex-splitting network on `G[U]`. -/
@[expose]
def splitArcs (G : Graph) (U A B : List ℕ) : List (ℕ × ℕ) :=
  let N := 2 * U.length
  (List.range N).flatMap fun x =>
    ((List.range N).filter fun y => splitArc G U A B x y).map fun y => (x, y)

theorem splitArcs_eq_flatMap (G : Graph) (U A B : List ℕ) :
    splitArcs G U A B =
      (List.range (2 * U.length)).flatMap fun x =>
        ((List.range (2 * U.length)).filter fun y => splitArc G U A B x y).map fun y => (x, y) :=
  rfl

/-- Residual adjacency predicate `(x, y)` for unit-capacity flow `F` in the split network. -/
@[expose]
def resAdj (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ)) (x y : ℕ) : Bool :=
  (splitArc G U A B x y && !(F.any fun e => decide (e = (x, y)))) ||
    F.any fun e => decide (e = (y, x))

theorem resAdj_eq_or (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ)) (x y : ℕ) :
    resAdj G U A B F x y =
      ((splitArc G U A B x y && !(F.any fun e => decide (e = (x, y)))) ||
        F.any fun e => decide (e = (y, x))) :=
  rfl

/-- Single breadth-first relaxation step on parent array `par` in the residual network. -/
@[expose]
def resBfsStep (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ))
    (par : List (Option ℕ)) : List (Option ℕ) :=
  let N := 2 * U.length
  (List.range N).map fun y =>
    match par.getD y none with
    | some p => some p
    | none =>
      ((List.range N).filter fun x =>
        (par.getD x none).isSome && resAdj G U A B F x y).head?

theorem resBfsStep_eq_map (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ))
    (par : List (Option ℕ)) :
    resBfsStep G U A B F par =
      (List.range (2 * U.length)).map fun y =>
        match par.getD y none with
        | some p => some p
        | none =>
          ((List.range (2 * U.length)).filter fun x =>
            (par.getD x none).isSome && resAdj G U A B F x y).head? :=
  rfl

/-- Initial parent array marking every source `x` as its own parent. -/
@[expose]
def resBfsInit (U A : List ℕ) : List (Option ℕ) :=
  (List.range (2 * U.length)).map fun x => if isSource U A x then some x else none

theorem resBfsInit_eq_map (U A : List ℕ) :
    resBfsInit U A =
      (List.range (2 * U.length)).map fun x => if isSource U A x then some x else none :=
  rfl

/-- Residual BFS parent array after `2 * U.length` relaxation rounds. -/
@[expose]
def resBfs (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ)) : List (Option ℕ) :=
  (resBfsStep G U A B F)^[2 * U.length] (resBfsInit U A)

/-- Single parent-pointer backtrack step reconstructing an augmenting path from `par`. -/
@[expose]
def traceStep (par : List (Option ℕ)) (st : ℕ × List (ℕ × ℕ)) :
    ℕ × List (ℕ × ℕ) :=
  let p := (par.getD st.1 none).getD st.1
  if decide (p = st.1) then st else (p, (p, st.1) :: st.2)

theorem traceStep_eq_ite (par : List (Option ℕ)) (st : ℕ × List (ℕ × ℕ)) :
    traceStep par st =
      let p := (par.getD st.1 none).getD st.1
      if decide (p = st.1) then st else (p, (p, st.1) :: st.2) :=
  rfl

/-- Augmenting path edge list traced backward from sink `t` along parent array `par`. -/
@[expose]
def tracePath (par : List (Option ℕ)) (N t : ℕ) : List (ℕ × ℕ) :=
  ((traceStep par)^[N] (t, [])).2

/-- Symmetric-difference augmentation of unit-capacity flow `F` along augmenting path `edges`. -/
@[expose]
def augmentFlow (G : Graph) (U A B : List ℕ)
    (F edges : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  (splitArcs G U A B).filter fun e =>
    if F.any (fun f => decide (f = e)) then
      !(edges.any fun p => decide (p = (e.2, e.1)))
    else
      edges.any fun p => decide (p = e)

theorem augmentFlow_eq_filter (G : Graph) (U A B : List ℕ) (F edges : List (ℕ × ℕ)) :
    augmentFlow G U A B F edges =
      (splitArcs G U A B).filter fun e =>
        if F.any (fun f => decide (f = e)) then
          !(edges.any fun p => decide (p = (e.2, e.1)))
        else
          edges.any fun p => decide (p = e) :=
  rfl

/-- Vertex separator extracted from saturated split arcs crossing the residual BFS cut. -/
@[expose]
def extractSep (U : List ℕ) (F : List (ℕ × ℕ)) (par : List (Option ℕ)) : List ℕ :=
  let crossed := F.filter fun e => (par.getD e.1 none).isSome && !(par.getD e.2 none).isSome
  dedupNat (crossed.map fun e => U.getD (e.1 / 2) 0)

theorem extractSep_eq_dedup (U : List ℕ) (F : List (ℕ × ℕ)) (par : List (Option ℕ)) :
    extractSep U F par =
      dedupNat ((F.filter fun e =>
        (par.getD e.1 none).isSome && !(par.getD e.2 none).isSome).map fun e =>
        U.getD (e.1 / 2) 0) :=
  rfl

/-- One augmenting-path / cut-extraction iteration of the unit-capacity separator oracle. -/
@[expose]
def sepStep (G : Graph) (U A B : List ℕ)
    (st : List (ℕ × ℕ) × Option (List ℕ)) : List (ℕ × ℕ) × Option (List ℕ) :=
  match st.2 with
  | some Z => (st.1, some Z)
  | none =>
    let F := st.1
    let par := resBfs G U A B F
    let N := 2 * U.length
    let reachedSinks := (List.range N).filter fun x =>
      isSink U B x && (par.getD x none).isSome
    match reachedSinks.head? with
    | some t =>
      let edges := tracePath par N t
      (augmentFlow G U A B F edges, none)
    | none =>
      (F, some (extractSep U F par))

theorem sepStep_eq_match (G : Graph) (U A B : List ℕ) (st : List (ℕ × ℕ) × Option (List ℕ)) :
    sepStep G U A B st =
      match st.2 with
      | some Z => (st.1, some Z)
      | none =>
        let F := st.1; let par := resBfs G U A B F; let N := 2 * U.length
        match ((List.range N).filter fun x =>
            isSink U B x && (par.getD x none).isSome).head? with
        | some t => (augmentFlow G U A B F (tracePath par N t), none)
        | none => (F, some (extractSep U F par)) :=
  rfl

/-- Unit-capacity split-graph augmenting-path oracle for finding an `A`-`B` vertex separator of
size at most `k` in `G[U]`. -/
@[expose]
def findVertexSep (G : Graph) (U A B : List ℕ) (k : ℕ) : Option (List ℕ) :=
  ((sepStep G U A B)^[k + 1] ([], none)).2

theorem findVertexSep_eq_snd (G : Graph) (U A B : List ℕ) (k : ℕ) :
    findVertexSep G U A B k = ((sepStep G U A B)^[k + 1] ([], none)).2 :=
  rfl


theorem resBfs_inv (G : Graph) (U A B : List ℕ) (F : List (ℕ × ℕ)) :
    ∀ d : ℕ,
      let par := (resBfsStep G U A B F)^[d] (resBfsInit U A)
      par.length = 2 * U.length ∧
      (∀ x < 2 * U.length, isSource U A x = true → par.getD x none = some x) ∧
      (∀ x < 2 * U.length, ∀ p, par.getD x none = some p →
        p < 2 * U.length ∧
        (p = x → isSource U A x = true) ∧
        (p ≠ x → ∃ d' < d,
          (((resBfsStep G U A B F)^[d'] (resBfsInit U A)).getD p none).isSome = true ∧
          resAdj G U A B F p x = true ∧
          ∀ d'' ≤ d',
            (((resBfsStep G U A B F)^[d''] (resBfsInit U A)).getD x none).isSome = false)) := by
  intro d
  induction d with
  | zero =>
    simp only [Function.iterate_zero, id_eq, resBfsInit, List.length_map, List.length_range,
      true_and]
    refine ⟨fun x hx hs => ?_, fun x hx p hp => ?_⟩
    · rw [list_getD_eq_getElem _ _ _ (by simp [hx])]
      simp [hs]
    · rw [list_getD_eq_getElem _ _ _ (by simp [hx])] at hp
      simp only [List.getElem_map, List.getElem_range] at hp
      split_ifs at hp with hs
      have rfl' := Option.some.inj hp
      subst rfl'
      exact ⟨hx, fun _ => hs, fun h => absurd rfl h⟩
  | succ d ih =>
    obtain ⟨hlen, hsrc, hpar⟩ := ih
    set par := (resBfsStep G U A B F)^[d] (resBfsInit U A)
    have hstep_eq : (resBfsStep G U A B F)^[d + 1] (resBfsInit U A) =
        resBfsStep G U A B F par := Function.iterate_succ_apply' _ d _
    rw [hstep_eq]
    have hlen' : (resBfsStep G U A B F par).length = 2 * U.length := by
      unfold resBfsStep; simp
    refine ⟨hlen', fun x hx hs => ?_, fun x hx p hp => ?_⟩
    · unfold resBfsStep
      rw [list_getD_eq_getElem _ _ _ (by simp [hx])]
      simp only [List.getElem_map, List.getElem_range, hsrc x hx hs]
    · unfold resBfsStep at hp
      rw [list_getD_eq_getElem _ _ _ (by simp [hx])] at hp
      simp only [List.getElem_map, List.getElem_range] at hp
      cases hprev : par.getD x none with
      | some p₀ =>
        rw [hprev] at hp
        have heq := Option.some.inj hp
        subst heq
        obtain ⟨hp_lt, h1, h2⟩ := hpar x hx p₀ hprev
        exact ⟨hp_lt, h1, fun hne => by
          obtain ⟨d', hd', h3, h4, h5⟩ := h2 hne
          exact ⟨d', Nat.lt_succ_of_lt hd', h3, h4, h5⟩⟩
      | none =>
        rw [hprev] at hp
        have hmem := List.mem_of_head? hp
        simp only [List.mem_filter, List.mem_range, Bool.and_eq_true] at hmem
        obtain ⟨hp_lt, hp_some, hadj⟩ := hmem
        have hne : p ≠ x := fun heq => by
          subst heq
          rw [hprev] at hp_some
          cases hp_some
        refine ⟨hp_lt, fun h => absurd h hne, fun _ => ⟨d, Nat.lt_succ_self d, hp_some, hadj, ?_⟩⟩
        intro d'' hd''
        by_contra hsome
        have hs' : (((resBfsStep G U A B F)^[d''] (resBfsInit U A)).getD x none).isSome = true :=
          Bool.eq_true_of_not_eq_false hsome
        have hmono : ∀ m n, m ≤ n →
            ∀ y < 2 * U.length,
              (((resBfsStep G U A B F)^[m] (resBfsInit U A)).getD y none).isSome = true →
              (((resBfsStep G U A B F)^[n] (resBfsInit U A)).getD y none).isSome = true := by
          intro m n hmn
          induction hmn with
          | refl => intro _ _ h; exact h
          | @step k _ ihk =>
            intro y hy hmy
            have hk := ihk y hy hmy
            rw [Function.iterate_succ_apply']
            set cur := (resBfsStep G U A B F)^[k] (resBfsInit U A)
            unfold resBfsStep
            rw [list_getD_eq_getElem _ _ _ (by simp [hy])]
            simp only [List.getElem_map, List.getElem_range]
            obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hk
            rw [hq]; rfl
        have hreach := hmono d'' d hd'' x hx hs'
        change (par.getD x none).isSome = true at hreach
        rw [hprev] at hreach
        cases hreach


/-! ### 4. Polynomial-time computability of `findVertexSep` (unary `k`) -/

private theorem polyBounded_encOption_list {α : Type} {encIn : α ↪ List Bool}
    {N : α → ℕ} {f : α → List (Option ℕ)}
    (_hN_pb : PolyBounded (fun x => (encIn x).length) N)
    (hlen : ∀ x, (f x).length ≤ N x)
    (hval : ∀ x, ∀ o ∈ f x, ∀ v, o = some v → v ≤ N x) :
    ∀ x, (encList (encOption encNat) (f x)).length ≤
      N x * (2 * (N x + 2) + 1) := by
  intro x
  refine (length_encList_le (encOption encNat) (f x) (b := N x + 2) ?_).trans
    (Nat.mul_le_mul_right _ (hlen x))
  intro o ho
  cases o with
  | none => simp only [encOption_none, List.length_nil]; omega
  | some v =>
    simp only [encOption_some, List.length_cons]
    have hle := length_encNat_le_log2 (hval x (some v) ho v rfl)
    have hlog : Nat.log2 (N x) ≤ N x := Nat.log2_le_self (N x)
    omega

private theorem computableInPolyTime_isSource :
    ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => isSource q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encBool := by
  unfold isSource
  let encQ := encPair (encPair (encList encNat) (encList encNat)) encNat
  have h1 := ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encNat
  have hU := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp h1
  have hA := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp h1
  have hx := ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encNat
  have hmod := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hx (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  have hget := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hU
    (ComputableInPolyTime.binary_div' hx (ComputableInPolyTime.const 2))
  have hany : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => q.1.2.any fun a => decide (a = q.1.1.getD (q.2 / 2) 0))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hA ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encQ encNat)
      (hget.comp (ComputableInPolyTime.fst encQ encNat))
  exact ComputableInPolyTime.bool_and' hmod hany

private theorem computableInPolyTime_isSink :
    ComputableInPolyTime (fun q : (List ℕ × List ℕ) × ℕ => isSink q.1.1 q.1.2 q.2)
      (encPair (encPair (encList encNat) (encList encNat)) encNat) encBool := by
  unfold isSink
  let encQ := encPair (encPair (encList encNat) (encList encNat)) encNat
  have h1 := ComputableInPolyTime.fst (encPair (encList encNat) (encList encNat)) encNat
  have hU := (ComputableInPolyTime.fst (encList encNat) (encList encNat)).comp h1
  have hB := (ComputableInPolyTime.snd (encList encNat) (encList encNat)).comp h1
  have hx := ComputableInPolyTime.snd (encPair (encList encNat) (encList encNat)) encNat
  have hmod := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hx (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 1)
  have hget := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hU
    (ComputableInPolyTime.binary_div' hx (ComputableInPolyTime.const 2))
  have hany : ComputableInPolyTime
      (fun q : (List ℕ × List ℕ) × ℕ => q.1.2.any fun b => decide (b = q.1.1.getD (q.2 / 2) 0))
      encQ encBool := by
    refine ComputableInPolyTime.anyWithInput hB ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd encQ encNat)
      (hget.comp (ComputableInPolyTime.fst encQ encNat))
  exact ComputableInPolyTime.bool_and' hmod hany

/-- Input context `(((G, U), A), B)` for the split-graph separator oracle. -/
abbrev SepCtx := ((Graph × List ℕ) × List ℕ) × List ℕ

/-- Binary encoding of `SepCtx`. -/
abbrev encSepCtx : SepCtx ↪ List Bool :=
  encPair (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat)

private theorem computableInPolyTime_splitArc :
    ComputableInPolyTime
      (fun q : (SepCtx × ℕ) × ℕ => splitArc q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair encSepCtx encNat) encNat) encBool := by
  unfold splitArc
  let encR := encPair (encPair encSepCtx encNat) encNat
  have hctx := (ComputableInPolyTime.fst encSepCtx encNat).comp
    (ComputableInPolyTime.fst (encPair encSepCtx encNat) encNat)
  have hG := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx))
  have hU := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx))
  have hA := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx)
  have hB := (ComputableInPolyTime.snd _ _).comp hctx
  have hx := (ComputableInPolyTime.snd encSepCtx encNat).comp
    (ComputableInPolyTime.fst (encPair encSepCtx encNat) encNat)
  have hy := ComputableInPolyTime.snd (encPair encSepCtx encNat) encNat
  have hxmod := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hx (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  have hthen := ComputableInPolyTime.decide_eq' hy
    (ComputableInPolyTime.binary_add' hx (ComputableInPolyTime.const 1))
  have hi := ComputableInPolyTime.binary_div' hx (ComputableInPolyTime.const 2)
  have hj := ComputableInPolyTime.binary_div' hy (ComputableInPolyTime.const 2)
  have hu := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hU hi
  have hv := ComputableInPolyTime.listGetD_binary (encA := encNat) 0 hU hj
  have hymod := ComputableInPolyTime.decide_eq'
    (ComputableInPolyTime.binary_mod' hy (ComputableInPolyTime.const 2))
    (ComputableInPolyTime.const 0)
  have hne : ComputableInPolyTime
      (fun q : (SepCtx × ℕ) × ℕ => decide (q.1.2 / 2 ≠ q.2 / 2)) encR encBool :=
    (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.decide_eq' hi hj)).of_enc_eq
      fun q => by dsimp only [Function.comp_apply]; by_cases h : q.1.2 / 2 = q.2 / 2 <;> simp [h]
  have hadj := Graph.computableInPolyTime_adjBool_comp hG hu hv
  have hnotB : ComputableInPolyTime
      (fun q : (SepCtx × ℕ) × ℕ =>
        !(q.1.1.2.any fun b => decide (b = q.1.1.1.1.2.getD (q.1.2 / 2) 0))) encR encBool := by
    refine ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hB ?_)
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      (hu.comp (ComputableInPolyTime.fst _ _))
  have hnotA : ComputableInPolyTime
      (fun q : (SepCtx × ℕ) × ℕ =>
        !(q.1.1.1.2.any fun a => decide (a = q.1.1.1.1.2.getD (q.2 / 2) 0))) encR encBool := by
    refine ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.anyWithInput hA ?_)
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      (hv.comp (ComputableInPolyTime.fst _ _))
  have helse := ComputableInPolyTime.bool_and'
    (ComputableInPolyTime.bool_and'
      (ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' hymod hne) hadj) hnotB)
    hnotA
  exact ComputableInPolyTime.ite hxmod hthen helse

private theorem computableInPolyTime_splitArcs :
    ComputableInPolyTime (fun c : SepCtx => splitArcs c.1.1.1 c.1.1.2 c.1.2 c.2)
      encSepCtx (encList (encPair encNat encNat)) := by
  unfold splitArcs
  have hU : ComputableInPolyTime (fun c : SepCtx => c.1.1.2) encSepCtx (encList encNat) :=
    (ComputableInPolyTime.snd encGraph (encList encNat)).comp
      ((ComputableInPolyTime.fst (encPair encGraph (encList encNat)) (encList encNat)).comp
        (ComputableInPolyTime.fst
          (encPair (encPair encGraph (encList encNat)) (encList encNat)) (encList encNat)))
  have hN : ComputableInPolyTime (fun c : SepCtx => 2 * c.1.1.2.length) encSepCtx encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encNat).comp hU)
  have hrng : ComputableInPolyTime (fun c : SepCtx => List.range (2 * c.1.1.2.length))
      encSepCtx (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hN)).of_enc_eq fun _ => by simp
  refine ComputableInPolyTime.flatMapWithInput hrng ?_
  have hc := ComputableInPolyTime.fst encSepCtx encNat
  have hx := ComputableInPolyTime.snd encSepCtx encNat
  have hfilt : ComputableInPolyTime
      (fun q : SepCtx × ℕ =>
        (List.range (2 * q.1.1.1.2.length)).filter fun y =>
          splitArc q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 y)
      (encPair encSepCtx encNat) (encList encNat) :=
    ComputableInPolyTime.filterWithInput (hrng.comp hc) computableInPolyTime_splitArc
  exact ComputableInPolyTime.mapWithInput hfilt
    ((hx.comp (ComputableInPolyTime.fst (encPair encSepCtx encNat) encNat)).prod
      (ComputableInPolyTime.snd (encPair encSepCtx encNat) encNat))

private theorem computableInPolyTime_resAdj :
    ComputableInPolyTime
      (fun q : ((SepCtx × List (ℕ × ℕ)) × ℕ) × ℕ =>
        resAdj q.1.1.1.1.1.1 q.1.1.1.1.1.2 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair (encPair (encPair encSepCtx (encList (encPair encNat encNat))) encNat) encNat)
      encBool := by
  unfold resAdj
  let encP := encPair encSepCtx (encList (encPair encNat encNat))
  let encQ := encPair encP encNat
  let encR := encPair encQ encNat
  have hq := ComputableInPolyTime.fst encQ encNat
  have hy := ComputableInPolyTime.snd encQ encNat
  have hp := (ComputableInPolyTime.fst encP encNat).comp hq
  have hx := (ComputableInPolyTime.snd encP encNat).comp hq
  have hctx := (ComputableInPolyTime.fst encSepCtx (encList (encPair encNat encNat))).comp hp
  have hF := (ComputableInPolyTime.snd encSepCtx (encList (encPair encNat encNat))).comp hp
  have hsp := computableInPolyTime_splitArc.comp ((hctx.prod hx).prod hy)
  have hinF : ComputableInPolyTime
      (fun r : ((SepCtx × List (ℕ × ℕ)) × ℕ) × ℕ =>
        r.1.1.2.any fun e => decide (e = (r.1.2, r.2))) encR encBool := by
    refine ComputableInPolyTime.anyWithInput hF ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      ((hx.prod hy).comp (ComputableInPolyTime.fst _ _))
  have hrevF : ComputableInPolyTime
      (fun r : ((SepCtx × List (ℕ × ℕ)) × ℕ) × ℕ =>
        r.1.1.2.any fun e => decide (e = (r.2, r.1.2))) encR encBool := by
    refine ComputableInPolyTime.anyWithInput hF ?_
    exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
      ((hy.prod hx).comp (ComputableInPolyTime.fst _ _))
  exact ComputableInPolyTime.bool_or'
    (ComputableInPolyTime.bool_and' hsp (ComputableInPolyTime.bool_not.comp hinF)) hrevF

private theorem computableInPolyTime_resBfs :
    ComputableInPolyTime
      (fun p : SepCtx × List (ℕ × ℕ) => resBfs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair encSepCtx (encList (encPair encNat encNat))) (encList (encOption encNat)) := by
  unfold resBfs
  let encP := encPair encSepCtx (encList (encPair encNat encNat))
  have hctx := ComputableInPolyTime.fst encSepCtx (encList (encPair encNat encNat))
  have hU : ComputableInPolyTime (fun p : SepCtx × List (ℕ × ℕ) => p.1.1.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hctx))
  have hA : ComputableInPolyTime (fun p : SepCtx × List (ℕ × ℕ) => p.1.1.2)
      encP (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hctx)
  have hN : ComputableInPolyTime (fun p : SepCtx × List (ℕ × ℕ) => 2 * p.1.1.1.2.length)
      encP encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encNat).comp hU)
  have hrng : ComputableInPolyTime
      (fun p : SepCtx × List (ℕ × ℕ) => List.range (2 * p.1.1.1.2.length))
      encP (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hN)).of_enc_eq fun _ => by simp
  have hinit : ComputableInPolyTime
      (fun p : SepCtx × List (ℕ × ℕ) => resBfsInit p.1.1.1.2 p.1.1.2)
      encP (encList (encOption encNat)) := by
    unfold resBfsInit
    refine ComputableInPolyTime.mapWithInput hrng ?_
    have hp := ComputableInPolyTime.fst encP encNat
    have hx := ComputableInPolyTime.snd encP encNat
    have hsrc := computableInPolyTime_isSource.comp (((hU.comp hp).prod (hA.comp hp)).prod hx)
    have hnone : ComputableInPolyTime (fun _ : (SepCtx × List (ℕ × ℕ)) × ℕ => (none : Option ℕ))
        (encPair encP encNat) (encOption encNat) := ComputableInPolyTime.const none
    exact ComputableInPolyTime.ite hsrc ((ComputableInPolyTime.optionSome encNat).comp hx) hnone
  have hstep : ComputableInPolyTime
      (fun q : (SepCtx × List (ℕ × ℕ)) × List (Option ℕ) =>
        resBfsStep q.1.1.1.1.1 q.1.1.1.1.2 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair encP (encList (encOption encNat))) (encList (encOption encNat)) := by
    unfold resBfsStep
    let encQ := encPair encP (encList (encOption encNat))
    have hp := ComputableInPolyTime.fst encP (encList (encOption encNat))
    have hpar := ComputableInPolyTime.snd encP (encList (encOption encNat))
    refine ComputableInPolyTime.mapWithInput (hrng.comp hp) ?_
    let encR := encPair encQ encNat
    have hq := ComputableInPolyTime.fst encQ encNat
    have hy := ComputableInPolyTime.snd encQ encNat
    have hcur := ComputableInPolyTime.listGetD_binary (encA := encOption encNat) none
      (hpar.comp hq) hy
    have hcand : ComputableInPolyTime
        (fun r : ((SepCtx × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
          ((List.range (2 * r.1.1.1.1.1.2.length)).filter fun x =>
            (r.1.2.getD x none).isSome &&
              resAdj r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 x r.2).head?)
        encR (encOption encNat) := by
      have hflt : ComputableInPolyTime
          (fun r : ((SepCtx × List (ℕ × ℕ)) × List (Option ℕ)) × ℕ =>
            (List.range (2 * r.1.1.1.1.1.2.length)).filter fun x =>
              (r.1.2.getD x none).isSome &&
                resAdj r.1.1.1.1.1.1 r.1.1.1.1.1.2 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 x r.2)
          encR (encList encNat) := by
        refine ComputableInPolyTime.filterWithInput (hrng.comp (hp.comp hq)) ?_
        have hr := ComputableInPolyTime.fst encR encNat
        have hx := ComputableInPolyTime.snd encR encNat
        have hxsome := ComputableInPolyTime.optionIsSome (encB := encNat)
          (ComputableInPolyTime.listGetD_binary (encA := encOption encNat) none
            (hpar.comp (hq.comp hr)) hx)
        have hadj := computableInPolyTime_resAdj.comp
          ((((hp.comp (hq.comp hr)).prod hx).prod (hy.comp hr)))
        exact ComputableInPolyTime.bool_and' hxsome hadj
      have hhead : ComputableInPolyTime (fun l : List ℕ => l.head?)
          (encList encNat) (encOption encNat) := by
        have hhd := ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) (0 : ℕ)
        have hemp := ComputableInPolyTime.listIsEmpty' encNat
        have hnone : ComputableInPolyTime (fun _ : List ℕ => (none : Option ℕ))
            (encList encNat) (encOption encNat) := ComputableInPolyTime.const none
        exact (ComputableInPolyTime.ite hemp hnone
          ((ComputableInPolyTime.optionSome encNat).comp hhd)).of_enc_eq fun l => by
            cases l <;> rfl
      exact hhead.comp hflt
    exact (ComputableInPolyTime.ite
      (ComputableInPolyTime.optionIsSome (encB := encNat) hcur) hcur hcand).of_enc_eq fun r => by
        dsimp only [Function.comp_apply]
        have haux : ∀ (o c : Option ℕ),
            (match o with | some p => some p | none => c) =
              if o.isSome = true then o else c := fun o _ => by cases o <;> rfl
        exact congrArg (encOption encNat) (haux _ _)
  have hN_le : ∀ p : SepCtx × List (ℕ × ℕ), 2 * p.1.1.1.2.length ≤ 2 * (encP p).length := by
    intro p
    have h1 : p.1.1.1.2.length ≤ (encList encNat p.1.1.1.2).length :=
      length_le_length_encList encNat _
    have h2 : (encList encNat p.1.1.1.2).length ≤ (encP p).length := by
      simp only [encP, encSepCtx, length_encPair]; omega
    omega
  have hbound_pb : PolyBounded (fun p : SepCtx × List (ℕ × ℕ) => (encP p).length)
      (fun p => (2 * p.1.1.1.2.length) * (2 * (2 * p.1.1.1.2.length + 2) + 1)) := by
    refine PolyBounded.of_forall_le 20 2 fun p => ?_
    have h := hN_le p
    nlinarith
  refine ComputableInPolyTime.iterateWith (ComputableInPolyTime.id' (encIn := encP)) hN hinit hstep
    hbound_pb fun p i _ => ?_
  have hinv := resBfs_inv p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2 i
  refine polyBounded_encOption_list (encIn := encP)
    (N := fun q => 2 * q.1.1.1.2.length)
    (f := fun q => (resBfsStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)^[i]
      (resBfsInit q.1.1.1.2 q.1.1.2))
    (PolyBounded.of_forall_le 2 1 fun q => by
      have := hN_le q; simp only [pow_one]; omega)
    (fun q => (resBfs_inv q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 i).1.le)
    (fun q o ho v hv => by
      subst hv
      obtain ⟨j, hj, hget⟩ := List.mem_iff_getElem.mp ho
      have hlen := (resBfs_inv q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 i).1
      have hget' : ((resBfsStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)^[i]
          (resBfsInit q.1.1.1.2 q.1.1.2)).getD j none = some v := by
        rw [list_getD_eq_getElem _ _ _ hj, hget]
      exact ((resBfs_inv q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2 i).2.2 j
        (by omega) v hget').1.le) p

private theorem computableInPolyTime_tracePath :
    ComputableInPolyTime (fun q : (List (Option ℕ) × ℕ) × ℕ => tracePath q.1.1 q.1.2 q.2)
      (encPair (encPair (encList (encOption encNat)) encUnary) encNat)
      (encList (encPair encNat encNat)) := by
  unfold tracePath
  let encQ := encPair (encPair (encList (encOption encNat)) encUnary) encNat
  let encS := encPair encNat (encList (encPair encNat encNat))
  have hpar := (ComputableInPolyTime.fst (encList (encOption encNat)) encUnary).comp
    (ComputableInPolyTime.fst (encPair (encList (encOption encNat)) encUnary) encNat)
  have hN := (ComputableInPolyTime.snd (encList (encOption encNat)) encUnary).comp
    (ComputableInPolyTime.fst (encPair (encList (encOption encNat)) encUnary) encNat)
  have ht := ComputableInPolyTime.snd (encPair (encList (encOption encNat)) encUnary) encNat
  have hnil : ComputableInPolyTime (fun _ : (List (Option ℕ) × ℕ) × ℕ => ([] : List (ℕ × ℕ)))
      encQ (encList (encPair encNat encNat)) := ComputableInPolyTime.const []
  have hinit : ComputableInPolyTime
      (fun q : (List (Option ℕ) × ℕ) × ℕ => (q.2, ([] : List (ℕ × ℕ))))
      encQ encS := ht.prod hnil
  have hstep : ComputableInPolyTime
      (fun r : List (Option ℕ) × (ℕ × List (ℕ × ℕ)) => traceStep r.1 r.2)
      (encPair (encList (encOption encNat)) encS) encS := by
    unfold traceStep
    let encR := encPair (encList (encOption encNat)) encS
    have hr1 := ComputableInPolyTime.fst (encList (encOption encNat)) encS
    have hr2 := ComputableInPolyTime.snd (encList (encOption encNat)) encS
    have hcur := (ComputableInPolyTime.fst encNat (encList (encPair encNat encNat))).comp hr2
    have hes := (ComputableInPolyTime.snd encNat (encList (encPair encNat encNat))).comp hr2
    have hopt := ComputableInPolyTime.listGetD_binary (encA := encOption encNat) none hr1 hcur
    have hp : ComputableInPolyTime
        (fun r : List (Option ℕ) × (ℕ × List (ℕ × ℕ)) => (r.1.getD r.2.1 none).getD r.2.1)
        encR encNat :=
      (ComputableInPolyTime.optionElimWithInput (body := fun _ x => x) hopt hcur
        (ComputableInPolyTime.snd encR encNat)).of_enc_eq fun r => by
          dsimp only [Function.comp_apply]
          congr 1
          cases r.1.getD r.2.1 none <;> rfl
    have heq := ComputableInPolyTime.decide_eq' hp hcur
    have hcons := (ComputableInPolyTime.cons (encPair encNat encNat)).comp
      ((hp.prod hcur).prod hes)
    exact ComputableInPolyTime.ite heq hr2 (hp.prod hcons)
  -- Bound encoded size: every `p` is either `q.2` or an element of `q.1.1`,
  -- so `(encNat p).length ≤ (encQ q).length`.
  have hstep_inv : ∀ q : (List (Option ℕ) × ℕ) × ℕ, ∀ i,
      let st := (traceStep q.1.1)^[i] (q.2, [])
      (encNat st.1).length ≤ (encQ q).length ∧
      st.2.length ≤ i ∧
      ∀ e ∈ st.2, (encNat e.1).length ≤ (encQ q).length ∧
        (encNat e.2).length ≤ (encQ q).length := by
    intro q i
    have hget_le : ∀ x, (encNat x).length ≤ (encQ q).length →
        (encNat ((q.1.1.getD x none).getD x)).length ≤ (encQ q).length := by
      intro x hx
      cases h : q.1.1.getD x none with
      | none => simpa using hx
      | some v =>
        simp only [Option.getD_some]
        have hv_mem : some v ∈ q.1.1 := by
          by_cases hxlt : x < q.1.1.length
          · rw [list_getD_eq_getElem _ _ _ hxlt] at h; exact h ▸ List.getElem_mem hxlt
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_eq_none (Nat.le_of_not_lt hxlt)] at h
            cases h
        have h1 : (encNat v).length ≤ (encList (encOption encNat) q.1.1).length := by
          have hsum := sum_length_le_length_encList (enc := encOption encNat) q.1.1
          have hmem : (encOption encNat (some v)).length ≤
              (q.1.1.map fun a => (encOption encNat a).length).sum :=
            List.single_le_sum (fun _ _ => Nat.zero_le _) _
              (List.mem_map.mpr ⟨some v, hv_mem, rfl⟩)
          have hoptLen : (encOption encNat (some v)).length = 1 + (encNat v).length := by
            simp only [encOption_some, List.length_cons]; omega
          omega
        have h2 : (encList (encOption encNat) q.1.1).length ≤ (encQ q).length := by
          simp only [encQ, length_encPair]; omega
        omega
    induction i with
    | zero =>
      refine ⟨?_, Nat.zero_le _, fun _ h => absurd h (List.not_mem_nil)⟩
      simp only [Function.iterate_zero, id_eq, encQ, length_encPair]; omega
    | succ i ihi =>
      rw [Function.iterate_succ_apply']
      obtain ⟨h1, h2, h3⟩ := ihi
      set st := (traceStep q.1.1)^[i] (q.2, [])
      unfold traceStep
      dsimp only
      split_ifs
      · exact ⟨h1, Nat.le_succ_of_le h2, h3⟩
      · refine ⟨hget_le _ h1, by simp only [List.length_cons]; omega, fun e he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨hget_le _ h1, h1⟩
        · exact h3 e he'
  have hN_le : ∀ q : (List (Option ℕ) × ℕ) × ℕ, q.1.2 ≤ (encQ q).length := fun q => by
    have hulen : (encUnary q.1.2).length = q.1.2 := List.length_replicate
    simp only [encQ, length_encPair]
    omega
  have hbound : PolyBounded (fun q : (List (Option ℕ) × ℕ) × ℕ => (encQ q).length)
      (fun q => 2 * (encQ q).length + 1 +
        (encQ q).length * (2 * (3 * (encQ q).length + 1) + 1)) := by
    refine PolyBounded.of_forall_le 20 2 fun q => ?_
    nlinarith
  have hiter := ComputableInPolyTime.iterateWith hpar hN hinit hstep hbound fun q i hi => by
    obtain ⟨h1, h2, h3⟩ := hstep_inv q i
    have hN' := hN_le q
    rw [length_encPair]
    have hl : (encList (encPair encNat encNat) (((traceStep q.1.1)^[i] (q.2, [])).2)).length ≤
        (encQ q).length * (2 * (3 * (encQ q).length + 1) + 1) := by
      refine (length_encList_le (encPair encNat encNat) _ (b := 3 * (encQ q).length + 1) ?_).trans
        (Nat.mul_le_mul_right _ (h2.trans (hi.trans hN')))
      intro e he
      rw [length_encPair]
      have := h3 e he
      omega
    dsimp only [Function.comp_apply]
    omega
  exact (ComputableInPolyTime.snd encNat (encList (encPair encNat encNat))).comp hiter

private theorem computableInPolyTime_sepStep :
    ComputableInPolyTime
      (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) =>
        sepStep q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2)
      (encPair encSepCtx (encPair (encList (encPair encNat encNat)) (encOption (encList encNat))))
      (encPair (encList (encPair encNat encNat)) (encOption (encList encNat))) := by
  unfold sepStep
  let encF := encList (encPair encNat encNat)
  let encS := encPair encF (encOption (encList encNat))
  let encQ := encPair encSepCtx encS
  have hctx := ComputableInPolyTime.fst encSepCtx encS
  have hst := ComputableInPolyTime.snd encSepCtx encS
  have hF := (ComputableInPolyTime.fst encF (encOption (encList encNat))).comp hst
  have hdone := (ComputableInPolyTime.snd encF (encOption (encList encNat))).comp hst
  have hU : ComputableInPolyTime (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) => q.1.1.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp hctx))
  have hB : ComputableInPolyTime (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) => q.1.2)
      encQ (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp hctx
  have hN : ComputableInPolyTime
      (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) => 2 * q.1.1.1.2.length)
      encQ encUnary :=
    ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2)
      ((ComputableInPolyTime.length_list encNat).comp hU)
  have hrng : ComputableInPolyTime
      (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) => List.range (2 * q.1.1.1.2.length))
      encQ (encList encNat) :=
    ((ComputableInPolyTime.map ComputableInPolyTime.unary_to_binary).comp
      (ComputableInPolyTime.range.comp hN)).of_enc_eq fun _ => by simp
  have hpar := computableInPolyTime_resBfs.comp (hctx.prod hF)
  have hsinks : ComputableInPolyTime
      (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) =>
        (List.range (2 * q.1.1.1.2.length)).filter fun x =>
          isSink q.1.1.1.2 q.1.2 x &&
            ((resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1).getD x none).isSome)
      encQ (encList encNat) := by
    refine ComputableInPolyTime.filterWithInput hrng ?_
    have hq := ComputableInPolyTime.fst encQ encNat
    have hx := ComputableInPolyTime.snd encQ encNat
    exact ComputableInPolyTime.bool_and'
      (computableInPolyTime_isSink.comp (((hU.comp hq).prod (hB.comp hq)).prod hx))
      (ComputableInPolyTime.optionIsSome (encB := encNat)
        (ComputableInPolyTime.listGetD_binary (encA := encOption encNat) none
          (hpar.comp hq) hx))
  have hemp := (ComputableInPolyTime.listIsEmpty' encNat).comp hsinks
  have ht := (ComputableInPolyTime.headD (encA := encNat) (encL := encList encNat) (0 : ℕ)).comp
    hsinks
  have hedges := computableInPolyTime_tracePath.comp ((hpar.prod hN).prod ht)
  have haug : ComputableInPolyTime
      (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) =>
        augmentFlow q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1
          (tracePath (resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1)
            (2 * q.1.1.1.2.length)
            (((List.range (2 * q.1.1.1.2.length)).filter fun x =>
              isSink q.1.1.1.2 q.1.2 x &&
                ((resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1).getD x none).isSome).headD 0)))
      encQ encF := by
    unfold augmentFlow
    refine ComputableInPolyTime.filterWithInput (computableInPolyTime_splitArcs.comp hctx) ?_
    have hq := ComputableInPolyTime.fst encQ (encPair encNat encNat)
    have he := ComputableInPolyTime.snd encQ (encPair encNat encNat)
    have he_rev := ((ComputableInPolyTime.snd encNat encNat).comp he).prod
      ((ComputableInPolyTime.fst encNat encNat).comp he)
    have hinF : ComputableInPolyTime
        (fun r : (SepCtx × (List (ℕ × ℕ) × Option (List ℕ))) × (ℕ × ℕ) =>
          r.1.2.1.any fun f => decide (f = r.2))
        (encPair encQ (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput (hF.comp hq) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (he.comp (ComputableInPolyTime.fst _ _))
    have hrevE : ComputableInPolyTime
        (fun r : (SepCtx × (List (ℕ × ℕ) × Option (List ℕ))) × (ℕ × ℕ) =>
          !(tracePath (resBfs r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2.1)
            (2 * r.1.1.1.1.2.length)
            (((List.range (2 * r.1.1.1.1.2.length)).filter fun x =>
              isSink r.1.1.1.1.2 r.1.1.2 x &&
                ((resBfs r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2.1).getD x none).isSome
              ).headD 0)).any fun p => decide (p = (r.2.2, r.2.1)))
        (encPair encQ (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.anyWithInput (hedges.comp hq) ?_)
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (he_rev.comp (ComputableInPolyTime.fst _ _))
    have hinE : ComputableInPolyTime
        (fun r : (SepCtx × (List (ℕ × ℕ) × Option (List ℕ))) × (ℕ × ℕ) =>
          (tracePath (resBfs r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2.1)
            (2 * r.1.1.1.1.2.length)
            (((List.range (2 * r.1.1.1.1.2.length)).filter fun x =>
              isSink r.1.1.1.1.2 r.1.1.2 x &&
                ((resBfs r.1.1.1.1.1 r.1.1.1.1.2 r.1.1.1.2 r.1.1.2 r.1.2.1).getD x none).isSome
              ).headD 0)).any fun p => decide (p = r.2))
        (encPair encQ (encPair encNat encNat)) encBool := by
      refine ComputableInPolyTime.anyWithInput (hedges.comp hq) ?_
      exact ComputableInPolyTime.decide_eq' (ComputableInPolyTime.snd _ _)
        (he.comp (ComputableInPolyTime.fst _ _))
    exact ComputableInPolyTime.ite hinF hrevE hinE
  have hextr : ComputableInPolyTime
      (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) =>
        extractSep q.1.1.1.2 q.2.1 (resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1))
      encQ (encList encNat) := by
    unfold extractSep
    have hcrossed : ComputableInPolyTime
        (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) =>
          q.2.1.filter fun e =>
            ((resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1).getD e.1 none).isSome &&
              !((resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1).getD e.2 none).isSome)
        encQ encF := by
      refine ComputableInPolyTime.filterWithInput hF ?_
      have hq := ComputableInPolyTime.fst encQ (encPair encNat encNat)
      have he := ComputableInPolyTime.snd encQ (encPair encNat encNat)
      have h1 := ComputableInPolyTime.optionIsSome (encB := encNat)
        (ComputableInPolyTime.listGetD_binary (encA := encOption encNat) none
          (hpar.comp hq) ((ComputableInPolyTime.fst encNat encNat).comp he))
      have h2 := ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.optionIsSome (encB := encNat)
          (ComputableInPolyTime.listGetD_binary (encA := encOption encNat) none
            (hpar.comp hq) ((ComputableInPolyTime.snd encNat encNat).comp he)))
      exact ComputableInPolyTime.bool_and' h1 h2
    have hmapped : ComputableInPolyTime
        (fun q : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) =>
          (q.2.1.filter fun e =>
            ((resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1).getD e.1 none).isSome &&
              !((resBfs q.1.1.1.1 q.1.1.1.2 q.1.1.2 q.1.2 q.2.1).getD e.2 none).isSome).map
            fun e => q.1.1.1.2.getD (e.1 / 2) 0) encQ (encList encNat) := by
      refine ComputableInPolyTime.mapWithInput hcrossed ?_
      have hq := ComputableInPolyTime.fst encQ (encPair encNat encNat)
      have he := ComputableInPolyTime.snd encQ (encPair encNat encNat)
      exact ComputableInPolyTime.listGetD_binary (encA := encNat) 0 (hU.comp hq)
        (ComputableInPolyTime.binary_div' ((ComputableInPolyTime.fst encNat encNat).comp he)
          (ComputableInPolyTime.const 2))
    exact computableInPolyTime_dedupNat.comp hmapped
  have hnone : ComputableInPolyTime
      (fun _ : SepCtx × (List (ℕ × ℕ) × Option (List ℕ)) => (none : Option (List ℕ)))
      encQ (encOption (encList encNat)) := ComputableInPolyTime.const none
  have hnoneBranch := ComputableInPolyTime.ite hemp
    (hF.prod ((ComputableInPolyTime.optionSome (encList encNat)).comp hextr))
    (haug.prod hnone)
  exact (ComputableInPolyTime.ite
    (ComputableInPolyTime.optionIsSome (encB := encList encNat) hdone) hst hnoneBranch).of_enc_eq
    fun q => by
      rcases q with ⟨ctx, F, opt⟩
      dsimp only [Function.comp_apply]
      congr 1
      cases opt with
      | some Z => rfl
      | none =>
        have haux : ∀ (ls : List ℕ) (a : List (ℕ × ℕ) × Option (List ℕ))
            (b : ℕ → List (ℕ × ℕ) × Option (List ℕ)),
            (match ls.head? with | some t => b t | none => a) =
              if ls.isEmpty = true then a else b (ls.headD 0) := fun ls _ _ => by
                cases ls <;> rfl
        exact haux _ _ _

/-- `findVertexSep` is computable in polynomial time when `k` is encoded in unary. -/
theorem computableInPolyTime_findVertexSep :
    ComputableInPolyTime
      (fun p : SepCtx × ℕ => findVertexSep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair encSepCtx encUnary) (encOption (encList encNat)) := by
  unfold findVertexSep
  let encIn := encPair encSepCtx encUnary
  let encF := encList (encPair encNat encNat)
  let encS := encPair encF (encOption (encList encNat))
  have hctx := ComputableInPolyTime.fst encSepCtx encUnary
  have hk := ComputableInPolyTime.snd encSepCtx encUnary
  have hinit : ComputableInPolyTime
      (fun _ : SepCtx × ℕ => (([] : List (ℕ × ℕ)), (none : Option (List ℕ)))) encIn encS :=
    ComputableInPolyTime.const ([], none)
  -- State size bound: at every step `i`, `F` is a sublist of `splitArcs`, and if `done = some Z`,
  -- `Z = dedupNat (map (U.getD _ 0) _)` has length `≤ splitArcs.length` and values in `U ∪ {0}`.
  have hstate_inv : ∀ p : SepCtx × ℕ, ∀ i,
      let st := (sepStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)^[i] ([], none)
      st.1.Sublist (splitArcs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2) ∧
      match st.2 with
      | none => True
      | some Z => Z.length ≤ (splitArcs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2).length ∧
          ∀ z ∈ Z, (encNat z).length ≤ (encIn p).length := by
    intro p i
    induction i with
    | zero => exact ⟨List.nil_sublist _, trivial⟩
    | succ i ihi =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hsub, hdone⟩ := ihi
      set st := (sepStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)^[i] ([], none)
      unfold sepStep
      cases hopt : st.2 with
      | some Z =>
        rw [hopt] at hdone; exact ⟨hsub, hdone⟩
      | none =>
        dsimp only
        cases List.head? _ with
        | some t => exact ⟨List.filter_sublist, trivial⟩
        | none =>
          refine ⟨hsub, ?_, ?_⟩
          · exact (length_dedupNat_le _).trans
              ((List.length_map _).le.trans ((List.length_filter_le _ _).trans hsub.length_le))
          · intro z hz
            unfold extractSep at hz
            rw [mem_dedupNat, List.mem_map] at hz
            obtain ⟨e, he, rfl⟩ := hz
            by_cases hlt : e.1 / 2 < p.1.1.1.2.length
            · rw [list_getD_eq_getElem _ _ _ hlt]
              have hmem := List.getElem_mem hlt
              have h1 : (encNat (p.1.1.1.2[e.1 / 2])).length ≤
                  (encList encNat p.1.1.1.2).length :=
                (List.single_le_sum (fun _ _ => Nat.zero_le _) _
                  (List.mem_map.mpr ⟨_, hmem, rfl⟩)).trans
                  (sum_length_le_length_encList (enc := encNat) _)
              have h2 : (encList encNat p.1.1.1.2).length ≤ (encIn p).length := by
                simp only [encIn, encSepCtx, length_encPair]; omega
              omega
            · rw [List.getD_eq_getElem?_getD,
                List.getElem?_eq_none (Nat.le_of_not_lt hlt)]
              simp only [Option.getD_none]
              have h0 : (encNat 0).length ≤ 1 := by decide
              have hpos : 1 ≤ (encIn p).length := by simp only [encIn, length_encPair]; omega
              omega
  have hsp_pb := (computableInPolyTime_splitArcs.comp hctx).polyBounded_length
  obtain ⟨C, d, hCd⟩ := hsp_pb.exists_le
  have hbound : PolyBounded (fun p : SepCtx × ℕ => (encIn p).length)
      (fun p => 2 * (C * ((encIn p).length + 1) ^ d) + 1 +
        (1 + (C * ((encIn p).length + 1) ^ d) * (2 * (encIn p).length + 1))) := by
    refine PolyBounded.of_forall_le (6 * C + 4) (d + 1) fun p => ?_
    set L := (encIn p).length
    have hpow : (L + 1) ^ d * (2 * L + 1) ≤ 2 * (L + 1) ^ (d + 1) := by
      have h1 : (L + 1) ^ d * (2 * L + 1) ≤ (L + 1) ^ d * (2 * (L + 1)) :=
        Nat.mul_le_mul_left _ (by omega)
      have h2 : (L + 1) ^ d * (2 * (L + 1)) = 2 * (L + 1) ^ (d + 1) := by
        rw [pow_succ]; nlinarith
      omega
    have hpow2 : (L + 1) ^ d ≤ (L + 1) ^ (d + 1) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_succ d)
    have hpow3 : 1 ≤ (L + 1) ^ (d + 1) := Nat.one_le_pow _ _ (by omega)
    nlinarith
  have hiter := ComputableInPolyTime.iterateWith
    (step := fun (c : SepCtx) => sepStep c.1.1.1 c.1.1.2 c.1.2 c.2)
    hctx (ComputableInPolyTime.unary_succ.comp hk)
    hinit computableInPolyTime_sepStep hbound fun p i _ => by
      obtain ⟨hsub, hdone⟩ := hstate_inv p i
      have hsp_le : (encF (splitArcs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)).length ≤
          C * ((encIn p).length + 1) ^ d := hCd p
      have hlen_sp : (splitArcs p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2).length ≤
          C * ((encIn p).length + 1) ^ d :=
        (length_le_length_encList _ _).trans hsp_le
      rw [length_encPair]
      have h1 : (encF ((sepStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)^[i] ([], none)).1).length ≤
          C * ((encIn p).length + 1) ^ d :=
        (length_encList_sublist _ hsub).trans hsp_le
      have h2 : (encOption (encList encNat)
          ((sepStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)^[i] ([], none)).2).length ≤
          1 + (C * ((encIn p).length + 1) ^ d) * (2 * (encIn p).length + 1) := by
        cases hopt : ((sepStep p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2)^[i] ([], none)).2 with
        | none => simp only [encOption_none, List.length_nil]; omega
        | some Z =>
          rw [hopt] at hdone
          simp only [encOption_some, List.length_cons]
          have hZenc := (length_encList_le encNat Z (b := (encIn p).length) hdone.2).trans
            (Nat.mul_le_mul_right _ (hdone.1.trans hlen_sp))
          omega
      omega
  exact (ComputableInPolyTime.snd encF (encOption (encList encNat))).comp hiter


end

end Papers.arxiv_1708_03853
