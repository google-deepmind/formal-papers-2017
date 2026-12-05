module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "On partitioning the edges of
   an infinite digraph into directed cycles", arXiv:1704.08830 (v5),
   https://arxiv.org/abs/1704.08830. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1704_08830.ElementarySubmodel

import Mathlib.SetTheory.ZFC.Ordinal

/-!
# First-Order Set-Theoretic Formulas and Basic Submodel Reflection

This module constructs the explicit finite list `paperSigma` of formulas in
`FirstOrder.Language.set` required in Sections 3 and 4 of Attila Joó's paper (`arXiv:1704.08830v5`,
*Advances in Combinatorics*, 2021, No. 2, `doi:10.19086/aic.18702`), defines the induced submodel
multigraph `submodelGraph` ($G(M) = (V \cap M, E \cap M)$), and establishes basic ZFC,
cardinal-bijection, graph-encoding, edge-deletion, and witness-extraction reflection lemmas for any
`paperSigma`-elementary submodel `M : ZFSet.{u}` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_1704_08830.submodelGraph`: induced submodel multigraph `G(M)`.
* `Papers.arxiv_1704_08830.paperSigma`: explicit finite list $\Sigma$ of
  $\mathcal{L}_{\in}$-formulas used across Sections 3 and 4.
* `Papers.arxiv_1704_08830.IsZFBijection`, `Papers.arxiv_1704_08830.IsCardBijection`,
  `Papers.arxiv_1704_08830.IsGraphSepSet`, `Papers.arxiv_1704_08830.IsMinSepWitness`,
  `Papers.arxiv_1704_08830.IsWalkSeq`, `Papers.arxiv_1704_08830.IsDirReach`: ZFC set-level
  predicates reflected by `paperSigma`.
* `Papers.arxiv_1704_08830.IsSigmaElementary.encodeGraph_deleteEdges_mem`,
  `Papers.arxiv_1704_08830.IsSigmaElementary.encodeDigraph_deleteEdges_mem`: closure of `M`
  under multigraph and digraph edge deletion `G \ N` and `D \ N`.
* `Papers.arxiv_1704_08830.IsSigmaElementary.reflect_cardBijection`,
  `Papers.arxiv_1704_08830.IsSigmaElementary.reflect_minSepWitness`,
  `Papers.arxiv_1704_08830.IsSigmaElementary.reflect_walkStep`,
  `Papers.arxiv_1704_08830.IsSigmaElementary.reflect_reachWalkSeq`,
  `Papers.arxiv_1704_08830.IsSigmaElementary.reflect_dirReachSet`: first-order witness
  reflection into `M`.

## Source correspondence

Source file: `Dicycle_Partition.tex` (`arXiv:1704.08830v5`):

* Section 3 (lines 191--254): `paperSigma` (the fixed finite set $\Sigma$ of formulas),
  `submodelGraph` ($G(M) := (V \cap M, E \cap M)$), `endpoints_mem_of_encodeGraph_mem`,
  `tail_head_mem_of_encodeDigraph_mem`, `reflect_cardBijection` (Proposition 4).
* Section 3, Proposition 5 (lines 255--279): `reflect_minSepWitness`.
* Section 4, Lemma 7 (lines 360--375, 417--419): `reflect_reachWalkSeq`, `reflect_dirReachSet`,
  `encodeDigraph_deleteEdges_mem`, `encodeGraph_deleteEdges_mem`.
-/

public section

namespace Papers.arxiv_1704_08830

open Cardinal FirstOrder FirstOrder.Language Set
open scoped Graph ZFSet

universe u v

/-! ### Section 1: Induced Submodel Subgraph `D(M)` -/

section SubmodelGraph

variable {α : Type u} {β : Type v}

/-- The induced submodel subgraph `submodelGraph G S T` with vertex set `V(G) ∩ S` and edges
`e ∈ E(G) ∩ T` whose endpoints both lie in `S` (corresponding to `D(M) := (V ∩ M, A ∩ M)`). -/
def submodelGraph (G : Graph α β) (S : Set α) (T : Set β) : Graph α β where
  vertexSet := V(G) ∩ S
  edgeSet := {e ∈ E(G) ∩ T | ∀ x y, G.IsLink e x y → x ∈ S ∧ y ∈ S}
  IsLink e x y := e ∈ T ∧ x ∈ S ∧ y ∈ S ∧ G.IsLink e x y
  isLink_symm := fun _ _ ↦ ⟨fun _ _ ⟨heT, hxS, hyS, hl⟩ ↦ ⟨heT, hyS, hxS, hl.symm⟩⟩
  eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ ⟨_, _, _, hl₁⟩ ⟨_, _, _, hl₂⟩ ↦
    hl₁.left_eq_or_eq hl₂
  edge_mem_iff_exists_isLink := fun e ↦ by
    refine ⟨fun ⟨⟨heE, heT⟩, hend⟩ ↦ ?_, ?_⟩
    · obtain ⟨x, y, hl⟩ := G.exists_isLink_of_mem_edgeSet heE
      exact ⟨x, y, heT, (hend x y hl).1, (hend x y hl).2, hl⟩
    · rintro ⟨x, y, heT, hxS, hyS, hl⟩
      refine ⟨⟨hl.edge_mem, heT⟩, fun x' y' hl' ↦ ?_⟩
      rcases hl.left_eq_or_eq hl' with rfl | rfl
      · exact (hl.right_unique hl') ▸ ⟨hxS, hyS⟩
      · exact (hl.right_unique hl'.symm) ▸ ⟨hyS, hxS⟩
  left_mem_of_isLink := fun _ _ _ ⟨_, hxS, _, hl⟩ ↦ ⟨hl.left_mem, hxS⟩

@[simp]
theorem vertexSet_submodelGraph (G : Graph α β) (S : Set α) (T : Set β) :
    V(submodelGraph G S T) = V(G) ∩ S := by
  rfl

@[simp]
theorem submodelGraph_isLink (G : Graph α β) (S : Set α) (T : Set β) (e : β) (x y : α) :
    (submodelGraph G S T).IsLink e x y ↔ e ∈ T ∧ x ∈ S ∧ y ∈ S ∧ G.IsLink e x y := by
  rfl

/-- `submodelGraph G S T` is a subgraph of `G`. -/
theorem submodelGraph_le (G : Graph α β) (S : Set α) (T : Set β) :
    submodelGraph G S T ≤ G :=
  ⟨inter_subset_left, fun _ _ _ ⟨_, _, _, hl⟩ ↦ hl⟩

end SubmodelGraph

/-! ### Section 2: ZFC Set-Level Predicates Reflected by `paperSigma` -/

section ZFPredicates

/-- `zf` is the Kuratowski-pair graph of a bijection between `A` and `B`. -/
def IsZFBijection (zf A B : ZFSet.{u}) : Prop :=
  (∀ p ∈ zf, ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b) ∧
  (∀ a ∈ A, ∃ b ∈ B, ZFSet.pair a b ∈ zf) ∧
  (∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ZFSet.pair a b₁ ∈ zf → ZFSet.pair a b₂ ∈ zf → b₁ = b₂) ∧
  (∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ zf) ∧
  (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B, ZFSet.pair a₁ b ∈ zf → ZFSet.pair a₂ b ∈ zf → a₁ = a₂)

/-- Definitional unfolding for `IsZFBijection`. -/
theorem isZFBijection_def (zf A B : ZFSet.{u}) :
    IsZFBijection zf A B ↔
      (∀ p ∈ zf, ∃ a ∈ A, ∃ b ∈ B, p = ZFSet.pair a b) ∧
      (∀ a ∈ A, ∃ b ∈ B, ZFSet.pair a b ∈ zf) ∧
      (∀ a ∈ A, ∀ b₁ ∈ B, ∀ b₂ ∈ B, ZFSet.pair a b₁ ∈ zf → ZFSet.pair a b₂ ∈ zf → b₁ = b₂) ∧
      (∀ b ∈ B, ∃ a ∈ A, ZFSet.pair a b ∈ zf) ∧
      (∀ a₁ ∈ A, ∀ a₂ ∈ A, ∀ b ∈ B,
        ZFSet.pair a₁ b ∈ zf → ZFSet.pair a₂ b ∈ zf → a₁ = a₂) := by
  exact Iff.rfl

/-- `(ν, zf)` witnesses a minimum-ordinal bijection (cardinal enumeration) of `X`: `ν` is an
ordinal, `zf` is a Kuratowski-pair bijection between `ν` and `X`, and no smaller ordinal `ν' ∈ ν`
admits a bijection onto `X`. -/
def IsCardBijection (X ν zf : ZFSet.{u}) : Prop :=
  ν.IsOrdinal ∧ IsZFBijection zf ν X ∧
    ∀ ν' ∈ ν, ¬ ∃ zf' : ZFSet.{u}, IsZFBijection zf' ν' X

/-- Definitional unfolding for `IsCardBijection`. -/
theorem isCardBijection_def (X ν zf : ZFSet.{u}) :
    IsCardBijection X ν zf ↔
      ν.IsOrdinal ∧ IsZFBijection zf ν X ∧
        ∀ ν' ∈ ν, ¬ ∃ zf' : ZFSet.{u}, IsZFBijection zf' ν' X := by
  exact Iff.rfl

/-- `zE'` is an edge subset of the encoded multigraph `zG` containing the cut of a vertex subset
`U` with `u ∈ U` and `v ∉ U`. -/
def IsGraphSepSet (zG u v zE' : ZFSet.{u}) : Prop :=
  ∃ zV zL : ZFSet.{u},
    zG = ZFSet.pair zV zL ∧
    (∀ e ∈ zE', ∃ x ∈ zV, ∃ y ∈ zV, ZFSet.pair e (ZFSet.pair x y) ∈ zL) ∧
    ∃ U : ZFSet.{u}, U ⊆ zV ∧ u ∈ U ∧ v ∉ U ∧
      ∀ p ∈ zL, ∀ e : ZFSet.{u}, ∀ x ∈ zV, ∀ y ∈ zV,
        p = ZFSet.pair e (ZFSet.pair x y) → x ∈ U → y ∉ U → e ∈ zE'

/-- Definitional unfolding for `IsGraphSepSet`. -/
theorem isGraphSepSet_def (zG u v zE' : ZFSet.{u}) :
    IsGraphSepSet zG u v zE' ↔
      ∃ zV zL : ZFSet.{u},
        zG = ZFSet.pair zV zL ∧
        (∀ e ∈ zE', ∃ x ∈ zV, ∃ y ∈ zV, ZFSet.pair e (ZFSet.pair x y) ∈ zL) ∧
        ∃ U : ZFSet.{u}, U ⊆ zV ∧ u ∈ U ∧ v ∉ U ∧
          ∀ p ∈ zL, ∀ e : ZFSet.{u}, ∀ x ∈ zV, ∀ y ∈ zV,
            p = ZFSet.pair e (ZFSet.pair x y) → x ∈ U → y ∉ U → e ∈ zE' := by
  exact Iff.rfl

/-- `(ν, zE', zf)` witnesses a minimum-ordinal separating edge subset between `u` and `v` in
`zG`. -/
def IsMinSepWitness (zG u v ν zE' zf : ZFSet.{u}) : Prop :=
  ν.IsOrdinal ∧ IsZFBijection zf ν zE' ∧ IsGraphSepSet zG u v zE' ∧
    ∀ ν' ∈ ν, ¬ ∃ zE'' zf' : ZFSet.{u}, IsZFBijection zf' ν' zE'' ∧ IsGraphSepSet zG u v zE''

/-- Definitional unfolding for `IsMinSepWitness`. -/
theorem isMinSepWitness_def (zG u v ν zE' zf : ZFSet.{u}) :
    IsMinSepWitness zG u v ν zE' zf ↔
      ν.IsOrdinal ∧ IsZFBijection zf ν zE' ∧ IsGraphSepSet zG u v zE' ∧
        ∀ ν' ∈ ν, ¬ ∃ zE'' zf' : ZFSet.{u},
          IsZFBijection zf' ν' zE'' ∧ IsGraphSepSet zG u v zE'' := by
  exact Iff.rfl

/-- `seq` encodes a finite `zR`-walk of length `k` from `s` to `w` in vertex set `zV` avoiding
edges in `zF₀`. -/
def IsWalkSeq (zV zR zF₀ k s w seq : ZFSet.{u}) : Prop :=
  (∃ m : ℕ, k = (m : Ordinal.{u}).toZFSet) ∧
  s ∈ zV ∧ w ∈ zV ∧
  ZFSet.pair ∅ s ∈ seq ∧ ZFSet.pair k w ∈ seq ∧
  (∀ i ∈ insert k k, ∀ x₁ ∈ zV, ∀ x₂ ∈ zV,
    ZFSet.pair i x₁ ∈ seq → ZFSet.pair i x₂ ∈ seq → x₁ = x₂) ∧
  ∀ i ∈ k, ∃ x ∈ zV, ∃ y ∈ zV, ∃ e : ZFSet.{u},
    ZFSet.pair i x ∈ seq ∧ ZFSet.pair (insert i i) y ∈ seq ∧
    ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀

/-- Definitional unfolding for `IsWalkSeq`. -/
theorem isWalkSeq_def (zV zR zF₀ k s w seq : ZFSet.{u}) :
    IsWalkSeq zV zR zF₀ k s w seq ↔
      (∃ m : ℕ, k = (m : Ordinal.{u}).toZFSet) ∧
      s ∈ zV ∧ w ∈ zV ∧
      ZFSet.pair ∅ s ∈ seq ∧ ZFSet.pair k w ∈ seq ∧
      (∀ i ∈ insert k k, ∀ x₁ ∈ zV, ∀ x₂ ∈ zV,
        ZFSet.pair i x₁ ∈ seq → ZFSet.pair i x₂ ∈ seq → x₁ = x₂) ∧
      ∀ i ∈ k, ∃ x ∈ zV, ∃ y ∈ zV, ∃ e : ZFSet.{u},
        ZFSet.pair i x ∈ seq ∧ ZFSet.pair (insert i i) y ∈ seq ∧
        ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀ := by
  exact Iff.rfl

/-- `w` is reachable from some `s ∈ zS` by an encoded directed walk in `zD` avoiding `zF₀`. -/
def IsDirReach (zD zS zF₀ w : ZFSet.{u}) : Prop :=
  ∃ zV zL zA : ZFSet.{u},
    zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧
    ∃ s ∈ zS, ∃ k seq : ZFSet.{u}, IsWalkSeq zV zA zF₀ k s w seq

/-- Definitional unfolding for `IsDirReach`. -/
theorem isDirReach_def (zD zS zF₀ w : ZFSet.{u}) :
    IsDirReach zD zS zF₀ w ↔
      ∃ zV zL zA : ZFSet.{u},
        zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        ∃ s ∈ zS, ∃ k seq : ZFSet.{u}, IsWalkSeq zV zA zF₀ k s w seq := by
  exact Iff.rfl

end ZFPredicates

/-! ### Section 3: Private First-Order Formula Combinators in `FirstOrder.Language.set` -/

section FormulaCombinators

private abbrev LTerm (n : ℕ) := Language.set.Term (Empty ⊕ Fin n)
private abbrev LForm (n : ℕ) := Language.set.BoundedFormula Empty n

private def vLast (n : ℕ) : LTerm (n + 1) := &(Fin.last n)
private def wk {n : ℕ} (t : LTerm n) : LTerm (n + 1) := t.liftAt 1 n

private def exists1 {n : ℕ} (body : LTerm (n + 1) → LForm (n + 1)) : LForm n :=
  (body (vLast n)).ex

private def bdAll1 {n : ℕ} (b : LTerm n) (body : LTerm (n + 1) → LForm (n + 1)) : LForm n :=
  BoundedFormula.bdAll b (body (vLast n))

private def bdEx1 {n : ℕ} (b : LTerm n) (body : LTerm (n + 1) → LForm (n + 1)) : LForm n :=
  BoundedFormula.bdEx b (body (vLast n))

private def fSubset {n : ℕ} (a b : LTerm n) : LForm n :=
  bdAll1 a fun z ↦ z.bdMem (wk b)

private def fIsEmpty {n : ℕ} (a : LTerm n) : LForm n :=
  bdAll1 a fun _ ↦ ⊥

private def fIsUpair {n : ℕ} (a b p : LTerm n) : LForm n :=
  (bdAll1 p fun z ↦ z.bdEqual (wk a) ⊔ z.bdEqual (wk b)) ⊓ (a.bdMem p ⊓ b.bdMem p)

private def fIsPair {n : ℕ} (a b p : LTerm n) : LForm n :=
  exists1 fun u ↦
    fIsUpair (wk a) (wk a) u ⊓
      exists1 fun v ↦
        fIsUpair (wk (wk a)) (wk (wk b)) v ⊓ fIsUpair (wk u) v (wk (wk p))

private def fIsInsert {n : ℕ} (a s t : LTerm n) : LForm n :=
  (bdAll1 t fun z ↦ z.bdEqual (wk a) ⊔ z.bdMem (wk s)) ⊓ (a.bdMem t ⊓ fSubset s t)

private def fIsOrdinal {n : ℕ} (x : LTerm n) : LForm n :=
  (bdAll1 x fun y ↦ bdAll1 y fun z ↦ z.bdMem (wk (wk x))) ⊓
    (bdAll1 x fun w ↦ bdAll1 w fun z ↦ bdAll1 z fun y ↦ y.bdMem (wk (wk w)))

private def fIsNat {n : ℕ} (x : LTerm n) : LForm n :=
  fIsOrdinal x ⊓
    (fIsEmpty x ⊔ bdEx1 x fun j ↦ fIsInsert j j (wk x)) ⊓
    bdAll1 x fun k ↦ fIsEmpty k ⊔ bdEx1 k fun j ↦ fIsInsert j j (wk k)

private def fMemPair {n : ℕ} (a b R : LTerm n) : LForm n :=
  bdEx1 R fun p ↦ fIsPair (wk a) (wk b) p

private def fMemTriple {n : ℕ} (e x y R : LTerm n) : LForm n :=
  exists1 fun xy ↦ fIsPair (wk x) (wk y) xy ⊓ fMemPair (wk e) xy (wk R)

private def fIsTriple {n : ℕ} (e x y p : LTerm n) : LForm n :=
  exists1 fun xy ↦ fIsPair (wk x) (wk y) xy ⊓ fIsPair (wk e) xy (wk p)

private def fIsBij {n : ℕ} (f X Y : LTerm n) : LForm n :=
  (bdAll1 f fun p ↦ bdEx1 (wk X) fun a ↦ bdEx1 (wk (wk Y)) fun b ↦
      fIsPair (wk a) b (wk (wk p))) ⊓
    (bdAll1 X fun a ↦ bdEx1 (wk Y) fun b ↦ fMemPair (wk a) b (wk (wk f))) ⊓
    (bdAll1 X fun a ↦ bdAll1 (wk Y) fun b₁ ↦ bdAll1 (wk (wk Y)) fun b₂ ↦
      (fMemPair (wk (wk a)) (wk b₁) (wk (wk (wk f))) ⊓
        fMemPair (wk (wk a)) b₂ (wk (wk (wk f)))).imp ((wk b₁).bdEqual b₂)) ⊓
    (bdAll1 Y fun b ↦ bdEx1 (wk X) fun a ↦ fMemPair a (wk b) (wk (wk f))) ⊓
    (bdAll1 X fun a₁ ↦ bdAll1 (wk X) fun a₂ ↦ bdAll1 (wk (wk Y)) fun b ↦
      (fMemPair (wk (wk a₁)) b (wk (wk (wk f))) ⊓
        fMemPair (wk a₂) b (wk (wk (wk f)))).imp ((wk (wk a₁)).bdEqual (wk a₂)))

private def forall1 {n : ℕ} (body : LTerm (n + 1) → LForm (n + 1)) : LForm n :=
  (body (vLast n)).all

private def fSepWithVL {n : ℕ} (zV zL u v E' : LTerm n) : LForm n :=
  (bdAll1 E' fun e ↦ bdEx1 (wk zV) fun x ↦ bdEx1 (wk (wk zV)) fun y ↦
      fMemTriple (wk (wk e)) (wk x) y (wk (wk (wk zL)))) ⊓
    exists1 fun U ↦
      fSubset U (wk zV) ⊓ ((wk u).bdMem U ⊓ ((wk v).bdMem U).not ⊓
        bdAll1 (wk zL) fun p ↦
          forall1 fun e ↦
            bdAll1 (wk (wk (wk zV))) fun x ↦
              bdAll1 (wk (wk (wk (wk zV)))) fun y ↦
                (fIsTriple (wk (wk e)) (wk x) y (wk (wk (wk p))) ⊓
                  ((wk x).bdMem (wk (wk (wk (wk U)))) ⊓
                    (y.bdMem (wk (wk (wk (wk U))))).not)).imp
                  ((wk (wk e)).bdMem (wk (wk (wk (wk (wk E')))))))

private def fSepInGraph {n : ℕ} (zG u v E' : LTerm n) : LForm n :=
  exists1 fun zV ↦ exists1 fun zL ↦
    fIsPair (wk zV) zL (wk (wk zG)) ⊓
      fSepWithVL (wk zV) zL (wk (wk u)) (wk (wk v)) (wk (wk E'))

private def fCardBij {n : ℕ} (X ν f : LTerm n) : LForm n :=
  fIsOrdinal ν ⊓ fIsBij f ν X ⊓
    (bdAll1 ν fun ν' ↦ (exists1 fun f' ↦ fIsBij f' (wk ν') (wk (wk X))).not)

private def fMinSep {n : ℕ} (zG u v ν E' f : LTerm n) : LForm n :=
  fIsOrdinal ν ⊓ fIsBij f ν E' ⊓ fSepInGraph zG u v E' ⊓
    (bdAll1 ν fun ν' ↦
      (exists1 fun E'' ↦ exists1 fun f' ↦
        fIsBij f' (wk (wk ν')) (wk E'') ⊓
          fSepInGraph (wk (wk (wk zG))) (wk (wk (wk u))) (wk (wk (wk v))) (wk E'')).not)

private def fDigraphWithVLA {n : ℕ} (zD zV zL zA : LTerm n) : LForm n :=
  exists1 fun zG ↦ fIsPair (wk zV) (wk zL) zG ⊓ fIsPair zG (wk zA) (wk zD)

private def fFilteredTriples {n : ℕ} (R N R' : LTerm n) : LForm n :=
  (bdAll1 R' fun p ↦ p.bdMem (wk R) ⊓
      (bdEx1 (wk N) fun e ↦ exists1 fun x ↦ exists1 fun y ↦
        fIsTriple (wk (wk e)) (wk x) y (wk (wk (wk p)))).not) ⊓
    bdAll1 R fun p ↦
      (bdEx1 (wk N) fun e ↦ exists1 fun x ↦ exists1 fun y ↦
        fIsTriple (wk (wk e)) (wk x) y (wk (wk (wk p)))).not.imp (p.bdMem (wk R'))

private def fDeleteGraph {n : ℕ} (zG N zG' : LTerm n) : LForm n :=
  exists1 fun zV ↦ exists1 fun zL ↦ exists1 fun zL' ↦
    fIsPair (wk (wk zV)) (wk zL) (wk (wk (wk zG))) ⊓
    fIsPair (wk (wk zV)) zL' (wk (wk (wk zG'))) ⊓
    fFilteredTriples (wk zL) (wk (wk (wk N))) zL'

private def fDeleteDigraph {n : ℕ} (zD N zD' : LTerm n) : LForm n :=
  exists1 fun zV ↦ exists1 fun zL ↦ exists1 fun zA ↦ exists1 fun zL' ↦ exists1 fun zA' ↦
    fDigraphWithVLA (wk (wk (wk (wk (wk zD)))))
      (wk (wk (wk (wk zV)))) (wk (wk (wk zL))) (wk (wk zA)) ⊓
    fDigraphWithVLA (wk (wk (wk (wk (wk zD')))))
      (wk (wk (wk (wk zV)))) (wk zL') zA' ⊓
    fFilteredTriples (wk (wk (wk zL))) (wk (wk (wk (wk (wk N))))) (wk zL') ⊓
    fFilteredTriples (wk (wk zA)) (wk (wk (wk (wk (wk N))))) zA'

private def fWalkSeqWithVA {n : ℕ} (zV zR zF₀ k s w seq : LTerm n) : LForm n :=
  fIsNat k ⊓ s.bdMem zV ⊓ w.bdMem zV ⊓
    (exists1 fun z0 ↦ fIsEmpty z0 ⊓ fMemPair z0 (wk s) (wk seq)) ⊓
    fMemPair k w seq ⊓
    (exists1 fun kSucc ↦ fIsInsert (wk k) (wk k) kSucc ⊓
      bdAll1 kSucc fun i ↦ bdAll1 (wk (wk zV)) fun x₁ ↦ bdAll1 (wk (wk (wk zV))) fun x₂ ↦
        (fMemPair (wk (wk i)) (wk x₁) (wk (wk (wk (wk seq)))) ⊓
          fMemPair (wk (wk i)) x₂ (wk (wk (wk (wk seq))))).imp ((wk x₁).bdEqual x₂)) ⊓
    bdAll1 k fun i ↦
      exists1 fun iSucc ↦ fIsInsert (wk i) (wk i) iSucc ⊓
        bdEx1 (wk (wk zV)) fun x ↦ bdEx1 (wk (wk (wk zV))) fun y ↦ exists1 fun e ↦
          fMemPair (wk (wk (wk (wk i)))) (wk (wk x)) (wk (wk (wk (wk (wk seq))))) ⊓
          fMemPair (wk (wk (wk iSucc))) (wk y) (wk (wk (wk (wk (wk seq))))) ⊓
          fMemTriple e (wk (wk x)) (wk y) (wk (wk (wk (wk (wk zR))))) ⊓
          (e.bdMem (wk (wk (wk (wk (wk zF₀)))))).not

private def fDirReach {n : ℕ} (zD zS zF₀ w : LTerm n) : LForm n :=
  exists1 fun zV ↦ exists1 fun zL ↦ exists1 fun zA ↦
    fDigraphWithVLA (wk (wk (wk zD))) (wk (wk zV)) (wk zL) zA ⊓
      bdEx1 (wk (wk (wk zS))) fun s ↦ exists1 fun k ↦ exists1 fun seq ↦
        fWalkSeqWithVA (wk (wk (wk (wk (wk zV))))) (wk (wk (wk zA)))
          (wk (wk (wk (wk (wk (wk zF₀)))))) (wk k) (wk (wk s))
          (wk (wk (wk (wk (wk (wk w)))))) seq

private def fDirReachSet {n : ℕ} (zD zS zF₀ zX' : LTerm n) : LForm n :=
  (bdAll1 zX' fun w ↦ fDirReach (wk zD) (wk zS) (wk zF₀) w) ⊓
    exists1 fun zV ↦ exists1 fun zL ↦ exists1 fun zA ↦
      fDigraphWithVLA (wk (wk (wk zD))) (wk (wk zV)) (wk zL) zA ⊓
        bdAll1 (wk (wk zV)) fun w ↦
          (fDirReach (wk (wk (wk (wk zD)))) (wk (wk (wk (wk zS))))
              (wk (wk (wk (wk zF₀)))) w).imp (w.bdMem (wk (wk (wk (wk zX')))))

private def fEdgeEndpoints {n : ℕ} (zG e x y : LTerm n) : LForm n :=
  exists1 fun zV ↦ exists1 fun zL ↦
    fIsPair (wk zV) zL (wk (wk zG)) ⊓ fMemTriple (wk (wk e)) (wk (wk x)) (wk (wk y)) zL

private def fArcEndpoints {n : ℕ} (zD e x y : LTerm n) : LForm n :=
  exists1 fun zV ↦ exists1 fun zL ↦ exists1 fun zA ↦
    fDigraphWithVLA (wk (wk (wk zD))) (wk (wk zV)) (wk zL) zA ⊓
      fMemTriple (wk (wk (wk e))) (wk (wk (wk x))) (wk (wk (wk y))) zA

private def fPairApp {n : ℕ} (f i y : LTerm n) : LForm n :=
  fMemPair i y f

private def fWalkSeqStep {n : ℕ} (seq zR zF₀ i iSucc x y e : LTerm n) : LForm n :=
  fMemPair i x seq ⊓ fMemPair iSucc y seq ⊓ fMemTriple e x y zR ⊓ (e.bdMem zF₀).not

end FormulaCombinators

/-! ### Section 4: Realization Lemmas and `paperSigma` -/

section CombinatorRealization

private lemma realize_wk {n : ℕ} (t : LTerm n) (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) :
    (wk t).realize (Sum.elim Empty.elim (Fin.snoc xs a)) = t.realize (Sum.elim Empty.elim xs) :=
  Term.realize_liftAt_one_self t Empty.elim xs a

private lemma realize_vLast {n : ℕ} (xs : Fin n → ZFSet.{u}) (a : ZFSet.{u}) :
    (vLast n).realize (Sum.elim Empty.elim (Fin.snoc xs a)) = a := by
  simp [vLast]

private lemma realize_fSubset {n : ℕ} (a b : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fSubset a b).Realize Empty.elim xs ↔
      a.realize (Sum.elim Empty.elim xs) ⊆ b.realize (Sum.elim Empty.elim xs) := by
  simp [fSubset, bdAll1, realize_wk, realize_vLast, ZFSet.subset_def]

private lemma realize_fIsEmpty {n : ℕ} (a : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsEmpty a).Realize Empty.elim xs ↔
      a.realize (Sum.elim Empty.elim xs) = ∅ := by
  simp [fIsEmpty, bdAll1, ZFSet.eq_empty]

private lemma realize_fIsUpair {n : ℕ} (a b p : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsUpair a b p).Realize Empty.elim xs ↔
      p.realize (Sum.elim Empty.elim xs) =
        ({a.realize (Sum.elim Empty.elim xs), b.realize (Sum.elim Empty.elim xs)} : ZFSet.{u}) := by
  simp only [fIsUpair, bdAll1, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_wk, realize_vLast]
  refine ⟨fun ⟨hall, ha, hb⟩ ↦ ZFSet.ext fun z ↦ ?_, fun hp ↦ ?_⟩
  · simp only [ZFSet.mem_insert_iff, ZFSet.mem_singleton]
    exact ⟨fun hz ↦ hall z hz, by rintro (rfl | rfl) <;> assumption⟩
  · simp [hp]

private lemma zfset_pair_self_eq_singleton (a : ZFSet.{u}) : ({a, a} : ZFSet.{u}) = {a} := by
  ext z; simp

private lemma realize_fIsPair {n : ℕ} (a b p : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsPair a b p).Realize Empty.elim xs ↔
      p.realize (Sum.elim Empty.elim xs) =
        ZFSet.pair (a.realize (Sum.elim Empty.elim xs)) (b.realize (Sum.elim Empty.elim xs)) := by
  simp only [fIsPair, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsUpair, realize_wk, realize_vLast, ZFSet.pair]
  exact ⟨fun ⟨_, hu, _, hv, hp⟩ ↦ by rw [hp, hu, hv, zfset_pair_self_eq_singleton],
    fun hp ↦ ⟨{a.realize (Sum.elim Empty.elim xs)}, (zfset_pair_self_eq_singleton _).symm,
      {a.realize (Sum.elim Empty.elim xs), b.realize (Sum.elim Empty.elim xs)}, rfl, hp⟩⟩

private lemma realize_fIsInsert {n : ℕ} (a s t : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsInsert a s t).Realize Empty.elim xs ↔
      t.realize (Sum.elim Empty.elim xs) =
        insert (a.realize (Sum.elim Empty.elim xs)) (s.realize (Sum.elim Empty.elim xs)) := by
  simp only [fIsInsert, bdAll1, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_sup, BoundedFormula.realize_bdEqual, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_wk, realize_vLast,
    realize_fSubset]
  refine ⟨fun ⟨hall, ha, hs⟩ ↦ ZFSet.ext fun z ↦ ?_, fun ht ↦ ?_⟩
  · simp only [ZFSet.mem_insert_iff]
    exact ⟨fun hz ↦ hall z hz, by rintro (rfl | hz); exacts [ha, hs hz]⟩
  · rw [ht]
    exact ⟨fun _ hz ↦ ZFSet.mem_insert_iff.mp hz, ZFSet.mem_insert _ _,
      fun _ hz ↦ ZFSet.mem_insert_of_mem _ hz⟩

private lemma realize_fIsOrdinal {n : ℕ} (x : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsOrdinal x).Realize Empty.elim xs ↔
      (x.realize (Sum.elim Empty.elim xs)).IsOrdinal := by
  simp only [fIsOrdinal, bdAll1, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_wk, realize_vLast]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun _ hy _ hz ↦ h1 _ hy _ hz,
      fun {_ _ _} hyz hzw hwx ↦ h2 _ hwx _ hzw _ hyz⟩,
    fun ⟨h1, h2⟩ ↦ ⟨fun _ hy _ hz ↦ h1 _ hy hz, fun _ hwx _ hzw _ hyz ↦ h2 hyz hzw hwx⟩⟩

private lemma realize_fIsNat {n : ℕ} (x : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsNat x).Realize Empty.elim xs ↔
      ∃ k : ℕ, x.realize (Sum.elim Empty.elim xs) = ((k : Ordinal.{u}).toZFSet) := by
  simp only [fIsNat, bdEx1, bdAll1, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_bdEx, BoundedFormula.realize_bdAll, realize_fIsOrdinal,
    realize_fIsEmpty, realize_fIsInsert, realize_wk, realize_vLast]
  set X := x.realize (Sum.elim Empty.elim xs)
  constructor
  · rintro ⟨⟨hord, hX0⟩, hpred⟩
    obtain ⟨α, hα⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hord
    rw [← hα] at hX0 hpred
    have hlt : α < Ordinal.omega0 := by
      by_contra! hge
      have hmem : Ordinal.omega0.toZFSet ∈ insert α.toZFSet α.toZFSet :=
        ZFSet.mem_insert_iff.mpr
          (hge.eq_or_lt.imp (congrArg Ordinal.toZFSet) Ordinal.toZFSet_mem_toZFSet_iff.mpr)
      have hω : Ordinal.omega0.toZFSet = ∅ ∨
          ∃ j ∈ Ordinal.omega0.toZFSet, Ordinal.omega0.toZFSet = insert j j := by
        rcases ZFSet.mem_insert_iff.mp hmem with heq | hlt'
        · exact heq ▸ hX0
        · exact hpred _ hlt'
      rcases hω with hemp | ⟨j, hj, hins⟩
      · have h0 : ((0 : Ordinal.{u}).toZFSet) ∈ Ordinal.omega0.toZFSet :=
          Ordinal.toZFSet_mem_toZFSet_iff.mpr Ordinal.omega0_pos
        rw [hemp] at h0
        exact ZFSet.notMem_empty _ h0
      · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hj
        rw [← Ordinal.toZFSet_add_one] at hins
        have heq := Ordinal.toZFSet_injective hins
        obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp hβ
        have hlt' : ((m + 1 : ℕ) : Ordinal.{u}) < Ordinal.omega0 :=
          Ordinal.natCast_lt_omega0 (m + 1)
        rw [Nat.cast_succ, ← heq] at hlt'
        exact lt_irrefl _ hlt'
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hlt
    exact ⟨k, hα.symm⟩
  · rintro ⟨k, hk⟩
    rw [hk]
    refine ⟨⟨ZFSet.isOrdinal_toZFSet _, ?_⟩, fun y hy ↦ ?_⟩
    · cases k with
      | zero => exact .inl (by simp)
      | succ k =>
        refine .inr ⟨((k : Ordinal.{u}).toZFSet),
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self k), ?_⟩
        rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    · obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hy
      obtain ⟨m, rfl⟩ := Ordinal.lt_omega0.mp (hβ.trans (Ordinal.natCast_lt_omega0 k))
      cases m with
      | zero => exact .inl (by simp)
      | succ m =>
        refine .inr ⟨((m : Ordinal.{u}).toZFSet),
          Ordinal.toZFSet_mem_toZFSet_iff.mpr (by exact_mod_cast Nat.lt_succ_self m), ?_⟩
        rw [Nat.cast_succ, Ordinal.toZFSet_add_one]

private lemma realize_fMemPair {n : ℕ} (a b R : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fMemPair a b R).Realize Empty.elim xs ↔
      ZFSet.pair (a.realize (Sum.elim Empty.elim xs)) (b.realize (Sum.elim Empty.elim xs)) ∈
        R.realize (Sum.elim Empty.elim xs) := by
  simp only [fMemPair, bdEx1, BoundedFormula.realize_bdEx, realize_fIsPair, realize_wk,
    realize_vLast]
  exact ⟨fun ⟨_, hp, hR⟩ ↦ hR ▸ hp, fun h ↦ ⟨_, h, rfl⟩⟩

private lemma realize_fMemTriple {n : ℕ} (e x y R : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fMemTriple e x y R).Realize Empty.elim xs ↔
      ZFSet.pair (e.realize (Sum.elim Empty.elim xs))
        (ZFSet.pair (x.realize (Sum.elim Empty.elim xs))
          (y.realize (Sum.elim Empty.elim xs))) ∈
        R.realize (Sum.elim Empty.elim xs) := by
  simp only [fMemTriple, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsPair, realize_fMemPair, realize_wk, realize_vLast]
  exact ⟨fun ⟨_, hxy, he⟩ ↦ hxy ▸ he,
    fun h ↦ ⟨ZFSet.pair (x.realize (Sum.elim Empty.elim xs)) (y.realize (Sum.elim Empty.elim xs)),
      rfl, h⟩⟩

private lemma realize_fIsTriple {n : ℕ} (e x y p : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsTriple e x y p).Realize Empty.elim xs ↔
      p.realize (Sum.elim Empty.elim xs) =
        ZFSet.pair (e.realize (Sum.elim Empty.elim xs))
          (ZFSet.pair (x.realize (Sum.elim Empty.elim xs))
            (y.realize (Sum.elim Empty.elim xs))) := by
  simp only [fIsTriple, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsPair, realize_wk, realize_vLast]
  exact ⟨fun ⟨_, hxy, hp⟩ ↦ hxy ▸ hp,
    fun h ↦ ⟨ZFSet.pair (x.realize (Sum.elim Empty.elim xs)) (y.realize (Sum.elim Empty.elim xs)),
      rfl, h⟩⟩

private lemma realize_fIsBij {n : ℕ} (f X Y : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fIsBij f X Y).Realize Empty.elim xs ↔
      IsZFBijection (f.realize (Sum.elim Empty.elim xs))
        (X.realize (Sum.elim Empty.elim xs)) (Y.realize (Sum.elim Empty.elim xs)) := by
  rw [isZFBijection_def]
  simp only [fIsBij, bdAll1, bdEx1, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_bdEx, BoundedFormula.realize_imp, BoundedFormula.realize_bdEqual,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_fIsPair, realize_fMemPair, realize_wk, realize_vLast, and_imp, and_assoc]

private lemma realize_fSepWithVL {n : ℕ} (zV zL u v E' : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fSepWithVL zV zL u v E').Realize Empty.elim xs ↔
      let Vz := zV.realize (Sum.elim Empty.elim xs)
      let Lz := zL.realize (Sum.elim Empty.elim xs)
      let uz := u.realize (Sum.elim Empty.elim xs)
      let vz := v.realize (Sum.elim Empty.elim xs)
      let Ez := E'.realize (Sum.elim Empty.elim xs)
      (∀ e ∈ Ez, ∃ x ∈ Vz, ∃ y ∈ Vz, ZFSet.pair e (ZFSet.pair x y) ∈ Lz) ∧
      ∃ U : ZFSet.{u}, U ⊆ Vz ∧ uz ∈ U ∧ vz ∉ U ∧
        ∀ p ∈ Lz, ∀ e : ZFSet.{u}, ∀ x ∈ Vz, ∀ y ∈ Vz,
          p = ZFSet.pair e (ZFSet.pair x y) → x ∈ U → y ∉ U → e ∈ Ez := by
  dsimp only
  simp only [fSepWithVL, exists1, forall1, bdAll1, bdEx1, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_all, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_bdEx, BoundedFormula.realize_not, BoundedFormula.realize_imp,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_fMemTriple, realize_fIsTriple, realize_fSubset, realize_wk, realize_vLast,
    and_imp, and_assoc]

private lemma realize_fSepInGraph {n : ℕ} (zG u v E' : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fSepInGraph zG u v E').Realize Empty.elim xs ↔
      IsGraphSepSet (zG.realize (Sum.elim Empty.elim xs))
        (u.realize (Sum.elim Empty.elim xs)) (v.realize (Sum.elim Empty.elim xs))
        (E'.realize (Sum.elim Empty.elim xs)) := by
  rw [isGraphSepSet_def]
  simp only [fSepInGraph, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsPair, realize_fSepWithVL, realize_wk, realize_vLast]

private lemma realize_fCardBij {n : ℕ} (X ν f : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fCardBij X ν f).Realize Empty.elim xs ↔
      IsCardBijection (X.realize (Sum.elim Empty.elim xs))
        (ν.realize (Sum.elim Empty.elim xs)) (f.realize (Sum.elim Empty.elim xs)) := by
  rw [isCardBijection_def]
  simp only [fCardBij, bdAll1, exists1, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_not, BoundedFormula.realize_ex, ZFSet.relMap_memSymb,
    Matrix.cons_val_zero, Matrix.cons_val_one, realize_fIsOrdinal, realize_fIsBij, realize_wk,
    realize_vLast, and_assoc]

private lemma realize_fMinSep {n : ℕ} (zG u v ν E' f : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fMinSep zG u v ν E' f).Realize Empty.elim xs ↔
      IsMinSepWitness (zG.realize (Sum.elim Empty.elim xs))
        (u.realize (Sum.elim Empty.elim xs)) (v.realize (Sum.elim Empty.elim xs))
        (ν.realize (Sum.elim Empty.elim xs)) (E'.realize (Sum.elim Empty.elim xs))
        (f.realize (Sum.elim Empty.elim xs)) := by
  rw [isMinSepWitness_def]
  simp only [fMinSep, bdAll1, exists1, BoundedFormula.realize_inf, BoundedFormula.realize_bdAll,
    BoundedFormula.realize_not, BoundedFormula.realize_ex,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_fIsOrdinal,
    realize_fIsBij, realize_fSepInGraph, realize_wk, realize_vLast, and_assoc]

private lemma realize_fDigraphWithVLA {n : ℕ} (zD zV zL zA : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fDigraphWithVLA zD zV zL zA).Realize Empty.elim xs ↔
      zD.realize (Sum.elim Empty.elim xs) =
        ZFSet.pair
          (ZFSet.pair (zV.realize (Sum.elim Empty.elim xs)) (zL.realize (Sum.elim Empty.elim xs)))
          (zA.realize (Sum.elim Empty.elim xs)) := by
  simp only [fDigraphWithVLA, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsPair, realize_wk, realize_vLast]
  exact ⟨fun ⟨_, hG, hD⟩ ↦ hG ▸ hD,
    fun h ↦ ⟨ZFSet.pair (zV.realize (Sum.elim Empty.elim xs)) (zL.realize (Sum.elim Empty.elim xs)),
      rfl, h⟩⟩

private lemma realize_fFilteredTriples {n : ℕ} (R N R' : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fFilteredTriples R N R').Realize Empty.elim xs ↔
      let r := R.realize (Sum.elim Empty.elim xs)
      let m := N.realize (Sum.elim Empty.elim xs)
      let r' := R'.realize (Sum.elim Empty.elim xs)
      (∀ p ∈ r', p ∈ r ∧ ¬ ∃ e ∈ m, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
      (∀ p ∈ r, (¬ ∃ e ∈ m, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) → p ∈ r') := by
  dsimp only
  simp only [fFilteredTriples, exists1, bdAll1, bdEx1, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdAll, BoundedFormula.realize_not,
    BoundedFormula.realize_imp, BoundedFormula.realize_bdEx, Term.realize_bdMem,
    ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one, realize_fIsTriple,
    realize_wk, realize_vLast]

private lemma realize_fDeleteGraph {n : ℕ} (zG N zG' : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fDeleteGraph zG N zG').Realize Empty.elim xs ↔
      ∃ zV zL zL' : ZFSet.{u},
        zG.realize (Sum.elim Empty.elim xs) = ZFSet.pair zV zL ∧
        zG'.realize (Sum.elim Empty.elim xs) = ZFSet.pair zV zL' ∧
        ((∀ p ∈ zL', p ∈ zL ∧ ¬ ∃ e ∈ N.realize (Sum.elim Empty.elim xs),
            ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
          (∀ p ∈ zL, (¬ ∃ e ∈ N.realize (Sum.elim Empty.elim xs),
            ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) → p ∈ zL')) := by
  simp only [fDeleteGraph, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fIsPair, realize_fFilteredTriples, realize_wk, realize_vLast, and_assoc]

private lemma realize_fDeleteDigraph {n : ℕ} (zD N zD' : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fDeleteDigraph zD N zD').Realize Empty.elim xs ↔
      ∃ zV zL zA zL' zA' : ZFSet.{u},
        zD.realize (Sum.elim Empty.elim xs) = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        zD'.realize (Sum.elim Empty.elim xs) = ZFSet.pair (ZFSet.pair zV zL') zA' ∧
        ((∀ p ∈ zL', p ∈ zL ∧ ¬ ∃ e ∈ N.realize (Sum.elim Empty.elim xs),
            ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
          (∀ p ∈ zL, (¬ ∃ e ∈ N.realize (Sum.elim Empty.elim xs),
            ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) → p ∈ zL')) ∧
        ((∀ p ∈ zA', p ∈ zA ∧ ¬ ∃ e ∈ N.realize (Sum.elim Empty.elim xs),
            ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
          (∀ p ∈ zA, (¬ ∃ e ∈ N.realize (Sum.elim Empty.elim xs),
            ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) → p ∈ zA')) := by
  simp only [fDeleteDigraph, exists1, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    realize_fDigraphWithVLA, realize_fFilteredTriples, realize_wk, realize_vLast, and_assoc]

private lemma realize_fWalkSeqWithVA {n : ℕ} (zV zR zF₀ k s w seq : LTerm n)
    (xs : Fin n → ZFSet.{u}) :
    (fWalkSeqWithVA zV zR zF₀ k s w seq).Realize Empty.elim xs ↔
      IsWalkSeq (zV.realize (Sum.elim Empty.elim xs)) (zR.realize (Sum.elim Empty.elim xs))
        (zF₀.realize (Sum.elim Empty.elim xs)) (k.realize (Sum.elim Empty.elim xs))
        (s.realize (Sum.elim Empty.elim xs)) (w.realize (Sum.elim Empty.elim xs))
        (seq.realize (Sum.elim Empty.elim xs)) := by
  rw [isWalkSeq_def]
  simp only [fWalkSeqWithVA, exists1, bdAll1, bdEx1, BoundedFormula.realize_inf,
    BoundedFormula.realize_ex, BoundedFormula.realize_bdAll, BoundedFormula.realize_bdEx,
    BoundedFormula.realize_imp, BoundedFormula.realize_not, BoundedFormula.realize_bdEqual,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_fIsNat, realize_fIsEmpty, realize_fIsInsert, realize_fMemPair, realize_fMemTriple,
    realize_wk, realize_vLast, and_imp, and_assoc]
  refine ⟨?_, ?_⟩
  · rintro ⟨hk, hsV, hwV, ⟨_, rfl, h0⟩, hkw, ⟨_, rfl, hfun⟩, hstep⟩
    refine ⟨hk, hsV, hwV, h0, hkw, hfun, fun i hi ↦ ?_⟩
    obtain ⟨_, rfl, x, hxV, y, hyV, e, hix, hiy, heA, heF⟩ := hstep i hi
    exact ⟨x, hxV, y, hyV, e, hix, hiy, heA, heF⟩
  · rintro ⟨hk, hsV, hwV, h0, hkw, hfun, hstep⟩
    refine ⟨hk, hsV, hwV, ⟨∅, rfl, h0⟩, hkw,
      ⟨insert (k.realize (Sum.elim Empty.elim xs)) (k.realize (Sum.elim Empty.elim xs)),
        rfl, hfun⟩, fun i hi ↦ ?_⟩
    obtain ⟨x, hxV, y, hyV, e, hix, hiy, heA, heF⟩ := hstep i hi
    exact ⟨insert i i, rfl, x, hxV, y, hyV, e, hix, hiy, heA, heF⟩

private lemma realize_fDirReach {n : ℕ} (zD zS zF₀ w : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fDirReach zD zS zF₀ w).Realize Empty.elim xs ↔
      IsDirReach (zD.realize (Sum.elim Empty.elim xs)) (zS.realize (Sum.elim Empty.elim xs))
        (zF₀.realize (Sum.elim Empty.elim xs)) (w.realize (Sum.elim Empty.elim xs)) := by
  rw [isDirReach_def]
  simp only [fDirReach, exists1, bdEx1, BoundedFormula.realize_ex, BoundedFormula.realize_bdEx,
    BoundedFormula.realize_inf, ZFSet.relMap_memSymb, Matrix.cons_val_zero,
    Matrix.cons_val_one, realize_fDigraphWithVLA, realize_fWalkSeqWithVA, realize_wk, realize_vLast]

private lemma realize_fDirReachSet {n : ℕ} (zD zS zF₀ zX' : LTerm n) (xs : Fin n → ZFSet.{u}) :
    (fDirReachSet zD zS zF₀ zX').Realize Empty.elim xs ↔
      let Dz := zD.realize (Sum.elim Empty.elim xs)
      let Sz := zS.realize (Sum.elim Empty.elim xs)
      let Fz := zF₀.realize (Sum.elim Empty.elim xs)
      let Xz := zX'.realize (Sum.elim Empty.elim xs)
      (∀ w ∈ Xz, IsDirReach Dz Sz Fz w) ∧
      ∃ zV zL zA : ZFSet.{u},
        Dz = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        ∀ w ∈ zV, IsDirReach Dz Sz Fz w → w ∈ Xz := by
  dsimp only
  simp only [fDirReachSet, bdAll1, exists1, BoundedFormula.realize_inf,
    BoundedFormula.realize_bdAll, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    Term.realize_bdMem, ZFSet.relMap_memSymb, Matrix.cons_val_zero, Matrix.cons_val_one,
    realize_fDigraphWithVLA, realize_fDirReach, realize_wk, realize_vLast]

private def φEmpty : LForm 1 := fIsEmpty (&0)
private def φUpair : LForm 3 := fIsUpair (&0) (&1) (&2)
private def φPair : LForm 3 := fIsPair (&0) (&1) (&2)
private def φPairDecomp2 : LForm 3 := fIsPair (&1) (&2) (&0)
private def φPairDecomp1 : LForm 2 := φPairDecomp2.ex
private def φInsert : LForm 3 := fIsInsert (&0) (&1) (&2)
private def φEdgeEnd2 : LForm 4 := fEdgeEndpoints (&0) (&1) (&2) (&3)
private def φEdgeEnd1 : LForm 3 := φEdgeEnd2.ex
private def φArcEnd2 : LForm 4 := fArcEndpoints (&0) (&1) (&2) (&3)
private def φArcEnd1 : LForm 3 := φArcEnd2.ex
private def φDeleteGraph : LForm 3 := fDeleteGraph (&0) (&1) (&2)
private def φDeleteDigraph : LForm 3 := fDeleteDigraph (&0) (&1) (&2)
private def φMinSep3 : LForm 6 := fMinSep (&0) (&1) (&2) (&3) (&4) (&5)
private def φMinSep2 : LForm 5 := φMinSep3.ex
private def φMinSep1 : LForm 4 := φMinSep2.ex
private def φPairApp : LForm 3 := fPairApp (&0) (&1) (&2)
private def φWalkStep3 : LForm 8 := fWalkSeqStep (&0) (&1) (&2) (&3) (&4) (&5) (&6) (&7)
private def φWalkStep2 : LForm 7 := φWalkStep3.ex
private def φWalkStep1 : LForm 6 := φWalkStep2.ex
private def φReachSeq : LForm 8 := fWalkSeqWithVA (&0) (&2) (&3) (&6) (&5) (&4) (&7)
private def φReachLen : LForm 7 := φReachSeq.ex
private def φReachStart : LForm 6 := (&5).bdMem (&1) ⊓ φReachLen.ex
private def φDirReachSet : LForm 4 := fDirReachSet (&0) (&1) (&2) (&3)
private def φCardBij2 : LForm 3 := fCardBij (&0) (&1) (&2)
private def φCardBij1 : LForm 2 := φCardBij2.ex

private lemma realize_φEmpty (z : ZFSet.{u}) :
    φEmpty.Realize Empty.elim ![z] ↔ z = ∅ := by
  rw [φEmpty, realize_fIsEmpty]; rfl

private lemma realize_φUpair (x y p : ZFSet.{u}) :
    φUpair.Realize Empty.elim ![x, y, p] ↔ p = ({x, y} : ZFSet.{u}) := by
  rw [φUpair, realize_fIsUpair]; rfl

private lemma realize_φPair (x y p : ZFSet.{u}) :
    φPair.Realize Empty.elim ![x, y, p] ↔ p = ZFSet.pair x y := by
  rw [φPair, realize_fIsPair]; rfl

private lemma realize_φPairDecomp2 (p x y : ZFSet.{u}) :
    φPairDecomp2.Realize Empty.elim ![p, x, y] ↔ p = ZFSet.pair x y := by
  rw [φPairDecomp2, realize_fIsPair]; rfl

private lemma realize_φPairDecomp1 (xs : Fin 2 → ZFSet.{u}) :
    φPairDecomp1.Realize Empty.elim xs ↔ ∃ y : ZFSet.{u},
      φPairDecomp2.Realize Empty.elim (Fin.snoc xs y) :=
  BoundedFormula.realize_ex

private lemma realize_φInsert (x s t : ZFSet.{u}) :
    φInsert.Realize Empty.elim ![x, s, t] ↔ t = insert x s := by
  rw [φInsert, realize_fIsInsert]; rfl

private lemma realize_φEdgeEnd2 (zG e x y : ZFSet.{u}) :
    φEdgeEnd2.Realize Empty.elim ![zG, e, x, y] ↔
      ∃ zV zL : ZFSet.{u}, zG = ZFSet.pair zV zL ∧ ZFSet.pair e (ZFSet.pair x y) ∈ zL := by
  simp only [φEdgeEnd2, fEdgeEndpoints, exists1, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_fIsPair, realize_fMemTriple, realize_wk, realize_vLast]
  rfl

private lemma realize_φEdgeEnd1 (xs : Fin 3 → ZFSet.{u}) :
    φEdgeEnd1.Realize Empty.elim xs ↔ ∃ y : ZFSet.{u},
      φEdgeEnd2.Realize Empty.elim (Fin.snoc xs y) :=
  BoundedFormula.realize_ex

private lemma realize_φArcEnd2 (zD e x y : ZFSet.{u}) :
    φArcEnd2.Realize Empty.elim ![zD, e, x, y] ↔
      ∃ zV zL zA : ZFSet.{u},
        zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧ ZFSet.pair e (ZFSet.pair x y) ∈ zA := by
  simp only [φArcEnd2, fArcEndpoints, exists1, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, realize_fDigraphWithVLA, realize_fMemTriple, realize_wk,
    realize_vLast]
  rfl

private lemma realize_φArcEnd1 (xs : Fin 3 → ZFSet.{u}) :
    φArcEnd1.Realize Empty.elim xs ↔ ∃ y : ZFSet.{u},
      φArcEnd2.Realize Empty.elim (Fin.snoc xs y) :=
  BoundedFormula.realize_ex

private lemma realize_φDeleteGraph (zG N zG' : ZFSet.{u}) :
    φDeleteGraph.Realize Empty.elim ![zG, N, zG'] ↔
      ∃ zV zL zL' : ZFSet.{u},
        zG = ZFSet.pair zV zL ∧ zG' = ZFSet.pair zV zL' ∧
        ((∀ p ∈ zL', p ∈ zL ∧ ¬ ∃ e ∈ N, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
          (∀ p ∈ zL, (¬ ∃ e ∈ N, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) →
            p ∈ zL')) := by
  rw [φDeleteGraph, realize_fDeleteGraph]; rfl

private lemma realize_φDeleteDigraph (zD N zD' : ZFSet.{u}) :
    φDeleteDigraph.Realize Empty.elim ![zD, N, zD'] ↔
      ∃ zV zL zA zL' zA' : ZFSet.{u},
        zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        zD' = ZFSet.pair (ZFSet.pair zV zL') zA' ∧
        ((∀ p ∈ zL', p ∈ zL ∧ ¬ ∃ e ∈ N, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
          (∀ p ∈ zL, (¬ ∃ e ∈ N, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) →
            p ∈ zL')) ∧
        ((∀ p ∈ zA', p ∈ zA ∧ ¬ ∃ e ∈ N, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) ∧
          (∀ p ∈ zA, (¬ ∃ e ∈ N, ∃ x y : ZFSet.{u}, p = ZFSet.pair e (ZFSet.pair x y)) →
            p ∈ zA')) := by
  rw [φDeleteDigraph, realize_fDeleteDigraph]; rfl

private lemma realize_φMinSep3 (zG u v ν zE' zf : ZFSet.{u}) :
    φMinSep3.Realize Empty.elim ![zG, u, v, ν, zE', zf] ↔
      IsMinSepWitness zG u v ν zE' zf := by
  rw [φMinSep3, realize_fMinSep]; rfl

private lemma realize_φMinSep2 (xs : Fin 5 → ZFSet.{u}) :
    φMinSep2.Realize Empty.elim xs ↔ ∃ zf : ZFSet.{u},
      φMinSep3.Realize Empty.elim (Fin.snoc xs zf) :=
  BoundedFormula.realize_ex

private lemma realize_φMinSep1 (xs : Fin 4 → ZFSet.{u}) :
    φMinSep1.Realize Empty.elim xs ↔ ∃ zE' : ZFSet.{u},
      φMinSep2.Realize Empty.elim (Fin.snoc xs zE') :=
  BoundedFormula.realize_ex

private lemma realize_φPairApp (zf i e : ZFSet.{u}) :
    φPairApp.Realize Empty.elim ![zf, i, e] ↔ ZFSet.pair i e ∈ zf := by
  rw [φPairApp, fPairApp, realize_fMemPair]; rfl

private lemma realize_φWalkStep3 (seq zR zF₀ i iSucc x y e : ZFSet.{u}) :
    φWalkStep3.Realize Empty.elim ![seq, zR, zF₀, i, iSucc, x, y, e] ↔
      ZFSet.pair i x ∈ seq ∧ ZFSet.pair iSucc y ∈ seq ∧
      ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀ := by
  simp only [φWalkStep3, fWalkSeqStep, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    Term.realize_bdMem, ZFSet.relMap_memSymb, realize_fMemPair, realize_fMemTriple, and_assoc]
  rfl

private lemma realize_φWalkStep2 (xs : Fin 7 → ZFSet.{u}) :
    φWalkStep2.Realize Empty.elim xs ↔ ∃ e : ZFSet.{u},
      φWalkStep3.Realize Empty.elim (Fin.snoc xs e) :=
  BoundedFormula.realize_ex

private lemma realize_φWalkStep1 (xs : Fin 6 → ZFSet.{u}) :
    φWalkStep1.Realize Empty.elim xs ↔ ∃ y : ZFSet.{u},
      φWalkStep2.Realize Empty.elim (Fin.snoc xs y) :=
  BoundedFormula.realize_ex

private lemma realize_φReachSeq (zV zS zR zF₀ w s k seq : ZFSet.{u}) :
    φReachSeq.Realize Empty.elim ![zV, zS, zR, zF₀, w, s, k, seq] ↔
      IsWalkSeq zV zR zF₀ k s w seq := by
  rw [φReachSeq, realize_fWalkSeqWithVA]; rfl

private lemma realize_φReachLen (xs : Fin 7 → ZFSet.{u}) :
    φReachLen.Realize Empty.elim xs ↔ ∃ seq : ZFSet.{u},
      φReachSeq.Realize Empty.elim (Fin.snoc xs seq) :=
  BoundedFormula.realize_ex

private lemma realize_φReachStart (zV zS zR zF₀ w s : ZFSet.{u}) :
    φReachStart.Realize Empty.elim ![zV, zS, zR, zF₀, w, s] ↔
      s ∈ zS ∧ ∃ k : ZFSet.{u}, φReachLen.Realize Empty.elim
        (Fin.snoc ![zV, zS, zR, zF₀, w, s] k) := by
  simp only [φReachStart, BoundedFormula.realize_inf, BoundedFormula.realize_ex,
    Term.realize_bdMem, ZFSet.relMap_memSymb]
  rfl

private lemma realize_φDirReachSet (zD zS zF₀ zX' : ZFSet.{u}) :
    φDirReachSet.Realize Empty.elim ![zD, zS, zF₀, zX'] ↔
      (∀ w ∈ zX', IsDirReach zD zS zF₀ w) ∧
      ∃ zV zL zA : ZFSet.{u},
        zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        ∀ w ∈ zV, IsDirReach zD zS zF₀ w → w ∈ zX' := by
  rw [φDirReachSet, realize_fDirReachSet]; rfl

private lemma realize_φCardBij2 (X ν zf : ZFSet.{u}) :
    φCardBij2.Realize Empty.elim ![X, ν, zf] ↔ IsCardBijection X ν zf := by
  rw [φCardBij2, realize_fCardBij]; rfl

private lemma realize_φCardBij1 (xs : Fin 2 → ZFSet.{u}) :
    φCardBij1.Realize Empty.elim xs ↔ ∃ zf : ZFSet.{u},
      φCardBij2.Realize Empty.elim (Fin.snoc xs zf) :=
  BoundedFormula.realize_ex

attribute [local irreducible] φEmpty φUpair φPair φPairDecomp2 φPairDecomp1 φInsert
  φEdgeEnd2 φEdgeEnd1 φArcEnd2 φArcEnd1 φDeleteGraph φDeleteDigraph φMinSep3 φMinSep2 φMinSep1
  φPairApp φWalkStep3 φWalkStep2 φWalkStep1 φReachSeq φReachLen φReachStart φDirReachSet
  φCardBij2 φCardBij1

/-- The explicit finite list $\Sigma$ of formulas in `FirstOrder.Language.set` used in Sections 3
and 4 of `arXiv:1704.08830v5`. -/
def paperSigma : List (Σ n : ℕ, Language.set.BoundedFormula Empty n) :=
  [ ⟨0, φEmpty.ex⟩,
    ⟨2, φUpair.ex⟩,
    ⟨2, φPair.ex⟩,
    ⟨1, φPairDecomp1.ex⟩,
    ⟨2, φPairDecomp2.ex⟩,
    ⟨2, φInsert.ex⟩,
    ⟨2, φEdgeEnd1.ex⟩,
    ⟨3, φEdgeEnd2.ex⟩,
    ⟨2, φArcEnd1.ex⟩,
    ⟨3, φArcEnd2.ex⟩,
    ⟨2, φDeleteGraph.ex⟩,
    ⟨2, φDeleteDigraph.ex⟩,
    ⟨3, φMinSep1.ex⟩,
    ⟨4, φMinSep2.ex⟩,
    ⟨5, φMinSep3.ex⟩,
    ⟨2, φPairApp.ex⟩,
    ⟨5, φWalkStep1.ex⟩,
    ⟨6, φWalkStep2.ex⟩,
    ⟨7, φWalkStep3.ex⟩,
    ⟨5, φReachStart.ex⟩,
    ⟨6, φReachLen.ex⟩,
    ⟨7, φReachSeq.ex⟩,
    ⟨3, φDirReachSet.ex⟩,
    ⟨1, φCardBij1.ex⟩,
    ⟨2, φCardBij2.ex⟩ ]

end CombinatorRealization

/-! ### Section 5: Basic ZFC, Graph-Deletion, and Witness Reflection Lemmas -/

section ReflectionLemmas

private abbrev mkM {M : ZFSet.{u}} (x : ZFSet.{u}) (hx : x ∈ M) : (M : ZFClass.{u}) := ⟨x, hx⟩

private lemma snoc_mk0 {M : ZFSet.{u}} (a : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 0 ↦ (![] i : (M : ZFClass.{u})).1) a = ![a] := by
  ext ⟨i, hi⟩; match i with | 0 => rfl

private lemma snoc_mk1 {M : ZFSet.{u}} {a : ZFSet.{u}} (ha : a ∈ M) (b : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 1 ↦ (![mkM a ha] i).1) b = ![a, b] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 => rfl

private lemma snoc_mk2 {M : ZFSet.{u}} {a b : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (c : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 2 ↦ (![mkM a ha, mkM b hb] i).1) c = ![a, b, c] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl

private lemma snoc_mk3 {M : ZFSet.{u}} {a b c : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (hc : c ∈ M) (d : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 3 ↦ (![mkM a ha, mkM b hb, mkM c hc] i).1) d = ![a, b, c, d] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 => rfl

private lemma snoc_mk4 {M : ZFSet.{u}} {a b c d : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (hc : c ∈ M) (hd : d ∈ M) (e : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 4 ↦ (![mkM a ha, mkM b hb, mkM c hc, mkM d hd] i).1) e =
      ![a, b, c, d, e] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 => rfl

private lemma snoc_mk5 {M : ZFSet.{u}} {a b c d e : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M) (f : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 5 ↦ (![mkM a ha, mkM b hb, mkM c hc, mkM d hd, mkM e he] i).1) f =
      ![a, b, c, d, e, f] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private lemma snoc_mk6 {M : ZFSet.{u}} {a b c d e f : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M) (hf : f ∈ M) (g : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 6 ↦
      (![mkM a ha, mkM b hb, mkM c hc, mkM d hd, mkM e he, mkM f hf] i).1) g =
      ![a, b, c, d, e, f, g] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

private lemma snoc_mk7 {M : ZFSet.{u}} {a b c d e f g : ZFSet.{u}} (ha : a ∈ M) (hb : b ∈ M)
    (hc : c ∈ M) (hd : d ∈ M) (he : e ∈ M) (hf : f ∈ M) (hg : g ∈ M) (h : ZFSet.{u}) :
    Fin.snoc (fun i : Fin 7 ↦
      (![mkM a ha, mkM b hb, mkM c hc, mkM d hd, mkM e he, mkM f hf, mkM g hg] i).1) h =
      ![a, b, c, d, e, f, g, h] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private lemma snoc2_eq (a b c : ZFSet.{u}) : Fin.snoc ![a, b] c = ![a, b, c] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 => rfl

private lemma snoc3_eq (a b c d : ZFSet.{u}) : Fin.snoc ![a, b, c] d = ![a, b, c, d] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 => rfl

private lemma snoc4_eq (a b c d e : ZFSet.{u}) : Fin.snoc ![a, b, c, d] e = ![a, b, c, d, e] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 => rfl

private lemma snoc5_eq (a b c d e f : ZFSet.{u}) :
    Fin.snoc ![a, b, c, d, e] f = ![a, b, c, d, e, f] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 | 5 => rfl

private lemma snoc6_eq (a b c d e f g : ZFSet.{u}) :
    Fin.snoc ![a, b, c, d, e, f] g = ![a, b, c, d, e, f, g] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 => rfl

private lemma snoc7_eq (a b c d e f g h : ZFSet.{u}) :
    Fin.snoc ![a, b, c, d, e, f, g] h = ![a, b, c, d, e, f, g, h] := by
  ext ⟨i, hi⟩; match i with | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 => rfl

private lemma exists_zfset_of_finset (s : Finset ZFSet.{u}) :
    ∃ z : ZFSet.{u}, ∀ x : ZFSet.{u}, x ∈ z ↔ x ∈ s := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨∅, fun x ↦ by simp⟩
  | insert a s _ ih =>
    obtain ⟨z, hz⟩ := ih
    exact ⟨insert a z, fun x ↦ by simp [ZFSet.mem_insert_iff, hz]⟩

/-- Canonical `ZFSet` encoding of a finite set of `ZFSet`s. -/
noncomputable def encodeFinset (s : Finset ZFSet.{u}) : ZFSet.{u} :=
  Classical.epsilon fun z : ZFSet.{u} ↦ ∀ x : ZFSet.{u}, x ∈ z ↔ x ∈ s

/-- Membership characterization for `encodeFinset`. -/
@[simp]
theorem mem_encodeFinset_iff {s : Finset ZFSet.{u}} {x : ZFSet.{u}} :
    x ∈ encodeFinset s ↔ x ∈ s :=
  Classical.epsilon_spec (exists_zfset_of_finset s) x

private theorem encodeFinset_empty : encodeFinset (∅ : Finset ZFSet.{u}) = ∅ := by
  ext x; simp

private theorem encodeFinset_insert [DecidableEq ZFSet.{u}] {a : ZFSet.{u}} {s : Finset ZFSet.{u}} :
    encodeFinset (insert a s) = insert a (encodeFinset s) := by
  ext x; simp [ZFSet.mem_insert_iff]

/-- If `M` is `paperSigma`-elementary, then `∅ ∈ M`. -/
theorem IsSigmaElementary.empty_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M) :
    (∅ : ZFSet.{u}) ∈ M := by
  have hm : ⟨0, φEmpty.ex⟩ ∈ paperSigma := List.mem_cons_self
  obtain ⟨z, hzM, hz⟩ := hM.exists_witness φEmpty hm ![]
    ⟨∅, by rw [snoc_mk0, realize_φEmpty]⟩
  rw [snoc_mk0, realize_φEmpty] at hz
  exact hz ▸ hzM

/-- If `M` is `paperSigma`-elementary and `x, y ∈ M`, then `{x, y} ∈ M`. -/
theorem IsSigmaElementary.upair_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : ({x, y} : ZFSet.{u}) ∈ M := by
  have hm : ⟨2, φUpair.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨p, hpM, hp⟩ := hM.exists_witness φUpair hm ![mkM x hx, mkM y hy]
    ⟨{x, y}, by rw [snoc_mk2, realize_φUpair]⟩
  rw [snoc_mk2, realize_φUpair] at hp
  exact hp ▸ hpM

/-- If `M` is `paperSigma`-elementary and `x, y ∈ M`, then `ZFSet.pair x y ∈ M`. -/
theorem IsSigmaElementary.pair_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M)
    {x y : ZFSet.{u}} (hx : x ∈ M) (hy : y ∈ M) : ZFSet.pair x y ∈ M := by
  have hxx : ({x} : ZFSet.{u}) ∈ M := zfset_pair_self_eq_singleton x ▸ hM.upair_mem hx hx
  exact hM.upair_mem hxx (hM.upair_mem hx hy)

/-- If `M` is `paperSigma`-elementary and `ZFSet.pair x y ∈ M`, then `x ∈ M` and `y ∈ M`. -/
theorem IsSigmaElementary.mem_of_pair_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M)
    {x y : ZFSet.{u}} (hp : ZFSet.pair x y ∈ M) : x ∈ M ∧ y ∈ M := by
  have hm1 : ⟨1, φPairDecomp1.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨2, φPairDecomp2.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hex1 : ∃ x₀ : ZFSet.{u}, φPairDecomp1.Realize Empty.elim
      (Fin.snoc (fun i : Fin 1 ↦ (![mkM (ZFSet.pair x y) hp] i).1) x₀) :=
    ⟨x, by rw [snoc_mk1, realize_φPairDecomp1]; exact ⟨y, by rw [snoc2_eq, realize_φPairDecomp2]⟩⟩
  obtain ⟨x', hx'M, hx'⟩ := hM.exists_witness φPairDecomp1 hm1 ![mkM _ hp] hex1
  rw [snoc_mk1, realize_φPairDecomp1] at hx'
  have hex2 : ∃ y₀ : ZFSet.{u}, φPairDecomp2.Realize Empty.elim
      (Fin.snoc (fun i : Fin 2 ↦ (![mkM (ZFSet.pair x y) hp, mkM x' hx'M] i).1) y₀) := by
    obtain ⟨y₀, hy₀⟩ := hx'
    exact ⟨y₀, by rwa [snoc_mk2, ← snoc2_eq]⟩
  obtain ⟨y', hy'M, hy'⟩ := hM.exists_witness φPairDecomp2 hm2 ![mkM _ hp, mkM x' hx'M] hex2
  rw [snoc_mk2, realize_φPairDecomp2] at hy'
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hy'
  exact ⟨hx'M, hy'M⟩

/-- If `M` is `paperSigma`-elementary and `x, s ∈ M`, then `insert x s ∈ M`. -/
theorem IsSigmaElementary.insert_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M)
    {x s : ZFSet.{u}} (hx : x ∈ M) (hs : s ∈ M) : insert x s ∈ M := by
  have hm : ⟨2, φInsert.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨t, htM, ht⟩ := hM.exists_witness φInsert hm ![mkM x hx, mkM s hs]
    ⟨insert x s, by rw [snoc_mk2, realize_φInsert]⟩
  rw [snoc_mk2, realize_φInsert] at ht
  exact ht ▸ htM

/-- Every `Finset` of elements of `M` has its canonical `ZFSet` encoding `encodeFinset s` in `M`. -/
theorem IsSigmaElementary.finset_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M)
    (s : Finset ZFSet.{u}) (hs : ∀ x ∈ s, x ∈ M) :
    encodeFinset s ∈ M := by
  classical
  induction s using Finset.induction with
  | empty => exact encodeFinset_empty ▸ hM.empty_mem
  | insert a s _ ih =>
    rw [encodeFinset_insert]
    exact hM.insert_mem (hs a (Finset.mem_insert_self a s))
      (ih fun x hx ↦ hs x (Finset.mem_insert_of_mem hx))

/-- Every finite von Neumann ordinal `((n : Ordinal.{u}).toZFSet)` belongs to `M`. -/
theorem IsSigmaElementary.natCast_toZFSet_mem {M : ZFSet.{u}} (hM : IsSigmaElementary paperSigma M)
    (n : ℕ) : ((n : Ordinal.{u}).toZFSet) ∈ M := by
  induction n with
  | zero => simpa using hM.empty_mem
  | succ n ih =>
    rw [Nat.cast_succ, Ordinal.toZFSet_add_one]
    exact hM.insert_mem ih ih

/-- If `encodeGraph G hG ∈ M`, `G.IsLink e x y`, and `e ∈ M`, then `x ∈ M` and `y ∈ M`. -/
theorem IsSigmaElementary.endpoints_mem_of_encodeGraph_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) {e x y : ZFSet.{u}} (hl : G.IsLink e x y) (heM : e ∈ M) :
    x ∈ M ∧ y ∈ M := by
  have hm1 : ⟨2, φEdgeEnd1.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨3, φEdgeEnd2.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hex1 : ∃ x₀ : ZFSet.{u}, φEdgeEnd1.Realize Empty.elim
      (Fin.snoc (fun i : Fin 2 ↦ (![mkM (encodeGraph G hG) hzG, mkM e heM] i).1) x₀) := by
    refine ⟨x, ?_⟩
    rw [snoc_mk2, realize_φEdgeEnd1]
    exact ⟨y, by rw [snoc3_eq, realize_φEdgeEnd2]; exact
      ⟨encodeVertexSet G hG, encodeLinkSet G hG, encodeGraph_def G hG,
        pair_mem_encodeLinkSet_iff.mpr hl⟩⟩
  obtain ⟨x', hx'M, hx'⟩ := hM.exists_witness φEdgeEnd1 hm1 ![mkM _ hzG, mkM e heM] hex1
  rw [snoc_mk2, realize_φEdgeEnd1] at hx'
  have hex2 : ∃ y₀ : ZFSet.{u}, φEdgeEnd2.Realize Empty.elim
      (Fin.snoc (fun i : Fin 3 ↦
        (![mkM (encodeGraph G hG) hzG, mkM e heM, mkM x' hx'M] i).1) y₀) := by
    obtain ⟨y₀, hy₀⟩ := hx'
    exact ⟨y₀, by rwa [snoc_mk3, ← snoc3_eq]⟩
  obtain ⟨y', hy'M, hy'⟩ := hM.exists_witness φEdgeEnd2 hm2
    ![mkM _ hzG, mkM e heM, mkM x' hx'M] hex2
  rw [snoc_mk3, realize_φEdgeEnd2] at hy'
  obtain ⟨zV, zL, hzG_eq, hmem⟩ := hy'
  rw [encodeGraph_def] at hzG_eq
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hzG_eq
  have hl' : G.IsLink e x' y' := pair_mem_encodeLinkSet_iff.mp hmem
  rcases hl.left_eq_or_eq hl' with rfl | rfl
  · exact ⟨hx'M, (hl.right_unique hl') ▸ hy'M⟩
  · exact ⟨hy'M, (hl.right_unique hl'.symm).symm ▸ hx'M⟩

/-- When `encodeGraph G hG ∈ M`, every edge `e ∈ E(G) ∩ M` has its endpoints in `M`, so
`E(submodelGraph G M M) = E(G) ∩ M`. -/
theorem edgeSet_submodelGraph_eq_of_encodeGraph_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {hG : IsSmallGraph G}
    (hzG : encodeGraph G hG ∈ M) :
    E(submodelGraph G (M : Set ZFSet.{u}) (M : Set ZFSet.{u})) = E(G) ∩ (M : Set ZFSet.{u}) := by
  ext e
  change (e ∈ E(G) ∩ (M : Set ZFSet.{u}) ∧
    ∀ x y, G.IsLink e x y → x ∈ (M : Set ZFSet.{u}) ∧ y ∈ (M : Set ZFSet.{u})) ↔
    e ∈ E(G) ∩ (M : Set ZFSet.{u})
  exact ⟨fun h ↦ h.1, fun ⟨heG, heM⟩ ↦ ⟨⟨heG, heM⟩,
    fun _ _ hl ↦ hM.endpoints_mem_of_encodeGraph_mem hzG hl heM⟩⟩

/-- If `encodeDigraph o hG ∈ M` and `e ∈ E(G) ∩ M`, then `o.tail ⟨e, he⟩ ∈ M` and
`o.head ⟨e, he⟩ ∈ M`. -/
theorem IsSigmaElementary.tail_head_mem_of_encodeDigraph_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation}
    {hG : IsSmallGraph G} (hzD : encodeDigraph o hG ∈ M) {e : ZFSet.{u}} (he : e ∈ E(G))
    (heM : e ∈ M) :
    (o.tail ⟨e, he⟩ : ZFSet.{u}) ∈ M ∧ (o.head ⟨e, he⟩ : ZFSet.{u}) ∈ M := by
  have hm1 : ⟨2, φArcEnd1.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨3, φArcEnd2.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hex1 : ∃ x₀ : ZFSet.{u}, φArcEnd1.Realize Empty.elim
      (Fin.snoc (fun i : Fin 2 ↦ (![mkM (encodeDigraph o hG) hzD, mkM e heM] i).1) x₀) := by
    refine ⟨(o.tail ⟨e, he⟩ : ZFSet.{u}), ?_⟩
    rw [snoc_mk2, realize_φArcEnd1]
    exact ⟨(o.head ⟨e, he⟩ : ZFSet.{u}), by rw [snoc3_eq, realize_φArcEnd2]; exact
      ⟨encodeVertexSet G hG, encodeLinkSet G hG, encodeArcSet o hG,
        by rw [encodeDigraph_def, encodeGraph_def],
        pair_mem_encodeArcSet_iff.mpr ⟨he, rfl, rfl⟩⟩⟩
  obtain ⟨x', hx'M, hx'⟩ := hM.exists_witness φArcEnd1 hm1 ![mkM _ hzD, mkM e heM] hex1
  rw [snoc_mk2, realize_φArcEnd1] at hx'
  have hex2 : ∃ y₀ : ZFSet.{u}, φArcEnd2.Realize Empty.elim
      (Fin.snoc (fun i : Fin 3 ↦
        (![mkM (encodeDigraph o hG) hzD, mkM e heM, mkM x' hx'M] i).1) y₀) := by
    obtain ⟨y₀, hy₀⟩ := hx'
    exact ⟨y₀, by rwa [snoc_mk3, ← snoc3_eq]⟩
  obtain ⟨y', hy'M, hy'⟩ := hM.exists_witness φArcEnd2 hm2
    ![mkM _ hzD, mkM e heM, mkM x' hx'M] hex2
  rw [snoc_mk3, realize_φArcEnd2] at hy'
  obtain ⟨zV, zL, zA, hzD_eq, hmem⟩ := hy'
  rw [encodeDigraph_def, encodeGraph_def] at hzD_eq
  obtain ⟨hG_eq, rfl⟩ := ZFSet.pair_inj.mp hzD_eq
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hG_eq
  obtain ⟨_, htail, hhead⟩ := pair_mem_encodeArcSet_iff.mp hmem
  exact ⟨htail ▸ hx'M, hhead ▸ hy'M⟩

/-- If `encodeGraph G hG ∈ M` and `N ∈ M`, then the encoding of `G \ N` belongs to `M`. -/
theorem IsSigmaElementary.encodeGraph_deleteEdges_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}}
    {hG : IsSmallGraph G} (hzG : encodeGraph G hG ∈ M) {N : ZFSet.{u}} (hNM : N ∈ M) :
    encodeGraph (G.deleteEdges (N : Set ZFSet.{u})) (hG.deleteEdges (N : Set ZFSet.{u})) ∈ M := by
  have hm : ⟨2, φDeleteGraph.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  let G' := G.deleteEdges (N : Set ZFSet.{u})
  let hG' := hG.deleteEdges (N : Set ZFSet.{u})
  have hV_eq : encodeVertexSet G' hG' = encodeVertexSet G hG := by ext x; simp [G']
  have hex : ∃ z₀ : ZFSet.{u}, φDeleteGraph.Realize Empty.elim
      (Fin.snoc (fun i : Fin 2 ↦ (![mkM (encodeGraph G hG) hzG, mkM N hNM] i).1) z₀) := by
    refine ⟨encodeGraph G' hG', ?_⟩
    rw [snoc_mk2, realize_φDeleteGraph]
    refine ⟨encodeVertexSet G hG, encodeLinkSet G hG, encodeLinkSet G' hG',
      encodeGraph_def G hG, by rw [encodeGraph_def, hV_eq], ?_, ?_⟩
    · intro p hp
      obtain ⟨e, x, y, rfl, hl'⟩ := exists_of_mem_encodeLinkSet hp
      rw [Graph.deleteEdges_isLink] at hl'
      refine ⟨pair_mem_encodeLinkSet_iff.mpr hl'.1, ?_⟩
      rintro ⟨e', he'N, _, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact hl'.2 he'N
    · intro p hp hnot
      obtain ⟨e, x, y, rfl, hl⟩ := exists_of_mem_encodeLinkSet hp
      refine pair_mem_encodeLinkSet_iff.mpr ?_
      rw [Graph.deleteEdges_isLink]
      exact ⟨hl, fun heN ↦ hnot ⟨e, heN, x, y, rfl⟩⟩
  obtain ⟨z, hzM, hz⟩ := hM.exists_witness φDeleteGraph hm ![mkM _ hzG, mkM N hNM] hex
  rw [snoc_mk2, realize_φDeleteGraph] at hz
  obtain ⟨zV, zL, zL', hzG_eq, hz_eq, hL1, hL2⟩ := hz
  rw [encodeGraph_def] at hzG_eq
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hzG_eq
  have hzL' : zL' = encodeLinkSet G' hG' := ZFSet.ext fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨hpL, hnot⟩ := hL1 p hp
      obtain ⟨e, x, y, rfl, hl⟩ := exists_of_mem_encodeLinkSet hpL
      refine pair_mem_encodeLinkSet_iff.mpr ?_
      rw [Graph.deleteEdges_isLink]
      exact ⟨hl, fun heN ↦ hnot ⟨e, heN, x, y, rfl⟩⟩
    · obtain ⟨e, x, y, rfl, hl'⟩ := exists_of_mem_encodeLinkSet hp
      rw [Graph.deleteEdges_isLink] at hl'
      refine hL2 _ (pair_mem_encodeLinkSet_iff.mpr hl'.1) ?_
      rintro ⟨e', he'N, _, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact hl'.2 he'N
  rw [hz_eq, hzL', ← hV_eq, ← encodeGraph_def] at hzM
  exact hzM

/-- If `encodeDigraph o hG ∈ M` and `N ∈ M`, then the encoding of `D \ N` belongs to `M`. -/
theorem IsSigmaElementary.encodeDigraph_deleteEdges_mem {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {G : Graph ZFSet.{u} ZFSet.{u}} {o : G.Orientation}
    {hG : IsSmallGraph G} (hzD : encodeDigraph o hG ∈ M) {N : ZFSet.{u}} (hNM : N ∈ M) :
    encodeDigraph (o.restrict (Graph.deleteEdges_le (F := (N : Set ZFSet.{u}))))
      (hG.deleteEdges (N : Set ZFSet.{u})) ∈ M := by
  have hm : ⟨2, φDeleteDigraph.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  let G' := G.deleteEdges (N : Set ZFSet.{u})
  let o' := o.restrict (Graph.deleteEdges_le (F := (N : Set ZFSet.{u})))
  let hG' := hG.deleteEdges (N : Set ZFSet.{u})
  have hV_eq : encodeVertexSet G' hG' = encodeVertexSet G hG := by ext x; simp [G']
  have hex : ∃ z₀ : ZFSet.{u}, φDeleteDigraph.Realize Empty.elim
      (Fin.snoc (fun i : Fin 2 ↦ (![mkM (encodeDigraph o hG) hzD, mkM N hNM] i).1) z₀) := by
    refine ⟨encodeDigraph o' hG', ?_⟩
    rw [snoc_mk2, realize_φDeleteDigraph]
    refine ⟨encodeVertexSet G hG, encodeLinkSet G hG, encodeArcSet o hG,
      encodeLinkSet G' hG', encodeArcSet o' hG',
      by rw [encodeDigraph_def, encodeGraph_def],
      by rw [encodeDigraph_def, encodeGraph_def, hV_eq],
      ⟨fun p hp ↦ ?_, fun p hp hnot ↦ ?_⟩, ⟨fun p hp ↦ ?_, fun p hp hnot ↦ ?_⟩⟩
    · obtain ⟨e, x, y, rfl, hl'⟩ := exists_of_mem_encodeLinkSet hp
      rw [Graph.deleteEdges_isLink] at hl'
      refine ⟨pair_mem_encodeLinkSet_iff.mpr hl'.1, ?_⟩
      rintro ⟨e', he'N, _, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact hl'.2 he'N
    · obtain ⟨e, x, y, rfl, hl⟩ := exists_of_mem_encodeLinkSet hp
      refine pair_mem_encodeLinkSet_iff.mpr ?_
      rw [Graph.deleteEdges_isLink]
      exact ⟨hl, fun heN ↦ hnot ⟨e, heN, x, y, rfl⟩⟩
    · obtain ⟨e, x, y, he', rfl, htail, hhead⟩ := exists_of_mem_encodeArcSet hp
      have he : e ∈ E(G) := Graph.deleteEdges_le.edgeSet_mono he'
      have heN : e ∉ (N : Set ZFSet.{u}) := (Graph.edgeSet_deleteEdges G _ ▸ he').2
      rw [Graph.Orientation.coe_restrict_tail] at htail
      rw [Graph.Orientation.coe_restrict_head] at hhead
      refine ⟨pair_mem_encodeArcSet_iff.mpr ⟨he, htail, hhead⟩, ?_⟩
      rintro ⟨e', he'N, _, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact heN he'N
    · obtain ⟨e, x, y, he, rfl, htail, hhead⟩ := exists_of_mem_encodeArcSet hp
      have he' : e ∈ E(G') :=
        (Graph.edgeSet_deleteEdges G _).symm ▸ ⟨he, fun heN ↦ hnot ⟨e, heN, x, y, rfl⟩⟩
      refine pair_mem_encodeArcSet_iff.mpr ⟨he', ?_, ?_⟩
      · rw [Graph.Orientation.coe_restrict_tail]; exact htail
      · rw [Graph.Orientation.coe_restrict_head]; exact hhead
  obtain ⟨z, hzM, hz⟩ := hM.exists_witness φDeleteDigraph hm ![mkM _ hzD, mkM N hNM] hex
  rw [snoc_mk2, realize_φDeleteDigraph] at hz
  obtain ⟨zV, zL, zA, zL', zA', hzD_eq, hz_eq, ⟨hL1, hL2⟩, ⟨hA1, hA2⟩⟩ := hz
  rw [encodeDigraph_def, encodeGraph_def] at hzD_eq
  obtain ⟨hG_eq, rfl⟩ := ZFSet.pair_inj.mp hzD_eq
  obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp hG_eq
  have hzL' : zL' = encodeLinkSet G' hG' := ZFSet.ext fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨hpL, hnot⟩ := hL1 p hp
      obtain ⟨e, x, y, rfl, hl⟩ := exists_of_mem_encodeLinkSet hpL
      refine pair_mem_encodeLinkSet_iff.mpr ?_
      rw [Graph.deleteEdges_isLink]
      exact ⟨hl, fun heN ↦ hnot ⟨e, heN, x, y, rfl⟩⟩
    · obtain ⟨e, x, y, rfl, hl'⟩ := exists_of_mem_encodeLinkSet hp
      rw [Graph.deleteEdges_isLink] at hl'
      refine hL2 _ (pair_mem_encodeLinkSet_iff.mpr hl'.1) ?_
      rintro ⟨e', he'N, _, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact hl'.2 he'N
  have hzA' : zA' = encodeArcSet o' hG' := ZFSet.ext fun p ↦ by
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · obtain ⟨hpA, hnot⟩ := hA1 p hp
      obtain ⟨e, x, y, he, rfl, htail, hhead⟩ := exists_of_mem_encodeArcSet hpA
      have he' : e ∈ E(G') :=
        (Graph.edgeSet_deleteEdges G _).symm ▸ ⟨he, fun heN ↦ hnot ⟨e, heN, x, y, rfl⟩⟩
      refine pair_mem_encodeArcSet_iff.mpr ⟨he', ?_, ?_⟩
      · rw [Graph.Orientation.coe_restrict_tail]; exact htail
      · rw [Graph.Orientation.coe_restrict_head]; exact hhead
    · obtain ⟨e, x, y, he', rfl, htail, hhead⟩ := exists_of_mem_encodeArcSet hp
      have he : e ∈ E(G) := Graph.deleteEdges_le.edgeSet_mono he'
      have heN : e ∉ (N : Set ZFSet.{u}) := (Graph.edgeSet_deleteEdges G _ ▸ he').2
      rw [Graph.Orientation.coe_restrict_tail] at htail
      rw [Graph.Orientation.coe_restrict_head] at hhead
      refine hA2 _ (pair_mem_encodeArcSet_iff.mpr ⟨he, htail, hhead⟩) ?_
      rintro ⟨e', he'N, _, _, heq⟩
      obtain ⟨rfl, _⟩ := ZFSet.pair_inj.mp heq
      exact heN he'N
  rw [hz_eq, hzL', hzA', ← hV_eq, ← encodeGraph_def, ← encodeDigraph_def] at hzM
  exact hzM

/-- Witness reflection for `IsMinSepWitness` into `M`. -/
theorem IsSigmaElementary.reflect_minSepWitness {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {zG u v : ZFSet.{u}}
    (hzGM : zG ∈ M) (huM : u ∈ M) (hvM : v ∈ M)
    (hex : ∃ ν zE' zf : ZFSet.{u}, IsMinSepWitness zG u v ν zE' zf) :
    ∃ ν ∈ M, ∃ zE' ∈ M, ∃ zf ∈ M, IsMinSepWitness zG u v ν zE' zf := by
  have hm1 : ⟨3, φMinSep1.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨4, φMinSep2.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm3 : ⟨5, φMinSep3.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨ν₀, zE₀, zf₀, hmin₀⟩ := hex
  have hex1 : ∃ ν : ZFSet.{u}, φMinSep1.Realize Empty.elim
      (Fin.snoc (fun i : Fin 3 ↦ (![mkM zG hzGM, mkM u huM, mkM v hvM] i).1) ν) := by
    refine ⟨ν₀, ?_⟩
    rw [snoc_mk3, realize_φMinSep1]
    exact ⟨zE₀, by rw [snoc4_eq, realize_φMinSep2]; exact
      ⟨zf₀, by rw [snoc5_eq, realize_φMinSep3]; exact hmin₀⟩⟩
  obtain ⟨ν, hνM, hν⟩ := hM.exists_witness φMinSep1 hm1 ![mkM zG hzGM, mkM u huM, mkM v hvM] hex1
  rw [snoc_mk3, realize_φMinSep1] at hν
  have hex2 : ∃ zE' : ZFSet.{u}, φMinSep2.Realize Empty.elim
      (Fin.snoc (fun i : Fin 4 ↦ (![mkM zG hzGM, mkM u huM, mkM v hvM, mkM ν hνM] i).1) zE') := by
    obtain ⟨zE', hzE'⟩ := hν
    exact ⟨zE', by rwa [snoc_mk4, ← snoc4_eq]⟩
  obtain ⟨zE', hzE'M, hzE'⟩ := hM.exists_witness φMinSep2 hm2
    ![mkM zG hzGM, mkM u huM, mkM v hvM, mkM ν hνM] hex2
  rw [snoc_mk4, realize_φMinSep2] at hzE'
  have hex3 : ∃ zf : ZFSet.{u}, φMinSep3.Realize Empty.elim
      (Fin.snoc (fun i : Fin 5 ↦
        (![mkM zG hzGM, mkM u huM, mkM v hvM, mkM ν hνM, mkM zE' hzE'M] i).1) zf) := by
    obtain ⟨zf, hzf⟩ := hzE'
    exact ⟨zf, by rwa [snoc_mk5, ← snoc5_eq]⟩
  obtain ⟨zf, hzfM, hzf⟩ := hM.exists_witness φMinSep3 hm3
    ![mkM zG hzGM, mkM u huM, mkM v hvM, mkM ν hνM, mkM zE' hzE'M] hex3
  rw [snoc_mk5, realize_φMinSep3] at hzf
  exact ⟨ν, hνM, zE', hzE'M, zf, hzfM, hzf⟩

/-- Witness reflection for function-graph evaluation `ZFSet.pair i e ∈ zf` into `M`. -/
theorem IsSigmaElementary.reflect_pairApp {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {zf i : ZFSet.{u}} (hzfM : zf ∈ M) (hiM : i ∈ M)
    (hex : ∃ e : ZFSet.{u}, ZFSet.pair i e ∈ zf) :
    ∃ e ∈ M, ZFSet.pair i e ∈ zf := by
  have hm : ⟨2, φPairApp.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨e₀, he₀⟩ := hex
  obtain ⟨e, heM, he⟩ := hM.exists_witness φPairApp hm ![mkM zf hzfM, mkM i hiM]
    ⟨e₀, by rw [snoc_mk2, realize_φPairApp]; exact he₀⟩
  rw [snoc_mk2, realize_φPairApp] at he
  exact ⟨e, heM, he⟩

/-- Witness reflection for a single step of an encoded walk sequence into `M`. -/
theorem IsSigmaElementary.reflect_walkStep {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {seq zR zF₀ i iSucc : ZFSet.{u}}
    (hseqM : seq ∈ M) (hzRM : zR ∈ M) (hzF₀M : zF₀ ∈ M) (hiM : i ∈ M) (hiSuccM : iSucc ∈ M)
    (hex : ∃ x y e : ZFSet.{u},
      ZFSet.pair i x ∈ seq ∧ ZFSet.pair iSucc y ∈ seq ∧
      ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀) :
    ∃ x ∈ M, ∃ y ∈ M, ∃ e ∈ M,
      ZFSet.pair i x ∈ seq ∧ ZFSet.pair iSucc y ∈ seq ∧
      ZFSet.pair e (ZFSet.pair x y) ∈ zR ∧ e ∉ zF₀ := by
  have hm1 : ⟨5, φWalkStep1.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨6, φWalkStep2.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm3 : ⟨7, φWalkStep3.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨x₀, y₀, e₀, h₀⟩ := hex
  have hex1 : ∃ x : ZFSet.{u}, φWalkStep1.Realize Empty.elim
      (Fin.snoc (fun j : Fin 5 ↦
        (![mkM seq hseqM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM i hiM, mkM iSucc hiSuccM] j).1) x) := by
    refine ⟨x₀, ?_⟩
    rw [snoc_mk5, realize_φWalkStep1]
    exact ⟨y₀, by rw [snoc6_eq, realize_φWalkStep2]; exact
      ⟨e₀, by rw [snoc7_eq, realize_φWalkStep3]; exact h₀⟩⟩
  obtain ⟨x, hxM, hx⟩ := hM.exists_witness φWalkStep1 hm1
    ![mkM seq hseqM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM i hiM, mkM iSucc hiSuccM] hex1
  rw [snoc_mk5, realize_φWalkStep1] at hx
  have hex2 : ∃ y : ZFSet.{u}, φWalkStep2.Realize Empty.elim
      (Fin.snoc (fun j : Fin 6 ↦ (![mkM seq hseqM, mkM zR hzRM, mkM zF₀ hzF₀M,
        mkM i hiM, mkM iSucc hiSuccM, mkM x hxM] j).1) y) := by
    obtain ⟨y, hy⟩ := hx
    exact ⟨y, by rwa [snoc_mk6, ← snoc6_eq]⟩
  obtain ⟨y, hyM, hy⟩ := hM.exists_witness φWalkStep2 hm2
    ![mkM seq hseqM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM i hiM, mkM iSucc hiSuccM, mkM x hxM] hex2
  rw [snoc_mk6, realize_φWalkStep2] at hy
  have hex3 : ∃ e : ZFSet.{u}, φWalkStep3.Realize Empty.elim
      (Fin.snoc (fun j : Fin 7 ↦ (![mkM seq hseqM, mkM zR hzRM, mkM zF₀ hzF₀M,
        mkM i hiM, mkM iSucc hiSuccM, mkM x hxM, mkM y hyM] j).1) e) := by
    obtain ⟨e, he⟩ := hy
    exact ⟨e, by rwa [snoc_mk7, ← snoc7_eq]⟩
  obtain ⟨e, heM, he⟩ := hM.exists_witness φWalkStep3 hm3
    ![mkM seq hseqM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM i hiM, mkM iSucc hiSuccM,
      mkM x hxM, mkM y hyM] hex3
  rw [snoc_mk7, realize_φWalkStep3] at he
  exact ⟨x, hxM, y, hyM, e, heM, he⟩

/-- Witness reflection for an encoded walk sequence starting in `zS` into `M`. -/
theorem IsSigmaElementary.reflect_reachWalkSeq {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {zV zS zR zF₀ w : ZFSet.{u}}
    (hzVM : zV ∈ M) (hzSM : zS ∈ M) (hzRM : zR ∈ M) (hzF₀M : zF₀ ∈ M) (hwM : w ∈ M)
    (hex : ∃ s ∈ zS, ∃ k seq : ZFSet.{u}, IsWalkSeq zV zR zF₀ k s w seq) :
    ∃ s ∈ zS, s ∈ M ∧ ∃ k ∈ M, ∃ seq ∈ M, IsWalkSeq zV zR zF₀ k s w seq := by
  have hm1 : ⟨5, φReachStart.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨6, φReachLen.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm3 : ⟨7, φReachSeq.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨s₀, hs₀S, k₀, seq₀, h₀⟩ := hex
  have hex1 : ∃ s : ZFSet.{u}, φReachStart.Realize Empty.elim
      (Fin.snoc (fun j : Fin 5 ↦
        (![mkM zV hzVM, mkM zS hzSM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM w hwM] j).1) s) := by
    refine ⟨s₀, ?_⟩
    rw [snoc_mk5, realize_φReachStart]
    exact ⟨hs₀S, k₀, by rw [snoc6_eq, realize_φReachLen]; exact
      ⟨seq₀, by rw [snoc7_eq, realize_φReachSeq]; exact h₀⟩⟩
  obtain ⟨s, hsM, hs⟩ := hM.exists_witness φReachStart hm1
    ![mkM zV hzVM, mkM zS hzSM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM w hwM] hex1
  rw [snoc_mk5, realize_φReachStart] at hs
  obtain ⟨hsS, hs_len⟩ := hs
  have hex2 : ∃ k : ZFSet.{u}, φReachLen.Realize Empty.elim
      (Fin.snoc (fun j : Fin 6 ↦ (![mkM zV hzVM, mkM zS hzSM, mkM zR hzRM,
        mkM zF₀ hzF₀M, mkM w hwM, mkM s hsM] j).1) k) := by
    obtain ⟨k, hk⟩ := hs_len
    exact ⟨k, by rwa [snoc_mk6, ← snoc6_eq]⟩
  obtain ⟨k, hkM, hk⟩ := hM.exists_witness φReachLen hm2
    ![mkM zV hzVM, mkM zS hzSM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM w hwM, mkM s hsM] hex2
  rw [snoc_mk6, realize_φReachLen] at hk
  have hex3 : ∃ seq : ZFSet.{u}, φReachSeq.Realize Empty.elim
      (Fin.snoc (fun j : Fin 7 ↦ (![mkM zV hzVM, mkM zS hzSM, mkM zR hzRM,
        mkM zF₀ hzF₀M, mkM w hwM, mkM s hsM, mkM k hkM] j).1) seq) := by
    obtain ⟨seq, hseq⟩ := hk
    exact ⟨seq, by rwa [snoc_mk7, ← snoc7_eq]⟩
  obtain ⟨seq, hseqM, hseq⟩ := hM.exists_witness φReachSeq hm3
    ![mkM zV hzVM, mkM zS hzSM, mkM zR hzRM, mkM zF₀ hzF₀M, mkM w hwM,
      mkM s hsM, mkM k hkM] hex3
  rw [snoc_mk7, realize_φReachSeq] at hseq
  exact ⟨s, hsS, hsM, k, hkM, seq, hseqM, hseq⟩

/-- Witness reflection for the directed reachability set `zX'` into `M`. -/
theorem IsSigmaElementary.reflect_dirReachSet {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {zD zS zF₀ : ZFSet.{u}}
    (hzDM : zD ∈ M) (hzSM : zS ∈ M) (hzF₀M : zF₀ ∈ M)
    (hex : ∃ zX' : ZFSet.{u},
      (∀ w ∈ zX', IsDirReach zD zS zF₀ w) ∧
      ∃ zV zL zA : ZFSet.{u},
        zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        ∀ w ∈ zV, IsDirReach zD zS zF₀ w → w ∈ zX') :
    ∃ zX' ∈ M,
      (∀ w ∈ zX', IsDirReach zD zS zF₀ w) ∧
      ∃ zV zL zA : ZFSet.{u},
        zD = ZFSet.pair (ZFSet.pair zV zL) zA ∧
        ∀ w ∈ zV, IsDirReach zD zS zF₀ w → w ∈ zX' := by
  have hm : ⟨3, φDirReachSet.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨zX'₀, h₀⟩ := hex
  obtain ⟨zX', hzX'M, hzX'⟩ := hM.exists_witness φDirReachSet hm
    ![mkM zD hzDM, mkM zS hzSM, mkM zF₀ hzF₀M]
    ⟨zX'₀, by rw [snoc_mk3, realize_φDirReachSet]; exact h₀⟩
  rw [snoc_mk3, realize_φDirReachSet] at hzX'
  exact ⟨zX', hzX'M, hzX'⟩

/-- Witness reflection for `IsCardBijection` into `M` (used for Proposition 4). -/
theorem IsSigmaElementary.reflect_cardBijection {M : ZFSet.{u}}
    (hM : IsSigmaElementary paperSigma M) {X : ZFSet.{u}} (hXM : X ∈ M)
    (hex : ∃ ν zf : ZFSet.{u}, IsCardBijection X ν zf) :
    ∃ ν ∈ M, ∃ zf ∈ M, IsCardBijection X ν zf := by
  have hm1 : ⟨1, φCardBij1.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  have hm2 : ⟨2, φCardBij2.ex⟩ ∈ paperSigma := by simp only [paperSigma, List.mem_cons]; tauto
  obtain ⟨ν₀, zf₀, h₀⟩ := hex
  have hex1 : ∃ ν : ZFSet.{u}, φCardBij1.Realize Empty.elim
      (Fin.snoc (fun i : Fin 1 ↦ (![mkM X hXM] i).1) ν) :=
    ⟨ν₀, by rw [snoc_mk1, realize_φCardBij1]; exact
      ⟨zf₀, by rw [snoc2_eq, realize_φCardBij2]; exact h₀⟩⟩
  obtain ⟨ν, hνM, hν⟩ := hM.exists_witness φCardBij1 hm1 ![mkM X hXM] hex1
  rw [snoc_mk1, realize_φCardBij1] at hν
  have hex2 : ∃ zf : ZFSet.{u}, φCardBij2.Realize Empty.elim
      (Fin.snoc (fun i : Fin 2 ↦ (![mkM X hXM, mkM ν hνM] i).1) zf) := by
    obtain ⟨zf, hzf⟩ := hν
    exact ⟨zf, by rwa [snoc_mk2, ← snoc2_eq]⟩
  obtain ⟨zf, hzfM, hzf⟩ := hM.exists_witness φCardBij2 hm2 ![mkM X hXM, mkM ν hνM] hex2
  rw [snoc_mk2, realize_φCardBij2] at hzf
  exact ⟨ν, hνM, zf, hzfM, hzf⟩

end ReflectionLemmas

end Papers.arxiv_1704_08830
