module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Morrison, David Penneys, "Monoidal
   categories enriched in braided monoidal categories", arXiv:1701.00567,
   https://arxiv.org/abs/1701.00567. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1701_00567.EnrichedFunctoriality
public import Papers.arxiv_1701_00567.MainEquivalenceFromEnriched
public import Papers.arxiv_1701_00567.PairFunctoriality

/-!
# Theorem 1.1: Bijective Correspondence on Equivalence Classes

Packages the two-sided inverse constructions (`fromFunctorToEnrichedAndBack` and
`fromEnrichedToFunctorAndBack`) together with equivalence invariance
(`vMonoidalEquivToPairEquiv` and `pairEquivToQuotEquiv`) into an explicit bijection `Equiv`
(`mainBijection`) formalizing Theorem 1.1 (`enriched.tex:116-127`) of Morrison and
Penneys (`arXiv:1701.00567v1`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1701_00567.EnrichedMonoidalDatum`: rigid $\mathcal{V}$-monoidal categories
  whose categorified trace $\mathrm{Tr}_{\mathcal{V}}$ admits a left adjoint.
- `Papers.arxiv_1701_00567.UnitalOplaxPairDatum`: rigid strict monoidal categories equipped
  with a unital braided oplax monoidal functor $\mathcal{F}^Z : \mathcal{V} \to Z(\mathcal{T})$
  whose underlying functor admits a right adjoint.
- `Papers.arxiv_1701_00567.enrichedDataSetoid`, `Papers.arxiv_1701_00567.pairDataSetoid`:
  equivalence relations by `VMonoidalEquivalence` and `PairEquivalence`.
- `Papers.arxiv_1701_00567.mainBijection`: Theorem 1.1 (`enriched.tex:116-127`),
  establishing `Quotient (enrichedDataSetoid V) ≃ Quotient (pairDataSetoid V)`.

## Source correspondence

- `enriched.tex`, Section 1 (Theorem 1.1, lines 116–127) and
  Section 7 (`lines 3397–3914`, `arXiv:1701.00567v1`).

## Source notes

- As shown by `erratum_unitality_counterexample` (`ExamplesAndErrata.lean`), the unitality
  condition `[IsIso (Functor.OplaxMonoidal.η FZ)]` is required for Proposition 6.12 and
  Theorem 1.1, and is automatically satisfied by every lifted pair `toPairDatum D` via
  `instIsIsoOplaxCenterLift_η`.
- Following `enriched.tex:132`, `UnitalOplaxPairDatum` assumes `[IsStrictMonoidal T]`; arbitrary
  monoidal categories bridge via Mac Lane strictification `Strictify` (`StrictMonoidal.lean`).
-/

public section

namespace Papers.arxiv_1701_00567

open CategoryTheory MonoidalCategory BraidedCategory

universe w v u₁

section MainTheoremBijection

variable (V : Type v) [Category.{w} V] [MonoidalCategory V] [BraidedCategory V]

/-- A rigid $\mathcal{V}$-monoidal category $\mathcal{C}$ such that the categorified trace
$\mathrm{Tr}_{\mathcal{V}} : \mathcal{C}^{\mathcal{V}} \to \mathcal{V}$ admits a left
adjoint (Theorem 1.1, `enriched.tex:122`). -/
structure EnrichedMonoidalDatum where
  /-- Underlying object type of the $\mathcal{V}$-monoidal category. -/
  C : Type u₁
  /-- $\mathcal{V}$-monoidal category structure on `C`. -/
  [instVMon : VMonoidalCategory V C]
  /-- Rigidity of `C`. -/
  [instRigid : RigidVMonoidal V C]
  /-- Left adjoint functor `V ⥤ ForgetEnrichment V C` to `traceFunctor V C`. -/
  F : V ⥤ ForgetEnrichment V C
  /-- Adjunction `F ⊣ traceFunctor V C`. -/
  adj : F ⊣ traceFunctor V C

attribute [scoped instance] EnrichedMonoidalDatum.instVMon EnrichedMonoidalDatum.instRigid

/-- A rigid strict monoidal category $\mathcal{T}$ equipped with a unital braided oplax
monoidal functor $\mathcal{F}^Z : \mathcal{V} \to Z(\mathcal{T})$ whose underlying functor
$\mathcal{F} : \mathcal{V} \to \mathcal{T}$ admits a right adjoint (Theorem 1.1,
`enriched.tex:124`). -/
structure UnitalOplaxPairDatum where
  /-- Underlying object type of $\mathcal{T}$. -/
  T : Type u₁
  /-- Category structure on `T`. -/
  [instCat : Category.{w} T]
  /-- Monoidal structure on `T`. -/
  [instMon : MonoidalCategory T]
  /-- Strict monoidality on objects (`enriched.tex:132`). -/
  [instStrict : IsStrictMonoidal T]
  /-- Rigidity of `T`. -/
  [instRigid : RigidCategory T]
  /-- Braided oplax monoidal functor into the reversed Drinfeld center of `T`. -/
  FZ : V ⥤ RevCenter T
  /-- Oplax monoidal structure on `FZ`. -/
  [instOplax : FZ.OplaxMonoidal]
  /-- Braided oplax monoidal compatibility on `FZ`. -/
  [instOplaxBraided : FZ.OplaxBraided]
  /-- Oplax unitality `[IsIso (Functor.OplaxMonoidal.η FZ)]`. -/
  [instIsoEta : IsIso (Functor.OplaxMonoidal.η FZ)]
  /-- Right adjoint `T ⥤ V` to `forgetF FZ`. -/
  R : T ⥤ V
  /-- Adjunction `forgetF FZ ⊣ R`. -/
  adj : forgetF FZ ⊣ R

attribute [scoped instance] UnitalOplaxPairDatum.instCat UnitalOplaxPairDatum.instMon
  UnitalOplaxPairDatum.instStrict UnitalOplaxPairDatum.instRigid
  UnitalOplaxPairDatum.instOplax UnitalOplaxPairDatum.instOplaxBraided
  UnitalOplaxPairDatum.instIsoEta

/-- Setoid on `EnrichedMonoidalDatum V` identifying $\mathcal{V}$-monoidally equivalent
categories. -/
def enrichedDataSetoid : Setoid (EnrichedMonoidalDatum.{w, v, u₁} V) where
  r A B := Nonempty (VMonoidalEquivalence V A.C B.C)
  iseqv :=
    { refl A := ⟨VMonoidalEquivalence.refl V A.C⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Setoid on `UnitalOplaxPairDatum V` identifying pairs via `PairEquivalence`. -/
def pairDataSetoid : Setoid (UnitalOplaxPairDatum.{w, v, u₁} V) where
  r P Q := Nonempty (PairEquivalence P.FZ Q.FZ)
  iseqv :=
    { refl P := ⟨PairEquivalence.refl P.FZ⟩
      symm := fun ⟨e⟩ ↦ ⟨e.symm⟩
      trans := fun ⟨e₁⟩ ⟨e₂⟩ ↦ ⟨e₁.trans e₂⟩ }

/-- Map a rigid $\mathcal{V}$-monoidal datum to the pair
$(\mathcal{C}^{\mathcal{V}}, \mathcal{F}^Z)$. -/
@[expose] noncomputable def toPairDatum (D : EnrichedMonoidalDatum.{w, v, u₁} V) :
    UnitalOplaxPairDatum.{w, v, u₁} V :=
  let : D.F.OplaxMonoidal := D.adj.leftAdjointOplaxMonoidal
  { T := ForgetEnrichment V D.C
    instCat := inferInstance
    instMon := inferInstance
    instStrict := inferInstance
    instRigid := inferInstance
    FZ := oplaxCenterLift D.adj
    instOplax := inferInstance
    instOplaxBraided := inferInstance
    instIsoEta := instIsIsoOplaxCenterLift_η D.adj
    R := traceFunctor V D.C
    adj := liftedTraceAdjunction D.adj }

/-- Map a unital braided oplax pair datum to the quotient $\mathcal{V}$-monoidal category
$\mathcal{T} \dslash \mathcal{F}^{\mathcal{V}}$. -/
@[expose] noncomputable def toEnrichedDatum (P : UnitalOplaxPairDatum.{w, v, u₁} V) :
    EnrichedMonoidalDatum.{w, v, u₁} V where
  C := QuotCat P.adj
  instVMon := instVMonoidalCategoryQuotCat P.adj
  instRigid := instRigidVMonoidalQuotCat P.adj
  F := quotLeftAdjoint P.adj
  adj := quotTraceAdjunction P.adj

private noncomputable def toPairDatum_equiv {A B : EnrichedMonoidalDatum.{w, v, u₁} V}
    (e : VMonoidalEquivalence V A.C B.C) :
    PairEquivalence (toPairDatum V A).FZ (toPairDatum V B).FZ := by
  let : A.F.OplaxMonoidal := A.adj.leftAdjointOplaxMonoidal
  let : B.F.OplaxMonoidal := B.adj.leftAdjointOplaxMonoidal
  exact vMonoidalEquivToPairEquiv A.adj B.adj e

private noncomputable def toEnrichedDatum_equiv {P Q : UnitalOplaxPairDatum.{w, v, u₁} V}
    (pe : PairEquivalence P.FZ Q.FZ) :
    VMonoidalEquivalence V (toEnrichedDatum V P).C (toEnrichedDatum V Q).C :=
  pairEquivToQuotEquiv P.adj Q.adj pe

private noncomputable def roundTrip_enriched (D : EnrichedMonoidalDatum.{w, v, u₁} V) :
    VMonoidalEquivalence V (toEnrichedDatum V (toPairDatum V D)).C D.C := by
  let : D.F.OplaxMonoidal := D.adj.leftAdjointOplaxMonoidal
  exact (fromEnrichedToFunctorAndBack D.adj).symm

private noncomputable def roundTrip_pair (P : UnitalOplaxPairDatum.{w, v, u₁} V) :
    PairEquivalence (toPairDatum V (toEnrichedDatum V P)).FZ P.FZ :=
  have h1 :
      @PairEquivalence V _ _ _ (toPairDatum V (toEnrichedDatum V P)).T
        (toPairDatum V (toEnrichedDatum V P)).instCat
        (toPairDatum V (toEnrichedDatum V P)).instMon
        (ForgetEnrichment V (QuotCat P.adj)) _ _
        (toPairDatum V (toEnrichedDatum V P)).FZ
        (toPairDatum V (toEnrichedDatum V P)).instOplax
        (toPairDatum V (toEnrichedDatum V P)).instOplaxBraided
        (oplaxCenterLift (quotTraceAdjunction P.adj))
        (@instOplaxMonoidalOplaxCenterLift V _ _ _ (QuotCat P.adj)
          (instVMonoidalCategoryQuotCat P.adj) (instRigidVMonoidalQuotCat P.adj)
          (quotLeftAdjoint P.adj) (quotTraceAdjunction P.adj)
          (instOplaxMonoidalQuotLeftAdjoint P.adj)
          (instIsMonoidalQuotTraceAdjunction P.adj))
        (@instOplaxBraidedCenterLift V _ _ _ (QuotCat P.adj)
          (instVMonoidalCategoryQuotCat P.adj) (instRigidVMonoidalQuotCat P.adj)
          (quotLeftAdjoint P.adj) (quotTraceAdjunction P.adj)
          (instOplaxMonoidalQuotLeftAdjoint P.adj)
          (instIsMonoidalQuotTraceAdjunction P.adj)) :=
    @vMonoidalEquivToPairEquiv V _ _ _ (QuotCat P.adj) (QuotCat P.adj)
      (instVMonoidalCategoryQuotCat P.adj) (instRigidVMonoidalQuotCat P.adj)
      (instVMonoidalCategoryQuotCat P.adj) (instRigidVMonoidalQuotCat P.adj)
      (quotLeftAdjoint P.adj) (quotLeftAdjoint P.adj)
      (quotTraceAdjunction P.adj) (quotTraceAdjunction P.adj)
      (quotTraceAdjunction P.adj).leftAdjointOplaxMonoidal
      (let : (quotLeftAdjoint P.adj).OplaxMonoidal :=
        (quotTraceAdjunction P.adj).leftAdjointOplaxMonoidal
       inferInstance)
      (instOplaxMonoidalQuotLeftAdjoint P.adj)
      (instIsMonoidalQuotTraceAdjunction P.adj)
      (VMonoidalEquivalence.refl V (QuotCat P.adj))
  @PairEquivalence.trans V _ _ _
    (toPairDatum V (toEnrichedDatum V P)).T (toPairDatum V (toEnrichedDatum V P)).instCat
    (toPairDatum V (toEnrichedDatum V P)).instMon
    (ForgetEnrichment V (QuotCat P.adj)) _ _
    P.T P.instCat P.instMon
    (toPairDatum V (toEnrichedDatum V P)).FZ
    (toPairDatum V (toEnrichedDatum V P)).instOplax
    (toPairDatum V (toEnrichedDatum V P)).instOplaxBraided
    (oplaxCenterLift (quotTraceAdjunction P.adj))
    (@instOplaxMonoidalOplaxCenterLift V _ _ _ (QuotCat P.adj)
      (instVMonoidalCategoryQuotCat P.adj) (instRigidVMonoidalQuotCat P.adj)
      (quotLeftAdjoint P.adj) (quotTraceAdjunction P.adj)
      (instOplaxMonoidalQuotLeftAdjoint P.adj)
      (instIsMonoidalQuotTraceAdjunction P.adj))
    (@instOplaxBraidedCenterLift V _ _ _ (QuotCat P.adj)
      (instVMonoidalCategoryQuotCat P.adj) (instRigidVMonoidalQuotCat P.adj)
      (quotLeftAdjoint P.adj) (quotTraceAdjunction P.adj)
      (instOplaxMonoidalQuotLeftAdjoint P.adj)
      (instIsMonoidalQuotTraceAdjunction P.adj))
    P.FZ
    P.instOplax
    P.instOplaxBraided
    h1 (fromFunctorToEnrichedAndBack P.adj)

/-- **Theorem 1.1** (`enriched.tex:116-127`): bijective correspondence between equivalence
classes of rigid $\mathcal{V}$-monoidal categories whose trace admits a left adjoint and
equivalence classes of unital braided oplax monoidal pairs $(\mathcal{T}, \mathcal{F}^Z)$ whose
underlying functor admits a right adjoint. -/
noncomputable def mainBijection :
    Quotient (enrichedDataSetoid.{w, v, u₁} V) ≃ Quotient (pairDataSetoid.{w, v, u₁} V) where
  toFun := Quotient.lift (fun D ↦ Quotient.mk (pairDataSetoid V) (toPairDatum V D))
    fun _ _ ⟨e⟩ ↦ Quotient.sound ⟨toPairDatum_equiv V e⟩
  invFun := Quotient.lift (fun P ↦ Quotient.mk (enrichedDataSetoid V) (toEnrichedDatum V P))
    fun _ _ ⟨pe⟩ ↦ Quotient.sound ⟨toEnrichedDatum_equiv V pe⟩
  left_inv := Quotient.ind fun D ↦ Quotient.sound ⟨roundTrip_enriched V D⟩
  right_inv := Quotient.ind fun P ↦ Quotient.sound ⟨roundTrip_pair V P⟩

end MainTheoremBijection

end Papers.arxiv_1701_00567
