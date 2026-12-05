module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Mikkel Hansen, Kim Guldstrand Larsen, Radu Mardare, and Mathias Ruggaard Pedersen,
"Reasoning About Bounds in Weighted Transition Systems", arXiv:1703.03346 (v2),
https://arxiv.org/abs/1703.03346 (Logical Methods in Computer Science 14(4:19), 2018,
DOI: 10.23638/LMCS-14(4:19)2018). Original paper copyright (c) 2017-2018 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_1703_03346.Logic
public import Mathlib.Order.BooleanAlgebra.Basic

/-!
# Hilbert Axiomatic System, Soundness, and Derived Theorems

This module formalizes Section 4.1 of *Reasoning About Bounds in Weighted Transition Systems*
(Hansen, Larsen, Mardare, and Pedersen, `arXiv:1703.03346v2`). It defines the Hilbert-style
deducibility relation `WeightedModalFormula.Provable` (`⊢ φ`), finite-premise deducibility
`SetProvable` (`Φ ⊢ φ`), consistency (`IsConsistent`, `IsSetConsistent`), proves propositional
tautology completeness for the classical Hilbert basis (so every propositional tautology over
the `neg`/`and` signature is provable), derives all seven schemata `(T1)`, `(T1')`, `(T2)`, `(T2')`,
`(T3)`, `(T4)`, `(T5)` (Lemma 4.1) in full generality along with semantic and
syntactic auxiliary schemata, and proves soundness (`⊢ φ → ⊨ φ`, Theorem 4.2) and
strong soundness (`Φ ⊢ φ → Φ ⊨ φ`).

## Main declarations

- `WeightedModalFormula.Provable`: Hilbert-style theorem provability `⊢ φ` from propositional
  axioms `K`, `S`, contraposition, conjunction axioms, modus ponens, Table 1 axioms `A1`–`A7`,
  `A2'`–`A5'`, and rules `R1`, `R1'`, `R2`.
- `WeightedModalFormula.SetProvable`, `IsConsistent`, `IsSetConsistent`: finite-premise
  deducibility `Φ ⊢ φ` and consistency predicates.
- `WeightedModalFormula.provable_of_propTaut`: syntactic Hilbert completeness for classical
  propositional tautologies over the modal formula syntax.
- `WeightedModalFormula.provable_T1`, `provable_T1'`, `provable_T2`, `provable_T2'`,
  `WeightedModalFormula.provable_T3`, `provable_T4`, `provable_T5`: all seven derived theorems
  (Lemma 4.1).
- `WeightedModalFormula.soundness`: soundness theorem (`⊢ φ → IsValid φ`).
- `WeightedModalFormula.not_valid_L_and_schema`,
  `WeightedModalFormula.not_valid_M_and_schema`: counterexamples showing `L_r φ ∧ L_r ψ →
  L_r (φ ∧ ψ)` and `M_r φ ∧ M_r ψ → M_r (φ ∧ ψ)` are not valid without `L_0 (φ ∧ ψ)`.

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v2`) (Section 4.1):
  - Definition ($\vdash$, Table 1 axioms `A1`, `A2`, `A2'`, `A3`, `A3'`, `A4`, `A5`, `A5'`, `A6`,
    `A7`, rules `R1`, `R1'`, `R2`, consistency): `WeightedModalFormula.Provable`,
    `WeightedModalFormula.SetProvable`, `WeightedModalFormula.IsConsistent`,
    `WeightedModalFormula.IsSetConsistent`.
  - Lemma 4.1 (`T1`, `T1'`, `T2`, `T2'`, `T3`, `T4`, `T5`):
    `WeightedModalFormula.provable_T1`, `WeightedModalFormula.provable_T1'`,
    `WeightedModalFormula.provable_T2`, `WeightedModalFormula.provable_T2'`,
    `WeightedModalFormula.provable_T3`, `WeightedModalFormula.provable_T4`,
    `WeightedModalFormula.provable_T5`.
  - Theorem 4.2: `WeightedModalFormula.soundness`.
- `paper.tex` (`arXiv:1703.03346v2`) (Section 3 remark on invalid conjunction schemas):
  - `WeightedModalFormula.not_valid_L_and_schema`,
    `WeightedModalFormula.not_valid_M_and_schema`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1703_03346

namespace WeightedModalFormula

section AxiomaticSystem

variable {AP : Type*} [Nonempty AP]

/-- Hilbert-style theorem provability `⊢ φ` for the weighted bound modal logic over `AP`.
The propositional base combines Łukasiewicz's `{K, S, Contra}` axiomatization of classical
implication/negation with conjunction elimination/introduction axioms relating primitive `∧` to
derived `imp`, together with modal axioms `A1`–`A7`, `A2'`–`A5'` and rules `R1`, `R1'`, `R2`. -/
inductive Provable : WeightedModalFormula AP → Prop where
  /-- Propositional axiom K: `φ → (ψ → φ)`. -/
  | propK (φ ψ : WeightedModalFormula AP) : Provable (imp φ (imp ψ φ))
  /-- Propositional axiom S: `(φ → (ψ → χ)) → ((φ → ψ) → (φ → χ))`. -/
  | propS (φ ψ χ : WeightedModalFormula AP) :
      Provable (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  /-- Classical contraposition axiom: `(¬φ → ¬ψ) → (ψ → φ)`. -/
  | propContra (φ ψ : WeightedModalFormula AP) :
      Provable (imp (imp (.neg φ) (.neg ψ)) (imp ψ φ))
  /-- Conjunction left projection: `(φ ∧ ψ) → φ`. -/
  | propAndLeft (φ ψ : WeightedModalFormula AP) : Provable (imp (.and φ ψ) φ)
  /-- Conjunction right projection: `(φ ∧ ψ) → ψ`. -/
  | propAndRight (φ ψ : WeightedModalFormula AP) : Provable (imp (.and φ ψ) ψ)
  /-- Conjunction introduction: `φ → (ψ → (φ ∧ ψ))`. -/
  | propAndIntro (φ ψ : WeightedModalFormula AP) : Provable (imp φ (imp ψ (.and φ ψ)))
  /-- Modus ponens: from `⊢ φ → ψ` and `⊢ φ` derive `⊢ ψ`. -/
  | mp {φ ψ : WeightedModalFormula AP} : Provable (imp φ ψ) → Provable φ → Provable ψ
  /-- Axiom (A1): `¬ L_0 ⊥`. -/
  | A1 : Provable (.neg (.L 0 bot))
  /-- Axiom (A2): `L_{r + q} φ → L_r φ` for `q > 0`. -/
  | A2 (r q : NNRat) (hq : 0 < q) (φ : WeightedModalFormula AP) :
      Provable (imp (.L (r + q) φ) (.L r φ))
  /-- Axiom (A2'): `M_r φ → M_{r + q} φ` for `q > 0`. -/
  | A2' (r q : NNRat) (hq : 0 < q) (φ : WeightedModalFormula AP) :
      Provable (imp (.M r φ) (.M (r + q) φ))
  /-- Axiom (A3): `L_r φ ∧ L_q ψ → L_{min r q} (φ ∨ ψ)`. -/
  | A3 (r q : NNRat) (φ ψ : WeightedModalFormula AP) :
      Provable (imp (.and (.L r φ) (.L q ψ)) (.L (min r q) (or φ ψ)))
  /-- Axiom (A3'): `M_r φ ∧ M_q ψ → M_{max r q} (φ ∨ ψ)`. -/
  | A3' (r q : NNRat) (φ ψ : WeightedModalFormula AP) :
      Provable (imp (.and (.M r φ) (.M q ψ)) (.M (max r q) (or φ ψ)))
  /-- Axiom (A4): `L_r (φ ∨ ψ) → L_r φ ∨ L_r ψ`. -/
  | A4 (r : NNRat) (φ ψ : WeightedModalFormula AP) :
      Provable (imp (.L r (or φ ψ)) (or (.L r φ) (.L r ψ)))
  /-- Axiom (A5): `¬ L_0 ψ → (L_r φ → L_r (φ ∨ ψ))`. -/
  | A5 (r : NNRat) (φ ψ : WeightedModalFormula AP) :
      Provable (imp (.neg (.L 0 ψ)) (imp (.L r φ) (.L r (or φ ψ))))
  /-- Axiom (A5'): `¬ L_0 ψ → (M_r φ → M_r (φ ∨ ψ))`. -/
  | A5' (r : NNRat) (φ ψ : WeightedModalFormula AP) :
      Provable (imp (.neg (.L 0 ψ)) (imp (.M r φ) (.M r (or φ ψ))))
  /-- Axiom (A6): `L_{r + q} φ → ¬ M_r φ` for `q > 0`. -/
  | A6 (r q : NNRat) (hq : 0 < q) (φ : WeightedModalFormula AP) :
      Provable (imp (.L (r + q) φ) (.neg (.M r φ)))
  /-- Axiom (A7): `M_r φ → L_0 φ`. -/
  | A7 (r : NNRat) (φ : WeightedModalFormula AP) :
      Provable (imp (.M r φ) (.L 0 φ))
  /-- Rule (R1): from `⊢ φ → ψ` derive `⊢ (L_r ψ ∧ L_0 φ) → L_r φ`. -/
  | R1 (r : NNRat) {φ ψ : WeightedModalFormula AP} :
      Provable (imp φ ψ) → Provable (imp (.and (.L r ψ) (.L 0 φ)) (.L r φ))
  /-- Rule (R1'): from `⊢ φ → ψ` derive `⊢ (M_r ψ ∧ L_0 φ) → M_r φ`. -/
  | R1' (r : NNRat) {φ ψ : WeightedModalFormula AP} :
      Provable (imp φ ψ) → Provable (imp (.and (.M r ψ) (.L 0 φ)) (.M r φ))
  /-- Rule (R2): from `⊢ φ → ψ` derive `⊢ L_0 φ → L_0 ψ`. -/
  | R2 {φ ψ : WeightedModalFormula AP} :
      Provable (imp φ ψ) → Provable (imp (.L 0 φ) (.L 0 ψ))

/-- Conjunctive deducibility from a set of premises `Φ ⊢ φ`: there exists a finite list `Γ ⊆ Φ`
such that `⊢ (⋀ Γ) → φ`. -/
@[expose] def SetProvable (Φ : Set (WeightedModalFormula AP))
    (φ : WeightedModalFormula AP) : Prop :=
  ∃ Γ : List (WeightedModalFormula AP), (∀ ψ ∈ Γ, ψ ∈ Φ) ∧ Provable (imp (conjList Γ) φ)

lemma setProvable_def (Φ : Set (WeightedModalFormula AP)) (φ : WeightedModalFormula AP) :
    SetProvable Φ φ ↔
      ∃ Γ : List (WeightedModalFormula AP), (∀ ψ ∈ Γ, ψ ∈ Φ) ∧ Provable (imp (conjList Γ) φ) :=
  Iff.rfl

/-- A formula `φ` is consistent if `¬ (⊢ ¬ φ)` (equivalently `φ ⊬ ⊥`). -/
@[expose] def IsConsistent (φ : WeightedModalFormula AP) : Prop :=
  ¬ Provable (.neg φ)

lemma isConsistent_def (φ : WeightedModalFormula AP) :
    IsConsistent φ ↔ ¬ Provable (.neg φ) := Iff.rfl

/-- A set of formulae `Φ` is consistent if `¬ (Φ ⊢ ⊥)`. -/
@[expose] def IsSetConsistent (Φ : Set (WeightedModalFormula AP)) : Prop :=
  ¬ SetProvable Φ bot

lemma isSetConsistent_def (Φ : Set (WeightedModalFormula AP)) :
    IsSetConsistent Φ ↔ ¬ SetProvable Φ bot := Iff.rfl

end AxiomaticSystem

/-! ### Propositional Hilbert Calculus and Tautology Completeness -/

section PropEval

variable {AP : Type*}

/-- Boolean propositional evaluation treating atoms, `L_r ψ`, and `M_r ψ` as propositional
variables. -/
@[expose] def propEval (val : WeightedModalFormula AP → Bool) : WeightedModalFormula AP → Bool
  | .atom p => val (.atom p)
  | .neg φ => !(propEval val φ)
  | .and φ ψ => propEval val φ && propEval val ψ
  | .L r φ => val (.L r φ)
  | .M r φ => val (.M r φ)

@[simp, grind =] lemma propEval_atom (val : WeightedModalFormula AP → Bool) (p : AP) :
    propEval val (.atom p) = val (.atom p) := rfl
@[simp, grind =] lemma propEval_neg (val : WeightedModalFormula AP → Bool)
    (φ : WeightedModalFormula AP) : propEval val (.neg φ) = !(propEval val φ) := rfl
@[simp, grind =] lemma propEval_and (val : WeightedModalFormula AP → Bool)
    (φ ψ : WeightedModalFormula AP) :
    propEval val (.and φ ψ) = (propEval val φ && propEval val ψ) := rfl
@[simp, grind =] lemma propEval_L (val : WeightedModalFormula AP → Bool) (r : NNRat)
    (φ : WeightedModalFormula AP) : propEval val (.L r φ) = val (.L r φ) := rfl
@[simp, grind =] lemma propEval_M (val : WeightedModalFormula AP → Bool) (r : NNRat)
    (φ : WeightedModalFormula AP) : propEval val (.M r φ) = val (.M r φ) := rfl
@[simp, grind =] lemma propEval_or (val : WeightedModalFormula AP → Bool)
    (φ ψ : WeightedModalFormula AP) :
    propEval val (or φ ψ) = (propEval val φ || propEval val ψ) := by
  rw [or_def]
  simp
@[simp, grind =] lemma propEval_imp (val : WeightedModalFormula AP → Bool)
    (φ ψ : WeightedModalFormula AP) :
    propEval val (imp φ ψ) = (!(propEval val φ) || propEval val ψ) := by
  rw [imp_def]
  simp
@[simp, grind =] lemma propEval_iff (val : WeightedModalFormula AP → Bool)
    (φ ψ : WeightedModalFormula AP) :
    propEval val (iff φ ψ) = (propEval val φ == propEval val ψ) := by
  rw [iff_def]
  simp only [propEval_and, propEval_imp]
  cases propEval val φ <;> cases propEval val ψ <;> rfl
@[simp, grind =] lemma propEval_botOf (val : WeightedModalFormula AP → Bool) (p₀ : AP) :
    propEval val (botOf p₀) = false := by
  rw [botOf_def]
  simp
@[simp, grind =] lemma propEval_bot [Nonempty AP] (val : WeightedModalFormula AP → Bool) :
    propEval val (bot : WeightedModalFormula AP) = false :=
  propEval_botOf val _
@[simp, grind =] lemma propEval_top [Nonempty AP] (val : WeightedModalFormula AP → Bool) :
    propEval val (top : WeightedModalFormula AP) = true := by
  rw [top_def]
  simp

lemma propEval_conjList [Nonempty AP] (val : WeightedModalFormula AP → Bool)
    (L : List (WeightedModalFormula AP)) :
    propEval val (conjList L) = L.all (fun φ ↦ propEval val φ) := by
  induction L with
  | nil => simp
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ rest' =>
      simp only [conjList_cons_cons, propEval_and, ih, List.all_cons]

lemma propEval_disjList [Nonempty AP] (val : WeightedModalFormula AP → Bool)
    (L : List (WeightedModalFormula AP)) :
    propEval val (disjList L) = L.any (fun φ ↦ propEval val φ) := by
  induction L with
  | nil => simp
  | cons φ rest ih =>
    cases rest with
    | nil => simp
    | cons ψ rest' =>
      simp only [disjList_cons_cons, propEval_or, ih, List.any_cons]

/-- Propositional atoms/modal leaves appearing in a formula `φ`. -/
private def modalAtoms : WeightedModalFormula AP → List (WeightedModalFormula AP)
  | .atom p => [.atom p]
  | .neg φ => modalAtoms φ
  | .and φ ψ => modalAtoms φ ++ modalAtoms ψ
  | .L r φ => [.L r φ]
  | .M r φ => [.M r φ]

end PropEval

section PropHilbert

variable {AP : Type*} [Nonempty AP]

/-- Syntactic propositional provability from a list of assumptions `Γ` (built from the
Hilbert propositional axioms `{K, S, Contra, AndLeft, AndRight, AndIntro}` and modus ponens). -/
private inductive PropDeduc : List (WeightedModalFormula AP) → WeightedModalFormula AP → Prop where
  | hyp {Γ : List (WeightedModalFormula AP)} {φ : WeightedModalFormula AP} :
      φ ∈ Γ → PropDeduc Γ φ
  | lift {Γ : List (WeightedModalFormula AP)} {φ : WeightedModalFormula AP} :
      Provable φ → PropDeduc Γ φ
  | mp {Γ : List (WeightedModalFormula AP)} {φ ψ : WeightedModalFormula AP} :
      PropDeduc Γ (imp φ ψ) → PropDeduc Γ φ → PropDeduc Γ ψ

private lemma propDeduc_weak {Γ Δ : List (WeightedModalFormula AP)}
    (hsub : ∀ x ∈ Γ, x ∈ Δ) {φ : WeightedModalFormula AP} (h : PropDeduc Γ φ) :
    PropDeduc Δ φ := by
  induction h with
  | hyp hx => exact PropDeduc.hyp (hsub _ hx)
  | lift hp => exact PropDeduc.lift hp
  | mp _ _ ih₁ ih₂ => exact PropDeduc.mp ih₁ ih₂

private theorem provable_imp_refl (φ : WeightedModalFormula AP) : Provable (imp φ φ) :=
  Provable.mp (Provable.mp (Provable.propS φ (imp φ φ) φ) (Provable.propK φ (imp φ φ)))
    (Provable.propK φ φ)

private theorem propDeduc_deduction {Γ : List (WeightedModalFormula AP)}
    {α φ : WeightedModalFormula AP} (h : PropDeduc (α :: Γ) φ) :
    PropDeduc Γ (imp α φ) := by
  induction h with
  | hyp hmem =>
    rcases List.mem_cons.mp hmem with rfl | hΓ
    · exact PropDeduc.lift (provable_imp_refl _)
    · exact PropDeduc.mp (PropDeduc.lift (Provable.propK _ α)) (PropDeduc.hyp hΓ)
  | lift hp =>
    exact PropDeduc.mp (PropDeduc.lift (Provable.propK _ α)) (PropDeduc.lift hp)
  | mp _ _ ih₁ ih₂ =>
    exact PropDeduc.mp (PropDeduc.mp (PropDeduc.lift (Provable.propS α _ _)) ih₁) ih₂

private theorem propDeduc_nil_iff {φ : WeightedModalFormula AP} :
    PropDeduc ([] : List (WeightedModalFormula AP)) φ ↔ Provable φ := by
  constructor
  · intro h
    suffices ∀ Γ ψ, PropDeduc Γ ψ → Γ = [] → Provable ψ from this [] φ h rfl
    intro Γ ψ hded hΓ
    induction hded with
    | hyp hm => subst hΓ; cases hm
    | lift hp => exact hp
    | mp _ _ ih₁ ih₂ => exact Provable.mp ih₁ ih₂
  · exact PropDeduc.lift

private lemma propDeduc_contra {Γ : List (WeightedModalFormula AP)}
    {φ ψ : WeightedModalFormula AP} (h : PropDeduc Γ (imp (.neg φ) (.neg ψ))) :
    PropDeduc Γ (imp ψ φ) :=
  PropDeduc.mp (PropDeduc.lift (Provable.propContra φ ψ)) h

private lemma propDeduc_ex_falso {Γ : List (WeightedModalFormula AP)}
    {φ ψ : WeightedModalFormula AP} (h1 : PropDeduc Γ φ) (h2 : PropDeduc Γ (.neg φ)) :
    PropDeduc Γ ψ :=
  PropDeduc.mp
    (propDeduc_contra (PropDeduc.mp (PropDeduc.lift (Provable.propK (.neg φ) (.neg ψ))) h2)) h1

private lemma propDeduc_dne {Γ : List (WeightedModalFormula AP)}
    {φ : WeightedModalFormula AP} (h : PropDeduc Γ (.neg (.neg φ))) :
    PropDeduc Γ φ := by
  have h1 : PropDeduc (WeightedModalFormula.neg φ :: Γ) (.neg (.neg φ)) :=
    propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) h
  have h2 : PropDeduc (WeightedModalFormula.neg φ :: Γ) (.neg φ) :=
    PropDeduc.hyp List.mem_cons_self
  have h3 : PropDeduc (WeightedModalFormula.neg φ :: Γ) (.neg (.neg (.neg φ))) :=
    propDeduc_ex_falso h2 h1
  exact PropDeduc.mp (propDeduc_contra (propDeduc_deduction h3)) h

private lemma propDeduc_dni {Γ : List (WeightedModalFormula AP)}
    {φ : WeightedModalFormula AP} (h : PropDeduc Γ φ) :
    PropDeduc Γ (.neg (.neg φ)) := by
  have h_imp : PropDeduc Γ (imp (.neg (.neg (.neg φ))) (.neg φ)) :=
    propDeduc_deduction (propDeduc_dne (PropDeduc.hyp List.mem_cons_self))
  exact PropDeduc.mp (propDeduc_contra h_imp) h

private lemma propDeduc_reductio {Γ : List (WeightedModalFormula AP)}
    {φ ψ : WeightedModalFormula AP}
    (h1 : PropDeduc (.neg φ :: Γ) ψ) (h2 : PropDeduc (.neg φ :: Γ) (.neg ψ)) :
    PropDeduc Γ φ := by
  have htop : PropDeduc Γ (imp φ φ) := PropDeduc.lift (provable_imp_refl φ)
  have hntop : PropDeduc (.neg φ :: Γ) (.neg (imp φ φ)) := propDeduc_ex_falso h1 h2
  exact PropDeduc.mp (propDeduc_contra (propDeduc_deduction hntop)) htop

private lemma propDeduc_em {Γ : List (WeightedModalFormula AP)}
    (φ ψ : WeightedModalFormula AP)
    (h1 : PropDeduc (φ :: Γ) ψ) (h2 : PropDeduc (.neg φ :: Γ) ψ) :
    PropDeduc Γ ψ := by
  refine propDeduc_reductio (ψ := ψ) ?_ (PropDeduc.hyp List.mem_cons_self)
  have h1' : PropDeduc (.neg ψ :: Γ) (imp φ ψ) :=
    propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) (propDeduc_deduction h1)
  have h2' : PropDeduc (.neg ψ :: Γ) (imp (.neg φ) ψ) :=
    propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) (propDeduc_deduction h2)
  have h_nφ : PropDeduc (.neg ψ :: Γ) (.neg φ) := by
    refine propDeduc_reductio (ψ := ψ) ?_
      (PropDeduc.hyp (List.mem_cons_of_mem _ List.mem_cons_self))
    exact PropDeduc.mp (propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) h1')
      (propDeduc_dne (PropDeduc.hyp List.mem_cons_self))
  exact PropDeduc.mp h2' h_nφ

private lemma propDeduc_reductio_neg {Γ : List (WeightedModalFormula AP)}
    {φ ψ : WeightedModalFormula AP}
    (h1 : PropDeduc (φ :: Γ) ψ) (h2 : PropDeduc (φ :: Γ) (.neg ψ)) :
    PropDeduc Γ (.neg φ) :=
  propDeduc_em φ (.neg φ) (propDeduc_ex_falso h1 h2) (PropDeduc.hyp List.mem_cons_self)

private lemma propDeduc_eval_branch (val : WeightedModalFormula AP → Bool)
    (Γ : List (WeightedModalFormula AP)) (φ : WeightedModalFormula AP)
    (hΓ : ∀ a ∈ modalAtoms φ, (if val a then a else .neg a) ∈ Γ) :
    (propEval val φ = true → PropDeduc Γ φ) ∧
      (propEval val φ = false → PropDeduc Γ (.neg φ)) := by
  induction φ with
  | atom p =>
    have hmem := hΓ (.atom p) (by simp [modalAtoms])
    simp only [propEval_atom]
    cases hval : val (.atom p)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hmem
      exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ PropDeduc.hyp hmem⟩
    · simp only [hval, ↓reduceIte] at hmem
      exact ⟨fun _ ↦ PropDeduc.hyp hmem, fun h ↦ Bool.noConfusion h⟩
  | L r ψ =>
    have hmem := hΓ (.L r ψ) (by simp [modalAtoms])
    simp only [propEval_L]
    cases hval : val (.L r ψ)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hmem
      exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ PropDeduc.hyp hmem⟩
    · simp only [hval, ↓reduceIte] at hmem
      exact ⟨fun _ ↦ PropDeduc.hyp hmem, fun h ↦ Bool.noConfusion h⟩
  | M r ψ =>
    have hmem := hΓ (.M r ψ) (by simp [modalAtoms])
    simp only [propEval_M]
    cases hval : val (.M r ψ)
    · simp only [hval, Bool.false_eq_true, ↓reduceIte] at hmem
      exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ PropDeduc.hyp hmem⟩
    · simp only [hval, ↓reduceIte] at hmem
      exact ⟨fun _ ↦ PropDeduc.hyp hmem, fun h ↦ Bool.noConfusion h⟩
  | neg ψ ih =>
    obtain ⟨ihT, ihF⟩ := ih hΓ
    simp only [propEval_neg]
    cases hev : propEval val ψ
    · exact ⟨fun _ ↦ ihF hev, fun h ↦ Bool.noConfusion h⟩
    · exact ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ propDeduc_dni (ihT hev)⟩
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [modalAtoms, List.mem_append] at hΓ
    obtain ⟨i1T, i1F⟩ := ih₁ fun a ha ↦ hΓ a (Or.inl ha)
    obtain ⟨i2T, i2F⟩ := ih₂ fun a ha ↦ hΓ a (Or.inr ha)
    simp only [propEval_and]
    cases h1 : propEval val ψ₁ <;> cases h2 : propEval val ψ₂
    · refine ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ?_⟩
      refine propDeduc_reductio_neg ?_
        (propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) (i1F h1))
      exact PropDeduc.mp (PropDeduc.lift (Provable.propAndLeft ψ₁ ψ₂))
        (PropDeduc.hyp List.mem_cons_self)
    · refine ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ?_⟩
      refine propDeduc_reductio_neg ?_
        (propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) (i1F h1))
      exact PropDeduc.mp (PropDeduc.lift (Provable.propAndLeft ψ₁ ψ₂))
        (PropDeduc.hyp List.mem_cons_self)
    · refine ⟨fun h ↦ Bool.noConfusion h, fun _ ↦ ?_⟩
      refine propDeduc_reductio_neg ?_
        (propDeduc_weak (fun _ hx ↦ List.mem_cons_of_mem _ hx) (i2F h2))
      exact PropDeduc.mp (PropDeduc.lift (Provable.propAndRight ψ₁ ψ₂))
        (PropDeduc.hyp List.mem_cons_self)
    · refine ⟨fun _ ↦ ?_, fun h ↦ Bool.noConfusion h⟩
      exact PropDeduc.mp (PropDeduc.mp (PropDeduc.lift (Provable.propAndIntro ψ₁ ψ₂))
        (i1T h1)) (i2T h2)

private lemma propDeduc_of_list_taut (L : List (WeightedModalFormula AP))
    (φ : WeightedModalFormula AP)
    (Γ : List (WeightedModalFormula AP)) (val : WeightedModalFormula AP → Bool)
    (hΓ : ∀ a ∈ modalAtoms φ, a ∉ L → (if val a then a else .neg a) ∈ Γ)
    (htaut : ∀ v : WeightedModalFormula AP → Bool, propEval v φ = true) :
    PropDeduc Γ φ := by
  induction L generalizing Γ val with
  | nil =>
    have hmem : ∀ a ∈ modalAtoms φ, (if val a then a else .neg a) ∈ Γ :=
      fun a ha ↦ hΓ a ha (by simp)
    exact (propDeduc_eval_branch val Γ φ hmem).1 (htaut val)
  | cons a rest ih =>
    classical
    let valT : WeightedModalFormula AP → Bool := fun x ↦ if x = a then true else val x
    let valF : WeightedModalFormula AP → Bool := fun x ↦ if x = a then false else val x
    have hT : PropDeduc (a :: Γ) φ := by
      refine ih (a :: Γ) valT (fun b hb hrest ↦ ?_)
      by_cases hba : b = a
      · subst hba; simp [valT]
      · have hvf : (if b = a then true else val b) = val b := by
          simp [hba]
        simp only [valT, hvf]
        exact List.mem_cons_of_mem _ (hΓ b hb (by simp [hrest, hba]))
    have hF : PropDeduc (.neg a :: Γ) φ := by
      refine ih (.neg a :: Γ) valF (fun b hb hrest ↦ ?_)
      by_cases hba : b = a
      · subst hba; simp [valF]
      · have hvf : (if b = a then false else val b) = val b := by
          simp [hba]
        simp only [valF, hvf]
        exact List.mem_cons_of_mem _ (hΓ b hb (by simp [hrest, hba]))
    exact propDeduc_em a φ hT hF

/-- Every classical propositional tautology over the modal formula syntax is provable (`⊢ φ`). -/
theorem provable_of_propTaut (φ : WeightedModalFormula AP)
    (htaut : ∀ val : WeightedModalFormula AP → Bool, propEval val φ = true) :
    Provable φ := by
  rw [← propDeduc_nil_iff]
  exact propDeduc_of_list_taut (modalAtoms φ) φ [] (fun _ ↦ false)
    (fun _ ha hnot ↦ (hnot ha).elim) htaut

/-- Syntactic propositional modus-ponens closure: if `⊢ φ`, and every valuation satisfying `φ`
satisfies `ψ`, then `⊢ ψ`. -/
theorem provable_of_propImp (φ ψ : WeightedModalFormula AP)
    (hp : Provable φ)
    (himpl : ∀ val : WeightedModalFormula AP → Bool,
      propEval val φ = true → propEval val ψ = true) :
    Provable ψ := by
  refine Provable.mp (provable_of_propTaut (imp φ ψ) fun val ↦ ?_) hp
  simp only [propEval_imp, Bool.or_eq_true, Bool.not_eq_true']
  by_cases h : propEval val φ = true
  · exact Or.inr (himpl val h)
  · exact Or.inl (Bool.eq_false_iff.mpr h)

/-- Syntactic propositional closure from two provable premises. -/
theorem provable_of_propImp2 (φ₁ φ₂ ψ : WeightedModalFormula AP)
    (hp₁ : Provable φ₁) (hp₂ : Provable φ₂)
    (himpl : ∀ val : WeightedModalFormula AP → Bool,
      propEval val φ₁ = true → propEval val φ₂ = true → propEval val ψ = true) :
    Provable ψ :=
  provable_of_propImp (.and φ₁ φ₂) ψ
    (Provable.mp (Provable.mp (Provable.propAndIntro φ₁ φ₂) hp₁) hp₂)
    fun val h ↦ by
      simp only [propEval_and, Bool.and_eq_true] at h
      exact himpl val h.1 h.2

/-- Consistency of a single formula `φ` (`¬ ⊢ ¬ φ`) is equivalent to set-consistency of `{φ}`
(`{φ} ⊬ ⊥`, i.e., `⊥` cannot be derived from `φ`). -/
theorem isConsistent_iff_isSetConsistent_singleton (φ : WeightedModalFormula AP) :
    IsConsistent φ ↔ IsSetConsistent {φ} := by
  rw [isConsistent_def, isSetConsistent_def, setProvable_def]
  constructor
  · rintro hnc ⟨Γ, hΓ, hp⟩
    apply hnc
    refine provable_of_propImp _ _ hp fun val hv ↦ ?_
    simp only [propEval_imp, propEval_conjList, propEval_bot, Bool.or_false,
      Bool.not_eq_true', propEval_neg] at hv ⊢
    by_cases hφ : propEval val φ = true
    · have hall : (Γ.all fun ψ ↦ propEval val ψ) = true := by
        rw [List.all_eq_true]
        intro ψ hψ
        rcases Set.mem_singleton_iff.mp (hΓ ψ hψ) with rfl
        exact hφ
      rw [hall] at hv
      cases hv
    · exact Bool.eq_false_iff.mpr hφ
  · intro hsc hneg
    refine hsc ⟨[φ], fun ψ hψ ↦ Set.mem_singleton_iff.mpr (by simpa using hψ), ?_⟩
    refine provable_of_propImp _ _ hneg fun val hv ↦ ?_
    simp only [propEval_neg, Bool.not_eq_true'] at hv
    simp [hv]

end PropHilbert

/-! ### Derived Theorems and Auxiliary Provability Facts -/

section DerivedTheorems

variable {AP : Type*} [Nonempty AP]

/-- Derived conjunction lower-bound law:
`⊢ (L_r φ ∧ L_q ψ ∧ L_0 (φ ∧ ψ)) → L_{max r q} (φ ∧ ψ)`. -/
theorem provable_T1 (r q : NNRat) (φ ψ : WeightedModalFormula AP) :
    Provable (imp (.and (.L r φ) (.and (.L q ψ) (.L 0 (.and φ ψ))))
      (.L (max r q) (.and φ ψ))) := by
  have h1 : Provable (imp (.and (.L r φ) (.L 0 (.and φ ψ))) (.L r (.and φ ψ))) :=
    Provable.R1 r (Provable.propAndLeft φ ψ)
  have h2 : Provable (imp (.and (.L q ψ) (.L 0 (.and φ ψ))) (.L q (.and φ ψ))) :=
    Provable.R1 q (Provable.propAndRight φ ψ)
  refine provable_of_propImp2 _ _ _ h1 h2 fun val ha hb ↦ ?_
  simp only [propEval_imp, propEval_and, propEval_L, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
  rcases le_total r q with hrq | hqr
  · rw [max_eq_right hrq]
    by_cases hL : val (.L r φ) = true
    · by_cases hQ : val (.L q ψ) = true
      · by_cases h0 : val (.L 0 (.and φ ψ)) = true
        · have hb' : (val (.L q ψ) && val (.L 0 (.and φ ψ))) = true := by simp [hQ, h0]
          exact Or.inr (hb.resolve_left (by simp [hb']))
        · exact Or.inl (by simp [h0])
      · exact Or.inl (by simp [hQ])
    · exact Or.inl (by simp [hL])
  · rw [max_eq_left hqr]
    by_cases hL : val (.L r φ) = true
    · by_cases hQ : val (.L q ψ) = true
      · by_cases h0 : val (.L 0 (.and φ ψ)) = true
        · have ha' : (val (.L r φ) && val (.L 0 (.and φ ψ))) = true := by simp [hL, h0]
          exact Or.inr (ha.resolve_left (by simp [ha']))
        · exact Or.inl (by simp [h0])
      · exact Or.inl (by simp [hQ])
    · exact Or.inl (by simp [hL])

/-- Derived conjunction upper-bound law:
`⊢ (M_r φ ∧ M_q ψ ∧ L_0 (φ ∧ ψ)) → M_{min r q} (φ ∧ ψ)`. -/
theorem provable_T1' (r q : NNRat) (φ ψ : WeightedModalFormula AP) :
    Provable (imp (.and (.M r φ) (.and (.M q ψ) (.L 0 (.and φ ψ))))
      (.M (min r q) (.and φ ψ))) := by
  have h1 : Provable (imp (.and (.M r φ) (.L 0 (.and φ ψ))) (.M r (.and φ ψ))) :=
    Provable.R1' r (Provable.propAndLeft φ ψ)
  have h2 : Provable (imp (.and (.M q ψ) (.L 0 (.and φ ψ))) (.M q (.and φ ψ))) :=
    Provable.R1' q (Provable.propAndRight φ ψ)
  refine provable_of_propImp2 _ _ _ h1 h2 fun val ha hb ↦ ?_
  simp only [propEval_imp, propEval_and, propEval_M, propEval_L,
    Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
  rcases le_total r q with hrq | hqr
  · rw [min_eq_left hrq]
    by_cases hM : val (.M r φ) = true
    · by_cases hQ : val (.M q ψ) = true
      · by_cases h0 : val (.L 0 (.and φ ψ)) = true
        · have ha' : (val (.M r φ) && val (.L 0 (.and φ ψ))) = true := by simp [hM, h0]
          exact Or.inr (ha.resolve_left (by simp [ha']))
        · exact Or.inl (by simp [h0])
      · exact Or.inl (by simp [hQ])
    · exact Or.inl (by simp [hM])
  · rw [min_eq_right hqr]
    by_cases hM : val (.M r φ) = true
    · by_cases hQ : val (.M q ψ) = true
      · by_cases h0 : val (.L 0 (.and φ ψ)) = true
        · have hb' : (val (.M q ψ) && val (.L 0 (.and φ ψ))) = true := by simp [hQ, h0]
          exact Or.inr (hb.resolve_left (by simp [hb']))
        · exact Or.inl (by simp [h0])
      · exact Or.inl (by simp [hQ])
    · exact Or.inl (by simp [hM])

/-- Monotonicity of `L_r` to `L_0`: `⊢ L_r φ → L_0 φ` for all `r`. -/
theorem provable_L_imp_L0 (r : NNRat) (φ : WeightedModalFormula AP) :
    Provable (imp (.L r φ) (.L 0 φ)) := by
  by_cases hr : r = 0
  · subst hr
    exact provable_imp_refl (.L 0 φ)
  · have hpos : 0 < r := pos_iff_ne_zero.mpr hr
    simpa only [zero_add] using Provable.A2 0 r hpos φ

/-- Monotonicity of `L`: if `r' ≤ r`, then `⊢ L_r φ → L_{r'} φ`. -/
theorem provable_L_mono {r' r : NNRat} (hle : r' ≤ r) (φ : WeightedModalFormula AP) :
    Provable (imp (.L r φ) (.L r' φ)) := by
  by_cases heq : r' = r
  · subst heq
    exact provable_imp_refl (.L r' φ)
  · have hlt : r' < r := lt_of_le_of_ne hle heq
    have hq : 0 < r - r' := tsub_pos_of_lt hlt
    have hsum : r' + (r - r') = r := add_tsub_cancel_of_le hle
    simpa only [hsum] using Provable.A2 r' (r - r') hq φ

/-- Monotonicity of `M`: if `r ≤ r'`, then `⊢ M_r φ → M_{r'} φ`. -/
theorem provable_M_mono {r r' : NNRat} (hle : r ≤ r') (φ : WeightedModalFormula AP) :
    Provable (imp (.M r φ) (.M r' φ)) := by
  by_cases heq : r = r'
  · subst heq
    exact provable_imp_refl (.M r φ)
  · have hlt : r < r' := lt_of_le_of_ne hle heq
    have hq : 0 < r' - r := tsub_pos_of_lt hlt
    have hsum : r + (r' - r) = r' := add_tsub_cancel_of_le hle
    simpa only [hsum] using Provable.A2' r (r' - r) hq φ

/-- Helper: `⊢ φ ↔ ψ` implies `⊢ L_r φ → L_r ψ`. -/
theorem provable_L_imp_of_iff (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (iff φ ψ)) : Provable (imp (.L r φ) (.L r ψ)) := by
  have h1 : Provable (imp φ ψ) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv
      simp [hv]
  have h2 : Provable (imp ψ φ) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv
      simp [hv]
  have ha := provable_L_imp_L0 r φ
  have hb := Provable.R2 h1
  have hc := Provable.R1 r h2
  refine provable_of_propImp (.and (imp (.L r φ) (.L 0 φ))
      (.and (imp (.L 0 φ) (.L 0 ψ)) (imp (.and (.L r φ) (.L 0 ψ)) (.L r ψ))))
    (imp (.L r φ) (.L r ψ))
    (Provable.mp (Provable.mp (Provable.propAndIntro _ _) ha)
      (Provable.mp (Provable.mp (Provable.propAndIntro _ _) hb) hc))
    fun val hv ↦ ?_
  simp only [propEval_and, propEval_imp, propEval_L, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hv ⊢
  rcases hv with ⟨h_a, h_b, h_c⟩
  by_cases hL : val (.L r φ) = true
  · have h0φ : val (.L 0 φ) = true := h_a.resolve_left (by simp [hL])
    have h0ψ : val (.L 0 ψ) = true := h_b.resolve_left (by simp [h0φ])
    exact Or.inr (h_c.resolve_left (by simp [hL, h0ψ]))
  · exact Or.inl (Bool.eq_false_iff.mpr hL)

/-- Helper: `⊢ φ ↔ ψ` implies `⊢ M_r φ → M_r ψ`. -/
theorem provable_M_imp_of_iff (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (iff φ ψ)) : Provable (imp (.M r φ) (.M r ψ)) := by
  have h1 : Provable (imp φ ψ) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv
      simp [hv]
  have h2 : Provable (imp ψ φ) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv
      simp [hv]
  have ha := Provable.A7 r φ
  have hb := Provable.R2 h1
  have hc := Provable.R1' r h2
  refine provable_of_propImp (.and (imp (.M r φ) (.L 0 φ))
      (.and (imp (.L 0 φ) (.L 0 ψ)) (imp (.and (.M r φ) (.L 0 ψ)) (.M r ψ))))
    (imp (.M r φ) (.M r ψ))
    (Provable.mp (Provable.mp (Provable.propAndIntro _ _) ha)
      (Provable.mp (Provable.mp (Provable.propAndIntro _ _) hb) hc))
    fun val hv ↦ ?_
  simp only [propEval_and, propEval_imp, propEval_M, propEval_L, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hv ⊢
  rcases hv with ⟨h_a, h_b, h_c⟩
  by_cases hM : val (.M r φ) = true
  · have h0φ : val (.L 0 φ) = true := h_a.resolve_left (by simp [hM])
    have h0ψ : val (.L 0 ψ) = true := h_b.resolve_left (by simp [h0φ])
    exact Or.inr (h_c.resolve_left (by simp [hM, h0ψ]))
  · exact Or.inl (Bool.eq_false_iff.mpr hM)

/-- Congruence of `L_r` under provable equivalence: `⊢ φ ↔ ψ` implies `⊢ L_r φ ↔ L_r ψ`. -/
theorem provable_T2 (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (iff φ ψ)) : Provable (iff (.L r φ) (.L r ψ)) := by
  have hsym : Provable (iff ψ φ) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv ⊢
      exact hv.symm
  exact Provable.mp (Provable.mp (Provable.propAndIntro _ _)
    (provable_L_imp_of_iff r h)) (provable_L_imp_of_iff r hsym)

/-- Congruence of `M_r` under provable equivalence: `⊢ φ ↔ ψ` implies `⊢ M_r φ ↔ M_r ψ`. -/
theorem provable_T2' (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (iff φ ψ)) : Provable (iff (.M r φ) (.M r ψ)) := by
  have hsym : Provable (iff ψ φ) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_iff, beq_iff_eq] at hv ⊢
      exact hv.symm
  exact Provable.mp (Provable.mp (Provable.propAndIntro _ _)
    (provable_M_imp_of_iff r h)) (provable_M_imp_of_iff r hsym)

/-- Refutability of `L_r ⊥`: `⊢ ¬ L_r ⊥` for all `r : NNRat`. -/
theorem provable_T3 (r : NNRat) : Provable (.neg (.L r (bot : WeightedModalFormula AP))) :=
  provable_of_propImp2 _ _ _ (Provable.A1 (AP := AP))
    (provable_L_imp_L0 r (bot : WeightedModalFormula AP))
    fun val ha hb ↦ by
      simp only [propEval_neg, propEval_L, propEval_imp, Bool.not_eq_true',
        Bool.or_eq_true] at ha hb ⊢
      rcases hb with h_f | h0
      · exact h_f
      · simp [ha] at h0

/-- Refutability of `L_r φ` for refutable `φ`: `⊢ φ → ⊥` implies `⊢ ¬ L_r φ` for all `r : NNRat`. -/
theorem provable_T4 (r : NNRat) {φ : WeightedModalFormula AP}
    (h : Provable (imp φ bot)) : Provable (.neg (.L r φ)) := by
  have hiff : Provable (iff φ bot) :=
    provable_of_propImp _ _ h fun val hv ↦ by
      simp only [propEval_imp, propEval_bot, Bool.or_false, propEval_iff,
        beq_false, Bool.not_eq_true'] at hv ⊢
      exact hv
  exact provable_of_propImp2 _ _ _ (provable_T3 (AP := AP) r) (provable_T2 r hiff)
    fun val ha hb ↦ by
      simp only [propEval_neg, propEval_L, propEval_iff, beq_iff_eq, Bool.not_eq_true'] at ha hb ⊢
      rw [hb]
      exact ha

/-- Distribution of `M_r` over disjunction: `⊢ M_r (φ ∨ ψ) → M_r φ ∨ M_r ψ`. -/
theorem provable_T5 (r : NNRat) (φ ψ : WeightedModalFormula AP) :
    Provable (imp (.M r (or φ ψ)) (or (.M r φ) (.M r ψ))) := by
  have ha : Provable (imp (.M r (or φ ψ)) (.L 0 (or φ ψ))) := Provable.A7 r (or φ ψ)
  have hb : Provable (imp (.L 0 (or φ ψ)) (or (.L 0 φ) (.L 0 ψ))) := Provable.A4 0 φ ψ
  have hc : Provable (imp (.and (.M r (or φ ψ)) (.L 0 φ)) (.M r φ)) := by
    refine Provable.R1' r (provable_of_propTaut (imp φ (or φ ψ)) fun val ↦ ?_)
    simp only [propEval_imp, propEval_or]
    cases propEval val φ <;> cases propEval val ψ <;> rfl
  have hd : Provable (imp (.and (.M r (or φ ψ)) (.L 0 ψ)) (.M r ψ)) := by
    refine Provable.R1' r (provable_of_propTaut (imp ψ (or φ ψ)) fun val ↦ ?_)
    simp only [propEval_imp, propEval_or]
    cases propEval val φ <;> cases propEval val ψ <;> rfl
  refine provable_of_propImp (.and (imp (.M r (or φ ψ)) (.L 0 (or φ ψ)))
      (.and (imp (.L 0 (or φ ψ)) (or (.L 0 φ) (.L 0 ψ)))
        (.and (imp (.and (.M r (or φ ψ)) (.L 0 φ)) (.M r φ))
          (imp (.and (.M r (or φ ψ)) (.L 0 ψ)) (.M r ψ)))))
    (imp (.M r (or φ ψ)) (or (.M r φ) (.M r ψ)))
    (Provable.mp (Provable.mp (Provable.propAndIntro _ _) ha)
      (Provable.mp (Provable.mp (Provable.propAndIntro _ _) hb)
        (Provable.mp (Provable.mp (Provable.propAndIntro _ _) hc) hd)))
    fun val hv ↦ ?_
  simp only [propEval_and, propEval_imp, propEval_or, propEval_M, propEval_L,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hv ⊢
  rcases hv with ⟨h_a, h_b, h_c, h_d⟩
  by_cases hM : val (.M r (or φ ψ)) = true
  · have h0or : val (.L 0 (or φ ψ)) = true := h_a.resolve_left (by simp [hM])
    have h0disj : val (.L 0 φ) = true ∨ val (.L 0 ψ) = true := h_b.resolve_left (by simp [h0or])
    rcases h0disj with h0φ | h0ψ
    · exact Or.inr (Or.inl (h_c.resolve_left (by simp [hM, h0φ])))
    · exact Or.inr (Or.inr (h_d.resolve_left (by simp [hM, h0ψ])))
  · exact Or.inl (Bool.eq_false_iff.mpr hM)

/-- Derived falsum elimination for `M_r`: `⊢ ¬ M_r ⊥` for all `r : NNRat`. -/
theorem provable_not_M_bot (r : NNRat) :
    Provable (.neg (.M r (bot : WeightedModalFormula AP))) :=
  provable_of_propImp2 _ _ _ (Provable.A1 (AP := AP))
    (Provable.A7 r (bot : WeightedModalFormula AP))
    fun val ha hb ↦ by
      simp only [propEval_neg, propEval_L, propEval_imp, propEval_M, Bool.not_eq_true',
        Bool.or_eq_true] at ha hb ⊢
      rcases hb with h_f | h0
      · exact h_f
      · simp [ha] at h0

/-- Contrapositive of `A2` / `A7`: `⊢ ¬ L_0 φ → ¬ M_r φ`. -/
theorem provable_not_L0_imp_not_M (r : NNRat) (φ : WeightedModalFormula AP) :
    Provable (imp (.neg (.L 0 φ)) (.neg (.M r φ))) :=
  provable_of_propImp _ _ (Provable.A7 r φ) fun val h ↦ by
    simp only [propEval_imp, propEval_M, propEval_L, propEval_neg, Bool.or_eq_true,
      Bool.not_eq_true'] at h ⊢
    by_cases h0 : val (.L 0 φ) = false
    · have hM : val (.M r φ) = false := by
        rcases h with hM | hL
        · exact hM
        · simp [h0] at hL
      exact Or.inr (by simp [hM])
    · exact Or.inl (by simp [h0])

/-- Contrapositive of `A2`: `⊢ ¬ L_0 φ → ¬ L_r φ`. -/
theorem provable_not_L0_imp_not_L (r : NNRat) (φ : WeightedModalFormula AP) :
    Provable (imp (.neg (.L 0 φ)) (.neg (.L r φ))) :=
  provable_of_propImp _ _ (provable_L_imp_L0 r φ) fun val h ↦ by
    simp only [propEval_imp, propEval_L, propEval_neg, Bool.or_eq_true,
      Bool.not_eq_true'] at h ⊢
    by_cases h0 : val (.L 0 φ) = false
    · have hL : val (.L r φ) = false := by
        rcases h with hL | hL0
        · exact hL
        · simp [h0] at hL0
      exact Or.inr (by simp [hL])
    · exact Or.inl (by simp [h0])

/-- Iterated disjunction version of Axiom `(A5)`: if `⊢ ¬ L_0 ψ`, then `⊢ L_r φ → L_r (φ ∨ ψ)`. -/
theorem provable_A5_mp (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (.neg (.L 0 ψ))) : Provable (imp (.L r φ) (.L r (or φ ψ))) :=
  Provable.mp (Provable.A5 r φ ψ) h

/-- Symmetric form of `(A5)`: if `⊢ ¬ L_0 φ`, then `⊢ L_r ψ → L_r (φ ∨ ψ)`. -/
theorem provable_A5_mp_left (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (.neg (.L 0 φ))) : Provable (imp (.L r ψ) (.L r (or φ ψ))) := by
  have h1 := provable_A5_mp r (φ := ψ) (ψ := φ) h
  have hcomm : Provable (iff (or ψ φ) (or φ ψ)) := by
    refine provable_of_propTaut (iff (or ψ φ) (or φ ψ)) fun val ↦ ?_
    simp only [propEval_iff, propEval_or, beq_iff_eq]
    exact Bool.or_comm _ _
  have h2 := provable_L_imp_of_iff r hcomm
  exact provable_of_propImp2 _ _ _ h1 h2 fun val ha hb ↦ by
    simp only [propEval_imp, propEval_L, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
    by_cases hL : val (.L r ψ) = true
    · have hL' := ha.resolve_left (by simp [hL])
      exact Or.inr (hb.resolve_left (by simp [hL']))
    · exact Or.inl (Bool.eq_false_iff.mpr hL)

/-- Symmetric form of `(A5')`: if `⊢ ¬ L_0 φ`, then `⊢ M_r ψ → M_r (φ ∨ ψ)`. -/
theorem provable_A5'_mp_left (r : NNRat) {φ ψ : WeightedModalFormula AP}
    (h : Provable (.neg (.L 0 φ))) : Provable (imp (.M r ψ) (.M r (or φ ψ))) := by
  have h1 := Provable.mp (Provable.A5' r ψ φ) h
  have hcomm : Provable (iff (or ψ φ) (or φ ψ)) := by
    refine provable_of_propTaut (iff (or ψ φ) (or φ ψ)) fun val ↦ ?_
    simp only [propEval_iff, propEval_or, beq_iff_eq]
    exact Bool.or_comm _ _
  have h2 := provable_M_imp_of_iff r hcomm
  exact provable_of_propImp2 _ _ _ h1 h2 fun val ha hb ↦ by
    simp only [propEval_imp, propEval_M, Bool.or_eq_true, Bool.not_eq_true'] at ha hb ⊢
    by_cases hM : val (.M r ψ) = true
    · have hM' := ha.resolve_left (by simp [hM])
      exact Or.inr (hb.resolve_left (by simp [hM']))
    · exact Or.inl (Bool.eq_false_iff.mpr hM)

end DerivedTheorems

/-! ### Soundness and Invalidity Counterexamples -/

section Soundness

/-- Soundness: every provable formula is valid over all weighted transition systems. -/
theorem soundness.{u, v} {AP : Type v} [Nonempty AP] {φ : WeightedModalFormula AP}
    (h : Provable φ) : IsValid.{u, v} φ := by
  intro S M s
  induction h generalizing s with
  | propK φ ψ =>
    simp only [satisfies_imp]
    intro hφ _; exact hφ
  | propS φ ψ χ =>
    simp only [satisfies_imp]
    intro h1 h2 hφ; exact h1 hφ (h2 hφ)
  | propContra φ ψ =>
    simp only [satisfies_imp, satisfies_neg]
    intro h1 hψ
    by_contra hnφ
    exact h1 hnφ hψ
  | propAndLeft φ ψ =>
    simp only [satisfies_imp, satisfies_and]
    intro h; exact h.1
  | propAndRight φ ψ =>
    simp only [satisfies_imp, satisfies_and]
    intro h; exact h.2
  | propAndIntro φ ψ =>
    simp only [satisfies_imp, satisfies_and]
    intro hφ hψ; exact ⟨hφ, hψ⟩
  | mp _ _ ih₁ ih₂ =>
    have h₁ := ih₁ s
    have h₂ := ih₂ s
    rw [satisfies_imp] at h₁
    exact h₁ h₂
  | A1 =>
    rw [satisfies_neg, satisfies_L_zero_iff, truthSet_bot]
    simp
  | A2 r q hq φ =>
    rw [satisfies_imp, satisfies_L_iff, satisfies_L_iff]
    rintro ⟨hne, hbound⟩
    refine ⟨hne, fun w hw ↦ ?_⟩
    have hrq : (r : NNReal) ≤ ((r + q : NNRat) : NNReal) := by
      exact_mod_cast le_add_of_nonneg_right (NNRat.coe_nonneg q)
    exact hrq.trans (hbound w hw)
  | A2' r q hq φ =>
    rw [satisfies_imp, satisfies_M_iff, satisfies_M_iff]
    rintro ⟨hne, hbound⟩
    refine ⟨hne, fun w hw ↦ ?_⟩
    have hrq : (r : NNReal) ≤ ((r + q : NNRat) : NNReal) := by
      exact_mod_cast le_add_of_nonneg_right (NNRat.coe_nonneg q)
    exact (hbound w hw).trans hrq
  | A3 r q φ ψ =>
    rw [satisfies_imp, satisfies_and, satisfies_L_iff, satisfies_L_iff, satisfies_L_iff]
    rintro ⟨⟨hne₁, hb₁⟩, ⟨hne₂, hb₂⟩⟩
    rw [truthSet_or, M.theta_union]
    refine ⟨hne₁.mono Set.subset_union_left, fun w hw ↦ ?_⟩
    rcases hw with hw₁ | hw₂
    · have hm : ((min r q : NNRat) : NNReal) ≤ (r : NNReal) := by
        exact_mod_cast min_le_left r q
      exact hm.trans (hb₁ w hw₁)
    · have hm : ((min r q : NNRat) : NNReal) ≤ (q : NNReal) := by
        exact_mod_cast min_le_right r q
      exact hm.trans (hb₂ w hw₂)
  | A3' r q φ ψ =>
    rw [satisfies_imp, satisfies_and, satisfies_M_iff, satisfies_M_iff, satisfies_M_iff]
    rintro ⟨⟨hne₁, hb₁⟩, ⟨hne₂, hb₂⟩⟩
    rw [truthSet_or, M.theta_union]
    refine ⟨hne₁.mono Set.subset_union_left, fun w hw ↦ ?_⟩
    rcases hw with hw₁ | hw₂
    · have hm : (r : NNReal) ≤ ((max r q : NNRat) : NNReal) := by
        exact_mod_cast le_max_left r q
      exact (hb₁ w hw₁).trans hm
    · have hm : (q : NNReal) ≤ ((max r q : NNRat) : NNReal) := by
        exact_mod_cast le_max_right r q
      exact (hb₂ w hw₂).trans hm
  | A4 r φ ψ =>
    rw [satisfies_imp, satisfies_or, satisfies_L_iff, satisfies_L_iff, satisfies_L_iff]
    rw [truthSet_or, M.theta_union]
    rintro ⟨hne, hbound⟩
    rcases hne with ⟨w, hw₁ | hw₂⟩
    · exact Or.inl ⟨⟨w, hw₁⟩, fun u hu ↦ hbound u (Or.inl hu)⟩
    · exact Or.inr ⟨⟨w, hw₂⟩, fun u hu ↦ hbound u (Or.inr hu)⟩
  | A5 r φ ψ =>
    rw [satisfies_imp, satisfies_neg, satisfies_L_zero_iff, satisfies_imp,
      satisfies_L_iff, satisfies_L_iff]
    intro hemp ⟨hne, hbound⟩
    have hemp' : M.theta s (truthSet M ψ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    rw [truthSet_or, M.theta_union, hemp', Set.union_empty]
    exact ⟨hne, hbound⟩
  | A5' r φ ψ =>
    rw [satisfies_imp, satisfies_neg, satisfies_L_zero_iff, satisfies_imp,
      satisfies_M_iff, satisfies_M_iff]
    intro hemp ⟨hne, hbound⟩
    have hemp' : M.theta s (truthSet M ψ) = ∅ := Set.not_nonempty_iff_eq_empty.mp hemp
    rw [truthSet_or, M.theta_union, hemp', Set.union_empty]
    exact ⟨hne, hbound⟩
  | A6 r q hq φ =>
    rw [satisfies_imp, satisfies_neg, satisfies_L_iff, satisfies_M_iff]
    rintro ⟨⟨w, hw⟩, hlb⟩ ⟨-, hub⟩
    have h1 := hlb w hw
    have h2 := hub w hw
    have hle : ((r + q : NNRat) : NNReal) ≤ (r : NNReal) := h1.trans h2
    have hlt : (r : NNRat) < r + q := lt_add_of_pos_right r hq
    have hlt' : (r : NNReal) < ((r + q : NNRat) : NNReal) := by exact_mod_cast hlt
    exact not_lt_of_ge hle hlt'
  | A7 r φ =>
    rw [satisfies_imp, satisfies_M_iff, satisfies_L_zero_iff]
    rintro ⟨hne, -⟩
    exact hne
  | @R1 r φ ψ _ ih =>
    rw [satisfies_imp, satisfies_and, satisfies_L_iff, satisfies_L_zero_iff, satisfies_L_iff]
    rintro ⟨⟨-, hbound⟩, hne⟩
    have hsub : truthSet M φ ⊆ truthSet M ψ := by
      intro t ht
      have htimp := ih t
      rw [satisfies_imp] at htimp
      exact htimp ht
    exact ⟨hne, fun w hw ↦ hbound w (M.theta_mono hsub hw)⟩
  | @R1' r φ ψ _ ih =>
    rw [satisfies_imp, satisfies_and, satisfies_M_iff, satisfies_L_zero_iff, satisfies_M_iff]
    rintro ⟨⟨-, hbound⟩, hne⟩
    have hsub : truthSet M φ ⊆ truthSet M ψ := by
      intro t ht
      have htimp := ih t
      rw [satisfies_imp] at htimp
      exact htimp ht
    exact ⟨hne, fun w hw ↦ hbound w (M.theta_mono hsub hw)⟩
  | @R2 φ ψ _ ih =>
    rw [satisfies_imp, satisfies_L_zero_iff, satisfies_L_zero_iff]
    intro hne
    have hsub : truthSet M φ ⊆ truthSet M ψ := by
      intro t ht
      have htimp := ih t
      rw [satisfies_imp] at htimp
      exact htimp ht
    exact hne.mono (M.theta_mono hsub)

variable {AP : Type*} [Nonempty AP]

/-- Soundness corollary: every provable formula is consistent. -/
theorem isConsistent_of_provable {φ : WeightedModalFormula AP} (h : Provable φ) :
    IsConsistent φ := by
  intro hneg
  have h1 := soundness.{0} h PUnit ⟨⟨PUnit.unit⟩, fun _ _ _ ↦ False, fun _ ↦ ∅⟩ PUnit.unit
  have h2 := soundness.{0} hneg PUnit ⟨⟨PUnit.unit⟩, fun _ _ _ ↦ False, fun _ ↦ ∅⟩ PUnit.unit
  exact h2 h1

/-- Soundness for finite-premise derivability: if `Φ ⊢ φ` and `M, s ⊨ Φ`, then `M, s ⊨ φ`. -/
theorem setSoundness {Φ : Set (WeightedModalFormula AP)} {φ : WeightedModalFormula AP}
    (h : SetProvable Φ φ) {S : Type*} (M : WeightedTransitionSystem AP S) (s : S)
    (hsat : ∀ ψ ∈ Φ, Satisfies M s ψ) : Satisfies M s φ := by
  obtain ⟨Γ, hΓ, hp⟩ := h
  have hval := soundness hp S M s
  rw [satisfies_imp, satisfies_conjList] at hval
  exact hval fun ψ hψ ↦ hsat ψ (hΓ ψ hψ)

end Soundness

section InvalidSchemas

/-- Without the joint reachability guard `L_0 (φ ∧ ψ)`, `L_r φ ∧ L_r ψ → L_r (φ ∧ ψ)` is not valid
in general. -/
theorem not_valid_L_and_schema (r : NNRat) :
    ¬ IsValid.{0, 0} (imp (.and (.L r (.atom true)) (.L r (.atom false)))
      (.L r (.and (.atom true) (.atom false)))) := by
  intro hval
  let M : WeightedTransitionSystem Bool Bool :=
    { nonempty := ⟨true⟩
      trans := fun s w t ↦ s = true ∧ w = r
      label := fun t ↦ {t} }
  have hsat := hval Bool M true
  rw [satisfies_imp, satisfies_and, satisfies_L_iff, satisfies_L_iff, satisfies_L_iff] at hsat
  have htrue : (M.theta true (truthSet M (.atom true))).Nonempty ∧
      ∀ w ∈ M.theta true (truthSet M (.atom true)), (r : NNReal) ≤ w := by
    refine ⟨⟨r, true, by simp [M], ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨t, -, -, rfl⟩
    exact le_rfl
  have hfalse : (M.theta true (truthSet M (.atom false))).Nonempty ∧
      ∀ w ∈ M.theta true (truthSet M (.atom false)), (r : NNReal) ≤ w := by
    refine ⟨⟨r, false, by simp [M], ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨t, -, -, rfl⟩
    exact le_rfl
  obtain ⟨⟨w, t, ht, -⟩, -⟩ := hsat ⟨htrue, hfalse⟩
  simp [M] at ht

/-- Without the joint reachability guard `L_0 (φ ∧ ψ)`, `M_r φ ∧ M_r ψ → M_r (φ ∧ ψ)` is not valid
in general. -/
theorem not_valid_M_and_schema (r : NNRat) :
    ¬ IsValid.{0, 0} (imp (.and (.M r (.atom true)) (.M r (.atom false)))
      (.M r (.and (.atom true) (.atom false)))) := by
  intro hval
  let M : WeightedTransitionSystem Bool Bool :=
    { nonempty := ⟨true⟩
      trans := fun s w t ↦ s = true ∧ w = r
      label := fun t ↦ {t} }
  have hsat := hval Bool M true
  rw [satisfies_imp, satisfies_and, satisfies_M_iff, satisfies_M_iff, satisfies_M_iff] at hsat
  have htrue : (M.theta true (truthSet M (.atom true))).Nonempty ∧
      ∀ w ∈ M.theta true (truthSet M (.atom true)), w ≤ (r : NNReal) := by
    refine ⟨⟨r, true, by simp [M], ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨t, -, -, rfl⟩
    exact le_rfl
  have hfalse : (M.theta true (truthSet M (.atom false))).Nonempty ∧
      ∀ w ∈ M.theta true (truthSet M (.atom false)), w ≤ (r : NNReal) := by
    refine ⟨⟨r, false, by simp [M], ⟨rfl, rfl⟩⟩, fun w hw ↦ ?_⟩
    rcases hw with ⟨t, -, -, rfl⟩
    exact le_rfl
  obtain ⟨⟨w, t, ht, -⟩, -⟩ := hsat ⟨htrue, hfalse⟩
  simp [M] at ht

end InvalidSchemas

end WeightedModalFormula

end Papers.arxiv_1703_03346
