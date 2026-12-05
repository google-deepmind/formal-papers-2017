module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Nenzi, Luca Bortolussi,
   Vincenzo Ciancia, Michele Loreti, and Mieke Massink, "Qualitative and Quantitative Monitoring
   of Spatio-Temporal Properties with SSTL", arXiv:1706.09334v4,
   https://arxiv.org/abs/1706.09334v4, LMCS 14(4:2), 2018, doi:10.23638/LMCS-14(4:2)2018.
   Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md in this package.
-/

public import Papers.arxiv_1706_09334.Space
public import Papers.arxiv_1706_09334.Syntax
public import Mathlib.Data.EReal.Operations

import Mathlib.Tactic.Linarith

/-!
# SSTL Boolean and Quantitative Semantics

Formalizes the Boolean satisfaction relation (`boolSat`) and extended-real quantitative
satisfaction function (`quantSat`) for Signal Spatio-Temporal Logic (`arXiv:1706.09334v4`,
Sections 3.4–3.5), together with soundness (Remark 3.5), perturbation correctness (Remark 3.6,
including secondary-signal correctness and primary-signal correctness under 1-Lipschitz atomic
predicates), and preservation of Lipschitz continuity along time.

## Main declarations

- `Papers.arxiv_1706_09334.boolSat`, `Papers.arxiv_1706_09334.boolSat₀`: SSTL Boolean semantics
  $(\vec{x}, t, \ell) \models \varphi$ and initial satisfaction $(\vec{x}, \ell) \models \varphi$.
- `Papers.arxiv_1706_09334.quantSat`, `Papers.arxiv_1706_09334.quantSat₀`: SSTL quantitative
  semantics $\rho(\varphi, \vec{x}, t, \ell) \in \overline{\mathbb{R}}$.
- `Papers.arxiv_1706_09334.ERealClose`: symmetric additive closeness
  `a ≤ b + ε ∧ b ≤ a + ε` in `EReal`.
- `Papers.arxiv_1706_09334.quantSat_soundness`,
  `Papers.arxiv_1706_09334.quantSat_pos_implies_boolSat`,
  `Papers.arxiv_1706_09334.quantSat_neg_implies_not_boolSat`: soundness of quantitative semantics
  with respect to Boolean semantics (Remark 3.5).
- `Papers.arxiv_1706_09334.quantSat_eRealClose_of_secondary_close`,
  `Papers.arxiv_1706_09334.boolSat_of_secondarySupDist_lt_quantSat`,
  `Papers.arxiv_1706_09334.boolSat_of_primarySupDist_lt_quantSat`: quantitative stability and
  correctness (Remark 3.6).
- `Papers.arxiv_1706_09334.quantSat_eRealClose_of_lipschitz`: Lipschitz continuity preservation
  for `quantSat`.

## Source correspondence

- `SSTL.tex`, Section 3.4 (Definition 3.1): `boolSat`, `boolSat₀`.
- `SSTL.tex`, Section 3.5 (Definition 3.4): `quantSat`, `quantSat₀`.
- `SSTL.tex`, Section 3.5 (Remark 3.5, Soundness Property): `quantSat_soundness`,
  `quantSat_pos_implies_boolSat`, `quantSat_neg_implies_not_boolSat`.
- `SSTL.tex`, Section 3.5 (Remark 3.6, Correctness Property):
  `quantSat_eRealClose_of_secondary_close`, `boolSat_of_secondarySupDist_lt_quantSat`,
  `boolSat_of_primarySupDist_lt_quantSat`.

## Formalization notes

Remark 3.6 in `SSTL.tex` (Section 3.5) states correctness for primary-signal perturbations
$\|\vec{x}_1 - \vec{x}_2\|_\infty < \rho(\varphi, \vec{x}_1, t, \ell)$ without a Lipschitz bound
on the atomic predicate maps $f_j$; see `Errata.lean` for a counterexample when $f(x) = 2x$ and
`boolSat_of_primarySupDist_lt_quantSat` for the 1-Lipschitz version.
-/

public section

namespace Papers.arxiv_1706_09334

section BooleanSemantics

variable {L α D : Type*}

/-- SSTL Boolean satisfaction relation $(\vec{x}, t, \ell) \models \varphi$ over a weighted
space `G`, atomic interpretation `interp`, and spatio-temporal trace `x`. -/
@[expose] def boolSat (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) : Formula α → Prop
  | .atom a => 0 ≤ interp a (x t ℓ)
  | .top => True
  | .neg φ => ¬ boolSat G interp x t ℓ φ
  | .and φ₁ φ₂ => boolSat G interp x t ℓ φ₁ ∧ boolSat G interp x t ℓ φ₂
  | .untilOp t₁ t₂ φ₁ φ₂ =>
      ∃ t' ∈ Set.Icc (t + t₁) (t + t₂),
        boolSat G interp x t' ℓ φ₂ ∧ ∀ t'' ∈ Set.Icc t t', boolSat G interp x t'' ℓ φ₁
  | .somewhere d₁ d₂ φ =>
      ∃ ℓ' ∈ G.distBand ℓ d₁ d₂, boolSat G interp x t ℓ' φ
  | .surrounded d₁ d₂ φ₁ φ₂ =>
      ∃ A : Set L, A ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
        (∀ ℓ' ∈ A, boolSat G interp x t ℓ' φ₁) ∧
        G.externalBoundary A ⊆ G.distBand ℓ d₁ d₂ ∧
        (∀ ℓ'' ∈ G.externalBoundary A, boolSat G interp x t ℓ'' φ₂)

/-- Trace satisfaction $(\vec{x}, \ell) \models \varphi$, defined as satisfaction at $t = 0$. -/
@[expose] def boolSat₀ (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (ℓ : L) (φ : Formula α) : Prop :=
  boolSat G interp x 0 ℓ φ

lemma boolSat₀_def (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (ℓ : L) (φ : Formula α) :
    boolSat₀ G interp x ℓ φ = boolSat G interp x 0 ℓ φ := rfl

@[simp]
lemma boolSat_atom (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (a : α) :
    boolSat G interp x t ℓ (.atom a) ↔ 0 ≤ interp a (x t ℓ) := Iff.rfl

@[simp]
lemma boolSat_top (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) :
    boolSat G interp x t ℓ .top ↔ True := Iff.rfl

@[simp]
lemma boolSat_neg (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (φ : Formula α) :
    boolSat G interp x t ℓ (.neg φ) ↔ ¬ boolSat G interp x t ℓ φ := Iff.rfl

@[simp]
lemma boolSat_and (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (φ₁ φ₂ : Formula α) :
    boolSat G interp x t ℓ (.and φ₁ φ₂) ↔
      boolSat G interp x t ℓ φ₁ ∧ boolSat G interp x t ℓ φ₂ := Iff.rfl

@[simp]
lemma boolSat_untilOp (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ₁ φ₂ : Formula α) :
    boolSat G interp x t ℓ (.untilOp t₁ t₂ φ₁ φ₂) ↔
      ∃ t' ∈ Set.Icc (t + t₁) (t + t₂),
        boolSat G interp x t' ℓ φ₂ ∧ ∀ t'' ∈ Set.Icc t t', boolSat G interp x t'' ℓ φ₁ :=
  Iff.rfl

@[simp]
lemma boolSat_somewhere (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ : Formula α) :
    boolSat G interp x t ℓ (.somewhere d₁ d₂ φ) ↔
      ∃ ℓ' ∈ G.distBand ℓ d₁ d₂, boolSat G interp x t ℓ' φ := Iff.rfl

@[simp]
lemma boolSat_surrounded (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α) :
    boolSat G interp x t ℓ (.surrounded d₁ d₂ φ₁ φ₂) ↔
      ∃ A : Set L, A ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
        (∀ ℓ' ∈ A, boolSat G interp x t ℓ' φ₁) ∧
        G.externalBoundary A ⊆ G.distBand ℓ d₁ d₂ ∧
        (∀ ℓ'' ∈ G.externalBoundary A, boolSat G interp x t ℓ'' φ₂) := Iff.rfl

@[simp]
lemma boolSat_bot (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) :
    boolSat G interp x t ℓ .bot ↔ False := by
  simp [Formula.bot_def]

@[simp]
lemma boolSat_or (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (φ₁ φ₂ : Formula α) :
    boolSat G interp x t ℓ (.or φ₁ φ₂) ↔
      boolSat G interp x t ℓ φ₁ ∨ boolSat G interp x t ℓ φ₂ := by
  simp only [Formula.or_def, boolSat_neg, boolSat_and]
  tauto

@[simp]
lemma boolSat_implies (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (φ₁ φ₂ : Formula α) :
    boolSat G interp x t ℓ (.implies φ₁ φ₂) ↔
      (boolSat G interp x t ℓ φ₁ → boolSat G interp x t ℓ φ₂) := by
  simp only [Formula.implies_def, boolSat_or, boolSat_neg]
  tauto

@[simp]
lemma boolSat_eventually (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ : Formula α) :
    boolSat G interp x t ℓ (.eventually t₁ t₂ φ) ↔
      ∃ t' ∈ Set.Icc (t + t₁) (t + t₂), boolSat G interp x t' ℓ φ := by
  simp [Formula.eventually_def]

@[simp]
lemma boolSat_always (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ : Formula α) :
    boolSat G interp x t ℓ (.always t₁ t₂ φ) ↔
      ∀ t' ∈ Set.Icc (t + t₁) (t + t₂), boolSat G interp x t' ℓ φ := by
  simp [Formula.always_def]

@[simp]
lemma boolSat_everywhere (G : WeightedSpace L) (interp : α → D → ℝ) (x : ℝ → L → D)
    (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ : Formula α) :
    boolSat G interp x t ℓ (.everywhere d₁ d₂ φ) ↔
      ∀ ℓ' ∈ G.distBand ℓ d₁ d₂, boolSat G interp x t ℓ' φ := by
  simp [Formula.everywhere_def]

/-- Equivalent `Finset` formulation of `boolSat` for `surrounded` on a finite location type. -/
theorem boolSat_surrounded_finset_iff [Fintype L] (G : WeightedSpace L)
    (interp : α → D → ℝ) (x : ℝ → L → D) (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ)
    (φ₁ φ₂ : Formula α) :
    boolSat G interp x t ℓ (.surrounded d₁ d₂ φ₁ φ₂) ↔
      ∃ A : Finset L, (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
        (∀ ℓ' ∈ A, boolSat G interp x t ℓ' φ₁) ∧
        G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂ ∧
        (∀ ℓ'' ∈ G.externalBoundaryFinset A, boolSat G interp x t ℓ'' φ₂) := by
  constructor
  · rintro ⟨A, hsub1, hmem, h1, hsub2, h2⟩
    let Af : Finset L := (Set.toFinite A).toFinset
    have hAf : (Af : Set L) = A := by
      ext y
      simp [Af]
    refine ⟨Af, hAf ▸ hsub1, ?_, ?_, hAf ▸ hsub2, ?_⟩
    · simpa [Af] using hmem
    · intro ℓ' hℓ'
      exact h1 ℓ' ((Set.Finite.mem_toFinset _).mp hℓ')
    · intro ℓ'' hℓ''
      rw [WeightedSpace.mem_externalBoundaryFinset] at hℓ''
      refine h2 ℓ'' ?_
      rw [WeightedSpace.mem_externalBoundary_iff, ← hAf]
      exact ⟨Finset.mem_coe.not.mpr hℓ''.1, hℓ''.2⟩
  · rintro ⟨A, hsub1, hmem, h1, hsub2, h2⟩
    refine ⟨(A : Set L), hsub1, hmem, fun ℓ' hℓ' ↦ h1 ℓ' hℓ', hsub2, fun ℓ'' hℓ'' ↦ ?_⟩
    refine h2 ℓ'' ?_
    rw [WeightedSpace.mem_externalBoundaryFinset]
    exact hℓ''

end BooleanSemantics

section QuantitativeSemantics

variable {L α D : Type*}

/-- SSTL quantitative satisfaction function $\rho(\varphi, \vec{x}, t, \ell)$ valued in `EReal`. -/
@[expose] noncomputable def quantSat [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) : Formula α → EReal
  | .atom a => (interp a (x t ℓ) : EReal)
  | .top => ⊤
  | .neg φ => - quantSat G interp x t ℓ φ
  | .and φ₁ φ₂ => min (quantSat G interp x t ℓ φ₁) (quantSat G interp x t ℓ φ₂)
  | .untilOp t₁ t₂ φ₁ φ₂ =>
      ⨆ t' ∈ Set.Icc (t + t₁) (t + t₂),
        min (quantSat G interp x t' ℓ φ₂) (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁)
  | .somewhere d₁ d₂ φ =>
      ⨆ ℓ' ∈ G.distBandFinset ℓ d₁ d₂, quantSat G interp x t ℓ' φ
  | .surrounded d₁ d₂ φ₁ φ₂ =>
      ⨆ (A : Finset L)
        (_ : (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
          G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂),
        min (⨅ ℓ' ∈ A, quantSat G interp x t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G interp x t ℓ'' φ₂)

/-- Trace quantitative satisfaction
$\rho(\varphi, \vec{x}, \ell) := \rho(\varphi, \vec{x}, 0, \ell)$. -/
@[expose] noncomputable def quantSat₀ [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (ℓ : L) (φ : Formula α) : EReal :=
  quantSat G interp x 0 ℓ φ

lemma quantSat₀_def [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (ℓ : L) (φ : Formula α) :
    quantSat₀ G interp x ℓ φ = quantSat G interp x 0 ℓ φ := rfl

@[simp]
lemma quantSat_atom [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (a : α) :
    quantSat G interp x t ℓ (.atom a) = (interp a (x t ℓ) : EReal) := rfl

@[simp]
lemma quantSat_top [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) :
    quantSat G interp x t ℓ .top = ⊤ := rfl

@[simp]
lemma quantSat_neg [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (φ : Formula α) :
    quantSat G interp x t ℓ (.neg φ) = - quantSat G interp x t ℓ φ := rfl

@[simp]
lemma quantSat_and [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (φ₁ φ₂ : Formula α) :
    quantSat G interp x t ℓ (.and φ₁ φ₂) =
      min (quantSat G interp x t ℓ φ₁) (quantSat G interp x t ℓ φ₂) := rfl

@[simp]
lemma quantSat_untilOp [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ₁ φ₂ : Formula α) :
    quantSat G interp x t ℓ (.untilOp t₁ t₂ φ₁ φ₂) =
      ⨆ t' ∈ Set.Icc (t + t₁) (t + t₂),
        min (quantSat G interp x t' ℓ φ₂)
            (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁) := rfl

@[simp]
lemma quantSat_somewhere [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ : Formula α) :
    quantSat G interp x t ℓ (.somewhere d₁ d₂ φ) =
      ⨆ ℓ' ∈ G.distBandFinset ℓ d₁ d₂, quantSat G interp x t ℓ' φ := rfl

@[simp]
lemma quantSat_surrounded [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α) :
    quantSat G interp x t ℓ (.surrounded d₁ d₂ φ₁ φ₂) =
      ⨆ (A : Finset L)
        (_ : (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
          G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂),
        min (⨅ ℓ' ∈ A, quantSat G interp x t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G interp x t ℓ'' φ₂) := rfl

@[simp]
lemma quantSat_eventually [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ : Formula α) :
    quantSat G interp x t ℓ (.eventually t₁ t₂ φ) =
      ⨆ t' ∈ Set.Icc (t + t₁) (t + t₂), quantSat G interp x t' ℓ φ := by
  simp [Formula.eventually_def]

@[simp]
lemma quantSat_always [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ : Formula α) :
    quantSat G interp x t ℓ (.always t₁ t₂ φ) =
      ⨅ t' ∈ Set.Icc (t + t₁) (t + t₂), quantSat G interp x t' ℓ φ := by
  simp only [Formula.always_def, quantSat_neg, quantSat_eventually]
  rw [show (- ⨆ t' ∈ Set.Icc (t + t₁) (t + t₂), - quantSat G interp x t' ℓ φ) =
      ⨅ t' ∈ Set.Icc (t + t₁) (t + t₂), quantSat G interp x t' ℓ φ from by
    apply le_antisymm
    · refine le_iInf fun t' ↦ le_iInf fun ht' ↦ ?_
      rw [← neg_neg (quantSat G interp x t' ℓ φ)]
      exact EReal.neg_le_neg_iff.mpr
        (le_iSup₂ (f := fun t' _ ↦ - quantSat G interp x t' ℓ φ) t' ht')
    · rw [EReal.le_neg]
      refine iSup₂_le fun t' ht' ↦ ?_
      exact EReal.neg_le_neg_iff.mpr (iInf₂_le t' ht')]

@[simp]
lemma quantSat_everywhere [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ : Formula α) :
    quantSat G interp x t ℓ (.everywhere d₁ d₂ φ) =
      ⨅ ℓ' ∈ G.distBandFinset ℓ d₁ d₂, quantSat G interp x t ℓ' φ := by
  simp only [Formula.everywhere_def, quantSat_neg, quantSat_somewhere]
  apply le_antisymm
  · refine le_iInf fun ℓ' ↦ le_iInf fun hℓ' ↦ ?_
    rw [← neg_neg (quantSat G interp x t ℓ' φ)]
    exact EReal.neg_le_neg_iff.mpr
      (le_iSup₂ (f := fun ℓ' _ ↦ - quantSat G interp x t ℓ' φ) ℓ' hℓ')
  · rw [EReal.le_neg]
    refine iSup₂_le fun ℓ' hℓ' ↦ ?_
    exact EReal.neg_le_neg_iff.mpr (iInf₂_le ℓ' hℓ')

end QuantitativeSemantics

section Soundness

variable {L α D : Type*}

private lemma exists_pos_of_pos_biSup {ι : Type*} {s : Set ι} {f : ι → EReal}
    (h : 0 < ⨆ i ∈ s, f i) : ∃ i ∈ s, 0 < f i := by
  by_contra hnone
  push Not at hnone
  have hle : (⨆ i ∈ s, f i) ≤ 0 := iSup₂_le hnone
  exact absurd (h.trans_le hle) (lt_irrefl 0)

private lemma exists_neg_of_biInf_lt {ι : Type*} {s : Set ι} {f : ι → EReal}
    (h : (⨅ i ∈ s, f i) < 0) : ∃ i ∈ s, f i < 0 := by
  by_contra hnone
  push Not at hnone
  have hge : 0 ≤ ⨅ i ∈ s, f i := le_iInf fun i ↦ le_iInf fun hi ↦ hnone i hi
  exact absurd (hge.trans_lt h) (lt_irrefl 0)

/-- Soundness of quantitative semantics with respect to Boolean semantics:
for every formula `φ`, `0 < quantSat G interp x t ℓ φ` implies `boolSat G interp x t ℓ φ`, and
`quantSat G interp x t ℓ φ < 0` implies `¬ boolSat G interp x t ℓ φ`. -/
theorem quantSat_soundness [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (φ : Formula α) :
    (∀ t ℓ, 0 < quantSat G interp x t ℓ φ → boolSat G interp x t ℓ φ) ∧
      (∀ t ℓ, quantSat G interp x t ℓ φ < 0 → ¬ boolSat G interp x t ℓ φ) := by
  induction φ with
  | atom a =>
    refine ⟨fun t ℓ h ↦ ?_, fun t ℓ h hsat ↦ ?_⟩
    · simp only [quantSat_atom, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
      exact h.le
    · simp only [quantSat_atom, ← EReal.coe_zero, EReal.coe_lt_coe_iff] at h
      simp only [boolSat_atom] at hsat
      linarith
  | top =>
    refine ⟨fun _ _ _ ↦ trivial, fun t ℓ h ↦ ?_⟩
    simp only [quantSat_top] at h
    exact absurd h (not_lt_of_ge le_top)
  | neg φ ih =>
    refine ⟨fun t ℓ h hsat ↦ ?_, fun t ℓ h ↦ ?_⟩
    · rw [quantSat_neg, EReal.neg_pos] at h
      exact ih.2 t ℓ h hsat
    · rw [quantSat_neg] at h
      have h' : 0 < quantSat G interp x t ℓ φ :=
        EReal.neg_lt_neg_iff.mp (by simpa [neg_zero] using h)
      intro hnot
      exact hnot (ih.1 t ℓ h')
  | and φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun t ℓ h ↦ ?_, fun t ℓ h hsat ↦ ?_⟩
    · rw [quantSat_and, lt_min_iff] at h
      exact ⟨ih₁.1 t ℓ h.1, ih₂.1 t ℓ h.2⟩
    · rw [quantSat_and, min_lt_iff] at h
      rcases h with h1 | h2
      · exact ih₁.2 t ℓ h1 hsat.1
      · exact ih₂.2 t ℓ h2 hsat.2
  | untilOp t₁ t₂ φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun t ℓ h ↦ ?_, fun t ℓ h hsat ↦ ?_⟩
    · rw [quantSat_untilOp] at h
      obtain ⟨t', ht', hmin⟩ := exists_pos_of_pos_biSup h
      rw [lt_min_iff] at hmin
      refine ⟨t', ht', ih₂.1 t' ℓ hmin.1, fun t'' ht'' ↦ ih₁.1 t'' ℓ ?_⟩
      exact lt_of_lt_of_le hmin.2 (iInf₂_le t'' ht'')
    · rw [quantSat_untilOp] at h
      rcases hsat with ⟨t', ht', h2, h1⟩
      have hmin : min (quantSat G interp x t' ℓ φ₂)
          (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁) < 0 :=
        lt_of_le_of_lt (le_iSup₂ (f := fun t' _ ↦
          min (quantSat G interp x t' ℓ φ₂)
            (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁)) t' ht') h
      rw [min_lt_iff] at hmin
      rcases hmin with h2' | h1'
      · exact ih₂.2 t' ℓ h2' h2
      · obtain ⟨t'', ht'', ht''lt⟩ := exists_neg_of_biInf_lt h1'
        exact ih₁.2 t'' ℓ ht''lt (h1 t'' ht'')
  | somewhere d₁ d₂ φ ih =>
    refine ⟨fun t ℓ h ↦ ?_, fun t ℓ h hsat ↦ ?_⟩
    · rw [quantSat_somewhere] at h
      obtain ⟨ℓ', hℓ', hpos⟩ := exists_pos_of_pos_biSup h
      exact ⟨ℓ', (WeightedSpace.mem_distBandFinset G).mp hℓ', ih.1 t ℓ' hpos⟩
    · rw [quantSat_somewhere] at h
      rcases hsat with ⟨ℓ', hℓ', hsat'⟩
      have hlt : quantSat G interp x t ℓ' φ < 0 :=
        lt_of_le_of_lt (le_iSup₂ (f := fun ℓ' _ ↦ quantSat G interp x t ℓ' φ) ℓ'
          ((WeightedSpace.mem_distBandFinset G).mpr hℓ')) h
      exact ih.2 t ℓ' hlt hsat'
  | surrounded d₁ d₂ φ₁ φ₂ ih₁ ih₂ =>
    refine ⟨fun t ℓ h ↦ ?_, fun t ℓ h hsat ↦ ?_⟩
    · rw [quantSat_surrounded] at h
      have hex : ∃ (A : Finset L)
          (_ : (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
            G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂),
          0 < min (⨅ ℓ' ∈ A, quantSat G interp x t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G interp x t ℓ'' φ₂) := by
        by_contra hnone
        push Not at hnone
        have hle : (⨆ (A : Finset L)
            (_ : (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
              G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂),
            min (⨅ ℓ' ∈ A, quantSat G interp x t ℓ' φ₁)
              (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G interp x t ℓ'' φ₂)) ≤ 0 :=
          iSup₂_le hnone
        exact absurd (h.trans_le hle) (lt_irrefl 0)
      rcases hex with ⟨A, ⟨hsub1, hmem, hsub2⟩, hmin⟩
      rw [lt_min_iff] at hmin
      rw [boolSat_surrounded_finset_iff]
      refine ⟨A, hsub1, hmem, fun ℓ' hℓ' ↦ ih₁.1 t ℓ' ?_, hsub2, fun ℓ'' hℓ'' ↦ ih₂.1 t ℓ'' ?_⟩
      · exact lt_of_lt_of_le hmin.1 (iInf₂_le ℓ' hℓ')
      · exact lt_of_lt_of_le hmin.2 (iInf₂_le ℓ'' hℓ'')
    · rw [quantSat_surrounded] at h
      rw [boolSat_surrounded_finset_iff] at hsat
      rcases hsat with ⟨A, hsub1, hmem, h1, hsub2, h2⟩
      have hmin : min (⨅ ℓ' ∈ A, quantSat G interp x t ℓ' φ₁)
          (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G interp x t ℓ'' φ₂) < 0 :=
        lt_of_le_of_lt (le_iSup₂ (f := fun A _ ↦
          min (⨅ ℓ' ∈ A, quantSat G interp x t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantSat G interp x t ℓ'' φ₂))
          A ⟨hsub1, hmem, hsub2⟩) h
      rw [min_lt_iff] at hmin
      rcases hmin with h1' | h2'
      · obtain ⟨ℓ', hℓ', hlt⟩ := exists_neg_of_biInf_lt (s := (A : Set L)) h1'
        exact ih₁.2 t ℓ' hlt (h1 ℓ' hℓ')
      · obtain ⟨ℓ'', hℓ'', hlt⟩ :=
          exists_neg_of_biInf_lt (s := (G.externalBoundaryFinset A : Set L)) h2'
        exact ih₂.2 t ℓ'' hlt (h2 ℓ'' hℓ'')

/-- Positive quantitative satisfaction implies Boolean satisfaction. -/
theorem quantSat_pos_implies_boolSat [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) {t : ℝ} {ℓ : L} {φ : Formula α}
    (h : 0 < quantSat G interp x t ℓ φ) : boolSat G interp x t ℓ φ :=
  (quantSat_soundness G interp x φ).1 t ℓ h

/-- Negative quantitative satisfaction implies Boolean falsification. -/
theorem quantSat_neg_implies_not_boolSat [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) {t : ℝ} {ℓ : L} {φ : Formula α}
    (h : quantSat G interp x t ℓ φ < 0) : ¬ boolSat G interp x t ℓ φ :=
  (quantSat_soundness G interp x φ).2 t ℓ h

end Soundness

section StabilityAndCorrectness

variable {L α D : Type*}

/-- Symmetric additive closeness `a ≤ b + ε ∧ b ≤ a + ε` in `EReal` for a real tolerance `ε`. -/
@[expose] def ERealClose (ε : ℝ) (a b : EReal) : Prop :=
  a ≤ b + (ε : EReal) ∧ b ≤ a + (ε : EReal)

lemma eRealClose_def (ε : ℝ) (a b : EReal) :
    ERealClose ε a b = (a ≤ b + (ε : EReal) ∧ b ≤ a + (ε : EReal)) := rfl

lemma eRealClose_iff (ε : ℝ) (a b : EReal) :
    ERealClose ε a b ↔ a ≤ b + (ε : EReal) ∧ b ≤ a + (ε : EReal) := Iff.rfl

/-- Reflexivity of `ERealClose` for `0 ≤ ε`. -/
theorem ERealClose.refl {ε : ℝ} (hε : 0 ≤ ε) (a : EReal) : ERealClose ε a a := by
  have h : a ≤ a + (ε : EReal) := by
    induction a with
    | bot => simp
    | coe r =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith
    | top => simp
  exact ⟨h, h⟩

/-- Symmetry of `ERealClose`. -/
theorem ERealClose.symm {ε : ℝ} {a b : EReal} (h : ERealClose ε a b) : ERealClose ε b a :=
  ⟨h.2, h.1⟩

/-- Monotonicity of `ERealClose` with respect to enlarging the tolerance `ε`. -/
theorem ERealClose.mono {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) {a b : EReal} (h : ERealClose ε₁ a b) :
    ERealClose ε₂ a b :=
  ⟨h.1.trans (by gcongr), h.2.trans (by gcongr)⟩

/-- Triangle inequality for `ERealClose`. -/
theorem ERealClose.trans {ε₁ ε₂ : ℝ} {a b c : EReal}
    (h₁ : ERealClose ε₁ a b) (h₂ : ERealClose ε₂ b c) :
    ERealClose (ε₁ + ε₂) a c := by
  rw [eRealClose_iff, EReal.coe_add]
  refine ⟨?_, ?_⟩
  · calc
      a ≤ b + (ε₁ : EReal) := h₁.1
      _ ≤ (c + (ε₂ : EReal)) + (ε₁ : EReal) := by gcongr; exact h₂.1
      _ = c + ((ε₁ : EReal) + (ε₂ : EReal)) := by rw [add_assoc, add_comm (ε₂ : EReal)]
  · calc
      c ≤ b + (ε₂ : EReal) := h₂.2
      _ ≤ (a + (ε₁ : EReal)) + (ε₂ : EReal) := by gcongr; exact h₁.2
      _ = a + ((ε₁ : EReal) + (ε₂ : EReal)) := by rw [add_assoc]

/-- Negation preserves `ERealClose`. -/
theorem ERealClose.neg {ε : ℝ} {a b : EReal} (h : ERealClose ε a b) :
    ERealClose ε (-a) (-b) := by
  rcases h with ⟨hab, hba⟩
  refine ⟨?_, ?_⟩
  · induction a with
    | bot =>
      simp only [EReal.bot_add] at hba
      rcases eq_or_ne b ⊥ with rfl | hb
      · simp
      · exact False.elim (hb (le_bot_iff.mp hba))
    | coe ra =>
      induction b with
      | bot => simp
      | coe rb =>
        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hba
        linarith
      | top =>
        rw [← EReal.coe_add] at hba
        exact absurd hba (not_le_of_gt (EReal.coe_lt_top _))
    | top =>
      induction b with
      | bot => simp at hab
      | coe rb =>
        rw [← EReal.coe_add] at hab
        exact absurd hab (not_le_of_gt (EReal.coe_lt_top _))
      | top => simp
  · induction b with
    | bot =>
      simp only [EReal.bot_add] at hab
      rcases eq_or_ne a ⊥ with rfl | ha
      · simp
      · exact False.elim (ha (le_bot_iff.mp hab))
    | coe rb =>
      induction a with
      | bot => simp
      | coe ra =>
        rw [← EReal.coe_neg, ← EReal.coe_neg, ← EReal.coe_add, EReal.coe_le_coe_iff]
        rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hab
        linarith
      | top =>
        rw [← EReal.coe_add] at hab
        exact absurd hab (not_le_of_gt (EReal.coe_lt_top _))
    | top =>
      induction a with
      | bot => simp at hba
      | coe ra =>
        rw [← EReal.coe_add] at hba
        exact absurd hba (not_le_of_gt (EReal.coe_lt_top _))
      | top => simp

/-- Minimum preserves `ERealClose`. -/
theorem ERealClose.min {ε : ℝ} {a₁ a₂ b₁ b₂ : EReal}
    (h₁ : ERealClose ε a₁ b₁) (h₂ : ERealClose ε a₂ b₂) :
    ERealClose ε (min a₁ a₂) (min b₁ b₂) := by
  have hstep : ∀ x₁ x₂ y₁ y₂ : EReal,
      x₁ ≤ y₁ + (ε : EReal) → x₂ ≤ y₂ + (ε : EReal) →
      Min.min x₁ x₂ ≤ Min.min y₁ y₂ + (ε : EReal) := by
    intro x₁ x₂ y₁ y₂ hx₁ hx₂
    rcases le_total y₁ y₂ with hy | hy
    · rw [min_eq_left hy]
      exact (min_le_left _ _).trans hx₁
    · rw [min_eq_right hy]
      exact (min_le_right _ _).trans hx₂
  exact ⟨hstep a₁ a₂ b₁ b₂ h₁.1 h₂.1, hstep b₁ b₂ a₁ a₂ h₁.2 h₂.2⟩

/-- Maximum preserves `ERealClose`. -/
theorem ERealClose.max {ε : ℝ} {a₁ a₂ b₁ b₂ : EReal}
    (h₁ : ERealClose ε a₁ b₁) (h₂ : ERealClose ε a₂ b₂) :
    ERealClose ε (max a₁ a₂) (max b₁ b₂) := by
  refine ⟨max_le ?_ ?_, max_le ?_ ?_⟩
  · exact h₁.1.trans (by gcongr; exact le_max_left _ _)
  · exact h₂.1.trans (by gcongr; exact le_max_right _ _)
  · exact h₁.2.trans (by gcongr; exact le_max_left _ _)
  · exact h₂.2.trans (by gcongr; exact le_max_right _ _)

private lemma eReal_le_add_coe_iff {x y : EReal} {ε : ℝ} :
    x ≤ y + (ε : EReal) ↔ x + ((-ε : ℝ) : EReal) ≤ y := by
  induction x with
  | bot => simp
  | coe rx =>
    induction y with
    | bot => simp
    | coe ry =>
      rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith
    | top => simp
  | top =>
    induction y with
    | bot => simp
    | coe ry => simp [← EReal.coe_add]
    | top => simp

/-- Bounded supremum preserves `ERealClose`. -/
theorem ERealClose.biSup {ι : Type*} {s : Set ι} {ε : ℝ} {f g : ι → EReal}
    (h : ∀ i ∈ s, ERealClose ε (f i) (g i)) :
    ERealClose ε (⨆ i ∈ s, f i) (⨆ i ∈ s, g i) := by
  refine ⟨iSup₂_le fun i hi ↦ ?_, iSup₂_le fun i hi ↦ ?_⟩
  · exact (h i hi).1.trans (by gcongr; exact le_iSup₂ (f := fun i _ ↦ g i) i hi)
  · exact (h i hi).2.trans (by gcongr; exact le_iSup₂ (f := fun i _ ↦ f i) i hi)

/-- Predicate-indexed supremum preserves `ERealClose`. -/
theorem ERealClose.iSupP {ι : Type*} {P : ι → Prop} {ε : ℝ} {f g : ι → EReal}
    (h : ∀ i, P i → ERealClose ε (f i) (g i)) :
    ERealClose ε (⨆ (i : ι) (_ : P i), f i) (⨆ (i : ι) (_ : P i), g i) := by
  refine ⟨iSup₂_le fun i hi ↦ ?_, iSup₂_le fun i hi ↦ ?_⟩
  · exact (h i hi).1.trans (by gcongr; exact le_iSup₂ (f := fun i _ ↦ g i) i hi)
  · exact (h i hi).2.trans (by gcongr; exact le_iSup₂ (f := fun i _ ↦ f i) i hi)

/-- Bounded infimum preserves `ERealClose`. -/
theorem ERealClose.biInf {ι : Type*} {s : Set ι} {ε : ℝ} {f g : ι → EReal}
    (h : ∀ i ∈ s, ERealClose ε (f i) (g i)) :
    ERealClose ε (⨅ i ∈ s, f i) (⨅ i ∈ s, g i) := by
  refine ⟨?_, ?_⟩
  · rw [eReal_le_add_coe_iff]
    refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
    rw [← eReal_le_add_coe_iff]
    exact (iInf₂_le i hi).trans (h i hi).1
  · rw [eReal_le_add_coe_iff]
    refine le_iInf fun i ↦ le_iInf fun hi ↦ ?_
    rw [← eReal_le_add_coe_iff]
    exact (iInf₂_le i hi).trans (h i hi).2

/-- Real absolute difference `|a - b| ≤ ε` implies `ERealClose ε (a : EReal) (b : EReal)`. -/
theorem eRealClose_coe_of_abs_sub_le {ε a b : ℝ} (h : |a - b| ≤ ε) :
    ERealClose ε (a : EReal) (b : EReal) := by
  rw [abs_sub_le_iff] at h
  rw [eRealClose_iff, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
    EReal.coe_le_coe_iff]
  exact ⟨by linarith, by linarith⟩

/-- If `a` and `b` are `ERealClose ε` and `(ε : EReal) < a`, then `0 < b`. -/
theorem pos_of_eRealClose_of_lt {ε : ℝ} {a b : EReal}
    (hclose : ERealClose ε a b) (hlt : (ε : EReal) < a) : 0 < b := by
  have h1 : (ε : EReal) < b + (ε : EReal) := lt_of_lt_of_le hlt hclose.1
  induction b with
  | bot => simp at h1
  | coe rb =>
    rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at h1
    rw [← EReal.coe_zero, EReal.coe_lt_coe_iff]
    linarith
  | top => simp

/-- **Quantitative Stability under Secondary-Signal Perturbations**:
if two traces differ by at most `ε ≥ 0` on every secondary signal, then their SSTL quantitative
satisfaction scores differ by at most `ε`. -/
theorem quantSat_eRealClose_of_secondary_close [Fintype L] (G : WeightedSpace L)
    (interp : α → D → ℝ) (x₁ x₂ : ℝ → L → D) {ε : ℝ} (hε : 0 ≤ ε)
    (hclose : ∀ a t ℓ, |interp a (x₁ t ℓ) - interp a (x₂ t ℓ)| ≤ ε) (φ : Formula α) :
    ∀ t ℓ, ERealClose ε (quantSat G interp x₁ t ℓ φ) (quantSat G interp x₂ t ℓ φ) := by
  induction φ with
  | atom a =>
    intro t ℓ
    exact eRealClose_coe_of_abs_sub_le (hclose a t ℓ)
  | top =>
    intro t ℓ
    exact ERealClose.refl hε ⊤
  | neg φ ih =>
    intro t ℓ
    exact (ih t ℓ).neg
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t ℓ
    exact (ih₁ t ℓ).min (ih₂ t ℓ)
  | untilOp t₁ t₂ φ₁ φ₂ ih₁ ih₂ =>
    intro t ℓ
    refine ERealClose.biSup fun t' _ ↦ ?_
    exact (ih₂ t' ℓ).min (ERealClose.biInf fun t'' _ ↦ ih₁ t'' ℓ)
  | somewhere d₁ d₂ φ ih =>
    intro t ℓ
    exact ERealClose.biSup fun ℓ' _ ↦ ih t ℓ'
  | surrounded d₁ d₂ φ₁ φ₂ ih₁ ih₂ =>
    intro t ℓ
    refine ERealClose.iSupP fun A _ ↦ ?_
    exact (ERealClose.biInf fun ℓ' _ ↦ ih₁ t ℓ').min
      (ERealClose.biInf fun ℓ'' _ ↦ ih₂ t ℓ'')

/-- Supremum distance between two traces measured in secondary-signal space (clamped at `0`). -/
@[expose] noncomputable def secondarySupDist (interp : α → D → ℝ) (x₁ x₂ : ℝ → L → D) : EReal :=
  max 0 (⨆ (a : α) (t : ℝ) (ℓ : L), ((|interp a (x₁ t ℓ) - interp a (x₂ t ℓ)| : ℝ) : EReal))

/-- Supremum distance between two traces measured in primary-signal space (clamped at `0`). -/
@[expose] noncomputable def primarySupDist [PseudoMetricSpace D] (x₁ x₂ : ℝ → L → D) : EReal :=
  max 0 (⨆ (t : ℝ) (ℓ : L), ((dist (x₁ t ℓ) (x₂ t ℓ) : ℝ) : EReal))

lemma secondarySupDist_def (interp : α → D → ℝ) (x₁ x₂ : ℝ → L → D) :
    secondarySupDist interp x₁ x₂ =
      max 0 (⨆ (a : α) (t : ℝ) (ℓ : L),
        ((|interp a (x₁ t ℓ) - interp a (x₂ t ℓ)| : ℝ) : EReal)) := rfl

lemma primarySupDist_def [PseudoMetricSpace D] (x₁ x₂ : ℝ → L → D) :
    primarySupDist x₁ x₂ =
      max 0 (⨆ (t : ℝ) (ℓ : L), ((dist (x₁ t ℓ) (x₂ t ℓ) : ℝ) : EReal)) := rfl

private lemma exists_nonneg_real_eq_of_nonneg_of_lt_top {z : EReal} (hz0 : 0 ≤ z) (hztop : z < ⊤) :
    ∃ r : ℝ, 0 ≤ r ∧ z = (r : EReal) := by
  induction z with
  | bot => exact absurd hz0 (not_le_of_gt EReal.bot_lt_zero)
  | coe r =>
    refine ⟨r, ?_, rfl⟩
    simpa [← EReal.coe_zero, EReal.coe_le_coe_iff] using hz0
  | top => exact absurd hztop (lt_irrefl ⊤)

/-- Secondary-signal perturbation correctness:
if the uniform secondary-signal distance between `x₁` and `x₂` is strictly less than
`quantSat G interp x₁ t ℓ φ`, then `boolSat G interp x₂ t ℓ φ` holds. -/
theorem boolSat_of_secondarySupDist_lt_quantSat [Fintype L] (G : WeightedSpace L)
    (interp : α → D → ℝ) (x₁ x₂ : ℝ → L → D) {t : ℝ} {ℓ : L} {φ : Formula α}
    (hlt : secondarySupDist interp x₁ x₂ < quantSat G interp x₁ t ℓ φ) :
    boolSat G interp x₂ t ℓ φ := by
  have h0 : 0 ≤ secondarySupDist interp x₁ x₂ := le_max_left _ _
  have htop : secondarySupDist interp x₁ x₂ < ⊤ := lt_of_lt_of_le hlt le_top
  obtain ⟨r, hr0, hr_eq⟩ := exists_nonneg_real_eq_of_nonneg_of_lt_top h0 htop
  have hclose : ∀ a t' ℓ', |interp a (x₁ t' ℓ') - interp a (x₂ t' ℓ')| ≤ r := by
    intro a t' ℓ'
    have hle : ((|interp a (x₁ t' ℓ') - interp a (x₂ t' ℓ')| : ℝ) : EReal) ≤
        secondarySupDist interp x₁ x₂ := by
      refine le_max_of_le_right ?_
      exact le_iSup_of_le a (le_iSup_of_le t' (le_iSup (fun ℓ' ↦
        ((|interp a (x₁ t' ℓ') - interp a (x₂ t' ℓ')| : ℝ) : EReal)) ℓ'))
    rw [hr_eq, EReal.coe_le_coe_iff] at hle
    exact hle
  have hclose_q := quantSat_eRealClose_of_secondary_close G interp x₁ x₂ hr0 hclose φ t ℓ
  rw [hr_eq] at hlt
  exact quantSat_pos_implies_boolSat G interp x₂ (pos_of_eRealClose_of_lt hclose_q hlt)

/-- Primary-signal perturbation correctness under 1-Lipschitz predicates:
when every atomic predicate map `interp a` is 1-Lipschitz, uniform primary-signal closeness
strictly below `quantSat G interp x₁ t ℓ φ` implies `boolSat G interp x₂ t ℓ φ`. -/
theorem boolSat_of_primarySupDist_lt_quantSat [Fintype L] [PseudoMetricSpace D]
    (G : WeightedSpace L) (interp : α → D → ℝ) (x₁ x₂ : ℝ → L → D)
    (hlip : ∀ a, LipschitzWith 1 (interp a)) {t : ℝ} {ℓ : L} {φ : Formula α}
    (hlt : primarySupDist x₁ x₂ < quantSat G interp x₁ t ℓ φ) :
    boolSat G interp x₂ t ℓ φ := by
  refine boolSat_of_secondarySupDist_lt_quantSat G interp x₁ x₂ (lt_of_le_of_lt ?_ hlt)
  refine max_le (le_max_left _ _) ?_
  refine iSup_le fun a ↦ iSup_le fun t' ↦ iSup_le fun ℓ' ↦ ?_
  refine le_max_of_le_right ?_
  refine le_iSup_of_le t' (le_iSup_of_le ℓ' ?_)
  rw [EReal.coe_le_coe_iff]
  have h := hlip a (x₁ t' ℓ') (x₂ t' ℓ')
  rw [ENNReal.coe_one, one_mul, edist_dist, edist_dist] at h
  have hle := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp h
  simpa [Real.dist_eq] using hle

/-- **Lipschitz Continuity Preservation**: if all secondary signals `t ↦ interp a (x t ℓ)` are
`M`-Lipschitz on `ℝ` (`0 ≤ M`), then `t ↦ quantSat G interp x t ℓ φ` is `M`-Lipschitz in
`ERealClose` for every SSTL formula `φ`. -/
theorem quantSat_eRealClose_of_lipschitz [Fintype L] (G : WeightedSpace L)
    (interp : α → D → ℝ) (x : ℝ → L → D) {M : ℝ} (hM : 0 ≤ M)
    (hlip : ∀ a ℓ t₁ t₂, |interp a (x t₁ ℓ) - interp a (x t₂ ℓ)| ≤ M * |t₁ - t₂|)
    (φ : Formula α) :
    ∀ t₁ t₂ ℓ,
      ERealClose (M * |t₁ - t₂|) (quantSat G interp x t₁ ℓ φ) (quantSat G interp x t₂ ℓ φ) := by
  induction φ with
  | atom a =>
    intro t₁ t₂ ℓ
    exact eRealClose_coe_of_abs_sub_le (hlip a ℓ t₁ t₂)
  | top =>
    intro t₁ t₂ ℓ
    exact ERealClose.refl (mul_nonneg hM (abs_nonneg _)) ⊤
  | neg φ ih =>
    intro t₁ t₂ ℓ
    exact (ih t₁ t₂ ℓ).neg
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t₁ t₂ ℓ
    exact (ih₁ t₁ t₂ ℓ).min (ih₂ t₁ t₂ ℓ)
  | untilOp a b φ₁ φ₂ ih₁ ih₂ =>
    intro t₁ t₂ ℓ
    have hshift : ∀ u₁ u₂ : ℝ,
        ⨆ t' ∈ Set.Icc (u₁ + a) (u₁ + b),
          min (quantSat G interp x t' ℓ φ₂)
            (⨅ t'' ∈ Set.Icc u₁ t', quantSat G interp x t'' ℓ φ₁) ≤
        (⨆ s' ∈ Set.Icc (u₂ + a) (u₂ + b),
          min (quantSat G interp x s' ℓ φ₂)
            (⨅ s'' ∈ Set.Icc u₂ s', quantSat G interp x s'' ℓ φ₁)) +
          ((M * |u₁ - u₂| : ℝ) : EReal) := by
      intro u₁ u₂
      refine iSup₂_le fun t' ht' ↦ ?_
      let s' : ℝ := t' + (u₂ - u₁)
      have hs' : s' ∈ Set.Icc (u₂ + a) (u₂ + b) := ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have hdist : |t' - s'| = |u₁ - u₂| := by
        simp only [s']
        ring_nf
      have hmin : min (quantSat G interp x t' ℓ φ₂)
          (⨅ t'' ∈ Set.Icc u₁ t', quantSat G interp x t'' ℓ φ₁) ≤
          min (quantSat G interp x s' ℓ φ₂)
            (⨅ s'' ∈ Set.Icc u₂ s', quantSat G interp x s'' ℓ φ₁) +
            ((M * |u₁ - u₂| : ℝ) : EReal) := by
        rcases le_total (quantSat G interp x s' ℓ φ₂)
            (⨅ s'' ∈ Set.Icc u₂ s', quantSat G interp x s'' ℓ φ₁) with hle | hle
        · rw [min_eq_left hle]
          have h2 := (ih₂ t' s' ℓ).1
          rw [hdist] at h2
          exact (min_le_left _ _).trans h2
        · rw [min_eq_right hle]
          refine (min_le_right _ _).trans ?_
          rw [eReal_le_add_coe_iff]
          refine le_iInf fun s'' ↦ le_iInf fun hs'' ↦ ?_
          let t'' : ℝ := s'' - (u₂ - u₁)
          have ht'' : t'' ∈ Set.Icc u₁ t' := ⟨by linarith [hs''.1], by linarith [hs''.2]⟩
          have hdist'' : |t'' - s''| = |u₁ - u₂| := by
            simp only [t'']
            ring_nf
          have h1 := (ih₁ t'' s'' ℓ).1
          rw [hdist''] at h1
          rw [← eReal_le_add_coe_iff]
          exact (iInf₂_le t'' ht'').trans h1
      exact hmin.trans (add_le_add_left (le_iSup₂ (f := fun s' _ ↦
        min (quantSat G interp x s' ℓ φ₂)
          (⨅ s'' ∈ Set.Icc u₂ s', quantSat G interp x s'' ℓ φ₁)) s' hs') _)
    refine ⟨hshift t₁ t₂, ?_⟩
    simpa [abs_sub_comm] using hshift t₂ t₁
  | somewhere d₁ d₂ φ ih =>
    intro t₁ t₂ ℓ
    exact ERealClose.biSup fun ℓ' _ ↦ ih t₁ t₂ ℓ'
  | surrounded d₁ d₂ φ₁ φ₂ ih₁ ih₂ =>
    intro t₁ t₂ ℓ
    refine ERealClose.iSupP fun A _ ↦ ?_
    exact (ERealClose.biInf fun ℓ' _ ↦ ih₁ t₁ t₂ ℓ').min
      (ERealClose.biInf fun ℓ'' _ ↦ ih₂ t₁ t₂ ℓ'')

end StabilityAndCorrectness

end Papers.arxiv_1706_09334

