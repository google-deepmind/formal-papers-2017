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

public import Papers.arxiv_1706_09334.Semantics
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith

/-!
# Quantitative Monitoring Algorithms for SSTL

Formalizes the discretized quantitative monitor and the iterative spatial fixed-point algorithm
for the bounded surrounded operator (`arXiv:1706.09334v4`, Section 4.2 and Appendix A.2), including
the time-discretization error bound (Proposition 4.3), the fixed-point iteration `chi`
(Definition 4.4), invariance and maximality lemmas (Lemmas A.1–A.2), finite stabilization and
convergence (Theorem 4.5), exactness of the distance-truncated initialization (Corollary 4.6), and
the sharp vertex-count iteration bound `Fintype.card L - 1` repairing Proposition 4.7.

## Main declarations

- `Papers.arxiv_1706_09334.quantMonitor`: time-grid-discretized quantitative monitor with step `h`.
- `Papers.arxiv_1706_09334.quantMonitor_error`: Proposition 4.3, bounding the error between
  `quantSat` and `quantMonitor` by `φ.untilCount * M * h` for Lipschitz secondary signals and
  grid-aligned formulas.
- `Papers.arxiv_1706_09334.chi`: iterative fixed-point operator $\mathcal{X}(i, \ell)$
  (Definition 4.4).
- `Papers.arxiv_1706_09334.surroundVal`: target spatial surrounded score $s(\ell)$ (Theorem 4.5).
- `Papers.arxiv_1706_09334.chi_eq_of_forall_succ_eq`,
  `Papers.arxiv_1706_09334.surroundVal_le_of_mem`: Lemma A.1 and Lemma A.2.
- `Papers.arxiv_1706_09334.chi_eq_surroundVal_of_ge`: repaired Proposition 4.7, proving
  `chi G s₁ s₂ i ℓ = surroundVal G s₁ s₂ ℓ` for all `i ≥ Fintype.card L - 1`.
- `Papers.arxiv_1706_09334.chi_fixedpoint`: Theorem 4.5, finite stabilization and convergence of
  `chi G s₁ s₂ i ℓ` to `surroundVal G s₁ s₂ ℓ`.
- `Papers.arxiv_1706_09334.quantSat_surrounded_eq_surroundVal`: Corollary 4.6, identifying
  `quantSat` for `surrounded` with `surroundVal` on distance-masked signals.
- `Papers.arxiv_1706_09334.chi_pathGraph_sharp`: sharpness witness on a path graph showing
  `Fintype.card L - 1` cannot be lowered in general.

## Source correspondence

- `algo.tex`, Section 4.2 (Proposition 4.3) and `appendix.tex`: `quantMonitor`,
  `quantMonitor_error`.
- `algo.tex`, Section 4.2 (Definition 4.4): `chi`.
- `appendix.tex`, Section A.2 (Lemma A.1, Lemma A.2): `chi_eq_of_forall_succ_eq`,
  `surroundVal_le_of_mem`.
- `algo.tex`, Section 4.2 (Theorem 4.5, Corollary 4.6): `chi_fixedpoint`,
  `quantSat_surrounded_eq_surroundVal`.
- `algo.tex`, Section 4.2 (Proposition 4.7): repaired as `chi_eq_surroundVal_of_ge` and
  `chi_pathGraph_sharp`.

## Formalization notes

Proposition 4.7 (`algo.tex`, Section 4.2; `appendix.tex`, Section A.2) claims convergence in
$d_G + 1$ iterations where $d_G$ is the graph diameter; see `Errata.lean` for counterexamples and
`chi_eq_surroundVal_of_ge` for the sharp bound `Fintype.card L - 1`.
-/

public section

namespace Papers.arxiv_1706_09334

section DiscretizedMonitor

variable {L α D : Type*}

/-- Discretized quantitative monitor with time step `h`, replacing continuous temporal `untilOp`
quantification by discrete grid points `t + k * h`. -/
@[expose] noncomputable def quantMonitor [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h : ℝ) (t : ℝ) (ℓ : L) : Formula α → EReal
  | .atom a => (interp a (x t ℓ) : EReal)
  | .top => ⊤
  | .neg φ => - quantMonitor G interp x h t ℓ φ
  | .and φ₁ φ₂ => min (quantMonitor G interp x h t ℓ φ₁) (quantMonitor G interp x h t ℓ φ₂)
  | .untilOp t₁ t₂ φ₁ φ₂ =>
      ⨆ (k' : ℕ) (_ : t₁ ≤ (k' : ℝ) * h ∧ (k' : ℝ) * h ≤ t₂),
        min (quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂)
          (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁)
  | .somewhere d₁ d₂ φ =>
      ⨆ ℓ' ∈ G.distBandFinset ℓ d₁ d₂, quantMonitor G interp x h t ℓ' φ
  | .surrounded d₁ d₂ φ₁ φ₂ =>
      ⨆ (A : Finset L)
        (_ : (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
          G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂),
        min (⨅ ℓ' ∈ A, quantMonitor G interp x h t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantMonitor G interp x h t ℓ'' φ₂)

@[simp]
lemma quantMonitor_atom [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) (a : α) :
    quantMonitor G interp x h t ℓ (.atom a) = (interp a (x t ℓ) : EReal) := rfl

@[simp]
lemma quantMonitor_top [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) :
    quantMonitor G interp x h t ℓ .top = ⊤ := rfl

@[simp]
lemma quantMonitor_neg [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) (φ : Formula α) :
    quantMonitor G interp x h t ℓ (.neg φ) = - quantMonitor G interp x h t ℓ φ := rfl

@[simp]
lemma quantMonitor_and [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) (φ₁ φ₂ : Formula α) :
    quantMonitor G interp x h t ℓ (.and φ₁ φ₂) =
      min (quantMonitor G interp x h t ℓ φ₁) (quantMonitor G interp x h t ℓ φ₂) := rfl

@[simp]
lemma quantMonitor_untilOp [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) (t₁ t₂ : ℝ) (φ₁ φ₂ : Formula α) :
    quantMonitor G interp x h t ℓ (.untilOp t₁ t₂ φ₁ φ₂) =
      ⨆ (k' : ℕ) (_ : t₁ ≤ (k' : ℝ) * h ∧ (k' : ℝ) * h ≤ t₂),
        min (quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂)
          (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) := rfl

@[simp]
lemma quantMonitor_somewhere [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ : Formula α) :
    quantMonitor G interp x h t ℓ (.somewhere d₁ d₂ φ) =
      ⨆ ℓ' ∈ G.distBandFinset ℓ d₁ d₂, quantMonitor G interp x h t ℓ' φ := rfl

@[simp]
lemma quantMonitor_surrounded [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (h t : ℝ) (ℓ : L) (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α) :
    quantMonitor G interp x h t ℓ (.surrounded d₁ d₂ φ₁ φ₂) =
      ⨆ (A : Finset L)
        (_ : (A : Set L) ⊆ G.distBand ℓ 0 d₂ ∧ ℓ ∈ A ∧
          G.externalBoundary (A : Set L) ⊆ G.distBand ℓ d₁ d₂),
        min (⨅ ℓ' ∈ A, quantMonitor G interp x h t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset A, quantMonitor G interp x h t ℓ'' φ₂) := rfl

private lemma exists_nat_mul_abs_sub_le_half {h : ℝ} (hh : 0 < h) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂)
    {u : ℝ} (hu1 : (k₁ : ℝ) * h ≤ u) (hu2 : u ≤ (k₂ : ℝ) * h) :
    ∃ k : ℕ, k₁ ≤ k ∧ k ≤ k₂ ∧ |u - (k : ℝ) * h| ≤ h / 2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  induction d generalizing u with
  | zero =>
    refine ⟨k₁, le_rfl, le_rfl, ?_⟩
    have heq : u = (k₁ : ℝ) * h := le_antisymm (by simpa using hu2) hu1
    rw [heq, sub_self, abs_zero]
    linarith
  | succ d ih =>
    by_cases hle : u ≤ ((k₁ + d : ℕ) : ℝ) * h
    · obtain ⟨k, hk1, hk2, hdist⟩ := ih hu1 (Nat.le_add_right k₁ d) hle
      exact ⟨k, hk1, hk2.trans (Nat.le_succ _), hdist⟩
    · push Not at hle
      push_cast at hle hu2
      by_cases hhalf : u - (k₁ + d : ℝ) * h ≤ h / 2
      · refine ⟨k₁ + d, Nat.le_add_right k₁ d, Nat.le_succ _, ?_⟩
        rw [Nat.cast_add, abs_of_nonneg (by linarith)]
        exact hhalf
      · push Not at hhalf
        refine ⟨k₁ + (d + 1), Nat.le_add_right k₁ (d + 1), le_rfl, ?_⟩
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, abs_of_nonpos (by linarith)]
        linarith

private lemma eReal_le_add_coe_iff_qm {x y : EReal} {ε : ℝ} :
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

/-- Time-discretization error bound for quantitative monitoring:
for step `h > 0`, `M`-Lipschitz secondary signals (`0 ≤ M`), and any `h`-grid-aligned formula
`φ`, the quantitative semantics `quantSat` and discretized monitor `quantMonitor` differ at every
`(t, ℓ)` by at most `φ.untilCount * M * h` in `ERealClose`. -/
theorem quantMonitor_error [Fintype L] (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) {h M : ℝ} (hh : 0 < h) (hM : 0 ≤ M)
    (hlip : ∀ a ℓ t₁ t₂, |interp a (x t₁ ℓ) - interp a (x t₂ ℓ)| ≤ M * |t₁ - t₂|)
    {φ : Formula α} (hgrid : φ.GridAligned h) :
    ∀ t ℓ,
      ERealClose ((φ.untilCount : ℝ) * M * h)
        (quantSat G interp x t ℓ φ) (quantMonitor G interp x h t ℓ φ) := by
  induction φ with
  | atom a =>
    intro t ℓ
    simp only [Formula.untilCount_atom, Nat.cast_zero, zero_mul, quantSat_atom, quantMonitor_atom]
    exact ERealClose.refl le_rfl _
  | top =>
    intro t ℓ
    simp only [Formula.untilCount_top, Nat.cast_zero, zero_mul, quantSat_top, quantMonitor_top]
    exact ERealClose.refl le_rfl _
  | neg φ ih =>
    intro t ℓ
    rw [Formula.gridAligned_neg_iff] at hgrid
    simp only [Formula.untilCount_neg, quantSat_neg, quantMonitor_neg]
    exact (ih hgrid t ℓ).neg
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro t ℓ
    rw [Formula.gridAligned_and_iff] at hgrid
    simp only [Formula.untilCount_and, Nat.cast_add, quantSat_and, quantMonitor_and]
    have hMh : 0 ≤ M * h := mul_nonneg hM hh.le
    have h1 : ((φ₁.untilCount : ℝ) * M * h) ≤
        ((φ₁.untilCount + φ₂.untilCount : ℝ) * M * h) := by
      have hle : (φ₁.untilCount : ℝ) ≤ φ₁.untilCount + φ₂.untilCount :=
        le_add_of_nonneg_right (Nat.cast_nonneg _)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle hMh
    have h2 : ((φ₂.untilCount : ℝ) * M * h) ≤
        ((φ₁.untilCount + φ₂.untilCount : ℝ) * M * h) := by
      have hle : (φ₂.untilCount : ℝ) ≤ φ₁.untilCount + φ₂.untilCount :=
        le_add_of_nonneg_left (Nat.cast_nonneg _)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle hMh
    exact ((ih₁ hgrid.1 t ℓ).mono h1).min ((ih₂ hgrid.2 t ℓ).mono h2)
  | untilOp t₁ t₂ φ₁ φ₂ ih₁ ih₂ =>
    intro t ℓ
    rw [Formula.gridAligned_untilOp_iff] at hgrid
    rcases hgrid with ⟨⟨k₁, k₂, hk, ht₁, ht₂⟩, hg₁, hg₂⟩
    have hih₁ := ih₁ hg₁
    have hih₂ := ih₂ hg₂
    have hlip₁ := quantSat_eRealClose_of_lipschitz G interp x hM hlip φ₁
    have hlip₂ := quantSat_eRealClose_of_lipschitz G interp x hM hlip φ₂
    let ε₁ : ℝ := (φ₁.untilCount : ℝ) * M * h
    let ε₂ : ℝ := (φ₂.untilCount : ℝ) * M * h
    let ε : ℝ := ((φ₁.untilCount + φ₂.untilCount + 1 : ℕ) : ℝ) * M * h
    have hMh : 0 ≤ M * h := mul_nonneg hM hh.le
    have hbound1 : M * (h / 2) + ε₁ ≤ ε := by
      have hle : (1 / 2 : ℝ) + φ₁.untilCount ≤ (φ₁.untilCount + φ₂.untilCount + 1 : ℕ) := by
        push_cast
        linarith [show (0 : ℝ) ≤ φ₂.untilCount from Nat.cast_nonneg _]
      calc
        M * (h / 2) + ε₁ = ((1 / 2 : ℝ) + φ₁.untilCount) * (M * h) := by
          simp only [ε₁]; ring
        _ ≤ ((φ₁.untilCount + φ₂.untilCount + 1 : ℕ) : ℝ) * (M * h) :=
          mul_le_mul_of_nonneg_right hle hMh
        _ = ε := by simp only [ε]; ring
    have hbound2 : M * (h / 2) + ε₂ ≤ ε := by
      have hle : (1 / 2 : ℝ) + φ₂.untilCount ≤ (φ₁.untilCount + φ₂.untilCount + 1 : ℕ) := by
        push_cast
        linarith [show (0 : ℝ) ≤ φ₁.untilCount from Nat.cast_nonneg _]
      calc
        M * (h / 2) + ε₂ = ((1 / 2 : ℝ) + φ₂.untilCount) * (M * h) := by
          simp only [ε₂]; ring
        _ ≤ ((φ₁.untilCount + φ₂.untilCount + 1 : ℕ) : ℝ) * (M * h) :=
          mul_le_mul_of_nonneg_right hle hMh
        _ = ε := by simp only [ε]; ring
    have hbound10 : ε₁ ≤ ε := by
      have : 0 ≤ M * (h / 2) := by positivity
      linarith
    have hbound20 : ε₂ ≤ ε := by
      have : 0 ≤ M * (h / 2) := by positivity
      linarith
    simp only [Formula.untilCount_untilOp, quantSat_untilOp, quantMonitor_untilOp]
    refine ⟨?_, ?_⟩
    · refine iSup₂_le fun t' ht' ↦ ?_
      obtain ⟨k', hk1', hk2', hdist'⟩ :=
        exists_nat_mul_abs_sub_le_half hh hk (u := t' - t)
          (by linarith [ht'.1, ht₁]) (by linarith [ht'.2, ht₂])
      have hk'_range : t₁ ≤ (k' : ℝ) * h ∧ (k' : ℝ) * h ≤ t₂ := by
        rw [ht₁, ht₂]
        exact ⟨mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk1') hh.le,
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk2') hh.le⟩
      have hsub1 : (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁) ≤
          (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) + (ε : EReal) := by
        rw [eReal_le_add_coe_iff_qm]
        refine le_iInf fun k'' ↦ le_iInf fun hk'' ↦ ?_
        rw [← eReal_le_add_coe_iff_qm]
        by_cases hle : (k'' : ℝ) * h ≤ t' - t
        · have ht'' : t + (k'' : ℝ) * h ∈ Set.Icc t t' :=
            ⟨by have : (0 : ℝ) ≤ (k'' : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
                linarith, by linarith⟩
          exact (iInf₂_le (t + (k'' : ℝ) * h) ht'').trans
            ((hih₁ (t + (k'' : ℝ) * h) ℓ).mono hbound10).1
        · push Not at hle
          have hk''_le : (k'' : ℝ) * h ≤ (k' : ℝ) * h :=
            mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hk'') hh.le
          have hgap : |t' - (t + (k'' : ℝ) * h)| ≤ h / 2 := by
            have hle_k' : (k' : ℝ) * h - (t' - t) ≤ h / 2 :=
              (le_abs_self _).trans (by simpa [abs_sub_comm] using hdist')
            rw [abs_of_nonpos (by linarith)]
            linarith
          have ht'_mem : t' ∈ Set.Icc t t' :=
            ⟨by have : (0 : ℝ) ≤ (k₁ : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh.le
                linarith [ht'.1, ht₁], le_rfl⟩
          have hstep_lip := (hlip₁ t' (t + (k'' : ℝ) * h) ℓ).mono
            (mul_le_mul_of_nonneg_left hgap hM)
          have hcomb := hstep_lip.trans (hih₁ (t + (k'' : ℝ) * h) ℓ)
          exact (iInf₂_le t' ht'_mem).trans (hcomb.mono hbound1).1
      have hsub2 : quantSat G interp x t' ℓ φ₂ ≤
          quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂ + (ε : EReal) := by
        have hgap : |t' - (t + (k' : ℝ) * h)| ≤ h / 2 := by
          simpa [sub_sub] using hdist'
        have hstep_lip := (hlip₂ t' (t + (k' : ℝ) * h) ℓ).mono
          (mul_le_mul_of_nonneg_left hgap hM)
        exact ((hstep_lip.trans (hih₂ (t + (k' : ℝ) * h) ℓ)).mono hbound2).1
      have hmin : min (quantSat G interp x t' ℓ φ₂)
          (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁) ≤
          min (quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂)
            (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
              quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) + (ε : EReal) := by
        rcases le_total (quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂)
            (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
              quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) with hm | hm
        · rw [min_eq_left hm]
          exact (min_le_left _ _).trans hsub2
        · rw [min_eq_right hm]
          exact (min_le_right _ _).trans hsub1
      exact hmin.trans (add_le_add_left (le_iSup₂ (f := fun (k' : ℕ) _ ↦
        min (quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂)
          (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁)) k' hk'_range) _)
    · refine iSup₂_le fun k' hk' ↦ ?_
      have hk1' : k₁ ≤ k' := by
        rw [ht₁] at hk'
        exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ hh).mp hk'.1)
      have hk2' : k' ≤ k₂ := by
        rw [ht₂] at hk'
        exact Nat.cast_le.mp ((mul_le_mul_iff_left₀ hh).mp hk'.2)
      have ht'_mem : t + (k' : ℝ) * h ∈ Set.Icc (t + t₁) (t + t₂) :=
        ⟨by linarith [hk'.1], by linarith [hk'.2]⟩
      have hsub1 : (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
          quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) ≤
          (⨅ t'' ∈ Set.Icc t (t + (k' : ℝ) * h), quantSat G interp x t'' ℓ φ₁) +
            (ε : EReal) := by
        rw [eReal_le_add_coe_iff_qm]
        refine le_iInf fun t'' ↦ le_iInf fun ht'' ↦ ?_
        rw [← eReal_le_add_coe_iff_qm]
        obtain ⟨k'', _, hk''2, hdist''⟩ :=
          exists_nat_mul_abs_sub_le_half hh (Nat.zero_le k') (u := t'' - t)
            (by simp; linarith [ht''.1]) (by linarith [ht''.2])
        have hgap : |(t + (k'' : ℝ) * h) - t''| ≤ h / 2 := by
          rw [abs_sub_comm]
          simpa [sub_sub] using hdist''
        have hstep_lip := (hlip₁ (t + (k'' : ℝ) * h) t'' ℓ).mono
          (mul_le_mul_of_nonneg_left hgap hM)
        have hcomb := (hih₁ (t + (k'' : ℝ) * h) ℓ).symm.trans hstep_lip
        have hinf : (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) ≤
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁ :=
          iInf₂_le (f := fun (k'' : ℕ) _ ↦
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) k'' hk''2
        exact hinf.trans (hcomb.mono (by linarith [hbound1])).1
      have hsub2 : quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂ ≤
          quantSat G interp x (t + (k' : ℝ) * h) ℓ φ₂ + (ε : EReal) :=
        ((hih₂ (t + (k' : ℝ) * h) ℓ).symm.mono hbound20).1
      have hmin : min (quantMonitor G interp x h (t + (k' : ℝ) * h) ℓ φ₂)
          (⨅ (k'' : ℕ) (_ : k'' ≤ k'),
            quantMonitor G interp x h (t + (k'' : ℝ) * h) ℓ φ₁) ≤
          min (quantSat G interp x (t + (k' : ℝ) * h) ℓ φ₂)
            (⨅ t'' ∈ Set.Icc t (t + (k' : ℝ) * h), quantSat G interp x t'' ℓ φ₁) +
            (ε : EReal) := by
        rcases le_total (quantSat G interp x (t + (k' : ℝ) * h) ℓ φ₂)
            (⨅ t'' ∈ Set.Icc t (t + (k' : ℝ) * h), quantSat G interp x t'' ℓ φ₁)
            with hm | hm
        · rw [min_eq_left hm]
          exact (min_le_left _ _).trans hsub2
        · rw [min_eq_right hm]
          exact (min_le_right _ _).trans hsub1
      exact hmin.trans (add_le_add_left (le_iSup₂ (f := fun t' _ ↦
        min (quantSat G interp x t' ℓ φ₂)
          (⨅ t'' ∈ Set.Icc t t', quantSat G interp x t'' ℓ φ₁))
        (t + (k' : ℝ) * h) ht'_mem) _)
  | somewhere d₁ d₂ φ ih =>
    intro t ℓ
    rw [Formula.gridAligned_somewhere_iff] at hgrid
    simp only [Formula.untilCount_somewhere, quantSat_somewhere, quantMonitor_somewhere]
    exact ERealClose.biSup fun ℓ' _ ↦ ih hgrid t ℓ'
  | surrounded d₁ d₂ φ₁ φ₂ ih₁ ih₂ =>
    intro t ℓ
    rw [Formula.gridAligned_surrounded_iff] at hgrid
    simp only [Formula.untilCount_surrounded, Nat.cast_add, quantSat_surrounded,
      quantMonitor_surrounded]
    have hMh : 0 ≤ M * h := mul_nonneg hM hh.le
    have h1 : ((φ₁.untilCount : ℝ) * M * h) ≤
        ((φ₁.untilCount + φ₂.untilCount : ℝ) * M * h) := by
      have hle : (φ₁.untilCount : ℝ) ≤ φ₁.untilCount + φ₂.untilCount :=
        le_add_of_nonneg_right (Nat.cast_nonneg _)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle hMh
    have h2 : ((φ₂.untilCount : ℝ) * M * h) ≤
        ((φ₁.untilCount + φ₂.untilCount : ℝ) * M * h) := by
      have hle : (φ₂.untilCount : ℝ) ≤ φ₁.untilCount + φ₂.untilCount :=
        le_add_of_nonneg_left (Nat.cast_nonneg _)
      simpa [mul_assoc] using mul_le_mul_of_nonneg_right hle hMh
    refine ERealClose.iSupP fun A _ ↦ ?_
    exact (ERealClose.biInf fun ℓ' _ ↦ (ih₁ hgrid.1 t ℓ').mono h1).min
      (ERealClose.biInf fun ℓ'' _ ↦ (ih₂ hgrid.2 t ℓ'').mono h2)

end DiscretizedMonitor

section QuantSurroundFixedPoint

variable {L : Type*}

/-- Iterative fixed-point operator $\mathcal{X}(i, \ell)$ for quantitative surrounded monitoring. -/
@[expose] noncomputable def chi (G : WeightedSpace L) (s₁ s₂ : L → EReal) : ℕ → L → EReal
  | 0, ℓ => s₁ ℓ
  | i + 1, ℓ =>
      min (chi G s₁ s₂ i ℓ)
        (⨅ (ℓ' : L) (_ : G.graph.Adj ℓ ℓ'), max (chi G s₁ s₂ i ℓ') (s₂ ℓ'))

@[simp]
lemma chi_zero (G : WeightedSpace L) (s₁ s₂ : L → EReal) (ℓ : L) :
    chi G s₁ s₂ 0 ℓ = s₁ ℓ := rfl

lemma chi_succ (G : WeightedSpace L) (s₁ s₂ : L → EReal) (i : ℕ) (ℓ : L) :
    chi G s₁ s₂ (i + 1) ℓ =
      min (chi G s₁ s₂ i ℓ)
        (⨅ (ℓ' : L) (_ : G.graph.Adj ℓ ℓ'), max (chi G s₁ s₂ i ℓ') (s₂ ℓ')) := rfl

/-- Target quantitative surrounded value $s(\ell)$ as the supremum over valid subsets containing
`ℓ`. -/
@[expose] noncomputable def surroundVal [Fintype L] (G : WeightedSpace L) (s₁ s₂ : L → EReal)
    (ℓ : L) : EReal :=
  ⨆ (A : Finset L) (_ : ℓ ∈ A),
    min (⨅ ℓ' ∈ A, s₁ ℓ') (⨅ ℓ'' ∈ G.externalBoundaryFinset A, s₂ ℓ'')

lemma surroundVal_def [Fintype L] (G : WeightedSpace L) (s₁ s₂ : L → EReal) (ℓ : L) :
    surroundVal G s₁ s₂ ℓ =
      ⨆ (A : Finset L) (_ : ℓ ∈ A),
        min (⨅ ℓ' ∈ A, s₁ ℓ') (⨅ ℓ'' ∈ G.externalBoundaryFinset A, s₂ ℓ'') := rfl

/-- `chi G s₁ s₂` is antitone in the iteration step `i`. -/
theorem chi_antitone_step (G : WeightedSpace L) (s₁ s₂ : L → EReal) (i : ℕ) (ℓ : L) :
    chi G s₁ s₂ (i + 1) ℓ ≤ chi G s₁ s₂ i ℓ := by
  rw [chi_succ]
  exact min_le_left _ _

/-- `chi G s₁ s₂` is antitone for `a ≤ b`. -/
theorem chi_antitone (G : WeightedSpace L) (s₁ s₂ : L → EReal) {a b : ℕ} (hab : a ≤ b) (ℓ : L) :
    chi G s₁ s₂ b ℓ ≤ chi G s₁ s₂ a ℓ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (chi_antitone_step G s₁ s₂ (a + d) ℓ).trans (ih (Nat.le_add_right a d))

/-- Fixed-point persistence for `chi`: if `chi G s₁ s₂ (k + 1) ℓ = chi G s₁ s₂ k ℓ` for
all `ℓ : L`, then `chi G s₁ s₂ i ℓ = chi G s₁ s₂ k ℓ` for all `i ≥ k` and all `ℓ : L`. -/
theorem chi_eq_of_forall_succ_eq (G : WeightedSpace L) (s₁ s₂ : L → EReal) {k : ℕ}
    (heq : ∀ ℓ, chi G s₁ s₂ (k + 1) ℓ = chi G s₁ s₂ k ℓ) :
    ∀ i ≥ k, ∀ ℓ, chi G s₁ s₂ i ℓ = chi G s₁ s₂ k ℓ := by
  intro i hi
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction d with
  | zero => intro ℓ; rfl
  | succ d ih =>
    intro ℓ
    cases d with
    | zero => exact heq ℓ
    | succ d' =>
      rw [← Nat.add_assoc, chi_succ]
      have h1 : ∀ ℓ', chi G s₁ s₂ (k + (d' + 1)) ℓ' = chi G s₁ s₂ k ℓ' :=
        ih (Nat.le_add_right k (d' + 1))
      simp_rw [h1]
      exact heq ℓ

/-- There exists a finite subset `A_ℓ` containing `ℓ` that achieves `surroundVal G s₁ s₂ ℓ`. -/
theorem exists_finset_eq_surroundVal [Fintype L] (G : WeightedSpace L) (s₁ s₂ : L → EReal)
    (ℓ : L) :
    ∃ A : Finset L, ℓ ∈ A ∧
      min (⨅ ℓ' ∈ A, s₁ ℓ') (⨅ ℓ'' ∈ G.externalBoundaryFinset A, s₂ ℓ'') =
        surroundVal G s₁ s₂ ℓ := by
  classical
  let f : Finset L → EReal := fun A ↦
    min (⨅ ℓ' ∈ A, s₁ ℓ') (⨅ ℓ'' ∈ G.externalBoundaryFinset A, s₂ ℓ'')
  let S : Finset (Finset L) := Finset.univ.filter (fun A ↦ ℓ ∈ A)
  have hSne : S.Nonempty :=
    ⟨{ℓ}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_singleton_self ℓ⟩⟩
  obtain ⟨A, hAS, hmax⟩ := Finset.exists_max_image S f hSne
  have hℓA : ℓ ∈ A := (Finset.mem_filter.mp hAS).2
  refine ⟨A, hℓA, le_antisymm ?_ ?_⟩
  · exact le_iSup₂ (f := fun A _ ↦ f A) A hℓA
  · refine iSup₂_le fun B hB ↦ hmax B (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩)

/-- Maximizer monotonicity: if `A` attains `surroundVal G s₁ s₂ ℓ` (with `ℓ ∈ A`),
then `surroundVal G s₁ s₂ ℓ ≤ surroundVal G s₁ s₂ ℓ'` for every `ℓ' ∈ A`. -/
theorem surroundVal_le_of_mem [Fintype L] (G : WeightedSpace L) (s₁ s₂ : L → EReal)
    {ℓ ℓ' : L} {A : Finset L}
    (hA : min (⨅ x ∈ A, s₁ x) (⨅ y ∈ G.externalBoundaryFinset A, s₂ y) = surroundVal G s₁ s₂ ℓ)
    (hℓ' : ℓ' ∈ A) :
    surroundVal G s₁ s₂ ℓ ≤ surroundVal G s₁ s₂ ℓ' := by
  rw [← hA, surroundVal_def]
  exact le_iSup₂ (f := fun B _ ↦
    min (⨅ x ∈ B, s₁ x) (⨅ y ∈ G.externalBoundaryFinset B, s₂ y)) A hℓ'

/-- `surroundVal G s₁ s₂ ℓ` is a lower bound for `chi G s₁ s₂ i ℓ` at every step `i`. -/
theorem surroundVal_le_chi [Fintype L] (G : WeightedSpace L) (s₁ s₂ : L → EReal) :
    ∀ i ℓ, surroundVal G s₁ s₂ ℓ ≤ chi G s₁ s₂ i ℓ
  | 0, ℓ => by
    obtain ⟨A, hℓA, hA⟩ := exists_finset_eq_surroundVal G s₁ s₂ ℓ
    rw [← hA, chi_zero]
    exact (min_le_left _ _).trans (iInf₂_le ℓ hℓA)
  | i + 1, ℓ => by
    obtain ⟨A, hℓA, hA⟩ := exists_finset_eq_surroundVal G s₁ s₂ ℓ
    rw [chi_succ]
    refine le_min (surroundVal_le_chi G s₁ s₂ i ℓ) ?_
    refine le_iInf fun ℓ' ↦ le_iInf fun hadj ↦ ?_
    by_cases hmem : ℓ' ∈ A
    · have h1 := surroundVal_le_of_mem G s₁ s₂ hA hmem
      have h2 := surroundVal_le_chi G s₁ s₂ i ℓ'
      exact (h1.trans h2).trans (le_max_left _ _)
    · have hB : ℓ' ∈ G.externalBoundaryFinset A :=
        (WeightedSpace.mem_externalBoundaryFinset G).mpr ⟨hmem, ℓ, hℓA, hadj⟩
      have h1 : surroundVal G s₁ s₂ ℓ ≤ s₂ ℓ' := by
        rw [← hA]
        exact (min_le_right _ _).trans (iInf₂_le ℓ' hB)
      exact h1.trans (le_max_right _ _)

private noncomputable def walkCost (G : WeightedSpace L) (s₁ s₂ : L → EReal) :
    ∀ {u v : L}, G.graph.Walk u v → EReal
  | u, _, .nil => s₁ u
  | _, _, .cons (v := w) _ q => max (walkCost G s₁ s₂ q) (s₂ w)

private lemma walkCost_eq_max_sup (G : WeightedSpace L) (s₁ s₂ : L → EReal) :
    ∀ {u v : L} (p : G.graph.Walk u v),
      walkCost G s₁ s₂ p = max (s₁ v) (⨆ x ∈ p.support.tail, s₂ x)
  | u, _, .nil => by simp [walkCost]
  | u, v, .cons (v := w) hadj q => by
    have ih := walkCost_eq_max_sup G s₁ s₂ q
    have hsupp : (SimpleGraph.Walk.cons hadj q).support.tail = q.support := rfl
    have hq_supp : q.support = w :: q.support.tail := by
      cases q with
      | nil => rfl
      | cons _ _ => rfl
    rw [walkCost, ih, hsupp, hq_supp]
    have hsup : (⨆ x ∈ ({x | x ∈ w :: q.support.tail} : Set L), s₂ x) =
        max (s₂ w) (⨆ x ∈ ({x | x ∈ q.support.tail} : Set L), s₂ x) := by
      apply le_antisymm
      · refine iSup₂_le fun x hx ↦ ?_
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact le_max_left _ _
        · exact (le_iSup₂ (f := fun x _ ↦ s₂ x) x hx').trans (le_max_right _ _)
      · refine max_le ?_ ?_
        · exact le_iSup₂ (f := fun x _ ↦ s₂ x) w List.mem_cons_self
        · refine iSup₂_le fun x hx ↦ ?_
          exact le_iSup₂ (f := fun x _ ↦ s₂ x) x (List.mem_cons_of_mem w hx)
    simp only [Set.mem_ofPred_eq] at hsup
    have hsup' : (⨆ x ∈ w :: q.support.tail, s₂ x) =
        max (s₂ w) (⨆ x ∈ q.support.tail, s₂ x) := by
      simpa using hsup
    rw [hsup']
    ac_rfl

private lemma chi_le_walkCost (G : WeightedSpace L) (s₁ s₂ : L → EReal) :
    ∀ (k : ℕ) {u v : L} (p : G.graph.Walk u v), p.length ≤ k →
      chi G s₁ s₂ k u ≤ walkCost G s₁ s₂ p
  | 0, u, v, p, hlen => by
    cases p with
    | nil => simp [walkCost]
    | cons _ _ => simp at hlen
  | k + 1, u, v, p, hlen => by
    cases p with
    | nil =>
      exact (chi_antitone_step G s₁ s₂ k u).trans
        (chi_le_walkCost G s₁ s₂ k .nil (Nat.zero_le k))
    | @cons _ w _ hadj q =>
      rw [SimpleGraph.Walk.length_cons, Nat.succ_le_succ_iff] at hlen
      have ih := chi_le_walkCost G s₁ s₂ k q hlen
      rw [chi_succ, walkCost]
      refine (min_le_right _ _).trans ?_
      refine (iInf₂_le w hadj).trans ?_
      exact max_le_max ih le_rfl

private lemma walkCost_bypass_le [DecidableEq L] (G : WeightedSpace L) (s₁ s₂ : L → EReal)
    {u v : L} (p : G.graph.Walk u v) :
    walkCost G s₁ s₂ p.bypass ≤ walkCost G s₁ s₂ p := by
  rw [walkCost_eq_max_sup, walkCost_eq_max_sup]
  refine max_le (le_max_left _ _) ?_
  refine (iSup₂_le fun x hx ↦ ?_).trans (le_max_right _ _)
  have hx_mem : x ∈ p.bypass.support := List.mem_of_mem_tail hx
  have hne : x ≠ u := by
    have hnd : p.bypass.support.Nodup := p.bypass_isPath.support_nodup
    have hsupp : p.bypass.support = u :: p.bypass.support.tail := by
      cases hp : p.bypass with
      | nil => simp [hp] at hx
      | cons _ _ => rfl
    rw [hsupp, List.nodup_cons] at hnd
    rintro rfl
    exact hnd.1 hx
  have hx_p : x ∈ p.support := SimpleGraph.Walk.support_bypass_subset_support p hx_mem
  have hp_supp : p.support = u :: p.support.tail := by
    cases p with
    | nil => rfl
    | cons _ _ => rfl
  rw [hp_supp] at hx_p
  have hx_tail : x ∈ p.support.tail := (List.mem_cons.mp hx_p).resolve_left hne
  exact le_iSup₂ (f := fun x _ ↦ s₂ x) x hx_tail

private lemma path_length_le_card_sub_one [Fintype L] {G : SimpleGraph L} {u v : L}
    {p : G.Walk u v} (hp : p.IsPath) :
    p.length ≤ Fintype.card L - 1 := by
  have hlen : p.support.length ≤ Fintype.card L := hp.support_nodup.length_le_card
  have hsupp : p.support.length = p.length + 1 := SimpleGraph.Walk.length_support p
  omega

/-- Sharp vertex-count convergence bound: for every finite weighted space `G`, signals
`s₁, s₂ : L → EReal`, iteration count `i ≥ Fintype.card L - 1`, and location `ℓ : L`,
`chi G s₁ s₂ i ℓ = surroundVal G s₁ s₂ ℓ`. -/
theorem chi_eq_surroundVal_of_ge [Fintype L] (G : WeightedSpace L) (s₁ s₂ : L → EReal)
    {i : ℕ} (hi : Fintype.card L - 1 ≤ i) (ℓ : L) :
    chi G s₁ s₂ i ℓ = surroundVal G s₁ s₂ ℓ := by
  classical
  refine le_antisymm ?_ (surroundVal_le_chi G s₁ s₂ i ℓ)
  refine (chi_antitone G s₁ s₂ hi ℓ).trans ?_
  let T := chi G s₁ s₂ (Fintype.card L - 1) ℓ
  by_cases hT : T = ⊥
  · rw [show chi G s₁ s₂ (Fintype.card L - 1) ℓ = T from rfl, hT]
    exact bot_le
  · have hwalk : ∀ {v : L} (p : G.graph.Walk ℓ v), T ≤ walkCost G s₁ s₂ p := by
      intro v p
      have hlen := path_length_le_card_sub_one (p.bypass_isPath)
      exact (chi_le_walkCost G s₁ s₂ (Fintype.card L - 1) p.bypass hlen).trans
        (walkCost_bypass_le G s₁ s₂ p)
    let A : Finset L := Finset.univ.filter (fun v ↦
      ∃ p : G.graph.Walk ℓ v, ∀ x ∈ p.support.tail, s₂ x < T)
    have hℓA : ℓ ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, .nil, fun x hx ↦ ?_⟩
      simp at hx
    have hs1 : ∀ v ∈ A, T ≤ s₁ v := by
      intro v hv
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hv).2
      have hTp := hwalk p
      rw [walkCost_eq_max_sup] at hTp
      rcases le_total (s₁ v) (⨆ x ∈ p.support.tail, s₂ x) with hle | hle
      · rw [max_eq_right hle] at hTp
        have hlt : (⨆ x ∈ p.support.tail, s₂ x) < T := by
          have hfin : ∀ l : List L, (∀ x ∈ l, s₂ x < T) → (⨆ x ∈ l, s₂ x) < T := by
            intro l hl
            induction l with
            | nil =>
              simpa [bot_lt_iff_ne_bot] using hT
            | cons a t ih =>
              have hcons : (⨆ x ∈ a :: t, s₂ x) = max (s₂ a) (⨆ x ∈ t, s₂ x) := by
                apply le_antisymm
                · refine iSup₂_le fun x hx ↦ ?_
                  rcases List.mem_cons.mp hx with rfl | hx'
                  · exact le_max_left _ _
                  · exact (le_iSup₂ (f := fun x _ ↦ s₂ x) x hx').trans (le_max_right _ _)
                · refine max_le (le_iSup₂ (f := fun x _ ↦ s₂ x) a List.mem_cons_self) ?_
                  exact iSup₂_le fun x hx ↦
                    le_iSup₂ (f := fun x _ ↦ s₂ x) x (List.mem_cons_of_mem a hx)
              rw [hcons, max_lt_iff]
              exact ⟨hl a List.mem_cons_self, ih fun x hx ↦ hl x (List.mem_cons_of_mem a hx)⟩
          exact hfin p.support.tail hp
        exact absurd (hTp.trans_lt hlt) (lt_irrefl T)
      · rw [max_eq_left hle] at hTp
        exact hTp
    have hs2 : ∀ y ∈ G.externalBoundaryFinset A, T ≤ s₂ y := by
      intro y hy
      rw [WeightedSpace.mem_externalBoundaryFinset] at hy
      rcases hy with ⟨hyA, v, hvA, hadj⟩
      obtain ⟨p, hp⟩ := (Finset.mem_filter.mp hvA).2
      by_contra hlt
      push Not at hlt
      apply hyA
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, p.concat hadj, fun x hx ↦ ?_⟩
      have hsupp : (p.concat hadj).support.tail = p.support.tail ++ [y] := by
        cases p with
        | nil => rfl
        | cons _ _ => simp [SimpleGraph.Walk.support_concat]
      rw [hsupp, List.mem_append, List.mem_singleton] at hx
      rcases hx with hx' | rfl
      · exact hp x hx'
      · exact hlt
    refine le_trans (le_min (le_iInf fun v ↦ le_iInf fun hv ↦ hs1 v hv)
      (le_iInf fun y ↦ le_iInf fun hy ↦ hs2 y hy)) ?_
    exact le_iSup₂ (f := fun B _ ↦
      min (⨅ v ∈ B, s₁ v) (⨅ y ∈ G.externalBoundaryFinset B, s₂ y)) A hℓA

/-- Finite stabilization and convergence of `chi`:
for any nonempty finite weighted space `G` and extended-real signals `s₁, s₂ : L → EReal`,
`chi G s₁ s₂ i ℓ` stabilizes at `surroundVal G s₁ s₂ ℓ` in finitely many steps (`∃ K > 0`) and
converges to `surroundVal G s₁ s₂ ℓ` as `i → ∞`. -/
theorem chi_fixedpoint [Fintype L] [Nonempty L] (G : WeightedSpace L) (s₁ s₂ : L → EReal) :
    (∃ K > 0, ∀ j ≥ K, ∀ ℓ, chi G s₁ s₂ j ℓ = surroundVal G s₁ s₂ ℓ) ∧
      ∀ ℓ, Filter.Tendsto (fun i ↦ chi G s₁ s₂ i ℓ) Filter.atTop
        (nhds (surroundVal G s₁ s₂ ℓ)) := by
  refine ⟨⟨Fintype.card L, Fintype.card_pos, fun j hj ℓ ↦ ?_⟩, fun ℓ ↦ ?_⟩
  · exact chi_eq_surroundVal_of_ge G s₁ s₂ (Nat.sub_le_of_le_add (hj.trans (Nat.le_succ _))) ℓ
  · refine tendsto_atTop_of_eventually_const (i₀ := Fintype.card L) fun j hj ↦ ?_
    exact chi_eq_surroundVal_of_ge G s₁ s₂ (Nat.sub_le_of_le_add (hj.trans (Nat.le_succ _))) ℓ

/-- Exactness of distance-truncated fixed-point monitoring:
evaluating `surroundVal` (and hence `chi ... (Fintype.card L - 1)`) on distance-masked signals
`s₁, s₂` centered at `ℓ₀` computes `quantSat` for `.surrounded d₁ d₂ φ₁ φ₂`. -/
theorem quantSat_surrounded_eq_surroundVal [Fintype L] {α D : Type*} (G : WeightedSpace L)
    (interp : α → D → ℝ) (x : ℝ → L → D) (t : ℝ) (ℓ₀ : L) (d₁ d₂ : ℝ)
    (φ₁ φ₂ : Formula α) :
    let s₁ : L → EReal := fun ℓ ↦
      by classical exact if ℓ ∈ G.distBand ℓ₀ 0 d₂ then quantSat G interp x t ℓ φ₁ else ⊥
    let s₂ : L → EReal := fun ℓ ↦
      by classical exact if ℓ ∈ G.distBand ℓ₀ d₁ d₂ then quantSat G interp x t ℓ φ₂ else ⊥
    quantSat G interp x t ℓ₀ (.surrounded d₁ d₂ φ₁ φ₂) = surroundVal G s₁ s₂ ℓ₀ ∧
      surroundVal G s₁ s₂ ℓ₀ = chi G s₁ s₂ (Fintype.card L - 1) ℓ₀ := by
  classical
  intro s₁ s₂
  have heq : quantSat G interp x t ℓ₀ (.surrounded d₁ d₂ φ₁ φ₂) = surroundVal G s₁ s₂ ℓ₀ := by
    rw [quantSat_surrounded, surroundVal_def]
    refine le_antisymm ?_ ?_
    · refine iSup₂_le fun A ⟨hsub1, hℓA, hsub2⟩ ↦ ?_
      refine le_trans ?_ (le_iSup₂ (f := fun B _ ↦
        min (⨅ ℓ' ∈ B, s₁ ℓ') (⨅ ℓ'' ∈ G.externalBoundaryFinset B, s₂ ℓ'')) A hℓA)
      refine min_le_min (le_iInf fun ℓ' ↦ le_iInf fun hℓ' ↦ ?_)
        (le_iInf fun ℓ'' ↦ le_iInf fun hℓ'' ↦ ?_)
      · simp only [s₁, hsub1 hℓ', ↓reduceIte]
        exact iInf₂_le ℓ' hℓ'
      · have hℓ''_set : ℓ'' ∈ G.externalBoundary (A : Set L) := by
          rw [← WeightedSpace.coe_externalBoundaryFinset]
          exact hℓ''
        simp only [s₂, hsub2 hℓ''_set, ↓reduceIte]
        exact iInf₂_le ℓ'' hℓ''
    · refine iSup₂_le fun A hℓA ↦ ?_
      by_cases hvalid : (A : Set L) ⊆ G.distBand ℓ₀ 0 d₂ ∧
          G.externalBoundary (A : Set L) ⊆ G.distBand ℓ₀ d₁ d₂
      · refine le_trans ?_ (le_iSup₂ (f := fun B _ ↦
          min (⨅ ℓ' ∈ B, quantSat G interp x t ℓ' φ₁)
            (⨅ ℓ'' ∈ G.externalBoundaryFinset B, quantSat G interp x t ℓ'' φ₂))
          A ⟨hvalid.1, hℓA, hvalid.2⟩)
        refine min_le_min (le_iInf fun ℓ' ↦ le_iInf fun hℓ' ↦ ?_)
          (le_iInf fun ℓ'' ↦ le_iInf fun hℓ'' ↦ ?_)
        · have h1 := iInf₂_le (f := fun ℓ' _ ↦ s₁ ℓ') ℓ' hℓ'
          simpa only [s₁, hvalid.1 hℓ', ↓reduceIte] using h1
        · have hℓ''_set : ℓ'' ∈ G.externalBoundary (A : Set L) := by
            rw [← WeightedSpace.coe_externalBoundaryFinset]
            exact hℓ''
          have h2 := iInf₂_le (f := fun ℓ'' _ ↦ s₂ ℓ'') ℓ'' hℓ''
          simpa only [s₂, hvalid.2 hℓ''_set, ↓reduceIte] using h2
      · rw [not_and_or] at hvalid
        rcases hvalid with hbad1 | hbad2
        · rw [Set.not_subset] at hbad1
          obtain ⟨ℓ', hℓ'A, hℓ'not⟩ := hbad1
          have hinf : (⨅ x' ∈ A, s₁ x') = ⊥ := by
            rw [eq_bot_iff]
            have h1 := iInf₂_le (f := fun x' _ ↦ s₁ x') ℓ' (Finset.mem_coe.mp hℓ'A)
            simpa only [s₁, hℓ'not, ↓reduceIte] using h1
          rw [hinf, min_bot_left]
          exact bot_le
        · rw [Set.not_subset] at hbad2
          obtain ⟨ℓ'', hℓ''B, hℓ''not⟩ := hbad2
          have hℓ''fin : ℓ'' ∈ G.externalBoundaryFinset A := by
            rw [← Finset.mem_coe, WeightedSpace.coe_externalBoundaryFinset]
            exact hℓ''B
          have hinf : (⨅ x'' ∈ G.externalBoundaryFinset A, s₂ x'') = ⊥ := by
            rw [eq_bot_iff]
            have h2 := iInf₂_le (f := fun x'' _ ↦ s₂ x'') ℓ'' hℓ''fin
            simpa only [s₂, hℓ''not, ↓reduceIte] using h2
          rw [hinf, min_bot_right]
          exact bot_le
  exact ⟨heq, (chi_eq_surroundVal_of_ge G s₁ s₂ le_rfl ℓ₀).symm⟩

/-- The canonical unit-weight path graph on `Fin n` (`i ~ j ↔ i + 1 = j ∨ j + 1 = i`). -/
@[expose] def pathWeightedSpace (n : ℕ) : WeightedSpace (Fin n) where
  graph :=
    { Adj := fun i j ↦ i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun _ h ↦ by omega⟩ }
  weight := fun _ _ ↦ 1
  posEdgeWeight := ⟨fun _ _ _ ↦ one_pos, fun _ _ ↦ rfl⟩

private lemma exists_pathWeightedSpace_walk (n m : ℕ) (hm : m ≤ n + 1) :
    ∃ p : (pathWeightedSpace (n + 2)).graph.Walk ⟨0, Nat.zero_lt_succ _⟩ ⟨m, by omega⟩,
      p.length = m := by
  induction m with
  | zero => exact ⟨.nil, rfl⟩
  | succ m ih =>
    obtain ⟨p, hp⟩ := ih (Nat.le_of_succ_le hm)
    have hadj : (pathWeightedSpace (n + 2)).graph.Adj ⟨m, by omega⟩ ⟨m + 1, by omega⟩ :=
      Or.inl rfl
    refine ⟨p.concat hadj, ?_⟩
    rw [SimpleGraph.Walk.length_concat, hp]

/-- **Sharpness of `Fintype.card L - 1`**: on `pathWeightedSpace (n + 2)`, setting `s₁` to `1`
everywhere except at the far endpoint `n + 1` (where `s₁ = 0`) and `s₂ ≡ 0` gives
`chi i 0 = 1` for all `i ≤ n`, whereas `surroundVal 0 = 0 = chi (n + 1) 0`. -/
theorem chi_pathGraph_sharp (n : ℕ) :
    let G := pathWeightedSpace (n + 2)
    let s₁ : Fin (n + 2) → EReal := fun k ↦ if k.1 = n + 1 then 0 else 1
    let s₂ : Fin (n + 2) → EReal := fun _ ↦ 0
    (∀ i ≤ n, ∀ k : Fin (n + 2), i + k.1 ≤ n → chi G s₁ s₂ i k = 1) ∧
      surroundVal G s₁ s₂ ⟨0, Nat.zero_lt_succ _⟩ = 0 := by
  intro G s₁ s₂
  have hchi : ∀ i ≤ n, ∀ k : Fin (n + 2), i + k.1 ≤ n → chi G s₁ s₂ i k = 1 := by
    intro i
    induction i with
    | zero =>
      intro _ k hk
      have hne : k.1 ≠ n + 1 := by omega
      simp [chi_zero, s₁, hne]
    | succ i ih =>
      intro hi k hk
      rw [chi_succ]
      have hleft : chi G s₁ s₂ i k = 1 := ih (Nat.le_of_succ_le hi) k (by omega)
      rw [hleft]
      have hright : (⨅ (ℓ' : Fin (n + 2)) (_ : G.graph.Adj k ℓ'),
          max (chi G s₁ s₂ i ℓ') (s₂ ℓ')) = 1 := by
        apply le_antisymm
        · have hadj : G.graph.Adj k ⟨k.1 + 1, by omega⟩ := Or.inl rfl
          refine (iInf₂_le (f := fun ℓ' _ ↦ max (chi G s₁ s₂ i ℓ') (s₂ ℓ'))
            ⟨k.1 + 1, by omega⟩ hadj).trans ?_
          have hnext : chi G s₁ s₂ i ⟨k.1 + 1, by omega⟩ = 1 :=
            ih (Nat.le_of_succ_le hi) ⟨k.1 + 1, by omega⟩ (by dsimp; omega)
          simp [hnext, s₂]
        · refine le_iInf fun ℓ' ↦ le_iInf fun hadj ↦ ?_
          have hk' : ℓ'.1 ≤ k.1 + 1 := by
            rcases hadj with h1 | h2 <;> omega
          have hℓ' : chi G s₁ s₂ i ℓ' = 1 := ih (Nat.le_of_succ_le hi) ℓ' (by omega)
          simp [hℓ', s₂]
      rw [hright, min_self]
  refine ⟨hchi, ?_⟩
  have heq := chi_eq_surroundVal_of_ge G s₁ s₂ (i := n + 1) (by simp) ⟨0, Nat.zero_lt_succ _⟩
  rw [← heq]
  have hle0 : chi G s₁ s₂ (n + 1) ⟨0, Nat.zero_lt_succ _⟩ ≤ 0 := by
    obtain ⟨p, hlen⟩ := exists_pathWeightedSpace_walk n (n + 1) le_rfl
    refine (chi_le_walkCost G s₁ s₂ (n + 1) p hlen.le).trans ?_
    rw [walkCost_eq_max_sup]
    refine max_le (by simp [s₁]) ?_
    exact iSup₂_le fun _ _ ↦ by simp [s₂]
  have hge0 : 0 ≤ chi G s₁ s₂ (n + 1) ⟨0, Nat.zero_lt_succ _⟩ := by
    rw [heq, surroundVal_def]
    refine le_iSup₂_of_le {⟨0, Nat.zero_lt_succ _⟩} (Finset.mem_singleton_self _) ?_
    refine le_min (le_iInf fun x ↦ le_iInf fun hx ↦ ?_) (le_iInf fun y ↦ le_iInf fun _ ↦ ?_)
    · rw [Finset.mem_singleton.mp hx]
      simp [s₁]
    · simp [s₂]
  exact le_antisymm hle0 hge0

end QuantSurroundFixedPoint

end Papers.arxiv_1706_09334
