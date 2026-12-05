module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel R. Figueiredo, Giulio Iacobelli,
   Roberto I. Oliveira, Bruce Reed, Rodrigo Ribeiro, "Building your path to escape from home",
   arXiv:1709.10506, https://arxiv.org/abs/1709.10506. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Probability.MarkovChain.MarkovProperty
public import TauCeti.Probability.MarkovChain.StrongMarkov.Basic

import PaperLib.Probability.RandomWalk.GamblerRuin.HitBefore
import Mathlib.MeasureTheory.Measure.Dirac.Basic

/-!
# The Loop Process on Backbones, Excursion Jump Times, and Embedded Walk

Formalizes (under standard Lean axioms) the foundational definitions and Markov structure of
Section 4.1 of Figueiredo, Iacobelli, Oliveira, Reed, and Ribeiro (`arXiv:1709.10506`):
backbones of length `ℓ`, the Markov transition kernel `loopKernel` and trajectory law `loopLaw`
(`ℙ_i`), natural filtration `loopFiltration`, the hitting time `etaLoopZero` (`η^loop_0`),
excursion jump times `loopJumpTime` (`τ_k`), the embedded walk `loopEmbeddedWalk` (`Y_k`),
strong Markov disintegration helpers, and the gambler's-ruin return bound for excursions from
`Fin.last ℓ`.

## Main declarations
- `PreBackbone`, `PreBackbone.IsBackbone`, `PreBackbone.addLoop`, `pathNeighbors`,
  `PreBackbone.edgeDeg`, `LoopState`.
- `loopWalkStep`, `loopKernel`, `loopLaw`, `loopFiltration`, `etaLoopZero`.
- `LoopValidStep`, `loopFirstExit`, `loopJumpTime`, `loopEmbeddedWalk`, `loopEmbeddedZeroHit`,
  `etaLoopZero_eq_loopJumpTime_zeroHit`.
- `loopLaw_etaLoopZero_le_succ`, `loopLaw_condExp_indicator_stoppedValue_shift`,
  `loopLaw_inter_shift_real_le`, `loopLaw_predLast_hitZero_le`.

## Source correspondence
- `loopprocess.tex` (`arXiv:1709.10506`, §4.1, lines 1–49):
  backbones (`\label{fig:backbone}`), `loopKernel`, `loopLaw`, `etaLoopZero`
  (`\label{def:etaloop0}`), jump times `τ_k`, embedded walk `Y_k`, and `η^loop_0 = τ_σ`.
-/

public section

namespace Papers.arxiv_1709_10506

open MeasureTheory ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal

section Backbone

/-- Loop configuration on `{0, ..., ℓ}` assigning `loops i` self-loops to `i : Fin (ℓ + 1)`. -/
@[ext] structure PreBackbone (ℓ : ℕ) where
  /-- Number of self-loops attached to vertex `i : Fin (ℓ + 1)`. -/
  loops : Fin (ℓ + 1) → ℕ

/-- Equivalence between `PreBackbone ℓ` and `Fin (ℓ + 1) → ℕ`. -/
def PreBackbone.equivFun (ℓ : ℕ) : PreBackbone ℓ ≃ (Fin (ℓ + 1) → ℕ) :=
  ⟨PreBackbone.loops, fun f ↦ ⟨f⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

instance instCountablePreBackbone (ℓ : ℕ) : Countable (PreBackbone ℓ) :=
  (PreBackbone.equivFun ℓ).injective.countable
instance instMeasurableSpacePreBackbone (ℓ : ℕ) : MeasurableSpace (PreBackbone ℓ) := ⊤
instance instDiscreteMeasurableSpacePreBackbone (ℓ : ℕ) :
    DiscreteMeasurableSpace (PreBackbone ℓ) := ⟨fun _ ↦ trivial⟩

/-- A loop configuration `B : PreBackbone ℓ` is a backbone if `Fin.last ℓ` has `≥ 1` loop. -/
@[expose] def PreBackbone.IsBackbone {ℓ : ℕ} (B : PreBackbone ℓ) : Prop :=
  1 ≤ B.loops (Fin.last ℓ)
theorem PreBackbone.isBackbone_def {ℓ : ℕ} (B : PreBackbone ℓ) :
    B.IsBackbone = (1 ≤ B.loops (Fin.last ℓ)) := by rfl
@[simp, grind =] theorem PreBackbone.isBackbone_iff {ℓ : ℕ} {B : PreBackbone ℓ} :
    B.IsBackbone ↔ 1 ≤ B.loops (Fin.last ℓ) := by rfl
theorem PreBackbone.IsBackbone.mono {ℓ : ℕ} {B₁ B₂ : PreBackbone ℓ} (hB : B₁.IsBackbone)
    (h : B₁.loops (Fin.last ℓ) ≤ B₂.loops (Fin.last ℓ)) : B₂.IsBackbone :=
  PreBackbone.isBackbone_iff.mpr ((PreBackbone.isBackbone_iff.mp hB).trans h)

/-- Minimal backbone of length `ℓ` with one loop at `Fin.last ℓ` and none elsewhere. -/
def PreBackbone.singleLoop (ℓ : ℕ) : PreBackbone ℓ :=
  ⟨fun i ↦ if i = Fin.last ℓ then 1 else 0⟩
theorem PreBackbone.singleLoop_def (ℓ : ℕ) :
    PreBackbone.singleLoop ℓ = ⟨fun i ↦ if i = Fin.last ℓ then 1 else 0⟩ := by rfl
@[simp, grind =] theorem PreBackbone.loops_singleLoop_last (ℓ : ℕ) :
    (PreBackbone.singleLoop ℓ).loops (Fin.last ℓ) = 1 := by simp [PreBackbone.singleLoop]
theorem PreBackbone.isBackbone_singleLoop (ℓ : ℕ) : (PreBackbone.singleLoop ℓ).IsBackbone := by
  simp

/-- Attach one additional self-loop at vertex `i`. -/
def PreBackbone.addLoop {ℓ : ℕ} (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) : PreBackbone ℓ :=
  ⟨fun j ↦ B.loops j + if j = i then 1 else 0⟩
theorem PreBackbone.addLoop_def {ℓ : ℕ} (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    B.addLoop i = ⟨fun j ↦ B.loops j + if j = i then 1 else 0⟩ := by rfl
@[simp, grind =] theorem PreBackbone.loops_addLoop_self {ℓ : ℕ} (B : PreBackbone ℓ)
    (i : Fin (ℓ + 1)) : (B.addLoop i).loops i = B.loops i + 1 := by simp [PreBackbone.addLoop]
theorem PreBackbone.loops_addLoop_of_ne {ℓ : ℕ} (B : PreBackbone ℓ) {i j : Fin (ℓ + 1)}
    (h : j ≠ i) : (B.addLoop i).loops j = B.loops j := by simp [PreBackbone.addLoop, h]
theorem PreBackbone.loops_le_loops_addLoop {ℓ : ℕ} (B : PreBackbone ℓ) (i j : Fin (ℓ + 1)) :
    B.loops j ≤ (B.addLoop i).loops j := by simp only [PreBackbone.addLoop]; omega
theorem PreBackbone.IsBackbone.addLoop {ℓ : ℕ} {B : PreBackbone ℓ} (hB : B.IsBackbone)
    (i : Fin (ℓ + 1)) : (B.addLoop i).IsBackbone :=
  hB.mono (B.loops_le_loops_addLoop i _)

/-- Path neighbors of `i` in `{0, ..., ℓ}`. -/
def pathNeighbors (ℓ : ℕ) (i : Fin (ℓ + 1)) : Finset (Fin (ℓ + 1)) :=
  Finset.univ.filter fun j ↦ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1
theorem pathNeighbors_def (ℓ : ℕ) (i : Fin (ℓ + 1)) :
    pathNeighbors ℓ i = Finset.univ.filter fun j ↦ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by rfl
@[simp, grind =] theorem mem_pathNeighbors_iff {ℓ : ℕ} {i j : Fin (ℓ + 1)} :
    j ∈ pathNeighbors ℓ i ↔ j.1 + 1 = i.1 ∨ i.1 + 1 = j.1 := by simp [pathNeighbors]
theorem not_mem_pathNeighbors_self {ℓ : ℕ} (i : Fin (ℓ + 1)) :
    i ∉ pathNeighbors ℓ i := by simp only [mem_pathNeighbors_iff]; omega
theorem pathNeighbors_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    pathNeighbors ℓ (Fin.last ℓ) = {⟨ℓ - 1, by omega⟩} := by
  ext j; simp only [mem_pathNeighbors_iff, Fin.val_last, Finset.mem_singleton, Fin.ext_iff]; omega
theorem card_pathNeighbors_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : Fin (ℓ + 1)) :
    (pathNeighbors ℓ i).card = (if i.1 = 0 then 0 else 1) + (if i.1 = ℓ then 0 else 1) := by
  by_cases hi0 : i.1 = 0
  · have hs : pathNeighbors ℓ i = {⟨1, by omega⟩} := by
      ext j; simp only [mem_pathNeighbors_iff, Finset.mem_singleton, Fin.ext_iff]; omega
    rw [hs, Finset.card_singleton, ite_eq_left hi0, ite_eq_right (by omega)]
  · by_cases hiℓ : i.1 = ℓ
    · have hi_eq : i = Fin.last ℓ := Fin.ext hiℓ
      rw [hi_eq, pathNeighbors_last hℓ, Finset.card_singleton,
        ite_eq_right (by simp; omega), ite_eq_left (Fin.val_last ℓ)]
    · have hs : pathNeighbors ℓ i = {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
        ext j; simp only [mem_pathNeighbors_iff, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff]
        omega
      rw [hs, Finset.card_pair (fun h ↦ by
          have hv : (⟨i.1 - 1, by omega⟩ : Fin (ℓ + 1)).1 =
            (⟨i.1 + 1, by omega⟩ : Fin (ℓ + 1)).1 := congrArg Fin.val h
          simp only at hv; omega),
        ite_eq_right hi0, ite_eq_right hiℓ]

/-- Number of incident edges at `i` in `B`, counting each self-loop once (`deg_t(i)`). -/
def PreBackbone.edgeDeg {ℓ : ℕ} (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) : ℕ :=
  (pathNeighbors ℓ i).card + B.loops i
theorem PreBackbone.edgeDeg_def {ℓ : ℕ} (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    B.edgeDeg i = (pathNeighbors ℓ i).card + B.loops i := by rfl
theorem PreBackbone.edgeDeg_mono_loops {ℓ : ℕ} {B₁ B₂ : PreBackbone ℓ} {i : Fin (ℓ + 1)}
    (h : B₁.loops i ≤ B₂.loops i) : B₁.edgeDeg i ≤ B₂.edgeDeg i :=
  Nat.add_le_add_left h _
theorem PreBackbone.edgeDeg_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B : PreBackbone ℓ)
    (i : Fin (ℓ + 1)) :
    B.edgeDeg i = (if i.1 = 0 then 0 else 1) + (if i.1 = ℓ then 0 else 1) + B.loops i := by
  rw [PreBackbone.edgeDeg, card_pathNeighbors_of_one_le hℓ]
theorem PreBackbone.edgeDeg_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B : PreBackbone ℓ) :
    B.edgeDeg (Fin.last ℓ) = 1 + B.loops (Fin.last ℓ) := by
  rw [B.edgeDeg_of_one_le hℓ (Fin.last ℓ), ite_eq_right (by simp; omega),
    ite_eq_left (Fin.val_last ℓ)]
theorem PreBackbone.one_le_edgeDeg {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    1 ≤ B.edgeDeg i := by rw [B.edgeDeg_of_one_le hℓ i]; split_ifs <;> omega
theorem PreBackbone.IsBackbone.two_le_edgeDeg_last {ℓ : ℕ} (hℓ : 1 ≤ ℓ) {B : PreBackbone ℓ}
    (hB : B.IsBackbone) : 2 ≤ B.edgeDeg (Fin.last ℓ) := by
  rw [B.edgeDeg_last hℓ]; have : 1 ≤ B.loops (Fin.last ℓ) := hB; omega
@[simp, grind =] theorem PreBackbone.edgeDeg_addLoop_self {ℓ : ℕ} (B : PreBackbone ℓ)
    (i : Fin (ℓ + 1)) : (B.addLoop i).edgeDeg i = B.edgeDeg i + 1 := by
  simp only [PreBackbone.edgeDeg, PreBackbone.loops_addLoop_self]; omega
theorem PreBackbone.edgeDeg_le_edgeDeg_addLoop {ℓ : ℕ} (B : PreBackbone ℓ) (i j : Fin (ℓ + 1)) :
    B.edgeDeg j ≤ (B.addLoop i).edgeDeg j :=
  B.edgeDeg_mono_loops (B.loops_le_loops_addLoop i j)

/-- State `(B_t, X^loop_t)` of the loop process on `{0, ..., ℓ}`. -/
abbrev LoopState (ℓ : ℕ) : Type := PreBackbone ℓ × Fin (ℓ + 1)

end Backbone

section KernelAndLaw

private lemma lintegral_finset_sum_dirac_loop {ℓ : ℕ} {ι : Type*} (I : Finset ι)
    (w : ι → ℝ≥0∞) (g : ι → LoopState ℓ) (f : LoopState ℓ → ℝ≥0∞) :
    (∫⁻ s, f s ∂∑ k ∈ I, w k • Measure.dirac (g k)) = ∑ k ∈ I, w k * f (g k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, lintegral_add_measure, lintegral_smul_measure, lintegral_dirac,
      smul_eq_mul, ih, Finset.sum_insert ha]

private lemma integrable_finset_sum_dirac_loop {ℓ : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    (I : Finset ι) (w : ι → ℝ) (g : ι → LoopState ℓ) (f : LoopState ℓ → E) :
    Integrable f (∑ k ∈ I, ENNReal.ofReal (w k) • Measure.dirac (g k)) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha]
    exact ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top).add_measure ih

private lemma integral_finset_sum_dirac_loop {ℓ : ℕ} {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (I : Finset ι) (w : ι → ℝ) (hw : ∀ k ∈ I, 0 ≤ w k)
    (g : ι → LoopState ℓ) (f : LoopState ℓ → E) :
    (∫ s, f s ∂∑ k ∈ I, ENNReal.ofReal (w k) • Measure.dirac (g k)) = ∑ k ∈ I, w k • f (g k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, integral_add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)
      (integrable_finset_sum_dirac_loop J w g f), integral_smul_measure, integral_dirac,
      ENNReal.toReal_ofReal (hw a (Finset.mem_insert_self a J)),
      ih (fun k hk ↦ hw k (Finset.mem_insert_of_mem hk)), Finset.sum_insert ha]

/-- Uniform edge-choice transition from `(B', i)` on a fixed loop configuration `B'`. -/
noncomputable def loopWalkStep {ℓ : ℕ} (B' : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    Measure (LoopState ℓ) :=
  if B'.edgeDeg i = 0 then Measure.dirac (B', i)
  else
    (∑ j ∈ pathNeighbors ℓ i,
      ENNReal.ofReal (1 / (B'.edgeDeg i : ℝ)) • Measure.dirac (B', j)) +
    ENNReal.ofReal ((B'.loops i : ℝ) / (B'.edgeDeg i : ℝ)) • Measure.dirac (B', i)

theorem loopWalkStep_def {ℓ : ℕ} (B' : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    loopWalkStep B' i =
      if B'.edgeDeg i = 0 then Measure.dirac (B', i)
      else
        (∑ j ∈ pathNeighbors ℓ i,
          ENNReal.ofReal (1 / (B'.edgeDeg i : ℝ)) • Measure.dirac (B', j)) +
        ENNReal.ofReal ((B'.loops i : ℝ) / (B'.edgeDeg i : ℝ)) • Measure.dirac (B', i) := by rfl

theorem lintegral_loopWalkStep {ℓ : ℕ} (B' : PreBackbone ℓ) (i : Fin (ℓ + 1))
    (f : LoopState ℓ → ℝ≥0∞) :
    ∫⁻ s, f s ∂loopWalkStep B' i =
      if B'.edgeDeg i = 0 then f (B', i)
      else
        (∑ j ∈ pathNeighbors ℓ i, ENNReal.ofReal (1 / (B'.edgeDeg i : ℝ)) * f (B', j)) +
        ENNReal.ofReal ((B'.loops i : ℝ) / (B'.edgeDeg i : ℝ)) * f (B', i) := by
  dsimp only [loopWalkStep]; split_ifs
  · simp
  · rw [lintegral_add_measure, lintegral_finset_sum_dirac_loop, lintegral_smul_measure,
      lintegral_dirac, smul_eq_mul]

theorem integrable_loopWalkStep {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E] (B' : PreBackbone ℓ)
    (i : Fin (ℓ + 1)) (f : LoopState ℓ → E) : Integrable f (loopWalkStep B' i) := by
  dsimp only [loopWalkStep]; split_ifs
  · exact integrable_dirac (by simp)
  · exact (integrable_finset_sum_dirac_loop _ _ _ _).add_measure
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top)

theorem integral_loopWalkStep {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (B' : PreBackbone ℓ) (i : Fin (ℓ + 1)) (f : LoopState ℓ → E) :
    ∫ s, f s ∂loopWalkStep B' i =
      if B'.edgeDeg i = 0 then f (B', i)
      else
        (∑ j ∈ pathNeighbors ℓ i, (1 / (B'.edgeDeg i : ℝ)) • f (B', j)) +
        ((B'.loops i : ℝ) / (B'.edgeDeg i : ℝ)) • f (B', i) := by
  dsimp only [loopWalkStep]; split_ifs
  · simp
  · rw [integral_add_measure (integrable_finset_sum_dirac_loop _ _ _ _)
      ((integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top),
      integral_finset_sum_dirac_loop _ _ (fun _ _ ↦ by positivity), integral_smul_measure,
      integral_dirac, ENNReal.toReal_ofReal (by positivity)]

@[simp] theorem loopWalkStep_univ {ℓ : ℕ} (B' : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    loopWalkStep B' i univ = 1 := by
  rw [← lintegral_one, lintegral_loopWalkStep]; split_ifs with hd
  · simp
  · have hd_pos : (0 : ℝ) < B'.edgeDeg i := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul]
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hdeg : ((pathNeighbors ℓ i).card : ℝ) + (B'.loops i : ℝ) = B'.edgeDeg i := by
      exact_mod_cast (B'.edgeDeg_def i).symm
    rw [mul_one_div, ← add_div, hdeg, div_self hd_pos.ne', ENNReal.ofReal_one]

/-- Markov transition kernel of the loop process on `{0, ..., ℓ}` with parameter `p`. -/
noncomputable def loopKernel (ℓ : ℕ) (p : ℝ) : Kernel (LoopState ℓ) (LoopState ℓ) where
  toFun s :=
    ENNReal.ofReal (max 0 (min 1 p)) • loopWalkStep (s.1.addLoop s.2) s.2 +
      ENNReal.ofReal (1 - max 0 (min 1 p)) • loopWalkStep s.1 s.2
  measurable' := measurable_of_countable _

theorem loopKernel_apply (ℓ : ℕ) (p : ℝ) (s : LoopState ℓ) :
    loopKernel ℓ p s =
      ENNReal.ofReal (max 0 (min 1 p)) • loopWalkStep (s.1.addLoop s.2) s.2 +
        ENNReal.ofReal (1 - max 0 (min 1 p)) • loopWalkStep s.1 s.2 := by rfl

theorem loopKernel_apply_of_mem_Icc {ℓ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) :
    loopKernel ℓ p (B, i) =
      ENNReal.ofReal p • loopWalkStep (B.addLoop i) i +
        ENNReal.ofReal (1 - p) • loopWalkStep B i := by
  rw [loopKernel_apply, min_eq_right hp1, max_eq_right hp0]

private lemma clamp_loop_nonneg (p : ℝ) : 0 ≤ max 0 (min 1 p) := le_max_left 0 _
private lemma one_sub_clamp_loop_nonneg (p : ℝ) : 0 ≤ 1 - max 0 (min 1 p) :=
  sub_nonneg.mpr (max_le zero_le_one (min_le_left 1 p))

instance instIsMarkovKernelLoopKernel (ℓ : ℕ) (p : ℝ) : IsMarkovKernel (loopKernel ℓ p) where
  isProbabilityMeasure s := ⟨by
    rw [loopKernel_apply, add_apply, smul_apply, smul_apply, loopWalkStep_univ, loopWalkStep_univ,
      smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      ← ENNReal.ofReal_add (clamp_loop_nonneg p) (one_sub_clamp_loop_nonneg p)]
    simp⟩

theorem lintegral_loopKernel (ℓ : ℕ) (p : ℝ) (s : LoopState ℓ) (f : LoopState ℓ → ℝ≥0∞) :
    ∫⁻ s', f s' ∂loopKernel ℓ p s =
      ENNReal.ofReal (max 0 (min 1 p)) * (∫⁻ s', f s' ∂loopWalkStep (s.1.addLoop s.2) s.2) +
        ENNReal.ofReal (1 - max 0 (min 1 p)) * (∫⁻ s', f s' ∂loopWalkStep s.1 s.2) := by
  rw [loopKernel_apply, lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure,
    smul_eq_mul, smul_eq_mul]

theorem lintegral_loopKernel_of_mem_Icc {ℓ : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (B : PreBackbone ℓ) (i : Fin (ℓ + 1)) (f : LoopState ℓ → ℝ≥0∞) :
    ∫⁻ s', f s' ∂loopKernel ℓ p (B, i) =
      ENNReal.ofReal p * (∫⁻ s', f s' ∂loopWalkStep (B.addLoop i) i) +
        ENNReal.ofReal (1 - p) * (∫⁻ s', f s' ∂loopWalkStep B i) := by
  rw [lintegral_loopKernel, min_eq_right hp1, max_eq_right hp0]

theorem integral_loopKernel {ℓ : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (p : ℝ) (s : LoopState ℓ) (f : LoopState ℓ → E) :
    ∫ s', f s' ∂loopKernel ℓ p s =
      (max 0 (min 1 p)) • (∫ s', f s' ∂loopWalkStep (s.1.addLoop s.2) s.2) +
        (1 - max 0 (min 1 p)) • (∫ s', f s' ∂loopWalkStep s.1 s.2) := by
  rw [loopKernel_apply, integral_add_measure
    ((integrable_loopWalkStep _ _ f).smul_measure ENNReal.ofReal_ne_top)
    ((integrable_loopWalkStep _ _ f).smul_measure ENNReal.ofReal_ne_top),
    integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal (clamp_loop_nonneg p),
    ENNReal.toReal_ofReal (one_sub_clamp_loop_nonneg p)]

theorem loopKernel_real_apply (ℓ : ℕ) (p : ℝ) (s : LoopState ℓ) (A : Set (LoopState ℓ)) :
    (loopKernel ℓ p s).real A =
      max 0 (min 1 p) * (loopWalkStep (s.1.addLoop s.2) s.2).real A +
        (1 - max 0 (min 1 p)) * (loopWalkStep s.1 s.2).real A := by
  have hA : MeasurableSet A := DiscreteMeasurableSpace.forall_measurableSet A
  rw [← integral_indicator_one hA, integral_loopKernel, integral_indicator_one hA,
    integral_indicator_one hA, smul_eq_mul, smul_eq_mul]

/-- Canonical trajectory law `ℙ_i` of the loop process started deterministically at `(B₀, i₀)`. -/
noncomputable def loopLaw (ℓ : ℕ) (p : ℝ) (B₀ : PreBackbone ℓ) (i₀ : Fin (ℓ + 1)) :
    Measure (ℕ → LoopState ℓ) :=
  TauCeti.Probability.markovChainLaw (Measure.dirac (B₀, i₀)) (loopKernel ℓ p)

theorem loopLaw_def (ℓ : ℕ) (p : ℝ) (B₀ : PreBackbone ℓ) (i₀ : Fin (ℓ + 1)) :
    loopLaw ℓ p B₀ i₀ =
      TauCeti.Probability.markovChainLaw (Measure.dirac (B₀, i₀)) (loopKernel ℓ p) := by rfl

/-- Natural filtration `ℱ_n` of the loop process on `ℕ → LoopState ℓ`. -/
noncomputable def loopFiltration (ℓ : ℕ) :
    Filtration ℕ (inferInstance : MeasurableSpace (ℕ → LoopState ℓ)) :=
  Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ)

theorem loopFiltration_def (ℓ : ℕ) :
    loopFiltration ℓ = Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ) := by rfl

theorem adapted_loopFiltration (ℓ : ℕ) :
    Adapted (loopFiltration ℓ) (fun n (ω : ℕ → LoopState ℓ) ↦ ω n) :=
  Filtration.adapted_piLE

instance instIsProbabilityMeasureLoopLaw (ℓ : ℕ) (p : ℝ) (B₀ : PreBackbone ℓ)
    (i₀ : Fin (ℓ + 1)) : IsProbabilityMeasure (loopLaw ℓ p B₀ i₀) := by
  rw [loopLaw_def]; infer_instance

theorem loopLaw_ae_zero (ℓ : ℕ) (p : ℝ) (B₀ : PreBackbone ℓ) (i₀ : Fin (ℓ + 1)) :
    ∀ᵐ ω ∂loopLaw ℓ p B₀ i₀, ω 0 = (B₀, i₀) :=
  TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero (loopKernel ℓ p) (B₀, i₀)

/-- Coordinate predicates on `ℕ → LoopState ℓ` are measurable. -/
theorem measurableSet_loopCoord {ℓ : ℕ} (t : ℕ) (P : LoopState ℓ → Prop) :
    MeasurableSet {ω : ℕ → LoopState ℓ | P (ω t)} :=
  (measurable_pi_apply t) (DiscreteMeasurableSpace.forall_measurableSet {s | P s})

/-- Event monotonicity under `loopLaw ℓ p B i` on the almost-sure initial condition
`ω 0 = (B, i)`. -/
theorem loopLaw_le_of_inter_zero_subset {ℓ : ℕ} {p : ℝ} {B : PreBackbone ℓ}
    {i : Fin (ℓ + 1)} {E F : Set (ℕ → LoopState ℓ)} (h : E ∩ {ω | ω 0 = (B, i)} ⊆ F) :
    loopLaw ℓ p B i E ≤ loopLaw ℓ p B i F := by
  have h1 := measure_le_inter_add_sdiff (loopLaw ℓ p B i) E {ω | ω 0 = (B, i)}
  have hc : loopLaw ℓ p B i (E \ {ω | ω 0 = (B, i)}) = 0 :=
    measure_mono_null (t := {ω | ¬ω 0 = (B, i)}) (fun _ hx ↦ hx.2)
      (ae_iff.mp (loopLaw_ae_zero ℓ p B i))
  exact (h1.trans_eq (by rw [hc, add_zero])).trans (measure_mono h)

theorem loopLaw_shift_one {ℓ : ℕ} (p : ℝ) (B₀ : PreBackbone ℓ) (i₀ : Fin (ℓ + 1))
    {A : Set (ℕ → LoopState ℓ)} (hA : MeasurableSet A) :
    loopLaw ℓ p B₀ i₀ ((shift (LoopState ℓ)) ⁻¹' A) =
      ∫⁻ s', loopLaw ℓ p s'.1 s'.2 A ∂loopKernel ℓ p (B₀, i₀) := by
  have hsh : (shift (LoopState ℓ) : (ℕ → LoopState ℓ) → (ℕ → LoopState ℓ)) =
      (shift (LoopState ℓ))^[1] := rfl
  rw [loopLaw_def, hsh, ← Measure.map_apply (measurable_shift_iterate 1) hA,
    Measure.markovChainLaw_map_shift_iterate, pow_one,
    Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hA (Kernel.aemeasurable _)]
  exact lintegral_congr fun s' ↦ by rw [Kernel.markovChainKernel_apply, loopLaw_def]

theorem lintegral_shift_loopLaw {ℓ : ℕ} (p : ℝ) (B : PreBackbone ℓ) (i : Fin (ℓ + 1))
    {g : (ℕ → LoopState ℓ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ ω, g (shift (LoopState ℓ) ω) ∂loopLaw ℓ p B i =
      ∫⁻ s', (∫⁻ η, g η ∂loopLaw ℓ p s'.1 s'.2) ∂loopKernel ℓ p (B, i) := by
  have hsh : (shift (LoopState ℓ) : (ℕ → LoopState ℓ) → (ℕ → LoopState ℓ)) =
      (shift (LoopState ℓ))^[1] := rfl
  rw [loopLaw_def, hsh, ← MeasureTheory.lintegral_map hg (measurable_shift_iterate 1),
    Measure.markovChainLaw_map_shift_iterate, pow_one,
    Measure.dirac_bind (Kernel.measurable _), Measure.markovChainLaw_eq_comp,
    Measure.lintegral_bind (Kernel.measurable _).aemeasurable hg.aemeasurable]
  exact lintegral_congr fun s' ↦ by rw [Kernel.markovChainKernel_apply, loopLaw_def]

/-- Convert `z : WithTop ℕ` to `ℕ∞`. -/
def withTopNatToENat : WithTop ℕ → ℕ∞ | ⊤ => ⊤ | (n : ℕ) => (n : ℕ∞)
@[simp] theorem withTopNatToENat_top : withTopNatToENat ⊤ = ⊤ := by rfl
theorem withTopNatToENat_some (n : ℕ) : withTopNatToENat (WithTop.some n) = (n : ℕ∞) := by rfl
@[simp] theorem withTopNatToENat_natCast (n : ℕ) :
    withTopNatToENat (n : WithTop ℕ) = (n : ℕ∞) := by rfl

/-- First positive hitting time `η^loop_0 := inf {t ≥ 1 | X^loop_t = 0}` of vertex `0`. -/
noncomputable def etaLoopZero {ℓ : ℕ} (ω : ℕ → LoopState ℓ) : ℕ∞ :=
  ⨅ t ∈ {t : ℕ | 1 ≤ t ∧ (ω t).2.1 = 0}, (t : ℕ∞)
theorem etaLoopZero_def {ℓ : ℕ} (ω : ℕ → LoopState ℓ) :
    etaLoopZero ω = ⨅ t ∈ {t : ℕ | 1 ≤ t ∧ (ω t).2.1 = 0}, (t : ℕ∞) := by rfl

@[simp, grind =] theorem etaLoopZero_le_coe_iff {ℓ : ℕ} {ω : ℕ → LoopState ℓ} {T : ℕ} :
    etaLoopZero ω ≤ (T : ℕ∞) ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ (ω t).2.1 = 0 := by
  rw [etaLoopZero_def]
  refine ⟨fun h ↦ ?_,
    fun ⟨t, ht1, htT, ht0⟩ ↦ (iInf₂_le t ⟨ht1, ht0⟩).trans (by exact_mod_cast htT)⟩
  by_contra! hno
  have hgt : ((T + 1 : ℕ) : ℕ∞) ≤ ⨅ t ∈ {t : ℕ | 1 ≤ t ∧ (ω t).2.1 = 0}, (t : ℕ∞) :=
    le_iInf₂ fun t ht ↦
      by exact_mod_cast (show T < t by by_contra! hle; exact hno t ht.1 hle ht.2)
  exact Nat.not_succ_le_self T (by exact_mod_cast hgt.trans h)

theorem not_etaLoopZero_le_zero {ℓ : ℕ} (ω : ℕ → LoopState ℓ) : ¬etaLoopZero ω ≤ 0 := by
  change ¬etaLoopZero ω ≤ ((0 : ℕ) : ℕ∞)
  rw [etaLoopZero_le_coe_iff]; rintro ⟨t, ht1, ht0, _⟩; omega
@[simp] theorem etaLoopZero_ne_zero {ℓ : ℕ} (ω : ℕ → LoopState ℓ) : etaLoopZero ω ≠ 0 :=
  fun h ↦ not_etaLoopZero_le_zero ω h.le

@[simp] theorem one_le_etaLoopZero {ℓ : ℕ} (ω : ℕ → LoopState ℓ) : 1 ≤ etaLoopZero ω := by
  rw [etaLoopZero_def]; exact le_iInf₂ fun t ht ↦ by exact_mod_cast ht.1

@[simp, grind =] theorem etaLoopZero_lt_top_iff {ℓ : ℕ} {ω : ℕ → LoopState ℓ} :
    etaLoopZero ω < ⊤ ↔ ∃ t : ℕ, 1 ≤ t ∧ (ω t).2.1 = 0 := by
  cases h : etaLoopZero ω with
  | top =>
    simp only [lt_self_iff_false, false_iff, not_exists, not_and]
    intro t ht1 ht0
    exact ENat.natCast_ne_top t
      (top_le_iff.mp (h ▸ etaLoopZero_le_coe_iff.mpr ⟨t, ht1, le_rfl, ht0⟩))
  | coe T =>
    simp only [ENat.natCast_lt_top, true_iff]
    obtain ⟨t, ht1, _, ht0⟩ := etaLoopZero_le_coe_iff.mp h.le
    exact ⟨t, ht1, ht0⟩

theorem etaLoopZero_le_floor_iff {ℓ : ℕ} {ω : ℕ → LoopState ℓ} {x : ℝ} (hx : 0 ≤ x) :
    etaLoopZero ω ≤ (⌊x⌋₊ : ℕ∞) ↔ ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ x ∧ (ω t).2.1 = 0 := by
  rw [etaLoopZero_le_coe_iff]
  exact exists_congr fun _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦ Nat.le_floor_iff hx

theorem etaLoopZero_toENNReal_le_ofReal_iff {ℓ : ℕ} {ω : ℕ → LoopState ℓ} {x : ℝ} (hx : 0 ≤ x) :
    ENat.toENNReal (etaLoopZero ω) ≤ ENNReal.ofReal x ↔
      ∃ t : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ x ∧ (ω t).2.1 = 0 := by
  rw [← etaLoopZero_le_floor_iff hx]
  cases hη : etaLoopZero ω with
  | top => simp [ENat.toENNReal_top, ENNReal.ofReal_ne_top]
  | coe m =>
    change (m : ℝ≥0∞) ≤ _ ↔ _
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_ofReal_iff hx, ← Nat.le_floor_iff hx]
    exact_mod_cast Iff.rfl

theorem measurableSet_etaLoopZero_le_coe (ℓ T : ℕ) :
    MeasurableSet {ω : ℕ → LoopState ℓ | etaLoopZero ω ≤ (T : ℕ∞)} := by
  have hT : {ω : ℕ → LoopState ℓ | etaLoopZero ω ≤ (T : ℕ∞)} =
      ⋃ t ∈ Finset.Icc 1 T, {ω | (ω t).2.1 = 0} := by
    ext ω; simp [etaLoopZero_le_coe_iff, and_assoc]
  rw [hT]
  exact Finset.measurableSet_biUnion _ fun t _ ↦ measurableSet_loopCoord t (fun s ↦ s.2.1 = 0)

/-- Any function `f : Ω → ℕ∞` with measurable sublevel sets `{x | f x ≤ (T : ℕ∞)}` is
measurable. -/
theorem measurable_to_enat_of_le {Ω : Type*} [MeasurableSpace Ω] {f : Ω → ℕ∞}
    (hle : ∀ T : ℕ, MeasurableSet {x | f x ≤ (T : ℕ∞)}) : Measurable f := by
  refine measurable_to_countable' fun a ↦ ?_
  cases a with
  | top =>
    have heq : f ⁻¹' ({⊤} : Set ℕ∞) = (⋃ T : ℕ, {x | f x ≤ (T : ℕ∞)})ᶜ := by
      ext x; simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, mem_ofPred_eq,
        not_exists]
      cases h : f x with
      | top => simp
      | coe T =>
        simp only [ENat.natCast_ne_top, false_iff, Classical.not_forall, not_not]; exact ⟨T, le_rfl⟩
    rw [heq]; exact (MeasurableSet.iUnion hle).compl
  | coe n =>
    rcases n with _ | n
    · have heq : f ⁻¹' ({((0 : ℕ) : ℕ∞)} : Set ℕ∞) = {x | f x ≤ ((0 : ℕ) : ℕ∞)} := by
        ext x; simp [nonpos_iff_eq_zero]
      rw [heq]; exact hle 0
    · have heq : f ⁻¹' ({((n + 1 : ℕ) : ℕ∞)} : Set ℕ∞) =
          {x | f x ≤ ((n + 1 : ℕ) : ℕ∞)} \ {x | f x ≤ (n : ℕ∞)} := by
        ext x; simp only [mem_preimage, mem_singleton_iff, mem_sdiff, mem_ofPred_eq]
        cases h : f x with
        | top =>
          exact ⟨fun h0 ↦ absurd h0.symm (ENat.natCast_ne_top (n + 1)),
            fun ⟨hl, _⟩ ↦ absurd (top_le_iff.mp hl) (ENat.natCast_ne_top (n + 1))⟩
        | coe m => simp only [ENat.natCast_inj, Nat.cast_le]; omega
      rw [heq]; exact (hle (n + 1)).diff (hle n)

@[fun_prop] theorem measurable_etaLoopZero (ℓ : ℕ) : Measurable (etaLoopZero (ℓ := ℓ)) :=
  measurable_to_enat_of_le (measurableSet_etaLoopZero_le_coe ℓ)

/-- One-step Bellman equation for `loopLaw ℓ p B i {ξ | etaLoopZero ξ ≤ (T + 1 : ℕ∞)}`. -/
theorem loopLaw_etaLoopZero_le_succ {ℓ : ℕ} (p : ℝ) (B : PreBackbone ℓ) (i : Fin (ℓ + 1))
    (T : ℕ) :
    loopLaw ℓ p B i {ξ | etaLoopZero ξ ≤ ((T + 1 : ℕ) : ℕ∞)} =
      ∫⁻ s', (if s'.2.1 = 0 then 1
        else loopLaw ℓ p s'.1 s'.2 {ξ | etaLoopZero ξ ≤ (T : ℕ∞)})
        ∂loopKernel ℓ p (B, i) := by
  let A : Set (ℕ → LoopState ℓ) := {ξ | (ξ 0).2.1 = 0 ∨ etaLoopZero ξ ≤ (T : ℕ∞)}
  have hA : MeasurableSet A :=
    (measurableSet_loopCoord 0 (fun s ↦ s.2.1 = 0)).union (measurableSet_etaLoopZero_le_coe ℓ T)
  have hpre : {ξ : ℕ → LoopState ℓ | etaLoopZero ξ ≤ ((T + 1 : ℕ) : ℕ∞)} =
      (shift (LoopState ℓ)) ⁻¹' A := by
    ext ξ; simp only [mem_ofPred_eq, etaLoopZero_le_coe_iff, mem_preimage, A, shift_apply, zero_add]
    constructor
    · rintro ⟨t, ht1, htT, ht0⟩
      rcases eq_or_lt_of_le ht1 with rfl | ht2
      · exact Or.inl ht0
      · exact Or.inr ⟨t - 1, by omega, by omega, by rwa [Nat.sub_add_cancel ht1]⟩
    · rintro (h1 | ⟨u, hu1, huT, hu0⟩)
      · exact ⟨1, le_rfl, by omega, h1⟩
      · exact ⟨u + 1, by omega, by omega, hu0⟩
  rw [hpre, loopLaw_shift_one p B i hA]
  refine lintegral_congr fun s' ↦ ?_
  by_cases hs0 : s'.2.1 = 0
  · rw [ite_eq_left hs0]
    have hae : ∀ᵐ ξ ∂loopLaw ℓ p s'.1 s'.2, ξ ∈ A := by
      filter_upwards [loopLaw_ae_zero ℓ p s'.1 s'.2] with ξ h0
      exact Or.inl (by rw [h0]; exact hs0)
    have hc : loopLaw ℓ p s'.1 s'.2 Aᶜ = 0 := ae_iff.mp hae
    rw [← compl_compl A, measure_compl hA.compl (measure_ne_top _ _), hc, tsub_zero, measure_univ]
  · rw [ite_eq_right hs0]
    refine measure_congr ?_
    filter_upwards [loopLaw_ae_zero ℓ p s'.1 s'.2] with ξ h0
    simp only [A, mem_ofPred_eq, h0, hs0, false_or]

end KernelAndLaw

section Excursions

private def seqStop {α : Type*} (τ σ : (ℕ → α) → WithTop ℕ) (ω : ℕ → α) : WithTop ℕ :=
  match τ ω with | ⊤ => ⊤ | (m : ℕ) => (m : WithTop ℕ) + σ ((shift α)^[m] ω)

private lemma measurableSet_piLE_shift_iterate {α : Type*} [MeasurableSpace α] {m n : ℕ}
    (hmn : m ≤ n) {E : Set (ℕ → α)} (hE : MeasurableSet[Filtration.piLE (n - m)] E) :
    MeasurableSet[Filtration.piLE n] (((shift α)^[m]) ⁻¹' E) := by
  rw [Filtration.piLE_eq_comap_prefix] at hE ⊢
  obtain ⟨A, hA, rfl⟩ := hE
  refine ⟨(fun u (i : Fin (n - m + 1)) ↦ u ⟨i.1 + m, by omega⟩) ⁻¹' A,
    hA.preimage (by fun_prop), ?_⟩
  ext ω; simp [shift_iterate_apply]

private lemma isStoppingTime_seqStop {α : Type*} [MeasurableSpace α]
    {τ σ : (ℕ → α) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) τ)
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) σ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) (seqStop τ σ) := fun n ↦ by
  have heq : {ω : ℕ → α | seqStop τ σ ω ≤ (n : WithTop ℕ)} = ⋃ m ≤ n,
      {ω | τ ω = (m : WithTop ℕ)} ∩
        (((shift α)^[m]) ⁻¹' {η | σ η ≤ ((n - m : ℕ) : WithTop ℕ)}) := by
    ext ω; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, exists_prop]
    cases h1 : τ ω with
    | top => simp [seqStop, h1]
    | coe m =>
      dsimp only [seqStop]; rw [h1]; constructor
      · intro hle
        cases h2 : σ ((shift α)^[m] ω) with
        | top => simp [h2] at hle
        | coe u =>
          dsimp only at hle; rw [h2] at hle
          have hsum_u : (m : WithTop ℕ) + WithTop.some u = ((m + u : ℕ) : WithTop ℕ) := by
            rw [Nat.cast_add]; rfl
          rw [hsum_u] at hle
          have hmu : m + u ≤ n := Nat.cast_le.mp hle
          refine ⟨m, by omega, rfl, ?_⟩
          rw [h2]; exact WithTop.coe_le_coe.mpr (by omega : u ≤ n - m)
      · rintro ⟨r, hrn, hr, hσr⟩
        have hmr : m = r := WithTop.coe_injective hr
        subst hmr
        have hsum : (m : WithTop ℕ) + ((n - m : ℕ) : WithTop ℕ) = (n : WithTop ℕ) := by
          exact_mod_cast Nat.add_sub_of_le hrn
        exact (add_le_add_right hσr (m : WithTop ℕ)).trans_eq hsum
  change MeasurableSet[Filtration.piLE n] {ω : ℕ → α | seqStop τ σ ω ≤ (n : WithTop ℕ)}
  rw [heq]
  exact MeasurableSet.iUnion fun m ↦ MeasurableSet.iUnion fun hmn ↦
    (hτ.measurableSet_eq_le hmn).inter (measurableSet_piLE_shift_iterate hmn (hσ (n - m)))

private lemma ae_seqStop_ne_top {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] {ν : Measure α} [IsFiniteMeasure ν] (κ : Kernel α α)
    [IsMarkovKernel κ] {τ σ : (ℕ → α) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) τ)
    (hσ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ α)) σ)
    (hτ_fin : ∀ᵐ ω ∂markovChainLaw ν κ, τ ω ≠ ⊤)
    (hσ_fin : ∀ y : α, ∀ᵐ η ∂markovChainLaw (Measure.dirac y) κ, σ η ≠ ⊤) :
    ∀ᵐ ω ∂markovChainLaw ν κ, seqStop τ σ ω ≠ ⊤ := by
  have hB : MeasurableSet {η : ℕ → α | σ η = ⊤} := hσ.measurable' (measurableSet_singleton ⊤)
  have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    ν κ hτ (A := univ) MeasurableSet.univ hB
  have hmY : Measurable (stoppedValue (fun (n : ℕ) (w : ℕ → α) ↦ w n) τ) :=
    (Filtration.adapted_piLE.measurable_stoppedValue hτ).mono hτ.measurableSpace_le le_rfl
  have hrhs : (∫⁻ ω in univ ∩ {ω | τ ω ≠ ⊤},
      markovChainLaw (Measure.dirac (stoppedValue (fun (n : ℕ) (w : ℕ → α) ↦ w n) τ ω)) κ
        {η | σ η = ⊤} ∂markovChainLaw ν κ) = 0 :=
    (setLIntegral_eq_zero_iff
      (MeasurableSet.univ.inter ((hτ.measurable' (measurableSet_singleton ⊤)).compl))
      ((measurable_of_countable (fun s : α ↦
        markovChainLaw (Measure.dirac s) κ {η | σ η = ⊤})).comp hmY)).mpr
      (ae_of_all _ fun ω _ ↦ by simpa using ae_iff.mp (hσ_fin _))
  have hae1 : ∀ᵐ ω ∂markovChainLaw ν κ,
      ¬(τ ω ≠ ⊤ ∧ σ (stoppedValue (fun n ↦ (shift α)^[n]) τ ω) = ⊤) := by
    rw [ae_iff]; convert hsm.trans hrhs using 2; ext ω; simp
  filter_upwards [hτ_fin, hae1] with ω hk_fin hnot htop
  cases h : τ ω with
  | top => exact hk_fin h
  | coe m =>
    dsimp only [seqStop] at htop; rw [h, WithTop.add_eq_top] at htop
    have hsv : stoppedValue (fun n ↦ (shift α)^[n]) τ ω = (shift α)^[m] ω := by
      dsimp only [stoppedValue]; rw [h]; rfl
    exact hnot ⟨hk_fin, hsv ▸ htop.resolve_left WithTop.coe_ne_top⟩

/-- Admissible one-step transitions `(s, s')` in the support of `loopKernel ℓ p`. -/
@[expose] def LoopValidStep {ℓ : ℕ} (s s' : LoopState ℓ) : Prop :=
  (∀ j : Fin (ℓ + 1), s.1.loops j ≤ s'.1.loops j) ∧
    s'.1.loops s.2 ≤ s.1.loops s.2 + 1 ∧ (s'.2 = s.2 ∨ s'.2 ∈ pathNeighbors ℓ s.2)

theorem loopValidStep_def {ℓ : ℕ} (s s' : LoopState ℓ) :
    LoopValidStep s s' =
      ((∀ j : Fin (ℓ + 1), s.1.loops j ≤ s'.1.loops j) ∧
        s'.1.loops s.2 ≤ s.1.loops s.2 + 1 ∧ (s'.2 = s.2 ∨ s'.2 ∈ pathNeighbors ℓ s.2)) := by rfl

@[simp, grind =] theorem loopValidStep_iff {ℓ : ℕ} {s s' : LoopState ℓ} :
    LoopValidStep s s' ↔
      (∀ j : Fin (ℓ + 1), s.1.loops j ≤ s'.1.loops j) ∧
        s'.1.loops s.2 ≤ s.1.loops s.2 + 1 ∧ (s'.2 = s.2 ∨ s'.2 ∈ pathNeighbors ℓ s.2) := by rfl

theorem ae_loopKernel_loopValidStep {ℓ : ℕ} (p : ℝ) (s : LoopState ℓ) :
    ∀ᵐ s' ∂loopKernel ℓ p s, LoopValidStep s s' := by
  let Bad : Set (LoopState ℓ) := {s' | ¬LoopValidStep s s'}
  rw [ae_iff, ← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet Bad),
    lintegral_loopKernel]
  have hwalk : ∀ (B' : PreBackbone ℓ), (∀ j, s.1.loops j ≤ B'.loops j) →
      B'.loops s.2 ≤ s.1.loops s.2 + 1 →
      (∫⁻ s', Bad.indicator (1 : LoopState ℓ → ℝ≥0∞) s' ∂loopWalkStep B' s.2) = 0 := by
    intro B' hge hle; rw [lintegral_loopWalkStep]
    have hself : Bad.indicator (1 : LoopState ℓ → ℝ≥0∞) (B', s.2) = 0 :=
      indicator_of_notMem (show (B', s.2) ∉ Bad from fun h ↦ h ⟨hge, hle, Or.inl rfl⟩) _
    split_ifs
    · exact hself
    · rw [Finset.sum_eq_zero fun j hj ↦ by
        rw [indicator_of_notMem (show (B', j) ∉ Bad from fun h ↦ h ⟨hge, hle, Or.inr hj⟩),
          mul_zero], zero_add, hself, mul_zero]
  rw [hwalk (s.1.addLoop s.2) (fun j ↦ s.1.loops_le_loops_addLoop s.2 j)
    (by simp [PreBackbone.loops_addLoop_self]), hwalk s.1 (fun _ ↦ le_rfl) (Nat.le_succ _),
    mul_zero, mul_zero, add_zero]

theorem ae_loopLaw_loopValidStep {ℓ : ℕ} (p : ℝ) (B₀ : PreBackbone ℓ) (i₀ : Fin (ℓ + 1)) :
    ∀ᵐ ω ∂loopLaw ℓ p B₀ i₀, ∀ t : ℕ, LoopValidStep (ω t) (ω (t + 1)) := by
  rw [ae_all_iff]; intro t
  let Bad : Set (LoopState ℓ × LoopState ℓ) := {q | ¬LoopValidStep q.1 q.2}
  have hBad : MeasurableSet Bad := DiscreteMeasurableSpace.forall_measurableSet Bad
  rw [ae_iff]; change loopLaw ℓ p B₀ i₀ ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' Bad) = 0
  rw [← Measure.map_apply (by fun_prop) hBad, loopLaw_def,
    TauCeti.Probability.markovChainLaw_map_pair_succ, Measure.compProd_apply hBad]
  exact (lintegral_eq_zero_iff (measurable_of_countable _)).mpr
    (ae_of_all _ fun s ↦ ae_iff.mp (ae_loopKernel_loopValidStep p s))

theorem loopValidStep_loops_mono {ℓ : ℕ} {ω : ℕ → LoopState ℓ}
    (hstep : ∀ t : ℕ, LoopValidStep (ω t) (ω (t + 1))) {s t : ℕ} (hst : s ≤ t)
    (j : Fin (ℓ + 1)) :
    (ω s).1.loops j ≤ (ω t).1.loops j := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact ih.trans ((hstep k).1 j)

theorem ae_loopLaw_isBackbone {ℓ : ℕ} (p : ℝ) {B₀ : PreBackbone ℓ} (hB₀ : B₀.IsBackbone)
    (i₀ : Fin (ℓ + 1)) : ∀ᵐ ω ∂loopLaw ℓ p B₀ i₀, ∀ t : ℕ, (ω t).1.IsBackbone := by
  filter_upwards [loopLaw_ae_zero ℓ p B₀ i₀, ae_loopLaw_loopValidStep p B₀ i₀] with ω h0 hstep t
  induction t with
  | zero => rw [h0]; exact hB₀
  | succ t ih => exact ih.mono ((hstep t).1 (Fin.last ℓ))

/-- First exit time `τ_1 := inf {t ≥ 1 | X^loop_t ≠ X^loop_0}` from the initial vertex. -/
noncomputable def loopFirstExit {ℓ : ℕ} : (ℕ → LoopState ℓ) → WithTop ℕ :=
  hittingAfter (fun t (w : ℕ → LoopState ℓ) ↦ ((w t).2, (w 0).2)) {q | q.1 ≠ q.2} 1

theorem isStoppingTime_loopFirstExit (ℓ : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ)) (loopFirstExit (ℓ := ℓ)) := by
  have hadp : Adapted (Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ))
      (fun t (w : ℕ → LoopState ℓ) ↦ ((w t).2, (w 0).2)) := fun t ↦
    (Filtration.adapted_piLE t).snd.prodMk
      (((Filtration.adapted_piLE 0).mono (Filtration.piLE.mono (Nat.zero_le t)) le_rfl).snd)
  exact hadp.isStoppingTime_hittingAfter (DiscreteMeasurableSpace.forall_measurableSet _)

theorem one_le_loopFirstExit {ℓ : ℕ} (ω : ℕ → LoopState ℓ) :
    (1 : WithTop ℕ) ≤ loopFirstExit ω :=
  le_hittingAfter (u := fun t (w : ℕ → LoopState ℓ) ↦ ((w t).2, (w 0).2)) ω

theorem loopFirstExit_le_coe_iff {ℓ : ℕ} {ω : ℕ → LoopState ℓ} {T : ℕ} :
    loopFirstExit ω ≤ (T : WithTop ℕ) ↔ ∃ t : ℕ, 1 ≤ t ∧ t ≤ T ∧ (ω t).2 ≠ (ω 0).2 := by
  change hittingAfter _ _ 1 ω ≤ WithTop.some T ↔ _; rw [hittingAfter_le_iff]; simp [and_assoc]

/-- Excursion jump times `τ_0 = 0`, `τ_{k+1} = inf {t > τ_k | X^loop_t ≠ X^loop_{τ_k}}`. -/
noncomputable def loopJumpTime {ℓ : ℕ} : ℕ → (ℕ → LoopState ℓ) → WithTop ℕ
  | 0, _ => 0
  | k + 1, ω => seqStop (loopJumpTime k) loopFirstExit ω

@[simp, grind =] theorem loopJumpTime_zero {ℓ : ℕ} (ω : ℕ → LoopState ℓ) :
    loopJumpTime 0 ω = 0 := by rfl
theorem loopJumpTime_succ_of_eq_top {ℓ : ℕ} {k : ℕ} {ω : ℕ → LoopState ℓ}
    (hk : loopJumpTime k ω = ⊤) : loopJumpTime (k + 1) ω = ⊤ := by
  simp [loopJumpTime, seqStop, hk]
theorem loopJumpTime_succ_of_eq_coe {ℓ : ℕ} {k m : ℕ} {ω : ℕ → LoopState ℓ}
    (hk : loopJumpTime k ω = (m : WithTop ℕ)) :
    loopJumpTime (k + 1) ω = (m : WithTop ℕ) + loopFirstExit ((shift (LoopState ℓ))^[m] ω) := by
  simp [loopJumpTime, seqStop, hk]

theorem loopJumpTime_lt_succ_of_ne_top {ℓ : ℕ} {k : ℕ} {ω : ℕ → LoopState ℓ}
    (hk : loopJumpTime k ω ≠ ⊤) : loopJumpTime k ω < loopJumpTime (k + 1) ω := by
  cases h : loopJumpTime k ω with
  | top => exact absurd h hk
  | coe m =>
    rw [loopJumpTime_succ_of_eq_coe h]
    have h1 : (1 : WithTop ℕ) ≤ loopFirstExit ((shift (LoopState ℓ))^[m] ω) :=
      one_le_loopFirstExit _
    exact lt_of_lt_of_le (by rw [← Nat.cast_add_one]; exact Nat.cast_lt.mpr (Nat.lt_succ_self m))
      (add_le_add_right h1 _)

theorem coe_le_loopJumpTime {ℓ : ℕ} (k : ℕ) (ω : ℕ → LoopState ℓ) :
    (k : WithTop ℕ) ≤ loopJumpTime k ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    by_cases hk : loopJumpTime k ω = ⊤
    · rw [loopJumpTime_succ_of_eq_top hk]; exact le_top
    · have hlt := lt_of_le_of_lt ih (loopJumpTime_lt_succ_of_ne_top hk)
      cases hnext : loopJumpTime (k + 1) ω with
      | top => exact le_top
      | coe r => rw [hnext] at hlt; exact Nat.cast_le.mpr (Nat.cast_lt.mp hlt)

theorem loopJumpTime_mono {ℓ : ℕ} (ω : ℕ → LoopState ℓ) : Monotone (fun k ↦ loopJumpTime k ω) :=
  monotone_nat_of_le_succ fun k ↦ by
    by_cases hk : loopJumpTime k ω = ⊤
    · rw [loopJumpTime_succ_of_eq_top hk]; exact le_top
    · exact (loopJumpTime_lt_succ_of_ne_top hk).le

theorem isStoppingTime_loopJumpTime (ℓ k : ℕ) :
    IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ)) (loopJumpTime k) := by
  induction k with
  | zero => exact isStoppingTime_const _ 0
  | succ k ih => exact isStoppingTime_seqStop ih (isStoppingTime_loopFirstExit ℓ)

private lemma loopKernel_stay_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : ℝ) (B : PreBackbone ℓ)
    (i : Fin (ℓ + 1)) {L : ℕ} (hL : B.loops i ≤ L) :
    loopKernel ℓ p (B, i) {s' | s'.2 = i} ≤ ENNReal.ofReal ((L + 1 : ℝ) / (L + 2 : ℝ)) := by
  have hstep_le : ∀ B' : PreBackbone ℓ, B'.loops i ≤ L + 1 → loopWalkStep B' i {s' | s'.2 = i} ≤
      ENNReal.ofReal ((L + 1 : ℝ) / (L + 2 : ℝ)) := fun B' hB' ↦ by
    have hd1 : 1 ≤ B'.edgeDeg i := B'.one_le_edgeDeg hℓ i
    have hcard1 : 1 ≤ (pathNeighbors ℓ i).card := by
      have hcp := card_pathNeighbors_of_one_le hℓ i; split_ifs at hcp <;> omega
    rw [← lintegral_indicator_one (DiscreteMeasurableSpace.forall_measurableSet _),
      lintegral_loopWalkStep, ite_eq_right (by omega),
      Finset.sum_eq_zero fun j hj ↦ by
        simp [show j ≠ i from fun h ↦ not_mem_pathNeighbors_self i (h ▸ hj)],
      zero_add]
    simp only [mem_ofPred_eq, indicator_of_mem, Pi.one_apply, mul_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have hd_ge : (1 : ℝ) + B'.loops i ≤ B'.edgeDeg i := by
      rw [B'.edgeDeg_def]; exact_mod_cast Nat.add_le_add_right hcard1 _
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (B'.loops i : ℝ) ≤ L + 1 by exact_mod_cast hB']
  rw [loopKernel_apply, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  refine (add_le_add
    (mul_le_mul_right (hstep_le (B.addLoop i) (by rw [B.loops_addLoop_self]; omega)) _)
    (mul_le_mul_right (hstep_le B (by omega)) _)).trans_eq ?_
  rw [← add_mul, ← ENNReal.ofReal_add (clamp_loop_nonneg p) (one_sub_clamp_loop_nonneg p)]; simp

private lemma loopLaw_stay_telescoping_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : ℝ) (i : Fin (ℓ + 1)) :
    ∀ (M L : ℕ) (B : PreBackbone ℓ), B.loops i ≤ L →
      loopLaw ℓ p B i {ω | ∀ t ≤ M, (ω t).2 = i ∧ (ω t).1.loops i ≤ L + t} ≤
        ENNReal.ofReal ((L + 1 : ℝ) / (L + 1 + M : ℝ))
  | 0, L, B, _ => by
    simp only [Nat.cast_zero, add_zero, div_self (by positivity : (L + 1 : ℝ) ≠ 0),
      ENNReal.ofReal_one]
    exact prob_le_one
  | M + 1, L, B, hBL => by
    let E (L' M' : ℕ) : Set (ℕ → LoopState ℓ) :=
      {ω | ∀ t ≤ M', (ω t).2 = i ∧ (ω t).1.loops i ≤ L' + t}
    have hmeasE : MeasurableSet (E (L + 1) M) := by
      have : E (L + 1) M = ⋂ t ∈ Finset.Iic M,
          {ω | (ω t).2 = i ∧ (ω t).1.loops i ≤ L + 1 + t} := by ext ω; simp [E]
      rw [this]; exact Finset.measurableSet_biInter _ fun t _ ↦
        measurableSet_loopCoord t (fun s ↦ s.2 = i ∧ s.1.loops i ≤ L + 1 + t)
    have hsub : {ω : ℕ → LoopState ℓ | ∀ t ≤ M + 1, (ω t).2 = i ∧ (ω t).1.loops i ≤ L + t} ⊆
        (shift (LoopState ℓ)) ⁻¹' E (L + 1) M := fun ω hω t ht ↦ by
      simpa [shift_apply, show L + 1 + t = L + (t + 1) by omega] using hω (t + 1) (by omega)
    refine (measure_mono hsub).trans ?_
    rw [loopLaw_shift_one p B i hmeasE]
    have hpt : ∀ᵐ s' ∂loopKernel ℓ p (B, i), loopLaw ℓ p s'.1 s'.2 (E (L + 1) M) ≤
        ({s'' : LoopState ℓ | s''.2 = i}).indicator
          (fun _ ↦ ENNReal.ofReal ((L + 2 : ℝ) / (L + 2 + M : ℝ))) s' := by
      filter_upwards [ae_loopKernel_loopValidStep p (B, i)] with s' hs'_val
      have hs'_loops : s'.1.loops i ≤ L + 1 := by
        have h1 := hs'_val.2.1; dsimp only at h1; omega
      by_cases hs' : s'.2 = i
      · simp only [mem_ofPred_eq, hs', indicator_of_mem]
        exact (loopLaw_stay_telescoping_le hℓ p i M (L + 1) s'.1 hs'_loops).trans_eq
          (by congr 1; push_cast; ring)
      · simp only [mem_ofPred_eq, hs', not_false_eq_true, indicator_of_notMem, nonpos_iff_eq_zero]
        refine measure_mono_null (t := {ω | ¬ω 0 = (s'.1, s'.2)})
          (fun ω hω h0 ↦ hs' ?_) (ae_iff.mp (loopLaw_ae_zero ℓ p s'.1 s'.2))
        have hpos := (hω 0 (Nat.zero_le M)).1; rwa [h0] at hpos
    refine (lintegral_mono_ae hpt).trans ?_
    rw [lintegral_indicator_const (DiscreteMeasurableSpace.forall_measurableSet _)]
    refine (mul_le_mul_right (loopKernel_stay_le hℓ p B i hBL) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1
    rw [show (L : ℝ) + 1 + ((M + 1 : ℕ) : ℝ) = (L : ℝ) + 2 + M by push_cast; ring]; field_simp

theorem ae_loopFirstExit_ne_top {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : ℝ) (B₀ : PreBackbone ℓ)
    (i₀ : Fin (ℓ + 1)) : ∀ᵐ ω ∂loopLaw ℓ p B₀ i₀, loopFirstExit ω ≠ ⊤ := by
  have hle_M : ∀ M : ℕ, loopLaw ℓ p B₀ i₀ {ω | loopFirstExit ω = ⊤} ≤
      ENNReal.ofReal ((B₀.loops i₀ + 1 : ℝ) / (B₀.loops i₀ + 1 + M : ℝ)) := fun M ↦ by
    let E := {ω : ℕ → LoopState ℓ | ∀ t ≤ M, (ω t).2 = i₀ ∧ (ω t).1.loops i₀ ≤ B₀.loops i₀ + t}
    have hae_sub : ∀ᵐ ω ∂loopLaw ℓ p B₀ i₀, loopFirstExit ω = ⊤ → ω ∈ E := by
      filter_upwards [loopLaw_ae_zero ℓ p B₀ i₀, ae_loopLaw_loopValidStep p B₀ i₀]
        with ω h0 hstep htop
      have hstay : ∀ t : ℕ, (ω t).2 = i₀ := fun t ↦ by
        rcases eq_or_ne t 0 with rfl | ht0
        · simp [h0]
        · by_contra hne
          exact WithTop.coe_ne_top (top_le_iff.mp (htop ▸ loopFirstExit_le_coe_iff.mpr
            ⟨t, Nat.pos_of_ne_zero ht0, le_rfl, by rwa [h0]⟩))
      intro t _; refine ⟨hstay t, ?_⟩
      induction t with
      | zero => simp [h0]
      | succ t ih => have h1 := (hstep t).2.1; rw [hstay t] at h1; omega
    have hdiff : loopLaw ℓ p B₀ i₀ ({ω | loopFirstExit ω = ⊤} \ E) = 0 :=
      measure_mono_null (t := {ω | ¬(loopFirstExit ω = ⊤ → ω ∈ E)})
        (fun _ ⟨h1, h2⟩ himp ↦ h2 (himp h1)) (ae_iff.mp hae_sub)
    exact ((measure_le_inter_add_sdiff _ _ E).trans
      (add_le_add_left (measure_mono inter_subset_right) _)).trans
      (by rw [hdiff, add_zero]; exact loopLaw_stay_telescoping_le hℓ p i₀ M _ B₀ le_rfl)
  rw [ae_iff]; simp only [ne_eq, Classical.not_not]
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_) zero_le
  rw [zero_add]; obtain ⟨M, hM⟩ := exists_nat_gt ((B₀.loops i₀ + 1 : ℝ) / (ε : ℝ))
  have hε_pos : (0 : ℝ) < ε := by exact_mod_cast hε
  have hdiv : (B₀.loops i₀ + 1 : ℝ) / (B₀.loops i₀ + 1 + M : ℝ) ≤ (ε : ℝ) := by
    rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hε_pos] at hM; nlinarith
  exact (hle_M M).trans ((ENNReal.ofReal_le_ofReal hdiv).trans (by simp))

theorem ae_loopJumpTime_ne_top {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (p : ℝ) (B₀ : PreBackbone ℓ)
    (i₀ : Fin (ℓ + 1)) (k : ℕ) : ∀ᵐ ω ∂loopLaw ℓ p B₀ i₀, loopJumpTime k ω ≠ ⊤ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [loopLaw_def] at ih ⊢
    exact ae_seqStop_ne_top (loopKernel ℓ p) (isStoppingTime_loopJumpTime ℓ k)
      (isStoppingTime_loopFirstExit ℓ) ih (fun s ↦ ae_loopFirstExit_ne_top hℓ p s.1 s.2)

/-- Embedded walk `Y_k := X^loop_{τ_k}` on `{0, ..., ℓ}`. -/
noncomputable def loopEmbeddedWalk {ℓ : ℕ} (k : ℕ) (ω : ℕ → LoopState ℓ) : Fin (ℓ + 1) :=
  (stoppedValue (fun (n : ℕ) (w : ℕ → LoopState ℓ) ↦ w n) (loopJumpTime k) ω).2

theorem loopEmbeddedWalk_def {ℓ : ℕ} (k : ℕ) (ω : ℕ → LoopState ℓ) :
    loopEmbeddedWalk k ω =
      (stoppedValue (fun (n : ℕ) (w : ℕ → LoopState ℓ) ↦ w n) (loopJumpTime k) ω).2 := by rfl

theorem measurable_loopEmbeddedWalk_stopped (ℓ k : ℕ) :
    Measurable[(isStoppingTime_loopJumpTime ℓ k).measurableSpace]
      (loopEmbeddedWalk k (ℓ := ℓ)) := by
  have hY := (Filtration.adapted_piLE (X := fun _ : ℕ ↦ LoopState ℓ)).measurable_stoppedValue
    (isStoppingTime_loopJumpTime ℓ k)
  exact measurable_snd.comp hY

/-- Hitting time `σ := inf {k > 0 | Y_k = 0}` of vertex `0` by the embedded walk. -/
noncomputable def loopEmbeddedZeroHit {ℓ : ℕ} : (ℕ → LoopState ℓ) → WithTop ℕ :=
  hittingAfter (fun k (w : ℕ → LoopState ℓ) ↦ (loopEmbeddedWalk k w).1) {0} 1

theorem etaLoopZero_eq_loopJumpTime_zeroHit {ℓ : ℕ} {ω : ℕ → LoopState ℓ} (h0 : (ω 0).2.1 ≠ 0) :
    etaLoopZero ω =
      match loopEmbeddedZeroHit ω with
      | ⊤ => ⊤
      | (k : ℕ) => withTopNatToENat (loopJumpTime k ω) := by
  have hcover : ∀ t : ℕ, ∃ k ≤ t,
      loopJumpTime k ω ≤ (t : WithTop ℕ) ∧ (t : WithTop ℕ) < loopJumpTime (k + 1) ω := fun t ↦ by
    have hPt1 : (t : WithTop ℕ) < loopJumpTime (t + 1) ω :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self t)) (coe_le_loopJumpTime (t + 1) ω)
    classical
    let hex : ∃ k, (t : WithTop ℕ) < loopJumpTime k ω := ⟨t + 1, hPt1⟩
    let k1 := Nat.find hex
    have hk1_spec : (t : WithTop ℕ) < loopJumpTime k1 ω := Nat.find_spec hex
    have hk1_pos : 1 ≤ k1 := by
      by_contra! hk0; rw [show k1 = 0 by omega, loopJumpTime_zero] at hk1_spec
      exact not_lt_bot hk1_spec
    have hk1_le : k1 ≤ t + 1 := Nat.find_min' hex hPt1
    refine ⟨k1 - 1, by omega, ?_, by rwa [Nat.sub_add_cancel hk1_pos]⟩
    by_contra! hlt; exact Nat.find_min hex (by omega : k1 - 1 < k1) hlt
  have hstop_coe : ∀ {k m : ℕ}, loopJumpTime k ω = WithTop.some m →
      loopEmbeddedWalk k ω = (ω m).2 := fun h ↦ by
    dsimp only [loopEmbeddedWalk, stoppedValue]; rw [h]; rfl
  have hconst_seg : ∀ {k t : ℕ}, loopJumpTime k ω ≤ (t : WithTop ℕ) →
      (t : WithTop ℕ) < loopJumpTime (k + 1) ω → (ω t).2 = loopEmbeddedWalk k ω := by
    intro k t hle hlt
    cases h : loopJumpTime k ω with
    | top => exact absurd (top_le_iff.mp (h ▸ hle)) WithTop.coe_ne_top
    | coe m =>
      rw [h] at hle; rw [hstop_coe h]
      rcases eq_or_lt_of_le (Nat.cast_le.mp hle) with rfl | hm_lt
      · rfl
      · by_contra hne; rw [loopJumpTime_succ_of_eq_coe h] at hlt
        have hex : loopFirstExit ((shift (LoopState ℓ))^[m] ω) ≤ ((t - m : ℕ) : WithTop ℕ) :=
          loopFirstExit_le_coe_iff.mpr ⟨t - m, by omega, le_rfl,
            by simp only [shift_iterate_apply, zero_add, Nat.sub_add_cancel hm_lt.le]; exact hne⟩
        exact not_lt_of_ge ((add_le_add_right hex _).trans
          (by rw [← Nat.cast_add, Nat.add_sub_of_le hm_lt.le])) hlt
  apply le_antisymm
  · cases hσ : loopEmbeddedZeroHit ω with
    | top => simp
    | coe k =>
      have hk_mem := hittingAfter_mem_set_of_ne_top
        (u := fun j (w : ℕ → LoopState ℓ) ↦ (loopEmbeddedWalk j w).1) (s := {0}) (n := 1)
        (ω := ω) (by change loopEmbeddedZeroHit ω ≠ ⊤; rw [hσ]; exact WithTop.coe_ne_top)
      have hk_ge := le_hittingAfter
        (u := fun j (w : ℕ → LoopState ℓ) ↦ (loopEmbeddedWalk j w).1) (s := {0}) (n := 1) ω
      change loopEmbeddedZeroHit ω ≥ _ at hk_ge; rw [hσ] at hk_ge
      have hk_val : (loopEmbeddedWalk k ω).1 = 0 := by
        rwa [show (hittingAfter (fun j (w : ℕ → LoopState ℓ) ↦ (loopEmbeddedWalk j w).1)
          {0} 1 ω).untopA = k by change (loopEmbeddedZeroHit ω).untopA = k; rw [hσ]; rfl,
          mem_singleton_iff] at hk_mem
      cases hτ : loopJumpTime k ω with
      | top => dsimp only; rw [hτ, withTopNatToENat_top]; exact le_top
      | coe t =>
        dsimp only; rw [hτ, withTopNatToENat_some]
        have hle := coe_le_loopJumpTime k ω; rw [hτ] at hle
        exact etaLoopZero_le_coe_iff.mpr ⟨t, (Nat.cast_le.mp hk_ge).trans (Nat.cast_le.mp hle),
          le_rfl, by rw [← hstop_coe hτ, hk_val]⟩
  · rw [etaLoopZero_def]; refine le_iInf₂ fun t ⟨_, hwt⟩ ↦ ?_
    obtain ⟨k, _, hle, hlt⟩ := hcover t
    have hYk : (loopEmbeddedWalk k ω).1 = 0 := by rw [← hconst_seg hle hlt, hwt]
    have hk1 : 1 ≤ k := by
      rcases eq_or_ne k 0 with rfl | _
      · rw [hstop_coe rfl] at hYk; exact absurd hYk h0
      · omega
    have hσ_le : loopEmbeddedZeroHit ω ≤ (k : WithTop ℕ) :=
      hittingAfter_le_of_mem hk1 (mem_singleton_iff.mpr hYk)
    cases hσ : loopEmbeddedZeroHit ω with
    | top => exact absurd (top_le_iff.mp (hσ ▸ hσ_le)) WithTop.coe_ne_top
    | coe k₀ =>
      rw [hσ] at hσ_le
      have hτ_le : loopJumpTime k₀ ω ≤ (t : WithTop ℕ) :=
        (loopJumpTime_mono ω (Nat.cast_le.mp hσ_le)).trans hle
      cases hτ0 : loopJumpTime k₀ ω with
      | top => rw [hτ0] at hτ_le; exact absurd (top_le_iff.mp hτ_le) WithTop.coe_ne_top
      | coe t₀ =>
        dsimp only; rw [hτ0, withTopNatToENat_some]
        rw [hτ0] at hτ_le
        exact_mod_cast Nat.cast_le.mp hτ_le

/-- Strong Markov conditional expectation identity for `loopLaw` at a stopping time `τ`. -/
theorem loopLaw_condExp_indicator_stoppedValue_shift {ℓ : ℕ} (p : ℝ) (B₀ : PreBackbone ℓ)
    (i₀ : Fin (ℓ + 1)) {τ : (ℕ → LoopState ℓ) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ)) τ)
    {E : Set (ℕ → LoopState ℓ)} (hE : MeasurableSet E) :
    (loopLaw ℓ p B₀ i₀)[
        ({ω | τ ω ≠ ⊤} ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E).indicator 1
        | hτ.measurableSpace] =ᵐ[loopLaw ℓ p B₀ i₀]
      ({ω | τ ω ≠ ⊤}).indicator fun ω ↦
        (loopLaw ℓ p (stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω).1
          (stoppedValue (fun n (u : ℕ → LoopState ℓ) ↦ u n) τ ω).2).real E := by
  rw [loopLaw_def]
  refine (Measure.condExp_indicator_stoppedValue_shift_iterate_markovChainLaw
    (Measure.dirac (B₀, i₀)) (loopKernel ℓ p) hτ hE).trans (ae_of_all _ fun ω ↦ ?_)
  by_cases hfin : ω ∈ {u : ℕ → LoopState ℓ | τ u ≠ ⊤}
  · simp [hfin, loopLaw_def]
  · simp [hfin]

/-- Real-valued strong Markov upper bound for `loopLaw` at a stopping time `τ`. -/
theorem loopLaw_inter_shift_real_le {ℓ : ℕ} (p : ℝ) (B₀ : PreBackbone ℓ)
    (i₀ : Fin (ℓ + 1)) {τ : (ℕ → LoopState ℓ) → WithTop ℕ}
    (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ)) τ)
    {A : Set (ℕ → LoopState ℓ)} (hA : MeasurableSet[hτ.measurableSpace] A)
    {E : Set (ℕ → LoopState ℓ)} (hE : MeasurableSet E) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ ω ∈ A ∩ {ω | τ ω ≠ ⊤},
      (loopLaw ℓ p (stoppedValue (fun n (w : ℕ → LoopState ℓ) ↦ w n) τ ω).1
        (stoppedValue (fun n (w : ℕ → LoopState ℓ) ↦ w n) τ ω).2).real E ≤ c) :
    (loopLaw ℓ p B₀ i₀).real (A ∩ {ω | τ ω ≠ ⊤} ∩
        stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E) ≤
      c * (loopLaw ℓ p B₀ i₀).real (A ∩ {ω | τ ω ≠ ⊤}) := by
  let S := A ∩ {ω | τ ω ≠ ⊤}
  have hS : MeasurableSet S :=
    (hτ.measurableSpace_le _ hA).inter ((hτ.measurable' (measurableSet_singleton ⊤)).compl)
  have hsm := Measure.markovChainLaw_inter_preimage_stoppedValue_shift_iterate
    (Measure.dirac (B₀, i₀)) (loopKernel ℓ p) hτ hA hE
  have hle : loopLaw ℓ p B₀ i₀ (S ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ ⁻¹' E) ≤
      ENNReal.ofReal c * loopLaw ℓ p B₀ i₀ S := by
    rw [loopLaw_def, hsm]
    refine (lintegral_mono_ae (g := fun _ ↦ ENNReal.ofReal c)
      (ae_restrict_of_forall_mem hS fun ω hω ↦ ?_)).trans ?_
    · rw [← loopLaw_def, ← ENNReal.ofReal_toReal (measure_ne_top _ E)]
      exact ENNReal.ofReal_le_ofReal (hbound ω hω)
    · rw [lintegral_const, Measure.restrict_apply_univ]
  have hr := ENNReal.toReal_mono
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ S)) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc, ← measureReal_def, ← measureReal_def] at hr

private lemma loopKernel_hitZeroBeforeLast_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (p : ℝ) (B : PreBackbone ℓ) :
    (loopKernel ℓ p).ennrealHitBeforeProb {s | s.2.1 = 0} {s | s.2.1 = ℓ}
        (B, ⟨ℓ - 1, by omega⟩) ≤ ENNReal.ofReal (1 / (ℓ : ℝ)) := by
  let Bset : Set (LoopState ℓ) := {s | s.2.1 = 0}
  let Cset : Set (LoopState ℓ) := {s | s.2.1 = ℓ}
  let g : LoopState ℓ → ℝ≥0∞ := fun s ↦ ENNReal.ofReal (((ℓ : ℝ) - (s.2.1 : ℝ)) / ℓ)
  have hB_ge : ∀ s ∈ Bset \ Cset, 1 ≤ g s := fun s ⟨hsB, _⟩ ↦ by
    have hs0 : s.2.1 = 0 := hsB; simp [g, hs0, show (ℓ : ℝ) ≠ 0 by positivity]
  have hwalk_eq : ∀ (B' : PreBackbone ℓ) (i : Fin (ℓ + 1)), i.1 ≠ 0 → i.1 ≠ ℓ →
      ∫⁻ s', g s' ∂loopWalkStep B' i = g (B', i) := fun B' i hi0 hiℓ ↦ by
    have hd1 : 1 ≤ B'.edgeDeg i := B'.one_le_edgeDeg (by omega) i
    rw [lintegral_loopWalkStep, ite_eq_right (by omega)]
    have hpn : pathNeighbors ℓ i = {⟨i.1 - 1, by omega⟩, ⟨i.1 + 1, by omega⟩} := by
      ext j; simp only [mem_pathNeighbors_iff, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff]; omega
    rw [hpn, Finset.sum_pair (fun h ↦ by
      have hv := congrArg Fin.val h; dsimp only at hv; omega)]
    dsimp only [g]
    have hloops_r : (B'.loops i : ℝ) = (B'.edgeDeg i : ℝ) - 2 := by
      have hdeg := B'.edgeDeg_of_one_le (by omega) i
      rw [ite_eq_right hi0, ite_eq_right hiℓ] at hdeg
      linarith [show (B'.edgeDeg i : ℝ) = 2 + B'.loops i by exact_mod_cast hdeg]
    have hnn1 : 0 ≤ ((ℓ : ℝ) - ((i.1 - 1 : ℕ) : ℝ)) / ℓ :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : i.1 - 1 ≤ ℓ))) (by positivity)
    have hnn2 : 0 ≤ ((ℓ : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ℓ :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : i.1 + 1 ≤ ℓ))) (by positivity)
    have hnn3 : 0 ≤ ((ℓ : ℝ) - (i.1 : ℝ)) / ℓ :=
      div_nonneg (sub_nonneg.mpr (by exact_mod_cast (Nat.lt_succ_iff.mp i.2))) (by positivity)
    have hd_pos : (0 : ℝ) < B'.edgeDeg i := Nat.cast_pos.mpr (by omega)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (mul_nonneg (by positivity) hnn1) (mul_nonneg (by positivity) hnn2),
      ← ENNReal.ofReal_add
        (add_nonneg (mul_nonneg (by positivity) hnn1) (mul_nonneg (by positivity) hnn2))
        (mul_nonneg (by positivity) hnn3)]
    congr 1
    have hm1 : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (Nat.pos_of_ne_zero hi0)
    have hp1 : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; ring
    change 1 / (B'.edgeDeg i : ℝ) * (((ℓ : ℝ) - ((i.1 - 1 : ℕ) : ℝ)) / ℓ) +
      1 / (B'.edgeDeg i : ℝ) * (((ℓ : ℝ) - ((i.1 + 1 : ℕ) : ℝ)) / ℓ) +
      (B'.loops i : ℝ) / (B'.edgeDeg i : ℝ) * (((ℓ : ℝ) - (i.1 : ℝ)) / ℓ) = _
    rw [hm1, hp1, hloops_r]; field_simp [hd_pos.ne', show (ℓ : ℝ) ≠ 0 by positivity]; ring
  have hsuper : ∀ s ∉ Bset ∪ Cset, ∫⁻ s', g s' ∂loopKernel ℓ p s ≤ g s := fun s hs ↦ by
    rw [lintegral_loopKernel, hwalk_eq (s.1.addLoop s.2) s.2 (fun h ↦ hs (Or.inl h))
      (fun h ↦ hs (Or.inr h)), hwalk_eq s.1 s.2 (fun h ↦ hs (Or.inl h)) (fun h ↦ hs (Or.inr h)),
      ← add_mul, ← ENNReal.ofReal_add (clamp_loop_nonneg p) (one_sub_clamp_loop_nonneg p)]
    simp [g]
  refine (Kernel.ennrealHitBeforeProb_le_of_superharmonic (loopKernel ℓ p)
    (DiscreteMeasurableSpace.forall_measurableSet Bset)
    (DiscreteMeasurableSpace.forall_measurableSet Cset) (measurable_of_countable g) hB_ge hsuper
    (B, ⟨ℓ - 1, by omega⟩)).trans_eq ?_
  have hsub : ((ℓ - 1 : ℕ) : ℝ) = (ℓ : ℝ) - 1 := by exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ℓ)
  simp [g, hsub]

/-- Gambler's-ruin excursion bound from `⟨ℓ - 1, _⟩`: either the loop process hits `0` before
returning to `Fin.last ℓ` (probability `≤ 1 / ℓ`), or it returns to `Fin.last ℓ` with backbone
edge degree at least `B₁.edgeDeg (Fin.last ℓ)`. -/
theorem loopLaw_predLast_hitZero_le {ℓ : ℕ} (hℓ : 2 ≤ ℓ) (p : ℝ) (T : ℕ)
    {B₁ : PreBackbone ℓ} (hB₁ : B₁.IsBackbone) {H : ℝ} (hH0 : 0 ≤ H) (hH1 : H ≤ 1)
    (hH : ∀ B₂ : PreBackbone ℓ, B₂.IsBackbone →
      B₁.edgeDeg (Fin.last ℓ) ≤ B₂.edgeDeg (Fin.last ℓ) →
      (loopLaw ℓ p B₂ (Fin.last ℓ)).real {ω | etaLoopZero ω ≤ (T : ℕ∞)} ≤ H) :
    (loopLaw ℓ p B₁ ⟨ℓ - 1, by omega⟩).real {ω | etaLoopZero ω ≤ (T : ℕ∞)} ≤
      1 / (ℓ : ℝ) + (1 - 1 / (ℓ : ℝ)) * H := by
  let i₁ : Fin (ℓ + 1) := ⟨ℓ - 1, by omega⟩
  let μ := loopLaw ℓ p B₁ i₁
  let Bset : Set (LoopState ℓ) := {s | s.2.1 = 0}
  let Cset : Set (LoopState ℓ) := {s | s.2.1 = ℓ}
  let τB := hittingAfter (fun t (w : ℕ → LoopState ℓ) ↦ w t) Bset 0
  let τC := hittingAfter (fun t (w : ℕ → LoopState ℓ) ↦ w t) Cset 0
  let τ₂ := hittingAfter (fun t (w : ℕ → LoopState ℓ) ↦ w t) (Bset ∪ Cset) 0
  have hτ₂ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ LoopState ℓ)) τ₂ :=
    Filtration.adapted_piLE.isStoppingTime_hittingAfter
      (DiscreteMeasurableSpace.forall_measurableSet _)
  let Y₂ := stoppedValue (fun n (w : ℕ → LoopState ℓ) ↦ w n) τ₂
  let A_ret : Set (ℕ → LoopState ℓ) :=
    {ω | Y₂ ω ∈ {s : LoopState ℓ | s.2 = Fin.last ℓ ∧ s.1.IsBackbone ∧
      B₁.edgeDeg (Fin.last ℓ) ≤ s.1.edgeDeg (Fin.last ℓ)}}
  have hA_ret : MeasurableSet[hτ₂.measurableSpace] A_ret :=
    ((Filtration.adapted_piLE (X := fun _ : ℕ ↦ LoopState ℓ)).measurable_stoppedValue hτ₂)
      (DiscreteMeasurableSpace.forall_measurableSet _)
  let E_T : Set (ℕ → LoopState ℓ) := {ω | etaLoopZero ω ≤ (T : ℕ∞)}
  have hE_T : MeasurableSet E_T := measurableSet_etaLoopZero_le_coe ℓ T
  let H_bef : Set (ℕ → LoopState ℓ) := hitBeforeEvent Bset Cset
  let S_ret := A_ret ∩ {ω | τ₂ ω ≠ ⊤}
  have hS_ret : MeasurableSet S_ret :=
    (hτ₂.measurableSpace_le _ hA_ret).inter ((hτ₂.measurable' (measurableSet_singleton ⊤)).compl)
  have hdisj : Disjoint H_bef S_ret := Set.disjoint_left.mpr fun ω hbef ⟨hA, hfin⟩ ↦ by
    cases hτ2 : τ₂ ω with
    | top => exact hfin hτ2
    | coe m =>
      have hYm : Y₂ ω = ω m := by dsimp only [Y₂, stoppedValue]; rw [hτ2]; rfl
      have hmC : ω m ∈ Cset := by change (ω m).2.1 = ℓ; rw [← hYm, hA.1, Fin.val_last]
      have hτB_lt : τB ω < (m : WithTop ℕ) :=
        (mem_hitBeforeEvent_iff.mp hbef).trans_le (hittingAfter_le_of_mem (Nat.zero_le m) hmC)
      cases hτB : τB ω with
      | top => rw [hτB] at hτB_lt; exact not_top_lt hτB_lt
      | coe k =>
        rw [hτB] at hτB_lt
        have hk_mem := hittingAfter_mem_set_of_ne_top (u := fun t (w : ℕ → LoopState ℓ) ↦ w t)
          (s := Bset) (n := 0) (ω := ω) (by change τB ω ≠ ⊤; rw [hτB]; exact WithTop.coe_ne_top)
        rw [show (τB ω).untopA = k by rw [hτB]; rfl] at hk_mem
        have hτ2_le : τ₂ ω ≤ (k : WithTop ℕ) :=
          hittingAfter_le_of_mem (Nat.zero_le k) (Or.inl hk_mem)
        rw [hτ2] at hτ2_le; exact not_lt_of_ge hτ2_le hτB_lt
  let Good := {ω : ℕ → LoopState ℓ | ω 0 = (B₁, i₁) ∧ ∀ t : ℕ, LoopValidStep (ω t) (ω (t + 1))}
  have hGood_ae : ∀ᵐ ω ∂μ, ω ∈ Good :=
    (loopLaw_ae_zero ℓ p B₁ i₁).and (ae_loopLaw_loopValidStep p B₁ i₁)
  have hsub : E_T ∩ Good ⊆
      H_bef ∪ (S_ret ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₂ ⁻¹' E_T) := by
    intro ω ⟨hET, h0, hstep⟩
    by_cases hbef : ω ∈ H_bef
    · exact Or.inl hbef
    · right
      have hle_BC : τC ω ≤ τB ω := le_of_not_gt (mem_hitBeforeEvent_iff.not.mp hbef)
      obtain ⟨t₀, _, _, ht0⟩ := etaLoopZero_le_coe_iff.mp hET
      have hτ2_le : τ₂ ω ≤ (t₀ : WithTop ℕ) :=
        hittingAfter_le_of_mem (Nat.zero_le t₀) (Or.inl ht0)
      cases hτ2 : τ₂ ω with
      | top => rw [hτ2] at hτ2_le; exact absurd (top_le_iff.mp hτ2_le) WithTop.coe_ne_top
      | coe m =>
        have hfin : τ₂ ω ≠ ⊤ := by rw [hτ2]; exact WithTop.coe_ne_top
        have hmem_m := hittingAfter_mem_set_of_ne_top (u := fun t (w : ℕ → LoopState ℓ) ↦ w t)
          (s := Bset ∪ Cset) (n := 0) (ω := ω) hfin
        rw [show (τ₂ ω).untopA = m by rw [hτ2]; rfl] at hmem_m
        have hnot_lt : ∀ j < m, ω j ∉ Bset ∪ Cset := fun j hj hjmem ↦ by
          have hle := hittingAfter_le_of_mem
            (u := fun t (w : ℕ → LoopState ℓ) ↦ w t) (Nat.zero_le j) hjmem
          change τ₂ ω ≤ (j : WithTop ℕ) at hle; rw [hτ2] at hle
          exact not_lt_of_ge (Nat.cast_le.mp hle) hj
        have hmC : ω m ∈ Cset := hmem_m.elim (fun hmB ↦ by
          have hτC_m := hle_BC.trans (hittingAfter_le_of_mem (Nat.zero_le m) hmB)
          cases hτC : τC ω with
          | top => rw [hτC] at hτC_m; exact absurd (top_le_iff.mp hτC_m) WithTop.coe_ne_top
          | coe k =>
            have hkC := hittingAfter_mem_set_of_ne_top (u := fun t (w : ℕ → LoopState ℓ) ↦ w t)
              (s := Cset) (n := 0) (ω := ω) (by change τC ω ≠ ⊤; rw [hτC]; exact WithTop.coe_ne_top)
            rw [show (τC ω).untopA = k by rw [hτC]; rfl] at hkC; rw [hτC] at hτC_m
            exact (lt_or_eq_of_le (Nat.cast_le.mp hτC_m)).elim
              (fun hkm ↦ absurd (Or.inr hkC) (hnot_lt k hkm)) (fun heq ↦ heq ▸ hkC)) id
        have hYm : Y₂ ω = ω m := by dsimp only [Y₂, stoppedValue]; rw [hτ2]; rfl
        have hloops_m : ∀ j, B₁.loops j ≤ (ω m).1.loops j := fun j ↦
          (show B₁.loops j = (ω 0).1.loops j by rw [h0]).trans_le
            (loopValidStep_loops_mono hstep (Nat.zero_le m) j)
        have hAω : ω ∈ A_ret := by
          simp only [A_ret, mem_ofPred_eq, hYm]
          exact ⟨Fin.ext hmC, hB₁.mono (hloops_m _), B₁.edgeDeg_mono_loops (hloops_m _)⟩
        have hm_lt_t0 : m < t₀ := by
          rcases lt_trichotomy t₀ m with hlt | rfl | hgt
          · exact absurd (Or.inl ht0) (hnot_lt t₀ hlt)
          · have h0ℓ : (0 : ℕ) = ℓ := ht0.symm.trans hmC; omega
          · exact hgt
        have hsv_sh : stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₂ ω =
            (shift (LoopState ℓ))^[m] ω := by dsimp only [stoppedValue]; rw [hτ2]; rfl
        refine ⟨⟨hAω, hfin⟩, ?_⟩
        change etaLoopZero (stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₂ ω) ≤ (T : ℕ∞)
        rw [hsv_sh, etaLoopZero_le_coe_iff]
        refine ⟨t₀ - m, by omega, by omega, ?_⟩
        simp only [shift_iterate_apply, Nat.sub_add_cancel hm_lt_t0.le]; exact ht0
  have hnull : μ (E_T \ Good) = 0 := measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hGood_ae)
  have hET_le : μ.real E_T ≤
      μ.real H_bef +
        μ.real (S_ret ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₂ ⁻¹' E_T) :=
    (ENNReal.toReal_mono (measure_ne_top _ _)
      (((measure_le_inter_add_sdiff μ E_T Good).trans_eq (by rw [hnull, add_zero])).trans
        (measure_mono hsub))).trans (measureReal_union_le H_bef _)
  let xr := μ.real H_bef
  let yr := μ.real S_ret
  have hxr_le : xr ≤ 1 / (ℓ : ℝ) := by
    have hb : μ H_bef ≤ ENNReal.ofReal (1 / (ℓ : ℝ)) := by
      dsimp only [μ, H_bef]; rw [loopLaw_def, ← Kernel.ennrealHitBeforeProb_def]
      exact loopKernel_hitZeroBeforeLast_le hℓ p B₁
    have hr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    rwa [ENNReal.toReal_ofReal (by positivity), ← measureReal_def] at hr
  have hxy_le : xr + yr ≤ 1 := by
    rw [show xr + yr = μ.real (H_bef ∪ S_ret) from (measureReal_union hdisj hS_ret).symm,
      measureReal_def]
    exact (ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one).trans_eq ENNReal.toReal_one
  have hret_le : μ.real (S_ret ∩ stoppedValue (fun n ↦ (shift (LoopState ℓ))^[n]) τ₂ ⁻¹' E_T) ≤
      H * yr :=
    loopLaw_inter_shift_real_le p B₁ i₁ hτ₂ hA_ret hE_T hH0 fun ω ⟨hA, _⟩ ↦ by
      rw [hA.1]; exact hH _ hA.2.1 hA.2.2
  nlinarith [show 0 ≤ xr from measureReal_nonneg, show 0 ≤ yr from measureReal_nonneg]

end Excursions

end Papers.arxiv_1709_10506
