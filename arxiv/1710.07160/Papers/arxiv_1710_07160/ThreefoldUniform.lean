module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Fabio Bagagiolo and Rosario Maggistro,
"Hybrid thermostatic approximations of junctions for some optimal control problems on networks",
arXiv:1710.07160 (v3), https://arxiv.org/abs/1710.07160. Original paper copyright (c) 2019 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_1710_07160.Defs
public import Papers.arxiv_1710_07160.ThermostatDefs
public import Papers.arxiv_1710_07160.SingleBranchBounds
public import Papers.arxiv_1710_07160.SingleBranchDPP
public import Papers.arxiv_1710_07160.SingleBranchHJB
public import Papers.arxiv_1710_07160.ThreeThermostatHJB
public import Papers.arxiv_1710_07160.ThreefoldSwitching
public import Papers.arxiv_1710_07160.ViscosityHJB
public import Papers.arxiv_1710_07160.ViscosityComparison
public import Papers.arxiv_1710_07160.JunctionViscosity

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.LocallyConnected

/-!
# Threefold Uniform-Threshold Junction Control Problem, Characterization, and Limit

Formalizes the limit threefold junction optimal control problem on `ThreeStar` (`TR`), its
characterization (Theorem 4.2), and the uniform convergence of the uniform-threshold cyclic
thermostatic approximations `V_{ε,ε,ε}` (Theorem 4.3) from Section 4.1 of Bagagiolo and Maggistro
(`arXiv:1710.07160v3`), proved under standard Lean axioms.

## Source correspondence

* `\label{funzionevaloresogliefisse}` (`paper_siam_revised__3_.tex`): `ThreefoldTildeA`,
  `ThreefoldJunctionControl`, `IsAdmissibleJunctionControl`, `threefoldJunctionDynamics`,
  `threefoldJunctionCost`, `threefoldTrajCost`, `IsAdmissibleThreeStarTraj`,
  `threefoldJunctionVal`.
* Theorem 4.2 (`\label{T1}`, `\label{s6}`, `\label{s7}`, `\label{s8}`):
  `threefoldJunctionVal_junctionPt`, `threefoldJunctionVal_branchPt`,
  `continuous_threefoldJunctionVal`, `isBoundedThreeStar_threefoldJunctionVal`,
  `theorem_4_3_threefold_char`.
* Theorem 4.3 (`\label{limitsogliefisse}`, `\label{s16}`): `theorem_4_4_uniform_limit`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_1710_07160

/-! ### Section 1: Genuine Threefold Junction Optimal Control Problem on `ThreeStar` -/

section ThreefoldControlDefs

variable {A : Type*}

/-- Branch-entry admissible junction controls `\widetilde{A} = {(a, i) ∈ A × Fin 3 | 0 ≤ f i 0 a}`
at the threefold junction (`paper_siam.tex:533`). -/
def ThreefoldTildeA (f : Fin 3 → ℝ → A → ℝ) : Set (A × Fin 3) := {p | 0 ≤ f p.2 0 p.1}

@[grind =]
theorem mem_threefoldTildeA_iff {f : Fin 3 → ℝ → A → ℝ} {p : A × Fin 3} :
    p ∈ ThreefoldTildeA f ↔ 0 ≤ f p.2 0 p.1 := by rw [ThreefoldTildeA]; rfl

/-- Control alphabet `A(0) = A₀ ⊔ \widetilde{A}` at the threefold junction: `stay a` for cyclic
convexification triples `a : Fin 3 → A`, and `enter a i` for branch-entry pairs `(a, i)`. -/
inductive ThreefoldJunctionControl (A : Type*)
  | stay (a : Fin 3 → A) : ThreefoldJunctionControl A
  | enter (a : A) (i : Fin 3) : ThreefoldJunctionControl A

/-- Equivalence identifying `ThreefoldJunctionControl A` with `(Fin 3 → A) ⊕ (A × Fin 3)`. -/
def ThreefoldJunctionControl.equivSum (A : Type*) :
    ThreefoldJunctionControl A ≃ (Fin 3 → A) ⊕ (A × Fin 3) where
  toFun | .stay a => Sum.inl a | .enter a i => Sum.inr (a, i)
  invFun | Sum.inl a => .stay a | Sum.inr p => .enter p.1 p.2
  left_inv c := by cases c <;> rfl
  right_inv s := by rcases s with a | ⟨a, i⟩ <;> rfl

/-- Measurable space on `ThreefoldJunctionControl A` induced by `(Fin 3 → A) ⊕ (A × Fin 3)`. -/
instance instMeasurableSpaceThreefoldJunctionControl [MeasurableSpace A] :
    MeasurableSpace (ThreefoldJunctionControl A) :=
  MeasurableSpace.comap (ThreefoldJunctionControl.equivSum A) inferInstance

/-- Admissibility of a junction control `c ∈ A(0) = A₀ ∪ \widetilde{A}` (`paper_siam.tex:528–534`).
-/
def IsAdmissibleJunctionControl (f : Fin 3 → ℝ → A → ℝ) : ThreefoldJunctionControl A → Prop
  | .stay a => a ∈ threefoldA0 f
  | .enter a i => (a, i) ∈ ThreefoldTildeA f

@[simp, grind =] theorem isAdmissibleJunctionControl_stay (f : Fin 3 → ℝ → A → ℝ)
    (a : Fin 3 → A) : IsAdmissibleJunctionControl f (.stay a) ↔ a ∈ threefoldA0 f := by
  rw [IsAdmissibleJunctionControl]

@[simp, grind =] theorem isAdmissibleJunctionControl_enter (f : Fin 3 → ℝ → A → ℝ) (a : A)
    (i : Fin 3) : IsAdmissibleJunctionControl f (.enter a i) ↔ 0 ≤ f i 0 a := by
  rw [IsAdmissibleJunctionControl, mem_threefoldTildeA_iff]

/-- Junction dynamics `f₀(0, c)`: `0` on `A₀` and `f i 0 a` on `\widetilde{A}`
(`paper_siam.tex:537–542`). -/
def threefoldJunctionDynamics (f : Fin 3 → ℝ → A → ℝ) : ThreefoldJunctionControl A → ℝ
  | .stay _ => 0
  | .enter a i => f i 0 a

@[simp, grind =] theorem threefoldJunctionDynamics_stay (f : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) :
    threefoldJunctionDynamics f (.stay a) = 0 := by rw [threefoldJunctionDynamics]

@[simp, grind =] theorem threefoldJunctionDynamics_enter (f : Fin 3 → ℝ → A → ℝ) (a : A)
    (i : Fin 3) : threefoldJunctionDynamics f (.enter a i) = f i 0 a := by
  rw [threefoldJunctionDynamics]

/-- Junction running cost `ℓ₀(0, c)`: weighted cost `∑ i, μ_i ℓ_i(0, a_i)` on `A₀` and `ℓ_i(0, a)`
on `\widetilde{A}` (`paper_siam.tex:545–550`). -/
def threefoldJunctionCost (f ℓ : Fin 3 → ℝ → A → ℝ) : ThreefoldJunctionControl A → ℝ
  | .stay a => ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)
  | .enter a i => ℓ i 0 a

@[simp, grind =] theorem threefoldJunctionCost_stay (f ℓ : Fin 3 → ℝ → A → ℝ) (a : Fin 3 → A) :
    threefoldJunctionCost f ℓ (.stay a) = ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := by
  rw [threefoldJunctionCost]

@[simp, grind =] theorem threefoldJunctionCost_enter (f ℓ : Fin 3 → ℝ → A → ℝ) (a : A)
    (i : Fin 3) : threefoldJunctionCost f ℓ (.enter a i) = ℓ i 0 a := by rw [threefoldJunctionCost]

/-- Running cost along a `ThreeStar` trajectory `y` under controls `(α_branch, α_junc)`
(`paper_siam.tex:543–555`). -/
def threefoldTrajCost (f ℓ : Fin 3 → ℝ → A → ℝ) (y : ℝ → ThreeStar)
    (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A) (t : ℝ) : ℝ :=
  if 0 < (y t).1 0 then ℓ 0 ((y t).1 0) (α_branch t)
  else if 0 < (y t).1 1 then ℓ 1 ((y t).1 1) (α_branch t)
  else if 0 < (y t).1 2 then ℓ 2 ((y t).1 2) (α_branch t)
  else threefoldJunctionCost f ℓ (α_junc t)

theorem threefoldTrajCost_def (f ℓ : Fin 3 → ℝ → A → ℝ) (y : ℝ → ThreeStar)
    (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A) (t : ℝ) :
    threefoldTrajCost f ℓ y α_branch α_junc t =
      if 0 < (y t).1 0 then ℓ 0 ((y t).1 0) (α_branch t)
      else if 0 < (y t).1 1 then ℓ 1 ((y t).1 1) (α_branch t)
      else if 0 < (y t).1 2 then ℓ 2 ((y t).1 2) (α_branch t)
      else threefoldJunctionCost f ℓ (α_junc t) := by rw [threefoldTrajCost]

private lemma fin3_cases' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp

/-- On any branch `i` where `(y t).1 i > 0`, `threefoldTrajCost` equals `ℓ i ((y t).1 i) (α t)`.
-/
theorem threefoldTrajCost_of_pos (f ℓ : Fin 3 → ℝ → A → ℝ) (y : ℝ → ThreeStar)
    (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A) {t : ℝ} {i : Fin 3}
    (hi : 0 < (y t).1 i) :
    threefoldTrajCost f ℓ y α_branch α_junc t = ℓ i ((y t).1 i) (α_branch t) := by
  rw [threefoldTrajCost_def]; have hne : ∀ j : Fin 3, j ≠ i → (y t).1 j = 0 := fun j hji ↦
    ((y t).2.2 i j hji.symm).resolve_left hi.ne'
  rcases fin3_cases' i with rfl | rfl | rfl
  · simp [hi]
  · simp [hne 0 (by decide), hi]
  · simp [hne 0 (by decide), hne 1 (by decide), hi]

/-- At `y t = junctionPt`, `threefoldTrajCost` equals `threefoldJunctionCost`. -/
theorem threefoldTrajCost_of_junctionPt (f ℓ : Fin 3 → ℝ → A → ℝ) (y : ℝ → ThreeStar)
    (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A) {t : ℝ}
    (ht : y t = junctionPt) :
    threefoldTrajCost f ℓ y α_branch α_junc t = threefoldJunctionCost f ℓ (α_junc t) := by
  rw [threefoldTrajCost_def, ht]; simp

/-- Admissibility of a continuous trajectory `y : ℝ → ThreeStar` starting at `p₀` under controls
`(α_branch, α_junc)`: `y` obeys admissible junction controls with zero a.e. junction velocity while
at `junctionPt`, and solves the branch Carathéodory ODE `y_i'(t) = f_i(y_i(t), α_branch(t))` on
every branch excursion interval `(a, b) ⊆ [0, ∞)` (`paper_siam.tex:551`). -/
def IsAdmissibleThreeStarTraj (f : Fin 3 → ℝ → A → ℝ) (p₀ : ThreeStar)
    (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A) (y : ℝ → ThreeStar) : Prop :=
  Continuous y ∧ y 0 = p₀ ∧
  (∀ t ≥ 0, y t = junctionPt → IsAdmissibleJunctionControl f (α_junc t)) ∧
  (∀ᵐ t ∂volume.restrict {t : ℝ | 0 ≤ t ∧ y t = junctionPt},
    threefoldJunctionDynamics f (α_junc t) = 0) ∧
  (∀ (i : Fin 3) (a b : ℝ), 0 ≤ a → a ≤ b → (∀ t ∈ Set.Ioo a b, 0 < (y t).1 i) →
    ∀ t ∈ Set.Icc a b, (y t).1 i = (y a).1 i + ∫ s in a..t, f i ((y s).1 i) (α_branch s))

@[grind =]
theorem isAdmissibleThreeStarTraj_iff {f : Fin 3 → ℝ → A → ℝ} {p₀ : ThreeStar}
    {α_branch : ℝ → A} {α_junc : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar} :
    IsAdmissibleThreeStarTraj f p₀ α_branch α_junc y ↔
      Continuous y ∧ y 0 = p₀ ∧
      (∀ t ≥ 0, y t = junctionPt → IsAdmissibleJunctionControl f (α_junc t)) ∧
      (∀ᵐ t ∂volume.restrict {t : ℝ | 0 ≤ t ∧ y t = junctionPt},
        threefoldJunctionDynamics f (α_junc t) = 0) ∧
      (∀ (i : Fin 3) (a b : ℝ), 0 ≤ a → a ≤ b → (∀ t ∈ Set.Ioo a b, 0 < (y t).1 i) →
        ∀ t ∈ Set.Icc a b, (y t).1 i = (y a).1 i + ∫ s in a..t, f i ((y s).1 i) (α_branch s)) := by
  rw [IsAdmissibleThreeStarTraj]

/-- Value function `V(p₀)` of the threefold junction optimal control problem on `ThreeStar`
(`\label{funzionevaloresogliefisse}`, `paper_siam.tex:558–560`). -/
def threefoldJunctionVal [MeasurableSpace A] (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (p₀ : ThreeStar) : ℝ :=
  sInf {J : ℝ | ∃ (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A)
    (y : ℝ → ThreeStar), Measurable α_branch ∧ Measurable α_junc ∧
    IsAdmissibleThreeStarTraj f p₀ α_branch α_junc y ∧
    J = discountedCost lam (threefoldTrajCost f ℓ y α_branch α_junc)}

theorem threefoldJunctionVal_def [MeasurableSpace A] (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (p₀ : ThreeStar) :
    threefoldJunctionVal lam f ℓ p₀ =
      sInf {J : ℝ | ∃ (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldJunctionControl A)
        (y : ℝ → ThreeStar), Measurable α_branch ∧ Measurable α_junc ∧
        IsAdmissibleThreeStarTraj f p₀ α_branch α_junc y ∧
        J = discountedCost lam (threefoldTrajCost f ℓ y α_branch α_junc)} := by
  rw [threefoldJunctionVal]

private lemma isAdmissibleThreeStarTraj_stay {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) :
    IsAdmissibleThreeStarTraj f junctionPt (fun _ ↦ a 0) (fun _ ↦ .stay a)
      (fun _ ↦ junctionPt) := by
  refine ⟨continuous_const, rfl, fun _ _ _ ↦ (isAdmissibleJunctionControl_stay f a).mpr ha,
    Eventually.of_forall fun _ ↦ threefoldJunctionDynamics_stay f a,
    fun i a' b' _ hab hpos t ht ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hta : t = a' := le_antisymm ht.2 ht.1; subst hta; simp
  · have h := hpos ((a' + b') / 2) ⟨by linarith, by linarith⟩; simp at h

end ThreefoldControlDefs

/-! ### Section 2: Characterization of `threefoldJunctionVal` and Theorem 4.2 -/

section Theorem43

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma threefoldJunctionCost_nonneg {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hℓ : ∀ i, IsBranchCost (ℓ i)) {c : ThreefoldJunctionControl A}
    (hc : IsAdmissibleJunctionControl f c) : 0 ≤ threefoldJunctionCost f ℓ c := by
  cases c with
  | stay a =>
    rw [threefoldJunctionCost_stay]; exact Finset.sum_nonneg fun i _ ↦
      mul_nonneg (threefoldWeight_nonneg ((isAdmissibleJunctionControl_stay f a).mp hc) i)
        ((hℓ i).nonneg 0 (a i))
  | enter a i => rw [threefoldJunctionCost_enter]; exact (hℓ i).nonneg 0 a

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma threefoldTrajCost_nonneg {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hℓ : ∀ i, IsBranchCost (ℓ i)) {y : ℝ → ThreeStar} {α_b : ℝ → A}
    {α_j : ℝ → ThreefoldJunctionControl A}
    (hj : ∀ t ≥ 0, y t = junctionPt → IsAdmissibleJunctionControl f (α_j t))
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ threefoldTrajCost f ℓ y α_b α_j t := by
  rw [threefoldTrajCost_def]; split_ifs
  · exact (hℓ 0).nonneg _ _
  · exact (hℓ 1).nonneg _ _
  · exact (hℓ 2).nonneg _ _
  · exact threefoldJunctionCost_nonneg hℓ (hj t ht (by
      rw [eq_junctionPt_iff_coord_eq_zero, coord_def]
      linarith [(y t).2.1 0, (y t).2.1 1, (y t).2.1 2]))

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma threefoldTrajCost_le_bound {f ℓ : Fin 3 → ℝ → A → ℝ} {M : ℝ}
    (hM : ∀ i x a, ℓ i x a ≤ M) {y : ℝ → ThreeStar} {α_b : ℝ → A}
    {α_j : ℝ → ThreefoldJunctionControl A}
    (hj : ∀ t ≥ 0, y t = junctionPt → IsAdmissibleJunctionControl f (α_j t))
    {t : ℝ} (ht : 0 ≤ t) : threefoldTrajCost f ℓ y α_b α_j t ≤ M := by
  rw [threefoldTrajCost_def]; split_ifs
  · exact hM 0 _ _
  · exact hM 1 _ _
  · exact hM 2 _ _
  · have hadm := hj t ht (by
      rw [eq_junctionPt_iff_coord_eq_zero, coord_def]
      linarith [(y t).2.1 0, (y t).2.1 1, (y t).2.1 2])
    cases hcj : α_j t with
    | stay a =>
      rw [hcj, isAdmissibleJunctionControl_stay] at hadm
      rw [threefoldJunctionCost_stay, Fin.sum_univ_three]
      have h0' := mul_le_mul_of_nonneg_left (hM 0 0 (a 0)) (threefoldWeight_nonneg hadm 0)
      have h1' := mul_le_mul_of_nonneg_left (hM 1 0 (a 1)) (threefoldWeight_nonneg hadm 1)
      have h2' := mul_le_mul_of_nonneg_left (hM 2 0 (a 2)) (threefoldWeight_nonneg hadm 2)
      linarith [show (threefoldWeight f a 0 + threefoldWeight f a 1 +
        threefoldWeight f a 2) * M = M by rw [sum_threefoldWeight_eq_one hadm, one_mul]]
    | enter a i => rw [threefoldJunctionCost_enter]; exact hM i 0 a

omit [OpensMeasurableSpace A] in
/-- Nonnegativity of `threefoldJunctionVal lam f ℓ p₀`. -/
theorem threefoldJunctionVal_nonneg {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hℓ : ∀ i, IsBranchCost (ℓ i)) (p₀ : ThreeStar) : 0 ≤ threefoldJunctionVal lam f ℓ p₀ := by
  rw [threefoldJunctionVal_def]; exact Real.sInf_nonneg fun _ ⟨_, _, _, _, _, hadm, h⟩ ↦
    h ▸ discountedCost_nonneg fun t ht ↦ threefoldTrajCost_nonneg hℓ hadm.2.2.1 ht.le

omit [OpensMeasurableSpace A] in
/-- Upper bound on `threefoldJunctionVal` by any admissible trajectory on `ThreeStar`. -/
theorem threefoldJunctionVal_le_of_admissible {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hℓ : ∀ i, IsBranchCost (ℓ i)) {p₀ : ThreeStar}
    {α_branch : ℝ → A} {α_junc : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_branch) (hα_j : Measurable α_junc)
    (hadm : IsAdmissibleThreeStarTraj f p₀ α_branch α_junc y) :
    threefoldJunctionVal lam f ℓ p₀ ≤
      discountedCost lam (threefoldTrajCost f ℓ y α_branch α_junc) := by
  rw [threefoldJunctionVal_def]; exact csInf_le ⟨0, fun _ ⟨_, _, _, _, _, h', h⟩ ↦
    h ▸ discountedCost_nonneg fun t ht ↦ threefoldTrajCost_nonneg hℓ h'.2.2.1 ht.le⟩
    ⟨α_branch, α_junc, y, hα_b, hα_j, hadm, rfl⟩

omit [TopologicalSpace A] [OpensMeasurableSpace A] in
private lemma measurable_enter (i : Fin 3) :
    Measurable (fun a : A ↦ ThreefoldJunctionControl.enter a i) := fun _ ⟨_, ht, h⟩ ↦
  h ▸ (measurable_inr.comp (measurable_id.prodMk measurable_const)) ht

private lemma measurable_threefoldJunctionCost {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i)) :
    Measurable (threefoldJunctionCost f ℓ) := by
  rw [show threefoldJunctionCost f ℓ =
      (Sum.elim (fun a : Fin 3 → A ↦ ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i))
        (fun p : A × Fin 3 ↦ ℓ p.2 0 p.1)) ∘ ThreefoldJunctionControl.equivSum A by
      ext c; cases c <;> simp [ThreefoldJunctionControl.equivSum]]
  refine Measurable.comp (Measurable.sumElim ?_ ?_) (comap_measurable _)
  · have hfm : ∀ j : Fin 3, Measurable (fun a : Fin 3 → A ↦ f j 0 (a j)) := fun j ↦
      ((hf j).continuous_right 0).measurable.comp (measurable_pi_apply j)
    have hℓm : ∀ j : Fin 3, Measurable (fun a : Fin 3 → A ↦ ℓ j 0 (a j)) := fun j ↦
      ((hℓ j).continuous_right 0).measurable.comp (measurable_pi_apply j)
    have hden := (((hfm 1).mul (hfm 2)).add ((hfm 0).mul (hfm 2))).add ((hfm 0).mul (hfm 1))
    have hwm : ∀ j : Fin 3, Measurable (fun a : Fin 3 → A ↦ threefoldWeight f a j) := fun j ↦ by
      rcases fin3_cases' j with rfl | rfl | rfl
      · exact (funext (threefoldWeight_zero f)).symm ▸ ((hfm 1).mul (hfm 2)).div hden
      · exact (funext (threefoldWeight_one f)).symm ▸ ((hfm 0).mul (hfm 2)).div hden
      · exact (funext (threefoldWeight_two f)).symm ▸ ((hfm 0).mul (hfm 1)).div hden
    rw [show (fun a : Fin 3 → A ↦ ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) = _ from
      funext fun _ ↦ Fin.sum_univ_three _]
    exact (((hwm 0).mul (hℓm 0)).add ((hwm 1).mul (hℓm 1))).add ((hwm 2).mul (hℓm 2))
  · rw [show (fun p : A × Fin 3 ↦ ℓ p.2 0 p.1) = fun p ↦
        if p.2 = 0 then ℓ 0 0 p.1 else if p.2 = 1 then ℓ 1 0 p.1 else ℓ 2 0 p.1 by
      ext ⟨a, i⟩; rcases fin3_cases' i with rfl | rfl | rfl <;> simp]
    exact Measurable.ite ((measurableSet_singleton (0 : Fin 3)).preimage measurable_snd)
      (((hℓ 0).continuous_right 0).measurable.comp measurable_fst)
      (Measurable.ite ((measurableSet_singleton (1 : Fin 3)).preimage measurable_snd)
        (((hℓ 1).continuous_right 0).measurable.comp measurable_fst)
        (((hℓ 2).continuous_right 0).measurable.comp measurable_fst))

private lemma measurable_threefoldTrajCost {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {y : ℝ → ThreeStar} (hy : Continuous y) {α_b : ℝ → A} (hα_b : Measurable α_b)
    {α_j : ℝ → ThreefoldJunctionControl A} (hα_j : Measurable α_j) :
    Measurable (threefoldTrajCost f ℓ y α_b α_j) := by
  have hyi : ∀ i : Fin 3, Continuous (fun t ↦ (y t).1 i) := fun i ↦
    ((continuous_apply i).comp continuous_subtype_val).comp hy
  have hs : ∀ i : Fin 3, MeasurableSet {t : ℝ | 0 < (y t).1 i} := fun i ↦
    (isOpen_Ioi.preimage (hyi i)).measurableSet
  have hℓm := fun i ↦ (hℓ i).continuous_uncurry.measurable.comp ((hyi i).measurable.prodMk hα_b)
  rw [show threefoldTrajCost f ℓ y α_b α_j = _ from funext (threefoldTrajCost_def f ℓ y α_b α_j)]
  exact Measurable.ite (hs 0) (hℓm 0) (Measurable.ite (hs 1) (hℓm 1)
    (Measurable.ite (hs 2) (hℓm 2) ((measurable_threefoldJunctionCost hf hℓ).comp hα_j)))

private lemma integrableOn_exp_threefoldTrajCost {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {p₀ : ThreeStar} {α_b : ℝ → A} {α_j : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_b) (hα_j : Measurable α_j)
    (hadm : IsAdmissibleThreeStarTraj f p₀ α_b α_j y) :
    IntegrableOn (fun t ↦ Real.exp (-lam * t) * threefoldTrajCost f ℓ y α_b α_j t) (Ioi 0) := by
  choose Mℓ _ hMℓ using fun i ↦ (hℓ i).exists_bound; set M := max (Mℓ 0) (max (Mℓ 1) (Mℓ 2))
  have hM : ∀ i x a, ℓ i x a ≤ M := fun i x a ↦ by
    rcases fin3_cases' i with rfl | rfl | rfl
    · exact (hMℓ 0 x a).trans (le_max_left _ _)
    · exact (hMℓ 1 x a).trans ((le_max_left _ _).trans (le_max_right _ _))
    · exact (hMℓ 2 x a).trans ((le_max_right _ _).trans (le_max_right _ _))
  refine integrableOn_exp_neg_mul_of_bdd (M := M) hlam
    (measurable_threefoldTrajCost hf hℓ hadm.1 hα_b hα_j).aestronglyMeasurable fun t ht ↦ ?_
  rw [abs_of_nonneg (threefoldTrajCost_nonneg hℓ hadm.2.2.1 ht.le)]
  exact threefoldTrajCost_le_bound hM hadm.2.2.1 ht.le

private def threefoldG0 (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i)) :
    ℝ :=
  min (threefoldU123 lam f ℓ) (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
    (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
      (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0)))

private lemma threefoldG0_le_sc (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (hf : ∀ i, IsBranchDynamics (f i)) (i : Fin 3) :
    threefoldG0 lam f ℓ hf ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 := by
  refine (min_le_right _ _).trans ?_
  rcases fin3_cases' i with rfl | rfl | rfl
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (min_le_left _ _)
  · exact (min_le_right _ _).trans (min_le_right _ _)

private lemma preconnected_stays_on_branch {y : ℝ → ThreeStar} (hy : Continuous y)
    {C : Set ℝ} (hC : IsPreconnected C) (hne : ∀ t ∈ C, y t ≠ junctionPt)
    {t₀ : ℝ} (ht₀ : t₀ ∈ C) {i₀ : Fin 3} (hi₀ : 0 < (y t₀).1 i₀) :
    ∀ t ∈ C, 0 < (y t).1 i₀ := by
  let U : Set ℝ := {t : ℝ | 0 < (y t).1 i₀}
  let V : Set ℝ := ⋃ (j : Fin 3) (_ : j ≠ i₀), {t : ℝ | 0 < (y t).1 j}; have hU : IsOpen U :=
    isOpen_Ioi.preimage (((continuous_apply i₀).comp continuous_subtype_val).comp hy)
  have hV : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦
    isOpen_Ioi.preimage (((continuous_apply j).comp continuous_subtype_val).comp hy)
  have hcov : C ⊆ U ∪ V := fun t ht ↦ by
    by_cases h0 : 0 < (y t).1 i₀
    · exact Or.inl h0
    · refine Or.inr ?_
      have hnot : ∃ j : Fin 3, j ≠ i₀ ∧ 0 < (y t).1 j := by
        by_contra! hall; have hc : 0 < coord (y t) := lt_of_le_of_ne (coord_nonneg _)
          (Ne.symm (mt eq_junctionPt_iff_coord_eq_zero.mpr (hne t ht)))
        have hall0 : ∀ j : Fin 3, (y t).1 j = 0 := fun j ↦
          if hji : j = i₀ then hji ▸ le_antisymm (not_lt.mp h0) ((y t).2.1 i₀)
          else le_antisymm (hall j hji) ((y t).2.1 j)
        rw [coord_def] at hc; linarith [hall0 0, hall0 1, hall0 2]
      rcases hnot with ⟨j, hji, hj⟩; exact mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hji, hj⟩⟩
  intro t ht; refine (hcov ht).elim id fun htV ↦ ?_
  rcases hC U V hU hV hcov ⟨t₀, ht₀, hi₀⟩ ⟨t, ht, htV⟩ with ⟨s, _, hsU, hsV⟩
  rcases mem_iUnion.mp hsV with ⟨j, hj⟩; rcases mem_iUnion.mp hj with ⟨hji, hsj⟩
  change 0 < (y s).1 i₀ at hsU; change 0 < (y s).1 j at hsj
  rcases (y s).2.2 i₀ j hji.symm with h | h <;> linarith

private lemma open_component_interval_cases {U : Set ℝ} (hU : IsOpen U) (hU_sub : U ⊆ Ioi 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    let C := connectedComponentIn U t₀
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ a ∉ U ∧ b ∉ U ∧ C = Ioo a b) ∨
      (∃ a : ℝ, 0 ≤ a ∧ a ∉ U ∧ C = Ioi a) := by
  intro C; have hC_pre : IsPreconnected C := isPreconnected_connectedComponentIn
  have hC_sub : C ⊆ U := connectedComponentIn_subset U t₀
  have hC_ne : C.Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
  have hC_bdd : BddBelow C := ⟨0, fun x hx ↦ (hU_sub (hC_sub hx)).le⟩
  set a := sInf C; have ha0 : 0 ≤ a := le_csInf hC_ne fun x hx ↦ (hU_sub (hC_sub hx)).le
  have hball_sub : ∀ {c δ x : ℝ}, 0 < δ → Metric.ball c δ ⊆ U → x ∈ C →
      x ∈ Ioo (c - δ) (c + δ) → Ioo (c - δ) (c + δ) ⊆ C := fun hδ hball hxC hxI ↦ by
    have h := isPreconnected_Ioo.subset_connectedComponentIn hxI fun z hz ↦
      hball <| Metric.mem_ball.mpr <| by
        rw [Real.dist_eq, abs_lt]; exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
    rwa [← connectedComponentIn_eq hxC] at h
  have ha_notU : a ∉ U := fun haU ↦ by
    rcases Metric.isOpen_iff.mp hU a haU with ⟨δ, hδ, hball⟩
    rcases exists_lt_of_csInf_lt hC_ne (by linarith : a < a + δ) with ⟨x, hxC, hx_lt⟩
    linarith [csInf_le hC_bdd (hball_sub hδ hball hxC ⟨by linarith [csInf_le hC_bdd hxC], hx_lt⟩
      ⟨(by linarith : a - δ < a - δ / 2), by linarith⟩)]
  have ha_notC : a ∉ C := fun h ↦ ha_notU (hC_sub h)
  by_cases hba : BddAbove C
  · left; set b := sSup C
    have hb_notU : b ∉ U := fun hbU ↦ by
      rcases Metric.isOpen_iff.mp hU b hbU with ⟨δ, hδ, hball⟩
      rcases exists_lt_of_lt_csSup hC_ne (by linarith : b - δ < b) with ⟨x, hxC, hx_gt⟩
      linarith [le_csSup hba (hball_sub hδ hball hxC ⟨hx_gt, by linarith [le_csSup hba hxC]⟩
        ⟨by linarith, (by linarith : b + δ / 2 < b + δ)⟩)]
    have hb_notC : b ∉ C := fun h ↦ hb_notU (hC_sub h)
    have htC : t₀ ∈ C := mem_connectedComponentIn ht₀; have hab : a < b := lt_of_lt_of_le
      (lt_of_le_of_ne (csInf_le hC_bdd htC) fun h ↦ ha_notC (h ▸ htC)) (le_csSup hba htC)
    refine ⟨a, b, ha0, hab, ha_notU, hb_notU, Set.Subset.antisymm
      (fun x hx ↦ ⟨lt_of_le_of_ne (csInf_le hC_bdd hx) fun h ↦ ha_notC (h ▸ hx),
        lt_of_le_of_ne (le_csSup hba hx) fun h ↦ hb_notC (h ▸ hx)⟩) fun x hx ↦ ?_⟩
    rcases exists_lt_of_csInf_lt hC_ne hx.1 with ⟨x₁, hx₁C, hx₁⟩
    rcases exists_lt_of_lt_csSup hC_ne hx.2 with ⟨x₂, hx₂C, hx₂⟩
    exact hC_pre.ordConnected.out hx₁C hx₂C ⟨hx₁.le, hx₂.le⟩
  · right; refine ⟨a, ha0, ha_notU, Set.Subset.antisymm
      (fun x hx ↦ lt_of_le_of_ne (csInf_le hC_bdd hx) fun h ↦ ha_notC (h ▸ hx)) fun x hx ↦ ?_⟩
    rcases exists_lt_of_csInf_lt hC_ne hx with ⟨x₁, hx₁C, hx₁⟩
    have hnot : ¬ ∀ y ∈ C, y ≤ x := fun h ↦ hba ⟨x, h⟩
    push Not at hnot; rcases hnot with ⟨x₂, hx₂C, hx₂⟩
    exact hC_pre.ordConnected.out hx₁C hx₂C ⟨hx₁.le, hx₂.le⟩

private lemma integral_le_of_open_components {U : Set ℝ} {g₁ g₂ : ℝ → ℝ} (hU : IsOpen U)
    (hg₁ : IntegrableOn g₁ U) (hg₂ : IntegrableOn g₂ U)
    (hcomp : ∀ t₀ ∈ U, (∫ t in connectedComponentIn U t₀, g₁ t) ≤
      ∫ t in connectedComponentIn U t₀, g₂ t) : (∫ t in U, g₁ t) ≤ ∫ t in U, g₂ t := by
  classical
  let C : ℚ → Set ℝ := fun q ↦ if (q : ℝ) ∈ U then connectedComponentIn U (q : ℝ) else ∅
  rcases exists_surjective_nat ℚ with ⟨e, he⟩
  let D : ℕ → Set ℝ := fun n ↦ if ∃ m < n, C (e m) = C (e n) then ∅ else C (e n)
  have hD_meas : ∀ n : ℕ, MeasurableSet (D n) := fun n ↦ by
    dsimp only [D, C]
    split_ifs <;> (first | exact MeasurableSet.empty | exact hU.connectedComponentIn.measurableSet)
  have hD_disj : Pairwise (Disjoint on D) := fun m n hmn ↦ by
    wlog hlt : m < n generalizing m n
    · exact (this n m hmn.symm (lt_of_le_of_ne (not_lt.mp hlt) hmn.symm)).symm
    rw [Function.onFun, Set.disjoint_left]; intro x hxm hxn
    dsimp only [D] at hxm hxn; split_ifs at hxm with hm
    · exact Set.notMem_empty x hxm
    · split_ifs at hxn with hn
      · exact Set.notMem_empty x hxn
      · apply hn; refine ⟨m, hlt, ?_⟩
        dsimp only [C] at hxm hxn ⊢; split_ifs at hxm with hqm
        · split_ifs at hxn with hqn
          · simp only [hqm, hqn, ↓reduceIte]
            exact (connectedComponentIn_eq hxm).trans (connectedComponentIn_eq hxn).symm
          · exact (Set.notMem_empty x hxn).elim
        · exact (Set.notMem_empty x hxm).elim
  have hD_union : (⋃ n : ℕ, D n) = U := by
    refine Set.Subset.antisymm (Set.iUnion_subset fun n ↦ by
      dsimp only [D, C]
      split_ifs <;> (first | exact Set.empty_subset U | exact connectedComponentIn_subset U _))
      fun x hx ↦ ?_
    rcases Metric.isOpen_iff.mp hU.connectedComponentIn x (mem_connectedComponentIn hx) with
      ⟨δ, hδ, hball⟩
    rcases exists_rat_btwn (show x < x + δ by linarith) with ⟨q, hxq, hqδ⟩
    have hq_mem : (q : ℝ) ∈ connectedComponentIn U x := hball <| Metric.mem_ball.mpr <| by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hxq)]; linarith
    have hCq : C q = connectedComponentIn U x := by
      dsimp only [C]; simp only [connectedComponentIn_subset U x hq_mem, ↓reduceIte]
      exact (connectedComponentIn_eq hq_mem).symm
    have hex : ∃ n : ℕ, C (e n) = C q := let ⟨n, hn⟩ := he q; ⟨n, by rw [hn]⟩
    set n₀ := Nat.find hex; have hn₀ : C (e n₀) = C q := Nat.find_spec hex
    have hmin : ¬ ∃ m < n₀, C (e m) = C (e n₀) := fun ⟨m, hmlt, hmeq⟩ ↦
      Nat.find_min hex hmlt (hmeq.trans hn₀)
    refine mem_iUnion.mpr ⟨n₀, ?_⟩
    dsimp only [D]; simp only [hmin, ↓reduceIte]; rw [hn₀, hCq]; exact mem_connectedComponentIn hx
  have hs₁ := MeasureTheory.hasSum_integral_iUnion hD_meas hD_disj (hD_union.symm ▸ hg₁)
  have hs₂ := MeasureTheory.hasSum_integral_iUnion hD_meas hD_disj (hD_union.symm ▸ hg₂)
  rw [hD_union] at hs₁ hs₂; rw [← hs₁.tsum_eq, ← hs₂.tsum_eq]
  refine hs₁.summable.tsum_le_tsum (fun n ↦ ?_) hs₂.summable; dsimp only [D]; split_ifs
  · simp
  · dsimp only [C]; split_ifs with hq
    · exact hcomp (e n : ℝ) hq
    · simp

private lemma integral_exp_Ioo {lam a b : ℝ} (hab : a ≤ b) :
    (∫ t in Ioo a b, Real.exp (-lam * t) * lam) = Real.exp (-lam * a) - Real.exp (-lam * b) := by
  have hd : ∀ t ∈ uIcc a b,
      HasDerivAt (fun s ↦ -Real.exp (-lam * s)) (Real.exp (-lam * t) * lam) t := fun t _ ↦
    (HasDerivAt.neg (HasDerivAt.exp ((hasDerivAt_id t).const_mul (-lam)))).congr_deriv
      (by simp only [id_eq]; ring)
  rw [MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
        continuous_const).intervalIntegrable a b)]; ring

private lemma integral_exp_Ioi {lam a : ℝ} (hlam : 0 < lam) :
    (∫ t in Ioi a, Real.exp (-lam * t) * lam) = Real.exp (-lam * a) := by
  rw [MeasureTheory.integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) a]
  field_simp [hlam.ne']

private lemma branchTraj_eq_add_intervalIntegral_sub {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    branchTraj f hf α hα x₀ t =
      branchTraj f hf α hα x₀ a + ∫ s in a..t, f (branchTraj f hf α hα x₀ s) (α s) := by
  have hint : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      IntervalIntegrable (fun s ↦ f (branchTraj f hf α hα x₀ s) (α s)) volume u v := fun hu huv ↦
    (((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip (hu.trans huv)).integrableOn_comp
      (continuous_branchTraj hf hα x₀).continuousOn).mono_set
        (uIcc_of_le huv ▸ Icc_subset_Icc_left hu)).intervalIntegrable
  have h1 := branchTraj_eq_add_intervalIntegral hf hα x₀ ha
  have h2 := branchTraj_eq_add_intervalIntegral hf hα x₀ (ha.trans hat)
  have hadj := intervalIntegral.integral_add_adjacent_intervals (hint le_rfl ha) (hint ha hat)
  linarith

private lemma exp_diff_mul_le_excursion_integral {lam g₀ a b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hab : a < b)
    (hg₀ : g₀ ≤ stateConstraintValIci lam f ℓ hf 0 0) {α : ℝ → A} (hα : Measurable α)
    {z : ℝ → ℝ} (hz_eq : EqOn (fun s ↦ z (a + s)) (branchTraj f hf (shiftControl a α)
      (measurable_shiftControl a hα) 0) (Icc 0 (b - a)))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ z t) (hzb : z b = 0) :
    (Real.exp (-lam * a) - Real.exp (-lam * b)) * g₀ ≤
      ∫ t in a..b, Real.exp (-lam * t) * ℓ (z t) (α t) := by
  let β := shiftControl a α; have hβ : Measurable β := measurable_shiftControl a hα
  have hper := stateConstraintValIci_le_periodic_excursion (a := 0) (T := b - a) hlam hf hℓ
    (sub_pos.mpr hab) β hβ
    (fun r hr ↦ by rw [← hz_eq hr]; exact hnonneg (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    (by rw [← hz_eq ⟨sub_nonneg.mpr hab.le, le_rfl⟩]; simpa [add_sub_cancel] using hzb)
  have hden : 0 < 1 - Real.exp (-lam * (b - a)) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ hden).mp (hg₀.trans hper))
    (Real.exp_nonneg (-lam * a))
  have hexp : Real.exp (-lam * a) * (g₀ * (1 - Real.exp (-lam * (b - a)))) =
      (Real.exp (-lam * a) - Real.exp (-lam * b)) * g₀ := by
    have h1 : Real.exp (-lam * a) * Real.exp (-lam * (b - a)) = Real.exp (-lam * b) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [show Real.exp (-lam * a) * (g₀ * (1 - Real.exp (-lam * (b - a)))) =
      (Real.exp (-lam * a) - Real.exp (-lam * a) * Real.exp (-lam * (b - a))) * g₀ by ring, h1]
  have hint : Real.exp (-lam * a) *
      (∫ r in (0 : ℝ)..(b - a), Real.exp (-lam * r) * ℓ (branchTraj f hf β hβ 0 r) (β r)) =
      ∫ t in a..b, Real.exp (-lam * t) * ℓ (z t) (α t) := by
    have hcomp := (intervalIntegral.integral_comp_add_left
      (fun t ↦ Real.exp (-lam * t) * ℓ (z t) (α t)) a (a := 0) (b := b - a)).symm
    rw [add_zero, add_sub_cancel] at hcomp; rw [hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le (sub_nonneg.mpr hab.le)] at hr
    rw [← hz_eq hr, show -lam * (a + r) = -lam * a + -lam * r by ring, Real.exp_add]
    dsimp only [β]; rw [shiftControl_apply]; ring
  rwa [hexp, hint] at hmul

private lemma excursion_cost_ge_on_component {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {α_b : ℝ → A} {α_j : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_b) (hadm : IsAdmissibleThreeStarTraj f junctionPt α_b α_j y)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Ioi (0 : ℝ) ∩ {t : ℝ | y t ≠ junctionPt}) :
    let g₀ := threefoldG0 lam f ℓ hf; let U := Ioi (0 : ℝ) ∩ {t : ℝ | y t ≠ junctionPt}
    (∫ t in connectedComponentIn U t₀, Real.exp (-lam * t) * (lam * g₀)) ≤
      ∫ t in connectedComponentIn U t₀,
        Real.exp (-lam * t) * threefoldTrajCost f ℓ y α_b α_j t := by
  intro g₀ U; have hU_open : IsOpen U := isOpen_Ioi.inter (isOpen_ne.preimage hadm.1)
  have hi₀_ex : ∃ i₀ : Fin 3, 0 < (y t₀).1 i₀ := by
    by_contra! hall; have hct₀ : 0 < coord (y t₀) := lt_of_le_of_ne (coord_nonneg _)
      (Ne.symm (mt eq_junctionPt_iff_coord_eq_zero.mpr ht₀.2))
    rw [coord_def] at hct₀; linarith [hall 0, hall 1, hall 2]
  rcases hi₀_ex with ⟨i₀, hi₀⟩; have hbranch : ∀ t ∈ connectedComponentIn U t₀, 0 < (y t).1 i₀ :=
    preconnected_stays_on_branch hadm.1 isPreconnected_connectedComponentIn
      (fun t ht ↦ (connectedComponentIn_subset U t₀ ht).2) (mem_connectedComponentIn ht₀) hi₀
  have hy_eq_jp : ∀ x ≥ 0, x ∉ U → y x = junctionPt := fun x hx hnot ↦
    (eq_or_lt_of_le hx).elim (fun h ↦ h ▸ hadm.2.1) fun hpos ↦ by
      by_contra hne; exact hnot ⟨hpos, hne⟩
  have hg₀_le := threefoldG0_le_sc lam f ℓ hf i₀
  have hrew : (fun t : ℝ ↦ Real.exp (-lam * t) * (lam * g₀)) =
      fun t ↦ (Real.exp (-lam * t) * lam) * g₀ := funext fun _ ↦ by ring
  have hsh_ode : ∀ (a r : ℝ), (y a).1 i₀ = 0 →
      (y (a + r)).1 i₀ = (y a).1 i₀ + ∫ s in a..(a + r), f i₀ ((y s).1 i₀) (α_b s) →
      (y (a + r)).1 i₀ = 0 + ∫ u in (0 : ℝ)..r, f i₀ ((y (a + u)).1 i₀) (shiftControl a α_b u) :=
    fun a r hya hode ↦ by
      rw [hya] at hode; have hsh := intervalIntegral.integral_comp_add_left
        (fun s ↦ f i₀ ((y s).1 i₀) (α_b s)) a (a := 0) (b := r)
      rw [add_zero] at hsh; rw [hode]; congr 1
      exact hsh.symm.trans (intervalIntegral.integral_congr fun _ _ ↦ by rw [shiftControl_apply])
  rcases open_component_interval_cases hU_open inter_subset_left ht₀ with
    ⟨a, b, ha0, hab, ha_notU, hb_notU, hC_eq⟩ | ⟨a, ha0, ha_notU, hC_eq⟩
  · have hya : (y a).1 i₀ = 0 := by rw [hy_eq_jp a ha0 ha_notU, junctionPt_val]
    have hyb : (y b).1 i₀ = 0 := by rw [hy_eq_jp b (ha0.trans hab.le) hb_notU, junctionPt_val]
    have hz_eq := eqOn_branchTraj_Icc_of_eq_add_intervalIntegral (hf i₀)
      (measurable_shiftControl a hα_b) (sub_nonneg.mpr hab.le)
      (((continuous_apply i₀).comp continuous_subtype_val).comp
        (hadm.1.comp (continuous_const.add continuous_id))).continuousOn fun r hr ↦
      hsh_ode a r hya (hadm.2.2.2.2 i₀ a b ha0 hab.le (fun t ht ↦ hbranch t (hC_eq ▸ ht))
        (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
    have hex := exp_diff_mul_le_excursion_integral hlam (hf i₀) (hℓ i₀) hab hg₀_le hα_b hz_eq
      (fun t _ ↦ (y t).2.1 i₀) hyb
    rw [hC_eq, hrew, MeasureTheory.integral_mul_const, integral_exp_Ioo hab.le,
      MeasureTheory.setIntegral_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le hab.le]
    refine hex.trans_eq (intervalIntegral.integral_congr_ae <|
      (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ b).mono fun t htb hmem ↦ ?_)
    rw [uIoc_of_le hab.le] at hmem; rw [threefoldTrajCost_of_pos f ℓ y α_b α_j
      (hbranch t (hC_eq ▸ ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩))]
  · have hya : (y a).1 i₀ = 0 := by rw [hy_eq_jp a ha0 ha_notU, junctionPt_val]
    let β := shiftControl a α_b; have hβ : Measurable β := measurable_shiftControl a hα_b
    have hz_eq : ∀ r ≥ 0, (y (a + r)).1 i₀ = branchTraj (f i₀) (hf i₀) β hβ 0 r :=
      eq_branchTraj_of_eq_add_intervalIntegral (hf i₀) hβ
        (((continuous_apply i₀).comp continuous_subtype_val).comp
          (hadm.1.comp (continuous_const.add continuous_id))).continuousOn fun r hr ↦
        hsh_ode a r hya (hadm.2.2.2.2 i₀ a (a + r) ha0 (by linarith)
          (fun t ht ↦ hbranch t (hC_eq ▸ ht.1)) (a + r) ⟨by linarith, le_rfl⟩)
    have hsc := stateConstraintValIci_le_of_admissible (lam := lam) (a := 0) (hf i₀) (hℓ i₀) β hβ
      (fun r hr ↦ by rw [← hz_eq r hr]; exact (y (a + r)).2.1 i₀)
    have hmp : MeasurePreserving (fun s : ℝ ↦ a + s)
        (volume.restrict (Ioi 0)) (volume.restrict (Ioi a)) := by
      have h := (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
        (s := Ioi a) measurableSet_Ioi
      rwa [show (fun s : ℝ ↦ a + s) ⁻¹' Ioi a = Ioi (0 : ℝ) from by ext s; simp] at h
    rw [hC_eq, hrew, MeasureTheory.integral_mul_const, integral_exp_Ioi hlam]
    refine (mul_le_mul_of_nonneg_left (hg₀_le.trans hsc) (Real.exp_nonneg (-lam * a))).trans_eq ?_
    rw [discountedCost_def, ← MeasureTheory.integral_const_mul,
      (hmp.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
        (fun t ↦ Real.exp (-lam * t) * threefoldTrajCost f ℓ y α_b α_j t)).symm]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    rw [← hz_eq r hr.le, threefoldTrajCost_of_pos f ℓ y α_b α_j
      (hbranch (a + r) (hC_eq ▸ (show a < a + r by linarith))),
      show -lam * (a + r) = -lam * a + -lam * r by ring, Real.exp_add]
    dsimp only [β]; rw [shiftControl_apply]; ring

private lemma junction_lower_bound {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {α_b : ℝ → A} {α_j : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_b) (hα_j : Measurable α_j)
    (hadm : IsAdmissibleThreeStarTraj f junctionPt α_b α_j y) :
    threefoldG0 lam f ℓ hf ≤ discountedCost lam (threefoldTrajCost f ℓ y α_b α_j) := by
  set g₀ := threefoldG0 lam f ℓ hf; let Z : Set ℝ := Ioi 0 ∩ {t : ℝ | y t = junctionPt}
  let U : Set ℝ := Ioi 0 ∩ {t : ℝ | y t ≠ junctionPt}
  have hU_open : IsOpen U := isOpen_Ioi.inter (isOpen_ne.preimage hadm.1)
  have hZU_disj : Disjoint Z U := Set.disjoint_left.mpr fun _ hZ hU ↦ hU.2 hZ.2
  have hZU_union : Z ∪ U = Ioi 0 := by ext t; simp only [Z, U, mem_union, mem_inter_iff]; tauto
  have hcost_int := integrableOn_exp_threefoldTrajCost hlam hf hℓ hα_b hα_j hadm
  have hg₀_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (lam * g₀)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const (lam * g₀)
  have hZ_le : (∫ t in Z, Real.exp (-lam * t) * (lam * g₀)) ≤
      ∫ t in Z, Real.exp (-lam * t) * threefoldTrajCost f ℓ y α_b α_j t := by
    refine setIntegral_mono_ae_restrict (hg₀_int.mono_set inter_subset_left)
      (hcost_int.mono_set inter_subset_left) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (show Z ⊆ {t : ℝ | 0 ≤ t ∧ y t = junctionPt} from fun _ ht ↦ ⟨ht.1.le, ht.2⟩)
      hadm.2.2.2.1, ae_restrict_mem (measurableSet_Ioi.inter
        (isClosed_singleton.preimage hadm.1).measurableSet)] with t hdyn htZ
    rw [threefoldTrajCost_of_junctionPt f ℓ y α_b α_j htZ.2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _); have hcj := hadm.2.2.1 t htZ.1.le htZ.2
    cases h : α_j t with
    | stay a =>
      rw [h, isAdmissibleJunctionControl_stay] at hcj; rw [threefoldJunctionCost_stay]
      have hmul := mul_le_mul_of_nonneg_left
        ((min_le_left _ _ : threefoldG0 lam f ℓ hf ≤ threefoldU123 lam f ℓ).trans
          (threefoldU123_le hlam hℓ hcj)) hlam.le
      rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul
    | enter a i =>
      rw [h, threefoldJunctionDynamics_enter] at hdyn; rw [threefoldJunctionCost_enter]
      have hmul := mul_le_mul_of_nonneg_left ((threefoldG0_le_sc lam f ℓ hf i).trans
        (stateConstraintValIci_le_of_zero_vel hlam (hf i) (hℓ i) hdyn)) hlam.le
      rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul
  rw [show g₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (lam * g₀) from by
      rw [← discountedCost_def, discountedCost_const hlam (lam * g₀),
        mul_div_cancel_left₀ _ hlam.ne'],
    discountedCost_def, ← hZU_union,
    setIntegral_union hZU_disj hU_open.measurableSet (hg₀_int.mono_set inter_subset_left)
      (hg₀_int.mono_set inter_subset_left),
    setIntegral_union hZU_disj hU_open.measurableSet (hcost_int.mono_set inter_subset_left)
      (hcost_int.mono_set inter_subset_left)]
  exact add_le_add hZ_le (integral_le_of_open_components hU_open
    (hg₀_int.mono_set inter_subset_left) (hcost_int.mono_set inter_subset_left)
    fun _ ht₀ ↦ excursion_cost_ge_on_component hlam hf hℓ hα_b hadm ht₀)

omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma isAdmissibleThreeStarTraj_shift {f : Fin 3 → ℝ → A → ℝ} {p₀ : ThreeStar}
    {α_b : ℝ → A} {α_j : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar}
    (hadm : IsAdmissibleThreeStarTraj f p₀ α_b α_j y) {τ : ℝ} (hτ : 0 ≤ τ) :
    IsAdmissibleThreeStarTraj f (y τ) (shiftControl τ α_b) (shiftControl τ α_j)
      (fun s ↦ y (τ + s)) := by
  refine ⟨hadm.1.comp (continuous_const.add continuous_id), by simp,
    fun s hs hy ↦ by rw [shiftControl_apply]; exact hadm.2.2.1 (τ + s) (add_nonneg hτ hs) hy,
    ?_, ?_⟩
  · have hmp := (measurePreserving_add_left (volume : Measure ℝ) τ).restrict_preimage
      (s := {t : ℝ | τ ≤ t ∧ y t = junctionPt})
      (measurableSet_Ici.inter (isClosed_singleton.preimage hadm.1).measurableSet)
    rw [show (fun s : ℝ ↦ τ + s) ⁻¹' {t : ℝ | τ ≤ t ∧ y t = junctionPt} =
      {s : ℝ | 0 ≤ s ∧ y (τ + s) = junctionPt} from by
        ext s; exact and_congr_left fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩] at hmp
    exact (hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
      (show {t : ℝ | τ ≤ t ∧ y t = junctionPt} ⊆ {t : ℝ | 0 ≤ t ∧ y t = junctionPt} from
        fun _ ht ↦ ⟨hτ.trans ht.1, ht.2⟩) hadm.2.2.2.1)).mono fun _ hs ↦ by
        rwa [shiftControl_apply]
  · intro i a b ha hab hpos s hs
    have hode := hadm.2.2.2.2 i (τ + a) (τ + b) (add_nonneg hτ ha) (by linarith)
      (fun t ht ↦ by
        have h := hpos (t - τ) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        dsimp only at h; rwa [add_sub_cancel] at h)
      (τ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsh := intervalIntegral.integral_comp_add_left
      (fun t ↦ f i ((y t).1 i) (α_b t)) τ (a := a) (b := s)
    rw [hode]; congr 1
    exact hsh.symm.trans (intervalIntegral.integral_congr fun _ _ ↦ by rw [shiftControl_apply])

private lemma branch_lower_bound {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) {i₀ : Fin 3} {x₀ : ℝ} (hx₀ : 0 ≤ x₀)
    {α_b : ℝ → A} {α_j : ℝ → ThreefoldJunctionControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_b) (hα_j : Measurable α_j)
    (hadm : IsAdmissibleThreeStarTraj f (branchPt i₀ x₀) α_b α_j y) :
    exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 (threefoldG0 lam f ℓ hf) x₀ ≤
      discountedCost lam (threefoldTrajCost f ℓ y α_b α_j) := by
  set g₀ := threefoldG0 lam f ℓ hf; have hbd0 : exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 g₀ 0 = g₀ :=
    exitValIci_at_boundary_eq_of_le_stateConstraint hlam (hf i₀) (hℓ i₀)
      (let ⟨a_neg, _, hn, _⟩ := isBranchControllable_iff.mp (hctrl i₀); ⟨a_neg, hn⟩)
      (threefoldG0_le_sc lam f ℓ hf i₀)
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · rw [hbd0]; rw [branchPt_zero] at hadm; exact junction_lower_bound hlam hf hℓ hα_b hα_j hadm
  · have hy0 : (y 0).1 i₀ = x₀ := by rw [hadm.2.1, branchPt_val_same, max_eq_left hx₀_pos.le]
    let S := {t : ℝ | 0 ≤ t ∧ y t = junctionPt}; have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    by_cases hSne : S.Nonempty
    · set τ₀ := sInf S
      have hτ₀_mem : τ₀ ∈ S :=
        (isClosed_Ici.inter (isClosed_singleton.preimage hadm.1)).csInf_mem hSne hS_bdd
      have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_mem.1 fun h0 ↦ by
        have hval := congrArg (fun p : ThreeStar ↦ p.1 i₀) (h0 ▸ hτ₀_mem.2)
        rw [hy0, junctionPt_val] at hval; linarith
      have hpos_before : ∀ t ∈ Ico 0 τ₀, 0 < (y t).1 i₀ :=
        preconnected_stays_on_branch hadm.1 isPreconnected_Ico
          (fun t ht hjp ↦ not_lt.mpr (csInf_le hS_bdd ⟨ht.1, hjp⟩) ht.2)
          ⟨le_rfl, hτ₀_pos⟩ (hy0.symm ▸ hx₀_pos)
      have htraj_eq : EqOn (fun t ↦ (y t).1 i₀) (branchTraj (f i₀) (hf i₀) α_b hα_b x₀)
          (Icc 0 τ₀) := eqOn_branchTraj_Icc_of_eq_add_intervalIntegral (hf i₀) hα_b hτ₀_pos.le
        (((continuous_apply i₀).comp continuous_subtype_val).comp hadm.1).continuousOn
        fun t ht ↦ by
          rw [← hy0]; exact hadm.2.2.2.2 i₀ 0 τ₀ le_rfl hτ₀_pos.le
            (fun s hs ↦ hpos_before s ⟨hs.1.le, hs.2⟩) t ht
      have hτ_le : (τ₀ : WithTop ℝ) ≤ firstExitIci 0 (branchTraj (f i₀) (hf i₀) α_b hα_b x₀) :=
        coe_le_firstExitIci_iff_Ico.mpr fun r hr ↦ by
          rw [← htraj_eq (Ico_subset_Icc_self hr)]; exact (y r).2.1 i₀
      have hdpp := exitValIci_le_dpp (lam := lam) (a := 0) (g := g₀) (x₀ := x₀) hlam
        (hf i₀) (hℓ i₀) hτ₀_pos.le α_b hα_b
      simp only [hτ_le, ↓reduceIte] at hdpp
      rw [show branchTraj (f i₀) (hf i₀) α_b hα_b x₀ τ₀ = 0 from by
        rw [← htraj_eq ⟨hτ₀_pos.le, le_rfl⟩]; change (y τ₀).1 i₀ = 0
        rw [hτ₀_mem.2, junctionPt_val], hbd0] at hdpp
      have hsh_adm := isAdmissibleThreeStarTraj_shift hadm hτ₀_pos.le; rw [hτ₀_mem.2] at hsh_adm
      have htail := junction_lower_bound hlam hf hℓ (measurable_shiftControl τ₀ hα_b)
        (measurable_shiftControl τ₀ hα_j) hsh_adm
      have hsplit := discountedCost_split hτ₀_pos.le
        (integrableOn_exp_threefoldTrajCost hlam hf hℓ hα_b hα_j hadm)
      have hhead : (∫ t in (0 : ℝ)..τ₀,
          Real.exp (-lam * t) * ℓ i₀ (branchTraj (f i₀) (hf i₀) α_b hα_b x₀ t) (α_b t)) =
          ∫ t in (0 : ℝ)..τ₀, Real.exp (-lam * t) * threefoldTrajCost f ℓ y α_b α_j t :=
        intervalIntegral.integral_congr_ae <| (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ τ₀).mono
          fun t htτ hmem ↦ by
            rw [uIoc_of_le hτ₀_pos.le] at hmem
            have htIco : t ∈ Ico 0 τ₀ := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 htτ⟩
            rw [← htraj_eq (Ico_subset_Icc_self htIco),
              threefoldTrajCost_of_pos f ℓ y α_b α_j (hpos_before t htIco)]
      rw [hhead] at hdpp
      rw [show discountedCost lam (fun s ↦ threefoldTrajCost f ℓ y α_b α_j (τ₀ + s)) =
          discountedCost lam (threefoldTrajCost f ℓ (fun s ↦ y (τ₀ + s))
            (shiftControl τ₀ α_b) (shiftControl τ₀ α_j)) from by
        rw [discountedCost_def, discountedCost_def]
        exact setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
          simp only [threefoldTrajCost_def, shiftControl_apply]] at hsplit
      linarith [mul_le_mul_of_nonneg_left htail (Real.exp_nonneg (-lam * τ₀))]
    · have hpos_all : ∀ t ∈ Ici (0 : ℝ), 0 < (y t).1 i₀ :=
        preconnected_stays_on_branch hadm.1 isPreconnected_Ici
          (fun t ht hjp ↦ hSne ⟨t, ht, hjp⟩) le_rfl (hy0.symm ▸ hx₀_pos)
      have htraj_eq : ∀ t ≥ 0, (y t).1 i₀ = branchTraj (f i₀) (hf i₀) α_b hα_b x₀ t :=
        eq_branchTraj_of_eq_add_intervalIntegral (hf i₀) hα_b
          (((continuous_apply i₀).comp continuous_subtype_val).comp hadm.1).continuousOn
          fun r hr ↦ by
            rw [← hy0]; exact hadm.2.2.2.2 i₀ 0 r le_rfl hr
              (fun t ht ↦ hpos_all t ht.1.le) r ⟨hr, le_rfl⟩
      refine ((exitValIci_le_stateConstraintValIci (lam := lam) (a := 0) (g := g₀) hlam
          (hf i₀) (hℓ i₀) (let ⟨_, a_pos, _, hp⟩ := isBranchControllable_iff.mp (hctrl i₀);
            ⟨a_pos, hp.le⟩) hx₀).trans
        (stateConstraintValIci_le_of_admissible (lam := lam) (a := 0) (hf i₀) (hℓ i₀) α_b hα_b
          (fun t ht ↦ by rw [← htraj_eq t ht]; exact (y t).2.1 i₀))).trans_eq ?_
      rw [discountedCost_def, discountedCost_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [← htraj_eq t ht.le, threefoldTrajCost_of_pos f ℓ y α_b α_j (hpos_all t ht.le)]

private lemma isAdmissibleThreeStarTraj_of_branchTraj {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hf : ∀ i, IsBranchDynamics (f i)) (hctrl : ∀ i, IsBranchControllable (f i))
    {i : Fin 3} {x₀ : ℝ} {α : ℝ → A} (hα : Measurable α)
    (hstay : ∀ t ≥ 0, 0 ≤ branchTraj (f i) (hf i) α hα x₀ t) :
    ∃ (α_j : ℝ → ThreefoldJunctionControl A), Measurable α_j ∧
      IsAdmissibleThreeStarTraj f (branchPt i x₀) α α_j
        (fun t ↦ branchPt i (branchTraj (f i) (hf i) α hα x₀ t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0),
        threefoldTrajCost f ℓ (fun s ↦ branchPt i (branchTraj (f i) (hf i) α hα x₀ s)) α α_j t =
          ℓ i (branchTraj (f i) (hf i) α hα x₀ t) (α t)) := by
  rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩
  let z := branchTraj (f i) (hf i) α hα x₀; let y : ℝ → ThreeStar := fun t ↦ branchPt i (z t)
  let α_j : ℝ → ThreefoldJunctionControl A := fun t ↦
    if 0 ≤ f i 0 (α t) then .enter (α t) i else .stay a₀
  have hα_j : Measurable α_j := Measurable.ite
    (isClosed_Ici.measurableSet.preimage (((hf i).continuous_right 0).measurable.comp hα))
    ((measurable_enter i).comp hα) measurable_const
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt z (f i (z t) (α t)) t := by
    refine ae_restrict_of_ae_restrict_of_subset
      (show Ioi (0 : ℝ) ⊆ ⋃ N : ℕ, Icc 0 (N : ℝ) from fun t ht ↦
        mem_iUnion.mpr ⟨⌈t⌉₊, ht.le, Nat.le_ceil t⟩) ?_
    rw [ae_restrict_iUnion_iff]; intro N
    have hint := (isCaratheodoryLipschitzOn_control (hf i) hα (hf i).abs_sub_le_lip
      (Nat.cast_nonneg N)).integrableOn_comp (continuous_branchTraj (hf i) hα x₀).continuousOn
    exact ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      (x := z) (Nat.cast_nonneg N) hint).mpr fun t ht ↦ by
        rw [show z 0 = x₀ from branchTraj_zero (hf i) hα x₀]
        exact branchTraj_eq_add_intervalIntegral (hf i) hα x₀ ht.1).2
  have hzero_vel : ∀ t : ℝ, 0 < t → z t = 0 → HasDerivAt z (f i (z t) (α t)) t →
      f i 0 (α t) = 0 := fun t ht hzt hd ↦ by
    have hmin : IsLocalMin z t := by
      filter_upwards [Ioi_mem_nhds ht] with s hs; rw [hzt]; exact hstay s hs.le
    have h0 := hmin.hasDerivAt_eq_zero hd; rwa [hzt] at h0
  refine ⟨α_j, hα_j, ?_, ?_⟩
  · refine ⟨(continuous_branchPt i).comp (continuous_branchTraj (hf i) hα x₀),
      by dsimp only [y, z]; rw [branchTraj_zero], fun t _ _ ↦ ?_, ?_, ?_⟩
    · dsimp only [α_j]; split_ifs with h
      · exact (isAdmissibleJunctionControl_enter f (α t) i).mpr h
      · exact (isAdmissibleJunctionControl_stay f a₀).mpr ha₀
    · let S := {t : ℝ | 0 ≤ t ∧ y t = junctionPt}
      refine ae_restrict_of_ae_restrict_of_subset (show S ⊆ {0} ∪ (Ioi 0 ∩ S) from fun _ ht ↦
        (eq_or_lt_of_le ht.1).imp Eq.symm fun hp ↦ ⟨hp, ht⟩) ?_
      rw [ae_restrict_union_iff]; refine ⟨by simp, ?_⟩
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (s := Ioi 0 ∩ S) inter_subset_left
          hae_deriv, ae_restrict_mem (measurableSet_Ioi.inter (measurableSet_Ici.inter
            (isClosed_singleton.preimage ((continuous_branchPt i).comp
              (continuous_branchTraj (hf i) hα x₀))).measurableSet))] with t hd ht
      have hzt : z t = 0 := by
        have h := congrArg (fun p : ThreeStar ↦ p.1 i) ht.2.2; dsimp only [y] at h
        rwa [branchPt_val_same, junctionPt_val, max_eq_left (hstay t ht.1.le)] at h
      have hf0 := hzero_vel t ht.1 hzt hd
      dsimp only [α_j]; simp only [hf0.ge, ↓reduceIte, threefoldJunctionDynamics_enter]; exact hf0
    · intro j a b ha hab hpos t ht
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hta : t = a := le_antisymm ht.2 ht.1; subst hta; simp
      · have hji : j = i := by
          by_contra hne; have h := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
          dsimp only [y] at h; rw [branchPt_val_of_ne hne] at h; linarith
        subst hji; have hyt : ∀ s ≥ 0, (y s).1 j = z s := fun s hs ↦ by
          dsimp only [y]; rw [branchPt_val_same, max_eq_left (hstay s hs)]
        have hcongr : (∫ s in a..t, f j ((y s).1 j) (α s)) = ∫ s in a..t, f j (z s) (α s) :=
          intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le ht.1] at hs; rw [hyt s (ha.trans hs.1)]
        rw [hyt t (ha.trans ht.1), hyt a ha, hcongr]
        exact branchTraj_eq_add_intervalIntegral_sub (hf j) hα x₀ ha ht.1
  · filter_upwards [hae_deriv, ae_restrict_mem measurableSet_Ioi] with t hd (ht : 0 < t)
    rcases eq_or_lt_of_le (hstay t ht.le) with hzt | hzt
    · have hzt' : z t = 0 := hzt.symm; have hf0 := hzero_vel t ht hzt' hd
      rw [threefoldTrajCost_of_junctionPt f ℓ y α α_j (by dsimp only [y]; rw [hzt', branchPt_zero])]
      dsimp only [α_j]; simp only [hf0.ge, ↓reduceIte, threefoldJunctionCost_enter]
      change ℓ i 0 (α t) = ℓ i (z t) (α t); rw [hzt']
    · have hpos : 0 < (y t).1 i := by
        dsimp only [y]; rw [branchPt_val_same, max_eq_left hzt.le]; exact hzt
      rw [threefoldTrajCost_of_pos f ℓ y α α_j hpos]
      dsimp only [y]; rw [branchPt_val_same, max_eq_left hzt.le]

private lemma isAdmissibleThreeStarTraj_glue {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {i₀ : Fin 3} {x₀ T₀ : ℝ} (hT₀ : 0 < T₀) {α₁ : ℝ → A} (hα₁ : Measurable α₁)
    (hpos : ∀ t ∈ Ico 0 T₀, 0 < branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀ t)
    (hret : branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀ T₀ = 0)
    {α_b₂ : ℝ → A} {α_j₂ : ℝ → ThreefoldJunctionControl A} {y₂ : ℝ → ThreeStar}
    (hα_b₂ : Measurable α_b₂) (hα_j₂ : Measurable α_j₂)
    (hadm₂ : IsAdmissibleThreeStarTraj f junctionPt α_b₂ α_j₂ y₂) :
    let z := branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀
    let y : ℝ → ThreeStar := fun t ↦ if t < T₀ then branchPt i₀ (z t) else y₂ (t - T₀)
    let α_b := glueControl T₀ α₁ α_b₂
    let α_j : ℝ → ThreefoldJunctionControl A := fun t ↦ if t < T₀ then α_j₂ 0 else α_j₂ (t - T₀)
    Measurable α_b ∧ Measurable α_j ∧ IsAdmissibleThreeStarTraj f (branchPt i₀ x₀) α_b α_j y ∧
      discountedCost lam (threefoldTrajCost f ℓ y α_b α_j) =
        (∫ t in (0 : ℝ)..T₀, Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) +
          Real.exp (-lam * T₀) * discountedCost lam (threefoldTrajCost f ℓ y₂ α_b₂ α_j₂) := by
  intro z y α_b α_j; have hα_b : Measurable α_b := measurable_glueControl T₀ hα₁ hα_b₂
  have hα_j : Measurable α_j := Measurable.ite measurableSet_Iio measurable_const
    (hα_j₂.comp (measurable_id.sub measurable_const))
  have hy_cont : Continuous y := by
    have hL : ContinuousOn y (Iic T₀) :=
      ((continuous_branchPt i₀).comp (continuous_branchTraj (hf i₀) hα₁ x₀)).continuousOn.congr
        fun t ht ↦ by
          dsimp only [y]; split_ifs with hlt
          · rfl
          · have hteq : t = T₀ := le_antisymm ht (not_lt.mp hlt); subst hteq; simp [hret, hadm₂.2.1]
    have hR : ContinuousOn y (Ici T₀) :=
      (hadm₂.1.comp (continuous_id.sub (continuous_const (y := T₀)))).continuousOn.congr
        fun t (ht : T₀ ≤ t) ↦ by dsimp only [y]; simp [not_lt.mpr ht]
    rw [← continuousOn_univ, ← show Iic T₀ ∪ Ici T₀ = Set.univ from by ext t; simp]
    exact hL.union_of_isClosed hR isClosed_Iic isClosed_Ici
  have hy_not_jp : ∀ t ∈ Ico 0 T₀, y t ≠ junctionPt := fun t ht hjp ↦ by
    dsimp only [y] at hjp; simp only [ht.2, ↓reduceIte] at hjp
    have h := congrArg (fun p : ThreeStar ↦ p.1 i₀) hjp
    rw [branchPt_val_same, junctionPt_val, max_eq_left (hpos t ht).le] at h; linarith [hpos t ht]
  have hy_adm : IsAdmissibleThreeStarTraj f (branchPt i₀ x₀) α_b α_j y := by
    refine ⟨hy_cont, by dsimp only [y]; simp [hT₀, z], fun t ht hjp ↦ ?_, ?_, ?_⟩
    · have hge : T₀ ≤ t := by by_contra! hlt; exact hy_not_jp t ⟨ht, hlt⟩ hjp
      dsimp only [y] at hjp; simp only [not_lt.mpr hge, ↓reduceIte] at hjp
      dsimp only [α_j]; simp only [not_lt.mpr hge, ↓reduceIte]
      exact hadm₂.2.2.1 (t - T₀) (sub_nonneg.mpr hge) hjp
    · let S₂ := {s : ℝ | 0 ≤ s ∧ y₂ s = junctionPt}
      have hS_eq : {t : ℝ | 0 ≤ t ∧ y t = junctionPt} = (fun t ↦ t - T₀) ⁻¹' S₂ := by
        ext t; constructor
        · rintro ⟨ht0, hjp⟩
          have hge : T₀ ≤ t := by by_contra! hlt; exact hy_not_jp t ⟨ht0, hlt⟩ hjp
          dsimp only [y] at hjp; simp only [not_lt.mpr hge, ↓reduceIte] at hjp
          exact ⟨sub_nonneg.mpr hge, hjp⟩
        · rintro ⟨hsub, hjp⟩; have hge : T₀ ≤ t := by linarith
          refine ⟨hT₀.le.trans hge, ?_⟩
          dsimp only [y]; simp only [not_lt.mpr hge, ↓reduceIte]; exact hjp
      have hmp := (measurePreserving_sub_right (volume : Measure ℝ) T₀).restrict_preimage
        (s := S₂) (measurableSet_Ici.inter (isClosed_singleton.preimage hadm₂.1).measurableSet)
      rw [← hS_eq] at hmp
      filter_upwards [hmp.quasiMeasurePreserving.ae hadm₂.2.2.2.1,
        ae_restrict_mem (measurableSet_Ici.inter
          (isClosed_singleton.preimage hy_cont).measurableSet)] with t hdyn htS
      have hge : T₀ ≤ t := by by_contra! hlt; exact hy_not_jp t ⟨htS.1, hlt⟩ htS.2
      dsimp only [α_j]; simp only [not_lt.mpr hge, ↓reduceIte]; exact hdyn
    · intro j a b ha hab hpos_ab t ht
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hta : t = a := le_antisymm ht.2 ht.1; subst hta; simp
      · have hT₀_not : T₀ ∉ Ioo a b := fun hmem ↦ by
          have h := hpos_ab T₀ hmem; dsimp only [y] at h
          simp only [lt_irrefl T₀, ↓reduceIte, sub_self, hadm₂.2.1, junctionPt_val] at h; linarith
        rcases le_or_gt b T₀ with hbT | hbT
        · have hji : j = i₀ := by
            by_contra hne; have h := hpos_ab ((a + b) / 2) ⟨by linarith, by linarith⟩
            dsimp only [y] at h; simp only [show (a + b) / 2 < T₀ by linarith, ↓reduceIte] at h
            rw [branchPt_val_of_ne hne] at h; linarith
          subst hji; have hyt : ∀ s ∈ Icc a b, (y s).1 j = z s := fun s hs ↦ by
            dsimp only [y]; split_ifs with hls
            · rw [branchPt_val_same, max_eq_left (hpos s ⟨ha.trans hs.1, hls⟩).le]
            · have hseq : s = T₀ := le_antisymm (hs.2.trans hbT) (not_lt.mp hls)
              subst hseq; dsimp only [z]; rw [sub_self, hadm₂.2.1, junctionPt_val, hret]
          have hcongr : (∫ s in a..t, f j ((y s).1 j) (α_b s)) = ∫ s in a..t, f j (z s) (α₁ s) :=
            intervalIntegral.integral_congr_ae <| (by simp [ae_iff] : ∀ᵐ s : ℝ, s ≠ T₀).mono
              fun s hsT hmem ↦ by
                rw [uIoc_of_le ht.1] at hmem; rw [hyt s ⟨hmem.1.le, hmem.2.trans ht.2⟩]
                dsimp only [α_b]
                have hlt_s : s < T₀ := lt_of_le_of_ne (hmem.2.trans (ht.2.trans hbT)) hsT
                rw [glueControl_of_lt T₀ α₁ α_b₂ hlt_s]
          rw [hyt t ht, hyt a ⟨le_rfl, hab⟩, hcongr]
          exact branchTraj_eq_add_intervalIntegral_sub (hf j) hα₁ x₀ ha ht.1
        · have haT : T₀ ≤ a := by by_contra! ha_lt; exact hT₀_not ⟨ha_lt, hbT⟩
          have hyt : ∀ s ∈ Icc a b, (y s).1 j = (y₂ (s - T₀)).1 j := fun s hs ↦ by
            dsimp only [y]; simp [not_lt.mpr (haT.trans hs.1)]
          have hode₂ := hadm₂.2.2.2.2 j (a - T₀) (b - T₀) (sub_nonneg.mpr haT) (by linarith)
            (fun u hu ↦ by
              have h := hpos_ab (u + T₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩
              have hm : u + T₀ ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
              rwa [hyt (u + T₀) hm, add_sub_cancel_right] at h)
            (t - T₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
          rw [hyt t ht, hyt a ⟨le_rfl, hab⟩, hode₂]; congr 1
          rw [← intervalIntegral.integral_comp_sub_right (fun u ↦ f j ((y₂ u).1 j) (α_b₂ u)) T₀]
          refine intervalIntegral.integral_congr fun s hs ↦ ?_
          rw [uIcc_of_le ht.1] at hs; rw [hyt s ⟨hs.1, hs.2.trans ht.2⟩]
          dsimp only [α_b]; rw [glueControl_of_ge T₀ α₁ α_b₂ (haT.trans hs.1)]
  refine ⟨hα_b, hα_j, hy_adm, ?_⟩
  rw [discountedCost_split hT₀.le (integrableOn_exp_threefoldTrajCost hlam hf hℓ hα_b hα_j hy_adm)]
  congr 1
  · refine intervalIntegral.integral_congr_ae <| (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ T₀).mono
      fun t htT hmem ↦ ?_
    rw [uIoc_of_le hT₀.le] at hmem
    have htIco : t ∈ Ico 0 T₀ := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 htT⟩
    have hyt_eq : (y t).1 i₀ = z t := by
      dsimp only [y]; simp only [htIco.2, ↓reduceIte, branchPt_val_same]
      exact max_eq_left (hpos t htIco).le
    rw [threefoldTrajCost_of_pos f ℓ y α_b α_j (by rw [hyt_eq]; exact hpos t htIco), hyt_eq]
    dsimp only [α_b]; rw [glueControl_of_lt T₀ α₁ α_b₂ htIco.2]
  · congr 1; rw [discountedCost_def, discountedCost_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hge : T₀ ≤ T₀ + s := by linarith
    have hy_s : y (T₀ + s) = y₂ s := by
      dsimp only [y]; simp only [not_lt.mpr hge, ↓reduceIte, add_sub_cancel_left]
    have hαb_s : α_b (T₀ + s) = α_b₂ s := by
      dsimp only [α_b]; rw [glueControl_of_ge T₀ α₁ α_b₂ hge, add_sub_cancel_left]
    have hαj_s : α_j (T₀ + s) = α_j₂ s := by
      dsimp only [α_j]; simp only [not_lt.mpr hge, ↓reduceIte, add_sub_cancel_left]
    simp only [threefoldTrajCost_def, hy_s, hαb_s, hαj_s]

/-- Exact junction value identity (`\label{s6}`): `threefoldJunctionVal lam f ℓ junctionPt` equals
`min {u_{1,2,3}(0), V_{sc(0)}(0), V_{sc(1)}(0), V_{sc(2)}(0)}`. -/
theorem threefoldJunctionVal_junctionPt {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    threefoldJunctionVal lam f ℓ junctionPt = min (threefoldU123 lam f ℓ)
      (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
        (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
          (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) := by
  refine le_antisymm ?_ ?_
  · have hle_u : threefoldJunctionVal lam f ℓ junctionPt ≤ threefoldU123 lam f ℓ := by
      refine le_threefoldU123 hlam (nonempty_threefoldA0 hctrl) fun a ha ↦ ?_
      have h1 := threefoldJunctionVal_le_of_admissible (lam := lam) hℓ
        (α_branch := fun _ ↦ a 0) (α_junc := fun _ ↦ .stay a) (y := fun _ ↦ junctionPt)
        measurable_const measurable_const (isAdmissibleThreeStarTraj_stay ha)
      have hconst : threefoldTrajCost f ℓ (fun _ ↦ junctionPt) (fun _ ↦ a 0) (fun _ ↦ .stay a) =
          fun _ ↦ ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := funext fun _ ↦ by
        rw [threefoldTrajCost_of_junctionPt _ _ _ _ _ rfl, threefoldJunctionCost_stay]
      rw [hconst, discountedCost_const hlam] at h1
      linarith [show (∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) / lam =
        (1 / lam) * ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) by ring]
    have hle_sc : ∀ i : Fin 3, threefoldJunctionVal lam f ℓ junctionPt ≤
        stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 := fun i ↦ by
      rcases isBranchControllable_iff.mp (hctrl i) with ⟨_, a_pos, _, hpos⟩
      rw [stateConstraintValIci_def]
      refine le_csInf ⟨_, fun _ ↦ a_pos, measurable_const, firstExitIci_eq_top_iff.mp
          (firstExitIci_eq_top_of_nonneg_control (hf i) measurable_const
            (fun _ _ ↦ hpos.le) le_rfl), rfl⟩ ?_
      rintro _ ⟨α, hα, hstay, rfl⟩
      rcases isAdmissibleThreeStarTraj_of_branchTraj (ℓ := ℓ) hf hctrl hα hstay with
        ⟨α_j, hα_j, hadm, hae⟩
      rw [branchPt_zero] at hadm
      refine (threefoldJunctionVal_le_of_admissible (lam := lam) hℓ hα hα_j hadm).trans_eq ?_
      rw [discountedCost_def, discountedCost_def]; exact setIntegral_congr_ae measurableSet_Ioi
        (((ae_restrict_iff' measurableSet_Ioi).mp hae).mono fun t ht hmem ↦ by rw [ht hmem])
    exact le_min hle_u (le_min (hle_sc 0) (le_min (hle_sc 1) (hle_sc 2)))
  · rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩
    rw [threefoldJunctionVal_def]
    refine le_csInf ⟨_, fun _ ↦ a₀ 0, fun _ ↦ .stay a₀, fun _ ↦ junctionPt,
        measurable_const, measurable_const, isAdmissibleThreeStarTraj_stay ha₀, rfl⟩ ?_
    rintro _ ⟨α_b, α_j, y, hα_b, hα_j, hadm, rfl⟩
    exact junction_lower_bound hlam hf hℓ hα_b hα_j hadm

/-- Exact branch exit-time formula for `threefoldJunctionVal` on every branch `[0, ∞)`. -/
theorem threefoldJunctionVal_branchPt {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (i₀ : Fin 3) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    threefoldJunctionVal lam f ℓ (branchPt i₀ x₀) =
      exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 (threefoldJunctionVal lam f ℓ junctionPt) x₀ := by
  have hg₀_eq : threefoldJunctionVal lam f ℓ junctionPt = threefoldG0 lam f ℓ hf :=
    threefoldJunctionVal_junctionPt hlam hf hℓ hctrl
  set g₀ := threefoldG0 lam f ℓ hf; rw [hg₀_eq]
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos
  · rw [branchPt_zero, hg₀_eq]
    exact (exitValIci_at_boundary_eq_of_le_stateConstraint hlam (hf i₀) (hℓ i₀)
      (let ⟨a_neg, _, hn, _⟩ := isBranchControllable_iff.mp (hctrl i₀); ⟨a_neg, hn⟩)
      (threefoldG0_le_sc lam f ℓ hf i₀)).symm
  · refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_le_add fun η hη ↦ ?_
      have _ : Nonempty A := (hctrl i₀).nonempty
      have hne_ex : {J : ℝ | ∃ (α : ℝ → A) (hα : Measurable α), J = exitCostFunctional lam
          (fun t ↦ ℓ i₀ (branchTraj (f i₀) (hf i₀) α hα x₀ t) (α t)) g₀
          (firstExitIci 0 (branchTraj (f i₀) (hf i₀) α hα x₀))}.Nonempty :=
        ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩
      have hlt_ex : exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 g₀ x₀ <
          exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 g₀ x₀ + η / 2 :=
        lt_add_of_pos_right _ (by positivity)
      rw [exitValIci_def] at hlt_ex
      rcases exists_lt_of_csInf_lt hne_ex hlt_ex with ⟨_, ⟨α₁, hα₁, rfl⟩, hJ₁⟩
      rw [← exitValIci_def] at hJ₁; set z := branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀
      cases hτ : firstExitIci 0 z with
      | top =>
        rw [hτ, exitCostFunctional_top] at hJ₁
        rcases isAdmissibleThreeStarTraj_of_branchTraj (ℓ := ℓ) hf hctrl hα₁
            (firstExitIci_eq_top_iff.mp hτ) with ⟨α_j, hα_j, hadm, hae⟩
        have hle := threefoldJunctionVal_le_of_admissible (lam := lam) hℓ hα₁ hα_j hadm
        have hceq : discountedCost lam (threefoldTrajCost f ℓ (fun t ↦ branchPt i₀ (z t)) α₁ α_j) =
            discountedCost lam (fun t ↦ ℓ i₀ (z t) (α₁ t)) := by
          rw [discountedCost_def, discountedCost_def]; exact setIntegral_congr_ae measurableSet_Ioi
            (((ae_restrict_iff' measurableSet_Ioi).mp hae).mono fun t ht hmem ↦ by rw [ht hmem])
        rw [hceq] at hle; linarith
      | coe T =>
        rw [hτ, exitCostFunctional_coe] at hJ₁
        rcases firstExitIci_eq_coe_props (continuousOn_branchTraj (hf i₀) hα₁ x₀)
            (by simpa using hx₀) hτ with ⟨hT0, hzT, hstay⟩
        let S₀ := {t : ℝ | 0 ≤ t ∧ z t = 0}; have hS₀_bdd : BddBelow S₀ := ⟨0, fun _ h ↦ h.1⟩
        set T₀ := sInf S₀; have hT₀_mem : T₀ ∈ S₀ :=
          (isClosed_Ici.inter (isClosed_singleton.preimage
            (continuous_branchTraj (hf i₀) hα₁ x₀))).csInf_mem ⟨T, hT0, hzT⟩ hS₀_bdd
        have hT₀_le_T : T₀ ≤ T := csInf_le hS₀_bdd ⟨hT0, hzT⟩
        have hT₀_pos : 0 < T₀ := lt_of_le_of_ne hT₀_mem.1 fun h0 ↦ by
          have hz0 : z 0 = 0 := h0 ▸ hT₀_mem.2
          rw [show z 0 = x₀ from branchTraj_zero (hf i₀) hα₁ x₀] at hz0; linarith
        have hpos_T₀ : ∀ t ∈ Ico 0 T₀, 0 < z t := fun t ht ↦
          lt_of_le_of_ne (hstay t ⟨ht.1, ht.2.le.trans hT₀_le_T⟩) fun h0 ↦
            not_lt.mpr (csInf_le hS₀_bdd ⟨ht.1, h0.symm⟩) ht.2
        have htrunc : (∫ t in (0 : ℝ)..T₀, Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) +
            Real.exp (-lam * T₀) * g₀ ≤
            (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) +
              Real.exp (-lam * T) * g₀ := by
          rcases eq_or_lt_of_le hT₀_le_T with rfl | hT₀_lt
          · exact le_rfl
          · have hex := exp_diff_mul_le_excursion_integral hlam (hf i₀) (hℓ i₀) hT₀_lt
              (threefoldG0_le_sc lam f ℓ hf i₀) hα₁
              (fun s hs ↦ by
                simpa [z, hT₀_mem.2] using branchTraj_add (hf i₀) hα₁ x₀ hT₀_pos.le hs.1)
              (fun t ht ↦ hstay t ⟨hT₀_pos.le.trans ht.1, ht.2⟩) hzT
            have hi_all : IntegrableOn
                (fun t ↦ Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) (Ioi 0) := by
              rcases (hℓ i₀).exists_bound with ⟨M, _, hM⟩
              exact integrableOn_exp_neg_mul_of_bdd (M := M) hlam
                ((hℓ i₀).continuous_uncurry.measurable.comp
                  ((continuous_branchTraj (hf i₀) hα₁ x₀).measurable.prodMk
                    hα₁)).aestronglyMeasurable
                fun t _ ↦ by rw [abs_of_nonneg ((hℓ i₀).nonneg _ _)]; exact hM _ _
            have hadj := intervalIntegral.integral_add_adjacent_intervals
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀_pos.le).mpr
                (hi_all.mono_set Ioc_subset_Ioi_self))
              ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀_lt.le).mpr
                (hi_all.mono_set fun _ ht ↦ lt_of_le_of_lt hT₀_pos.le ht.1))
            linarith
        rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩
        have hne_j : {J : ℝ | ∃ (α_b : ℝ → A) (α_j : ℝ → ThreefoldJunctionControl A)
            (y : ℝ → ThreeStar), Measurable α_b ∧ Measurable α_j ∧
            IsAdmissibleThreeStarTraj f junctionPt α_b α_j y ∧
            J = discountedCost lam (threefoldTrajCost f ℓ y α_b α_j)}.Nonempty :=
          ⟨_, fun _ ↦ a₀ 0, fun _ ↦ .stay a₀, fun _ ↦ junctionPt,
            measurable_const, measurable_const, isAdmissibleThreeStarTraj_stay ha₀, rfl⟩
        have hlt_j : threefoldJunctionVal lam f ℓ junctionPt < g₀ + η / 2 := by
          rw [hg₀_eq]; linarith
        rw [threefoldJunctionVal_def] at hlt_j
        rcases exists_lt_of_csInf_lt hne_j hlt_j with
          ⟨_, ⟨α_b₂, α_j₂, y₂, hα_b₂, hα_j₂, hadm₂, rfl⟩, hJ₂⟩
        rcases isAdmissibleThreeStarTraj_glue hlam hf hℓ hT₀_pos hα₁ hpos_T₀ hT₀_mem.2
            hα_b₂ hα_j₂ hadm₂ with ⟨hα_b, hα_j, hadm_g, hcost_g⟩
        have hle := threefoldJunctionVal_le_of_admissible (lam := lam) hℓ hα_b hα_j hadm_g
        rw [hcost_g] at hle
        have h1 := mul_le_mul_of_nonneg_left hJ₂.le (Real.exp_nonneg (-lam * T₀))
        have h2 : Real.exp (-lam * T₀) * (η / 2) ≤ η / 2 :=
          mul_le_of_le_one_left (by positivity) (Real.exp_le_one_iff.mpr (by nlinarith))
        linarith
    · rcases isBranchControllable_iff.mp (hctrl i₀) with ⟨_, a_pos, _, hpos⟩
      rcases isAdmissibleThreeStarTraj_of_branchTraj (ℓ := ℓ) hf hctrl (α := fun _ ↦ a_pos)
          measurable_const (firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_nonneg_control
            (hf i₀) measurable_const (fun _ _ ↦ hpos.le) hx₀)) with ⟨α_j₀, hα_j₀, hadm₀, _⟩
      rw [threefoldJunctionVal_def]
      refine le_csInf ⟨_, fun _ ↦ a_pos, α_j₀, _, measurable_const, hα_j₀, hadm₀, rfl⟩ ?_
      rintro _ ⟨α_b, α_j, y, hα_b, hα_j, hadm, rfl⟩
      exact branch_lower_bound hlam hf hℓ hctrl hx₀ hα_b hα_j hadm

/-- Global continuity of `threefoldJunctionVal lam f ℓ` on `ThreeStar`. -/
theorem continuous_threefoldJunctionVal {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) : Continuous (threefoldJunctionVal lam f ℓ) :=
  continuous_threeStar_iff.mpr fun i ↦
    (continuousOn_exitValIci (g := threefoldJunctionVal lam f ℓ junctionPt)
      hlam (hf i) (hℓ i) (isControllableAt_zero_iff.mpr (hctrl i))).congr
      fun _ hx ↦ threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hx

/-- Uniform boundedness of `threefoldJunctionVal lam f ℓ` on `ThreeStar`. -/
theorem isBoundedThreeStar_threefoldJunctionVal {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    IsBoundedThreeStar (threefoldJunctionVal lam f ℓ) :=
  isBoundedThreeStar_iff_forall_branch.mpr fun i ↦ by
    rcases isBoundedOn_iff.mp (isBoundedOn_exitValIci (a := 0)
      (g := threefoldJunctionVal lam f ℓ junctionPt) hlam (hf i) (hℓ i)) with ⟨B, hB, hle⟩
    exact isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ by
      rw [threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hx]; exact hle x hx⟩

private lemma isViscositySolOn_threefoldJunctionVal_branch {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (i : Fin 3) :
    IsViscositySolOn lam (branchHamiltonian (f i) (ℓ i)) (Set.Ioi 0)
      (fun x ↦ threefoldJunctionVal lam f ℓ (branchPt i x)) := by
  have hex := isExitViscositySolIci_exitValIci (a := 0)
    (g := threefoldJunctionVal lam f ℓ junctionPt) hlam (hf i) (hℓ i)
    (isControllableAt_zero_iff.mpr (hctrl i))
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
    isExitViscositySupersolIci_iff] at hex
  exact (isViscositySolOn_iff.mpr ⟨hex.1.2.1, hex.2.2.1⟩).congr
    fun _ hx ↦ (threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hx.le).symm

/-- **Theorem 4.2 (`\label{T1}`, `\label{s6}`, `\label{s7}`, `\label{s8}`)**: continuity,
boundedness, junction-value minimum formula, branch exit-time formula, and Dirichlet HJB
characterization/uniqueness of `threefoldJunctionVal`. -/
theorem theorem_4_3_threefold_char {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    let V := threefoldJunctionVal lam f ℓ
    Continuous V ∧ IsBoundedThreeStar V ∧
    V junctionPt = min (threefoldU123 lam f ℓ)
      (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
        (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
          (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) ∧
    (∀ i x, 0 ≤ x → V (branchPt i x) = exitValIci lam (f i) (ℓ i) (hf i) 0 (V junctionPt) x) ∧
    (V junctionPt = threefoldU123 lam f ℓ → ∀ i : Fin 3,
      IsViscositySolOn lam (branchHamiltonian (f i) (ℓ i)) (Set.Ioi 0)
        (fun x ↦ V (branchPt i x)) ∧
      V (branchPt i 0) = threefoldU123 lam f ℓ ∧
      ∀ u : ℝ → ℝ, ContinuousOn u (Set.Ici 0) → IsBoundedOn (Set.Ici 0) u →
        IsViscositySolOn lam (branchHamiltonian (f i) (ℓ i)) (Set.Ioi 0) u →
        u 0 = threefoldU123 lam f ℓ → Set.EqOn u (fun x ↦ V (branchPt i x)) (Set.Ici 0)) ∧
    (∀ i : Fin 3, V junctionPt = stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 →
      (∀ x ≥ 0, V (branchPt i x) = stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 x) ∧
      ∀ j : Fin 3, j ≠ i →
        IsViscositySolOn lam (branchHamiltonian (f j) (ℓ j)) (Set.Ioi 0)
          (fun x ↦ V (branchPt j x)) ∧
        V (branchPt j 0) = stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 ∧
        ∀ u : ℝ → ℝ, ContinuousOn u (Set.Ici 0) → IsBoundedOn (Set.Ici 0) u →
          IsViscositySolOn lam (branchHamiltonian (f j) (ℓ j)) (Set.Ioi 0) u →
          u 0 = stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 →
          Set.EqOn u (fun x ↦ V (branchPt j x)) (Set.Ici 0)) := by
  have hVc := continuous_threefoldJunctionVal hlam hf hℓ hctrl
  have hVb := isBoundedThreeStar_threefoldJunctionVal hlam hf hℓ hctrl
  have hVj := threefoldJunctionVal_junctionPt hlam hf hℓ hctrl
  have hVbr : ∀ i x, 0 ≤ x → threefoldJunctionVal lam f ℓ (branchPt i x) =
      exitValIci lam (f i) (ℓ i) (hf i) 0 (threefoldJunctionVal lam f ℓ junctionPt) x :=
    fun i _ hx ↦ threefoldJunctionVal_branchPt hlam hf hℓ hctrl i hx
  have hVsol := fun i ↦ isViscositySolOn_threefoldJunctionVal_branch hlam hf hℓ hctrl i
  have huniq : ∀ (i : Fin 3) (c : ℝ), threefoldJunctionVal lam f ℓ junctionPt = c →
      ∀ u : ℝ → ℝ, ContinuousOn u (Set.Ici 0) → IsBoundedOn (Set.Ici 0) u →
        IsViscositySolOn lam (branchHamiltonian (f i) (ℓ i)) (Set.Ioi 0) u →
        u 0 = c → Set.EqOn u (fun x ↦ threefoldJunctionVal lam f ℓ (branchPt i x)) (Set.Ici 0) :=
    fun i _ hEq u huc hub hus hu0 ↦ eqOn_Ici_of_isViscositySolOn hlam
      (isRegularHamiltonian1D_branchHamiltonian (hf i) (hℓ i))
      huc (continuous_threeStar_iff.mp hVc i) hub (isBoundedThreeStar_iff_forall_branch.mp hVb i)
      hus (hVsol i) (by rw [branchPt_zero, hEq, hu0])
  refine ⟨hVc, hVb, hVj, hVbr, fun hEq i ↦ ⟨hVsol i, by rw [branchPt_zero, hEq], huniq i _ hEq⟩,
    fun i hEq ↦ ⟨fun x hx ↦ ?_, fun j _ ↦ ⟨hVsol j, by rw [branchPt_zero, hEq], huniq j _ hEq⟩⟩⟩
  rw [hVbr i x hx, hEq]; exact exitValIci_eq_stateConstraintValIci_of_ge hlam (hf i) (hℓ i)
    (let ⟨_, a_pos, _, hp⟩ := isBranchControllable_iff.mp (hctrl i); ⟨a_pos, hp.le⟩) le_rfl x hx

end Theorem43

/-! ### Section 3: Theorem 4.3 — Uniform Convergence of Uniform-Threshold Approximations -/

section Theorem44

variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]

private lemma threeThermostatExtVal_unif_upper_at_zero {lam η : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i : Fin 3,
      threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i 0 <
        threefoldJunctionVal lam f ℓ junctionPt + η := by
  rcases threeThermostatExtVal_junction_closeness (lam := lam) hlam hf hℓ hctrl with
    ⟨C, hC0, r_cl, hr_cl, hclose⟩
  have hVj := threefoldJunctionVal_junctionPt hlam hf hℓ hctrl
  have hC_lt : ∀ {ε : ℝ}, 0 < ε → ε < η / (3 * (C + 1)) → C * ε < η / 3 := fun hε hlt ↦ by
    have := (lt_div_iff₀ (by positivity : 0 < 3 * (C + 1))).mp hlt; nlinarith
  have hsc_case : ∀ k : Fin 3, stateConstraintValIci lam (f k) (ℓ k) (hf k) 0 0 ≤
        threefoldJunctionVal lam f ℓ junctionPt + η / 3 →
      ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i : Fin 3, threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i 0 <
        threefoldJunctionVal lam f ℓ junctionPt + η := fun k hk ↦ by
    refine ⟨min r_cl (η / (3 * (C + 1))), lt_min hr_cl (by positivity), fun ε hε i ↦ ?_⟩
    have hcl := (hclose (fun _ ↦ ε) fun _ ↦ ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).2.2 i k
    simp only [max_self] at hcl
    have hsc := threeThermostatExtVal_le_stateConstraintIci (lam := lam) (ε := fun _ ↦ ε)
      hlam (fun _ ↦ hε.1) hf hℓ (i := k)
      (let ⟨_, a_pos, _, hp⟩ := isBranchControllable_iff.mp (hctrl k); ⟨a_pos, hp.le⟩) le_rfl
    linarith [(abs_le.mp hcl).2, hC_lt hε.1 (hε.2.trans_le (min_le_right _ _))]
  by_cases hu_eq : threefoldJunctionVal lam f ℓ junctionPt = threefoldU123 lam f ℓ
  · rcases nonempty_threefoldA0 hctrl with ⟨a_init, ha_init⟩
    have hneS : {c : ℝ | ∃ a ∈ threefoldA0 f,
        c = ∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j)}.Nonempty := ⟨_, a_init, ha_init, rfl⟩
    have hltS : sInf {c : ℝ | ∃ a ∈ threefoldA0 f,
        c = ∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j)} <
        lam * (threefoldU123 lam f ℓ + η / 3) := by
      rw [threefoldU123_def]; field_simp [hlam.ne']; linarith [mul_pos hlam hη]
    rcases exists_lt_of_csInf_lt hneS hltS with ⟨_, ⟨a, ha, rfl⟩, ha_cost⟩
    have ha_div : (1 / lam) * (∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j)) <
        threefoldU123 lam f ℓ + η / 3 := by
      rw [one_div, inv_mul_eq_div, div_lt_iff₀ hlam]; linarith
    by_cases hneg : ∀ j : Fin 3, f j 0 (a j) < 0
    · rcases threeThermostatExtVal_le_cyclic_asymp (lam := lam) (η := η / 3) hlam hf hℓ hctrl
          a hneg (by positivity) with ⟨r_cyc, hr_cyc, hcyc⟩
      refine ⟨min r_cl (min r_cyc (η / (3 * (C + 1)))),
        lt_min hr_cl (lt_min hr_cyc (by positivity)), fun ε hε i ↦ ?_⟩
      have hcl := (hclose (fun _ ↦ ε) fun _ ↦ ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩).2.1 i
      simp only [max_self] at hcl; have hc := hcyc (fun _ ↦ ε)
        (fun _ ↦ ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩) i
      dsimp only at hc; set τ : Fin 3 → ℝ := fun j ↦ 2 * ε / (-f j 0 (a j))
      have hratio : ((τ 0 * ℓ 0 0 (a 0) + τ 1 * ℓ 1 0 (a 1) + τ 2 * ℓ 2 0 (a 2)) /
          (τ 0 + τ 1 + τ 2)) / lam =
          (1 / lam) * ∑ j : Fin 3, threefoldWeight f a j * ℓ j 0 (a j) := by
        rw [Fin.sum_univ_three, threefoldWeight_eq_inv_ratio hneg 0,
          threefoldWeight_eq_inv_ratio hneg 1, threefoldWeight_eq_inv_ratio hneg 2]
        have hv0 : 0 < -f 0 0 (a 0) := neg_pos.mpr (hneg 0)
        have hv1 : 0 < -f 1 0 (a 1) := neg_pos.mpr (hneg 1)
        have hv2 : 0 < -f 2 0 (a 2) := neg_pos.mpr (hneg 2)
        have hD : 0 < 1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2)) := by positivity
        dsimp only [τ]
        rw [show 2 * ε / (-f 0 0 (a 0)) + 2 * ε / (-f 1 0 (a 1)) + 2 * ε / (-f 2 0 (a 2)) =
          (2 * ε) * (1 / (-f 0 0 (a 0)) + 1 / (-f 1 0 (a 1)) + 1 / (-f 2 0 (a 2))) by ring]
        field_simp [hlam.ne', hε.1.ne', hv0.ne', hv1.ne', hv2.ne', hD.ne']
      rw [hratio] at hc; linarith [(abs_le.mp hcl).2, hu_eq,
        hC_lt hε.1 (hε.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))]
    · push Not at hneg; rcases hneg with ⟨k, hk_nn⟩
      have hk0 : f k 0 (a k) = 0 := le_antisymm ((mem_threefoldA0_iff.mp ha).1 k) hk_nn
      exact hsc_case k
        (by linarith [(threefoldWeight_cost_ge_stateConstraint_of_zero hlam hf hℓ ha hk0).2])
  · have hex_k : ∃ k : Fin 3, stateConstraintValIci lam (f k) (ℓ k) (hf k) 0 0 =
        threefoldJunctionVal lam f ℓ junctionPt := by
      by_contra! hne
      have hge := fun k ↦ lt_of_le_of_ne (hVj ▸ threefoldG0_le_sc lam f ℓ hf k) (hne k).symm
      rcases min_cases (threefoldU123 lam f ℓ)
          (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
            (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
              (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) with ⟨h, _⟩ | ⟨h, _⟩
      · exact hu_eq (hVj.trans h)
      · linarith [hVj.trans h, lt_min (hge 0) (lt_min (hge 1) (hge 2))]
    rcases hex_k with ⟨k, hk⟩; exact hsc_case k (by linarith)

omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma sum_neg_slopes_pos {lam c' : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (hc'_u : c' < threefoldU123 lam f ℓ) :
    let p : Fin 3 → ℝ := fun i ↦
      sInf {r : ℝ | ∃ a : A, f i 0 a < 0 ∧ r = (ℓ i 0 a - lam * c') / (-f i 0 a)}
    0 < p 0 + p 1 + p 2 := by
  intro p; let S : Fin 3 → Set ℝ := fun i ↦
    {r : ℝ | ∃ a : A, f i 0 a < 0 ∧ r = (ℓ i 0 a - lam * c') / (-f i 0 a)}
  have hSne : ∀ i : Fin 3, (S i).Nonempty := fun i ↦
    let ⟨a_neg, _, hn, _⟩ := isBranchControllable_iff.mp (hctrl i); ⟨_, a_neg, hn, rfl⟩
  set δ := (1 / (hf 0).bound + 1 / (hf 1).bound + 1 / (hf 2).bound) *
    (lam * (threefoldU123 lam f ℓ - c'))
  have hδ : 0 < δ := by
    have := (hf 0).bound_pos; have := (hf 1).bound_pos; have := (hf 2).bound_pos
    have : 0 < threefoldU123 lam f ℓ - c' := sub_pos.mpr hc'_u; positivity
  have htriple : ∀ (a₀ a₁ a₂ : A), f 0 0 a₀ < 0 → f 1 0 a₁ < 0 → f 2 0 a₂ < 0 →
      δ ≤ (ℓ 0 0 a₀ - lam * c') / (-f 0 0 a₀) + (ℓ 1 0 a₁ - lam * c') / (-f 1 0 a₁) +
        (ℓ 2 0 a₂ - lam * c') / (-f 2 0 a₂) := fun a₀ a₁ a₂ h0 h1 h2 ↦ by
    let a : Fin 3 → A := ![a₀, a₁, a₂]; have hneg : ∀ i : Fin 3, f i 0 (a i) < 0 := fun i ↦ by
      rcases fin3_cases' i with rfl | rfl | rfl <;> assumption
    have ha : a ∈ threefoldA0 f :=
      mem_threefoldA0_iff.mpr ⟨fun i ↦ (hneg i).le, fun i _ _ ↦ Or.inl (hneg i)⟩
    have hsum_ge : lam * threefoldU123 lam f ℓ ≤
        ∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i) := by
      have hm := mul_le_mul_of_nonneg_left (threefoldU123_le hlam hℓ ha) hlam.le
      rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hm
    set v0 := -f 0 0 a₀; set v1 := -f 1 0 a₁; set v2 := -f 2 0 a₂
    have hv0 : 0 < v0 := neg_pos.mpr h0; have hv1 : 0 < v1 := neg_pos.mpr h1
    have hv2 : 0 < v2 := neg_pos.mpr h2; have hD_pos : 0 < 1 / v0 + 1 / v1 + 1 / v2 := by positivity
    have hinv : ∀ i : Fin 3, 1 / (hf i).bound ≤ 1 / (-f i 0 (a i)) := fun i ↦
      one_div_le_one_div_of_le (neg_pos.mpr (hneg i))
        (by simpa [abs_of_neg (hneg i)] using (hf i).abs_le_bound 0 (a i))
    have hident : (ℓ 0 0 a₀ - lam * c') / v0 + (ℓ 1 0 a₁ - lam * c') / v1 +
        (ℓ 2 0 a₂ - lam * c') / v2 = (1 / v0 + 1 / v1 + 1 / v2) *
          ((∑ i : Fin 3, threefoldWeight f a i * ℓ i 0 (a i)) - lam * c') := by
      rw [Fin.sum_univ_three, threefoldWeight_eq_inv_ratio hneg 0,
        threefoldWeight_eq_inv_ratio hneg 1, threefoldWeight_eq_inv_ratio hneg 2]
      change (ℓ 0 0 a₀ - lam * c') / v0 + (ℓ 1 0 a₁ - lam * c') / v1 +
        (ℓ 2 0 a₂ - lam * c') / v2 = (1 / v0 + 1 / v1 + 1 / v2) *
          ((1 / v0 / (1 / v0 + 1 / v1 + 1 / v2)) * ℓ 0 0 a₀ +
           (1 / v1 / (1 / v0 + 1 / v1 + 1 / v2)) * ℓ 1 0 a₁ +
           (1 / v2 / (1 / v0 + 1 / v1 + 1 / v2)) * ℓ 2 0 a₂ - lam * c')
      field_simp [hv0.ne', hv1.ne', hv2.ne', hD_pos.ne']; ring
    rw [hident]
    exact (mul_le_mul_of_nonneg_right (add_le_add (add_le_add (hinv 0) (hinv 1)) (hinv 2))
      (by nlinarith [sub_pos.mpr hc'_u])).trans (mul_le_mul_of_nonneg_left (by linarith) hD_pos.le)
  have h1 : ∀ r₁ ∈ S 1, ∀ r₂ ∈ S 2, δ - r₁ - r₂ ≤ p 0 := by
    rintro _ ⟨a₁, h1, rfl⟩ _ ⟨a₂, h2, rfl⟩
    exact le_csInf (hSne 0) fun _ ⟨a₀, h0, heq⟩ ↦ by linarith [htriple a₀ a₁ a₂ h0 h1 h2]
  have h2 : ∀ r₂ ∈ S 2, δ - p 0 - r₂ ≤ p 1 := fun r₂ hr₂ ↦
    le_csInf (hSne 1) fun r₁ hr₁ ↦ by linarith [h1 r₁ hr₁ r₂ hr₂]
  have h3 : δ - p 0 - p 1 ≤ p 2 := le_csInf (hSne 2) fun r₂ hr₂ ↦ by linarith [h2 r₂ hr₂]
  linarith

private lemma threeThermostatExtVal_unif_lower_at_zero {lam η : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) (hη : 0 < η) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i : Fin 3,
      threefoldJunctionVal lam f ℓ junctionPt - η <
        threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i 0 := by
  set V0 := threefoldJunctionVal lam f ℓ junctionPt; set c₀ := V0 - η / 2; set c' := V0 - η / 4
  have hVj := threefoldJunctionVal_junctionPt hlam hf hℓ hctrl
  have hc'_u : c' < threefoldU123 lam f ℓ := by
    have : V0 ≤ threefoldU123 lam f ℓ := by dsimp only [V0]; rw [hVj]; exact min_le_left _ _
    dsimp only [c']; linarith
  have hc'_sc : ∀ i : Fin 3, c' < stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 := fun i ↦ by
    have : V0 ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 := by
      dsimp only [V0]; rw [hVj]; exact threefoldG0_le_sc lam f ℓ hf i
    dsimp only [c']; linarith
  have hsum_pos := sum_neg_slopes_pos hlam hf hℓ hctrl hc'_u
  rcases threeThermostatExtVal_ge_of_weighted_sum_slopes_pos hlam hf hℓ hctrl
      (show c₀ < c' by dsimp only [c₀, c']; linarith) hc'_sc with ⟨r_bar, hr_bar, hbar⟩
  rcases threeThermostatExtVal_junction_closeness (lam := lam) hlam hf hℓ hctrl with
    ⟨C, hC0, r_cl, hr_cl, hclose⟩
  refine ⟨min r_bar (min r_cl (η / (4 * (C + 1)))),
    lt_min hr_bar (lt_min hr_cl (by positivity)), fun ε hε i ↦ ?_⟩
  let p : Fin 3 → ℝ := fun j ↦
    sInf {r : ℝ | ∃ a : A, f j 0 a < 0 ∧ r = (ℓ j 0 a - lam * c') / (-f j 0 a)}
  have hwpos : 0 < ε * p 0 + ε * p 1 + ε * p 2 := by
    rw [show ε * p 0 + ε * p 1 + ε * p 2 = ε * (p 0 + p 1 + p 2) by ring]
    exact mul_pos hε.1 hsum_pos
  rcases hbar (fun _ ↦ ε) (fun _ ↦ ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩) hwpos with ⟨j, hj⟩
  have hcl := hclose (fun _ ↦ ε)
    (fun _ ↦ ⟨hε.1, hε.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩)
  have h1 := hcl.1 i j; have h2 := hcl.2.1 i; simp only [max_self] at h1 h2
  have hCε : 2 * C * ε ≤ η / 2 := by
    have := (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp
      (hε.2.le.trans ((min_le_right _ _).trans (min_le_right _ _))); nlinarith [hε.1]
  dsimp only [c₀] at hj; linarith [(abs_le.mp h1).1, (abs_le.mp h2).1]

private lemma threeThermostatExtVal_isViscositySolOn_Ioi {lam ε : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hε : 0 < ε) (hf : ∀ i, IsBranchDynamics (f i))
    (hℓ : ∀ i, IsBranchCost (ℓ i)) (hctrl : ∀ i, IsBranchControllable (f i)) (i : Fin 3) :
    IsViscositySolOn lam (branchHamiltonian (f i) (ℓ i)) (Set.Ioi 0)
      (threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i) := by
  have hex := threeThermostatExtVal_isExitSol (ε := fun _ ↦ ε) hlam (fun _ ↦ hε) hf hℓ hctrl i
  rw [isExitViscositySolIci_iff, isExitViscositySubsolIci_iff,
    isExitViscositySupersolIci_iff] at hex
  have hsubI : Set.Ioi (0 : ℝ) ⊆ Set.Ioi (-ε) := fun x hx ↦ by
    change -ε < x; linarith [mem_Ioi.mp hx]
  have hsub := hex.1.2.1.mono_open hsubI isOpen_Ioi
  have hsup := hex.2.2.1.mono_open hsubI isOpen_Ioi; refine isViscositySolOn_iff.mpr
    ⟨isViscositySubsolOn_iff.mpr ⟨hsub.continuousOn, fun x₀ hx₀ φ hφ hmax ↦ ?_⟩,
     isViscositySupersolOn_iff.mpr ⟨hsup.continuousOn, fun x₀ hx₀ φ hφ hmin ↦ ?_⟩⟩
  · simpa [branchHamiltonian_extendRight0_of_nonneg (f i) (ℓ i) hx₀.le] using
      hsub.subsol_ineq hx₀ hφ hmax
  · simpa [branchHamiltonian_extendRight0_of_nonneg (f i) (ℓ i) hx₀.le] using
      hsup.supersol_ineq hx₀ hφ hmin

/-- **Theorem 4.3 (`\label{limitsogliefisse}`, `\label{s16}`)**: as `ε → 0⁺`, the uniform-threshold
cyclic thermostatic value functions `threeThermostatExtVal lam (fun _ ↦ ε)` converge uniformly on
all three branches `[0, ∞)` to `threefoldJunctionVal lam f ℓ`, with branch-independent limit
`threefoldJunctionVal lam f ℓ junctionPt` at the junction `x = 0`. -/
theorem theorem_4_4_uniform_limit {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i)) (hℓ : ∀ i, IsBranchCost (ℓ i))
    (hctrl : ∀ i, IsBranchControllable (f i)) :
    let V := threefoldJunctionVal lam f ℓ
    let V_unif : ℝ → Fin 3 → ℝ → ℝ :=
      fun ε i x ↦ threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i x
    (∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i : Fin 3, ∀ x ≥ 0,
      |V_unif ε i x - V (branchPt i x)| < η) ∧
    (∀ i : Fin 3, Tendsto (fun ε ↦ V_unif ε i 0) (𝓝[>] 0) (𝓝 (V junctionPt))) := by
  have hunif : ∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i : Fin 3, ∀ x ≥ 0,
      |threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i x -
        threefoldJunctionVal lam f ℓ (branchPt i x)| < η := fun η hη ↦ by
    rcases threeThermostatExtVal_unif_upper_at_zero hlam hf hℓ hctrl hη with ⟨ε₁, hε₁, hup⟩
    rcases threeThermostatExtVal_unif_lower_at_zero hlam hf hℓ hctrl hη with ⟨ε₂, hε₂, hlo⟩
    refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun ε hε i x hx ↦ ?_⟩
    have hsubI : Set.Ici (0 : ℝ) ⊆ Set.Ici (-ε) := fun z hz ↦ by
      change -ε ≤ z; linarith [mem_Ici.mp hz, hε.1]
    have hEb : IsBoundedOn (Ici 0) (threeThermostatExtVal lam (fun _ ↦ ε) f ℓ hf i) := by
      rcases isBoundedOn_iff.mp (isBoundedOn_threeThermostatExtVal (ε := fun _ ↦ ε) hlam
        (fun _ ↦ hε.1) hf hℓ i) with ⟨B, hB, hle⟩
      exact isBoundedOn_iff.mpr ⟨B, hB, fun z hz ↦ hle z (hsubI hz)⟩
    have hlip := abs_sub_le_abs_sub_Ici hlam
      (isRegularHamiltonian1D_branchHamiltonian (hf i) (hℓ i))
      ((continuousOn_threeThermostatExtVal (ε := fun _ ↦ ε) hlam (fun _ ↦ hε.1)
        hf hℓ hctrl i).mono hsubI)
      (continuous_threeStar_iff.mp (continuous_threefoldJunctionVal hlam hf hℓ hctrl) i) hEb
      (isBoundedThreeStar_iff_forall_branch.mp
        (isBoundedThreeStar_threefoldJunctionVal hlam hf hℓ hctrl) i)
      (threeThermostatExtVal_isViscositySolOn_Ioi hlam hε.1 hf hℓ hctrl i)
      (isViscositySolOn_threefoldJunctionVal_branch hlam hf hℓ hctrl i) x hx
    rw [branchPt_zero] at hlip; exact hlip.trans_lt (abs_lt.mpr
      ⟨by linarith [hlo ε ⟨hε.1, hε.2.trans_le (min_le_right _ _)⟩ i],
       by linarith [hup ε ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩ i]⟩)
  refine ⟨hunif, fun i ↦ Metric.tendsto_nhds.mpr fun η hη ↦ ?_⟩
  rcases hunif η hη with ⟨ε₀, hε₀, hball⟩
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  simpa [Real.dist_eq, branchPt_zero] using hball ε hε i 0 le_rfl

end Theorem44

end Papers.arxiv_1710_07160
