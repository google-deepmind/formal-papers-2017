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

public import Mathlib.Probability.Martingale.Basic
public import Papers.arxiv_1709_10506.TreeProjection

import PaperLib.Probability.Martingale.Azuma
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.Probability.Kernel.MeasurableIntegral
import TauCeti.Probability.Kernel.Composition.Power

/-!
# Linear Speed Martingale Decomposition and `c(p) ≤ p` Upper Bound

Formalizes (under standard Lean axioms) the Section 6.3 linear-speed martingale decomposition and
upper speed bound of the Bernoulli Growth Random Walk (BGRW):

1. **Local speed drift `speedLocalFn`**: the `1`-local bounded observable
   `ψ([T, x]) = p(d - 1)/(d + 1) + (1 - p)(d - 2)/d` (`0` at isolated roots `d = 0`), its
   continuity, measurability, and uniform bound `|speedLocalFn p x| ≤ 1`.
2. **One-step `distNat` drift and valid steps**: `IsValidBGRWStep`, almost-sure validity under
   `bgrwLaw`, exact formula
   `∫ Δ dist_T(X_t, root) dK_p(s) = speedLocalFn p s.toTreeClass` whenever `s.posNat ≠ root`,
   and the root-visit error bound `≤ 2 * 1_{s.posNat = root}`.
3. **Bounded-increment martingale SLLN, Doob reduction, and `c(p) ≤ p`**: Azuma-based strong
   law `M_n / n → 0` a.s., deduction of `dist(X_n, root) / n → c` from transience at `root` and
   empirical convergence of `speedLocalFn p`, and the upper bound `c ≤ p` from vertex-count
   expectation `𝔼[|V(T_n)|] = 1 + n p` started from `pathBGRWState 0`.

## Source correspondence
- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.3, lines 110–141):
  `speedLocalFn`, `integral_bgrwKernel_distNat_sub_of_ne`, `ae_tendsto_martingale_div_atTop_zero`,
  `ae_tendsto_distNat_div_of_empirical_tendsto`, `speed_le_p_of_tendsto_pathZero`.
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 1. Local Speed Drift Function `speedLocalFn` -/

section SpeedLocalFn

/-- One-step expected radial drift observable `ψ([T, x])` on `RootedTreeClass` (`0` at degree
`0`, and `p * (d - 1) / (d + 1) + (1 - p) * (d - 2) / d` for `d ≥ 1`). -/
noncomputable def speedLocalFn (p : ℝ) (x : RootedTreeClass) : ℝ :=
  if rootDeg x = 0 then 0
  else p * ((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1) +
    (1 - p) * ((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ)

/-- Definitional expansion of `speedLocalFn`. -/
theorem speedLocalFn_def (p : ℝ) (x : RootedTreeClass) :
    speedLocalFn p x =
      if rootDeg x = 0 then 0
      else p * ((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1) +
        (1 - p) * ((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ) := by rfl

/-- Evaluation of `speedLocalFn p x` when `rootDeg x ≠ 0`. -/
theorem speedLocalFn_of_rootDeg_ne_zero (p : ℝ) {x : RootedTreeClass} (hx : rootDeg x ≠ 0) :
    speedLocalFn p x = p * ((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1) +
      (1 - p) * ((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ) := by
  rw [speedLocalFn_def, ite_eq_right_iff.mpr (fun h ↦ (hx h).elim)]

/-- `speedLocalFn p` is `1`-local on `RootedTreeClass`. -/
theorem isRLocal_speedLocalFn (p : ℝ) : IsRLocal 1 (speedLocalFn p) := fun x ↦ by
  simp only [speedLocalFn_def, rootDeg_treeBall_of_one_le le_rfl x]

/-- `speedLocalFn p` is a local function on `RootedTreeClass`. -/
theorem isLocalFunction_speedLocalFn (p : ℝ) : IsLocalFunction (speedLocalFn p) :=
  ⟨1, isRLocal_speedLocalFn p⟩

/-- `speedLocalFn p` is continuous on `RootedTreeClass`. -/
theorem continuous_speedLocalFn (p : ℝ) : Continuous (speedLocalFn p) :=
  (isRLocal_speedLocalFn p).continuous

/-- `speedLocalFn p` is Borel measurable on `RootedTreeClass`. -/
@[fun_prop] theorem measurable_speedLocalFn (p : ℝ) : Measurable (speedLocalFn p) :=
  (isRLocal_speedLocalFn p).measurable

/-- For `0 ≤ p ≤ 1`, `|speedLocalFn p x| ≤ 1` for every `x : RootedTreeClass`. -/
theorem abs_speedLocalFn_le_one {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x : RootedTreeClass) :
    |speedLocalFn p x| ≤ 1 := by
  by_cases h0 : rootDeg x = 0
  · simp [speedLocalFn_def, h0]
  · rw [speedLocalFn_of_rootDeg_ne_zero p h0]
    have hd : (1 : ℝ) ≤ (rootDeg x : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h0
    have ha : |((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1)| ≤ 1 := by
      rw [abs_div, abs_of_nonneg (by linarith), abs_of_pos (by linarith),
        div_le_one (by linarith)]
      linarith
    have hb : |((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < (rootDeg x : ℝ) by linarith),
        div_le_one (by linarith), abs_le]
      constructor <;> linarith
    have hrew : p * ((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1) +
        (1 - p) * ((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ) =
        p * (((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1)) +
        (1 - p) * (((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ)) := by ring
    rw [hrew]
    calc |p * (((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1)) +
          (1 - p) * (((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ))|
        ≤ |p * (((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1))| +
          |(1 - p) * (((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ))| := abs_add_le _ _
      _ = p * |((rootDeg x : ℝ) - 1) / ((rootDeg x : ℝ) + 1)| +
          (1 - p) * |((rootDeg x : ℝ) - 2) / (rootDeg x : ℝ)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hp0, abs_of_nonneg (sub_nonneg.mpr hp1)]
      _ ≤ p * 1 + (1 - p) * 1 :=
          add_le_add (mul_le_mul_of_nonneg_left ha hp0)
            (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr hp1))
      _ = 1 := by ring

end SpeedLocalFn

/-! ### 2. One-Step `distNat` Drift and Valid BGRW Transitions -/

section OneStepDrift

/-- Predicate characterizing every possible one-step transition `(s, s')` of `bgrwKernel p`. -/
def IsValidBGRWStep (s s' : BGRWState) : Prop :=
  (∃ y ∈ s.neighborFinsetNat s.posNat, s' = s.jumpTo y) ∨
  (s.degAtPos = 0 ∧ s' = s) ∨
  (∃ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat, s' = s.addLeafAtPos.jumpTo y)

/-- Definitional expansion of `IsValidBGRWStep`. -/
theorem isValidBGRWStep_def (s s' : BGRWState) :
    IsValidBGRWStep s s' =
      ((∃ y ∈ s.neighborFinsetNat s.posNat, s' = s.jumpTo y) ∨
      (s.degAtPos = 0 ∧ s' = s) ∨
      (∃ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat, s' = s.addLeafAtPos.jumpTo y)) := by rfl

/-- Characterization of `IsValidBGRWStep`. -/
theorem isValidBGRWStep_iff (s s' : BGRWState) :
    IsValidBGRWStep s s' ↔
      (∃ y ∈ s.neighborFinsetNat s.posNat, s' = s.jumpTo y) ∨
      (s.degAtPos = 0 ∧ s' = s) ∨
      (∃ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat, s' = s.addLeafAtPos.jumpTo y) :=
  Iff.rfl

/-- A valid BGRW step never removes vertices. -/
theorem IsValidBGRWStep.verts_subset {s s' : BGRWState} (h : IsValidBGRWStep s s') :
    s.verts ⊆ s'.verts := by
  rcases h with ⟨y, _, rfl⟩ | ⟨_, rfl⟩ | ⟨y, _, rfl⟩
  · rw [s.verts_jumpTo]
  · exact Subset.rfl
  · rw [s.addLeafAtPos.verts_jumpTo, s.verts_addLeafAtPos]; exact subset_insert _ _

/-- A valid BGRW step preserves existing adjacencies. -/
theorem IsValidBGRWStep.adjNat_mono {s s' : BGRWState} (h : IsValidBGRWStep s s')
    {u v : ℕ} (hadj : s.adjNat u v) : s'.adjNat u v := by
  rcases h with ⟨y, _, rfl⟩ | ⟨_, rfl⟩ | ⟨y, _, rfl⟩
  · rwa [s.adjNat_jumpTo]
  · exact hadj
  · rw [s.addLeafAtPos.adjNat_jumpTo, s.adjNat_addLeafAtPos]; exact Or.inl hadj

/-- A valid BGRW step preserves tree distances between pre-existing vertices. -/
theorem IsValidBGRWStep.distNat_eq_of_mem {s s' : BGRWState} (h : IsValidBGRWStep s s')
    {u v : ℕ} (hu : u ∈ s.verts) (hv : v ∈ s.verts) : s'.distNat u v = s.distNat u v := by
  rcases h with ⟨y, _, rfl⟩ | ⟨_, rfl⟩ | ⟨y, _, rfl⟩
  · exact s.distNat_jumpTo y u v
  · rfl
  · rw [s.addLeafAtPos.distNat_jumpTo, s.distNat_addLeafAtPos_of_mem hu hv]

/-- After a valid BGRW step, the walker either stays put, moves to an old neighbor, or moves
to the newly attached leaf `s.freshVertex`. -/
theorem IsValidBGRWStep.posNat_eq_or_adjNat {s s' : BGRWState} (h : IsValidBGRWStep s s') :
    s'.posNat = s.posNat ∨
      (s'.posNat ∈ s.verts ∧ s.adjNat s.posNat s'.posNat) ∨
      s'.posNat = s.freshVertex := by
  rcases h with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
  · have hy_v := s.mem_of_mem_neighborFinsetNat hy
    rw [s.posNat_jumpTo_of_mem hy_v]
    exact Or.inr (Or.inl ⟨hy_v, s.mem_neighborFinsetNat.mp hy⟩)
  · exact Or.inl rfl
  · have hy_v := s.addLeafAtPos.mem_of_mem_neighborFinsetNat hy
    rw [s.addLeafAtPos.posNat_jumpTo_of_mem hy_v]
    rw [s.neighborFinsetNat_addLeafAtPos_posNat, Finset.mem_insert] at hy
    rcases hy with rfl | hy
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl ⟨s.mem_of_mem_neighborFinsetNat hy, s.mem_neighborFinsetNat.mp hy⟩)

/-- A valid BGRW step changes the walker's distance to any pre-existing vertex by at most `1`. -/
theorem IsValidBGRWStep.abs_distNat_sub_le_one {s s' : BGRWState} (h : IsValidBGRWStep s s')
    {root : ℕ} (hroot : root ∈ s.verts) :
    |(s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ)| ≤ 1 := by
  have hstep : ∀ {t : BGRWState} {z : ℕ}, t.adjNat t.posNat z → root ∈ t.verts →
      |(t.distNat z root : ℝ) - (t.distNat t.posNat root : ℝ)| ≤ 1 := fun {t z} hadj hrt ↦ by
    have h1 := t.distNat_triangle (t.adjNat_mem_right hadj) t.posNat_mem_verts hrt
    have h2 := t.distNat_triangle t.posNat_mem_verts (t.adjNat_mem_right hadj) hrt
    have ha1 : t.distNat t.posNat z = 1 := t.distNat_eq_one_iff_adjNat.mpr hadj
    have ha2 : t.distNat z t.posNat = 1 :=
      t.distNat_eq_one_iff_adjNat.mpr (BGRWState.adjNat_symm hadj)
    rw [abs_le]
    constructor <;> linarith [show (t.distNat z root : ℝ) ≤ 1 + (t.distNat t.posNat root : ℝ) by
        exact_mod_cast ha2 ▸ h1,
      show (t.distNat t.posNat root : ℝ) ≤ 1 + (t.distNat z root : ℝ) by exact_mod_cast ha1 ▸ h2]
  rcases h with ⟨y, hy, rfl⟩ | ⟨_, rfl⟩ | ⟨y, hy, rfl⟩
  · rw [s.posNat_jumpTo_of_mem (s.mem_of_mem_neighborFinsetNat hy), s.distNat_jumpTo]
    exact hstep (s.mem_neighborFinsetNat.mp hy) hroot
  · simp
  · rw [s.addLeafAtPos.posNat_jumpTo_of_mem (s.addLeafAtPos.mem_of_mem_neighborFinsetNat hy),
      s.addLeafAtPos.distNat_jumpTo,
      ← s.distNat_addLeafAtPos_of_mem s.posNat_mem_verts hroot]
    have hm : root ∈ s.addLeafAtPos.verts :=
      s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hroot
    have hadj : s.addLeafAtPos.adjNat s.addLeafAtPos.posNat y := by
      rw [s.posNat_addLeafAtPos]
      exact s.addLeafAtPos.mem_neighborFinsetNat.mp (by simpa [s.posNat_addLeafAtPos] using hy)
    simpa only [s.posNat_addLeafAtPos] using hstep hadj hm

private lemma measurableSet_bgrwState_eq :
    MeasurableSet {p : BGRWState × BGRWState | p.1 = p.2} := by
  have h1 : ∀ u : ℕ, MeasurableSet {p : BGRWState × BGRWState | u ∈ p.1.verts ↔ u ∈ p.2.verts} :=
    fun u ↦ by
      have ha : MeasurableSet {p : BGRWState × BGRWState | u ∈ p.1.verts} :=
        (measurableSet_mem_verts u).preimage measurable_fst
      have hb : MeasurableSet {p : BGRWState × BGRWState | u ∈ p.2.verts} :=
        (measurableSet_mem_verts u).preimage measurable_snd
      rw [show {p : BGRWState × BGRWState | u ∈ p.1.verts ↔ u ∈ p.2.verts} =
          ({p | u ∈ p.1.verts} ∩ {p | u ∈ p.2.verts}) ∪
          ({p | u ∈ p.1.verts}ᶜ ∩ {p | u ∈ p.2.verts}ᶜ) by
        ext p; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]; tauto]
      exact (ha.inter hb).union (ha.compl.inter hb.compl)
  have h2 : ∀ e : ℕ × ℕ,
      MeasurableSet {p : BGRWState × BGRWState | p.1.adjNat e.1 e.2 ↔ p.2.adjNat e.1 e.2} :=
    fun e ↦ by
      have ha : MeasurableSet {p : BGRWState × BGRWState | p.1.adjNat e.1 e.2} :=
        (measurableSet_adjNat e.1 e.2).preimage measurable_fst
      have hb : MeasurableSet {p : BGRWState × BGRWState | p.2.adjNat e.1 e.2} :=
        (measurableSet_adjNat e.1 e.2).preimage measurable_snd
      rw [show {p : BGRWState × BGRWState | p.1.adjNat e.1 e.2 ↔ p.2.adjNat e.1 e.2} =
          ({p | p.1.adjNat e.1 e.2} ∩ {p | p.2.adjNat e.1 e.2}) ∪
          ({p | p.1.adjNat e.1 e.2}ᶜ ∩ {p | p.2.adjNat e.1 e.2}ᶜ) by
        ext p; simp only [mem_ofPred_eq, mem_union, mem_inter_iff, mem_compl_iff]; tauto]
      exact (ha.inter hb).union (ha.compl.inter hb.compl)
  have h3 : MeasurableSet {p : BGRWState × BGRWState | p.1.posNat = p.2.posNat} :=
    measurableSet_eq_fun (measurable_posNat.comp measurable_fst)
      (measurable_posNat.comp measurable_snd)
  rw [show {p : BGRWState × BGRWState | p.1 = p.2} =
      (⋂ u : ℕ, {p | u ∈ p.1.verts ↔ u ∈ p.2.verts}) ∩
      (⋂ e : ℕ × ℕ, {p | p.1.adjNat e.1 e.2 ↔ p.2.adjNat e.1 e.2}) ∩
      {p | p.1.posNat = p.2.posNat} by
    ext ⟨s₁, s₂⟩
    simp only [mem_ofPred_eq, mem_inter_iff, mem_iInter, Prod.forall]
    exact ⟨fun h ↦ h ▸ ⟨⟨fun _ ↦ Iff.rfl, fun _ _ ↦ Iff.rfl⟩, rfl⟩,
      fun ⟨⟨hv, ha⟩, hp⟩ ↦ BGRWState.ext (Set.ext hv) ha hp⟩]
  exact ((MeasurableSet.iInter h1).inter (MeasurableSet.iInter fun e ↦ h2 e)).inter h3

private lemma measurableSet_isValidBGRWStep_pair :
    MeasurableSet {q : BGRWState × BGRWState | IsValidBGRWStep q.1 q.2} := by
  have heq : {q : BGRWState × BGRWState | IsValidBGRWStep q.1 q.2} =
      (⋃ y : ℕ, {q | q.1.adjNat q.1.posNat y} ∩ {q | q.2 = q.1.jumpTo y}) ∪
      (({q | q.1.degAtPos = 0} ∩ {q | q.1 = q.2}) ∪
      (⋃ y : ℕ, {q | q.1.addLeafAtPos.adjNat q.1.posNat y} ∩
        {q | q.2 = q.1.addLeafAtPos.jumpTo y})) := by
    ext ⟨s, s'⟩
    simp only [mem_ofPred_eq, IsValidBGRWStep, mem_union, mem_iUnion, mem_inter_iff,
      BGRWState.mem_neighborFinsetNat, eq_comm (a := s)]
  have hm_adj : ∀ y : ℕ,
      MeasurableSet {q : BGRWState × BGRWState | q.1.adjNat q.1.posNat y} := fun y ↦ by
    rw [show {q : BGRWState × BGRWState | q.1.adjNat q.1.posNat y} =
        ⋃ x : ℕ, {q | q.1.posNat = x} ∩ {q | q.1.adjNat x y} by ext q; simp]
    exact MeasurableSet.iUnion fun x ↦
      ((measurable_posNat.comp measurable_fst) (measurableSet_singleton x)).inter
        ((measurableSet_adjNat x y).preimage measurable_fst)
  have hm_adj_add : ∀ y : ℕ,
      MeasurableSet {q : BGRWState × BGRWState | q.1.addLeafAtPos.adjNat q.1.posNat y} :=
    fun y ↦ by
      rw [show {q : BGRWState × BGRWState | q.1.addLeafAtPos.adjNat q.1.posNat y} =
          ⋃ x : ℕ, {q | q.1.posNat = x} ∩ {q | q.1.addLeafAtPos.adjNat x y} by ext q; simp]
      exact MeasurableSet.iUnion fun x ↦
        ((measurable_posNat.comp measurable_fst) (measurableSet_singleton x)).inter
          ((measurableSet_adjNat x y).preimage (measurable_addLeafAtPos.comp measurable_fst))
  rw [heq]
  refine (MeasurableSet.iUnion fun y ↦ (hm_adj y).inter ?_).union
    ((((measurable_degAtPos.comp measurable_fst) (measurableSet_singleton 0)).inter
      measurableSet_bgrwState_eq).union
      (MeasurableSet.iUnion fun y ↦ (hm_adj_add y).inter ?_))
  · exact measurableSet_bgrwState_eq.preimage
      (measurable_snd.prodMk ((measurable_jumpTo y).comp measurable_fst))
  · exact measurableSet_bgrwState_eq.preimage
      (measurable_snd.prodMk (((measurable_jumpTo y).comp measurable_addLeafAtPos).comp
        measurable_fst))

private lemma ae_bgrwKernel_isValidBGRWStep (p : ℝ) (s : BGRWState) :
    ∀ᵐ s' ∂bgrwKernel p s, IsValidBGRWStep s s' := by
  let Bad : Set BGRWState := {s' | ¬ IsValidBGRWStep s s'}
  have hmBad : MeasurableSet Bad :=
    (measurableSet_isValidBGRWStep_pair.preimage (measurable_const.prodMk measurable_id)).compl
  rw [ae_iff, show {s' | ¬ IsValidBGRWStep s s'} = Bad by rfl, ← lintegral_indicator_one hmBad,
    lintegral_bgrwKernel]
  have h1 : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      ENNReal.ofReal (clampProb p / (s.degAtPos + 1 : ℝ)) *
        Bad.indicator 1 (s.addLeafAtPos.jumpTo y)) = 0 :=
    Finset.sum_eq_zero fun y hy ↦ by
      have hv : IsValidBGRWStep s (s.addLeafAtPos.jumpTo y) := Or.inr (Or.inr ⟨y, hy, rfl⟩)
      simp [Bad, hv]
  rw [h1, zero_add]
  split_ifs with hd
  · have hv : IsValidBGRWStep s s := Or.inr (Or.inl ⟨hd, rfl⟩)
    simp [Bad, hv]
  · exact Finset.sum_eq_zero fun y hy ↦ by
      have hv : IsValidBGRWStep s (s.jumpTo y) := Or.inl ⟨y, hy, rfl⟩
      simp [Bad, hv]

/-- Almost surely under `bgrwLaw μ p`, every transition `(ω t, ω (t + 1))` is a valid
BGRW step (`IsValidBGRWStep`). -/
theorem ae_bgrwLaw_isValidBGRWStep (p : ℝ) (μ : Measure BGRWState) [IsFiniteMeasure μ] :
    ∀ᵐ ω ∂bgrwLaw μ p, ∀ t : ℕ, IsValidBGRWStep (ω t) (ω (t + 1)) := by
  rw [ae_all_iff]
  intro t
  let P := bgrwLaw μ p
  let Bad : Set (BGRWState × BGRWState) := {q | ¬ IsValidBGRWStep q.1 q.2}
  have hmBad : MeasurableSet Bad := measurableSet_isValidBGRWStep_pair.compl
  have hmap : P.map (fun ω : ℕ → BGRWState ↦ (ω t, ω (t + 1))) =
      ((P.map (fun ω ↦ ω t)) ⊗ₘ bgrwKernel p) := by
    simpa only [P, bgrwLaw_def] using markovChainLaw_map_pair_succ μ (bgrwKernel p) t
  have hmeas : Measurable (fun ω : ℕ → BGRWState ↦ (ω t, ω (t + 1))) :=
    (measurable_pi_apply t).prodMk (measurable_pi_apply (t + 1))
  have hnull : P ((fun ω ↦ (ω t, ω (t + 1))) ⁻¹' Bad) = 0 := by
    rw [← Measure.map_apply hmeas hmBad, hmap, Measure.compProd_apply hmBad]
    refine (lintegral_eq_zero_iff' ?_).mpr ?_
    · exact (Kernel.measurable_kernel_prodMk_left hmBad).aemeasurable
    · filter_upwards with s
      have h0 : bgrwKernel p s {s' | ¬ IsValidBGRWStep s s'} = 0 :=
        ae_iff.mp (ae_bgrwKernel_isValidBGRWStep p s)
      simpa only [Bad, preimage_ofPred_eq, Pi.zero_apply] using h0
  exact ae_iff.mpr hnull

/-- Integrability of the one-step distance increment `s' ↦ dist(s'.pos, root) - dist(s.pos, root)`
under `bgrwKernel p s`. -/
theorem integrable_bgrwKernel_distNat_sub (p : ℝ) (s : BGRWState) (root : ℕ) :
    Integrable (fun s' ↦ ((s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ)))
      (bgrwKernel p s) :=
  integrable_bgrwKernel p s _

private lemma exists_unique_parent_neighbor {s : BGRWState} {root : ℕ} (hroot : root ∈ s.verts)
    (hne : s.posNat ≠ root) :
    ∃ u₀ ∈ s.neighborFinsetNat s.posNat,
      s.distNat u₀ root + 1 = s.distNat s.posNat root ∧
      ∀ y ∈ s.neighborFinsetNat s.posNat, y ≠ u₀ →
        s.distNat y root = s.distNat s.posNat root + 1 := by
  have hgen : ∀ {a b : s.verts} (q : s.graph.Walk a b),
      a ≠ b → q.IsPath → q.length = s.graph.dist a b →
      ∃ u₀ ∈ s.neighborFinsetNat a.1,
        s.distNat u₀ b.1 + 1 = s.distNat a.1 b.1 ∧
        ∀ y ∈ s.neighborFinsetNat a.1, y ≠ u₀ → s.distNat y b.1 = s.distNat a.1 b.1 + 1 := by
    intro a b q hne_ab hq_p hq_l
    cases q with
    | nil => exact (hne_ab rfl).elim
    | @cons _ v₀ _ hadj0 q' =>
      have hq'_p : q'.IsPath := hq_p.of_cons
      obtain ⟨r', hr'_p, hr'_l⟩ := s.isTree.connected.exists_path_of_dist v₀ b
      have hr'_eq : r' = q' := Subtype.mk.inj
        ((s.isTree.isAcyclic.subsingleton_path v₀ b).elim ⟨r', hr'_p⟩ ⟨q', hq'_p⟩)
      have hv₀_nb : v₀.1 ∈ s.neighborFinsetNat a.1 := by
        rw [s.mem_neighborFinsetNat, s.adjNat_coe]; exact hadj0
      have hv₀_dist : s.distNat v₀.1 b.1 + 1 = s.distNat a.1 b.1 := by
        rw [s.distNat_of_mem v₀.2 b.2, s.distNat_coe a b, ← hr'_l, hr'_eq, ← hq_l,
          Walk.length_cons]
      refine ⟨v₀.1, hv₀_nb, hv₀_dist, fun y hy_nb hy_ne ↦ ?_⟩
      have hy_nb' := s.mem_neighborFinsetNat.mp hy_nb
      have hy_v : y ∈ s.verts := s.adjNat_mem_right hy_nb'
      have hadj_y : s.graph.Adj a ⟨y, hy_v⟩ := (s.adjNat_coe a ⟨y, hy_v⟩).mp hy_nb'
      have hy_ns : (⟨y, hy_v⟩ : s.verts) ∉ (Walk.cons hadj0 q').support := fun hs ↦ by
        have hEq : v₀ = ⟨y, hy_v⟩ := by
          simpa using (s.isTree.isAcyclic.eq_snd_of_adj_start hq_p hadj_y hs).symm
        exact hy_ne (congrArg Subtype.val hEq.symm)
      obtain ⟨r, hr_p, hr_l⟩ := s.isTree.connected.exists_path_of_dist ⟨y, hy_v⟩ b
      have hr_eq : r = Walk.cons hadj_y.symm (Walk.cons hadj0 q') := Subtype.mk.inj
        ((s.isTree.isAcyclic.subsingleton_path ⟨y, hy_v⟩ b).elim ⟨r, hr_p⟩
          ⟨_, (Walk.cons_isPath_iff hadj_y.symm _).mpr ⟨hq_p, hy_ns⟩⟩)
      rw [s.distNat_of_mem hy_v b.2, s.distNat_coe a b, ← hr_l, hr_eq, Walk.length_cons, hq_l]
  obtain ⟨q, hq_p, hq_l⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨root, hroot⟩
  have hne_v : s.pos ≠ ⟨root, hroot⟩ := fun h ↦
    hne (by simpa [BGRWState.posNat_def] using congrArg Subtype.val h)
  simpa [BGRWState.posNat_def] using hgen q hne_v hq_p hq_l

/-- Exact one-step conditional drift of `distNat` away from `root`:
`∫ Δ dist_T(X, root) dK_p(s) = speedLocalFn p s.toTreeClass` whenever `s.posNat ≠ root`. -/
theorem integral_bgrwKernel_distNat_sub_of_ne {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : BGRWState} {root : ℕ} (hroot : root ∈ s.verts) (hne : s.posNat ≠ root) :
    ∫ s', ((s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ))
        ∂(bgrwKernel p s) =
      speedLocalFn p s.toTreeClass := by
  obtain ⟨u₀, hu₀_nb, hu₀_dist, hy_dist⟩ := exists_unique_parent_neighbor hroot hne
  have hd_pos : 0 < s.degAtPos :=
    s.card_neighborFinsetNat_posNat ▸ Finset.card_pos.mpr ⟨u₀, hu₀_nb⟩
  have hd_ne : s.degAtPos ≠ 0 := hd_pos.ne'
  let f : BGRWState → ℝ :=
    fun s' ↦ (s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ)
  have hfu₀ : f (s.jumpTo u₀) = -1 := by
    simp only [f, s.posNat_jumpTo_of_mem (s.mem_of_mem_neighborFinsetNat hu₀_nb),
      s.distNat_jumpTo]
    have hdu : (s.distNat u₀ root : ℝ) + 1 = (s.distNat s.posNat root : ℝ) := by
      exact_mod_cast hu₀_dist
    linarith
  have hfy : ∀ y ∈ (s.neighborFinsetNat s.posNat).erase u₀, f (s.jumpTo y) = 1 := fun y hy ↦ by
    rcases Finset.mem_erase.mp hy with ⟨hy_ne, hy_nb⟩
    simp only [f, s.posNat_jumpTo_of_mem (s.mem_of_mem_neighborFinsetNat hy_nb),
      s.distNat_jumpTo]
    have : (s.distNat y root : ℝ) = (s.distNat s.posNat root : ℝ) + 1 := by
      exact_mod_cast hy_dist y hy_nb hy_ne
    linarith
  have hf_fresh : f (s.addLeafAtPos.jumpTo s.freshVertex) = 1 := by
    have hfm : s.freshVertex ∈ s.addLeafAtPos.verts :=
      s.verts_addLeafAtPos.symm ▸ mem_insert _ _
    simp only [f, s.addLeafAtPos.posNat_jumpTo_of_mem hfm, s.addLeafAtPos.distNat_jumpTo,
      s.distNat_addLeafAtPos_freshVertex_left hroot]
    push_cast; ring
  have hfu₀_add : f (s.addLeafAtPos.jumpTo u₀) = -1 := by
    have hu₀_v := s.mem_of_mem_neighborFinsetNat hu₀_nb
    have hu₀_add : u₀ ∈ s.addLeafAtPos.verts :=
      s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hu₀_v
    simp only [f, s.addLeafAtPos.posNat_jumpTo_of_mem hu₀_add, s.addLeafAtPos.distNat_jumpTo,
      s.distNat_addLeafAtPos_of_mem hu₀_v hroot]
    have hdu : (s.distNat u₀ root : ℝ) + 1 = (s.distNat s.posNat root : ℝ) := by
      exact_mod_cast hu₀_dist
    linarith
  have hfy_add : ∀ y ∈ (s.neighborFinsetNat s.posNat).erase u₀,
      f (s.addLeafAtPos.jumpTo y) = 1 := fun y hy ↦ by
    rcases Finset.mem_erase.mp hy with ⟨hy_ne, hy_nb⟩
    have hy_v := s.mem_of_mem_neighborFinsetNat hy_nb
    have hy_add : y ∈ s.addLeafAtPos.verts :=
      s.verts_addLeafAtPos.symm ▸ mem_insert_of_mem _ hy_v
    simp only [f, s.addLeafAtPos.posNat_jumpTo_of_mem hy_add, s.addLeafAtPos.distNat_jumpTo,
      s.distNat_addLeafAtPos_of_mem hy_v hroot]
    have : (s.distNat y root : ℝ) = (s.distNat s.posNat root : ℝ) + 1 := by
      exact_mod_cast hy_dist y hy_nb hy_ne
    linarith
  have hcard_erase : ((s.neighborFinsetNat s.posNat).erase u₀).card = s.degAtPos - 1 := by
    rw [Finset.card_erase_of_mem hu₀_nb, s.card_neighborFinsetNat_posNat]
  have hm_not : s.freshVertex ∉ s.neighborFinsetNat s.posNat := fun h ↦
    s.freshVertex_not_mem_verts (s.mem_of_mem_neighborFinsetNat h)
  have hstay : (∑ y ∈ s.neighborFinsetNat s.posNat,
      ((1 - p) / (s.degAtPos : ℝ)) * f (s.jumpTo y)) =
      (1 - p) * ((s.degAtPos : ℝ) - 2) / (s.degAtPos : ℝ) := by
    rw [← Finset.add_sum_erase _ _ hu₀_nb, hfu₀, Finset.sum_congr rfl fun y hy ↦ by
        rw [hfy y hy], Finset.sum_const, hcard_erase, nsmul_eq_mul,
      Nat.cast_sub hd_pos, Nat.cast_one]
    have hd0 : (s.degAtPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd_ne
    field_simp; ring
  have hgrow : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
      (p / (s.degAtPos + 1 : ℝ)) * f (s.addLeafAtPos.jumpTo y)) =
      p * ((s.degAtPos : ℝ) - 1) / ((s.degAtPos : ℝ) + 1) := by
    rw [s.neighborFinsetNat_addLeafAtPos_posNat, Finset.sum_insert hm_not, hf_fresh,
      ← Finset.add_sum_erase _ _ hu₀_nb, hfu₀_add, Finset.sum_congr rfl fun y hy ↦ by
        rw [hfy_add y hy], Finset.sum_const, hcard_erase, nsmul_eq_mul,
      Nat.cast_sub hd_pos, Nat.cast_one]
    have hd1 : (s.degAtPos : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  change ∫ s', f s' ∂bgrwKernel p s = _
  rw [integral_bgrwKernel, clampProb_eq_self hp0 hp1,
    ite_eq_right_iff.mpr (fun h ↦ (hd_ne h).elim)]
  simp only [smul_eq_mul]
  rw [hgrow, hstay, speedLocalFn_of_rootDeg_ne_zero p (by simpa using hd_ne),
    rootDeg_toTreeClass]

/-- One-step drift approximation bound: the difference between expected `distNat` increment and
`speedLocalFn p s.toTreeClass` is `0` away from `root` and at most `2` at `s.posNat = root`. -/
theorem abs_integral_bgrwKernel_distNat_sub_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    {s : BGRWState} {root : ℕ} (hroot : root ∈ s.verts) :
    |∫ s', ((s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ))
        ∂(bgrwKernel p s) - speedLocalFn p s.toTreeClass| ≤
      if s.posNat = root then 2 else 0 := by
  by_cases heq : s.posNat = root
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h heq).elim)]
    have hae : ∀ᵐ s' ∂bgrwKernel p s,
        ‖(s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ)‖ ≤ 1 := by
      filter_upwards [ae_bgrwKernel_abs_distNat_sub_le_one p s hroot] with s' hs'
      rw [Real.norm_eq_abs]
      exact_mod_cast hs'
    have hnorm : |∫ s', ((s'.distNat s'.posNat root : ℝ) - (s.distNat s.posNat root : ℝ))
        ∂(bgrwKernel p s)| ≤ 1 := by
      simpa [Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const hae
    have hloc := abs_speedLocalFn_le_one hp0 hp1 s.toTreeClass
    exact (abs_sub _ _).trans (by linarith)
  · rw [ite_eq_right_iff.mpr (fun h ↦ (heq h).elim),
      integral_bgrwKernel_distNat_sub_of_ne hp0 hp1 hroot heq, sub_self, abs_zero]

end OneStepDrift

/-! ### 3. Bounded-Increment Martingale SLLN, Doob Decomposition, and `c(p) ≤ p` -/

section SpeedMartingale

/-- Strong law of large numbers for bounded-increment discrete-time martingales via
Azuma–Hoeffding and Borel–Cantelli. -/
theorem ae_tendsto_martingale_div_atTop_zero {Ω : Type*} {ℱ₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {𝒢 : Filtration ℕ ℱ₀} {M : ℕ → Ω → ℝ}
    (hM : Martingale M 𝒢 P) (hM0 : M 0 = 0) {c : ℝ} (hc : 0 ≤ c)
    (hbound : ∀ n : ℕ, ∀ᵐ ω ∂P, |M (n + 1) ω - M n ω| ≤ c) :
    ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ M n ω / (n : ℝ)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hae : ∀ᵐ ω ∂P, ∀ n : ℕ, M n ω = 0 := by
      rw [ae_all_iff]
      intro n
      induction n with
      | zero => exact ae_of_all _ fun ω ↦ by simp [hM0]
      | succ n ih =>
        filter_upwards [ih, hbound n] with ω hn hstep
        have : M (n + 1) ω - M n ω = 0 := abs_nonpos_iff.mp hstep
        linarith
    filter_upwards [hae] with ω hω
    simp [hω]
  · have hstep : ∀ k : ℕ, ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop,
        |M n ω| ≤ (n : ℝ) / ((k : ℝ) + 1) := fun k ↦ by
      let ε : ℕ → ℝ := fun n ↦ (n : ℝ) / ((k : ℝ) + 1)
      let A : ℕ → Set Ω := fun n ↦ {ω | ε n < |M n ω|}
      let a : ℝ := (1 / ((k : ℝ) + 1)) ^ 2 / (2 * c ^ 2)
      have ha_pos : 0 < a := by positivity
      have hmeasure : ∀ n : ℕ, P.real (A n) ≤ 2 * Real.exp (-a * (n : ℝ)) := fun n ↦ by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · have h0 : A 0 = ∅ := by
            ext ω; simp [A, ε, hM0]
          rw [h0, measureReal_empty]
          positivity
        · have hε_nn : 0 ≤ ε n := by positivity
          have hsub := hM.submartingale.measureReal_sub_le_neg_le_exp_const hc n
            (fun j _ ↦ hbound j) hε_nn
          have hsup := hM.supermartingale.measureReal_sub_ge_le_exp_const hc n
            (fun j _ ↦ hbound j) hε_nn
          have hsub_A : A n ⊆ {ω | M n ω - M 0 ω ≤ -ε n} ∪ {ω | ε n ≤ M n ω - M 0 ω} := by
            intro ω hω
            simp only [A, mem_ofPred_eq, mem_union, hM0, Pi.zero_apply, sub_zero] at hω ⊢
            rcases lt_or_ge (M n ω) 0 with hneg | hnn
            · exact Or.inl (by linarith [abs_of_neg hneg])
            · exact Or.inr (by linarith [abs_of_nonneg hnn])
          have hexp_eq : -(ε n) ^ 2 / (2 * (n : ℝ) * c ^ 2) = -a * (n : ℝ) := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
            dsimp only [ε, a]
            field_simp [hn0, hc_pos.ne']
          refine (measureReal_mono hsub_A).trans ((measureReal_union_le _ _).trans ?_)
          rw [hexp_eq] at hsub hsup
          linarith
      have hsum : Summable (fun n : ℕ ↦ 2 * Real.exp (-a * (n : ℝ))) :=
        (Real.summable_exp_nat_mul_of_ge (neg_lt_zero.mpr ha_pos)
          (fun _ ↦ le_rfl)).mul_left 2
      have htsum : (∑' n : ℕ, P (A n)) ≠ ⊤ := by
        let g : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (2 * Real.exp (-a * (n : ℝ)))
        have hpt : ∀ n : ℕ, P (A n) ≤ g n := fun n ↦ by
          rw [← ENNReal.ofReal_toReal (measure_ne_top P (A n))]
          exact ENNReal.ofReal_le_ofReal (hmeasure n)
        have hle : (∑' n : ℕ, P (A n)) ≤ ∑' n : ℕ, g n := tsum_le_tsum hpt
        exact ne_top_of_le_ne_top hsum.tsum_ofReal_ne_top hle
      filter_upwards [ae_eventually_notMem htsum] with ω hω
      refine hω.mono fun n hn ↦ ?_
      simp only [A, mem_ofPred_eq, not_lt] at hn
      exact hn
    filter_upwards [ae_all_iff.mpr hstep] with ω hω
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
    refine ⟨max N 1, fun n hn ↦ ?_⟩
    have hn1 : 1 ≤ n := (le_max_right N 1).trans hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
    have hle := hN n ((le_max_left N 1).trans hn)
    rw [Real.dist_eq, sub_zero, abs_div, Nat.abs_cast]
    calc |M n ω| / (n : ℝ) ≤ ((n : ℝ) / ((k : ℝ) + 1)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hle hn_pos.le
      _ = 1 / ((k : ℝ) + 1) := by field_simp [hn_pos.ne']
      _ < δ := hk

private lemma bgrwLaw_eq_bind (μ : Measure BGRWState) (p : ℝ) :
    bgrwLaw μ p = μ.bind (fun s ↦ bgrwStateLaw s p) := by
  rw [bgrwLaw_def, Measure.markovChainLaw_eq_comp]
  congr 1
  ext s
  rw [Kernel.markovChainKernel_apply, bgrwStateLaw_def, bgrwLaw_def]

private lemma stepDiff_eq_integral_bgrwKernel {p : ℝ} {s : BGRWState} {root₀ : ℕ}
    (hroot : root₀ ∈ s.verts) :
    let stepDiff : (ℕ → BGRWState) → ℝ := fun η ↦ max (-1) (min 1
      (((η 1).distNat (η 1).posNat root₀ : ℝ) - ((η 0).distNat (η 0).posNat root₀ : ℝ)))
    ∫ η, stepDiff η ∂(bgrwStateLaw s p) =
      ∫ s', ((s'.distNat s'.posNat root₀ : ℝ) - (s.distNat s.posNat root₀ : ℝ))
        ∂(bgrwKernel p s) := by
  intro stepDiff
  have hm_end : Measurable (fun s' : BGRWState ↦
      ((s'.distNat s'.posNat root₀ : ℝ) - (s.distNat s.posNat root₀ : ℝ))) :=
    (measurable_from_nat.comp (measurable_distNat_posNat root₀)).sub measurable_const
  have hae : stepDiff =ᵐ[bgrwStateLaw s p] fun η ↦
      ((η 1).distNat (η 1).posNat root₀ : ℝ) - (s.distNat s.posNat root₀ : ℝ) := by
    have hae_v : ∀ᵐ η ∂bgrwStateLaw s p, ∀ t : ℕ, IsValidBGRWStep (η t) (η (t + 1)) := by
      simpa only [bgrwStateLaw_def] using ae_bgrwLaw_isValidBGRWStep p (Measure.dirac s)
    filter_upwards [bgrwStateLaw_ae_zero s p, hae_v] with η hη0 hηv
    have hstep := hηv 0
    rw [zero_add, hη0] at hstep
    have hbd := hstep.abs_distNat_sub_le_one hroot
    rw [abs_le] at hbd
    dsimp only [stepDiff]
    rw [hη0, min_eq_right hbd.2, max_eq_right hbd.1]
  have hmap1 : (bgrwStateLaw s p).map (fun η ↦ η 1) = bgrwKernel p s := by
    rw [bgrwStateLaw_def, bgrwLaw_def, Measure.markovChainLaw_map_eval, pow_one,
      Measure.dirac_bind (Kernel.measurable _)]
  rw [integral_congr_ae hae, ← hmap1, integral_map (measurable_pi_apply 1).aemeasurable
    hm_end.aestronglyMeasurable]

private lemma ae_tendsto_distNat_div_of_state {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (s₀ : BGRWState) {root₀ : ℕ} (hroot₀ : root₀ ∈ s₀.verts) {c : ℝ}
    (hfin : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ({t : ℕ | (ω t).posNat = root₀}).Finite)
    (hconv : ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦
        ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass))
      atTop (𝓝 c)) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat root₀ : ℝ) / (n : ℝ)) atTop (𝓝 c) := by
  let P := bgrwStateLaw s₀ p
  let d : BGRWState → BGRWState → ℝ := fun s s' ↦
    ((s'.distNat s'.posNat root₀ : ℝ) - (s.distNat s.posNat root₀ : ℝ))
  let φ : BGRWState → ℝ := fun s ↦ ∫ s', d s s' ∂(bgrwKernel p s)
  let stepDiff : (ℕ → BGRWState) → ℝ := fun η ↦ max (-1) (min 1 (d (η 0) (η 1)))
  have hm_d : Measurable (Function.uncurry d) :=
    (measurable_from_nat.comp ((measurable_distNat_posNat root₀).comp measurable_snd)).sub
      (measurable_from_nat.comp ((measurable_distNat_posNat root₀).comp measurable_fst))
  have hsm_φ : StronglyMeasurable φ :=
    hm_d.stronglyMeasurable.integral_kernel_prod_right
  have hm_step : Measurable stepDiff :=
    measurable_const.max (measurable_const.min
      ((measurable_from_nat.comp
        ((measurable_distNat_posNat root₀).comp (measurable_pi_apply 1))).sub
        (measurable_from_nat.comp
          ((measurable_distNat_posNat root₀).comp (measurable_pi_apply 0)))))
  have hint_step : ∀ j : ℕ, Integrable stepDiff
      (markovChainLaw
        ((bgrwKernel p ^ j : Kernel BGRWState BGRWState) ∘ₘ Measure.dirac s₀)
        (bgrwKernel p)) :=
    fun _ ↦ Integrable.of_bound hm_step.aestronglyMeasurable 1 (ae_of_all _ fun η ↦ by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩)
  have hae_valid : ∀ᵐ ω ∂P, ∀ t : ℕ, IsValidBGRWStep (ω t) (ω (t + 1)) := by
    simpa only [P, bgrwStateLaw_def] using ae_bgrwLaw_isValidBGRWStep p (Measure.dirac s₀)
  have hae_root : ∀ᵐ ω ∂P, ∀ t : ℕ, root₀ ∈ (ω t).verts := by
    filter_upwards [bgrwStateLaw_ae_zero s₀ p, hae_valid] with ω h0 hv t
    induction t with
    | zero => rwa [h0]
    | succ t ih => exact (hv t).verts_subset ih
  have hae_step_eq : ∀ j : ℕ, ∀ᵐ ω ∂P,
      stepDiff ((shift BGRWState)^[j] ω) = d (ω j) (ω (j + 1)) := fun j ↦ by
    filter_upwards [hae_valid, hae_root] with ω hv hr
    have hbd := (hv j).abs_distNat_sub_le_one (hr j)
    rw [abs_le] at hbd
    have hs0 : ((shift BGRWState)^[j] ω) 0 = ω j := by simp [shift_iterate_apply]
    have hs1 : ((shift BGRWState)^[j] ω) 1 = ω (j + 1) := by
      simp [shift_iterate_apply, Nat.add_comm]
    dsimp only [stepDiff]
    rw [hs0, hs1, min_eq_right hbd.2, max_eq_right hbd.1]
  let X : ℕ → (ℕ → BGRWState) → ℝ := fun n ω ↦ ((ω n).distNat (ω n).posNat root₀ : ℝ)
  let g : ℕ → (ℕ → BGRWState) → ℝ := fun j ω ↦ φ (ω j)
  have hm_X : ∀ n : ℕ, Measurable[Filtration.piLE n] (X n) := fun n ↦
    (measurable_from_nat.comp (measurable_distNat_posNat root₀)).comp (Filtration.adapted_piLE n)
  have hm_g : ∀ j : ℕ, Measurable[Filtration.piLE j] (g j) := fun j ↦
    hsm_φ.measurable.comp (Filtration.adapted_piLE j)
  have hae_X_bd : ∀ n : ℕ, ∀ᵐ ω ∂P, |X n ω| ≤ (s₀.distNat s₀.posNat root₀ : ℝ) + (n : ℝ) := by
    intro n
    filter_upwards [bgrwStateLaw_ae_zero s₀ p, hae_valid, hae_root] with ω h0 hv hr
    induction n with
    | zero => simp [X, h0]
    | succ n ih =>
      have h1 := (hv n).abs_distNat_sub_le_one (hr n)
      have hnn : (0 : ℝ) ≤ X n ω := Nat.cast_nonneg _
      have ih' : |X n ω| ≤ (s₀.distNat s₀.posNat root₀ : ℝ) + (n : ℝ) := ih
      rw [abs_of_nonneg hnn] at ih'
      rw [abs_of_nonneg (Nat.cast_nonneg _)]
      have hle := (abs_le.mp h1).2
      push_cast; linarith
  have hint_X : ∀ n : ℕ, Integrable (X n) P := fun n ↦
    Integrable.of_bound ((hm_X n).mono (Filtration.piLE.le n) le_rfl).aestronglyMeasurable
      ((s₀.distNat s₀.posNat root₀ : ℝ) + (n : ℝ)) (by
        filter_upwards [hae_X_bd n] with ω hω
        simpa [Real.norm_eq_abs] using hω)
  have hae_g_bd : ∀ j : ℕ, ∀ᵐ ω ∂P, |g j ω| ≤ 1 := fun j ↦ by
    filter_upwards [hae_root] with ω hr
    have hbd : ∀ᵐ s' ∂bgrwKernel p (ω j), ‖d (ω j) s'‖ ≤ 1 := by
      filter_upwards [ae_bgrwKernel_isValidBGRWStep p (ω j)] with s' hs'
      rw [Real.norm_eq_abs]
      exact hs'.abs_distNat_sub_le_one (hr j)
    simpa [g, φ, Real.norm_eq_abs, probReal_univ] using norm_integral_le_of_norm_le_const hbd
  have hint_g : ∀ j : ℕ, Integrable (g j) P := fun j ↦
    Integrable.of_bound ((hm_g j).mono (Filtration.piLE.le j) le_rfl).aestronglyMeasurable 1 (by
      filter_upwards [hae_g_bd j] with ω hω
      simpa [Real.norm_eq_abs] using hω)
  let M : ℕ → (ℕ → BGRWState) → ℝ :=
    fun n ω ↦ ∑ j ∈ Finset.range n, (X (j + 1) ω - X j ω - g j ω)
  have hM_adp : StronglyAdapted (Filtration.piLE (X := fun _ : ℕ ↦ BGRWState)) M := fun n ↦ by
    have hfun : M n = ∑ j ∈ Finset.range n, (fun ω ↦ X (j + 1) ω - X j ω - g j ω) := by
      ext ω; simp [M]
    rw [hfun]
    refine Finset.stronglyMeasurable_sum _ fun j hj ↦ ?_
    have hj_lt : j < n := Finset.mem_range.mp hj
    have h1 := ((hm_X (j + 1)).mono (Filtration.piLE.mono hj_lt) le_rfl).stronglyMeasurable
    have h2 := ((hm_X j).mono (Filtration.piLE.mono hj_lt.le) le_rfl).stronglyMeasurable
    have h3 := ((hm_g j).mono (Filtration.piLE.mono hj_lt.le) le_rfl).stronglyMeasurable
    exact (h1.sub h2).sub h3
  have hM_int : ∀ n : ℕ, Integrable (M n) P := fun n ↦ by
    have hfun : M n = ∑ j ∈ Finset.range n, (fun ω ↦ X (j + 1) ω - X j ω - g j ω) := by
      ext ω; simp [M]
    rw [hfun]
    exact integrable_finsetSum' _ fun j _ ↦ ((hint_X (j + 1)).sub (hint_X j)).sub (hint_g j)
  have hM_ce : ∀ j : ℕ, P[M (j + 1) - M j | Filtration.piLE j] =ᵐ[P] 0 := fun j ↦ by
    have hstep : M (j + 1) - M j = fun ω ↦ (X (j + 1) ω - X j ω) - g j ω := by
      ext ω; simp only [Pi.sub_apply, M, Finset.sum_range_succ]; ring
    rw [hstep]
    have hce_d : P[fun ω ↦ X (j + 1) ω - X j ω | Filtration.piLE j] =ᵐ[P] g j := by
      have hmc := Measure.condExp_shift_iterate_markovChainLaw (Measure.dirac s₀) (bgrwKernel p) j
        (hint_step j)
      simp only [← bgrwLaw_def, ← bgrwStateLaw_def] at hmc
      have hmc' : P[fun ω ↦ stepDiff ((shift BGRWState)^[j] ω) | Filtration.piLE j] =ᵐ[P]
          fun ω ↦ ∫ η, stepDiff η ∂bgrwStateLaw (ω j) p := hmc
      have hcongr1 : P[fun ω ↦ X (j + 1) ω - X j ω | Filtration.piLE j] =ᵐ[P]
          P[fun ω ↦ stepDiff ((shift BGRWState)^[j] ω) | Filtration.piLE j] :=
        condExp_congr_ae ((hae_step_eq j).mono fun ω hω ↦ hω.symm)
      have hcongr2 : (fun ω ↦ ∫ η, stepDiff η ∂bgrwStateLaw (ω j) p) =ᵐ[P] g j := by
        filter_upwards [hae_root] with ω hr
        exact stepDiff_eq_integral_bgrwKernel (hr j)
      exact hcongr1.trans (hmc'.trans hcongr2)
    have hce_g : P[g j | Filtration.piLE j] =ᵐ[P] g j := ae_of_all _ fun ω ↦ by
      rw [condExp_of_stronglyMeasurable (Filtration.piLE.le j) (hm_g j).stronglyMeasurable
        (hint_g j)]
    have hsub_ae :=
      condExp_sub ((hint_X (j + 1)).sub (hint_X j)) (hint_g j) (Filtration.piLE j)
    filter_upwards [hsub_ae, hce_d, hce_g] with ω hsub hd hg
    change P[fun ω ↦ X (j + 1) ω - X j ω - g j ω | Filtration.piLE j] ω = 0
    have hsub' : P[fun ω ↦ X (j + 1) ω - X j ω - g j ω | Filtration.piLE j] ω =
        P[fun ω ↦ X (j + 1) ω - X j ω | Filtration.piLE j] ω -
          P[g j | Filtration.piLE j] ω := hsub
    change P[fun ω ↦ X (j + 1) ω - X j ω | Filtration.piLE j] ω = g j ω at hd
    change P[g j | Filtration.piLE j] ω = g j ω at hg
    linarith
  have hM : Martingale M (Filtration.piLE (X := fun _ : ℕ ↦ BGRWState)) P :=
    martingale_of_condExp_sub_eq_zero_nat hM_adp hM_int hM_ce
  have hM0 : M 0 = 0 := by ext ω; simp [M]
  have hM_bd : ∀ j : ℕ, ∀ᵐ ω ∂P, |M (j + 1) ω - M j ω| ≤ (2 : ℝ) := fun j ↦ by
    filter_upwards [hae_valid, hae_root, hae_g_bd j] with ω hv hr hg
    have hst : M (j + 1) ω - M j ω = (X (j + 1) ω - X j ω) - g j ω := by
      simp only [M, Finset.sum_range_succ]; ring
    have hd1 : |X (j + 1) ω - X j ω| ≤ 1 := (hv j).abs_distNat_sub_le_one (hr j)
    rw [hst]
    exact (abs_sub _ _).trans (by linarith)
  have hM_lim := ae_tendsto_martingale_div_atTop_zero hM hM0 (by norm_num) hM_bd
  filter_upwards [hM_lim, hfin, hconv, hae_root] with ω hω_M hω_fin hω_c hω_r
  have htel : ∀ n : ℕ, X (n + 1) ω =
      X 0 ω + M (n + 1) ω +
        ∑ j ∈ Finset.range (n + 1), (g j ω - speedLocalFn p (ω j).toTreeClass) +
        ((n : ℝ) + 1) *
          ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass) := fun n ↦ by
    have hsum_X : ∑ j ∈ Finset.range (n + 1), (X (j + 1) ω - X j ω) = X (n + 1) ω - X 0 ω := by
      have h := Finset.sum_range_sub (fun j ↦ X j ω) (n + 1)
      simpa using h
    have hsum_M : M (n + 1) ω =
        X (n + 1) ω - X 0 ω - ∑ j ∈ Finset.range (n + 1), g j ω := by
      calc M (n + 1) ω
          = ∑ j ∈ Finset.range (n + 1), ((X (j + 1) ω - X j ω) - g j ω) := rfl
        _ = (∑ j ∈ Finset.range (n + 1), (X (j + 1) ω - X j ω)) -
            ∑ j ∈ Finset.range (n + 1), g j ω :=
          Finset.sum_sub_distrib (fun j ↦ X (j + 1) ω - X j ω) (fun j ↦ g j ω)
        _ = X (n + 1) ω - X 0 ω - ∑ j ∈ Finset.range (n + 1), g j ω := by rw [hsum_X]
    have hemp : ((n : ℝ) + 1) *
        ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass) =
        ∑ j ∈ Finset.range (n + 1), speedLocalFn p (ω j).toTreeClass := by
      rw [empiricalMeasure_integral, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
    have hsum_err : ∑ j ∈ Finset.range (n + 1), (g j ω - speedLocalFn p (ω j).toTreeClass) =
        (∑ j ∈ Finset.range (n + 1), g j ω) -
          ∑ j ∈ Finset.range (n + 1), speedLocalFn p (ω j).toTreeClass :=
      Finset.sum_sub_distrib (fun j ↦ g j ω) (fun j ↦ speedLocalFn p (ω j).toTreeClass)
    rw [hsum_M, hsum_err, hemp]; ring
  let err : ℕ → ℝ := fun j ↦ g j ω - speedLocalFn p (ω j).toTreeClass
  have herr_bd : ∀ j : ℕ, |err j| ≤ if (ω j).posNat = root₀ then 2 else 0 := fun j ↦
    abs_integral_bgrwKernel_distNat_sub_le hp0 hp1 (hω_r j)
  have herr_sum : ∃ B : ℝ, ∀ n : ℕ, |∑ j ∈ Finset.range (n + 1), err j| ≤ B := by
    refine ⟨2 * (hω_fin.toFinset.card : ℝ), fun n ↦ ?_⟩
    calc |∑ j ∈ Finset.range (n + 1), err j|
        ≤ ∑ j ∈ Finset.range (n + 1), |err j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (n + 1), (if (ω j).posNat = root₀ then (2 : ℝ) else 0) :=
          Finset.sum_le_sum fun j _ ↦ herr_bd j
      _ = ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ (ω j).posNat = root₀), (2 : ℝ) := by
          rw [Finset.sum_filter]
      _ ≤ ∑ _ ∈ hω_fin.toFinset, (2 : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj ↦ ?_) (fun _ _ _ ↦ by norm_num)
          exact hω_fin.mem_toFinset.mpr (Finset.mem_filter.mp hj).2
      _ = 2 * (hω_fin.toFinset.card : ℝ) := by simp [mul_comm]
  obtain ⟨B, hB⟩ := herr_sum
  have hE_lim : Tendsto (fun n : ℕ ↦ (∑ j ∈ Finset.range (n + 1), err j) / ((n : ℝ) + 1))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr <| squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_) ((tendsto_const_nhds (x := B)).div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    exact div_le_div_of_nonneg_right (hB n) (by positivity)
  have hX0_lim : Tendsto (fun n : ℕ ↦ X 0 ω / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hM_shift : Tendsto (fun n : ℕ ↦ M (n + 1) ω / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hcomp := hω_M.comp (tendsto_add_atTop_nat 1)
    simpa only [Function.comp_def, Nat.cast_add, Nat.cast_one] using hcomp
  have hsucc : Tendsto (fun n : ℕ ↦ X (n + 1) ω / ((n : ℝ) + 1)) atTop (𝓝 c) := by
    have hfun : (fun n : ℕ ↦ X (n + 1) ω / ((n : ℝ) + 1)) = fun n : ℕ ↦
        X 0 ω / ((n : ℝ) + 1) + M (n + 1) ω / ((n : ℝ) + 1) +
        (∑ j ∈ Finset.range (n + 1), err j) / ((n : ℝ) + 1) +
        ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass) := by
      ext n
      rw [htel n]
      have hn0 : (n : ℝ) + 1 ≠ 0 := by positivity
      change (X 0 ω + M (n + 1) ω + ∑ j ∈ Finset.range (n + 1), err j +
          ((n : ℝ) + 1) *
            ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass)) /
          ((n : ℝ) + 1) = _
      field_simp [hn0]
    rw [hfun]
    simpa only [zero_add] using ((hX0_lim.add hM_shift).add hE_lim).add hω_c
  rw [Metric.tendsto_atTop] at hsucc ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := hsucc ε hε
  refine ⟨N + 1, fun n hn ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ n by omega)
  have hNk := hN k (by omega)
  simpa only [add_comm 1 k, X, Nat.cast_add, Nat.cast_one] using hNk

/-- **Martingale speed reduction (`finiteinfinite.tex` §6.3)**: under transience at `root (ω 0)`
and almost-sure convergence of `P̂_n(speedLocalFn p)` to `c`, the normalized walker distance
`dist(X_n, root) / n` converges `ℙ_{μ, p}`-almost surely to `c`. -/
theorem ae_tendsto_distNat_div_of_empirical_tendsto {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (μ : Measure BGRWState)
    (root : BGRWState → ℕ) (hroot_m : Measurable root)
    (hroot_v : ∀ᵐ s ∂μ, root s ∈ s.verts) {c : ℝ}
    (hfin : ∀ᵐ ω ∂bgrwLaw μ p, ({t : ℕ | (ω t).posNat = root (ω 0)}).Finite)
    (hconv : ∀ᵐ ω ∂bgrwLaw μ p,
      Tendsto (fun n : ℕ ↦
        ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass))
      atTop (𝓝 c)) :
    ∀ᵐ ω ∂bgrwLaw μ p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (root (ω 0)) : ℝ) / (n : ℝ))
        atTop (𝓝 c) := by
  have hm_root0 : Measurable (fun ω : ℕ → BGRWState ↦ root (ω 0)) :=
    hroot_m.comp (measurable_pi_apply 0)
  have hm_dist0 : ∀ n : ℕ, Measurable (fun ω : ℕ → BGRWState ↦
      ((ω n).distNat (ω n).posNat (root (ω 0)) : ℝ) / (n : ℝ)) := fun n ↦ by
    refine Measurable.div_const (measurable_from_nat.comp ?_) _
    refine measurable_to_countable' fun k ↦ ?_
    rw [show (fun ω : ℕ → BGRWState ↦ (ω n).distNat (ω n).posNat (root (ω 0))) ⁻¹' {k} =
        ⋃ r : ℕ, {ω | root (ω 0) = r} ∩ {ω | (ω n).distNat (ω n).posNat r = k} by
      ext ω; simp]
    exact MeasurableSet.iUnion fun r ↦ (hm_root0 (measurableSet_singleton r)).inter
      (((measurable_distNat_posNat r).comp (measurable_pi_apply n)) (measurableSet_singleton k))
  have hm_S : MeasurableSet {ω : ℕ → BGRWState |
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (root (ω 0)) : ℝ) / (n : ℝ))
        atTop (𝓝 c)} :=
    measurableSet_tendsto_fun hm_dist0 measurable_const
  have hm_ker : Measurable (fun s₀ : BGRWState ↦ bgrwStateLaw s₀ p) := by
    have hker : (fun s₀ : BGRWState ↦ bgrwStateLaw s₀ p) =
        ⇑((bgrwKernel p).markovChainKernel) := by
      ext1 s₀
      rw [Kernel.markovChainKernel_apply, bgrwStateLaw_def, bgrwLaw_def]
    rw [hker]
    exact Kernel.measurable _
  have hae_fin : ∀ᵐ s₀ ∂μ, ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      ({t : ℕ | (ω t).posNat = root (ω 0)}).Finite := by
    rw [bgrwLaw_eq_bind] at hfin
    exact Measure.ae_ae_of_ae_bind hm_ker.aemeasurable hfin
  have hae_conv : ∀ᵐ s₀ ∂μ, ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      Tendsto (fun n : ℕ ↦
        ∫ x, speedLocalFn p x ∂empiricalMeasure n (fun t ↦ (ω t).toTreeClass))
      atTop (𝓝 c) := by
    rw [bgrwLaw_eq_bind] at hconv
    exact Measure.ae_ae_of_ae_bind hm_ker.aemeasurable hconv
  have hnull_state : ∀ᵐ s₀ ∂μ, bgrwStateLaw s₀ p {ω : ℕ → BGRWState |
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (root (ω 0)) : ℝ) / (n : ℝ))
        atTop (𝓝 c)}ᶜ = 0 := by
    filter_upwards [hroot_v, hae_fin, hae_conv] with s₀ hs₀ hfin₀ hconv₀
    have hfin₀' : ∀ᵐ ω ∂bgrwStateLaw s₀ p, ({t : ℕ | (ω t).posNat = root s₀}).Finite := by
      filter_upwards [bgrwStateLaw_ae_zero s₀ p, hfin₀] with ω h0 hf
      simpa [h0] using hf
    have hlim₀ := ae_tendsto_distNat_div_of_state hp0 hp1 s₀ hs₀ hfin₀' hconv₀
    refine ae_iff.mp ?_
    filter_upwards [bgrwStateLaw_ae_zero s₀ p, hlim₀] with ω h0 hl
    simpa [h0] using hl
  have hbind : (bgrwLaw μ p) {ω : ℕ → BGRWState |
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat (root (ω 0)) : ℝ) / (n : ℝ))
        atTop (𝓝 c)}ᶜ = 0 := by
    rw [bgrwLaw_eq_bind, Measure.bind_apply hm_S.compl hm_ker.aemeasurable]
    exact (lintegral_eq_zero_iff'
      ((Measure.measurable_coe hm_S.compl).comp hm_ker).aemeasurable).mpr
      (hnull_state.mono fun _ h ↦ h)
  exact ae_iff.mpr hbind

private lemma measurableSet_verts_ncard_pos_eq {k : ℕ} (hk : 0 < k) :
    MeasurableSet {s : BGRWState | s.verts.ncard = k} := by
  have heq : {s : BGRWState | s.verts.ncard = k} =
      ⋃ (F : Finset ℕ) (_ : F.card = k),
        (⋂ u ∈ F, {s | u ∈ s.verts}) ∩ ⋂ (u : ℕ) (_ : u ∉ F), {s | u ∈ s.verts}ᶜ := by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_iInter, mem_compl_iff, exists_prop]
    refine ⟨fun h ↦ ?_, fun ⟨F, hcard, hin, hout⟩ ↦ ?_⟩
    · have hfin : s.verts.Finite := Set.finite_of_ncard_pos (h ▸ hk)
      refine ⟨hfin.toFinset, ?_, fun u hu ↦ hfin.mem_toFinset.mp hu,
        fun u hu ↦ mt hfin.mem_toFinset.mpr hu⟩
      rw [← Set.ncard_eq_toFinset_card _ hfin, h]
    · have hverts : s.verts = (F : Set ℕ) := by
        ext u
        exact ⟨fun hu ↦ by_contra fun hn ↦ hout u hn hu, fun hu ↦ hin u hu⟩
      rw [hverts, Set.ncard_coe_finset, hcard]
  rw [heq]
  exact MeasurableSet.iUnion fun F ↦ MeasurableSet.iUnion fun _ ↦
    (Finset.measurableSet_biInter F fun u _ ↦ measurableSet_mem_verts u).inter
      (MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦
        (measurableSet_mem_verts u).compl)

private lemma measurableSet_verts_finite : MeasurableSet {s : BGRWState | s.verts.Finite} := by
  rw [show {s : BGRWState | s.verts.Finite} =
      ⋃ m : ℕ, {s : BGRWState | s.verts.ncard = m + 1} by
    ext s
    simp only [mem_ofPred_eq, mem_iUnion]
    refine ⟨fun hf ↦ ⟨s.verts.ncard - 1, ?_⟩, fun ⟨m, hm⟩ ↦ Set.finite_of_ncard_pos (by omega)⟩
    have hp : 0 < s.verts.ncard := (Set.ncard_pos hf).mpr s.verts_nonempty
    omega]
  exact MeasurableSet.iUnion fun m ↦ measurableSet_verts_ncard_pos_eq (Nat.succ_pos m)

private lemma measurable_verts_ncard : Measurable (fun s : BGRWState ↦ s.verts.ncard) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [show (fun s : BGRWState ↦ s.verts.ncard) ⁻¹' {0} = {s | s.verts.Finite}ᶜ by
      ext s
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
      exact ⟨fun h0 hf ↦ ((Set.ncard_pos hf).mpr s.verts_nonempty).ne' h0,
        fun hinf ↦ Set.Infinite.ncard hinf⟩]
    exact measurableSet_verts_finite.compl
  · exact measurableSet_verts_ncard_pos_eq hk

private lemma distNat_add_one_le_ncard {s : BGRWState} (hs : s.verts.Finite) (h0 : 0 ∈ s.verts) :
    s.distNat s.posNat 0 + 1 ≤ s.verts.ncard := by
  let _ : Fintype s.verts := hs.fintype
  obtain ⟨p, hp_p, hp_l⟩ := s.isTree.connected.exists_path_of_dist s.pos ⟨0, h0⟩
  have hcard : p.support.toFinset.card ≤ Fintype.card s.verts := Finset.card_le_univ _
  rw [List.toFinset_card_of_nodup hp_p.support_nodup, Walk.length_support, hp_l,
    ← s.distNat_coe s.pos ⟨0, h0⟩, ← BGRWState.posNat_def] at hcard
  rwa [Set.ncard_eq_toFinset_card _ hs, Set.Finite.card_toFinset]

/-- **Upper speed bound `c(p) ≤ p` (`finiteinfinite.tex` §6.3)**: if `dist(X_n, 0) / n → c`
almost surely under `ℙ_{Q_0, p}`, then `c ≤ p`. -/
theorem speed_le_p_of_tendsto_pathZero {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {c : ℝ}
    (htend : ∀ᵐ ω ∂bgrwStateLaw (pathBGRWState 0) p,
      Tendsto (fun n : ℕ ↦ ((ω n).distNat (ω n).posNat 0 : ℝ) / (n : ℝ)) atTop (𝓝 c)) :
    c ≤ p := by
  let P := bgrwStateLaw (pathBGRWState 0) p
  have hae_valid : ∀ᵐ ω ∂P, ∀ t : ℕ, IsValidBGRWStep (ω t) (ω (t + 1)) := by
    simpa only [P, bgrwStateLaw_def] using
      ae_bgrwLaw_isValidBGRWStep p (Measure.dirac (pathBGRWState 0))
  have hae_fin : ∀ᵐ ω ∂P, ∀ n : ℕ, (ω n).verts.Finite ∧ (ω n).verts.ncard ≤ n + 1 ∧
      0 ∈ (ω n).verts := by
    filter_upwards [bgrwStateLaw_ae_zero (pathBGRWState 0) p, hae_valid] with ω h0 hv n
    induction n with
    | zero =>
      rw [h0]
      refine ⟨isFiniteBGRW_pathBGRWState 0, ?_, ?_⟩
      · have hverts : (pathBGRWState 0).verts = ({0} : Set ℕ) := by
          ext k; simp [verts_pathBGRWState]
        rw [hverts, Set.ncard_singleton]
      · simp [verts_pathBGRWState]
    | succ n ih =>
      obtain ⟨hfin, hcard, hmem0⟩ := ih
      have hv_sub := (hv n).verts_subset
      rcases hv n with ⟨_, _, hEq⟩ | ⟨_, hEq⟩ | ⟨_, _, hEq⟩
      · have hverts : (ω (n + 1)).verts = (ω n).verts := by rw [hEq, BGRWState.verts_jumpTo]
        exact ⟨hverts ▸ hfin, hverts ▸ hcard.trans (Nat.le_succ _), hv_sub hmem0⟩
      · exact ⟨hEq ▸ hfin, hEq ▸ hcard.trans (Nat.le_succ _), hv_sub hmem0⟩
      · have hverts : (ω (n + 1)).verts = insert (ω n).freshVertex (ω n).verts := by
          rw [hEq, BGRWState.verts_jumpTo, BGRWState.verts_addLeafAtPos]
        refine ⟨hverts ▸ hfin.insert _, ?_, hv_sub hmem0⟩
        rw [hverts, Set.ncard_insert_of_notMem (ω n).freshVertex_not_mem_verts hfin]
        omega
  have hint_exp : ∀ n : ℕ,
      ∫ ω, ((ω n).verts.ncard : ℝ) ∂P = 1 + (n : ℝ) * p := fun n ↦ by
    induction n with
    | zero =>
      have hae0 : (fun ω : ℕ → BGRWState ↦ ((ω 0).verts.ncard : ℝ)) =ᵐ[P] fun _ ↦ 1 := by
        filter_upwards [bgrwStateLaw_ae_zero (pathBGRWState 0) p] with ω h0
        have hverts : (pathBGRWState 0).verts = ({0} : Set ℕ) := by
          ext k; simp [verts_pathBGRWState]
        rw [h0, hverts, Set.ncard_singleton, Nat.cast_one]
      rw [integral_congr_ae hae0, integral_const, probReal_univ, smul_eq_mul, mul_one]
      ring
    | succ n ih =>
      let νn : Measure BGRWState := P.map (fun ω ↦ ω n)
      have hνn_prob : IsProbabilityMeasure νn :=
        (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply n).aemeasurable).mpr
          inferInstance
      have hmap : P.map (fun ω : ℕ → BGRWState ↦ (ω n, ω (n + 1))) = νn ⊗ₘ bgrwKernel p := by
        simpa only [P, νn, bgrwStateLaw_def, bgrwLaw_def] using
          markovChainLaw_map_pair_succ (Measure.dirac (pathBGRWState 0)) (bgrwKernel p) n
      have hpair_meas : Measurable (fun ω : ℕ → BGRWState ↦ (ω n, ω (n + 1))) :=
        (measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))
      have hint_succ : Integrable (fun q : BGRWState × BGRWState ↦ (q.2.verts.ncard : ℝ))
          (νn ⊗ₘ bgrwKernel p) := by
        rw [← hmap]
        refine (integrable_map_measure
          ((measurable_from_nat.comp measurable_verts_ncard).comp
            measurable_snd).aestronglyMeasurable hpair_meas.aemeasurable).mpr ?_
        refine Integrable.of_bound
          (((measurable_from_nat.comp measurable_verts_ncard).comp
            (measurable_pi_apply (n + 1))).aestronglyMeasurable) ((n + 2 : ℕ) : ℝ) ?_
        filter_upwards [hae_fin] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        have hc : (ω (n + 1)).verts.ncard ≤ n + 2 := by exact_mod_cast (hω (n + 1)).2.1
        change ((ω (n + 1)).verts.ncard : ℝ) ≤ ((n + 2 : ℕ) : ℝ)
        exact_mod_cast hc
      have hae_fin_νn : ∀ᵐ s ∂νn, s.verts.Finite :=
        (ae_map_iff (measurable_pi_apply n).aemeasurable measurableSet_verts_finite).mpr
          (hae_fin.mono fun ω hω ↦ (hω n).1)
      have hae_bd_νn : ∀ᵐ s ∂νn, (s.verts.ncard : ℝ) ≤ (n + 1 : ℕ) := by
        have hm_bd : MeasurableSet {s : BGRWState | (s.verts.ncard : ℝ) ≤ ((n + 1 : ℕ) : ℝ)} :=
          measurableSet_le (measurable_from_nat.comp measurable_verts_ncard) measurable_const
        exact (ae_map_iff (measurable_pi_apply n).aemeasurable hm_bd).mpr
          (hae_fin.mono fun ω hω ↦ by exact_mod_cast (hω n).2.1)
      have hνn_int : Integrable (fun s : BGRWState ↦ (s.verts.ncard : ℝ)) νn := by
        refine Integrable.of_bound
          (measurable_from_nat.comp measurable_verts_ncard).aestronglyMeasurable
          ((n + 1 : ℕ) : ℝ) ?_
        filter_upwards [hae_bd_νn] with s hs
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact hs
      have hstep_int : ∀ {s : BGRWState}, s.verts.Finite →
          ∫ s', (s'.verts.ncard : ℝ) ∂(bgrwKernel p s) = (s.verts.ncard : ℝ) + p := by
        intro s hs
        rw [integral_bgrwKernel, clampProb_eq_self hp0 hp1]
        simp only [smul_eq_mul]
        have hgrow_sum : (∑ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
            (p / ((s.degAtPos : ℝ) + 1)) * ((s.addLeafAtPos.jumpTo y).verts.ncard : ℝ)) =
            p * ((s.verts.ncard : ℝ) + 1) := by
          have hterm : ∀ y ∈ s.addLeafAtPos.neighborFinsetNat s.posNat,
              ((s.addLeafAtPos.jumpTo y).verts.ncard : ℝ) = (s.verts.ncard : ℝ) + 1 :=
            fun y _ ↦ by
              rw [s.addLeafAtPos.verts_jumpTo, s.ncard_verts_addLeafAtPos hs]; push_cast; ring
          rw [Finset.sum_congr rfl fun y hy ↦ by rw [hterm y hy], Finset.sum_const,
            show (s.addLeafAtPos.neighborFinsetNat s.posNat).card = s.degAtPos + 1 by
              rw [← BGRWState.degNat_def, s.degNat_addLeafAtPos_posNat],
            nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
          have hd1 : (s.degAtPos : ℝ) + 1 ≠ 0 := by positivity
          field_simp [hd1]
        have hstay_sum : (if s.degAtPos = 0 then (1 - p) * (s.verts.ncard : ℝ)
            else ∑ y ∈ s.neighborFinsetNat s.posNat,
              ((1 - p) / (s.degAtPos : ℝ)) * ((s.jumpTo y).verts.ncard : ℝ)) =
            (1 - p) * (s.verts.ncard : ℝ) := by
          split_ifs with hd
          · rfl
          · have hterm : ∀ y ∈ s.neighborFinsetNat s.posNat,
                ((s.jumpTo y).verts.ncard : ℝ) = (s.verts.ncard : ℝ) := fun y _ ↦ by
              rw [s.verts_jumpTo]
            rw [Finset.sum_congr rfl fun y hy ↦ by rw [hterm y hy], Finset.sum_const,
              s.card_neighborFinsetNat_posNat, nsmul_eq_mul]
            have hd0 : (s.degAtPos : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd
            field_simp [hd0]
        rw [hgrow_sum, hstay_sum]; ring
      have hleft : ∫ ω, ((ω (n + 1)).verts.ncard : ℝ) ∂P =
          ∫ s, ∫ s', (s'.verts.ncard : ℝ) ∂(bgrwKernel p s) ∂νn := by
        have hint_map := integral_map (μ := P) hpair_meas.aemeasurable
          (f := fun q : BGRWState × BGRWState ↦ (q.2.verts.ncard : ℝ))
          ((measurable_from_nat.comp measurable_verts_ncard).comp
            measurable_snd).aestronglyMeasurable
        calc ∫ ω, ((ω (n + 1)).verts.ncard : ℝ) ∂P
            = ∫ q : BGRWState × BGRWState, (q.2.verts.ncard : ℝ) ∂(νn ⊗ₘ bgrwKernel p) := by
              rw [← hmap]; exact hint_map.symm
          _ = ∫ s, ∫ s', (s'.verts.ncard : ℝ) ∂(bgrwKernel p s) ∂νn :=
              Measure.integral_compProd hint_succ
      have hright : ∫ s, (∫ s', (s'.verts.ncard : ℝ) ∂(bgrwKernel p s)) ∂νn =
          ∫ s, ((s.verts.ncard : ℝ) + p) ∂νn :=
        integral_congr_ae (hae_fin_νn.mono fun _ hs ↦ hstep_int hs)
      have hprev : ∫ s, (s.verts.ncard : ℝ) ∂νn = ∫ ω, ((ω n).verts.ncard : ℝ) ∂P := by
        rw [integral_map (measurable_pi_apply n).aemeasurable
          (measurable_from_nat.comp measurable_verts_ncard).aestronglyMeasurable]
      rw [hleft, hright, integral_add hνn_int (integrable_const p), integral_const, probReal_univ,
        smul_eq_mul, one_mul, hprev, ih]
      push_cast; ring
  let F : ℕ → (ℕ → BGRWState) → ℝ := fun n ω ↦
    if n = 0 then 0 else ((ω n).distNat (ω n).posNat 0 : ℝ) / (n : ℝ)
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) P := fun n ↦ by
    by_cases hn : n = 0
    · simp only [F, hn, ↓reduceIte]; exact aestronglyMeasurable_const
    · simp only [F, hn, ↓reduceIte]
      exact (Measurable.div_const
        (measurable_from_nat.comp ((measurable_distNat_posNat 0).comp (measurable_pi_apply n)))
          _).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ (1 : ℝ) := fun n ↦ by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ae_of_all _ fun _ ↦ by simp [F]
    · filter_upwards [hae_fin] with ω hω
      obtain ⟨hfin, hcard, hmem0⟩ := hω n
      have hdist_le : (ω n).distNat (ω n).posNat 0 + 1 ≤ n + 1 :=
        (distNat_add_one_le_ncard hfin hmem0).trans hcard
      have hle_n : ((ω n).distNat (ω n).posNat 0 : ℝ) ≤ (n : ℝ) := by
        exact_mod_cast (show (ω n).distNat (ω n).posNat 0 ≤ n by omega)
      simp only [F, hn.ne', ↓reduceIte, Real.norm_eq_abs, abs_div, Nat.abs_cast]
      rw [div_le_one (Nat.cast_pos.mpr hn)]
      exact hle_n
  have hF_tend : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ ↦ F n ω) atTop (𝓝 c) := by
    filter_upwards [htend] with ω hω
    have hev : (fun n : ℕ ↦ F n ω) =ᶠ[atTop]
        fun n : ℕ ↦ ((ω n).distNat (ω n).posNat 0 : ℝ) / (n : ℝ) :=
      (eventually_ge_atTop 1).mono fun n hn ↦ by
        simp [F, Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hn)]
    exact hω.congr' hev.symm
  have hint_F := tendsto_integral_of_dominated_convergence (μ := P)
    (fun _ : ℕ → BGRWState ↦ (1 : ℝ)) hF_meas (integrable_const 1) hF_bound hF_tend
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hint_F
  have hint_le : ∀ n ≥ 1, ∫ ω, F n ω ∂P ≤ 1 / (n : ℝ) + p - 1 / (n : ℝ) := fun n hn ↦ by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hpt : ∀ᵐ ω ∂P, F n ω ≤ (((ω n).verts.ncard : ℝ) - 1) / (n : ℝ) := by
      filter_upwards [hae_fin] with ω hω
      obtain ⟨hfin, _, hmem0⟩ := hω n
      have hdn := distNat_add_one_le_ncard hfin hmem0
      have hdr : ((ω n).distNat (ω n).posNat 0 : ℝ) ≤ ((ω n).verts.ncard : ℝ) - 1 := by
        have : ((ω n).distNat (ω n).posNat 0 : ℝ) + 1 ≤ ((ω n).verts.ncard : ℝ) := by
          exact_mod_cast hdn
        linarith
      have hn0 : n ≠ 0 := by omega
      simp only [F, ite_eq_right hn0]
      exact div_le_div_of_nonneg_right hdr hn_pos.le
    have hint_F_n : Integrable (F n) P := Integrable.of_bound (hF_meas n) 1 (hF_bound n)
    have hint_nc : Integrable (fun ω ↦ (((ω n).verts.ncard : ℝ) - 1) / (n : ℝ)) P := by
      refine Integrable.of_bound ((Measurable.div_const
        ((measurable_from_nat.comp (measurable_verts_ncard.comp (measurable_pi_apply n))).sub
          measurable_const) _).aestronglyMeasurable) ((n + 1 : ℕ) : ℝ) ?_
      filter_upwards [hae_fin] with ω hω
      have hcard : ((ω n).verts.ncard : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (hω n).2.1
      have hnn : (0 : ℝ) ≤ ((ω n).verts.ncard : ℝ) - 1 := by
        have hp : 1 ≤ (ω n).verts.ncard := (Set.ncard_pos (hω n).1).mpr (ω n).verts_nonempty
        exact sub_nonneg.mpr (by exact_mod_cast hp)
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hnn hn_pos.le), div_le_iff₀ hn_pos]
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hnc : ((ω n).verts.ncard : ℝ) - 1 ≤ (n : ℝ) := by linarith
      have hmul : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith
      exact hnc.trans hmul
    have hmono := integral_mono_ae hint_F_n hint_nc hpt
    have hcalc : ∫ ω, (((ω n).verts.ncard : ℝ) - 1) / (n : ℝ) ∂P =
        (∫ ω, ((ω n).verts.ncard : ℝ) ∂P - 1) / (n : ℝ) := by
      have hint_v : Integrable (fun ω ↦ ((ω n).verts.ncard : ℝ)) P := by
        refine Integrable.of_bound
          (measurable_from_nat.comp
            (measurable_verts_ncard.comp (measurable_pi_apply n))).aestronglyMeasurable
          ((n : ℝ) + 1) ?_
        filter_upwards [hae_fin] with ω hω
        rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
        exact_mod_cast (hω n).2.1
      simp_rw [div_eq_mul_inv]
      rw [integral_mul_const, integral_sub hint_v (integrable_const 1), integral_const,
        probReal_univ, smul_eq_mul, mul_one]
    rw [hcalc, hint_exp n] at hmono
    refine hmono.trans_eq ?_
    field_simp [hn_pos.ne']
  exact le_of_tendsto_of_tendsto' hint_F tendsto_const_nhds fun n ↦ by
    rcases le_or_gt 1 n with hn | hn
    · exact (hint_le n hn).trans_eq (by ring)
    · have h0 : n = 0 := by omega
      subst h0
      have hF0 : F 0 = fun _ ↦ 0 := by ext ω; simp [F]
      rw [hF0, integral_zero]
      exact hp0

end SpeedMartingale

end Papers.arxiv_1709_10506
