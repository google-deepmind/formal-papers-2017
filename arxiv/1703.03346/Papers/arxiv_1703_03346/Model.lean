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

public import Mathlib.Data.EReal.Operations
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Relation
public import Mathlib.Order.CompleteLattice.Basic

/-!
# Weighted Transition Systems, Image Sets, and Generalized Weighted Bisimulation

This module formalizes Section 2 of *Reasoning About Bounds in Weighted Transition Systems*
(Hansen, Larsen, Mardare, and Pedersen, `arXiv:1703.03346v2`). It defines weighted transition
systems (`WeightedTransitionSystem`), image-finiteness (`WeightedTransitionSystem.IsImageFinite`),
image sets `theta`, lower/upper transition bounds `thetaLower` and `thetaUpper` valued in
`EReal`, classical weighted bisimulation (`IsWeightedBisimulation`, `WeightedBisimilar`),
generalized weighted bisimulation (`IsGeneralizedBisimulation`, `GeneralizedBisimilar`),
proves that `GeneralizedBisimilar` is an equivalence relation and the largest generalized
weighted bisimulation, proves that `WeightedBisimilar` is strictly coarser-related to
`GeneralizedBisimilar` (`WeightedBisimilar ⊆ GeneralizedBisimilar` and strict separation),
and formalizes the robot vacuum cleaner and strict-coarseness benchmark examples.

## Main declarations

- `WeightedTransitionSystem`: weighted transition system `(S, trans, label)` over atomic
  propositions `AP` and state type `S`, with nonempty witness, transition relation
  `S → NNReal → S → Prop`, and labeling `S → Set AP`.
- `WeightedTransitionSystem.IsImageFinite`: image-finiteness predicate on states.
- `WeightedTransitionSystem.theta`, `thetaLower`, `thetaUpper`: transition weight image sets and
  their `EReal`-valued lower (`-∞` on empty) and upper (`+∞` on empty) bounds.
- `WeightedTransitionSystem.theta_mono`, `theta_union`, `theta_inter_subset`: monotonicity and
  union/intersection properties of `theta`.
- `WeightedTransitionSystem.IsWeightedBisimulation`, `WeightedTransitionSystem.WeightedBisimilar`,
  `WeightedTransitionSystem.theta_eq_of_weightedBisimilar`: classical weighted bisimulation and
  image-set invariance.
- `WeightedTransitionSystem.IsGeneralizedBisimulation`,
  `WeightedTransitionSystem.GeneralizedBisimilar`,
  `WeightedTransitionSystem.equivalence_generalizedBisimilar`,
  `WeightedTransitionSystem.isGreatest_generalizedBisimilar`: generalized weighted bisimulation
  and greatest-bisimulation theorem.
- `WeightedTransitionSystem.generalizedBisimilar_of_weightedBisimilar`,
  `WeightedTransitionSystem.exists_generalizedBisimilar_not_weightedBisimilar`: strict coarseness
  of generalized weighted bisimilarity relative to classical weighted bisimilarity.
- `WeightedTransitionSystem.robotVacuumWTS`, `WeightedTransitionSystem.strictCoarsenessWTS`:
  concrete examples from Section 2.

## Source correspondence

- `paper.tex` (`arXiv:1703.03346v2`) (Section 2):
  - Definition 2.1 (WTS & image-finite): `WeightedTransitionSystem`,
    `WeightedTransitionSystem.IsImageFinite`.
  - Definition 2.2: `WeightedTransitionSystem.theta`, `thetaLower`, `thetaUpper`.
  - Example 2.3 (Figure 1): `WeightedTransitionSystem.robotVacuumWTS`,
    `WeightedTransitionSystem.thetaLower_robotVacuum_cleaning_waiting`,
    `WeightedTransitionSystem.thetaUpper_robotVacuum_cleaning_waiting`.
  - Lemma 2.4: `WeightedTransitionSystem.theta_mono`.
  - Lemma 2.5: `WeightedTransitionSystem.theta_union`,
    `WeightedTransitionSystem.theta_inter_subset`.
  - Definition 2.6 (weighted bisimulation & $\sim_W$):
    `WeightedTransitionSystem.IsWeightedBisimulation`,
    `WeightedTransitionSystem.WeightedBisimilar`,
    `WeightedTransitionSystem.isGreatest_weightedBisimilar`.
  - Definition 2.7: `WeightedTransitionSystem.IsGeneralizedBisimulation`,
    `WeightedTransitionSystem.GeneralizedBisimilar`.
  - Lemma 2.8: `WeightedTransitionSystem.equivalence_generalizedBisimilar`.
  - Theorem 2.9 (largest generalized weighted bisimulation):
    `WeightedTransitionSystem.isGreatest_generalizedBisimilar`.
  - Example 2.10 (Figure 2): `WeightedTransitionSystem.strictCoarsenessWTS`,
    `WeightedTransitionSystem.strictCoarseness_generalizedBisimilar`,
    `WeightedTransitionSystem.strictCoarseness_not_weightedBisimilar`.
  - Lemma 2.11: `WeightedTransitionSystem.theta_eq_of_weightedBisimilar`.
  - Theorem 2.12:
    `WeightedTransitionSystem.generalizedBisimilar_of_weightedBisimilar`,
    `WeightedTransitionSystem.exists_generalizedBisimilar_not_weightedBisimilar`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_1703_03346

/-- A weighted transition system (WTS) over an atomic proposition type `AP` and state type `S`,
consisting of a nonempty witness on `S`, a non-negative real-weighted transition relation
`trans`, and an atomic proposition labeling `label`. -/
structure WeightedTransitionSystem (AP : Type*) (S : Type*) where
  /-- Nonemptiness of the state space. -/
  nonempty : Nonempty S
  /-- The transition relation `s --r--> t` with weight `r : NNReal`. -/
  trans : S → NNReal → S → Prop
  /-- The atomic proposition labeling function `S → Set AP`. -/
  label : S → Set AP

namespace WeightedTransitionSystem

section Basic

variable {AP S : Type*} (M : WeightedTransitionSystem AP S)

/-- A WTS `M` is image-finite if from every state `s` there are only finitely many states `t`
reachable in one step by some weight `r : NNReal`. -/
@[expose] def IsImageFinite : Prop :=
  ∀ s : S, {t : S | ∃ r : NNReal, M.trans s r t}.Finite

lemma isImageFinite_def :
    M.IsImageFinite ↔ ∀ s : S, {t : S | ∃ r : NNReal, M.trans s r t}.Finite :=
  Iff.rfl

/-- The image set `θ_M(s)(T)` of all transition weights from `s` to states in `T`. -/
@[expose] def theta (s : S) (T : Set S) : Set NNReal :=
  {r : NNReal | ∃ t ∈ T, M.trans s r t}

lemma theta_def (s : S) (T : Set S) :
    M.theta s T = {r : NNReal | ∃ t ∈ T, M.trans s r t} := rfl

@[simp, grind =] lemma mem_theta_iff {s : S} {T : Set S} {r : NNReal} :
    r ∈ M.theta s T ↔ ∃ t ∈ T, M.trans s r t := Iff.rfl

@[simp, grind =] lemma theta_empty (s : S) : M.theta s ∅ = ∅ := by
  ext r; simp

lemma theta_singleton (s t : S) : M.theta s {t} = {r : NNReal | M.trans s r t} := by
  ext r; simp

/-- Monotonicity of `theta` with respect to set inclusion. -/
theorem theta_mono {s : S} {T₁ T₂ : Set S} (h : T₁ ⊆ T₂) :
    M.theta s T₁ ⊆ M.theta s T₂ :=
  fun _ ⟨t, ht, htrans⟩ ↦ ⟨t, h ht, htrans⟩

/-- Distributivity of `theta` over binary unions. -/
@[simp, grind =] theorem theta_union (s : S) (T₁ T₂ : Set S) :
    M.theta s (T₁ ∪ T₂) = M.theta s T₁ ∪ M.theta s T₂ := by
  ext r
  simp only [mem_theta_iff, Set.mem_union]
  constructor
  · rintro ⟨t, ht₁ | ht₂, htrans⟩
    · exact Or.inl ⟨t, ht₁, htrans⟩
    · exact Or.inr ⟨t, ht₂, htrans⟩
  · rintro (⟨t, ht, htrans⟩ | ⟨t, ht, htrans⟩)
    · exact ⟨t, Or.inl ht, htrans⟩
    · exact ⟨t, Or.inr ht, htrans⟩

/-- Distributivity of `theta` over indexed unions. -/
theorem theta_iUnion {ι : Type*} (s : S) (T : ι → Set S) :
    M.theta s (⋃ i, T i) = ⋃ i, M.theta s (T i) := by
  ext r
  simp only [mem_theta_iff, Set.mem_iUnion]
  exact ⟨fun ⟨t, ⟨i, hi⟩, htrans⟩ ↦ ⟨i, t, hi, htrans⟩,
    fun ⟨i, t, hi, htrans⟩ ↦ ⟨t, ⟨i, hi⟩, htrans⟩⟩

/-- Sub-distributivity of `theta` over binary intersections. -/
theorem theta_inter_subset (s : S) (T₁ T₂ : Set S) :
    M.theta s (T₁ ∩ T₂) ⊆ M.theta s T₁ ∩ M.theta s T₂ :=
  fun _ ⟨t, ⟨ht₁, ht₂⟩, htrans⟩ ↦ ⟨⟨t, ht₁, htrans⟩, ⟨t, ht₂, htrans⟩⟩

/-- The lower transition bound `θ⁻(s)(T) ∈ EReal`: `-∞` (`⊥`) when `theta s T = ∅`, and
`sInf ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' theta s T)` when `theta s T` is nonempty. -/
@[expose] noncomputable def thetaLower (s : S) (T : Set S) : EReal :=
  by
    classical
    exact if (M.theta s T).Nonempty then
      sInf ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' M.theta s T)
    else ⊥

/-- The upper transition bound `θ⁺(s)(T) ∈ EReal`: `+∞` (`⊤`) when `theta s T = ∅`, and
`sSup ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' theta s T)` when `theta s T` is nonempty. -/
@[expose] noncomputable def thetaUpper (s : S) (T : Set S) : EReal :=
  by
    classical
    exact if (M.theta s T).Nonempty then
      sSup ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' M.theta s T)
    else ⊤

lemma thetaLower_def (s : S) (T : Set S) :
    M.thetaLower s T =
      @ite EReal (M.theta s T).Nonempty (Classical.propDecidable _)
        (sInf ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' M.theta s T)) ⊥ := rfl

lemma thetaUpper_def (s : S) (T : Set S) :
    M.thetaUpper s T =
      @ite EReal (M.theta s T).Nonempty (Classical.propDecidable _)
        (sSup ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' M.theta s T)) ⊤ := rfl

@[simp, grind =] lemma thetaLower_of_empty {s : S} {T : Set S}
    (h : M.theta s T = ∅) : M.thetaLower s T = ⊥ := by
  classical
  simp [thetaLower, h]

@[simp, grind =] lemma thetaUpper_of_empty {s : S} {T : Set S}
    (h : M.theta s T = ∅) : M.thetaUpper s T = ⊤ := by
  classical
  simp [thetaUpper, h]

lemma thetaLower_of_nonempty {s : S} {T : Set S}
    (h : (M.theta s T).Nonempty) :
    M.thetaLower s T = sInf ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' M.theta s T) := by
  classical
  simp [thetaLower, h]

lemma thetaUpper_of_nonempty {s : S} {T : Set S}
    (h : (M.theta s T).Nonempty) :
    M.thetaUpper s T = sSup ((fun r : NNReal ↦ ((r : ℝ) : EReal)) '' M.theta s T) := by
  classical
  simp [thetaUpper, h]

lemma thetaLower_congr {s₁ s₂ : S} {T₁ T₂ : Set S}
    (h : M.theta s₁ T₁ = M.theta s₂ T₂) : M.thetaLower s₁ T₁ = M.thetaLower s₂ T₂ := by
  classical
  simp [thetaLower, h]

lemma thetaUpper_congr {s₁ s₂ : S} {T₁ T₂ : Set S}
    (h : M.theta s₁ T₁ = M.theta s₂ T₂) : M.thetaUpper s₁ T₁ = M.thetaUpper s₂ T₂ := by
  classical
  simp [thetaUpper, h]

lemma zero_le_thetaLower_of_nonempty {s : S} {T : Set S}
    (h : (M.theta s T).Nonempty) : (0 : EReal) ≤ M.thetaLower s T := by
  rw [thetaLower_of_nonempty M h]
  refine le_sInf ?_
  rintro _ ⟨r, -, rfl⟩
  exact EReal.coe_le_coe_iff.mpr r.2

lemma thetaLower_ne_bot_iff {s : S} {T : Set S} :
    M.thetaLower s T ≠ ⊥ ↔ (M.theta s T).Nonempty := by
  constructor
  · intro hne
    by_contra hemp
    exact hne (thetaLower_of_empty M (Set.not_nonempty_iff_eq_empty.mp hemp))
  · intro hne hbot
    have h0 := zero_le_thetaLower_of_nonempty M hne
    rw [hbot] at h0
    exact not_lt_of_ge h0 (EReal.bot_lt_coe 0)

lemma thetaLower_eq_bot_iff {s : S} {T : Set S} :
    M.thetaLower s T = ⊥ ↔ M.theta s T = ∅ := by
  rw [← not_iff_not, ← Ne.eq_def, ← Ne.eq_def, ← Set.nonempty_iff_ne_empty]
  exact thetaLower_ne_bot_iff M

lemma zero_le_thetaLower_iff {s : S} {T : Set S} :
    (0 : EReal) ≤ M.thetaLower s T ↔ (M.theta s T).Nonempty := by
  constructor
  · intro h0
    refine (thetaLower_ne_bot_iff M).mp fun hbot ↦ ?_
    rw [hbot] at h0
    exact not_lt_of_ge h0 (EReal.bot_lt_coe 0)
  · exact zero_le_thetaLower_of_nonempty M

lemma thetaLower_lt_top_of_nonempty {s : S} {T : Set S}
    (h : (M.theta s T).Nonempty) : M.thetaLower s T < ⊤ := by
  obtain ⟨r, hr⟩ := h
  rw [thetaLower_of_nonempty M ⟨r, hr⟩]
  exact lt_of_le_of_lt (sInf_le ⟨r, hr, rfl⟩) (EReal.coe_lt_top (r : ℝ))

lemma thetaLower_le_coe_of_mem {s : S} {T : Set S} {r : NNReal}
    (hr : r ∈ M.theta s T) : M.thetaLower s T ≤ ((r : ℝ) : EReal) := by
  rw [thetaLower_of_nonempty M ⟨r, hr⟩]
  exact sInf_le ⟨r, hr, rfl⟩

lemma coe_le_thetaUpper_of_mem {s : S} {T : Set S} {r : NNReal}
    (hr : r ∈ M.theta s T) : ((r : ℝ) : EReal) ≤ M.thetaUpper s T := by
  rw [thetaUpper_of_nonempty M ⟨r, hr⟩]
  exact le_sSup ⟨r, hr, rfl⟩

lemma thetaLower_le_thetaUpper_of_nonempty {s : S} {T : Set S}
    (h : (M.theta s T).Nonempty) : M.thetaLower s T ≤ M.thetaUpper s T := by
  obtain ⟨r, hr⟩ := h
  exact (thetaLower_le_coe_of_mem M hr).trans (coe_le_thetaUpper_of_mem M hr)

lemma coe_le_thetaLower_iff {s : S} {T : Set S} {q : NNReal} :
    ((q : ℝ) : EReal) ≤ M.thetaLower s T ↔
      (M.theta s T).Nonempty ∧ ∀ r ∈ M.theta s T, q ≤ r := by
  constructor
  · intro hle
    have hne : (M.theta s T).Nonempty := by
      refine (thetaLower_ne_bot_iff M).mp fun hbot ↦ ?_
      rw [hbot] at hle
      exact not_lt_of_ge hle (EReal.bot_lt_coe (q : ℝ))
    refine ⟨hne, fun r hr ↦ ?_⟩
    have hqr : ((q : ℝ) : EReal) ≤ ((r : ℝ) : EReal) :=
      hle.trans (thetaLower_le_coe_of_mem M hr)
    exact NNReal.coe_le_coe.mp (EReal.coe_le_coe_iff.mp hqr)
  · rintro ⟨hne, hall⟩
    rw [thetaLower_of_nonempty M hne]
    refine le_sInf ?_
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr (hall r hr))

lemma thetaUpper_le_coe_iff {s : S} {T : Set S} {q : NNReal} :
    M.thetaUpper s T ≤ ((q : ℝ) : EReal) ↔
      (M.theta s T).Nonempty ∧ ∀ r ∈ M.theta s T, r ≤ q := by
  constructor
  · intro hle
    have hne : (M.theta s T).Nonempty := by
      by_contra hemp
      rw [thetaUpper_of_empty M (Set.not_nonempty_iff_eq_empty.mp hemp)] at hle
      exact not_lt_of_ge hle (EReal.coe_lt_top (q : ℝ))
    refine ⟨hne, fun r hr ↦ ?_⟩
    have hrq : ((r : ℝ) : EReal) ≤ ((q : ℝ) : EReal) :=
      (coe_le_thetaUpper_of_mem M hr).trans hle
    exact NNReal.coe_le_coe.mp (EReal.coe_le_coe_iff.mp hrq)
  · rintro ⟨hne, hall⟩
    rw [thetaUpper_of_nonempty M hne]
    refine sSup_le ?_
    rintro _ ⟨r, hr, rfl⟩
    exact EReal.coe_le_coe_iff.mpr (NNReal.coe_le_coe.mpr (hall r hr))

lemma thetaLower_antitone {s : S} {T₁ T₂ : Set S}
    (h : T₁ ⊆ T₂) (hne : (M.theta s T₁).Nonempty) :
    M.thetaLower s T₂ ≤ M.thetaLower s T₁ := by
  have hne₂ : (M.theta s T₂).Nonempty := hne.mono (theta_mono M h)
  rw [thetaLower_of_nonempty M hne, thetaLower_of_nonempty M hne₂]
  exact sInf_le_sInf (Set.image_mono (theta_mono M h))

lemma thetaUpper_mono {s : S} {T₁ T₂ : Set S}
    (h : T₁ ⊆ T₂) (hne : (M.theta s T₁).Nonempty) :
    M.thetaUpper s T₁ ≤ M.thetaUpper s T₂ := by
  have hne₂ : (M.theta s T₂).Nonempty := hne.mono (theta_mono M h)
  rw [thetaUpper_of_nonempty M hne, thetaUpper_of_nonempty M hne₂]
  exact sSup_le_sSup (Set.image_mono (theta_mono M h))

lemma thetaLower_union_of_nonempty {s : S} {T₁ T₂ : Set S}
    (h₁ : (M.theta s T₁).Nonempty) (h₂ : (M.theta s T₂).Nonempty) :
    M.thetaLower s (T₁ ∪ T₂) = min (M.thetaLower s T₁) (M.thetaLower s T₂) := by
  have h12 : (M.theta s (T₁ ∪ T₂)).Nonempty := by
    rw [theta_union]; exact h₁.mono Set.subset_union_left
  rw [thetaLower_of_nonempty M h12, thetaLower_of_nonempty M h₁, thetaLower_of_nonempty M h₂,
    theta_union, Set.image_union, sInf_union]

lemma thetaUpper_union_of_nonempty {s : S} {T₁ T₂ : Set S}
    (h₁ : (M.theta s T₁).Nonempty) (h₂ : (M.theta s T₂).Nonempty) :
    M.thetaUpper s (T₁ ∪ T₂) = max (M.thetaUpper s T₁) (M.thetaUpper s T₂) := by
  have h12 : (M.theta s (T₁ ∪ T₂)).Nonempty := by
    rw [theta_union]; exact h₁.mono Set.subset_union_left
  rw [thetaUpper_of_nonempty M h12, thetaUpper_of_nonempty M h₁, thetaUpper_of_nonempty M h₂,
    theta_union, Set.image_union, sSup_union]

lemma thetaLower_lt_iff {s : S} {T : Set S} {x : EReal}
    (hne : (M.theta s T).Nonempty) :
    M.thetaLower s T < x ↔ ∃ r ∈ M.theta s T, ((r : ℝ) : EReal) < x := by
  rw [thetaLower_of_nonempty M hne, sInf_lt_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hrx⟩
    exact ⟨r, hr, hrx⟩
  · rintro ⟨r, hr, hrx⟩
    exact ⟨((r : ℝ) : EReal), ⟨r, hr, rfl⟩, hrx⟩

lemma lt_thetaUpper_iff {s : S} {T : Set S} {x : EReal}
    (hne : (M.theta s T).Nonempty) :
    x < M.thetaUpper s T ↔ ∃ r ∈ M.theta s T, x < ((r : ℝ) : EReal) := by
  rw [thetaUpper_of_nonempty M hne, lt_sSup_iff]
  constructor
  · rintro ⟨_, ⟨r, hr, rfl⟩, hxr⟩
    exact ⟨r, hr, hxr⟩
  · rintro ⟨r, hr, hxr⟩
    exact ⟨((r : ℝ) : EReal), ⟨r, hr, rfl⟩, hxr⟩

/-- The equivalence class of a state `u` under a binary relation `R`. -/
@[expose] def equivClass (R : S → S → Prop) (u : S) : Set S :=
  {v : S | R u v}

@[simp, grind =] lemma mem_equivClass_iff {R : S → S → Prop} {u v : S} :
    v ∈ equivClass R u ↔ R u v := Iff.rfl

/-- Classical weighted bisimulation relation on a WTS `M`: an equivalence relation satisfying
atomic harmony and exact weight-matching zig and zag conditions. -/
structure IsWeightedBisimulation (R : S → S → Prop) : Prop where
  /-- `R` is an equivalence relation on states. -/
  equiv : Equivalence R
  /-- Atomic harmony: related states have the same labels. -/
  label_eq : ∀ {s t}, R s t → M.label s = M.label t
  /-- Zig: every transition from `s` is matched with the same weight from `t`. -/
  zig : ∀ {s t s' r}, R s t → M.trans s r s' → ∃ t', M.trans t r t' ∧ R s' t'
  /-- Zag: every transition from `t` is matched with the same weight from `s`. -/
  zag : ∀ {s t t' r}, R s t → M.trans t r t' → ∃ s', M.trans s r s' ∧ R s' t'

/-- Classical weighted bisimilarity `s ∼_W t`: there exists a weighted bisimulation relating
`s` and `t`. -/
@[expose] def WeightedBisimilar (s t : S) : Prop :=
  ∃ R : S → S → Prop, M.IsWeightedBisimulation R ∧ R s t

lemma weightedBisimilar_def (s t : S) :
    M.WeightedBisimilar s t ↔ ∃ R, M.IsWeightedBisimulation R ∧ R s t := Iff.rfl

/-- Classical weighted bisimilarity is an equivalence relation. -/
theorem equivalence_weightedBisimilar : Equivalence M.WeightedBisimilar := by
  refine ⟨fun s ↦ ⟨Eq, ⟨eq_equivalence, fun h ↦ by subst h; rfl,
      fun h htr ↦ ⟨_, h ▸ htr, rfl⟩, fun h htr ↦ ⟨_, h ▸ htr, rfl⟩⟩, rfl⟩,
    fun ⟨R, hR, hst⟩ ↦ ⟨R, hR, hR.equiv.symm hst⟩, ?_⟩
  rintro s t u ⟨R₁, hR₁, hst⟩ ⟨R₂, hR₂, htu⟩
  let R : S → S → Prop := Relation.ReflTransGen (fun x y ↦ R₁ x y ∨ R₂ x y)
  have hsymm : ∀ {a b}, R a b → R b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head
        (hbc.elim (fun h ↦ Or.inl (hR₁.equiv.symm h)) (fun h ↦ Or.inr (hR₂.equiv.symm h))) ih
  have hzig : ∀ {a b a' r}, R a b → M.trans a r a' → ∃ b', M.trans b r b' ∧ R a' b' := by
    intro a b a' r hab haa'
    induction hab generalizing a' with
    | refl => exact ⟨a', haa', Relation.ReflTransGen.refl⟩
    | tail _ hbc ih =>
      obtain ⟨b', hbb', ha'b'⟩ := ih haa'
      rcases hbc with hbc₁ | hbc₂
      · obtain ⟨c', hcc', hb'c'⟩ := hR₁.zig hbc₁ hbb'
        exact ⟨c', hcc', Relation.ReflTransGen.tail ha'b' (Or.inl hb'c')⟩
      · obtain ⟨c', hcc', hb'c'⟩ := hR₂.zig hbc₂ hbb'
        exact ⟨c', hcc', Relation.ReflTransGen.tail ha'b' (Or.inr hb'c')⟩
  have hwb : M.IsWeightedBisimulation R := by
    refine ⟨⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ hsymm h,
        fun h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂⟩, ?_, hzig, ?_⟩
    · intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hbc.elim hR₁.label_eq hR₂.label_eq)
    · intro a b b' r hab hbb'
      obtain ⟨a', haa', hb'a'⟩ := hzig (hsymm hab) hbb'
      exact ⟨a', haa', hsymm hb'a'⟩
  exact ⟨R, hwb, Relation.ReflTransGen.trans (Relation.ReflTransGen.single (Or.inl hst))
    (Relation.ReflTransGen.single (Or.inr htu))⟩

/-- Classical weighted bisimilarity is itself a weighted bisimulation relation. -/
theorem isWeightedBisimulation_weightedBisimilar :
    M.IsWeightedBisimulation M.WeightedBisimilar := by
  refine ⟨M.equivalence_weightedBisimilar,
    fun ⟨_, hR, hst⟩ ↦ hR.label_eq hst,
    fun ⟨R, hR, hst⟩ htr ↦ ?_,
    fun ⟨R, hR, hst⟩ htr ↦ ?_⟩
  · obtain ⟨t', ht', hR'⟩ := hR.zig hst htr
    exact ⟨t', ht', R, hR, hR'⟩
  · obtain ⟨s', hs', hR'⟩ := hR.zag hst htr
    exact ⟨s', hs', R, hR, hR'⟩

/-- Classical weighted bisimilarity is the largest weighted bisimulation relation. -/
theorem isGreatest_weightedBisimilar :
    M.IsWeightedBisimulation M.WeightedBisimilar ∧
      ∀ R, M.IsWeightedBisimulation R → ∀ {s t}, R s t → M.WeightedBisimilar s t :=
  ⟨M.isWeightedBisimulation_weightedBisimilar, fun R hR _ _ hst ↦ ⟨R, hR, hst⟩⟩

/-- Classical weighted bisimilar states have identical transition weight image sets to every
weighted-bisimilarity equivalence class. -/
theorem theta_eq_of_weightedBisimilar {s t u : S} (hst : M.WeightedBisimilar s t) :
    M.theta s (equivClass M.WeightedBisimilar u) =
      M.theta t (equivClass M.WeightedBisimilar u) := by
  have hwb := M.isWeightedBisimulation_weightedBisimilar
  ext r
  simp only [mem_theta_iff, mem_equivClass_iff]
  constructor
  · rintro ⟨s', hus', htr⟩
    obtain ⟨t', ht', hs't'⟩ := hwb.zig hst htr
    exact ⟨t', hwb.equiv.trans hus' hs't', ht'⟩
  · rintro ⟨t', hut', htr⟩
    obtain ⟨s', hs', hs't'⟩ := hwb.zag hst htr
    exact ⟨s', hwb.equiv.trans hut' (hwb.equiv.symm hs't'), hs'⟩

/-- Generalized weighted bisimulation relation on a WTS `M`: an equivalence relation preserving
atomic labels and matching lower and upper transition bounds to every `R`-equivalence class. -/
structure IsGeneralizedBisimulation (R : S → S → Prop) : Prop where
  /-- `R` is an equivalence relation on states. -/
  equiv : Equivalence R
  /-- Atomic harmony: related states have the same labels. -/
  label_eq : ∀ {s t}, R s t → M.label s = M.label t
  /-- Lower-bound matching on every `R`-equivalence class. -/
  lower_eq : ∀ {s t}, R s t → ∀ u : S,
    M.thetaLower s (equivClass R u) = M.thetaLower t (equivClass R u)
  /-- Upper-bound matching on every `R`-equivalence class. -/
  upper_eq : ∀ {s t}, R s t → ∀ u : S,
    M.thetaUpper s (equivClass R u) = M.thetaUpper t (equivClass R u)

/-- Generalized weighted bisimilarity `s ∼ t`: union of all generalized weighted bisimulation
relations. -/
@[expose] def GeneralizedBisimilar (s t : S) : Prop :=
  ∃ R : S → S → Prop, M.IsGeneralizedBisimulation R ∧ R s t

lemma generalizedBisimilar_def (s t : S) :
    M.GeneralizedBisimilar s t ↔ ∃ R, M.IsGeneralizedBisimulation R ∧ R s t := Iff.rfl

private lemma nonempty_theta_equivClass_of_rel_step {R R' : S → S → Prop}
    (hR : M.IsGeneralizedBisimulation R) (hR' : Equivalence R')
    (hsub : ∀ {x y}, R x y → R' x y) {s t u : S} (hst : R s t)
    (hne : (M.theta s (equivClass R' u)).Nonempty) :
    (M.theta t (equivClass R' u)).Nonempty := by
  obtain ⟨r, s', hus', hs'⟩ := hne
  have hne_s : (M.theta s (equivClass R s')).Nonempty := ⟨r, s', hR.equiv.refl s', hs'⟩
  have hlow := hR.lower_eq hst s'
  have hne_t : (M.theta t (equivClass R s')).Nonempty := by
    rw [← thetaLower_ne_bot_iff, ← hlow, thetaLower_ne_bot_iff]
    exact hne_s
  obtain ⟨r', t', hs't', ht'⟩ := hne_t
  exact ⟨r', t', hR'.trans hus' (hsub hs't'), ht'⟩

private lemma thetaLower_le_of_rel_step {R R' : S → S → Prop}
    (hR : M.IsGeneralizedBisimulation R) (hR' : Equivalence R')
    (hsub : ∀ {x y}, R x y → R' x y) {s t u : S} (hst : R s t) :
    M.thetaLower t (equivClass R' u) ≤ M.thetaLower s (equivClass R' u) := by
  by_cases hne : (M.theta s (equivClass R' u)).Nonempty
  · have hne_t := nonempty_theta_equivClass_of_rel_step M hR hR' hsub hst hne
    rw [thetaLower_of_nonempty M hne]
    refine le_sInf ?_
    rintro _ ⟨r, ⟨s', hus', hs'⟩, rfl⟩
    have hsub_cls : equivClass R s' ⊆ equivClass R' u :=
      fun x hx ↦ hR'.trans hus' (hsub hx)
    have hne_cls_s : (M.theta s (equivClass R s')).Nonempty := ⟨r, s', hR.equiv.refl s', hs'⟩
    have hlow := hR.lower_eq hst s'
    have hne_cls_t : (M.theta t (equivClass R s')).Nonempty := by
      rw [← thetaLower_ne_bot_iff, ← hlow, thetaLower_ne_bot_iff]
      exact hne_cls_s
    calc M.thetaLower t (equivClass R' u)
        ≤ M.thetaLower t (equivClass R s') := thetaLower_antitone M hsub_cls hne_cls_t
      _ = M.thetaLower s (equivClass R s') := hlow.symm
      _ ≤ ((r : ℝ) : EReal) := thetaLower_le_coe_of_mem M ⟨s', hR.equiv.refl s', hs'⟩
  · have hemp_s : M.theta s (equivClass R' u) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp_t : M.theta t (equivClass R' u) = ∅ := by
      by_contra hne_t
      have hne_s := nonempty_theta_equivClass_of_rel_step M hR hR' hsub (hR.equiv.symm hst)
        (Set.nonempty_iff_ne_empty.mpr hne_t)
      exact hne hne_s
    rw [thetaLower_of_empty M hemp_s, thetaLower_of_empty M hemp_t]

private lemma thetaUpper_le_of_rel_step {R R' : S → S → Prop}
    (hR : M.IsGeneralizedBisimulation R) (hR' : Equivalence R')
    (hsub : ∀ {x y}, R x y → R' x y) {s t u : S} (hst : R s t) :
    M.thetaUpper s (equivClass R' u) ≤ M.thetaUpper t (equivClass R' u) := by
  by_cases hne : (M.theta s (equivClass R' u)).Nonempty
  · have hne_t := nonempty_theta_equivClass_of_rel_step M hR hR' hsub hst hne
    rw [thetaUpper_of_nonempty M hne]
    refine sSup_le ?_
    rintro _ ⟨r, ⟨s', hus', hs'⟩, rfl⟩
    have hsub_cls : equivClass R s' ⊆ equivClass R' u :=
      fun x hx ↦ hR'.trans hus' (hsub hx)
    have hne_cls_s : (M.theta s (equivClass R s')).Nonempty := ⟨r, s', hR.equiv.refl s', hs'⟩
    have hlow := hR.lower_eq hst s'
    have hne_cls_t : (M.theta t (equivClass R s')).Nonempty := by
      rw [← thetaLower_ne_bot_iff, ← hlow, thetaLower_ne_bot_iff]
      exact hne_cls_s
    calc ((r : ℝ) : EReal)
        ≤ M.thetaUpper s (equivClass R s') :=
          coe_le_thetaUpper_of_mem M ⟨s', hR.equiv.refl s', hs'⟩
      _ = M.thetaUpper t (equivClass R s') := hR.upper_eq hst s'
      _ ≤ M.thetaUpper t (equivClass R' u) := thetaUpper_mono M hsub_cls hne_cls_t
  · have hemp_s : M.theta s (equivClass R' u) = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hemp_t : M.theta t (equivClass R' u) = ∅ := by
      by_contra hne_t
      have hne_s := nonempty_theta_equivClass_of_rel_step M hR hR' hsub (hR.equiv.symm hst)
        (Set.nonempty_iff_ne_empty.mpr hne_t)
      exact hne hne_s
    rw [thetaUpper_of_empty M hemp_s, thetaUpper_of_empty M hemp_t]

/-- Generalized weighted bisimilarity is an equivalence relation. -/
theorem equivalence_generalizedBisimilar : Equivalence M.GeneralizedBisimilar := by
  refine ⟨fun s ↦ ⟨Eq, ⟨eq_equivalence, fun h ↦ by subst h; rfl,
      fun h _ ↦ by subst h; rfl, fun h _ ↦ by subst h; rfl⟩, rfl⟩,
    fun ⟨R, hR, hst⟩ ↦ ⟨R, hR, hR.equiv.symm hst⟩, ?_⟩
  rintro s t u ⟨R₁, hR₁, hst⟩ ⟨R₂, hR₂, htu⟩
  let R : S → S → Prop := Relation.ReflTransGen (fun x y ↦ R₁ x y ∨ R₂ x y)
  have hsymm : ∀ {a b}, R a b → R b a := by
    intro a b hab
    induction hab with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      exact Relation.ReflTransGen.head
        (hbc.elim (fun h ↦ Or.inl (hR₁.equiv.symm h)) (fun h ↦ Or.inr (hR₂.equiv.symm h))) ih
  have heqR : Equivalence R :=
    ⟨fun _ ↦ Relation.ReflTransGen.refl, fun h ↦ hsymm h,
      fun h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂⟩
  have hsub₁ : ∀ {x y}, R₁ x y → R x y := fun h ↦ Relation.ReflTransGen.single (Or.inl h)
  have hsub₂ : ∀ {x y}, R₂ x y → R x y := fun h ↦ Relation.ReflTransGen.single (Or.inr h)
  have hgb : M.IsGeneralizedBisimulation R := by
    refine ⟨heqR, ?_, ?_, ?_⟩
    · intro a b hab
      induction hab with
      | refl => rfl
      | tail _ hbc ih => exact ih.trans (hbc.elim hR₁.label_eq hR₂.label_eq)
    · intro a b hab v
      have hle : ∀ {x y}, R x y →
          M.thetaLower y (equivClass R v) ≤ M.thetaLower x (equivClass R v) := by
        intro x y hxy
        induction hxy with
        | refl => exact le_rfl
        | tail _ hyz ih =>
          refine le_trans ?_ ih
          rcases hyz with hyz₁ | hyz₂
          · exact thetaLower_le_of_rel_step M hR₁ heqR hsub₁ hyz₁
          · exact thetaLower_le_of_rel_step M hR₂ heqR hsub₂ hyz₂
      exact le_antisymm (hle (hsymm hab)) (hle hab)
    · intro a b hab v
      have hle : ∀ {x y}, R x y →
          M.thetaUpper x (equivClass R v) ≤ M.thetaUpper y (equivClass R v) := by
        intro x y hxy
        induction hxy with
        | refl => exact le_rfl
        | tail _ hyz ih =>
          refine le_trans ih ?_
          rcases hyz with hyz₁ | hyz₂
          · exact thetaUpper_le_of_rel_step M hR₁ heqR hsub₁ hyz₁
          · exact thetaUpper_le_of_rel_step M hR₂ heqR hsub₂ hyz₂
      exact le_antisymm (hle hab) (hle (hsymm hab))
  exact ⟨R, hgb, Relation.ReflTransGen.trans (hsub₁ hst) (hsub₂ htu)⟩

/-- Generalized weighted bisimilarity is itself a generalized weighted bisimulation relation. -/
theorem isGeneralizedBisimulation_generalizedBisimilar :
    M.IsGeneralizedBisimulation M.GeneralizedBisimilar := by
  have heq := M.equivalence_generalizedBisimilar
  refine ⟨heq, fun ⟨_, hR, hst⟩ ↦ hR.label_eq hst, ?_, ?_⟩
  · rintro s t ⟨R, hR, hst⟩ u
    have hsub : ∀ {x y}, R x y → M.GeneralizedBisimilar x y := fun h ↦ ⟨R, hR, h⟩
    exact le_antisymm
      (thetaLower_le_of_rel_step M hR heq hsub (hR.equiv.symm hst))
      (thetaLower_le_of_rel_step M hR heq hsub hst)
  · rintro s t ⟨R, hR, hst⟩ u
    have hsub : ∀ {x y}, R x y → M.GeneralizedBisimilar x y := fun h ↦ ⟨R, hR, h⟩
    exact le_antisymm
      (thetaUpper_le_of_rel_step M hR heq hsub hst)
      (thetaUpper_le_of_rel_step M hR heq hsub (hR.equiv.symm hst))

/-- Generalized weighted bisimilarity is the largest generalized weighted bisimulation relation. -/
theorem isGreatest_generalizedBisimilar :
    M.IsGeneralizedBisimulation M.GeneralizedBisimilar ∧
      ∀ R, M.IsGeneralizedBisimulation R → ∀ {s t}, R s t → M.GeneralizedBisimilar s t :=
  ⟨M.isGeneralizedBisimulation_generalizedBisimilar, fun R hR _ _ hst ↦ ⟨R, hR, hst⟩⟩

/-- Classical weighted bisimilarity implies generalized weighted bisimilarity (`∼_W ⊆ ∼`). -/
theorem generalizedBisimilar_of_weightedBisimilar {s t : S}
    (hst : M.WeightedBisimilar s t) : M.GeneralizedBisimilar s t := by
  refine ⟨M.WeightedBisimilar, ?_, hst⟩
  refine ⟨M.equivalence_weightedBisimilar, M.isWeightedBisimulation_weightedBisimilar.label_eq,
    fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have hth := M.theta_eq_of_weightedBisimilar (u := u) h
    classical simp [thetaLower, hth]
  · have hth := M.theta_eq_of_weightedBisimilar (u := u) h
    classical simp [thetaUpper, hth]

end Basic

/-! ### Concrete Examples -/

section Examples

/-- States of the three-state robot vacuum cleaner weighted transition system. -/
inductive RobotState where
  | waiting
  | cleaning
  | charging
  deriving DecidableEq

/-- Three-state robot vacuum cleaner weighted transition system. -/
@[expose] def robotVacuumWTS : WeightedTransitionSystem RobotState RobotState where
  nonempty := ⟨RobotState.waiting⟩
  trans s r t :=
    (s = .waiting ∧ t = .waiting ∧ r = 1) ∨
    (s = .waiting ∧ t = .charging ∧ (r = 1 ∨ r = 2)) ∨
    (s = .charging ∧ t = .waiting ∧ (r = 60 ∨ r = 100)) ∨
    (s = .waiting ∧ t = .cleaning ∧ r = 0) ∨
    (s = .cleaning ∧ t = .waiting ∧ (r = 5 ∨ r = 10 ∨ r = 15))
  label s := {s}

@[simp, grind =] lemma robotVacuumWTS_label (s : RobotState) :
    robotVacuumWTS.label s = {s} := rfl

/-- In the robot vacuum cleaner WTS, `θ(s₂)({s₁}) = {5, 10, 15}`. -/
theorem theta_robotVacuum_cleaning_waiting :
    robotVacuumWTS.theta RobotState.cleaning {RobotState.waiting} = {5, 10, 15} := by
  ext r
  simp only [mem_theta_iff, Set.mem_singleton_iff, Set.mem_insert_iff]
  constructor
  · rintro ⟨t, rfl, htr⟩
    rcases htr with ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, hr⟩
    all_goals try cases h
    exact hr
  · intro hr
    exact ⟨RobotState.waiting, rfl, Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, hr⟩)))⟩

/-- In the robot vacuum cleaner WTS, `θ⁻(s₂)({s₁}) = 5`. -/
theorem thetaLower_robotVacuum_cleaning_waiting :
    robotVacuumWTS.thetaLower RobotState.cleaning {RobotState.waiting} = (5 : EReal) := by
  have hth := theta_robotVacuum_cleaning_waiting
  have h5mem : (5 : NNReal) ∈ robotVacuumWTS.theta RobotState.cleaning {RobotState.waiting} := by
    rw [hth]; simp
  have hcoe5 : (((5 : NNReal) : ℝ) : EReal) = (5 : EReal) := by norm_cast
  apply le_antisymm
  · rw [← hcoe5]
    exact thetaLower_le_coe_of_mem robotVacuumWTS h5mem
  · rw [← hcoe5]
    refine (coe_le_thetaLower_iff robotVacuumWTS (q := 5)).mpr ⟨⟨5, h5mem⟩, fun r hr ↦ ?_⟩
    rw [hth] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num

/-- In the robot vacuum cleaner WTS, `θ⁺(s₂)({s₁}) = 15`. -/
theorem thetaUpper_robotVacuum_cleaning_waiting :
    robotVacuumWTS.thetaUpper RobotState.cleaning {RobotState.waiting} = (15 : EReal) := by
  have hth := theta_robotVacuum_cleaning_waiting
  have h15mem :
      (15 : NNReal) ∈ robotVacuumWTS.theta RobotState.cleaning {RobotState.waiting} := by
    rw [hth]; simp
  have hcoe15 : (((15 : NNReal) : ℝ) : EReal) = (15 : EReal) := by norm_cast
  apply le_antisymm
  · rw [← hcoe15]
    refine (thetaUpper_le_coe_iff robotVacuumWTS (q := 15)).mpr ⟨⟨15, h15mem⟩, fun r hr ↦ ?_⟩
    rw [hth] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · rw [← hcoe15]
    exact coe_le_thetaUpper_of_mem robotVacuumWTS h15mem

/-- Four states `{s, s', t, t'}` of `strictCoarsenessWTS`. -/
inductive StrictCoarsenessState where
  | s
  | s'
  | t
  | t'
  deriving DecidableEq

/-- Four-state WTS separating generalized weighted bisimilarity from classical weighted
bisimilarity (`s ∼ t` while `¬ s ∼_W t`). -/
@[expose] def strictCoarsenessWTS : WeightedTransitionSystem Bool StrictCoarsenessState where
  nonempty := ⟨.s⟩
  trans x r y :=
    (x = .s ∧ y = .s' ∧ (r = 1 ∨ r = 2 ∨ r = 3)) ∨
    (x = .t ∧ y = .t' ∧ (r = 1 ∨ r = 3))
  label x :=
    match x with
    | .s | .t => {true}
    | .s' | .t' => {false}

private def strictCoarsenessRel (x y : StrictCoarsenessState) : Prop :=
  ((x = .s ∨ x = .t) ∧ (y = .s ∨ y = .t)) ∨
  ((x = .s' ∨ x = .t') ∧ (y = .s' ∨ y = .t'))

private lemma theta_strictCoarseness_s_bot :
    strictCoarsenessWTS.theta .s (equivClass strictCoarsenessRel .s') = {1, 2, 3} := by
  ext r
  simp only [mem_theta_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, -, (⟨-, -, hr⟩ | ⟨h, -⟩)⟩
    · exact hr
    · cases h
  · intro hr
    exact ⟨.s', Or.inr ⟨Or.inl rfl, Or.inl rfl⟩, Or.inl ⟨rfl, rfl, hr⟩⟩

private lemma theta_strictCoarseness_t_bot :
    strictCoarsenessWTS.theta .t (equivClass strictCoarsenessRel .s') = {1, 3} := by
  ext r
  simp only [mem_theta_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨y, -, (⟨h, -⟩ | ⟨-, -, hr⟩)⟩
    · cases h
    · exact hr
  · intro hr
    exact ⟨.t', Or.inr ⟨Or.inl rfl, Or.inr rfl⟩, Or.inr ⟨rfl, rfl, hr⟩⟩

private lemma thetaLower_strictCoarseness_s_bot :
    strictCoarsenessWTS.thetaLower .s (equivClass strictCoarsenessRel .s') = (1 : EReal) := by
  have hth := theta_strictCoarseness_s_bot
  have h1mem :
      (1 : NNReal) ∈ strictCoarsenessWTS.theta .s (equivClass strictCoarsenessRel .s') := by
    rw [hth]; simp
  have hcoe1 : (((1 : NNReal) : ℝ) : EReal) = (1 : EReal) := by norm_cast
  apply le_antisymm
  · rw [← hcoe1]; exact thetaLower_le_coe_of_mem strictCoarsenessWTS h1mem
  · rw [← hcoe1]
    refine (coe_le_thetaLower_iff strictCoarsenessWTS (q := 1)).mpr ⟨⟨1, h1mem⟩, fun r hr ↦ ?_⟩
    rw [hth] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num

private lemma thetaLower_strictCoarseness_t_bot :
    strictCoarsenessWTS.thetaLower .t (equivClass strictCoarsenessRel .s') = (1 : EReal) := by
  have hth := theta_strictCoarseness_t_bot
  have h1mem :
      (1 : NNReal) ∈ strictCoarsenessWTS.theta .t (equivClass strictCoarsenessRel .s') := by
    rw [hth]; simp
  have hcoe1 : (((1 : NNReal) : ℝ) : EReal) = (1 : EReal) := by norm_cast
  apply le_antisymm
  · rw [← hcoe1]; exact thetaLower_le_coe_of_mem strictCoarsenessWTS h1mem
  · rw [← hcoe1]
    refine (coe_le_thetaLower_iff strictCoarsenessWTS (q := 1)).mpr ⟨⟨1, h1mem⟩, fun r hr ↦ ?_⟩
    rw [hth] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num

private lemma thetaUpper_strictCoarseness_s_bot :
    strictCoarsenessWTS.thetaUpper .s (equivClass strictCoarsenessRel .s') = (3 : EReal) := by
  have hth := theta_strictCoarseness_s_bot
  have h3mem :
      (3 : NNReal) ∈ strictCoarsenessWTS.theta .s (equivClass strictCoarsenessRel .s') := by
    rw [hth]; simp
  have hcoe3 : (((3 : NNReal) : ℝ) : EReal) = (3 : EReal) := by norm_cast
  apply le_antisymm
  · rw [← hcoe3]
    refine (thetaUpper_le_coe_iff strictCoarsenessWTS (q := 3)).mpr ⟨⟨3, h3mem⟩, fun r hr ↦ ?_⟩
    rw [hth] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · rw [← hcoe3]; exact coe_le_thetaUpper_of_mem strictCoarsenessWTS h3mem

private lemma thetaUpper_strictCoarseness_t_bot :
    strictCoarsenessWTS.thetaUpper .t (equivClass strictCoarsenessRel .s') = (3 : EReal) := by
  have hth := theta_strictCoarseness_t_bot
  have h3mem :
      (3 : NNReal) ∈ strictCoarsenessWTS.theta .t (equivClass strictCoarsenessRel .s') := by
    rw [hth]; simp
  have hcoe3 : (((3 : NNReal) : ℝ) : EReal) = (3 : EReal) := by norm_cast
  apply le_antisymm
  · rw [← hcoe3]
    refine (thetaUpper_le_coe_iff strictCoarsenessWTS (q := 3)).mpr ⟨⟨3, h3mem⟩, fun r hr ↦ ?_⟩
    rw [hth] at hr
    rcases hr with rfl | rfl | rfl <;> norm_num
  · rw [← hcoe3]; exact coe_le_thetaUpper_of_mem strictCoarsenessWTS h3mem

private lemma theta_strictCoarseness_top_empty (x u : StrictCoarsenessState)
    (hu : u = .s ∨ u = .t) :
    strictCoarsenessWTS.theta x (equivClass strictCoarsenessRel u) = ∅ := by
  ext r
  simp only [mem_theta_iff, mem_equivClass_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, hy, htr⟩
  rcases htr with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
  · rcases hu with rfl | rfl <;> simp [strictCoarsenessRel] at hy
  · rcases hu with rfl | rfl <;> simp [strictCoarsenessRel] at hy

private lemma theta_strictCoarseness_sink_empty (x u : StrictCoarsenessState)
    (hx : x = .s' ∨ x = .t') :
    strictCoarsenessWTS.theta x (equivClass strictCoarsenessRel u) = ∅ := by
  ext r
  simp only [mem_theta_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨y, -, htr⟩
  rcases htr with ⟨h, -⟩ | ⟨h, -⟩
  all_goals rcases hx with rfl | rfl <;> cases h

private lemma thetaLower_strictCoarseness_eq (u : StrictCoarsenessState) :
    strictCoarsenessWTS.thetaLower .s (equivClass strictCoarsenessRel u) =
      strictCoarsenessWTS.thetaLower .t (equivClass strictCoarsenessRel u) := by
  have hcls : equivClass strictCoarsenessRel .t' = equivClass strictCoarsenessRel .s' := by
    ext x; simp [equivClass, strictCoarsenessRel]
  cases u with
  | s =>
    rw [thetaLower_of_empty _ (theta_strictCoarseness_top_empty .s .s (Or.inl rfl)),
      thetaLower_of_empty _ (theta_strictCoarseness_top_empty .t .s (Or.inl rfl))]
  | t =>
    rw [thetaLower_of_empty _ (theta_strictCoarseness_top_empty .s .t (Or.inr rfl)),
      thetaLower_of_empty _ (theta_strictCoarseness_top_empty .t .t (Or.inr rfl))]
  | s' => rw [thetaLower_strictCoarseness_s_bot, thetaLower_strictCoarseness_t_bot]
  | t' => rw [hcls, thetaLower_strictCoarseness_s_bot, thetaLower_strictCoarseness_t_bot]

private lemma thetaUpper_strictCoarseness_eq (u : StrictCoarsenessState) :
    strictCoarsenessWTS.thetaUpper .s (equivClass strictCoarsenessRel u) =
      strictCoarsenessWTS.thetaUpper .t (equivClass strictCoarsenessRel u) := by
  have hcls : equivClass strictCoarsenessRel .t' = equivClass strictCoarsenessRel .s' := by
    ext x; simp [equivClass, strictCoarsenessRel]
  cases u with
  | s =>
    rw [thetaUpper_of_empty _ (theta_strictCoarseness_top_empty .s .s (Or.inl rfl)),
      thetaUpper_of_empty _ (theta_strictCoarseness_top_empty .t .s (Or.inl rfl))]
  | t =>
    rw [thetaUpper_of_empty _ (theta_strictCoarseness_top_empty .s .t (Or.inr rfl)),
      thetaUpper_of_empty _ (theta_strictCoarseness_top_empty .t .t (Or.inr rfl))]
  | s' => rw [thetaUpper_strictCoarseness_s_bot, thetaUpper_strictCoarseness_t_bot]
  | t' => rw [hcls, thetaUpper_strictCoarseness_s_bot, thetaUpper_strictCoarseness_t_bot]

/-- In `strictCoarsenessWTS`, `s` and `t` are generalized weighted bisimilar (`s ∼ t`). -/
theorem strictCoarseness_generalizedBisimilar :
    strictCoarsenessWTS.GeneralizedBisimilar .s .t := by
  refine ⟨strictCoarsenessRel, ?_, Or.inl ⟨Or.inl rfl, Or.inr rfl⟩⟩
  refine ⟨⟨fun x ↦ by cases x <;> simp [strictCoarsenessRel],
      fun {x y} h ↦ by cases x <;> cases y <;> simp_all [strictCoarsenessRel],
      fun {x y z} h₁ h₂ ↦ by cases x <;> cases y <;> cases z <;> simp_all [strictCoarsenessRel]⟩,
    fun {x y} h ↦ by cases x <;> cases y <;> simp_all [strictCoarsenessRel, strictCoarsenessWTS],
    fun {x y} h u ↦ ?_, fun {x y} h u ↦ ?_⟩
  · cases x <;> cases y
    · rfl
    · simp [strictCoarsenessRel] at h
    · exact thetaLower_strictCoarseness_eq u
    · simp [strictCoarsenessRel] at h
    · simp [strictCoarsenessRel] at h
    · rfl
    · simp [strictCoarsenessRel] at h
    · rw [thetaLower_of_empty _ (theta_strictCoarseness_sink_empty .s' u (Or.inl rfl)),
        thetaLower_of_empty _ (theta_strictCoarseness_sink_empty .t' u (Or.inr rfl))]
    · exact (thetaLower_strictCoarseness_eq u).symm
    · simp [strictCoarsenessRel] at h
    · rfl
    · simp [strictCoarsenessRel] at h
    · simp [strictCoarsenessRel] at h
    · rw [thetaLower_of_empty _ (theta_strictCoarseness_sink_empty .t' u (Or.inr rfl)),
        thetaLower_of_empty _ (theta_strictCoarseness_sink_empty .s' u (Or.inl rfl))]
    · simp [strictCoarsenessRel] at h
    · rfl
  · cases x <;> cases y
    · rfl
    · simp [strictCoarsenessRel] at h
    · exact thetaUpper_strictCoarseness_eq u
    · simp [strictCoarsenessRel] at h
    · simp [strictCoarsenessRel] at h
    · rfl
    · simp [strictCoarsenessRel] at h
    · rw [thetaUpper_of_empty _ (theta_strictCoarseness_sink_empty .s' u (Or.inl rfl)),
        thetaUpper_of_empty _ (theta_strictCoarseness_sink_empty .t' u (Or.inr rfl))]
    · exact (thetaUpper_strictCoarseness_eq u).symm
    · simp [strictCoarsenessRel] at h
    · rfl
    · simp [strictCoarsenessRel] at h
    · simp [strictCoarsenessRel] at h
    · rw [thetaUpper_of_empty _ (theta_strictCoarseness_sink_empty .t' u (Or.inr rfl)),
        thetaUpper_of_empty _ (theta_strictCoarseness_sink_empty .s' u (Or.inl rfl))]
    · simp [strictCoarsenessRel] at h
    · rfl

/-- In `strictCoarsenessWTS`, `s` and `t` are not classically weighted bisimilar (`¬ s ∼_W t`). -/
theorem strictCoarseness_not_weightedBisimilar :
    ¬ strictCoarsenessWTS.WeightedBisimilar .s .t := by
  rintro ⟨R, hR, hst⟩
  have htr : strictCoarsenessWTS.trans .s 2 .s' := Or.inl ⟨rfl, rfl, Or.inr (Or.inl rfl)⟩
  obtain ⟨u', hu', -⟩ := hR.zig hst htr
  rcases hu' with ⟨h, -⟩ | ⟨-, -, h2⟩
  · cases h
  · rcases h2 with h | h <;> norm_num at h

/-- Generalized weighted bisimilarity is strictly coarser than classical weighted bisimilarity:
there exist a WTS and states `s, t` with `s ∼ t` and `¬ s ∼_W t`. -/
theorem exists_generalizedBisimilar_not_weightedBisimilar :
    ∃ (S : Type) (M : WeightedTransitionSystem Bool S) (s t : S),
      M.GeneralizedBisimilar s t ∧ ¬ M.WeightedBisimilar s t :=
  ⟨StrictCoarsenessState, strictCoarsenessWTS, .s, .t,
    strictCoarseness_generalizedBisimilar, strictCoarseness_not_weightedBisimilar⟩

end Examples

end WeightedTransitionSystem

end Papers.arxiv_1703_03346
