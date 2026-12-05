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
public import Papers.arxiv_1710_07160.ThreefoldUniform
public import Papers.arxiv_1710_07160.TwofoldJunction
public import Papers.arxiv_1710_07160.ViscosityHJB
public import Papers.arxiv_1710_07160.ViscosityComparison
public import Papers.arxiv_1710_07160.JunctionViscosity
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Topology.Connected.LocallyConnected
/-!
# Section 4.2: Non-Uniform Threefold Thresholds, Theorem 4.8, and Repaired Theorem 4.10
Formalizes Section 4.2 of Bagagiolo & Maggistro (`arXiv:1710.07160v3`) under standard Lean axioms:
1. Free-weight control (`threefoldNonUnifFreeVal`) & Theorem 4.8 (`\label{limitesogliemobili}`).
2. Pairwise limits (`threefoldPairLimitVal`, `_is_limit`) & 4-triple minimum (`threefoldSpeedVal`).
3. Repaired Theorem 4.10 and Section 4 intended-domain witness.
-/
public section
noncomputable section
open Filter Function MeasureTheory Set
open scoped Topology
namespace Papers.arxiv_1710_07160
private lemma fin3_cases'' (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
private lemma fin3_third {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (m : Fin 3) :
    m = i ∨ m = j ∨ m = k := by revert i j k m; decide
private lemma fin3_sum_perm {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (F : Fin 3 → ℝ) : F 0 + F 1 + F 2 = F i + F j + F k := by
  rcases fin3_cases'' i with rfl | rfl | rfl <;> rcases fin3_cases'' j with rfl | rfl | rfl <;>
    rcases fin3_cases'' k with rfl | rfl | rfl <;>
    first | exact absurd rfl hij | exact absurd rfl hki | exact absurd rfl hkj | ring
private lemma mem_freeBarA_of_A0 {A : Type*} {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    (ha : a ∈ threefoldA0 f) : (a, .all3, threefoldWeight f a) ∈ threefoldFreeBarA f := by
  rw [threefoldFreeBarA_def]
  exact ⟨fun j ↦ ⟨threefoldWeight_nonneg ha j, threefoldWeight_le_one ha j⟩, ha, fun _ ↦ rfl⟩
private lemma exitVal_zero_eq {A : Type*} [TopologicalSpace A] [MeasurableSpace A]
    [OpensMeasurableSpace A] {lam g : ℝ} {f ℓ : ℝ → A → ℝ} (hlam : 0 < lam)
    (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hctrl : IsBranchControllable f)
    (hg : g ≤ stateConstraintValIci lam f ℓ hf 0 0) : exitValIci lam f ℓ hf 0 g 0 = g :=
  exitValIci_at_boundary_eq_of_le_stateConstraint hlam hf hℓ
    (let ⟨a, _, hn, _⟩ := isBranchControllable_iff.mp hctrl; ⟨a, hn⟩) hg
private lemma threeThermostatExtVal_exitValIci_bounds {A : Type*} [TopologicalSpace A]
    [MeasurableSpace A] [OpensMeasurableSpace A] {lam g : ℝ} {ε : Fin 3 → ℝ}
    {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam) (hε : ∀ j, 0 < ε j)
    (hf : ∀ j, IsBranchDynamics (f j)) (hℓ : ∀ j, IsBranchCost (ℓ j))
    (hctrl : ∀ j, IsBranchControllable (f j)) (i : Fin 3)
    (hg : g ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0) {x : ℝ} (hx : 0 ≤ x) :
    let V := threeThermostatExtVal lam ε f ℓ hf i; let E := exitValIci lam (f i) (ℓ i) (hf i) 0 g
    (|V x - E x| ≤ |V 0 - g|) ∧ (∀ {η}, 0 < η → V 0 < g + η → V x < E x + η) ∧
      (∀ {η}, 0 < η → g - η < V 0 → E x - η < V x) := by
  intro V E; have hI : Ici (0 : ℝ) ⊆ Ici (-ε i) := fun _ hz ↦ (neg_lt_zero.mpr (hε i)).le.trans hz
  have hO : Ioi (0 : ℝ) ⊆ Ioi (-ε i) := fun _ hz ↦ (neg_lt_zero.mpr (hε i)).trans hz
  have hEb : IsBoundedOn (Ici 0) V :=
    let ⟨B, hB, h⟩ := isBoundedOn_iff.mp (isBoundedOn_threeThermostatExtVal hlam hε hf hℓ i)
    isBoundedOn_iff.mpr ⟨B, hB, fun z hz ↦ h z (hI hz)⟩
  have hex := isExitViscositySolIci_iff.mp (threeThermostatExtVal_isExitSol hlam hε hf hℓ hctrl i)
  have hEx := isExitViscositySolIci_iff.mp (isExitViscositySolIci_exitValIci (a := 0) (g := g)
    hlam (hf i) (hℓ i) (isControllableAt_zero_iff.mpr (hctrl i)))
  have hVsub : IsViscositySubsolOn lam (branchHamiltonian (f i) (ℓ i)) (Ioi 0) V :=
    let h := (isExitViscositySubsolIci_iff.mp hex.1).2.1.mono_open hO isOpen_Ioi
    isViscositySubsolOn_iff.mpr ⟨h.continuousOn, fun _ hx₀ _ hφ hm ↦ by
      simpa [branchHamiltonian_extendRight0_of_nonneg (f i) (ℓ i) hx₀.le] using
        h.subsol_ineq hx₀ hφ hm⟩
  have hVsup : IsViscositySupersolOn lam (branchHamiltonian (f i) (ℓ i)) (Ioi 0) V :=
    let h := (isExitViscositySupersolIci_iff.mp hex.2).2.1.mono_open hO isOpen_Ioi
    isViscositySupersolOn_iff.mpr ⟨h.continuousOn, fun _ hx₀ _ hφ hm ↦ by
      simpa [branchHamiltonian_extendRight0_of_nonneg (f i) (ℓ i) hx₀.le] using
        h.supersol_ineq hx₀ hφ hm⟩
  have hreg := isRegularHamiltonian1D_branchHamiltonian (hf i) (hℓ i)
  have hVc := (continuousOn_threeThermostatExtVal hlam hε hf hℓ hctrl i).mono hI
  have hEc := continuousOn_exitValIci (a := 0) (g := g) hlam (hf i) (hℓ i)
    (isControllableAt_zero_iff.mpr (hctrl i))
  have hEb' := isBoundedOn_exitValIci (a := 0) (g := g) hlam (hf i) (hℓ i)
  have hbd : E 0 = g := exitVal_zero_eq hlam (hf i) (hℓ i) (hctrl i) hg
  have ha : |V x - E x| ≤ |V 0 - g| := hbd ▸ abs_sub_le_abs_sub_Ici hlam hreg hVc hEc hEb hEb'
    (isViscositySolOn_iff.mpr ⟨hVsub, hVsup⟩) (isViscositySolOn_iff.mpr
      ⟨(isExitViscositySubsolIci_iff.mp hEx.1).2.1, (isExitViscositySupersolIci_iff.mp hEx.2).2.1⟩)
    x hx
  exact ⟨ha, fun hη h0 ↦ (le_total (V 0) g).elim (fun h ↦ lt_of_le_of_lt (comparison_Ici_of_le hlam
    hreg hVc hEc hEb hEb' hVsub (isExitViscositySupersolIci_iff.mp hEx.2).2.1 (h.trans_eq hbd.symm)
    x hx) (by linarith)) (fun h ↦ by rw [abs_of_nonneg (sub_nonneg.mpr h)] at ha; linarith
      [(abs_le.mp ha).2]), fun hη h0 ↦ (le_total g (V 0)).elim (fun h ↦ lt_of_lt_of_le (by linarith)
    (comparison_Ici_of_le hlam hreg hEc hVc hEb' hEb (isExitViscositySubsolIci_iff.mp hEx.1).2.1
      hVsup (hbd.trans_le h) x hx))
    (fun h ↦ by rw [abs_of_nonpos (sub_nonpos.mpr h)] at ha; linarith [(abs_le.mp ha).1])⟩
/-! ### Section 1: Free-Weight Non-Uniform Junction Control Problem and Theorem 4.8 -/
section NonUnifFreeControl
variable {A : Type*}
/-- Control alphabet `\overline{A} ⊔ \widetilde{A}` at the non-uniform threefold junction. -/
inductive ThreefoldNonUnifControl (A : Type*)
  | stay (a : Fin 3 → A) (σ : ThreefoldNonUnifMode) (μ : Fin 3 → ℝ) : ThreefoldNonUnifControl A
  | enter (a : A) (i : Fin 3) : ThreefoldNonUnifControl A
/-- Equivalence identifying `ThreefoldNonUnifControl A` with a sum type. -/
def ThreefoldNonUnifControl.equivSum (A : Type*) :
    ThreefoldNonUnifControl A ≃ ((Fin 3 → A) × Fin 4 × (Fin 3 → ℝ)) ⊕ (A × Fin 3) where
  toFun | .stay a .pair01 μ => .inl (a, 0, μ) | .stay a .pair02 μ => .inl (a, 1, μ)
        | .stay a .pair12 μ => .inl (a, 2, μ) | .stay a .all3 μ => .inl (a, 3, μ)
        | .enter a i => .inr (a, i)
  invFun | .inl (a, 0, μ) => .stay a .pair01 μ | .inl (a, 1, μ) => .stay a .pair02 μ
         | .inl (a, 2, μ) => .stay a .pair12 μ | .inl (a, 3, μ) => .stay a .all3 μ
         | .inr p => .enter p.1 p.2
  left_inv c := by cases c with | stay a σ μ => cases σ <;> rfl | enter a i => rfl
  right_inv s := by rcases s with ⟨a, k, μ⟩ | ⟨a, i⟩; (· fin_cases k <;> rfl); (· rfl)
/-- Measurable space on `ThreefoldNonUnifControl A` induced by its sum encoding. -/
instance instMeasurableSpaceThreefoldNonUnifControl [MeasurableSpace A] :
    MeasurableSpace (ThreefoldNonUnifControl A) :=
  MeasurableSpace.comap (ThreefoldNonUnifControl.equivSum A) inferInstance
variable (f ℓ : Fin 3 → ℝ → A → ℝ)
/-- Admissibility of a non-uniform junction control in `\overline{A} ∪ \widetilde{A}`. -/
def IsAdmissibleNonUnifControl : ThreefoldNonUnifControl A → Prop
  | .stay a σ μ => (a, σ, μ) ∈ threefoldFreeBarA f | .enter a i => (a, i) ∈ ThreefoldTildeA f
@[simp, grind =] theorem isAdmissibleNonUnifControl_stay (a : Fin 3 → A) (σ : ThreefoldNonUnifMode)
    (μ : Fin 3 → ℝ) : IsAdmissibleNonUnifControl f (.stay a σ μ) ↔
      (a, σ, μ) ∈ threefoldFreeBarA f := by rw [IsAdmissibleNonUnifControl]
@[simp, grind =] theorem isAdmissibleNonUnifControl_enter (a : A) (i : Fin 3) :
    IsAdmissibleNonUnifControl f (.enter a i) ↔ 0 ≤ f i 0 a := by
  rw [IsAdmissibleNonUnifControl, mem_threefoldTildeA_iff]
/-- Non-uniform junction dynamics: `0` on `\overline{A}` and `f i 0 a` on `\widetilde{A}`. -/
def threefoldNonUnifDynamics : ThreefoldNonUnifControl A → ℝ
  | .stay _ _ _ => 0 | .enter a i => f i 0 a
@[simp, grind =] theorem threefoldNonUnifDynamics_stay (a : Fin 3 → A) (σ : ThreefoldNonUnifMode)
    (μ : Fin 3 → ℝ) : threefoldNonUnifDynamics f (.stay a σ μ) = 0 := by
  rw [threefoldNonUnifDynamics]
@[simp, grind =] theorem threefoldNonUnifDynamics_enter (a : A) (i : Fin 3) :
    threefoldNonUnifDynamics f (.enter a i) = f i 0 a := by rw [threefoldNonUnifDynamics]
/-- Non-uniform junction running cost on `\overline{A}` and `\widetilde{A}`. -/
def threefoldNonUnifCost : ThreefoldNonUnifControl A → ℝ
  | .stay a _ μ => ∑ i : Fin 3, μ i * ℓ i 0 (a i) | .enter a i => ℓ i 0 a
@[simp, grind =] theorem threefoldNonUnifCost_stay (a : Fin 3 → A) (σ : ThreefoldNonUnifMode)
    (μ : Fin 3 → ℝ) : threefoldNonUnifCost ℓ (.stay a σ μ) = ∑ i : Fin 3, μ i * ℓ i 0 (a i) := by
  rw [threefoldNonUnifCost]
@[simp, grind =] theorem threefoldNonUnifCost_enter (a : A) (i : Fin 3) :
    threefoldNonUnifCost ℓ (.enter a i) = ℓ i 0 a := by rw [threefoldNonUnifCost]
/-- Running cost along a `ThreeStar` trajectory under non-uniform junction controls. -/
def threefoldNonUnifTrajCost (y : ℝ → ThreeStar) (α_b : ℝ → A)
    (α_j : ℝ → ThreefoldNonUnifControl A) (t : ℝ) : ℝ :=
  if 0 < (y t).1 0 then ℓ 0 ((y t).1 0) (α_b t) else if 0 < (y t).1 1 then ℓ 1 ((y t).1 1) (α_b t)
  else if 0 < (y t).1 2 then ℓ 2 ((y t).1 2) (α_b t) else threefoldNonUnifCost ℓ (α_j t)
theorem threefoldNonUnifTrajCost_def (y : ℝ → ThreeStar) (α_b : ℝ → A)
    (α_j : ℝ → ThreefoldNonUnifControl A) (t : ℝ) : threefoldNonUnifTrajCost ℓ y α_b α_j t =
    if 0 < (y t).1 0 then ℓ 0 ((y t).1 0) (α_b t) else if 0 < (y t).1 1 then ℓ 1 ((y t).1 1) (α_b t)
    else if 0 < (y t).1 2 then ℓ 2 ((y t).1 2) (α_b t) else threefoldNonUnifCost ℓ (α_j t) := by
  rw [threefoldNonUnifTrajCost]
private lemma nonUnifTrajCost_of_pos (y : ℝ → ThreeStar) (α_b : ℝ → A)
    (α_j : ℝ → ThreefoldNonUnifControl A) {t : ℝ} {i : Fin 3} (hi : 0 < (y t).1 i) :
    threefoldNonUnifTrajCost ℓ y α_b α_j t = ℓ i ((y t).1 i) (α_b t) := by
  rw [threefoldNonUnifTrajCost_def]
  have hne := fun j (hji : j ≠ i) ↦ ((y t).2.2 i j hji.symm).resolve_left hi.ne'
  rcases fin3_cases'' i with rfl | rfl | rfl <;> simp [hne, hi]
private lemma nonUnifTrajCost_of_jp (y : ℝ → ThreeStar) (α_b : ℝ → A)
    (α_j : ℝ → ThreefoldNonUnifControl A) {t : ℝ} (ht : y t = junctionPt) :
    threefoldNonUnifTrajCost ℓ y α_b α_j t = threefoldNonUnifCost ℓ (α_j t) := by
  rw [threefoldNonUnifTrajCost_def, ht]; simp
/-- Admissibility of a continuous `ThreeStar` trajectory starting at `p₀` under non-uniform
junction controls `(α_branch, α_junc)` in `\overline{A} ∪ \widetilde{A}`. -/
def IsAdmissibleNonUnifTraj (p₀ : ThreeStar) (α_branch : ℝ → A)
    (α_junc : ℝ → ThreefoldNonUnifControl A) (y : ℝ → ThreeStar) : Prop :=
  Continuous y ∧ y 0 = p₀ ∧ (∀ t ≥ 0, y t = junctionPt → IsAdmissibleNonUnifControl f (α_junc t)) ∧
  (∀ᵐ t ∂volume.restrict {t : ℝ | 0 ≤ t ∧ y t = junctionPt},
    threefoldNonUnifDynamics f (α_junc t) = 0) ∧
  (∀ (i : Fin 3) (a b : ℝ), 0 ≤ a → a ≤ b → (∀ t ∈ Set.Ioo a b, 0 < (y t).1 i) →
    ∀ t ∈ Set.Icc a b, (y t).1 i = (y a).1 i + ∫ s in a..t, f i ((y s).1 i) (α_branch s))
/-- Free-weight non-uniform junction value function `V^*(p₀)` on `ThreeStar` over
`\overline{A} ∪ \widetilde{A}` (`\label{funzionevaloresogliemobili}`, `\label{defVstarinzero}`). -/
def threefoldNonUnifFreeVal [MeasurableSpace A] (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (p₀ : ThreeStar) : ℝ := sInf {J : ℝ | ∃ (α_branch : ℝ → A)
      (α_junc : ℝ → ThreefoldNonUnifControl A) (y : ℝ → ThreeStar), Measurable α_branch ∧
      Measurable α_junc ∧ IsAdmissibleNonUnifTraj f p₀ α_branch α_junc y ∧
      J = discountedCost lam (threefoldNonUnifTrajCost ℓ y α_branch α_junc)}
theorem threefoldNonUnifFreeVal_def [MeasurableSpace A] (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ)
    (p₀ : ThreeStar) : threefoldNonUnifFreeVal lam f ℓ p₀ = sInf {J : ℝ |
      ∃ (α_branch : ℝ → A) (α_junc : ℝ → ThreefoldNonUnifControl A) (y : ℝ → ThreeStar),
        Measurable α_branch ∧ Measurable α_junc ∧ IsAdmissibleNonUnifTraj f p₀ α_branch α_junc y ∧
        J = discountedCost lam (threefoldNonUnifTrajCost ℓ y α_branch α_junc)} := by
  rw [threefoldNonUnifFreeVal]
private lemma isAdmissibleNonUnifTraj_stay {f : Fin 3 → ℝ → A → ℝ} {a : Fin 3 → A}
    {σ : ThreefoldNonUnifMode} {μ : Fin 3 → ℝ} (h : (a, σ, μ) ∈ threefoldFreeBarA f) :
    IsAdmissibleNonUnifTraj f junctionPt (fun _ ↦ a 0) (fun _ ↦ .stay a σ μ) (fun _ ↦ junctionPt) :=
  ⟨continuous_const, rfl, fun _ _ _ ↦ (isAdmissibleNonUnifControl_stay f a σ μ).mpr h,
   Eventually.of_forall fun _ ↦ threefoldNonUnifDynamics_stay f a σ μ,
   fun _ a' b' _ hab hpos _ ht ↦ (eq_or_lt_of_le hab).elim
     (fun heq ↦ by subst heq; rw [le_antisymm ht.2 ht.1]; simp)
     (fun hlt ↦ by have h' := hpos ((a' + b') / 2) ⟨by linarith, by linarith⟩; simp at h')⟩
end NonUnifFreeControl
section NonUnifFreeCharacterization
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
variable {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ}
private abbrev min3Sc (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (hf : ∀ m, IsBranchDynamics (f m)) : ℝ :=
  min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0) (min (stateConstraintValIci lam (f 1)
    (ℓ 1) (hf 1) 0 0) (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))
private lemma min3_sc_le (hf : ∀ m, IsBranchDynamics (f m)) (m : Fin 3) :
    min3Sc lam f ℓ hf ≤ stateConstraintValIci lam (f m) (ℓ m) (hf m) 0 0 := by
  rcases fin3_cases'' m with rfl | rfl | rfl <;> grind
private abbrev freeG0 (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (hf : ∀ i, IsBranchDynamics (f i)) : ℝ :=
  min (threefoldNonUnifFreeU0 lam f ℓ) (min3Sc lam f ℓ hf)
private lemma freeG0_le_sc (hf : ∀ i, IsBranchDynamics (f i)) (i : Fin 3) :
    freeG0 lam f ℓ hf ≤ stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0 :=
  (min_le_right _ _).trans (min3_sc_le hf i)
private lemma max3_ge {Mℓ : Fin 3 → ℝ} (i : Fin 3) : Mℓ i ≤ max (Mℓ 0) (max (Mℓ 1) (Mℓ 2)) := by
  rcases fin3_cases'' i with rfl | rfl | rfl <;> grind
omit [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma nonUnifTrajCost_bounds (hℓ : ∀ i, IsBranchCost (ℓ i)) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i x a, ℓ i x a ≤ M) {y : ℝ → ThreeStar} {α_b : ℝ → A}
    {α_j : ℝ → ThreefoldNonUnifControl A}
    (hj : ∀ t ≥ 0, y t = junctionPt → IsAdmissibleNonUnifControl f (α_j t)) {t : ℝ} (ht : 0 ≤ t) :
    let c := threefoldNonUnifTrajCost ℓ y α_b α_j t; 0 ≤ c ∧ c ≤ 3 * M := by
  dsimp only; rw [threefoldNonUnifTrajCost_def]; split_ifs
  · exact ⟨(hℓ 0).nonneg _ _, by linarith [hM 0 ((y t).1 0) (α_b t)]⟩
  · exact ⟨(hℓ 1).nonneg _ _, by linarith [hM 1 ((y t).1 1) (α_b t)]⟩
  · exact ⟨(hℓ 2).nonneg _ _, by linarith [hM 2 ((y t).1 2) (α_b t)]⟩
  · have hc := hj t ht (eq_junctionPt_iff_coord_eq_zero.mpr (by
      rw [coord_def]; linarith [(y t).2.1 0, (y t).2.1 1, (y t).2.1 2]))
    cases h : α_j t with
    | stay a σ μ =>
      rw [h, isAdmissibleNonUnifControl_stay, threefoldFreeBarA_def] at hc
      have htm := fun i ↦ (mul_le_mul_of_nonneg_left (hM i 0 (a i)) (hc.1 i).1).trans
        (mul_le_of_le_one_left hM0 (hc.1 i).2)
      exact ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (hc.1 i).1 ((hℓ i).nonneg 0 (a i)), by
        rw [threefoldNonUnifCost_stay, Fin.sum_univ_three]; linarith [htm 0, htm 1, htm 2]⟩
    | enter a i =>
      rw [threefoldNonUnifCost_enter]; exact ⟨(hℓ i).nonneg 0 a, by linarith [hM i 0 a]⟩
private lemma integrableOn_exp_nonUnifTrajCost (hlam : 0 < lam) (hℓ : ∀ i, IsBranchCost (ℓ i))
    {p₀ : ThreeStar} {α_b : ℝ → A} {α_j : ℝ → ThreefoldNonUnifControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_b) (hα_j : Measurable α_j) (ha : IsAdmissibleNonUnifTraj f p₀ α_b α_j y) :
    IntegrableOn (fun t ↦ (-lam * t).exp * threefoldNonUnifTrajCost ℓ y α_b α_j t) (Ioi 0) := by
  choose Mℓ hMℓ0 hMℓ using fun i ↦ (hℓ i).exists_bound; set M := max (Mℓ 0) (max (Mℓ 1) (Mℓ 2))
  have hmc : Measurable (threefoldNonUnifCost ℓ) :=
    (show threefoldNonUnifCost ℓ = (Sum.elim (fun z : (Fin 3 → A) × Fin 4 × (Fin 3 → ℝ) ↦
          ∑ i : Fin 3, z.2.2 i * ℓ i 0 (z.1 i)) (fun p : A × Fin 3 ↦ ℓ p.2 0 p.1)) ∘
        ThreefoldNonUnifControl.equivSum A by
      ext c; cases c with | stay a σ μ => cases σ <;> rfl | enter a i => rfl).symm ▸
    (Measurable.sumElim (Finset.measurable_sum Finset.univ fun j _ ↦
      ((measurable_pi_apply j).comp (measurable_snd.comp measurable_snd)).mul
        (((hℓ j).continuous_right 0).measurable.comp ((measurable_pi_apply j).comp measurable_fst)))
      (measurable_from_prod_countable_left (f := fun p : A × Fin 3 ↦ ℓ p.2 0 p.1)
        fun i ↦ ((hℓ i).continuous_right 0).measurable)).comp (comap_measurable _)
  have hyi := fun i : Fin 3 ↦ ((continuous_apply i).comp continuous_subtype_val).comp ha.1
  have hm : Measurable (threefoldNonUnifTrajCost ℓ y α_b α_j) :=
    (funext (threefoldNonUnifTrajCost_def ℓ y α_b α_j)).symm ▸
    let hs := fun i : Fin 3 ↦ ((isOpen_Ioi (a := (0 : ℝ))).preimage (hyi i)).measurableSet
    let hℓm := fun i ↦ (hℓ i).continuous_uncurry.measurable.comp ((hyi i).measurable.prodMk hα_b)
    Measurable.ite (hs 0) (hℓm 0) (Measurable.ite (hs 1) (hℓm 1)
      (Measurable.ite (hs 2) (hℓm 2) (hmc.comp hα_j)))
  exact integrableOn_exp_neg_mul_of_bdd (M := 3 * M) hlam hm.aestronglyMeasurable fun t ht ↦
    let hb := nonUnifTrajCost_bounds (α_b := α_b) hℓ ((hMℓ0 0).trans (max3_ge 0))
      (fun i x a ↦ (hMℓ i x a).trans (max3_ge i)) ha.2.2.1 ht.le
    (abs_of_nonneg hb.1).trans_le hb.2
omit [OpensMeasurableSpace A] in
private lemma threefoldNonUnifFreeVal_le_of_admissible (hℓ : ∀ i, IsBranchCost (ℓ i))
    {p₀ : ThreeStar} {α_b : ℝ → A} {α_j : ℝ → ThreefoldNonUnifControl A} {y : ℝ → ThreeStar}
    (hα_b : Measurable α_b) (hα_j : Measurable α_j) (ha : IsAdmissibleNonUnifTraj f p₀ α_b α_j y) :
    threefoldNonUnifFreeVal lam f ℓ p₀ ≤
      discountedCost lam (threefoldNonUnifTrajCost ℓ y α_b α_j) := by
  choose Mℓ hMℓ0 hMℓ using fun i ↦ (hℓ i).exists_bound
  exact threefoldNonUnifFreeVal_def lam f ℓ p₀ ▸ csInf_le ⟨0, fun _ ⟨_, _, _, _, _, h', h⟩ ↦
    h ▸ discountedCost_nonneg fun _ ht ↦
      (nonUnifTrajCost_bounds (M := max (Mℓ 0) (max (Mℓ 1) (Mℓ 2))) hℓ
        ((hMℓ0 0).trans (max3_ge 0)) (fun i x a ↦ (hMℓ i x a).trans (max3_ge i))
        h'.2.2.1 ht.le).1⟩ ⟨α_b, α_j, y, hα_b, hα_j, ha, rfl⟩
private lemma branchTraj_eq_add_sub {f : ℝ → A → ℝ} (hf : IsBranchDynamics f)
    {α : ℝ → A} (hα : Measurable α) (x₀ : ℝ) {a t : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    branchTraj f hf α hα x₀ t =
      branchTraj f hf α hα x₀ a + ∫ s in a..t, f (branchTraj f hf α hα x₀ s) (α s) := by
  have hint := fun {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) ↦
    (((isCaratheodoryLipschitzOn_control hf hα hf.abs_sub_le_lip (hu.trans huv)).integrableOn_comp
      (continuous_branchTraj hf hα x₀).continuousOn).mono_set
        (uIcc_of_le huv ▸ Icc_subset_Icc_left hu)).intervalIntegrable
  linarith [branchTraj_eq_add_intervalIntegral hf hα x₀ ha,
    branchTraj_eq_add_intervalIntegral hf hα x₀ (ha.trans hat),
    intervalIntegral.integral_add_adjacent_intervals (hint le_rfl ha) (hint ha hat)]
private lemma isAdmissibleNonUnifTraj_of_branchTraj (hf : ∀ i, IsBranchDynamics (f i))
    (hctrl : ∀ i, IsBranchControllable (f i)) {i : Fin 3} {x₀ : ℝ} {α : ℝ → A} (hα : Measurable α)
    (hstay : ∀ t ≥ 0, 0 ≤ branchTraj (f i) (hf i) α hα x₀ t) :
    ∃ (α_j : ℝ → ThreefoldNonUnifControl A), Measurable α_j ∧
      IsAdmissibleNonUnifTraj f (branchPt i x₀) α α_j
        (fun t ↦ branchPt i (branchTraj (f i) (hf i) α hα x₀ t)) ∧
      (∀ᵐ t ∂volume.restrict (Ioi 0),
        threefoldNonUnifTrajCost ℓ (fun s ↦ branchPt i (branchTraj (f i) (hf i) α hα x₀ s))
          α α_j t = ℓ i (branchTraj (f i) (hf i) α hα x₀ t) (α t)) := by
  rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩
  let z := branchTraj (f i) (hf i) α hα x₀; let y := fun t ↦ branchPt i (z t)
  let α_j : ℝ → ThreefoldNonUnifControl A := fun t ↦
    if 0 ≤ f i 0 (α t) then .enter (α t) i else .stay a₀ .all3 (threefoldWeight f a₀)
  have hy_c : Continuous y := (continuous_branchPt i).comp (continuous_branchTraj (hf i) hα x₀)
  have hae_d : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), HasDerivAt z (f i (z t) (α t)) t :=
    (ae_restrict_iff' measurableSet_Ioi).mpr <| (ae_all_iff.mpr fun N : ℕ ↦
      (ae_restrict_iff' measurableSet_Icc).mp
        ((ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral (x := z)
          (Nat.cast_nonneg N) ((isCaratheodoryLipschitzOn_control (hf i) hα (hf i).abs_sub_le_lip
            (Nat.cast_nonneg N)).integrableOn_comp
            (continuous_branchTraj (hf i) hα x₀).continuousOn)).mpr fun t ht ↦ by
          simpa [z, branchTraj_zero] using branchTraj_eq_add_intervalIntegral (hf i) hα x₀ ht.1).2)
      |>.mono fun t hN ht ↦ hN ⌈t⌉₊ ⟨ht.le, Nat.le_ceil t⟩
  have hz0 : ∀ t > 0, z t = 0 → HasDerivAt z (f i (z t) (α t)) t → f i 0 (α t) = 0 :=
    fun t ht hzt hd ↦ hzt ▸ IsLocalMin.hasDerivAt_eq_zero (Filter.mem_of_superset (Ioi_mem_nhds ht)
      fun s hs ↦ hzt.symm ▸ hstay s hs.le) hd
  have hyi : ∀ s ≥ 0, (y s).1 i = z s := fun s hs ↦ by
    dsimp only [y]; rw [branchPt_val_same, max_eq_left (hstay s hs)]
  refine ⟨α_j, Measurable.ite
    (isClosed_Ici.measurableSet.preimage (((hf i).continuous_right 0).measurable.comp hα))
    (Measurable.comp (fun _ ⟨_, ht, h⟩ ↦ h ▸ (measurable_inr.comp
      (measurable_id.prodMk measurable_const)) ht :
      Measurable fun a : A ↦ ThreefoldNonUnifControl.enter a i) hα) measurable_const,
    ⟨hy_c, by dsimp only [y, z]; rw [branchTraj_zero], fun t _ _ ↦ by
      dsimp only [α_j]; split_ifs with h
      · exact (isAdmissibleNonUnifControl_enter f (α t) i).mpr h
      · exact (isAdmissibleNonUnifControl_stay f _ _ _).mpr (mem_freeBarA_of_A0 ha₀), ?_, ?_⟩, ?_⟩
  · rw [Measure.restrict_congr_set (t := Ioi 0 ∩ {t : ℝ | 0 ≤ t ∧ y t = junctionPt})
      (ae_eq_set.mpr ⟨measure_mono_null (t := {0}) (fun t h ↦ by
        by_contra hne; exact h.2 ⟨lt_of_le_of_ne h.1.1 (Ne.symm hne), h.1⟩) (measure_singleton 0),
        measure_mono_null (t := ∅) (fun _ h ↦ h.2 h.1.2) measure_empty⟩)]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset inter_subset_left hae_d,
      ae_restrict_mem (measurableSet_Ioi.inter (measurableSet_Ici.inter
        (isClosed_singleton.preimage hy_c).measurableSet))] with t hd ht
    have hf0 := hz0 t ht.1
      (by simpa [hyi t ht.1.le] using congrArg (fun p : ThreeStar ↦ p.1 i) ht.2.2) hd
    dsimp only [α_j]; simp only [hf0.ge, ↓reduceIte, threefoldNonUnifDynamics_enter]; exact hf0
  · intro j a b ha hab hpos t ht; rcases eq_or_lt_of_le hab with rfl | hlt
    · rw [le_antisymm ht.2 ht.1]; simp
    · obtain rfl : j = i := by
        by_contra hne; have h := hpos ((a + b) / 2) ⟨by linarith, by linarith⟩
        dsimp only [y] at h; rw [branchPt_val_of_ne hne] at h; linarith
      rw [hyi t (ha.trans ht.1), hyi a ha, intervalIntegral.integral_congr
        (g := fun s ↦ f j (z s) (α s)) fun s hs ↦ by
          rw [uIcc_of_le ht.1] at hs; rw [hyi s (ha.trans hs.1)]]
      exact branchTraj_eq_add_sub (hf j) hα x₀ ha ht.1
  · filter_upwards [hae_d, ae_restrict_mem measurableSet_Ioi] with t hd (ht : 0 < t)
    rcases eq_or_lt_of_le (show 0 ≤ z t from hstay t ht.le) with hzt | hzt
    · have hf0 := hz0 t ht hzt.symm hd
      rw [nonUnifTrajCost_of_jp ℓ y α α_j (by dsimp only [y]; rw [hzt.symm, branchPt_zero])]
      dsimp only [α_j]; simp only [hf0.ge, ↓reduceIte, threefoldNonUnifCost_enter]
      change ℓ i 0 (α t) = ℓ i (z t) (α t); rw [← hzt]
    · rw [nonUnifTrajCost_of_pos ℓ y α α_j (hyi t ht.le ▸ hzt), hyi t ht.le]
private lemma threefoldNonUnifFreeVal_le_sc (hf : ∀ i, IsBranchDynamics (f i))
    (hℓ : ∀ i, IsBranchCost (ℓ i)) (hctrl : ∀ i, IsBranchControllable (f i)) (i : Fin 3) {x₀ : ℝ}
    (hx₀ : 0 ≤ x₀) : threefoldNonUnifFreeVal lam f ℓ (branchPt i x₀) ≤
      stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 x₀ := by
  rcases isBranchControllable_iff.mp (hctrl i) with ⟨_, a_pos, _, hpos⟩
  exact stateConstraintValIci_def lam (f i) (ℓ i) (hf i) 0 x₀ ▸ le_csInf ⟨_, fun _ ↦ a_pos,
    measurable_const, firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_nonneg_control (hf i)
      measurable_const (fun _ _ ↦ hpos.le) hx₀), rfl⟩ fun _ ⟨α, hα, hstay, h⟩ ↦ h ▸ by
    rcases isAdmissibleNonUnifTraj_of_branchTraj (ℓ := ℓ) hf hctrl hα hstay with ⟨α_j, hα_j, ha, he⟩
    exact (threefoldNonUnifFreeVal_le_of_admissible (lam := lam) hℓ hα hα_j ha).trans_eq <| by
      rw [discountedCost_def, discountedCost_def]
      exact integral_congr_ae (he.mono fun t ht ↦ congrArg (Real.exp (-lam * t) * ·) ht)
private lemma preconnected_stays_on_branch' {y : ℝ → ThreeStar} (hy : Continuous y) {C : Set ℝ}
    (hC : IsPreconnected C) (hne : ∀ t ∈ C, y t ≠ junctionPt) {t₀ : ℝ} (ht₀ : t₀ ∈ C)
    {i₀ : Fin 3} (hi₀ : 0 < (y t₀).1 i₀) : ∀ t ∈ C, 0 < (y t).1 i₀ := by
  have hO := fun j : Fin 3 ↦ (isOpen_Ioi (a := (0 : ℝ))).preimage
    (((continuous_apply j).comp continuous_subtype_val).comp hy)
  refine hC.subset_left_of_subset_union (hO i₀)
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ : j ≠ i₀ ↦ hO j)
    (disjoint_left.mpr fun s hsU hsV ↦ let ⟨j, hji, hsj⟩ := mem_iUnion₂.mp hsV
      ((y s).2.2 i₀ j hji.symm).elim (fun h ↦ by linarith [show 0 < (y s).1 i₀ from hsU])
        fun h ↦ by linarith [show 0 < (y s).1 j from hsj])
    (fun t ht ↦ (lt_or_ge 0 ((y t).1 i₀)).elim Or.inl fun h0 ↦ Or.inr <| by
      by_contra hnot; have hc := lt_of_le_of_ne (coord_nonneg (y t))
        (Ne.symm (mt eq_junctionPt_iff_coord_eq_zero.mpr (hne t ht)))
      have hall : ∀ j : Fin 3, (y t).1 j = 0 := fun j ↦ if hji : j = i₀ then
        hji ▸ le_antisymm h0 ((y t).2.1 i₀) else le_antisymm (not_lt.mp fun hj ↦
          hnot (mem_iUnion₂.mpr ⟨j, hji, hj⟩)) ((y t).2.1 j)
      rw [coord_def] at hc; linarith [hall 0, hall 1, hall 2]) ⟨t₀, ht₀, hi₀⟩
private lemma open_component_interval_cases' {U : Set ℝ} (hU : IsOpen U) (hU_sub : U ⊆ Ioi 0)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) : let C := connectedComponentIn U t₀
    (∃ a b : ℝ, 0 ≤ a ∧ a < b ∧ a ∉ U ∧ b ∉ U ∧ C = Ioo a b) ∨
      (∃ a : ℝ, 0 ≤ a ∧ a ∉ U ∧ C = Ioi a) := by
  intro C; have hCs := connectedComponentIn_subset U t₀
  have hCn : C.Nonempty := ⟨t₀, mem_connectedComponentIn ht₀⟩
  have hCb : BddBelow C := ⟨0, fun _ hx ↦ (hU_sub (hCs hx)).le⟩
  set a := sInf C; have ha0 : 0 ≤ a := le_csInf hCn fun _ hx ↦ (hU_sub (hCs hx)).le
  have hbs : ∀ {c δ x : ℝ}, Metric.ball c δ ⊆ U → x ∈ C → x ∈ Metric.ball c δ →
      Metric.ball c δ ⊆ C := fun {c δ _} hb hxC hxb ↦ by
    dsimp only [C]; rw [connectedComponentIn_eq hxC]
    exact (convex_ball c δ).isPreconnected.subset_connectedComponentIn hxb hb
  have haU : a ∉ U := fun h ↦ let ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU a h
    let ⟨x, hxC, hxl⟩ := exists_lt_of_csInf_lt hCn (by linarith : a < a + δ)
    by linarith [csInf_le hCb (hbs hb hxC ((Real.ball_eq_Ioo a δ).symm ▸
      ⟨by linarith [csInf_le hCb hxC], hxl⟩) ((Real.ball_eq_Ioo a δ).symm ▸
      ⟨by linarith, by linarith⟩ : a - δ / 2 ∈ Metric.ball a δ))]
  have hgt : ∀ x ∈ C, a < x := fun _ hx ↦
    lt_of_le_of_ne (csInf_le hCb hx) fun h ↦ haU (hCs (h ▸ hx))
  by_cases hba : BddAbove C
  · left; set b := sSup C
    have hbU : b ∉ U := fun h ↦ let ⟨δ, hδ, hb⟩ := Metric.isOpen_iff.mp hU b h
      let ⟨x, hxC, hxg⟩ := exists_lt_of_lt_csSup hCn (by linarith : b - δ < b)
      by linarith [le_csSup hba (hbs hb hxC ((Real.ball_eq_Ioo b δ).symm ▸
        ⟨hxg, by linarith [le_csSup hba hxC]⟩) ((Real.ball_eq_Ioo b δ).symm ▸
        ⟨by linarith, by linarith⟩ : b + δ / 2 ∈ Metric.ball b δ))]
    exact ⟨a, b, ha0, (hgt t₀ (mem_connectedComponentIn ht₀)).trans_le
      (le_csSup hba (mem_connectedComponentIn ht₀)), haU, hbU, Subset.antisymm
      (fun _ hx ↦ ⟨hgt _ hx, lt_of_le_of_ne (le_csSup hba hx) fun h ↦ hbU (hCs (h ▸ hx))⟩)
      fun _ hx ↦ let ⟨_, h1, hx1⟩ := exists_lt_of_csInf_lt hCn hx.1
        let ⟨_, h2, hx2⟩ := exists_lt_of_lt_csSup hCn hx.2
        isPreconnected_connectedComponentIn.ordConnected.out h1 h2 ⟨hx1.le, hx2.le⟩⟩
  · right; exact ⟨a, ha0, haU, Subset.antisymm hgt fun x hx ↦
      let ⟨_, h1, hx1⟩ := exists_lt_of_csInf_lt hCn hx
      let ⟨_, hy⟩ := not_forall.mp fun h ↦ hba ⟨x, h⟩
      let ⟨hyC, hxy⟩ := not_imp.mp hy
      isPreconnected_connectedComponentIn.ordConnected.out h1 hyC ⟨hx1.le, (lt_of_not_ge hxy).le⟩⟩
private lemma integral_le_of_open_components' {U : Set ℝ} {g₁ g₂ : ℝ → ℝ} (hU : IsOpen U)
    (hg₁ : IntegrableOn g₁ U) (hg₂ : IntegrableOn g₂ U)
    (hcomp : ∀ t₀ ∈ U, (∫ t in connectedComponentIn U t₀, g₁ t) ≤
      ∫ t in connectedComponentIn U t₀, g₂ t) : (∫ t in U, g₁ t) ≤ ∫ t in U, g₂ t := by
  let 𝒞 : Set (Set ℝ) := connectedComponentIn U '' U
  have hpd : 𝒞.PairwiseDisjoint id := fun _ ⟨_, _, h1⟩ _ ⟨_, _, h2⟩ hne ↦ disjoint_left.mpr
    fun _ hz1 hz2 ↦ hne (h1.symm.trans ((connectedComponentIn_eq (h1 ▸ hz1)).trans
      (connectedComponentIn_eq (h2 ▸ hz2)).symm) |>.trans h2)
  have : Countable 𝒞 := Set.countable_coe_iff.mpr <| hpd.countable_of_isOpen
    (fun _ ⟨_, _, h⟩ ↦ h ▸ hU.connectedComponentIn)
    fun _ ⟨x, hx, h⟩ ↦ ⟨x, h ▸ mem_connectedComponentIn hx⟩
  have hUeq : (⋃ C : 𝒞, (C : Set ℝ)) = U := Subset.antisymm
    (iUnion_subset fun ⟨_, _, _, h⟩ ↦ h ▸ connectedComponentIn_subset U _)
    fun x hx ↦ mem_iUnion.mpr ⟨⟨_, x, hx, rfl⟩, mem_connectedComponentIn hx⟩
  have hs := fun {g : ℝ → ℝ} (hg : IntegrableOn g U) ↦ hUeq ▸ hasSum_integral_iUnion
    (fun C : 𝒞 ↦ let ⟨_, _, h⟩ := C.2; h ▸ hU.connectedComponentIn.measurableSet)
    (fun C₁ C₂ h ↦ hpd C₁.2 C₂.2 (Subtype.coe_ne_coe.mpr h)) (hUeq.symm ▸ hg)
  rw [← (hs hg₁).tsum_eq, ← (hs hg₂).tsum_eq]
  exact (hs hg₁).summable.tsum_le_tsum (fun ⟨_, x, hx, h⟩ ↦ h ▸ hcomp x hx) (hs hg₂).summable
private lemma exp_diff_mul_le_excursion_integral' {g₀ a b : ℝ} {f ℓ : ℝ → A → ℝ}
    (hlam : 0 < lam) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hab : a < b)
    (hg₀ : g₀ ≤ stateConstraintValIci lam f ℓ hf 0 0) {α : ℝ → A} (hα : Measurable α)
    {z : ℝ → ℝ} (hz_eq : EqOn (fun s ↦ z (a + s)) (branchTraj f hf (shiftControl a α)
      (measurable_shiftControl a hα) 0) (Icc 0 (b - a)))
    (hnonneg : ∀ t ∈ Icc a b, 0 ≤ z t) (hzb : z b = 0) :
    (Real.exp (-lam * a) - Real.exp (-lam * b)) * g₀ ≤
      ∫ t in a..b, Real.exp (-lam * t) * ℓ (z t) (α t) := by
  let β := shiftControl a α; have hβ := measurable_shiftControl a hα
  have hmul := mul_le_mul_of_nonneg_left ((le_div_iff₀ (sub_pos.mpr (Real.exp_lt_one_iff.mpr
    (by nlinarith)))).mp (hg₀.trans (stateConstraintValIci_le_periodic_excursion (a := 0)
      (T := b - a) hlam hf hℓ (sub_pos.mpr hab) β hβ (fun r hr ↦ by
        rw [← hz_eq hr]; exact hnonneg (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      (by rw [← hz_eq ⟨sub_nonneg.mpr hab.le, le_rfl⟩]; simpa [add_sub_cancel] using hzb))))
    (Real.exp_nonneg (-lam * a))
  have hcomp := (intervalIntegral.integral_comp_add_left
    (fun t ↦ Real.exp (-lam * t) * ℓ (z t) (α t)) a (a := 0) (b := b - a)).symm
  rw [add_zero, add_sub_cancel] at hcomp
  rwa [show Real.exp (-lam * a) * (g₀ * (1 - Real.exp (-lam * (b - a)))) =
        (Real.exp (-lam * a) - Real.exp (-lam * b)) * g₀ by
      rw [show Real.exp (-lam * a) * (g₀ * (1 - Real.exp (-lam * (b - a)))) =
        (Real.exp (-lam * a) - Real.exp (-lam * a) * Real.exp (-lam * (b - a))) * g₀ by ring,
        ← Real.exp_add]; congr 3; ring,
    ← intervalIntegral.integral_const_mul, show (∫ r in (0 : ℝ)..(b - a),
      Real.exp (-lam * a) * (Real.exp (-lam * r) * ℓ (branchTraj f hf β hβ 0 r) (β r))) =
      ∫ t in a..b, Real.exp (-lam * t) * ℓ (z t) (α t) from hcomp ▸ intervalIntegral.integral_congr
        fun r hr ↦ by
          rw [uIcc_of_le (sub_nonneg.mpr hab.le)] at hr
          rw [← hz_eq hr, show -lam * (a + r) = -lam * a + -lam * r by ring, Real.exp_add]
          dsimp only [β]; rw [shiftControl_apply]; ring] at hmul
private lemma min_eq_left_or_exists_sc {u s0 s1 s2 : ℝ} :
    let g := min u (min s0 (min s1 s2)); g = u ∨ g = s0 ∨ g = s1 ∨ g = s2 := by grind
omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma sInf_lt_mul_add {S g η : ℝ} (hlam : 0 < lam) (hη : 0 < η) (h : g = 1 / lam * S) :
    S < lam * (g + η / 4) := by
  rw [h, one_div, inv_mul_eq_div]; field_simp [hlam.ne']; linarith [mul_pos hlam hη]
omit [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A] in
private lemma pair_slope_sum_eq {i j : Fin 3} {ai aj : A} {c : ℝ}
    (hi : f i 0 ai < 0) (hj : f j 0 aj < 0) :
    (ℓ i 0 ai - c) / (-f i 0 ai) + (ℓ j 0 aj - c) / (-f j 0 aj) =
      (1 / (-f i 0 ai) + 1 / (-f j 0 aj)) * ((threefoldPairWeight f i j ai aj * ℓ i 0 ai +
        (1 - threefoldPairWeight f i j ai aj) * ℓ j 0 aj) - c) := by
  rw [threefoldPairWeight_def]; have hs : 0 < -f i 0 ai + -f j 0 aj := by linarith
  field_simp [hi.ne, hj.ne, hs.ne']; ring
private lemma sc_le_of_zero_vel_lt {g η : ℝ} {f ℓ : ℝ → A → ℝ} {a : A} (hlam : 0 < lam)
    (hη : 0 < η) (hf : IsBranchDynamics f) (hℓ : IsBranchCost ℓ) (hf0 : f 0 a = 0)
    (hℓa : ℓ 0 a < lam * (g + η / 4)) : stateConstraintValIci lam f ℓ hf 0 0 ≤ g + η / 2 :=
  (stateConstraintValIci_le_of_zero_vel hlam hf hℓ hf0).trans
    (by rw [one_div, inv_mul_eq_div, div_le_iff₀ hlam]; nlinarith [mul_pos hlam hη])
private lemma isAdmissibleNonUnifTraj_glue (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i))
    (hℓ : ∀ i, IsBranchCost (ℓ i)) {i₀ : Fin 3} {x₀ T₀ : ℝ} (hT₀ : 0 < T₀) {α₁ : ℝ → A}
    (hα₁ : Measurable α₁) (hpos : ∀ t ∈ Ico 0 T₀, 0 < branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀ t)
    (hret : branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀ T₀ = 0) {α_b₂ : ℝ → A}
    {α_j₂ : ℝ → ThreefoldNonUnifControl A} {y₂ : ℝ → ThreeStar} (hα_b₂ : Measurable α_b₂)
    (hα_j₂ : Measurable α_j₂) (hadm₂ : IsAdmissibleNonUnifTraj f junctionPt α_b₂ α_j₂ y₂) :
    let z := branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀
    let y : ℝ → ThreeStar := fun t ↦ if t < T₀ then branchPt i₀ (z t) else y₂ (t - T₀)
    let α_b := glueControl T₀ α₁ α_b₂; let α_j := fun t ↦ α_j₂ (t - T₀)
    Measurable α_b ∧ Measurable α_j ∧ IsAdmissibleNonUnifTraj f (branchPt i₀ x₀) α_b α_j y ∧
      discountedCost lam (threefoldNonUnifTrajCost ℓ y α_b α_j) =
        (∫ t in (0 : ℝ)..T₀, Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) +
          Real.exp (-lam * T₀) * discountedCost lam (threefoldNonUnifTrajCost ℓ y₂ α_b₂ α_j₂) := by
  intro z y α_b α_j; have hα_b := measurable_glueControl T₀ hα₁ hα_b₂
  have hα_j : Measurable α_j := hα_j₂.comp (measurable_id.sub measurable_const)
  have hge_jp : ∀ t ≥ 0, y t = junctionPt → T₀ ≤ t ∧ y₂ (t - T₀) = junctionPt := fun t ht hjp ↦ by
    have hge : T₀ ≤ t := not_lt.mp fun hlt ↦ by
      have h := congrArg (fun p : ThreeStar ↦ p.1 i₀) hjp; dsimp only [y] at h
      simp only [hlt, ↓reduceIte, branchPt_val_same, junctionPt_val] at h
      linarith [hpos t ⟨ht, hlt⟩, le_max_left (z t) 0]
    exact ⟨hge, by dsimp only [y] at hjp; simpa [not_lt.mpr hge] using hjp⟩
  have hy_adm : IsAdmissibleNonUnifTraj f (branchPt i₀ x₀) α_b α_j y :=
    ⟨by rw [← continuousOn_univ, ← show Iic T₀ ∪ Ici T₀ = Set.univ from by ext t; simp]
        exact (((continuous_branchPt i₀).comp (continuous_branchTraj (hf i₀) hα₁ x₀)).continuousOn
          |>.congr fun t ht ↦ by
            dsimp only [y]; split_ifs with hlt; · rfl
            rw [le_antisymm ht (not_lt.mp hlt), sub_self, hadm₂.2.1]; simp [hret]).union_of_isClosed
          ((hadm₂.1.comp (continuous_id.sub (continuous_const (y := T₀)))).continuousOn.congr
            fun t (ht : T₀ ≤ t) ↦ by dsimp only [y]; simp [not_lt.mpr ht])
          isClosed_Iic isClosed_Ici, by dsimp only [y]; simp [hT₀, z],
     fun t ht hjp ↦ let ⟨hge, h2⟩ := hge_jp t ht hjp; hadm₂.2.2.1 _ (sub_nonneg.mpr hge) h2,
     by have hmp := (measurePreserving_sub_right (volume : Measure ℝ) T₀).restrict_preimage
          (s := {s : ℝ | 0 ≤ s ∧ y₂ s = junctionPt})
          (measurableSet_Ici.inter (isClosed_singleton.preimage hadm₂.1).measurableSet)
        rw [show (fun t : ℝ ↦ t - T₀) ⁻¹' {s : ℝ | 0 ≤ s ∧ y₂ s = junctionPt} =
            {t : ℝ | 0 ≤ t ∧ y t = junctionPt} from by
          ext t; exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by
            dsimp only [y]; simp [not_lt.mpr (by linarith : T₀ ≤ t), h2]⟩,
            fun ⟨h1, h2⟩ ↦ let ⟨hge, h2'⟩ := hge_jp t h1 h2; ⟨sub_nonneg.mpr hge, h2'⟩⟩] at hmp
        exact hmp.quasiMeasurePreserving.ae hadm₂.2.2.2.1,
     fun j a' b' ha' hab hpos_ab t ht ↦ (eq_or_lt_of_le hab).elim
       (fun heq ↦ by subst heq; rw [le_antisymm ht.2 ht.1]; simp) fun hlt ↦ by
       have hnotT : T₀ ∉ Ioo a' b' := fun hT ↦ by
         have h := hpos_ab T₀ hT; dsimp only [y] at h; simp [hadm₂.2.1] at h
       rcases le_or_gt b' T₀ with hbT | hTb
       · obtain rfl : j = i₀ := by
           by_contra hne; have h := hpos_ab ((a' + b') / 2) ⟨by linarith, by linarith⟩
           dsimp only [y] at h; simp only [show (a' + b') / 2 < T₀ by linarith, ↓reduceIte] at h
           rw [branchPt_val_of_ne hne] at h; linarith
         have hyt : ∀ s ∈ Icc a' b', (y s).1 j = z s := fun s hs ↦ by
           dsimp only [y]; split_ifs with hls
           · rw [branchPt_val_same, max_eq_left (hpos s ⟨ha'.trans hs.1, hls⟩).le]
           · rw [le_antisymm (hs.2.trans hbT) (not_lt.mp hls), sub_self, hadm₂.2.1,
               junctionPt_val]; exact hret.symm
         rw [hyt t ht, hyt a' ⟨le_rfl, hab⟩, intervalIntegral.integral_congr_ae
           (g := fun s ↦ f j (z s) (α₁ s)) <| (by simp [ae_iff] : ∀ᵐ s : ℝ, s ≠ T₀).mono
           fun s hsT hmem ↦ by
             rw [uIoc_of_le ht.1] at hmem; have hI : s ∈ Icc a' b' := ⟨hmem.1.le, hmem.2.trans ht.2⟩
             dsimp only [α_b]
             rw [hyt s hI, glueControl_of_lt T₀ α₁ α_b₂ (lt_of_le_of_ne (hI.2.trans hbT) hsT)]]
         exact branchTraj_eq_add_sub (hf j) hα₁ x₀ ha' ht.1
       · have haT : T₀ ≤ a' := not_lt.mp fun hlt' ↦ hnotT ⟨hlt', hTb⟩
         have hyt : ∀ s ∈ Icc a' b', y s = y₂ (s - T₀) := fun s hs ↦ by
           dsimp only [y]; simp [not_lt.mpr (haT.trans hs.1)]
         rw [hyt t ht, hyt a' ⟨le_rfl, hab⟩, hadm₂.2.2.2.2 j (a' - T₀) (b' - T₀)
           (sub_nonneg.mpr haT) (by linarith) (fun s hs ↦ by
             have h := hpos_ab (s + T₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩
             rwa [hyt (s + T₀) ⟨by linarith [hs.1], by linarith [hs.2]⟩,
               add_sub_cancel_right] at h) (t - T₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩]
         congr 1; exact (intervalIntegral.integral_comp_sub_right
           (fun s ↦ f j ((y₂ s).1 j) (α_b₂ s)) T₀ (a := a') (b := t)).symm.trans
           (intervalIntegral.integral_congr fun s hs ↦ by
             rw [uIcc_of_le ht.1] at hs; dsimp only [α_b]
             rw [hyt s ⟨hs.1, hs.2.trans ht.2⟩, glueControl_of_ge T₀ α₁ α_b₂ (haT.trans hs.1)])⟩
  refine ⟨hα_b, hα_j, hy_adm, ?_⟩
  rw [discountedCost_split hT₀.le (integrableOn_exp_nonUnifTrajCost hlam hℓ hα_b hα_j hy_adm)]
  congr 1
  · exact intervalIntegral.integral_congr_ae <| (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ T₀).mono
      fun t htT hmem ↦ by
        rw [uIoc_of_le hT₀.le] at hmem
        have htI : t ∈ Ico 0 T₀ := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 htT⟩
        have hzp : 0 < z t := hpos t htI
        have hyt : (y t).1 i₀ = z t := by dsimp only [y]; simp [htI.2, max_eq_left hzp.le]
        rw [nonUnifTrajCost_of_pos ℓ y α_b α_j (hyt ▸ hzp), hyt]; dsimp only [α_b]
        rw [glueControl_of_lt T₀ α₁ α_b₂ htI.2]
  · congr 1; rw [discountedCost_def, discountedCost_def]
    exact setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      have hy_eq : y (T₀ + s) = y₂ s := by
        dsimp only [y]; simp [not_lt.mpr (by linarith : T₀ ≤ T₀ + s)]
      have hα_eq : glueControl T₀ α₁ α_b₂ (T₀ + s) = α_b₂ s := by
        rw [glueControl_of_ge T₀ α₁ α_b₂ (by linarith), add_sub_cancel_left]
      simp only [threefoldNonUnifTrajCost_def, hy_eq, hα_eq, α_j, add_sub_cancel_left]
section NonUnifProps
variable (hlam : 0 < lam) (hf : ∀ i, IsBranchDynamics (f i))
  (hℓ : ∀ i, IsBranchCost (ℓ i)) (hctrl : ∀ i, IsBranchControllable (f i))
include hlam hf hℓ hctrl
private lemma nonUnif_junction_lower_bound {α_b : ℝ → A}
    {α_j : ℝ → ThreefoldNonUnifControl A} {y : ℝ → ThreeStar} (hα_b : Measurable α_b)
    (hα_j : Measurable α_j) (hadm : IsAdmissibleNonUnifTraj f junctionPt α_b α_j y) :
    freeG0 lam f ℓ hf ≤ discountedCost lam (threefoldNonUnifTrajCost ℓ y α_b α_j) := by
  set g₀ := freeG0 lam f ℓ hf; let Z := Ioi 0 ∩ {t : ℝ | y t = junctionPt}
  let U := Ioi 0 ∩ {t : ℝ | y t ≠ junctionPt}
  have hUo : IsOpen U := isOpen_Ioi.inter (isOpen_ne.preimage hadm.1)
  have hZU_d : Disjoint Z U := disjoint_left.mpr fun _ hZ hU ↦ hU.2 hZ.2
  have hZU_u : Z ∪ U = Ioi 0 := by ext t; simp only [Z, U, mem_union, mem_inter_iff]; tauto
  have hc_int := integrableOn_exp_nonUnifTrajCost hlam hℓ hα_b hα_j hadm
  have hg_int : IntegrableOn (fun t ↦ Real.exp (-lam * t) * (lam * g₀)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 0).mul_const (lam * g₀)
  have hexp : ∀ c, (∫ t in Ioi c, Real.exp (-lam * t) * lam) = Real.exp (-lam * c) := fun c ↦ by
    rw [integral_mul_const, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) c]; field_simp [hlam.ne']
  have hZ_le : (∫ t in Z, Real.exp (-lam * t) * (lam * g₀)) ≤
      ∫ t in Z, Real.exp (-lam * t) * threefoldNonUnifTrajCost ℓ y α_b α_j t := by
    refine setIntegral_mono_ae_restrict (hg_int.mono_set inter_subset_left)
      (hc_int.mono_set inter_subset_left) ?_
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
        (show Z ⊆ {t : ℝ | 0 ≤ t ∧ y t = junctionPt} from fun _ ht ↦ ⟨ht.1.le, ht.2⟩)
        hadm.2.2.2.1, ae_restrict_mem (measurableSet_Ioi.inter
        (isClosed_singleton.preimage hadm.1).measurableSet)] with t hdyn htZ
    rw [nonUnifTrajCost_of_jp ℓ y α_b α_j htZ.2]
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_nonneg _)
    have hcj := hadm.2.2.1 t htZ.1.le htZ.2; cases h : α_j t with
    | stay a σ μ =>
      rw [h, isAdmissibleNonUnifControl_stay] at hcj; rw [threefoldNonUnifCost_stay]
      have hgu : g₀ ≤ threefoldNonUnifFreeU0 lam f ℓ := min_le_left _ _
      rw [threefoldNonUnifFreeU0_eq_freeBarA_inf lam hℓ hctrl, one_div, ← div_eq_inv_mul,
        le_div_iff₀ hlam, mul_comm] at hgu
      exact hgu.trans (csInf_le ⟨0, fun _ ⟨z, hz, he⟩ ↦ he ▸ Finset.sum_nonneg fun i _ ↦
        mul_nonneg ((threefoldFreeBarA_def f ▸ hz).1 i).1 ((hℓ i).nonneg 0 (z.1 i))⟩
        ⟨(a, σ, μ), hcj, rfl⟩)
    | enter a i =>
      rw [h, threefoldNonUnifDynamics_enter] at hdyn; rw [threefoldNonUnifCost_enter]
      have hm := mul_le_mul_of_nonneg_left ((freeG0_le_sc hf i).trans
        (stateConstraintValIci_le_of_zero_vel hlam (hf i) (hℓ i) hdyn)) hlam.le
      rwa [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hm
  have hU_le : (∫ t in U, Real.exp (-lam * t) * (lam * g₀)) ≤
      ∫ t in U, Real.exp (-lam * t) * threefoldNonUnifTrajCost ℓ y α_b α_j t := by
    refine integral_le_of_open_components' hUo (hg_int.mono_set inter_subset_left)
      (hc_int.mono_set inter_subset_left) fun t₀ ht₀ ↦ ?_
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, 0 < (y t₀).1 i₀ := by
      by_contra! hall; have hc := lt_of_le_of_ne (coord_nonneg (y t₀))
        (Ne.symm (mt eq_junctionPt_iff_coord_eq_zero.mpr ht₀.2))
      rw [coord_def] at hc; linarith [hall 0, hall 1, hall 2]
    have hbr := preconnected_stays_on_branch' hadm.1 isPreconnected_connectedComponentIn
      (fun _ ht ↦ (connectedComponentIn_subset U t₀ ht).2) (mem_connectedComponentIn ht₀) hi₀
    have hy_jp : ∀ x ≥ 0, x ∉ U → (y x).1 i₀ = 0 := fun x hx hnot ↦
      ((eq_or_lt_of_le hx).elim (· ▸ hadm.2.1) fun hp ↦ by
        by_contra h; exact hnot ⟨hp, h⟩) ▸ junctionPt_val i₀
    have hrew : (fun t : ℝ ↦ Real.exp (-lam * t) * (lam * g₀)) =
        fun t ↦ (Real.exp (-lam * t) * lam) * g₀ := funext fun _ ↦ by ring
    have hsh : ∀ a r, (y a).1 i₀ = 0 →
        (y (a + r)).1 i₀ = (y a).1 i₀ + ∫ s in a..(a + r), f i₀ ((y s).1 i₀) (α_b s) →
        (y (a + r)).1 i₀ = 0 + ∫ u in (0 : ℝ)..r, f i₀ ((y (a + u)).1 i₀) (shiftControl a α_b u) :=
      fun a r hya hode ↦ by
        rw [hya] at hode; rw [hode]; congr 1
        have hs := intervalIntegral.integral_comp_add_left
          (fun s ↦ f i₀ ((y s).1 i₀) (α_b s)) a (a := 0) (b := r); rw [add_zero] at hs
        exact hs.symm.trans (intervalIntegral.integral_congr fun _ _ ↦ by rw [shiftControl_apply])
    have hyc : ∀ a : ℝ, Continuous (fun r ↦ (y (a + r)).1 i₀) := fun a ↦
      ((continuous_apply i₀).comp continuous_subtype_val).comp
        (hadm.1.comp (continuous_const.add continuous_id))
    rcases open_component_interval_cases' hUo inter_subset_left ht₀ with
      ⟨a, b, ha0, hab, haU, hbU, hCe⟩ | ⟨a, ha0, haU, hCe⟩
    · have hz := eqOn_branchTraj_Icc_of_eq_add_intervalIntegral (hf i₀)
        (measurable_shiftControl a hα_b) (sub_nonneg.mpr hab.le) (hyc a).continuousOn fun r hr ↦
          hsh a r (hy_jp a ha0 haU) (hadm.2.2.2.2 i₀ a b ha0 hab.le
            (fun t ht ↦ hbr t (hCe ▸ ht)) (a + r) ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      have hint_ab : (∫ t in Ioo a b, Real.exp (-lam * t) * lam) =
          Real.exp (-lam * a) - Real.exp (-lam * b) := by
        have hI : IntegrableOn (fun t ↦ Real.exp (-lam * t) * lam) (Ioi a) :=
          (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) a).mul_const lam
        have hu := setIntegral_union (s := Ioc a b) (t := Ioi b)
          (disjoint_left.mpr fun _ h1 h2 ↦ not_lt.mpr h1.2 h2) measurableSet_Ioi
          (hI.mono_set fun _ h ↦ h.1) (hI.mono_set fun _ h ↦ hab.trans h)
        rw [show Ioc a b ∪ Ioi b = Ioi a from by ext t; simp; grind,
          hexp a, hexp b, ← setIntegral_congr_set Ioo_ae_eq_Ioc] at hu; linarith
      rw [hCe, hrew, integral_mul_const, hint_ab, setIntegral_congr_set Ioo_ae_eq_Ioc,
        ← intervalIntegral.integral_of_le hab.le]
      exact (exp_diff_mul_le_excursion_integral' hlam (hf i₀) (hℓ i₀) hab (freeG0_le_sc hf i₀)
        hα_b hz (fun t _ ↦ (y t).2.1 i₀) (hy_jp b (ha0.trans hab.le) hbU)).trans_eq
        (intervalIntegral.integral_congr_ae <| (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ b).mono fun t htb
          hmem ↦ by rw [uIoc_of_le hab.le] at hmem; rw [nonUnifTrajCost_of_pos ℓ y α_b α_j
            (hbr t (hCe ▸ ⟨hmem.1, lt_of_le_of_ne hmem.2 htb⟩))])
    · let β := shiftControl a α_b; have hβ := measurable_shiftControl a hα_b
      have hz := eq_branchTraj_of_eq_add_intervalIntegral (hf i₀) hβ (hyc a).continuousOn fun r hr ↦
        hsh a r (hy_jp a ha0 haU) (hadm.2.2.2.2 i₀ a (a + r) ha0 (by linarith)
          (fun t ht ↦ hbr t (hCe ▸ ht.1)) (a + r) ⟨by linarith, le_rfl⟩)
      have hmp : MeasurePreserving (fun s : ℝ ↦ a + s) (volume.restrict (Ioi 0))
          (volume.restrict (Ioi a)) := by
        simpa [show (fun s : ℝ ↦ a + s) ⁻¹' Ioi a = Ioi (0 : ℝ) from by ext s; simp] using
          (measurePreserving_add_left (volume : Measure ℝ) a).restrict_preimage
            (measurableSet_Ioi (a := a))
      rw [hCe, hrew, integral_mul_const, hexp a]
      refine (mul_le_mul_of_nonneg_left ((freeG0_le_sc hf i₀).trans
        (stateConstraintValIci_le_of_admissible (lam := lam) (a := 0) (hf i₀) (hℓ i₀) β hβ
          fun r hr ↦ by rw [← hz r hr]; exact (y (a + r)).2.1 i₀))
        (Real.exp_nonneg (-lam * a))).trans_eq ?_
      rw [discountedCost_def, ← integral_const_mul,
        (hmp.integral_comp (Homeomorph.addLeft a).isClosedEmbedding.measurableEmbedding
          (fun t ↦ Real.exp (-lam * t) * threefoldNonUnifTrajCost ℓ y α_b α_j t)).symm]
      exact setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ by
        rw [← hz r hr.le, nonUnifTrajCost_of_pos ℓ y α_b α_j
          (hbr (a + r) (hCe ▸ show a < a + r by linarith)),
          show -lam * (a + r) = -lam * a + -lam * r by ring, Real.exp_add]
        dsimp only [β]; rw [shiftControl_apply]; ring
  rw [show g₀ = ∫ t in Ioi (0 : ℝ), Real.exp (-lam * t) * (lam * g₀) from by
      rw [← discountedCost_def, discountedCost_const hlam (lam * g₀),
        mul_div_cancel_left₀ _ hlam.ne'], discountedCost_def, ← hZU_u,
    setIntegral_union hZU_d hUo.measurableSet (hg_int.mono_set inter_subset_left)
      (hg_int.mono_set inter_subset_left), setIntegral_union hZU_d hUo.measurableSet
      (hc_int.mono_set inter_subset_left) (hc_int.mono_set inter_subset_left)]
  exact add_le_add hZ_le hU_le
/-- Exact junction value identity (`\label{defVstarinzero}`) for `threefoldNonUnifFreeVal`. -/
theorem threefoldNonUnifFreeVal_junctionPt : threefoldNonUnifFreeVal lam f ℓ junctionPt =
    min (threefoldNonUnifFreeU0 lam f ℓ) (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
      (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
        (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) := by
  rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩
  have hsc := fun k ↦ by simpa [branchPt_zero] using
    threefoldNonUnifFreeVal_le_sc (lam := lam) hf hℓ hctrl k le_rfl
  refine le_antisymm (le_min ?_ (le_min (hsc 0) (le_min (hsc 1) (hsc 2))))
    (threefoldNonUnifFreeVal_def lam f ℓ junctionPt ▸ le_csInf ⟨_, fun _ ↦ a₀ 0,
      fun _ ↦ .stay a₀ .all3 (threefoldWeight f a₀), fun _ ↦ junctionPt, measurable_const,
      measurable_const, isAdmissibleNonUnifTraj_stay (mem_freeBarA_of_A0 ha₀), rfl⟩
      fun _ ⟨_, _, _, hα_b, hα_j, hadm, h⟩ ↦
        h ▸ nonUnif_junction_lower_bound hlam hf hℓ hctrl hα_b hα_j hadm)
  rw [threefoldNonUnifFreeU0_eq_freeBarA_inf lam hℓ hctrl, one_div, ← div_eq_inv_mul,
    le_div_iff₀ hlam]
  refine le_csInf ⟨_, (a₀, .all3, threefoldWeight f a₀), mem_freeBarA_of_A0 ha₀, rfl⟩ ?_
  rintro _ ⟨⟨a, σ, μ⟩, hz, rfl⟩
  have h1 := threefoldNonUnifFreeVal_le_of_admissible (lam := lam) hℓ (α_b := fun _ ↦ a 0)
    (α_j := fun _ ↦ .stay a σ μ) (y := fun _ ↦ junctionPt) measurable_const measurable_const
    (isAdmissibleNonUnifTraj_stay hz)
  rwa [show threefoldNonUnifTrajCost ℓ (fun _ ↦ junctionPt) (fun _ ↦ a 0) (fun _ ↦ .stay a σ μ) =
    fun _ ↦ ∑ i : Fin 3, μ i * ℓ i 0 (a i) from funext fun _ ↦ by
      rw [nonUnifTrajCost_of_jp _ _ _ _ rfl, threefoldNonUnifCost_stay],
    discountedCost_const hlam, le_div_iff₀ hlam] at h1
/-- Exact branch exit-time formula for `threefoldNonUnifFreeVal` on every branch `[0, ∞)`. -/
theorem threefoldNonUnifFreeVal_branchPt (i₀ : Fin 3) {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    threefoldNonUnifFreeVal lam f ℓ (branchPt i₀ x₀) =
      exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 (threefoldNonUnifFreeVal lam f ℓ junctionPt) x₀ := by
  have hg₀_eq := threefoldNonUnifFreeVal_junctionPt (f := f) (ℓ := ℓ) hlam hf hℓ hctrl
  set g₀ := freeG0 lam f ℓ hf; rw [hg₀_eq]
  have hbd0 := exitVal_zero_eq hlam (hf i₀) (hℓ i₀) (hctrl i₀) (freeG0_le_sc hf i₀)
  rcases eq_or_lt_of_le hx₀ with rfl | hx₀_pos; · rw [branchPt_zero, hg₀_eq, hbd0]
  rcases isBranchControllable_iff.mp (hctrl i₀) with ⟨_, a_pos, _, hpos_a⟩
  refine le_antisymm (le_of_forall_pos_le_add fun η hη ↦ ?_) ?_
  · have _ : Nonempty A := (hctrl i₀).nonempty
    have hlt := lt_add_of_pos_right (exitValIci lam (f i₀) (ℓ i₀) (hf i₀) 0 g₀ x₀)
      (by positivity : 0 < η / 2); rw [exitValIci_def] at hlt
    rcases (exists_lt_of_csInf_lt · hlt) ⟨_, fun _ ↦ Classical.arbitrary A, measurable_const, rfl⟩
      with ⟨_, ⟨α₁, hα₁, rfl⟩, hJ₁⟩
    rw [← exitValIci_def] at hJ₁; set z := branchTraj (f i₀) (hf i₀) α₁ hα₁ x₀
    cases hτ : firstExitIci 0 z with
    | top =>
      rw [hτ, exitCostFunctional_top] at hJ₁
      linarith [(threefoldNonUnifFreeVal_le_sc (lam := lam) hf hℓ hctrl i₀ hx₀).trans
        (stateConstraintValIci_le_of_admissible (lam := lam) (a := 0) (hf i₀) (hℓ i₀) α₁ hα₁
          (firstExitIci_eq_top_iff.mp hτ))]
    | coe T =>
      rw [hτ, exitCostFunctional_coe] at hJ₁
      rcases firstExitIci_eq_coe_props (continuousOn_branchTraj (hf i₀) hα₁ x₀)
          (by simpa using hx₀) hτ with ⟨hT0, hzT, hstay⟩
      let S₀ := {t : ℝ | 0 ≤ t ∧ z t = 0}; have hS₀_b : BddBelow S₀ := ⟨0, fun _ h ↦ h.1⟩
      set T₀ := sInf S₀; have hT₀_le : T₀ ≤ T := csInf_le hS₀_b ⟨hT0, hzT⟩
      have hT₀_m : T₀ ∈ S₀ := (isClosed_Ici.inter (isClosed_singleton.preimage
        (continuous_branchTraj (hf i₀) hα₁ x₀))).csInf_mem ⟨T, hT0, hzT⟩ hS₀_b
      have hT₀_pos : 0 < T₀ := lt_of_le_of_ne hT₀_m.1 fun h0 ↦ by
        linarith [show z 0 = 0 from h0.symm ▸ hT₀_m.2, branchTraj_zero (hf i₀) hα₁ x₀]
      have hpos_T₀ : ∀ t ∈ Ico 0 T₀, 0 < z t := fun t ht ↦ lt_of_le_of_ne
        (hstay t ⟨ht.1, ht.2.le.trans hT₀_le⟩) fun h0 ↦
          not_lt.mpr (csInf_le hS₀_b ⟨ht.1, h0.symm⟩) ht.2
      have htrunc : (∫ t in (0 : ℝ)..T₀, Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) +
          Real.exp (-lam * T₀) * g₀ ≤ (∫ t in (0 : ℝ)..T, Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) +
            Real.exp (-lam * T) * g₀ := (eq_or_lt_of_le hT₀_le).elim (· ▸ le_rfl) fun hlt ↦ by
        have hi : IntegrableOn (fun t ↦ Real.exp (-lam * t) * ℓ i₀ (z t) (α₁ t)) (Ioi 0) :=
          let ⟨M, _, hM⟩ := (hℓ i₀).exists_bound
          integrableOn_exp_neg_mul_of_bdd (M := M) hlam ((hℓ i₀).continuous_uncurry.measurable.comp
            ((continuous_branchTraj (hf i₀) hα₁ x₀).measurable.prodMk hα₁)).aestronglyMeasurable
            fun _ _ ↦ (abs_of_nonneg ((hℓ i₀).nonneg _ _)).trans_le (hM _ _)
        linarith [exp_diff_mul_le_excursion_integral' hlam (hf i₀) (hℓ i₀) hlt (freeG0_le_sc hf i₀)
          hα₁ (fun s hs ↦ by simpa [z, hT₀_m.2] using branchTraj_add (hf i₀) hα₁ x₀ hT₀_pos.le hs.1)
          (fun t ht ↦ hstay t ⟨hT₀_pos.le.trans ht.1, ht.2⟩) hzT,
          intervalIntegral.integral_add_adjacent_intervals
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT₀_pos.le).mpr
              (hi.mono_set Ioc_subset_Ioi_self)) ((intervalIntegrable_iff_integrableOn_Ioc_of_le
                hlt.le).mpr (hi.mono_set fun _ ht ↦ lt_of_le_of_lt hT₀_pos.le ht.1))]
      rcases nonempty_threefoldA0 hctrl with ⟨a₀, ha₀⟩
      have hlt2 : threefoldNonUnifFreeVal lam f ℓ junctionPt < g₀ + η / 2 :=
        hg₀_eq.symm ▸ by linarith
      rw [threefoldNonUnifFreeVal_def] at hlt2
      rcases (exists_lt_of_csInf_lt · hlt2) ⟨_, fun _ ↦ a₀ 0,
          fun _ ↦ .stay a₀ .all3 (threefoldWeight f a₀), fun _ ↦ junctionPt, measurable_const,
          measurable_const, isAdmissibleNonUnifTraj_stay (mem_freeBarA_of_A0 ha₀), rfl⟩
        with ⟨_, ⟨α_b₂, α_j₂, y₂, hα_b₂, hα_j₂, hadm₂, rfl⟩, hJ₂⟩
      rcases isAdmissibleNonUnifTraj_glue hlam hf hℓ hT₀_pos hα₁ hpos_T₀ hT₀_m.2
          hα_b₂ hα_j₂ hadm₂ with ⟨hα_bg, hα_jg, hadm_g, hcost_g⟩
      linarith [hcost_g ▸ threefoldNonUnifFreeVal_le_of_admissible (lam := lam) hℓ hα_bg hα_jg
        hadm_g, mul_le_mul_of_nonneg_left hJ₂.le (Real.exp_nonneg (-lam * T₀)),
        mul_le_of_le_one_left (by positivity : 0 ≤ η / 2)
          (Real.exp_le_one_iff.mpr (by nlinarith : -lam * T₀ ≤ 0))]
  · rcases isAdmissibleNonUnifTraj_of_branchTraj (ℓ := ℓ) hf hctrl (α := fun _ ↦ a_pos)
        measurable_const (firstExitIci_eq_top_iff.mp (firstExitIci_eq_top_of_nonneg_control (hf i₀)
          measurable_const (fun _ _ ↦ hpos_a.le) hx₀)) with ⟨α_j0, hα_j0, hadm0, _⟩
    rw [threefoldNonUnifFreeVal_def]
    refine le_csInf ⟨_, fun _ ↦ a_pos, α_j0, _, measurable_const, hα_j0, hadm0, rfl⟩ ?_
    rintro _ ⟨α_b, α_j, y, hα_b, hα_j, hadm, rfl⟩
    have hy0 : (y 0).1 i₀ = x₀ := by rw [hadm.2.1, branchPt_val_same, max_eq_left hx₀_pos.le]
    let S := {t : ℝ | 0 ≤ t ∧ y t = junctionPt}; have hS_b : BddBelow S := ⟨0, fun _ h ↦ h.1⟩
    by_cases hSne : S.Nonempty
    · set τ₀ := sInf S
      have hτ₀_m : τ₀ ∈ S := (isClosed_Ici.inter (isClosed_singleton.preimage hadm.1)).csInf_mem
        hSne hS_b
      have hτ₀_pos : 0 < τ₀ := lt_of_le_of_ne hτ₀_m.1 fun h0 ↦ by
        have hv := congrArg (fun p : ThreeStar ↦ p.1 i₀) (h0.symm ▸ hτ₀_m.2)
        rw [hy0, junctionPt_val] at hv; linarith
      have hpos_b := preconnected_stays_on_branch' hadm.1 isPreconnected_Ico
        (fun _ ht hjp ↦ not_lt.mpr (csInf_le hS_b ⟨ht.1, hjp⟩) ht.2) ⟨le_rfl, hτ₀_pos⟩
        (hy0.symm ▸ hx₀_pos)
      have htr := eqOn_branchTraj_Icc_of_eq_add_intervalIntegral (x₀ := x₀) (hf i₀) hα_b hτ₀_pos.le
        (((continuous_apply i₀).comp continuous_subtype_val).comp hadm.1).continuousOn fun t ht ↦
          hy0 ▸ hadm.2.2.2.2 i₀ 0 τ₀ le_rfl hτ₀_pos.le (fun s hs ↦ hpos_b s ⟨hs.1.le, hs.2⟩) t ht
      have hdpp := exitValIci_le_dpp (lam := lam) (a := 0) (g := g₀) (x₀ := x₀) hlam (hf i₀) (hℓ i₀)
        hτ₀_pos.le α_b hα_b; dsimp only at hdpp
      have hle_ex : (τ₀ : WithTop ℝ) ≤ firstExitIci 0 (branchTraj (f i₀) (hf i₀) α_b hα_b x₀) :=
        coe_le_firstExitIci_iff_Ico.mpr fun r hr ↦ by
          rw [← htr (Ico_subset_Icc_self hr)]; exact (y r).2.1 i₀
      simp only [hle_ex, ↓reduceIte] at hdpp
      rw [show branchTraj (f i₀) (hf i₀) α_b hα_b x₀ τ₀ = 0 from by
          rw [← htr ⟨hτ₀_pos.le, le_rfl⟩]; change (y τ₀).1 i₀ = 0; rw [hτ₀_m.2, junctionPt_val],
        hbd0, show (∫ t in (0 : ℝ)..τ₀,
          Real.exp (-lam * t) * ℓ i₀ (branchTraj (f i₀) (hf i₀) α_b hα_b x₀ t) (α_b t)) =
          ∫ t in (0 : ℝ)..τ₀, Real.exp (-lam * t) * threefoldNonUnifTrajCost ℓ y α_b α_j t from
        intervalIntegral.integral_congr_ae <| (by simp [ae_iff] : ∀ᵐ t : ℝ, t ≠ τ₀).mono fun t htτ
          hmem ↦ by
            rw [uIoc_of_le hτ₀_pos.le] at hmem
            have htI : t ∈ Ico 0 τ₀ := ⟨hmem.1.le, lt_of_le_of_ne hmem.2 htτ⟩
            rw [← htr (Ico_subset_Icc_self htI),
              nonUnifTrajCost_of_pos ℓ y α_b α_j (hpos_b t htI)]; rfl] at hdpp
      have hsh_adm : IsAdmissibleNonUnifTraj f junctionPt (shiftControl τ₀ α_b)
          (shiftControl τ₀ α_j) (fun s ↦ y (τ₀ + s)) :=
        ⟨hadm.1.comp (continuous_const.add continuous_id), by simp [hτ₀_m.2],
         fun s hs hy ↦ by rw [shiftControl_apply]; exact hadm.2.2.1 (τ₀ + s) (by linarith) hy,
         by have hmp := (measurePreserving_add_left (volume : Measure ℝ) τ₀).restrict_preimage
              (s := {t : ℝ | τ₀ ≤ t ∧ y t = junctionPt})
              (measurableSet_Ici.inter (isClosed_singleton.preimage hadm.1).measurableSet)
            rw [show (fun s : ℝ ↦ τ₀ + s) ⁻¹' {t : ℝ | τ₀ ≤ t ∧ y t = junctionPt} =
              {s : ℝ | 0 ≤ s ∧ y (τ₀ + s) = junctionPt} from by
                ext s; simp [le_add_iff_nonneg_right]] at hmp
            exact (hmp.quasiMeasurePreserving.ae (ae_restrict_of_ae_restrict_of_subset
              (show {t : ℝ | τ₀ ≤ t ∧ y t = junctionPt} ⊆ {t : ℝ | 0 ≤ t ∧ y t = junctionPt} from
                fun _ ht ↦ ⟨hτ₀_pos.le.trans ht.1, ht.2⟩) hadm.2.2.2.1)).mono fun _ hs ↦ by
                rwa [shiftControl_apply],
         fun j a b ha hab hpos_ab s hs ↦ by
           rw [hadm.2.2.2.2 j (τ₀ + a) (τ₀ + b) (by linarith) (by linarith) (fun t ht ↦ by
               have h := hpos_ab (t - τ₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
               dsimp only at h; rwa [add_sub_cancel] at h)
             (τ₀ + s) ⟨by linarith [hs.1], by linarith [hs.2]⟩]; congr 1
           exact (intervalIntegral.integral_comp_add_left (fun t ↦ f j ((y t).1 j) (α_b t))
             τ₀ (a := a) (b := s)).symm.trans
             (intervalIntegral.integral_congr fun _ _ ↦ by rw [shiftControl_apply])⟩
      have hsplit := discountedCost_split hτ₀_pos.le
        (integrableOn_exp_nonUnifTrajCost hlam hℓ hα_b hα_j hadm)
      rw [show (fun s ↦ threefoldNonUnifTrajCost ℓ y α_b α_j (τ₀ + s)) =
          threefoldNonUnifTrajCost ℓ (fun s ↦ y (τ₀ + s)) (shiftControl τ₀ α_b)
            (shiftControl τ₀ α_j) from funext fun _ ↦ by
              simp only [threefoldNonUnifTrajCost_def, shiftControl_apply]] at hsplit
      linarith [mul_le_mul_of_nonneg_left (nonUnif_junction_lower_bound hlam hf hℓ hctrl
        (measurable_shiftControl τ₀ hα_b) (measurable_shiftControl τ₀ hα_j) hsh_adm)
        (Real.exp_nonneg (-lam * τ₀))]
    · have hpos_all := preconnected_stays_on_branch' hadm.1 isPreconnected_Ici
        (fun t ht hjp ↦ hSne ⟨t, ht, hjp⟩) le_rfl (hy0.symm ▸ hx₀_pos)
      have htr := eq_branchTraj_of_eq_add_intervalIntegral (x₀ := x₀) (hf i₀) hα_b
        (((continuous_apply i₀).comp continuous_subtype_val).comp hadm.1).continuousOn fun r hr ↦
          hy0 ▸ hadm.2.2.2.2 i₀ 0 r le_rfl hr (fun t ht ↦ hpos_all t ht.1.le) r ⟨hr, le_rfl⟩
      refine ((exitValIci_le_stateConstraintValIci (lam := lam) (a := 0) (g := g₀) hlam (hf i₀)
          (hℓ i₀) ⟨a_pos, hpos_a.le⟩ hx₀).trans
        (stateConstraintValIci_le_of_admissible (lam := lam) (a := 0) (hf i₀) (hℓ i₀) α_b hα_b
          (fun t ht ↦ by rw [← htr t ht]; exact (y t).2.1 i₀))).trans_eq ?_
      rw [discountedCost_def, discountedCost_def]
      exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
        rw [← htr t ht.le, nonUnifTrajCost_of_pos ℓ y α_b α_j (hpos_all t ht.le)]; rfl
/-- Global continuity of `threefoldNonUnifFreeVal lam f ℓ` on `ThreeStar`. -/
theorem continuous_threefoldNonUnifFreeVal : Continuous (threefoldNonUnifFreeVal lam f ℓ) :=
  continuous_threeStar_iff.mpr fun i ↦ (continuousOn_exitValIci
    (g := threefoldNonUnifFreeVal lam f ℓ junctionPt) hlam (hf i) (hℓ i)
    (isControllableAt_zero_iff.mpr (hctrl i))).congr fun _ ↦
      threefoldNonUnifFreeVal_branchPt hlam hf hℓ hctrl i
/-- Uniform boundedness of `threefoldNonUnifFreeVal lam f ℓ` on `ThreeStar`. -/
theorem isBoundedThreeStar_threefoldNonUnifFreeVal :
    IsBoundedThreeStar (threefoldNonUnifFreeVal lam f ℓ) :=
  isBoundedThreeStar_iff_forall_branch.mpr fun i ↦ by
    rcases isBoundedOn_iff.mp (isBoundedOn_exitValIci (a := 0)
      (g := threefoldNonUnifFreeVal lam f ℓ junctionPt) hlam (hf i) (hℓ i)) with ⟨B, hB, hle⟩
    exact isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦
      threefoldNonUnifFreeVal_branchPt hlam hf hℓ hctrl i hx ▸ hle x hx⟩
private lemma extVal_gt_of_weighted_slopes {g η : ℝ} (hη : 0 < η)
    (hg : ∀ m, g ≤ stateConstraintValIci lam (f m) (ℓ m) (hf m) 0 0) :
    let p : Fin 3 → ℝ := fun m ↦
      sInf {r : ℝ | ∃ a : A, f m 0 a < 0 ∧ r = (ℓ m 0 a - lam * (g - η / 4)) / (-f m 0 a)}
    ∃ r₀ > 0, ∀ ε : Fin 3 → ℝ, (∀ j, ε j ∈ Ioo 0 r₀) → 0 < ε 0 * p 0 + ε 1 * p 1 + ε 2 * p 2 →
      ∀ m : Fin 3, g - η < threeThermostatExtVal lam ε f ℓ hf m 0 := by
  dsimp only
  rcases threeThermostatExtVal_junction_closeness hlam hf hℓ hctrl with ⟨C, hC0, r_cl, hr_cl, hcl⟩
  rcases threeThermostatExtVal_ge_of_weighted_sum_slopes_pos hlam hf hℓ hctrl
      (show g - η / 2 < g - η / 4 by linarith) (fun m ↦ by linarith [hg m]) with ⟨r_b, hr_b, hbar⟩
  refine ⟨min r_b (min r_cl (η / (4 * (C + 1)))),
    lt_min hr_b (lt_min hr_cl (by positivity)), fun ε hε hw m ↦ ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hε
  rcases hbar ε (fun j ↦ ⟨(hε j).1, (hε j).2.1⟩) hw with ⟨l, hl⟩
  have hcl' := hcl ε fun j ↦ ⟨(hε j).1, (hε j).2.2.1⟩
  have := (le_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp
    (max_le (hε 0).2.2.2.le (max_le (hε 1).2.2.2.le (hε 2).2.2.2.le))
  have : 2 * C * max (ε 0) (max (ε 1) (ε 2)) ≤ η / 2 := by nlinarith
  linarith [(abs_le.mp (hcl'.1 m l)).1, (abs_le.mp (hcl'.2.1 m)).1]
private lemma extVal_lt_of_sc_family {g η : ℝ} (hη : 0 < η) {ε : ℝ → Fin 3 → ℝ}
    (hε : ∀ {δ}, 0 < δ → δ < 1 → (∀ n, 0 < ε δ n) ∧ (∀ n, ε δ n ≤ δ)) {l : Fin 3}
    (hl : stateConstraintValIci lam (f l) (ℓ l) (hf l) 0 0 ≤ g + η / 2) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ m : Fin 3, threeThermostatExtVal lam (ε δ) f ℓ hf m 0 < g + η := by
  rcases threeThermostatExtVal_junction_closeness hlam hf hℓ hctrl with ⟨C, hC0, r_cl, hr_cl, hcl⟩
  refine ⟨min 1 (min r_cl (η / (2 * (C + 1)))),
    lt_min one_pos (lt_min hr_cl (by positivity)), fun δ hδ m ↦ ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ; rcases hε hδ.1 hδ.2.1 with ⟨hεp, hεl⟩
  have h1 := (hcl (ε δ) fun n ↦ ⟨hεp n, (hεl n).trans_lt hδ.2.2.1⟩).2.2 m l
  have := threeThermostatExtVal_le_stateConstraintIci hlam hεp hf hℓ
    (let ⟨_, a, _, hp⟩ := isBranchControllable_iff.mp (hctrl l); ⟨a, hp.le⟩) le_rfl
  have := (lt_div_iff₀ (by positivity : 0 < 2 * (C + 1))).mp hδ.2.2.2
  have := mul_le_mul_of_nonneg_left (max_le (hεl 0) (max_le (hεl 1) (hεl 2))) hC0
  linarith [(abs_le.mp h1).2]
private lemma extVal_lt_of_cyc_family {g η K L : ℝ} (hη : 0 < η) (hK0 : 0 ≤ K)
    (hL : L < lam * (g + η / 4)) {a : Fin 3 → A} (ha_neg : ∀ j, f j 0 (a j) < 0)
    {ε : ℝ → Fin 3 → ℝ} (hε : ∀ {δ}, 0 < δ → δ < 1 → (∀ n, 0 < ε δ n) ∧ (∀ n, ε δ n ≤ δ))
    (hquot : ∀ δ ∈ Ioo (0 : ℝ) 1, let τ : Fin 3 → ℝ := fun j ↦ 2 * ε δ j / (-f j 0 (a j))
      (τ 0 * ℓ 0 0 (a 0) + τ 1 * ℓ 1 0 (a 1) + τ 2 * ℓ 2 0 (a 2)) / (τ 0 + τ 1 + τ 2) ≤ L + δ * K) :
    ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ m : Fin 3, threeThermostatExtVal lam (ε δ) f ℓ hf m 0 < g + η := by
  rcases threeThermostatExtVal_junction_closeness hlam hf hℓ hctrl with ⟨C, hC0, r_cl, hr_cl, hcl⟩
  rcases threeThermostatExtVal_le_cyclic_asymp hlam hf hℓ hctrl a ha_neg
    (by positivity : 0 < η / 4) with ⟨r_cyc, hr_cyc, hcyc⟩
  refine ⟨min 1 (min r_cl (min r_cyc (min (η / (4 * (C + 1))) (lam * η / (4 * (K + 1)))))),
    lt_min one_pos (lt_min hr_cl (lt_min hr_cyc (lt_min (by positivity) (by positivity)))),
    fun δ hδ m ↦ ?_⟩
  simp only [mem_Ioo, lt_min_iff] at hδ; rcases hε hδ.1 hδ.2.1 with ⟨hεp, hεl⟩
  have h1 := (hcl (ε δ) fun n ↦ ⟨hεp n, (hεl n).trans_lt hδ.2.2.1⟩).2.1 m
  have := hcyc (ε δ) (fun n ↦ ⟨hεp n, (hεl n).trans_lt hδ.2.2.2.1⟩) m
  have := (div_le_div_of_nonneg_right (hquot δ ⟨hδ.1, hδ.2.1⟩) hlam.le).trans_eq (add_div L _ lam)
  have : δ * K / lam < η / 4 := (div_lt_iff₀ hlam).mpr (by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < 4 * (K + 1))).mp hδ.2.2.2.2.2])
  have : C * max (ε δ 0) (max (ε δ 1) (ε δ 2)) < η / 4 := by
    nlinarith [(lt_div_iff₀ (by positivity : 0 < 4 * (C + 1))).mp hδ.2.2.2.2.1,
      mul_le_mul_of_nonneg_left (max_le (hεl 0) (max_le (hεl 1) (hεl 2))) hC0]
  have : L / lam < g + η / 4 := (div_lt_iff₀ hlam).mpr (by linarith); linarith [(abs_le.mp h1).2]
/-- **Theorem 4.8 (`\label{limitesogliemobili}`, `\label{defVstarinzero}`, `\label{s11}`)**:
`threefoldNonUnifFreeVal` is continuous, bounded, satisfies the junction formula, and is the
uniform `liminf` over all vanishing positive threshold triples `ε : Fin 3 → (0, r₀)`. -/
theorem theorem_4_9_nonunif_liminf :
    let V_free := threefoldNonUnifFreeVal lam f ℓ
    Continuous V_free ∧ IsBoundedThreeStar V_free ∧
    V_free junctionPt = min (threefoldNonUnifFreeU0 lam f ℓ)
      (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
        (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
          (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) ∧
    (∀ η > 0, ∃ r₀ > 0, ∀ ε : Fin 3 → ℝ, (∀ i, ε i ∈ Set.Ioo 0 r₀) →
      ∀ i : Fin 3, ∀ x ≥ 0, V_free (branchPt i x) - η < threeThermostatExtVal lam ε f ℓ hf i x) ∧
    (∀ η > 0, ∀ r₀ > 0, ∃ ε : Fin 3 → ℝ, (∀ i, ε i ∈ Set.Ioo 0 r₀) ∧ ∀ i : Fin 3, ∀ x ≥ 0,
      threeThermostatExtVal lam ε f ℓ hf i x < V_free (branchPt i x) + η) := by
  intro V_free; set g₀ := freeG0 lam f ℓ hf
  have hVj : V_free junctionPt = g₀ := threefoldNonUnifFreeVal_junctionPt hlam hf hℓ hctrl
  have hVbr : ∀ i x, 0 ≤ x → V_free (branchPt i x) = exitValIci lam (f i) (ℓ i) (hf i) 0 g₀ x :=
    fun i _ hx ↦ hVj ▸ threefoldNonUnifFreeVal_branchPt hlam hf hℓ hctrl i hx
  refine ⟨continuous_threefoldNonUnifFreeVal hlam hf hℓ hctrl,
    isBoundedThreeStar_threefoldNonUnifFreeVal hlam hf hℓ hctrl, hVj, fun η hη ↦ ?_,
    fun η hη r₀ hr₀ ↦ ?_⟩
  · rcases extVal_gt_of_weighted_slopes hlam hf hℓ hctrl hη (freeG0_le_sc hf) with ⟨r₀, hr₀, hgt⟩
    have hp : ∀ i : Fin 3, 0 < sInf
        {r : ℝ | ∃ a : A, f i 0 a < 0 ∧ r = (ℓ i 0 a - lam * (g₀ - η / 4)) / (-f i 0 a)} :=
      fun i ↦ lt_of_lt_of_le (div_pos (mul_pos hlam (by positivity : 0 < η / 4)) (hf i).bound_pos)
        (le_csInf (let ⟨a, _, hn, _⟩ := isBranchControllable_iff.mp (hctrl i); ⟨_, a, hn, rfl⟩)
          fun _ ⟨a, ha, heq⟩ ↦ heq ▸ by
            have hgu : lam * g₀ ≤ ℓ i 0 a := by
              have h1 : lam * g₀ ≤ lam * threefoldNonUnifFreeU0 lam f ℓ :=
                mul_le_mul_of_nonneg_left (min_le_left _ _) hlam.le
              have h2 : lam * threefoldNonUnifFreeU0 lam f ℓ =
                  sInf {c : ℝ | ∃ j : Fin 3, ∃ b : A, f j 0 b ≤ 0 ∧ c = ℓ j 0 b} := by
                rw [threefoldNonUnifFreeU0_def, ← mul_assoc, mul_one_div_cancel hlam.ne', one_mul]
              exact (h1.trans_eq h2).trans (csInf_le
                ⟨0, fun _ ⟨j, b, _, he⟩ ↦ he ▸ (hℓ j).nonneg 0 b⟩ ⟨i, a, ha.le, rfl⟩)
            exact (div_le_div_of_nonneg_left (by positivity) (neg_pos.mpr ha)
              (by simpa [abs_of_neg ha] using (hf i).abs_le_bound 0 a)).trans
              (div_le_div_of_nonneg_right (by linarith) (neg_pos.mpr ha).le))
    exact ⟨r₀, hr₀, fun ε hε i x hx ↦ hVbr i x hx ▸
      (threeThermostatExtVal_exitValIci_bounds (g := g₀) hlam (fun j ↦ (hε j).1) hf hℓ hctrl i
        (freeG0_le_sc hf i) hx).2.2 hη (hgt ε hε (by
          linarith [mul_pos (hε 0).1 (hp 0), mul_pos (hε 1).1 (hp 1), mul_pos (hε 2).1 (hp 2)]) i)⟩
  · have hpick : ∀ {ε : ℝ → Fin 3 → ℝ},
        (∀ {δ}, 0 < δ → δ < 1 → (∀ n, 0 < ε δ n) ∧ (∀ n, ε δ n ≤ δ)) →
        (∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ m, threeThermostatExtVal lam (ε δ) f ℓ hf m 0 < g₀ + η) →
        ∃ ε₀ : Fin 3 → ℝ, (∀ i, ε₀ i ∈ Ioo 0 r₀) ∧ ∀ i : Fin 3, ∀ x ≥ 0,
          threeThermostatExtVal lam ε₀ f ℓ hf i x < V_free (branchPt i x) + η :=
      fun {ε} hε ⟨δ₁, hδ₁, hup⟩ ↦ by
        set δ := min 1 (min r₀ δ₁) / 2
        have hdm : δ ∈ Ioo 0 (min 1 (min r₀ δ₁)) :=
          ⟨by have := lt_min one_pos (lt_min hr₀ hδ₁); positivity,
           by dsimp only [δ]; linarith [lt_min one_pos (lt_min hr₀ hδ₁)]⟩
        simp only [mem_Ioo, lt_min_iff] at hdm; rcases hε hdm.1 hdm.2.1 with ⟨hεp, hεl⟩
        exact ⟨ε δ, fun j ↦ ⟨hεp j, (hεl j).trans_lt hdm.2.2.1⟩, fun i x hx ↦ hVbr i x hx ▸
          (threeThermostatExtVal_exitValIci_bounds (g := g₀) hlam hεp hf hℓ hctrl i
            (freeG0_le_sc hf i) hx).2.1 hη (hup δ ⟨hdm.1, hdm.2.2.2⟩ i)⟩
    have hsc_c := fun k hk ↦ hpick (ε := fun δ _ ↦ δ) (fun hδ _ ↦ ⟨fun _ ↦ hδ, fun _ ↦ le_rfl⟩)
      (extVal_lt_of_sc_family hlam hf hℓ hctrl hη (l := k) (fun hδ _ ↦ ⟨fun _ ↦ hδ, fun _ ↦ le_rfl⟩)
        hk)
    let sc := fun k : Fin 3 ↦ stateConstraintValIci lam (f k) (ℓ k) (hf k) 0 0
    rcases min_eq_left_or_exists_sc (u := threefoldNonUnifFreeU0 lam f ℓ)
        (s0 := sc 0) (s1 := sc 1) (s2 := sc 2) with hu | h0 | h1 | h2
    · have hlt := sInf_lt_mul_add hlam hη ((show g₀ = _ from hu).trans
        (threefoldNonUnifFreeU0_def lam f ℓ))
      rcases isBranchControllable_iff.mp (hctrl 0) with ⟨a₀, _, hn₀, _⟩
      rcases (exists_lt_of_csInf_lt · hlt) ⟨_, 0, a₀, hn₀.le, rfl⟩ with ⟨_, ⟨k, a_k, hfk, rfl⟩, hℓk⟩
      rcases eq_or_lt_of_le hfk with hk0 | hk_neg
      · exact hsc_c k (sc_le_of_zero_vel_lt hlam hη (hf k) (hℓ k) hk0 hℓk)
      · choose a_neg _ hneg _ using fun j ↦ isBranchControllable_iff.mp (hctrl j)
        let a : Fin 3 → A := Function.update a_neg k a_k
        have ha_neg : ∀ j : Fin 3, f j 0 (a j) < 0 := fun j ↦
          if hjk : j = k then hjk ▸ by simp [a, hk_neg] else by simp [a, hjk, hneg j]
        set K : ℝ := (∑ j : Fin 3, ℓ j 0 (a j) / (-f j 0 (a j))) * (-f k 0 (a k))
        let ε : ℝ → Fin 3 → ℝ := fun δ j ↦ if j = k then δ else δ ^ 2
        have hε : ∀ {δ}, 0 < δ → δ < 1 → (∀ n, 0 < ε δ n) ∧ (∀ n, ε δ n ≤ δ) :=
          fun hδ hδ1 ↦ ⟨fun n ↦ by dsimp only [ε]; split_ifs <;> positivity,
            fun n ↦ by dsimp only [ε]; split_ifs <;> nlinarith⟩
        refine hpick hε (extVal_lt_of_cyc_family hlam hf hℓ hctrl hη (K := K)
          (mul_nonneg (Finset.sum_nonneg fun j _ ↦
            div_nonneg ((hℓ j).nonneg 0 (a j)) (neg_pos.mpr (ha_neg j)).le)
            (neg_pos.mpr (ha_neg k)).le) (by simpa [a] using hℓk) ha_neg hε fun δ hδ ↦ ?_)
        dsimp only; set τ : Fin 3 → ℝ := fun j ↦ 2 * ε δ j / (-f j 0 (a j))
        have hτp := fun j ↦ div_pos (by positivity [(hε hδ.1 hδ.2).1 j] : 0 < 2 * ε δ j)
          (neg_pos.mpr (ha_neg j))
        have hnn := fun j ↦ div_nonneg ((hℓ j).nonneg 0 (a j)) (neg_pos.mpr (ha_neg j)).le
        have hnum : τ 0 * ℓ 0 0 (a 0) + τ 1 * ℓ 1 0 (a 1) + τ 2 * ℓ 2 0 (a 2) ≤
            τ k * ℓ k 0 (a k) + 2 * δ ^ 2 * ∑ j : Fin 3, ℓ j 0 (a j) / (-f j 0 (a j)) := by
          have hterm : ∀ j ≠ k, τ j * ℓ j 0 (a j) = 2 * δ ^ 2 * (ℓ j 0 (a j) / (-f j 0 (a j))) :=
            fun j hjk ↦ by dsimp only [τ, ε]; simp only [hjk, ↓reduceIte]; ring
          rw [Fin.sum_univ_three]; rcases fin3_cases'' k with rfl | rfl | rfl
          · rw [hterm 1 (by decide), hterm 2 (by decide)]; nlinarith [hnn 0]
          · rw [hterm 0 (by decide), hterm 2 (by decide)]; nlinarith [hnn 1]
          · rw [hterm 0 (by decide), hterm 1 (by decide)]; nlinarith [hnn 2]
        refine ((div_le_div_of_nonneg_right hnum (by linarith [hτp 0, hτp 1, hτp 2])).trans
          (div_le_div_of_nonneg_left (add_nonneg (mul_nonneg (hτp k).le ((hℓ k).nonneg 0 (a k)))
            (mul_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ hnn j)))
            (hτp k) (by rcases fin3_cases'' k with rfl | rfl | rfl <;>
              linarith [hτp 0, hτp 1, hτp 2]))).trans_eq ?_
        rw [add_div, mul_div_cancel_left₀ _ (hτp k).ne']
        dsimp only [ε, K]; simp only [↓reduceIte, a, Function.update_self]
        field_simp [hδ.1.ne', (neg_pos.mpr hk_neg).ne']
    · exact hsc_c 0 (by dsimp only [g₀, freeG0]; linarith)
    · exact hsc_c 1 (by dsimp only [g₀, freeG0]; linarith)
    · exact hsc_c 2 (by dsimp only [g₀, freeG0]; linarith)
end NonUnifProps
end NonUnifFreeCharacterization
/-! ### Section 2: Pairwise Speed-Proportion Limits `V_{i,j}` and Four-Triple Minimum `V_speed^*` -/
section PairwiseAndSpeedLimits
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
private lemma mkExitThreeStar_props {lam g : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam)
    (hf : ∀ m, IsBranchDynamics (f m)) (hℓ : ∀ m, IsBranchCost (ℓ m))
    (hctrl : ∀ m, IsBranchControllable (f m))
    (hg : ∀ m, g ≤ stateConstraintValIci lam (f m) (ℓ m) (hf m) 0 0) :
    let V := mkThreeStarFun (fun m x ↦ exitValIci lam (f m) (ℓ m) (hf m) 0 g x)
    V junctionPt = g ∧ (∀ m x, 0 ≤ x → V (branchPt m x) = exitValIci lam (f m) (ℓ m) (hf m) 0 g x) ∧
      Continuous V ∧ IsBoundedThreeStar V := by
  intro V; have hb := fun k ↦ exitVal_zero_eq hlam (hf k) (hℓ k) (hctrl k) (hg k)
  have hbr : ∀ m x, 0 ≤ x → V (branchPt m x) = exitValIci lam (f m) (ℓ m) (hf m) 0 g x :=
    fun m _ hx ↦ mkThreeStarFun_branchPt_of_nonneg (hb 0 |>.trans (hb 1).symm)
      (hb 1 |>.trans (hb 2).symm) m hx
  exact ⟨by dsimp only [V]; rw [mkThreeStarFun_junctionPt, hb 2], hbr,
    continuous_threeStar_iff.mpr fun m ↦ (continuousOn_exitValIci (g := g) hlam (hf m) (hℓ m)
      (isControllableAt_zero_iff.mpr (hctrl m))).congr fun _ hx ↦ hbr m _ hx,
    isBoundedThreeStar_iff_forall_branch.mpr fun m ↦ by
      rcases isBoundedOn_iff.mp (isBoundedOn_exitValIci (a := 0) (g := g) hlam (hf m) (hℓ m)) with
        ⟨B, hB, hle⟩
      exact isBoundedOn_iff.mpr ⟨B, hB, fun x hx ↦ hbr m x hx ▸ hle x hx⟩⟩
section PairwiseDefs
variable (lam : ℝ) (f ℓ : Fin 3 → ℝ → A → ℝ) (hf : ∀ m, IsBranchDynamics (f m))
/-- Pairwise speed-proportion limit value function `V_{i,j}` on `ThreeStar`. -/
def threefoldPairLimitVal (i j : Fin 3) : ThreeStar → ℝ := mkThreeStarFun (fun m x ↦
  exitValIci lam (f m) (ℓ m) (hf m) 0 (min (threefoldPairVal lam f ℓ i j) (min3Sc lam f ℓ hf)) x)
theorem threefoldPairLimitVal_def (i j : Fin 3) : threefoldPairLimitVal lam f ℓ hf i j =
    mkThreeStarFun (fun m x ↦ exitValIci lam (f m) (ℓ m) (hf m) 0
      (min (threefoldPairVal lam f ℓ i j) (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
        (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
          (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0)))) x) := by rw [threefoldPairLimitVal]
theorem threefoldPairLimitVal_symm (i j : Fin 3) :
    threefoldPairLimitVal lam f ℓ hf i j = threefoldPairLimitVal lam f ℓ hf j i := by
  simp only [threefoldPairLimitVal_def, threefoldPairVal_symm lam f ℓ i j]
/-- Four-triple speed-proportion value function `V_speed^*` on `ThreeStar`. -/
def threefoldSpeedVal : ThreeStar → ℝ := mkThreeStarFun (fun m x ↦
  exitValIci lam (f m) (ℓ m) (hf m) 0 (min (threefoldSpeedU0 lam f ℓ) (min3Sc lam f ℓ hf)) x)
theorem threefoldSpeedVal_def : threefoldSpeedVal lam f ℓ hf = mkThreeStarFun (fun m x ↦
    exitValIci lam (f m) (ℓ m) (hf m) 0 (min (threefoldSpeedU0 lam f ℓ)
      (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0) (min (stateConstraintValIci lam (f 1)
        (ℓ 1) (hf 1) 0 0) (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0)))) x) := by
  rw [threefoldSpeedVal]
end PairwiseDefs
section PairwiseAndSpeedProps
variable {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam)
  (hf : ∀ m, IsBranchDynamics (f m)) (hℓ : ∀ m, IsBranchCost (ℓ m))
  (hctrl : ∀ m, IsBranchControllable (f m))
include hlam hℓ hctrl
theorem threefoldPairLimitVal_junctionPt (i j : Fin 3) :
    threefoldPairLimitVal lam f ℓ hf i j junctionPt = min (threefoldPairVal lam f ℓ i j)
      (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0) (min (stateConstraintValIci lam (f 1)
        (ℓ 1) (hf 1) 0 0) (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) :=
  (mkExitThreeStar_props hlam hf hℓ hctrl fun m ↦ (min_le_right _ _).trans (min3_sc_le hf m)).1
theorem threefoldPairLimitVal_branchPt (i j m : Fin 3) {x : ℝ} (hx : 0 ≤ x) :
    threefoldPairLimitVal lam f ℓ hf i j (branchPt m x) =
      exitValIci lam (f m) (ℓ m) (hf m) 0 (threefoldPairLimitVal lam f ℓ hf i j junctionPt) x :=
  (threefoldPairLimitVal_junctionPt hlam hf hℓ hctrl i j).symm ▸ (mkExitThreeStar_props hlam hf
    hℓ hctrl fun k ↦ (min_le_right _ _).trans (min3_sc_le hf k)).2.1 m x hx
theorem continuous_threefoldPairLimitVal (i j : Fin 3) :
    Continuous (threefoldPairLimitVal lam f ℓ hf i j) :=
  (mkExitThreeStar_props hlam hf hℓ hctrl fun k ↦ (min_le_right _ _).trans (min3_sc_le hf k)).2.2.1
theorem isBoundedThreeStar_threefoldPairLimitVal (i j : Fin 3) :
    IsBoundedThreeStar (threefoldPairLimitVal lam f ℓ hf i j) :=
  (mkExitThreeStar_props hlam hf hℓ hctrl fun k ↦ (min_le_right _ _).trans (min3_sc_le hf k)).2.2.2
/-- Uniform convergence of `ε_pair δ m = if m = k then δ^2 else δ` (`k ∉ {i, j}`) to
`threefoldPairLimitVal lam f ℓ hf i j` on all three branches `[0, ∞)`. -/
theorem threefoldPairLimitVal_is_limit {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) :
    let ε_pair : ℝ → Fin 3 → ℝ := fun δ m ↦ if m = k then δ ^ 2 else δ
    let V_ij := threefoldPairLimitVal lam f ℓ hf i j
    (∀ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Set.Ioo 0 δ₀, ∀ m : Fin 3, ∀ x ≥ 0,
      |threeThermostatExtVal lam (ε_pair δ) f ℓ hf m x - V_ij (branchPt m x)| < η) ∧
    (∀ m : Fin 3, Tendsto (fun δ ↦ threeThermostatExtVal lam (ε_pair δ) f ℓ hf m 0)
      (𝓝[>] 0) (𝓝 (V_ij junctionPt))) := by
  intro ε_pair V_ij; set g := V_ij junctionPt
  have hg_eq := threefoldPairLimitVal_junctionPt hlam hf hℓ hctrl i j
  have hg_sc := fun m ↦ hg_eq ▸ (min_le_right _ _).trans (min3_sc_le hf m)
  have hsum3 : ∀ F : Fin 3 → ℝ, F 0 + F 1 + F 2 = F i + F j + F k := fin3_sum_perm hij hki hkj
  have hεp : ∀ {δ}, 0 < δ → δ < 1 → (∀ n, 0 < ε_pair δ n) ∧ (∀ n, ε_pair δ n ≤ δ) :=
    fun hδ hδ1 ↦ ⟨fun n ↦ by dsimp only [ε_pair]; split_ifs <;> positivity,
      fun n ↦ by dsimp only [ε_pair]; split_ifs <;> nlinarith⟩
  have hunif : ∀ η > 0, ∃ δ₀ > 0, ∀ δ ∈ Ioo 0 δ₀, ∀ m : Fin 3, ∀ x ≥ 0,
      |threeThermostatExtVal lam (ε_pair δ) f ℓ hf m x - V_ij (branchPt m x)| < η := fun η hη ↦ by
    have hup : ∃ δ₁ > 0, ∀ δ ∈ Ioo 0 δ₁, ∀ m : Fin 3,
        threeThermostatExtVal lam (ε_pair δ) f ℓ hf m 0 < g + η := by
      let sc := fun m : Fin 3 ↦ stateConstraintValIci lam (f m) (ℓ m) (hf m) 0 0
      rcases min_eq_left_or_exists_sc (u := threefoldPairVal lam f ℓ i j)
          (s0 := sc 0) (s1 := sc 1) (s2 := sc 2) with hu | h0 | h1 | h2
      · rcases isBranchControllable_iff.mp (hctrl i) with ⟨ai₀, _, hai₀, _⟩
        rcases isBranchControllable_iff.mp (hctrl j) with ⟨aj₀, _, haj₀, _⟩
        have hlt := sInf_lt_mul_add hlam hη
          ((hg_eq.trans hu).trans (threefoldPairVal_def lam f ℓ i j))
        rcases (exists_lt_of_csInf_lt · hlt) ⟨_, (ai₀, aj₀), mem_threefoldPairA0_iff.mpr
            ⟨hai₀.le, haj₀.le, Or.inl hai₀⟩, rfl⟩ with ⟨_, ⟨⟨ai, aj⟩, hp, rfl⟩, hcost⟩
        dsimp only at hcost; have hp' := mem_threefoldPairA0_iff.mp hp
        rcases eq_or_lt_of_le hp'.1 with hi0 | hi_neg
        · have hj := hp'.2.2.resolve_left (by dsimp at hi0 ⊢; linarith)
          rw [show threefoldPairWeight f i j ai aj = 1 by
            rw [threefoldPairWeight_def, show f i 0 ai = 0 from hi0]; simp [(neg_pos.mpr hj).ne'],
            one_mul, sub_self, zero_mul, add_zero] at hcost
          exact extVal_lt_of_sc_family hlam hf hℓ hctrl hη hεp
            (sc_le_of_zero_vel_lt hlam hη (hf i) (hℓ i) hi0 hcost)
        · rcases eq_or_lt_of_le hp'.2.1 with hj0 | hj_neg
          · rw [show threefoldPairWeight f i j ai aj = 0 by
              rw [threefoldPairWeight_def, show f j 0 aj = 0 from hj0]; simp,
              zero_mul, sub_zero, one_mul, zero_add] at hcost
            exact extVal_lt_of_sc_family hlam hf hℓ hctrl hη hεp
              (sc_le_of_zero_vel_lt hlam hη (hf j) (hℓ j) hj0 hcost)
          · rcases isBranchControllable_iff.mp (hctrl k) with ⟨ak, _, hk_neg, _⟩
            let a : Fin 3 → A := fun m ↦ if m = i then ai else if m = j then aj else ak
            have ha_neg : ∀ m, f m 0 (a m) < 0 := fun m ↦ by
              rcases fin3_third hij hki hkj m with rfl | rfl | rfl
              · simpa [a] using hi_neg
              · simpa [a, hij.symm] using hj_neg
              · simpa [a, hki, hkj] using hk_neg
            set vi := -f i 0 ai; set vj := -f j 0 aj; set vk := -f k 0 ak
            have hvi : 0 < vi := neg_pos.mpr hi_neg; have hvj : 0 < vj := neg_pos.mpr hj_neg
            have hvk : 0 < vk := neg_pos.mpr hk_neg; set K := (ℓ k 0 ak / vk) / (1 / vi + 1 / vj)
            refine extVal_lt_of_cyc_family hlam hf hℓ hctrl hη (K := K)
              (div_nonneg (div_nonneg ((hℓ k).nonneg 0 ak) hvk.le) (by positivity)) hcost ha_neg hεp
              fun δ hδ ↦ ?_
            dsimp only; set τ : Fin 3 → ℝ := fun n ↦ 2 * ε_pair δ n / (-f n 0 (a n))
            rw [hsum3 (fun n ↦ τ n * ℓ n 0 (a n)), hsum3 τ, show a i = ai by simp [a],
              show a j = aj by simp [a, hij.symm], show a k = ak by simp [a, hki, hkj]]
            have hτp : ∀ n, 0 < τ n := fun n ↦ div_pos
              (by positivity [(hεp hδ.1 hδ.2).1 n] : 0 < 2 * ε_pair δ n) (neg_pos.mpr (ha_neg n))
            refine (div_le_div_of_nonneg_left (by
              have := mul_nonneg (hτp i).le ((hℓ i).nonneg 0 ai)
              have := mul_nonneg (hτp j).le ((hℓ j).nonneg 0 aj)
              have := mul_nonneg (hτp k).le ((hℓ k).nonneg 0 ak); linarith)
              (add_pos (hτp i) (hτp j)) (by linarith [hτp k])).trans_eq ?_
            rw [add_div, show τ i = 2 * δ / vi by simp [τ, ε_pair, vi, a, hki.symm],
              show τ j = 2 * δ / vj by simp [τ, ε_pair, vj, a, hij.symm, hkj.symm],
              show τ k = 2 * δ ^ 2 / vk by simp [τ, ε_pair, vk, a, hki, hkj]]; congr 1
            · rw [threefoldPairWeight_def]; have hs : 0 < vi + vj := by linarith
              change (2 * δ / vi * ℓ i 0 ai + 2 * δ / vj * ℓ j 0 aj) / (2 * δ / vi + 2 * δ / vj) =
                vj / (vi + vj) * ℓ i 0 ai + (1 - vj / (vi + vj)) * ℓ j 0 aj
              rw [show 2 * δ / vi + 2 * δ / vj = 2 * δ * (vi + vj) / (vi * vj) by
                field_simp [hvi.ne', hvj.ne']; ring]
              field_simp [hδ.1.ne', hvi.ne', hvj.ne', hs.ne']; ring
            · have hinv : 0 < 1 / vi + 1 / vj := by positivity
              rw [show 2 * δ / vi + 2 * δ / vj = 2 * δ * (1 / vi + 1 / vj) by ring]
              dsimp only [K]; field_simp [hδ.1.ne', hvk.ne', hinv.ne']
      · exact extVal_lt_of_sc_family hlam hf hℓ hctrl hη hεp (l := 0) (by linarith [hg_eq.trans h0])
      · exact extVal_lt_of_sc_family hlam hf hℓ hctrl hη hεp (l := 1) (by linarith [hg_eq.trans h1])
      · exact extVal_lt_of_sc_family hlam hf hℓ hctrl hη hεp (l := 2) (by linarith [hg_eq.trans h2])
    have hlo : ∃ δ₂ > 0, ∀ δ ∈ Ioo 0 δ₂, ∀ m : Fin 3,
        g - η < threeThermostatExtVal lam (ε_pair δ) f ℓ hf m 0 := by
      rcases extVal_gt_of_weighted_slopes hlam hf hℓ hctrl hη hg_sc with ⟨r₀, hr₀, hgt⟩
      set c' := g - η / 4; let S : Fin 3 → Set ℝ := fun m ↦
        {r : ℝ | ∃ a : A, f m 0 a < 0 ∧ r = (ℓ m 0 a - lam * c') / (-f m 0 a)}
      let p : Fin 3 → ℝ := fun m ↦ sInf (S m)
      have hSne := fun m ↦ let ⟨a, _, hn, _⟩ := isBranchControllable_iff.mp (hctrl m)
        (⟨_, a, hn, rfl⟩ : (S m).Nonempty)
      have hc'_p : c' < threefoldPairVal lam f ℓ i j :=
        (by dsimp only [c']; linarith : c' < g).trans_le
          (by dsimp only [g, V_ij]; rw [hg_eq]; exact min_le_left _ _)
      set d_pos := (1 / (hf i).bound + 1 / (hf j).bound) *
        (lam * (threefoldPairVal lam f ℓ i j - c'))
      have hd_pos : 0 < d_pos := by
        have := (hf i).bound_pos; have := (hf j).bound_pos; have := sub_pos.mpr hc'_p; positivity
      have hpair_lo : d_pos ≤ p i + p j := by
        have hpair : ∀ (ai aj : A), f i 0 ai < 0 → f j 0 aj < 0 → d_pos ≤
            (ℓ i 0 ai - lam * c') / (-f i 0 ai) + (ℓ j 0 aj - lam * c') / (-f j 0 aj) :=
          fun ai aj hi hj ↦ by
            have hmul := mul_le_mul_of_nonneg_left (threefoldPairVal_le hlam hℓ
              (mem_threefoldPairA0_iff (p := (ai, aj)).mpr ⟨hi.le, hj.le, Or.inl hi⟩)) hlam.le
            rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul
            have hinv : ∀ {m : Fin 3} {a : A}, f m 0 a < 0 → 1 / (hf m).bound ≤ 1 / (-f m 0 a) :=
              fun {m a} hm ↦ one_div_le_one_div_of_le (neg_pos.mpr hm)
                (by simpa [abs_of_neg hm] using (hf m).abs_le_bound 0 a)
            rw [pair_slope_sum_eq hi hj]
            exact (mul_le_mul_of_nonneg_right (add_le_add (hinv hi) (hinv hj))
              (by nlinarith [sub_pos.mpr hc'_p])).trans (mul_le_mul_of_nonneg_left (by linarith)
                (by have := neg_pos.mpr hi; have := neg_pos.mpr hj; positivity))
        linarith [show d_pos - p i ≤ p j from le_csInf (hSne j) fun _ ⟨aj, hj, he⟩ ↦ by
          have : d_pos - (ℓ j 0 aj - lam * c') / (-f j 0 aj) ≤ p i :=
            le_csInf (hSne i) fun _ ⟨ai, hi, he'⟩ ↦ by linarith [hpair ai aj hi hj]
          linarith]
      refine ⟨min 1 (min r₀ (d_pos / (|p k| + 1))),
        lt_min one_pos (lt_min hr₀ (by positivity)), fun δ hδ m ↦ ?_⟩
      simp only [mem_Ioo, lt_min_iff] at hδ; rcases hεp hδ.1 hδ.2.1 with ⟨hε_pos, hε_le⟩
      refine hgt (ε_pair δ) (fun n ↦ ⟨hε_pos n, (hε_le n).trans_lt hδ.2.2.1⟩) ?_ m
      rw [hsum3 (fun n ↦ ε_pair δ n * p n), show ε_pair δ i * p i + ε_pair δ j * p j +
        ε_pair δ k * p k = δ * (p i + p j + δ * p k) by
          dsimp only [ε_pair]; simp [hki.symm, hkj.symm]; ring]
      have := (lt_div_iff₀ (by positivity : 0 < |p k| + 1)).mp hδ.2.2.2
      exact mul_pos hδ.1 (by nlinarith [neg_abs_le (p k), abs_nonneg (p k), hδ.1])
    rcases hup with ⟨δ₁, hδ₁, hup⟩; rcases hlo with ⟨δ₂, hδ₂, hlo⟩
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun δ hδ m x hx ↦ ?_⟩
    dsimp only [V_ij]; rw [threefoldPairLimitVal_branchPt hlam hf hℓ hctrl i j m hx]
    exact (threeThermostatExtVal_exitValIci_bounds (g := g) hlam
      (fun n ↦ by dsimp only [ε_pair]; split_ifs <;> positivity [hδ.1]) hf hℓ hctrl m
      (hg_sc m) hx).1.trans_lt (abs_lt.mpr
        ⟨by linarith [hlo δ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩ m],
         by linarith [hup δ ⟨hδ.1, hδ.2.trans_le (min_le_left _ _)⟩ m]⟩)
  exact ⟨hunif, fun m ↦ Metric.tendsto_nhds.mpr fun η hη ↦ let ⟨δ₀, hδ₀, hb⟩ := hunif η hη
    Filter.mem_of_superset (Ioo_mem_nhdsGT hδ₀) fun δ hδ ↦ by
      simpa [Real.dist_eq, branchPt_zero] using hb δ hδ m 0 le_rfl⟩
theorem threefoldSpeedVal_junctionPt : threefoldSpeedVal lam f ℓ hf junctionPt =
    min (threefoldSpeedU0 lam f ℓ) (min (stateConstraintValIci lam (f 0) (ℓ 0) (hf 0) 0 0)
      (min (stateConstraintValIci lam (f 1) (ℓ 1) (hf 1) 0 0)
        (stateConstraintValIci lam (f 2) (ℓ 2) (hf 2) 0 0))) :=
  (mkExitThreeStar_props hlam hf hℓ hctrl fun m ↦ (min_le_right _ _).trans (min3_sc_le hf m)).1
theorem threefoldSpeedVal_branchPt (m : Fin 3) {x : ℝ} (hx : 0 ≤ x) :
    threefoldSpeedVal lam f ℓ hf (branchPt m x) =
      exitValIci lam (f m) (ℓ m) (hf m) 0 (threefoldSpeedVal lam f ℓ hf junctionPt) x :=
  (threefoldSpeedVal_junctionPt hlam hf hℓ hctrl).symm ▸ (mkExitThreeStar_props hlam hf hℓ hctrl
    fun k ↦ (min_le_right _ _).trans (min3_sc_le hf k)).2.1 m x hx
theorem threefoldSpeedVal_eq_min_four (p : ThreeStar) : threefoldSpeedVal lam f ℓ hf p =
    min (threefoldJunctionVal lam f ℓ p) (min (threefoldPairLimitVal lam f ℓ hf 0 1 p)
      (min (threefoldPairLimitVal lam f ℓ hf 0 2 p) (threefoldPairLimitVal lam f ℓ hf 1 2 p))) := by
  rcases exists_branchPt_eq p with ⟨m, hp⟩; rw [← hp]; have hx := coord_nonneg p
  let pv := fun i j ↦ threefoldPairLimitVal lam f ℓ hf i j; let pvj := fun i j ↦ pv i j junctionPt
  have hbr := fun i j ↦ threefoldPairLimitVal_branchPt hlam hf hℓ hctrl i j m hx
  rw [threefoldSpeedVal_branchPt hlam hf hℓ hctrl m hx, threefoldJunctionVal_branchPt hlam hf hℓ
    hctrl m hx, hbr 0 1, hbr 0 2, hbr 1 2]
  have hj : threefoldSpeedVal lam f ℓ hf junctionPt = min (threefoldJunctionVal lam f ℓ junctionPt)
      (min (pvj 0 1) (min (pvj 0 2) (pvj 1 2))) := by
    dsimp only [pvj, pv]; rw [threefoldSpeedVal_junctionPt hlam hf hℓ hctrl,
      threefoldJunctionVal_junctionPt hlam hf hℓ hctrl,
      threefoldPairLimitVal_junctionPt hlam hf hℓ hctrl 0 1,
      threefoldPairLimitVal_junctionPt hlam hf hℓ hctrl 0 2,
      threefoldPairLimitVal_junctionPt hlam hf hℓ hctrl 1 2, threefoldSpeedU0_def]; grind
  have hle := fun {g₁ g₂} (h : g₁ ≤ g₂) ↦ exitValIci_le_of_le_datum (f := f m) (ℓ := ℓ m) (a := 0)
    (x₀ := coord p) hlam (hf m) (hℓ m) h
  refine le_antisymm (le_min (hle (by grind)) (le_min (hle (by grind)) (le_min (hle (by grind))
    (hle (by grind))))) ?_
  rcases min_eq_left_or_exists_sc (u := threefoldJunctionVal lam f ℓ junctionPt) (s0 := pvj 0 1)
    (s1 := pvj 0 2) (s2 := pvj 1 2) with h | h | h | h <;> rw [hj, h] <;> grind
theorem continuous_threefoldSpeedVal : Continuous (threefoldSpeedVal lam f ℓ hf) :=
  (mkExitThreeStar_props hlam hf hℓ hctrl fun k ↦ (min_le_right _ _).trans (min3_sc_le hf k)).2.2.1
theorem isBoundedThreeStar_threefoldSpeedVal : IsBoundedThreeStar (threefoldSpeedVal lam f ℓ hf) :=
  (mkExitThreeStar_props hlam hf hℓ hctrl fun k ↦ (min_le_right _ _).trans (min3_sc_le hf k)).2.2.2
end PairwiseAndSpeedProps
end PairwiseAndSpeedLimits
/-! ### Section 3: Repaired Theorem 4.10 — Pairwise-Kirchhoff HJB Characterization -/
private lemma branchHamiltonian_reflect_eq {A : Type*} (f ℓ : Fin 3 → ℝ → A → ℝ) (j : Fin 3) :
    (fun x p ↦ branchHamiltonian (f j) (ℓ j) (-x) (-p)) =
      branchHamiltonian (fun y a ↦ -f j (-y) a) (fun y a ↦ ℓ j (-y) a) :=
  funext fun x ↦ funext fun p ↦ (branchHamiltonian_reflect (f j) (ℓ j) x p).symm
section Theorem413
variable {A : Type*} [TopologicalSpace A] [MeasurableSpace A] [OpensMeasurableSpace A]
variable {lam : ℝ} {f ℓ : Fin 3 → ℝ → A → ℝ} (hlam : 0 < lam)
  (hf : ∀ m, IsBranchDynamics (f m)) (hℓ : ∀ m, IsBranchCost (ℓ m))
  (hctrl : ∀ m, IsBranchControllable (f m))
include hlam hℓ hctrl
private lemma threefoldSpeedVal_branch_supersol (k : Fin 3) :
    IsViscositySupersolOn lam (branchHamiltonian (f k) (ℓ k)) (Ioi 0)
      (fun x ↦ threefoldSpeedVal lam f ℓ hf (branchPt k x)) :=
  (isExitViscositySupersolIci_iff.mp (isExitViscositySolIci_iff.mp
    (isExitViscositySolIci_exitValIci (a := 0) (g := threefoldSpeedVal lam f ℓ hf junctionPt)
      hlam (hf k) (hℓ k) (isControllableAt_zero_iff.mpr (hctrl k)))).2).2.1.congr fun _ hx ↦
    (threefoldSpeedVal_branchPt hlam hf hℓ hctrl k hx.le).symm
private lemma exists_active_pair_threefoldSpeedVal :
    ∃ i j : Fin 3, i ≠ j ∧ threefoldSpeedVal lam f ℓ hf = threefoldPairLimitVal lam f ℓ hf i j ∧
      threefoldSpeedVal lam f ℓ hf junctionPt = min (threefoldPairVal lam f ℓ i j)
        (min (stateConstraintValIci lam (f j) (ℓ j) (hf j) 0 0)
          (stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0)) := by
  set g := threefoldSpeedVal lam f ℓ hf junctionPt; let pv := fun i j ↦ threefoldPairVal lam f ℓ i j
  let s := fun m : Fin 3 ↦ stateConstraintValIci lam (f m) (ℓ m) (hf m) 0 0
  have hg_eq : g = min (min (pv 0 1) (min (pv 0 2) (pv 1 2))) (min (s 0) (min (s 1) (s 2))) := by
    dsimp only [g, pv]; rw [threefoldSpeedVal_junctionPt hlam hf hℓ hctrl,
      threefoldSpeedU0_eq_min_pairVal hlam hℓ hctrl]
  have hfin : ∀ i j : Fin 3, i ≠ j → g = min (pv i j) (min (s 0) (min (s 1) (s 2))) →
      g = min (pv i j) (min (s j) (s i)) → ∃ i j : Fin 3, i ≠ j ∧
        threefoldSpeedVal lam f ℓ hf = threefoldPairLimitVal lam f ℓ hf i j ∧
        g = min (pv i j) (min (s j) (s i)) := fun i j hij h1 h2 ↦ ⟨i, j, hij, funext fun p ↦ by
    rcases exists_branchPt_eq p with ⟨m, hp⟩; rw [← hp, threefoldSpeedVal_branchPt hlam hf hℓ
      hctrl m (coord_nonneg p), threefoldPairLimitVal_branchPt hlam hf hℓ hctrl i j m
      (coord_nonneg p), threefoldPairLimitVal_junctionPt hlam hf hℓ hctrl i j]
    exact congrArg (fun c ↦ exitValIci lam (f m) (ℓ m) (hf m) 0 c (coord p)) h1, h2⟩
  by_cases hU : min (pv 0 1) (min (pv 0 2) (pv 1 2)) ≤ min (s 0) (min (s 1) (s 2))
  · by_cases h01 : pv 0 1 ≤ min (pv 0 2) (pv 1 2)
    · exact hfin 0 1 (by decide) (by grind) (by grind)
    exact (le_or_gt (pv 0 2) (pv 1 2)).elim (fun _ ↦ hfin 0 2 (by decide) (by grind) (by grind))
      fun _ ↦ hfin 1 2 (by decide) (by grind) (by grind)
  · exact (em (s 0 ≤ s 2 ∨ s 1 ≤ s 2)).elim (fun _ ↦ hfin 0 1 (by decide) (by grind) (by grind))
      fun _ ↦ hfin 0 2 (by decide) (by grind) (by grind)
private lemma threefoldSpeedVal_comp_twoBranchEmbed_eq {i j : Fin 3}
    (hg : threefoldSpeedVal lam f ℓ hf junctionPt = min (threefoldPairVal lam f ℓ i j)
      (min (stateConstraintValIci lam (f j) (ℓ j) (hf j) 0 0)
        (stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0))) :
    (fun x ↦ threefoldSpeedVal lam f ℓ hf (twoBranchEmbed i j x)) =
      twofoldLimitVal lam (f i) (fun y a ↦ -f j (-y) a) (ℓ i) (fun y a ↦ ℓ j (-y) a)
        (hf i) (hf j).reflect := by
  have hg' : threefoldSpeedVal lam f ℓ hf junctionPt =
      min (twofoldConvexVal lam (f i) (fun y a ↦ -f j (-y) a) (ℓ i) (fun y a ↦ ℓ j (-y) a))
        (min (stateConstraintValIic lam (fun y a ↦ -f j (-y) a) (fun y a ↦ ℓ j (-y) a)
            (hf j).reflect 0 0) (stateConstraintValIci lam (f i) (ℓ i) (hf i) 0 0)) := by
    rw [hg, threefoldPairVal_eq_twofoldConvexVal_reflect lam hℓ hctrl i j, twofoldConvexVal_def,
      stateConstraintValIic_eq_reflect lam _ _ (hf j).reflect 0 0, neg_zero]
    simp only [neg_neg]; congr 3; ext c; simp [mem_twofoldA0_iff, neg_zero]
  funext x; rcases le_or_gt 0 x with hx | hx
  · rw [twoBranchEmbed_of_nonneg i j hx, threefoldSpeedVal_branchPt hlam hf hℓ hctrl i hx,
      twofoldLimitVal_of_nonneg _ _ _ _ _ _ _ hx, hg']
  · rw [twoBranchEmbed_of_nonpos i j hx.le, threefoldSpeedVal_branchPt hlam hf hℓ hctrl j
      (neg_nonneg.mpr hx.le), twofoldLimitVal_of_neg _ _ _ _ _ _ _ hx,
      exitValIic_eq_reflect lam _ _ (hf j).reflect 0 _ x, neg_zero, hg']; simp only [neg_neg]
private lemma threefoldSpeedVal_isPairwiseKirchhoffSubsol :
    IsPairwiseKirchhoffSubsol lam (fun m ↦ branchHamiltonian (f m) (ℓ m))
      (threefoldSpeedVal lam f ℓ hf) := by
  set V := threefoldSpeedVal lam f ℓ hf; set g := V junctionPt
  have hVc := continuous_threefoldSpeedVal hlam hf hℓ hctrl
  have hbr : ∀ m x, 0 ≤ x → V (branchPt m x) = exitValIci lam (f m) (ℓ m) (hf m) 0 g x :=
    fun m _ hx ↦ threefoldSpeedVal_branchPt (f := f) (ℓ := ℓ) hlam hf hℓ hctrl m hx
  have hVsub : ∀ m, IsViscositySubsolOn lam (branchHamiltonian (f m) (ℓ m)) (Ioi 0)
      (fun x ↦ V (branchPt m x)) := fun m ↦
    (isExitViscositySubsolIci_iff.mp (isExitViscositySolIci_iff.mp
      (isExitViscositySolIci_exitValIci (a := 0) (g := g) hlam (hf m) (hℓ m)
        (isControllableAt_zero_iff.mpr (hctrl m)))).1).2.1.congr fun _ hx ↦ (hbr m _ hx.le).symm
  have hg_pair : ∀ a b : Fin 3, a ≠ b → g ≤ threefoldPairVal lam f ℓ a b := fun a b hab ↦ by
    wlog hlt : a < b generalizing a b
    · rw [threefoldPairVal_symm]; exact this b a hab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
    have h1 : g ≤ min (threefoldPairVal lam f ℓ 0 1)
        (min (threefoldPairVal lam f ℓ 0 2) (threefoldPairVal lam f ℓ 1 2)) :=
      (threefoldSpeedVal_junctionPt hlam hf hℓ hctrl).trans_le
        ((min_le_left _ _).trans_eq (threefoldSpeedU0_eq_min_pairVal hlam hℓ hctrl))
    fin_cases a <;> fin_cases b <;> first | exact absurd hlt (by decide) | grind
  refine isPairwiseKirchhoffSubsol_iff_forall_twofold.mpr ⟨hVc, fun a b hab ↦
    isTwofoldJunctionSubsol_iff.mpr ⟨hVc.comp (continuous_twoBranchEmbed a b),
      (hVsub a).congr fun _ hx ↦ by rw [twoBranchEmbed_of_nonneg a b hx.le],
      (show IsViscositySubsolOn lam (fun x p ↦ branchHamiltonian (f b) (ℓ b) (-x) (-p)) (Iio 0)
          (fun x ↦ V (branchPt b (-x))) by
        simpa [show Neg.neg ⁻¹' Ioi (0 : ℝ) = Iio 0 from by ext x; simp] using
          (hVsub b).reflect).congr fun _ hx ↦ by
        rw [twoBranchEmbed_of_nonpos a b hx.le], fun φ hφ hmax ↦ ?_⟩⟩
  rw [show V (twoBranchEmbed a b 0) = g by rw [twoBranchEmbed_of_nonneg a b le_rfl, branchPt_zero]]
  by_contra hnot; push Not at hnot; rcases lt_min_iff.mp hnot with ⟨hpos_a, hpos_b⟩
  have hex_neg : ∀ (m : Fin 3) (ψ : ℝ → ℝ), ContDiff ℝ 1 ψ →
      IsLocalMaxOn (fun y ↦ exitValIci lam (f m) (ℓ m) (hf m) 0 g y - ψ y) (Ici 0) 0 →
      0 < lam * g + branchHamiltonian (f m) (ℓ m) 0 (deriv ψ 0) →
      ∃ c : A, f m 0 c < 0 ∧ 0 < lam * g - f m 0 c * deriv ψ 0 - ℓ m 0 c := fun m ψ hψ hm hH ↦ by
    rw [branchHamiltonian_def] at hH; have _ : Nonempty A := (hctrl m).nonempty
    rcases exists_lt_of_lt_csSup (range_nonempty _) (show -lam * g < sSup
      (range fun c : A ↦ -f m 0 c * deriv ψ 0 - ℓ m 0 c) by linarith) with ⟨_, ⟨c, rfl⟩, hc⟩
    refine ⟨c, lt_of_not_ge fun hnn ↦ ?_, by linarith⟩
    have hin := inward_subsol_at_zero_of_dpp (hf m) (hℓ m) hψ hm hnn ⟨1, one_pos, fun t ht ↦ by
      simpa [firstExitIci_eq_top_of_nonneg_control (a := 0) (hf m) measurable_const
        (fun _ _ ↦ hnn) le_rfl] using exitValIci_le_dpp (a := 0) (g := g) (x₀ := 0) hlam (hf m)
        (hℓ m) ht.1.le (fun _ ↦ c) measurable_const⟩
    rw [← hbr m 0 le_rfl, branchPt_zero] at hin; linarith
  have hmax_a : IsLocalMaxOn (fun y ↦ exitValIci lam (f a) (ℓ a) (hf a) 0 g y - φ y) (Ici 0) 0 :=
    Filter.mem_of_superset (Filter.inter_mem (nhdsWithin_le_nhds hmax) self_mem_nhdsWithin)
      fun y ⟨hy, hy0⟩ ↦ by
        change V (twoBranchEmbed a b y) - φ y ≤ V (twoBranchEmbed a b 0) - φ 0 at hy
        rwa [twoBranchEmbed_of_nonneg a b hy0, twoBranchEmbed_of_nonneg a b le_rfl,
          hbr a y hy0, hbr a 0 le_rfl] at hy
  have hmax_b : IsLocalMaxOn (fun y ↦ exitValIci lam (f b) (ℓ b) (hf b) 0 g y -
      (φ ∘ fun p ↦ -p) y) (Ici 0) 0 := by
    filter_upwards [((continuous_neg.tendsto 0).mono_left nhdsWithin_le_nhds |>.trans
      (by rw [neg_zero])) hmax, self_mem_nhdsWithin] with y hy hy0
    change V (twoBranchEmbed a b (-y)) - φ (-y) ≤ V (twoBranchEmbed a b 0) - φ 0 at hy
    rw [twoBranchEmbed_of_nonpos a b (neg_nonpos.mpr hy0), neg_neg,
      twoBranchEmbed_of_nonneg a b le_rfl, branchPt_zero, ← branchPt_zero b,
      hbr b y hy0, hbr b 0 le_rfl] at hy; simpa [Function.comp_def] using hy
  have hd0 : deriv (φ ∘ fun p ↦ -p) 0 = -deriv φ 0 := by
    have hφ0 : HasDerivAt φ (deriv φ 0) (-(0 : ℝ)) := by
      simpa using (hφ.differentiable one_ne_zero (0 : ℝ)).hasDerivAt
    simpa [Function.comp_def] using (hφ0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).deriv
  rcases hex_neg a φ hφ hmax_a hpos_a with ⟨ca, hca, hca_i⟩
  rcases hex_neg b (φ ∘ fun p ↦ -p) (hφ.comp contDiff_neg) hmax_b
    (by rw [hd0]; simpa [neg_zero] using hpos_b) with ⟨cb, hcb, hcb_i⟩; rw [hd0] at hcb_i
  have hsum : (ℓ a 0 ca - lam * g) / (-f a 0 ca) + (ℓ b 0 cb - lam * g) / (-f b 0 cb) < 0 := by
    have ha' := (div_lt_iff₀ (neg_pos.mpr hca)).mpr (by nlinarith : ℓ a 0 ca - lam * g <
      deriv φ 0 * (-f a 0 ca))
    have hb' := (div_lt_iff₀ (neg_pos.mpr hcb)).mpr (by nlinarith : ℓ b 0 cb - lam * g <
      -deriv φ 0 * (-f b 0 cb)); linarith
  have hmul := mul_le_mul_of_nonneg_left ((hg_pair a b hab).trans (threefoldPairVal_le hlam hℓ
    (mem_threefoldPairA0_iff (p := (ca, cb)).mpr ⟨hca.le, hcb.le, Or.inl hca⟩))) hlam.le
  rw [← mul_assoc, mul_one_div_cancel hlam.ne', one_mul] at hmul
  rw [pair_slope_sum_eq hca hcb] at hsum
  have := add_pos (one_div_pos.mpr (neg_pos.mpr hca)) (one_div_pos.mpr (neg_pos.mpr hcb)); nlinarith
/-- **Repaired Theorem 4.10 (`\label{eq:HJBproblem3'}`) — Existence and Active-Pair Viscosity
Solution**: under `[CompactSpace A]` and standing Section 4 hypotheses, `threefoldSpeedVal` always
coincides with `threefoldPairLimitVal` for some pair `i ≠ j` and solves the pairwise-Kirchhoff HJB
problem on `(i, j)`. -/
theorem theorem_4_13_pairwise_kirchhoff_sol [CompactSpace A] :
    ∃ i j : Fin 3, i ≠ j ∧ threefoldSpeedVal lam f ℓ hf = threefoldPairLimitVal lam f ℓ hf i j ∧
      IsPairwiseKirchhoffSolOnPair lam (fun m ↦ branchHamiltonian (f m) (ℓ m)) i j
        (threefoldSpeedVal lam f ℓ hf) := by
  rcases exists_active_pair_threefoldSpeedVal hlam hf hℓ hctrl with ⟨i, j, hij, heq, hg⟩
  refine ⟨i, j, hij, heq, (isPairwiseKirchhoffSolOnPair_iff_twofold hij).mpr
    ⟨threefoldSpeedVal_isPairwiseKirchhoffSubsol hlam hf hℓ hctrl,
     threefoldSpeedVal_branch_supersol hlam hf hℓ hctrl, ?_⟩⟩
  rw [threefoldSpeedVal_comp_twoBranchEmbed_eq hlam hf hℓ hctrl hg,
    branchHamiltonian_reflect_eq f ℓ j]
  exact theorem_3_3_twofold_ishii_sol hlam (hf i) (hf j).reflect (hℓ i) (hℓ j).reflect
    (hctrl i) (hctrl j).reflect
/-- **Repaired Theorem 4.10 (`\label{eq:HJBproblem3'}`) — Maximality**: `threefoldSpeedVal` is the
maximal bounded pairwise-Kirchhoff viscosity subsolution on `ThreeStar`. -/
theorem theorem_4_13_maximal_pairwise_kirchhoff_subsol [CompactSpace A] {u : ThreeStar → ℝ}
    (hu_bdd : IsBoundedThreeStar u) (hu : IsPairwiseKirchhoffSubsol lam
      (fun m ↦ branchHamiltonian (f m) (ℓ m)) u) :
    ∀ p : ThreeStar, u p ≤ threefoldSpeedVal lam f ℓ hf p := by
  rcases exists_active_pair_threefoldSpeedVal hlam hf hℓ hctrl with ⟨i, j, hij, _, hg⟩
  have htwo := hu.to_twofold hij; rw [branchHamiltonian_reflect_eq f ℓ j] at htwo
  have hle_two := theorem_3_5_maximal_subsol hlam (hf i) (hf j).reflect (hℓ i) (hℓ j).reflect
    (hctrl i) (hctrl j).reflect (let ⟨B, hB, h⟩ := isBoundedThreeStar_def u ▸ hu_bdd
      isBoundedOn_iff.mpr ⟨B, hB, fun _ _ ↦ h _⟩) htwo
  rw [← threefoldSpeedVal_comp_twoBranchEmbed_eq hlam hf hℓ hctrl hg] at hle_two
  intro p; rcases exists_branchPt_eq p with ⟨m, hp⟩; rw [← hp]
  exact comparison_Ici_of_le hlam (isRegularHamiltonian1D_branchHamiltonian (hf m) (hℓ m))
    (continuous_threeStar_iff.mp (isPairwiseKirchhoffSubsol_iff.mp hu).1 m)
    (continuous_threeStar_iff.mp (continuous_threefoldSpeedVal hlam hf hℓ hctrl) m)
    (isBoundedThreeStar_iff_forall_branch.mp hu_bdd m) (isBoundedThreeStar_iff_forall_branch.mp
      (isBoundedThreeStar_threefoldSpeedVal hlam hf hℓ hctrl) m)
    ((isPairwiseKirchhoffSubsol_iff.mp hu).2.1 m)
    (threefoldSpeedVal_branch_supersol hlam hf hℓ hctrl m)
    (by simpa [branchPt_zero, twoBranchEmbed_of_nonneg i j le_rfl] using hle_two 0)
    (coord p) (coord_nonneg p)
end Theorem413
/-! ### Section 4: Section 4 Intended-Domain Non-Vacuity Witness -/
/-- Nontrivial intended-domain witness on `A = Set.Icc (-1 : ℝ) 1`, `lam = 1`, `f i x a = a.1`,
`ℓ 0 x a = 1 + a.1`, `ℓ 1 x a = 2 + a.1`, `ℓ 2 x a = 3 + a.1`, discharging all standing Section 4
hypotheses jointly and applying Theorems 4.2, 4.3, 4.8, and 4.10. -/
theorem threefold_intended_domain_witness :
    let A := Set.Icc (-1 : ℝ) 1; let f : Fin 3 → ℝ → A → ℝ := fun _ _ a ↦ a.1
    let ℓ : Fin 3 → ℝ → A → ℝ := fun i _ a ↦ (i.1 + 1 : ℝ) + a.1
    CompactSpace A ∧ ∃ (hf : ∀ i, IsBranchDynamics (f i)),
      (∀ i, IsBranchCost (ℓ i)) ∧ (∀ i, IsBranchControllable (f i)) ∧
      (Continuous (threefoldJunctionVal 1 f ℓ) ∧ IsBoundedThreeStar (threefoldJunctionVal 1 f ℓ)) ∧
      (∀ η > 0, ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, ∀ i : Fin 3, ∀ x ≥ 0,
        |threeThermostatExtVal 1 (fun _ ↦ ε) f ℓ hf i x -
          threefoldJunctionVal 1 f ℓ (branchPt i x)| < η) ∧
      (∀ η > 0, ∃ r₀ > 0, ∀ ε : Fin 3 → ℝ, (∀ i, ε i ∈ Set.Ioo 0 r₀) → ∀ i : Fin 3, ∀ x ≥ 0,
        threefoldNonUnifFreeVal 1 f ℓ (branchPt i x) - η < threeThermostatExtVal 1 ε f ℓ hf i x) ∧
      (∃ i j : Fin 3, i ≠ j ∧ threefoldSpeedVal 1 f ℓ hf = threefoldPairLimitVal 1 f ℓ hf i j ∧
        IsPairwiseKirchhoffSolOnPair 1 (fun m ↦ branchHamiltonian (f m) (ℓ m)) i j
          (threefoldSpeedVal 1 f ℓ hf)) ∧
      (∀ u : ThreeStar → ℝ, IsBoundedThreeStar u →
        IsPairwiseKirchhoffSubsol 1 (fun m ↦ branchHamiltonian (f m) (ℓ m)) u →
        ∀ p : ThreeStar, u p ≤ threefoldSpeedVal 1 f ℓ hf p) := by
  intro A f ℓ; have hcomp : CompactSpace A := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace A := hcomp
  have hf : ∀ i, IsBranchDynamics (f i) := fun _ ↦ isBranchDynamics_iff.mpr
    ⟨continuous_subtype_val.comp continuous_snd, ⟨1, one_pos, fun _ a ↦ abs_le.mpr a.2⟩,
      ⟨1, one_pos, fun _ _ _ ↦ by simp [f]⟩⟩
  have hℓ : ∀ i, IsBranchCost (ℓ i) := fun i ↦ isBranchCost_iff.mpr
    ⟨continuous_const.add (continuous_subtype_val.comp continuous_snd),
      fun _ a ↦ by dsimp only [ℓ]; linarith [a.2.1, (Nat.cast_nonneg i.1 : (0 : ℝ) ≤ i.1)],
      ⟨4, by norm_num, fun _ a ↦ by dsimp only [ℓ]; linarith [a.2.2,
        (show (i.1 : ℝ) ≤ 2 by exact_mod_cast Nat.lt_succ_iff.mp i.2)]⟩,
      ⟨fun _ ↦ 0, continuousOn_const, monotoneOn_const, rfl, fun _ _ _ ↦ by simp [ℓ]⟩⟩
  have hctrl : ∀ i, IsBranchControllable (f i) := fun _ ↦ isBranchControllable_iff.mpr
    ⟨⟨-1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  have h43 := theorem_4_3_threefold_char one_pos hf hℓ hctrl
  exact ⟨hcomp, hf, hℓ, hctrl, ⟨h43.1, h43.2.1⟩, (theorem_4_4_uniform_limit one_pos hf hℓ hctrl).1,
    (theorem_4_9_nonunif_liminf one_pos hf hℓ hctrl).2.2.2.1,
    theorem_4_13_pairwise_kirchhoff_sol one_pos hf hℓ hctrl,
    fun _ ↦ theorem_4_13_maximal_pairwise_kirchhoff_subsol one_pos hf hℓ hctrl⟩
end Papers.arxiv_1710_07160
