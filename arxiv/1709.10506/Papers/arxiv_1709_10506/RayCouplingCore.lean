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

public import Papers.arxiv_1709_10506.ModelLocalization
public import Papers.arxiv_1709_10506.QuantitativeEscapability
public import Papers.arxiv_1709_10506.TreeProjection

public import Papers.arxiv_1709_10506.RayCouplingGraft
import PaperLib.Combinatorics.GraphMinor.TreeAttachment
import TauCeti.Combinatorics.SimpleGraph.Acyclic
import TauCeti.Probability.MarkovChain.MarkovProperty
import TauCeti.Probability.Process.MarkovChain

/-!
# Semi-Infinite Ray Renewal Coupling and Empirical-Measure Comparison

Formalizes (under standard Lean axioms) the local `r`-ball renewal coupling between a `p`-escapable
Bernoulli Growth Random Walk (BGRW) trajectory after hitting `[Q_ℓ, ℓ]` (`tauPath ℓ`) and a BGRW
trajectory started from the tip of the semi-infinite ray `(Q*, v_0)` (`rayBGRWState`), together
with the general post-`τ_ℓ` empirical-measure coupling theorem, the unconditional empirical-mean
comparison bound with sharp truncation `τ_{2r} ∧ (n + 1)`, and the genuine-carrier finite-star
counterexample (`star3BGRWState`) showing why `τ_{2r} ∧ n` fails at `n = 1, r = 2`.

## Main declarations

- `rayHitTime`, `isStoppingTime_rayHitTime`, `rayHitProb`: hitting stopping time `τ*_{ℓ, r}` of
  vertex `2 * m` (`v_m`) on `rayBGRWState` and finite-horizon hitting probability `π(r, n)`.
- `exists_ray_coupling_of_le_hit`: renewal coupling measure `Π` between `treeBGRWLaw μ p` and
  `treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p` controlling asymptotic empirical
  discrepancy on `{rayHitTime (ℓ - r) = ⊤}`.
- `abs_integral_empiricalMeasure_sub_ray_le`: unconditional empirical-mean comparison bound between
  any `p`-escapable measure `μ` and `(Q*, v_0)` with `tauPathMin (2 * r) (n + 1)`.
- `star3BGRWState`, `isFiniteBGRW_star3BGRWState`, `star3TestFun`,
  `samelimit_unrepaired_rhs_lt_lhs_star3`: finite 4-vertex star witness demonstrating that
  replacing `τ_{2r} ∧ (n + 1)` by `τ_{2r} ∧ n` violates the inequality for all `p ∈ ℝ` at
  `n = 1, r = 2`.

## Source correspondence

- `finiteinfinite.tex` (`arXiv:1709.10506`, §6.5, lines 234–341):
  `rayHitProb` (`π(r, n)`, line 243), Lemma 6.4 (`\label{lemma:samelimit}`, parts (a) and (b)).

## Formalization notes

In `finiteinfinite.tex` line 253 (Lemma 6.4(b)), the published numerator `\Ed_{\mu, p}[\tau_{2r}
\wedge n]` omits `+ 1` inside the truncation when `τ_{2r} > n` (compare line 297 / 338, which had
`\tau_{2r} \wedge (n + 1)`): on the finite 4-vertex star `star3BGRWState` at `n = 1, r = 2` with
bounded `2`-local `star3TestFun`, the left-hand side equals `2` while the literal `τ_4 ∧ 1` bound
equals `1` for every `p` (`samelimit_unrepaired_rhs_lt_lhs_star3`). The sharp universal bound holds
with `tauPathMin (2 * r) (n + 1)` (`abs_integral_empiricalMeasure_sub_ray_le`).
-/

public section

namespace Papers.arxiv_1709_10506

open Filter MeasureTheory ProbabilityTheory Set SimpleGraph TauCeti.Probability TopologicalSpace
open scoped ENNReal NNReal Topology

/-! ### 4. Renewal Coupling Measure and Asymptotic Empirical-Measure Agreement -/

private noncomputable def reachSet (s₀ : BGRWState) : ℕ → Set BGRWState
  | 0 => {s₀}
  | t + 1 => ⋃ s ∈ reachSet s₀ t, stepSupportSet s

private lemma finite_reachSet (s₀ : BGRWState) : ∀ t : ℕ, (reachSet s₀ t).Finite
  | 0 => Set.finite_singleton s₀
  | t + 1 => (finite_reachSet s₀ t).biUnion fun s _ ↦ finite_stepSupportSet s

private lemma bgrwKernel_compl_stepSupportSet (p : ℝ) (s : BGRWState) :
    bgrwKernel p s (stepSupportSet s)ᶜ = 0 := by
  have hm : MeasurableSet (stepSupportSet s)ᶜ := (finite_stepSupportSet s).measurableSet.compl
  have hdir : ∀ {s' : BGRWState},
      s' ∈ stepSupportSet s → Measure.dirac s' (stepSupportSet s)ᶜ = 0 := fun {s'} hs' ↦ by
    rw [Measure.dirac_apply' _ hm]; simp [hs']
  have hsum : ∀ {g : ℕ → BGRWState} {I : Finset ℕ} (w : ℝ≥0∞),
      (∀ z ∈ I, g z ∈ stepSupportSet s) →
        (∑ z ∈ I, w • Measure.dirac (g z)) (stepSupportSet s)ᶜ = 0 := fun {g I} w hg ↦ by
    induction I using Finset.induction_on with
    | empty => simp
    | insert a J ha ih =>
      rw [Finset.sum_insert ha, add_apply, smul_apply, hdir (hg a (Finset.mem_insert_self a J)),
        smul_zero, zero_add]
      exact ih fun z hz ↦ hg z (Finset.mem_insert_of_mem hz)
  rw [bgrwKernel_apply p s, add_apply]
  refine add_eq_zero.mpr ⟨by rw [hsum _ fun z hz ↦
    mem_stepSupportSet_iff.mpr (Or.inl ⟨z, hz, rfl⟩)], ?_⟩
  split_ifs
  · rw [smul_apply, hdir (mem_stepSupportSet_iff.mpr (Or.inr (Or.inr rfl))), smul_zero]
  · exact hsum _ fun z hz ↦ mem_stepSupportSet_iff.mpr (Or.inr (Or.inl ⟨z, hz, rfl⟩))

private lemma ae_bgrwStateLaw_step (s₀ : BGRWState) (p : ℝ) :
    ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      ω 0 = s₀ ∧ ∀ t : ℕ, ω t ∈ reachSet s₀ t ∧ ω (t + 1) ∈ stepSupportSet (ω t) := by
  have hbad : ∀ t : ℕ, bgrwStateLaw s₀ p (⋃ s ∈ reachSet s₀ t,
      {ω | ω t = s} ∩ (fun ω ↦ ω (t + 1)) ⁻¹' (stepSupportSet s)ᶜ) = 0 := fun t ↦ by
    refine (measure_biUnion_null_iff (finite_reachSet s₀ t).countable).mpr fun s _ ↦ ?_
    have hinter : {ω : ℕ → BGRWState | ω t = s} ∩
        (fun ω ↦ ω (t + 1)) ⁻¹' (stepSupportSet s)ᶜ =
        (fun ω : ℕ → BGRWState ↦ ω t) ⁻¹' {s} ∩
          (fun ω ↦ ω (t + 1)) ⁻¹' (stepSupportSet s)ᶜ := rfl
    rw [bgrwStateLaw_def, bgrwLaw_def, hinter, Measure.markovChainLaw_inter_preimage_eval_succ
      (Measure.dirac s₀) (bgrwKernel p) t
      (Filtration.adapted_piLE t (measurableSet_singleton s))
      (finite_stepSupportSet s).measurableSet.compl]
    have h0 : ∫⁻ ω in (fun ω : ℕ → BGRWState ↦ ω t) ⁻¹' {s},
        bgrwKernel p (ω t) (stepSupportSet s)ᶜ ∂markovChainLaw (Measure.dirac s₀) (bgrwKernel p) =
        0 := by
      have hm_sub : Measurable fun ω : ℕ → BGRWState ↦
          bgrwKernel p (ω t) (stepSupportSet s)ᶜ :=
        (Kernel.measurable_coe _ (finite_stepSupportSet s).measurableSet.compl).comp
          (measurable_pi_apply t)
      have hae0 : ∀ᵐ ω ∂(markovChainLaw (Measure.dirac s₀) (bgrwKernel p)).restrict
          ((fun ω : ℕ → BGRWState ↦ ω t) ⁻¹' {s}),
          bgrwKernel p (ω t) (stepSupportSet s)ᶜ = 0 := by
        rw [ae_restrict_iff'
          (Filtration.piLE.le t _ (Filtration.adapted_piLE t (measurableSet_singleton s)))]
        refine ae_of_all _ fun ω (hω : ω t = s) ↦ ?_
        rw [hω]; exact bgrwKernel_compl_stepSupportSet p s
      exact (lintegral_eq_zero_iff hm_sub).mpr hae0
    exact h0
  have hae_good : ∀ t : ℕ, ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      ∀ s ∈ reachSet s₀ t, ω t = s → ω (t + 1) ∈ stepSupportSet s := fun t ↦ by
    rw [ae_iff]; convert hbad t using 2
    ext ω; simp [not_forall]
  have hreach : ∀ t : ℕ, ∀ᵐ ω ∂bgrwStateLaw s₀ p,
      ω t ∈ reachSet s₀ t ∧ ω (t + 1) ∈ stepSupportSet (ω t) := by
    have h01 : ∀ t : ℕ, ∀ᵐ ω ∂bgrwStateLaw s₀ p, ω t ∈ reachSet s₀ t := fun t ↦ by
      induction t with
      | zero => filter_upwards [bgrwStateLaw_ae_zero s₀ p] with ω hω using hω
      | succ t ih =>
        filter_upwards [ih, hae_good t] with ω ht hstep
        exact mem_iUnion₂.mpr ⟨ω t, ht, hstep (ω t) ht rfl⟩
    intro t; filter_upwards [h01 t, hae_good t] with ω ht hstep
    exact ⟨ht, hstep (ω t) ht rfl⟩
  exact (bgrwStateLaw_ae_zero s₀ p).and (ae_all_iff.mpr hreach)

private lemma goodRayState_of_rayTrajectory {ℓ r k : ℕ} {ω₂ : ℕ → BGRWState}
    (h0 : ω₂ 0 = rayBGRWState) (hstep : ∀ t, ω₂ (t + 1) ∈ stepSupportSet (ω₂ t))
    (hk : (k : WithTop ℕ) ≤ rayHitTime (ℓ - r) ω₂) : GoodRayState ℓ r (ω₂ k) := by
  induction k with
  | zero => exact h0 ▸ goodRayState_rayBGRWState ℓ r
  | succ j ih =>
    have hlt : (j : WithTop ℕ) < rayHitTime (ℓ - r) ω₂ :=
      lt_of_lt_of_le (Nat.cast_lt.mpr (Nat.lt_succ_self j)) hk
    exact goodRayState_of_mem_stepSupportSet (ih hlt.le) (lt_rayHitTime_iff.mp hlt j le_rfl)
      (hstep j)

private noncomputable def clampRayReach (t : ℕ) (s : BGRWState) : BGRWState := by
  classical exact if s ∈ reachSet rayBGRWState t then s else rayBGRWState

private lemma clampRayReach_zero (s : BGRWState) : clampRayReach 0 s = rayBGRWState := by
  classical
  change (if s ∈ ({rayBGRWState} : Set BGRWState) then s else rayBGRWState) = rayBGRWState
  by_cases h : s = rayBGRWState
  · subst h; simp
  · simp [h]

private lemma clampRayReach_of_mem {t : ℕ} {s : BGRWState} (h : s ∈ reachSet rayBGRWState t) :
    clampRayReach t s = s := by
  classical dsimp [clampRayReach]; exact ite_eq_left h

private lemma measurable_graftState_clampRayReach (ℓ r t : ℕ) :
    Measurable (fun q : RootedTreeClass × BGRWState ↦
      graftState ℓ r q.1 (clampRayReach t q.2)) := by
  classical
  have hhelp : ∀ (F : Set BGRWState), F.Finite →
      Measurable (fun q : RootedTreeClass × BGRWState ↦
        graftState ℓ r q.1 (if q.2 ∈ F then q.2 else rayBGRWState)) := by
    intro F hF; refine Set.Finite.induction_on F hF ?_ fun {a S} _ _ ih ↦ ?_
    · simp only [mem_empty_iff_false, ↓reduceIte]
      exact (continuous_graftState ℓ r rayBGRWState).measurable.comp measurable_fst
    · have hm : Measurable (fun q : RootedTreeClass × BGRWState ↦
          if q.2 = a then graftState ℓ r q.1 a
          else graftState ℓ r q.1 (if q.2 ∈ S then q.2 else rayBGRWState)) :=
        Measurable.ite (measurable_snd (measurableSet_singleton a))
          ((continuous_graftState ℓ r a).measurable.comp measurable_fst) ih
      convert hm using 1
      funext q
      by_cases hqa : q.2 = a <;> simp [hqa]
  exact hhelp (reachSet rayBGRWState t) (finite_reachSet rayBGRWState t)

private lemma measurable_select_nat {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {idx : α → ℕ} (hidx : Measurable idx) {g : ℕ → α → β} (hg : ∀ k, Measurable (g k)) :
    Measurable (fun a ↦ g (idx a) a) := fun B hB ↦ by
  have heq : (fun a ↦ g (idx a) a) ⁻¹' B = ⋃ k : ℕ, ({a | idx a = k} ∩ g k ⁻¹' B) := by
    ext a; simp only [mem_preimage, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun h ↦ ⟨idx a, rfl, h⟩, fun ⟨k, hk, h⟩ ↦ hk.symm ▸ h⟩
  rw [heq]
  exact MeasurableSet.iUnion fun k ↦ (hidx (measurableSet_singleton k)).inter (hg k hB)

private lemma untopD_zero_coe (k : ℕ) : WithTop.untopD 0 (k : WithTop ℕ) = k := rfl

private lemma measurable_untopD_zero {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hle : ∀ k : ℕ, MeasurableSet {a | τ a ≤ (k : WithTop ℕ)})
    (hlt : MeasurableSet {a | τ a < ⊤}) : Measurable (fun a ↦ (τ a).untopD 0) := by
  refine measurable_to_countable' fun k ↦ ?_
  rcases k with _ | k
  · convert (hle 0).union hlt.compl using 1
    ext a; simp only [mem_preimage, mem_singleton_iff, mem_union, mem_ofPred_eq, mem_compl_iff,
      not_lt_top_iff]
    cases h : τ a with
    | top => simp [WithTop.untopD]
    | coe m => simp [untopD_zero_coe]
  · convert (hle (k + 1)).diff (hle k) using 1
    ext a; simp only [mem_preimage, mem_singleton_iff, Set.mem_sdiff, mem_ofPred_eq]
    cases h : τ a with
    | top =>
      have h1 : (⊤ : WithTop ℕ).untopD 0 ≠ k + 1 := by simp [WithTop.untopD]
      have h2 : ¬((⊤ : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ)) :=
        not_le_of_gt (WithTop.natCast_lt_top (k + 1))
      exact iff_of_false h1 (fun ⟨h', _⟩ ↦ h2 h')
    | coe m =>
      change WithTop.untopD 0 (m : WithTop ℕ) = k + 1 ↔
        (m : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ) ∧ ¬(m : WithTop ℕ) ≤ (k : WithTop ℕ)
      simp only [untopD_zero_coe, Nat.cast_le]
      omega

private lemma measurableSet_eq_natCast_of_le {α : Type*} [MeasurableSpace α] {τ : α → WithTop ℕ}
    (hle : ∀ k : ℕ, MeasurableSet {a | τ a ≤ (k : WithTop ℕ)}) (k : ℕ) :
    MeasurableSet {a | τ a = (k : WithTop ℕ)} := by
  rcases k with _ | k
  · convert hle 0 using 1; ext a; simp
  · convert (hle (k + 1)).diff (hle k) using 1
    ext a; simp only [mem_ofPred_eq, Set.mem_sdiff]
    cases h : τ a with
    | top =>
      have h1 : (⊤ : WithTop ℕ) ≠ ((k + 1 : ℕ) : WithTop ℕ) := WithTop.top_ne_coe
      have h2 : ¬((⊤ : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ)) :=
        not_le_of_gt (WithTop.natCast_lt_top (k + 1))
      exact iff_of_false h1 (fun ⟨h', _⟩ ↦ h2 h')
    | coe m =>
      change (m : WithTop ℕ) = ((k + 1 : ℕ) : WithTop ℕ) ↔
        (m : WithTop ℕ) ≤ ((k + 1 : ℕ) : WithTop ℕ) ∧ ¬(m : WithTop ℕ) ≤ (k : WithTop ℕ)
      simp only [Nat.cast_inj, Nat.cast_le]
      omega

private noncomputable def tauNat (ℓ : ℕ) (ω₁ : ℕ → RootedTreeClass) : ℕ :=
  (tauPath ℓ ω₁).untopD 0

private noncomputable def tauState (ℓ : ℕ) (ω₁ : ℕ → RootedTreeClass) : RootedTreeClass :=
  ω₁ (tauNat ℓ ω₁)

private noncomputable def hitNat (m : ℕ) (ω₂ : ℕ → BGRWState) : ℕ :=
  (rayHitTime m ω₂).untopD 0

private noncomputable def hitStart (ℓ r : ℕ)
    (q : (ℕ → RootedTreeClass) × (ℕ → BGRWState)) : RootedTreeClass :=
  graftState ℓ r (tauState ℓ q.1) (clampRayReach (hitNat (ℓ - r) q.2) (q.2 (hitNat (ℓ - r) q.2)))

private lemma measurable_tauNat (ℓ : ℕ) : Measurable (tauNat ℓ) :=
  measurable_untopD_zero (measurableSet_tauPath_le ℓ) (measurableSet_tauPath_lt_top ℓ)

private lemma measurable_hitNat (m : ℕ) : Measurable (hitNat m) :=
  measurable_untopD_zero (measurableSet_rayHitTime_le m) (measurableSet_rayHitTime_lt_top m)

private lemma measurable_tauState (ℓ : ℕ) : Measurable (tauState ℓ) :=
  measurable_select_nat (measurable_tauNat ℓ) measurable_pi_apply

private lemma measurable_hitStart (ℓ r : ℕ) : Measurable (hitStart ℓ r) :=
  measurable_select_nat ((measurable_hitNat (ℓ - r)).comp measurable_snd) fun k ↦
    (measurable_graftState_clampRayReach ℓ r k).comp
      (((measurable_tauState ℓ).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))

private abbrev CplSample :=
  ((ℕ → RootedTreeClass) × (ℕ → BGRWState)) × (ℕ → RootedTreeClass)

private noncomputable def cplPostKernel (p : ℝ) (ℓ r : ℕ) :
    Kernel ((ℕ → RootedTreeClass) × (ℕ → BGRWState)) (ℕ → RootedTreeClass) :=
  (treeBGRWKernel p).markovChainKernel.comap (hitStart ℓ r) (measurable_hitStart ℓ r)

private instance (p : ℝ) (ℓ r : ℕ) : IsMarkovKernel (cplPostKernel p ℓ r) := by
  dsimp only [cplPostKernel]; infer_instance

private noncomputable def cplBaseMeasure (μ : Measure RootedTreeClass) (p : ℝ) (ℓ r : ℕ) :
    Measure CplSample :=
  ((treeBGRWLaw μ p).prod (bgrwStateLaw rayBGRWState p)) ⊗ₘ cplPostKernel p ℓ r

private instance (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ] (p : ℝ) (ℓ r : ℕ) :
    IsProbabilityMeasure (cplBaseMeasure μ p ℓ r) := by
  dsimp only [cplBaseMeasure]; infer_instance

private lemma cplBaseMeasure_map_ω₁ (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    (p : ℝ) (ℓ r : ℕ) :
    (cplBaseMeasure μ p ℓ r).map (fun m : CplSample ↦ m.1.1) = treeBGRWLaw μ p := by
  rw [show (fun m : CplSample ↦ m.1.1) = Prod.fst ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_fst measurable_fst]
  change ((cplBaseMeasure μ p ℓ r).fst).map Prod.fst = _
  rw [cplBaseMeasure, Measure.fst_compProd]; exact Measure.fst_prod

private lemma cplBaseMeasure_map_ω₂ (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    (p : ℝ) (ℓ r : ℕ) :
    (cplBaseMeasure μ p ℓ r).map (fun m : CplSample ↦ m.1.2) = bgrwStateLaw rayBGRWState p := by
  rw [show (fun m : CplSample ↦ m.1.2) = Prod.snd ∘ Prod.fst from rfl,
    ← Measure.map_map measurable_snd measurable_fst]
  change ((cplBaseMeasure μ p ℓ r).fst).map Prod.snd = _
  rw [cplBaseMeasure, Measure.fst_compProd]; exact Measure.snd_prod

private noncomputable def fullSplice (ℓ r : ℕ) (m : CplSample) :
    (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) := by
  classical
  exact (fun t ↦
      if (t : WithTop ℕ) ≤ tauPath ℓ m.1.1 then m.1.1 t
      else
        let k := t - tauNat ℓ m.1.1
        if (k : WithTop ℕ) ≤ rayHitTime (ℓ - r) m.1.2 then
          graftState ℓ r (tauState ℓ m.1.1) (clampRayReach k (m.1.2 k))
        else m.2 (k - hitNat (ℓ - r) m.1.2),
    fun t ↦ (m.1.2 t).toTreeClass)

private lemma withTop_nat_lt_iff_add_one_le {n : ℕ} {x : WithTop ℕ} :
    (n : WithTop ℕ) < x ↔ ((n + 1 : ℕ) : WithTop ℕ) ≤ x := by
  cases x with
  | top => simp
  | coe m =>
    change (n : WithTop ℕ) < (m : WithTop ℕ) ↔ ((n + 1 : ℕ) : WithTop ℕ) ≤ (m : WithTop ℕ)
    simp only [Nat.cast_lt, Nat.cast_le]
    exact Nat.lt_iff_add_one_le

private lemma measurable_fullSplice (ℓ r : ℕ) : Measurable (fullSplice ℓ r) := by
  classical
  refine (measurable_pi_iff.mpr fun t ↦ ?_).prodMk
    (measurable_pi_iff.mpr fun t ↦
      measurable_toTreeClass.comp
        ((measurable_pi_apply t).comp (measurable_snd.comp measurable_fst)))
  have hm_pre : MeasurableSet {m : CplSample | (t : WithTop ℕ) ≤ tauPath ℓ m.1.1} := by
    rcases t with _ | t
    · simp
    · convert ((measurableSet_tauPath_le ℓ t).compl).preimage
        (measurable_fst.comp measurable_fst) using 1
      ext m; simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, not_le]
      exact withTop_nat_lt_iff_add_one_le.symm
  refine Measurable.ite hm_pre
    ((measurable_pi_apply t).comp (measurable_fst.comp measurable_fst)) ?_
  let stepFn : ℕ → CplSample → RootedTreeClass := fun t₁ m' ↦
    if ((t - t₁ : ℕ) : WithTop ℕ) ≤ rayHitTime (ℓ - r) m'.1.2 then
      graftState ℓ r (tauState ℓ m'.1.1) (clampRayReach (t - t₁) (m'.1.2 (t - t₁)))
    else m'.2 (t - t₁ - hitNat (ℓ - r) m'.1.2)
  change Measurable (fun m : CplSample ↦ stepFn (tauNat ℓ m.1.1) m)
  refine measurable_select_nat
    ((measurable_tauNat ℓ).comp (measurable_fst.comp measurable_fst)) fun t₁ ↦ ?_
  have hm_hit :
      MeasurableSet {m : CplSample | ((t - t₁ : ℕ) : WithTop ℕ) ≤ rayHitTime (ℓ - r) m.1.2} := by
    rcases hk : t - t₁ with _ | k'
    · simp
    · convert ((measurableSet_rayHitTime_le (ℓ - r) k').compl).preimage
        (measurable_snd.comp measurable_fst) using 1
      ext m; simp only [mem_ofPred_eq, mem_preimage, mem_compl_iff, not_le]
      exact withTop_nat_lt_iff_add_one_le.symm
  refine Measurable.ite hm_hit
    ((measurable_graftState_clampRayReach ℓ r (t - t₁)).comp
      (((measurable_tauState ℓ).comp (measurable_fst.comp measurable_fst)).prodMk
        ((measurable_pi_apply (t - t₁)).comp (measurable_snd.comp measurable_fst)))) ?_
  let afterHit : ℕ → CplSample → RootedTreeClass := fun k₀ m' ↦ m'.2 (t - t₁ - k₀)
  change Measurable (fun m : CplSample ↦ afterHit (hitNat (ℓ - r) m.1.2) m)
  exact measurable_select_nat
    ((measurable_hitNat (ℓ - r)).comp (measurable_snd.comp measurable_fst))
    fun k₀ ↦ (measurable_pi_apply (t - t₁ - k₀)).comp measurable_snd

private lemma cplBaseMeasure_map_snd (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    (p : ℝ) (ℓ r : ℕ) :
    ((cplBaseMeasure μ p ℓ r).map (fullSplice ℓ r)).map Prod.snd =
      treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p := by
  have hm_to : Measurable (fun ω₂ : ℕ → BGRWState ↦ fun t ↦ (ω₂ t).toTreeClass) :=
    measurable_pi_iff.mpr fun t ↦ measurable_toTreeClass.comp (measurable_pi_apply t)
  rw [Measure.map_map measurable_snd (measurable_fullSplice ℓ r),
    show Prod.snd ∘ fullSplice ℓ r =
      (fun ω₂ : ℕ → BGRWState ↦ fun t ↦ (ω₂ t).toTreeClass) ∘ (Prod.snd ∘ Prod.fst) from rfl,
    ← Measure.map_map hm_to (measurable_snd.comp measurable_fst),
    show (Prod.snd ∘ Prod.fst : CplSample → ℕ → BGRWState) = fun m ↦ m.1.2 from rfl,
    cplBaseMeasure_map_ω₂, bgrwStateLaw_map_toTreeClass]

private lemma cplBaseMeasure_map_fst (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    (p : ℝ) {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) :
    ((cplBaseMeasure μ p ℓ r).map (fullSplice ℓ r)).map Prod.fst = treeBGRWLaw μ p := by
  classical
  set M₀ := cplBaseMeasure μ p ℓ r
  let X : ℕ → CplSample → RootedTreeClass := fun t m ↦ (fullSplice ℓ r m).1 t
  have hXm : ∀ t, Measurable (X t) := fun t ↦
    ((measurable_pi_apply t).comp measurable_fst).comp (measurable_fullSplice ℓ r)
  have hm_traj : Measurable (fun m : CplSample ↦ fun t ↦ X t m) := measurable_pi_iff.mpr hXm
  rw [Measure.map_map measurable_fst (measurable_fullSplice ℓ r),
    show Prod.fst ∘ fullSplice ℓ r = fun m t ↦ X t m from rfl, treeBGRWLaw_def]
  have hfst_M₀ : M₀.map Prod.fst = (treeBGRWLaw μ p).prod (bgrwStateLaw rayBGRWState p) :=
    Measure.fst_compProd _ _
  have hfst_ω₁ := cplBaseMeasure_map_ω₁ μ p ℓ r
  refine Measure.eq_markovChainLaw μ (treeBGRWKernel p) ?_ fun n ↦ ?_
  · rw [Measure.map_map (measurable_pi_apply 0) hm_traj]
    have hX0 : ((fun x : ℕ → RootedTreeClass ↦ x 0) ∘ fun m t ↦ X t m) =
        (fun ω₁ : ℕ → RootedTreeClass ↦ ω₁ 0) ∘ (Prod.fst ∘ Prod.fst) := by
      ext m; dsimp [X, fullSplice]; simp
    rw [hX0, ← Measure.map_map (measurable_pi_apply 0) (measurable_fst.comp measurable_fst),
      show (Prod.fst ∘ Prod.fst : CplSample → ℕ → RootedTreeClass) = fun m ↦ m.1.1 from rfl,
      hfst_ω₁, treeBGRWLaw_def, TauCeti.Probability.markovChainLaw_map_eval_zero]
  · set Q := M₀.map (fun m t ↦ X t m)
    have hQprob : IsProbabilityMeasure Q :=
      (Measure.isProbabilityMeasure_map_iff hm_traj.aemeasurable).mpr inferInstance
    have hm_split : Measurable (fun x : ℕ → RootedTreeClass ↦
        (fun i : Fin (n + 1) ↦ x i.1, x (n + 1))) :=
      (Measurable.of_eval fun i : Fin (n + 1) ↦ measurable_pi_apply i.1).prodMk
        (measurable_pi_apply (n + 1))
    have hQfin : IsFiniteMeasure (Q.map fun x ↦ (fun i : Fin (n + 1) ↦ x i.1, x (n + 1))) :=
      Measure.isFiniteMeasure_map _ _
    refine Measure.ext_prod fun {A C} hA hC ↦ ?_
    let pref : CplSample → (Fin (n + 1) → RootedTreeClass) := fun m i ↦ X i.1 m
    have hpref : Measurable pref := Measurable.of_eval fun i : Fin (n + 1) ↦ hXm i.1
    let E : Set CplSample := pref ⁻¹' A
    have hE : MeasurableSet E := hpref hA
    have hlhs : (Q.map fun x ↦ (fun i : Fin (n + 1) ↦ x i.1, x (n + 1))) (A ×ˢ C) =
        M₀ (E ∩ {m | X (n + 1) m ∈ C}) := by
      rw [Measure.map_apply hm_split (hA.prod hC),
        Measure.map_apply hm_traj (hm_split (hA.prod hC))]
      rfl
    have hrhs : ((Q.map fun x (i : Fin (n + 1)) ↦ x i.1) ⊗ₘ
        (treeBGRWKernel p).comap (fun w : Fin (n + 1) → RootedTreeClass ↦ w (Fin.last n))
          (measurable_pi_apply _)) (A ×ˢ C) =
        ∫⁻ m in E, treeBGRWKernel p (X n m) C ∂M₀ := by
      rw [Measure.compProd_apply_prod hA hC,
        Measure.map_map (Measurable.of_eval fun i : Fin (n + 1) ↦ measurable_pi_apply i.1) hm_traj]
      have hmap_pref : M₀.map ((fun x (i : Fin (n + 1)) ↦ x i.1) ∘ fun m t ↦ X t m) =
          M₀.map pref := rfl
      have hcomap : (fun w : Fin (n + 1) → RootedTreeClass ↦
          ((treeBGRWKernel p).comap (fun u : Fin (n + 1) → RootedTreeClass ↦ u (Fin.last n))
            (measurable_pi_apply (Fin.last n))) w C) =
          (fun x ↦ treeBGRWKernel p x C) ∘ (fun w : Fin (n + 1) → RootedTreeClass ↦
            w (Fin.last n)) := rfl
      rw [hmap_pref, hcomap,
        setLIntegral_map hA ((Kernel.measurable_coe _ hC).comp (measurable_pi_apply (Fin.last n)))
          hpref]
      rfl
    rw [hlhs, hrhs]
    let StepEq (W : Set CplSample) : Prop :=
      M₀ (E ∩ W ∩ {m | X (n + 1) m ∈ C}) = ∫⁻ m in E ∩ W, treeBGRWKernel p (X n m) C ∂M₀
    have hStep_union : ∀ {W₁ W₂ : Set CplSample}, MeasurableSet W₁ → MeasurableSet W₂ →
        Disjoint W₁ W₂ → StepEq W₁ → StepEq W₂ → StepEq (W₁ ∪ W₂) := by
      intro W₁ W₂ hW₁ hW₂ hdisj h₁ h₂; dsimp only [StepEq]
      have hd1 : Disjoint (E ∩ W₁ ∩ {m | X (n + 1) m ∈ C}) (E ∩ W₂ ∩ {m | X (n + 1) m ∈ C}) :=
        hdisj.mono (inter_subset_left.trans inter_subset_right)
          (inter_subset_left.trans inter_subset_right)
      have hd2 : Disjoint (E ∩ W₁) (E ∩ W₂) := hdisj.mono inter_subset_right inter_subset_right
      have hset1 : E ∩ (W₁ ∪ W₂) ∩ {m | X (n + 1) m ∈ C} =
          (E ∩ W₁ ∩ {m | X (n + 1) m ∈ C}) ∪ (E ∩ W₂ ∩ {m | X (n + 1) m ∈ C}) := by
        ext m; simp only [mem_inter_iff, mem_union, mem_ofPred_eq]
        exact ⟨fun ⟨⟨he, hw⟩, hc⟩ ↦ hw.elim (fun h ↦ Or.inl ⟨⟨he, h⟩, hc⟩)
            (fun h ↦ Or.inr ⟨⟨he, h⟩, hc⟩),
          fun h ↦ h.elim (fun ⟨⟨he, h⟩, hc⟩ ↦ ⟨⟨he, Or.inl h⟩, hc⟩)
            (fun ⟨⟨he, h⟩, hc⟩ ↦ ⟨⟨he, Or.inr h⟩, hc⟩)⟩
      have hset2 : E ∩ (W₁ ∪ W₂) = (E ∩ W₁) ∪ (E ∩ W₂) := inter_union_distrib_left E W₁ W₂
      rw [hset1, measure_union hd1 ((hE.inter hW₂).inter (hXm (n + 1) hC)), h₁, h₂, hset2,
        lintegral_union (hE.inter hW₂) hd2]
    have hStep_biUnion : ∀ {I : Finset ℕ} {W : ℕ → Set CplSample},
        (∀ i ∈ I, MeasurableSet (W i)) → (I : Set ℕ).PairwiseDisjoint W →
        (∀ i ∈ I, StepEq (W i)) → StepEq (⋃ i ∈ I, W i) := by
      intro I W hmW hpd hSW
      induction I using Finset.induction_on with
      | empty => simp [StepEq]
      | insert a J ha ih =>
        rw [Finset.set_biUnion_insert]
        refine hStep_union (hmW a (Finset.mem_insert_self a J))
          (Finset.measurableSet_biUnion J fun j hj ↦ hmW j (Finset.mem_insert_of_mem hj))
          (Set.disjoint_iUnion₂_right.mpr fun j hj ↦ hpd (Finset.mem_insert_self a J)
            (Finset.mem_insert_of_mem hj) (fun h ↦ ha (h ▸ hj)))
          (hSW a (Finset.mem_insert_self a J))
          (ih (fun j hj ↦ hmW j (Finset.mem_insert_of_mem hj))
            (hpd.subset (Finset.subset_insert a J))
            (fun j hj ↦ hSW j (Finset.mem_insert_of_mem hj)))
    have hm_tau_eq := measurableSet_eq_natCast_of_le (measurableSet_tauPath_le ℓ)
    have hm_hit_eq := measurableSet_eq_natCast_of_le (measurableSet_rayHitTime_le (ℓ - r))
    let An : Set CplSample := {m | (n : WithTop ℕ) < tauPath ℓ m.1.1}
    let Bn (t₁ : ℕ) : Set CplSample := {m | tauPath ℓ m.1.1 = (t₁ : WithTop ℕ) ∧
      ((n - t₁ : ℕ) : WithTop ℕ) < rayHitTime (ℓ - r) m.1.2}
    let Cn (t₁ k₀ : ℕ) : Set CplSample := {m | tauPath ℓ m.1.1 = (t₁ : WithTop ℕ) ∧
      rayHitTime (ℓ - r) m.1.2 = (k₀ : WithTop ℕ)}
    have hmAn : MeasurableSet An := by
      convert ((measurableSet_tauPath_le ℓ n).compl).preimage
        (measurable_fst.comp measurable_fst) using 1
      ext m; exact (not_le (α := WithTop ℕ)).symm
    have hmBn : ∀ t₁, MeasurableSet (Bn t₁) := fun t₁ ↦ by
      convert ((hm_tau_eq t₁).preimage (measurable_fst.comp measurable_fst)).inter
        (((measurableSet_rayHitTime_le (ℓ - r) (n - t₁)).compl).preimage
          (measurable_snd.comp measurable_fst)) using 1
      ext m; simp [Bn]
    have hmCn : ∀ t₁ k₀, MeasurableSet (Cn t₁ k₀) := fun t₁ k₀ ↦
      ((hm_tau_eq t₁).preimage (measurable_fst.comp measurable_fst)).inter
        ((hm_hit_eq k₀).preimage (measurable_snd.comp measurable_fst))
    have hStepA : StepEq An := by
      let S₁ : Set (ℕ → RootedTreeClass) :=
        {ω₁ | (fun i : Fin (n + 1) ↦ ω₁ i.1) ∈ A} ∩ {ω₁ | (n : WithTop ℕ) < tauPath ℓ ω₁}
      have hS₁_pi : MeasurableSet[Filtration.piLE n] S₁ := by
        have hm_pref : @Measurable (ℕ → RootedTreeClass) (Fin (n + 1) → RootedTreeClass)
            (Filtration.piLE n) _ (fun ω₁ i ↦ ω₁ i.1) :=
          @Measurable.of_eval _ _ _ (Filtration.piLE n) _ _ fun i ↦
            (Filtration.adapted_piLE i.1).mono (Filtration.piLE.mono (Nat.lt_succ_iff.mp i.2))
              le_rfl
        have hlt_pi : MeasurableSet[Filtration.piLE n]
            {ω₁ : ℕ → RootedTreeClass | (n : WithTop ℕ) < tauPath ℓ ω₁} := by
          rw [show {ω₁ : ℕ → RootedTreeClass | (n : WithTop ℕ) < tauPath ℓ ω₁} =
              {ω₁ | tauPath ℓ ω₁ ≤ (n : WithTop ℕ)}ᶜ by ext; exact (not_le (α := WithTop ℕ)).symm]
          exact (isStoppingTime_tauPath ℓ n).compl
        exact (hm_pref hA).inter hlt_pi
      have hS₁ : MeasurableSet S₁ := Filtration.piLE.le n _ hS₁_pi
      have heq_set : E ∩ An = (fun m : CplSample ↦ m.1.1) ⁻¹' S₁ := by
        ext m; simp only [E, An, S₁, mem_inter_iff, mem_preimage, mem_ofPred_eq, pref]
        refine and_congr_left fun hlt ↦ ?_
        have hcongr : (fun i : Fin (n + 1) ↦ X i.1 m) = fun i : Fin (n + 1) ↦ m.1.1 i.1 := by
          ext i; dsimp [X, fullSplice]
          have hi : ((i.1 : ℕ) : WithTop ℕ) ≤ tauPath ℓ m.1.1 :=
            (Nat.cast_le.mpr (Nat.lt_succ_iff.mp i.2)).trans hlt.le
          rw [ite_eq_left hi]
        rw [hcongr]
      have heq_set2 : E ∩ An ∩ {m | X (n + 1) m ∈ C} =
          (fun m : CplSample ↦ m.1.1) ⁻¹' (S₁ ∩ (fun ω₁ ↦ ω₁ (n + 1)) ⁻¹' C) := by
        ext m; simp only [heq_set, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        refine and_congr_right fun ⟨_, hlt⟩ ↦ ?_
        have hle1 : ((n + 1 : ℕ) : WithTop ℕ) ≤ tauPath ℓ m.1.1 :=
          withTop_nat_lt_iff_add_one_le.mp hlt
        dsimp [X, fullSplice]; rw [ite_eq_left hle1]
      dsimp only [StepEq]; rw [heq_set2]
      have hm_f : Measurable (fun m : CplSample ↦ m.1.1) := measurable_fst.comp measurable_fst
      have hL1 : M₀ ((fun m : CplSample ↦ m.1.1) ⁻¹' (S₁ ∩ (fun ω₁ ↦ ω₁ (n + 1)) ⁻¹' C)) =
          (M₀.map (fun m : CplSample ↦ m.1.1)) (S₁ ∩ (fun ω₁ ↦ ω₁ (n + 1)) ⁻¹' C) :=
        (Measure.map_apply hm_f (hS₁.inter ((measurable_pi_apply (n + 1)) hC))).symm
      have hR1 : ∫⁻ x in S₁, treeBGRWKernel p (x n) C ∂(M₀.map (fun m : CplSample ↦ m.1.1)) =
          ∫⁻ m in (fun m : CplSample ↦ m.1.1) ⁻¹' S₁, treeBGRWKernel p (m.1.1 n) C ∂M₀ :=
        setLIntegral_map hS₁ ((Kernel.measurable_coe _ hC).comp (measurable_pi_apply n)) hm_f
      rw [hL1, hfst_ω₁, treeBGRWLaw_def,
        Measure.markovChainLaw_inter_preimage_eval_succ μ (treeBGRWKernel p) n hS₁_pi hC,
        ← treeBGRWLaw_def, ← hfst_ω₁, hR1, ← heq_set]
      refine setLIntegral_congr_fun (hE.inter hmAn) fun m ⟨_, hlt⟩ ↦ ?_
      dsimp [X, fullSplice]; rw [ite_eq_left hlt.le]
    have hStepB : ∀ t₁ ∈ Finset.range (n + 1), StepEq (Bn t₁) := by
      intro t₁ ht₁; have ht₁_le : t₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
      let k := n - t₁
      let gB : (ℕ → RootedTreeClass) → (ℕ → BGRWState) → (Fin (n + 1) → RootedTreeClass) :=
        fun ω₁ ω₂ i ↦ if i.1 ≤ t₁ then ω₁ i.1
          else graftState ℓ r (ω₁ t₁) (clampRayReach (i.1 - t₁) (ω₂ (i.1 - t₁)))
      let fB : (ℕ → RootedTreeClass) → BGRWState → RootedTreeClass :=
        fun ω₁ s' ↦ graftState ℓ r (ω₁ t₁) (clampRayReach (k + 1) s')
      have hfBm : ∀ ω₁, Measurable (fB ω₁) := fun ω₁ ↦
        (measurable_graftState_clampRayReach ℓ r (k + 1)).comp
          (measurable_const.prodMk measurable_id)
      let D₁₂ : Set ((ℕ → RootedTreeClass) × (ℕ → BGRWState)) :=
        {q | gB q.1 q.2 ∈ A ∧ tauPath ℓ q.1 = (t₁ : WithTop ℕ) ∧
          (k : WithTop ℕ) < rayHitTime (ℓ - r) q.2}
      have hgBm : Measurable (fun q : (ℕ → RootedTreeClass) × (ℕ → BGRWState) ↦ gB q.1 q.2) :=
        Measurable.of_eval fun i : Fin (n + 1) ↦ by
          by_cases hi : i.1 ≤ t₁
          · simp only [gB, hi, ↓reduceIte]; exact (measurable_pi_apply i.1).comp measurable_fst
          · simp only [gB, hi, ↓reduceIte]
            exact (measurable_graftState_clampRayReach ℓ r (i.1 - t₁)).comp
              (((measurable_pi_apply (X := fun _ : ℕ ↦ RootedTreeClass) t₁).comp
                measurable_fst).prodMk
                ((measurable_pi_apply (i.1 - t₁)).comp measurable_snd))
      have hm_ray_gt : MeasurableSet {q : (ℕ → RootedTreeClass) × (ℕ → BGRWState) |
          (k : WithTop ℕ) < rayHitTime (ℓ - r) q.2} := by
        convert ((measurableSet_rayHitTime_le (ℓ - r) k).compl).preimage measurable_snd using 1
        ext q; simp
      have hD₁₂m : MeasurableSet D₁₂ :=
        (hgBm hA).inter (((hm_tau_eq t₁).preimage measurable_fst).inter hm_ray_gt)
      have hB_eq : E ∩ Bn t₁ = Prod.fst ⁻¹' D₁₂ := by
        ext m; simp only [E, Bn, D₁₂, mem_inter_iff, mem_preimage, mem_ofPred_eq, pref]
        refine ⟨fun ⟨hAm, htau, hhit⟩ ↦ ⟨?_, htau, hhit⟩, fun ⟨hAm, htau, hhit⟩ ↦ ⟨?_, htau, hhit⟩⟩
          <;> (have htn : tauNat ℓ m.1.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
               have hts : tauState ℓ m.1.1 = m.1.1 t₁ := by simp [tauState, htn]
               have hcg : (fun i : Fin (n + 1) ↦ X i.1 m) = gB m.1.1 m.1.2 := by
                 ext i; dsimp [X, fullSplice, gB]
                 by_cases hi : i.1 ≤ t₁
                 · rw [ite_eq_left (htau ▸ Nat.cast_le.mpr hi), ite_eq_left hi]
                 · rw [ite_eq_right (fun hle ↦ hi (Nat.cast_le.mp (htau ▸ hle))),
                     ite_eq_right hi, htn, hts,
                     ite_eq_left ((Nat.cast_le.mpr (by omega)).trans hhit.le)]
               first | rwa [← hcg] | rwa [hcg])
      have hB_eq2 : E ∩ Bn t₁ ∩ {m | X (n + 1) m ∈ C} =
          Prod.fst ⁻¹' (D₁₂ ∩ {q | fB q.1 (q.2 (k + 1)) ∈ C}) := by
        ext m; simp only [hB_eq, mem_inter_iff, mem_preimage, mem_ofPred_eq]
        refine and_congr_right fun ⟨_, htau, hhit⟩ ↦ ?_
        have htn : tauNat ℓ m.1.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
        have hts : tauState ℓ m.1.1 = m.1.1 t₁ := by simp [tauState, htn]
        have hgt : ¬(((n + 1 : ℕ) : WithTop ℕ) ≤ tauPath ℓ m.1.1) := by
          rw [htau, Nat.cast_le]; omega
        have hle_k : (((n + 1 - t₁ : ℕ) : WithTop ℕ)) ≤ rayHitTime (ℓ - r) m.1.2 := by
          rw [show n + 1 - t₁ = k + 1 by omega]; exact withTop_nat_lt_iff_add_one_le.mp hhit
        dsimp [X, fullSplice, fB]
        rw [ite_eq_right hgt, htn, hts, ite_eq_left hle_k, show n + 1 - t₁ = k + 1 by omega]
      have hm_next : MeasurableSet (D₁₂ ∩ {q | fB q.1 (q.2 (k + 1)) ∈ C}) := by
        refine hD₁₂m.inter (((measurable_graftState_clampRayReach ℓ r (k + 1)).comp
          (((measurable_pi_apply (X := fun _ : ℕ ↦ RootedTreeClass) t₁).comp
            measurable_fst).prodMk
            ((measurable_pi_apply (k + 1)).comp measurable_snd))) hC)
      dsimp only [StepEq]
      rw [hB_eq2, ← Measure.map_apply measurable_fst hm_next, hfst_M₀, Measure.prod_apply hm_next]
      have hkerB_m : Measurable (fun q : (ℕ → RootedTreeClass) × (ℕ → BGRWState) ↦
          treeBGRWKernel p (graftState ℓ r (q.1 t₁) (clampRayReach k (q.2 k))) C) :=
        (Kernel.measurable_coe _ hC).comp ((measurable_graftState_clampRayReach ℓ r k).comp
          (((measurable_pi_apply (X := fun _ : ℕ ↦ RootedTreeClass) t₁).comp
            measurable_fst).prodMk ((measurable_pi_apply k).comp measurable_snd)))
      have hrhsB : ∫⁻ m in E ∩ Bn t₁, treeBGRWKernel p (X n m) C ∂M₀ =
          ∫⁻ q in D₁₂, treeBGRWKernel p (graftState ℓ r (q.1 t₁) (clampRayReach k (q.2 k))) C
            ∂((treeBGRWLaw μ p).prod (bgrwStateLaw rayBGRWState p)) := by
        have hXn : ∀ m ∈ E ∩ Bn t₁,
            X n m = graftState ℓ r (m.1.1 t₁) (clampRayReach k (m.1.2 k)) := by
          intro m ⟨_, htau, hhit⟩
          have htn : tauNat ℓ m.1.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
          have hts : tauState ℓ m.1.1 = m.1.1 t₁ := by simp [tauState, htn]
          obtain ⟨t', ht'eq, hball_t', -⟩ := tauPath_eq_natCast_of_lt_top
            (htau ▸ WithTop.natCast_lt_top t₁)
          cases Nat.cast_injective (ht'eq.symm.trans htau)
          dsimp [X, fullSplice]
          by_cases hnt₁ : n ≤ t₁
          · have hkeq : k = 0 := by omega
            have hne : n = t₁ := by omega
            rw [ite_eq_left (htau ▸ Nat.cast_le.mpr hnt₁), hne, hkeq, clampRayReach_zero,
              graftState_rayBGRWState hr hrℓ hball_t']
          · rw [ite_eq_right (fun hle ↦ hnt₁ (Nat.cast_le.mp (htau ▸ hle))), htn, hts,
              ite_eq_left hhit.le]
        have hmap_bd : ∫⁻ q in D₁₂,
            treeBGRWKernel p (graftState ℓ r (q.1 t₁) (clampRayReach k (q.2 k))) C
              ∂(M₀.map Prod.fst) =
            ∫⁻ m in Prod.fst ⁻¹' D₁₂,
              treeBGRWKernel p (graftState ℓ r (m.1.1 t₁) (clampRayReach k (m.1.2 k))) C ∂M₀ :=
          setLIntegral_map hD₁₂m hkerB_m measurable_fst
        rw [setLIntegral_congr_fun (hE.inter (hmBn t₁)) (fun m hm ↦ by rw [hXn m hm]),
          hB_eq, ← hmap_bd, hfst_M₀]
      rw [hrhsB, ← lintegral_indicator hD₁₂m,
        lintegral_prod _ (hkerB_m.indicator hD₁₂m).aemeasurable]
      refine lintegral_congr fun ω₁ ↦ ?_
      by_cases htau : tauPath ℓ ω₁ = (t₁ : WithTop ℕ)
      · obtain ⟨t', ht'eq, hball_t₁, -⟩ := tauPath_eq_natCast_of_lt_top
          (htau ▸ WithTop.natCast_lt_top t₁)
        cases Nat.cast_injective (ht'eq.symm.trans htau)
        let S₂ : Set (ℕ → BGRWState) :=
          (gB ω₁ ⁻¹' A) ∩ {ω₂ | (k : WithTop ℕ) < rayHitTime (ℓ - r) ω₂}
        have hS₂_pi : MeasurableSet[Filtration.piLE k] S₂ := by
          have hgB_pi : @Measurable (ℕ → BGRWState) (Fin (n + 1) → RootedTreeClass)
              (Filtration.piLE k) _ (gB ω₁) :=
            @Measurable.of_eval _ _ _ (Filtration.piLE k) _ _ fun i ↦ by
              by_cases hi : i.1 ≤ t₁
              · simp only [gB, hi, ↓reduceIte]; exact measurable_const
              · simp only [gB, hi, ↓reduceIte]
                exact (measurable_graftState_clampRayReach ℓ r (i.1 - t₁)).comp
                  (measurable_const.prodMk
                    ((Filtration.adapted_piLE (i.1 - t₁)).mono
                      (Filtration.piLE.mono (by omega)) le_rfl))
          have hle_k : ∀ j ≤ k, @Measurable (ℕ → BGRWState) BGRWState (Filtration.piLE k) _
              (fun ω₂ ↦ ω₂ j) := fun j hj ↦
            (Filtration.adapted_piLE j).mono (Filtration.piLE.mono hj) le_rfl
          have hhit_pi : MeasurableSet[Filtration.piLE k]
              {ω₂ : ℕ → BGRWState | (k : WithTop ℕ) < rayHitTime (ℓ - r) ω₂} := by
            rw [show {ω₂ : ℕ → BGRWState | (k : WithTop ℕ) < rayHitTime (ℓ - r) ω₂} =
                (⋃ j ∈ Finset.range (k + 1), {ω₂ | (ω₂ j).posNat = 2 * (ℓ - r)})ᶜ by
              ext ω₂; simp [Finset.mem_range]]
            exact (Finset.measurableSet_biUnion _ fun j hj ↦
              (measurable_posNat (measurableSet_singleton _)).preimage
                (hle_k j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).compl
          exact (hgB_pi hA).inter hhit_pi
        have hS₂m : MeasurableSet S₂ := Filtration.piLE.le k _ hS₂_pi
        have hslice1 : Prod.mk ω₁ ⁻¹' (D₁₂ ∩ {q | fB q.1 (q.2 (k + 1)) ∈ C}) =
            S₂ ∩ (fun ω₂ ↦ ω₂ (k + 1)) ⁻¹' (fB ω₁ ⁻¹' C) := by
          ext ω₂; simp only [D₁₂, S₂, mem_preimage, mem_inter_iff, mem_ofPred_eq, htau, true_and,
            and_assoc]
        have hslice2 : (fun ω₂ ↦ D₁₂.indicator
            (fun q ↦ treeBGRWKernel p (graftState ℓ r (q.1 t₁) (clampRayReach k (q.2 k))) C)
            (ω₁, ω₂)) = S₂.indicator
            (fun ω₂ ↦ treeBGRWKernel p (graftState ℓ r (ω₁ t₁) (clampRayReach k (ω₂ k))) C) := by
          ext ω₂; by_cases hω₂ : ω₂ ∈ S₂
          · have hD : (ω₁, ω₂) ∈ D₁₂ := ⟨hω₂.1, htau, hω₂.2⟩
            rw [indicator_of_mem hD, indicator_of_mem hω₂]
          · have hD : (ω₁, ω₂) ∉ D₁₂ := fun h ↦ hω₂ ⟨h.1, h.2.2⟩
            rw [indicator_of_notMem hD, indicator_of_notMem hω₂]
        rw [hslice1, hslice2, lintegral_indicator hS₂m, bgrwStateLaw_def, bgrwLaw_def,
          Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac rayBGRWState)
            (bgrwKernel p) k hS₂_pi (hfBm ω₁ hC), ← bgrwLaw_def, ← bgrwStateLaw_def]
        refine setLIntegral_congr_fun_ae hS₂m ?_
        filter_upwards [ae_bgrwStateLaw_step rayBGRWState p] with ω₂ ⟨h0, hst⟩ ⟨_, hhit⟩
        have hgood := goodRayState_of_rayTrajectory h0 (fun t ↦ (hst t).2) hhit.le
        have hne : (ω₂ k).posNat ≠ 2 * (ℓ - r) := lt_rayHitTime_iff.mp hhit k le_rfl
        have hker := bgrwKernel_map_graftState_of_eq_on p hr hrℓ hball_t₁ hgood hne (hfBm ω₁)
          fun s' hs' ↦ by
            dsimp [fB]; rw [clampRayReach_of_mem (mem_iUnion₂.mpr ⟨ω₂ k, (hst k).1, hs'⟩)]
        rw [clampRayReach_of_mem (hst k).1, ← hker, Measure.map_apply (hfBm ω₁) hC]
      · have hslice1 : Prod.mk ω₁ ⁻¹' (D₁₂ ∩ {q | fB q.1 (q.2 (k + 1)) ∈ C}) = ∅ := by
          ext ω₂; simp [D₁₂, htau]
        have hslice2 : (fun ω₂ ↦ D₁₂.indicator
            (fun q ↦ treeBGRWKernel p (graftState ℓ r (q.1 t₁) (clampRayReach k (q.2 k))) C)
            (ω₁, ω₂)) = fun _ ↦ 0 := by ext ω₂; simp [D₁₂, htau]
        rw [hslice1, hslice2, measure_empty, lintegral_zero]
    have hStepC : ∀ t₁ ∈ Finset.range (n + 1),
        ∀ k₀ ∈ Finset.range (n - t₁ + 1), StepEq (Cn t₁ k₀) := by
      intro t₁ ht₁ k₀ hk₀
      have ht₁_le : t₁ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht₁)
      have hk₀_le : k₀ ≤ n - t₁ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk₀)
      let j := n - t₁ - k₀
      let D : Set ((ℕ → RootedTreeClass) × (ℕ → BGRWState)) :=
        {q | tauPath ℓ q.1 = (t₁ : WithTop ℕ) ∧ rayHitTime (ℓ - r) q.2 = (k₀ : WithTop ℕ)}
      let gC : ((ℕ → RootedTreeClass) × (ℕ → BGRWState)) → (ℕ → RootedTreeClass) →
          (Fin (n + 1) → RootedTreeClass) := fun q ζ i ↦
        if i.1 ≤ t₁ then q.1 i.1
        else if i.1 - t₁ ≤ k₀ then
          graftState ℓ r (q.1 t₁) (clampRayReach (i.1 - t₁) (q.2 (i.1 - t₁)))
        else ζ (i.1 - t₁ - k₀)
      have hgC_pi : ∀ q, @Measurable (ℕ → RootedTreeClass) (Fin (n + 1) → RootedTreeClass)
          (Filtration.piLE j) _ (gC q) := fun q ↦
        @Measurable.of_eval _ _ _ (Filtration.piLE j) _ _ fun i : Fin (n + 1) ↦ by
          by_cases hi1 : i.1 ≤ t₁
          · simp only [gC, hi1, ↓reduceIte]; exact measurable_const
          · by_cases hi2 : i.1 - t₁ ≤ k₀
            · simp only [gC, hi1, hi2, ↓reduceIte]; exact measurable_const
            · simp only [gC, hi1, hi2, ↓reduceIte]
              exact (Filtration.adapted_piLE (i.1 - t₁ - k₀)).mono
                (Filtration.piLE.mono (by omega)) le_rfl
      have hpref_eq : ∀ q ∈ D, ∀ ζ, pref (q, ζ) = gC q ζ := fun q ⟨htau, hhit⟩ ζ ↦ by
        have htn : tauNat ℓ q.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
        have hts : tauState ℓ q.1 = q.1 t₁ := by simp [tauState, htn]
        have hhn : hitNat (ℓ - r) q.2 = k₀ := by simp [hitNat, hhit, untopD_zero_coe]
        ext i; dsimp [pref, X, fullSplice, gC]
        by_cases hi1 : i.1 ≤ t₁
        · rw [ite_eq_left (htau ▸ Nat.cast_le.mpr hi1), ite_eq_left hi1]
        · rw [ite_eq_right (fun hle ↦ hi1 (Nat.cast_le.mp (htau ▸ hle))),
            ite_eq_right hi1, htn, hts]
          by_cases hi2 : i.1 - t₁ ≤ k₀
          · rw [ite_eq_left (hhit ▸ Nat.cast_le.mpr hi2), ite_eq_left hi2]
          · rw [ite_eq_right (fun hle ↦ hi2 (Nat.cast_le.mp (hhit ▸ hle))),
              ite_eq_right hi2, hhn]
      have hEC_lhs : ∀ q ∈ D, Prod.mk q ⁻¹' (E ∩ Cn t₁ k₀ ∩ {m | X (n + 1) m ∈ C}) =
          (gC q ⁻¹' A) ∩ (fun ζ ↦ ζ (j + 1)) ⁻¹' C := by
        intro q ⟨htau, hhit⟩; ext ζ
        have htn : tauNat ℓ q.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
        have hhn : hitNat (ℓ - r) q.2 = k₀ := by simp [hitNat, hhit, untopD_zero_coe]
        have hXn1 : X (n + 1) (q, ζ) = ζ (j + 1) := by
          dsimp [X, fullSplice]
          have hgt1 : ¬(((n + 1 : ℕ) : WithTop ℕ) ≤ tauPath ℓ q.1) := by
            rw [htau, Nat.cast_le]; omega
          have hgt2 : ¬(((n + 1 - tauNat ℓ q.1 : ℕ) : WithTop ℕ) ≤ rayHitTime (ℓ - r) q.2) := by
            rw [hhit, htn, Nat.cast_le]; omega
          rw [ite_eq_right hgt1, ite_eq_right hgt2, htn, hhn, show n + 1 - t₁ - k₀ = j + 1 by omega]
        simp [E, Cn, htau, hhit, hpref_eq q ⟨htau, hhit⟩ ζ, hXn1]
      have hEC_not : ∀ q ∉ D, Prod.mk q ⁻¹' (E ∩ Cn t₁ k₀ ∩ {m | X (n + 1) m ∈ C}) = ∅ := by
        intro q hq; ext ζ; simp only [Cn, mem_inter_iff, mem_preimage, mem_ofPred_eq,
          mem_empty_iff_false, iff_false]; rintro ⟨⟨_, h1, h2⟩, _⟩; exact hq ⟨h1, h2⟩
      dsimp only [StepEq]
      have hlhs_eq : M₀ (E ∩ Cn t₁ k₀ ∩ {m | X (n + 1) m ∈ C}) =
          ∫⁻ q, cplPostKernel p ℓ r q (Prod.mk q ⁻¹' (E ∩ Cn t₁ k₀ ∩ {m | X (n + 1) m ∈ C}))
            ∂((treeBGRWLaw μ p).prod (bgrwStateLaw rayBGRWState p)) :=
        Measure.compProd_apply ((hE.inter (hmCn t₁ k₀)).inter (hXm (n + 1) hC))
      have hrhs_eq : ∫⁻ m in E ∩ Cn t₁ k₀, treeBGRWKernel p (X n m) C ∂M₀ =
          ∫⁻ q, ∫⁻ ζ, (E ∩ Cn t₁ k₀).indicator (fun m ↦ treeBGRWKernel p (X n m) C) (q, ζ)
            ∂cplPostKernel p ℓ r q ∂((treeBGRWLaw μ p).prod (bgrwStateLaw rayBGRWState p)) := by
        rw [← lintegral_indicator (hE.inter (hmCn t₁ k₀))]
        exact Measure.lintegral_compProd
          (((Kernel.measurable_coe _ hC).comp (hXm n)).indicator (hE.inter (hmCn t₁ k₀)))
      rw [hlhs_eq, hrhs_eq]
      refine lintegral_congr fun q ↦ ?_
      by_cases hq : q ∈ D
      · obtain ⟨htau, hhit⟩ := hq
        have htn : tauNat ℓ q.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
        have hts : tauState ℓ q.1 = q.1 t₁ := by simp [tauState, htn]
        have hhn : hitNat (ℓ - r) q.2 = k₀ := by simp [hitNat, hhit, untopD_zero_coe]
        obtain ⟨t', ht'eq, hball_t₁, -⟩ := tauPath_eq_natCast_of_lt_top
          (htau ▸ WithTop.natCast_lt_top t₁)
        cases Nat.cast_injective (ht'eq.symm.trans htau)
        have hind_eq : (fun ζ ↦ (E ∩ Cn t₁ k₀).indicator
            (fun m ↦ treeBGRWKernel p (X n m) C) (q, ζ)) =
            (gC q ⁻¹' A).indicator (fun ζ ↦ treeBGRWKernel p (X n (q, ζ)) C) := by
          ext ζ
          by_cases hζ : gC q ζ ∈ A <;> simp [E, Cn, htau, hhit, hpref_eq q ⟨htau, hhit⟩ ζ, hζ]
        have hm_gCA : MeasurableSet (gC q ⁻¹' A) := Filtration.piLE.le j _ (hgC_pi q hA)
        rw [hEC_lhs q ⟨htau, hhit⟩, hind_eq, lintegral_indicator hm_gCA]
        dsimp only [cplPostKernel, Kernel.comap_apply]
        rw [Kernel.markovChainKernel_apply,
          Measure.markovChainLaw_inter_preimage_eval_succ (Measure.dirac (hitStart ℓ r q))
            (treeBGRWKernel p) j (hgC_pi q hA) hC]
        refine setLIntegral_congr_fun_ae hm_gCA ?_
        filter_upwards [TauCeti.Probability.markovChainLaw_dirac_ae_apply_zero
          (κ := treeBGRWKernel p) (hitStart ℓ r q)] with ζ hζ0 _
        congr 1; dsimp [X, fullSplice]
        by_cases hj0 : j = 0
        · have hnt₁ : n - t₁ = k₀ := by omega
          by_cases hn_le : n ≤ t₁
          · have hk0 : k₀ = 0 := by omega
            have hnt₁_eq : n = t₁ := by omega
            rw [ite_eq_left (htau ▸ Nat.cast_le.mpr hn_le), hj0, hζ0]
            dsimp [hitStart]; rw [hts, hhn, hk0, hnt₁_eq, clampRayReach_zero,
              graftState_rayBGRWState hr hrℓ hball_t₁]
          · have hgt1 : ¬((n : WithTop ℕ) ≤ tauPath ℓ q.1) := by rw [htau, Nat.cast_le]; omega
            rw [ite_eq_right hgt1, htn, hts, ite_eq_left (by rw [hhit, Nat.cast_le]; omega),
              hj0, hζ0]
            dsimp [hitStart]; rw [hts, hhn, hnt₁]
        · have hgt1 : ¬((n : WithTop ℕ) ≤ tauPath ℓ q.1) := by rw [htau, Nat.cast_le]; omega
          have hgt2 : ¬(((n - tauNat ℓ q.1 : ℕ) : WithTop ℕ) ≤ rayHitTime (ℓ - r) q.2) := by
            rw [hhit, htn, Nat.cast_le]; omega
          rw [ite_eq_right hgt1, ite_eq_right hgt2, htn, hhn]
      · have hind0 : (fun ζ ↦ (E ∩ Cn t₁ k₀).indicator
            (fun m ↦ treeBGRWKernel p (X n m) C) (q, ζ)) = 0 := by
          ext ζ; have : (q, ζ) ∉ Cn t₁ k₀ := fun h ↦ hq h
          simp [this]
        rw [hEC_not q hq, measure_empty, hind0]; exact lintegral_zero.symm
    let B_all := ⋃ t₁ ∈ Finset.range (n + 1), Bn t₁
    let C_row (t₁ : ℕ) := ⋃ k₀ ∈ Finset.range (n - t₁ + 1), Cn t₁ k₀
    let C_all := ⋃ t₁ ∈ Finset.range (n + 1), C_row t₁
    have hStepB_all : StepEq B_all := hStep_biUnion (fun t₁ _ ↦ hmBn t₁)
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun m hi hj ↦
        hij (Nat.cast_injective (hi.1.symm.trans hj.1))) hStepB
    have hStepC_all : StepEq C_all := hStep_biUnion
      (fun t₁ _ ↦ Finset.measurableSet_biUnion _ fun k₀ _ ↦ hmCn t₁ k₀)
      (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun m hi hj ↦ by
        rcases mem_iUnion₂.mp hi with ⟨_, _, hi1, _⟩
        rcases mem_iUnion₂.mp hj with ⟨_, _, hj1, _⟩
        exact hij (Nat.cast_injective (hi1.symm.trans hj1)))
      (fun t₁ ht₁ ↦ hStep_biUnion (fun k₀ _ ↦ hmCn t₁ k₀)
        (fun i _ j _ hij ↦ Set.disjoint_left.mpr fun m hi hj ↦
          hij (Nat.cast_injective (hi.2.symm.trans hj.2))) (hStepC t₁ ht₁))
    have hdisj_AB : Disjoint An B_all := Set.disjoint_left.mpr fun m hA' hB' ↦ by
      rcases mem_iUnion₂.mp hB' with ⟨t₁, ht₁, htau, _⟩
      have hlt : (n : WithTop ℕ) < tauPath ℓ m.1.1 := hA'
      rw [htau, Nat.cast_lt] at hlt; have := Finset.mem_range.mp ht₁; omega
    have hdisj_ABC : Disjoint (An ∪ B_all) C_all := Set.disjoint_left.mpr fun m hAB hC' ↦ by
      rcases mem_iUnion₂.mp hC' with ⟨t₁, ht₁, hCr⟩
      rcases mem_iUnion₂.mp hCr with ⟨k₀, hk₀, htau, hhit⟩
      rcases hAB with hA' | hB'
      · have hlt : (n : WithTop ℕ) < tauPath ℓ m.1.1 := hA'
        rw [htau, Nat.cast_lt] at hlt; have := Finset.mem_range.mp ht₁; omega
      · rcases mem_iUnion₂.mp hB' with ⟨t₁', _, htau', hhit'⟩
        cases Nat.cast_injective (htau.symm.trans htau')
        rw [hhit, Nat.cast_lt] at hhit'; have := Finset.mem_range.mp hk₀; omega
    have hcover : An ∪ B_all ∪ C_all = univ := by
      ext m; simp only [mem_univ, iff_true]
      by_cases hA' : (n : WithTop ℕ) < tauPath ℓ m.1.1
      · exact Or.inl (Or.inl hA')
      · have hle : tauPath ℓ m.1.1 ≤ (n : WithTop ℕ) := not_lt.mp hA'
        obtain ⟨t₁, htau, -, -⟩ := tauPath_eq_natCast_of_lt_top
          (lt_of_le_of_lt hle (WithTop.natCast_lt_top n))
        have ht₁ : t₁ ∈ Finset.range (n + 1) :=
          Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.cast_le.mp (htau ▸ hle)))
        by_cases hB' : ((n - t₁ : ℕ) : WithTop ℕ) < rayHitTime (ℓ - r) m.1.2
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨t₁, ht₁, htau, hB'⟩))
        · have hle2 : rayHitTime (ℓ - r) m.1.2 ≤ ((n - t₁ : ℕ) : WithTop ℕ) := not_lt.mp hB'
          cases hrh : rayHitTime (ℓ - r) m.1.2 using WithTop.recTopCoe with
          | top => rw [hrh] at hle2; exact absurd hle2 (not_le_of_gt (WithTop.natCast_lt_top _))
          | coe k₀ =>
            have hk0_le : k₀ ≤ n - t₁ := by simpa [hrh] using hle2
            exact Or.inr (mem_iUnion₂.mpr ⟨t₁, ht₁, mem_iUnion₂.mpr
              ⟨k₀, Finset.mem_range.mpr (Nat.lt_succ_of_le hk0_le), htau, hrh⟩⟩)
    have hall := hStep_union (hmAn.union (Finset.measurableSet_biUnion _ fun t₁ _ ↦ hmBn t₁))
      (Finset.measurableSet_biUnion _ fun t₁ _ ↦
        Finset.measurableSet_biUnion _ fun k₀ _ ↦ hmCn t₁ k₀)
      hdisj_ABC (hStep_union hmAn (Finset.measurableSet_biUnion _ fun t₁ _ ↦ hmBn t₁)
        hdisj_AB hStepA hStepB_all) hStepC_all
    change M₀ (E ∩ (An ∪ B_all ∪ C_all) ∩ {m | X (n + 1) m ∈ C}) =
      ∫⁻ m in E ∩ (An ∪ B_all ∪ C_all), treeBGRWKernel p (X n m) C ∂M₀ at hall
    simpa only [hcover, inter_univ] using hall

private lemma ae_treeBall_fullSplice (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    (p : ℝ) {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ) :
    ∀ᵐ m ∂cplBaseMeasure μ p ℓ r, ∀ t₁ : ℕ, tauPath ℓ m.1.1 = (t₁ : WithTop ℕ) →
      ∀ k : ℕ, (k : WithTop ℕ) ≤ rayHitTime (ℓ - r) m.1.2 →
        treeBall r ((fullSplice ℓ r m).1 (t₁ + k)) = treeBall r ((fullSplice ℓ r m).2 k) := by
  have hae₂ := ae_of_ae_map (measurable_snd.comp measurable_fst).aemeasurable
    ((cplBaseMeasure_map_ω₂ μ p ℓ r).symm ▸ ae_bgrwStateLaw_step rayBGRWState p)
  filter_upwards [hae₂] with m ⟨h0, hst⟩ t₁ htau k hk
  obtain ⟨t', ht'eq, hball_t₁, -⟩ := tauPath_eq_natCast_of_lt_top
    (htau ▸ WithTop.natCast_lt_top t₁)
  cases Nat.cast_injective (ht'eq.symm.trans htau)
  have htn : tauNat ℓ m.1.1 = t₁ := by simp [tauNat, htau, untopD_zero_coe]
  have hts : tauState ℓ m.1.1 = m.1.1 t₁ := by simp [tauState, htn]
  rcases k with _ | k
  · have h0' : m.1.2 0 = rayBGRWState := h0
    dsimp [fullSplice]
    rw [ite_eq_left (by simp [htau]), h0', ← graftState_rayBGRWState hr hrℓ hball_t₁]
    exact treeBall_graftState_eq hr hrℓ hball_t₁ (goodRayState_rayBGRWState ℓ r)
  · have hmem : m.1.2 (k + 1) ∈ reachSet rayBGRWState (k + 1) := (hst (k + 1)).1
    dsimp [fullSplice]
    have hgt : ¬(((t₁ + (k + 1) : ℕ) : WithTop ℕ) ≤ tauPath ℓ m.1.1) := by
      rw [htau, Nat.cast_le]; omega
    rw [ite_eq_right hgt, htn, hts, Nat.add_sub_cancel_left, ite_eq_left hk,
      clampRayReach_of_mem hmem]
    exact treeBall_graftState_eq hr hrℓ hball_t₁
      (goodRayState_of_rayTrajectory h0 (fun t ↦ (hst t).2) hk)

private lemma abs_empiricalMeasure_sub_le_of_ball_eq {r n t₁ : ℕ} {ψ : RootedTreeClass → ℝ}
    (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) {q₁ q₂ : ℕ → RootedTreeClass}
    (ht₁ : t₁ ≤ n) (hball : ∀ k ≤ n - t₁, treeBall r (q₁ (t₁ + k)) = treeBall r (q₂ k)) :
    |∫ x, ψ x ∂(empiricalMeasure n q₁ : Measure RootedTreeClass) -
        ∫ x, ψ x ∂(empiricalMeasure n q₂ : Measure RootedTreeClass)| ≤
      2 * B * (t₁ : ℝ) / ((n : ℝ) + 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg (ψ rootTreeClass)).trans (hB rootTreeClass)
  rw [empiricalMeasure_integral, empiricalMeasure_integral, ← mul_sub]
  have hsplit1 : ∑ i ∈ Finset.range (n + 1), ψ (q₁ i) =
      ∑ i ∈ Finset.range t₁, ψ (q₁ i) + ∑ k ∈ Finset.range (n + 1 - t₁), ψ (q₁ (t₁ + k)) := by
    conv_lhs => rw [show n + 1 = t₁ + (n + 1 - t₁) by omega]
    exact Finset.sum_range_add _ t₁ (n + 1 - t₁)
  have hsplit2 : ∑ j ∈ Finset.range (n + 1), ψ (q₂ j) =
      ∑ k ∈ Finset.range (n + 1 - t₁), ψ (q₂ k) +
        ∑ i ∈ Finset.range t₁, ψ (q₂ (n + 1 - t₁ + i)) := by
    conv_lhs => rw [show n + 1 = (n + 1 - t₁) + t₁ by omega]
    exact Finset.sum_range_add _ (n + 1 - t₁) t₁
  have hmid : ∑ k ∈ Finset.range (n + 1 - t₁), ψ (q₁ (t₁ + k)) =
      ∑ k ∈ Finset.range (n + 1 - t₁), ψ (q₂ k) :=
    Finset.sum_congr rfl fun k hk ↦ by
      rw [← hψ (q₁ (t₁ + k)), ← hψ (q₂ k), hball k (by have := Finset.mem_range.mp hk; omega)]
  have hdiff : ∑ i ∈ Finset.range (n + 1), ψ (q₁ i) - ∑ j ∈ Finset.range (n + 1), ψ (q₂ j) =
      ∑ i ∈ Finset.range t₁, (ψ (q₁ i) - ψ (q₂ (n + 1 - t₁ + i))) := by
    rw [hsplit1, hsplit2, hmid, Finset.sum_sub_distrib]; ring
  have hsum_le : |∑ i ∈ Finset.range t₁, (ψ (q₁ i) - ψ (q₂ (n + 1 - t₁ + i)))| ≤
      2 * B * (t₁ : ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ Finset.range t₁, |ψ (q₁ i) - ψ (q₂ (n + 1 - t₁ + i))|
        ≤ ∑ _ ∈ Finset.range t₁, (2 * B) := Finset.sum_le_sum fun i _ ↦
          (abs_sub _ _).trans (by linarith [hB (q₁ i), hB (q₂ (n + 1 - t₁ + i))])
      _ = 2 * B * (t₁ : ℝ) := by simp [mul_comm]
  rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1)),
    div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left hsum_le (by positivity)

private lemma abs_empiricalMeasure_sub_le_two_mul {n : ℕ} {ψ : RootedTreeClass → ℝ}
    {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) (q₁ q₂ : ℕ → RootedTreeClass) :
    |∫ x, ψ x ∂(empiricalMeasure n q₁ : Measure RootedTreeClass) -
        ∫ x, ψ x ∂(empiricalMeasure n q₂ : Measure RootedTreeClass)| ≤ 2 * B := by
  rw [empiricalMeasure_integral, empiricalMeasure_integral, ← mul_sub, ← Finset.sum_sub_distrib,
    abs_mul, abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
  have hsum : |∑ t ∈ Finset.range (n + 1), (ψ (q₁ t) - ψ (q₂ t))| ≤ ((n : ℝ) + 1) * (2 * B) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t ∈ Finset.range (n + 1), |ψ (q₁ t) - ψ (q₂ t)|
        ≤ ∑ _ ∈ Finset.range (n + 1), (2 * B) := Finset.sum_le_sum fun t _ ↦
          (abs_sub _ _).trans (by linarith [hB (q₁ t), hB (q₂ t)])
      _ = ((n : ℝ) + 1) * (2 * B) := by simp [Nat.cast_add, Nat.cast_one]
  exact (mul_le_mul_of_nonneg_left hsum (by positivity)).trans_eq
    (inv_mul_cancel_left₀ (by positivity) (2 * B))

/-- Post-`τ_ℓ` local `r`-ball renewal coupling between `treeBGRWLaw μ p` and the semi-infinite ray
law `treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p`: on `{rayHitTime (ℓ - r) = ⊤}`, the
empirical averages of any bounded `r`-local observable converge to the same limit. -/
theorem exists_ray_coupling_of_le_hit (μ : Measure RootedTreeClass) [IsProbabilityMeasure μ]
    (p : ℝ) (hμ : IsPEscapable p μ) {ℓ r : ℕ} (hr : 1 ≤ r) (hrℓ : r < ℓ)
    {ψ : RootedTreeClass → ℝ} (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    ∃ Q : Measure ((ℕ → RootedTreeClass) × (ℕ → RootedTreeClass)),
      IsProbabilityMeasure Q ∧
        Q.map Prod.fst = treeBGRWLaw μ p ∧
        Q.map Prod.snd = treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p ∧
        1 - (bgrwStateLaw rayBGRWState p).real {ω | rayHitTime (ℓ - r) ω < ⊤} ≤
          Q.real {q | Tendsto (fun n ↦
            |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
              ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|)
            atTop (𝓝 0)} := by
  let M₀ := cplBaseMeasure μ p ℓ r
  let Q := M₀.map (fullSplice ℓ r)
  have hQ_prob : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (measurable_fullSplice ℓ r).aemeasurable).mpr
      inferInstance
  refine ⟨Q, hQ_prob, cplBaseMeasure_map_fst μ p hr hrℓ, cplBaseMeasure_map_snd μ p ℓ r, ?_⟩
  have hB0 : 0 ≤ B := (abs_nonneg (ψ rootTreeClass)).trans (hB rootTreeClass)
  have hae_tau : ∀ᵐ m ∂M₀, tauPath ℓ m.1.1 < ⊤ :=
    ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable
      ((cplBaseMeasure_map_ω₁ μ p ℓ r).symm ▸ isPEscapable_iff.mp hμ ℓ (by omega))
  let GoodM : Set CplSample :=
    {m | ¬rayHitTime (ℓ - r) m.1.2 < ⊤ ∧ tauPath ℓ m.1.1 < ⊤ ∧
      ∀ t₁ : ℕ, tauPath ℓ m.1.1 = (t₁ : WithTop ℕ) →
        ∀ k : ℕ, (k : WithTop ℕ) ≤ rayHitTime (ℓ - r) m.1.2 →
          treeBall r ((fullSplice ℓ r m).1 (t₁ + k)) = treeBall r ((fullSplice ℓ r m).2 k)}
  have hsub : GoodM ⊆ fullSplice ℓ r ⁻¹' {q | Tendsto (fun n ↦
      |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
        ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} := by
    rintro m ⟨hnohit, htau, hball⟩
    have hrh_top : rayHitTime (ℓ - r) m.1.2 = ⊤ := top_unique (not_lt.mp hnohit)
    obtain ⟨t₁, htau_eq, -, -⟩ := tauPath_eq_natCast_of_lt_top htau
    have hlim : Tendsto (fun n : ℕ ↦ 2 * B * (t₁ : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
      (eventually_atTop.mpr ⟨t₁, fun n hn ↦ ?_⟩) hlim
    exact abs_empiricalMeasure_sub_le_of_ball_eq hψ hB hn fun k _ ↦
      hball t₁ htau_eq k (hrh_top ▸ le_top)
  have hψm : Measurable ψ := hψ.continuous.measurable
  have hm_lim : MeasurableSet {q : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) |
      Tendsto (fun n ↦ |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
        ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} := by
    have hd_meas : ∀ n, Measurable (fun q : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) ↦
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) := fun n ↦
      continuous_abs.measurable.comp
        (((measurable_integral_empiricalMeasure n hψm).comp measurable_fst).sub
          ((measurable_integral_empiricalMeasure n hψm).comp measurable_snd))
    have heq : {q : (ℕ → RootedTreeClass) × (ℕ → RootedTreeClass) |
        Tendsto (fun n ↦ |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} =
        ⋂ k : ℕ, ⋃ N : ℕ, ⋂ n : ℕ, ⋂ (_ : N ≤ n), {q |
          |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
            ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)| < ((k : ℝ) + 1)⁻¹} := by
      ext q; simp only [mem_ofPred_eq, mem_iInter, mem_iUnion]
      rw [Metric.tendsto_atTop]
      simp only [Real.dist_eq, sub_zero, abs_abs]
      refine ⟨fun h k ↦ h ((k : ℝ) + 1)⁻¹ (by positivity), fun h ε hε ↦ ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
      obtain ⟨N, hN⟩ := h k
      refine ⟨N, fun n hn ↦ (hN n hn).trans ?_⟩
      rw [inv_lt_comm₀ (by positivity) hε]; linarith
    rw [heq]
    exact MeasurableSet.iInter fun k ↦ MeasurableSet.iUnion fun N ↦
      MeasurableSet.iInter fun n ↦ MeasurableSet.iInter fun _ ↦
        (hd_meas n) (measurableSet_lt measurable_id measurable_const)
  have hM₀_eq : M₀.real GoodM =
      1 - (bgrwStateLaw rayBGRWState p).real {ω | rayHitTime (ℓ - r) ω < ⊤} := by
    have hae_eq : GoodM =ᵐ[M₀] {m : CplSample | ¬rayHitTime (ℓ - r) m.1.2 < ⊤} := by
      filter_upwards [hae_tau, ae_treeBall_fullSplice μ p hr hrℓ] with m h1 h2
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h1, h2⟩⟩
    rw [measureReal_congr hae_eq,
      show {m : CplSample | ¬rayHitTime (ℓ - r) m.1.2 < ⊤} =
        (Prod.snd ∘ Prod.fst) ⁻¹' {ω | rayHitTime (ℓ - r) ω < ⊤}ᶜ from rfl,
      Measure.real_def, ← Measure.map_apply (measurable_snd.comp measurable_fst)
        (measurableSet_rayHitTime_lt_top (ℓ - r)).compl,
      ← Measure.real_def,
      show (Prod.snd ∘ Prod.fst : CplSample → ℕ → BGRWState) = fun m ↦ m.1.2 from rfl,
      cplBaseMeasure_map_ω₂, probReal_compl_eq_one_sub (measurableSet_rayHitTime_lt_top (ℓ - r))]
  rw [show Q.real {q | Tendsto (fun n ↦
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)} =
      M₀.real (fullSplice ℓ r ⁻¹' {q | Tendsto (fun n ↦
        |∫ x, ψ x ∂(empiricalMeasure n q.1 : Measure RootedTreeClass) -
          ∫ x, ψ x ∂(empiricalMeasure n q.2 : Measure RootedTreeClass)|) atTop (𝓝 0)}) by
      rw [Measure.real_def, Measure.map_apply (measurable_fullSplice ℓ r) hm_lim,
        ← Measure.real_def],
    ← hM₀_eq]
  exact measureReal_mono hsub

/-! ### 5. Unconditional Empirical-Mean Comparison Bound -/

/-- Unconditional finite-horizon empirical-mean comparison between any `p`-escapable initial law
`μ` and the semi-infinite ray `(Q*, v_0)` with sharp truncation `tauPathMin (2 * r) (n + 1)`. -/
theorem abs_integral_empiricalMeasure_sub_ray_le (μ : Measure RootedTreeClass)
    [IsProbabilityMeasure μ] (p : ℝ) (hμ : IsPEscapable p μ) (r n : ℕ)
    {ψ : RootedTreeClass → ℝ} (hψ : IsRLocal r ψ) {B : ℝ} (hB : ∀ x, |ψ x| ≤ B) :
    |∫ ω, (∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)) ∂treeBGRWLaw μ p -
        ∫ ω, (∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass))
          ∂treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p| ≤
      2 * B * rayHitProb p r n +
        2 * B * (∫ ω, (tauPathMin (2 * r) (n + 1) ω : ℝ) ∂treeBGRWLaw μ p) / ((n : ℝ) + 1) := by
  have hB0 : 0 ≤ B := (abs_nonneg (ψ rootTreeClass)).trans (hB rootTreeClass)
  rcases eq_or_ne r 0 with rfl | hr0
  · have hconst : ∀ x, ψ x = ψ rootTreeClass := fun x ↦ by
      rw [← hψ x, ← hψ rootTreeClass, treeBall_zero, treeBall_zero]
    have hint_const : ∀ ν : Measure (ℕ → RootedTreeClass), [IsProbabilityMeasure ν] →
        ∫ ω, (∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)) ∂ν =
          ψ rootTreeClass := fun ν _ ↦ by
      simp_rw [hconst, integral_const, probReal_univ, one_smul]
      rw [integral_const, probReal_univ, one_smul]
    rw [hint_const, hint_const, sub_self, abs_zero]
    have hnn : 0 ≤ ∫ ω, (tauPathMin 0 (n + 1) ω : ℝ) ∂treeBGRWLaw μ p :=
      integral_nonneg fun ω ↦ Nat.cast_nonneg _
    exact add_nonneg (mul_nonneg (by positivity) (rayHitProb_nonneg p 0 n))
      (div_nonneg (mul_nonneg (by positivity) hnn) (by positivity))
  · have hr : 1 ≤ r := Nat.one_le_iff_ne_zero.mpr hr0
    have hrℓ : r < 2 * r := by omega
    have hsub_r : 2 * r - r = r := by omega
    let M₀ := cplBaseMeasure μ p (2 * r) r
    have hψm : Measurable ψ := hψ.continuous.measurable
    let empF : (ℕ → RootedTreeClass) → ℝ :=
      fun ω ↦ ∫ x, ψ x ∂(empiricalMeasure n ω : Measure RootedTreeClass)
    have hempF_m : Measurable empF := measurable_integral_empiricalMeasure n hψm
    have hempF_bdd : ∀ ω, |empF ω| ≤ B := fun ω ↦ by
      dsimp [empF]; rw [empiricalMeasure_integral, abs_mul,
        abs_of_pos (inv_pos.mpr (by positivity : (0 : ℝ) < (n : ℝ) + 1))]
      refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun t _ ↦ hB (ω t))) (by positivity)).trans ?_
      simp [Nat.cast_add, Nat.cast_one, inv_mul_cancel_left₀ (by positivity : ((n : ℝ) + 1) ≠ 0)]
    have hfst_M₀ : M₀.map (Prod.fst ∘ fullSplice (2 * r) r) = treeBGRWLaw μ p := by
      rw [← Measure.map_map measurable_fst (measurable_fullSplice (2 * r) r)]
      exact cplBaseMeasure_map_fst μ p hr hrℓ
    have hsnd_M₀ : M₀.map (Prod.snd ∘ fullSplice (2 * r) r) =
        treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p := by
      rw [← Measure.map_map measurable_snd (measurable_fullSplice (2 * r) r)]
      exact cplBaseMeasure_map_snd μ p (2 * r) r
    have hint1 : ∫ ω, empF ω ∂treeBGRWLaw μ p =
        ∫ m, empF (fullSplice (2 * r) r m).1 ∂M₀ := by
      rw [← hfst_M₀,
        integral_map (measurable_fst.comp (measurable_fullSplice (2 * r) r)).aemeasurable
          hempF_m.aestronglyMeasurable]; rfl
    have hint2 : ∫ ω, empF ω ∂treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p =
        ∫ m, empF (fullSplice (2 * r) r m).2 ∂M₀ := by
      rw [← hsnd_M₀,
        integral_map (measurable_snd.comp (measurable_fullSplice (2 * r) r)).aemeasurable
          hempF_m.aestronglyMeasurable]; rfl
    have hint_bdd1 : Integrable (fun m ↦ empF (fullSplice (2 * r) r m).1) M₀ :=
      Integrable.of_bound
        (hempF_m.comp (measurable_fst.comp (measurable_fullSplice (2 * r) r))).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun m ↦ hempF_bdd _)
    have hint_bdd2 : Integrable (fun m ↦ empF (fullSplice (2 * r) r m).2) M₀ :=
      Integrable.of_bound
        (hempF_m.comp (measurable_snd.comp (measurable_fullSplice (2 * r) r))).aestronglyMeasurable
        B (Filter.Eventually.of_forall fun m ↦ hempF_bdd _)
    change |∫ ω, empF ω ∂treeBGRWLaw μ p -
      ∫ ω, empF ω ∂treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p| ≤ _
    rw [hint1, hint2, ← integral_sub hint_bdd1 hint_bdd2]
    refine (abs_integral_le_integral_abs).trans ?_
    let hitSet : Set CplSample := {m | rayHitTime r m.1.2 ≤ (n : WithTop ℕ)}
    have hhitSet_m : MeasurableSet hitSet :=
      (measurableSet_rayHitTime_le r n).preimage (measurable_snd.comp measurable_fst)
    let rhsFun : CplSample → ℝ := fun m ↦
      hitSet.indicator (fun _ ↦ 2 * B) m +
        2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1)
    have hrhs_int1 : Integrable (hitSet.indicator (fun _ : CplSample ↦ 2 * B)) M₀ :=
      (integrable_const (2 * B)).indicator hhitSet_m
    have hm_tau : Measurable (fun m : CplSample ↦
        2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1)) :=
      (measurable_const.mul (measurable_from_top.comp
        ((measurable_tauPathMin (2 * r) (n + 1)).comp
          (measurable_fst.comp measurable_fst)))).div_const _
    have hrhs_int2 : Integrable
        (fun m : CplSample ↦ 2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1)) M₀ :=
      Integrable.of_bound hm_tau.aestronglyMeasurable (2 * B)
        (Filter.Eventually.of_forall fun m ↦ by
        have hle : (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) ≤ (n : ℝ) + 1 := by
          exact_mod_cast tauPathMin_le (2 * r) (n + 1) m.1.1
        have hnn : 0 ≤ 2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1) :=
          div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by positivity)
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact (div_le_iff₀ (by positivity)).mpr (by nlinarith))
    have hae_tau : ∀ᵐ m ∂M₀, tauPath (2 * r) m.1.1 < ⊤ :=
      ae_of_ae_map (measurable_fst.comp measurable_fst).aemeasurable
        ((cplBaseMeasure_map_ω₁ μ p (2 * r) r).symm ▸ isPEscapable_iff.mp hμ (2 * r) (by omega))
    have hae_le : ∀ᵐ m ∂M₀,
        |empF (fullSplice (2 * r) r m).1 - empF (fullSplice (2 * r) r m).2| ≤ rhsFun m := by
      filter_upwards [hae_tau, ae_treeBall_fullSplice μ p hr hrℓ] with m htau hball
      dsimp only [rhsFun]
      by_cases hhit : m ∈ hitSet
      · rw [Set.indicator_of_mem hhit]
        have hnn : 0 ≤ 2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1) :=
          div_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (by positivity)
        exact (abs_empiricalMeasure_sub_le_two_mul hB _ _).trans (le_add_of_nonneg_right hnn)
      · rw [Set.indicator_of_notMem hhit, zero_add]
        have hgt : (n : WithTop ℕ) < rayHitTime (2 * r - r) m.1.2 := by
          rw [hsub_r]; exact not_le.mp hhit
        obtain ⟨t₁, htau_eq, -, -⟩ := tauPath_eq_natCast_of_lt_top htau
        rw [cast_tauPathMin_of_eq_coe htau_eq]
        by_cases ht₁n : t₁ ≤ n
        · have hmin : min (t₁ : ℝ) ((n + 1 : ℕ) : ℝ) = (t₁ : ℝ) :=
            min_eq_left (Nat.cast_le.mpr (by omega))
          rw [hmin]
          exact abs_empiricalMeasure_sub_le_of_ball_eq hψ hB ht₁n fun k hk ↦
            hball t₁ htau_eq k ((Nat.cast_le.mpr (by omega)).trans hgt.le)
        · have hmin : min (t₁ : ℝ) ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by
            rw [min_eq_right (Nat.cast_le.mpr (by omega))]; push_cast; ring
          rw [hmin, mul_div_cancel_right₀ (2 * B) (by positivity)]
          exact abs_empiricalMeasure_sub_le_two_mul hB _ _
    refine (integral_mono_ae (hint_bdd1.sub hint_bdd2).abs
      (hrhs_int1.add hrhs_int2) hae_le).trans_eq ?_
    change ∫ m : CplSample, (hitSet.indicator (fun _ ↦ 2 * B) m +
        2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1)) ∂M₀ = _
    rw [integral_add hrhs_int1 hrhs_int2, integral_indicator_const _ hhitSet_m, smul_eq_mul,
      mul_comm _ (2 * B)]
    have hhit_prob : M₀.real hitSet = rayHitProb p r n := by
      have hω₂ := cplBaseMeasure_map_ω₂ μ p (2 * r) r
      have heq : M₀.real hitSet = (M₀.map (fun m : CplSample ↦ m.1.2)).real
          {ω | rayHitTime r ω ≤ (n : WithTop ℕ)} := by
        have hm12 : Measurable (fun m : CplSample ↦ m.1.2) := measurable_snd.comp measurable_fst
        change (M₀ hitSet).toReal =
          ((M₀.map (fun m : CplSample ↦ m.1.2)) {ω | rayHitTime r ω ≤ (n : WithTop ℕ)}).toReal
        rw [Measure.map_apply hm12 (measurableSet_rayHitTime_le r n)]
        rfl
      rw [rayHitProb_eq_real_rayHitTime_le, ← hω₂, heq]
    have htau_int : ∫ m : CplSample,
        2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1) ∂M₀ =
        2 * B * (∫ ω, (tauPathMin (2 * r) (n + 1) ω : ℝ) ∂treeBGRWLaw μ p) / ((n : ℝ) + 1) := by
      have hm_τ : Measurable (fun ω : ℕ → RootedTreeClass ↦
          (tauPathMin (2 * r) (n + 1) ω : ℝ) * ((n : ℝ) + 1)⁻¹) :=
        (measurable_from_top.comp (measurable_tauPathMin (2 * r) (n + 1))).mul_const _
      have hint_map := integral_map (μ := M₀) (measurable_fst.comp measurable_fst).aemeasurable
        hm_τ.aestronglyMeasurable
      have hω₁ := cplBaseMeasure_map_ω₁ μ p (2 * r) r
      have hint_τ : ∫ m : CplSample, (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) * ((n : ℝ) + 1)⁻¹ ∂M₀ =
          (∫ ω, (tauPathMin (2 * r) (n + 1) ω : ℝ) ∂treeBGRWLaw μ p) * ((n : ℝ) + 1)⁻¹ := by
        rw [← hω₁, ← integral_mul_const]
        exact hint_map.symm
      calc ∫ m : CplSample, 2 * B * (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) / ((n : ℝ) + 1) ∂M₀
          = ∫ m : CplSample,
              (2 * B) * ((tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) * ((n : ℝ) + 1)⁻¹) ∂M₀ := by
            congr 1; ext m; ring
        _ = (2 * B) *
              ∫ m : CplSample, (tauPathMin (2 * r) (n + 1) m.1.1 : ℝ) * ((n : ℝ) + 1)⁻¹ ∂M₀ :=
            integral_const_mul _ _
        _ = (2 * B) *
              ((∫ ω, (tauPathMin (2 * r) (n + 1) ω : ℝ) ∂treeBGRWLaw μ p) * ((n : ℝ) + 1)⁻¹) := by
            rw [hint_τ]
        _ = _ := by ring
    rw [hhit_prob, htau_int]

/-! ### 6. Finite 4-Vertex Star Counterexample for the Unrepaired Truncation `τ_{2r} ∧ n` -/

private def star3Verts : Set ℕ := {v | v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6}

private def star3Graph : SimpleGraph star3Verts where
  Adj u v := u.1 ≠ v.1 ∧ (u.1 = 0 ∨ v.1 = 0)
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma isTree_star3Graph : star3Graph.IsTree where
  preconnected u v := by
    have h0 : ∀ x : star3Verts, star3Graph.Reachable ⟨0, Or.inl rfl⟩ x := fun x ↦ by
      by_cases hx : x.1 = 0
      · exact (Subtype.ext hx : x = ⟨0, Or.inl rfl⟩) ▸ Reachable.refl _
      · exact Adj.reachable ⟨fun h ↦ hx h.symm, Or.inl rfl⟩
    exact (h0 u).symm.trans (h0 v)
  nonempty := ⟨⟨0, Or.inl rfl⟩⟩
  isAcyclic := isAcyclic_of_forall_adj_le_eq (fun v : star3Verts ↦ v.1)
    fun {v u w} hvu hvw huv hwv ↦ Subtype.ext <| by
      rcases hvu with ⟨hne1, hv0 | hu0⟩
      · have hv_z : v.1 = 0 := hv0; omega
      · rcases hvw with ⟨hne2, hv0 | hw0⟩ <;> omega

private lemma finite_star3Verts : star3Verts.Finite :=
  ((({0, 2, 4, 6} : Finset ℕ).finite_toSet)).subset fun v hv ↦ by
    simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff]
    exact hv

/-- Finite 4-vertex star `(K_{1,3}, 0)` on vertex set `{0, 2, 4, 6}` with center `0` adjacent to
leaves `2, 4, 6` and walker at `0`. -/
noncomputable def star3BGRWState : BGRWState where
  verts := star3Verts
  compl_infinite := Set.infinite_of_forall_exists_gt fun n ↦
    ⟨2 * n + 7, ⟨trivial, by rintro (h | h | h | h) <;> omega⟩, by omega⟩
  graph := star3Graph
  isTree := isTree_star3Graph
  locallyFinite :=
    let _ : Fintype star3Verts := finite_star3Verts.fintype
    IsLocallyFinite.of_finite star3Graph
  pos := ⟨0, Or.inl rfl⟩

/-- Vertex set of `star3BGRWState`. -/
@[simp, grind =] theorem verts_star3BGRWState :
    star3BGRWState.verts = {v | v = 0 ∨ v = 2 ∨ v = 4 ∨ v = 6} := by rfl

/-- Initial walker position of `star3BGRWState` is the center `0`. -/
@[simp, grind =] theorem posNat_star3BGRWState : star3BGRWState.posNat = 0 := by rfl

/-- Adjacency relation of `star3BGRWState` on `ℕ`. -/
theorem adjNat_star3BGRWState (u v : ℕ) :
    star3BGRWState.adjNat u v ↔
      u ∈ star3BGRWState.verts ∧ v ∈ star3BGRWState.verts ∧ u ≠ v ∧ (u = 0 ∨ v = 0) := by
  rw [BGRWState.adjNat_def]
  exact ⟨fun ⟨hu, hv, h⟩ ↦ ⟨hu, hv, h.1, h.2⟩, fun ⟨hu, hv, h1, h2⟩ ↦ ⟨hu, hv, h1, h2⟩⟩

/-- `star3BGRWState` is a finite BGRW state. -/
theorem isFiniteBGRW_star3BGRWState : IsFiniteBGRW star3BGRWState :=
  isFiniteBGRW_iff.mpr finite_star3Verts

/-- Bounded `2`-local test observable distinguishing `1`-balls containing a vertex of degree `≥ 3`
(`+1`) from `1`-balls of maximum degree `≤ 2` (`-1`). -/
noncomputable def star3TestFun (x : RootedTreeClass) : ℝ :=
  if 3 ≤ maxBallDeg 1 x then 1 else -1

/-- Definitional expansion of `star3TestFun`. -/
theorem star3TestFun_def :
    star3TestFun = fun x ↦ if 3 ≤ maxBallDeg 1 x then (1 : ℝ) else -1 := by rfl

/-- Pointwise evaluation of `star3TestFun`. -/
@[simp, grind =] theorem star3TestFun_apply (x : RootedTreeClass) :
    star3TestFun x = if 3 ≤ maxBallDeg 1 x then 1 else -1 := by rfl

/-- `star3TestFun` is `2`-local on `RootedTreeClass`. -/
theorem isRLocal_star3TestFun : IsRLocal 2 star3TestFun := fun x ↦ by
  simp only [star3TestFun_apply, maxBallDeg_treeBall_succ 1 x]

/-- `star3TestFun` is uniformly bounded in absolute value by `1`. -/
theorem abs_star3TestFun_le_one (x : RootedTreeClass) : |star3TestFun x| ≤ 1 := by
  rw [star3TestFun_apply]; split_ifs <;> norm_num

/-- On `rayBGRWState`, vertex `v_2 = 4` cannot be reached within `1` step (`π(2, 1) = 0`). -/
theorem rayHitProb_two_one (p : ℝ) : rayHitProb p 2 1 = 0 := by
  rw [rayHitProb_eq_real_rayHitTime_le, Measure.real_def]
  have hnull : bgrwStateLaw rayBGRWState p {ω | rayHitTime 2 ω ≤ ((1 : ℕ) : WithTop ℕ)} = 0 := by
    refine measure_mono_null ?_ (ae_iff.mp (ae_bgrwStateLaw_step rayBGRWState p))
    intro ω hle ⟨h0, hst⟩
    obtain ⟨t, ht1, hpos⟩ := rayHitTime_le_iff.mp hle
    have ht_cases : t = 0 ∨ t = 1 := by omega
    rcases ht_cases with rfl | rfl
    · rw [h0, posNat_rayBGRWState] at hpos; omega
    · have hstep := hst 0; rw [h0] at hstep
      rcases mem_stepSupportSet_iff.mp hstep.2 with ⟨z, hz, heq⟩ | ⟨z, hz, heq⟩ | heq
      · have hzv := rayBGRWState.addLeafAtPos.mem_of_mem_neighborFinsetNat hz
        rw [← heq, rayBGRWState.addLeafAtPos.jumpTo_of_mem hzv, BGRWState.posNat_moveTo] at hpos
        have hz' : z ∈ rayBGRWState.addLeafAtPos.neighborFinsetNat rayBGRWState.posNat := by
          simpa [posNat_rayBGRWState] using hz
        rw [rayBGRWState.neighborFinsetNat_addLeafAtPos_posNat, Finset.mem_insert,
          BGRWState.mem_neighborFinsetNat, posNat_rayBGRWState, adjNat_rayBGRWState] at hz'
        rcases hz' with rfl | ⟨_, _, h2⟩
        · exact rayBGRWState.freshVertex_not_mem_verts (hpos.symm ▸ even_mem_rayBGRWState 2)
        · omega
      · have hzv := rayBGRWState.mem_of_mem_neighborFinsetNat hz
        rw [← heq, rayBGRWState.jumpTo_of_mem hzv, BGRWState.posNat_moveTo] at hpos
        have hz' : z ∈ rayBGRWState.neighborFinsetNat rayBGRWState.posNat := hz
        rw [BGRWState.mem_neighborFinsetNat, posNat_rayBGRWState, adjNat_rayBGRWState] at hz'
        omega
      · rw [heq, posNat_rayBGRWState] at hpos; omega
  exact (congrArg ENNReal.toReal hnull).trans ENNReal.toReal_zero

private lemma three_le_degNat_zero_star3 : 3 ≤ star3BGRWState.degNat 0 := by
  rw [BGRWState.degNat_def]
  have hsub : ({2, 4, 6} : Finset ℕ) ⊆ star3BGRWState.neighborFinsetNat 0 := fun v hv ↦ by
    rw [BGRWState.mem_neighborFinsetNat, adjNat_star3BGRWState, verts_star3BGRWState]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> simp [mem_ofPred_eq]
  have hcard : ({2, 4, 6} : Finset ℕ).card = 3 := by simp
  exact hcard ▸ Finset.card_le_card hsub

private lemma star3TestFun_stepSupport_star3 {s : BGRWState}
    (hs : s ∈ stepSupportSet star3BGRWState) : star3TestFun s.toTreeClass = 1 := by
  rw [star3TestFun_apply, ite_eq_left_iff]
  intro hlt; exfalso; apply hlt; rw [le_maxBallDeg_toTreeClass_iff]
  rcases mem_stepSupportSet_iff.mp hs with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | rfl
  · set sa := star3BGRWState.addLeafAtPos
    have hz' : z ∈ sa.neighborFinsetNat sa.posNat := by rwa [star3BGRWState.posNat_addLeafAtPos]
    have hzv := sa.mem_of_mem_neighborFinsetNat hz'
    have h0v : 0 ∈ (sa.jumpTo z).verts := by
      rw [sa.jumpTo_of_mem hzv, BGRWState.verts_moveTo, star3BGRWState.verts_addLeafAtPos]
      exact mem_insert_of_mem _ (Or.inl rfl)
    refine ⟨0, h0v, ?_, ?_⟩
    · rw [sa.jumpTo_of_mem hzv, BGRWState.posNat_moveTo]
      have hadj : (sa.moveTo z hzv).adjNat z 0 := by
        rw [BGRWState.adjNat_moveTo]
        exact BGRWState.adjNat_symm (posNat_star3BGRWState ▸ star3BGRWState.posNat_addLeafAtPos ▸
          sa.mem_neighborFinsetNat.mp hz')
      exact ((sa.moveTo z hzv).distNat_eq_one_iff_adjNat.mpr hadj).le
    · have hsub : star3BGRWState.neighborFinsetNat 0 ⊆ (sa.jumpTo z).neighborFinsetNat 0 := by
        intro v hv; rw [sa.jumpTo_of_mem hzv, BGRWState.mem_neighborFinsetNat,
          BGRWState.adjNat_moveTo, star3BGRWState.adjNat_addLeafAtPos]
        exact Or.inl (star3BGRWState.mem_neighborFinsetNat.mp hv)
      rw [BGRWState.degNat_def]
      exact three_le_degNat_zero_star3.trans
        (star3BGRWState.degNat_def 0 ▸ Finset.card_le_card hsub)
  · have hzv := star3BGRWState.mem_of_mem_neighborFinsetNat hz
    refine ⟨0, by rw [star3BGRWState.jumpTo_of_mem hzv, BGRWState.verts_moveTo]; exact Or.inl rfl,
      ?_, ?_⟩
    · rw [star3BGRWState.jumpTo_of_mem hzv, BGRWState.posNat_moveTo]
      have hadj : (star3BGRWState.moveTo z hzv).adjNat z 0 := by
        rw [BGRWState.adjNat_moveTo]
        exact BGRWState.adjNat_symm (posNat_star3BGRWState ▸
          star3BGRWState.mem_neighborFinsetNat.mp hz)
      exact ((star3BGRWState.moveTo z hzv).distNat_eq_one_iff_adjNat.mpr hadj).le
    · have heq : (star3BGRWState.jumpTo z).neighborFinsetNat 0 =
          star3BGRWState.neighborFinsetNat 0 := by
        ext v; rw [star3BGRWState.jumpTo_of_mem hzv, BGRWState.mem_neighborFinsetNat,
          BGRWState.adjNat_moveTo, BGRWState.mem_neighborFinsetNat]
      rw [BGRWState.degNat_def, heq, ← BGRWState.degNat_def]; exact three_le_degNat_zero_star3
  · exact ⟨0, Or.inl rfl, by simp, three_le_degNat_zero_star3⟩

private lemma degNat_ray_le_two (u : ℕ) : rayBGRWState.degNat u ≤ 2 := by
  rw [BGRWState.degNat_def]
  have hsub : rayBGRWState.neighborFinsetNat u ⊆ {u - 2, u + 2} := fun v hv ↦ by
    rw [BGRWState.mem_neighborFinsetNat, adjNat_rayBGRWState] at hv
    simp only [Finset.mem_insert, Finset.mem_singleton]; omega
  exact (Finset.card_le_card hsub).trans ((Finset.card_insert_le _ _).trans (by simp))

private lemma degNat_ray_zero : rayBGRWState.degNat 0 = 1 := by
  rw [BGRWState.degNat_def]
  have heq : rayBGRWState.neighborFinsetNat 0 = {2} := by
    ext v; rw [BGRWState.mem_neighborFinsetNat, adjNat_rayBGRWState, Finset.mem_singleton]
    refine ⟨fun ⟨_, _, h⟩ ↦ by omega, fun hv ↦ ?_⟩
    subst hv; exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, Or.inl rfl⟩
  rw [heq, Finset.card_singleton]

private lemma star3TestFun_stepSupport_ray {s : BGRWState}
    (hs : s ∈ stepSupportSet rayBGRWState) : star3TestFun s.toTreeClass = -1 := by
  rw [star3TestFun_apply, ite_eq_right_iff]
  intro hge; exfalso
  have hle2 : maxBallDeg 1 s.toTreeClass ≤ 2 := by
    rw [maxBallDeg_toTreeClass_le_iff]; intro u _ _
    rcases mem_stepSupportSet_iff.mp hs with ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩ | rfl
    · set ra := rayBGRWState.addLeafAtPos
      have hz' : z ∈ ra.neighborFinsetNat ra.posNat := by rwa [rayBGRWState.posNat_addLeafAtPos]
      have hzv := ra.mem_of_mem_neighborFinsetNat hz'
      have hnb_eq : (ra.jumpTo z).neighborFinsetNat u = ra.neighborFinsetNat u := by
        ext v; rw [ra.jumpTo_of_mem hzv, BGRWState.mem_neighborFinsetNat,
          BGRWState.adjNat_moveTo, BGRWState.mem_neighborFinsetNat]
      rw [BGRWState.degNat_def, hnb_eq]
      by_cases hu0 : u = 0
      · subst hu0; rw [← posNat_rayBGRWState, rayBGRWState.neighborFinsetNat_addLeafAtPos_posNat]
        exact (Finset.card_insert_le _ _).trans
          (by rw [posNat_rayBGRWState, ← BGRWState.degNat_def, degNat_ray_zero])
      · by_cases huf : u = rayBGRWState.freshVertex
        · subst huf
          have hsub : ra.neighborFinsetNat rayBGRWState.freshVertex ⊆ {0} := fun v hv ↦ by
            rw [BGRWState.mem_neighborFinsetNat, rayBGRWState.adjNat_addLeafAtPos,
              posNat_rayBGRWState] at hv
            rcases hv with hadj | ⟨_, hv0⟩ | ⟨h0, _⟩
            · exact (rayBGRWState.freshVertex_not_mem_verts
                (rayBGRWState.adjNat_mem_left hadj)).elim
            · exact Finset.mem_singleton.mpr hv0
            · exact (rayBGRWState.freshVertex_ne_posNat
                (posNat_rayBGRWState.symm ▸ h0)).elim |> False.elim
          exact (Finset.card_le_card hsub).trans (by simp)
        · have hsub : ra.neighborFinsetNat u ⊆ rayBGRWState.neighborFinsetNat u := fun v hv ↦ by
            rw [BGRWState.mem_neighborFinsetNat, rayBGRWState.adjNat_addLeafAtPos,
              posNat_rayBGRWState] at hv
            rcases hv with hadj | ⟨h1, _⟩ | ⟨h1, h2⟩
            · exact rayBGRWState.mem_neighborFinsetNat.mpr hadj
            · exact (huf h1).elim
            · exact (hu0 h1).elim
          exact (Finset.card_le_card hsub).trans (rayBGRWState.degNat_def u ▸ degNat_ray_le_two u)
    · have hzv := rayBGRWState.mem_of_mem_neighborFinsetNat hz
      have hnb_eq : (rayBGRWState.jumpTo z).neighborFinsetNat u =
          rayBGRWState.neighborFinsetNat u := by
        ext v; rw [rayBGRWState.jumpTo_of_mem hzv, BGRWState.mem_neighborFinsetNat,
          BGRWState.adjNat_moveTo, BGRWState.mem_neighborFinsetNat]
      rw [BGRWState.degNat_def, hnb_eq, ← BGRWState.degNat_def]; exact degNat_ray_le_two u
    · exact degNat_ray_le_two u
  omega

/-- Genuine-carrier discrepancy at `n = 1, r = 2` for `star3BGRWState` and `star3TestFun`: the
empirical-mean difference with `(Q*, v_0)` equals `2` for every `p : ℝ`, whereas the unrepaired
truncation `tauPathMin 4 1` bounds the right-hand side by `1 < 2`. -/
theorem samelimit_unrepaired_rhs_lt_lhs_star3 (p : ℝ) :
    (|∫ ω, (∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass))
          ∂treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p -
        ∫ ω, (∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass))
          ∂treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p| = 2) ∧
      (2 * 1 * rayHitProb p 2 1 +
          2 * 1 * (∫ ω, (tauPathMin 4 1 ω : ℝ)
            ∂treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p) / ((1 : ℝ) + 1) ≤ 1) := by
  have hm_fun : Measurable (fun ω : ℕ → RootedTreeClass ↦
      ∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass)) :=
    measurable_integral_empiricalMeasure 1 isRLocal_star3TestFun.continuous.measurable
  have hm_proj : Measurable (fun ω : ℕ → BGRWState ↦ fun t ↦ (ω t).toTreeClass) :=
    measurable_pi_iff.mpr fun t ↦ measurable_toTreeClass.comp (measurable_pi_apply t)
  constructor
  · have hstar : ∫ ω, (∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass))
        ∂treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p = 1 := by
      rw [← bgrwStateLaw_map_toTreeClass star3BGRWState p,
        integral_map hm_proj.aemeasurable hm_fun.aestronglyMeasurable]
      have hae : (fun ω : ℕ → BGRWState ↦
          ∫ x, star3TestFun x ∂(empiricalMeasure 1 (fun t ↦ (ω t).toTreeClass) :
            Measure RootedTreeClass)) =ᵐ[bgrwStateLaw star3BGRWState p] fun _ ↦ (1 : ℝ) := by
        filter_upwards [ae_bgrwStateLaw_step star3BGRWState p] with ω ⟨h0, hst⟩
        rw [empiricalMeasure_integral, Finset.sum_range_succ, Finset.sum_range_one, h0,
          star3TestFun_stepSupport_star3 (mem_stepSupportSet_iff.mpr (Or.inr (Or.inr rfl))),
          star3TestFun_stepSupport_star3 (h0 ▸ (hst 0).2)]
        norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    have hray : ∫ ω, (∫ x, star3TestFun x ∂(empiricalMeasure 1 ω : Measure RootedTreeClass))
        ∂treeBGRWLaw (Measure.dirac rayBGRWState.toTreeClass) p = -1 := by
      rw [← bgrwStateLaw_map_toTreeClass rayBGRWState p,
        integral_map hm_proj.aemeasurable hm_fun.aestronglyMeasurable]
      have hae : (fun ω : ℕ → BGRWState ↦
          ∫ x, star3TestFun x ∂(empiricalMeasure 1 (fun t ↦ (ω t).toTreeClass) :
            Measure RootedTreeClass)) =ᵐ[bgrwStateLaw rayBGRWState p] fun _ ↦ (-1 : ℝ) := by
        filter_upwards [ae_bgrwStateLaw_step rayBGRWState p] with ω ⟨h0, hst⟩
        rw [empiricalMeasure_integral, Finset.sum_range_succ, Finset.sum_range_one, h0,
          star3TestFun_stepSupport_ray (mem_stepSupportSet_iff.mpr (Or.inr (Or.inr rfl))),
          star3TestFun_stepSupport_ray (h0 ▸ (hst 0).2)]
        norm_num
      rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
    rw [hstar, hray]; norm_num
  · rw [rayHitProb_two_one]
    have hint_le : ∫ ω, (tauPathMin 4 1 ω : ℝ)
        ∂treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p ≤ 1 := by
      have hm_τ : Measurable (fun ω : ℕ → RootedTreeClass ↦ (tauPathMin 4 1 ω : ℝ)) :=
        measurable_from_top.comp (measurable_tauPathMin 4 1)
      have hint_b : Integrable (fun ω ↦ (tauPathMin 4 1 ω : ℝ))
          (treeBGRWLaw (Measure.dirac star3BGRWState.toTreeClass) p) :=
        Integrable.of_bound hm_τ.aestronglyMeasurable 1
          (Filter.Eventually.of_forall fun ω ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact_mod_cast tauPathMin_le 4 1 ω)
      exact (integral_mono hint_b (integrable_const (1 : ℝ)) fun ω ↦ by
        exact_mod_cast tauPathMin_le 4 1 ω).trans_eq
        (by rw [integral_const, probReal_univ, one_smul])
    linarith

end Papers.arxiv_1709_10506
