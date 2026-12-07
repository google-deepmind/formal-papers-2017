module

public import Papers.arxiv_1712_02466.Defs
public import Papers.arxiv_1712_02466.CapacityConverse

/-!
# Entropy Identities for Capacity-Achieving Coded PIR Schemes

Conditional entropy identities for capacity-achieving $[N, K]$ MDS coded private information
retrieval schemes (`Section 3.1`), together with the conditional law entropy formula for arbitrary
functions of unconditioned records given $(\mathcal{W}_\Lambda, \mathcal{Q})$.

## Main declarations

- `condEntropyBaseQ_of_cond_law_W_compl`: conditional entropy formula for functions of
  $(\mathcal{W}_\Lambda, \mathcal{S}, \mathcal{W}_{[M] \setminus \Lambda})$ given
  $(\mathcal{W}_\Lambda, \mathcal{Q})$.
- `condEntropyBaseQ_A_all_sub_given_W_theta`: $H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{Q}) -
  H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\theta, \mathcal{Q}) = L$.
- `condEntropyBaseQ_A_all_le_downloadSize`:
  $H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{Q}) \le D(\theta)$.
- `capacityAchieving_params_pos`: parameter positivity and MDS dimension bounds for
  capacity-achieving coded PIR schemes.
- `capacityAchieving_condEntropyBaseQ_A_all`,
  `capacityAchieving_condEntropyBaseQ_A_all_given_W_theta`,
  `capacityAchieving_condEntropyBaseQ_A_all_given_W_compl`: conditional entropy identities for
  capacity-achieving coded PIR schemes (`Lemma 4`, Eqs. (18)–(20)).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v3`):
- Section 3.1 (`Lemma 4`): `capacityAchieving_condEntropyBaseQ_A_all` (Eq. (18)),
  `capacityAchieving_condEntropyBaseQ_A_all_given_W_theta` (Eq. (19)),
  `capacityAchieving_condEntropyBaseQ_A_all_given_W_compl` (Eq. (20)).
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

open scoped Papers.arxiv_1712_02466

/-! ### Conditional law entropy helper -/

section EntropyFiberHelpers

variable (F : Type*) [Fintype F]
variable {Ω X Y : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X]
  [Fintype Y] [MeasurableSpace Y]

private lemma condEntropyReal_eq_sum_pmf (ρ : Measure (X × Y)) (q : Y → PMF X)
    (hq : ∀ (y : Y) (x : X), ρ.real {(x, y)} = ρ.snd.real {y} * (q y x).toReal) :
    InformationTheory.condEntropyReal ρ =
      ∑ y : Y, ρ.snd.real {y} * InformationTheory.pmfShannonEntropyReal (q y) := by
  rw [InformationTheory.condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [InformationTheory.pmfShannonEntropyReal_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [hq y x]
  by_cases hy : ρ.snd.real {y} = 0
  · simp [hy]
  · by_cases hx : (q y x).toReal = 0
    · simp [hx]
    · have hmul_ne : ρ.snd.real {y} * (q y x).toReal ≠ 0 := mul_ne_zero hy hx
      rw [Real.log_div hy hmul_ne, Real.log_mul hy hx, Real.negMulLog]
      ring

private lemma condEntropyBaseQ_eq_sum_pmf {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    (hU : AEMeasurable U P) (hV : AEMeasurable V P) (q : Y → PMF X)
    (hq : ∀ (y : Y) (x : X),
      (P.map fun ω ↦ (U ω, V ω)).real {(x, y)} = (P.map V).real {y} * (q y x).toReal) :
    condEntropyBaseQ F U V P =
      (∑ y : Y, (P.map V).real {y} * InformationTheory.pmfShannonEntropyReal (q y)) /
        Real.log (Fintype.card F) := by
  rw [condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_def,
    condEntropyReal_eq_sum_pmf _ q (fun y x ↦ by
      rw [Measure.snd_map_prodMk₀ hU hV]
      exact hq y x),
    Measure.snd_map_prodMk₀ hU hV]

end EntropyFiberHelpers

/-! ### Identities for capacity-achieving coded PIR schemes (`Section 3.1`) -/

section CapacityAchievingIdentities

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  {M N K Ltilde : ℕ}

private abbrev WAllType (F : Type*) (M K Ltilde : ℕ) :=
  Fin M → Matrix (Fin K) (Fin Ltilde) F

private abbrev WSubType (F : Type*) {M : ℕ} (Λ : Finset (Fin M)) (K Ltilde : ℕ) :=
  ↥Λ → Matrix (Fin K) (Fin Ltilde) F

private def splitWEquiv {M K Ltilde : ℕ} (Λ : Finset (Fin M)) :
    WAllType F M K Ltilde ≃
      WSubType F Λ K Ltilde × WSubType F (Finset.univ \ Λ) K Ltilde where
  toFun w := (fun j ↦ w j.1, fun j ↦ w j.1)
  invFun p j :=
    if hj : j ∈ Λ then p.1 ⟨j, hj⟩
    else p.2 ⟨j, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
  left_inv w := by
    ext j r c
    dsimp
    split_ifs <;> rfl
  right_inv p := by
    rcases p with ⟨w₁, w₂⟩
    ext ⟨j, hj⟩ r c
    · simp [hj]
    · have hj' : j ∉ Λ := (Finset.mem_sdiff.mp hj).2
      simp [hj']

private def qAllDet (P_sch : CodedPIRScheme F M N K Ltilde) (s : P_sch.Seed) :
    (Fin M × Fin N → P_sch.Query) × P_sch.Seed :=
  (fun p ↦ P_sch.que p.1 s p.2, s)

private noncomputable def schemeJointPMF (P_sch : CodedPIRScheme F M N K Ltilde) :
    PMF (WAllType F M K Ltilde × P_sch.Seed) :=
  (PMF.uniformFintype (WAllType F M K Ltilde)).prod P_sch.pS

private lemma map_W_S_eq_schemeJointPMF (P_sch : CodedPIRScheme F M N K Ltilde) :
    P_sch.P.map (fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω)) =
      (schemeJointPMF P_sch).toMeasure :=
  P_sch.law_W_S

private lemma map_of_W_S (P_sch : CodedPIRScheme F M N K Ltilde)
    {Z : Type*} [MeasurableSpace Z]
    (Φ : WAllType F M K Ltilde × P_sch.Seed → Z) :
    P_sch.P.map (fun ω ↦ Φ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω)) =
      ((schemeJointPMF P_sch).map Φ).toMeasure := by
  have hcomp : (fun ω ↦ Φ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω)) =
      Φ ∘ (fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω)) := rfl
  rw [hcomp, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
    map_W_S_eq_schemeJointPMF, PMF.toMeasure_map _ _ Measurable.of_discrete]

private lemma prob_splitW_Q_all_singleton (P_sch : CodedPIRScheme F M N K Ltilde)
    [DecidableEq P_sch.Query] (Λ : Finset (Fin M))
    (w₁ : WSubType F Λ K Ltilde) (w₂ : WSubType F (Finset.univ \ Λ) K Ltilde)
    (qAll : Fin M × Fin N → P_sch.Query) (s : P_sch.Seed) :
    (P_sch.P.map fun ω ↦
      ((fun j : ↥Λ ↦ P_sch.W j.1 ω, fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω),
        P_sch.Q_all ω)).real {((w₁, w₂), (qAll, s))} =
      if qAll = fun p : Fin M × Fin N ↦ P_sch.que p.1 s p.2 then
        (Fintype.card (WSubType F Λ K Ltilde) : ℝ)⁻¹ *
          ((Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) : ℝ)⁻¹ * (P_sch.pS s).toReal)
      else 0 := by
  classical
  let Φ : WAllType F M K Ltilde × P_sch.Seed →
      (WSubType F Λ K Ltilde × WSubType F (Finset.univ \ Λ) K Ltilde) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    fun p ↦ (splitWEquiv Λ p.1, qAllDet P_sch p.2)
  have hmap : (P_sch.P.map fun ω ↦ ((fun j : ↥Λ ↦ P_sch.W j.1 ω,
      fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω), P_sch.Q_all ω)) =
      P_sch.P.map (fun ω ↦ Φ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω)) := rfl
  rw [hmap, map_of_W_S, Measure.real,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), PMF.map_apply]
  have hcard : Fintype.card (WAllType F M K Ltilde) =
      Fintype.card (WSubType F Λ K Ltilde) *
        Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) :=
    (Fintype.card_congr (splitWEquiv Λ)).trans (Fintype.card_prod _ _)
  by_cases hq : qAll = fun p : Fin M × Fin N ↦ P_sch.que p.1 s p.2
  · subst hq
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim),
      tsum_eq_single ((splitWEquiv Λ).symm (w₁, w₂), s)]
    · simp only [Φ, qAllDet, Equiv.apply_symm_apply]
      split_ifs
      · simp only [schemeJointPMF, PMF.prod_apply, PMF.uniformFintype_apply,
          ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, hcard, Nat.cast_mul,
          mul_inv]
        ring
      · contradiction
    · intro ⟨w', s'⟩ hne
      split_ifs with heq
      · exfalso
        apply hne
        simp only [Φ, Prod.mk.injEq, qAllDet] at heq
        rcases heq with ⟨hw', _, hs'⟩
        subst hs'
        have h1 : (splitWEquiv Λ).symm (w₁, w₂) = w' :=
          (Equiv.symm_apply_eq (splitWEquiv Λ)).mpr hw'
        exact Prod.ext h1.symm rfl
      · rfl
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hq h).elim), tsum_fintype,
      Finset.sum_eq_zero, ENNReal.toReal_zero]
    intro ⟨w', s'⟩ _
    split_ifs with heq
    · exfalso
      apply hq
      simp only [Φ, Prod.mk.injEq, qAllDet] at heq
      rcases heq with ⟨_, hq', hs'⟩
      subst hs'
      exact hq'
    · rfl

private lemma prob_W_sub_Q_all_singleton (P_sch : CodedPIRScheme F M N K Ltilde)
    [DecidableEq P_sch.Query] (Λ : Finset (Fin M)) (w₁ : WSubType F Λ K Ltilde)
    (qAll : Fin M × Fin N → P_sch.Query) (s : P_sch.Seed) :
    (P_sch.P.map fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)).real {(w₁, (qAll, s))} =
      if qAll = fun p : Fin M × Fin N ↦ P_sch.que p.1 s p.2 then
        (Fintype.card (WSubType F Λ K Ltilde) : ℝ)⁻¹ * (P_sch.pS s).toReal
      else 0 := by
  classical
  have hm : (P_sch.P.map fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
      (P_sch.P.map fun ω ↦ ((fun j : ↥Λ ↦ P_sch.W j.1 ω,
        fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω), P_sch.Q_all ω)).map
        (fun z ↦ (z.1.1, z.2)) := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hm, Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
  have hpre : ((fun z : (WSubType F Λ K Ltilde × WSubType F (Finset.univ \ Λ) K Ltilde) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ↦ (z.1.1, z.2)) ⁻¹' {(w₁, (qAll, s))}) =
      ((Finset.univ.image fun w₂ : WSubType F (Finset.univ \ Λ) K Ltilde ↦
        ((w₁, w₂), (qAll, s))) : Set _) := by
    ext ⟨⟨a, b⟩, c⟩
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.coe_image,
      Finset.coe_univ, Set.image_univ, Set.mem_range]
    constructor
    · rintro ⟨rfl, rfl⟩
      exact ⟨b, ⟨⟨rfl, rfl⟩, rfl⟩⟩
    · rintro ⟨w₂, ⟨⟨rfl, rfl⟩, rfl⟩⟩
      exact ⟨rfl, rfl⟩
  rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2)]
  have hterm : ∀ w₂ : WSubType F (Finset.univ \ Λ) K Ltilde,
      ((P_sch.P.map fun ω ↦ ((fun j : ↥Λ ↦ P_sch.W j.1 ω,
        fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω), P_sch.Q_all ω))
        {((w₁, w₂), (qAll, s))}).toReal =
      if qAll = fun p : Fin M × Fin N ↦ P_sch.que p.1 s p.2 then
        (Fintype.card (WSubType F Λ K Ltilde) : ℝ)⁻¹ *
          ((Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) : ℝ)⁻¹ * (P_sch.pS s).toReal)
      else 0 := fun w₂ ↦ prob_splitW_Q_all_singleton P_sch Λ w₁ w₂ qAll s
  simp_rw [hterm]
  by_cases hq : qAll = fun p : Fin M × Fin N ↦ P_sch.que p.1 s p.2
  · rw [ite_eq_left_iff.mpr (fun h ↦ (h hq).elim)]
    simp_rw [ite_eq_left_iff.mpr (fun h ↦ (h hq).elim)]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    set c₁ : ℝ := (Fintype.card (WSubType F Λ K Ltilde) : ℝ)
    set c₂ : ℝ := (Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) : ℝ)
    have hc₂ : c₂ ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    calc c₂ * (c₁⁻¹ * (c₂⁻¹ * (P_sch.pS s).toReal))
        = (c₂ * c₂⁻¹) * (c₁⁻¹ * (P_sch.pS s).toReal) := by ring
      _ = 1 * (c₁⁻¹ * (P_sch.pS s).toReal) := by rw [mul_inv_cancel₀ hc₂]
      _ = c₁⁻¹ * (P_sch.pS s).toReal := one_mul _
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hq h).elim)]
    simp_rw [ite_eq_right_iff.mpr (fun h ↦ (hq h).elim), Finset.sum_const_zero]

/-- Conditional base-$q$ Shannon entropy of any function
`g (W_Λ) S (W_{[M] \ Λ})` given `(W_Λ, Q)` expressed via the uniform conditional law on the
unconditioned records `W_{[M] \ Λ}`. -/
theorem condEntropyBaseQ_of_cond_law_W_compl (P_sch : CodedPIRScheme F M N K Ltilde)
    (Λ : Finset (Fin M)) {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X]
    (g : (↥Λ → Matrix (Fin K) (Fin Ltilde) F) → P_sch.Seed →
      (↥(Finset.univ \ Λ) → Matrix (Fin K) (Fin Ltilde) F) → X) :
    condEntropyBaseQ F
      (fun ω ↦ g (fun j : ↥Λ ↦ P_sch.W j.1 ω) (P_sch.S ω)
        (fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω))
      (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      (∑ w₁ : ↥Λ → Matrix (Fin K) (Fin Ltilde) F, ∑ s : P_sch.Seed,
        (Fintype.card (↥Λ → Matrix (Fin K) (Fin Ltilde) F) : ℝ)⁻¹ * (P_sch.pS s).toReal *
          InformationTheory.pmfShannonEntropyReal
            ((PMF.uniformFintype
              (↥(Finset.univ \ Λ) → Matrix (Fin K) (Fin Ltilde) F)).map (g w₁ s))) /
        Real.log (Fintype.card F) := by
  classical
  let U := fun ω ↦ g (fun j : ↥Λ ↦ P_sch.W j.1 ω) (P_sch.S ω)
    (fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω)
  let V := fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)
  let q : WSubType F Λ K Ltilde × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) → PMF X :=
    fun y ↦ (PMF.uniformFintype (WSubType F (Finset.univ \ Λ) K Ltilde)).map (g y.1 y.2.2)
  have hq : ∀ (y : WSubType F Λ K Ltilde × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed))
      (x : X),
      (P_sch.P.map fun ω ↦ (U ω, V ω)).real {(x, y)} =
        (P_sch.P.map V).real {y} * (q y x).toReal := by
    intro ⟨w₁, ⟨qAll, s⟩⟩ x
    have hm : (P_sch.P.map fun ω ↦ (U ω, V ω)) =
        (P_sch.P.map fun ω ↦ ((fun j : ↥Λ ↦ P_sch.W j.1 ω,
          fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω), P_sch.Q_all ω)).map
          (fun z ↦ (g z.1.1 z.2.2 z.1.2, (z.1.1, z.2))) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [hm, Measure.real, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _)]
    have hpre : ((fun z : (WSubType F Λ K Ltilde × WSubType F (Finset.univ \ Λ) K Ltilde) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ↦ (g z.1.1 z.2.2 z.1.2, (z.1.1, z.2))) ⁻¹'
          {(x, (w₁, (qAll, s)))}) =
        (((Finset.univ.filter fun w₂ : WSubType F (Finset.univ \ Λ) K Ltilde ↦
            g w₁ s w₂ = x).image fun w₂ ↦ ((w₁, w₂), (qAll, s))) : Set _) := by
      ext ⟨⟨a, b⟩, c⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq]
      constructor
      · rintro ⟨hx, rfl, rfl⟩
        exact Finset.mem_coe.mpr (Finset.mem_image.mpr
          ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ b, hx⟩, rfl⟩)
      · intro hmem
        obtain ⟨w₂, hw₂, hrew⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hmem)
        rcases Prod.mk.inj hrew with ⟨hab, rfl⟩
        rcases Prod.mk.inj hab with ⟨rfl, rfl⟩
        exact ⟨(Finset.mem_filter.mp hw₂).2, rfl, rfl⟩
    rw [hpre, ← sum_measure_singleton, ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _),
      Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj (Prod.mk.inj h).1).2)]
    have hV_real := prob_W_sub_Q_all_singleton P_sch Λ w₁ qAll s
    by_cases hqAll : qAll = fun p : Fin M × Fin N ↦ P_sch.que p.1 s p.2
    · rw [hV_real, ite_eq_left_iff.mpr (fun h ↦ (h hqAll).elim)]
      have hterm : ∀ w₂ : WSubType F (Finset.univ \ Λ) K Ltilde,
          ((P_sch.P.map fun ω ↦ ((fun j : ↥Λ ↦ P_sch.W j.1 ω,
            fun j : ↥(Finset.univ \ Λ) ↦ P_sch.W j.1 ω), P_sch.Q_all ω))
            {((w₁, w₂), (qAll, s))}).toReal =
          (Fintype.card (WSubType F Λ K Ltilde) : ℝ)⁻¹ *
            ((Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) : ℝ)⁻¹ *
              (P_sch.pS s).toReal) := by
        intro w₂
        have h1 := prob_splitW_Q_all_singleton P_sch Λ w₁ w₂ qAll s
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hqAll).elim)] at h1
        exact h1
      simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]
      dsimp [q]
      rw [PMF.map_apply, tsum_fintype,
        ENNReal.toReal_sum (fun _ _ ↦ by
          split_ifs
          · exact PMF.apply_ne_top _ _
          · exact ENNReal.zero_ne_top)]
      have hpmf_sum : (∑ a : WSubType F (Finset.univ \ Λ) K Ltilde,
          (if x = g w₁ s a then PMF.uniformFintype (WSubType F (Finset.univ \ Λ) K Ltilde) a
            else 0).toReal) =
          ((Finset.univ.filter fun w₂ : WSubType F (Finset.univ \ Λ) K Ltilde ↦
              g w₁ s w₂ = x).card : ℝ) *
            (Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) : ℝ)⁻¹ := by
        have hitem : ∀ a : WSubType F (Finset.univ \ Λ) K Ltilde,
            (if x = g w₁ s a then PMF.uniformFintype (WSubType F (Finset.univ \ Λ) K Ltilde) a
              else 0).toReal =
            if g w₁ s a = x then
              (Fintype.card (WSubType F (Finset.univ \ Λ) K Ltilde) : ℝ)⁻¹
            else 0 := by
          intro a
          by_cases hxa : g w₁ s a = x
          · rw [ite_eq_left_iff.mpr (fun h ↦ (h hxa.symm).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hxa).elim), PMF.uniformFintype_apply,
              ENNReal.toReal_inv, ENNReal.toReal_natCast]
          · rw [ite_eq_right_iff.mpr (fun h ↦ (hxa h.symm).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hxa h).elim), ENNReal.toReal_zero]
        simp_rw [hitem, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      rw [hpmf_sum]
      ring
    · rw [hV_real, ite_eq_right_iff.mpr (fun h ↦ (hqAll h).elim), zero_mul]
      refine Finset.sum_eq_zero fun w₂ _ ↦ ?_
      have h1 := prob_splitW_Q_all_singleton P_sch Λ w₁ w₂ qAll s
      rw [ite_eq_right_iff.mpr (fun h ↦ (hqAll h).elim)] at h1
      exact h1
  rw [condEntropyBaseQ_eq_sum_pmf F Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable q hq, Fintype.sum_prod_type]
  refine congrArg (· / Real.log (Fintype.card F)) ?_
  refine Finset.sum_congr rfl fun w₁ _ ↦ ?_
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  let qDet : Fin M × Fin N → P_sch.Query := fun p ↦ P_sch.que p.1 s p.2
  have hsingle : (∑ qAll : Fin M × Fin N → P_sch.Query,
      (P_sch.P.map V).real {(w₁, (qAll, s))} *
        InformationTheory.pmfShannonEntropyReal (q (w₁, (qAll, s)))) =
      (P_sch.P.map V).real {(w₁, (qDet, s))} *
        InformationTheory.pmfShannonEntropyReal (q (w₁, (qDet, s))) := by
    refine Finset.sum_eq_single qDet ?_ ?_
    · intro qAll _ hne
      have h0 := prob_W_sub_Q_all_singleton P_sch Λ w₁ qAll s
      rw [ite_eq_right_iff.mpr (fun h ↦ (hne h).elim)] at h0
      change (P_sch.P.map fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)).real
        {(w₁, (qAll, s))} * _ = 0
      rw [h0, zero_mul]
    · intro hmem
      exact (hmem (Finset.mem_univ _)).elim
  rw [hsingle, prob_W_sub_Q_all_singleton, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- Mutual information chain identity (Eq. (15)): for any coded PIR scheme and
$\theta \in [M]$, $H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{Q}) -
H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\theta, \mathcal{Q}) = L$. -/
theorem condEntropyBaseQ_A_all_sub_given_W_theta
    (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) P_sch.Q_all P_sch.P -
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
        (fun ω ↦ (P_sch.W θ ω, P_sch.Q_all ω)) P_sch.P =
      (P_sch.subpacketization : ℝ) := by
  have hF : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hc1 := condEntropyBaseQ_prod_left F
    (U := P_sch.W θ) (V := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (W := P_sch.Q_all)
    (P := P_sch.P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hc2 := condEntropyBaseQ_prod_left F
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (V := P_sch.W θ) (W := P_sch.Q_all)
    (P := P_sch.P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap : condEntropyBaseQ F (fun ω ↦ (P_sch.W θ ω, fun i : Fin N ↦ P_sch.A_rv θ i ω))
      P_sch.Q_all P_sch.P =
      condEntropyBaseQ F (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.W θ ω))
        P_sch.Q_all P_sch.P :=
    (condEntropyBaseQ_comp_equiv_left F MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
  have h0 : condEntropyBaseQ F (P_sch.W θ)
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.Q_all ω)) P_sch.P = 0 := by
    have hle := condEntropyBaseQ_le_comp_right F hF
      (U := P_sch.W θ) (V := fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.Q_all ω))
      (P := P_sch.P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
      (h := fun t : (Fin N → P_sch.Answer) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ↦
        (t.1, fun i : Fin N ↦ t.2.1 (θ, i), t.2.2)) Measurable.of_discrete
    have hge := condEntropyBaseQ_nonneg F hF (P_sch.W θ)
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.Q_all ω)) P_sch.P
    have hcorr : condEntropyBaseQ F (P_sch.W θ)
        ((fun t : (Fin N → P_sch.Answer) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ↦
          (t.1, fun i : Fin N ↦ t.2.1 (θ, i), t.2.2)) ∘
          fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.Q_all ω)) P_sch.P = 0 :=
      P_sch.correctness θ
    linarith
  have hW : condEntropyBaseQ F (P_sch.W θ) P_sch.Q_all P_sch.P = P_sch.subpacketization := by
    have h1 := condEntropyBaseQ_W_given_W_subset_Q P_sch hF ∅ (Finset.notMem_empty θ)
    let e : (↥(∅ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
        (Fin M × Fin N → P_sch.Query) × P_sch.Seed :=
      ⟨⟨fun p ↦ p.2, fun q ↦ (fun j ↦ (Finset.notMem_empty j.1 j.2).elim, q),
        fun ⟨_, _⟩ ↦ Prod.ext (funext fun j ↦ (Finset.notMem_empty j.1 j.2).elim) rfl,
        fun _ ↦ rfl⟩, Measurable.of_discrete, Measurable.of_discrete⟩
    have h2 := condEntropyBaseQ_comp_equiv_right F e
      (U := P_sch.W θ)
      (V := fun ω ↦ (fun j : ↥(∅ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
      (P := P_sch.P)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    have hfn : (e ∘ fun ω ↦ (fun j : ↥(∅ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
        P_sch.Q_all := rfl
    rw [hfn] at h2
    linarith
  linarith

/-- Upper bound on conditional joint answer entropy by download size (Eq. (17)):
$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{Q}) \le D(\theta)$. -/
theorem condEntropyBaseQ_A_all_le_downloadSize
    (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) P_sch.Q_all P_sch.P ≤
      P_sch.downloadSize θ := by
  have hF : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have h1 := condEntropyBaseQ_le_entropyBaseQ F hF
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (V := P_sch.Q_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h2 := entropyBaseQ_pi_le_sum (F := F) hF
    (U := fun (i : Fin N) ω ↦ P_sch.A_rv θ i ω) P_sch.P
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [← CodedPIRScheme.downloadSize_def] at h2
  exact h1.trans h2

/-- Structural parameter positivity and MDS dimension bounds for any capacity-achieving coded
PIR scheme equipped with an index `θ : Fin M`. -/
lemma capacityAchieving_params_pos (P_sch : CodedPIRScheme F M N K Ltilde)
    (hcap : P_sch.IsCapacityAchieving) (θ : Fin M) :
    2 ≤ Fintype.card F ∧ 1 ≤ M ∧ 1 ≤ K ∧ K ≤ N ∧ 1 ≤ Ltilde := by
  have hF : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hM : 1 ≤ M := Fin.pos θ
  have hKN : K ≤ N := by simpa using P_sch.hMDS.1.fintype_card_le_finrank
  have hsub_ne : P_sch.subpacketization ≠ 0 := by
    intro h0
    have hrate := hcap θ
    rw [CodedPIRScheme.pirRate_def, h0, Nat.cast_zero, zero_div] at hrate
    exact (codedPIRCapacity_pos (N := N) (K := K) hM).ne hrate
  rw [CodedPIRScheme.subpacketization_def] at hsub_ne
  exact ⟨hF, hM, Nat.pos_of_ne_zero (left_ne_zero_of_mul hsub_ne), hKN,
    Nat.pos_of_ne_zero (right_ne_zero_of_mul hsub_ne)⟩

/-- **Lemma 4 (Eq. (18))**: In a capacity-achieving coded PIR scheme,
$$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{Q}) =
\sum_{i=1}^N H_q(\mathcal{A}_\theta^{(i)}) = D(\theta).$$ -/
theorem capacityAchieving_condEntropyBaseQ_A_all (P_sch : CodedPIRScheme F M N K Ltilde)
    (hcap : P_sch.IsCapacityAchieving) (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) P_sch.Q_all P_sch.P =
      P_sch.downloadSize θ := by
  obtain ⟨hF, hM, hK, hKN, hL⟩ := capacityAchieving_params_pos P_sch hcap θ
  have hd : P_sch.downloadSize θ = (P_sch.subpacketization : ℝ) / codedPIRCapacity M N K :=
    (capacityAchieving_iff_downloadSize_eq P_sch hF hM hK hKN hL).mp hcap θ
  have hle_d : condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) P_sch.Q_all P_sch.P ≤
      P_sch.downloadSize θ :=
    condEntropyBaseQ_A_all_le_downloadSize P_sch θ
  have hsub := condEntropyBaseQ_A_all_sub_given_W_theta P_sch θ
  let eSing : Matrix (Fin K) (Fin Ltilde) F × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
      (↥({θ} : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    ⟨{ toFun := fun ⟨w, q⟩ ↦ (fun _ ↦ w, q)
       invFun := fun ⟨f, q⟩ ↦ (f ⟨θ, Finset.mem_singleton_self θ⟩, q)
       left_inv := fun _ ↦ rfl
       right_inv := fun ⟨f, q⟩ ↦
         Prod.ext (funext fun j ↦ by
           have hj : j = ⟨θ, Finset.mem_singleton_self θ⟩ :=
             Subtype.ext (Finset.mem_singleton.mp j.2)
           rw [hj]) rfl },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hfnSing : (eSing ∘ fun ω ↦ (P_sch.W θ ω, P_sch.Q_all ω)) =
      fun ω ↦ (fun j : ↥({θ} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := by
    funext ω
    refine Prod.ext (funext fun j ↦ ?_) rfl
    have hj : j.1 = θ := Finset.mem_singleton.mp j.2
    exact congrArg (fun x ↦ P_sch.W x ω) hj.symm
  have hA_Wθ : condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (P_sch.W θ ω, P_sch.Q_all ω)) P_sch.P =
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
        (fun ω ↦ (fun j : ↥({θ} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
    rw [← hfnSing, condEntropyBaseQ_comp_equiv_right F eSing
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hge_sub := condEntropyBaseQ_A_all_given_W_subset_ge_sum P_sch hF hK hKN (M - 1) {θ} θ
    (by simp)
  have hrange : (P_sch.subpacketization : ℝ) / codedPIRCapacity M N K =
      (P_sch.subpacketization : ℝ) +
        (∑ i ∈ Finset.Ico 1 (M - 1 + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
          (P_sch.subpacketization : ℝ) := by
    rw [codedPIRCapacity_def, div_inv_eq_mul, mul_comm, Finset.range_eq_Ico,
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M), pow_zero, Nat.sub_add_cancel hM]
    ring
  linarith

/-- **Lemma 4 (Eq. (19))**: In a capacity-achieving coded PIR scheme,
$$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\theta, \mathcal{Q}) = D(\theta) - L.$$ -/
theorem capacityAchieving_condEntropyBaseQ_A_all_given_W_theta
    (P_sch : CodedPIRScheme F M N K Ltilde) (hcap : P_sch.IsCapacityAchieving) (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (P_sch.W θ ω, P_sch.Q_all ω)) P_sch.P =
      P_sch.downloadSize θ - P_sch.subpacketization := by
  have h1 := capacityAchieving_condEntropyBaseQ_A_all P_sch hcap θ
  have h2 := condEntropyBaseQ_A_all_sub_given_W_theta P_sch θ
  linarith

/-- **Lemma 4 (Eq. (20))**: In a coded PIR scheme, for any $\theta \in [M]$ with
$\bar{\theta} = [M] \setminus \{\theta\}$,
$$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_{\bar{\theta}}, \mathcal{Q}) = L.$$ -/
theorem capacityAchieving_condEntropyBaseQ_A_all_given_W_compl
    (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      P_sch.subpacketization := by
  have hF : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  have hc1 := condEntropyBaseQ_prod_left F
    (U := P_sch.W θ) (V := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
    (W := fun ω ↦ (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
    (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hc2 := condEntropyBaseQ_prod_left F
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (V := P_sch.W θ)
    (W := fun ω ↦ (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
    (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap : condEntropyBaseQ F
      (fun ω ↦ (P_sch.W θ ω, fun i : Fin N ↦ P_sch.A_rv θ i ω))
      (fun ω ↦ (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      condEntropyBaseQ F
        (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.W θ ω))
        (fun ω ↦ (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P :=
    (condEntropyBaseQ_comp_equiv_left F MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
  have hcorr : condEntropyBaseQ F (P_sch.W θ)
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω,
        fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P = 0 :=
    condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero P_sch hF (Finset.univ.erase θ) θ
  have hW : condEntropyBaseQ F (P_sch.W θ)
      (fun ω ↦ (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      P_sch.subpacketization :=
    condEntropyBaseQ_W_given_W_subset_Q P_sch hF (Finset.univ.erase θ)
      (Finset.notMem_erase θ Finset.univ)
  let eAll : Matrix (Fin K) (Fin Ltilde) F ×
      (WSubType F (Finset.univ.erase θ) K Ltilde ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed)) ≃ᵐ
      (Fin M → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    ⟨{ toFun := fun ⟨w0, g, q⟩ ↦
        (fun j ↦ if hj : j = θ then w0 else g ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩⟩,
          q)
       invFun := fun ⟨w, q⟩ ↦ (w θ, fun j ↦ w j.1, q)
       left_inv := fun ⟨w0, g, q⟩ ↦ by
         refine Prod.ext (by simp) (Prod.ext ?_ rfl)
         ext ⟨j, hj⟩ r c
         have hne : j ≠ θ := (Finset.mem_erase.mp hj).1
         simp [hne]
       right_inv := fun ⟨w, q⟩ ↦ by
         refine Prod.ext ?_ rfl
         ext j r c
         by_cases hj : j = θ
         · subst hj; simp
         · simp [hj] },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hfn : (eAll ∘ fun ω ↦ (P_sch.W θ ω,
      (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))) =
      fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.Q_all ω) := by
    ext ω : 1
    apply Prod.ext
    · ext j r c
      by_cases hj : j = θ <;> simp [eAll, hj]
    · rfl
  have hdet : condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (P_sch.W θ ω,
        (fun j : ↥(Finset.univ.erase θ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))) P_sch.P = 0 := by
    rw [← condEntropyBaseQ_comp_equiv_right F eAll
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, hfn]
    exact condEntropyBaseQ_A_all_given_W_Q_eq_zero P_sch θ
  linarith

end CapacityAchievingIdentities

end Papers.arxiv_1712_02466
