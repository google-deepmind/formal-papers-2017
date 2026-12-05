module

public import Papers.arxiv_1712_02466.Defs

/-!
# Capacity Converse for Coded Private Information Retrieval

Storage and query-independence entropy identities (`Section 2.1`) and the converse proof of the
capacity of $[N, K]$ MDS coded private information retrieval over $M$ records (`Section 2.2`).

## Main declarations

- `entropyBaseQ_W_eq`, `entropyBaseQ_W_all_eq`, `condEntropyBaseQ_W_given_W_subset_Q`,
  `condEntropyBaseQ_W_all_given_storedData_subset`, `entropyBaseQ_storedData_subset_eq`,
  `condEntropyBaseQ_A_subset_given_C_Q_eq_zero`, `condEntropyBaseQ_A_all_given_W_Q_eq_zero`,
  `condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero`: MDS storage recovery, query independence,
  answer determinism, and correctness identities (Eqs. (1)–(3), (5)).
- `condEntropyBaseQ_A_eq_of_privacy`: single-server conditional answer entropy invariance across
  record indices (`Lemma 1`, Eq. (9)).
- `condEntropyBaseQ_A_subset_eq_sum`: conditional independence and additivity of $K$-server
  answers given $(\mathcal{W}_\Lambda, \mathcal{Q})$ (`Lemma 2`, Eq. (10)).
- `condEntropyBaseQ_A_subset_eq_of_card_eq`: $K$-server subset conditional answer entropy
  invariance across record indices (Eq. (11)).
- `condEntropyBaseQ_A_all_ge_recursion`: recursive lower bound on conditional joint answer entropy
  via Han's inequality (`Lemma 3`, Eqs. (12)–(13)).
- `condEntropyBaseQ_A_all_ge_sum`, `downloadSize_ge_subpacketization_div_capacity`,
  `pirRate_le_codedPIRCapacity`, `capacityAchieving_iff_downloadSize_eq`: converse bound on
  conditional answer entropy, download size, PIR rate, and characterization of capacity-achieving
  schemes (`Theorem 1`, Eqs. (14), (17)).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v1`):
- Section 2.1: `entropyBaseQ_W_eq` (Eq. (1)),
  `entropyBaseQ_W_all_eq` (Eq. (1)),
  `condEntropyBaseQ_W_all_given_storedData_subset` (MDS recovery),
  `entropyBaseQ_storedData_subset_eq` (MDS storage entropy),
  `condEntropyBaseQ_W_given_W_subset_Q` (Eqs. (1)–(2)),
  `condEntropyBaseQ_A_subset_given_C_Q_eq_zero` (Eq. (3)),
  `condEntropyBaseQ_A_all_given_W_Q_eq_zero` (Eq. (3)),
  `condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero` (Eq. (5)).
- Section 2.2: `condEntropyBaseQ_A_eq_of_privacy` (`Lemma 1`, Eq. (9)),
  `condEntropyBaseQ_A_subset_eq_sum` (`Lemma 2`, Eq. (10)),
  `condEntropyBaseQ_A_subset_eq_of_card_eq` (Eq. (11)),
  `condEntropyBaseQ_A_all_ge_recursion` (`Lemma 3`, Eqs. (12)–(13)),
  `condEntropyBaseQ_A_all_ge_sum` (Eq. (14)),
  `downloadSize_ge_subpacketization_div_capacity` (`Theorem 1`, Eq. (17)),
  `pirRate_le_codedPIRCapacity` (`Theorem 1`, Eq. (17)),
  `capacityAchieving_iff_downloadSize_eq` (`Theorem 1`).
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

open scoped Papers.arxiv_1712_02466

/-! ### Measure, independence, and base-$q$ entropy helpers -/

private lemma toMeasure_prod_eq {α β : Type*} [Countable α] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (p : PMF α) (q : PMF β) :
    (p.prod q).toMeasure = p.toMeasure.prod q.toMeasure := by
  refine Measure.ext_of_singleton fun ⟨a, b⟩ ↦ ?_
  rw [(p.prod q).toMeasure_apply_singleton _ (measurableSet_singleton _), PMF.prod_apply,
    ← Set.singleton_prod_singleton, Measure.prod_prod,
    p.toMeasure_apply_singleton _ (measurableSet_singleton _),
    q.toMeasure_apply_singleton _ (measurableSet_singleton _)]

private lemma pmf_map_equiv_uniformFintype {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] (e : α ≃ β) :
    (PMF.uniformFintype α).map e = PMF.uniformFintype β := by
  ext b
  rw [PMF.map_apply, PMF.uniformFintype_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have : e a ≠ b := fun h ↦ ha (by rw [← h, e.symm_apply_apply])
    simp [Ne.symm this]

private lemma pmf_uniformFintype_prod {α β : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] :
    PMF.uniformFintype (α × β) = (PMF.uniformFintype α).prod (PMF.uniformFintype β) := by
  ext ⟨a, b⟩
  rw [PMF.uniformFintype_apply, PMF.prod_apply, PMF.uniformFintype_apply,
    PMF.uniformFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
      (Or.inl (ENNReal.natCast_ne_top _))]

private lemma condEntropyBaseQ_eq_of_map_eq {F : Type*} [Fintype F]
    {Ω Ω' X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype X] [MeasurableSpace X] [Fintype Y] [MeasurableSpace Y]
    {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    {U' : Ω' → X} {V' : Ω' → Y} {P' : Measure Ω'}
    (hmap : P.map (fun ω ↦ (U ω, V ω)) = P'.map (fun ω' ↦ (U' ω', V' ω'))) :
    condEntropyBaseQ F U V P = condEntropyBaseQ F U' V' P' := by
  rw [condEntropyBaseQ_def, condEntropyBaseQ_def, InformationTheory.condEntropyRVReal_def,
    InformationTheory.condEntropyRVReal_def, hmap]

section EntropyHelpers

variable {F : Type*} [Fintype F]
variable {Ω X Y Z I : Type*} [MeasurableSpace Ω]
  [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X]
  [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
  [Fintype Z] [MeasurableSpace Z] [MeasurableSingletonClass Z]

private lemma log_card_pos (hF : 2 ≤ Fintype.card F) : 0 < Real.log (Fintype.card F) :=
  Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card F))

/-- A variable equal to a function of the conditioning variable has zero conditional entropy. -/
lemma condEntropyBaseQ_eq_zero_of_eq_comp {U : Ω → X} {V : Ω → Y} {P : Measure Ω}
    [IsProbabilityMeasure P] (hV : AEMeasurable V P) {g : Y → X} (hU : ∀ ω, U ω = g (V ω)) :
    condEntropyBaseQ F U V P = 0 := by
  have hfn : U = g ∘ V := funext hU
  rw [hfn]
  exact condEntropyBaseQ_comp_self F Measurable.of_discrete hV

/-- Post-composition on the target does not increase base-$q$ conditional Shannon entropy. -/
lemma condEntropyBaseQ_comp_le_left (hF : 2 ≤ Fintype.card F) {U : Ω → X} {V : Ω → Y}
    {P : Measure Ω} [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (g : X → Z) :
    condEntropyBaseQ F (g ∘ U) V P ≤ condEntropyBaseQ F U V P := by
  have hgU : AEMeasurable (fun ω ↦ g (U ω)) P := Measurable.of_discrete.comp_aemeasurable hU
  have h1 := condEntropyBaseQ_prod_left F hgU hU hV
  have h2 := condEntropyBaseQ_prod_left F hU hgU hV
  have hswap : condEntropyBaseQ F (fun ω ↦ (g (U ω), U ω)) V P =
      condEntropyBaseQ F (fun ω ↦ (U ω, g (U ω))) V P := by
    change condEntropyBaseQ F (MeasurableEquiv.prodComm ∘ fun ω ↦ (U ω, g (U ω))) V P = _
    exact condEntropyBaseQ_comp_equiv_left F MeasurableEquiv.prodComm (hU.prodMk hgU) hV
  have hzero : condEntropyBaseQ F (fun ω ↦ g (U ω)) (fun ω ↦ (U ω, V ω)) P = 0 :=
    condEntropyBaseQ_eq_zero_of_eq_comp (F := F) (hU.prodMk hV) (g := fun p : X × Y ↦ g p.1)
      (fun _ ↦ rfl)
  have hnonneg : 0 ≤ condEntropyBaseQ F U (fun ω ↦ (g (U ω), V ω)) P :=
    condEntropyBaseQ_nonneg F hF _ _ _
  change condEntropyBaseQ F (fun ω ↦ g (U ω)) V P ≤ condEntropyBaseQ F U V P
  linarith

/-- Conditional subadditivity over a finite subset of random variables. -/
lemma condEntropyBaseQ_pi_le_sum [DecidableEq I] {E : I → Type*} [∀ i, Fintype (E i)]
    [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
    (hF : 2 ≤ Fintype.card F) (U : ∀ i : I, Ω → E i) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) (hV : AEMeasurable V P)
    (S : Finset I) :
    condEntropyBaseQ F (fun ω (i : S) ↦ U i.1 ω) V P ≤ ∑ i ∈ S, condEntropyBaseQ F (U i) V P := by
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact le_of_eq (condEntropyBaseQ_eq_zero_of_eq_comp (F := F) hV
      (g := fun _ : Y ↦ (default : ∀ i : (∅ : Finset I), E i.1))
      (fun _ ↦ Subsingleton.elim _ _))
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    let e : (∀ i : (insert a s : Finset I), E i.1) ≃ᵐ E a × (∀ i : s, E i.1) :=
      ⟨{ toFun := fun f ↦ (f ⟨a, Finset.mem_insert_self a s⟩,
           fun i ↦ f ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
         invFun := fun p ⟨x, hx⟩ ↦ if hxa : x = a then hxa ▸ p.1 else
           p.2 ⟨x, (Finset.mem_insert.mp hx).resolve_left hxa⟩
         left_inv := fun f ↦ by
           ext ⟨x, hx⟩
           dsimp
           split_ifs with hxa
           · subst hxa; rfl
           · rfl
         right_inv := fun ⟨x, g⟩ ↦ by
           ext
           · simp
           · next i =>
             have hne : i.1 ≠ a := fun h ↦ ha (h ▸ i.2)
             simp [hne] },
       Measurable.of_discrete, Measurable.of_discrete⟩
    have hUins : AEMeasurable (fun ω (i : (insert a s : Finset I)) ↦ U i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦ hU i.1
    have hUs : AEMeasurable (fun ω (i : s) ↦ U i.1 ω) P :=
      AEMeasurable.of_eval fun i ↦ hU i.1
    have hcomp : condEntropyBaseQ F (fun ω (i : (insert a s : Finset I)) ↦ U i.1 ω) V P =
        condEntropyBaseQ F (fun ω ↦ (U a ω, fun i : s ↦ U i.1 ω)) V P := by
      have hfn : (fun ω ↦ (U a ω, fun i : s ↦ U i.1 ω)) =
          e ∘ (fun ω (i : (insert a s : Finset I)) ↦ U i.1 ω) := rfl
      rw [hfn]
      exact (condEntropyBaseQ_comp_equiv_left F e hUins hV).symm
    rw [hcomp, condEntropyBaseQ_prod_left F (hU a) hUs hV]
    have hle := condEntropyBaseQ_prod_right_le F hF (hU a) hUs hV
    linarith

/-- Joint subadditivity over a finite index type for base-$q$ Shannon entropy. -/
lemma entropyBaseQ_pi_le_sum {E : I → Type*} [Fintype I] [DecidableEq I]
    [∀ i, Fintype (E i)] [∀ i, MeasurableSpace (E i)] [∀ i, MeasurableSingletonClass (E i)]
    (hF : 2 ≤ Fintype.card F) (U : ∀ i : I, Ω → E i) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : ∀ i, AEMeasurable (U i) P) :
    entropyBaseQ F (fun ω (i : I) ↦ U i ω) P ≤ ∑ i : I, entropyBaseQ F (U i) P := by
  let c : Ω → Unit := fun _ ↦ ()
  have h1 : entropyBaseQ F (fun ω (i : I) ↦ U i ω) P =
      condEntropyBaseQ F (fun ω (i : (Finset.univ : Finset I)) ↦ U i.1 ω) c P := by
    rw [← condEntropyBaseQ_const_right F () (AEMeasurable.of_eval hU)]
    let e : (∀ i : I, E i) ≃ᵐ (∀ i : (Finset.univ : Finset I), E i.1) :=
      ⟨⟨fun f i ↦ f i.1, fun g i ↦ g ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
       Measurable.of_discrete, Measurable.of_discrete⟩
    exact (condEntropyBaseQ_comp_equiv_left F e (AEMeasurable.of_eval hU) aemeasurable_const).symm
  rw [h1]
  refine (condEntropyBaseQ_pi_le_sum hF U c P hU aemeasurable_const Finset.univ).trans_eq ?_
  exact Finset.sum_congr rfl fun i _ ↦ condEntropyBaseQ_const_right F () (hU i)

end EntropyHelpers

/-! ### Section 2.1: Storage, query independence, determinism, and correctness identities -/

private lemma card_matrix_fin {α : Type*} [Fintype α] {K Ltilde : ℕ} :
    Fintype.card (Matrix (Fin K) (Fin Ltilde) α) = Fintype.card α ^ (K * Ltilde) := by
  change Fintype.card (Fin K → Fin Ltilde → α) = _
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul,
    mul_comm Ltilde K]

section ModelIdentities

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  {M N K Ltilde : ℕ}

private lemma map_W_all (P_sch : CodedPIRScheme F M N K Ltilde) :
    P_sch.P.map (fun ω (j : Fin M) ↦ P_sch.W j ω) =
      (PMF.uniformFintype (Fin M → Matrix (Fin K) (Fin Ltilde) F)).toMeasure := by
  have h := congrArg Measure.fst P_sch.law_W_S
  rw [Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.fst_prod] at h
  exact h

private lemma map_S (P_sch : CodedPIRScheme F M N K Ltilde) :
    P_sch.P.map P_sch.S = P_sch.pS.toMeasure := by
  have h := congrArg Measure.snd P_sch.law_W_S
  rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.snd_prod] at h
  exact h

private lemma indepFun_W_all_S (P_sch : CodedPIRScheme F M N K Ltilde) :
    (fun ω (j : Fin M) ↦ P_sch.W j ω) ⟂ᵢ[P_sch.P] P_sch.S := by
  rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, P_sch.law_W_S, toMeasure_prod_eq,
    map_W_all P_sch, map_S P_sch]

private lemma map_W_single (P_sch : CodedPIRScheme F M N K Ltilde) (θ : Fin M) :
    P_sch.P.map (P_sch.W θ) =
      (PMF.uniformFintype (Matrix (Fin K) (Fin Ltilde) F)).toMeasure := by
  let e := Equiv.piSplitAt θ (fun _ : Fin M ↦ Matrix (Fin K) (Fin Ltilde) F)
  have h1 : P_sch.P.map (fun ω ↦ (P_sch.W θ ω, fun j : {j : Fin M // j ≠ θ} ↦ P_sch.W j.1 ω)) =
      ((PMF.uniformFintype (Matrix (Fin K) (Fin Ltilde) F)).prod
        (PMF.uniformFintype ({j : Fin M // j ≠ θ} → Matrix (Fin K) (Fin Ltilde) F))).toMeasure := by
    change P_sch.P.map (e ∘ fun ω j ↦ P_sch.W j ω) = _
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, map_W_all P_sch,
      PMF.toMeasure_map _ _ Measurable.of_discrete, pmf_map_equiv_uniformFintype e,
      pmf_uniformFintype_prod]
  have h2 := congrArg Measure.fst h1
  rw [Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.fst_prod] at h2
  exact h2

/-- Each record $\mathcal{W}_\theta$ is uniformly distributed over $F^{K \times \tilde{L}}$, so
its base-$q$ Shannon entropy equals the sub-packetization $L = K\tilde{L}$. -/
theorem entropyBaseQ_W_eq (P_sch : CodedPIRScheme F M N K Ltilde) (hF : 2 ≤ Fintype.card F)
    (θ : Fin M) :
    entropyBaseQ F (P_sch.W θ) P_sch.P = P_sch.subpacketization :=
  entropyBaseQ_eq_nat_of_map_uniformFintype F hF card_matrix_fin (map_W_single P_sch θ)

/-- The joint base-$q$ Shannon entropy of all $M$ records equals $M L$. -/
theorem entropyBaseQ_W_all_eq (P_sch : CodedPIRScheme F M N K Ltilde) (hF : 2 ≤ Fintype.card F) :
    entropyBaseQ F (fun ω (j : Fin M) ↦ P_sch.W j ω) P_sch.P =
      (M : ℝ) * (P_sch.subpacketization : ℝ) := by
  have h := entropyBaseQ_eq_nat_of_map_uniformFintype F hF
    (m := M * P_sch.subpacketization) ?_ (map_W_all P_sch)
  · rw [h, Nat.cast_mul]
  · change Fintype.card (Fin M → Matrix (Fin K) (Fin Ltilde) F) =
      Fintype.card F ^ (M * (K * Ltilde))
    rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, card_matrix_fin,
      ← pow_mul, mul_comm M]

/-- The coded storage ensemble $\mathcal{C}^{[N]}$ is independent of the full query ensemble
$\mathcal{Q}$, so $H_q(\mathcal{C}^{[N]} \mid \mathcal{Q}) = H_q(\mathcal{C}^{[N]})$. -/
theorem condEntropyBaseQ_storedData_all_given_Q_eq (P_sch : CodedPIRScheme F M N K Ltilde) :
    condEntropyBaseQ F (fun ω (i : Fin N) (j : Fin M) ↦ P_sch.storedData i j ω)
      P_sch.Q_all P_sch.P =
      entropyBaseQ F (fun ω (i : Fin N) (j : Fin M) ↦ P_sch.storedData i j ω) P_sch.P := by
  let φ : (Fin M → Matrix (Fin K) (Fin Ltilde) F) →
      (Fin N → Fin M → Matrix (Fin 1) (Fin Ltilde) F) :=
    fun w i j ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, P_sch.G r i * w j r c
  let ψ : P_sch.Seed → (Fin M × Fin N → P_sch.Query) × P_sch.Seed :=
    fun s ↦ (fun p ↦ P_sch.que p.1 s p.2, s)
  have hind : (φ ∘ fun ω (j : Fin M) ↦ P_sch.W j ω) ⟂ᵢ[P_sch.P] (ψ ∘ P_sch.S) :=
    (indepFun_W_all_S P_sch).comp Measurable.of_discrete Measurable.of_discrete
  exact condEntropyBaseQ_eq_entropyBaseQ_of_indepFun F
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hind

/-- For any record subset $\Lambda \subseteq [M]$ and $\theta \notin \Lambda$, the record
$\mathcal{W}_\theta$ is independent of $(\mathcal{W}_\Lambda, \mathcal{Q})$, hence
$H_q(\mathcal{W}_\theta \mid \mathcal{W}_\Lambda, \mathcal{Q}) = L$. -/
theorem condEntropyBaseQ_W_given_W_subset_Q (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (Λ : Finset (Fin M)) {θ : Fin M} (hθ : θ ∉ Λ) :
    condEntropyBaseQ F (P_sch.W θ)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      P_sch.subpacketization := by
  let Mat := Matrix (Fin K) (Fin Ltilde) F
  let e1 := Equiv.piSplitAt θ (fun _ : Fin M ↦ Mat)
  let eAll : (Fin M → Mat) × P_sch.Seed ≃
      Mat × (({j : Fin M // j ≠ θ} → Mat) × P_sch.Seed) :=
    (e1.prodCongr (Equiv.refl P_sch.Seed)).trans (Equiv.prodAssoc _ _ _)
  have hlaw : P_sch.P.map (fun ω ↦ (P_sch.W θ ω,
      (fun j : {j : Fin M // j ≠ θ} ↦ P_sch.W j.1 ω, P_sch.S ω))) =
      ((PMF.uniformFintype Mat).prod
        ((PMF.uniformFintype ({j : Fin M // j ≠ θ} → Mat)).prod P_sch.pS)).toMeasure := by
    have hmap : (fun ω ↦ (P_sch.W θ ω,
        (fun j : {j : Fin M // j ≠ θ} ↦ P_sch.W j.1 ω, P_sch.S ω))) =
        eAll ∘ fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω) := rfl
    rw [hmap, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      P_sch.law_W_S, PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    ext ⟨w0, wrest, s⟩
    rw [PMF.map_apply, tsum_eq_single (eAll.symm (w0, (wrest, s)))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.prod_apply, PMF.uniformFintype_apply]
      have hcard : Fintype.card (Fin M → Mat) =
          Fintype.card Mat * Fintype.card ({j : Fin M // j ≠ θ} → Mat) := by
        rw [← Fintype.card_prod]
        exact Fintype.card_congr e1
      rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
      rfl
    · intro x hx
      have : eAll x ≠ (w0, (wrest, s)) := fun h ↦ hx (by rw [← h, eAll.symm_apply_apply])
      simp [Ne.symm this]
  have hind_base : P_sch.W θ ⟂ᵢ[P_sch.P]
      (fun ω ↦ (fun j : {j : Fin M // j ≠ θ} ↦ P_sch.W j.1 ω, P_sch.S ω)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hlaw, toMeasure_prod_eq]
    have hfst := congrArg Measure.fst hlaw
    rw [Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.fst_prod] at hfst
    have hsnd := congrArg Measure.snd hlaw
    rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.snd_prod] at hsnd
    rw [hfst, hsnd]
  let ψ : ({j : Fin M // j ≠ θ} → Mat) × P_sch.Seed →
      (Λ → Mat) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    fun ⟨wrest, s⟩ ↦ (fun j : Λ ↦ wrest ⟨j.1, fun h ↦ hθ (h ▸ j.2)⟩,
      (fun p ↦ P_sch.que p.1 s p.2, s))
  have hind : P_sch.W θ ⟂ᵢ[P_sch.P]
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) := by
    change (id ∘ P_sch.W θ) ⟂ᵢ[P_sch.P]
      (ψ ∘ fun ω ↦ (fun j : {j : Fin M // j ≠ θ} ↦ P_sch.W j.1 ω, P_sch.S ω))
    exact hind_base.comp measurable_id Measurable.of_discrete
  rw [condEntropyBaseQ_eq_entropyBaseQ_of_indepFun F
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable hind,
    entropyBaseQ_W_eq P_sch hF θ]

/-- For any server subset $\Gamma \subseteq [N]$, the answers $\mathcal{A}_\theta^\Gamma$ are a
deterministic function of $(\mathcal{C}^\Gamma, \mathcal{Q})$, so
$H_q(\mathcal{A}_\theta^\Gamma \mid \mathcal{C}^\Gamma, \mathcal{Q}) = 0$. -/
theorem condEntropyBaseQ_A_subset_given_C_Q_eq_zero (P_sch : CodedPIRScheme F M N K Ltilde)
    (θ : Fin M) (Γ : Finset (Fin N)) :
    condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω)
      (fun ω ↦ (fun (i : Γ) (j : Fin M) ↦ P_sch.storedData i.1 j ω, P_sch.Q_all ω)) P_sch.P = 0 :=
  condEntropyBaseQ_eq_zero_of_eq_comp (F := F) Measurable.of_discrete.aemeasurable
    (g := fun p i ↦ P_sch.ans i.1 (p.2.1 (θ, i.1)) (p.1 i)) (fun _ ↦ rfl)

/-- The full answer vector $\mathcal{A}_\theta^{[N]}$ is a deterministic function of all records
$\mathcal{W}_{[M]}$ and the query ensemble $\mathcal{Q}$, so
$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_{[M]}, \mathcal{Q}) = 0$. -/
theorem condEntropyBaseQ_A_all_given_W_Q_eq_zero (P_sch : CodedPIRScheme F M N K Ltilde)
    (θ : Fin M) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.Q_all ω)) P_sch.P = 0 :=
  condEntropyBaseQ_eq_zero_of_eq_comp (F := F) Measurable.of_discrete.aemeasurable
    (g := fun p i ↦ P_sch.ans i (p.2.1 (θ, i))
      (fun j ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, P_sch.G r i * p.1 j r c))
    (fun _ ↦ rfl)

/-- Correctness given additional record side information: for any $\Lambda \subseteq [M]$ and
$\theta \in [M]$, $H_q(\mathcal{W}_\theta \mid \mathcal{A}_\theta^{[N]}, \mathcal{W}_\Lambda,
\mathcal{Q}) = 0$. -/
theorem condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (Λ : Finset (Fin M)) (θ : Fin M) :
    condEntropyBaseQ F (P_sch.W θ)
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
      P_sch.P = 0 := by
  let proj : (Fin N → P_sch.Answer) × (Λ → Matrix (Fin K) (Fin Ltilde) F) ×
      ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) →
      (Fin N → P_sch.Answer) × (Fin N → P_sch.Query) × P_sch.Seed :=
    fun ⟨a, _, q, s⟩ ↦ (a, fun i ↦ q (θ, i), s)
  have hle := condEntropyBaseQ_le_comp_right F hF
    (U := P_sch.W θ)
    (V := fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
    (P := P_sch.P) Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    (h := proj) Measurable.of_discrete
  have hcorr : condEntropyBaseQ F (P_sch.W θ)
      (proj ∘ fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
      P_sch.P = 0 := P_sch.correctness θ
  exact le_antisymm (hle.trans_eq hcorr) (condEntropyBaseQ_nonneg F hF _ _ _)

/-- By the $[N, K]$ MDS property, all $M$ records $\mathcal{W}_{[M]}$ are deterministically
recoverable from the coded symbols $\mathcal{C}^\Gamma$ stored at any $K$-element server subset
$\Gamma \subseteq [N]$, so $H_q(\mathcal{W}_{[M]} \mid \mathcal{C}^\Gamma) = 0$. -/
theorem condEntropyBaseQ_W_all_given_storedData_subset (P_sch : CodedPIRScheme F M N K Ltilde)
    {Γ : Finset (Fin N)} (hK : 1 ≤ K) (hΓ : Γ.card = K) :
    condEntropyBaseQ F (fun ω (j : Fin M) ↦ P_sch.W j ω)
      (fun ω (i : Γ) (j : Fin M) ↦ P_sch.storedData i.1 j ω) P_sch.P = 0 := by
  have e : Fin K ≃ Γ := (Fintype.equivFinOfCardEq (by simp [hΓ])).symm
  let B : Matrix (Fin K) (Fin K) F := P_sch.G.submatrix id (fun k : Fin K ↦ (e k).1)
  have hUnit : IsUnit B := P_sch.hMDS.isUnit_submatrix hK e
  have hBT_det : IsUnit Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Bᵀ).mp ((Matrix.isUnit_transpose B).mpr hUnit)
  let decode : (Γ → Fin M → Matrix (Fin 1) (Fin Ltilde) F) →
      (Fin M → Matrix (Fin K) (Fin Ltilde) F) :=
    fun C j ↦ Bᵀ⁻¹ * Matrix.of fun (k : Fin K) (c : Fin Ltilde) ↦ C (e k) j 0 c
  refine condEntropyBaseQ_eq_zero_of_eq_comp (F := F) Measurable.of_discrete.aemeasurable
    (g := decode) fun ω ↦ ?_
  ext j r c
  let M_C : Matrix (Fin K) (Fin Ltilde) F :=
    Matrix.of fun (k : Fin K) (c' : Fin Ltilde) ↦ P_sch.storedData (e k).1 j ω 0 c'
  have hmul : M_C = Bᵀ * P_sch.W j ω := by
    ext k c'
    simp [M_C, B, Matrix.mul_apply]
  have hrec : Bᵀ⁻¹ * M_C = P_sch.W j ω := by
    rw [hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hBT_det]
  exact (congrArg (fun X ↦ X r c) hrec).symm

/-- For any $K$-element server subset $\Gamma \subseteq [N]$ with $1 \le K$, the joint base-$q$
entropy of the coded data $\mathcal{C}^\Gamma$ equals $M L$. -/
theorem entropyBaseQ_storedData_subset_eq (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) {Γ : Finset (Fin N)} (hK : 1 ≤ K) (hΓ : Γ.card = K) :
    entropyBaseQ F (fun ω (i : Γ) (j : Fin M) ↦ P_sch.storedData i.1 j ω) P_sch.P =
      (M : ℝ) * (P_sch.subpacketization : ℝ) := by
  let W_all := fun ω (j : Fin M) ↦ P_sch.W j ω
  let C_Γ := fun ω (i : Γ) (j : Fin M) ↦ P_sch.storedData i.1 j ω
  have h1 := entropyBaseQ_prod_eq_right F (U := W_all) (V := C_Γ) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h2 := entropyBaseQ_prod_eq_right F (U := C_Γ) (V := W_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have hswap : entropyBaseQ F (fun ω ↦ (W_all ω, C_Γ ω)) P_sch.P =
      entropyBaseQ F (fun ω ↦ (C_Γ ω, W_all ω)) P_sch.P :=
    (entropyBaseQ_comp_equiv F MeasurableEquiv.prodComm
      (Measurable.of_discrete.aemeasurable.prodMk Measurable.of_discrete.aemeasurable)).symm
  have hCW : condEntropyBaseQ F C_Γ W_all P_sch.P = 0 :=
    condEntropyBaseQ_eq_zero_of_eq_comp (F := F) Measurable.of_discrete.aemeasurable
      (g := fun w (i : Γ) (j : Fin M) ↦
        Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦ ∑ r : Fin K, P_sch.G r i.1 * w j r c)
      (fun _ ↦ rfl)
  have hWC : condEntropyBaseQ F W_all C_Γ P_sch.P = 0 :=
    condEntropyBaseQ_W_all_given_storedData_subset P_sch hK hΓ
  have hW := entropyBaseQ_W_all_eq P_sch hF
  linarith

end ModelIdentities

/-! ### Section 2.2: Privacy invariance, server independence, Han recursion, and Theorem 1 -/

section CapacityConverse

private lemma condEntropyReal_eq_sum_pmf {X Y : Type*} [Fintype X] [MeasurableSpace X]
    [Fintype Y] [MeasurableSpace Y]
    (ρ : Measure (X × Y)) (q : Y → PMF X)
    (hq : ∀ (y : Y) (x : X), ρ.real {(x, y)} = ρ.snd.real {y} * (q y x).toReal) :
    InformationTheory.condEntropyReal ρ =
      ∑ y : Y, ρ.snd.real {y} * InformationTheory.pmfShannonEntropyReal (q y) := by
  rw [InformationTheory.condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  by_cases hy : ρ.snd.real {y} = 0
  · simp [hy, hq]
  · rw [InformationTheory.pmfShannonEntropyReal_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [hq]
    by_cases hqx : (q y x).toReal = 0
    · simp [hqx]
    · rw [Real.log_div hy (mul_ne_zero hy hqx), Real.log_mul hy hqx, Real.negMulLog]
      ring

private lemma condEntropyRVReal_comp_indep {Ω α β γ : Type*} [MeasurableSpace Ω]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    [Fintype β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ]
    {V : Ω → β} {W : Ω → γ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hV : AEMeasurable V P) (hW : AEMeasurable W P)
    (hind : W ⟂ᵢ[P] V) (g : β → γ → α)
    (hg : Measurable (fun p : β × γ ↦ g p.1 p.2)) :
    InformationTheory.condEntropyRVReal (fun ω ↦ g (V ω) (W ω)) V P =
      ∑ v : β, (P.map V).real {v} *
        InformationTheory.shannonEntropyRVReal (g v) (P.map W) := by
  rw [InformationTheory.condEntropyRVReal_def, InformationTheory.condEntropyReal_def]
  let ρ := P.map (fun ω ↦ (g (V ω) (W ω), V ω))
  let μ := P.map W
  let ν := P.map V
  have hgVW : AEMeasurable (fun ω ↦ g (V ω) (W ω)) P := hg.comp_aemeasurable (hV.prodMk hW)
  have hsnd : ρ.snd = ν := Measure.snd_map_prodMk₀ hgVW hV
  have hprod : P.map (fun ω ↦ (W ω, V ω)) = μ.prod ν :=
    (indepFun_iff_map_prod_eq_prod_map_map hW hV).mp hind
  have hg' : Measurable (fun p : γ × β ↦ (g p.2 p.1, p.2)) :=
    (hg.comp measurable_swap).prodMk measurable_snd
  have hgv : ∀ v : β, Measurable (g v) := fun v ↦ hg.comp (measurable_const.prodMk measurable_id)
  have hρ : ∀ (a : α) (v : β), ρ.real {(a, v)} = (μ.map (g v)).real {a} * ν.real {v} := by
    intro a v
    have hmap : ρ = (P.map (fun ω ↦ (W ω, V ω))).map (fun p : γ × β ↦ (g p.2 p.1, p.2)) := by
      rw [AEMeasurable.map_map_of_aemeasurable hg'.aemeasurable (hW.prodMk hV)]
      rfl
    have hpre : (fun p : γ × β ↦ (g p.2 p.1, p.2)) ⁻¹' ({(a, v)} : Set (α × β)) =
        ((g v) ⁻¹' ({a} : Set α)) ×ˢ ({v} : Set β) := by
      ext ⟨w, v'⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_prod]
      exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩,
        fun ⟨h1, h2⟩ ↦ ⟨by simpa [h2] using h1, h2⟩⟩
    rw [Measure.real, hmap, hprod, Measure.map_apply hg' (measurableSet_singleton _),
      hpre, Measure.prod_prod, ENNReal.toReal_mul, Measure.real, Measure.real,
      Measure.map_apply (hgv v) (measurableSet_singleton _)]
  change ∑ v : β, ∑ a : α, ρ.real {(a, v)} * Real.log (ρ.snd.real {v} / ρ.real {(a, v)}) = _
  rw [hsnd]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  by_cases hv : ν.real {v} = 0
  · simp [hv, hρ, ν]
  · rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyReal_def,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [hρ]
    by_cases ha : (μ.map (g v)).real {a} = 0
    · simp [ha, μ]
    · rw [Real.log_div hv (mul_ne_zero ha hv), Real.log_mul ha hv, Real.negMulLog]
      ring

private lemma shannonEntropyRVReal_pi_uniformFintype {k : ℕ} {β α : Type*}
    [Fintype β] [Nonempty β] [MeasurableSpace β] [MeasurableSingletonClass β]
    [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (f : Fin k → β → α) :
    InformationTheory.shannonEntropyRVReal (fun w : Fin k → β ↦ fun i : Fin k ↦ f i (w i))
      (PMF.uniformFintype (Fin k → β)).toMeasure =
      ∑ i : Fin k,
        InformationTheory.shannonEntropyRVReal (f i) (PMF.uniformFintype β).toMeasure := by
  induction k with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.sum_empty]
    have hconst : (fun w : Fin 0 → β ↦ fun i : Fin 0 ↦ f i (w i)) =
        fun _ : Fin 0 → β ↦ (default : Fin 0 → α) :=
      funext fun _ ↦ Subsingleton.elim _ _
    rw [hconst, InformationTheory.shannonEntropyRVReal_const]
  | succ m ih =>
    let eβ : (Fin (m + 1) → β) ≃ β × (Fin m → β) :=
      (Fin.snocEquiv (fun _ : Fin (m + 1) ↦ β)).symm
    let eα : (Fin (m + 1) → α) ≃ᵐ α × (Fin m → α) :=
      ⟨(Fin.snocEquiv (fun _ : Fin (m + 1) ↦ α)).symm,
       Measurable.of_discrete, Measurable.of_discrete⟩
    let μ₁ := (PMF.uniformFintype β).toMeasure
    let μ₂ := (PMF.uniformFintype (Fin m → β)).toMeasure
    have hmapβ : (PMF.uniformFintype (Fin (m + 1) → β)).toMeasure.map eβ = μ₁.prod μ₂ := by
      rw [PMF.toMeasure_map _ _ Measurable.of_discrete, pmf_map_equiv_uniformFintype eβ,
        pmf_uniformFintype_prod, toMeasure_prod_eq]
    have hcomp : eα ∘ (fun w : Fin (m + 1) → β ↦ fun i : Fin (m + 1) ↦ f i (w i)) =
        Prod.map (f (Fin.last m)) (fun (w : Fin m → β) (j : Fin m) ↦ f j.castSucc (w j)) ∘
          eβ := by
      funext w
      ext
      · rfl
      · rfl
    rw [← InformationTheory.shannonEntropyRVReal_comp_equiv eα Measurable.of_discrete.aemeasurable,
      hcomp, InformationTheory.shannonEntropyRVReal_def,
      ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmapβ,
      ← Measure.map_prod_map μ₁ μ₂ Measurable.of_discrete Measurable.of_discrete,
      InformationTheory.shannonEntropyReal_eq_snd_add_condEntropyReal, Measure.snd_prod,
      InformationTheory.condEntropyReal_prod, ← InformationTheory.shannonEntropyRVReal_def,
      ← InformationTheory.shannonEntropyRVReal_def, ih, Fin.sum_univ_castSucc, add_comm]

private lemma natCast_mul_condEntropyRVReal_le_sum {Ω I ι : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (U : Ω → ∀ i : I, X i) (V : Ω → Y) (P : Measure Ω) [IsProbabilityMeasure P]
    (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (s : Finset ι) (S : ι → Finset I) {k : ℕ}
    (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (k : ℝ) * InformationTheory.condEntropyRVReal U V P ≤
      ∑ a ∈ s, InformationTheory.condEntropyRVReal (fun ω ↦ (S a).restrict (U ω)) V P := by
  classical
  have hΩne : Nonempty Ω := by
    by_contra h
    have h0 : (Set.univ : Set Ω) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω _ ↦ h ⟨ω⟩
    have huniv : P Set.univ = 1 := IsProbabilityMeasure.measure_univ
    rw [h0, measure_empty] at huniv
    exact zero_ne_one huniv
  let x₀ : ∀ i : I, X i := U (Classical.arbitrary Ω)
  let ρ := P.map (fun ω ↦ (U ω, V ω))
  have hsnd : ρ.snd = P.map V := Measure.snd_map_prodMk₀ hU hV
  let py : Y → PMF (∀ i : I, X i) := fun y ↦
    if hy : ρ.snd {y} ≠ 0 then
      PMF.ofFintype (fun x ↦ ρ {(x, y)} * (ρ.snd {y})⁻¹) (by
        have hsum : (∑ x : ∀ i : I, X i, ρ {(x, y)}) = ρ.snd {y} := by
          let emb : (∀ i : I, X i) ↪ (∀ i : I, X i) × Y :=
            ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩
          rw [Measure.snd_apply (measurableSet_singleton y),
            show Prod.snd ⁻¹' ({y} : Set Y) = ((Finset.univ.map emb : Finset _) : Set _) by
              ext ⟨x', y'⟩
              simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.mem_map,
                Finset.mem_univ, true_and, emb]
              exact ⟨fun h ↦ ⟨x', Prod.ext rfl h.symm⟩, fun ⟨x₁, h₁⟩ ↦ (Prod.mk.inj h₁).2.symm⟩,
            ← sum_measure_singleton, Finset.sum_map]
          rfl
        rw [← Finset.sum_mul, hsum, ENNReal.mul_inv_cancel hy (measure_ne_top _ _)])
    else
      PMF.pure x₀
  have hρ_all : ∀ (y : Y) (x : ∀ i : I, X i),
      ρ.real {(x, y)} = ρ.snd.real {y} * (py y x).toReal := by
    intro y x
    by_cases hy : ρ.snd {y} = 0
    · have hyr : ρ.snd.real {y} = 0 := by simp [Measure.real, hy]
      have hle : ρ {(x, y)} ≤ ρ (Prod.snd ⁻¹' {y}) :=
        measure_mono (Set.singleton_subset_iff.mpr rfl)
      have hx0 : ρ {(x, y)} = 0 :=
        le_antisymm (hle.trans ((Measure.snd_apply (measurableSet_singleton y)).symm.trans hy).le)
          (bot_le)
      simp [Measure.real, hy, hx0]
    · have hpy : py y x = ρ {(x, y)} * (ρ.snd {y})⁻¹ := by
        simp [py, hy]
      rw [hpy, ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real, Measure.real]
      have hyr : (ρ.snd {y}).toReal ≠ 0 :=
        (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
      field_simp [hyr]
  have hU_eq : InformationTheory.condEntropyRVReal U V P =
      ∑ y : Y, ρ.snd.real {y} * InformationTheory.shannonEntropyReal (py y).toMeasure := by
    rw [InformationTheory.condEntropyRVReal_def, condEntropyReal_eq_sum_pmf ρ py hρ_all]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [InformationTheory.shannonEntropyReal_toMeasure]
  have hS_eq : ∀ T : Finset I,
      InformationTheory.condEntropyRVReal (fun ω ↦ T.restrict (U ω)) V P =
        ∑ y : Y, ρ.snd.real {y} * InformationTheory.subsetEntropyReal (py y).toMeasure T := by
    intro T
    let ρT := P.map (fun ω ↦ (T.restrict (U ω), V ω))
    have hTU : AEMeasurable (fun ω ↦ T.restrict (U ω)) P :=
      (Measurable.of_discrete (f := T.restrict)).comp_aemeasurable hU
    have hsndT : ρT.snd = ρ.snd := by
      rw [Measure.snd_map_prodMk₀ hTU hV, hsnd]
    have hρT : ∀ (y : Y) (z : ∀ i : T, X i),
        ρT.real {(z, y)} = ρT.snd.real {y} * ((py y).map T.restrict z).toReal := by
      intro y z
      rw [hsndT]
      have hfib : ρT {(z, y)} = ∑ x ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z),
          ρ {(x, y)} := by
        have hmap : ρT = ρ.map (fun p : (∀ i : I, X i) × Y ↦ (T.restrict p.1, p.2)) := by
          rw [AEMeasurable.map_map_of_aemeasurable
            Measurable.of_discrete.aemeasurable (hU.prodMk hV)]
          rfl
        let emb : (∀ i : I, X i) ↪ (∀ i : I, X i) × Y :=
          ⟨fun x ↦ (x, y), fun _ _ h ↦ (Prod.mk.inj h).1⟩
        rw [hmap, Measure.map_apply Measurable.of_discrete (measurableSet_singleton _),
          show (fun p : (∀ i : I, X i) × Y ↦ (T.restrict p.1, p.2)) ⁻¹' ({(z, y)} : Set _) =
            (((Finset.univ.filter fun x : ∀ i : I, X i ↦ T.restrict x = z).map emb : Finset _) :
              Set ((∀ i : I, X i) × Y)) by
            ext ⟨x, y'⟩
            simp only [Set.mem_preimage, Set.mem_singleton_iff, Prod.mk.injEq, Finset.mem_coe,
              Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, emb]
            constructor
            · rintro ⟨hz, rfl⟩
              exact ⟨x, hz, rfl⟩
            · rintro ⟨x₁, hz, hmk⟩
              rcases Prod.mk.inj hmk with ⟨rfl, rfl⟩
              exact ⟨hz, rfl⟩,
          ← sum_measure_singleton, Finset.sum_map]
        rfl
      by_cases hy : ρ.snd {y} = 0
      · have hsum0 : ρT {(z, y)} = 0 := by
          rw [hfib]
          refine Finset.sum_eq_zero fun x _ ↦ ?_
          have hle : ρ {(x, y)} ≤ ρ (Prod.snd ⁻¹' {y}) :=
            measure_mono (Set.singleton_subset_iff.mpr rfl)
          exact le_antisymm
            (hle.trans ((Measure.snd_apply (measurableSet_singleton y)).symm.trans hy).le)
            (bot_le)
        simp [Measure.real, hy, hsum0]
      · rw [Measure.real, hfib, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _, PMF.map_apply,
          tsum_fintype]
        have hterm : (∑ x : ∀ i : I, X i, if z = T.restrict x then py y x else 0) =
            (∑ x ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z), ρ {(x, y)}) *
              (ρ.snd {y})⁻¹ := by
          have hitem : ∀ x : ∀ i : I, X i,
              (if z = T.restrict x then py y x else 0) =
                if T.restrict x = z then ρ {(x, y)} * (ρ.snd {y})⁻¹ else 0 := by
            intro x
            by_cases hx : T.restrict x = z
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hx.symm h),
                ite_eq_left_iff.mpr (fun h ↦ absurd hx h)]
              simp [py, hy]
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.symm hx),
                ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
          simp_rw [hitem, ← Finset.sum_filter, Finset.sum_mul]
        have hyr : (ρ.snd {y}).toReal ≠ 0 :=
          (ENNReal.toReal_pos hy (measure_ne_top _ _)).ne'
        have hLHS : (∑ a ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z),
            (ρ {(a, y)}).toReal) =
            (∑ a ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z),
              ρ {(a, y)}).toReal :=
          (ENNReal.toReal_sum (fun _ _ ↦ measure_ne_top _ _)).symm
        have hRHS : (∑ b : ∀ i : I, X i, if z = T.restrict b then py y b else 0).toReal =
            ((∑ x ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z), ρ {(x, y)}) *
              (ρ.snd {y})⁻¹).toReal := by
          trans (∑ x : ∀ i : I, X i, if z = T.restrict x then py y x else 0).toReal
          · exact congrArg ENNReal.toReal (Finset.sum_congr rfl fun _ _ ↦ rfl)
          · rw [hterm]
        calc (∑ a ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z),
                (ρ {(a, y)}).toReal)
            = (∑ a ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z),
                ρ {(a, y)}).toReal := hLHS
          _ = ρ.snd.real {y} *
                ((∑ x ∈ Finset.univ.filter (fun x : ∀ i : I, X i ↦ T.restrict x = z), ρ {(x, y)}) *
                  (ρ.snd {y})⁻¹).toReal := by
              rw [ENNReal.toReal_mul, ENNReal.toReal_inv, Measure.real]
              field_simp [hyr]
          _ = ρ.snd.real {y} *
                (∑ b : ∀ i : I, X i, if z = T.restrict b then py y b else 0).toReal := by
              rw [← hRHS]
          _ = _ := by
              exact congrArg (fun t : ℝ≥0∞ ↦ ρ.snd.real {y} * t.toReal)
                (Finset.sum_congr rfl fun _ _ ↦ by convert rfl)
    rw [InformationTheory.condEntropyRVReal_def,
      condEntropyReal_eq_sum_pmf ρT (fun y ↦ (py y).map T.restrict) hρT]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hsndT, InformationTheory.subsetEntropyReal_eq_shannonEntropyReal,
      PMF.toMeasure_map T.restrict (py y) Measurable.of_discrete,
      InformationTheory.shannonEntropyReal_toMeasure]
  rw [hU_eq, Finset.mul_sum]
  simp_rw [hS_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  rw [← Finset.mul_sum, mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (InformationTheory.natCast_mul_shannonEntropyReal_le_sum_subsetEntropyReal
      (py y).toMeasure s S hcov)
    measureReal_nonneg

/-- Conditional Han's inequality for base-$q$ Shannon entropy over a uniform-weight covering family
of coordinate subsets (`Section 2.2`, `Lemma 3`). -/
theorem natCast_mul_condEntropyBaseQ_le_sum {F : Type*} [Fintype F]
    {Ω I ι : Type*} [MeasurableSpace Ω]
    [DecidableEq I] [Fintype I] {X : I → Type*} [∀ i, Fintype (X i)]
    [∀ i, MeasurableSpace (X i)] [∀ i, MeasurableSingletonClass (X i)]
    {Y : Type*} [Fintype Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    (hF : 2 ≤ Fintype.card F) (U : Ω → ∀ i : I, X i) (V : Ω → Y) (P : Measure Ω)
    [IsProbabilityMeasure P] (hU : AEMeasurable U P) (hV : AEMeasurable V P)
    (s : Finset ι) (S : ι → Finset I) {k : ℕ}
    (hcov : ∀ i : I, k ≤ (s.filter fun a ↦ i ∈ S a).card) :
    (k : ℝ) * condEntropyBaseQ F U V P ≤
      ∑ a ∈ s, condEntropyBaseQ F (fun ω ↦ (S a).restrict (U ω)) V P := by
  have hlog : 0 < Real.log (Fintype.card F) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < Fintype.card F))
  rw [condEntropyBaseQ_def]
  simp_rw [condEntropyBaseQ_def, ← Finset.sum_div]
  rw [mul_div_assoc']
  exact div_le_div_of_nonneg_right
    (natCast_mul_condEntropyRVReal_le_sum U V P hU hV s S hcov) hlog.le

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  {M N K Ltilde : ℕ}

/-- **Lemma 1 (Eq. (9))**: For any record indices $\theta, \theta' \in [M]$, subset
$\Lambda \subseteq [M]$, and server $i \in [N]$, the conditional answer entropy satisfies
$H_q(\mathcal{A}_\theta^{(i)} \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
H_q(\mathcal{A}_{\theta'}^{(i)} \mid \mathcal{W}_\Lambda, \mathcal{Q})$. -/
theorem condEntropyBaseQ_A_eq_of_privacy (P_sch : CodedPIRScheme F M N K Ltilde)
    (θ θ' : Fin M) (Λ : Finset (Fin M)) (i : Fin N) :
    condEntropyBaseQ F (P_sch.A_rv θ i)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
    condEntropyBaseQ F (P_sch.A_rv θ' i)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  classical
  let W_all := fun ω (j : Fin M) ↦ P_sch.W j ω
  let W_Λ := fun ω (j : Λ) ↦ P_sch.W j.1 ω
  let ψ : P_sch.Seed → (Fin M × Fin N → P_sch.Query) × P_sch.Seed :=
    fun s ↦ (fun p ↦ P_sch.que p.1 s p.2, s)
  have hind : W_all ⟂ᵢ[P_sch.P] P_sch.Q_all := by
    change (id ∘ W_all) ⟂ᵢ[P_sch.P] (ψ ∘ P_sch.S)
    exact (indepFun_W_all_S P_sch).comp measurable_id Measurable.of_discrete
  let f : P_sch.Query → (Fin M → Matrix (Fin K) (Fin Ltilde) F) →
      P_sch.Answer × (Λ → Matrix (Fin K) (Fin Ltilde) F) :=
    fun q w ↦ (P_sch.ans i q (fun j ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
      ∑ r : Fin K, P_sch.G r i * w j r c), fun j : Λ ↦ w j.1)
  have hjoint : ∀ μ : Fin M,
      InformationTheory.condEntropyRVReal (fun ω ↦ (P_sch.A_rv μ i ω, W_Λ ω))
        P_sch.Q_all P_sch.P =
      ∑ q : P_sch.Query, (P_sch.P.map (P_sch.Q_rv μ i)).real {q} *
        InformationTheory.shannonEntropyRVReal (f q) (P_sch.P.map W_all) := by
    intro μ
    have hcomp : (fun ω ↦ (P_sch.A_rv μ i ω, W_Λ ω)) =
        fun ω ↦ f ((P_sch.Q_all ω).1 (μ, i)) (W_all ω) := rfl
    rw [hcomp, condEntropyRVReal_comp_indep Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hind (fun qall w ↦ f (qall.1 (μ, i)) w)
      Measurable.of_discrete]
    rw [← Finset.sum_fiberwise_of_maps_to (t := (Finset.univ : Finset P_sch.Query))
      (g := fun qall : (Fin M × Fin N → P_sch.Query) × P_sch.Seed ↦ qall.1 (μ, i))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    have hinner : ∑ qall ∈ Finset.univ.filter
        (fun qall : (Fin M × Fin N → P_sch.Query) × P_sch.Seed ↦ qall.1 (μ, i) = q),
        (P_sch.P.map P_sch.Q_all).real {qall} *
          InformationTheory.shannonEntropyRVReal (f (qall.1 (μ, i))) (P_sch.P.map W_all) =
        (∑ qall ∈ Finset.univ.filter
          (fun qall : (Fin M × Fin N → P_sch.Query) × P_sch.Seed ↦ qall.1 (μ, i) = q),
          (P_sch.P.map P_sch.Q_all).real {qall}) *
          InformationTheory.shannonEntropyRVReal (f q) (P_sch.P.map W_all) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun qall hqall ↦ ?_
      rw [(Finset.mem_filter.mp hqall).2]
    rw [hinner]
    congr 1
    have hmap_q : P_sch.P.map (P_sch.Q_rv μ i) =
        (P_sch.P.map P_sch.Q_all).map
          (fun qall : (Fin M × Fin N → P_sch.Query) × P_sch.Seed ↦ qall.1 (μ, i)) := by
      rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
      rfl
    rw [Measure.real, hmap_q, Measure.map_apply Measurable.of_discrete (measurableSet_singleton q),
      show (fun qall : (Fin M × Fin N → P_sch.Query) × P_sch.Seed ↦ qall.1 (μ, i)) ⁻¹'
          ({q} : Set _) =
        ((Finset.univ.filter fun qall : (Fin M × Fin N → P_sch.Query) × P_sch.Seed ↦
          qall.1 (μ, i) = q) : Set _) by ext qall; simp,
      ← sum_measure_singleton, ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _]
    rfl
  have hpriv : P_sch.P.map (P_sch.Q_rv θ i) = P_sch.P.map (P_sch.Q_rv θ' i) := by
    have h1 := congrArg (Measure.map Prod.fst) (P_sch.privacy i θ θ')
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      Measure.map_map Measurable.of_discrete Measurable.of_discrete] at h1
    exact h1
  have hchain_θ := InformationTheory.condEntropyRVReal_prod_left
    (U := P_sch.A_rv θ i) (V := W_Λ) (W := P_sch.Q_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hchain_θ' := InformationTheory.condEntropyRVReal_prod_left
    (U := P_sch.A_rv θ' i) (V := W_Λ) (W := P_sch.Q_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hjeq : InformationTheory.condEntropyRVReal (fun ω ↦ (P_sch.A_rv θ i ω, W_Λ ω))
      P_sch.Q_all P_sch.P =
      InformationTheory.condEntropyRVReal (fun ω ↦ (P_sch.A_rv θ' i ω, W_Λ ω))
        P_sch.Q_all P_sch.P := by
    rw [hjoint θ, hjoint θ', hpriv]
  rw [condEntropyBaseQ_def, condEntropyBaseQ_def]
  congr 1
  linarith

/-- **Lemma 2 (Eq. (10))**: For any $\theta \in [M]$, subset $\Lambda \subseteq [M]$,
and $K$-element server subset $\Gamma \subseteq [N]$ with $1 \le K$, the answers
$\{\mathcal{A}_\theta^{(i)} : i \in \Gamma\}$ are conditionally independent given
$(\mathcal{W}_\Lambda, \mathcal{Q})$, so
$H_q(\mathcal{A}_\theta^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
\sum_{i \in \Gamma} H_q(\mathcal{A}_\theta^{(i)} \mid \mathcal{W}_\Lambda, \mathcal{Q})$. -/
theorem condEntropyBaseQ_A_subset_eq_sum (P_sch : CodedPIRScheme F M N K Ltilde)
    (hK : 1 ≤ K) (θ : Fin M) (Λ : Finset (Fin M)) {Γ : Finset (Fin N)} (hΓ : Γ.card = K) :
    condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
    ∑ i ∈ Γ, condEntropyBaseQ F (P_sch.A_rv θ i)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  have eΓ : Fin K ≃ Γ := (Fintype.equivFinOfCardEq (by simp [hΓ])).symm
  let B : Matrix (Fin K) (Fin K) F := P_sch.G.submatrix id (fun k : Fin K ↦ (eΓ k).1)
  have hBT_det : IsUnit Bᵀ.det :=
    (Matrix.isUnit_iff_isUnit_det Bᵀ).mp
      ((Matrix.isUnit_transpose B).mpr (P_sch.hMDS.isUnit_submatrix hK eΓ))
  let Mat := Matrix (Fin K) (Fin Ltilde) F
  let Sym := Matrix (Fin 1) (Fin Ltilde) F
  let eSingle : Mat ≃ (Fin K → Sym) :=
    { toFun := fun W_j k ↦ Matrix.of fun (_ : Fin 1) (c : Fin Ltilde) ↦
        ∑ r : Fin K, P_sch.G r (eΓ k).1 * W_j r c
      invFun := fun C_j ↦ Bᵀ⁻¹ * Matrix.of fun (k : Fin K) (c : Fin Ltilde) ↦ C_j k 0 c
      left_inv := fun W_j ↦ by
        ext r c
        have hmul : (Matrix.of fun (k : Fin K) (c' : Fin Ltilde) ↦
            ∑ r' : Fin K, P_sch.G r' (eΓ k).1 * W_j r' c') = Bᵀ * W_j := by
          ext k c'
          rw [Matrix.mul_apply]
          simp [B]
        have hinv : Bᵀ⁻¹ * (Matrix.of fun (k : Fin K) (c' : Fin Ltilde) ↦
            ∑ r' : Fin K, P_sch.G r' (eΓ k).1 * W_j r' c') = W_j := by
          rw [hmul, Matrix.nonsing_inv_mul_cancel_left _ _ hBT_det]
        exact congrArg (fun X ↦ X r c) hinv
      right_inv := fun C_j ↦ by
        funext k
        ext r c
        fin_cases r
        let M_C : Matrix (Fin K) (Fin Ltilde) F :=
          Matrix.of fun (k' : Fin K) (c' : Fin Ltilde) ↦ C_j k' 0 c'
        have hrow : (∑ r' : Fin K, P_sch.G r' (eΓ k).1 * (Bᵀ⁻¹ * M_C) r' c) =
            (Bᵀ * (Bᵀ⁻¹ * M_C)) k c := by
          rw [Matrix.mul_apply]
          simp [B]
        dsimp
        rw [hrow, Matrix.mul_nonsing_inv_cancel_left _ _ hBT_det]
        rfl }
  let Λc := {j : Fin M // j ∉ Λ}
  let eΛ : (Λ → Mat) ≃ (Fin K → Λ → Sym) :=
    (Equiv.piCongrRight fun _ ↦ eSingle).trans (Equiv.piComm _)
  let eCompl : (Λc → Mat) ≃ (Fin K → Λc → Sym) :=
    (Equiv.piCongrRight fun _ ↦ eSingle).trans (Equiv.piComm _)
  let eSplitW : (Fin M → Mat) ≃ (Λ → Mat) × (Λc → Mat) :=
    Equiv.piEquivPiSubtypeProd (fun j : Fin M ↦ j ∈ Λ) (fun _ ↦ Mat)
  let eTotal : (Fin M → Mat) × P_sch.Seed ≃
      (Fin K → Λc → Sym) × ((Fin K → Λ → Sym) × P_sch.Seed) :=
    ((eSplitW.trans (eΛ.prodCongr eCompl)).trans (Equiv.prodComm _ _)).prodCongr
      (Equiv.refl P_sch.Seed) |>.trans (Equiv.prodAssoc _ _ _)
  let C_Λ := fun ω (k : Fin K) (j : Λ) ↦ P_sch.storedData (eΓ k).1 j.1 ω
  let C_compl := fun ω (k : Fin K) (j : Λc) ↦ P_sch.storedData (eΓ k).1 j.1 ω
  have hlaw : P_sch.P.map (fun ω ↦ (C_compl ω, (C_Λ ω, P_sch.S ω))) =
      ((PMF.uniformFintype (Fin K → Λc → Sym)).prod
        ((PMF.uniformFintype (Fin K → Λ → Sym)).prod P_sch.pS)).toMeasure := by
    have hmap : (fun ω ↦ (C_compl ω, (C_Λ ω, P_sch.S ω))) =
        eTotal ∘ fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.S ω) := rfl
    rw [hmap, ← Measure.map_map Measurable.of_discrete Measurable.of_discrete,
      P_sch.law_W_S, PMF.toMeasure_map _ _ Measurable.of_discrete]
    congr 1
    ext ⟨cC, cL, s⟩
    rw [PMF.map_apply, tsum_eq_single (eTotal.symm (cC, (cL, s)))]
    · simp only [Equiv.apply_symm_apply, ↓reduceIte, PMF.prod_apply, PMF.uniformFintype_apply]
      have hcard : Fintype.card (Fin M → Mat) =
          Fintype.card (Fin K → Λc → Sym) * Fintype.card (Fin K → Λ → Sym) := by
        rw [← Fintype.card_prod]
        exact Fintype.card_congr ((eSplitW.trans (eΛ.prodCongr eCompl)).trans (Equiv.prodComm _ _))
      rw [hcard, Nat.cast_mul, ENNReal.mul_inv (Or.inl (by simp))
        (Or.inl (ENNReal.natCast_ne_top _)), mul_assoc]
      rfl
    · intro x hx
      have : eTotal x ≠ (cC, (cL, s)) := fun h ↦ hx (by rw [← h, eTotal.symm_apply_apply])
      simp [Ne.symm this]
  have hlaw_Ccompl : P_sch.P.map C_compl =
      (PMF.uniformFintype (Fin K → Λc → Sym)).toMeasure := by
    have hfst := congrArg Measure.fst hlaw
    rw [Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.fst_prod] at hfst
    exact hfst
  have hind_base : C_compl ⟂ᵢ[P_sch.P] (fun ω ↦ (C_Λ ω, P_sch.S ω)) := by
    rw [indepFun_iff_map_prod_eq_prod_map_map Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, hlaw, toMeasure_prod_eq, hlaw_Ccompl]
    have hsnd := congrArg Measure.snd hlaw
    rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.snd_prod] at hsnd
    rw [hsnd]
  let ψQ : (Fin K → Λ → Sym) × P_sch.Seed →
      (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    fun ⟨cL, s⟩ ↦ (cL, (fun p ↦ P_sch.que p.1 s p.2, s))
  have hind : C_compl ⟂ᵢ[P_sch.P] (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) := by
    change (id ∘ C_compl) ⟂ᵢ[P_sch.P] (ψQ ∘ fun ω ↦ (C_Λ ω, P_sch.S ω))
    exact hind_base.comp measurable_id Measurable.of_discrete
  let eRight : (Λ → Mat) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
      (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    ⟨eΛ.prodCongr (Equiv.refl _), Measurable.of_discrete, Measurable.of_discrete⟩
  let eLeft : (Γ → P_sch.Answer) ≃ᵐ (Fin K → P_sch.Answer) :=
    ⟨Equiv.piCongrLeft' (fun _ ↦ P_sch.Answer) eΓ.symm,
     Measurable.of_discrete, Measurable.of_discrete⟩
  let f_k : Fin K → (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) →
      (Λc → Sym) → P_sch.Answer :=
    fun k v c_k ↦ P_sch.ans (eΓ k).1 (v.2.1 (θ, (eΓ k).1))
      (fun j ↦ if hj : j ∈ Λ then v.1 k ⟨j, hj⟩ else c_k ⟨j, hj⟩)
  have hsingle_ent : ∀ k : Fin K,
      InformationTheory.condEntropyRVReal (P_sch.A_rv θ (eΓ k).1)
        (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) P_sch.P =
      ∑ v : (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed),
        (P_sch.P.map (fun ω ↦ (C_Λ ω, P_sch.Q_all ω))).real {v} *
          InformationTheory.shannonEntropyRVReal (f_k k v)
            (PMF.uniformFintype (Λc → Sym)).toMeasure := by
    intro k
    have hcomp : P_sch.A_rv θ (eΓ k).1 =
        fun ω ↦ f_k k (C_Λ ω, P_sch.Q_all ω) (C_compl ω k) := by
      funext ω
      simp only [CodedPIRScheme.A_rv_apply, CodedPIRScheme.Q_all_apply, CodedPIRScheme.Q_rv_apply,
        f_k, C_Λ, C_compl]
      congr 1
      funext j
      split_ifs <;> rfl
    rw [hcomp, condEntropyRVReal_comp_indep Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hind (fun v c ↦ f_k k v (c k)) (measurable_of_finite _),
      hlaw_Ccompl]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    congr 1
    let ek := Equiv.piSplitAt k (fun _ : Fin K ↦ (Λc → Sym))
    have hmapk : (PMF.uniformFintype (Fin K → Λc → Sym)).toMeasure.map (fun c ↦ c k) =
        (PMF.uniformFintype (Λc → Sym)).toMeasure := by
      have h1 : (PMF.uniformFintype (Fin K → Λc → Sym)).toMeasure.map ek =
          ((PMF.uniformFintype (Λc → Sym)).prod
            (PMF.uniformFintype ({k' : Fin K // k' ≠ k} → Λc → Sym))).toMeasure := by
        rw [PMF.toMeasure_map _ _ Measurable.of_discrete, pmf_map_equiv_uniformFintype ek,
          pmf_uniformFintype_prod]
      have h2 := congrArg Measure.fst h1
      rw [Measure.fst_map_prodMk₀ Measurable.of_discrete.aemeasurable
        Measurable.of_discrete.aemeasurable, toMeasure_prod_eq, Measure.fst_prod] at h2
      exact h2
    rw [InformationTheory.shannonEntropyRVReal_def, InformationTheory.shannonEntropyRVReal_def]
    change InformationTheory.shannonEntropyReal
      ((PMF.uniformFintype (Fin K → Λc → Sym)).toMeasure.map (f_k k v ∘ fun c ↦ c k)) = _
    rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmapk]
  have hall_ent :
      InformationTheory.condEntropyRVReal (fun ω (k : Fin K) ↦ P_sch.A_rv θ (eΓ k).1 ω)
        (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) P_sch.P =
      ∑ k : Fin K, InformationTheory.condEntropyRVReal (P_sch.A_rv θ (eΓ k).1)
        (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) P_sch.P := by
    have hcomp : (fun ω (k : Fin K) ↦ P_sch.A_rv θ (eΓ k).1 ω) =
        fun ω k ↦ f_k k (C_Λ ω, P_sch.Q_all ω) (C_compl ω k) := by
      funext ω k
      simp only [CodedPIRScheme.A_rv_apply, CodedPIRScheme.Q_all_apply, CodedPIRScheme.Q_rv_apply,
        f_k, C_Λ, C_compl]
      congr 1
      funext j
      split_ifs <;> rfl
    rw [hcomp, condEntropyRVReal_comp_indep Measurable.of_discrete.aemeasurable
      Measurable.of_discrete.aemeasurable hind (fun v c k ↦ f_k k v (c k))
      (measurable_of_finite _), hlaw_Ccompl]
    have hpi : ∀ v : (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed),
        InformationTheory.shannonEntropyRVReal
            (fun w : Fin K → Λc → Sym ↦ fun k : Fin K ↦ f_k k v (w k))
          (PMF.uniformFintype (Fin K → Λc → Sym)).toMeasure =
        ∑ k : Fin K, InformationTheory.shannonEntropyRVReal (f_k k v)
          (PMF.uniformFintype (Λc → Sym)).toMeasure :=
      fun v ↦ shannonEntropyRVReal_pi_uniformFintype (fun k ↦ f_k k v)
    have hmul_sum : ∑ v : (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed),
        (P_sch.P.map (fun ω ↦ (C_Λ ω, P_sch.Q_all ω))).real {v} *
          InformationTheory.shannonEntropyRVReal
            (fun w : Fin K → Λc → Sym ↦ fun k : Fin K ↦ f_k k v (w k))
            (PMF.uniformFintype (Fin K → Λc → Sym)).toMeasure =
        ∑ v : (Fin K → Λ → Sym) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed),
          ∑ k : Fin K, (P_sch.P.map (fun ω ↦ (C_Λ ω, P_sch.Q_all ω))).real {v} *
            InformationTheory.shannonEntropyRVReal (f_k k v)
              (PMF.uniformFintype (Λc → Sym)).toMeasure := by
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hpi v, Finset.mul_sum]
    rw [hmul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ (hsingle_ent k).symm
  have hfnL : (eLeft ∘ fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω) =
      fun ω (k : Fin K) ↦ P_sch.A_rv θ (eΓ k).1 ω := by
    funext ω k
    rfl
  have hfnR : (eRight ∘ fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
      fun ω ↦ (C_Λ ω, P_sch.Q_all ω) := rfl
  rw [← condEntropyBaseQ_comp_equiv_right F eRight
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    ← condEntropyBaseQ_comp_equiv_left F eLeft
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
    hfnL, hfnR, condEntropyBaseQ_def, hall_ent, Finset.sum_div]
  simp_rw [← condEntropyBaseQ_def]
  have hsum_eq : (∑ k : Fin K, condEntropyBaseQ F (P_sch.A_rv θ (eΓ k).1)
        (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) P_sch.P) =
      ∑ i : Γ, condEntropyBaseQ F (P_sch.A_rv θ i.1)
        (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) P_sch.P :=
    eΓ.sum_comp (fun i : Γ ↦ condEntropyBaseQ F (P_sch.A_rv θ i.1)
      (fun ω ↦ (C_Λ ω, P_sch.Q_all ω)) P_sch.P)
  rw [hsum_eq, ← Finset.sum_coe_sort Γ]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← condEntropyBaseQ_comp_equiv_right F eRight
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, hfnR]

/-- **Eq. (11)**: For any $\theta, \theta' \in [M]$, subset
$\Lambda \subseteq [M]$, and $K$-element server subset $\Gamma \subseteq [N]$ with $1 \le K$,
$H_q(\mathcal{A}_\theta^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
H_q(\mathcal{A}_{\theta'}^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q})$. -/
theorem condEntropyBaseQ_A_subset_eq_of_card_eq (P_sch : CodedPIRScheme F M N K Ltilde)
    (hK : 1 ≤ K) (θ θ' : Fin M) (Λ : Finset (Fin M)) {Γ : Finset (Fin N)} (hΓ : Γ.card = K) :
    condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
    condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ' i.1 ω)
      (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  rw [condEntropyBaseQ_A_subset_eq_sum P_sch hK θ Λ hΓ,
    condEntropyBaseQ_A_subset_eq_sum P_sch hK θ' Λ hΓ]
  exact Finset.sum_congr rfl fun i _ ↦ condEntropyBaseQ_A_eq_of_privacy P_sch θ θ' Λ i

/-- **Lemma 3 (Eqs. (12)–(13))**: Recursive lower bound on conditional joint answer entropy via
Han's inequality: for $1 \le K \le N$, $\Lambda \subseteq [M]$, $\theta \in [M]$, and
$\theta' \notin \Lambda$,
$$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q}) \ge
\frac{KL}{N} + \frac{K}{N} H_q(\mathcal{A}_{\theta'}^{[N]} \mid \mathcal{W}_{\Lambda \cup
\{\theta'\}}, \mathcal{Q}).$$ -/
theorem condEntropyBaseQ_A_all_ge_recursion (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hK : 1 ≤ K) (hKN : K ≤ N)
    (Λ : Finset (Fin M)) (θ : Fin M) {θ' : Fin M} (hθ' : θ' ∉ Λ) :
    ((K : ℝ) * (P_sch.subpacketization : ℝ)) / (N : ℝ) +
      ((K : ℝ) / (N : ℝ)) *
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
          (fun ω ↦ (fun j : (insert θ' Λ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
          P_sch.P ≤
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
        (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  let V := fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)
  let s := (Finset.univ : Finset (Fin N)).powersetCard K
  have hchoose_pos : (0 : ℝ) < (Nat.choose N K : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hKN)
  have h1 : ∑ Γ ∈ s,
      condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω) V P_sch.P ≤
      (Nat.choose N K : ℝ) *
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) V P_sch.P := by
    have hsum := Finset.sum_le_sum (s := s) fun Γ _ ↦
      condEntropyBaseQ_comp_le_left (F := F) hF
        (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (V := V) (P := P_sch.P)
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
        (g := fun a : Fin N → P_sch.Answer ↦ fun i : Γ ↦ a i.1)
    have hsum' : ∑ Γ ∈ s,
        condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω) V P_sch.P ≤
        ∑ _ ∈ s, condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) V P_sch.P := hsum
    rwa [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsum'
  have h2 : ∑ Γ ∈ s,
      condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ i.1 ω) V P_sch.P =
      ∑ Γ ∈ s,
        condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ' i.1 ω) V P_sch.P := by
    refine Finset.sum_congr rfl fun Γ hΓ ↦ ?_
    exact condEntropyBaseQ_A_subset_eq_of_card_eq P_sch hK θ θ' Λ
      (Finset.mem_powersetCard.mp hΓ).2
  have hcov : ∀ i : Fin N,
      Nat.choose (N - 1) (K - 1) ≤ (s.filter fun Γ ↦ i ∈ Γ).card := by
    intro i
    let eCov : {Γ' : Finset (Fin N) // Γ' ∈ (Finset.univ.erase i).powersetCard (K - 1)} ≃
        {Γ : Finset (Fin N) // Γ ∈ s.filter fun Γ ↦ i ∈ Γ} :=
      { toFun := fun ⟨Γ', hΓ'⟩ ↦
          let hmem := Finset.mem_powersetCard.mp hΓ'
          have hi : i ∉ Γ' := fun h ↦ (Finset.mem_erase.mp (hmem.1 h)).1 rfl
          ⟨insert i Γ', Finset.mem_filter.mpr
            ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
              by rw [Finset.card_insert_of_notMem hi, hmem.2]; omega⟩,
             Finset.mem_insert_self i Γ'⟩⟩
        invFun := fun ⟨Γ, hΓ⟩ ↦
          let hf := Finset.mem_filter.mp hΓ
          let hmem := Finset.mem_powersetCard.mp hf.1
          ⟨Γ.erase i, Finset.mem_powersetCard.mpr
            ⟨fun x hx ↦ Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
             by rw [Finset.card_erase_of_mem hf.2, hmem.2]⟩⟩
        left_inv := fun ⟨Γ', hΓ'⟩ ↦ by
          have hi : i ∉ Γ' := fun h ↦
            (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hΓ').1 h)).1 rfl
          ext x
          simp [Finset.erase_insert hi]
        right_inv := fun ⟨Γ, hΓ⟩ ↦ by
          ext x
          simp [Finset.insert_erase (Finset.mem_filter.mp hΓ).2] }
    have hcard := Fintype.card_congr eCov
    simp only [Fintype.card_coe, Finset.card_powersetCard, Finset.card_erase_of_mem
      (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.le
  have hhan : ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) *
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P ≤
      ∑ Γ ∈ s,
        condEntropyBaseQ F (fun ω (i : Γ) ↦ P_sch.A_rv θ' i.1 ω) V P_sch.P := by
    rw [condEntropyBaseQ_def]
    simp_rw [condEntropyBaseQ_def, ← Finset.sum_div]
    rw [mul_div_assoc']
    exact div_le_div_of_nonneg_right
      (natCast_mul_condEntropyRVReal_le_sum
        (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P
        Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable s id hcov)
      (log_card_pos hF).le
  have hchain1 := condEntropyBaseQ_prod_left F
    (U := P_sch.W θ') (V := fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) (W := V) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hchain2 := condEntropyBaseQ_prod_left F
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) (V := P_sch.W θ') (W := V) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap : condEntropyBaseQ F (fun ω ↦ (P_sch.W θ' ω, fun i : Fin N ↦ P_sch.A_rv θ' i ω))
      V P_sch.P =
      condEntropyBaseQ F (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ' i ω, P_sch.W θ' ω))
        V P_sch.P :=
    (condEntropyBaseQ_comp_equiv_left F MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
  have hzero : condEntropyBaseQ F (P_sch.W θ')
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ' i ω, V ω)) P_sch.P = 0 := by
    let eAssoc : (Fin N → P_sch.Answer) × ((Λ → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed)) ≃ᵐ
        (Fin N → P_sch.Answer) × (Λ → Matrix (Fin K) (Fin Ltilde) F) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
      ⟨Equiv.refl _, Measurable.of_discrete, Measurable.of_discrete⟩
    have hfn : (eAssoc ∘ fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ' i ω, V ω)) =
        fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ' i ω,
          fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := rfl
    rw [← condEntropyBaseQ_comp_equiv_right F eAssoc
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, hfn]
    exact condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero P_sch hF Λ θ'
  have hWθ' : condEntropyBaseQ F (P_sch.W θ') V P_sch.P = P_sch.subpacketization :=
    condEntropyBaseQ_W_given_W_subset_Q P_sch hF Λ hθ'
  let eIns : Matrix (Fin K) (Fin Ltilde) F × (Λ → Matrix (Fin K) (Fin Ltilde) F) ≃
      (↥(insert θ' Λ) → Matrix (Fin K) (Fin Ltilde) F) :=
    { toFun := fun p j ↦ if hxa : j.1 = θ' then p.1 else
        p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hxa⟩
      invFun := fun f ↦ (f ⟨θ', Finset.mem_insert_self θ' Λ⟩,
        fun j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      left_inv := fun ⟨w0, g⟩ ↦ by
        refine Prod.ext (by simp) ?_
        funext j
        have hne : j.1 ≠ θ' := fun h ↦ hθ' (h ▸ j.2)
        exact dite_eq_right_of_eq_false (eq_false hne)
      right_inv := fun f ↦ by
        funext j
        by_cases hxa : j.1 = θ'
        · dsimp
          rw [ite_eq_left_iff.mpr (fun h ↦ absurd hxa h)]
          exact congrArg f (Subtype.ext hxa.symm)
        · exact dite_eq_right_of_eq_false (eq_false hxa) }
  let eInsQ : (Matrix (Fin K) (Fin Ltilde) F × (Λ → Matrix (Fin K) (Fin Ltilde) F)) ×
      ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
      (↥(insert θ' Λ) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    ⟨eIns.prodCongr (Equiv.refl _), Measurable.of_discrete, Measurable.of_discrete⟩
  have hins_eq : condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
      (fun ω ↦ (P_sch.W θ' ω, V ω)) P_sch.P =
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
        (fun ω ↦ (fun j : (insert θ' Λ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
        P_sch.P := by
    let eAssoc2 : (Matrix (Fin K) (Fin Ltilde) F ×
        ((Λ → Matrix (Fin K) (Fin Ltilde) F) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed))) ≃ᵐ
        (Matrix (Fin K) (Fin Ltilde) F × (Λ → Matrix (Fin K) (Fin Ltilde) F)) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
      ⟨(Equiv.prodAssoc _ _ _).symm, Measurable.of_discrete, Measurable.of_discrete⟩
    have hfn : ((eAssoc2.trans eInsQ) ∘ fun ω ↦ (P_sch.W θ' ω, V ω)) =
        fun ω ↦ (fun j : (insert θ' Λ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := by
      ext ω : 1
      apply Prod.ext
      · ext j r c
        by_cases hjt : j.1 = θ'
        · simp [eAssoc2, eInsQ, eIns, V, hjt]
        · simp [eAssoc2, eInsQ, eIns, V, hjt]
      · rfl
    rw [← hfn, condEntropyBaseQ_comp_equiv_right F (eAssoc2.trans eInsQ)
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hθ'_eq : condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P =
      (P_sch.subpacketization : ℝ) +
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
          (fun ω ↦ (fun j : (insert θ' Λ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
          P_sch.P := by
    linarith
  have hbinom_nat : N * Nat.choose (N - 1) (K - 1) = Nat.choose N K * K := by
    have h := Nat.add_one_mul_choose_eq (N - 1) (K - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hK] at h
  have hbinom : (N : ℝ) * ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) =
      (Nat.choose N K : ℝ) * (K : ℝ) := by
    exact_mod_cast hbinom_nat
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hcomb : ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) *
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P ≤
      (Nat.choose N K : ℝ) *
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) V P_sch.P := by
    linarith
  have hmulN := mul_le_mul_of_nonneg_left hcomb hN_pos.le
  rw [← mul_assoc, hbinom, mul_comm (Nat.choose N K : ℝ) (K : ℝ), mul_assoc,
    mul_comm (N : ℝ), mul_assoc] at hmulN
  have hdiv : (K : ℝ) * condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P ≤
      (N : ℝ) * condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) V P_sch.P := by
    nlinarith
  have hdivN := (div_le_iff₀' hN_pos).mpr hdiv
  calc
    ((K : ℝ) * (P_sch.subpacketization : ℝ)) / (N : ℝ) +
        ((K : ℝ) / (N : ℝ)) *
          condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
            (fun ω ↦ (fun j : (insert θ' Λ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
            P_sch.P
      = ((K : ℝ) * ((P_sch.subpacketization : ℝ) +
          condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
            (fun ω ↦ (fun j : (insert θ' Λ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
            P_sch.P)) / (N : ℝ) := by ring
    _ = ((K : ℝ) * condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P) /
          (N : ℝ) := by rw [← hθ'_eq]
    _ ≤ condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) V P_sch.P := hdivN

/-- Iterated Han lower bound on $H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\Lambda,
\mathcal{Q})$ by induction on $|[M] \setminus \Lambda|$. -/
lemma condEntropyBaseQ_A_all_given_W_subset_ge_sum (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hK : 1 ≤ K) (hKN : K ≤ N) :
    ∀ (r : ℕ) (Λ : Finset (Fin M)) (θ : Fin M),
      M - Λ.card = r →
      (∑ i ∈ Finset.Ico 1 (r + 1), ((K : ℝ) / (N : ℝ)) ^ i) * (P_sch.subpacketization : ℝ) ≤
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
          (fun ω ↦ (fun j : Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  intro r
  induction r with
  | zero =>
    intro Λ θ _
    simp only [Nat.reduceAdd, Finset.Ico_self, Finset.sum_empty, zero_mul]
    exact condEntropyBaseQ_nonneg F hF _ _ _
  | succ r ih =>
    intro Λ θ hr
    have hcard_lt : Λ.card < M := by omega
    have hne_univ : (Finset.univ \ Λ).Nonempty := by
      rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ Λ),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨θ', hθ'_mem⟩ := hne_univ
    have hθ' : θ' ∉ Λ := (Finset.mem_sdiff.mp hθ'_mem).2
    have hr' : M - (insert θ' Λ).card = r := by
      rw [Finset.card_insert_of_notMem hθ']
      omega
    have hrec := condEntropyBaseQ_A_all_ge_recursion P_sch hF hK hKN Λ θ hθ'
    have hih := ih (insert θ' Λ) θ' hr'
    have hKN_nonneg : (0 : ℝ) ≤ (K : ℝ) / (N : ℝ) := by positivity
    have hsum_split :
        (∑ i ∈ Finset.Ico 1 (r + 2), ((K : ℝ) / (N : ℝ)) ^ i) * (P_sch.subpacketization : ℝ) =
        ((K : ℝ) * (P_sch.subpacketization : ℝ)) / (N : ℝ) +
          ((K : ℝ) / (N : ℝ)) *
            ((∑ i ∈ Finset.Ico 1 (r + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
              (P_sch.subpacketization : ℝ)) := by
      rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 2), pow_one]
      have hshift : ∑ i ∈ Finset.Ico 2 (r + 2), ((K : ℝ) / (N : ℝ)) ^ i =
          ((K : ℝ) / (N : ℝ)) * ∑ i ∈ Finset.Ico 1 (r + 1), ((K : ℝ) / (N : ℝ)) ^ i := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
        · intro i hi
          have := (Finset.mem_Ico.mp hi)
          exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        · intro a ha b hb h
          have := (Finset.mem_Ico.mp ha)
          have := (Finset.mem_Ico.mp hb)
          omega
        · intro b hb
          have := (Finset.mem_Ico.mp hb)
          exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro i hi
          have hi2 := (Finset.mem_Ico.mp hi).1
          conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
      rw [hshift]
      ring
    linarith [mul_le_mul_of_nonneg_left hih hKN_nonneg]

private lemma condEntropyBaseQ_A_all_ge_range_sum (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N) (θ : Fin M) :
    (∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i) * (P_sch.subpacketization : ℝ) ≤
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) P_sch.Q_all P_sch.P := by
  have hchain1 := condEntropyBaseQ_prod_left F
    (U := P_sch.W θ) (V := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (W := P_sch.Q_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hchain2 := condEntropyBaseQ_prod_left F
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (V := P_sch.W θ) (W := P_sch.Q_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap : condEntropyBaseQ F (fun ω ↦ (P_sch.W θ ω, fun i : Fin N ↦ P_sch.A_rv θ i ω))
      P_sch.Q_all P_sch.P =
      condEntropyBaseQ F (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.W θ ω))
        P_sch.Q_all P_sch.P :=
    (condEntropyBaseQ_comp_equiv_left F MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
  let eEmpty : ((∅ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
      ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
      (Fin M × Fin N → P_sch.Query) × P_sch.Seed :=
    ⟨{ toFun := Prod.snd
       invFun := fun q ↦ (fun i ↦ False.elim (Finset.notMem_empty i.1 i.2), q)
       left_inv := fun ⟨f, q⟩ ↦
         Prod.ext (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) rfl
       right_inv := fun _ ↦ rfl },
     Measurable.of_discrete, Measurable.of_discrete⟩
  have hW_Q : condEntropyBaseQ F (P_sch.W θ) P_sch.Q_all P_sch.P = P_sch.subpacketization := by
    have h0 := condEntropyBaseQ_W_given_W_subset_Q P_sch hF ∅ (Finset.notMem_empty θ)
    have hfn : (eEmpty ∘ fun ω ↦ (fun j : (∅ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
        P_sch.Q_all := rfl
    rw [← hfn, condEntropyBaseQ_comp_equiv_right F eEmpty
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    exact h0
  have hcorr_Q : condEntropyBaseQ F (P_sch.W θ)
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.Q_all ω)) P_sch.P = 0 := by
    have h0 := condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero P_sch hF ∅ θ
    let eAssoc : (Fin N → P_sch.Answer) ×
        ((∅ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
        (Fin N → P_sch.Answer) × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
      ⟨{ toFun := fun ⟨a, _, q⟩ ↦ (a, q)
         invFun := fun ⟨a, q⟩ ↦ (a, fun i ↦ False.elim (Finset.notMem_empty i.1 i.2), q)
         left_inv := fun ⟨_, _, _⟩ ↦
           Prod.ext rfl (Prod.ext (funext fun i ↦ False.elim (Finset.notMem_empty i.1 i.2)) rfl)
         right_inv := fun _ ↦ rfl },
       Measurable.of_discrete, Measurable.of_discrete⟩
    have hfn : (eAssoc ∘ fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω,
        fun j : (∅ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
        fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ i ω, P_sch.Q_all ω) := rfl
    rw [← hfn, condEntropyBaseQ_comp_equiv_right F eAssoc
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    exact h0
  let eSing : Matrix (Fin K) (Fin Ltilde) F × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
      (({θ} : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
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
      fun ω ↦ (fun j : ({θ} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := by
    funext ω
    refine Prod.ext (funext fun j ↦ ?_) rfl
    have hj : j.1 = θ := Finset.mem_singleton.mp j.2
    exact congrArg (fun x ↦ P_sch.W x ω) hj.symm
  have hA_Wθ : condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
      (fun ω ↦ (P_sch.W θ ω, P_sch.Q_all ω)) P_sch.P =
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
        (fun ω ↦ (fun j : ({θ} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
    rw [← hfnSing, condEntropyBaseQ_comp_equiv_right F eSing
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
  have hsub := condEntropyBaseQ_A_all_given_W_subset_ge_sum P_sch hF hK hKN (M - 1) {θ} θ
    (by simp)
  have hrange : (∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i) * (P_sch.subpacketization : ℝ) =
      (P_sch.subpacketization : ℝ) +
        (∑ i ∈ Finset.Ico 1 (M - 1 + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
          (P_sch.subpacketization : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M), pow_zero,
      Nat.sub_add_cancel hM]
    ring
  linarith

/-- **Theorem 1 converse (Eq. (14))**: For $1 \le M$, $1 \le K \le N$, and any
$\theta \in [M]$,
$$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{Q}) \ge
\sum_{i=1}^{M-1} \left(\frac{K}{N}\right)^i L.$$ -/
theorem condEntropyBaseQ_A_all_ge_sum (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N) (θ : Fin M) :
    (∑ i ∈ Finset.Ico 1 M, ((K : ℝ) / (N : ℝ)) ^ i) * (P_sch.subpacketization : ℝ) ≤
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) P_sch.Q_all P_sch.P := by
  have hrange := condEntropyBaseQ_A_all_ge_range_sum P_sch hF hM hK hKN θ
  have hsplit : (∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i) *
      (P_sch.subpacketization : ℝ) =
      (P_sch.subpacketization : ℝ) +
        (∑ i ∈ Finset.Ico 1 M, ((K : ℝ) / (N : ℝ)) ^ i) * (P_sch.subpacketization : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M), pow_zero]
    ring
  have hL_nonneg : (0 : ℝ) ≤ (P_sch.subpacketization : ℝ) := Nat.cast_nonneg _
  linarith

/-- Positivity of the coded PIR capacity for $M \ge 1$. -/
lemma codedPIRCapacity_pos (hM : 1 ≤ M) : 0 < codedPIRCapacity M N K := by
  rw [codedPIRCapacity_def, inv_pos]
  have hKN_nonneg : (0 : ℝ) ≤ (K : ℝ) / (N : ℝ) := by positivity
  have h0 : 0 ∈ Finset.range M := Finset.mem_range.mpr (by omega)
  have hle : ((K : ℝ) / (N : ℝ)) ^ 0 ≤ ∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i :=
    Finset.single_le_sum (fun i _ ↦ pow_nonneg hKN_nonneg i) h0
  simp only [pow_zero] at hle
  linarith

/-- **Theorem 1 converse (Eq. (17))**: For any coded PIR scheme with $1 \le M$ and
$1 \le K \le N$, the download size satisfies
$D(\theta) \ge L / \mathcal{C}_{\mathrm{C-PIR}}$. -/
theorem downloadSize_ge_subpacketization_div_capacity (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N) (θ : Fin M) :
    (P_sch.subpacketization : ℝ) / codedPIRCapacity M N K ≤ P_sch.downloadSize θ := by
  have h1 := condEntropyBaseQ_A_all_ge_range_sum P_sch hF hM hK hKN θ
  have h2 := condEntropyBaseQ_le_entropyBaseQ F hF
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω) (V := P_sch.Q_all) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
  have h3 := entropyBaseQ_pi_le_sum (F := F) hF
    (U := fun (i : Fin N) ω ↦ P_sch.A_rv θ i ω) P_sch.P
    (fun _ ↦ Measurable.of_discrete.aemeasurable)
  rw [codedPIRCapacity_def, div_inv_eq_mul, mul_comm, CodedPIRScheme.downloadSize_def]
  linarith

/-- **Theorem 1 converse (Eq. (17))**: For any coded PIR scheme with $1 \le M$,
$1 \le K \le N$, and $1 \le \tilde{L}$, the PIR rate is bounded above by the coded PIR capacity:
$\mathcal{R}(\theta) \le \mathcal{C}_{\mathrm{C-PIR}}$. -/
theorem pirRate_le_codedPIRCapacity (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N)
    (hL : 1 ≤ Ltilde) (θ : Fin M) :
    P_sch.pirRate θ ≤ codedPIRCapacity M N K := by
  have hcap_pos := codedPIRCapacity_pos (N := N) (K := K) hM
  have hsub_pos : (0 : ℝ) < (P_sch.subpacketization : ℝ) := by
    have hmul_pos : 0 < K * Ltilde := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr hmul_pos
  have hd_ge := downloadSize_ge_subpacketization_div_capacity P_sch hF hM hK hKN θ
  have hd_pos : 0 < P_sch.downloadSize θ := lt_of_lt_of_le (div_pos hsub_pos hcap_pos) hd_ge
  rw [CodedPIRScheme.pirRate_def, div_le_iff₀ hd_pos]
  exact (div_le_iff₀' hcap_pos).mp hd_ge

/-- A coded PIR scheme achieves capacity if and only if its download size equals
$L / \mathcal{C}_{\mathrm{C-PIR}}$ for every desired record index $\theta \in [M]$. -/
theorem capacityAchieving_iff_downloadSize_eq (P_sch : CodedPIRScheme F M N K Ltilde)
    (hF : 2 ≤ Fintype.card F) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N)
    (hL : 1 ≤ Ltilde) :
    P_sch.IsCapacityAchieving ↔
      ∀ θ : Fin M, P_sch.downloadSize θ =
        (P_sch.subpacketization : ℝ) / codedPIRCapacity M N K := by
  have hcap_pos := codedPIRCapacity_pos (N := N) (K := K) hM
  have hsub_pos : (0 : ℝ) < (P_sch.subpacketization : ℝ) := by
    have hmul_pos : 0 < K * Ltilde := Nat.mul_pos (by omega) (by omega)
    exact Nat.cast_pos.mpr hmul_pos
  refine forall_congr' fun θ ↦ ?_
  have hd_pos : 0 < P_sch.downloadSize θ :=
    lt_of_lt_of_le (div_pos hsub_pos hcap_pos)
      (downloadSize_ge_subpacketization_div_capacity P_sch hF hM hK hKN θ)
  rw [CodedPIRScheme.pirRate_def, div_eq_iff hd_pos.ne', eq_div_iff hcap_pos.ne',
    mul_comm (P_sch.downloadSize θ), eq_comm]

end CapacityConverse

end Papers.arxiv_1712_02466
