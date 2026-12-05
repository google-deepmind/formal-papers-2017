module

public import Papers.arxiv_1712_02466.Defs
public import Papers.arxiv_1712_02466.CapacityConverse
public import Papers.arxiv_1712_02466.CapacityIdentities

/-!
# Subset Conditional Entropy Symmetry for Capacity-Achieving Coded PIR

Characterization of the conditional joint answer entropy
$H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q})$ for nonempty record
subsets $\Lambda \subseteq [M]$ with $\theta \in \Lambda$, and the $K$-server subset conditional
entropy symmetry identity (`Lemma 5`, Eq. (21)) for capacity-achieving coded PIR schemes.

## Main declarations

- `capacityAchieving_condEntropyBaseQ_A_all_given_W_subset`: exact value of
  $H_q(\mathcal{A}_{\theta_0}^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q})$ when
  $\theta_0 \in \Lambda$.
- `capacityAchieving_condEntropyBaseQ_A_subset`: $K$-server subset conditional entropy symmetry
  for capacity-achieving coded PIR schemes (`Lemma 5`, Eq. (21)).

## Source correspondence

In `SCIS_coded_Scheme.tex` (`arXiv:1712.02466v1`):
- Section 3.1: `capacityAchieving_condEntropyBaseQ_A_subset` (`Lemma 5`, Eq. (21)).

## Formalization notes

In `SCIS_coded_Scheme.tex:263-268` (`arXiv:1712.02466v1`), `Lemma 5` (Eq. (21)) omits the
nonemptiness hypothesis `Λ.Nonempty` (used on line `:279` when choosing $\theta' \in \Lambda$),
which fails for $\Lambda = \emptyset$ on `Example 1`; `capacityAchieving_condEntropyBaseQ_A_subset`
adds the sharp hypothesis `hΛne : Λ.Nonempty` (see `README.md` `## Formalization Notes`).
-/

public section

open scoped BigOperators ENNReal Matrix
open MeasureTheory ProbabilityTheory

namespace Papers.arxiv_1712_02466

open scoped Papers.arxiv_1712_02466

section SubsetSymmetry

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  [MeasurableSpace F] [MeasurableSingletonClass F]
  {M N K Ltilde : ℕ}

private lemma ico_sum_succ_mul (K N L r : ℕ) :
    (∑ i ∈ Finset.Ico 1 (r + 2), ((K : ℝ) / (N : ℝ)) ^ i) * (L : ℝ) =
      ((K : ℝ) * (L : ℝ)) / (N : ℝ) +
        ((K : ℝ) / (N : ℝ)) *
          ((∑ i ∈ Finset.Ico 1 (r + 1), ((K : ℝ) / (N : ℝ)) ^ i) * (L : ℝ)) := by
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < r + 2), pow_one]
  have hshift : ∑ i ∈ Finset.Ico 2 (r + 2), ((K : ℝ) / (N : ℝ)) ^ i =
      ((K : ℝ) / (N : ℝ)) * ∑ i ∈ Finset.Ico 1 (r + 1), ((K : ℝ) / (N : ℝ)) ^ i := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun i _ ↦ i - 1) ?_ ?_ ?_ ?_
    · intro i hi
      have := Finset.mem_Ico.mp hi
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    · intro a ha b hb h
      have := Finset.mem_Ico.mp ha
      have := Finset.mem_Ico.mp hb
      omega
    · intro b hb
      have := Finset.mem_Ico.mp hb
      exact ⟨b + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro i hi
      have hi1 := (Finset.mem_Ico.mp hi).1
      conv_lhs => rw [show i = (i - 1) + 1 by omega, pow_succ']
  rw [hshift]
  ring

private lemma condEntropyBaseQ_A_all_given_W_subset_insert
    (P_sch : CodedPIRScheme F M N K Ltilde) (hF : 2 ≤ Fintype.card F)
    (Λ : Finset (Fin M)) {θ' : Fin M} (hθ' : θ' ∉ Λ) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
        (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      (P_sch.subpacketization : ℝ) +
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
          (fun ω ↦ (fun j : ↥(insert θ' Λ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  let V := fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)
  have h1 := condEntropyBaseQ_prod_left F (U := P_sch.W θ')
    (V := fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) (W := V) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have h2 := condEntropyBaseQ_prod_left F
    (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) (V := P_sch.W θ') (W := V) (P := P_sch.P)
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
    Measurable.of_discrete.aemeasurable
  have hswap : condEntropyBaseQ F
      (fun ω ↦ (P_sch.W θ' ω, fun i : Fin N ↦ P_sch.A_rv θ' i ω)) V P_sch.P =
      condEntropyBaseQ F
        (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ' i ω, P_sch.W θ' ω)) V P_sch.P :=
    (condEntropyBaseQ_comp_equiv_left F MeasurableEquiv.prodComm
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable).symm
  have hzero : condEntropyBaseQ F (P_sch.W θ')
      (fun ω ↦ (fun i : Fin N ↦ P_sch.A_rv θ' i ω, V ω)) P_sch.P = 0 := by
    let eAssoc : (Fin N → P_sch.Answer) × ((↥Λ → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed)) ≃ᵐ
        (Fin N → P_sch.Answer) × (↥Λ → Matrix (Fin K) (Fin Ltilde) F) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
      ⟨Equiv.refl _, Measurable.of_discrete, Measurable.of_discrete⟩
    rw [← condEntropyBaseQ_comp_equiv_right F eAssoc
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable]
    exact condEntropyBaseQ_W_given_A_all_W_subset_Q_eq_zero P_sch hF Λ θ'
  have hWθ' : condEntropyBaseQ F (P_sch.W θ') V P_sch.P = P_sch.subpacketization :=
    condEntropyBaseQ_W_given_W_subset_Q P_sch hF Λ hθ'
  let eIns : Matrix (Fin K) (Fin Ltilde) F × (↥Λ → Matrix (Fin K) (Fin Ltilde) F) ≃
      (↥(insert θ' Λ) → Matrix (Fin K) (Fin Ltilde) F) :=
    { toFun := fun p j ↦ if hxa : j.1 = θ' then p.1 else
        p.2 ⟨j.1, (Finset.mem_insert.mp j.2).resolve_left hxa⟩
      invFun := fun f ↦ (f ⟨θ', Finset.mem_insert_self θ' Λ⟩,
        fun j ↦ f ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
      left_inv := fun ⟨_, _⟩ ↦ by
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
  let eAssoc2 : (Matrix (Fin K) (Fin Ltilde) F ×
      ((↥Λ → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed))) ≃ᵐ
      (↥(insert θ' Λ) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
    ⟨(Equiv.prodAssoc _ _ _).symm.trans (eIns.prodCongr (Equiv.refl _)),
      Measurable.of_discrete, Measurable.of_discrete⟩
  have hfn : (eAssoc2 ∘ fun ω ↦ (P_sch.W θ' ω, V ω)) =
      fun ω ↦ (fun j : ↥(insert θ' Λ) ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := by
    ext ω : 1
    apply Prod.ext
    · ext j r c
      by_cases hjt : j.1 = θ' <;> simp [eAssoc2, eIns, V, hjt]
    · rfl
  rw [← condEntropyBaseQ_comp_equiv_right F eAssoc2
    Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, hfn] at h2
  linarith only [h1, h2, hswap, hzero, hWθ']

private lemma condEntropyBaseQ_A_all_given_W_subset_aux
    (P_sch : CodedPIRScheme F M N K Ltilde) (hcap : P_sch.IsCapacityAchieving)
    (hF : 2 ≤ Fintype.card F) (hM : 1 ≤ M) (hK : 1 ≤ K) (hKN : K ≤ N) (hL : 1 ≤ Ltilde) :
    ∀ (k : ℕ) (Λ : Finset (Fin M)) (θ₀ : Fin M),
      Λ.card = k + 1 → θ₀ ∈ Λ →
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω)
        (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      (∑ i ∈ Finset.Ico 1 (M - Λ.card + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
        (P_sch.subpacketization : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro Λ θ₀ hcard hmem
    have hΛsing : Λ = {θ₀} := (Finset.card_eq_one.mp hcard).elim fun a ha ↦ by
      rw [ha] at hmem ⊢
      rw [Finset.mem_singleton.mp hmem]
    subst hΛsing
    let eSing : Matrix (Fin K) (Fin Ltilde) F × ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
        (↥({θ₀} : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
      ⟨{ toFun := fun ⟨w, q⟩ ↦ (fun _ ↦ w, q)
         invFun := fun ⟨f, q⟩ ↦ (f ⟨θ₀, Finset.mem_singleton_self θ₀⟩, q)
         left_inv := fun _ ↦ rfl
         right_inv := fun ⟨f, q⟩ ↦ Prod.ext (funext fun j ↦ by
           have hj : j = ⟨θ₀, Finset.mem_singleton_self θ₀⟩ :=
             Subtype.ext (Finset.mem_singleton.mp j.2)
           rw [hj]) rfl },
       Measurable.of_discrete, Measurable.of_discrete⟩
    have hfnSing : (eSing ∘ fun ω ↦ (P_sch.W θ₀ ω, P_sch.Q_all ω)) =
        fun ω ↦ (fun j : ↥({θ₀} : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := by
      funext ω
      refine Prod.ext (funext fun j ↦ ?_) rfl
      have hj : j.1 = θ₀ := Finset.mem_singleton.mp j.2
      exact congrArg (fun x ↦ P_sch.W x ω) hj.symm
    rw [← hfnSing, condEntropyBaseQ_comp_equiv_right F eSing
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      capacityAchieving_condEntropyBaseQ_A_all_given_W_theta P_sch hcap θ₀]
    have hd := (capacityAchieving_iff_downloadSize_eq P_sch hF hM hK hKN hL).mp hcap θ₀
    rw [hd, codedPIRCapacity_def, div_inv_eq_mul, mul_comm, Finset.card_singleton]
    have hsplit : (∑ i ∈ Finset.range M, ((K : ℝ) / (N : ℝ)) ^ i) *
        (P_sch.subpacketization : ℝ) =
        (P_sch.subpacketization : ℝ) +
          (∑ i ∈ Finset.Ico 1 (M - 1 + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
            (P_sch.subpacketization : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < M), pow_zero,
        Nat.sub_add_cancel hM]
      ring
    linarith only [hsplit]
  | succ k ih =>
    intro Λ θ₀ hcard hmem
    have hΛne2 : 1 < Λ.card := by omega
    obtain ⟨θ₁, hθ₁, hne₁⟩ := Finset.exists_mem_ne hΛne2 θ₀
    have hθ₀_ge := condEntropyBaseQ_A_all_given_W_subset_ge_sum P_sch hF hK hKN
      (M - Λ.card) Λ θ₀ rfl
    let Λ₀ := Λ.erase θ₀
    have hθ₀Λ₀ : θ₀ ∉ Λ₀ := Finset.notMem_erase θ₀ Λ
    have hθ₁Λ₀ : θ₁ ∈ Λ₀ := Finset.mem_erase.mpr ⟨hne₁, hθ₁⟩
    have hcard₀ : Λ₀.card = k + 1 := by
      have hce := Finset.card_erase_add_one hmem
      change Λ₀.card + 1 = Λ.card at hce
      omega
    have hins₀ : insert θ₀ Λ₀ = Λ := Finset.insert_erase hmem
    have hrec_up₀ := condEntropyBaseQ_A_all_ge_recursion P_sch hF hK hKN Λ₀ θ₁ hθ₀Λ₀
    have hΛ₀eq := ih Λ₀ θ₁ hcard₀ hθ₁Λ₀
    let hswap_e₀ : (↥(insert θ₀ Λ₀) → Matrix (Fin K) (Fin Ltilde) F) ×
        ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
        (↥Λ → Matrix (Fin K) (Fin Ltilde) F) ×
          ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
      ⟨{ toFun := fun ⟨f, q⟩ ↦ (fun j ↦ f ⟨j.1, hins₀.symm ▸ j.2⟩, q)
         invFun := fun ⟨f, q⟩ ↦ (fun j ↦ f ⟨j.1, hins₀ ▸ j.2⟩, q)
         left_inv := fun _ ↦ rfl
         right_inv := fun _ ↦ rfl },
       Measurable.of_discrete, Measurable.of_discrete⟩
    have hfn_ins₀ : (hswap_e₀ ∘ fun ω ↦
        (fun j : ↥(insert θ₀ Λ₀) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
        fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω) := rfl
    rw [← condEntropyBaseQ_comp_equiv_right F hswap_e₀
      Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
      hfn_ins₀] at hrec_up₀
    have hΛle : Λ.card ≤ M := by simpa using Λ.card_le_univ
    have hsplit₀ := ico_sum_succ_mul K N P_sch.subpacketization (M - Λ.card)
    rw [show M - Λ.card + 2 = M - Λ₀.card + 1 by omega] at hsplit₀
    have hKN_pos : (0 : ℝ) < (K : ℝ) / (N : ℝ) :=
      div_pos (by exact_mod_cast hK) (by exact_mod_cast (by omega : 0 < N))
    have hmul_le : ((K : ℝ) / (N : ℝ)) *
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω)
          (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P ≤
        ((K : ℝ) / (N : ℝ)) *
          ((∑ i ∈ Finset.Ico 1 (M - Λ.card + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
            (P_sch.subpacketization : ℝ)) := by
      linarith only [hrec_up₀, hΛ₀eq, hsplit₀]
    exact le_antisymm (le_of_mul_le_mul_left hmul_le hKN_pos) hθ₀_ge

/-- For any capacity-achieving coded PIR scheme, record subset $\Lambda \subseteq [M]$, and
$\theta_0 \in \Lambda$,
$$H_q(\mathcal{A}_{\theta_0}^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
\left(\sum_{i=1}^{M - |\Lambda|} \left(\frac{K}{N}\right)^i\right) L.$$ -/
theorem capacityAchieving_condEntropyBaseQ_A_all_given_W_subset
    (P_sch : CodedPIRScheme F M N K Ltilde) (hcap : P_sch.IsCapacityAchieving)
    (Λ : Finset (Fin M)) {θ₀ : Fin M} (hθ₀ : θ₀ ∈ Λ) :
    condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω)
      (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
      (∑ i ∈ Finset.Ico 1 (M - Λ.card + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
        (P_sch.subpacketization : ℝ) := by
  obtain ⟨hF, hM, hK, hKN, hL⟩ := capacityAchieving_params_pos P_sch hcap θ₀
  have hk : Λ.card = (Λ.card - 1) + 1 :=
    (Nat.sub_add_cancel (Finset.one_le_card.mpr ⟨θ₀, hθ₀⟩)).symm
  exact condEntropyBaseQ_A_all_given_W_subset_aux P_sch hcap hF hM hK hKN hL
    (Λ.card - 1) Λ θ₀ hk hθ₀

private lemma subset_card_cover (K N : ℕ) (hK : 1 ≤ K) (i : Fin N) :
    Nat.choose (N - 1) (K - 1) ≤
      (((Finset.univ : Finset (Fin N)).powersetCard K).filter fun Γ ↦ i ∈ Γ).card := by
  let s := (Finset.univ : Finset (Fin N)).powersetCard K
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
          ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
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

/-- **Lemma 5 (Eq. (21))**: For any capacity-achieving coded PIR scheme,
any $\theta \in [M]$, any **nonempty** record subset $\Lambda \subseteq [M]$, and any
$K$-server subset $\Gamma \subseteq [N]$ ($|\Gamma| = K$),
$$H_q(\mathcal{A}_\theta^\Gamma \mid \mathcal{W}_\Lambda, \mathcal{Q}) =
\begin{cases}
H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q}),
  & \text{if } \theta \in \Lambda,\\
\frac{K}{N} H_q(\mathcal{A}_\theta^{[N]} \mid \mathcal{W}_\Lambda, \mathcal{Q}),
  & \text{if } \theta \notin \Lambda.
\end{cases}$$
*(As documented in `README.md` `## Formalization Notes`, the compiled paper omits the
hypothesis `Λ.Nonempty`, which is used on `SCIS_coded_Scheme.tex:279` when picking
$\theta' \in \Lambda$ and fails at $\Lambda = \emptyset$.)* -/
theorem capacityAchieving_condEntropyBaseQ_A_subset (P_sch : CodedPIRScheme F M N K Ltilde)
    (hcap : P_sch.IsCapacityAchieving) (θ : Fin M) {Λ : Finset (Fin M)} (hΛne : Λ.Nonempty)
    {Γ : Finset (Fin N)} (hΓ : Γ.card = K) :
    condEntropyBaseQ F (fun ω (i : ↥Γ) ↦ P_sch.A_rv θ i.1 ω)
      (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
    if θ ∈ Λ then
      condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
        (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P
    else
      ((K : ℝ) / (N : ℝ)) *
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ i ω)
          (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P := by
  obtain ⟨hF, hM, hK, hKN, hL⟩ := capacityAchieving_params_pos P_sch hcap θ
  have h16_and_step : ∀ {θ₀ : Fin M}, θ₀ ∈ Λ →
      (∀ {Γ' : Finset (Fin N)}, Γ'.card = K →
        condEntropyBaseQ F (fun ω (i : ↥Γ') ↦ P_sch.A_rv θ₀ i.1 ω)
          (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω)
          (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P) ∧
      (∀ {θ' : Fin M}, θ' ∉ Λ →
        condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω)
          (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P =
        ((K : ℝ) / (N : ℝ)) *
          condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω)
            (fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) P_sch.P) := by
    intro θ₀ hθ₀
    by_cases hΛuniv : Λ = Finset.univ
    · subst hΛuniv
      have hdetAll : ∀ ϑ : Fin M,
          condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv ϑ i ω)
            (fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
            P_sch.P = 0 := by
        intro ϑ
        let eUnivW : (↥(Finset.univ : Finset (Fin M)) → Matrix (Fin K) (Fin Ltilde) F) ×
            ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) ≃ᵐ
            (Fin M → Matrix (Fin K) (Fin Ltilde) F) ×
              ((Fin M × Fin N → P_sch.Query) × P_sch.Seed) :=
          ⟨{ toFun := fun ⟨f, q⟩ ↦ (fun j ↦ f ⟨j, Finset.mem_univ j⟩, q)
             invFun := fun ⟨f, q⟩ ↦ (fun j ↦ f j.1, q)
             left_inv := fun _ ↦ rfl
             right_inv := fun _ ↦ rfl },
           Measurable.of_discrete, Measurable.of_discrete⟩
        have hfn : (eUnivW ∘ fun ω ↦
            (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω)) =
            fun ω ↦ (fun j : Fin M ↦ P_sch.W j ω, P_sch.Q_all ω) := rfl
        rw [← condEntropyBaseQ_comp_equiv_right F eUnivW
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable, hfn]
        exact condEntropyBaseQ_A_all_given_W_Q_eq_zero P_sch ϑ
      constructor
      · intro Γ' _
        have hsub0 : condEntropyBaseQ F (fun ω (i : ↥Γ') ↦ P_sch.A_rv θ₀ i.1 ω)
            (fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
            P_sch.P = 0 := by
          have hle := condEntropyBaseQ_comp_le_left (F := F) hF
            (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω)
            (V := fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ P_sch.W j.1 ω,
              P_sch.Q_all ω))
            (P := P_sch.P)
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            (fun a (i : ↥Γ') ↦ a i.1)
          have hge := condEntropyBaseQ_nonneg F hF
            (fun ω (i : ↥Γ') ↦ P_sch.A_rv θ₀ i.1 ω)
            (fun ω ↦ (fun j : ↥(Finset.univ : Finset (Fin M)) ↦ P_sch.W j.1 ω, P_sch.Q_all ω))
            P_sch.P
          change condEntropyBaseQ F (fun ω (i : ↥Γ') ↦ P_sch.A_rv θ₀ i.1 ω) _ P_sch.P ≤ _ at hle
          linarith only [hle, hge, hdetAll θ₀]
        rw [hsub0, hdetAll θ₀]
      · intro θ' hθ'
        exact (hθ' (Finset.mem_univ θ')).elim
    · have hne_compl : (Finset.univ \ Λ).Nonempty := by
        rw [Finset.sdiff_nonempty]
        exact fun hsub ↦ hΛuniv (Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x))
      obtain ⟨ϑ, hϑ_mem⟩ := hne_compl
      have hϑ : ϑ ∉ Λ := (Finset.mem_sdiff.mp hϑ_mem).2
      have hΛ_lt : Λ.card < M := by
        have h1 : Λ ⊂ Finset.univ := Finset.ssubset_univ_iff.mpr hΛuniv
        simpa using Finset.card_lt_card h1
      have hθ₀_eq := capacityAchieving_condEntropyBaseQ_A_all_given_W_subset P_sch hcap Λ hθ₀
      let V := fun ω ↦ (fun j : ↥Λ ↦ P_sch.W j.1 ω, P_sch.Q_all ω)
      let s := (Finset.univ : Finset (Fin N)).powersetCard K
      have hterm_le : ∀ Γ'' ∈ s,
          condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P ≤
          condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P :=
        fun Γ'' _ ↦ condEntropyBaseQ_comp_le_left (F := F) hF
          (U := fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) (V := V) (P := P_sch.P)
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          (fun a (i : ↥Γ'') ↦ a i.1)
      have hsum_le : ∑ Γ'' ∈ s,
          condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P ≤
          (Nat.choose N K : ℝ) *
            condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P := by
        have h := Finset.sum_le_sum hterm_le
        rwa [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h
      have h_avg_tight : ∀ {θ' : Fin M}, θ' ∉ Λ →
          (∑ Γ'' ∈ s,
            condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P =
            (Nat.choose N K : ℝ) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P) ∧
          (condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P =
            ((K : ℝ) / (N : ℝ)) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P) := by
        intro θ' hθ'
        have hins_eq' := capacityAchieving_condEntropyBaseQ_A_all_given_W_subset P_sch hcap
          (insert θ' Λ) (Finset.mem_insert_self θ' Λ)
        have hchain_θ' := condEntropyBaseQ_A_all_given_W_subset_insert P_sch hF Λ hθ'
        have hsplit :
            (∑ i ∈ Finset.Ico 1 (M - Λ.card + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
              (P_sch.subpacketization : ℝ) =
            ((K : ℝ) * (P_sch.subpacketization : ℝ)) / (N : ℝ) +
              ((K : ℝ) / (N : ℝ)) *
                ((∑ i ∈ Finset.Ico 1 (M - (insert θ' Λ).card + 1), ((K : ℝ) / (N : ℝ)) ^ i) *
                  (P_sch.subpacketization : ℝ)) := by
          rw [Finset.card_insert_of_notMem hθ']
          have hr : M - Λ.card = (M - (Λ.card + 1)) + 1 := by omega
          rw [hr]
          exact ico_sum_succ_mul K N P_sch.subpacketization (M - (Λ.card + 1))
        have hrec_tight :
            ((K : ℝ) / (N : ℝ)) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P =
            condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P := by
          rw [hθ₀_eq, hsplit, hchain_θ', hins_eq']
          ring
        have hsum_eq' : ∑ Γ'' ∈ s,
            condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P =
            ∑ Γ'' ∈ s,
              condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ' i.1 ω) V P_sch.P :=
          Finset.sum_congr rfl fun Γ'' hΓ'' ↦
            condEntropyBaseQ_A_subset_eq_of_card_eq P_sch hK θ₀ θ' Λ
              (Finset.mem_powersetCard.mp hΓ'').2
        have hhan_q : ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) *
            condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P ≤
            ∑ Γ'' ∈ s,
              condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ' i.1 ω) V P_sch.P :=
          natCast_mul_condEntropyBaseQ_le_sum (F := F) hF
            (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
            s id (subset_card_cover K N hK)
        have hbinom_nat : N * Nat.choose (N - 1) (K - 1) = Nat.choose N K * K := by
          have h := Nat.add_one_mul_choose_eq (N - 1) (K - 1)
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ N), Nat.sub_add_cancel hK] at h
        have hbinom : (N : ℝ) * ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) =
            (Nat.choose N K : ℝ) * (K : ℝ) := by
          exact_mod_cast hbinom_nat
        have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h1 : ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) *
            condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P =
            (Nat.choose N K : ℝ) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P := by
          apply mul_left_cancel₀ hN_ne
          have hmul : (K : ℝ) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P =
              (N : ℝ) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P := by
            rw [← hrec_tight, ← mul_assoc, mul_div_cancel₀ _ hN_ne]
          calc (N : ℝ) * (((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ) *
                condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P)
              = ((N : ℝ) * ((Nat.choose (N - 1) (K - 1) : ℕ) : ℝ)) *
                  condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P := by ring
            _ = (Nat.choose N K : ℝ) * ((K : ℝ) *
                  condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ' i ω) V P_sch.P) := by
                rw [hbinom]; ring
            _ = (Nat.choose N K : ℝ) * ((N : ℝ) *
                  condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P) := by
                rw [hmul]
            _ = (N : ℝ) * ((Nat.choose N K : ℝ) *
                  condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P) := by ring
        have h_eq_sum : ∑ Γ'' ∈ s,
            condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P =
            (Nat.choose N K : ℝ) *
              condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P := by
          linarith only [hsum_le, hsum_eq', hhan_q, h1]
        exact ⟨h_eq_sum, hrec_tight.symm⟩
      constructor
      · intro Γ' hΓ'
        have hΓ's : Γ' ∈ s := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hΓ'⟩
        have heq := (h_avg_tight hϑ).1
        have hsum_eq : ∑ Γ'' ∈ s,
            condEntropyBaseQ F (fun ω (i : ↥Γ'') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P =
            ∑ _ ∈ s, condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          exact heq
        by_contra hne
        have hlt : condEntropyBaseQ F (fun ω (i : ↥Γ') ↦ P_sch.A_rv θ₀ i.1 ω) V P_sch.P <
            condEntropyBaseQ F (fun ω (i : Fin N) ↦ P_sch.A_rv θ₀ i ω) V P_sch.P :=
          lt_of_le_of_ne (hterm_le Γ' hΓ's) hne
        have hstrict := Finset.sum_lt_sum (fun Γ'' hΓ'' ↦ hterm_le Γ'' hΓ'') ⟨Γ', hΓ's, hlt⟩
        exact hstrict.ne hsum_eq
      · intro θ' hθ'
        exact (h_avg_tight hθ').2
  split_ifs with hθ
  · exact (h16_and_step hθ).1 hΓ
  · obtain ⟨θ₀, hθ₀⟩ := hΛne
    have h1 := (h16_and_step hθ₀).2 hθ
    have h2 := (h16_and_step hθ₀).1 hΓ
    have h3 := condEntropyBaseQ_A_subset_eq_of_card_eq P_sch hK θ₀ θ Λ hΓ
    linarith only [h1, h2, h3]

end SubsetSymmetry

end Papers.arxiv_1712_02466
