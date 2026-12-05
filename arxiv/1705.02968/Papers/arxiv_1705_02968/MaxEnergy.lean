module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhao Chen, Ziru Chen, Lin X. Cai, Yu Cheng,
   "Energy-Throughput Tradeoff in Sustainable Cloud-RAN with Energy Harvesting",
   arXiv:1705.02968 (v1), https://arxiv.org/abs/1705.02968, DOI:
   https://doi.org/10.1109/ICC.2017.7996495. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_1705_02968.SystemModel
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Trigonometric

/-!
# Maximum Achievable RF Charged Energy and Optimal Energy Beamforming

Closed-form characterization of the maximum achievable RF charged energy `q_max` and the family
of energy-maximizing beamforming vectors `w_n^* = √P_n w_0^* e^{j θ_n}` for sustainable
Cloud-RAN downlink simultaneous wireless information and power transfer (SWIPT) under causal
per-BS renewable energy harvesting constraints.

## Main declarations

* `Papers.arxiv_1705_02968.maxRfEnergy` — closed-form maximum achievable RF charged energy
  `q_max = η * (∑ l, ‖g l‖ * √(∑ n, E l n)) ^ 2`.
* `Papers.arxiv_1705_02968.optEnergyUnitVec` — optimal unit energy beamforming direction
  `w_0^*` matching the phases of `g` and weighting BSs by the square root of their harvested
  energy shares.
* `Papers.arxiv_1705_02968.optEnergyBeamformer` — optimal energy beamforming sequence
  `w_n^* = √P_n e^{j θ_n} w_0^*`.
* `Papers.arxiv_1705_02968.rfChargedEnergy_le_maxRfEnergy` — upper bound
  `rfChargedEnergy η g w ≤ maxRfEnergy η g E` for every causally feasible beamformer `w`.
* `Papers.arxiv_1705_02968.optEnergyBeamformer_feasible` and
  `Papers.arxiv_1705_02968.rfChargedEnergy_optEnergyBeamformer` — causal feasibility and exact
  attainment `rfChargedEnergy η g (optEnergyBeamformer g E P θ) = maxRfEnergy η g E` for any
  nonnegative power allocation `P` exhausting total harvested energy.
* `Papers.arxiv_1705_02968.exists_optEnergyPowerSchedule` — existence of a causally feasible
  power schedule exhausting total harvested energy whenever `0 < N`.
* `Papers.arxiv_1705_02968.isPrimalBeamformingFeasible_imp_le_maxRfEnergy` and
  `Papers.arxiv_1705_02968.exists_primalBeamformingFeasible_of_le_maxRfEnergy` — exact
  characterization of primal RF energy feasibility `q ≤ maxRfEnergy η g E`.

## Source correspondence

* Section III-A, problem (6), optimal unit vector `w_0^*`, and Lemma 1
  (`arXiv:1705.02968v1`, `submit_v6.tex:178-208`).
* Appendix A, Eqs. (19)–(20), proof of Lemma 1 (`submit_v6.tex:438-482`).
-/

@[expose] public section

namespace Papers.arxiv_1705_02968

section Definitions

variable {L N : ℕ}

/-- Closed-form maximum achievable RF charged energy
`q_max = η * (∑ l, ‖g l‖ * √(∑ n, E l n)) ^ 2`. -/
noncomputable def maxRfEnergy (η : ℝ) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) : ℝ :=
  η * (∑ l : Fin L, ‖g l‖ * Real.sqrt (∑ n : Fin N, E l n)) ^ 2

lemma maxRfEnergy_def (η : ℝ) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) :
    maxRfEnergy η g E =
      η * (∑ l : Fin L, ‖g l‖ * Real.sqrt (∑ n : Fin N, E l n)) ^ 2 := rfl

/-- `maxRfEnergy η g E` is nonnegative whenever `0 ≤ η`. -/
theorem maxRfEnergy_nonneg {η : ℝ} (hη : 0 ≤ η) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) :
    0 ≤ maxRfEnergy η g E :=
  mul_nonneg hη (sq_nonneg _)

/-- Optimal unit beamforming vector `w_0^*` aligned with the energy-receiver channel `g` and
weighted by the square root of each BS's fraction of total harvested renewable energy. -/
noncomputable def optEnergyUnitVec (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) : Fin L → ℂ :=
  fun l ↦ (if g l = 0 then 1 else g l / (‖g l‖ : ℂ)) *
    (Real.sqrt ((∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n)) : ℂ)

lemma optEnergyUnitVec_def (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) :
    optEnergyUnitVec g E = fun l ↦
      (if g l = 0 then 1 else g l / (‖g l‖ : ℂ)) *
        (Real.sqrt ((∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n)) : ℂ) := rfl

@[simp]
lemma optEnergyUnitVec_apply (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (l : Fin L) :
    optEnergyUnitVec g E l =
      (if g l = 0 then 1 else g l / (‖g l‖ : ℂ)) *
        (Real.sqrt ((∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n)) : ℂ) := rfl

/-- Squared modulus of component `l` of `optEnergyUnitVec g E` equals BS `l`'s share of total
harvested energy. -/
theorem norm_optEnergyUnitVec_sq {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ}
    (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n) (l : Fin L) :
    ‖optEnergyUnitVec g E l‖ ^ 2 =
      (∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n) := by
  have hu : ‖if g l = 0 then (1 : ℂ) else g l / (‖g l‖ : ℂ)‖ = 1 := by
    split_ifs with hg
    · simp
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        div_self (norm_ne_zero_iff.mpr hg)]
  have hnum : 0 ≤ ∑ n : Fin N, E l n := Finset.sum_nonneg fun n _ ↦ hE l n
  have hden : 0 ≤ ∑ l' : Fin L, ∑ n : Fin N, E l' n :=
    Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun n _ ↦ hE l' n
  rw [optEnergyUnitVec_apply, norm_mul, hu, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (div_nonneg hnum hden)]

/-- `optEnergyUnitVec g E` has unit Euclidean norm squared when total harvested energy is
strictly positive. -/
theorem normSq_optEnergyUnitVec_eq_one {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ}
    (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n)
    (hEpos : 0 < ∑ l' : Fin L, ∑ n : Fin N, E l' n) :
    ∑ l : Fin L, ‖optEnergyUnitVec g E l‖ ^ 2 = 1 := by
  simp_rw [norm_optEnergyUnitVec_sq hE, div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv_cancel₀ (ne_of_gt hEpos)]

/-- Entrywise phase-alignment identity `star (g l) * optEnergyUnitVec g E l`. -/
theorem star_mul_optEnergyUnitVec (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (l : Fin L) :
    star (g l) * optEnergyUnitVec g E l =
      Complex.ofReal (‖g l‖ *
        Real.sqrt ((∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n))) := by
  rw [optEnergyUnitVec_apply, ← mul_assoc, Complex.ofReal_mul]
  congr 1
  split_ifs with hg
  · simp [hg]
  · rw [← mul_div_assoc, RCLike.star_def, Complex.conj_mul']
    have hnorm : (‖g l‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)
    rw [sq, mul_div_cancel_right₀ _ hnorm]

/-- Inner product `gᴴ w_0^*` aligns all channel terms coherently with nonnegative real sum. -/
theorem star_dotProduct_optEnergyUnitVec (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) :
    star g ⬝ᵥ optEnergyUnitVec g E =
      Complex.ofReal (∑ l : Fin L, ‖g l‖ *
        Real.sqrt ((∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n))) := by
  simp only [dotProduct, Pi.star_apply, star_mul_optEnergyUnitVec, Complex.ofReal_sum]

/-- Optimal energy beamforming sequence `w_n^* = √P_n e^{j θ_n} w_0^*` parameterized by
per-slot sum transmit powers `P` and arbitrary per-slot phase shifts `θ`. -/
noncomputable def optEnergyBeamformer (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (P θ : Fin N → ℝ)
    (n : Fin N) : Fin L → ℂ :=
  fun l ↦ (Real.sqrt (P n) : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * optEnergyUnitVec g E l

lemma optEnergyBeamformer_def (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (P θ : Fin N → ℝ)
    (n : Fin N) :
    optEnergyBeamformer g E P θ n = fun l ↦
      (Real.sqrt (P n) : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * optEnergyUnitVec g E l := rfl

@[simp]
lemma optEnergyBeamformer_apply (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (P θ : Fin N → ℝ)
    (n : Fin N) (l : Fin L) :
    optEnergyBeamformer g E P θ n l =
      (Real.sqrt (P n) : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I) * optEnergyUnitVec g E l :=
  rfl

/-- Per-BS, per-slot squared transmit power `‖w_{l,n}^*‖ ^ 2 = P_n * ‖w_{0,l}^*‖ ^ 2` for
nonnegative slot powers `P_n`. -/
theorem norm_optEnergyBeamformer_apply_sq {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ}
    {P : Fin N → ℝ} (hP : ∀ n : Fin N, 0 ≤ P n) (θ : Fin N → ℝ) (n : Fin N) (l : Fin L) :
    ‖optEnergyBeamformer g E P θ n l‖ ^ 2 = P n * ‖optEnergyUnitVec g E l‖ ^ 2 := by
  rw [optEnergyBeamformer_apply, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (hP n)]

/-- Total transmit power `∑ l, ‖w_{l,n}^*‖ ^ 2` across all BSs in slot `n` equals `P_n` when
total harvested energy is strictly positive. -/
theorem sum_norm_optEnergyBeamformer_sq {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ}
    (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n)
    (hEpos : 0 < ∑ l' : Fin L, ∑ n : Fin N, E l' n)
    {P : Fin N → ℝ} (hP : ∀ n : Fin N, 0 ≤ P n) (θ : Fin N → ℝ) (n : Fin N) :
    ∑ l : Fin L, ‖optEnergyBeamformer g E P θ n l‖ ^ 2 = P n := by
  simp_rw [norm_optEnergyBeamformer_apply_sq hP]
  rw [← Finset.mul_sum, normSq_optEnergyUnitVec_eq_one hE hEpos, mul_one]

end Definitions

section MaxEnergyTheorems

variable {L N : ℕ}

private lemma sum_norm_sq_le_total_energy {E : Fin L → Fin N → ℝ} {w : Fin N → Fin L → ℂ}
    (hw : IsBeamformingFeasible E w) (l : Fin L) :
    ∑ n : Fin N, ‖w n l‖ ^ 2 ≤ ∑ n : Fin N, E l n := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let nLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
    have huniv : (Finset.univ : Finset (Fin N)) = Finset.Iic nLast := by
      ext t
      simp only [Finset.mem_univ, Finset.mem_Iic, true_iff, Fin.le_iff_val_le_val, nLast]
      omega
    rw [huniv]
    exact (isBeamformingFeasible_def E w ▸ hw) l nLast

/-- Upper bound `rfChargedEnergy η g w ≤ maxRfEnergy η g E` for every causally feasible
beamforming sequence `w`. -/
theorem rfChargedEnergy_le_maxRfEnergy {η : ℝ} (hη : 0 ≤ η) {g : Fin L → ℂ}
    {E : Fin L → Fin N → ℝ} (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n)
    {w : Fin N → Fin L → ℂ} (hw : IsBeamformingFeasible E w) :
    rfChargedEnergy η g w ≤ maxRfEnergy η g E := by
  rw [rfChargedEnergy_def, maxRfEnergy_def]
  refine mul_le_mul_of_nonneg_left ?_ hη
  have hslot : ∀ n : Fin N,
      ‖star g ⬝ᵥ w n‖ ^ 2 ≤ (∑ l : Fin L, ‖g l‖ * ‖w n l‖) ^ 2 := by
    intro n
    have htri : ‖star g ⬝ᵥ w n‖ ≤ ∑ l : Fin L, ‖g l‖ * ‖w n l‖ := by
      simpa [dotProduct, norm_mul] using
        norm_sum_le (s := Finset.univ) (f := fun l ↦ star (g l) * w n l)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hexpand :
      (∑ n : Fin N, (∑ l : Fin L, ‖g l‖ * ‖w n l‖) ^ 2) =
        ∑ i : Fin L, ∑ j : Fin L, ‖g i‖ * ‖g j‖ * (∑ n : Fin N, ‖w n i‖ * ‖w n j‖) := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hcs : ∀ i j : Fin L,
      ‖g i‖ * ‖g j‖ * (∑ n : Fin N, ‖w n i‖ * ‖w n j‖) ≤
        (‖g i‖ * Real.sqrt (∑ n : Fin N, E i n)) * (‖g j‖ * Real.sqrt (∑ n : Fin N, E j n)) := by
    intro i j
    have hsq :
        (∑ n : Fin N, ‖w n i‖ * ‖w n j‖) ^ 2 ≤ (∑ n : Fin N, E i n) * (∑ n : Fin N, E j n) :=
      le_trans
        (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun n ↦ ‖w n i‖) (fun n ↦ ‖w n j‖))
        (mul_le_mul (sum_norm_sq_le_total_energy hw i) (sum_norm_sq_le_total_energy hw j)
          (Finset.sum_nonneg fun n _ ↦ sq_nonneg _) (Finset.sum_nonneg fun n _ ↦ hE i n))
    have hroot :
        ∑ n : Fin N, ‖w n i‖ * ‖w n j‖ ≤
          Real.sqrt (∑ n : Fin N, E i n) * Real.sqrt (∑ n : Fin N, E j n) :=
      (Real.le_sqrt_of_sq_le hsq).trans_eq
        (Real.sqrt_mul (Finset.sum_nonneg fun n _ ↦ hE i n) _)
    calc
      ‖g i‖ * ‖g j‖ * (∑ n : Fin N, ‖w n i‖ * ‖w n j‖)
          ≤ ‖g i‖ * ‖g j‖ *
              (Real.sqrt (∑ n : Fin N, E i n) * Real.sqrt (∑ n : Fin N, E j n)) :=
            mul_le_mul_of_nonneg_left hroot (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ = (‖g i‖ * Real.sqrt (∑ n : Fin N, E i n)) * (‖g j‖ * Real.sqrt (∑ n : Fin N, E j n)) := by
            ring
  have hsum :
      (∑ i : Fin L, ∑ j : Fin L,
        (‖g i‖ * Real.sqrt (∑ n : Fin N, E i n)) * (‖g j‖ * Real.sqrt (∑ n : Fin N, E j n))) =
        (∑ l : Fin L, ‖g l‖ * Real.sqrt (∑ n : Fin N, E l n)) ^ 2 := by
    simp only [sq, Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_comm
  calc
    ∑ n : Fin N, ‖star g ⬝ᵥ w n‖ ^ 2
        ≤ ∑ n : Fin N, (∑ l : Fin L, ‖g l‖ * ‖w n l‖) ^ 2 :=
          Finset.sum_le_sum fun n _ ↦ hslot n
    _ = ∑ i : Fin L, ∑ j : Fin L, ‖g i‖ * ‖g j‖ * (∑ n : Fin N, ‖w n i‖ * ‖w n j‖) := hexpand
    _ ≤ ∑ i : Fin L, ∑ j : Fin L,
          (‖g i‖ * Real.sqrt (∑ n : Fin N, E i n)) * (‖g j‖ * Real.sqrt (∑ n : Fin N, E j n)) :=
          Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hcs i j
    _ = (∑ l : Fin L, ‖g l‖ * Real.sqrt (∑ n : Fin N, E l n)) ^ 2 := hsum

/-- `optEnergyBeamformer g E P θ` is causally feasible whenever `P` is nonnegative and satisfies
the per-BS cumulative power constraints `∑ t ≤ n, P t * ‖w_{0,l}^*‖ ^ 2 ≤ ∑ t ≤ n, E_{l,t}`. -/
theorem optEnergyBeamformer_feasible {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ}
    {P : Fin N → ℝ} (hP : ∀ n : Fin N, 0 ≤ P n) (θ : Fin N → ℝ)
    (hPcausal : ∀ (l : Fin L) (n : Fin N),
      ∑ t ∈ Finset.Iic n, P t * ‖optEnergyUnitVec g E l‖ ^ 2 ≤ ∑ t ∈ Finset.Iic n, E l t) :
    IsBeamformingFeasible E (optEnergyBeamformer g E P θ) := by
  rw [isBeamformingFeasible_def]
  intro l n
  simp_rw [norm_optEnergyBeamformer_apply_sq hP]
  exact hPcausal l n

private lemma sum_norm_mul_sqrt_ratio_sq_mul_total (g : Fin L → ℂ) {E : Fin L → Fin N → ℝ}
    (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n) :
    (∑ l : Fin L, ‖g l‖ *
        Real.sqrt ((∑ n : Fin N, E l n) / (∑ l' : Fin L, ∑ n : Fin N, E l' n))) ^ 2 *
      (∑ l' : Fin L, ∑ n : Fin N, E l' n) =
      (∑ l : Fin L, ‖g l‖ * Real.sqrt (∑ n : Fin N, E l n)) ^ 2 := by
  set S : ℝ := ∑ l' : Fin L, ∑ n : Fin N, E l' n
  have hSnonneg : 0 ≤ S :=
    Finset.sum_nonneg fun l' _ ↦ Finset.sum_nonneg fun n _ ↦ hE l' n
  by_cases hS : S = 0
  · have hE0 : ∀ l : Fin L, ∑ n : Fin N, E l n = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg fun l' _ ↦
        Finset.sum_nonneg fun n _ ↦ hE l' n).mp hS
      exact fun l ↦ hall l (Finset.mem_univ l)
    simp [S, hS, hE0]
  · have hterm : ∀ l : Fin L,
        ‖g l‖ * Real.sqrt ((∑ n : Fin N, E l n) / S) =
          (‖g l‖ * Real.sqrt (∑ n : Fin N, E l n)) * (Real.sqrt S)⁻¹ := by
      intro l
      rw [Real.sqrt_div (Finset.sum_nonneg fun n _ ↦ hE l n), div_eq_mul_inv, mul_assoc]
    simp_rw [hterm]
    rw [← Finset.sum_mul, mul_pow, inv_pow, Real.sq_sqrt hSnonneg, mul_assoc,
      inv_mul_cancel₀ hS, mul_one]

/-- Optimal energy beamforming characterization: for any nonnegative power allocation `P`
satisfying causal energy constraints and exhausting total harvested energy
`∑ n, P n = ∑ l, ∑ n, E l n`, `optEnergyBeamformer g E P θ` is causally feasible and achieves
`rfChargedEnergy η g (optEnergyBeamformer g E P θ) = maxRfEnergy η g E`. -/
theorem rfChargedEnergy_optEnergyBeamformer (η : ℝ) {g : Fin L → ℂ}
    {E : Fin L → Fin N → ℝ} (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n)
    {P : Fin N → ℝ} (hP : ∀ n : Fin N, 0 ≤ P n) (θ : Fin N → ℝ)
    (hPcausal : ∀ (l : Fin L) (n : Fin N),
      ∑ t ∈ Finset.Iic n, P t * ‖optEnergyUnitVec g E l‖ ^ 2 ≤ ∑ t ∈ Finset.Iic n, E l t)
    (hPsum : ∑ n : Fin N, P n = ∑ l : Fin L, ∑ n : Fin N, E l n) :
    IsBeamformingFeasible E (optEnergyBeamformer g E P θ) ∧
      rfChargedEnergy η g (optEnergyBeamformer g E P θ) = maxRfEnergy η g E := by
  refine ⟨optEnergyBeamformer_feasible hP θ hPcausal, ?_⟩
  rw [rfChargedEnergy_def, maxRfEnergy_def]
  congr 1
  have hdot : ∀ n : Fin N,
      ‖star g ⬝ᵥ optEnergyBeamformer g E P θ n‖ ^ 2 =
        P n * (∑ l : Fin L, ‖g l‖ *
          Real.sqrt ((∑ t : Fin N, E l t) / (∑ l' : Fin L, ∑ t : Fin N, E l' t))) ^ 2 := by
    intro n
    have hvec :
        star g ⬝ᵥ optEnergyBeamformer g E P θ n =
          ((Real.sqrt (P n) : ℂ) * Complex.exp ((θ n : ℂ) * Complex.I)) *
            (star g ⬝ᵥ optEnergyUnitVec g E) := by
      simp only [dotProduct, optEnergyBeamformer_apply, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hvec, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
      star_dotProduct_optEnergyUnitVec, Complex.norm_real, Real.norm_eq_abs, mul_pow,
      Real.sq_sqrt (hP n), sq_abs]
  simp_rw [hdot]
  rw [← Finset.sum_mul, hPsum, mul_comm, sum_norm_mul_sqrt_ratio_sq_mul_total g hE]

/-- Whenever `0 < N` and harvested energies `E` are nonnegative, there exists a causally
feasible nonnegative power schedule `P : Fin N → ℝ` exhausting total harvested energy
`∑ n, P n = ∑ l, ∑ n, E l n` (for instance, concentrating all power in the final slot). -/
theorem exists_optEnergyPowerSchedule {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ}
    (hN : 0 < N) (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n) :
    ∃ P : Fin N → ℝ, (∀ n : Fin N, 0 ≤ P n) ∧
      (∑ n : Fin N, P n = ∑ l : Fin L, ∑ n : Fin N, E l n) ∧
      ∀ (l : Fin L) (n : Fin N),
        ∑ t ∈ Finset.Iic n, P t * ‖optEnergyUnitVec g E l‖ ^ 2 ≤ ∑ t ∈ Finset.Iic n, E l t := by
  let nLast : Fin N := ⟨N - 1, Nat.sub_lt hN zero_lt_one⟩
  let P : Fin N → ℝ := fun n ↦ if n = nLast then ∑ l : Fin L, ∑ t : Fin N, E l t else 0
  have hPnonneg : ∀ n : Fin N, 0 ≤ P n := by
    intro n
    dsimp only [P]
    split_ifs
    · exact Finset.sum_nonneg fun l _ ↦ Finset.sum_nonneg fun t _ ↦ hE l t
    · exact le_rfl
  have hPsum : ∑ n : Fin N, P n = ∑ l : Fin L, ∑ n : Fin N, E l n := by
    simp [P]
  refine ⟨P, hPnonneg, hPsum, fun l n ↦ ?_⟩
  by_cases hn : n = nLast
  · subst hn
    have huniv : Finset.Iic nLast = (Finset.univ : Finset (Fin N)) := by
      ext t
      simp only [Finset.mem_Iic, Finset.mem_univ, iff_true, Fin.le_iff_val_le_val, nLast]
      omega
    rw [huniv, ← Finset.sum_mul, hPsum, norm_optEnergyUnitVec_sq hE l]
    set S : ℝ := ∑ l' : Fin L, ∑ t : Fin N, E l' t
    by_cases hS : S = 0
    · simp [hS, Finset.sum_nonneg fun t _ ↦ hE l t]
    · rw [mul_div_cancel₀ _ hS]
  · have hzero : ∑ t ∈ Finset.Iic n, P t * ‖optEnergyUnitVec g E l‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have hne : t ≠ nLast := by
        intro hteq
        rw [Finset.mem_Iic, hteq, Fin.le_iff_val_le_val] at ht
        apply hn
        ext
        dsimp only [nLast] at ht ⊢
        omega
      simp [P, hne]
    rw [hzero]
    exact Finset.sum_nonneg fun t _ ↦ hE l t

/-- Necessary condition for primal beamforming feasibility: any RF energy target `q`
achievable by a causally feasible beamformer satisfies `q ≤ maxRfEnergy η g E`. -/
theorem isPrimalBeamformingFeasible_imp_le_maxRfEnergy {η : ℝ} (hη : 0 ≤ η)
    {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ} (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n)
    {q : ℝ} {w : Fin N → Fin L → ℂ} (hw : IsPrimalBeamformingFeasible η g E q w) :
    q ≤ maxRfEnergy η g E :=
  le_trans hw.2 (rfChargedEnergy_le_maxRfEnergy hη hE hw.1)

/-- Sufficient condition for primal beamforming feasibility: whenever `0 < N` and
`q ≤ maxRfEnergy η g E`, there exists a causally feasible beamformer achieving at least `q`. -/
theorem exists_primalBeamformingFeasible_of_le_maxRfEnergy {η : ℝ}
    {g : Fin L → ℂ} {E : Fin L → Fin N → ℝ} (hN : 0 < N)
    (hE : ∀ (l : Fin L) (n : Fin N), 0 ≤ E l n) {q : ℝ}
    (hq : q ≤ maxRfEnergy η g E) :
    ∃ w : Fin N → Fin L → ℂ, IsPrimalBeamformingFeasible η g E q w := by
  obtain ⟨P, hP, hPsum, hPcausal⟩ := exists_optEnergyPowerSchedule (g := g) hN hE
  obtain ⟨hfeas, hmax⟩ := rfChargedEnergy_optEnergyBeamformer η hE hP (fun _ ↦ 0) hPcausal hPsum
  exact ⟨optEnergyBeamformer g E P (fun _ ↦ 0), hfeas, hmax ▸ hq⟩

end MaxEnergyTheorems

end Papers.arxiv_1705_02968
