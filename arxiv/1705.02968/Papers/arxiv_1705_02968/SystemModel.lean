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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Sustainable Cloud-RAN Energy-Throughput System Model

System model and optimization formulations for downlink simultaneous wireless information and power
transfer (SWIPT) in a sustainable Cloud-RAN with `L` renewable-energy-harvesting single-antenna
base stations (BSs), one single-antenna data receiver (DR), and one single-antenna energy receiver
(ER) across `N` time slots.

## Main declarations

* `Papers.arxiv_1705_02968.txCov` — rank-one transmit covariance matrix
  `w wᴴ = Matrix.vecMulVec w (star w)` of a complex beamforming vector `w : Fin L → ℂ`.
* `Papers.arxiv_1705_02968.erChannelMat` — energy-receiver channel outer product `G = g gᴴ`.
* `Papers.arxiv_1705_02968.bsSelectMat` — single-BS diagonal selector `A_l = diag(e_l)`.
* `Papers.arxiv_1705_02968.slotRate` — single-slot data rate
  `c(W) = log (1 + Re (hᴴ W h) / σ ^ 2)`.
* `Papers.arxiv_1705_02968.throughput` and `Papers.arxiv_1705_02968.rfChargedEnergy` — total
  DR throughput `T` and total ER harvested RF energy `Q`.
* `Papers.arxiv_1705_02968.IsBeamformingFeasible` and
  `Papers.arxiv_1705_02968.IsPrimalBeamformingFeasible` — causal renewable energy and RF
  charging feasibility predicates for the non-convex beamforming problem.
* `Papers.arxiv_1705_02968.IsCovSlotFeasible` and
  `Papers.arxiv_1705_02968.IsPrimalCovFeasible` — semidefinite relaxation feasibility predicates.
* `Papers.arxiv_1705_02968.maxThroughput` and
  `Papers.arxiv_1705_02968.energyThroughputRegion` — optimal throughput function `f_T(q)` and
  achievable energy-throughput region `𝒞_{E-T}`.

## Source correspondence

* Section II, Eqs. (1)–(5) and `𝒞_{E-T}` (`arXiv:1705.02968v1`, `submit_v6.tex:138-173`).
* Section III-A, Eq. (7), and Section III-B, Eqs. (8)–(10) (`submit_v6.tex:188-229`).
-/

@[expose] public section

namespace Papers.arxiv_1705_02968

open scoped ComplexOrder Matrix

section Carriers

variable {L N : ℕ}

/-- Rank-one transmit covariance matrix `w wᴴ` associated with a complex beamforming vector
`w : Fin L → ℂ`. -/
def txCov (w : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec w (star w)

lemma txCov_def (w : Fin L → ℂ) : txCov w = Matrix.vecMulVec w (star w) := rfl

@[simp]
lemma txCov_apply (w : Fin L → ℂ) (i j : Fin L) : txCov w i j = w i * star (w j) := rfl

/-- Outer-product channel matrix `G = g gᴴ` for the energy receiver channel `g : Fin L → ℂ`. -/
def erChannelMat (g : Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.vecMulVec g (star g)

lemma erChannelMat_def (g : Fin L → ℂ) : erChannelMat g = Matrix.vecMulVec g (star g) := rfl

@[simp]
lemma erChannelMat_apply (g : Fin L → ℂ) (i j : Fin L) :
    erChannelMat g i j = g i * star (g j) := rfl

/-- Diagonal selection matrix `A_l = diag(0, ..., 1, ..., 0)` isolating BS `l : Fin L`. -/
def bsSelectMat (l : Fin L) : Matrix (Fin L) (Fin L) ℂ :=
  Matrix.diagonal (Pi.single l 1)

lemma bsSelectMat_def (l : Fin L) : bsSelectMat l = Matrix.diagonal (Pi.single l 1) := rfl

@[simp]
lemma bsSelectMat_apply (l i j : Fin L) :
    bsSelectMat l i j = if i = j then Pi.single (M := fun _ ↦ ℂ) l 1 i else 0 := rfl

/-- Sequence of rank-one covariance matrices `W_n = w_n w_nᴴ` across `N` time slots. -/
def slotCovs (w : Fin N → Fin L → ℂ) (n : Fin N) : Matrix (Fin L) (Fin L) ℂ :=
  txCov (w n)

lemma slotCovs_def (w : Fin N → Fin L → ℂ) (n : Fin N) : slotCovs w n = txCov (w n) := rfl

@[simp]
lemma slotCovs_apply (w : Fin N → Fin L → ℂ) (n : Fin N) (i j : Fin L) :
    slotCovs w n i j = w n i * star (w n j) := rfl

/-- Aggregate transmit covariance matrix `W = ∑ n, w_n w_nᴴ` across `N` time slots. -/
def totalCov (w : Fin N → Fin L → ℂ) : Matrix (Fin L) (Fin L) ℂ :=
  ∑ n : Fin N, txCov (w n)

lemma totalCov_def (w : Fin N → Fin L → ℂ) : totalCov w = ∑ n : Fin N, txCov (w n) := rfl

/-- `txCov w` is Hermitian. -/
theorem isHermitian_txCov (w : Fin L → ℂ) : (txCov w).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- `txCov w` is positive semidefinite. -/
theorem posSemidef_txCov (w : Fin L → ℂ) : (txCov w).PosSemidef := by
  refine ⟨isHermitian_txCov w, fun x ↦ ?_⟩
  have h1 : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (w i * star (w j)) * xj) =
      star (x.sum fun i xi ↦ star (w i) * xi) * (x.sum fun j xj ↦ star (w j) * xj) := by
    simp only [Finsupp.sum, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  change 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (w i * star (w j)) * xj
  rw [h1]
  exact star_mul_self_nonneg _

/-- `erChannelMat g` is positive semidefinite. -/
theorem posSemidef_erChannelMat (g : Fin L → ℂ) : (erChannelMat g).PosSemidef :=
  posSemidef_txCov g

/-- `bsSelectMat l` is positive semidefinite. -/
theorem posSemidef_bsSelectMat (l : Fin L) : (bsSelectMat l).PosSemidef := by
  refine Matrix.PosSemidef.diagonal fun i ↦ ?_
  by_cases hi : i = l <;> simp [hi]

/-- `txCov w` has rank at most `1`. -/
theorem rank_txCov_le_one (w : Fin L → ℂ) : (txCov w).rank ≤ 1 :=
  Matrix.rank_vecMulVec_le w (star w)

/-- Quadratic form `Re (hᴴ W h)` of a matrix `W` along channel vector `h`. -/
def channelQuadForm (h : Fin L → ℂ) (W : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  Complex.re (star h ⬝ᵥ (W *ᵥ h))

lemma channelQuadForm_def (h : Fin L → ℂ) (W : Matrix (Fin L) (Fin L) ℂ) :
    channelQuadForm h W = Complex.re (star h ⬝ᵥ (W *ᵥ h)) := rfl

@[simp]
lemma channelQuadForm_zero (h : Fin L → ℂ) : channelQuadForm h 0 = 0 := by
  simp [channelQuadForm]

@[simp]
lemma channelQuadForm_add (h : Fin L → ℂ) (W₁ W₂ : Matrix (Fin L) (Fin L) ℂ) :
    channelQuadForm h (W₁ + W₂) = channelQuadForm h W₁ + channelQuadForm h W₂ := by
  simp [channelQuadForm, Matrix.add_mulVec, dotProduct_add]

@[simp]
lemma channelQuadForm_smul (h : Fin L → ℂ) (a : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    channelQuadForm h (a • W) = a * channelQuadForm h W := by
  simp [channelQuadForm, Matrix.smul_mulVec, dotProduct_smul]

/-- For a positive semidefinite matrix `W`, `channelQuadForm h W ≥ 0`. -/
theorem channelQuadForm_nonneg {W : Matrix (Fin L) (Fin L) ℂ} (hW : W.PosSemidef) (h : Fin L → ℂ) :
    0 ≤ channelQuadForm h W := by
  have h2 := hW.2 (Finsupp.equivFunOnFinite.symm h)
  have heq : (star h ⬝ᵥ (W *ᵥ h)) =
      (Finsupp.equivFunOnFinite.symm h).sum fun i xi ↦
        (Finsupp.equivFunOnFinite.symm h).sum fun j xj ↦ star xi * W i j * xj := by
    simp [dotProduct, Matrix.mulVec, Finsupp.sum_fintype, Finset.mul_sum, mul_assoc]
  rw [channelQuadForm, heq]
  exact RCLike.nonneg_iff.mp h2 |>.1

/-- Rank-one quadratic form identity `Re (hᴴ (w wᴴ) h) = ‖hᴴ w‖ ^ 2`. -/
theorem channelQuadForm_txCov (h w : Fin L → ℂ) :
    channelQuadForm h (txCov w) = ‖star h ⬝ᵥ w‖ ^ 2 := by
  have hdot : star h ⬝ᵥ (txCov w *ᵥ h) = (star h ⬝ᵥ w) * star (star h ⬝ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, txCov_apply, Pi.star_apply, star_sum, star_mul',
      star_star, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [channelQuadForm, hdot, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

/-- Trace identity `Re tr(W G) = Re (gᴴ W g)` for `G = g gᴴ`. -/
theorem re_trace_mul_erChannelMat (g : Fin L → ℂ) (W : Matrix (Fin L) (Fin L) ℂ) :
    Complex.re (Matrix.trace (W * erChannelMat g)) = channelQuadForm g W := by
  have htr : Matrix.trace (W * erChannelMat g) = star g ⬝ᵥ (W *ᵥ g) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, erChannelMat_apply, dotProduct,
      Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [htr, channelQuadForm]

/-- Rank-one RF energy identity `Re tr((w wᴴ) G) = ‖gᴴ w‖ ^ 2`. -/
theorem re_trace_txCov_mul_erChannelMat (g w : Fin L → ℂ) :
    Complex.re (Matrix.trace (txCov w * erChannelMat g)) = ‖star g ⬝ᵥ w‖ ^ 2 := by
  rw [re_trace_mul_erChannelMat, channelQuadForm_txCov]

/-- Diagonal-power trace identity `Re tr(W A_l) = Re (W l l)`. -/
theorem re_trace_mul_bsSelectMat (l : Fin L) (W : Matrix (Fin L) (Fin L) ℂ) :
    Complex.re (Matrix.trace (W * bsSelectMat l)) = Complex.re (W l l) := by
  have htr : Matrix.trace (W * bsSelectMat l) = W l l := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, bsSelectMat, Matrix.diagonal_apply,
      Pi.single_apply]
  rw [htr]

/-- Rank-one BS power identity `Re tr((w wᴴ) A_l) = ‖w l‖ ^ 2`. -/
theorem re_trace_txCov_mul_bsSelectMat (l : Fin L) (w : Fin L → ℂ) :
    Complex.re (Matrix.trace (txCov w * bsSelectMat l)) = ‖w l‖ ^ 2 := by
  rw [re_trace_mul_bsSelectMat, txCov_apply, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.star_def, Complex.conj_re,
    Complex.conj_im]
  ring

end Carriers

section ProblemFormulation

variable {L N : ℕ}

/-- Single-slot logarithmic rate `c(W) = log (1 + Re (hᴴ W h) / σ ^ 2)`. -/
noncomputable def slotRate (h : Fin L → ℂ) (σ : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) : ℝ :=
  Real.log (1 + channelQuadForm h W / σ ^ 2)

lemma slotRate_def (h : Fin L → ℂ) (σ : ℝ) (W : Matrix (Fin L) (Fin L) ℂ) :
    slotRate h σ W = Real.log (1 + channelQuadForm h W / σ ^ 2) := rfl

/-- On a rank-one covariance `W = w wᴴ`, `slotRate` equals `log (1 + ‖hᴴ w‖ ^ 2 / σ ^ 2)`. -/
theorem slotRate_txCov (h w : Fin L → ℂ) (σ : ℝ) :
    slotRate h σ (txCov w) = Real.log (1 + ‖star h ⬝ᵥ w‖ ^ 2 / σ ^ 2) := by
  rw [slotRate, channelQuadForm_txCov]

/-- Total data receiver throughput `T = ∑ n, log (1 + ‖hᴴ w_n‖ ^ 2 / σ ^ 2)`. -/
noncomputable def throughput (h : Fin L → ℂ) (σ : ℝ) (w : Fin N → Fin L → ℂ) : ℝ :=
  ∑ n : Fin N, Real.log (1 + ‖star h ⬝ᵥ w n‖ ^ 2 / σ ^ 2)

lemma throughput_def (h : Fin L → ℂ) (σ : ℝ) (w : Fin N → Fin L → ℂ) :
    throughput h σ w = ∑ n : Fin N, Real.log (1 + ‖star h ⬝ᵥ w n‖ ^ 2 / σ ^ 2) := rfl

/-- Total throughput equals the sum of `slotRate` evaluated at `txCov (w n)`. -/
theorem throughput_eq_sum_slotRate (h : Fin L → ℂ) (σ : ℝ) (w : Fin N → Fin L → ℂ) :
    throughput h σ w = ∑ n : Fin N, slotRate h σ (txCov (w n)) := by
  simp only [throughput, slotRate_txCov]

/-- Total RF charged energy `Q = η * ∑ n, ‖gᴴ w_n‖ ^ 2` received by the energy receiver. -/
noncomputable def rfChargedEnergy (η : ℝ) (g : Fin L → ℂ) (w : Fin N → Fin L → ℂ) : ℝ :=
  η * ∑ n : Fin N, ‖star g ⬝ᵥ w n‖ ^ 2

lemma rfChargedEnergy_def (η : ℝ) (g : Fin L → ℂ) (w : Fin N → Fin L → ℂ) :
    rfChargedEnergy η g w = η * ∑ n : Fin N, ‖star g ⬝ᵥ w n‖ ^ 2 := rfl

/-- Trace representation `Q = η * Re tr(W G)` of total RF charged energy. -/
theorem rfChargedEnergy_eq_trace (η : ℝ) (g : Fin L → ℂ) (w : Fin N → Fin L → ℂ) :
    rfChargedEnergy η g w = η * Complex.re (Matrix.trace (totalCov w * erChannelMat g)) := by
  rw [rfChargedEnergy, totalCov, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [re_trace_txCov_mul_erChannelMat]

/-- Causal renewable energy harvesting constraints `∑ t ≤ n, ‖w_{l,t}‖ ^ 2 ≤ ∑ t ≤ n, E_{l,t}`
for every BS `l` and every time slot `n`. -/
def IsBeamformingFeasible (E : Fin L → Fin N → ℝ) (w : Fin N → Fin L → ℂ) : Prop :=
  ∀ (l : Fin L) (n : Fin N),
    ∑ t ∈ Finset.Iic n, ‖w t l‖ ^ 2 ≤ ∑ t ∈ Finset.Iic n, E l t

lemma isBeamformingFeasible_def (E : Fin L → Fin N → ℝ) (w : Fin N → Fin L → ℂ) :
    IsBeamformingFeasible E w =
      ∀ (l : Fin L) (n : Fin N),
        ∑ t ∈ Finset.Iic n, ‖w t l‖ ^ 2 ≤ ∑ t ∈ Finset.Iic n, E l t := rfl

/-- Full primal feasibility for the non-convex joint beamforming problem: causal renewable
energy constraints plus minimum RF charged energy `rfChargedEnergy η g w ≥ q`. -/
def IsPrimalBeamformingFeasible (η : ℝ) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (q : ℝ)
    (w : Fin N → Fin L → ℂ) : Prop :=
  IsBeamformingFeasible E w ∧ q ≤ rfChargedEnergy η g w

lemma isPrimalBeamformingFeasible_def (η : ℝ) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (q : ℝ)
    (w : Fin N → Fin L → ℂ) :
    IsPrimalBeamformingFeasible η g E q w =
      (IsBeamformingFeasible E w ∧ q ≤ rfChargedEnergy η g w) := rfl

/-- Semidefinite positive-semidefiniteness and causal renewable energy feasibility for transmit
covariance matrices `W_n : Matrix (Fin L) (Fin L) ℂ`. -/
def IsCovSlotFeasible (E : Fin L → Fin N → ℝ) (W : Fin N → Matrix (Fin L) (Fin L) ℂ) : Prop :=
  (∀ n : Fin N, (W n).PosSemidef) ∧
    ∀ (l : Fin L) (n : Fin N),
      ∑ t ∈ Finset.Iic n, Complex.re (Matrix.trace (W t * bsSelectMat l)) ≤
        ∑ t ∈ Finset.Iic n, E l t

lemma isCovSlotFeasible_def (E : Fin L → Fin N → ℝ) (W : Fin N → Matrix (Fin L) (Fin L) ℂ) :
    IsCovSlotFeasible E W =
      ((∀ n : Fin N, (W n).PosSemidef) ∧
        ∀ (l : Fin L) (n : Fin N),
          ∑ t ∈ Finset.Iic n, Complex.re (Matrix.trace (W t * bsSelectMat l)) ≤
            ∑ t ∈ Finset.Iic n, E l t) := rfl

/-- Full primal feasibility for the semidefinite relaxation (Eqs. (8)–(10)):
positive semidefiniteness, causal renewable energy constraints, and RF charging constraint
`Re tr((∑ n, W_n) G) ≥ q / η`. -/
def IsPrimalCovFeasible (η : ℝ) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (q : ℝ)
    (W : Fin N → Matrix (Fin L) (Fin L) ℂ) : Prop :=
  IsCovSlotFeasible E W ∧
    q / η ≤ Complex.re (Matrix.trace ((∑ n : Fin N, W n) * erChannelMat g))

lemma isPrimalCovFeasible_def (η : ℝ) (g : Fin L → ℂ) (E : Fin L → Fin N → ℝ) (q : ℝ)
    (W : Fin N → Matrix (Fin L) (Fin L) ℂ) :
    IsPrimalCovFeasible η g E q W =
      (IsCovSlotFeasible E W ∧
        q / η ≤ Complex.re (Matrix.trace ((∑ n : Fin N, W n) * erChannelMat g))) := rfl

/-- Any beamforming-feasible vector family induces a covariance-feasible rank-one family
`W_n = w_n w_nᴴ`. -/
theorem isPrimalBeamformingFeasible_imp_cov {η : ℝ} (hη : 0 < η) {g : Fin L → ℂ}
    {E : Fin L → Fin N → ℝ} {q : ℝ} {w : Fin N → Fin L → ℂ}
    (hw : IsPrimalBeamformingFeasible η g E q w) :
    IsPrimalCovFeasible η g E q (slotCovs w) := by
  refine ⟨⟨fun n ↦ posSemidef_txCov (w n), fun l n ↦ ?_⟩, ?_⟩
  · simpa only [slotCovs, re_trace_txCov_mul_bsSelectMat] using hw.1 l n
  · rw [div_le_iff₀ hη, mul_comm]
    change q ≤ η * Complex.re (Matrix.trace (totalCov w * erChannelMat g))
    rw [← rfChargedEnergy_eq_trace]
    exact hw.2

/-- Optimal throughput `f_T(q)` of the joint beamforming problem given RF energy requirement `q`. -/
noncomputable def maxThroughput (η : ℝ) (h g : Fin L → ℂ) (σ : ℝ) (E : Fin L → Fin N → ℝ)
    (q : ℝ) : ℝ :=
  sSup { T : ℝ | ∃ w : Fin N → Fin L → ℂ,
    IsPrimalBeamformingFeasible η g E q w ∧ T = throughput h σ w }

lemma maxThroughput_def (η : ℝ) (h g : Fin L → ℂ) (σ : ℝ) (E : Fin L → Fin N → ℝ) (q : ℝ) :
    maxThroughput η h g σ E q =
      sSup { T : ℝ | ∃ w : Fin N → Fin L → ℂ,
        IsPrimalBeamformingFeasible η g E q w ∧ T = throughput h σ w } := rfl

/-- Achievable energy-throughput region
`𝒞_{E-T} = { (Q, T) : ∃ q ≤ q_max, Q ≤ q ∧ T ≤ f_T(q) }`. -/
def energyThroughputRegion (η : ℝ) (h g : Fin L → ℂ) (σ : ℝ) (E : Fin L → Fin N → ℝ)
    (qmax : ℝ) : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | ∃ q : ℝ, 0 ≤ q ∧ q ≤ qmax ∧ p.1 ≤ q ∧ p.2 ≤ maxThroughput η h g σ E q }

lemma energyThroughputRegion_def (η : ℝ) (h g : Fin L → ℂ) (σ : ℝ) (E : Fin L → Fin N → ℝ)
    (qmax : ℝ) :
    energyThroughputRegion η h g σ E qmax =
      { p : ℝ × ℝ | ∃ q : ℝ, 0 ≤ q ∧ q ≤ qmax ∧ p.1 ≤ q ∧ p.2 ≤ maxThroughput η h g σ E q } :=
  rfl

end ProblemFormulation

end Papers.arxiv_1705_02968
