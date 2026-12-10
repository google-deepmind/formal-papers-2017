module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sheng Chen, Jie Shen, Li-Lian Wang,
   "Laguerre Functions and Their Applications to Tempered Fractional Differential Equations on
   Infinite Intervals", arXiv:1703.04942 (v1), https://arxiv.org/abs/1703.04942. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1703_04942.GeneralizedLaguerre.Basic
public import Papers.arxiv_1703_04942.WholeLineTFDE.Operators

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import TauCeti.MeasureTheory.Integral.Exp.Decay

/-!
# Two-Domain Generalized Laguerre Basis and Tempered Sobolev Regularity

Formalizes the two-domain generalized Laguerre basis functions $\phi^\ast$, $\phi_{n_1}^-$,
$\phi_{n_2}^+$, the approximation space $V_{\mathbf{N}}^\lambda(\mathbb{R})$ (Eqs. `(5.4)–(5.6)`),
its span characterization, linear independence and dimension
$1 + N_1 + N_2$, exact Fourier transforms, and tempered Sobolev regularity
$V_{\mathbf{N}}^\lambda(\mathbb{R}) \subset W_\lambda^{s, 2}(\mathbb{R})$ for $s < 3 / 2$
from Section 5.2 (`L3541–L3630`) of Chen–Shen–Wang (`arXiv:1703.04942v1`).

## Source correspondence (`final_submitted.tex`, `arXiv:1703.04942v1`)

* Section 5.2 (`L3541–L3630`, Eqs. `(5.4)–(5.6)`):
  `phiStar`, `phiNeg`, `phiPos`, `twoDomainBasis`, `MemTwoDomainSpace`,
  `memTwoDomainSpace_iff_mem_span`, `phiStarLp`, `phiNegLp`, `phiPosLp`, `twoDomainBasisLp`,
  `twoDomainSubspace`, `linearIndependent_twoDomainBasisLp`, `finrank_twoDomainSubspace`,
  `memTemperedSobolev_phiStarLp`, `memTemperedSobolev_phiPosLp`, `memTemperedSobolev_phiNegLp`,
  `memTemperedSobolev_twoDomainBasisLp`, `memTemperedSobolev_of_mem_twoDomainSubspace`.
-/

public section

noncomputable section

open Complex Filter Finset FourierTransform MeasureTheory Polynomial Set
open scoped ENNReal Real Topology

namespace Papers.arxiv_1703_04942

/-! ### 1. Two-Domain Basis and Approximation Space $V_{\mathbf{N}}^\lambda(\mathbb{R})$ -/

/-- Interface tent basis function $\phi^\ast(x) = e^{-\lambda |x|}$ on $\mathbb{R}$. -/
def phiStar (lam x : ℝ) : ℝ :=
  Real.exp (-lam * |x|)

/-- Unapplied definitional expansion of `phiStar`. -/
theorem phiStar_def (lam : ℝ) :
    phiStar lam = fun x ↦ Real.exp (-lam * |x|) := by rfl

/-- Pointwise evaluation of `phiStar`. -/
@[simp, grind =]
theorem phiStar_apply (lam x : ℝ) :
    phiStar lam x = Real.exp (-lam * |x|) := by rfl

/-- Evaluation of `phiStar` on $(-\infty, 0]$. -/
theorem phiStar_of_nonpos {x : ℝ} (hx : x ≤ 0) (lam : ℝ) :
    phiStar lam x = Real.exp (lam * x) := by
  rw [phiStar_apply, abs_of_nonpos hx]; ring_nf

/-- Evaluation of `phiStar` on $[0, \infty)$. -/
theorem phiStar_of_nonneg {x : ℝ} (hx : 0 ≤ x) (lam : ℝ) :
    phiStar lam x = Real.exp (-lam * x) := by
  rw [phiStar_apply, abs_of_nonneg hx]

/-- Value of `phiStar` at the interface $x = 0$. -/
theorem phiStar_zero (lam : ℝ) : phiStar lam 0 = 1 := by
  simp [phiStar_apply]

/-- Even symmetry $\phi^\ast(-x) = \phi^\ast(x)$. -/
theorem phiStar_neg (lam x : ℝ) : phiStar lam (-x) = phiStar lam x := by
  simp [phiStar_apply]

/-- Continuity of `phiStar lam` on $\mathbb{R}$. -/
theorem continuous_phiStar (lam : ℝ) : Continuous (phiStar lam) := by
  rw [phiStar_def]; fun_prop

/-- Left-domain generalized Laguerre basis function
$\phi_{n_1}^-(x) = \mathbf{1}_{(-\infty, 0]}(x) \mathcal{L}_{n_1}^{(-1, \lambda)}(-x)$. -/
def phiNeg (lam : ℝ) (n₁ : ℕ) (x : ℝ) : ℝ :=
  if x ≤ 0 then genLaguerreFun (-1) lam n₁ (-x) else 0

/-- Unapplied definitional expansion of `phiNeg`. -/
theorem phiNeg_def (lam : ℝ) (n₁ : ℕ) :
    phiNeg lam n₁ = fun x ↦ if x ≤ 0 then genLaguerreFun (-1) lam n₁ (-x) else 0 := by rfl

/-- Pointwise evaluation of `phiNeg`. -/
@[simp, grind =]
theorem phiNeg_apply (lam : ℝ) (n₁ : ℕ) (x : ℝ) :
    phiNeg lam n₁ x = if x ≤ 0 then genLaguerreFun (-1) lam n₁ (-x) else 0 := by rfl

/-- Evaluation of `phiNeg` on $(-\infty, 0]$. -/
theorem phiNeg_of_nonpos {x : ℝ} (hx : x ≤ 0) (lam : ℝ) (n₁ : ℕ) :
    phiNeg lam n₁ x = genLaguerreFun (-1) lam n₁ (-x) := by
  simp [phiNeg_apply, hx]

/-- Vanishing of `phiNeg` on $(0, \infty)$. -/
theorem phiNeg_of_pos {x : ℝ} (hx : 0 < x) (lam : ℝ) (n₁ : ℕ) :
    phiNeg lam n₁ x = 0 := by
  simp [phiNeg_apply, not_le.mpr hx]

/-- Vanishing of `phiNeg` at the interface $x = 0$. -/
theorem phiNeg_zero (lam : ℝ) (n₁ : ℕ) : phiNeg lam n₁ 0 = 0 := by
  simp [phiNeg_apply]

/-- Right-domain generalized Laguerre basis function
$\phi_{n_2}^+(x) = \mathbf{1}_{(0, \infty)}(x) \mathcal{L}_{n_2}^{(-1, \lambda)}(x)$. -/
def phiPos (lam : ℝ) (n₂ : ℕ) (x : ℝ) : ℝ :=
  if 0 < x then genLaguerreFun (-1) lam n₂ x else 0

/-- Unapplied definitional expansion of `phiPos`. -/
theorem phiPos_def (lam : ℝ) (n₂ : ℕ) :
    phiPos lam n₂ = fun x ↦ if 0 < x then genLaguerreFun (-1) lam n₂ x else 0 := by rfl

/-- Pointwise evaluation of `phiPos`. -/
@[simp, grind =]
theorem phiPos_apply (lam : ℝ) (n₂ : ℕ) (x : ℝ) :
    phiPos lam n₂ x = if 0 < x then genLaguerreFun (-1) lam n₂ x else 0 := by rfl

/-- Evaluation of `phiPos` on $(0, \infty)$. -/
theorem phiPos_of_pos {x : ℝ} (hx : 0 < x) (lam : ℝ) (n₂ : ℕ) :
    phiPos lam n₂ x = genLaguerreFun (-1) lam n₂ x := by
  simp [phiPos_apply, hx]

/-- Vanishing of `phiPos` on $(-\infty, 0]$. -/
theorem phiPos_of_nonpos {x : ℝ} (hx : x ≤ 0) (lam : ℝ) (n₂ : ℕ) :
    phiPos lam n₂ x = 0 := by
  simp [phiPos_apply, not_lt.mpr hx]

/-- Vanishing of `phiPos` at the interface $x = 0$. -/
theorem phiPos_zero (lam : ℝ) (n₂ : ℕ) : phiPos lam n₂ 0 = 0 := by
  simp [phiPos_apply]

/-- Exact spatial reflection duality $\phi_n^-(x) = \phi_n^+(-x)$ for all $x \in \mathbb{R}$. -/
theorem phiNeg_eq_phiPos_neg (lam : ℝ) (n : ℕ) (x : ℝ) :
    phiNeg lam n x = phiPos lam n (-x) := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [phiNeg_of_nonpos hx.le, phiPos_of_pos (neg_pos.mpr hx)]
  · rw [phiNeg_zero, neg_zero, phiPos_zero]
  · rw [phiNeg_of_pos hx, phiPos_of_nonpos (neg_nonpos.mpr hx.le)]

/-- Dual spatial reflection identity $\phi_n^+(x) = \phi_n^-(-x)$ for all $x \in \mathbb{R}$. -/
theorem phiPos_eq_phiNeg_neg (lam : ℝ) (n : ℕ) (x : ℝ) :
    phiPos lam n x = phiNeg lam n (-x) := by
  rw [phiNeg_eq_phiPos_neg, neg_neg]

/-- Continuity of `phiPos lam n` on $\mathbb{R}$. -/
theorem continuous_phiPos (lam : ℝ) (n : ℕ) : Continuous (phiPos lam n) := by
  let g : ℝ → ℝ := fun x ↦
    x * Real.exp (-lam * x) * (Polynomial.genLaguerre ℝ 1 n).eval (2 * lam * x)
  have hg : Continuous g := by dsimp only [g]; fun_prop
  have h1 : ContinuousOn (phiPos lam n) (Iic 0) :=
    continuousOn_const.congr fun x hx ↦ phiPos_of_nonpos hx lam n
  have h2 : ContinuousOn (phiPos lam n) (Ici 0) := by
    refine hg.continuousOn.congr fun x (hx : 0 ≤ x) ↦ ?_
    rcases hx.eq_or_lt with rfl | hpos
    · simp [g]
    · rw [phiPos_of_pos hpos, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
  rw [continuous_iff_continuousAt]
  intro x
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · exact (h1 x hx.le).continuousAt (Iic_mem_nhds hx)
  · exact continuousAt_iff_continuous_left_right.mpr ⟨h1 0 le_rfl, h2 0 le_rfl⟩
  · exact (h2 x hx.le).continuousAt (Ici_mem_nhds hx)

/-- Continuity of `phiNeg lam n` on $\mathbb{R}$. -/
theorem continuous_phiNeg (lam : ℝ) (n : ℕ) : Continuous (phiNeg lam n) := by
  have heq : phiNeg lam n = fun x ↦ phiPos lam n (-x) := funext (phiNeg_eq_phiPos_neg lam n)
  rw [heq]; exact (continuous_phiPos lam n).comp continuous_neg

/-- Indexed two-domain basis family of cardinality $1 + N_1 + N_2$ ordering
$\phi^\ast$, $\phi_0^-, \dots, \phi_{N_1 - 1}^-$, and $\phi_0^+, \dots, \phi_{N_2 - 1}^+$. -/
def twoDomainBasis (lam : ℝ) (N₁ N₂ : ℕ) (i : Fin (1 + N₁ + N₂)) : ℝ → ℝ :=
  if i.1 = 0 then phiStar lam
  else if i.1 - 1 < N₁ then phiNeg lam (i.1 - 1)
  else phiPos lam (i.1 - 1 - N₁)

/-- Unapplied definitional expansion of `twoDomainBasis`. -/
theorem twoDomainBasis_def (lam : ℝ) (N₁ N₂ : ℕ) :
    twoDomainBasis lam N₁ N₂ = fun i ↦
      if i.1 = 0 then phiStar lam
      else if i.1 - 1 < N₁ then phiNeg lam (i.1 - 1)
      else phiPos lam (i.1 - 1 - N₁) := by rfl

/-- Pointwise evaluation of `twoDomainBasis`. -/
@[simp, grind =]
theorem twoDomainBasis_apply (lam : ℝ) (N₁ N₂ : ℕ) (i : Fin (1 + N₁ + N₂)) (x : ℝ) :
    twoDomainBasis lam N₁ N₂ i x =
      if i.1 = 0 then phiStar lam x
      else if i.1 - 1 < N₁ then phiNeg lam (i.1 - 1) x
      else phiPos lam (i.1 - 1 - N₁) x := by
  rw [twoDomainBasis]; split_ifs <;> rfl

/-- Index-$0$ element of `twoDomainBasis` is `phiStar`. -/
theorem twoDomainBasis_zero (lam : ℝ) (N₁ N₂ : ℕ) :
    twoDomainBasis lam N₁ N₂ ⟨0, by omega⟩ = phiStar lam := by
  ext x; simp

/-- Left-mode element $1 + n_1$ ($n_1 < N_1$) of `twoDomainBasis` is `phiNeg lam n₁`. -/
theorem twoDomainBasis_neg (lam : ℝ) (N₁ N₂ : ℕ) {n₁ : ℕ} (hn₁ : n₁ < N₁) :
    twoDomainBasis lam N₁ N₂ ⟨1 + n₁, by omega⟩ = phiNeg lam n₁ := by
  ext x; simp [hn₁]

/-- Right-mode element $1 + N_1 + n_2$ ($n_2 < N_2$) of `twoDomainBasis` is `phiPos lam n₂`. -/
theorem twoDomainBasis_pos (lam : ℝ) (N₁ N₂ : ℕ) {n₂ : ℕ} (hn₂ : n₂ < N₂) :
    twoDomainBasis lam N₁ N₂ ⟨1 + N₁ + n₂, by omega⟩ = phiPos lam n₂ := by
  have hnot : ¬ (N₁ + n₂ < N₁) := by omega
  ext x; simp [show 1 + N₁ + n₂ - 1 = N₁ + n₂ by omega, hnot]

private lemma twoDomain_fin_sum {M : Type*} [AddCommMonoid M] {N₁ N₂ : ℕ}
    (f : Fin (1 + N₁ + N₂) → M) :
    (∑ i : Fin (1 + N₁ + N₂), f i) =
      f ⟨0, by omega⟩ +
        (∑ n₁ : Fin N₁, f ⟨1 + n₁.1, by omega⟩) +
        (∑ n₂ : Fin N₂, f ⟨1 + N₁ + n₂.1, by omega⟩) := by
  rw [Fin.sum_univ_add, Fin.sum_univ_add, Fin.sum_univ_one]
  congr 1

/-- Membership predicate for the two-domain continuous spectral-element space
$V_{\mathbf{N}}^\lambda(\mathbb{R})$. -/
def MemTwoDomainSpace (lam : ℝ) (N₁ N₂ : ℕ) (u : ℝ → ℝ) : Prop :=
  Continuous u ∧ ∃ p₁ p₂ : ℝ[X], p₁.natDegree ≤ N₁ ∧ p₂.natDegree ≤ N₂ ∧
    (∀ x ≤ 0, u x = Real.exp (lam * x) * p₁.eval x) ∧
    (∀ x ≥ 0, u x = Real.exp (-lam * x) * p₂.eval x)

/-- Unapplied definitional expansion of `MemTwoDomainSpace`. -/
theorem memTwoDomainSpace_def :
    MemTwoDomainSpace = fun (lam : ℝ) (N₁ N₂ : ℕ) (u : ℝ → ℝ) ↦
      Continuous u ∧ ∃ p₁ p₂ : ℝ[X], p₁.natDegree ≤ N₁ ∧ p₂.natDegree ≤ N₂ ∧
        (∀ x ≤ 0, u x = Real.exp (lam * x) * p₁.eval x) ∧
        (∀ x ≥ 0, u x = Real.exp (-lam * x) * p₂.eval x) := by rfl

/-- Equivalence unfolding `MemTwoDomainSpace`. -/
@[simp, grind =]
theorem memTwoDomainSpace_iff {lam : ℝ} {N₁ N₂ : ℕ} {u : ℝ → ℝ} :
    MemTwoDomainSpace lam N₁ N₂ u ↔
      Continuous u ∧ ∃ p₁ p₂ : ℝ[X], p₁.natDegree ≤ N₁ ∧ p₂.natDegree ≤ N₂ ∧
        (∀ x ≤ 0, u x = Real.exp (lam * x) * p₁.eval x) ∧
        (∀ x ≥ 0, u x = Real.exp (-lam * x) * p₂.eval x) := by rfl

private lemma poly_mem_span_scaled_genLaguerre_one {lam : ℝ} (hlam : 0 < lam) :
    ∀ (M : ℕ) (q : ℝ[X]), q.natDegree < M →
      ∃ c : ℕ → ℝ, q = ∑ n ∈ Finset.range M,
        c n • (Polynomial.genLaguerre ℝ 1 n).comp (Polynomial.C (2 * lam) * Polynomial.X) := by
  intro M
  induction M with
  | zero => intro _ hq; omega
  | succ M ih =>
    intro q hq
    let S : ℕ → ℝ[X] := fun n ↦
      (Polynomial.genLaguerre ℝ 1 n).comp (Polynomial.C (2 * lam) * Polynomial.X)
    have h2lam : (2 * lam : ℝ) ≠ 0 := by positivity
    have hlin_deg : (Polynomial.C (2 * lam) * Polynomial.X).degree = 1 :=
      Polynomial.degree_C_mul_X h2lam
    have hS_deg : ∀ n, (S n).degree = (n : WithBot ℕ) := fun n ↦ by
      dsimp only [S]
      rw [Polynomial.degree_comp (by rw [hlin_deg]; norm_num), hlin_deg,
        Polynomial.degree_genLaguerre, mul_one]
    have hS_nat : ∀ n, (S n).natDegree = n :=
      fun n ↦ Polynomial.natDegree_eq_of_degree_eq_some (hS_deg n)
    rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hlt | heq
    · obtain ⟨c, hc⟩ := ih q hlt
      refine ⟨fun n ↦ if n < M then c n else 0, ?_⟩
      change q = ∑ n ∈ Finset.range (M + 1), (if n < M then c n else 0) • S n
      rw [Finset.sum_range_succ, ite_eq_right_of_eq_false _ _ (eq_false (lt_irrefl M)), zero_smul,
        add_zero, hc]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      dsimp only [S]
      rw [ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_range.mp hn))]
    · have hSM_ne : S M ≠ 0 := fun h0 ↦ by
        have hd := hS_deg M; rw [h0, Polynomial.degree_zero] at hd; exact WithBot.bot_ne_coe hd
      have hlc : (S M).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hSM_ne
      let α : ℝ := q.leadingCoeff / (S M).leadingCoeff
      let r : ℝ[X] := q - α • S M
      rcases eq_or_ne M 0 with rfl | hM0
      · refine ⟨fun _ ↦ α, ?_⟩
        change q = ∑ n ∈ Finset.range 1, α • S n
        rw [Finset.sum_range_one]
        have hS0 : S 0 = 1 := by simp [S, Polynomial.genLaguerre_zero]
        have hq0 : q = Polynomial.C (q.coeff 0) := Polynomial.eq_C_of_natDegree_le_zero heq.le
        have hqlc : q.leadingCoeff = q.coeff 0 := by rw [← Polynomial.coeff_natDegree, heq]
        dsimp only [α]
        rw [hS0, Polynomial.leadingCoeff_one, div_one, hqlc, Polynomial.smul_eq_C_mul, mul_one]
        exact hq0
      · have hr_lt : r.natDegree < M := by
          have hr_le : r.natDegree ≤ M - 1 := by
            refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
            simp only [r, Polynomial.coeff_sub, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul]
            rcases eq_or_lt_of_le (show M ≤ k by omega) with rfl | hgt
            · rw [show q.coeff M = q.leadingCoeff by rw [← Polynomial.coeff_natDegree, heq],
                show (S M).coeff M = (S M).leadingCoeff by
                  rw [← Polynomial.coeff_natDegree, hS_nat M],
                div_mul_cancel₀ _ hlc, sub_self]
            · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
                Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hS_nat M]; omega),
                mul_zero, sub_zero]
          omega
        obtain ⟨c, hc⟩ := ih r hr_lt
        refine ⟨fun n ↦ if n = M then α else c n, ?_⟩
        change q = ∑ n ∈ Finset.range (M + 1), (if n = M then α else c n) • S n
        rw [Finset.sum_range_succ, ite_eq_left_of_eq_true _ _ (eq_true rfl)]
        have hsum : ∑ n ∈ Finset.range M, (if n = M then α else c n) • S n =
            ∑ n ∈ Finset.range M, c n • S n :=
          Finset.sum_congr rfl fun n hn ↦ by
            rw [ite_eq_right_of_eq_false _ _ (eq_false (Finset.mem_range.mp hn).ne)]
        rw [hsum]
        have hc' : r = ∑ n ∈ Finset.range M, c n • S n := hc
        rw [← hc']
        simp [r]

private lemma memTwoDomainSpace_twoDomainBasis (lam : ℝ) (N₁ N₂ : ℕ)
    (i : Fin (1 + N₁ + N₂)) :
    MemTwoDomainSpace lam N₁ N₂ (twoDomainBasis lam N₁ N₂ i) := by
  by_cases h0 : i.1 = 0
  · have hi0 : i = ⟨0, by omega⟩ := Fin.ext h0
    rw [hi0, twoDomainBasis_zero, memTwoDomainSpace_iff]
    exact ⟨continuous_phiStar lam, 1, 1, by simp, by simp,
      fun x hx ↦ by rw [phiStar_of_nonpos hx]; simp,
      fun x hx ↦ by rw [phiStar_of_nonneg hx]; simp⟩
  · by_cases h1 : i.1 - 1 < N₁
    · let n₁ : ℕ := i.1 - 1
      have hi1 : i = ⟨1 + n₁, by omega⟩ := Fin.ext (by dsimp [n₁]; omega)
      rw [hi1, twoDomainBasis_neg lam N₁ N₂ h1, memTwoDomainSpace_iff]
      let p₁ : ℝ[X] := -Polynomial.X *
        (Polynomial.genLaguerre ℝ 1 n₁).comp (Polynomial.C (-2 * lam) * Polynomial.X)
      have hp₁_deg : p₁.natDegree ≤ N₁ := by
        dsimp only [p₁]
        have hlin : (Polynomial.C (-2 * lam) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
        have hc : ((Polynomial.genLaguerre ℝ 1 n₁).comp
            (Polynomial.C (-2 * lam) * Polynomial.X)).natDegree ≤ n₁ :=
          (Polynomial.natDegree_comp_le).trans (by
            rw [Polynomial.natDegree_genLaguerre]
            exact (Nat.mul_le_mul_left n₁ hlin).trans (by simp))
        exact (Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]; dsimp [n₁] at *; omega)
      refine ⟨continuous_phiNeg lam n₁, p₁, 0, hp₁_deg, by simp, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rcases hx.eq_or_lt with rfl | hneg
        · simp [p₁]
        · rw [phiNeg_of_nonpos hneg.le, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
          dsimp only [p₁]
          simp only [Polynomial.eval_mul, Polynomial.eval_neg, Polynomial.eval_X,
            Polynomial.eval_comp, Polynomial.eval_C]
          rw [show -lam * -x = lam * x by ring, show 2 * lam * -x = -2 * lam * x by ring]; ring
      · rcases hx.eq_or_lt with rfl | hpos
        · simp
        · rw [phiNeg_of_pos hpos]; simp
    · let n₂ : ℕ := i.1 - 1 - N₁
      have hn₂ : n₂ < N₂ := by dsimp [n₂]; omega
      have hi2 : i = ⟨1 + N₁ + n₂, by omega⟩ := Fin.ext (by dsimp [n₂]; omega)
      rw [hi2, twoDomainBasis_pos lam N₁ N₂ hn₂, memTwoDomainSpace_iff]
      let p₂ : ℝ[X] := Polynomial.X *
        (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
      have hp₂_deg : p₂.natDegree ≤ N₂ := by
        dsimp only [p₂]
        have hlin : (Polynomial.C (2 * lam) * Polynomial.X).natDegree ≤ 1 :=
          (Polynomial.natDegree_mul_le).trans
            (by rw [Polynomial.natDegree_C, Polynomial.natDegree_X])
        have hc : ((Polynomial.genLaguerre ℝ 1 n₂).comp
            (Polynomial.C (2 * lam) * Polynomial.X)).natDegree ≤ n₂ :=
          (Polynomial.natDegree_comp_le).trans (by
            rw [Polynomial.natDegree_genLaguerre]
            exact (Nat.mul_le_mul_left n₂ hlin).trans (by simp))
        exact (Polynomial.natDegree_mul_le).trans (by
          rw [Polynomial.natDegree_X]; dsimp [n₂] at *; omega)
      refine ⟨continuous_phiPos lam n₂, 0, p₂, by simp, hp₂_deg, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
      · rw [phiPos_of_nonpos hx]; simp
      · rcases hx.eq_or_lt with rfl | hpos
        · simp [p₂]
        · rw [phiPos_of_pos hpos, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
          dsimp only [p₂]
          simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
            Polynomial.eval_C]; ring

/-- Span characterization of the two-domain spectral-element space $V_{\mathbf{N}}^\lambda$:
for $\lambda > 0$, $u \in V_{\mathbf{N}}^\lambda(\mathbb{R})$ if and only if $u$ lies
in the real linear span of `twoDomainBasis lam N₁ N₂`. -/
theorem memTwoDomainSpace_iff_mem_span {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) (u : ℝ → ℝ) :
    MemTwoDomainSpace lam N₁ N₂ u ↔
      u ∈ Submodule.span ℝ (Set.range (twoDomainBasis lam N₁ N₂)) := by
  constructor
  · rintro ⟨_, p₁, p₂, hp₁, hp₂, hleft, hright⟩
    have h0_eq : p₁.eval 0 = p₂.eval 0 := by
      have hl := hleft 0 le_rfl; have hr := hright 0 le_rfl
      simp only [mul_zero, Real.exp_zero, one_mul] at hl hr
      exact hl.symm.trans hr
    set c0 : ℝ := p₂.eval 0
    let r₁ : ℝ[X] := p₁.comp (-Polynomial.X) - Polynomial.C c0
    let r₂ : ℝ[X] := p₂ - Polynomial.C c0
    obtain ⟨q₁, hq₁_eq⟩ := Polynomial.X_dvd_iff.mpr
      (by rw [Polynomial.coeff_zero_eq_eval_zero (p := r₁)]; simp [r₁, h0_eq, c0])
    obtain ⟨q₂, hq₂_eq⟩ := Polynomial.X_dvd_iff.mpr
      (by rw [Polynomial.coeff_zero_eq_eval_zero (p := r₂)]; simp [r₂, c0])
    have hr₁_deg : r₁.natDegree ≤ N₁ :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le
        ((Polynomial.natDegree_comp_le).trans (by simpa using hp₁)) (by simp))
    have hr₂_deg : r₂.natDegree ≤ N₂ :=
      (Polynomial.natDegree_sub_le _ _).trans (max_le hp₂ (by simp))
    have hexpand : ∀ (M : ℕ) (r q : ℝ[X]), r.natDegree ≤ M → r = Polynomial.X * q →
        ∃ c : ℕ → ℝ, ∀ y : ℝ, r.eval y =
          ∑ n ∈ Finset.range M, c n * (y * (Polynomial.genLaguerre ℝ 1 n).eval (2 * lam * y)) := by
      intro M r q hr_deg hX
      by_cases hq0 : q = 0
      · exact ⟨fun _ ↦ 0, fun y ↦ by simp [hX, hq0]⟩
      · have hq_lt : q.natDegree < M := by
          have hd : r.natDegree = q.natDegree + 1 := by
            rw [hX, Polynomial.natDegree_mul Polynomial.X_ne_zero hq0, Polynomial.natDegree_X,
              add_comm]
          omega
        obtain ⟨c, hc⟩ := poly_mem_span_scaled_genLaguerre_one hlam M q hq_lt
        refine ⟨c, fun y ↦ ?_⟩
        rw [hX, hc, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_finsetSum,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun n _ ↦ by
          simp only [Polynomial.eval_smul, Polynomial.eval_comp, Polynomial.eval_mul,
            Polynomial.eval_C, Polynomial.eval_X, smul_eq_mul]; ring
    obtain ⟨c₁, hc₁⟩ := hexpand N₁ r₁ q₁ hr₁_deg hq₁_eq
    obtain ⟨c₂, hc₂⟩ := hexpand N₂ r₂ q₂ hr₂_deg hq₂_eq
    have hu_eq : u = c0 • phiStar lam +
        (∑ n : Fin N₁, c₁ n.1 • phiNeg lam n.1) +
        (∑ n : Fin N₂, c₂ n.1 • phiPos lam n.1) := by
      ext x
      simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rcases le_or_gt x 0 with hx | hx
      · have hp₁_eval : p₁.eval x = c0 + r₁.eval (-x) := by simp [r₁]
        rw [hleft x hx, hp₁_eval, hc₁ (-x), phiStar_of_nonpos hx,
          Finset.sum_eq_zero (fun (n : Fin N₂) _ ↦ by rw [phiPos_of_nonpos hx, mul_zero]),
          add_zero, mul_add, ← Fin.sum_univ_eq_sum_range
            (fun n ↦ c₁ n * (-x * (Polynomial.genLaguerre ℝ 1 n).eval (2 * lam * -x))),
          Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rcases hx.eq_or_lt with rfl | hneg
          · simp
          · rw [phiNeg_of_nonpos hneg.le, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one,
              show -lam * -x = lam * x by ring]; ring
      · have hp₂_eval : p₂.eval x = c0 + r₂.eval x := by simp [r₂]
        rw [hright x hx.le, hp₂_eval, hc₂ x, phiStar_of_nonneg hx.le,
          Finset.sum_eq_zero (fun (n : Fin N₁) _ ↦ by rw [phiNeg_of_pos hx, mul_zero]),
          add_zero, mul_add, ← Fin.sum_univ_eq_sum_range
            (fun n ↦ c₂ n * (x * (Polynomial.genLaguerre ℝ 1 n).eval (2 * lam * x))),
          Finset.mul_sum]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [phiPos_of_pos hx, genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]; ring
    rw [hu_eq]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (Submodule.smul_mem _ c0 (Submodule.subset_span ⟨⟨0, by omega⟩, twoDomainBasis_zero _ _ _⟩))
      (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ (c₁ n.1)
        (Submodule.subset_span ⟨⟨1 + n.1, by omega⟩, twoDomainBasis_neg lam N₁ N₂ n.2⟩)))
      (Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ (c₂ n.1)
        (Submodule.subset_span ⟨⟨1 + N₁ + n.1, by omega⟩, twoDomainBasis_pos lam N₁ N₂ n.2⟩))
  · intro hspan
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
    · rintro _ ⟨i, rfl⟩; exact memTwoDomainSpace_twoDomainBasis lam N₁ N₂ i
    · exact ⟨continuous_const, 0, 0, by simp, by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩
    · rintro f g _ _ ⟨hf_c, p₁, p₂, hp₁, hp₂, hfl, hfr⟩ ⟨hg_c, q₁, q₂, hq₁, hq₂, hgl, hgr⟩
      exact ⟨hf_c.add hg_c, p₁ + q₁, p₂ + q₂,
        (Polynomial.natDegree_add_le _ _).trans (max_le hp₁ hq₁),
        (Polynomial.natDegree_add_le _ _).trans (max_le hp₂ hq₂),
        fun x hx ↦ by simp [hfl x hx, hgl x hx, mul_add],
        fun x hx ↦ by simp [hfr x hx, hgr x hx, mul_add]⟩
    · rintro c f _ ⟨hf_c, p₁, p₂, hp₁, hp₂, hfl, hfr⟩
      exact ⟨continuous_const.mul hf_c, c • p₁, c • p₂,
        (Polynomial.natDegree_smul_le c p₁).trans hp₁,
        (Polynomial.natDegree_smul_le c p₂).trans hp₂,
        fun x hx ↦ by simp [hfl x hx, mul_left_comm],
        fun x hx ↦ by simp [hfr x hx, mul_left_comm]⟩

/-! ### 2. $L^1 \cap L^2$ Embeddings, Exact Fourier Transforms, and Sobolev Regularity -/

private lemma integrable_pow_mul_exp_Ioi {lam : ℝ} (hlam : 0 < lam) (k : ℕ) :
    IntegrableOn (fun x : ℝ ↦ x ^ k * Real.exp (-lam * x)) (Ioi (0 : ℝ)) volume := by
  refine (TauCeti.integrableOn_pow_mul_exp_neg_mul_Ioi k hlam).congr_fun
    (fun x _ ↦ by dsimp only; rw [neg_mul]) measurableSet_Ioi

private lemma integrable_poly_mul_exp_Ioi {lam : ℝ} (hlam : 0 < lam) (P : ℝ[X]) :
    IntegrableOn (fun x : ℝ ↦ P.eval x * Real.exp (-lam * x)) (Ioi (0 : ℝ)) volume := by
  have heq : (fun x : ℝ ↦ P.eval x * Real.exp (-lam * x)) =
      fun x : ℝ ↦ ∑ k ∈ Finset.range (P.natDegree + 1),
        P.coeff k * (x ^ k * Real.exp (-lam * x)) := by
    ext x; rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [heq]
  exact integrable_finsetSum _ fun k _ ↦ (integrable_pow_mul_exp_Ioi hlam k).const_mul _

/-- $L^1$ and $L^2$ membership of a positive-half-line exponentially weighted polynomial. -/
theorem memLp_poly_mul_exp_pos {lam : ℝ} (hlam : 0 < lam) (P : ℝ[X]) (p : ℝ≥0∞)
    (hp : p = 1 ∨ p = 2) :
    MemLp (fun x : ℝ ↦ if 0 < x then (P.eval x * Real.exp (-lam * x) : ℂ) else 0) p volume := by
  have hc : Continuous (fun x : ℝ ↦ (P.eval x * Real.exp (-lam * x) : ℂ)) := by fun_prop
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ if 0 < x then (P.eval x * Real.exp (-lam * x) : ℂ) else 0) volume :=
    (Measurable.ite measurableSet_Ioi hc.measurable measurable_const).aestronglyMeasurable
  rcases hp with rfl | rfl
  · rw [memLp_one_iff_integrable]
    have h0 : IntegrableOn (fun x : ℝ ↦ (Complex.ofRealCLM (P.eval x * Real.exp (-lam * x))))
        (Ioi 0) volume :=
      Complex.ofRealCLM.integrable_comp (integrable_poly_mul_exp_Ioi hlam P)
    have h1 : IntegrableOn (fun x : ℝ ↦ (P.eval x * Real.exp (-lam * x) : ℂ)) (Ioi 0) volume :=
      h0.congr_fun (fun x _ ↦ by simp [Complex.ofRealCLM_apply]) measurableSet_Ioi
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr h1).congr (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x <;> simp [indicator, hx]
  · rw [memLp_two_iff_integrable_sq_norm hmeas]
    have h2 : IntegrableOn (fun x : ℝ ↦ (P ^ 2).eval x * Real.exp (-(2 * lam) * x))
        (Ioi 0) volume := integrable_poly_mul_exp_Ioi (by positivity) (P ^ 2)
    refine ((integrable_indicator_iff measurableSet_Ioi).mpr h2).congr (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp only [indicator_of_mem (Set.mem_Ioi.mpr hx), hx, ↓reduceIte]
      simp only [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        Polynomial.eval_pow, mul_pow, ← Real.exp_nat_mul]
      congr 2; ring
    · simp [hx]

/-- Integrability and $L^2$ membership of complexified `phiStar`. -/
theorem memLp_phiStar {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun x : ℝ ↦ (phiStar lam x : ℂ)) volume ∧
      MemLp (fun x : ℝ ↦ (phiStar lam x : ℂ)) 2 volume := by
  have hp1 := memLp_poly_mul_exp_pos hlam 1 1 (Or.inl rfl)
  have hp2 := memLp_poly_mul_exp_pos hlam 1 2 (Or.inr rfl)
  have hn1 := hp1.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hn2 := hp2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  have hae : (fun x : ℝ ↦ (phiStar lam x : ℂ)) =ᵐ[volume]
      fun x : ℝ ↦ (if 0 < x then ((1 : ℝ[X]).eval x * Real.exp (-lam * x) : ℂ) else 0) +
        (if 0 < -x then ((1 : ℝ[X]).eval (-x) * Real.exp (-lam * -x) : ℂ) else 0) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx0 : x ≠ 0)
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [phiStar_of_nonpos hlt.le]
      simp [not_lt.mpr hlt.le, neg_pos.mpr hlt]
    · rw [phiStar_of_nonneg hgt.le]
      simp [hgt, not_lt.mpr (neg_nonpos.mpr hgt.le)]
  exact ⟨memLp_one_iff_integrable.mp ((hp1.add hn1).ae_eq hae.symm), (hp2.add hn2).ae_eq hae.symm⟩

/-- Integrability and $L^2$ membership of complexified `phiPos`. -/
theorem memLp_phiPos {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) :
    Integrable (fun x : ℝ ↦ (phiPos lam n₂ x : ℂ)) volume ∧
      MemLp (fun x : ℝ ↦ (phiPos lam n₂ x : ℂ)) 2 volume := by
  let P : ℝ[X] := Polynomial.X *
    (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
  have heq : (fun x : ℝ ↦ (phiPos lam n₂ x : ℂ)) =
      fun x : ℝ ↦ if 0 < x then (P.eval x * Real.exp (-lam * x) : ℂ) else 0 := by
    ext x
    by_cases hx : 0 < x
    · simp only [phiPos_of_pos hx, hx, ↓reduceIte, genLaguerreFun_neg_of_pos zero_lt_one,
        Real.rpow_one, P, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp,
        Polynomial.eval_C]; push_cast; ring
    · simp [hx]
  rw [heq]
  exact ⟨memLp_one_iff_integrable.mp (memLp_poly_mul_exp_pos hlam P 1 (Or.inl rfl)),
    memLp_poly_mul_exp_pos hlam P 2 (Or.inr rfl)⟩

/-- Integrability and $L^2$ membership of complexified `phiNeg`. -/
theorem memLp_phiNeg {lam : ℝ} (hlam : 0 < lam) (n₁ : ℕ) :
    Integrable (fun x : ℝ ↦ (phiNeg lam n₁ x : ℂ)) volume ∧
      MemLp (fun x : ℝ ↦ (phiNeg lam n₁ x : ℂ)) 2 volume := by
  obtain ⟨h1, h2⟩ := memLp_phiPos hlam n₁
  have heq : (fun x : ℝ ↦ (phiNeg lam n₁ x : ℂ)) = fun x : ℝ ↦ (phiPos lam n₁ (-x) : ℂ) :=
    funext fun x ↦ by rw [phiNeg_eq_phiPos_neg]
  rw [heq]
  exact ⟨h1.comp_neg, h2.comp_measurePreserving (Measure.measurePreserving_neg volume)⟩

/-- $L^2(\mathbb{R}, \mathbb{C})$ representative of $\phi^\ast$. -/
def phiStarLp {lam : ℝ} (hlam : 0 < lam) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_phiStar hlam).2.toLp (fun x : ℝ ↦ (phiStar lam x : ℂ))

/-- Unapplied definitional expansion of `phiStarLp`. -/
theorem phiStarLp_def {lam : ℝ} (hlam : 0 < lam) :
    phiStarLp hlam = (memLp_phiStar hlam).2.toLp (fun x : ℝ ↦ (phiStar lam x : ℂ)) := by rfl

/-- Almost-everywhere evaluation of `phiStarLp`. -/
theorem coeFn_phiStarLp {lam : ℝ} (hlam : 0 < lam) :
    (⇑(phiStarLp hlam) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (phiStar lam x : ℂ) :=
  (memLp_phiStar hlam).2.coeFn_toLp

/-- $L^2(\mathbb{R}, \mathbb{C})$ representative of $\phi_{n_1}^-$. -/
def phiNegLp {lam : ℝ} (hlam : 0 < lam) (n₁ : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_phiNeg hlam n₁).2.toLp (fun x : ℝ ↦ (phiNeg lam n₁ x : ℂ))

/-- Unapplied definitional expansion of `phiNegLp`. -/
theorem phiNegLp_def {lam : ℝ} (hlam : 0 < lam) :
    phiNegLp hlam = fun n₁ ↦ (memLp_phiNeg hlam n₁).2.toLp (fun x : ℝ ↦ (phiNeg lam n₁ x : ℂ)) := by
  rfl

/-- Almost-everywhere evaluation of `phiNegLp`. -/
theorem coeFn_phiNegLp {lam : ℝ} (hlam : 0 < lam) (n₁ : ℕ) :
    (⇑(phiNegLp hlam n₁) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (phiNeg lam n₁ x : ℂ) :=
  (memLp_phiNeg hlam n₁).2.coeFn_toLp

/-- $L^2(\mathbb{R}, \mathbb{C})$ representative of $\phi_{n_2}^+$. -/
def phiPosLp {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) : Lp ℂ 2 (volume : Measure ℝ) :=
  (memLp_phiPos hlam n₂).2.toLp (fun x : ℝ ↦ (phiPos lam n₂ x : ℂ))

/-- Unapplied definitional expansion of `phiPosLp`. -/
theorem phiPosLp_def {lam : ℝ} (hlam : 0 < lam) :
    phiPosLp hlam = fun n₂ ↦ (memLp_phiPos hlam n₂).2.toLp (fun x : ℝ ↦ (phiPos lam n₂ x : ℂ)) := by
  rfl

/-- Almost-everywhere evaluation of `phiPosLp`. -/
theorem coeFn_phiPosLp {lam : ℝ} (hlam : 0 < lam) (n₂ : ℕ) :
    (⇑(phiPosLp hlam n₂) : ℝ → ℂ) =ᵐ[volume] fun x : ℝ ↦ (phiPos lam n₂ x : ℂ) :=
  (memLp_phiPos hlam n₂).2.coeFn_toLp

/-- Spatial reflection identity `dilateNeg (phiStarLp hlam) = phiStarLp hlam`. -/
@[simp]
theorem dilateNeg_phiStarLp {lam : ℝ} (hlam : 0 < lam) :
    dilateNeg (phiStarLp hlam) = phiStarLp hlam := by
  apply Lp.ext
  filter_upwards [coeFn_dilateNeg (phiStarLp hlam),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (coeFn_phiStarLp hlam), coeFn_phiStarLp hlam] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3, phiStar_neg]

/-- Spatial reflection identity `dilateNeg (phiPosLp hlam n) = phiNegLp hlam n`. -/
@[simp]
theorem dilateNeg_phiPosLp {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    dilateNeg (phiPosLp hlam n) = phiNegLp hlam n := by
  apply Lp.ext
  filter_upwards [coeFn_dilateNeg (phiPosLp hlam n),
    (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp
      (coeFn_phiPosLp hlam n), coeFn_phiNegLp hlam n] with x h1 h2 h3
  dsimp only [Function.comp_apply] at h2; rw [h1, h2, h3, phiNeg_eq_phiPos_neg]

/-- Spatial reflection identity `dilateNeg (phiNegLp hlam n) = phiPosLp hlam n`. -/
@[simp]
theorem dilateNeg_phiNegLp {lam : ℝ} (hlam : 0 < lam) (n : ℕ) :
    dilateNeg (phiNegLp hlam n) = phiPosLp hlam n := by
  rw [← dilateNeg_phiPosLp, dilateNeg_dilateNeg]

/-- Indexed $L^2(\mathbb{R}, \mathbb{C})$ two-domain basis family. -/
def twoDomainBasisLp {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) (i : Fin (1 + N₁ + N₂)) :
    Lp ℂ 2 (volume : Measure ℝ) :=
  if i.1 = 0 then phiStarLp hlam
  else if i.1 - 1 < N₁ then phiNegLp hlam (i.1 - 1)
  else phiPosLp hlam (i.1 - 1 - N₁)

/-- Unapplied definitional expansion of `twoDomainBasisLp`. -/
theorem twoDomainBasisLp_def {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    twoDomainBasisLp hlam N₁ N₂ = fun i ↦
      if i.1 = 0 then phiStarLp hlam
      else if i.1 - 1 < N₁ then phiNegLp hlam (i.1 - 1)
      else phiPosLp hlam (i.1 - 1 - N₁) := by rfl

/-- Pointwise evaluation of `twoDomainBasisLp` at index `i`. -/
@[simp, grind =]
theorem twoDomainBasisLp_apply {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) (i : Fin (1 + N₁ + N₂)) :
    twoDomainBasisLp hlam N₁ N₂ i =
      if i.1 = 0 then phiStarLp hlam
      else if i.1 - 1 < N₁ then phiNegLp hlam (i.1 - 1)
      else phiPosLp hlam (i.1 - 1 - N₁) := by rfl

/-- Almost-everywhere agreement of `twoDomainBasisLp` with `twoDomainBasis`. -/
theorem coeFn_twoDomainBasisLp {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) (i : Fin (1 + N₁ + N₂)) :
    (⇑(twoDomainBasisLp hlam N₁ N₂ i) : ℝ → ℂ) =ᵐ[volume]
      fun x : ℝ ↦ (twoDomainBasis lam N₁ N₂ i x : ℂ) := by
  by_cases h0 : i.1 = 0
  · simp only [twoDomainBasisLp_apply, h0, ↓reduceIte]
    filter_upwards [coeFn_phiStarLp hlam] with x hx; simp [hx, h0]
  · by_cases h1 : i.1 - 1 < N₁
    · simp only [twoDomainBasisLp_apply, h0, h1, ↓reduceIte]
      filter_upwards [coeFn_phiNegLp hlam (i.1 - 1)] with x hx; simp [hx, h0, h1]
    · simp only [twoDomainBasisLp_apply, h0, h1, ↓reduceIte]
      filter_upwards [coeFn_phiPosLp hlam (i.1 - 1 - N₁)] with x hx; simp [hx, h0, h1]

/-- Finite-dimensional two-domain approximation subspace of $L^2(\mathbb{R}, \mathbb{C})$. -/
def twoDomainSubspace {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    Submodule ℂ (Lp ℂ 2 (volume : Measure ℝ)) :=
  Submodule.span ℂ (Set.range (twoDomainBasisLp hlam N₁ N₂))

/-- Definitional expansion of `twoDomainSubspace`. -/
theorem twoDomainSubspace_def {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    twoDomainSubspace hlam N₁ N₂ =
      Submodule.span ℂ (Set.range (twoDomainBasisLp hlam N₁ N₂)) := by rfl

/-- Membership equivalence for `twoDomainSubspace`. -/
@[simp]
theorem mem_twoDomainSubspace_iff {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ)
    {v : Lp ℂ 2 (volume : Measure ℝ)} :
    v ∈ twoDomainSubspace hlam N₁ N₂ ↔
      v ∈ Submodule.span ℂ (Set.range (twoDomainBasisLp hlam N₁ N₂)) := by rfl

private lemma integral_phiPos_mul_phiPos {lam : ℝ} (hlam : 0 < lam) (n m : ℕ) :
    ∫ x in Ioi (0 : ℝ), phiPos lam n x * phiPos lam m x * x⁻¹ =
      if n = m then laguerreNormConst 1 lam n else 0 := by
  have hcongr : Set.EqOn
      (fun x : ℝ ↦ phiPos lam n x * phiPos lam m x * x⁻¹)
      (fun x : ℝ ↦ genLaguerreFun (-1) lam n x * genLaguerreFun (-1) lam m x * x ^ (-1 : ℝ))
      (Ioi (0 : ℝ)) := fun x (hx : 0 < x) ↦ by
    dsimp only; rw [phiPos_of_pos hx, phiPos_of_pos hx, Real.rpow_neg_one]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_genLaguerreFun_mul (-1) hlam n m,
    abs_neg, abs_one]

private lemma integrableOn_phiPos_mul_phiPos_inv {lam : ℝ} (hlam : 0 < lam) (n m : ℕ) :
    IntegrableOn (fun x : ℝ ↦ phiPos lam n x * phiPos lam m x * x⁻¹) (Ioi (0 : ℝ)) volume := by
  let P : ℝ[X] := Polynomial.X *
    ((Polynomial.genLaguerre ℝ 1 n).comp (Polynomial.C (2 * lam) * Polynomial.X)) *
    ((Polynomial.genLaguerre ℝ 1 m).comp (Polynomial.C (2 * lam) * Polynomial.X))
  refine (integrable_poly_mul_exp_Ioi (by positivity : 0 < 2 * lam) P).congr_fun
    (fun x (hx : 0 < x) ↦ ?_) measurableSet_Ioi
  dsimp only [P]
  rw [phiPos_of_pos hx, phiPos_of_pos hx, genLaguerreFun_neg_of_pos zero_lt_one,
    genLaguerreFun_neg_of_pos zero_lt_one, Real.rpow_one]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_comp, Polynomial.eval_C]
  have hexp : Real.exp (-lam * x) * Real.exp (-lam * x) = Real.exp (-(2 * lam) * x) := by
    rw [← Real.exp_add]; congr 1; ring
  calc x * (Polynomial.genLaguerre ℝ 1 n).eval (2 * lam * x) *
          (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * x) * Real.exp (-(2 * lam) * x)
      = (x * x⁻¹) * (x * (Polynomial.genLaguerre ℝ 1 n).eval (2 * lam * x) *
          (Polynomial.genLaguerre ℝ 1 m).eval (2 * lam * x)) *
          (Real.exp (-lam * x) * Real.exp (-lam * x)) := by
        rw [mul_inv_cancel₀ hx.ne', one_mul, hexp]
    _ = _ := by ring

private lemma integral_ofReal_complex {μ : Measure ℝ} (f : ℝ → ℝ) :
    ∫ x : ℝ, (f x : ℂ) ∂μ = ((∫ x : ℝ, f x ∂μ : ℝ) : ℂ) :=
  integral_ofReal

private lemma phiPos_orthog_vanish {lam : ℝ} (hlam : 0 < lam) {M : ℕ} (c : Fin M → ℂ)
    (hsum : ∀ y > (0 : ℝ), ∑ n : Fin M, c n * (phiPos lam n.1 y : ℂ) = 0) (k : Fin M) :
    c k = 0 := by
  have hint0 : ∫ y in Ioi (0 : ℝ),
      (∑ n : Fin M, c n * ((phiPos lam n.1 y * phiPos lam k.1 y * y⁻¹ : ℝ) : ℂ)) = 0 := by
    refine setIntegral_eq_zero_of_forall_eq_zero fun y (hy : 0 < y) ↦ ?_
    have hy0 := congrArg (· * ((phiPos lam k.1 y * y⁻¹ : ℝ) : ℂ)) (hsum y hy)
    rw [zero_mul, Finset.sum_mul] at hy0
    exact (Finset.sum_congr rfl fun n _ ↦ by push_cast; ring).trans hy0
  rw [MeasureTheory.integral_finsetSum _ (fun n _ ↦ (Complex.ofRealCLM.integrable_comp
    (integrableOn_phiPos_mul_phiPos_inv hlam n.1 k.1)).const_mul _)] at hint0
  have heval : ∀ n : Fin M,
      ∫ y in Ioi (0 : ℝ), c n * ((phiPos lam n.1 y * phiPos lam k.1 y * y⁻¹ : ℝ) : ℂ) =
      if n = k then c k * (laguerreNormConst 1 lam k.1 : ℂ) else 0 := fun n ↦ by
    rw [integral_const_mul, integral_ofReal_complex, integral_phiPos_mul_phiPos hlam n.1 k.1]
    by_cases hnk : n = k
    · subst hnk; simp
    · have hnk1 : n.1 ≠ k.1 := fun h ↦ hnk (Fin.ext h)
      simp [hnk, hnk1]
  simp_rw [heval] at hint0
  rw [Finset.sum_ite_eq' Finset.univ k, ite_eq_left_of_eq_true _ _ (eq_true (Finset.mem_univ k))]
    at hint0
  have hnorm_pos : 0 < laguerreNormConst 1 lam k.1 := by
    rw [laguerreNormConst_def]
    exact div_pos (Real.Gamma_pos_of_pos (by positivity)) (by positivity)
  exact (mul_eq_zero.mp hint0).resolve_right (Complex.ofReal_ne_zero.mpr hnorm_pos.ne')

/-- Linear independence of `twoDomainBasisLp` in $L^2(\mathbb{R}, \mathbb{C})$. -/
theorem linearIndependent_twoDomainBasisLp {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    LinearIndependent ℂ (twoDomainBasisLp hlam N₁ N₂) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hae_zero : (fun x : ℝ ↦ ∑ i : Fin (1 + N₁ + N₂),
      g i * (twoDomainBasis lam N₁ N₂ i x : ℂ)) =ᵐ[volume] 0 := by
    have hsum : (⇑(∑ i : Fin (1 + N₁ + N₂), g i • twoDomainBasisLp hlam N₁ N₂ i) : ℝ → ℂ)
        =ᵐ[volume] fun x : ℝ ↦ ∑ i : Fin (1 + N₁ + N₂),
          g i * (twoDomainBasis lam N₁ N₂ i x : ℂ) := by
      have h1 : ∀ s : Finset (Fin (1 + N₁ + N₂)),
          (⇑(∑ i ∈ s, g i • twoDomainBasisLp hlam N₁ N₂ i) : ℝ → ℂ) =ᵐ[volume]
            fun x : ℝ ↦ ∑ i ∈ s, g i * (twoDomainBasis lam N₁ N₂ i x : ℂ) := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x _; simp
        | cons a s _ ih =>
          rw [Finset.sum_cons]
          filter_upwards [Lp.coeFn_add (g a • twoDomainBasisLp hlam N₁ N₂ a)
              (∑ i ∈ s, g i • twoDomainBasisLp hlam N₁ N₂ i),
            Lp.coeFn_smul (g a) (twoDomainBasisLp hlam N₁ N₂ a),
            coeFn_twoDomainBasisLp hlam N₁ N₂ a, ih] with x hadd hsm ha hs
          rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, ha, hs, Finset.sum_cons, smul_eq_mul]
      exact h1 Finset.univ
    rw [hg] at hsum
    filter_upwards [hsum.symm, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with x hx1 hx2
    rw [hx1, hx2]
  have hcont : Continuous (fun x : ℝ ↦ ∑ i : Fin (1 + N₁ + N₂),
      g i * (twoDomainBasis lam N₁ N₂ i x : ℂ)) :=
    continuous_finsetSum _ fun i _ ↦ continuous_const.mul
      (Complex.continuous_ofReal.comp (memTwoDomainSpace_twoDomainBasis lam N₁ N₂ i).1)
  have hall : ∀ x : ℝ, ∑ i : Fin (1 + N₁ + N₂),
      g i * (twoDomainBasis lam N₁ N₂ i x : ℂ) = 0 :=
    congrFun ((hcont.ae_eq_iff_eq volume continuous_const).mp hae_zero)
  have hall_split : ∀ x : ℝ,
      g ⟨0, by omega⟩ * (phiStar lam x : ℂ) +
        (∑ n₁ : Fin N₁, g ⟨1 + n₁.1, by omega⟩ * (phiNeg lam n₁.1 x : ℂ)) +
        (∑ n₂ : Fin N₂, g ⟨1 + N₁ + n₂.1, by omega⟩ * (phiPos lam n₂.1 x : ℂ)) = 0 := fun x ↦ by
    have hx := hall x
    rw [twoDomain_fin_sum, twoDomainBasis_zero] at hx
    have hs1 : (∑ n₁ : Fin N₁, g ⟨1 + n₁.1, by omega⟩ *
          (twoDomainBasis lam N₁ N₂ ⟨1 + n₁.1, by omega⟩ x : ℂ)) =
        ∑ n₁ : Fin N₁, g ⟨1 + n₁.1, by omega⟩ * (phiNeg lam n₁.1 x : ℂ) :=
      Finset.sum_congr rfl fun n₁ _ ↦ by rw [twoDomainBasis_neg lam N₁ N₂ n₁.2]
    have hs2 : (∑ n₂ : Fin N₂, g ⟨1 + N₁ + n₂.1, by omega⟩ *
          (twoDomainBasis lam N₁ N₂ ⟨1 + N₁ + n₂.1, by omega⟩ x : ℂ)) =
        ∑ n₂ : Fin N₂, g ⟨1 + N₁ + n₂.1, by omega⟩ * (phiPos lam n₂.1 x : ℂ) :=
      Finset.sum_congr rfl fun n₂ _ ↦ by rw [twoDomainBasis_pos lam N₁ N₂ n₂.2]
    rw [hs1, hs2] at hx; exact hx
  have hg0 : g ⟨0, by omega⟩ = 0 := by
    have h0 := hall_split 0
    simp only [phiStar_zero, Complex.ofReal_one, mul_one, phiNeg_zero, Complex.ofReal_zero,
      mul_zero, Finset.sum_const_zero, add_zero, phiPos_zero] at h0
    exact h0
  have hpos_zero : ∀ k : Fin N₂, g ⟨1 + N₁ + k.1, by omega⟩ = 0 :=
    phiPos_orthog_vanish hlam (fun n ↦ g ⟨1 + N₁ + n.1, by omega⟩) fun x hx ↦ by
      have h := hall_split x
      rw [hg0, zero_mul, zero_add,
        Finset.sum_eq_zero (fun (n : Fin N₁) _ ↦ by
          rw [phiNeg_of_pos hx, Complex.ofReal_zero, mul_zero]),
        zero_add] at h
      exact h
  have hneg_zero : ∀ k : Fin N₁, g ⟨1 + k.1, by omega⟩ = 0 :=
    phiPos_orthog_vanish hlam (fun n ↦ g ⟨1 + n.1, by omega⟩) fun y hy ↦ by
      have h := hall_split (-y)
      have hx : -y < 0 := neg_lt_zero.mpr hy
      rw [hg0, zero_mul, zero_add,
        Finset.sum_eq_zero (fun (n : Fin N₂) _ ↦ by
          rw [phiPos_of_nonpos hx.le, Complex.ofReal_zero, mul_zero]),
        add_zero] at h
      refine (Finset.sum_congr rfl fun n _ ↦ ?_).symm.trans h
      rw [phiNeg_eq_phiPos_neg, neg_neg]
  intro i
  by_cases hi0 : i.1 = 0
  · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0; rw [hi]; exact hg0
  · by_cases hi1 : i.1 - 1 < N₁
    · have hi : i = ⟨1 + (i.1 - 1), by omega⟩ := Fin.ext (by simp; omega)
      rw [hi]; exact hneg_zero ⟨i.1 - 1, hi1⟩
    · have hi : i = ⟨1 + N₁ + (i.1 - 1 - N₁), by omega⟩ := Fin.ext (by simp; omega)
      rw [hi]; exact hpos_zero ⟨i.1 - 1 - N₁, by omega⟩

/-- Exact vector-space dimension `1 + N₁ + N₂` of `twoDomainSubspace`. -/
theorem finrank_twoDomainSubspace {lam : ℝ} (hlam : 0 < lam) (N₁ N₂ : ℕ) :
    Module.finrank ℂ (twoDomainSubspace hlam N₁ N₂) = 1 + N₁ + N₂ := by
  rw [twoDomainSubspace_def, finrank_span_eq_card (linearIndependent_twoDomainBasisLp hlam N₁ N₂),
    Fintype.card_fin]

private lemma angularFourier_pow_mul_exp_pos {lam : ℝ} (hlam : 0 < lam) (k : ℕ) (ω : ℝ) :
    angularFourier (fun x : ℝ ↦ if 0 < x then ((x ^ k * Real.exp (-lam * x) : ℝ) : ℂ) else 0) ω =
      (Nat.factorial k : ℂ) / ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (k + 1) := by
  set z : ℂ := (lam : ℂ) + Complex.I * (ω : ℂ)
  have hz_ne : z ≠ 0 := fun h0 ↦ by have := congrArg Complex.re h0; simp [z] at this; linarith
  have hrewrite : ∀ k : ℕ, angularFourier
      (fun x : ℝ ↦ if 0 < x then ((x ^ k * Real.exp (-lam * x) : ℝ) : ℂ) else 0) ω =
      ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ k * Complex.exp (-z * (x : ℂ)) := fun k ↦ by
    rw [angularFourier_def, ← integral_indicator measurableSet_Ioi]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    by_cases hx : 0 < x
    · simp only [Set.indicator_of_mem (Set.mem_Ioi.mpr hx), hx, ↓reduceIte,
        Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_exp, Complex.ofReal_neg]
      rw [mul_left_comm, ← Complex.exp_add]
      congr 2; dsimp only [z]; ring
    · simp [hx]
  rw [hrewrite k]
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, zero_add]
    let F : ℝ → ℂ := fun x ↦ -Complex.exp (-z * (x : ℂ)) / z
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F (Complex.exp (-z * (x : ℂ))) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun y : ℝ ↦ -z * (y : ℂ)) (-z) x := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
      refine (hlin.cexp.neg.div_const z).congr_deriv ?_; field_simp [hz_ne]
    have hint : IntegrableOn (fun x : ℝ ↦ Complex.exp (-z * (x : ℂ))) (Ioi (0 : ℝ)) volume := by
      refine (integrable_pow_mul_exp_Ioi hlam 0).mono' ?_ (.of_forall fun x ↦ ?_)
      · exact (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal)).aestronglyMeasurable
      · rw [Complex.norm_exp]; simp [z]
    have htend : Tendsto F atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have heq : (fun x : ℝ ↦ ‖F x‖) = fun x : ℝ ↦ Real.exp (-lam * x) / ‖z‖ := by
        ext x; simp [F, Complex.norm_exp, z]
      rw [heq, show (0 : ℝ) = 0 / ‖z‖ by simp]
      exact (Real.tendsto_exp_atBot.comp
        (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hlam))).div_const ‖z‖
    rw [integral_Ioi_of_hasDerivAt_of_tendsto (by dsimp only [F]; fun_prop) hderiv hint htend]
    simp [F]; field_simp [hz_ne]
  | succ k ih =>
    let F : ℝ → ℂ := fun x ↦ -((x : ℂ) ^ (k + 1) * Complex.exp (-z * (x : ℂ))) / z
    have hderiv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt F
        ((x : ℂ) ^ (k + 1) * Complex.exp (-z * (x : ℂ)) -
          (((k + 1 : ℕ) : ℂ) / z) * ((x : ℂ) ^ k * Complex.exp (-z * (x : ℂ)))) x := fun x _ ↦ by
      have hx_d : HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ (k + 1))
          (((k + 1 : ℕ) : ℂ) * (x : ℂ) ^ k) x := by
        exact ((Complex.ofRealCLM.hasDerivAt (x := x)).pow (k + 1)).congr_deriv (by simp)
      have hexp_d : HasDerivAt (fun y : ℝ ↦ Complex.exp (-z * (y : ℂ)))
          (Complex.exp (-z * (x : ℂ)) * (-z)) x := by
        have hlin : HasDerivAt (fun y : ℝ ↦ -z * (y : ℂ)) (-z) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-z)
        simpa using hlin.cexp
      refine ((hx_d.mul hexp_d).neg.div_const z).congr_deriv ?_; field_simp [hz_ne]; ring
    have hint_m : ∀ m : ℕ,
        IntegrableOn (fun x : ℝ ↦ (x : ℂ) ^ m * Complex.exp (-z * (x : ℂ)))
          (Ioi (0 : ℝ)) volume := fun m ↦ by
      refine (integrable_pow_mul_exp_Ioi hlam m).mono'
        ((Complex.continuous_ofReal.pow m).mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable ?_
      rw [ae_restrict_iff' measurableSet_Ioi]
      exact .of_forall fun x (hx : 0 < x) ↦ by simp [Complex.norm_exp, z, abs_of_pos hx]
    have htend : Tendsto F atTop (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hev : (fun x : ℝ ↦ (lam * x) ^ (k + 1) * Real.exp (-(lam * x)) /
          (lam ^ (k + 1) * ‖z‖)) =ᶠ[atTop] fun x : ℝ ↦ ‖F x‖ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
        simp only [F, norm_div, norm_neg, norm_mul, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hx.le, Complex.norm_exp, mul_pow]
        have hl_ne : lam ^ (k + 1) ≠ 0 := pow_ne_zero _ hlam.ne'
        rw [show (-z * (x : ℂ)).re = -(lam * x) by simp [z]]
        field_simp [hl_ne]
      refine Tendsto.congr' hev ?_
      rw [show (0 : ℝ) = 0 / (lam ^ (k + 1) * ‖z‖) by simp]
      exact ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero (k + 1)).comp
        (Filter.tendsto_id.const_mul_atTop hlam)).div_const _
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto (by dsimp only [F]; fun_prop) hderiv
      ((hint_m (k + 1)).sub ((hint_m k).const_mul _)) htend
    rw [show F 0 = 0 by simp [F], sub_zero, integral_sub (hint_m (k + 1)) ((hint_m k).const_mul _),
      integral_const_mul, ih] at hftc
    have heq1 : ∫ x in Ioi (0 : ℝ), (x : ℂ) ^ (k + 1) * Complex.exp (-z * (x : ℂ)) =
        (((k + 1 : ℕ) : ℂ) / z) * ((Nat.factorial k : ℂ) / z ^ (k + 1)) := sub_eq_zero.mp hftc
    rw [heq1, Nat.factorial_succ, Nat.cast_mul, show k + 1 + 1 = (k + 1) + 1 by rfl,
      pow_succ z (k + 1)]
    field_simp [hz_ne]

/-- Modulation of an $L^1$ function by $x \mapsto e^{-i\omega x}$ remains integrable. -/
theorem integrable_cexp_neg_I_mul (ω : ℝ) {μ : Measure ℝ} {g : ℝ → ℂ}
    (hg : Integrable g μ) :
    Integrable (fun x : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * g x) μ := by
  have hmeas : AEStronglyMeasurable
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * g x) μ :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable
  exact hg.norm.mono' hmeas (.of_forall fun x ↦ by
    rw [norm_mul, Complex.norm_exp]; simp)

private lemma angularFourier_phiStar {lam : ℝ} (hlam : 0 < lam) (ω : ℝ) :
    angularFourier (fun x : ℝ ↦ (phiStar lam x : ℂ)) ω =
      (2 * (lam : ℂ)) / ((lam : ℂ) ^ 2 + (ω : ℂ) ^ 2) := by
  let fpos : ℝ → ℂ := fun x ↦ if 0 < x then (Real.exp (-lam * x) : ℂ) else 0
  have hf_int : Integrable fpos volume := by
    simpa [fpos] using memLp_one_iff_integrable.mp (memLp_poly_mul_exp_pos hlam 1 1 (Or.inl rfl))
  have hae : (fun x : ℝ ↦ (phiStar lam x : ℂ)) =ᵐ[volume] fun x ↦ fpos x + fpos (-x) := by
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : ℝ))] with x (hx : x ≠ 0)
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · rw [phiStar_of_nonpos hlt.le]; simp [fpos, not_lt.mpr hlt.le, neg_pos.mpr hlt]
    · rw [phiStar_of_nonneg hgt.le]; simp [fpos, hgt, not_lt.mpr (neg_nonpos.mpr hgt.le)]
  have h1 : angularFourier (fun x : ℝ ↦ (phiStar lam x : ℂ)) ω =
      angularFourier fpos ω + angularFourier fpos (-ω) := by
    rw [angularFourier_def, angularFourier_def, angularFourier_def]
    have hc : ∫ x : ℝ, Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * (phiStar lam x : ℂ) =
        ∫ x : ℝ, (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * fpos x +
          Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) * fpos (-x)) :=
      integral_congr_ae (hae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [hx, mul_add])
    rw [hc, integral_add (integrable_cexp_neg_I_mul ω hf_int)
      (integrable_cexp_neg_I_mul ω hf_int.comp_neg)]
    congr 1
    rw [← integral_neg_eq_self
      (fun x : ℝ ↦ Complex.exp (-(Complex.I * ((-ω : ℝ) : ℂ) * (x : ℂ))) * fpos x) volume]
    exact integral_congr_ae (.of_forall fun x ↦ by
      simp only [Complex.ofReal_neg, mul_neg, neg_mul, neg_neg])
  have hf0 : ∀ ξ : ℝ, angularFourier fpos ξ = 1 / ((lam : ℂ) + Complex.I * (ξ : ℂ)) := fun ξ ↦ by
    simpa [fpos] using angularFourier_pow_mul_exp_pos hlam 0 ξ
  rw [h1, hf0 ω, hf0 (-ω), Complex.ofReal_neg, mul_neg]
  have hz1 : (lam : ℂ) + Complex.I * (ω : ℂ) ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hz2 : (lam : ℂ) + -(Complex.I * (ω : ℂ)) ≠ 0 :=
    fun h0 ↦ by have := congrArg Complex.re h0; simp at this; linarith
  have hprod : ((lam : ℂ) + Complex.I * (ω : ℂ)) * ((lam : ℂ) + -(Complex.I * (ω : ℂ))) =
      (lam : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by
    calc ((lam : ℂ) + Complex.I * (ω : ℂ)) * ((lam : ℂ) + -(Complex.I * (ω : ℂ)))
        = (lam : ℂ) ^ 2 - Complex.I ^ 2 * (ω : ℂ) ^ 2 := by ring
      _ = (lam : ℂ) ^ 2 + (ω : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
  rw [← hprod]; field_simp [hz1, hz2]; ring

private lemma integrable_rpow_lam_sq_add_sq {lam r : ℝ} (hlam : 0 < lam) (hr : r < -(1 / 2 : ℝ)) :
    Integrable (fun ω : ℝ ↦ (lam ^ 2 + ω ^ 2) ^ r) volume := by
  have hjb : Integrable (fun x : ℝ ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ (-(-2 * r) / 2)) volume :=
    integrable_rpow_neg_one_add_norm_sq (E := ℝ) (μ := volume) (r := -2 * r)
      (by rw [Module.finrank_self, Nat.cast_one]; linarith)
  have hjb' : Integrable (fun x : ℝ ↦ ((1 : ℝ) + ‖x‖ ^ 2) ^ r) volume :=
    hjb.congr (.of_forall fun x ↦ by dsimp only; congr 1; ring)
  have hcomp : Integrable (fun ω : ℝ ↦ ((1 : ℝ) + ‖lam⁻¹ * ω‖ ^ 2) ^ r) volume :=
    hjb'.comp_mul_left' (inv_ne_zero hlam.ne')
  have heq : (fun ω : ℝ ↦ (lam ^ 2 + ω ^ 2) ^ r) =
      fun ω : ℝ ↦ (lam ^ 2) ^ r * ((1 : ℝ) + ‖lam⁻¹ * ω‖ ^ 2) ^ r := by
    ext ω
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    congr 1
    rw [Real.norm_eq_abs, sq_abs]
    field_simp [hlam.ne']
  rw [heq]; exact hcomp.const_mul _

private lemma memTemperedSobolev_of_angularFourier_bound {s lam C : ℝ} (hs : s < 3 / 2)
    (hlam : 0 < lam) (hC : 0 ≤ C) {u : Lp ℂ 2 (volume : Measure ℝ)}
    (hb : ∀ᵐ ω : ℝ, ‖angularFourierLp u ω‖ ≤ C * (lam ^ 2 + ω ^ 2)⁻¹) :
    MemTemperedSobolev s lam u := by
  rw [memTemperedSobolev_iff_integrable hlam]
  have hint : Integrable (fun ω : ℝ ↦ C ^ 2 * (lam ^ 2 + ω ^ 2) ^ (s - 2)) volume :=
    (integrable_rpow_lam_sq_add_sq hlam (by linarith)).const_mul (C ^ 2)
  have hcont : Continuous (fun ω : ℝ ↦ (lam ^ 2 + ω ^ 2) ^ s) :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inl (by positivity)
  refine hint.mono'
    (hcont.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable (angularFourierLp u)).norm.pow 2))
    (hb.mono fun ω hω ↦ ?_)
  have hbase : 0 < lam ^ 2 + ω ^ 2 := by positivity
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hbase.le s) (sq_nonneg _))]
  have hsq : ‖angularFourierLp u ω‖ ^ 2 ≤ C ^ 2 * (lam ^ 2 + ω ^ 2) ^ (-2 : ℝ) := by
    have h1 := (sq_le_sq₀ (norm_nonneg (angularFourierLp u ω))
      (mul_nonneg hC (inv_nonneg.mpr hbase.le))).mpr hω
    rw [mul_pow, inv_pow, ← Real.rpow_natCast (lam ^ 2 + ω ^ 2) 2, ← Real.rpow_neg hbase.le] at h1
    simpa using h1
  calc (lam ^ 2 + ω ^ 2) ^ s * ‖angularFourierLp u ω‖ ^ 2
      ≤ (lam ^ 2 + ω ^ 2) ^ s * (C ^ 2 * (lam ^ 2 + ω ^ 2) ^ (-2 : ℝ)) :=
        mul_le_mul_of_nonneg_left hsq (Real.rpow_nonneg hbase.le s)
    _ = C ^ 2 * (lam ^ 2 + ω ^ 2) ^ (s - 2) := by
        rw [← mul_assoc, mul_comm ((lam ^ 2 + ω ^ 2) ^ s) _, mul_assoc, ← Real.rpow_add hbase,
          sub_eq_add_neg]

/-- Tempered Sobolev regularity of `phiStarLp` for all $s < 3 / 2$. -/
theorem memTemperedSobolev_phiStarLp {s lam : ℝ} (hs : s < 3 / 2) (hlam : 0 < lam) :
    MemTemperedSobolev s lam (phiStarLp hlam) := by
  refine memTemperedSobolev_of_angularFourier_bound hs hlam (by positivity : 0 ≤ 2 * lam) ?_
  filter_upwards [coeFn_angularFourierLp_toLp (memLp_phiStar hlam).1 (memLp_phiStar hlam).2]
    with ω hω
  rw [phiStarLp_def, hω, angularFourier_phiStar hlam ω,
    show (2 * (lam : ℂ)) / ((lam : ℂ) ^ 2 + (ω : ℂ) ^ 2) =
      (((2 * lam) * (lam ^ 2 + ω ^ 2)⁻¹ : ℝ) : ℂ) by push_cast; ring,
    Complex.norm_real, Real.norm_of_nonneg (by positivity)]

private lemma angularFourier_pos_poly_exp {lam : ℝ} (hlam : 0 < lam) (Q : ℝ[X]) (m : ℕ) (ω : ℝ) :
    angularFourier (fun x : ℝ ↦
        if 0 < x then (x ^ m * Q.eval x * Real.exp (-lam * x) : ℂ) else 0) ω =
      ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℂ) *
        ((Nat.factorial (j + m) : ℂ) / ((lam : ℂ) + Complex.I * (ω : ℂ)) ^ (j + m + 1)) := by
  have hdecomp : (fun x : ℝ ↦
        if 0 < x then (x ^ m * Q.eval x * Real.exp (-lam * x) : ℂ) else 0) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℂ) *
        (if 0 < x then ((x ^ (j + m) * Real.exp (-lam * x) : ℝ) : ℂ) else 0) := by
    ext x
    by_cases hx : 0 < x
    · simp only [hx, ↓reduceIte, Polynomial.eval_eq_sum_range, Complex.ofReal_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      push_cast; rw [pow_add]; ring
    · simp [hx]
  rw [hdecomp, angularFourier_def]
  have hmul_sum : (fun x : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) *
        ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℂ) *
          (if 0 < x then ((x ^ (j + m) * Real.exp (-lam * x) : ℝ) : ℂ) else 0)) =
      fun x : ℝ ↦ ∑ j ∈ Finset.range (Q.natDegree + 1), (Q.coeff j : ℂ) *
        (Complex.exp (-(Complex.I * (ω : ℂ) * (x : ℂ))) *
          (if 0 < x then ((x ^ (j + m) * Real.exp (-lam * x) : ℝ) : ℂ) else 0)) := by
    ext x; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hmul_sum, MeasureTheory.integral_finsetSum]
  · refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_const_mul, ← angularFourier_def, angularFourier_pow_mul_exp_pos hlam (j + m) ω]
  · intro j _
    have hj := memLp_one_iff_integrable.mp
      (memLp_poly_mul_exp_pos hlam (Polynomial.X ^ (j + m)) 1 (Or.inl rfl))
    exact ((integrable_cexp_neg_I_mul ω hj).const_mul (Q.coeff j : ℂ)).congr
      (.of_forall fun x ↦ by by_cases hx : 0 < x <;> simp [hx, Complex.ofReal_mul])

/-- Tempered Sobolev regularity of `phiPosLp` for all $s < 3 / 2$. -/
theorem memTemperedSobolev_phiPosLp {s lam : ℝ} (hs : s < 3 / 2) (hlam : 0 < lam) (n₂ : ℕ) :
    MemTemperedSobolev s lam (phiPosLp hlam n₂) := by
  let Q : ℝ[X] := (Polynomial.genLaguerre ℝ 1 n₂).comp (Polynomial.C (2 * lam) * Polynomial.X)
  let C : ℝ := ∑ j ∈ Finset.range (Q.natDegree + 1),
    |Q.coeff j| * (Nat.factorial (j + 1) : ℝ) * (lam ^ 2) ^ (-((j : ℝ) / 2))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ by positivity
  refine memTemperedSobolev_of_angularFourier_bound hs hlam hC ?_
  filter_upwards [coeFn_angularFourierLp_toLp (memLp_phiPos hlam n₂).1 (memLp_phiPos hlam n₂).2]
    with ω hω
  rw [phiPosLp_def, hω]
  have hfn : (fun x : ℝ ↦ (phiPos lam n₂ x : ℂ)) =
      fun x : ℝ ↦ if 0 < x then (x ^ 1 * Q.eval x * Real.exp (-lam * x) : ℂ) else 0 := by
    ext x; by_cases hx : 0 < x
    · simp only [phiPos_of_pos hx, hx, ↓reduceIte, genLaguerreFun_neg_of_pos zero_lt_one,
        Real.rpow_one, Q, Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, pow_one]; push_cast; ring
    · simp [hx]
  rw [hfn, angularFourier_pos_poly_exp hlam Q 1 ω]
  refine (norm_sum_le _ _).trans ?_
  dsimp only [C]; rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hbase : 0 < lam ^ 2 + ω ^ 2 := by positivity
  have hnorm_z : ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ = (lam ^ 2 + ω ^ 2) ^ (1 / 2 : ℝ) := by
    have hsq : ‖(lam : ℂ) + Complex.I * (ω : ℂ)‖ ^ 2 = lam ^ 2 + ω ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]
    rw [← Real.sqrt_sq (norm_nonneg _), hsq, Real.sqrt_eq_rpow]
  rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast, norm_pow,
    hnorm_z, ← Real.rpow_natCast ((lam ^ 2 + ω ^ 2) ^ (1 / 2 : ℝ)) (j + 1 + 1),
    ← Real.rpow_mul hbase.le, div_eq_mul_inv, ← Real.rpow_neg hbase.le,
    show -((1 / 2 : ℝ) * ((j + 1 + 1 : ℕ) : ℝ)) = -((j : ℝ) / 2) + (-1 : ℝ) by push_cast; ring,
    Real.rpow_add hbase, Real.rpow_neg_one]
  have hmono : (lam ^ 2 + ω ^ 2) ^ (-((j : ℝ) / 2)) ≤ (lam ^ 2) ^ (-((j : ℝ) / 2)) :=
    Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hlam) (le_add_of_nonneg_right (sq_nonneg ω))
      (neg_nonpos.mpr (by positivity))
  calc |Q.coeff j| * ((Nat.factorial (j + 1) : ℝ) * ((lam ^ 2 + ω ^ 2) ^ (-((j : ℝ) / 2)) *
        (lam ^ 2 + ω ^ 2)⁻¹))
      = |Q.coeff j| * (Nat.factorial (j + 1) : ℝ) * (lam ^ 2 + ω ^ 2) ^ (-((j : ℝ) / 2)) *
          (lam ^ 2 + ω ^ 2)⁻¹ := by ring
    _ ≤ |Q.coeff j| * (Nat.factorial (j + 1) : ℝ) * (lam ^ 2) ^ (-((j : ℝ) / 2)) *
          (lam ^ 2 + ω ^ 2)⁻¹ := by gcongr

/-- Tempered Sobolev regularity of `phiNegLp` for all $s < 3 / 2$. -/
theorem memTemperedSobolev_phiNegLp {s lam : ℝ} (hs : s < 3 / 2) (hlam : 0 < lam) (n₁ : ℕ) :
    MemTemperedSobolev s lam (phiNegLp hlam n₁) := by
  rw [← dilateNeg_phiPosLp hlam n₁, memTemperedSobolev_dilateNeg_iff hlam]
  exact memTemperedSobolev_phiPosLp hs hlam n₁

/-- Every element of `twoDomainBasisLp` lies in $W_\lambda^{s, 2}(\mathbb{R})$ for $s < 3 / 2$. -/
theorem memTemperedSobolev_twoDomainBasisLp {s lam : ℝ} (hs : s < 3 / 2) (hlam : 0 < lam)
    (N₁ N₂ : ℕ) (i : Fin (1 + N₁ + N₂)) :
    MemTemperedSobolev s lam (twoDomainBasisLp hlam N₁ N₂ i) := by
  rw [twoDomainBasisLp_apply]
  split_ifs
  · exact memTemperedSobolev_phiStarLp hs hlam
  · exact memTemperedSobolev_phiNegLp hs hlam _
  · exact memTemperedSobolev_phiPosLp hs hlam _

/-- Every function in `twoDomainSubspace` belongs to $W_\lambda^{s, 2}(\mathbb{R})$ for all
$s < 3 / 2$ (in particular $s = 1$ and $s = \mu \in (0, 1)$). -/
theorem memTemperedSobolev_of_mem_twoDomainSubspace {s lam : ℝ} (hs : s < 3 / 2) (hlam : 0 < lam)
    {N₁ N₂ : ℕ} {v : Lp ℂ 2 (volume : Measure ℝ)} (hv : v ∈ twoDomainSubspace hlam N₁ N₂) :
    MemTemperedSobolev s lam v := by
  rw [← mem_temperedSobolevSubmodule_iff]
  exact Submodule.span_le.mpr
    (by
      rintro _ ⟨i, rfl⟩
      rw [SetLike.mem_coe, mem_temperedSobolevSubmodule_iff]
      exact memTemperedSobolev_twoDomainBasisLp hs hlam N₁ N₂ i) hv


end Papers.arxiv_1703_04942
