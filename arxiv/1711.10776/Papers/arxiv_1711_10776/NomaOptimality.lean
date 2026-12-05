module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaohui Yang, Wei Xu, Yijin Pan, Cunhua
   Pan, Ming Chen, "Energy Efficient Resource Allocation in Machine-to-Machine Communications
   with Multiple Access and Energy Harvesting for IoT", arXiv:1711.10776 (v1),
   https://arxiv.org/abs/1711.10776, DOI: https://doi.org/10.1109/JIOT.2017.2778766. Original
   paper copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1711_10776.Model
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Optimal Conditions for NOMA M2M Networks with Non-Linear Energy Harvesting

Formalization of the NOMA optimal structural conditions for the uplink M2M energy-minimization
problem:

1. **Minimal payload optimality**: every MTCD achieves its exact minimum payload `r_{ij}^* = D_j`
   at any global NOMA optimum.
2. **SIC matrix algebra**: closed-form powers and nilpotency of the upper-shift SIC matrix `W_i`,
   yielding `(I - W_i)⁻¹ = I + ∑_{l=1}^{m_i - 1} W_i^l`.
3. **Closed-form MTCD powers**: explicit closed form, positivity, and strict monotonicity in `t_i`
   of the optimal MTCD transmit powers `p_j^*`.
4. **MTCD energy convexity and optimal slot time**: perspective strict convexity of `E_{ij}(t_i)`
   via `TauCeti.convexOn_realPerspective` / `TauCeti.strictConvex_realPerspective_of_ne`,
   strict decay when `P^C = 0`, and unique stationary minimizer `T_{ij}^* > 0` when `P^C > 0`.
5. **Group energy convexity and optimal slot time**: strict convexity, derivative-sum identity,
   and unique stationary minimizer `T_i^* > 0` of group energy `E_i(t_i)`.

## Main declarations

- `Papers.arxiv_1711_10776.NetworkModel.isNomaOptimal_mtcdRate_eq`
- `Papers.arxiv_1711_10776.NetworkModel.nomaSicMatrix`
- `Papers.arxiv_1711_10776.NetworkModel.nomaSicMatrix_pow`
- `Papers.arxiv_1711_10776.NetworkModel.nomaSicMatrix_pow_eq_zero`
- `Papers.arxiv_1711_10776.NetworkModel.one_sub_nomaSicMatrix_mul_geomSum`
- `Papers.arxiv_1711_10776.NetworkModel.isNomaOptimal_mtcdPower_eq`
- `Papers.arxiv_1711_10776.NetworkModel.strictAntiOn_nomaMtcdOptPower`
- `Papers.arxiv_1711_10776.NetworkModel.strictConvexOn_nomaMtcdOptEnergy`
- `Papers.arxiv_1711_10776.NetworkModel.convexOn_nomaMtcdOptEnergy`
- `Papers.arxiv_1711_10776.NetworkModel.strictAntiOn_nomaMtcdOptEnergy_of_PC_zero`
- `Papers.arxiv_1711_10776.NetworkModel.nomaMtcdOptTime`
- `Papers.arxiv_1711_10776.NetworkModel.strictConvexOn_nomaGroupOptEnergy`
- `Papers.arxiv_1711_10776.NetworkModel.deriv_nomaGroupOptEnergy_of_pos`
- `Papers.arxiv_1711_10776.NetworkModel.nomaGroupOptTime`

## Source correspondence

- `EE_M2M_NOMA_EH_yzh.tex` (`arXiv:1711.10776v1`): Section III-A Lemma 1 (Eq. (20)),
  Lemma 2 (Eqs. (21)–(22)), Theorem 1 (Eq. (24)), Appendix A Lemma 4 (Eqs. (A.8), (A.11)),
  Appendix B (Eqs. (B.1)–(B.10)), and Appendix C Lemma 5 (Eq. (C.1)).

## Formalization Notes

None.
-/

public section

open Filter Set Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1711_10776

namespace NetworkModel

/-! ### 1. Lemma 1: Minimal Payload Equality at Optimal NOMA Solutions -/

private lemma logb_two_exp_rateCoeff_div (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {t : ℝ} (ht : 0 < t) :
    net.B * t * Real.logb 2 (Real.exp (net.rateCoeff i j / t)) = net.D i j := by
  rw [← Real.log_div_log, Real.log_exp, net.rateCoeff_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2, net.B_pos.ne', ht.ne']

private lemma logb_two_le_logb_two {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    Real.logb 2 x ≤ Real.logb 2 y := by
  rw [← Real.log_div_log, ← Real.log_div_log]
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy) (Real.log_pos one_lt_two).le

/-- At any global NOMA optimum `x`, every MTCD achieves its exact minimum payload
`nomaMtcdRate x i j = D i j`. -/
theorem isNomaOptimal_mtcdRate_eq {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaOptimal x) (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaMtcdRate x i j = net.D i j := by
  have hfeas := hx.1
  refine le_antisymm ?_ (hfeas.1 i j)
  by_contra hnot
  have hlt : net.D i j < net.nomaMtcdRate x i j := lt_of_not_ge hnot
  have ht_pos := hfeas.tMTCD_pos i
  have hp_nonneg : ∀ a b, 0 ≤ x.p a b := fun a b ↦ (hfeas.2.2.2.2.1 a b).1
  have hI_pos := net.nomaMtcdInterf_pos hp_nonneg i j
  have hg_pos := net.gainMTCD_pos i j
  let p' : ℝ :=
    (Real.exp (net.rateCoeff i j / x.tMTCD i) - 1) * net.nomaMtcdInterf x.p i j /
      net.gainMTCD i j
  have hexp_gt1 : 1 < Real.exp (net.rateCoeff i j / x.tMTCD i) :=
    Real.one_lt_exp_iff.mpr (div_pos (net.rateCoeff_pos i j) ht_pos)
  have hp'_pos : 0 < p' := div_pos (mul_pos (sub_pos.mpr hexp_gt1) hI_pos) hg_pos
  have hsinr' : 1 + net.gainMTCD i j * p' / net.nomaMtcdInterf x.p i j =
      Real.exp (net.rateCoeff i j / x.tMTCD i) := by
    dsimp [p']; field_simp [hg_pos.ne', hI_pos.ne']; ring
  have hrate' : net.B * x.tMTCD i *
      Real.logb 2 (1 + net.gainMTCD i j * p' / net.nomaMtcdInterf x.p i j) = net.D i j := by
    rw [hsinr', logb_two_exp_rateCoeff_div net i j ht_pos]
  have hp'_lt : p' < x.p i j := by
    rw [← hrate', nomaMtcdRate_def] at hlt
    have hlog_lt := lt_of_mul_lt_mul_left hlt (mul_pos net.B_pos ht_pos).le
    have harg2 : 0 < 1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j := by
      have h1 := div_nonneg (mul_nonneg hg_pos.le (hp_nonneg i j)) hI_pos.le; linarith
    have hsinr_lt : 1 + net.gainMTCD i j * p' / net.nomaMtcdInterf x.p i j <
        1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j :=
      lt_of_not_ge fun hge ↦ not_lt_of_ge (logb_two_le_logb_two harg2 hge) hlog_lt
    exact (mul_lt_mul_iff_of_pos_left hg_pos).mp
      ((div_lt_div_iff_of_pos_right hI_pos).mp (by linarith))
  classical
  let y : NomaPlan net :=
    { p := fun a b ↦ if (⟨a, b⟩ : net.MTCD) = ⟨i, j⟩ then p' else x.p a b
      q := x.q, tMTCD := x.tMTCD, tMTCG := x.tMTCG }
  have hyp_le : ∀ a b, y.p a b ≤ x.p a b := fun a b ↦ by
    dsimp [y]; split_ifs with h
    · cases h; exact hp'_lt.le
    · exact le_rfl
  have hyp_nonneg : ∀ a b, 0 ≤ y.p a b := fun a b ↦ by
    dsimp [y]; split_ifs with h
    · exact hp'_pos.le
    · exact hp_nonneg a b
  have hy_en_le : ∀ a b, net.nomaMtcdEnergy y a b ≤ net.nomaMtcdEnergy x a b := fun a b ↦ by
    rw [nomaMtcdEnergy_def, nomaMtcdEnergy_def]
    exact mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right (hyp_le a b) net.η_pos.le) le_rfl)
      (hfeas.tMTCD_pos a).le
  have hy_feas : net.IsNomaFeasible y := by
    refine ⟨?_, hfeas.2.1, fun a b ↦ (hy_en_le a b).trans (hfeas.2.2.1 a b), hfeas.2.2.2.1,
      fun a b ↦ ⟨hyp_nonneg a b, (hyp_le a b).trans (hfeas.2.2.2.2.1 a b).2⟩,
      hfeas.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.1, hfeas.2.2.2.2.2.2.2⟩
    intro a b
    by_cases ha : a = i
    · subst ha
      by_cases hb : b = j
      · subst hb
        have hI_eq : net.nomaMtcdInterf y.p a b = net.nomaMtcdInterf x.p a b := by
          rw [nomaMtcdInterf_def, nomaMtcdInterf_def]
          congr 1; refine Finset.sum_congr rfl fun l hl ↦ ?_
          have hne : (⟨a, l⟩ : net.MTCD) ≠ ⟨a, b⟩ :=
            fun heq ↦ (Finset.mem_Ioi.mp hl).ne' (by simpa using heq)
          congr 1; dsimp [y]; exact ite_eq_right fun h ↦ False.elim (hne h)
        rw [nomaMtcdRate_def, hI_eq, show y.p a b = p' by simp [y], hrate']
      · have hne : (⟨a, b⟩ : net.MTCD) ≠ ⟨a, j⟩ := fun h ↦ hb (by simpa using h)
        have hpb : y.p a b = x.p a b := ite_eq_right fun h ↦ False.elim (hne h)
        have hyI_le : net.nomaMtcdInterf y.p a b ≤ net.nomaMtcdInterf x.p a b := by
          rw [nomaMtcdInterf_def, nomaMtcdInterf_def]
          exact add_le_add (Finset.sum_le_sum fun l _ ↦
            mul_le_mul_of_nonneg_left (hyp_le a l) (net.gainMTCD_pos a l).le) le_rfl
        have hyI_pos := net.nomaMtcdInterf_pos hyp_nonneg a b
        have hxI_pos := net.nomaMtcdInterf_pos hp_nonneg a b
        have hfrac_le := div_le_div_of_nonneg_left
          (mul_nonneg (net.gainMTCD_pos a b).le (hp_nonneg a b)) hyI_pos hyI_le
        have harg_pos : 0 < 1 + net.gainMTCD a b * x.p a b / net.nomaMtcdInterf x.p a b := by
          have h1 := div_nonneg (mul_nonneg (net.gainMTCD_pos a b).le (hp_nonneg a b)) hxI_pos.le
          linarith
        have hrate_le : net.nomaMtcdRate x a b ≤ net.nomaMtcdRate y a b := by
          rw [nomaMtcdRate_def, nomaMtcdRate_def, hpb]
          exact mul_le_mul_of_nonneg_left
            (logb_two_le_logb_two harg_pos (by linarith))
            (mul_pos net.B_pos (hfeas.tMTCD_pos a)).le
        exact (hfeas.1 a b).trans hrate_le
    · have hpa : ∀ l, y.p a l = x.p a l := fun l ↦
        ite_eq_right fun h ↦ False.elim (ha (congrArg Sigma.fst h))
      have heq : net.nomaMtcdRate y a b = net.nomaMtcdRate x a b := by
        simp only [nomaMtcdRate_def, nomaMtcdInterf_def, hpa]; rfl
      rw [heq]; exact hfeas.1 a b
  have hE_lt : net.nomaTotalEnergy y < net.nomaTotalEnergy x := by
    rw [nomaTotalEnergy_def, nomaTotalEnergy_def]
    have hij_lt : net.nomaMtcdEnergy y i j < net.nomaMtcdEnergy x i j := by
      rw [nomaMtcdEnergy_def, nomaMtcdEnergy_def, show y.p i j = p' by simp [y]]
      exact mul_lt_mul_of_pos_left
        (add_lt_add_of_lt_of_le (div_lt_div_of_pos_right hp'_lt net.η_pos) le_rfl) ht_pos
    have hsum_lt : ∑ a : net.MTCG, ∑ b : Fin (net.m a), net.nomaMtcdEnergy y a b <
        ∑ a : net.MTCG, ∑ b : Fin (net.m a), net.nomaMtcdEnergy x a b :=
      Finset.sum_lt_sum (fun a _ ↦ Finset.sum_le_sum fun b _ ↦ hy_en_le a b)
        ⟨i, Finset.mem_univ i,
          Finset.sum_lt_sum (fun b _ ↦ hy_en_le i b) ⟨j, Finset.mem_univ j, hij_lt⟩⟩
    have hcl : ∑ k : Fin net.K, net.nomaClusterEnergy y k =
        ∑ k : Fin net.K, net.nomaClusterEnergy x k := rfl
    linarith
  exact not_lt_of_ge (hx.2 y hy_feas) hE_lt

/-! ### 2. Appendix A: SIC Matrix `W_i`, Lemma 4, and Inverse Formula -/

/-- Superdiagonal SIC matrix `W_i` for MTCG `i` at slot duration `t`. -/
noncomputable def nomaSicMatrix (net : NetworkModel) (i : net.MTCG) (t : ℝ) :
    Matrix (Fin (net.m i)) (Fin (net.m i)) ℝ :=
  Matrix.of fun row col ↦
    if col.1 = row.1 + 1 then Real.exp (net.rateCoeff i row / t) else 0

lemma nomaSicMatrix_def (net : NetworkModel) (i : net.MTCG) (t : ℝ) :
    net.nomaSicMatrix i t =
      Matrix.of fun row col ↦
        if col.1 = row.1 + 1 then Real.exp (net.rateCoeff i row / t) else 0 := by rfl

@[simp]
lemma nomaSicMatrix_apply (net : NetworkModel) (i : net.MTCG) (t : ℝ)
    (row col : Fin (net.m i)) :
    net.nomaSicMatrix i t row col =
      if col.1 = row.1 + 1 then Real.exp (net.rateCoeff i row / t) else 0 := by rfl

/-- Exact entrywise formula for all powers `(nomaSicMatrix net i t) ^ l` (`l : ℕ`). -/
theorem nomaSicMatrix_pow_apply (net : NetworkModel) (i : net.MTCG) (t : ℝ) (l : ℕ)
    (row col : Fin (net.m i)) :
    ((net.nomaSicMatrix i t) ^ l) row col =
      if col.1 = row.1 + l then
        Real.exp ((∑ s ∈ Finset.Ico row col, net.rateCoeff i s) / t)
      else 0 := by
  induction l generalizing col with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · subst h1; simp
    · exact False.elim (h2 (congrArg Fin.val h1.symm))
    · simp only [add_zero] at h2; exact False.elim (h1 (Fin.ext h2.symm))
    · rfl
  | succ l ih =>
    rw [pow_succ, Matrix.mul_apply]
    have hterm : ∀ k : Fin (net.m i),
        ((net.nomaSicMatrix i t) ^ l) row k * net.nomaSicMatrix i t k col =
          if k.1 = row.1 + l ∧ col.1 = k.1 + 1 then
            Real.exp ((∑ s ∈ Finset.Ico row k, net.rateCoeff i s) / t) *
              Real.exp (net.rateCoeff i k / t)
          else 0 := fun k ↦ by
      rw [ih k, nomaSicMatrix_apply]; split_ifs <;> simp_all
    simp_rw [hterm]
    split_ifs with hcol
    · let k₀ : Fin (net.m i) := ⟨row.1 + l, by omega⟩
      rw [Finset.sum_eq_single k₀]
      · have hk₀ : k₀.1 = row.1 + l ∧ col.1 = k₀.1 + 1 := ⟨rfl, by omega⟩
        simp only [hk₀, and_self, ↓reduceIte, ← Real.exp_add, ← add_div]
        congr 2
        have hIco : Finset.Ico row col = insert k₀ (Finset.Ico row k₀) := by
          ext s
          simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def, Fin.ext_iff]
          change (row.1 ≤ s.1 ∧ s.1 < col.1) ↔ s.1 = row.1 + l ∨ (row.1 ≤ s.1 ∧ s.1 < row.1 + l)
          omega
        rw [hIco, Finset.sum_insert (by simp), add_comm]
      · intro k _ hk_ne
        split_ifs with h <;> [exact False.elim (hk_ne (Fin.ext h.1)); rfl]
      · intro hk_not; exact False.elim (hk_not (Finset.mem_univ k₀))
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      split_ifs with h <;> [omega; rfl]

/-- Closed matrix formula for `(nomaSicMatrix net i t) ^ l` for every exponent `l : ℕ`. -/
theorem nomaSicMatrix_pow (net : NetworkModel) (i : net.MTCG) (t : ℝ) (l : ℕ) :
    (net.nomaSicMatrix i t) ^ l =
      Matrix.of fun row col ↦
        if col.1 = row.1 + l then
          Real.exp ((∑ s ∈ Finset.Ico row col, net.rateCoeff i s) / t)
        else 0 := by
  ext row col; exact nomaSicMatrix_pow_apply net i t l row col

/-- Nilpotency `(nomaSicMatrix net i t) ^ (net.m i) = 0` of the superdiagonal SIC matrix. -/
theorem nomaSicMatrix_pow_eq_zero (net : NetworkModel) (i : net.MTCG) (t : ℝ) :
    (net.nomaSicMatrix i t) ^ (net.m i) = 0 := by
  ext row col
  rw [nomaSicMatrix_pow_apply, Matrix.zero_apply]
  split_ifs with h <;> [omega; rfl]

private lemma one_add_sum_Ico_eq_sum_range {R : Type*} [Ring R] (a : R) {m : ℕ} (hm : 0 < m) :
    (1 : R) + ∑ l ∈ Finset.Ico 1 m, a ^ l = ∑ l ∈ Finset.range m, a ^ l := by
  rw [← Nat.Ico_zero_eq_range, Finset.sum_eq_sum_Ico_succ_bot hm, pow_zero]

private lemma one_sub_mul_geom_sum_eq {R : Type*} [Ring R] (a : R) (m : ℕ) :
    (1 - a) * ∑ l ∈ Finset.range m, a ^ l = 1 - a ^ m := by
  simp_rw [sub_mul, one_mul, Finset.mul_sum, ← pow_succ']
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun l ↦ a ^ l) m, pow_zero]

private lemma geom_sum_mul_one_sub_eq {R : Type*} [Ring R] (a : R) (m : ℕ) :
    (∑ l ∈ Finset.range m, a ^ l) * (1 - a) = 1 - a ^ m := by
  simp_rw [mul_sub, mul_one, Finset.sum_mul, ← pow_succ]
  rw [← Finset.sum_sub_distrib, Finset.sum_range_sub' (fun l ↦ a ^ l) m, pow_zero]

/-- Truncated geometric right-inverse identity `(1 - W_i) * (1 + ∑_{l=1}^{m_i - 1} W_i^l) = 1`. -/
theorem one_sub_nomaSicMatrix_mul_geomSum (net : NetworkModel) (i : net.MTCG) (t : ℝ) :
    (1 - net.nomaSicMatrix i t) *
        (1 + ∑ l ∈ Finset.Ico 1 (net.m i), (net.nomaSicMatrix i t) ^ l) = 1 := by
  rw [one_add_sum_Ico_eq_sum_range _ (net.m_pos i), one_sub_mul_geom_sum_eq,
    nomaSicMatrix_pow_eq_zero, sub_zero]

/-- Truncated geometric left-inverse identity `(1 + ∑_{l=1}^{m_i - 1} W_i^l) * (1 - W_i) = 1`. -/
theorem geomSum_mul_one_sub_nomaSicMatrix (net : NetworkModel) (i : net.MTCG) (t : ℝ) :
    (1 + ∑ l ∈ Finset.Ico 1 (net.m i), (net.nomaSicMatrix i t) ^ l) *
        (1 - net.nomaSicMatrix i t) = 1 := by
  rw [one_add_sum_Ico_eq_sum_range _ (net.m_pos i), geom_sum_mul_one_sub_eq,
    nomaSicMatrix_pow_eq_zero, sub_zero]

/-! ### 3. Lemma 2: Optimal MTCD Transmission Powers -/

private lemma sum_Ioi_filter_exp_fwd (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    (t : ℝ) {n : ℕ} (hjn : j.1 + 1 ≤ n) (hnm : n ≤ net.m i) :
    (∑ l ∈ (Finset.Ioi j).filter (fun l ↦ l.1 < n),
        (Real.exp (net.rateCoeff i l / t) - 1) *
          Real.exp ((∑ s ∈ Finset.Ioo j l, net.rateCoeff i s) / t)) + 1 =
      Real.exp ((∑ l ∈ (Finset.Ioi j).filter (fun l ↦ l.1 < n), net.rateCoeff i l) / t) := by
  induction n, hjn using Nat.le_induction with
  | base =>
    have hemp : (Finset.Ioi j).filter (fun l ↦ l.1 < j.1 + 1) = ∅ := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, Finset.notMem_empty,
        iff_false]; omega
    rw [hemp]; simp
  | succ n hjn ih =>
    let l₀ : Fin (net.m i) := ⟨n, by omega⟩
    have hsplit : (Finset.Ioi j).filter (fun l ↦ l.1 < n + 1) =
        insert l₀ ((Finset.Ioi j).filter (fun l ↦ l.1 < n)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_insert, Fin.lt_def,
        Fin.ext_iff, l₀]; omega
    have hIoo : Finset.Ioo j l₀ = (Finset.Ioi j).filter (fun l ↦ l.1 < n) := by
      ext s; simp only [Finset.mem_Ioo, Finset.mem_filter, Finset.mem_Ioi, Fin.lt_def, l₀]
    rw [hsplit, Finset.sum_insert (by simp [l₀]), Finset.sum_insert (by simp [l₀]), hIoo,
      add_assoc, ih (by omega), ← add_one_mul, sub_add_cancel, ← Real.exp_add, ← add_div]

/-- Closed telescoping identity
`nomaMtcdOptPower i j t = (σ² / |h_{ij}|²) * (exp(a_j / t) - 1) * exp((∑_{l > j} a_l) / t)`. -/
theorem nomaMtcdOptPower_eq_telescoping (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) :
    net.nomaMtcdOptPower i j t =
      (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1) *
        Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) := by
  have hfull := sum_Ioi_filter_exp_fwd net i j t (by omega) le_rfl
  have hfilt : (Finset.Ioi j).filter (fun l ↦ l.1 < net.m i) = Finset.Ioi j := by ext l; simp
  rw [hfilt] at hfull
  rw [nomaMtcdOptPower_def]
  have hfac : ∀ l ∈ Finset.Ioi j,
      (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i l / t) - 1) *
          (Real.exp (net.rateCoeff i j / t) - 1) * Real.exp (net.tailRateCoeff i j l / t) =
        ((net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1)) *
          ((Real.exp (net.rateCoeff i l / t) - 1) *
            Real.exp ((∑ s ∈ Finset.Ioo j l, net.rateCoeff i s) / t)) := fun l _ ↦ by
    rw [tailRateCoeff_def]; ring
  rw [Finset.sum_congr rfl hfac, ← Finset.mul_sum]
  calc
    _ = (net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i j / t) - 1) *
          ((∑ l ∈ Finset.Ioi j, (Real.exp (net.rateCoeff i l / t) - 1) *
            Real.exp ((∑ s ∈ Finset.Ioo j l, net.rateCoeff i s) / t)) + 1) := by ring
    _ = _ := by rw [hfull]

/-- At any global NOMA optimum `x`, each MTCD's transmit power equals
`nomaMtcdOptPower i j (x.tMTCD i)`. -/
theorem isNomaOptimal_mtcdPower_eq {net : NetworkModel} {x : NomaPlan net}
    (hx : net.IsNomaOptimal x) (i : net.MTCG) (j : Fin (net.m i)) :
    x.p i j = net.nomaMtcdOptPower i j (x.tMTCD i) := by
  let t : ℝ := x.tMTCD i
  have ht : 0 < t := hx.1.tMTCD_pos i
  let u : Fin (net.m i) → ℝ := fun k ↦ ∑ l ∈ Finset.Ici k, net.gainMTCD i l * x.p i l
  let v : Fin (net.m i) → ℝ := fun k ↦ net.σSq * (Real.exp (net.rateCoeff i k / t) - 1)
  have hu_eq : (1 - net.nomaSicMatrix i t) *ᵥ u = v := by
    ext k
    have hrate := isNomaOptimal_mtcdRate_eq hx i k
    rw [nomaMtcdRate_def] at hrate
    have hlog_eq : Real.logb 2 (1 + net.gainMTCD i k * x.p i k / net.nomaMtcdInterf x.p i k) =
        net.D i k / (net.B * t) :=
      (eq_div_iff (mul_pos net.B_pos ht).ne').mpr (by simpa [t, mul_comm, mul_assoc] using hrate)
    have hp0 : 0 ≤ x.p i k := (hx.1.2.2.2.2.1 i k).1
    have hI0 := net.nomaMtcdInterf_pos (fun a b ↦ (hx.1.2.2.2.2.1 a b).1) i k
    have hsinr_pos : 0 < 1 + net.gainMTCD i k * x.p i k / net.nomaMtcdInterf x.p i k := by
      linarith [div_nonneg (mul_nonneg (net.gainMTCD_pos i k).le hp0) hI0.le]
    have hsinr_eq : 1 + net.gainMTCD i k * x.p i k / net.nomaMtcdInterf x.p i k =
        Real.exp (net.rateCoeff i k / t) := by
      have hlog_eq' : Real.log (1 + net.gainMTCD i k * x.p i k / net.nomaMtcdInterf x.p i k) =
          net.rateCoeff i k / t := by
        rw [← Real.log_div_log] at hlog_eq; rw [net.rateCoeff_def]
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
        field_simp [hlog2, net.B_pos.ne', ht.ne'] at hlog_eq ⊢; linarith
      rw [← hlog_eq', Real.exp_log hsinr_pos]
    have huk : u k = net.gainMTCD i k * x.p i k +
        ∑ l ∈ Finset.Ioi k, net.gainMTCD i l * x.p i l := by
      have hsplit : Finset.Ici k = insert k (Finset.Ioi k) := by
        ext l; simp only [Finset.mem_Ici, Finset.mem_insert, Finset.mem_Ioi, Fin.le_def,
          Fin.lt_def, Fin.ext_iff]; omega
      rw [show u k = ∑ l ∈ Finset.Ici k, net.gainMTCD i l * x.p i l from rfl,
        hsplit, Finset.sum_insert (by simp)]
    have hclear : net.nomaMtcdInterf x.p i k + net.gainMTCD i k * x.p i k =
        Real.exp (net.rateCoeff i k / t) * net.nomaMtcdInterf x.p i k :=
      (div_eq_iff hI0.ne').mp (by rw [add_div, div_self hI0.ne', hsinr_eq])
    have huk_rec : u k = Real.exp (net.rateCoeff i k / t) *
        (∑ l ∈ Finset.Ioi k, net.gainMTCD i l * x.p i l) + v k := by
      rw [nomaMtcdInterf_def] at hclear; dsimp [v]; linarith [huk, hclear]
    rw [Matrix.sub_mulVec, Pi.sub_apply, Matrix.one_mulVec, Matrix.mulVec, dotProduct]
    by_cases hk1 : k.1 + 1 < net.m i
    · let k₁ : Fin (net.m i) := ⟨k.1 + 1, hk1⟩
      have hWsum : ∑ col : Fin (net.m i), net.nomaSicMatrix i t k col * u col =
          Real.exp (net.rateCoeff i k / t) * u k₁ := by
        rw [Finset.sum_eq_single k₁]
        · simp [nomaSicMatrix_apply, k₁]
        · intro col _ hne
          simp [nomaSicMatrix_apply, show col.1 ≠ k.1 + 1 from fun h ↦ hne (Fin.ext h)]
        · intro hnot; exact False.elim (hnot (Finset.mem_univ k₁))
      have hIci_eq : Finset.Ici k₁ = Finset.Ioi k := by
        ext l; simp only [Finset.mem_Ici, Finset.mem_Ioi, Fin.le_def, Fin.lt_def, k₁]; omega
      rw [hWsum, show u k₁ = ∑ l ∈ Finset.Ioi k, net.gainMTCD i l * x.p i l from
        by dsimp [u]; rw [hIci_eq]]
      linarith [huk_rec]
    · have hIoi_empty : Finset.Ioi k = ∅ := by
        ext l; simp only [Finset.mem_Ioi, Fin.lt_def, Finset.notMem_empty, iff_false]; omega
      have hWsum : ∑ col : Fin (net.m i), net.nomaSicMatrix i t k col * u col = 0 :=
        Finset.sum_eq_zero fun col _ ↦ by
          simp [nomaSicMatrix_apply, show col.1 ≠ k.1 + 1 by omega]
      rw [hWsum, sub_zero, huk_rec, hIoi_empty, Finset.sum_empty, mul_zero, zero_add]
  let S : Matrix (Fin (net.m i)) (Fin (net.m i)) ℝ :=
    1 + ∑ l ∈ Finset.Ico 1 (net.m i), (net.nomaSicMatrix i t) ^ l
  have hu_sol : u = S *ᵥ v := by
    have hmul : S *ᵥ ((1 - net.nomaSicMatrix i t) *ᵥ u) = S *ᵥ v := congrArg (S *ᵥ ·) hu_eq
    rwa [Matrix.mulVec_mulVec, geomSum_mul_one_sub_nomaSicMatrix, Matrix.one_mulVec] at hmul
  have hS_apply : ∀ row col : Fin (net.m i),
      S row col = if row ≤ col then
        Real.exp ((∑ s ∈ Finset.Ico row col, net.rateCoeff i s) / t) else 0 := by
    intro row col
    simp only [S, Matrix.add_apply, Matrix.sum_apply, Matrix.one_apply]
    by_cases hrc : row = col
    · subst hrc
      have h0 : ∑ l ∈ Finset.Ico 1 (net.m i), ((net.nomaSicMatrix i t) ^ l) row row = 0 :=
        Finset.sum_eq_zero fun l hl ↦ by
          rw [nomaSicMatrix_pow_apply]
          have := (Finset.mem_Ico.mp hl).1; split_ifs with h <;> [omega; rfl]
      simp [h0]
    · simp only [hrc, ↓reduceIte, zero_add]
      by_cases hle : row ≤ col
      · simp only [hle, ↓reduceIte]
        let d : ℕ := col.1 - row.1
        have hd_mem : d ∈ Finset.Ico 1 (net.m i) := by
          rw [Finset.mem_Ico]; have hlt : row < col := lt_of_le_of_ne hle hrc; omega
        rw [Finset.sum_eq_single d]
        · rw [nomaSicMatrix_pow_apply]; split_ifs with h <;> [rfl; omega]
        · intro l _ hl_ne
          rw [nomaSicMatrix_pow_apply]
          split_ifs with h <;> [exact False.elim (hl_ne (by omega)); rfl]
        · intro hnot; exact False.elim (hnot hd_mem)
      · simp only [hle, ↓reduceIte]
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        rw [nomaSicMatrix_pow_apply]
        split_ifs with heq <;> [exact False.elim (hle (by omega)); rfl]
  have hu_val : ∀ row : Fin (net.m i), u row = ∑ l ∈ Finset.Ici row,
      v l * Real.exp ((∑ s ∈ Finset.Ico row l, net.rateCoeff i s) / t) := fun row ↦ by
    rw [hu_sol, Matrix.mulVec, dotProduct]
    have hsplit : ∀ col : Fin (net.m i), S row col * v col = if row ≤ col then
        v col * Real.exp ((∑ s ∈ Finset.Ico row col, net.rateCoeff i s) / t) else 0 :=
      fun col ↦ by rw [hS_apply]; split_ifs <;> ring
    simp_rw [hsplit, ← Finset.sum_filter]
    refine Finset.sum_congr (by ext l; simp) fun _ _ ↦ rfl
  have hg_pos := net.gainMTCD_pos i j
  rw [← mul_right_inj' hg_pos.ne']
  by_cases hj1 : j.1 + 1 < net.m i
  · let j₁ : Fin (net.m i) := ⟨j.1 + 1, hj1⟩
    have hIci_split : Finset.Ici j = insert j (Finset.Ici j₁) := by
      ext l; simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff, j₁]; omega
    have hIci_eq : Finset.Ici j₁ = Finset.Ioi j := by
      ext l; simp only [Finset.mem_Ici, Finset.mem_Ioi, Fin.le_def, Fin.lt_def, j₁]; omega
    have hu_diff : net.gainMTCD i j * x.p i j = u j - u j₁ := by
      dsimp [u]; rw [hIci_split, Finset.sum_insert (by simp [Fin.le_def, j₁])]; ring
    rw [hu_diff, hu_val j, hu_val j₁, hIci_split,
      Finset.sum_insert (by simp [Fin.le_def, j₁]), hIci_eq]
    have hhead : v j * Real.exp ((∑ s ∈ Finset.Ico j j, net.rateCoeff i s) / t) =
        net.gainMTCD i j * ((net.σSq / net.gainMTCD i j) *
          (Real.exp (net.rateCoeff i j / t) - 1)) := by
      dsimp [v]; simp only [Finset.Ico_self, Finset.sum_empty, zero_div, Real.exp_zero, mul_one]
      field_simp [hg_pos.ne']
    have htail : ∀ l ∈ Finset.Ioi j,
        v l * Real.exp ((∑ s ∈ Finset.Ico j l, net.rateCoeff i s) / t) -
            v l * Real.exp ((∑ s ∈ Finset.Ico j₁ l, net.rateCoeff i s) / t) =
          net.gainMTCD i j * ((net.σSq / net.gainMTCD i j) *
            (Real.exp (net.rateCoeff i l / t) - 1) * (Real.exp (net.rateCoeff i j / t) - 1) *
            Real.exp (net.tailRateCoeff i j l / t)) := fun l hl ↦ by
      have hjl : j < l := Finset.mem_Ioi.mp hl
      have hIco_split : Finset.Ico j l = insert j (Finset.Ioo j l) := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioo]
        exact ⟨fun ⟨h1, h2⟩ ↦ h1.eq_or_lt.elim (fun e ↦ Or.inl e.symm) fun lt ↦ Or.inr ⟨lt, h2⟩,
          fun h ↦ h.elim (fun e ↦ ⟨e.ge, e.symm ▸ hjl⟩) fun ⟨h1, h2⟩ ↦ ⟨h1.le, h2⟩⟩
      have hIco_j1 : Finset.Ico j₁ l = Finset.Ioo j l := by
        ext s; simp only [Finset.mem_Ico, Finset.mem_Ioo, Fin.le_def, Fin.lt_def, j₁]; omega
      rw [hIco_split, Finset.sum_insert (by simp), hIco_j1, add_div, Real.exp_add,
        tailRateCoeff_def]
      dsimp [v]; field_simp [hg_pos.ne']
    rw [nomaMtcdOptPower_def, mul_add, Finset.mul_sum, add_comm (∑ l ∈ Finset.Ioi j, _),
      add_sub_assoc, ← Finset.sum_sub_distrib, Finset.sum_congr rfl htail, hhead, add_comm]
  · have hIoi_empty : Finset.Ioi j = ∅ := by
      ext l; simp only [Finset.mem_Ioi, Fin.lt_def, Finset.notMem_empty, iff_false]; omega
    have hIci_single : Finset.Ici j = {j} := by
      ext l; simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]; omega
    have hu_eq_j : net.gainMTCD i j * x.p i j = u j := by
      dsimp [u]; rw [hIci_single, Finset.sum_singleton]
    rw [hu_eq_j, hu_val j, hIci_single, Finset.sum_singleton, nomaMtcdOptPower_def,
      hIoi_empty, Finset.sum_empty, zero_add]
    dsimp [v]; simp only [Finset.Ico_self, Finset.sum_empty, zero_div, Real.exp_zero, mul_one]
    field_simp [hg_pos.ne']; rfl

/-- Positivity of `nomaMtcdOptPower i j t` for `0 < t`. -/
theorem nomaMtcdOptPower_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    {t : ℝ} (ht : 0 < t) : 0 < net.nomaMtcdOptPower i j t := by
  rw [nomaMtcdOptPower_eq_telescoping]
  exact mul_pos (mul_pos (div_pos net.σSq_pos (net.gainMTCD_pos i j))
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos (net.rateCoeff_pos i j) ht))))
    (Real.exp_pos _)

/-- Nonnegativity of `nomaMtcdOptPower i j t` for positive slot duration `0 < t`. -/
theorem nomaMtcdOptPower_nonneg (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    {t : ℝ} (ht : 0 < t) : 0 ≤ net.nomaMtcdOptPower i j t :=
  (net.nomaMtcdOptPower_pos i j ht).le

/-- Optimal MTCD power `nomaMtcdOptPower i j` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_nomaMtcdOptPower (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    StrictAntiOn (net.nomaMtcdOptPower i j) (Ioi 0) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  rw [nomaMtcdOptPower_eq_telescoping, nomaMtcdOptPower_eq_telescoping]
  have hc_pos := div_pos net.σSq_pos (net.gainMTCD_pos i j)
  have ha_pos := net.rateCoeff_pos i j
  have hs_nonneg : 0 ≤ ∑ l ∈ Finset.Ioi j, net.rateCoeff i l :=
    Finset.sum_nonneg fun l _ ↦ (net.rateCoeff_pos i l).le
  have hsub_lt : Real.exp (net.rateCoeff i j / t₂) - 1 < Real.exp (net.rateCoeff i j / t₁) - 1 :=
    sub_lt_sub_right (Real.exp_lt_exp.mpr (div_lt_div_of_pos_left ha_pos ht₁ hlt)) 1
  have htail_le : Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t₂) ≤
      Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t₁) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_left hs_nonneg ht₁ hlt.le)
  exact (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hsub_lt hc_pos)
    (Real.exp_pos ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t₂))).trans_le
    (mul_le_mul_of_nonneg_left htail_le
      (mul_pos hc_pos (sub_pos.mpr (Real.one_lt_exp_iff.mpr (div_pos ha_pos ht₁)))).le)

/-- Substituting `p i j = nomaMtcdOptPower i j t` at positive `x.tMTCD i = t` satisfies every
MTCD's rate requirement with equality `nomaMtcdRate x i j = D i j`. -/
theorem nomaMtcdRate_of_optPower (net : NetworkModel) {x : NomaPlan net} (i : net.MTCG)
    {t : ℝ} (ht : 0 < t) (ht_eq : x.tMTCD i = t)
    (hp_eq : ∀ j, x.p i j = net.nomaMtcdOptPower i j t) (j : Fin (net.m i)) :
    net.nomaMtcdRate x i j = net.D i j := by
  have htel : ∀ d u : ℕ, u + d = net.m i →
      (∑ l ∈ Finset.univ.filter (fun l : Fin (net.m i) ↦ u ≤ l.1),
          (Real.exp (net.rateCoeff i l / t) - 1) *
            Real.exp ((∑ s ∈ Finset.Ioi l, net.rateCoeff i s) / t)) + 1 =
        Real.exp ((∑ s ∈ Finset.univ.filter (fun s : Fin (net.m i) ↦ u ≤ s.1),
          net.rateCoeff i s) / t) := by
    intro d; induction d with
    | zero =>
      intro u hu
      have hemp : Finset.univ.filter (fun l : Fin (net.m i) ↦ u ≤ l.1) = ∅ := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]; omega
      rw [hemp]; simp
    | succ d ih =>
      intro u hu
      let l₀ : Fin (net.m i) := ⟨u, by omega⟩
      have hsplit : Finset.univ.filter (fun l : Fin (net.m i) ↦ u ≤ l.1) =
          insert l₀ (Finset.univ.filter (fun l : Fin (net.m i) ↦ u + 1 ≤ l.1)) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.ext_iff, l₀]; omega
      have hIoi : Finset.Ioi l₀ = Finset.univ.filter (fun l : Fin (net.m i) ↦ u + 1 ≤ l.1) := by
        ext s; simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and,
          Fin.lt_def, l₀]; omega
      rw [hsplit, Finset.sum_insert (by simp [l₀]), Finset.sum_insert (by simp [l₀]), hIoi,
        add_assoc, ih (u + 1) (by omega), ← add_one_mul, sub_add_cancel, ← Real.exp_add,
        ← add_div]
  have hfull := htel (net.m i - (j.1 + 1)) (j.1 + 1) (by omega)
  have hIoi_filt : Finset.univ.filter (fun l : Fin (net.m i) ↦ j.1 + 1 ≤ l.1) = Finset.Ioi j := by
    ext l; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ioi, Fin.lt_def]
    omega
  rw [hIoi_filt] at hfull
  have hI_eq : net.nomaMtcdInterf x.p i j =
      net.σSq * Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) := by
    rw [nomaMtcdInterf_def]
    have hterm : ∀ l ∈ Finset.Ioi j, net.gainMTCD i l * x.p i l =
        net.σSq * ((Real.exp (net.rateCoeff i l / t) - 1) *
          Real.exp ((∑ s ∈ Finset.Ioi l, net.rateCoeff i s) / t)) := fun l _ ↦ by
      rw [hp_eq l, nomaMtcdOptPower_eq_telescoping]; field_simp [(net.gainMTCD_pos i l).ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    calc
      _ = net.σSq * ((∑ l ∈ Finset.Ioi j, (Real.exp (net.rateCoeff i l / t) - 1) *
            Real.exp ((∑ s ∈ Finset.Ioi l, net.rateCoeff i s) / t)) + 1) := by ring
      _ = _ := by rw [hfull]
  have hnum : net.gainMTCD i j * x.p i j =
      net.σSq * (Real.exp (net.rateCoeff i j / t) - 1) *
        Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) := by
    rw [hp_eq j, nomaMtcdOptPower_eq_telescoping]; field_simp [(net.gainMTCD_pos i j).ne']
  have hsinr : 1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j =
      Real.exp (net.rateCoeff i j / t) := by
    rw [hnum, hI_eq]; field_simp [net.σSq_pos.ne', Real.exp_ne_zero _]; ring
  rw [nomaMtcdRate_def, ht_eq, hsinr, logb_two_exp_rateCoeff_div net i j ht]

/-! ### 4. Theorem 1 and Appendix B: Perspective Convexity and Optimal Time `T_{ij}^*` -/

private noncomputable def kernelF (a c b x : ℝ) : ℝ :=
  (Real.exp (a * x) - 1) * (Real.exp (c * x) - 1) * Real.exp (b * x)

private noncomputable def kernelG (a x : ℝ) : ℝ :=
  Real.exp (a * x) - 1

private lemma hasDerivAt_exp_const_mul (α x : ℝ) :
    HasDerivAt (fun y ↦ Real.exp (α * y)) (α * Real.exp (α * x)) x := by
  have hlin : HasDerivAt (fun y ↦ α * y) α x := by simpa using (hasDerivAt_id' x).const_mul α
  simpa [mul_comm] using hlin.exp

private lemma strictConvexOn_kernelF {a c b : ℝ} (ha : 0 < a) (hc : 0 < c) (hb : 0 ≤ b) :
    StrictConvexOn ℝ (Ici 0) (kernelF a c b) := by
  let f' : ℝ → ℝ := fun x ↦
    (a + c + b) * Real.exp ((a + c + b) * x) - (a + b) * Real.exp ((a + b) * x) -
      (c + b) * Real.exp ((c + b) * x) + b * Real.exp (b * x)
  have hf_exp : kernelF a c b = fun x ↦
      Real.exp ((a + c + b) * x) - Real.exp ((a + b) * x) -
        Real.exp ((c + b) * x) + Real.exp (b * x) := by
    ext x
    have hre (u v : ℝ) : Real.exp (u * x) * Real.exp (v * x) = Real.exp ((u + v) * x) := by
      rw [← Real.exp_add, add_mul]
    dsimp [kernelF]; simp only [sub_mul, mul_sub, one_mul, mul_one, hre]; ring_nf
  have hf'_deriv : ∀ x, HasDerivAt (kernelF a c b) (f' x) x := fun x ↦ by
    rw [hf_exp]
    exact (((hasDerivAt_exp_const_mul (a + c + b) x).sub
      (hasDerivAt_exp_const_mul (a + b) x)).sub
      (hasDerivAt_exp_const_mul (c + b) x)).add (hasDerivAt_exp_const_mul b x)
  have hderiv_eq : deriv (kernelF a c b) = f' := funext fun x ↦ (hf'_deriv x).deriv
  have hf_cont : ContinuousOn (kernelF a c b) (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hf'_deriv x).continuousAt).continuousOn
  refine strictConvexOn_of_deriv2_pos' (convex_Ici 0) hf_cont fun x hx ↦ ?_
  change 0 < deriv (deriv (kernelF a c b)) x
  rw [hderiv_eq]
  let f'' : ℝ → ℝ := fun y ↦
    (a + c + b) ^ 2 * Real.exp ((a + c + b) * y) - (a + b) ^ 2 * Real.exp ((a + b) * y) -
      (c + b) ^ 2 * Real.exp ((c + b) * y) + b ^ 2 * Real.exp (b * y)
  have hf''_deriv : HasDerivAt f' (f'' x) x := by
    dsimp [f', f'']
    have h1 := ((hasDerivAt_exp_const_mul (a + c + b) x).const_mul (a + c + b)).sub
      ((hasDerivAt_exp_const_mul (a + b) x).const_mul (a + b))
    have h2 := h1.sub ((hasDerivAt_exp_const_mul (c + b) x).const_mul (c + b))
    have h3 := h2.add ((hasDerivAt_exp_const_mul b x).const_mul b)
    convert h3 using 1; ring
  rw [hf''_deriv.deriv]
  have hre (u v : ℝ) : Real.exp (u * x) * Real.exp (v * x) = Real.exp ((u + v) * x) := by
    rw [← Real.exp_add, add_mul]
  have hfact : f'' x =
      (a ^ 2 + 2 * a * b) * (Real.exp (c * x) - 1) * Real.exp ((a + b) * x) +
      2 * a * c * Real.exp ((a + c + b) * x) +
      (c ^ 2 + 2 * c * b) * (Real.exp (a * x) - 1) * Real.exp ((c + b) * x) +
      b ^ 2 * (Real.exp (a * x) - 1) * (Real.exp (c * x) - 1) * Real.exp (b * x) := by
    dsimp [f'']; simp only [sub_mul, mul_sub, mul_one, mul_assoc, hre]; ring_nf
  rw [hfact]
  have ha1 : 0 ≤ Real.exp (a * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha.le hx))
  have hc1 : 0 ≤ Real.exp (c * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc.le hx))
  positivity

private lemma strictConvexOn_kernelG {a : ℝ} (ha : 0 < a) :
    StrictConvexOn ℝ (Ici 0) (kernelG a) := by
  have hg_deriv : ∀ x, HasDerivAt (kernelG a) (a * Real.exp (a * x)) x := fun x ↦ by
    change HasDerivAt (fun y ↦ Real.exp (a * y) - 1) (a * Real.exp (a * x)) x
    exact (hasDerivAt_exp_const_mul a x).sub_const 1
  have hderiv_eq : deriv (kernelG a) = fun x ↦ a * Real.exp (a * x) :=
    funext fun x ↦ (hg_deriv x).deriv
  have hg_cont : ContinuousOn (kernelG a) (Ici 0) :=
    (continuous_iff_continuousAt.mpr fun x ↦ (hg_deriv x).continuousAt).continuousOn
  refine strictConvexOn_of_deriv2_pos' (convex_Ici 0) hg_cont fun x _ ↦ ?_
  change 0 < deriv (deriv (kernelG a)) x
  rw [hderiv_eq, ((hasDerivAt_exp_const_mul a x).const_mul a).deriv]; positivity

private lemma strictConvexOn_realPerspective_one {f : ℝ → ℝ} (hf : StrictConvexOn ℝ (Ici 0) f) :
    StrictConvexOn ℝ (Ioi 0) (fun t ↦ TauCeti.realPerspective f (1, t)) := by
  refine ⟨convex_Ioi 0, fun t₁ ht₁ t₂ ht₂ hne a b ha hb hab ↦ ?_⟩
  have hp₁ : (1, t₁) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ)} :=
    ⟨ht₁, by simp [(inv_pos.mpr ht₁).le]⟩
  have hp₂ : (1, t₂) ∈ {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici (0 : ℝ)} :=
    ⟨ht₂, by simp [(inv_pos.mpr ht₂).le]⟩
  have hinv_ne : t₁⁻¹ • (1 : ℝ) ≠ t₂⁻¹ • (1 : ℝ) := by
    simp only [smul_eq_mul, mul_one, ne_eq, inv_inj]; exact hne
  have hconv := TauCeti.strictConvex_realPerspective_of_ne hf hp₁ hp₂ hinv_ne ha hb hab
  have hcomb : a • ((1 : ℝ), t₁) + b • ((1 : ℝ), t₂) = (1, a * t₁ + b * t₂) := by
    ext <;> simp [hab]
  rw [hcomb] at hconv; simpa [smul_eq_mul] using hconv

private lemma strictConvexOn_add_convexOn {s : Set ℝ} {f g : ℝ → ℝ}
    (hf : StrictConvexOn ℝ s f) (hg : ConvexOn ℝ s g) :
    StrictConvexOn ℝ s (fun x ↦ f x + g x) := by
  refine ⟨hf.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have h1 := hf.2 hx hy hne ha hb hab; have h2 := hg.2 hx hy ha.le hb.le hab
  simp only [smul_eq_mul] at h1 h2 ⊢; linarith

private lemma strictConvexOn_smul {s : Set ℝ} {f : ℝ → ℝ} {c : ℝ}
    (hf : StrictConvexOn ℝ s f) (hc : 0 < c) :
    StrictConvexOn ℝ s (fun x ↦ c * f x) := by
  refine ⟨hf.1, fun x hx y hy hne a b ha hb hab ↦ ?_⟩
  have h1 := mul_lt_mul_of_pos_left (hf.2 hx hy hne ha hb hab) hc
  simp only [smul_eq_mul] at h1 ⊢; linarith

private lemma convexOn_finset_sum {ι : Type*} {s : Set ℝ} {I : Finset ι}
    {f : ι → ℝ → ℝ} (hs : Convex ℝ s) (hf : ∀ i ∈ I, ConvexOn ℝ s (f i)) :
    ConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction I using Finset.induction with
  | empty => simpa using convexOn_const 0 hs
  | @insert k J hk ih =>
    exact ((hf k (Finset.mem_insert_self k J)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))).congr
      fun x _ ↦ by rw [Pi.add_apply, Finset.sum_insert hk]

private lemma strictConvexOn_finset_sum_of_nonempty {ι : Type*} {s : Set ℝ} {I : Finset ι}
    (hI : I.Nonempty) {f : ι → ℝ → ℝ} (hf : ∀ i ∈ I, StrictConvexOn ℝ s (f i)) :
    StrictConvexOn ℝ s (fun x ↦ ∑ i ∈ I, f i x) := by
  classical
  induction hI using Finset.Nonempty.cons_induction with
  | singleton k => simpa using hf k (Finset.mem_singleton_self k)
  | cons k J hk hJ ih =>
    exact (strictConvexOn_add_convexOn (hf k (Finset.mem_cons_self k J))
      (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)).convexOn).congr
      fun x _ ↦ by rw [Finset.sum_cons]

private lemma nomaMtcdOptEnergy_eq_persp (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {t : ℝ} (ht : 0 < t) :
    net.nomaMtcdOptEnergy i j t =
      (∑ l ∈ Finset.Ioi j, (net.σSq / (net.η * net.gainMTCD i j)) *
        TauCeti.realPerspective
          (kernelF (net.rateCoeff i l) (net.rateCoeff i j) (net.tailRateCoeff i j l)) (1, t)) +
      (net.σSq / (net.η * net.gainMTCD i j)) *
        TauCeti.realPerspective (kernelG (net.rateCoeff i j)) (1, t) +
      t * net.PC := by
  rw [nomaMtcdOptEnergy_def, nomaMtcdOptPower_def]
  have hpersp : ∀ g : ℝ → ℝ, TauCeti.realPerspective g (1, t) = t * g (t⁻¹) := fun g ↦ by
    rw [TauCeti.realPerspective_of_pos g (p := (1, t)) ht]; simp [smul_eq_mul]
  simp_rw [hpersp]
  have hterm : ∀ l ∈ Finset.Ioi j,
      t * (((net.σSq / net.gainMTCD i j) * (Real.exp (net.rateCoeff i l / t) - 1) *
          (Real.exp (net.rateCoeff i j / t) - 1) * Real.exp (net.tailRateCoeff i j l / t)) /
          net.η) =
        (net.σSq / (net.η * net.gainMTCD i j)) *
          (t * kernelF (net.rateCoeff i l) (net.rateCoeff i j) (net.tailRateCoeff i j l)
            (t⁻¹)) := fun l _ ↦ by
    dsimp [kernelF]; simp only [← div_eq_mul_inv]; ring
  rw [add_div, mul_add, mul_add, Finset.sum_div, Finset.mul_sum, Finset.sum_congr rfl hterm]
  dsimp [kernelG]; simp only [← div_eq_mul_inv]; ring

/-- Optimal MTCD energy `nomaMtcdOptEnergy i j` is strictly convex on `(0, ∞)`
(via `TauCeti.strictConvex_realPerspective_of_ne`). -/
theorem strictConvexOn_nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) :
    StrictConvexOn ℝ (Ioi 0) (net.nomaMtcdOptEnergy i j) := by
  let c : ℝ := net.σSq / (net.η * net.gainMTCD i j)
  have hc_pos : 0 < c := div_pos net.σSq_pos (mul_pos net.η_pos (net.gainMTCD_pos i j))
  have hF_sum : ConvexOn ℝ (Ioi 0) (fun t ↦ ∑ l ∈ Finset.Ioi j, c * TauCeti.realPerspective
      (kernelF (net.rateCoeff i l) (net.rateCoeff i j) (net.tailRateCoeff i j l)) (1, t)) :=
    convexOn_finset_sum (convex_Ioi 0) fun l _ ↦
      (strictConvexOn_realPerspective_one (strictConvexOn_kernelF (net.rateCoeff_pos i l)
        (net.rateCoeff_pos i j) (net.tailRateCoeff_nonneg i j l))).convexOn.smul hc_pos.le
  have hG := strictConvexOn_smul
    (strictConvexOn_realPerspective_one (strictConvexOn_kernelG (net.rateCoeff_pos i j))) hc_pos
  have hlin : ConvexOn ℝ (Ioi 0) (fun t ↦ t * net.PC) :=
    ((convexOn_id (convex_Ioi 0)).smul net.PC_nonneg).congr
      fun t _ ↦ by simp [smul_eq_mul, mul_comm]
  have h1 := (strictConvexOn_add_convexOn hG hF_sum).congr fun _ _ ↦ add_comm _ _
  exact (strictConvexOn_add_convexOn h1 hlin).congr fun t ht ↦
    (nomaMtcdOptEnergy_eq_persp net i j ht).symm

/-- Optimal MTCD energy `nomaMtcdOptEnergy i j` is convex on `(0, ∞)`. -/
theorem convexOn_nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    ConvexOn ℝ (Ioi 0) (net.nomaMtcdOptEnergy i j) :=
  (net.strictConvexOn_nomaMtcdOptEnergy i j).convexOn

private lemma nomaMtcdOptEnergy_eq_closed (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) :
    net.nomaMtcdOptEnergy i j t =
      (net.σSq / (net.η * net.gainMTCD i j)) *
        (t * (Real.exp ((net.rateCoeff i j + ∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) - 1) -
          t * (Real.exp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) - 1)) +
        net.PC * t := by
  rw [nomaMtcdOptEnergy_def, nomaMtcdOptPower_eq_telescoping, add_div, Real.exp_add]; ring

private noncomputable def phiExp (u : ℝ) : ℝ := Real.exp u * (1 - u)

private lemma hasDerivAt_phiExp (u : ℝ) : HasDerivAt phiExp (-u * Real.exp u) u := by
  change HasDerivAt (fun x ↦ Real.exp x * (1 - x)) (-u * Real.exp u) u
  have h1 := (Real.hasDerivAt_exp u).fun_mul
    ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u))
  convert h1 using 1; ring

private lemma strictAntiOn_phiExp : StrictAntiOn phiExp (Ici 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 0)
    (continuous_iff_continuousAt.mpr fun u ↦ (hasDerivAt_phiExp u).continuousAt).continuousOn
    fun u hu ↦ ?_
  rw [interior_Ici] at hu; rw [(hasDerivAt_phiExp u).deriv]
  exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr hu) (Real.exp_pos u)

private lemma hasDerivAt_t_mul_exp_div_sub_one (α : ℝ) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (fun y ↦ y * (Real.exp (α / y) - 1)) (phiExp (α / t) - 1) t := by
  have hdiv : HasDerivAt (fun y ↦ α / y) (-α / t ^ 2) t := by
    simpa [neg_div] using (hasDerivAt_const t α).fun_div (hasDerivAt_id' t) ht
  have hprod := (hasDerivAt_id' t).fun_mul ((hdiv.exp).sub_const 1)
  convert hprod using 1; dsimp [phiExp]; field_simp [ht]; ring

private lemma hasDerivAt_nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt (net.nomaMtcdOptEnergy i j)
      ((net.σSq / (net.η * net.gainMTCD i j)) *
          (phiExp ((net.rateCoeff i j + ∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) -
            phiExp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t)) + net.PC) t := by
  rw [funext (nomaMtcdOptEnergy_eq_closed net i j)]
  have h1 := hasDerivAt_t_mul_exp_div_sub_one
    (net.rateCoeff i j + ∑ l ∈ Finset.Ioi j, net.rateCoeff i l) ht
  have h2 := hasDerivAt_t_mul_exp_div_sub_one (∑ l ∈ Finset.Ioi j, net.rateCoeff i l) ht
  have h3 := ((h1.fun_sub h2).const_mul (net.σSq / (net.η * net.gainMTCD i j))).fun_add
    ((hasDerivAt_id' t).const_mul net.PC)
  convert h3 using 1; ring

/-- Differentiability of `nomaMtcdOptEnergy i j` at every positive `t > 0`. -/
theorem differentiableAt_nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {t : ℝ} (ht : 0 < t) :
    DifferentiableAt ℝ (net.nomaMtcdOptEnergy i j) t :=
  (hasDerivAt_nomaMtcdOptEnergy net i j ht.ne').differentiableAt

private lemma deriv_nomaMtcdOptEnergy_of_pos (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) {t : ℝ} (ht : 0 < t) :
    deriv (net.nomaMtcdOptEnergy i j) t =
      (net.σSq / (net.η * net.gainMTCD i j)) *
          (phiExp ((net.rateCoeff i j + ∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) -
            phiExp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t)) + net.PC :=
  (hasDerivAt_nomaMtcdOptEnergy net i j ht.ne').deriv

/-- When `net.PC = 0`, `nomaMtcdOptEnergy i j` is strictly decreasing on `(0, ∞)`. -/
theorem strictAntiOn_nomaMtcdOptEnergy_of_PC_zero (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : net.PC = 0) :
    StrictAntiOn (net.nomaMtcdOptEnergy i j) (Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun t ht ↦ (net.differentiableAt_nomaMtcdOptEnergy i j ht).continuousAt.continuousWithinAt)
    fun t ht ↦ ?_
  rw [interior_Ioi] at ht; rw [deriv_nomaMtcdOptEnergy_of_pos net i j ht, hPC, add_zero]
  have hc := div_pos net.σSq_pos (mul_pos net.η_pos (net.gainMTCD_pos i j))
  have hs : 0 ≤ ∑ l ∈ Finset.Ioi j, net.rateCoeff i l :=
    Finset.sum_nonneg fun l _ ↦ (net.rateCoeff_pos i l).le
  have hlt := div_lt_div_of_pos_right
    (lt_add_of_pos_left (∑ l ∈ Finset.Ioi j, net.rateCoeff i l) (net.rateCoeff_pos i j)) ht
  exact mul_neg_of_pos_of_neg hc (sub_neg.mpr (strictAntiOn_phiExp (div_nonneg hs ht.le)
    (div_nonneg (add_nonneg (net.rateCoeff_pos i j).le hs) ht.le) hlt))

private lemma tendsto_phi_diff_nhdsGT_zero {a s : ℝ} (ha : 0 < a) (hs : 0 ≤ s) :
    Tendsto (fun t : ℝ ↦ phiExp ((a + s) / t) - phiExp (s / t)) (𝓝[>] 0) atBot := by
  have has : 0 < a + s := by linarith
  have hfact : ∀ x : ℝ, phiExp ((a + s) * x) - phiExp (s * x) = Real.exp ((a + s) * x) *
      (1 - (a + s) * x - Real.exp (-a * x) + s * (x * Real.exp (-a * x))) := fun x ↦ by
    dsimp [phiExp]
    have h1 : Real.exp ((a + s) * x) * Real.exp (-a * x) = Real.exp (s * x) := by
      rw [← Real.exp_add]; ring_nf
    calc
      _ = Real.exp ((a + s) * x) * (1 - (a + s) * x) -
            (Real.exp ((a + s) * x) * Real.exp (-a * x)) * (1 - s * x) := by rw [h1]
      _ = _ := by ring
  have hlim_x : Tendsto (fun x : ℝ ↦ phiExp ((a + s) * x) - phiExp (s * x)) atTop atBot := by
    simp_rw [hfact]
    have hexp := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop has)
    have hlin : Tendsto (fun x : ℝ ↦ 1 - (a + s) * x) atTop atBot :=
      ((tendsto_const_nhds (x := (1 : ℝ))).add_atBot
        (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop has))).congr
        fun x ↦ by simp only [Function.comp_apply, id_eq]; ring
    have hexp_neg : Tendsto (fun x : ℝ ↦ Real.exp (-a * x)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop ha))
        |>.congr fun x ↦ by simp [neg_mul])
    have hxexp : Tendsto (fun x : ℝ ↦ x * Real.exp (-a * x)) atTop (𝓝 0) := by
      refine (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 a ha).congr' ?_
      filter_upwards [eventually_ge_atTop 0] with x _; simp [Real.rpow_one]
    have hfac : Tendsto (fun x : ℝ ↦
        1 - (a + s) * x - Real.exp (-a * x) + s * (x * Real.exp (-a * x))) atTop atBot := by
      simpa [sub_eq_add_neg, add_assoc] using
        hlin.atBot_add (hexp_neg.neg.add (tendsto_const_nhds.mul hxexp))
    exact hexp.atTop_mul_atBot₀ hfac
  exact (hlim_x.comp tendsto_inv_nhdsGT_zero).congr fun t ↦ by
    simp only [Function.comp_apply, ← div_eq_mul_inv]

private lemma tendsto_deriv_nomaMtcdOptEnergy_nhdsGT_zero (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) :
    Tendsto (deriv (net.nomaMtcdOptEnergy i j)) (𝓝[>] 0) atBot := by
  have hc := div_pos net.σSq_pos (mul_pos net.η_pos (net.gainMTCD_pos i j))
  have hs : 0 ≤ ∑ l ∈ Finset.Ioi j, net.rateCoeff i l :=
    Finset.sum_nonneg fun l _ ↦ (net.rateCoeff_pos i l).le
  have h1 : Tendsto (fun t : ℝ ↦ (net.σSq / (net.η * net.gainMTCD i j)) *
      (phiExp ((net.rateCoeff i j + ∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) -
        phiExp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t))) (𝓝[>] 0) atBot :=
    (tendsto_phi_diff_nhdsGT_zero (net.rateCoeff_pos i j) hs).const_mul_atBot hc
  refine (h1.atBot_add (tendsto_const_nhds (x := net.PC))).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (deriv_nomaMtcdOptEnergy_of_pos net i j ht).symm

private lemma tendsto_deriv_nomaMtcdOptEnergy_atTop (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) :
    Tendsto (deriv (net.nomaMtcdOptEnergy i j)) atTop (𝓝 net.PC) := by
  let a := net.rateCoeff i j
  let s := ∑ l ∈ Finset.Ioi j, net.rateCoeff i l
  have hphi_cont : Continuous phiExp :=
    Real.continuous_exp.mul (continuous_const.sub continuous_id)
  have h0 : phiExp 0 = 1 := by simp [phiExp]
  have h1 : Tendsto (fun t : ℝ ↦ phiExp ((a + s) / t)) atTop (𝓝 1) := by
    rw [← h0]; exact hphi_cont.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := a + s)).div_atTop tendsto_id)
  have h2 : Tendsto (fun t : ℝ ↦ phiExp (s / t)) atTop (𝓝 1) := by
    rw [← h0]; exact hphi_cont.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := s)).div_atTop tendsto_id)
  have hlim : Tendsto (fun t : ℝ ↦
      (net.σSq / (net.η * net.gainMTCD i j)) *
        (phiExp ((a + s) / t) - phiExp (s / t)) + net.PC) atTop (𝓝 net.PC) := by
    simpa using (tendsto_const_nhds.mul (h1.sub h2)).add tendsto_const_nhds
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  exact (deriv_nomaMtcdOptEnergy_of_pos net i j ht).symm

private lemma continuousOn_deriv_nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) :
    ContinuousOn (deriv (net.nomaMtcdOptEnergy i j)) (Ioi 0) := by
  have hphi_cont : Continuous phiExp :=
    Real.continuous_exp.mul (continuous_const.sub continuous_id)
  have hcont : ContinuousOn (fun t : ℝ ↦
      (net.σSq / (net.η * net.gainMTCD i j)) *
        (phiExp ((net.rateCoeff i j + ∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t) -
          phiExp ((∑ l ∈ Finset.Ioi j, net.rateCoeff i l) / t)) + net.PC) (Ioi 0) := by
    refine ContinuousOn.add (ContinuousOn.mul continuousOn_const ?_) continuousOn_const
    exact (hphi_cont.comp_continuousOn (continuousOn_const.div continuousOn_id
      fun _ ht ↦ ne_of_gt ht)).sub
      (hphi_cont.comp_continuousOn (continuousOn_const.div continuousOn_id
        fun _ ht ↦ ne_of_gt ht))
  exact hcont.congr fun t ht ↦ deriv_nomaMtcdOptEnergy_of_pos net i j ht

private lemma existsUnique_root_of_strictConvex {E : ℝ → ℝ} {c : ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) E)
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ E t)
    (hcont : ContinuousOn (deriv E) (Ioi 0))
    (hbot : Tendsto (deriv E) (𝓝[>] 0) atBot)
    (htop : Tendsto (deriv E) atTop (𝓝 c)) (hc : 0 < c) :
    ∃! t : ℝ, 0 < t ∧ deriv E t = 0 := by
  have hneg : ∃ t₁ > 0, deriv E t₁ < 0 := by
    obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp
      (eventually_nhdsWithin_iff.mp (hbot.eventually (eventually_lt_atBot 0)))
    have hdist : dist (δ / 2) 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]; linarith
    exact ⟨δ / 2, half_pos hδ, h hdist (half_pos hδ)⟩
  obtain ⟨t₁, ht₁, hd₁⟩ := hneg
  obtain ⟨M, hM⟩ := eventually_atTop.mp (htop.eventually (Ioi_mem_nhds hc))
  let t₂ := max (t₁ + 1) M
  have ht₁₂ : t₁ < t₂ := lt_of_lt_of_le (lt_add_one t₁) (le_max_left _ _)
  have hsub : Icc t₁ t₂ ⊆ Ioi 0 := fun _ ht ↦ ht₁.trans_le ht.1
  obtain ⟨t₀, ht₀_mem, ht₀_eq⟩ :=
    intermediate_value_Icc ht₁₂.le (hcont.mono hsub) ⟨hd₁.le, (hM t₂ (le_max_right _ _)).le⟩
  refine ⟨t₀, ⟨hsub ht₀_mem, ht₀_eq⟩, fun t ⟨ht_pos, ht_eq⟩ ↦ ?_⟩
  have hmono := hconv.strictMonoOn_deriv hdiff
  rcases lt_trichotomy t t₀ with hlt | rfl | hgt
  · exact False.elim ((hmono ht_pos (hsub ht₀_mem) hlt).ne (ht_eq.trans ht₀_eq.symm))
  · rfl
  · exact False.elim ((hmono (hsub ht₀_mem) ht_pos hgt).ne (ht₀_eq.trans ht_eq.symm))

private lemma strictAntiOn_Ioc_of_root {E : ℝ → ℝ} {t₀ : ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) E)
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ E t)
    (ht₀ : 0 < t₀) (hd₀ : deriv E t₀ = 0) :
    StrictAntiOn E (Ioc 0 t₀) :=
  strictAntiOn_of_deriv_neg (convex_Ioc 0 t₀)
    (fun t ht ↦ (hdiff t ht.1).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ioc] at ht; linarith [hconv.strictMonoOn_deriv hdiff ht.1 ht₀ ht.2]

private lemma strictMonoOn_Ici_of_root {E : ℝ → ℝ} {t₀ : ℝ}
    (hconv : StrictConvexOn ℝ (Ioi 0) E)
    (hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ E t)
    (ht₀ : 0 < t₀) (hd₀ : deriv E t₀ = 0) :
    StrictMonoOn E (Ici t₀) :=
  strictMonoOn_of_deriv_pos (convex_Ici t₀)
    (fun t ht ↦ (hdiff t (ht₀.trans_le ht)).continuousAt.continuousWithinAt) fun t ht ↦ by
      rw [interior_Ici] at ht; linarith [hconv.strictMonoOn_deriv hdiff ht₀ (ht₀.trans ht) ht]

/-- When `0 < net.PC`, `deriv (net.nomaMtcdOptEnergy i j)` has a unique positive zero `T_{ij}^*`. -/
theorem existsUnique_deriv_nomaMtcdOptEnergy_eq_zero (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) :
    ∃! t : ℝ, 0 < t ∧ deriv (net.nomaMtcdOptEnergy i j) t = 0 :=
  existsUnique_root_of_strictConvex (net.strictConvexOn_nomaMtcdOptEnergy i j)
    (fun _ ht ↦ net.differentiableAt_nomaMtcdOptEnergy i j ht)
    (continuousOn_deriv_nomaMtcdOptEnergy net i j)
    (tendsto_deriv_nomaMtcdOptEnergy_nhdsGT_zero net i j)
    (tendsto_deriv_nomaMtcdOptEnergy_atTop net i j) hPC

/-- Optimal single-MTCD transmission time `T_{ij}^*` (`0` when `net.PC = 0`). -/
noncomputable def nomaMtcdOptTime (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) : ℝ :=
  if h : 0 < net.PC then
    Classical.choose (net.existsUnique_deriv_nomaMtcdOptEnergy_eq_zero i j h).exists
  else 0

lemma nomaMtcdOptTime_def (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaMtcdOptTime i j =
      if h : 0 < net.PC then
        Classical.choose (net.existsUnique_deriv_nomaMtcdOptEnergy_eq_zero i j h).exists
      else 0 := by rfl

/-- Positivity `0 < nomaMtcdOptTime i j` when `0 < net.PC`. -/
theorem nomaMtcdOptTime_pos (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    (hPC : 0 < net.PC) : 0 < net.nomaMtcdOptTime i j := by
  rw [nomaMtcdOptTime_def]; split_ifs
  exact (Classical.choose_spec
    (net.existsUnique_deriv_nomaMtcdOptEnergy_eq_zero i j hPC).exists).1

/-- Stationary-point equation `deriv (nomaMtcdOptEnergy i j) (nomaMtcdOptTime i j) = 0`. -/
theorem deriv_nomaMtcdOptEnergy_optTime (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    (hPC : 0 < net.PC) :
    deriv (net.nomaMtcdOptEnergy i j) (net.nomaMtcdOptTime i j) = 0 := by
  rw [nomaMtcdOptTime_def]; split_ifs
  exact (Classical.choose_spec
    (net.existsUnique_deriv_nomaMtcdOptEnergy_eq_zero i j hPC).exists).2

/-- Uniqueness characterization of `nomaMtcdOptTime i j` among positive slot durations. -/
theorem deriv_nomaMtcdOptEnergy_eq_zero_iff (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) {t : ℝ} (ht : 0 < t) :
    deriv (net.nomaMtcdOptEnergy i j) t = 0 ↔ t = net.nomaMtcdOptTime i j :=
  ⟨fun hd ↦ (net.existsUnique_deriv_nomaMtcdOptEnergy_eq_zero i j hPC).unique ⟨ht, hd⟩
    ⟨net.nomaMtcdOptTime_pos i j hPC, net.deriv_nomaMtcdOptEnergy_optTime i j hPC⟩,
   fun h ↦ h ▸ net.deriv_nomaMtcdOptEnergy_optTime i j hPC⟩

/-- When `0 < net.PC`, `nomaMtcdOptEnergy i j` is strictly decreasing on `(0, T_{ij}^*]`. -/
theorem strictAntiOn_nomaMtcdOptEnergy_Ioc (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) :
    StrictAntiOn (net.nomaMtcdOptEnergy i j) (Ioc 0 (net.nomaMtcdOptTime i j)) :=
  strictAntiOn_Ioc_of_root (net.strictConvexOn_nomaMtcdOptEnergy i j)
    (fun _ ht ↦ net.differentiableAt_nomaMtcdOptEnergy i j ht)
    (net.nomaMtcdOptTime_pos i j hPC) (net.deriv_nomaMtcdOptEnergy_optTime i j hPC)

/-- When `0 < net.PC`, `nomaMtcdOptEnergy i j` is strictly increasing on `[T_{ij}^*, ∞)`. -/
theorem strictMonoOn_nomaMtcdOptEnergy_Ici (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (hPC : 0 < net.PC) :
    StrictMonoOn (net.nomaMtcdOptEnergy i j) (Ici (net.nomaMtcdOptTime i j)) :=
  strictMonoOn_Ici_of_root (net.strictConvexOn_nomaMtcdOptEnergy i j)
    (fun _ ht ↦ net.differentiableAt_nomaMtcdOptEnergy i j ht)
    (net.nomaMtcdOptTime_pos i j hPC) (net.deriv_nomaMtcdOptEnergy_optTime i j hPC)

/-! ### 5. Lemma 5 and Appendix C: Group Energy `E_i` and Optimal Time `T_i^*` -/

/-- Group MTCD energy `nomaGroupOptEnergy i` is strictly convex on `(0, ∞)`. -/
theorem strictConvexOn_nomaGroupOptEnergy (net : NetworkModel) (i : net.MTCG) :
    StrictConvexOn ℝ (Ioi 0) (net.nomaGroupOptEnergy i) := by
  rw [funext fun t ↦ net.nomaGroupOptEnergy_def i t]
  exact strictConvexOn_finset_sum_of_nonempty Finset.univ_nonempty
    fun j _ ↦ net.strictConvexOn_nomaMtcdOptEnergy i j

/-- Group MTCD energy `nomaGroupOptEnergy i` is convex on `(0, ∞)`. -/
theorem convexOn_nomaGroupOptEnergy (net : NetworkModel) (i : net.MTCG) :
    ConvexOn ℝ (Ioi 0) (net.nomaGroupOptEnergy i) :=
  (net.strictConvexOn_nomaGroupOptEnergy i).convexOn

private lemma hasDerivAt_nomaGroupOptEnergy (net : NetworkModel) (i : net.MTCG) {t : ℝ}
    (ht : 0 < t) :
    HasDerivAt (net.nomaGroupOptEnergy i)
      (∑ j : Fin (net.m i), deriv (net.nomaMtcdOptEnergy i j) t) t := by
  rw [funext fun y ↦ net.nomaGroupOptEnergy_def i y]
  exact HasDerivAt.fun_sum fun j _ ↦ (net.differentiableAt_nomaMtcdOptEnergy i j ht).hasDerivAt

private lemma differentiableAt_nomaGroupOptEnergy (net : NetworkModel) (i : net.MTCG) {t : ℝ}
    (ht : 0 < t) : DifferentiableAt ℝ (net.nomaGroupOptEnergy i) t :=
  (hasDerivAt_nomaGroupOptEnergy net i ht).differentiableAt

/-- For every `0 < t`, the derivative of group energy `nomaGroupOptEnergy i` equals the sum of
the individual MTCD energy derivatives `∑ j, deriv (nomaMtcdOptEnergy i j) t`. -/
theorem deriv_nomaGroupOptEnergy_of_pos (net : NetworkModel) (i : net.MTCG) {t : ℝ}
    (ht : 0 < t) :
    deriv (net.nomaGroupOptEnergy i) t =
      ∑ j : Fin (net.m i), deriv (net.nomaMtcdOptEnergy i j) t :=
  (hasDerivAt_nomaGroupOptEnergy net i ht).deriv

private lemma tendsto_sum_atBot {ι α : Type*} {l : Filter α} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Tendsto (f i) l atBot) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l atBot := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simpa using hf a (Finset.mem_singleton_self a)
  | cons a t ha ht ih =>
    refine ((hf a (Finset.mem_cons_self a t)).atBot_add_atBot
      (ih fun b hb ↦ hf b (Finset.mem_cons_of_mem hb))).congr fun x ↦ ?_
    rw [Finset.sum_cons]

/-- When `0 < net.PC`, `deriv (net.nomaGroupOptEnergy i)` has a unique positive zero `T_i^*`. -/
theorem existsUnique_deriv_nomaGroupOptEnergy_eq_zero (net : NetworkModel) (i : net.MTCG)
    (hPC : 0 < net.PC) :
    ∃! t : ℝ, 0 < t ∧ deriv (net.nomaGroupOptEnergy i) t = 0 := by
  have hdiff : ∀ t ∈ Ioi (0 : ℝ), DifferentiableAt ℝ (net.nomaGroupOptEnergy i) t :=
    fun _ ht ↦ differentiableAt_nomaGroupOptEnergy net i ht
  have hcont : ContinuousOn (deriv (net.nomaGroupOptEnergy i)) (Ioi 0) :=
    (continuousOn_finsetSum Finset.univ fun j _ ↦
      continuousOn_deriv_nomaMtcdOptEnergy net i j).congr fun t ht ↦
        deriv_nomaGroupOptEnergy_of_pos net i ht
  have hbot : Tendsto (deriv (net.nomaGroupOptEnergy i)) (𝓝[>] 0) atBot := by
    refine (tendsto_sum_atBot Finset.univ Finset.univ_nonempty
      (fun j t ↦ deriv (net.nomaMtcdOptEnergy i j) t)
      fun j _ ↦ tendsto_deriv_nomaMtcdOptEnergy_nhdsGT_zero net i j).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (deriv_nomaGroupOptEnergy_of_pos net i ht).symm
  have htop : Tendsto (deriv (net.nomaGroupOptEnergy i)) atTop (𝓝 ((net.m i : ℝ) * net.PC)) := by
    have hsum := tendsto_finsetSum Finset.univ
      fun j _ ↦ tendsto_deriv_nomaMtcdOptEnergy_atTop net i j
    rw [show (∑ _j : Fin (net.m i), net.PC) = (net.m i : ℝ) * net.PC by simp] at hsum
    refine hsum.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact (deriv_nomaGroupOptEnergy_of_pos net i ht).symm
  exact existsUnique_root_of_strictConvex (net.strictConvexOn_nomaGroupOptEnergy i)
    hdiff hcont hbot htop (mul_pos (Nat.cast_pos.mpr (net.m_pos i)) hPC)

/-- Optimal group MTCD transmission time `T_i^*` (`0` when `net.PC = 0`). -/
noncomputable def nomaGroupOptTime (net : NetworkModel) (i : net.MTCG) : ℝ :=
  if h : 0 < net.PC then
    Classical.choose (net.existsUnique_deriv_nomaGroupOptEnergy_eq_zero i h).exists
  else 0

lemma nomaGroupOptTime_def (net : NetworkModel) (i : net.MTCG) :
    net.nomaGroupOptTime i =
      if h : 0 < net.PC then
        Classical.choose (net.existsUnique_deriv_nomaGroupOptEnergy_eq_zero i h).exists
      else 0 := by rfl

/-- Positivity `0 < nomaGroupOptTime i` when `0 < net.PC`. -/
theorem nomaGroupOptTime_pos (net : NetworkModel) (i : net.MTCG) (hPC : 0 < net.PC) :
    0 < net.nomaGroupOptTime i := by
  rw [nomaGroupOptTime_def]; split_ifs
  exact (Classical.choose_spec
    (net.existsUnique_deriv_nomaGroupOptEnergy_eq_zero i hPC).exists).1

/-- Stationary-point equation `deriv (nomaGroupOptEnergy i) (nomaGroupOptTime i) = 0`. -/
theorem deriv_nomaGroupOptEnergy_optTime (net : NetworkModel) (i : net.MTCG) (hPC : 0 < net.PC) :
    deriv (net.nomaGroupOptEnergy i) (net.nomaGroupOptTime i) = 0 := by
  rw [nomaGroupOptTime_def]; split_ifs
  exact (Classical.choose_spec
    (net.existsUnique_deriv_nomaGroupOptEnergy_eq_zero i hPC).exists).2

/-- At `nomaGroupOptTime i`, the sum of individual MTCD energy derivatives vanishes. -/
theorem sum_deriv_nomaMtcdOptEnergy_optTime (net : NetworkModel) (i : net.MTCG)
    (hPC : 0 < net.PC) :
    (∑ j : Fin (net.m i), deriv (net.nomaMtcdOptEnergy i j) (net.nomaGroupOptTime i)) = 0 := by
  rw [← net.deriv_nomaGroupOptEnergy_of_pos i (net.nomaGroupOptTime_pos i hPC),
    net.deriv_nomaGroupOptEnergy_optTime i hPC]

/-- Uniqueness characterization of `nomaGroupOptTime i` among positive slot durations. -/
theorem deriv_nomaGroupOptEnergy_eq_zero_iff (net : NetworkModel) (i : net.MTCG)
    (hPC : 0 < net.PC) {t : ℝ} (ht : 0 < t) :
    deriv (net.nomaGroupOptEnergy i) t = 0 ↔ t = net.nomaGroupOptTime i :=
  ⟨fun hd ↦ (net.existsUnique_deriv_nomaGroupOptEnergy_eq_zero i hPC).unique ⟨ht, hd⟩
    ⟨net.nomaGroupOptTime_pos i hPC, net.deriv_nomaGroupOptEnergy_optTime i hPC⟩,
   fun h ↦ h ▸ net.deriv_nomaGroupOptEnergy_optTime i hPC⟩

/-- When `0 < net.PC`, `nomaGroupOptEnergy i` is strictly decreasing on `(0, T_i^*]`. -/
theorem strictAntiOn_nomaGroupOptEnergy_Ioc (net : NetworkModel) (i : net.MTCG)
    (hPC : 0 < net.PC) :
    StrictAntiOn (net.nomaGroupOptEnergy i) (Ioc 0 (net.nomaGroupOptTime i)) :=
  strictAntiOn_Ioc_of_root (net.strictConvexOn_nomaGroupOptEnergy i)
    (fun _ ht ↦ differentiableAt_nomaGroupOptEnergy net i ht)
    (net.nomaGroupOptTime_pos i hPC) (net.deriv_nomaGroupOptEnergy_optTime i hPC)

/-- When `0 < net.PC`, `nomaGroupOptEnergy i` is strictly increasing on `[T_i^*, ∞)`. -/
theorem strictMonoOn_nomaGroupOptEnergy_Ici (net : NetworkModel) (i : net.MTCG)
    (hPC : 0 < net.PC) :
    StrictMonoOn (net.nomaGroupOptEnergy i) (Ici (net.nomaGroupOptTime i)) :=
  strictMonoOn_Ici_of_root (net.strictConvexOn_nomaGroupOptEnergy i)
    (fun _ ht ↦ differentiableAt_nomaGroupOptEnergy net i ht)
    (net.nomaGroupOptTime_pos i hPC) (net.deriv_nomaGroupOptEnergy_optTime i hPC)

/-- Global minimization property of `T_i^*`: for `0 < net.PC` and any `0 < t`,
`nomaGroupOptEnergy i (nomaGroupOptTime i) ≤ nomaGroupOptEnergy i t`. -/
theorem nomaGroupOptEnergy_optTime_le (net : NetworkModel) (i : net.MTCG) (hPC : 0 < net.PC)
    {t : ℝ} (ht : 0 < t) :
    net.nomaGroupOptEnergy i (net.nomaGroupOptTime i) ≤ net.nomaGroupOptEnergy i t := by
  have ht0 := net.nomaGroupOptTime_pos i hPC
  rcases lt_trichotomy t (net.nomaGroupOptTime i) with hlt | rfl | hgt
  · exact (net.strictAntiOn_nomaGroupOptEnergy_Ioc i hPC ⟨ht, hlt.le⟩ ⟨ht0, le_rfl⟩ hlt).le
  · exact le_rfl
  · exact (net.strictMonoOn_nomaGroupOptEnergy_Ici i hPC le_rfl hgt.le hgt).le

end NetworkModel

end Papers.arxiv_1711_10776
