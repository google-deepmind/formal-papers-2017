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
public import PaperLib.Optimization.LinearProgramming.StrongDuality

import PaperLib.Analysis.Convex.PerspectiveRecession
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# NOMA Fixed-Set Reformulation, Convexity/LP Decomposition, and IPCTA-NOMA Convergence

Formalization of Section III-B, Section III-C, Appendix D, and Appendix E of Yang–Xu–Pan–Pan–Chen
(`arXiv:1711.10776v1`) for uplink M2M NOMA resource allocation with non-linear energy harvesting:
1. **Fixed-set equivalence (problems (19) vs (27))**: closed active EH sets
   `nomaActiveEHSet` (vs. strict `nomaStrictEHSet` in Algorithm 1 line 11), exact MTCD SIC
   telescoping throughput `nomaMtcdRate_of_nomaMtcdOptPower_eq_D`, bidirectional feasibility and
   objective equivalence (`IsNomaFixedFeasible.toNomaFeasible`, `nomaTotalEnergy_le_nomaFixedObj`,
   `nomaTotalEnergy_eq_nomaFixedObj`, `isNomaFixedFeasible_active_of_isNomaFeasible`).
2. **Theorem 3, Part 1 (repaired convexity w.r.t. `(q, tMTCD)`)**: convexity of
   `nomaMtcdOptPower`, perspective convexity of `nomaMtcdOptEnergy` and `nomaGroupOptEnergy` via
   `TauCeti.convexOn_realPerspective`, local convexity on `{ RF ≥ b }`, repaired global
   convexity on `{ RF ≥ P₀ }` under `eh.b ≤ eh.P₀`, and `-eh.smooth` non-convexity on `[P₀, ∞)`
   when `eh.P₀ < eh.b`.
3. **Theorem 3, Part 2 (LP equivalence w.r.t. `τ`)**: matrix-vector LP `(nomaTauLPMatrix,
   nomaTauLPBound, nomaTauLPCost)` over `Fin net.K → ℝ`, feasibility and optimality equivalences
   with `LinearProgramming.IsIneqPrimalFeasible` / `IsIneqPrimalOptimal`, and strong LP duality.
4. **Algorithm 1 (`IPCTA-NOMA`) and repaired Theorem 4**: state `IpctaNomaState`, inner BCD
   substeps `IsIpctaInnerSubstep`, outer step `IsIpctaNomaStep`, feasibility preservation,
   monotonicity, unconditional lower boundedness (and nonnegativity under
   `HasNomaEnergyConservation`), and convergence `ipctaNoma_obj_tendsto` /
   `ipctaNoma_totalEnergy_tendsto`.

## Main declarations

- `Papers.arxiv_1711_10776.nomaActiveEHSet`
- `Papers.arxiv_1711_10776.nomaStrictEHSet`
- `Papers.arxiv_1711_10776.NetworkModel.IsNomaFixedFeasible.toNomaFeasible`
- `Papers.arxiv_1711_10776.nomaTotalEnergy_eq_nomaFixedObj`
- `Papers.arxiv_1711_10776.isNomaFixedFeasible_active_of_isNomaFeasible`
- `Papers.arxiv_1711_10776.convexOn_nomaMtcdOptPower`
- `Papers.arxiv_1711_10776.convexOn_nomaFixedObj`
- `Papers.arxiv_1711_10776.convex_nomaFixedFeasible`
- `Papers.arxiv_1711_10776.not_convexOn_neg_smooth_Ici_P0_of_lt`
- `Papers.arxiv_1711_10776.nomaFixedFeasible_tau_iff_isIneqPrimalFeasible`
- `Papers.arxiv_1711_10776.nomaFixedOptimal_tau_iff_isIneqPrimalOptimal`
- `Papers.arxiv_1711_10776.exists_nomaTauOptimal_and_dual_of_feasible`
- `Papers.arxiv_1711_10776.IpctaNomaState`
- `Papers.arxiv_1711_10776.IsIpctaInnerSubstep`
- `Papers.arxiv_1711_10776.IsIpctaNomaStep`
- `Papers.arxiv_1711_10776.ipctaNoma_obj_tendsto`
- `Papers.arxiv_1711_10776.ipctaNoma_totalEnergy_tendsto`
- `Papers.arxiv_1711_10776.nomaTotalEnergy_lt_nomaFixedObj_strict_of_eq_P0`

## Source correspondence

- `EE_M2M_NOMA_EH_yzh.tex` (`arXiv:1711.10776v1`): Section III-B (problem (27), Theorem 3),
  Section III-C (Algorithm 1 `IPCTA-NOMA`, Theorem 4), Appendix D (Eqs. (D.3), (D.5)), and
  Appendix E (Eq. (E.1)).

## Formalization Notes

- Appendix D, Eq. (D.3), omits the factor `(e^{-a(x-b)} - 1)` in `\bar u''(x)`, so convexity of
  the fixed-set NOMA problem holds under `eh.b ≤ eh.P₀` (or locally on `{ RF ≥ b }`) and fails
  when `eh.P₀ < eh.b`.
- Algorithm 1 line 11 uses strict inequality `> P₀` rather than closed `≥ P₀` (`nomaActiveEHSet`),
  which drops boundary active harvesting at `RF = P₀`.
- Theorem 4 and Appendix E establish convergence of the scalar objective sequence rather than
  convergence of the iterate vectors when inner subproblems have non-unique minimizers.
-/

public section

open Filter Set Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_1711_10776

/-! ### 1. Active Energy-Harvesting Sets and Fixed-`S` Equivalence -/

/-- Closed active energy-harvesting cluster set `S_{ij} = {k | P₀ ≤ ∑ |h_{nj}|² q_n}`. -/
noncomputable def nomaActiveEHSet (net : NetworkModel) (q : net.MTCG → ℝ) (d : net.MTCD) :
    Finset (Fin net.K) :=
  Finset.univ.filter fun k ↦ net.eh.P₀ ≤ net.nomaReceivedRF q k d.1 d.2

lemma nomaActiveEHSet_def (net : NetworkModel) (q : net.MTCG → ℝ) (d : net.MTCD) :
    nomaActiveEHSet net q d =
      Finset.univ.filter fun k ↦ net.eh.P₀ ≤ net.nomaReceivedRF q k d.1 d.2 := by rfl

@[simp] lemma mem_nomaActiveEHSet_iff {net : NetworkModel} {q : net.MTCG → ℝ} {d : net.MTCD}
    {k : Fin net.K} :
    k ∈ nomaActiveEHSet net q d ↔ net.eh.P₀ ≤ net.nomaReceivedRF q k d.1 d.2 := by
  simp [nomaActiveEHSet_def]

/-- Strict energy-harvesting cluster set `S_{ij} = {k | P₀ < ∑ |h_{nj}|² q_n}`. -/
noncomputable def nomaStrictEHSet (net : NetworkModel) (q : net.MTCG → ℝ) (d : net.MTCD) :
    Finset (Fin net.K) :=
  Finset.univ.filter fun k ↦ net.eh.P₀ < net.nomaReceivedRF q k d.1 d.2

lemma nomaStrictEHSet_def (net : NetworkModel) (q : net.MTCG → ℝ) (d : net.MTCD) :
    nomaStrictEHSet net q d =
      Finset.univ.filter fun k ↦ net.eh.P₀ < net.nomaReceivedRF q k d.1 d.2 := by rfl

@[simp] lemma mem_nomaStrictEHSet_iff {net : NetworkModel} {q : net.MTCG → ℝ} {d : net.MTCD}
    {k : Fin net.K} :
    k ∈ nomaStrictEHSet net q d ↔ net.eh.P₀ < net.nomaReceivedRF q k d.1 d.2 := by
  simp [nomaStrictEHSet_def]

/-- Every strictly active harvesting cluster belongs to the closed active harvesting set. -/
theorem nomaStrictEHSet_subset_nomaActiveEHSet (net : NetworkModel) (q : net.MTCG → ℝ)
    (d : net.MTCD) : nomaStrictEHSet net q d ⊆ nomaActiveEHSet net q d := fun _ hk ↦
  mem_nomaActiveEHSet_iff.mpr (mem_nomaStrictEHSet_iff.mp hk).le

private lemma one_add_sum_exp_sub_one_mul_exp_lt {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (f : ι → ℝ) :
    1 + ∑ l ∈ s, (Real.exp (f l) - 1) * Real.exp (∑ y ∈ s with y < l, f y) =
      Real.exp (∑ y ∈ s, f y) := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hmem : ∀ l ∈ s, {y ∈ insert a s | y < l} = {y ∈ s | y < l} := fun l hl ↦ by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | hy, hyl⟩; exacts [(lt_asymm hyl (ha l hl)).elim, ⟨hy, hyl⟩],
        fun ⟨hy, hyl⟩ ↦ ⟨Or.inr hy, hyl⟩⟩
    have ha_flt : {y ∈ insert a s | y < a} = s := by
      ext y; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨by rintro ⟨rfl | hy, hya⟩; exacts [(lt_irrefl _ hya).elim, hy],
        fun hy ↦ ⟨Or.inr hy, ha y hy⟩⟩
    have ha_not : a ∉ s := fun h ↦ lt_irrefl a (ha a h)
    have hcongr : ∑ l ∈ s, (Real.exp (f l) - 1) *
        Real.exp (∑ y ∈ insert a s with y < l, f y) =
        ∑ l ∈ s, (Real.exp (f l) - 1) * Real.exp (∑ y ∈ s with y < l, f y) :=
      Finset.sum_congr rfl fun l hl ↦ by rw [hmem l hl]
    rw [Finset.sum_insert ha_not, ha_flt, Finset.sum_insert ha_not,
      ← add_assoc, add_comm (1 : ℝ) ((Real.exp (f a) - 1) * _), add_assoc, hcongr, ih,
      Real.exp_add]; ring

private lemma one_add_sum_exp_sub_one_mul_exp_gt {ι : Type*} [LinearOrder ι]
    (s : Finset ι) (f : ι → ℝ) :
    1 + ∑ l ∈ s, (Real.exp (f l) - 1) * Real.exp (∑ y ∈ s with l < y, f y) =
      Real.exp (∑ y ∈ s, f y) := by
  classical
  let emb : ι ↪ ιᵒᵈ := ⟨OrderDual.toDual, OrderDual.toDual.injective⟩
  let sd : Finset ιᵒᵈ := s.map emb
  have h := one_add_sum_exp_sub_one_mul_exp_lt sd (fun y : ιᵒᵈ ↦ f (OrderDual.ofDual y))
  have hsum : ∑ y ∈ sd, f (OrderDual.ofDual y) = ∑ y ∈ s, f y := by simp [sd, emb]
  have hterm : ∑ l ∈ sd, (Real.exp (f (OrderDual.ofDual l)) - 1) *
      Real.exp (∑ y ∈ sd with y < l, f (OrderDual.ofDual y)) =
      ∑ l ∈ s, (Real.exp (f l) - 1) * Real.exp (∑ y ∈ s with l < y, f y) := by
    rw [Finset.sum_map]; refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hfilt : {y ∈ sd | y < emb l} = ({y ∈ s | l < y}).map emb := by
      ext y; simp only [sd, Finset.mem_filter, Finset.mem_map]
      exact ⟨by rintro ⟨⟨x, hx, rfl⟩, hxy⟩; exact ⟨x, ⟨hx, hxy⟩, rfl⟩,
        by rintro ⟨x, ⟨hx, hxl⟩, rfl⟩; exact ⟨⟨x, hx, rfl⟩, hxl⟩⟩
    congr 2; rw [hfilt, Finset.sum_map]; rfl
  rwa [hsum, hterm] at h

/-- Nonnegativity of `nomaMtcdOptPower i j t` for any positive slot duration `0 < t`. -/
theorem nomaMtcdOptPower_nonneg (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i))
    {t : ℝ} (ht : 0 < t) : 0 ≤ net.nomaMtcdOptPower i j t := by
  rw [NetworkModel.nomaMtcdOptPower_def]
  have hpos : ∀ s : Fin (net.m i), 0 ≤ Real.exp (net.rateCoeff i s / t) - 1 := fun s ↦
    sub_nonneg.mpr (Real.one_le_exp (div_pos (net.rateCoeff_pos i s) ht).le)
  have hg : 0 ≤ net.σSq / net.gainMTCD i j := div_nonneg net.σSq_pos.le (net.gainMTCD_pos i j).le
  exact add_nonneg (Finset.sum_nonneg fun l _ ↦ mul_nonneg (mul_nonneg
    (mul_nonneg hg (hpos l)) (hpos j)) (Real.exp_pos _).le) (mul_nonneg hg (hpos j))

/-- Lifting `(q, tMTCD, tMTCG)` to a full `NetworkModel.NomaPlan` via `nomaMtcdOptPower`. -/
noncomputable def nomaFixedFeasible_toNomaPlan (net : NetworkModel) (q : net.MTCG → ℝ)
    (tMTCD : net.MTCG → ℝ) (tMTCG : Fin net.K → ℝ) : NetworkModel.NomaPlan net where
  p i j := net.nomaMtcdOptPower i j (tMTCD i); q := q; tMTCD := tMTCD; tMTCG := tMTCG

@[simp] lemma nomaFixedFeasible_toNomaPlan_p (net : NetworkModel) (q tMTCD : net.MTCG → ℝ)
    (tMTCG : Fin net.K → ℝ) (i : net.MTCG) (j : Fin (net.m i)) :
    (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG).p i j =
      net.nomaMtcdOptPower i j (tMTCD i) := by rfl

@[simp] lemma nomaFixedFeasible_toNomaPlan_q (net : NetworkModel) (q tMTCD : net.MTCG → ℝ)
    (tMTCG : Fin net.K → ℝ) : (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG).q = q := by rfl

@[simp] lemma nomaFixedFeasible_toNomaPlan_tMTCD (net : NetworkModel) (q tMTCD : net.MTCG → ℝ)
    (tMTCG : Fin net.K → ℝ) :
    (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG).tMTCD = tMTCD := by rfl

@[simp] lemma nomaFixedFeasible_toNomaPlan_tMTCG (net : NetworkModel) (q tMTCD : net.MTCG → ℝ)
    (tMTCG : Fin net.K → ℝ) :
    (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG).tMTCG = tMTCG := by rfl

private lemma gainMTCD_mul_nomaMtcdOptPower_eq (net : NetworkModel) (i : net.MTCG)
    (j : Fin (net.m i)) (t : ℝ) :
    net.gainMTCD i j * net.nomaMtcdOptPower i j t =
      net.σSq * (Real.exp (net.rateCoeff i j / t) - 1) *
        Real.exp (∑ y ∈ Finset.Ioi j, net.rateCoeff i y / t) := by
  have hg : net.gainMTCD i j ≠ 0 := (net.gainMTCD_pos i j).ne'
  have htail : ∀ l ∈ Finset.Ioi j, {y ∈ Finset.Ioi j | y < l} = Finset.Ioo j l := fun l _ ↦ by
    ext y; simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_Ioo]
  have hcongr : ∑ l ∈ Finset.Ioi j, (Real.exp (net.rateCoeff i l / t) - 1) *
      Real.exp (net.tailRateCoeff i j l / t) =
      ∑ l ∈ Finset.Ioi j, (Real.exp (net.rateCoeff i l / t) - 1) *
        Real.exp (∑ y ∈ Finset.Ioi j with y < l, net.rateCoeff i y / t) :=
    Finset.sum_congr rfl fun l hl ↦ by
      rw [htail l hl, NetworkModel.tailRateCoeff_def, Finset.sum_div]
  rw [NetworkModel.nomaMtcdOptPower_def]
  calc net.gainMTCD i j * _
      = net.σSq * (Real.exp (net.rateCoeff i j / t) - 1) *
          (1 + ∑ l ∈ Finset.Ioi j, (Real.exp (net.rateCoeff i l / t) - 1) *
            Real.exp (net.tailRateCoeff i j l / t)) := by
        rw [mul_add, mul_add, mul_one, Finset.mul_sum, Finset.mul_sum,
          show net.gainMTCD i j * ((net.σSq / net.gainMTCD i j) *
            (Real.exp (net.rateCoeff i j / t) - 1)) =
            net.σSq * (Real.exp (net.rateCoeff i j / t) - 1) by field_simp [hg], add_comm]
        congr 1; exact Finset.sum_congr rfl fun l _ ↦ by field_simp [hg]
    _ = _ := by
        rw [hcongr, one_add_sum_exp_sub_one_mul_exp_lt (Finset.Ioi j)
          (fun y ↦ net.rateCoeff i y / t)]

private lemma nomaMtcdInterf_of_nomaMtcdOptPower (net : NetworkModel) (t : net.MTCG → ℝ)
    (i : net.MTCG) (j : Fin (net.m i)) :
    net.nomaMtcdInterf (fun a b ↦ net.nomaMtcdOptPower a b (t a)) i j =
      net.σSq * Real.exp (∑ y ∈ Finset.Ioi j, net.rateCoeff i y / t i) := by
  rw [NetworkModel.nomaMtcdInterf_def]
  have hfilt : ∀ l ∈ Finset.Ioi j, {y ∈ Finset.Ioi j | l < y} = Finset.Ioi l := fun l hl ↦ by
    ext y; simp only [Finset.mem_filter, Finset.mem_Ioi] at hl ⊢
    exact ⟨fun ⟨_, h2⟩ ↦ h2, fun h2 ↦ ⟨hl.trans h2, h2⟩⟩
  have hcongr : ∑ l ∈ Finset.Ioi j, net.gainMTCD i l * net.nomaMtcdOptPower i l (t i) =
      net.σSq * ∑ l ∈ Finset.Ioi j, (Real.exp (net.rateCoeff i l / t i) - 1) *
        Real.exp (∑ y ∈ Finset.Ioi j with l < y, net.rateCoeff i y / t i) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l hl ↦ by
      rw [gainMTCD_mul_nomaMtcdOptPower_eq, hfilt l hl]; ring
  rw [hcongr, ← mul_add_one, add_comm _ (1 : ℝ),
    one_add_sum_exp_sub_one_mul_exp_gt (Finset.Ioi j) (fun y ↦ net.rateCoeff i y / t i)]

/-- Under `nomaMtcdOptPower`, every MTCD `(i, j)` achieves its exact payload `r_{ij} = D_{ij}`. -/
theorem nomaMtcdRate_of_nomaMtcdOptPower_eq_D (net : NetworkModel) (q : net.MTCG → ℝ)
    {tMTCD : net.MTCG → ℝ} (tMTCG : Fin net.K → ℝ) (i : net.MTCG) (ht : 0 < tMTCD i)
    (j : Fin (net.m i)) :
    net.nomaMtcdRate (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) i j = net.D i j := by
  rw [NetworkModel.nomaMtcdRate_def, nomaFixedFeasible_toNomaPlan_tMTCD,
    show (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG).p =
      fun a b ↦ net.nomaMtcdOptPower a b (tMTCD a) from rfl,
    nomaMtcdInterf_of_nomaMtcdOptPower, gainMTCD_mul_nomaMtcdOptPower_eq]
  have hden : net.σSq * Real.exp (∑ y ∈ Finset.Ioi j, net.rateCoeff i y / tMTCD i) ≠ 0 :=
    mul_ne_zero net.σSq_pos.ne' (Real.exp_ne_zero _)
  have hsinr : 1 + net.σSq * (Real.exp (net.rateCoeff i j / tMTCD i) - 1) *
      Real.exp (∑ y ∈ Finset.Ioi j, net.rateCoeff i y / tMTCD i) /
      (net.σSq * Real.exp (∑ y ∈ Finset.Ioi j, net.rateCoeff i y / tMTCD i)) =
      Real.exp (net.rateCoeff i j / tMTCD i) := by field_simp [hden, net.σSq_pos.ne']; ring
  rw [hsinr, Real.logb, Real.log_exp, NetworkModel.rateCoeff_def]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [net.B_pos.ne', ht.ne', hlog2]

private lemma nomaMtcgRate_ge_iff_exp (net : NetworkModel) {q : net.MTCG → ℝ} (hq : ∀ i, 0 ≤ q i)
    {τ : Fin net.K → ℝ} (hτ : ∀ k, 0 < τ k) (k : Fin net.K) (r : Fin (net.c k)) :
    ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τ k)) - 1) *
        net.nomaMtcgInterf q k r ≤ net.gainBS k r * q ⟨k, r⟩ ↔
      net.mtcgPayload ⟨k, r⟩ ≤ net.B * τ k *
        Real.logb 2 (1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r) := by
  have hBt : 0 < net.B * τ k := mul_pos net.B_pos (hτ k)
  have hI : 0 < net.nomaMtcgInterf q k r := net.nomaMtcgInterf_pos hq k r
  have harg : 0 < 1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r := by
    have := mul_nonneg (net.gainBS_pos k r).le (hq ⟨k, r⟩); linarith [div_nonneg this hI.le]
  constructor
  · intro hr
    have hpow : (2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τ k)) ≤
        1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r := by
      have := (le_div_iff₀ hI).mpr hr; linarith
    exact ((div_le_iff₀ hBt).mp ((Real.le_logb_iff_rpow_le one_lt_two harg).mpr hpow)).trans_eq
      (by ring)
  · intro hr
    have hdiv : net.mtcgPayload ⟨k, r⟩ / (net.B * τ k) ≤
        Real.logb 2 (1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r) :=
      (div_le_iff₀ hBt).mpr (by rw [mul_comm]; exact hr)
    have hpow := (Real.le_logb_iff_rpow_le one_lt_two harg).mp hdiv
    exact (le_div_iff₀ hI).mp (by linarith)

namespace NetworkModel

lemma IsNomaFixedFeasible.tMTCD_pos {net : NetworkModel} {S : net.MTCD → Finset (Fin net.K)}
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) (i : net.MTCG) : 0 < tMTCD i :=
  h.2.2.2.2.2.2.1 i

lemma IsNomaFixedFeasible.tMTCG_pos {net : NetworkModel} {S : net.MTCD → Finset (Fin net.K)}
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) (k : Fin net.K) : 0 < tMTCG k :=
  h.2.2.2.2.2.2.2 k

lemma IsNomaFixedFeasible.q_nonneg {net : NetworkModel} {S : net.MTCD → Finset (Fin net.K)}
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) (i : net.MTCG) : 0 ≤ q i := (h.2.2.2.2.2.1 i).1

lemma IsNomaFixedFeasible.active_ge_P0 {net : NetworkModel} {S : net.MTCD → Finset (Fin net.K)}
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) (i : net.MTCG) (j : Fin (net.m i))
    {k : Fin net.K} (hk : k ∈ S ⟨i, j⟩) : net.eh.P₀ ≤ net.nomaReceivedRF q k i j :=
  h.2.2.1 i j k hk

/-- Any feasible point of the fixed-set NOMA reformulation lifts to a feasible NOMA plan. -/
theorem IsNomaFixedFeasible.toNomaFeasible {net : NetworkModel}
    {S : net.MTCD → Finset (Fin net.K)} {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) :
    net.IsNomaFeasible (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) := by
  rw [isNomaFeasible_iff]
  refine ⟨fun i j ↦ (nomaMtcdRate_of_nomaMtcdOptPower_eq_D net q tMTCG i
      (h.tMTCD_pos i) j).symm.le, fun k r ↦ ?_, fun i j ↦ ?_, h.2.2.2.1,
    fun i j ↦ ⟨nomaMtcdOptPower_nonneg net i j (h.tMTCD_pos i), h.2.2.2.2.1 i j⟩,
    h.2.2.2.2.2.1, fun i ↦ (h.tMTCD_pos i).le, fun k ↦ (h.tMTCG_pos k).le⟩
  · rw [nomaMtcgRate_def, nomaFixedFeasible_toNomaPlan_q, nomaFixedFeasible_toNomaPlan_tMTCG]
    exact (nomaMtcgRate_ge_iff_exp net h.q_nonneg h.tMTCG_pos k r).mp (h.1 k r)
  · rw [nomaMtcdEnergy_def, nomaHarvestedEnergy_def, nomaFixedFeasible_toNomaPlan_p,
      nomaFixedFeasible_toNomaPlan_tMTCD, nomaFixedFeasible_toNomaPlan_q,
      nomaFixedFeasible_toNomaPlan_tMTCG]
    refine (h.2.1 i j).trans ?_
    calc ∑ k ∈ S ⟨i, j⟩, tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j)
        = ∑ k ∈ S ⟨i, j⟩, tMTCG k * net.eh.output (net.nomaReceivedRF q k i j) :=
          Finset.sum_congr rfl fun k hk ↦ by rw [net.eh.output_of_le (h.active_ge_P0 i j hk)]
      _ ≤ ∑ k : Fin net.K, tMTCG k * net.eh.output (net.nomaReceivedRF q k i j) :=
          Finset.sum_le_univ_sum_of_nonneg fun k ↦
            mul_nonneg (h.tMTCG_pos k).le (net.eh.output_nonneg _)

end NetworkModel

private lemma nomaFixedPlan_energy_parts (net : NetworkModel) (q tMTCD : net.MTCG → ℝ)
    (tMTCG : Fin net.K → ℝ) :
    (∑ i : net.MTCG, ∑ j : Fin (net.m i),
        net.nomaMtcdEnergy (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) i j =
      ∑ i : net.MTCG, net.nomaGroupOptEnergy i (tMTCD i)) ∧
    (∑ k : Fin net.K,
        net.nomaClusterEnergy (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) k =
      (∑ k : Fin net.K, ∑ r : Fin (net.c k), tMTCG k * (q ⟨k, r⟩ / net.ξ + net.QC)) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k : Fin net.K,
          tMTCG k * net.eh.output (net.nomaReceivedRF q k i j)) := by
  refine ⟨Finset.sum_congr rfl fun i _ ↦ ?_, ?_⟩
  · rw [NetworkModel.nomaGroupOptEnergy_def]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [NetworkModel.nomaMtcdEnergy_def, NetworkModel.nomaMtcdOptEnergy_def,
        nomaFixedFeasible_toNomaPlan_p, nomaFixedFeasible_toNomaPlan_tMTCD]
  · simp_rw [NetworkModel.nomaClusterEnergy_def, nomaFixedFeasible_toNomaPlan_q,
      nomaFixedFeasible_toNomaPlan_tMTCG]
    rw [Finset.sum_sub_distrib]; congr 1; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun (i : net.MTCG) _ ↦ Finset.sum_comm

private lemma sum_activeEHSet_smooth_eq_univ (net : NetworkModel) (q : net.MTCG → ℝ)
    (τ : Fin net.K → ℝ) (i : net.MTCG) (j : Fin (net.m i)) :
    ∑ k ∈ nomaActiveEHSet net q ⟨i, j⟩, τ k * net.eh.smooth (net.nomaReceivedRF q k i j) =
      ∑ k : Fin net.K, τ k * net.eh.output (net.nomaReceivedRF q k i j) := by
  rw [← Finset.sum_subset (Finset.subset_univ (nomaActiveEHSet net q ⟨i, j⟩))]
  · exact Finset.sum_congr rfl fun k hk ↦ by
      rw [net.eh.output_of_le (mem_nomaActiveEHSet_iff.mp hk)]
  · intro k _ hkn; rw [mem_nomaActiveEHSet_iff, not_le] at hkn
    rw [net.eh.output_of_lt hkn, mul_zero]

/-- `nomaTotalEnergy` never exceeds `nomaFixedObj` when all phases in `S ⟨i, j⟩` satisfy
`≥ P₀`. -/
theorem nomaTotalEnergy_le_nomaFixedObj (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (hS : ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j)
    (htMTCG : ∀ k, 0 ≤ tMTCG k) :
    net.nomaTotalEnergy (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) ≤
      net.nomaFixedObj S q tMTCD tMTCG := by
  obtain ⟨hmtcd, hcl⟩ := nomaFixedPlan_energy_parts net q tMTCD tMTCG
  rw [NetworkModel.nomaTotalEnergy_def, NetworkModel.nomaFixedObj_def, hmtcd, hcl, add_sub_assoc]
  have hsum : ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
      tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j) ≤
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k : Fin net.K,
        tMTCG k * net.eh.output (net.nomaReceivedRF q k i j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      (Finset.sum_le_sum fun k hk ↦ by rw [net.eh.output_of_le (hS i j k hk)]).trans
        (Finset.sum_le_univ_sum_of_nonneg fun k ↦ mul_nonneg (htMTCG k) (net.eh.output_nonneg _))
  exact add_le_add_right (sub_le_sub_left hsum _) _

/-- Exact objective equality at the closed active harvesting set `S = nomaActiveEHSet net q`. -/
theorem nomaTotalEnergy_eq_nomaFixedObj (net : NetworkModel) (q tMTCD : net.MTCG → ℝ)
    (tMTCG : Fin net.K → ℝ) :
    net.nomaTotalEnergy (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) =
      net.nomaFixedObj (nomaActiveEHSet net q) q tMTCD tMTCG := by
  obtain ⟨hmtcd, hcl⟩ := nomaFixedPlan_energy_parts net q tMTCD tMTCG
  rw [NetworkModel.nomaTotalEnergy_def, NetworkModel.nomaFixedObj_def, hmtcd, hcl, add_sub_assoc]
  congr 2; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    (sum_activeEHSet_smooth_eq_univ net q tMTCG i j).symm

/-- Any NOMA-feasible MTCD power vector `x.p` dominates `nomaMtcdOptPower` coordinatewise. -/
theorem nomaMtcdOptPower_le_of_isNomaFeasible (net : NetworkModel)
    {x : NetworkModel.NomaPlan net} (hx : net.IsNomaFeasible x) (i : net.MTCG)
    (j : Fin (net.m i)) : net.nomaMtcdOptPower i j (x.tMTCD i) ≤ x.p i j := by
  have hp_nonneg : ∀ a b, 0 ≤ x.p a b := fun a b ↦ (hx.2.2.2.2.1 a b).1
  have ht : 0 < x.tMTCD i := hx.tMTCD_pos i
  suffices h : ∀ d : ℕ, ∀ j : Fin (net.m i), net.m i - j.val = d →
      net.nomaMtcdOptPower i j (x.tMTCD i) ≤ x.p i j from h (net.m i - j.val) j rfl
  intro d; induction d using Nat.strong_induction_on with | ind d ih =>
  intro j hdj
  have hinterf : net.nomaMtcdInterf (fun a b ↦ net.nomaMtcdOptPower a b (x.tMTCD a)) i j ≤
      net.nomaMtcdInterf x.p i j := by
    rw [NetworkModel.nomaMtcdInterf_def, NetworkModel.nomaMtcdInterf_def]
    refine add_le_add_left (Finset.sum_le_sum fun l hl ↦ ?_) net.σSq
    have hjl : j < l := Finset.mem_Ioi.mp hl
    have hjl' : j.val < l.val := hjl
    exact mul_le_mul_of_nonneg_left (ih (net.m i - l.val) (by omega) l rfl)
      (net.gainMTCD_pos i l).le
  have hr := hx.1 i j; rw [NetworkModel.nomaMtcdRate_def] at hr
  have hIp : 0 < net.nomaMtcdInterf x.p i j := net.nomaMtcdInterf_pos hp_nonneg i j
  have harg : 0 < 1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j := by
    have := mul_nonneg (net.gainMTCD_pos i j).le (hp_nonneg i j)
    linarith [div_nonneg this hIp.le]
  have hdiv : net.D i j / (net.B * x.tMTCD i) ≤
      Real.logb 2 (1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j) :=
    (div_le_iff₀ (mul_pos net.B_pos ht)).mpr (by rw [mul_comm]; exact hr)
  have hexp_eq : Real.exp (net.rateCoeff i j / x.tMTCD i) =
      (2 : ℝ) ^ (net.D i j / (net.B * x.tMTCD i)) := by
    rw [Real.rpow_def_of_pos two_pos, NetworkModel.rateCoeff_def]; congr 1; ring
  have hpow : Real.exp (net.rateCoeff i j / x.tMTCD i) ≤
      1 + net.gainMTCD i j * x.p i j / net.nomaMtcdInterf x.p i j :=
    hexp_eq.trans_le ((Real.le_logb_iff_rpow_le one_lt_two harg).mp hdiv)
  have hp_bd : (Real.exp (net.rateCoeff i j / x.tMTCD i) - 1) * net.nomaMtcdInterf x.p i j ≤
      net.gainMTCD i j * x.p i j := (le_div_iff₀ hIp).mp (by linarith)
  have hopt_eq : net.gainMTCD i j * net.nomaMtcdOptPower i j (x.tMTCD i) =
      (Real.exp (net.rateCoeff i j / x.tMTCD i) - 1) *
        net.nomaMtcdInterf (fun a b ↦ net.nomaMtcdOptPower a b (x.tMTCD a)) i j := by
    rw [gainMTCD_mul_nomaMtcdOptPower_eq, nomaMtcdInterf_of_nomaMtcdOptPower]; ring
  exact (mul_le_mul_iff_right₀ (net.gainMTCD_pos i j)).mp
    (hopt_eq.le.trans ((mul_le_mul_of_nonneg_left hinterf
      (sub_nonneg.mpr (Real.one_le_exp (div_pos (net.rateCoeff_pos i j) ht).le))).trans hp_bd))

/-- Every feasible NOMA plan `x` induces a feasible solution of the fixed-set NOMA
reformulation on `nomaActiveEHSet net x.q` with objective at most `nomaTotalEnergy x`. -/
theorem isNomaFixedFeasible_active_of_isNomaFeasible (net : NetworkModel)
    {x : NetworkModel.NomaPlan net} (hx : net.IsNomaFeasible x) :
    net.IsNomaFixedFeasible (nomaActiveEHSet net x.q) x.q x.tMTCD x.tMTCG ∧
      net.nomaFixedObj (nomaActiveEHSet net x.q) x.q x.tMTCD x.tMTCG ≤
        net.nomaTotalEnergy x := by
  have hp_le := fun i j ↦ nomaMtcdOptPower_le_of_isNomaFeasible net hx i j
  have hE_le : ∀ i j, net.nomaMtcdOptEnergy i j (x.tMTCD i) ≤ net.nomaMtcdEnergy x i j :=
    fun i j ↦ mul_le_mul_of_nonneg_left (add_le_add_left
      (div_le_div_of_nonneg_right (hp_le i j) net.η_pos.le) net.PC) (hx.tMTCD_pos i).le
  refine ⟨?_, ?_⟩
  · rw [NetworkModel.isNomaFixedFeasible_iff]
    refine ⟨fun k r ↦ (nomaMtcgRate_ge_iff_exp net (fun i ↦ (hx.2.2.2.2.2.1 i).1)
        hx.tMTCG_pos k r).mpr (by simpa [NetworkModel.nomaMtcgRate_def] using hx.2.1 k r),
      fun i j ↦ by
        rw [sum_activeEHSet_smooth_eq_univ, ← NetworkModel.nomaHarvestedEnergy_def]
        exact (hE_le i j).trans (hx.2.2.1 i j),
      fun i j k hk ↦ mem_nomaActiveEHSet_iff.mp hk, hx.2.2.2.1,
      fun i j ↦ (hp_le i j).trans (hx.2.2.2.2.1 i j).2, hx.2.2.2.2.2.1,
      hx.tMTCD_pos, hx.tMTCG_pos⟩
  · rw [← nomaTotalEnergy_eq_nomaFixedObj, NetworkModel.nomaTotalEnergy_def,
      NetworkModel.nomaTotalEnergy_def]
    exact add_le_add_left (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hE_le i j) _

/-- Any global NOMA optimum `x` minimizes `nomaFixedObj S'` over all fixed-set feasible tuples
`(S', q', tMTCD', tMTCG')`, achieving exact value `nomaTotalEnergy x` on `nomaActiveEHSet`. -/
theorem IsNomaOptimal.toNomaFixed_isMinOn (net : NetworkModel) {x : NetworkModel.NomaPlan net}
    (hx : net.IsNomaOptimal x) :
    net.IsNomaFixedFeasible (nomaActiveEHSet net x.q) x.q x.tMTCD x.tMTCG ∧
      net.nomaFixedObj (nomaActiveEHSet net x.q) x.q x.tMTCD x.tMTCG = net.nomaTotalEnergy x ∧
      ∀ (S' : net.MTCD → Finset (Fin net.K)) (q' tMTCD' : net.MTCG → ℝ)
        (tMTCG' : Fin net.K → ℝ),
        net.IsNomaFixedFeasible S' q' tMTCD' tMTCG' →
        net.nomaFixedObj (nomaActiveEHSet net x.q) x.q x.tMTCD x.tMTCG ≤
          net.nomaFixedObj S' q' tMTCD' tMTCG' := by
  have hact := isNomaFixedFeasible_active_of_isNomaFeasible net hx.1
  have hmin : ∀ (S' : net.MTCD → Finset (Fin net.K)) (q' tMTCD' : net.MTCG → ℝ)
      (tMTCG' : Fin net.K → ℝ), net.IsNomaFixedFeasible S' q' tMTCD' tMTCG' →
      net.nomaTotalEnergy x ≤ net.nomaFixedObj S' q' tMTCD' tMTCG' :=
    fun S' q' tMTCD' tMTCG' h' ↦ (hx.2 _ h'.toNomaFeasible).trans
      (nomaTotalEnergy_le_nomaFixedObj net S' h'.2.2.1 fun k ↦ (h'.tMTCG_pos k).le)
  exact ⟨hact.1, le_antisymm hact.2 (hmin _ _ _ _ hact.1),
    fun S' q' tMTCD' tMTCG' h' ↦ hact.2.trans (hmin S' q' tMTCD' tMTCG' h')⟩

/-- Any global minimizer of `nomaFixedObj (nomaActiveEHSet net q)` over active-set-feasible tuples
lifts via `nomaFixedFeasible_toNomaPlan` to a global NOMA optimum. -/
theorem isNomaOptimal_of_nomaFixed_active_isMin (net : NetworkModel)
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (hfeas : net.IsNomaFixedFeasible (nomaActiveEHSet net q) q tMTCD tMTCG)
    (hmin : ∀ q' tMTCD' tMTCG',
      net.IsNomaFixedFeasible (nomaActiveEHSet net q') q' tMTCD' tMTCG' →
      net.nomaFixedObj (nomaActiveEHSet net q) q tMTCD tMTCG ≤
        net.nomaFixedObj (nomaActiveEHSet net q') q' tMTCD' tMTCG') :
    net.IsNomaOptimal (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) := by
  refine ⟨hfeas.toNomaFeasible, fun y hy ↦ ?_⟩
  have hy_act := isNomaFixedFeasible_active_of_isNomaFeasible net hy
  rw [nomaTotalEnergy_eq_nomaFixedObj]
  exact (hmin y.q y.tMTCD y.tMTCG hy_act.1).trans hy_act.2

/-! ### 2. Theorem 3, Part 1: Convexity w.r.t. `(q, tMTCD)` for Fixed `τ` -/

private lemma convexOn_finset_sum {E ι : Type*} [AddCommMonoid E] [Module ℝ E]
    {s : Set E} (hs : Convex ℝ s) {t : Finset ι} {f : ι → E → ℝ}
    (hf : ∀ i ∈ t, ConvexOn ℝ s (f i)) : ConvexOn ℝ s (fun x ↦ ∑ i ∈ t, f i x) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using convexOn_const (0 : ℝ) hs
  | insert a t ha ih =>
    rw [show (fun x ↦ ∑ i ∈ insert a t, f i x) = f a + fun x ↦ ∑ i ∈ t, f i x from
      funext fun _ ↦ Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private noncomputable def expProdTerm (a b c x : ℝ) : ℝ :=
  (Real.exp (a * x) - 1) * (Real.exp (c * x) - 1) * Real.exp (b * x)

private lemma exp_mul_exp_eq (u v x : ℝ) :
    Real.exp (u * x) * Real.exp (v * x) = Real.exp ((u + v) * x) := by
  rw [← Real.exp_add]; congr 1; ring

private lemma expProdTerm_eq (a b c x : ℝ) :
    expProdTerm a b c x = Real.exp ((a + c + b) * x) - Real.exp ((a + b) * x) -
      Real.exp ((c + b) * x) + Real.exp (b * x) := by
  have h1 : Real.exp (a * x) * Real.exp (c * x) * Real.exp (b * x) =
      Real.exp ((a + c + b) * x) := by rw [exp_mul_exp_eq, exp_mul_exp_eq]
  rw [expProdTerm]
  linear_combination h1 - exp_mul_exp_eq a b x - exp_mul_exp_eq c b x

private lemma convexOn_expProdTerm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ConvexOn ℝ (Ici 0) (expProdTerm a b c) := by
  rw [show expProdTerm a b c = fun x ↦ Real.exp ((a + c + b) * x) - Real.exp ((a + b) * x) -
      Real.exp ((c + b) * x) + Real.exp (b * x) from funext (expProdTerm_eq a b c)]
  let f' : ℝ → ℝ := fun x ↦ (a + c + b) * Real.exp ((a + c + b) * x) -
    (a + b) * Real.exp ((a + b) * x) - (c + b) * Real.exp ((c + b) * x) + b * Real.exp (b * x)
  let f'' : ℝ → ℝ := fun x ↦ (a + c + b) ^ 2 * Real.exp ((a + c + b) * x) -
    (a + b) ^ 2 * Real.exp ((a + b) * x) - (c + b) ^ 2 * Real.exp ((c + b) * x) +
    b ^ 2 * Real.exp (b * x)
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Ici 0) (f' := f') (f'' := f'')
    (by fun_prop) (fun x _ ↦ ((((((hasDerivAt_id x).const_mul (a + c + b)).exp).sub
      (((hasDerivAt_id x).const_mul (a + b)).exp)).sub
      (((hasDerivAt_id x).const_mul (c + b)).exp)).add
      (((hasDerivAt_id x).const_mul b).exp)).hasDerivWithinAt.congr_deriv (by dsimp [f']; ring))
    (fun x _ ↦ (((((((hasDerivAt_id x).const_mul (a + c + b)).exp).const_mul (a + c + b)).sub
      ((((hasDerivAt_id x).const_mul (a + b)).exp).const_mul (a + b))).sub
      ((((hasDerivAt_id x).const_mul (c + b)).exp).const_mul (c + b))).add
      ((((hasDerivAt_id x).const_mul b).exp).const_mul b)).hasDerivWithinAt.congr_deriv
      (by dsimp [f'']; ring)) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have h1 : Real.exp (c * x) * Real.exp ((a + b) * x) = Real.exp ((a + c + b) * x) := by
    rw [exp_mul_exp_eq]; congr 1; ring
  have h2 : Real.exp (a * x) * Real.exp ((c + b) * x) = Real.exp ((a + c + b) * x) := by
    rw [exp_mul_exp_eq]; congr 1; ring
  have h3 : Real.exp (a * x) * Real.exp (c * x) * Real.exp (b * x) =
      Real.exp ((a + c + b) * x) := by rw [exp_mul_exp_eq, exp_mul_exp_eq]
  have hfactor : f'' x =
      (a ^ 2 + 2 * a * b) * (Real.exp (c * x) - 1) * Real.exp ((a + b) * x) +
        2 * a * c * Real.exp ((a + c + b) * x) +
        (c ^ 2 + 2 * c * b) * (Real.exp (a * x) - 1) * Real.exp ((c + b) * x) +
        b ^ 2 * (Real.exp (a * x) - 1) * (Real.exp (c * x) - 1) * Real.exp (b * x) := by
    dsimp [f'']; linear_combination -(a ^ 2 + 2 * a * b) * h1 - (c ^ 2 + 2 * c * b) * h2 -
      b ^ 2 * h3 + b ^ 2 * exp_mul_exp_eq a b x + b ^ 2 * exp_mul_exp_eq c b x
  rw [hfactor]
  have hexp_a : 0 ≤ Real.exp (a * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha hx.le))
  have hexp_c : 0 ≤ Real.exp (c * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc hx.le))
  positivity

private lemma monotoneOn_expProdTerm {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    MonotoneOn (expProdTerm a b c) (Ici 0) := fun x hx y _ hxy ↦ by
  have h1 := sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy ha)) 1
  have h2 := sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hc)) 1
  have h1n : 0 ≤ Real.exp (a * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg ha hx))
  have h2n : 0 ≤ Real.exp (c * x) - 1 := sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc hx))
  exact mul_le_mul (mul_le_mul h1 h2 h2n (h1n.trans h1))
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy hb)) (Real.exp_pos _).le
    (mul_nonneg (h1n.trans h1) (h2n.trans h2))

private lemma convexOn_expSubOne (a : ℝ) : ConvexOn ℝ (Ici 0) (fun x ↦ Real.exp (a * x) - 1) :=
  ((by simpa [Function.comp_def, smul_eq_mul] using
    convexOn_exp.comp_linearMap (LinearMap.mul ℝ ℝ a) :
    ConvexOn ℝ univ (fun x ↦ Real.exp (a * x))).subset (subset_univ _)
      (convex_Ici 0)).add_const (-1)

private lemma monotoneOn_expSubOne {a : ℝ} (ha : 0 ≤ a) :
    MonotoneOn (fun x ↦ Real.exp (a * x) - 1) (Ici 0) := fun _ _ _ _ hxy ↦
  sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hxy ha)) 1

private lemma convexOn_comp_inv {g : ℝ → ℝ} (hc : ConvexOn ℝ (Ici 0) g)
    (hm : MonotoneOn g (Ici 0)) : ConvexOn ℝ (Ioi 0) (fun t ↦ g t⁻¹) := by
  have hinv : ConvexOn ℝ (Ioi (0 : ℝ)) (fun t ↦ t⁻¹) :=
    (strictConvexOn_zpow (m := -1) (by omega) (by omega)).convexOn.congr fun t _ ↦ by simp
  have himg : (Inv.inv : ℝ → ℝ) '' Ioi 0 = Ioi 0 := by
    ext x; exact ⟨fun ⟨_, ht, h⟩ ↦ h ▸ inv_pos.mpr ht, fun hx ↦ ⟨x⁻¹, inv_pos.mpr hx, inv_inv x⟩⟩
  have h1 : ConvexOn ℝ (Ioi (0 : ℝ)) g := hc.subset Ioi_subset_Ici_self (convex_Ioi 0)
  have h2 : MonotoneOn g (Ioi (0 : ℝ)) := hm.mono Ioi_subset_Ici_self
  rw [← himg] at h1 h2; exact h1.comp hinv h2

/-- Convexity of MTCD optimal power `t ↦ nomaMtcdOptPower i j t` on `(0, ∞)`. -/
theorem convexOn_nomaMtcdOptPower (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    ConvexOn ℝ (Ioi 0) (net.nomaMtcdOptPower i j) := by
  have hfn : net.nomaMtcdOptPower i j = fun t ↦
      ∑ l ∈ Finset.Ioi j, (net.σSq / net.gainMTCD i j) •
        expProdTerm (net.rateCoeff i l) (net.tailRateCoeff i j l) (net.rateCoeff i j) t⁻¹ +
      (net.σSq / net.gainMTCD i j) • (fun s ↦ Real.exp (net.rateCoeff i j * s⁻¹) - 1) t := by
    ext t; rw [NetworkModel.nomaMtcdOptPower_def]
    simp only [expProdTerm, smul_eq_mul, div_eq_mul_inv]
    congr 1; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfn]
  have hcoeff : 0 ≤ net.σSq / net.gainMTCD i j :=
    div_nonneg net.σSq_pos.le (net.gainMTCD_pos i j).le
  exact (convexOn_finset_sum (convex_Ioi 0) fun l _ ↦ (convexOn_comp_inv
    (convexOn_expProdTerm (net.rateCoeff_pos i l).le (net.tailRateCoeff_nonneg i j l)
      (net.rateCoeff_pos i j).le)
    (monotoneOn_expProdTerm (net.rateCoeff_pos i l).le (net.tailRateCoeff_nonneg i j l)
      (net.rateCoeff_pos i j).le)).smul hcoeff).add
    ((convexOn_comp_inv (convexOn_expSubOne (net.rateCoeff i j))
      (monotoneOn_expSubOne (net.rateCoeff_pos i j).le)).smul hcoeff)

private lemma convexOn_persp_one {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ici 0) f) :
    ConvexOn ℝ (Ioi 0) (fun t ↦ t * f t⁻¹) := by
  let φ : ℝ →ᵃ[ℝ] ℝ × ℝ :=
    { toFun := fun t ↦ (1, t), linear := (0 : ℝ →ₗ[ℝ] ℝ).prod LinearMap.id,
      map_vadd' := fun p v ↦ by ext <;> simp [vadd_eq_add] }
  have hsub : Ioi (0 : ℝ) ⊆ φ ⁻¹' {p : ℝ × ℝ | 0 < p.2 ∧ p.2⁻¹ • p.1 ∈ Ici 0} := fun t ht ↦
    ⟨ht, by change t⁻¹ * (1 : ℝ) ∈ Ici 0; rw [mul_one]; exact (inv_pos.mpr ht).le⟩
  refine (((TauCeti.convexOn_realPerspective hf).comp_affineMap φ).subset hsub
    (convex_Ioi 0)).congr fun t ht ↦ ?_
  have ht0 : 0 < ((1 : ℝ), t).2 := ht
  change TauCeti.realPerspective f (1, t) = t * f t⁻¹
  rw [TauCeti.realPerspective_of_pos f ht0]; simp

/-- Perspective convexity of `t ↦ nomaMtcdOptEnergy i j t` on `(0, ∞)`. -/
theorem convexOn_nomaMtcdOptEnergy (net : NetworkModel) (i : net.MTCG) (j : Fin (net.m i)) :
    ConvexOn ℝ (Ioi 0) (net.nomaMtcdOptEnergy i j) := by
  have hfn : net.nomaMtcdOptEnergy i j = fun t ↦
      (∑ l ∈ Finset.Ioi j, (net.σSq / (net.η * net.gainMTCD i j)) •
        (fun s ↦ s * expProdTerm (net.rateCoeff i l) (net.tailRateCoeff i j l)
          (net.rateCoeff i j) s⁻¹) t) +
      (net.σSq / (net.η * net.gainMTCD i j)) •
        (fun s ↦ s * (Real.exp (net.rateCoeff i j * s⁻¹) - 1)) t +
      (fun t : ℝ ↦ net.PC * t) t := by
    ext t; rw [NetworkModel.nomaMtcdOptEnergy_def, NetworkModel.nomaMtcdOptPower_def]
    simp only [expProdTerm, smul_eq_mul, div_eq_mul_inv, add_mul, mul_add, Finset.sum_mul,
      Finset.mul_sum]
    refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ (by ring)) (by ring)
    exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hfn]
  have hcoeff : 0 ≤ net.σSq / (net.η * net.gainMTCD i j) :=
    div_nonneg net.σSq_pos.le (mul_pos net.η_pos (net.gainMTCD_pos i j)).le
  exact ((convexOn_finset_sum (convex_Ioi 0) fun l _ ↦ (convexOn_persp_one
    (convexOn_expProdTerm (net.rateCoeff_pos i l).le (net.tailRateCoeff_nonneg i j l)
      (net.rateCoeff_pos i j).le)).smul hcoeff).add
    ((convexOn_persp_one (convexOn_expSubOne (net.rateCoeff i j))).smul hcoeff)).add
    ((LinearMap.mul ℝ ℝ net.PC).convexOn (convex_Ioi 0))

/-- Convexity of MTCG-group MTCD energy `t ↦ nomaGroupOptEnergy i t` on `(0, ∞)`. -/
theorem convexOn_nomaGroupOptEnergy (net : NetworkModel) (i : net.MTCG) :
    ConvexOn ℝ (Ioi 0) (net.nomaGroupOptEnergy i) := by
  rw [show net.nomaGroupOptEnergy i = fun t ↦ ∑ j : Fin (net.m i),
      net.nomaMtcdOptEnergy i j t from funext (net.nomaGroupOptEnergy_def i)]
  exact convexOn_finset_sum (convex_Ioi 0) fun j _ ↦ convexOn_nomaMtcdOptEnergy net i j

private noncomputable def receivedRFLinear (net : NetworkModel) (k : Fin net.K) (i : net.MTCG)
    (j : Fin (net.m i)) : ((net.MTCG → ℝ) × (net.MTCG → ℝ)) →ₗ[ℝ] ℝ where
  toFun x := net.nomaReceivedRF x.1 k i j
  map_add' _ _ := by
    simp only [NetworkModel.nomaReceivedRF_def, Prod.fst_add, Pi.add_apply, mul_add,
      Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [NetworkModel.nomaReceivedRF_def, Prod.smul_fst, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma convex_nomaRF_ge (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (r : ℝ) :
    Convex ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
      ∀ i j, ∀ k ∈ S ⟨i, j⟩, r ≤ net.nomaReceivedRF x.1 k i j} :=
  fun x hx y hy a b ha hb hab i j k hk ↦ by
    have hlin := (receivedRFLinear net k i j).map_add (a • x) (b • y)
    rw [map_smul, map_smul] at hlin
    change r ≤ receivedRFLinear net k i j (a • x + b • y); rw [hlin]
    calc r = a * r + b * r := (Convex.combo_self hab r).symm
      _ ≤ a • receivedRFLinear net k i j x + b • receivedRFLinear net k i j y :=
          add_le_add (mul_le_mul_of_nonneg_left (hx i j k hk) ha)
            (mul_le_mul_of_nonneg_left (hy i j k hk) hb)

private lemma convex_nomaIciDomain (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (r₀ : ℝ) :
    Convex ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
      (∀ i j, ∀ k ∈ S ⟨i, j⟩, r₀ ≤ net.nomaReceivedRF x.1 k i j) ∧ (∀ i, 0 < x.2 i)} := by
  have htpos : Convex ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | ∀ i, 0 < x.2 i} :=
    fun x hx y hy a b ha hb hab i ↦ by
      simp only [Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rcases eq_or_lt_of_le ha with rfl | ha'
      · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy i
      · exact add_pos_of_pos_of_nonneg (mul_pos ha' (hx i)) (mul_nonneg hb (hy i).le)
  exact (convex_nomaRF_ge net S r₀).inter htpos

private lemma convexOn_prodSnd_proj {ι : Type*} {V : Type*} [AddCommMonoid V] [Module ℝ V]
    {D : Set (V × (ι → ℝ))} (hD : Convex ℝ D) {g : ℝ → ℝ} (hg : ConvexOn ℝ (Ioi 0) g)
    (i : ι) (hpos : ∀ x ∈ D, 0 < x.2 i) : ConvexOn ℝ D (fun x ↦ g (x.2 i)) :=
  (hg.comp_linearMap ((LinearMap.proj i).comp (LinearMap.snd ℝ V (ι → ℝ)))).subset hpos hD

private lemma convexOn_neg_smooth_rf_of_Ici (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) {r₀ : ℝ} (hr₀ : net.eh.b ≤ r₀) (i : net.MTCG)
    (j : Fin (net.m i)) {k : Fin net.K} (hk : k ∈ S ⟨i, j⟩) :
    ConvexOn ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
        (∀ i' j', ∀ k' ∈ S ⟨i', j'⟩, r₀ ≤ net.nomaReceivedRF x.1 k' i' j') ∧
          (∀ i', 0 < x.2 i')}
      (fun x ↦ -net.eh.smooth (net.nomaReceivedRF x.1 k i j)) :=
  ((net.eh.convexOn_neg_smooth_Ici_b.subset (Ici_subset_Ici.mpr hr₀)
    (convex_Ici r₀)).comp_linearMap (receivedRFLinear net k i j)).subset
    (fun _ hx ↦ hx.1 i j k hk) (convex_nomaIciDomain net S r₀)

/-- Local convexity of `nomaFixedObj` w.r.t. `(q, tMTCD)` on `{ eh.b ≤ RF } ∧ { 0 < tMTCD }`. -/
theorem convexOn_nomaFixedObj_Ici_b (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    {τ : Fin net.K → ℝ} (hτ : ∀ k, 0 ≤ τ k) :
    ConvexOn ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
        (∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.b ≤ net.nomaReceivedRF x.1 k i j) ∧ (∀ i, 0 < x.2 i)}
      fun x ↦ net.nomaFixedObj S x.1 x.2 τ := by
  let D := {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
    (∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.b ≤ net.nomaReceivedRF x.1 k i j) ∧ (∀ i, 0 < x.2 i)}
  have hD : Convex ℝ D := convex_nomaIciDomain net S net.eh.b
  have hfn : (fun x : (net.MTCG → ℝ) × (net.MTCG → ℝ) ↦ net.nomaFixedObj S x.1 x.2 τ) =
      (fun x ↦ ∑ i : net.MTCG, net.nomaGroupOptEnergy i (x.2 i)) +
        (fun x ↦ ∑ k : Fin net.K, ∑ r : Fin (net.c k), τ k * (x.1 ⟨k, r⟩ / net.ξ + net.QC)) +
        (fun x ↦ ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
          τ k • (-net.eh.smooth (net.nomaReceivedRF x.1 k i j))) := by
    ext x; rw [NetworkModel.nomaFixedObj_def]
    simp only [Pi.add_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg,
      add_assoc]
  rw [hfn]
  have h1 : ConvexOn ℝ D (fun x ↦ ∑ i : net.MTCG, net.nomaGroupOptEnergy i (x.2 i)) :=
    convexOn_finset_sum hD fun i _ ↦
      convexOn_prodSnd_proj hD (convexOn_nomaGroupOptEnergy net i) i fun _ hx ↦ hx.2 i
  have h2 : ConvexOn ℝ D (fun x ↦
      ∑ k : Fin net.K, ∑ r : Fin (net.c k), τ k * (x.1 ⟨k, r⟩ / net.ξ + net.QC)) := by
    refine convexOn_finset_sum hD fun k _ ↦ convexOn_finset_sum hD fun r _ ↦ ?_
    let lin : ((net.MTCG → ℝ) × (net.MTCG → ℝ)) →ₗ[ℝ] ℝ :=
      (τ k / net.ξ) • ((LinearMap.proj ⟨k, r⟩).comp
        (LinearMap.fst ℝ (net.MTCG → ℝ) (net.MTCG → ℝ)))
    have hlin : (fun x : (net.MTCG → ℝ) × (net.MTCG → ℝ) ↦
        τ k * (x.1 ⟨k, r⟩ / net.ξ + net.QC)) = (fun x ↦ lin x) + fun _ ↦ τ k * net.QC := by
      ext x; simp only [Pi.add_apply, lin, LinearMap.smul_apply, LinearMap.comp_apply,
        LinearMap.fst_apply, LinearMap.proj_apply, smul_eq_mul]; ring
    rw [hlin]; exact (lin.convexOn hD).add_const (τ k * net.QC)
  have h3 : ConvexOn ℝ D (fun x ↦ ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
      τ k • (-net.eh.smooth (net.nomaReceivedRF x.1 k i j))) :=
    convexOn_finset_sum hD fun i _ ↦ convexOn_finset_sum hD fun j _ ↦
      convexOn_finset_sum hD fun k hk ↦
        (convexOn_neg_smooth_rf_of_Ici net S le_rfl i j hk).smul (hτ k)
  exact (h1.add h2).add h3

/-- When `eh.b ≤ eh.P₀` and `0 ≤ τ`, the fixed-set NOMA objective `nomaFixedObj S q tMTCD τ`
is convex in `(q, tMTCD)` on `{ eh.P₀ ≤ RF } ∧ { 0 < tMTCD }`. -/
theorem convexOn_nomaFixedObj (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    {τ : Fin net.K → ℝ} (hτ : ∀ k, 0 ≤ τ k) (hb : net.eh.b ≤ net.eh.P₀) :
    ConvexOn ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
        (∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF x.1 k i j) ∧ (∀ i, 0 < x.2 i)}
      fun x ↦ net.nomaFixedObj S x.1 x.2 τ :=
  (convexOn_nomaFixedObj_Ici_b net S hτ).subset
    (fun _ hx ↦ ⟨fun i j k hk ↦ hb.trans (hx.1 i j k hk), hx.2⟩)
    (convex_nomaIciDomain net S net.eh.P₀)

private lemma convex_nomaFixedFeasible_on_Ici (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) {τ : Fin net.K → ℝ} (hτ : ∀ k, 0 ≤ τ k)
    {r₀ : ℝ} (hr₀ : net.eh.b ≤ r₀) :
    Convex ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
      net.IsNomaFixedFeasible S x.1 x.2 τ ∧
        ∀ i j, ∀ k ∈ S ⟨i, j⟩, r₀ ≤ net.nomaReceivedRF x.1 k i j} := by
  let D := {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
    (∀ i j, ∀ k ∈ S ⟨i, j⟩, r₀ ≤ net.nomaReceivedRF x.1 k i j) ∧ (∀ i, 0 < x.2 i)}
  have hD : Convex ℝ D := convex_nomaIciDomain net S r₀
  let S_rate : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) :=
    {x | ∀ k r, ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τ k)) - 1) *
      net.nomaMtcgInterf x.1 k r ≤ net.gainBS k r * x.1 ⟨k, r⟩}
  let S_eh : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) :=
    ⋂ (i : net.MTCG) (j : Fin (net.m i)), {x ∈ D |
      net.nomaMtcdOptEnergy i j (x.2 i) + ∑ k ∈ S ⟨i, j⟩,
        τ k • (-net.eh.smooth (net.nomaReceivedRF x.1 k i j)) ≤ 0}
  let S_time : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) :=
    {x | (∑ i : net.MTCG, x.2 i) + (∑ k : Fin net.K, τ k) ≤ net.T}
  let S_pmax : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) :=
    ⋂ (i : net.MTCG) (j : Fin (net.m i)),
      {x ∈ D | net.nomaMtcdOptPower i j (x.2 i) ≤ net.Pmax i j}
  let S_qbox : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) := {x | ∀ i, 0 ≤ x.1 i ∧ x.1 i ≤ net.Qmax i}
  let S_P0 : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) :=
    {x | ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF x.1 k i j}
  let S_τpos : Set ((net.MTCG → ℝ) × (net.MTCG → ℝ)) := {x | ∀ k, 0 < τ k}
  have hS_rate : Convex ℝ S_rate := fun x hx y hy a b ha hb hab k r ↦ by
    have hx' := hx k r; have hy' := hy k r
    rw [NetworkModel.nomaMtcgInterf_def] at hx' hy' ⊢
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    set c : ℝ := (2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τ k)) - 1
    have hsum_eq : ∑ s ∈ Finset.Ioi r, net.gainBS k s * (a * x.1 ⟨k, s⟩ + b * y.1 ⟨k, s⟩) =
        a * (∑ s ∈ Finset.Ioi r, net.gainBS k s * x.1 ⟨k, s⟩) +
          b * (∑ s ∈ Finset.Ioi r, net.gainBS k s * y.1 ⟨k, s⟩) := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum_eq]
    calc c * (a * ∑ s ∈ Finset.Ioi r, net.gainBS k s * x.1 ⟨k, s⟩ +
            b * ∑ s ∈ Finset.Ioi r, net.gainBS k s * y.1 ⟨k, s⟩ + net.σSq)
        = a * (c * ((∑ s ∈ Finset.Ioi r, net.gainBS k s * x.1 ⟨k, s⟩) + net.σSq)) +
            b * (c * ((∑ s ∈ Finset.Ioi r, net.gainBS k s * y.1 ⟨k, s⟩) + net.σSq)) := by
          linear_combination -c * net.σSq * hab
      _ ≤ a * (net.gainBS k r * x.1 ⟨k, r⟩) + b * (net.gainBS k r * y.1 ⟨k, r⟩) :=
          add_le_add (mul_le_mul_of_nonneg_left hx' ha) (mul_le_mul_of_nonneg_left hy' hb)
      _ = net.gainBS k r * (a * x.1 ⟨k, r⟩ + b * y.1 ⟨k, r⟩) := by ring
  have hS_eh : Convex ℝ S_eh := convex_iInter fun i ↦ convex_iInter fun j ↦
    ((convexOn_prodSnd_proj hD (convexOn_nomaMtcdOptEnergy net i j) i
      fun _ hx ↦ hx.2 i).add (convexOn_finset_sum hD fun k hk ↦
        (convexOn_neg_smooth_rf_of_Ici net S hr₀ i j hk).smul (hτ k))).convex_le 0
  have hS_time : Convex ℝ S_time := fun x hx y hy a b ha hb hab ↦ by
    simp only [S_time, mem_ofPred_eq, Prod.snd_add, Prod.smul_snd, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul] at hx hy ⊢
    rw [show ∑ i : net.MTCG, (a * x.2 i + b * y.2 i) =
        a * ∑ i, x.2 i + b * ∑ i, y.2 i by simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]]
    calc a * ∑ i, x.2 i + b * ∑ i, y.2 i + ∑ k, τ k
        = a * ((∑ i, x.2 i) + ∑ k, τ k) + b * ((∑ i, y.2 i) + ∑ k, τ k) := by
          linear_combination -(∑ k, τ k) * hab
      _ ≤ a * net.T + b * net.T :=
          add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
      _ = net.T := Convex.combo_self hab net.T
  have hS_pmax : Convex ℝ S_pmax := convex_iInter fun i ↦ convex_iInter fun j ↦
    (convexOn_prodSnd_proj hD (convexOn_nomaMtcdOptPower net i j) i
      fun _ hx ↦ hx.2 i).convex_le (net.Pmax i j)
  have hS_qbox : Convex ℝ S_qbox := fun x hx y hy a b ha hb hab i ↦ by
    simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (hx i).1) (mul_nonneg hb (hy i).1),
      (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
        (mul_le_mul_of_nonneg_left (hy i).2 hb)).trans_eq (Convex.combo_self hab (net.Qmax i))⟩
  have hS_τpos : Convex ℝ S_τpos := by
    by_cases h : ∀ k, 0 < τ k
    · rw [show S_τpos = univ from by ext x; simp [S_τpos, h]]; exact convex_univ
    · rw [show S_τpos = ∅ from by ext x; simp [S_τpos, h]]; exact convex_empty
  have hset : {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
      net.IsNomaFixedFeasible S x.1 x.2 τ ∧
        ∀ i j, ∀ k ∈ S ⟨i, j⟩, r₀ ≤ net.nomaReceivedRF x.1 k i j} =
      S_rate ∩ S_eh ∩ S_time ∩ S_pmax ∩ S_qbox ∩ S_P0 ∩ S_τpos := by
    ext x; simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq,
      NetworkModel.isNomaFixedFeasible_iff, S_rate, S_eh, S_time, S_pmax, S_qbox, S_P0, S_τpos, D,
      smul_eq_mul, mul_neg, Finset.sum_neg_distrib, add_neg_le_iff_le_add, zero_add]
    have i₀ : net.MTCG := Classical.arbitrary net.MTCG
    have j₀ : Fin (net.m i₀) := ⟨0, net.m_pos i₀⟩
    constructor
    · rintro ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hr⟩
      exact ⟨⟨⟨⟨⟨⟨h1, fun i j ↦ ⟨⟨hr, h7⟩, h2 i j⟩⟩, h4⟩, fun i j ↦ ⟨⟨hr, h7⟩, h5 i j⟩⟩, h6⟩,
        h3⟩, h8⟩
    · rintro ⟨⟨⟨⟨⟨⟨h1, h2⟩, h4⟩, h5⟩, h6⟩, h3⟩, h8⟩
      exact ⟨⟨h1, fun i j ↦ (h2 i j).2, h3, h4, fun i j ↦ (h5 i j).2, h6, (h2 i₀ j₀).1.2, h8⟩,
        (h2 i₀ j₀).1.1⟩
  rw [hset]
  exact (((((hS_rate.inter hS_eh).inter hS_time).inter hS_pmax).inter hS_qbox).inter
    (convex_nomaRF_ge net S net.eh.P₀)).inter hS_τpos

/-- Local convexity of the fixed-set NOMA feasible set intersected with `eh.b ≤ RF`. -/
theorem convex_nomaFixedFeasible_inter_Ici_b (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) (τ : Fin net.K → ℝ) :
    Convex ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
      net.IsNomaFixedFeasible S x.1 x.2 τ ∧
        ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.b ≤ net.nomaReceivedRF x.1 k i j} := by
  by_cases hτ : ∀ k, 0 < τ k
  · exact convex_nomaFixedFeasible_on_Ici net S (fun k ↦ (hτ k).le) le_rfl
  · rw [show {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) |
        net.IsNomaFixedFeasible S x.1 x.2 τ ∧
          ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.b ≤ net.nomaReceivedRF x.1 k i j} = ∅ from by
      ext x; simp only [mem_ofPred_eq, NetworkModel.isNomaFixedFeasible_iff,
        mem_empty_iff_false, iff_false, not_and]
      exact fun hx _ ↦ hτ hx.2.2.2.2.2.2.2]
    exact convex_empty

/-- When `eh.b ≤ eh.P₀`, the fixed-set NOMA feasible set w.r.t. `(q, tMTCD)` is convex for every
cluster-duration vector `τ`. -/
theorem convex_nomaFixedFeasible (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (τ : Fin net.K → ℝ) (hb : net.eh.b ≤ net.eh.P₀) :
    Convex ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | net.IsNomaFixedFeasible S x.1 x.2 τ} := by
  by_cases hτ : ∀ k, 0 < τ k
  · rw [show {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | net.IsNomaFixedFeasible S x.1 x.2 τ} =
        {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | net.IsNomaFixedFeasible S x.1 x.2 τ ∧
          ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF x.1 k i j} from by
      ext x; simp only [mem_ofPred_eq, NetworkModel.isNomaFixedFeasible_iff]
      exact ⟨fun hx ↦ ⟨hx, hx.2.2.1⟩, fun hx ↦ hx.1⟩]
    exact convex_nomaFixedFeasible_on_Ici net S (fun k ↦ (hτ k).le) hb
  · rw [show {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | net.IsNomaFixedFeasible S x.1 x.2 τ} = ∅
        from by
      ext x; simp only [mem_ofPred_eq, NetworkModel.isNomaFixedFeasible_iff,
        mem_empty_iff_false, iff_false]
      exact fun hx ↦ hτ hx.2.2.2.2.2.2.2]
    exact convex_empty

/-- When `eh.b ≤ eh.P₀`, `nomaFixedObj S x.1 x.2 τ` is convex on the fixed-set feasible set
`{x | net.IsNomaFixedFeasible S x.1 x.2 τ}`. -/
theorem convexOn_nomaFixedObj_feasible (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (τ : Fin net.K → ℝ) (hb : net.eh.b ≤ net.eh.P₀) :
    ConvexOn ℝ {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | net.IsNomaFixedFeasible S x.1 x.2 τ}
      (fun x ↦ net.nomaFixedObj S x.1 x.2 τ) := by
  by_cases hτ : ∀ k, 0 ≤ τ k
  · exact (convexOn_nomaFixedObj net S hτ hb).subset
      (fun _ hx ↦ ⟨hx.2.2.1, hx.tMTCD_pos⟩) (convex_nomaFixedFeasible net S τ hb)
  · rw [show {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) | net.IsNomaFixedFeasible S x.1 x.2 τ} = ∅
        from by
      ext x; simp only [mem_ofPred_eq, NetworkModel.isNomaFixedFeasible_iff,
        mem_empty_iff_false, iff_false]
      exact fun hx ↦ hτ fun k ↦ (hx.2.2.2.2.2.2.2 k).le]
    exact ⟨convex_empty, by simp⟩

/-- Whenever `eh.P₀ < eh.b`, `-eh.smooth` fails to be convex on `[eh.P₀, ∞)` because
`eh.smooth` is strictly convex on `[eh.P₀, eh.b]`. -/
theorem not_convexOn_neg_smooth_Ici_P0_of_lt (eh : EHParams) (hlt : eh.P₀ < eh.b) :
    ¬ ConvexOn ℝ (Ici eh.P₀) (fun x ↦ -eh.smooth x) := fun hconv ↦
  not_lt_of_ge
    (hconv.2 (le_rfl : eh.P₀ ≤ eh.P₀) hlt.le (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
    ((neg_strictConcaveOn_iff.mpr eh.strictConvexOn_smooth_Iic_b).2
      hlt.le (le_rfl : eh.b ≤ eh.b) hlt.ne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num))

/-! ### 3. Theorem 3, Part 2: LP Equivalence w.r.t. `τ` -/

/-- Row index type for the inequality-form LP in `τ = (t_{N+1}, ..., t_{N+K})`. -/
abbrev NomaTauLPRow (net : NetworkModel) : Type := net.MTCG ⊕ net.MTCD ⊕ Unit

/-- Per-second achievable MTCG NOMA throughput `B log₂(1 + |h_{kr}|² q_{kr} / I_{kr}(q))`. -/
noncomputable def nomaMtcgAchRate (net : NetworkModel) (q : net.MTCG → ℝ) (k : Fin net.K)
    (r : Fin (net.c k)) : ℝ :=
  net.B * Real.logb 2 (1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r)

lemma nomaMtcgAchRate_def (net : NetworkModel) (q : net.MTCG → ℝ) (k : Fin net.K)
    (r : Fin (net.c k)) :
    nomaMtcgAchRate net q k r =
      net.B * Real.logb 2 (1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r) := by rfl

/-- Inequality-form LP constraint matrix `A` for `τ : Fin net.K → ℝ` (`b ≤ A *ᵥ τ`). -/
noncomputable def nomaTauLPMatrix (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) : Matrix (NomaTauLPRow net) (Fin net.K) ℝ :=
  Matrix.of fun row k' ↦ match row with
    | .inl ⟨k, r⟩ => if k' = k then nomaMtcgAchRate net q k r else 0
    | .inr (.inl d) => if k' ∈ S d then net.eh.smooth (net.nomaReceivedRF q k' d.1 d.2) else 0
    | .inr (.inr ()) => -1

/-- Inequality-form LP lower-bound vector `b` for `τ` (`b ≤ A *ᵥ τ`). -/
noncomputable def nomaTauLPBound (net : NetworkModel) (tMTCD : net.MTCG → ℝ) :
    NomaTauLPRow net → ℝ
  | .inl i => net.mtcgPayload i
  | .inr (.inl d) => net.nomaMtcdOptEnergy d.1 d.2 (tMTCD d.1)
  | .inr (.inr ()) => (∑ i : net.MTCG, tMTCD i) - net.T

/-- Linear objective cost vector `c` in `τ` for `nomaFixedObj`. -/
noncomputable def nomaTauLPCost (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) : Fin net.K → ℝ :=
  fun k ↦ (∑ r : Fin (net.c k), (q ⟨k, r⟩ / net.ξ + net.QC)) -
    ∑ d : net.MTCD, if k ∈ S d then net.eh.smooth (net.nomaReceivedRF q k d.1 d.2) else 0

/-- Constant MTCD energy offset of `nomaFixedObj` independent of `τ`. -/
noncomputable def nomaFixedConstObj (net : NetworkModel) (tMTCD : net.MTCG → ℝ) : ℝ :=
  ∑ i : net.MTCG, net.nomaGroupOptEnergy i (tMTCD i)

/-- Decomposition of `nomaFixedObj` as
`nomaFixedConstObj net tMTCD + nomaTauLPCost net S q ⬝ᵥ τ`. -/
theorem nomaFixedObj_eq_const_add_dotProduct (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) (q tMTCD : net.MTCG → ℝ) (τ : Fin net.K → ℝ) :
    net.nomaFixedObj S q tMTCD τ =
      nomaFixedConstObj net tMTCD + nomaTauLPCost net S q ⬝ᵥ τ := by
  rw [NetworkModel.nomaFixedObj_def, nomaFixedConstObj, dotProduct]
  have hcost : ∑ k : Fin net.K, nomaTauLPCost net S q k * τ k =
      (∑ k : Fin net.K, ∑ r : Fin (net.c k), τ k * (q ⟨k, r⟩ / net.ξ + net.QC)) -
        ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
          τ k * net.eh.smooth (net.nomaReceivedRF q k i j) := by
    simp only [nomaTauLPCost, sub_mul, Finset.sum_sub_distrib, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    · rw [Finset.sum_comm, Fintype.sum_sigma (f := fun d : net.MTCD ↦ ∑ k : Fin net.K,
          (if k ∈ S d then net.eh.smooth (net.nomaReceivedRF q k d.1 d.2) else 0) * τ k)]
      apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _
      simp_rw [ite_mul, zero_mul, Finset.sum_ite_mem Finset.univ (S ⟨i, j⟩), Finset.univ_inter]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  rw [hcost, add_sub_assoc]

private lemma nomaTauLPMatrix_mulVec_inl (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (q : net.MTCG → ℝ) (τ : Fin net.K → ℝ) (k : Fin net.K) (r : Fin (net.c k)) :
    (nomaTauLPMatrix net S q *ᵥ τ) (.inl ⟨k, r⟩) = nomaMtcgAchRate net q k r * τ k := by
  simp [nomaTauLPMatrix, Matrix.mulVec, dotProduct]

private lemma nomaTauLPMatrix_mulVec_inr_inl (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) (q : net.MTCG → ℝ) (τ : Fin net.K → ℝ) (d : net.MTCD) :
    (nomaTauLPMatrix net S q *ᵥ τ) (.inr (.inl d)) =
      ∑ k ∈ S d, τ k * net.eh.smooth (net.nomaReceivedRF q k d.1 d.2) := by
  simp only [nomaTauLPMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul,
    ← Finset.sum_filter]
  exact Finset.sum_congr (by ext k; simp) fun _ _ ↦ mul_comm _ _

private lemma nomaTauLPMatrix_mulVec_inr_inr (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) (q : net.MTCG → ℝ) (τ : Fin net.K → ℝ) :
    (nomaTauLPMatrix net S q *ᵥ τ) (.inr (.inr ())) = -∑ k : Fin net.K, τ k := by
  simp [nomaTauLPMatrix, Matrix.mulVec, dotProduct]

private lemma nomaMtcgRate_iff_linear_tau (net : NetworkModel) {q : net.MTCG → ℝ}
    (hq : ∀ i, 0 ≤ q i) {τ : Fin net.K → ℝ} (k : Fin net.K) (r : Fin (net.c k)) :
    (0 < τ k ∧ ((2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τ k)) - 1) *
        net.nomaMtcgInterf q k r ≤ net.gainBS k r * q ⟨k, r⟩) ↔
      (0 ≤ τ k ∧ net.mtcgPayload ⟨k, r⟩ ≤ nomaMtcgAchRate net q k r * τ k) := by
  have hI : 0 < net.nomaMtcgInterf q k r := net.nomaMtcgInterf_pos hq k r
  have harg : 0 < 1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r := by
    have := mul_nonneg (net.gainBS_pos k r).le (hq ⟨k, r⟩); linarith [div_nonneg this hI.le]
  constructor
  · rintro ⟨hτk, hr⟩
    have hpow : (2 : ℝ) ^ (net.mtcgPayload ⟨k, r⟩ / (net.B * τ k)) ≤
        1 + net.gainBS k r * q ⟨k, r⟩ / net.nomaMtcgInterf q k r := by
      have := (le_div_iff₀ hI).mpr hr; linarith
    rw [nomaMtcgAchRate_def]
    exact ⟨hτk.le, ((div_le_iff₀ (mul_pos net.B_pos hτk)).mp
      ((Real.le_logb_iff_rpow_le one_lt_two harg).mpr hpow)).trans_eq (by ring)⟩
  · rintro ⟨hτk_nonneg, hlin⟩
    have hτk : 0 < τ k := by
      rcases eq_or_lt_of_le hτk_nonneg with h0 | hpos
      · exfalso; rw [← h0, mul_zero] at hlin; exact not_le_of_gt (net.mtcgPayload_pos ⟨k, r⟩) hlin
      · exact hpos
    rw [nomaMtcgAchRate_def] at hlin
    have hpow := (Real.le_logb_iff_rpow_le one_lt_two harg).mp
      ((div_le_iff₀ (mul_pos net.B_pos hτk)).mpr (hlin.trans_eq (by ring)))
    exact ⟨hτk, (le_div_iff₀ hI).mp (by linarith)⟩

/-- Equivalence between fixed-`(q, tMTCD, S)` cluster-duration feasibility in `τ` and
inequality-form linear-program primal feasibility. -/
theorem nomaFixedFeasible_tau_iff_isIneqPrimalFeasible (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) {q tMTCD : net.MTCG → ℝ}
    (hS : ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j)
    (hp : ∀ i j, net.nomaMtcdOptPower i j (tMTCD i) ≤ net.Pmax i j)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ net.Qmax i) (ht : ∀ i, 0 < tMTCD i) (τ : Fin net.K → ℝ) :
    net.IsNomaFixedFeasible S q tMTCD τ ↔
      LinearProgramming.IsIneqPrimalFeasible (nomaTauLPMatrix net S q)
        (nomaTauLPBound net tMTCD) τ := by
  rw [NetworkModel.isNomaFixedFeasible_iff, LinearProgramming.isIneqPrimalFeasible_iff]
  have hq0 : ∀ i, 0 ≤ q i := fun i ↦ (hq i).1
  constructor
  · rintro ⟨hrate, heh, _, htime, _, _, _, hτ⟩
    refine ⟨fun row ↦ ?_, fun k ↦ (hτ k).le⟩
    rcases row with ⟨k, r⟩ | ⟨⟨i, j⟩ | ⟨⟩⟩
    · rw [nomaTauLPMatrix_mulVec_inl, nomaTauLPBound]
      exact ((nomaMtcgRate_iff_linear_tau net hq0 k r).mp ⟨hτ k, hrate k r⟩).2
    · rw [nomaTauLPMatrix_mulVec_inr_inl, nomaTauLPBound]; exact heh i j
    · rw [nomaTauLPMatrix_mulVec_inr_inr, nomaTauLPBound]; linarith
  · rintro ⟨hrow, hτ⟩
    have hrate_lin : ∀ k r, net.mtcgPayload ⟨k, r⟩ ≤ nomaMtcgAchRate net q k r * τ k :=
      fun k r ↦ by simpa [nomaTauLPMatrix_mulVec_inl, nomaTauLPBound] using hrow (.inl ⟨k, r⟩)
    refine ⟨fun k r ↦ ((nomaMtcgRate_iff_linear_tau net hq0 k r).mpr ⟨hτ k, hrate_lin k r⟩).2,
      fun i j ↦ by
        simpa [nomaTauLPMatrix_mulVec_inr_inl, nomaTauLPBound] using hrow (.inr (.inl ⟨i, j⟩)),
      hS, ?_, hp, hq, ht, fun k ↦ ((nomaMtcgRate_iff_linear_tau net hq0 k
        ⟨0, net.c_pos k⟩).mpr ⟨hτ k, hrate_lin k ⟨0, net.c_pos k⟩⟩).1⟩
    have htime := hrow (Sum.inr (Sum.inr ()))
    rw [nomaTauLPMatrix_mulVec_inr_inr, nomaTauLPBound] at htime; linarith

/-- Equivalence between fixed-`(q, tMTCD, S)` cluster-duration optimality in `τ` and
inequality-form linear-program primal optimality. -/
theorem nomaFixedOptimal_tau_iff_isIneqPrimalOptimal (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) {q tMTCD : net.MTCG → ℝ}
    (hS : ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j)
    (hp : ∀ i j, net.nomaMtcdOptPower i j (tMTCD i) ≤ net.Pmax i j)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ net.Qmax i) (ht : ∀ i, 0 < tMTCD i) (τ : Fin net.K → ℝ) :
    (net.IsNomaFixedFeasible S q tMTCD τ ∧
      ∀ τ', net.IsNomaFixedFeasible S q tMTCD τ' →
        net.nomaFixedObj S q tMTCD τ ≤ net.nomaFixedObj S q tMTCD τ') ↔
      LinearProgramming.IsIneqPrimalOptimal (nomaTauLPMatrix net S q)
        (nomaTauLPBound net tMTCD) (nomaTauLPCost net S q) τ := by
  have hfeas := fun τ' ↦ nomaFixedFeasible_tau_iff_isIneqPrimalFeasible net S hS hp hq ht τ'
  rw [LinearProgramming.isIneqPrimalOptimal_iff, hfeas τ]
  refine and_congr_right fun _ ↦ forall_congr' fun τ' ↦ ?_
  rw [← hfeas τ', nomaFixedObj_eq_const_add_dotProduct, nomaFixedObj_eq_const_add_dotProduct]
  exact ⟨fun h h' ↦ le_of_add_le_add_left (h h'), fun h h' ↦ add_le_add_right (h h') _⟩

/-- Existence of primal-optimal cluster durations `τ*` and an optimal dual certificate with
zero duality gap whenever the fixed-`(q, tMTCD, S)` subproblem is feasible. -/
theorem exists_nomaTauOptimal_and_dual_of_feasible (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K)) {q tMTCD : net.MTCG → ℝ}
    (hS : ∀ i j, ∀ k ∈ S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF q k i j)
    (hp : ∀ i j, net.nomaMtcdOptPower i j (tMTCD i) ≤ net.Pmax i j)
    (hq : ∀ i, 0 ≤ q i ∧ q i ≤ net.Qmax i) (ht : ∀ i, 0 < tMTCD i)
    (hfeas : ∃ τ₀, net.IsNomaFixedFeasible S q tMTCD τ₀) :
    ∃ (τStar : Fin net.K → ℝ) (yStar : NomaTauLPRow net → ℝ),
      net.IsNomaFixedFeasible S q tMTCD τStar ∧
        (∀ τ', net.IsNomaFixedFeasible S q tMTCD τ' →
          net.nomaFixedObj S q tMTCD τStar ≤ net.nomaFixedObj S q tMTCD τ') ∧
        LinearProgramming.IsIneqDualOptimal (nomaTauLPMatrix net S q) (nomaTauLPBound net tMTCD)
          (nomaTauLPCost net S q) yStar ∧
        nomaTauLPCost net S q ⬝ᵥ τStar = nomaTauLPBound net tMTCD ⬝ᵥ yStar := by
  obtain ⟨τ₀, hτ₀⟩ := hfeas
  have hP : ∃ τ₀, LinearProgramming.IsIneqPrimalFeasible (nomaTauLPMatrix net S q)
      (nomaTauLPBound net tMTCD) τ₀ :=
    ⟨τ₀, (nomaFixedFeasible_tau_iff_isIneqPrimalFeasible net S hS hp hq ht τ₀).mp hτ₀⟩
  let L : ℝ := -∑ k : Fin net.K, |nomaTauLPCost net S q k| * net.T
  have hbdd : BddBelow ((nomaTauLPCost net S q ⬝ᵥ ·) ''
      {τ' | LinearProgramming.IsIneqPrimalFeasible (nomaTauLPMatrix net S q)
        (nomaTauLPBound net tMTCD) τ'}) := by
    refine ⟨L, ?_⟩; rintro _ ⟨τ', hτ', rfl⟩
    have hτ'F := (nomaFixedFeasible_tau_iff_isIneqPrimalFeasible net S hS hp hq ht τ').mpr hτ'
    have hsum_le : ∑ k : Fin net.K, τ' k ≤ net.T := by
      have : 0 ≤ ∑ i : net.MTCG, tMTCD i := Finset.sum_nonneg fun i _ ↦ (ht i).le
      linarith [hτ'F.2.2.2.1]
    have hneg : -(nomaTauLPCost net S q ⬝ᵥ τ') ≤ -L := by
      rw [dotProduct, ← Finset.sum_neg_distrib, show -L = ∑ k : Fin net.K,
        |nomaTauLPCost net S q k| * net.T by simp [L]]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have h1 := neg_le_abs (nomaTauLPCost net S q k * τ' k)
      rw [abs_mul, abs_of_nonneg (hτ'F.tMTCG_pos k).le] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left ((Finset.single_le_sum
        (fun j _ ↦ (hτ'F.tMTCG_pos j).le) (Finset.mem_univ k)).trans hsum_le) (abs_nonneg _))
    linarith
  obtain ⟨τStar, yStar, hτStar, hyStar, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_bddBelow hP hbdd
  have hopt := (nomaFixedOptimal_tau_iff_isIneqPrimalOptimal net S hS hp hq ht τStar).mpr hτStar
  exact ⟨τStar, yStar, hopt.1, hopt.2, hyStar, hgap⟩

/-! ### 4. Algorithm 1 (`IPCTA-NOMA`) and Repaired Theorem 4 -/

/-- Iteration state `(q, tMTCD, tMTCG, S, obj)` of the iterative power control and time
allocation procedure `IPCTA-NOMA`. -/
@[ext]
structure IpctaNomaState (net : NetworkModel) where
  /-- Current MTCG transmit power vector `q^{(v)}`. -/
  q : net.MTCG → ℝ
  /-- Current MTCD-to-MTCG NOMA phase durations `t_1^{(v)}, ..., t_N^{(v)}`. -/
  tMTCD : net.MTCG → ℝ
  /-- Current MTCG-to-BS cluster phase durations `t_{N+1}^{(v)}, ..., t_{N+K}^{(v)}`. -/
  tMTCG : Fin net.K → ℝ
  /-- Current active energy-harvesting cluster sets `S_{ij}^{(v)}`. -/
  S : net.MTCD → Finset (Fin net.K)
  /-- Current fixed-set objective value `U_{Obj}^{(v)}`. -/
  obj : ℝ

namespace IpctaNomaState

/-- Full `NetworkModel.NomaPlan` induced by an `IpctaNomaState` via `nomaMtcdOptPower`. -/
noncomputable def toNomaPlan {net : NetworkModel} (s : IpctaNomaState net) :
    NetworkModel.NomaPlan net :=
  nomaFixedFeasible_toNomaPlan net s.q s.tMTCD s.tMTCG

lemma toNomaPlan_def {net : NetworkModel} (s : IpctaNomaState net) :
    s.toNomaPlan = nomaFixedFeasible_toNomaPlan net s.q s.tMTCD s.tMTCG := by rfl

/-- Feasibility invariant: `(q, tMTCD, tMTCG)` is fixed-set feasible for `S` and `obj` matches. -/
def IsFeasible {net : NetworkModel} (s : IpctaNomaState net) : Prop :=
  net.IsNomaFixedFeasible s.S s.q s.tMTCD s.tMTCG ∧
    s.obj = net.nomaFixedObj s.S s.q s.tMTCD s.tMTCG

lemma isFeasible_def {net : NetworkModel} (s : IpctaNomaState net) :
    s.IsFeasible = (net.IsNomaFixedFeasible s.S s.q s.tMTCD s.tMTCG ∧
      s.obj = net.nomaFixedObj s.S s.q s.tMTCD s.tMTCG) := by rfl

@[simp] lemma isFeasible_iff {net : NetworkModel} (s : IpctaNomaState net) :
    s.IsFeasible ↔ net.IsNomaFixedFeasible s.S s.q s.tMTCD s.tMTCG ∧
      s.obj = net.nomaFixedObj s.S s.q s.tMTCD s.tMTCG := Iff.rfl

end IpctaNomaState

/-- Single inner block-coordinate descent substep of `IPCTA-NOMA` at fixed active sets `S`. -/
def IsIpctaInnerSubstep (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (x₁ x₂ : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ)) : Prop :=
  (x₂.2.2 = x₁.2.2 ∧ net.IsNomaFixedFeasible S x₂.1 x₂.2.1 x₂.2.2 ∧
    ∀ q' t', net.IsNomaFixedFeasible S q' t' x₁.2.2 →
      net.nomaFixedObj S x₂.1 x₂.2.1 x₂.2.2 ≤ net.nomaFixedObj S q' t' x₁.2.2) ∨
  (x₂.1 = x₁.1 ∧ x₂.2.1 = x₁.2.1 ∧ net.IsNomaFixedFeasible S x₂.1 x₂.2.1 x₂.2.2 ∧
    ∀ τ', net.IsNomaFixedFeasible S x₁.1 x₁.2.1 τ' →
      net.nomaFixedObj S x₂.1 x₂.2.1 x₂.2.2 ≤ net.nomaFixedObj S x₁.1 x₁.2.1 τ')

lemma isIpctaInnerSubstep_def (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    (x₁ x₂ : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ)) :
    IsIpctaInnerSubstep net S x₁ x₂ =
      ((x₂.2.2 = x₁.2.2 ∧ net.IsNomaFixedFeasible S x₂.1 x₂.2.1 x₂.2.2 ∧
        ∀ q' t', net.IsNomaFixedFeasible S q' t' x₁.2.2 →
          net.nomaFixedObj S x₂.1 x₂.2.1 x₂.2.2 ≤ net.nomaFixedObj S q' t' x₁.2.2) ∨
      (x₂.1 = x₁.1 ∧ x₂.2.1 = x₁.2.1 ∧ net.IsNomaFixedFeasible S x₂.1 x₂.2.1 x₂.2.2 ∧
        ∀ τ', net.IsNomaFixedFeasible S x₁.1 x₁.2.1 τ' →
          net.nomaFixedObj S x₂.1 x₂.2.1 x₂.2.2 ≤ net.nomaFixedObj S x₁.1 x₁.2.1 τ')) := by rfl

/-- Any finite chain of inner BCD substeps preserves feasibility and non-increases
`nomaFixedObj`. -/
theorem reflTransGen_isIpctaInnerSubstep_feasible_and_le (net : NetworkModel)
    (S : net.MTCD → Finset (Fin net.K))
    {x₁ x₂ : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ)}
    (hstep : Relation.ReflTransGen (IsIpctaInnerSubstep net S) x₁ x₂)
    (hfeas : net.IsNomaFixedFeasible S x₁.1 x₁.2.1 x₁.2.2) :
    net.IsNomaFixedFeasible S x₂.1 x₂.2.1 x₂.2.2 ∧
      net.nomaFixedObj S x₂.1 x₂.2.1 x₂.2.2 ≤ net.nomaFixedObj S x₁.1 x₁.2.1 x₁.2.2 := by
  induction hstep with
  | refl => exact ⟨hfeas, le_rfl⟩
  | @tail b c _ hxy ih =>
    rcases hxy with ⟨hτ, hf, hmin⟩ | ⟨hq, ht, hf, hmin⟩
    · exact ⟨hf, (hmin _ _ (hτ ▸ ih.1)).trans ih.2⟩
    · exact ⟨hf, (hmin b.2.2 ih.1).trans ih.2⟩

/-- Outer iteration relation of `IPCTA-NOMA` updating `S` to the closed active set
`nomaActiveEHSet`. -/
def IsIpctaNomaStep (net : NetworkModel) (prev next : IpctaNomaState net) : Prop :=
  net.IsNomaFixedFeasible prev.S next.q next.tMTCD next.tMTCG ∧
    net.nomaFixedObj prev.S next.q next.tMTCD next.tMTCG ≤
      net.nomaFixedObj prev.S prev.q prev.tMTCD prev.tMTCG ∧
    next.S = nomaActiveEHSet net next.q ∧
    next.obj = net.nomaFixedObj next.S next.q next.tMTCD next.tMTCG

lemma isIpctaNomaStep_def (net : NetworkModel) (prev next : IpctaNomaState net) :
    IsIpctaNomaStep net prev next =
      (net.IsNomaFixedFeasible prev.S next.q next.tMTCD next.tMTCG ∧
        net.nomaFixedObj prev.S next.q next.tMTCD next.tMTCG ≤
          net.nomaFixedObj prev.S prev.q prev.tMTCD prev.tMTCG ∧
        next.S = nomaActiveEHSet net next.q ∧
        next.obj = net.nomaFixedObj next.S next.q next.tMTCD next.tMTCG) := by rfl

@[simp] lemma isIpctaNomaStep_iff {net : NetworkModel} {prev next : IpctaNomaState net} :
    IsIpctaNomaStep net prev next ↔
      net.IsNomaFixedFeasible prev.S next.q next.tMTCD next.tMTCG ∧
        net.nomaFixedObj prev.S next.q next.tMTCD next.tMTCG ≤
          net.nomaFixedObj prev.S prev.q prev.tMTCD prev.tMTCG ∧
        next.S = nomaActiveEHSet net next.q ∧
        next.obj = net.nomaFixedObj next.S next.q next.tMTCD next.tMTCG := Iff.rfl

/-- Any finite inner BCD chain followed by the closed active-set update satisfies
`IsIpctaNomaStep`. -/
theorem isIpctaNomaStep_of_innerBcdChain (net : NetworkModel) (prev : IpctaNomaState net)
    (hprev : prev.IsFeasible) {x : (net.MTCG → ℝ) × (net.MTCG → ℝ) × (Fin net.K → ℝ)}
    (hchain : Relation.ReflTransGen (IsIpctaInnerSubstep net prev.S)
      (prev.q, prev.tMTCD, prev.tMTCG) x) :
    IsIpctaNomaStep net prev
      { q := x.1, tMTCD := x.2.1, tMTCG := x.2.2, S := nomaActiveEHSet net x.1,
        obj := net.nomaFixedObj (nomaActiveEHSet net x.1) x.1 x.2.1 x.2.2 } := by
  have hres := reflTransGen_isIpctaInnerSubstep_feasible_and_le net prev.S hchain hprev.1
  exact ⟨hres.1, hres.2, rfl, rfl⟩

private lemma ipctaStep_subset_S {net : NetworkModel} {prev next : IpctaNomaState net}
    (hstep : IsIpctaNomaStep net prev next) (i : net.MTCG) (j : Fin (net.m i)) :
    prev.S ⟨i, j⟩ ⊆ next.S ⟨i, j⟩ := fun k hk ↦ by
  rw [hstep.2.2.1, mem_nomaActiveEHSet_iff]; exact hstep.1.active_ge_P0 i j hk

/-- `IsIpctaNomaStep` preserves state feasibility (`IsNomaFixedFeasible next.S ...`). -/
theorem IsIpctaNomaStep.isFeasible {net : NetworkModel} {prev next : IpctaNomaState net}
    (hstep : IsIpctaNomaStep net prev next) : next.IsFeasible := by
  have hS_P0 : ∀ i j, ∀ k ∈ next.S ⟨i, j⟩, net.eh.P₀ ≤ net.nomaReceivedRF next.q k i j :=
    fun i j k hk ↦ by rwa [hstep.2.2.1, mem_nomaActiveEHSet_iff] at hk
  refine ⟨?_, hstep.2.2.2⟩
  rw [NetworkModel.isNomaFixedFeasible_iff]
  refine ⟨hstep.1.1, fun i j ↦ (hstep.1.2.1 i j).trans ?_, hS_P0, hstep.1.2.2.2.1,
    hstep.1.2.2.2.2.1, hstep.1.2.2.2.2.2.1, hstep.1.tMTCD_pos, hstep.1.tMTCG_pos⟩
  exact Finset.sum_le_sum_of_subset_of_nonneg (ipctaStep_subset_S hstep i j) fun k hk _ ↦
    mul_nonneg (hstep.1.tMTCG_pos k).le
      (net.eh.smooth_nonneg_of_nonneg (net.eh.P₀_pos.le.trans (hS_P0 i j k hk)))

/-- `IsIpctaNomaStep` is monotone non-increasing in the objective value `obj`. -/
theorem IsIpctaNomaStep.obj_le {net : NetworkModel} {prev next : IpctaNomaState net}
    (hprev : prev.IsFeasible) (hstep : IsIpctaNomaStep net prev next) : next.obj ≤ prev.obj := by
  have hsum_le :
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ prev.S ⟨i, j⟩,
        next.tMTCG k * net.eh.smooth (net.nomaReceivedRF next.q k i j) ≤
      ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ next.S ⟨i, j⟩,
        next.tMTCG k * net.eh.smooth (net.nomaReceivedRF next.q k i j) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum_of_subset_of_nonneg (ipctaStep_subset_S hstep i j) fun k hk _ ↦ by
        rw [hstep.2.2.1, mem_nomaActiveEHSet_iff] at hk
        exact mul_nonneg (hstep.1.tMTCG_pos k).le
          (net.eh.smooth_nonneg_of_nonneg (net.eh.P₀_pos.le.trans hk))
  rw [hstep.2.2.2, hprev.2, NetworkModel.nomaFixedObj_def, NetworkModel.nomaFixedObj_def]
  exact (sub_le_sub_left hsum_le _).trans (by
    simpa only [NetworkModel.nomaFixedObj_def] using hstep.2.1)

/-- After an `IsIpctaNomaStep`, `next.obj` equals the true NOMA energy `nomaTotalEnergy`. -/
theorem IsIpctaNomaStep.totalEnergy_eq {net : NetworkModel} {prev next : IpctaNomaState net}
    (hstep : IsIpctaNomaStep net prev next) : next.obj = net.nomaTotalEnergy next.toNomaPlan := by
  rw [hstep.2.2.2, hstep.2.2.1, IpctaNomaState.toNomaPlan_def, nomaTotalEnergy_eq_nomaFixedObj]

/-- Every feasible `IpctaNomaState` admits a valid next `IpctaNomaState` via LP minimization in
`τ` and closed active-set update. -/
theorem exists_ipctaNomaStep_of_isFeasible (net : NetworkModel) {prev : IpctaNomaState net}
    (hprev : prev.IsFeasible) : ∃ next : IpctaNomaState net, IsIpctaNomaStep net prev next := by
  have hf := hprev.1
  obtain ⟨τStar, _, hτ_feas, hτ_opt, _, _⟩ :=
    exists_nomaTauOptimal_and_dual_of_feasible net prev.S hf.2.2.1 hf.2.2.2.2.1 hf.2.2.2.2.2.1
      hf.tMTCD_pos ⟨prev.tMTCG, hf⟩
  exact ⟨⟨prev.q, prev.tMTCD, τStar, nomaActiveEHSet net prev.q,
    net.nomaFixedObj (nomaActiveEHSet net prev.q) prev.q prev.tMTCD τStar⟩,
    hτ_feas, hτ_opt prev.tMTCG hf, rfl, rfl⟩

/-- Unconditional finite lower bound on `nomaFixedObj` on any fixed-set feasible tuple. -/
theorem nomaFixedObj_bddBelow_bound (net : NetworkModel) (S : net.MTCD → Finset (Fin net.K))
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) :
    -((Fintype.card net.MTCD : ℝ) * net.T * net.eh.M) ≤ net.nomaFixedObj S q tMTCD tMTCG := by
  rw [NetworkModel.nomaFixedObj_def]
  have h1 : 0 ≤ ∑ i : net.MTCG, net.nomaGroupOptEnergy i (tMTCD i) :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (h.tMTCD_pos i).le
      (add_nonneg (div_nonneg (nomaMtcdOptPower_nonneg net i j (h.tMTCD_pos i)) net.η_pos.le)
        net.PC_nonneg)
  have h2 : 0 ≤ ∑ k : Fin net.K, ∑ r : Fin (net.c k), tMTCG k * (q ⟨k, r⟩ / net.ξ + net.QC) :=
    Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun r _ ↦ mul_nonneg (h.tMTCG_pos k).le
      (add_nonneg (div_nonneg (h.q_nonneg ⟨k, r⟩) net.ξ_pos.le) net.QC_nonneg)
  have hsum_τ : ∑ k : Fin net.K, tMTCG k ≤ net.T := by
    have : 0 ≤ ∑ i : net.MTCG, tMTCD i := Finset.sum_nonneg fun i _ ↦ (h.tMTCD_pos i).le
    linarith [h.2.2.2.1]
  have h3 : ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
      tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j) ≤
      (Fintype.card net.MTCD : ℝ) * net.T * net.eh.M := by
    calc ∑ i : net.MTCG, ∑ j : Fin (net.m i), ∑ k ∈ S ⟨i, j⟩,
            tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j)
        ≤ ∑ i : net.MTCG, ∑ j : Fin (net.m i), net.T * net.eh.M :=
          Finset.sum_le_sum fun _ _ ↦ Finset.sum_le_sum fun _ _ ↦
            ((Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
              (net.eh.smooth_lt_M _).le (h.tMTCG_pos k).le).trans
              (Finset.sum_le_univ_sum_of_nonneg fun k ↦
                mul_nonneg (h.tMTCG_pos k).le net.eh.M_pos.le)).trans
              (by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right hsum_τ net.eh.M_pos.le)
      _ = (Fintype.card net.MTCD : ℝ) * net.T * net.eh.M := by
          rw [← Fintype.sum_sigma (f := fun _ : net.MTCD ↦ net.T * net.eh.M)]
          simp [nsmul_eq_mul, mul_assoc]
  linarith

/-- Under `HasNomaEnergyConservation`, `nomaFixedObj` is nonnegative on every feasible tuple. -/
theorem nomaFixedObj_nonneg_of_conservation (net : NetworkModel)
    (hcons : net.HasNomaEnergyConservation) (S : net.MTCD → Finset (Fin net.K))
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ}
    (h : net.IsNomaFixedFeasible S q tMTCD tMTCG) :
    0 ≤ net.nomaFixedObj S q tMTCD tMTCG := by
  have hE : 0 ≤ net.nomaTotalEnergy (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) := by
    rw [NetworkModel.nomaTotalEnergy_def]
    refine add_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_)
      (Finset.sum_nonneg fun k _ ↦ ?_)
    · exact mul_nonneg (h.tMTCD_pos i).le (add_nonneg
        (div_nonneg (nomaMtcdOptPower_nonneg net i j (h.tMTCD_pos i)) net.η_pos.le) net.PC_nonneg)
    · rw [NetworkModel.nomaClusterEnergy_def, nomaFixedFeasible_toNomaPlan_q,
        nomaFixedFeasible_toNomaPlan_tMTCG]
      have hq_le : ∑ i : net.MTCG, ∑ j : Fin (net.m i),
          net.eh.output (net.nomaReceivedRF q k i j) ≤ ∑ r : Fin (net.c k), q ⟨k, r⟩ := by
        by_cases hpos : ∃ r : Fin (net.c k), 0 < q ⟨k, r⟩
        · exact (hcons k q h.q_nonneg hpos).le
        · push Not at hpos
          have hq0 : ∀ r : Fin (net.c k), q ⟨k, r⟩ = 0 :=
            fun r ↦ le_antisymm (hpos r) (h.q_nonneg ⟨k, r⟩)
          have hout0 : ∀ i j, net.eh.output (net.nomaReceivedRF q k i j) = 0 := fun i j ↦ by
            have hrf0 : net.nomaReceivedRF q k i j = 0 := by
              rw [NetworkModel.nomaReceivedRF_def]
              exact Finset.sum_eq_zero fun r _ ↦ by rw [hq0 r, mul_zero]
            rw [hrf0, net.eh.output_of_lt net.eh.P₀_pos]
          simp [hq0, hout0]
      refine sub_nonneg.mpr ?_
      calc ∑ i : net.MTCG, ∑ j : Fin (net.m i),
              tMTCG k * net.eh.output (net.nomaReceivedRF q k i j)
          = tMTCG k * ∑ i : net.MTCG, ∑ j : Fin (net.m i),
              net.eh.output (net.nomaReceivedRF q k i j) := by simp_rw [← Finset.mul_sum]
        _ ≤ tMTCG k * ∑ r : Fin (net.c k), q ⟨k, r⟩ :=
            mul_le_mul_of_nonneg_left hq_le (h.tMTCG_pos k).le
        _ ≤ tMTCG k * ∑ r : Fin (net.c k), (q ⟨k, r⟩ / net.ξ + net.QC) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦ by
              have hdiv : q ⟨k, r⟩ ≤ q ⟨k, r⟩ / net.ξ := (le_div_iff₀ net.ξ_pos).mpr
                (mul_le_of_le_one_right (h.q_nonneg ⟨k, r⟩) net.ξ_le_one)
              linarith [net.QC_nonneg]) (h.tMTCG_pos k).le
        _ = ∑ r : Fin (net.c k), tMTCG k * (q ⟨k, r⟩ / net.ξ + net.QC) := Finset.mul_sum ..
  exact hE.trans (nomaTotalEnergy_le_nomaFixedObj net S h.2.2.1 fun k ↦ (h.tMTCG_pos k).le)

/-- Every iterate in an `IPCTA-NOMA` sequence remains feasible. -/
theorem ipctaNoma_seq_isFeasible (net : NetworkModel) {seq : ℕ → IpctaNomaState net}
    (h0 : (seq 0).IsFeasible) (hstep : ∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) (v : ℕ) :
    (seq v).IsFeasible := by
  induction v with | zero => exact h0 | succ v _ => exact (hstep v).isFeasible

/-- The objective sequence `v ↦ (seq v).obj` of any `IPCTA-NOMA` execution is antitone. -/
theorem ipctaNoma_obj_antitone (net : NetworkModel) {seq : ℕ → IpctaNomaState net}
    (h0 : (seq 0).IsFeasible) (hstep : ∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) :
    Antitone (fun v ↦ (seq v).obj) :=
  antitone_nat_of_succ_le fun v ↦ (hstep v).obj_le (ipctaNoma_seq_isFeasible net h0 hstep v)

/-- The objective sequence `v ↦ (seq v).obj` is unconditionally bounded below. -/
theorem ipctaNoma_obj_bddBelow (net : NetworkModel) {seq : ℕ → IpctaNomaState net}
    (h0 : (seq 0).IsFeasible) (hstep : ∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) :
    BddBelow (Set.range (fun v ↦ (seq v).obj)) := by
  refine ⟨-((Fintype.card net.MTCD : ℝ) * net.T * net.eh.M), ?_⟩
  rintro _ ⟨v, rfl⟩
  have hv := ipctaNoma_seq_isFeasible net h0 hstep v
  dsimp only; rw [hv.2]; exact nomaFixedObj_bddBelow_bound net (seq v).S hv.1

/-- Under `HasNomaEnergyConservation`, every objective value `(seq v).obj` is nonnegative. -/
theorem ipctaNoma_obj_nonneg_of_conservation (net : NetworkModel)
    (hcons : net.HasNomaEnergyConservation) {seq : ℕ → IpctaNomaState net}
    (h0 : (seq 0).IsFeasible) (hstep : ∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) (v : ℕ) :
    0 ≤ (seq v).obj := by
  have hv := ipctaNoma_seq_isFeasible net h0 hstep v
  rw [hv.2]; exact nomaFixedObj_nonneg_of_conservation net hcons (seq v).S hv.1

/-- Along any valid `IPCTA-NOMA` trajectory, the fixed-set objective sequence `v ↦ (seq v).obj`
converges to its infimum `⨅ v, (seq v).obj`. -/
theorem ipctaNoma_obj_tendsto (net : NetworkModel) {seq : ℕ → IpctaNomaState net}
    (h0 : (seq 0).IsFeasible) (hstep : ∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) :
    ∃ U_lim : ℝ, Tendsto (fun v ↦ (seq v).obj) atTop (𝓝 U_lim) :=
  ⟨⨅ v, (seq v).obj,
    tendsto_atTop_ciInf (ipctaNoma_obj_antitone net h0 hstep)
      (ipctaNoma_obj_bddBelow net h0 hstep)⟩

/-- Along any `IPCTA-NOMA` sequence, `nomaTotalEnergy (seq v).toNomaPlan` converges to `U_lim`. -/
theorem ipctaNoma_totalEnergy_tendsto (net : NetworkModel) {seq : ℕ → IpctaNomaState net}
    (h0 : (seq 0).IsFeasible) (hstep : ∀ v, IsIpctaNomaStep net (seq v) (seq (v + 1))) :
    ∃ U_lim : ℝ,
      Tendsto (fun v ↦ net.nomaTotalEnergy (seq v).toNomaPlan) atTop (𝓝 U_lim) ∧
      Tendsto (fun v ↦ (seq v).obj) atTop (𝓝 U_lim) := by
  obtain ⟨U_lim, hlim⟩ := ipctaNoma_obj_tendsto net h0 hstep
  refine ⟨U_lim, hlim.congr' ?_, hlim⟩
  filter_upwards [eventually_ge_atTop 1] with v hv
  obtain ⟨w, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hv)
  exact (hstep w).totalEnergy_eq

/-- When some cluster achieves exact threshold received power `RF = P₀`, `nomaStrictEHSet`
omits positive harvested power so its fixed-set objective strictly exceeds `nomaTotalEnergy`. -/
theorem nomaTotalEnergy_lt_nomaFixedObj_strict_of_eq_P0 (net : NetworkModel)
    {q tMTCD : net.MTCG → ℝ} {tMTCG : Fin net.K → ℝ} (htMTCG : ∀ k, 0 < tMTCG k)
    (i₀ : net.MTCG) (j₀ : Fin (net.m i₀)) (k₀ : Fin net.K)
    (heq : net.nomaReceivedRF q k₀ i₀ j₀ = net.eh.P₀) :
    net.nomaTotalEnergy (nomaFixedFeasible_toNomaPlan net q tMTCD tMTCG) <
      net.nomaFixedObj (nomaStrictEHSet net q) q tMTCD tMTCG := by
  rw [nomaTotalEnergy_eq_nomaFixedObj, NetworkModel.nomaFixedObj_def,
    NetworkModel.nomaFixedObj_def]
  refine sub_lt_sub_left ?_ _
  have hnonneg : ∀ i j, ∀ k ∈ nomaActiveEHSet net q ⟨i, j⟩,
      0 ≤ tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j) := fun i j k hk ↦
    mul_nonneg (htMTCG k).le
      (net.eh.smooth_nonneg_of_nonneg (net.eh.P₀_pos.le.trans (mem_nomaActiveEHSet_iff.mp hk)))
  have hsum_le : ∀ i j,
      ∑ k ∈ nomaStrictEHSet net q ⟨i, j⟩,
        tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j) ≤
      ∑ k ∈ nomaActiveEHSet net q ⟨i, j⟩,
        tMTCG k * net.eh.smooth (net.nomaReceivedRF q k i j) := fun i j ↦
    Finset.sum_le_sum_of_subset_of_nonneg (nomaStrictEHSet_subset_nomaActiveEHSet net q _)
      fun k hk _ ↦ hnonneg i j k hk
  exact Finset.sum_lt_sum (fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hsum_le i j)
    ⟨i₀, Finset.mem_univ i₀, Finset.sum_lt_sum (fun j _ ↦ hsum_le i₀ j)
      ⟨j₀, Finset.mem_univ j₀, Finset.sum_lt_sum_of_subset
        (nomaStrictEHSet_subset_nomaActiveEHSet net q _)
        (mem_nomaActiveEHSet_iff.mpr heq.ge)
        (by rw [mem_nomaStrictEHSet_iff, heq]; exact lt_irrefl _)
        (mul_pos (htMTCG k₀) (net.eh.smooth_pos_of_pos (heq ▸ net.eh.P₀_pos)))
        fun k hk _ ↦ hnonneg i₀ j₀ k hk⟩⟩

end Papers.arxiv_1711_10776
