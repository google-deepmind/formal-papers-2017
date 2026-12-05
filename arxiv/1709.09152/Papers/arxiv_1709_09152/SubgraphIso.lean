module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Dreier, Philipp Kuinke, Ba Le Xuan,
   Peter Rossmanith, "Local Structure Theorems for Erdos Renyi Graphs and their Algorithmic
   Applications", arXiv:1709.09152v1, https://arxiv.org/abs/1709.09152v1. Original paper copyright
   (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1709_09152.SubgraphAlg
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Papers.arxiv_1709_09152.FiniteBernoulli
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Metric
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Expected-Time Subgraph Isomorphism on Sparse Erdős–Rényi Graphs (`arXiv:1709.09152`, Section 4)

Formalizes Section 4 (`main.tex:579-635`) of Jan Dreier, Philipp Kuinke, Ba Le Xuan, and
Peter Rossmanith, "Local Structure Theorems for Erdős–Rényi Graphs and their Algorithmic
Application" (`arXiv:1709.09152`):

1. **Lemma 4 (`\label{lem:nhood-small}`, `main.tex:579-591`)**: in `G(n, d/n)` (with `n ≥ 404`
   and `1 ≤ d ≤ n`), with probability at least `1 - n ^ (-(1 / 4) * log n)`, every closed
   `r`-neighborhood has size at most `(log n) ^ (2 * r) * d ^ r`.
2. **Theorem 3 (`\label{lem:findH}`, `main.tex:593-635`)**: for every connected pattern graph `H`
   on `h` vertices with `H.radius ≤ r` and every `d(n) = n ^ {o(1)}` with `1 ≤ d n ≤ n`
   eventually, the deterministic algorithm `findSubgraphAlg H r (degCap n (d n))` decides
   `H ⊑ G` exactly on every valid adjacency-list representation and achieves expected running
   time `O(2 ^ (O(h)) * (d n * log n) ^ (O(r)) * n)` on `G(n, d(n)/n)` with explicit universal
   constants (`C = 30000`, `c₁ = 6`, `c₂ = 10`).

## Main definitions

- `degCap`: deterministic degree threshold `⌊(1 / 2) * (log n)^2 * d⌋₊`.

## Main results

- `lemma_nhood_small`: Lemma 4 (`\label{lem:nhood-small}`, `main.tex:579-591`).
- `thm_findH_expected_time`: Theorem 3 (`\label{lem:findH}`, `main.tex:593-635`).
-/

public section

open Filter MeasureTheory SimpleGraph

namespace Papers.arxiv_1709_09152

section SubgraphIsomorphism

/-- Deterministic degree threshold `⌊(1 / 2) * (log n)^2 * d⌋₊` used by Lemma 4 and
Theorem 3 (`main.tex:587-608`). -/
noncomputable def degCap (n : ℕ) (d : ℝ) : ℕ :=
  ⌊(1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 * d⌋₊

private lemma six_lt_log_of_ge_404 {n : ℕ} (hn : 404 ≤ n) : (6 : ℝ) < Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [Real.lt_log_iff_exp_lt hn_pos]
  have he1 : Real.exp 1 < (2.7182818286 : ℝ) := Real.exp_one_lt_d9
  have he6 : Real.exp 6 = (Real.exp 1) ^ 6 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hpow : (Real.exp 1) ^ 6 < (2.7182818286 : ℝ) ^ 6 :=
    pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
  have hnum : (2.7182818286 : ℝ) ^ 6 < 404 := by norm_num
  have hn_cast : (404 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  linarith

private lemma prob_exists_high_deg_le {n : ℕ} {d : ℝ} (hn : 404 ≤ n) (hd1 : 1 ≤ d)
    (hdn : d ≤ (n : ℝ)) :
    G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) | ∃ v : Fin n, degCap n d < (G.neighborSet v).ncard} ≤
      (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hL6 : (6 : ℝ) < Real.log (n : ℝ) := six_lt_log_of_ge_404 hn
  set L : ℝ := Real.log (n : ℝ)
  set x : ℝ := (1 / 2 : ℝ) * L ^ 2 * d
  have hsub :
      {G : SimpleGraph (Fin n) | ∃ v : Fin n, degCap n d < (G.neighborSet v).ncard} ⊆
      ⋃ v ∈ (Finset.univ : Finset (Fin n)),
        {G : SimpleGraph (Fin n) | x ≤ ((G.neighborSet v).ncard : ℝ)} := by
    rintro G ⟨v, hv⟩
    refine Set.mem_biUnion (Finset.mem_univ v) ?_
    have hlt : x < (degCap n d : ℝ) + 1 := Nat.lt_floor_add_one x
    have hge : (degCap n d : ℝ) + 1 ≤ ((G.neighborSet v).ncard : ℝ) := by exact_mod_cast hv
    change x ≤ ((G.neighborSet v).ncard : ℝ)
    linarith
  have hterm : ∀ v ∈ (Finset.univ : Finset (Fin n)),
      G(Fin n, edgeProb d n).real {G : SimpleGraph (Fin n) | x ≤ ((G.neighborSet v).ncard : ℝ)} ≤
        Real.exp (2 * d - x) := by
    intro v _
    have hdeg := binomialRandom_real_degree_ge_le (V := Fin n) (edgeProb d n) v x
    refine hdeg.trans (Real.exp_le_exp.mpr ?_)
    have hp : (edgeProb d n : ℝ) = d / (n : ℝ) := coe_edgeProb (by linarith) hdn
    rw [Fintype.card_fin, hp]
    have hn1_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    have hprod : ((n - 1 : ℕ) : ℝ) * (d / (n : ℝ)) ≤ d := by
      calc ((n - 1 : ℕ) : ℝ) * (d / (n : ℝ))
          ≤ (n : ℝ) * (d / (n : ℝ)) := mul_le_mul_of_nonneg_right hn1_le (by positivity)
        _ = d := mul_div_cancel₀ d hn_pos.ne'
    linarith
  have hexp_le : L + (2 * d - x) ≤ -(1 / 4 : ℝ) * L ^ 2 := by
    have h1 : 0 ≤ (d - 1) * ((1 / 2 : ℝ) * L ^ 2 - 2) :=
      mul_nonneg (by linarith) (by nlinarith)
    have h2 : 0 ≤ (1 / 4 : ℝ) * L ^ 2 - L - 2 := by nlinarith
    dsimp only [x]
    linarith
  have hrhs : (n : ℝ) * Real.exp (2 * d - x) ≤ (n : ℝ) ^ (-(1 / 4 : ℝ) * L) := by
    rw [Real.rpow_def_of_pos hn_pos]
    calc (n : ℝ) * Real.exp (2 * d - x)
        = Real.exp L * Real.exp (2 * d - x) := by rw [Real.exp_log hn_pos]
      _ = Real.exp (L + (2 * d - x)) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (-(1 / 4 : ℝ) * L ^ 2) := Real.exp_le_exp.mpr hexp_le
      _ = Real.exp (L * (-(1 / 4 : ℝ) * L)) := by ring_nf
  calc G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) | ∃ v : Fin n, degCap n d < (G.neighborSet v).ncard}
      ≤ G(Fin n, edgeProb d n).real
          (⋃ v ∈ (Finset.univ : Finset (Fin n)),
            {G : SimpleGraph (Fin n) | x ≤ ((G.neighborSet v).ncard : ℝ)}) :=
        measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ ∑ v ∈ (Finset.univ : Finset (Fin n)),
          G(Fin n, edgeProb d n).real
            {G : SimpleGraph (Fin n) | x ≤ ((G.neighborSet v).ncard : ℝ)} :=
        measureReal_biUnion_finset_le _ _
    _ ≤ ∑ _v ∈ (Finset.univ : Finset (Fin n)), Real.exp (2 * d - x) := Finset.sum_le_sum hterm
    _ = (n : ℝ) * Real.exp (2 * d - x) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ ≤ (n : ℝ) ^ (-(1 / 4 : ℝ) * L) := hrhs

private lemma ncard_neighborSet_eq_deg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (v : Fin n) : (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]

/-- **Lemma 4 (`\label{lem:nhood-small}`, `main.tex:579-591`)**:
In `G(n, d/n)` (for `n ≥ 404` and `1 ≤ d ≤ n`), with probability at least
`1 - n ^ (-(1 / 4) * log n)`, every `r`-neighborhood has size at most
`(log n) ^ (2 * r) * d ^ r`. -/
theorem lemma_nhood_small {n r : ℕ} {d : ℝ} (hn : 404 ≤ n) (hd1 : 1 ≤ d) (hdn : d ≤ (n : ℝ)) :
    1 - (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) ≤
      G(Fin n, edgeProb d n).real
        {G : SimpleGraph (Fin n) |
          ∀ v : Fin n, ((G.closedBallFinset v r).card : ℝ) ≤
            (Real.log (n : ℝ)) ^ (2 * r) * d ^ r} := by
  have hL6 : (6 : ℝ) < Real.log (n : ℝ) := six_lt_log_of_ge_404 hn
  let Good : Set (SimpleGraph (Fin n)) :=
    {G | ∀ v : Fin n, ((G.closedBallFinset v r).card : ℝ) ≤
      (Real.log (n : ℝ)) ^ (2 * r) * d ^ r}
  let Bad : Set (SimpleGraph (Fin n)) :=
    {G | ∃ v : Fin n, degCap n d < (G.neighborSet v).ncard}
  have hcompl_sub : Goodᶜ ⊆ Bad := by
    intro G hnot
    by_contra hnbad
    apply hnot
    intro v
    classical
    have hdeg_le : ∀ u : Fin n, G.degree u ≤ degCap n d := by
      intro u
      have hnc : (G.neighborSet u).ncard = G.degree u := ncard_neighborSet_eq_deg G u
      have hnotu : ¬ degCap n d < (G.neighborSet u).ncard := fun h ↦ hnbad ⟨u, h⟩
      omega
    have hball_nat : (G.closedBallFinset v r).card ≤ (degCap n d + 1) ^ r := by
      rw [SimpleGraph.closedBallFinset_def]
      exact SimpleGraph.card_edist_le_le hdeg_le v r
    have hbase : ((degCap n d + 1 : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 * d := by
      have hfl : (degCap n d : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 * d :=
        Nat.floor_le (by positivity)
      push_cast
      nlinarith
    calc ((G.closedBallFinset v r).card : ℝ)
        ≤ (((degCap n d + 1) ^ r : ℕ) : ℝ) := by exact_mod_cast hball_nat
      _ = ((degCap n d + 1 : ℕ) : ℝ) ^ r := by push_cast; rfl
      _ ≤ ((Real.log (n : ℝ)) ^ 2 * d) ^ r := pow_le_pow_left₀ (by positivity) hbase r
      _ = (Real.log (n : ℝ)) ^ (2 * r) * d ^ r := by rw [mul_pow, ← pow_mul]
  have hbad_le : G(Fin n, edgeProb d n).real Goodᶜ ≤
      (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) :=
    (measureReal_mono hcompl_sub (measure_ne_top _ _)).trans
      (prob_exists_high_deg_le hn hd1 hdn)
  have hEq := binomialRandom_real_compl (V := Fin n) (p := edgeProb d n) (A := Good)
  linarith

private lemma integral_le_three_regimes {n : ℕ} (p : unitInterval)
    (T : SimpleGraph (Fin n) → ℝ) (E₂ E₃ : Set (SimpleGraph (Fin n)))
    (T₁ T₂ T₃ : ℝ) (hT₂ : 0 ≤ T₂)
    (h1 : ∀ G, G ∉ E₂ → G ∉ E₃ → T G ≤ T₁)
    (h2 : ∀ G, G ∈ E₂ → G ∉ E₃ → T G ≤ T₂)
    (h3 : ∀ G, G ∈ E₃ → T G ≤ T₃)
    (hT₁_nn : 0 ≤ T₁) :
    ∫ G, T G ∂G(Fin n, p) ≤ T₁ + T₂ * G(Fin n, p).real E₂ + T₃ * G(Fin n, p).real E₃ := by
  rw [binomialRandom_integral_eq_sum_bern, binomialRandom_real_eq_bernProb,
    binomialRandom_real_eq_bernProb, bernProb_eq_sum, bernProb_eq_sum]
  have hsum1 : ∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool, bernWeight (p : ℝ) ω = 1 := by
    have hu := binomialRandom_real_compl (V := Fin n) (p := p) (A := ∅)
    simp only [Set.compl_empty, measureReal_empty, sub_zero] at hu
    rw [binomialRandom_real_eq_bernProb, bernProb_eq_sum] at hu
    simpa using hu
  have hrhs_eq :
      T₁ + T₂ * (∑ ω, Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₂)
          (fun ω ↦ bernWeight (p : ℝ) ω) ω) +
        T₃ * (∑ ω, Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₃)
          (fun ω ↦ bernWeight (p : ℝ) ω) ω) =
      ∑ ω, bernWeight (p : ℝ) ω *
        (T₁ + Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₂) (fun _ ↦ T₂) ω +
          Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₃) (fun _ ↦ T₃) ω) := by
    have hmul1 : T₁ =
        ∑ ω : {e : Sym2 (Fin n) // ¬ e.IsDiag} → Bool, bernWeight (p : ℝ) ω * T₁ := by
      rw [← Finset.sum_mul, hsum1, one_mul]
    have hmul2 : T₂ * (∑ ω, Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₂)
          (fun ω ↦ bernWeight (p : ℝ) ω) ω) =
        ∑ ω, bernWeight (p : ℝ) ω *
          Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₂) (fun _ ↦ T₂) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω ∈ (graphEdgeEquiv (Fin n)) ⁻¹' E₂ <;> simp [hω, mul_comm]
    have hmul3 : T₃ * (∑ ω, Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₃)
          (fun ω ↦ bernWeight (p : ℝ) ω) ω) =
        ∑ ω, bernWeight (p : ℝ) ω *
          Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₃) (fun _ ↦ T₃) ω := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      by_cases hω : ω ∈ (graphEdgeEquiv (Fin n)) ⁻¹' E₃ <;> simp [hω, mul_comm]
    conv_lhs => rw [hmul1, hmul2, hmul3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ω _ ↦ by ring
  rw [hrhs_eq]
  refine Finset.sum_le_sum fun ω _ ↦ ?_
  refine mul_le_mul_of_nonneg_left ?_ (bernWeight_nonneg p.2.1 p.2.2 ω)
  let G := graphEdgeEquiv (Fin n) ω
  by_cases hω3 : G ∈ E₃
  · have hm3 : ω ∈ (graphEdgeEquiv (Fin n)) ⁻¹' E₃ := hω3
    rw [Set.indicator_of_mem hm3]
    have hi2 : 0 ≤ Set.indicator ((graphEdgeEquiv (Fin n)) ⁻¹' E₂) (fun _ ↦ T₂) ω := by
      by_cases hω2 : ω ∈ (graphEdgeEquiv (Fin n)) ⁻¹' E₂ <;> simp [hω2, hT₂]
    linarith [h3 G hω3]
  · have hm3 : ω ∉ (graphEdgeEquiv (Fin n)) ⁻¹' E₃ := hω3
    rw [Set.indicator_of_notMem hm3, add_zero]
    by_cases hω2 : G ∈ E₂
    · have hm2 : ω ∈ (graphEdgeEquiv (Fin n)) ⁻¹' E₂ := hω2
      rw [Set.indicator_of_mem hm2]
      linarith [h2 G hω2 hω3]
    · have hm2 : ω ∉ (graphEdgeEquiv (Fin n)) ⁻¹' E₂ := hω2
      rw [Set.indicator_of_notMem hm2, add_zero]
      exact h1 G hω2 hω3

private lemma eventually_subpoly_mul_log_pow_le_n {d : ℕ → ℝ} (hd : IsSubpolynomial d)
    (hd1 : ∀ᶠ n : ℕ in atTop, 1 ≤ d n) (C : ℝ) (A B : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (d n) ^ A * (Real.log (n : ℝ)) ^ B ≤ (n : ℝ) := by
  obtain ⟨g, _, _, hg_lim, hg_dom⟩ := hd.exists_antitone_pos
  have hAg : ∀ᶠ n : ℕ in atTop, (A : ℝ) * g n ≤ (1 / 4 : ℝ) := by
    have hlim : Tendsto (fun n : ℕ ↦ (A : ℝ) * g n) atTop (nhds 0) := by
      simpa using hg_lim.const_mul (A : ℝ)
    exact (hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))).mono fun _ h ↦ h.le
  have hlog_bd : ∀ᶠ n : ℕ in atTop,
      (Real.log (n : ℝ)) ^ B ≤ (n : ℝ) ^ ((1 / 4 : ℝ)) := by
    have hpos : (0 : ℝ) < 1 / (4 * ((B : ℝ) + 1)) := by positivity
    have hlim : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ) / (n : ℝ) ^ (1 / (4 * ((B : ℝ) + 1))))
        atTop (nhds 0) :=
      (isLittleO_log_rpow_atTop hpos).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [hlim.eventually (Iio_mem_nhds zero_lt_one),
      Filter.eventually_ge_atTop 2] with n hlt hn2
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hlog_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
    have h1 : Real.log (n : ℝ) ≤ (n : ℝ) ^ (1 / (4 * ((B : ℝ) + 1))) := by
      have := (div_lt_one (Real.rpow_pos_of_pos hn_pos _)).mp hlt
      exact this.le
    calc (Real.log (n : ℝ)) ^ B
        ≤ ((n : ℝ) ^ (1 / (4 * ((B : ℝ) + 1)))) ^ B := pow_le_pow_left₀ hlog_nn h1 B
      _ = (n : ℝ) ^ ((1 / (4 * ((B : ℝ) + 1))) * (B : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
      _ ≤ (n : ℝ) ^ ((1 / 4 : ℝ)) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have hden : (0 : ℝ) < 4 * ((B : ℝ) + 1) := by positivity
          rw [one_div_mul_eq_div, div_le_iff₀ hden]
          linarith
  have hC_bd : ∀ᶠ n : ℕ in atTop, max C 0 ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ ((1 / 2 : ℝ))) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
    exact hlim.eventually (Filter.eventually_ge_atTop (max C 0))
  filter_upwards [hd1, hg_dom, hAg, hlog_bd, hC_bd, Filter.eventually_ge_atTop 2]
    with n hdn1 hdom hAg_n hlog_n hC_n hn2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hd_pow : (d n) ^ A ≤ (n : ℝ) ^ ((1 / 4 : ℝ)) := by
    calc (d n) ^ A
        ≤ ((n : ℝ) ^ (g n)) ^ A := pow_le_pow_left₀ (by linarith) hdom A
      _ = (n : ℝ) ^ ((A : ℝ) * g n) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le, mul_comm]
      _ ≤ (n : ℝ) ^ ((1 / 4 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hAg_n
  have hlog_nn : 0 ≤ (Real.log (n : ℝ)) ^ B := pow_nonneg (Real.log_nonneg hn1) B
  have hd_nn : 0 ≤ (d n) ^ A := pow_nonneg (by linarith) A
  calc C * (d n) ^ A * (Real.log (n : ℝ)) ^ B
      ≤ max C 0 * (d n) ^ A * (Real.log (n : ℝ)) ^ B := by
        gcongr; exact le_max_left C 0
    _ ≤ (n : ℝ) ^ ((1 / 2 : ℝ)) * (n : ℝ) ^ ((1 / 4 : ℝ)) * (n : ℝ) ^ ((1 / 4 : ℝ)) := by
        gcongr
    _ = (n : ℝ) ^ ((1 / 2 : ℝ) + (1 / 4 : ℝ) + (1 / 4 : ℝ)) := by
        rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]
    _ = (n : ℝ) := by norm_num

private lemma eventually_poly_mul_superpoly_tail_le_n (C : ℝ) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * (n : ℝ) ^ p * (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ) := by
  have hlog_top : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlog_ge : ∀ᶠ n : ℕ in atTop, (4 * ((p : ℝ) + 1)) ≤ Real.log (n : ℝ) :=
    hlog_top.eventually (Filter.eventually_ge_atTop _)
  have hn_ge_C : ∀ᶠ n : ℕ in atTop, max C 0 ≤ (n : ℝ) ^ 2 := by
    have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop
    exact hlim.eventually (Filter.eventually_ge_atTop (max C 0))
  filter_upwards [hlog_ge, hn_ge_C, Filter.eventually_ge_atTop 2] with n hL hC hn2
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hexp : (p : ℝ) + (-(1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ -1 := by linarith
  have hpow_le : (n : ℝ) ^ p * (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) ≤ (n : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    calc (n : ℝ) ^ ((p : ℝ) + (-(1 / 4 : ℝ) * Real.log (n : ℝ)))
        ≤ (n : ℝ) ^ ((-1 : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hexp
      _ = (n : ℝ)⁻¹ := Real.rpow_neg_one (n : ℝ)
  calc C * (n : ℝ) ^ p * (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ))
      = C * ((n : ℝ) ^ p * (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ))) := by ring
    _ ≤ max C 0 * (n : ℝ)⁻¹ := by
        refine mul_le_mul (le_max_left C 0) hpow_le (by positivity) (le_max_right C 0)
    _ ≤ (n : ℝ) ^ 2 * (n : ℝ)⁻¹ := mul_le_mul_of_nonneg_right hC (by positivity)
    _ = (n : ℝ) := by field_simp [hn_pos.ne']

/-- **Theorem 3 (`\label{lem:findH}`, `main.tex:593-635`)**:
There exist explicit universal constants `C, c₁, c₂` (`0 < C`) such that for every connected
pattern graph `H` on `h` vertices with `H.radius ≤ r`, every subpolynomial average degree
`d(n) = n ^ {o(1)}` with `1 ≤ d n ≤ n` eventually, and every family of valid adjacency-list
representations `adjOf`, the deterministic algorithm `findSubgraphAlg H r (degCap n (d n))`
decides `H ⊑ G` unconditionally with expected running time at most
`C * 2 ^ (c₁ * h) * (d n * log n) ^ (c₂ * r) * n` on `G(n, d(n)/n)` for all sufficiently
large `n`. -/
theorem thm_findH_expected_time :
    ∃ C c₁ c₂ : ℕ, 0 < C ∧
      ∀ {h r : ℕ} (H : SimpleGraph (Fin h)) [DecidableRel H.Adj],
        H.Connected → H.radius ≤ (r : ℕ∞) →
        ∀ {d : ℕ → ℝ}, IsSubpolynomial d → (∀ᶠ n : ℕ in atTop, 1 ≤ d n ∧ d n ≤ (n : ℝ)) →
          (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (adj : Fin n → List (Fin n)),
            IsValidAdjList G adj →
            ((findSubgraphAlg H r (degCap n (d n)) adj).ret = true ↔ H ⊑ G)) ∧
          ∀ (adjOf : ∀ n : ℕ, SimpleGraph (Fin n) → Fin n → List (Fin n)),
            (∀ n G, IsValidAdjList G (adjOf n G)) →
            ∀ᶠ n : ℕ in atTop,
              ∫ G, ((findSubgraphAlg H r (degCap n (d n)) (adjOf n G)).time : ℝ)
                ∂G(Fin n, edgeProb (d n) n) ≤
                (C : ℝ) * (2 : ℝ) ^ (c₁ * h) * (d n * Real.log (n : ℝ)) ^ (c₂ * r) * (n : ℝ) := by
  refine ⟨30000, 6, 10, by omega, ?_⟩
  intro h r H _ hH hr d hd hd_range
  refine ⟨fun n G adj hv ↦ findSubgraphAlg_correct H hH hr (degCap n (d n)) G (adj := adj) hv, ?_⟩
  intro adjOf hadj
  by_cases hh : h ≤ 1
  · filter_upwards [hd_range, Filter.eventually_ge_atTop 404] with n ⟨hd1, _⟩ hn
    have hL6 : (6 : ℝ) < Real.log (n : ℝ) := six_lt_log_of_ge_404 hn
    have hdL1 : (1 : ℝ) ≤ d n * Real.log (n : ℝ) := by nlinarith
    have hconst : (1 : ℝ) ≤
        (30000 : ℝ) * (2 : ℝ) ^ (6 * h) * (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * h) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (d n * Real.log (n : ℝ)) ^ (10 * r) := one_le_pow₀ hdL1
      have h3 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by ring
        _ ≤ (30000 : ℝ) * (2 : ℝ) ^ (6 * h) *
              (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by gcongr; norm_num
    have hpt : ∀ G : SimpleGraph (Fin n),
        ((findSubgraphAlg H r (degCap n (d n)) (adjOf n G)).time : ℝ) ≤ 1 := fun G ↦ by
      exact_mod_cast findSubgraphAlg_time_le_one H hh r (degCap n (d n)) (adjOf n G)
    have hint := integral_le_three_regimes (edgeProb (d n) n)
      (fun G ↦ ((findSubgraphAlg H r (degCap n (d n)) (adjOf n G)).time : ℝ))
      ∅ ∅ 1 0 0 le_rfl (fun G _ _ ↦ hpt G) (fun _ h _ ↦ h.elim) (fun _ h ↦ h.elim)
      zero_le_one
    simp only [zero_mul, add_zero] at hint
    exact hint.trans hconst
  · have hnt : Nontrivial (Fin h) := Fin.nontrivial_iff_two_le.mpr (by omega)
    have hr_pos : 1 ≤ r := by
      by_contra hr0
      have hr_eq : r = 0 := by omega
      rw [hr_eq, Nat.cast_zero, nonpos_iff_eq_zero] at hr
      exact SimpleGraph.radius_ne_zero_of_nontrivial hr
    have hreg2_ev := eventually_subpoly_mul_log_pow_le_n hd
      (hd_range.mono fun _ h ↦ h.1)
      (20000 * ((h + 1 : ℝ) ^ 5) * (4 : ℝ) ^ h * lcyclesConst r 1)
      (2 * ((h + 4) * r + 1) + (4 * r + 2))
      (2 * ((h + 4) * r + 1))
    have hreg3_ev := eventually_poly_mul_superpoly_tail_le_n
      (10 * ((h + 1 : ℝ)) * (2 : ℝ) ^ (h + 3)) (h + 3)
    filter_upwards [hd_range, hreg2_ev, hreg3_ev, Filter.eventually_ge_atTop 404]
      with n ⟨hd1, hdn⟩ h2_small h3_small hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hL6 : (6 : ℝ) < Real.log (n : ℝ) := six_lt_log_of_ge_404 hn
    have hdL1 : (1 : ℝ) ≤ d n * Real.log (n : ℝ) := by nlinarith
    let Δ := degCap n (d n)
    let E₂ : Set (SimpleGraph (Fin n)) :=
      {G | ∃ v : Fin n, (G.closedBallFinset v r).card + 1 ≤ neighborhoodEdgeCard G v r}
    let E₃ : Set (SimpleGraph (Fin n)) :=
      {G | ∃ v : Fin n, Δ < (G.neighborSet v).ncard}
    let T₁ : ℝ :=
      (10000 * (h + 1) ^ 5 * 2 ^ h * (Δ + 2) ^ (4 * r + 1) * (n + 1) : ℕ)
    let T₂ : ℝ :=
      (10000 * (h + 1) ^ 5 * 4 ^ h * (Δ + 2) ^ ((h + 4) * r + 1) * (n + 1) : ℕ)
    let T₃ : ℝ :=
      (10 * (h + 1) * (n + 1) ^ (h + 3) : ℕ)
    have hInt := integral_le_three_regimes (edgeProb (d n) n)
      (fun G ↦ ((findSubgraphAlg H r Δ (adjOf n G)).time : ℝ))
      E₂ E₃ T₁ T₂ T₃ (Nat.cast_nonneg _)
      (fun G hnot2 hnot3 ↦ by
        classical
        have hΔ : ∀ v : Fin n, G.degree v ≤ Δ := by
          intro v
          have hnc : (G.neighborSet v).ncard = G.degree v := ncard_neighborSet_eq_deg G v
          have : ¬ Δ < (G.neighborSet v).ncard := fun h ↦ hnot3 ⟨v, h⟩
          omega
        have hsp : ∀ v : Fin n, neighborhoodEdgeCard G v r ≤ (G.closedBallFinset v r).card := by
          intro v
          have : ¬ (G.closedBallFinset v r).card + 1 ≤ neighborhoodEdgeCard G v r :=
            fun h ↦ hnot2 ⟨v, h⟩
          omega
        dsimp only [T₁]
        exact_mod_cast findSubgraphAlg_time_regime1 H r Δ G (hadj n G) hΔ hsp)
      (fun G _ hnot3 ↦ by
        classical
        have hΔ : ∀ v : Fin n, G.degree v ≤ Δ := by
          intro v
          have hnc : (G.neighborSet v).ncard = G.degree v := ncard_neighborSet_eq_deg G v
          have : ¬ Δ < (G.neighborSet v).ncard := fun h ↦ hnot3 ⟨v, h⟩
          omega
        dsimp only [T₂]
        exact_mod_cast findSubgraphAlg_time_regime2 H r Δ G (hadj n G) hΔ)
      (fun G h3 ↦ by
        classical
        have hhigh : ∃ v : Fin n, Δ < G.degree v := by
          obtain ⟨v, hv⟩ := h3
          have hnc : (G.neighborSet v).ncard = G.degree v := ncard_neighborSet_eq_deg G v
          exact ⟨v, by omega⟩
        dsimp only [T₃]
        exact_mod_cast findSubgraphAlg_time_regime3 H r Δ G (hadj n G) hhigh)
      (Nat.cast_nonneg _)
    have hΔ2_le : ((Δ : ℝ) + 2) ≤ (d n * Real.log (n : ℝ)) ^ 2 := by
      have hfl : (Δ : ℝ) ≤ (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 * d n :=
        Nat.floor_le (by positivity)
      have h1 : (1 / 2 : ℝ) * (Real.log (n : ℝ)) ^ 2 * d n + 2 ≤
          (Real.log (n : ℝ)) ^ 2 * d n := by nlinarith
      have h2 : (Real.log (n : ℝ)) ^ 2 * d n ≤ (d n * Real.log (n : ℝ)) ^ 2 := by
        have : d n ≤ (d n) ^ 2 := by nlinarith
        calc (Real.log (n : ℝ)) ^ 2 * d n
            ≤ (Real.log (n : ℝ)) ^ 2 * (d n) ^ 2 := by gcongr
          _ = (d n * Real.log (n : ℝ)) ^ 2 := by ring
      linarith
    have hn1_le : ((n : ℝ) + 1) ≤ 2 * (n : ℝ) := by
      have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
      linarith
    have hh_pow : ((h : ℝ) + 1) ^ 5 ≤ (2 : ℝ) ^ (5 * h) := by
      have h1 : h + 1 ≤ 2 ^ h := by
        rcases Nat.eq_zero_or_pos h with rfl | hpos
        · norm_num
        · exact Nat.succ_le_of_lt (Nat.lt_two_pow_self)
      have h1r : ((h : ℝ) + 1) ≤ (2 : ℝ) ^ h := by exact_mod_cast h1
      calc ((h : ℝ) + 1) ^ 5 ≤ ((2 : ℝ) ^ h) ^ 5 := pow_le_pow_left₀ (by positivity) h1r 5
        _ = (2 : ℝ) ^ (5 * h) := by rw [← pow_mul, mul_comm h 5]
    have hT₁_bd : T₁ ≤ 20000 * (2 : ℝ) ^ (6 * h) *
        (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by
      have hpow_Δ : ((Δ : ℝ) + 2) ^ (4 * r + 1) ≤ (d n * Real.log (n : ℝ)) ^ (10 * r) := by
        calc ((Δ : ℝ) + 2) ^ (4 * r + 1)
            ≤ ((d n * Real.log (n : ℝ)) ^ 2) ^ (4 * r + 1) :=
              pow_le_pow_left₀ (by positivity) hΔ2_le _
          _ = (d n * Real.log (n : ℝ)) ^ (2 * (4 * r + 1)) := by rw [← pow_mul]
          _ ≤ (d n * Real.log (n : ℝ)) ^ (10 * r) := pow_le_pow_right₀ hdL1 (by omega)
      have hcast : T₁ = 10000 * ((h : ℝ) + 1) ^ 5 * (2 : ℝ) ^ h *
          ((Δ : ℝ) + 2) ^ (4 * r + 1) * ((n : ℝ) + 1) := by dsimp only [T₁]; push_cast; ring
      rw [hcast]
      calc 10000 * ((h : ℝ) + 1) ^ 5 * (2 : ℝ) ^ h *
            ((Δ : ℝ) + 2) ^ (4 * r + 1) * ((n : ℝ) + 1)
          ≤ 10000 * (2 : ℝ) ^ (5 * h) * (2 : ℝ) ^ h *
              (d n * Real.log (n : ℝ)) ^ (10 * r) * (2 * (n : ℝ)) := by gcongr
        _ = 20000 * ((2 : ℝ) ^ (5 * h) * (2 : ℝ) ^ h) *
              (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by ring
        _ = 20000 * (2 : ℝ) ^ (6 * h) *
              (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by
            rw [← pow_add, show 5 * h + h = 6 * h by omega]
    have hE₂_prob : G(Fin n, edgeProb (d n) n).real E₂ ≤
        lcyclesConst r 1 * (d n) ^ (4 * r + 2) / (n : ℝ) := by
      have hlc := lemma_lcycles (n := n) (r := r) (m := 1) (by omega) hd1 hdn
      refine hlc.trans_eq ?_
      rw [pow_one, mul_div_assoc', mul_assoc (lcyclesConst r 1), ← pow_add,
        show 2 * r + 1 + (2 * r + 1) = 4 * r + 2 by omega, mul_div_assoc]
    have hTerm₂_bd : T₂ * G(Fin n, edgeProb (d n) n).real E₂ ≤ (n : ℝ) := by
      have hcast : T₂ = 10000 * ((h : ℝ) + 1) ^ 5 * (4 : ℝ) ^ h *
          ((Δ : ℝ) + 2) ^ ((h + 4) * r + 1) * ((n : ℝ) + 1) := by dsimp only [T₂]; push_cast; ring
      have hΔ_pow2 : ((Δ : ℝ) + 2) ^ ((h + 4) * r + 1) ≤
          (d n) ^ (2 * ((h + 4) * r + 1)) * (Real.log (n : ℝ)) ^ (2 * ((h + 4) * r + 1)) := by
        calc ((Δ : ℝ) + 2) ^ ((h + 4) * r + 1)
            ≤ ((d n * Real.log (n : ℝ)) ^ 2) ^ ((h + 4) * r + 1) :=
              pow_le_pow_left₀ (by positivity) hΔ2_le _
          _ = (d n * Real.log (n : ℝ)) ^ (2 * ((h + 4) * r + 1)) := by rw [← pow_mul]
          _ = (d n) ^ (2 * ((h + 4) * r + 1)) *
                (Real.log (n : ℝ)) ^ (2 * ((h + 4) * r + 1)) := mul_pow _ _ _
      have hlc_nn : 0 ≤ lcyclesConst r 1 := (lcyclesConst_pos r 1).le
      calc T₂ * G(Fin n, edgeProb (d n) n).real E₂
          ≤ T₂ * (lcyclesConst r 1 * (d n) ^ (4 * r + 2) / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hE₂_prob (Nat.cast_nonneg _)
        _ = (10000 * ((h : ℝ) + 1) ^ 5 * (4 : ℝ) ^ h * lcyclesConst r 1) *
              (((Δ : ℝ) + 2) ^ ((h + 4) * r + 1) * (d n) ^ (4 * r + 2)) *
              (((n : ℝ) + 1) / (n : ℝ)) := by rw [hcast]; ring
        _ ≤ (10000 * ((h : ℝ) + 1) ^ 5 * (4 : ℝ) ^ h * lcyclesConst r 1) *
              (((d n) ^ (2 * ((h + 4) * r + 1)) *
                (Real.log (n : ℝ)) ^ (2 * ((h + 4) * r + 1))) * (d n) ^ (4 * r + 2)) * 2 := by
            have hdiv2 : ((n : ℝ) + 1) / (n : ℝ) ≤ 2 := (div_le_iff₀ hn_pos).mpr hn1_le
            have hlog_nn : 0 ≤ Real.log (n : ℝ) := by linarith
            gcongr
        _ = (20000 * ((h : ℝ) + 1) ^ 5 * (4 : ℝ) ^ h * lcyclesConst r 1) *
              ((d n) ^ (2 * ((h + 4) * r + 1)) * (d n) ^ (4 * r + 2)) *
              (Real.log (n : ℝ)) ^ (2 * ((h + 4) * r + 1)) := by ring
        _ = (20000 * ((h : ℝ) + 1) ^ 5 * (4 : ℝ) ^ h * lcyclesConst r 1) *
              (d n) ^ (2 * ((h + 4) * r + 1) + (4 * r + 2)) *
              (Real.log (n : ℝ)) ^ (2 * ((h + 4) * r + 1)) := by rw [← pow_add]
        _ ≤ (n : ℝ) := h2_small
    have hE₃_prob : G(Fin n, edgeProb (d n) n).real E₃ ≤
        (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) :=
      prob_exists_high_deg_le hn hd1 hdn
    have hTerm₃_bd : T₃ * G(Fin n, edgeProb (d n) n).real E₃ ≤ (n : ℝ) := by
      have hcast : T₃ = 10 * ((h : ℝ) + 1) * ((n : ℝ) + 1) ^ (h + 3) := by
        dsimp only [T₃]; push_cast; ring
      have hpow_n : ((n : ℝ) + 1) ^ (h + 3) ≤ (2 : ℝ) ^ (h + 3) * (n : ℝ) ^ (h + 3) := by
        calc ((n : ℝ) + 1) ^ (h + 3)
            ≤ (2 * (n : ℝ)) ^ (h + 3) := pow_le_pow_left₀ (by positivity) hn1_le _
          _ = (2 : ℝ) ^ (h + 3) * (n : ℝ) ^ (h + 3) := mul_pow _ _ _
      calc T₃ * G(Fin n, edgeProb (d n) n).real E₃
          ≤ T₃ * (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) :=
            mul_le_mul_of_nonneg_left hE₃_prob (Nat.cast_nonneg _)
        _ ≤ (10 * ((h : ℝ) + 1) * ((2 : ℝ) ^ (h + 3) * (n : ℝ) ^ (h + 3))) *
              (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by
            rw [hcast]; gcongr
        _ = (10 * ((h : ℝ) + 1) * (2 : ℝ) ^ (h + 3)) * (n : ℝ) ^ (h + 3) *
              (n : ℝ) ^ (-(1 / 4 : ℝ) * Real.log (n : ℝ)) := by ring
        _ ≤ (n : ℝ) := h3_small
    have hbase1 : (n : ℝ) ≤ (2 : ℝ) ^ (6 * h) * (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (6 * h) := one_le_pow₀ (by norm_num)
      have h2 : (1 : ℝ) ≤ (d n * Real.log (n : ℝ)) ^ (10 * r) := one_le_pow₀ hdL1
      calc (n : ℝ) = 1 * 1 * (n : ℝ) := by ring
        _ ≤ (2 : ℝ) ^ (6 * h) * (d n * Real.log (n : ℝ)) ^ (10 * r) * (n : ℝ) := by gcongr
    have h30000 : ((30000 : ℕ) : ℝ) = 30000 := by norm_num
    rw [h30000]
    linarith

end SubgraphIsomorphism

end Papers.arxiv_1709_09152
