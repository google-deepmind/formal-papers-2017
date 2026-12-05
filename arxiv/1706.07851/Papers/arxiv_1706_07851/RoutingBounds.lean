module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kyle Kloster, Philipp Kuinke, Michael P.
   O'Brien, Felix Reidl, Fernando Sánchez Villaamil, Blair D. Sullivan, Andrew van der Poel, "A
   practical fpt algorithm for Flow Decomposition and transcript assembly", arXiv:1706.07851,
   https://arxiv.org/abs/1706.07851. Original paper copyright (c) 2017 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Papers.arxiv_1706_07851.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Routing Count Bounds (Lemma 4 of arXiv:1706.07851)

This module proves the routing enumeration and asymptotic upper bound of Section 3
(`Lemma \ref{lem:num_routings}`, `main.tex:507-544`), including:

## Main results

* `card_surjections_eq_stirlingSecond_mul_factorial`: exact number of surjections
  `Fin k → Fin ℓ` is `S(k, ℓ) * ℓ!`.
* `card_routing_eq`: exact number of routings of `k` paths over a top-cut `A^+(S_i)` is
  `S(k, |A^+(S_i)|) * |A^+(S_i)|!`.
* `rennie_dobson_stirlingSecond`: Rennie–Dobson upper bound
  `S(k, ℓ) ≤ (1 / 2) * C(k, ℓ) * ℓ^(k - ℓ)` for `1 ≤ ℓ < k`.
* `robbins_factorial_le`, `le_robbins_factorial`: Robbins' tight upper and lower Stirling bounds.
* `card_surjections_le_sqrt_mul_pow`: repaired Lemma 4 for all `k ≥ 2`,
  `S(k, ℓ) * ℓ! ≤ √k * (0.649 * k)^k`.
* `num_routings_counterexample_k_one`: explicit counterexample showing that for `k = 1, ℓ = 1`,
  `1 > √1 * (0.649 * 1)^1 = 0.649`.
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Real

/-! ### Exact surjection count: `S(k, ℓ) * ℓ!` -/

/-- Exact number of surjections `Fin k → Fin ℓ` equals `Nat.stirlingSecond k ℓ * ℓ!`. -/
theorem card_surjections_eq_stirlingSecond_mul_factorial (k l : ℕ) :
    Fintype.card { f : Fin k → Fin l // Function.Surjective f } =
      Nat.stirlingSecond k l * l.factorial := by
  classical
  induction k generalizing l with
  | zero =>
    cases l with
    | zero =>
      have : Fintype.card { f : Fin 0 → Fin 0 // Function.Surjective f } = 1 := by
        refine Fintype.card_eq_one_iff.2 ⟨⟨Fin.elim0, fun x => Fin.elim0 x⟩, fun ⟨f, _⟩ => ?_⟩
        ext x; exact Fin.elim0 x
      simp [this]
    | succ l =>
      have : IsEmpty { f : Fin 0 → Fin (l + 1) // Function.Surjective f } :=
        ⟨fun ⟨f, hf⟩ => let ⟨x, _⟩ := hf 0; Fin.elim0 x⟩
      simp [Fintype.card_eq_zero]
  | succ k ih =>
    cases l with
    | zero =>
      have : IsEmpty { f : Fin (k + 1) → Fin 0 // Function.Surjective f } :=
        ⟨fun ⟨f, _⟩ => Fin.elim0 (f 0)⟩
      simp [Fintype.card_eq_zero]
    | succ l =>
      -- Partition surjections `f : Fin (k + 1) → Fin (l + 1)` by `f 0 ∈ range (Fin.tail f)`.
      let S := { f : Fin (k + 1) → Fin (l + 1) // Function.Surjective f }
      let A := { f : S // ∃ i : Fin k, f.1 i.succ = f.1 0 }
      let B := { f : S // ∀ i : Fin k, f.1 i.succ ≠ f.1 0 }
      have hsplit : Fintype.card S = Fintype.card A + Fintype.card B := by
        have e : S ≃ A ⊕ B :=
          { toFun := fun f =>
              if h : ∃ i : Fin k, f.1 i.succ = f.1 0 then Sum.inl ⟨f, h⟩
              else Sum.inr ⟨f, by push Not at h; exact h⟩
            invFun := Sum.elim Subtype.val Subtype.val
            left_inv := fun f => by dsimp only; split_ifs <;> rfl
            right_inv := fun x => by
              cases x with
              | inl a => simp [a.2]
              | inr b =>
                have hn : ¬ ∃ i : Fin k, b.1.1 i.succ = b.1.1 0 := by
                  push Not; exact b.2
                simp [hn] }
        rw [Fintype.card_congr e, Fintype.card_sum]
      -- `A ≃ Fin (l + 1) × { g : Fin k → Fin (l + 1) // Surjective g }`.
      have hcardA : Fintype.card A =
          (l + 1) * Fintype.card { g : Fin k → Fin (l + 1) // Function.Surjective g } := by
        let eA : A ≃ Fin (l + 1) × { g : Fin k → Fin (l + 1) // Function.Surjective g } :=
          { toFun := fun ⟨⟨f, hf⟩, h⟩ =>
              (f 0, ⟨Fin.tail f, fun y => by
                obtain ⟨i0, hi0⟩ := h
                obtain ⟨j, hj⟩ := hf y
                revert hj
                refine Fin.cases (fun h0 => ⟨i0, hi0.trans h0⟩) (fun i hi => ⟨i, hi⟩) j⟩)
            invFun := fun ⟨y, ⟨g, hg⟩⟩ =>
              ⟨⟨Fin.cons y g, fun z => let ⟨i, hi⟩ := hg z; ⟨i.succ, hi⟩⟩,
               let ⟨i0, hi0⟩ := hg y; ⟨i0, hi0⟩⟩
            left_inv := fun ⟨⟨f, hf⟩, h⟩ => by
              apply Subtype.ext; apply Subtype.ext; ext j
              refine Fin.cases rfl (fun i => rfl) j
            right_inv := fun ⟨y, ⟨g, hg⟩⟩ => by
              apply Prod.ext
              · rfl
              · apply Subtype.ext; ext i; rfl }
        rw [Fintype.card_congr eA, Fintype.card_prod, Fintype.card_fin]
      -- `B ≃ Fin (l + 1) × { g : Fin k → Fin l // Surjective g }`.
      have hcardB : Fintype.card B =
          (l + 1) * Fintype.card { g : Fin k → Fin l // Function.Surjective g } := by
        let eB : B ≃ (Σ y : Fin (l + 1),
            { g : Fin k → { z : Fin (l + 1) // z ≠ y } // Function.Surjective g }) :=
          { toFun := fun ⟨⟨f, hf⟩, hne⟩ =>
              ⟨f 0, ⟨fun i => ⟨f i.succ, hne i⟩, fun ⟨z, hz⟩ => by
                obtain ⟨j, hj⟩ := hf z
                revert hj
                refine Fin.cases (fun h0 => absurd h0.symm hz)
                  (fun i hi => ⟨i, Subtype.ext hi⟩) j⟩⟩
            invFun := fun ⟨y, ⟨g, hg⟩⟩ =>
              ⟨⟨Fin.cons y (fun i => (g i).1), fun z => by
                by_cases hz : z = y
                · exact ⟨0, hz.symm⟩
                · obtain ⟨i, hi⟩ := hg ⟨z, hz⟩
                  exact ⟨i.succ, congrArg Subtype.val hi⟩⟩,
               fun i => (g i).2⟩
            left_inv := fun ⟨⟨f, hf⟩, hne⟩ => by
              apply Subtype.ext; apply Subtype.ext; ext j
              refine Fin.cases rfl (fun i => rfl) j
            right_inv := fun ⟨y, ⟨g, hg⟩⟩ =>
              Sigma.ext rfl (heq_of_eq (Subtype.ext (funext fun _ => Subtype.ext rfl))) }
        rw [Fintype.card_congr eB, Fintype.card_sigma]
        have hfib (y : Fin (l + 1)) :
            Fintype.card { g : Fin k → { z : Fin (l + 1) // z ≠ y } // Function.Surjective g } =
              Fintype.card { g : Fin k → Fin l // Function.Surjective g } := by
          have heq : Fintype.card { z : Fin (l + 1) // z ≠ y } = Fintype.card (Fin l) := by
            simp [Fintype.card_subtype_compl]
          let eY : { z : Fin (l + 1) // z ≠ y } ≃ Fin l := Fintype.equivOfCardEq heq
          refine Fintype.card_congr
            { toFun := fun ⟨g, hg⟩ => ⟨eY ∘ g, eY.surjective.comp hg⟩
              invFun := fun ⟨g, hg⟩ => ⟨eY.symm ∘ g, eY.symm.surjective.comp hg⟩
              left_inv := fun ⟨g, _⟩ => by ext i; simp
              right_inv := fun ⟨g, _⟩ => by ext i; simp }
        simp [hfib]
      rw [hsplit, hcardA, hcardB, ih (l + 1), ih l,
        Nat.stirlingSecond_succ_left k (l + 1) (Nat.succ_ne_zero l)]
      simp only [Nat.add_sub_cancel, Nat.factorial_succ]
      ring

/-- Exact number of routings of `k` paths across top-cut `A^+(S_i)`. -/
theorem card_routing_eq {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (ord : G.TopOrder) (i k : ℕ) :
    Fintype.card (Routing G ord i k) =
      Nat.stirlingSecond k (ord.topCut i).card * (ord.topCut i).card.factorial := by
  classical
  let eC : ord.topCut i ≃ Fin (ord.topCut i).card :=
    Fintype.equivFinOfCardEq (Fintype.card_coe (ord.topCut i))
  let eR : Routing G ord i k ≃
      { f : Fin k → Fin (ord.topCut i).card // Function.Surjective f } :=
    { toFun := fun r => ⟨eC ∘ r.toFun, eC.surjective.comp r.surjective⟩
      invFun := fun f => ⟨eC.symm ∘ f.1, eC.symm.surjective.comp f.2⟩
      left_inv := fun r => by ext j; simp
      right_inv := fun f => by ext j; simp }
  rw [Fintype.card_congr eR, card_surjections_eq_stirlingSecond_mul_factorial]

/-! ### Rennie–Dobson upper bound for Stirling numbers of the second kind -/

private theorem two_mul_stirlingSecond_succ_self (k : ℕ) :
    2 * Nat.stirlingSecond (k + 1) k = (k + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.stirlingSecond_succ_left (k + 1) (k + 1) (Nat.succ_ne_zero k),
      Nat.add_sub_cancel, Nat.stirlingSecond_self]
    nlinarith

/-- **Rennie–Dobson upper bound** (1969): `2 * S(k, ℓ) ≤ C(k, ℓ) * ℓ^(k - ℓ)` for `1 ≤ ℓ < k`. -/
theorem rennie_dobson_stirlingSecond {k l : ℕ} (hl : 1 ≤ l) (hlk : l < k) :
    2 * Nat.stirlingSecond k l ≤ k.choose l * l ^ (k - l) := by
  induction k generalizing l with
  | zero => omega
  | succ k ih =>
    by_cases h1 : l = 1
    · subst h1
      rw [Nat.stirlingSecond_one_right, Nat.choose_one_right, one_pow, mul_one]
      omega
    · by_cases hlk' : l = k
      · subst hlk'
        rw [two_mul_stirlingSecond_succ_self, Nat.add_sub_cancel_left, pow_one,
          Nat.choose_succ_self_right]
      · have hl2 : 2 ≤ l := by omega
        have hlt_k : l < k := by omega
        have hl1 : 1 ≤ l - 1 := by omega
        have hlt1 : l - 1 < k := by omega
        rw [Nat.stirlingSecond_succ_left k l (by omega)]
        have ih1 := ih hl hlt_k
        have ih2 := ih hl1 hlt1
        have hpow1 : l * l ^ (k - l) = l ^ (k + 1 - l) := by
          rw [← pow_succ', show k - l + 1 = k + 1 - l by omega]
        have hpow2 : (l - 1) ^ (k - (l - 1)) ≤ l ^ (k + 1 - l) := by
          rw [show k - (l - 1) = k + 1 - l by omega]
          exact Nat.pow_le_pow_left (Nat.sub_le l 1) _
        have hch : (k + 1).choose l = k.choose (l - 1) + k.choose l := by
          obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le hl
          rw [Nat.add_comm 1 l', Nat.add_sub_cancel]
          exact Nat.choose_succ_succ k l'
        calc 2 * (l * Nat.stirlingSecond k l + Nat.stirlingSecond k (l - 1))
            = l * (2 * Nat.stirlingSecond k l) + 2 * Nat.stirlingSecond k (l - 1) := by ring
          _ ≤ l * (k.choose l * l ^ (k - l)) + k.choose (l - 1) * (l - 1) ^ (k - (l - 1)) := by
              exact Nat.add_le_add (Nat.mul_le_mul_left l ih1) ih2
          _ ≤ k.choose l * (l * l ^ (k - l)) + k.choose (l - 1) * l ^ (k + 1 - l) := by
              have hle : k.choose (l - 1) * (l - 1) ^ (k - (l - 1)) ≤
                  k.choose (l - 1) * l ^ (k + 1 - l) := Nat.mul_le_mul_left _ hpow2
              linarith
          _ = (k.choose (l - 1) + k.choose l) * l ^ (k + 1 - l) := by rw [hpow1]; ring
          _ = (k + 1).choose l * l ^ (k + 1 - l) := by rw [hch]

/-! ### Robbins' tight Stirling bounds -/

/-- **Robbins' upper bound** (1955): for all `n ≥ 1`,
`n! ≤ √(2 π n) * (n / e)^n * exp (1 / (12 n))`. -/
theorem robbins_factorial_le {n : ℕ} (hn : 1 ≤ n) :
    (n.factorial : ℝ) ≤
      √(2 * π * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ))) := by
  have hn0 : n ≠ 0 := by omega
  have htele : ∀ m : ℕ,
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + m)) ≤
        1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hstep := Stirling.log_stirlingSeq_sdiff_le (n + m)
      have hnm : (0 : ℝ) < (n + m : ℕ) := by positivity
      have hdiff : (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) * (((n + m : ℕ) : ℝ) + 1)) =
          1 / (12 * ((n + m : ℕ) : ℝ)) - 1 / (12 * (((n + m + 1 : ℕ) : ℝ))) := by
        push_cast; field_simp; ring
      rw [show n + (m + 1) = (n + m) + 1 by omega]
      linarith
  have hadd : Filter.Tendsto (fun m : ℕ => n + m) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat n).congr fun m => Nat.add_comm m n
  have hlim1 : Filter.Tendsto (fun m : ℕ =>
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + m)))
      Filter.atTop (nhds (log (Stirling.stirlingSeq n) - log (√π))) := by
    have hlog : Filter.Tendsto (fun m : ℕ => log (Stirling.stirlingSeq (n + m)))
        Filter.atTop (nhds (log (√π))) :=
      (continuousAt_log (by positivity)).tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd)
    exact tendsto_const_nhds.sub hlog
  have hlim2 : Filter.Tendsto (fun m : ℕ =>
      1 / (12 * (n : ℝ)) - 1 / (12 * ((n + m : ℕ) : ℝ)))
      Filter.atTop (nhds (1 / (12 * (n : ℝ)))) := by
    have hzero : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ)))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun m : ℕ => (1 / 12 : ℝ) / ((n + m : ℕ) : ℝ))
          Filter.atTop (nhds 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (1 / 12 : ℝ)).comp hadd
      refine h1.congr fun m => by ring
    simpa using tendsto_const_nhds.sub hzero
  have hlog_le : log (Stirling.stirlingSeq n) - log (√π) ≤ 1 / (12 * (n : ℝ)) :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall htele)
  have hseq_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    exact Stirling.stirlingSeq'_pos m
  have hexp : Stirling.stirlingSeq n ≤ √π * exp (1 / (12 * (n : ℝ))) := by
    have h1 : log (Stirling.stirlingSeq n) ≤ log (√π * exp (1 / (12 * (n : ℝ)))) := by
      rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
      linarith
    exact (log_le_log_iff hseq_pos (by positivity)).1 h1
  have hden_pos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n := by positivity
  have hmul : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hden_pos.ne']
  rw [hmul]
  have hsq : √(2 * π * (n : ℝ)) = √π * √(2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  calc Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n)
      ≤ (√π * exp (1 / (12 * (n : ℝ)))) * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hexp hden_pos.le
    _ = √(2 * π * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ))) := by
        rw [hsq]; ring

/-- **Robbins' lower bound** (1955): for all `n ≥ 1`,
`√(2 π n) * (n / e)^n * exp (1 / (12 n + 1)) ≤ n!`. -/
theorem le_robbins_factorial {n : ℕ} (hn : 1 ≤ n) :
    √(2 * π * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ) + 1)) ≤
      (n.factorial : ℝ) := by
  have hstep_lb : ∀ m : ℕ, 1 ≤ m →
      1 / (12 * (m : ℝ) + 1) - 1 / (12 * ((m + 1 : ℕ) : ℝ) + 1) ≤
        log (Stirling.stirlingSeq m) - log (Stirling.stirlingSeq (m + 1)) := by
    intro m hm
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [Nat.add_comm 1 m']
    have hsum := Stirling.log_stirlingSeq_sdiff_hasSum m'
    have h2 : ∑ j ∈ Finset.range 2,
        (1 : ℝ) / (2 * ↑(j + 1) + 1) * ((1 / (2 * ↑(m' + 1) + 1)) ^ 2) ^ ↑(j + 1) ≤
        log (Stirling.stirlingSeq (m' + 1)) - log (Stirling.stirlingSeq (m' + 2)) :=
      hsum.tsum_eq ▸ hsum.summable.sum_le_tsum (Finset.range 2) (fun j _ => by positivity)
    have hpoly : 1 / (12 * ((m' + 1 : ℕ) : ℝ) + 1) - 1 / (12 * ((m' + 2 : ℕ) : ℝ) + 1) ≤
        ∑ j ∈ Finset.range 2,
          (1 : ℝ) / (2 * ↑(j + 1) + 1) * ((1 / (2 * ↑(m' + 1) + 1)) ^ 2) ^ ↑(j + 1) := by
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
      push_cast
      have h1 : (0 : ℝ) < 12 * ((m' : ℝ) + 1) + 1 := by positivity
      have h2' : (0 : ℝ) < 12 * ((m' : ℝ) + 2) + 1 := by positivity
      have h3 : (0 : ℝ) < 2 * ((m' : ℝ) + 1) + 1 := by positivity
      rw [sub_le_iff_le_add]
      field_simp
      nlinarith [sq_nonneg ((m' : ℝ) ^ 2), sq_nonneg (m' : ℝ)]
    exact hpoly.trans h2
  have htele : ∀ m : ℕ,
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + m : ℕ) : ℝ) + 1) ≤
        log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + m)) := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have h1 := hstep_lb (n + m) (by omega)
      rw [show n + (m + 1) = (n + m) + 1 by omega]
      linarith
  have hadd : Filter.Tendsto (fun m : ℕ => n + m) Filter.atTop Filter.atTop :=
    (Filter.tendsto_add_atTop_nat n).congr fun m => Nat.add_comm m n
  have hlim1 : Filter.Tendsto (fun m : ℕ =>
      1 / (12 * (n : ℝ) + 1) - 1 / (12 * ((n + m : ℕ) : ℝ) + 1))
      Filter.atTop (nhds (1 / (12 * (n : ℝ) + 1))) := by
    have hzero : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / (12 * ((n + m : ℕ) : ℝ) + 1))
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun m => by positivity) (fun m => ?_)
        ((tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp hadd)
      dsimp only [Function.comp_apply]
      have hpos : (0 : ℝ) < ((n + m : ℕ) : ℝ) := by exact_mod_cast (show 0 < n + m by omega)
      exact one_div_le_one_div_of_le hpos (by linarith)
    simpa using tendsto_const_nhds.sub hzero
  have hlim2 : Filter.Tendsto (fun m : ℕ =>
      log (Stirling.stirlingSeq n) - log (Stirling.stirlingSeq (n + m)))
      Filter.atTop (nhds (log (Stirling.stirlingSeq n) - log (√π))) := by
    have hlog : Filter.Tendsto (fun m : ℕ => log (Stirling.stirlingSeq (n + m)))
        Filter.atTop (nhds (log (√π))) :=
      (continuousAt_log (by positivity)).tendsto.comp
        (Stirling.tendsto_stirlingSeq_sqrt_pi.comp hadd)
    exact tendsto_const_nhds.sub hlog
  have hlog_ge : 1 / (12 * (n : ℝ) + 1) ≤ log (Stirling.stirlingSeq n) - log (√π) :=
    le_of_tendsto_of_tendsto hlim1 hlim2 (Filter.Eventually.of_forall htele)
  have hseq_pos : 0 < Stirling.stirlingSeq n := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm]
    exact Stirling.stirlingSeq'_pos m
  have hexp : √π * exp (1 / (12 * (n : ℝ) + 1)) ≤ Stirling.stirlingSeq n := by
    have h1 : log (√π * exp (1 / (12 * (n : ℝ) + 1))) ≤ log (Stirling.stirlingSeq n) := by
      rw [log_mul (by positivity) (exp_pos _).ne', log_exp]
      linarith
    exact (log_le_log_iff (by positivity) hseq_pos).1 h1
  have hden_pos : 0 < √(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n := by positivity
  have hmul : (n.factorial : ℝ) =
      Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := by
    rw [Stirling.stirlingSeq, div_mul_cancel₀ _ hden_pos.ne']
  have hsq : √(2 * π * (n : ℝ)) = √π * √(2 * (n : ℝ)) := by
    rw [← Real.sqrt_mul (by positivity)]; ring_nf
  rw [hmul]
  calc √(2 * π * n) * ((n : ℝ) / exp 1) ^ n * exp (1 / (12 * (n : ℝ) + 1))
      = (√π * exp (1 / (12 * (n : ℝ) + 1))) * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) := by
        rw [hsq]; ring
    _ ≤ Stirling.stirlingSeq n * (√(2 * (n : ℝ)) * ((n : ℝ) / exp 1) ^ n) :=
        mul_le_mul_of_nonneg_right hexp hden_pos.le

/-! ### Convexity bound for `g(α) = (α / (1 - α))^(1 - α) * e^(-α) ≤ 0.649` -/

private theorem exp_one_gt_bound : (1000000 : ℝ) / 367983 < exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
  have hsum : ∑ i ∈ Finset.range 7, (1 : ℝ) ^ i / (i.factorial : ℝ) = 1957 / 720 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hsum] at h
  linarith

private theorem exp_433_gt_bound : (1000 : ℝ) / 649 < exp (433 / 1000 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 433 / 1000) 5
  have hnum :
      (1000 : ℝ) / 649 < ∑ i ∈ Finset.range 5, (433 / 1000 : ℝ) ^ i / (i.factorial : ℝ) := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  exact hnum.trans_le h

/-- For every `α ∈ (0, 1)`, `(α / (1 - α))^(1 - α) * e^(-α) ≤ 0.649`. -/
theorem routing_base_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) :
    (α / (1 - α)) ^ (1 - α) * exp (-α) ≤ (649 / 1000 : ℝ) := by
  have h1a : 0 < 1 - α := by linarith
  set u : ℝ := (1 - α) / α
  have hu : 0 < u := div_pos h1a h0
  have hu1 : 0 < 1 + u := by linarith
  have hα_eq : α = 1 / (1 + u) := by
    simp only [u]; field_simp; ring
  have h1α_eq : 1 - α = u / (1 + u) := by
    simp only [u]; field_simp; ring
  -- Take logarithms: sufficient to prove `u * log u + 1 + (1 + u) * log (649/1000) ≥ 0`.
  have hlog1 : 0 < log (567 / 1000 : ℝ) + 1 + log (649 / 1000 : ℝ) := by
    have hmul : (1 : ℝ) < (567 / 1000 : ℝ) * (649 / 1000 : ℝ) * exp 1 := by
      have := exp_one_gt_bound; linarith
    have hlg := Real.log_pos hmul
    rw [log_mul (by positivity) (exp_pos 1).ne', log_mul (by positivity) (by positivity),
      log_exp] at hlg
    linarith
  have hlog2 : 0 < 1 - (567 / 1000 : ℝ) + log (649 / 1000 : ℝ) := by
    have hmul : (1 : ℝ) < (649 / 1000 : ℝ) * exp (433 / 1000 : ℝ) := by
      have := exp_433_gt_bound; linarith
    have hlg := Real.log_pos hmul
    rw [log_mul (by positivity) (exp_pos _).ne', log_exp] at hlg
    linarith
  -- Tangent inequality: `log (567/1000 / u) ≤ 567/1000 / u - 1`,
  -- hence `u * log u ≥ u * log (567/1000) + u - 567/1000`.
  have htan : u * log (567 / 1000 : ℝ) + u - (567 / 1000 : ℝ) ≤ u * log u := by
    have hle := Real.log_le_sub_one_of_pos (div_pos (by norm_num : (0 : ℝ) < 567 / 1000) hu)
    rw [log_div (by positivity) hu.ne'] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hu.le
    rw [mul_sub, mul_sub, mul_div_cancel₀ _ hu.ne'] at hmul
    linarith
  have hcomb : 0 ≤ u * log u + 1 + (1 + u) * log (649 / 1000 : ℝ) := by
    nlinarith
  have hlog_goal : log ((α / (1 - α)) ^ (1 - α) * exp (-α)) ≤ log (649 / 1000 : ℝ) := by
    rw [log_mul (rpow_pos_of_pos (div_pos h0 h1a) _).ne' (exp_pos _).ne',
      log_rpow (div_pos h0 h1a), log_exp]
    have hinv : log (α / (1 - α)) = -log u := by
      rw [show α / (1 - α) = u⁻¹ by simp only [u, inv_div], log_inv]
    rw [hinv, h1α_eq, hα_eq]
    rw [show u / (1 + u) * -log u + -(1 / (1 + u)) = -(u * log u + 1) / (1 + u) by ring]
    rw [div_le_iff₀ hu1]
    linarith
  exact (log_le_log_iff (by positivity) (by positivity)).1 hlog_goal

/-! ### Lemma 4 (`lem:num_routings`) and its `k = 1` boundary counterexample -/

/-- Counterexample at `k = 1, ℓ = 1` to the literal bound `√k * (0.649 * k)^k` of Lemma 4:
there is `1` routing of `1` path over a size-`1` top-cut, while `√1 * (0.649 * 1)^1 = 0.649 < 1`. -/
theorem num_routings_counterexample_k_one :
    √(1 : ℝ) * ((649 / 1000 : ℝ) * 1) ^ 1 <
      (Fintype.card { f : Fin 1 → Fin 1 // Function.Surjective f } : ℝ) := by
  rw [card_surjections_eq_stirlingSecond_mul_factorial]
  norm_num [Nat.stirlingSecond_self]

/-- **Lemma 4 (`lem:num_routings`, sharp repair for `k ≥ 2`)**: for every `k ≥ 2` and every
top-cut size `ℓ`, the number of routings `S(k, ℓ) * ℓ!` is at most `√k * (0.649 * k)^k`. -/
theorem card_surjections_le_sqrt_mul_pow {k : ℕ} (hk : 2 ≤ k) (l : ℕ) :
    (Fintype.card { f : Fin k → Fin l // Function.Surjective f } : ℝ) ≤
      √(k : ℝ) * ((649 / 1000 : ℝ) * k) ^ k := by
  rw [card_surjections_eq_stirlingSecond_mul_factorial]
  by_cases hl0 : l = 0
  · subst hl0
    have : Nat.stirlingSecond k 0 = 0 := by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      rw [Nat.add_comm]; rfl
    rw [this]
    simp only [Nat.factorial_zero, mul_one, CharP.cast_eq_zero]
    positivity
  by_cases hgt : k < l
  · rw [Nat.stirlingSecond_eq_zero_of_lt hgt]
    simp only [zero_mul, CharP.cast_eq_zero]
    positivity
  by_cases heq : l = k
  · -- Case `ℓ = k`: `S(k, k) * k! = k! ≤ √k * (0.649 * k)^k` for `k ≥ 2`.
    subst l
    rw [Nat.stirlingSecond_self, one_mul]
    have hrob := robbins_factorial_le (show 1 ≤ k by omega)
    have hpi : √(2 * π) * exp (1 / 24 : ℝ) ≤ (649 / 1000 * exp 1) ^ 2 := by
      have hexp1 : (2.718 : ℝ) < exp 1 := by
        have h := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 7
        have hs : ∑ i ∈ Finset.range 7, (1 : ℝ) ^ i / (i.factorial : ℝ) = 1957 / 720 := by
          norm_num [Finset.sum_range_succ, Nat.factorial]
        rw [hs] at h; linarith
      have hexp24 : exp (1 / 24 : ℝ) ≤ 267 / 256 := by
        have h := Real.exp_bound (x := (1 / 24 : ℝ)) (n := 2) (by norm_num) (by norm_num)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at h
        have habs := (abs_sub_le_iff.1 h).1
        norm_num at habs; linarith
      have hpi_ub : π < 3.15 := Real.pi_lt_d2
      have hsq : √(2 * π) < 2.52 := by
        rw [Real.sqrt_lt' (by norm_num)]; linarith
      nlinarith [Real.sqrt_nonneg (2 * π), exp_pos (1 / 24 : ℝ)]
    have hpow_ge : (649 / 1000 * exp 1) ^ 2 ≤ (649 / 1000 * exp 1) ^ k := by
      have hbase : (1 : ℝ) ≤ 649 / 1000 * exp 1 := by
        have := exp_one_gt_bound; linarith
      exact pow_le_pow_right₀ hbase hk
    have hexp_k : exp (1 / (12 * (k : ℝ))) ≤ exp (1 / 24 : ℝ) := by
      apply Real.exp_le_exp.2
      have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
      gcongr
      linarith
    have hsq_split : √(2 * π * (k : ℝ)) = √(2 * π) * √(k : ℝ) := by
      rw [Real.sqrt_mul (by positivity)]
    calc (k.factorial : ℝ)
        ≤ √(2 * π * k) * ((k : ℝ) / exp 1) ^ k * exp (1 / (12 * (k : ℝ))) := hrob
      _ = √(k : ℝ) * (√(2 * π) * exp (1 / (12 * (k : ℝ)))) * ((k : ℝ) / exp 1) ^ k := by
          rw [hsq_split]; ring
      _ ≤ √(k : ℝ) * (√(2 * π) * exp (1 / 24 : ℝ)) * ((k : ℝ) / exp 1) ^ k := by
          gcongr
      _ ≤ √(k : ℝ) * ((649 / 1000 * exp 1) ^ k) * ((k : ℝ) / exp 1) ^ k := by
          have htrans := hpi.trans hpow_ge
          gcongr
      _ = √(k : ℝ) * ((649 / 1000 : ℝ) * k) ^ k := by
          rw [mul_assoc, ← mul_pow]
          congr 2
          field_simp
  · -- Main case `1 ≤ ℓ < k`: Rennie–Dobson + Robbins + convexity bound on `g(α)`.
    have hl1 : 1 ≤ l := by omega
    have hlt : l < k := by omega
    have hkl : 1 ≤ k - l := by omega
    have hrd : (2 * Nat.stirlingSecond k l : ℝ) ≤ ((k.choose l * l ^ (k - l) : ℕ) : ℝ) := by
      exact_mod_cast rennie_dobson_stirlingSecond hl1 hlt
    have hchoose : ((k.choose l : ℕ) : ℝ) * (l.factorial : ℝ) * ((k - l).factorial : ℝ) =
        (k.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hlt.le
    have hkl_pos : (0 : ℝ) < ((k - l).factorial : ℝ) := by positivity
    have hbound1 : ((Nat.stirlingSecond k l * l.factorial : ℕ) : ℝ) ≤
        (1 / 2 : ℝ) * ((k.factorial : ℝ) / ((k - l).factorial : ℝ)) * (l : ℝ) ^ (k - l) := by
      push_cast at hrd ⊢
      have h1 : (Nat.stirlingSecond k l : ℝ) * (l.factorial : ℝ) ≤
          (1 / 2 : ℝ) * ((k.choose l : ℝ) * (l.factorial : ℝ)) * (l : ℝ) ^ (k - l) := by
        nlinarith [show (0 : ℝ) ≤ (l.factorial : ℝ) by positivity]
      have h2 : (k.choose l : ℝ) * (l.factorial : ℝ) =
          (k.factorial : ℝ) / ((k - l).factorial : ℝ) := by
        rw [eq_div_iff hkl_pos.ne']; exact hchoose
      rwa [h2] at h1
    have hrob_num := robbins_factorial_le (show 1 ≤ k by omega)
    have hrob_den := Stirling.le_factorial_stirling (k - l)
    have hden_pos : 0 < √(2 * π * ((k - l : ℕ) : ℝ)) * (((k - l : ℕ) : ℝ) / exp 1) ^ (k - l) := by
      have : (0 : ℝ) < ((k - l : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - l by omega)
      positivity
    have hratio : (k.factorial : ℝ) / ((k - l).factorial : ℝ) ≤
        (√(2 * π * k) * ((k : ℝ) / exp 1) ^ k * exp (1 / (12 * (k : ℝ)))) /
          (√(2 * π * ((k - l : ℕ) : ℝ)) * (((k - l : ℕ) : ℝ) / exp 1) ^ (k - l)) :=
      div_le_div₀ (by positivity) hrob_num hden_pos hrob_den
    -- Simplify the ratio of Stirling bounds.
    have hkR_pos : (0 : ℝ) < k := by positivity
    have hlR_pos : (0 : ℝ) < l := by positivity
    have hklR_eq : ((k - l : ℕ) : ℝ) = (k : ℝ) - (l : ℝ) := Nat.cast_sub hlt.le
    have hklR_pos : (0 : ℝ) < (k : ℝ) - (l : ℝ) := by rw [← hklR_eq]; positivity
    have hpref : (1 / 2 : ℝ) * (√(2 * π * k) / √(2 * π * ((k - l : ℕ) : ℝ))) *
        exp (1 / (12 * (k : ℝ))) ≤ √(k : ℝ) := by
      have hsq1 : √(2 * π * (k : ℝ)) = √(2 * π) * √(k : ℝ) := Real.sqrt_mul (by positivity) _
      have hsq2 : √(2 * π * ((k - l : ℕ) : ℝ)) = √(2 * π) * √(((k - l : ℕ) : ℝ)) :=
        Real.sqrt_mul (by positivity) _
      have hge1 : (1 : ℝ) ≤ √(((k - l : ℕ) : ℝ)) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ ((k - l : ℕ) : ℝ) := by exact_mod_cast hkl
        linarith
      have hexp_le : exp (1 / (12 * (k : ℝ))) ≤ 2 := by
        have hle : (1 : ℝ) / (12 * (k : ℝ)) ≤ 1 / 2 := by
          have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
          rw [div_le_div_iff₀ (by positivity) (by norm_num)]
          linarith
        have h1 := Real.exp_le_exp.2 hle
        have h2 : exp (1 / 2 : ℝ) ≤ 2 := by
          have := Real.exp_bound (x := (1 / 2 : ℝ)) (n := 2) (by norm_num) (by norm_num)
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            Nat.factorial, pow_zero, pow_one, Nat.cast_one, div_one] at this
          have habs := (abs_sub_le_iff.1 this).1
          norm_num at habs; linarith
        exact h1.trans h2
      rw [hsq1, hsq2, mul_div_mul_left _ _ (by positivity : √(2 * π) ≠ 0)]
      have hdiv : √(k : ℝ) / √(((k - l : ℕ) : ℝ)) ≤ √(k : ℝ) :=
        div_le_self (by positivity) hge1
      have h1 : (1 / 2 : ℝ) * (√(k : ℝ) / √(((k - l : ℕ) : ℝ))) * exp (1 / (12 * (k : ℝ))) ≤
          (1 / 2 : ℝ) * √(k : ℝ) * 2 := by gcongr
      linarith
    -- Rewrite the main power term in terms of `α = l / k`.
    set α : ℝ := (l : ℝ) / (k : ℝ)
    have hα0 : 0 < α := div_pos hlR_pos hkR_pos
    have hα1 : α < 1 := by rw [div_lt_one hkR_pos]; exact_mod_cast hlt
    have hbase := routing_base_le hα0 hα1
    have hpow_eq : ((k : ℝ) / exp 1) ^ k / (((k - l : ℕ) : ℝ) / exp 1) ^ (k - l) *
        (l : ℝ) ^ (k - l) =
        ((α / (1 - α)) ^ (1 - α) * exp (-α)) ^ k * (k : ℝ) ^ k := by
      rw [hklR_eq, div_pow, div_pow, div_div_eq_mul_div, mul_div_right_comm]
      have hexp_pow : (exp 1) ^ (k - l) / (exp 1) ^ k = (exp (-α)) ^ k := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_sub]
        congr 1
        rw [Nat.cast_sub hlt.le]
        simp only [α]
        field_simp
        ring
      have hrpow : ((α / (1 - α)) ^ (1 - α)) ^ k = ((l : ℝ) / ((k : ℝ) - (l : ℝ))) ^ (k - l) := by
        rw [← Real.rpow_natCast ((α / (1 - α)) ^ (1 - α)) k,
          ← Real.rpow_mul (div_pos hα0 (by linarith)).le]
        have hα_frac : α / (1 - α) = (l : ℝ) / ((k : ℝ) - (l : ℝ)) := by
          simp only [α]; field_simp
        have hexp_eq : (1 - α) * (k : ℝ) = ((k - l : ℕ) : ℝ) := by
          rw [hklR_eq]; simp only [α]; field_simp
        rw [hα_frac, hexp_eq, Real.rpow_natCast]
      rw [mul_pow, hrpow, ← hexp_pow, div_pow]
      field_simp
    calc ((Nat.stirlingSecond k l * l.factorial : ℕ) : ℝ)
        ≤ (1 / 2 : ℝ) * ((k.factorial : ℝ) / ((k - l).factorial : ℝ)) * (l : ℝ) ^ (k - l) := hbound1
      _ ≤ (1 / 2 : ℝ) * ((√(2 * π * k) * ((k : ℝ) / exp 1) ^ k * exp (1 / (12 * (k : ℝ)))) /
            (√(2 * π * ((k - l : ℕ) : ℝ)) * (((k - l : ℕ) : ℝ) / exp 1) ^ (k - l))) *
            (l : ℝ) ^ (k - l) := by gcongr
      _ = ((1 / 2 : ℝ) * (√(2 * π * k) / √(2 * π * ((k - l : ℕ) : ℝ))) *
            exp (1 / (12 * (k : ℝ)))) *
            (((k : ℝ) / exp 1) ^ k / (((k - l : ℕ) : ℝ) / exp 1) ^ (k - l) *
              (l : ℝ) ^ (k - l)) := by ring
      _ ≤ √(k : ℝ) * (((k : ℝ) / exp 1) ^ k / (((k - l : ℕ) : ℝ) / exp 1) ^ (k - l) *
            (l : ℝ) ^ (k - l)) := by
          exact mul_le_mul_of_nonneg_right hpref (by positivity)
      _ = √(k : ℝ) * (((α / (1 - α)) ^ (1 - α) * exp (-α)) ^ k * (k : ℝ) ^ k) := by
          rw [hpow_eq]
      _ ≤ √(k : ℝ) * ((649 / 1000 : ℝ) ^ k * (k : ℝ) ^ k) := by
          gcongr
      _ = √(k : ℝ) * ((649 / 1000 : ℝ) * k) ^ k := by rw [mul_pow]

/-- **Lemma 4 (`lem:num_routings`) on `Routing G ord i k`**: for every `k ≥ 2` and any top-cut
`A^+(S_i)`, there are at most `√k * (0.649 * k)^k` routings of `k` paths over `A^+(S_i)`. -/
theorem card_routing_le {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (ord : G.TopOrder) (i : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (Fintype.card (Routing G ord i k) : ℝ) ≤ √(k : ℝ) * ((649 / 1000 : ℝ) * k) ^ k := by
  rw [card_routing_eq, ← card_surjections_eq_stirlingSecond_mul_factorial]
  exact card_surjections_le_sqrt_mul_pow hk (ord.topCut i).card

end Papers.arxiv_1706_07851
