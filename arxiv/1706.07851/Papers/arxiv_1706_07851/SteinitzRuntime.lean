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

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Matrix.Basic
public import Papers.arxiv_1706_07851.BinaryILP
public import Papers.arxiv_1706_07851.DPAlgorithm
public import Papers.arxiv_1706_07851.RoutingBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Steinitz's Lemma, Pure-Integer Tube-BFS, Proposition 6, Theorem 7, and Theorem 1

This module proves Grinberg–Sevastyanov's Steinitz reordering lemma for `{0, 1}^r` vectors,
soundness, completeness, and cardinality bounds for pure-integer Tube-BFS, and the paper's
complexity bounds:
* **Proposition 6** (`prop:ilp-fpt`, `main.tex:570-574`): `O(k^{2.5k + o(k)} |L|)` binary ILP
  runtime bound (`prop_ilp_fpt`).
* **Theorem 7** (`thm:runtime`, `main.tex:580-604`):
  `4^{k^2} k^{1.5k} 1.765^k k^{o(k)} (n + λ)` Algorithm 1 runtime bound (`card_dpTable_le_main`,
  `thm_runtime`).
* **Theorem 1** (`mainthm`, `main.tex:125-130`): asymptotic `2^{O(k^2)} (n + λ)` bound
  (`thm_main_exp_sq`).
-/

public section

namespace Papers.arxiv_1706_07851

open Finset Filter

/-! ### Steinitz's Lemma (Grinberg–Sevastyanov 1980) for `{0, 1}^r` vectors -/

/-- One fractional-coordinate-elimination step for Grinberg–Sevastyanov: any `λ ∈ [0, 1]^S`
satisfying `∑_{q ∈ S} λ_q w_q = 0` and `∑_{q ∈ S} λ_q = c` can be moved to another solution
with at most `r + 1` strictly fractional coordinates `(0 < λ_q < 1)`. -/
private theorem exists_few_fractional {m r : ℕ} (w : Fin m → (Fin r → ℝ)) (S : Finset (Fin m))
    (c : ℝ) (hfeas : ∃ lam : Fin m → ℝ, (∀ q ∈ S, 0 ≤ lam q ∧ lam q ≤ 1) ∧
      (∑ q ∈ S, lam q = c) ∧ (∑ q ∈ S, lam q • w q = 0)) :
    ∃ lam : Fin m → ℝ, (∀ q ∈ S, 0 ≤ lam q ∧ lam q ≤ 1) ∧
      (∑ q ∈ S, lam q = c) ∧ (∑ q ∈ S, lam q • w q = 0) ∧
      (S.filter fun q => 0 < lam q ∧ lam q < 1).card ≤ r + 1 := by
  classical
  let frac : (Fin m → ℝ) → Finset (Fin m) := fun lam => S.filter fun q => 0 < lam q ∧ lam q < 1
  have hind : ∀ n (lam : Fin m → ℝ), (frac lam).card ≤ n →
      (∀ q ∈ S, 0 ≤ lam q ∧ lam q ≤ 1) → (∑ q ∈ S, lam q = c) → (∑ q ∈ S, lam q • w q = 0) →
      ∃ lam' : Fin m → ℝ, (∀ q ∈ S, 0 ≤ lam' q ∧ lam' q ≤ 1) ∧
        (∑ q ∈ S, lam' q = c) ∧ (∑ q ∈ S, lam' q • w q = 0) ∧ (frac lam').card ≤ r + 1 := by
    intro n
    induction n with
    | zero =>
      intro lam hcard h01 hsum hvec
      exact ⟨lam, h01, hsum, hvec, by omega⟩
    | succ n ih =>
      intro lam hcard h01 hsum hvec
      by_cases hle : (frac lam).card ≤ r + 1
      · exact ⟨lam, h01, hsum, hvec, hle⟩
      · let F := frac lam
        have hFcard : F.card = (frac lam).card := rfl
        let L : (F → ℝ) →ₗ[ℝ] (ℝ × (Fin r → ℝ)) :=
          { toFun := fun d => (∑ q : F, d q, ∑ q : F, d q • w q.val)
            map_add' := fun d₁ d₂ => by
              ext
              · simp [Finset.sum_add_distrib]
              · simp [add_smul, Finset.sum_add_distrib]
            map_smul' := fun a d => by
              ext
              · simp [Finset.mul_sum]
              · simp only [RingHom.id_apply, Prod.smul_snd, Pi.smul_apply, smul_eq_mul,
                  Finset.sum_apply, Finset.mul_sum]
                refine Finset.sum_congr rfl fun q _ => by ring }
        have hdom_gt : Module.finrank ℝ (ℝ × (Fin r → ℝ)) < Module.finrank ℝ (F → ℝ) := by
          rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fin_fun,
            Module.finrank_pi, Fintype.card_coe, hFcard]
          omega
        have hker_ne : LinearMap.ker L ≠ ⊥ := by
          intro hbot
          have hinj : Function.Injective L := LinearMap.ker_eq_bot.1 hbot
          have hle_rk := LinearMap.finrank_le_finrank_of_injective hinj
          omega
        obtain ⟨dF, hdF_mem, hdF_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker_ne
        have hdF_sum : ∑ q : F, dF q = 0 := congrArg Prod.fst (LinearMap.mem_ker.1 hdF_mem)
        have hdF_vec : ∑ q : F, dF q • w q.val = 0 :=
          congrArg Prod.snd (LinearMap.mem_ker.1 hdF_mem)
        obtain ⟨q₀, hq₀⟩ : ∃ q₀ : F, dF q₀ ≠ 0 := Function.ne_iff.1 hdF_ne
        let sgn : ℝ := if 0 < dF q₀ then 1 else -1
        let d : Fin m → ℝ := fun q => if hq : q ∈ F then sgn * dF ⟨q, hq⟩ else 0
        have hd_sum : ∑ q ∈ S, d q = 0 := by
          have hsub : F ⊆ S := Finset.filter_subset _ S
          have h1 : ∑ q ∈ S, d q = ∑ q ∈ F, d q := by
            symm; refine Finset.sum_subset hsub fun q _ hnot => by simp [d, hnot]
          rw [h1, ← Finset.sum_coe_sort F d]
          have h2 : ∑ q : F, d q.val = sgn * ∑ q : F, dF q := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => by simp [d, q.2]
          rw [h2, hdF_sum, mul_zero]
        have hd_vec : ∑ q ∈ S, d q • w q = 0 := by
          have hsub : F ⊆ S := Finset.filter_subset _ S
          have h1 : ∑ q ∈ S, d q • w q = ∑ q ∈ F, d q • w q := by
            symm; refine Finset.sum_subset hsub fun q _ hnot => by simp [d, hnot]
          rw [h1, ← Finset.sum_coe_sort F (fun q => d q • w q)]
          have h2 : ∑ q : F, d q.val • w q.val = sgn • ∑ q : F, dF q • w q.val := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => by
              simp [d, q.2, mul_smul]
          rw [h2, hdF_vec, smul_zero]
        have hd_pos_q0 : 0 < d q₀.val := by
          simp only [d, q₀.2, ↓reduceDIte, Subtype.coe_eta, sgn]
          split_ifs with h
          · linarith
          · have hlt : dF q₀ < 0 := lt_of_le_of_ne (not_lt.1 h) hq₀
            linarith
        let NZ := F.filter fun q => d q ≠ 0
        have hNZ_ne : NZ.Nonempty := ⟨q₀.val, Finset.mem_filter.2 ⟨q₀.2, hd_pos_q0.ne'⟩⟩
        let step : Fin m → ℝ := fun q => if 0 < d q then lam q / d q else (lam q - 1) / d q
        obtain ⟨qstar, hqstarNZ, hmin⟩ := Finset.exists_min_image NZ step hNZ_ne
        have hqstarF : qstar ∈ F := (Finset.mem_filter.1 hqstarNZ).1
        have hdqstar : d qstar ≠ 0 := (Finset.mem_filter.1 hqstarNZ).2
        have hqstar_bounds : 0 < lam qstar ∧ lam qstar < 1 := (Finset.mem_filter.1 hqstarF).2
        let t : ℝ := step qstar
        have ht_pos : 0 < t := by
          dsimp [t, step]
          split_ifs with h
          · exact div_pos hqstar_bounds.1 h
          · have hlt : d qstar < 0 := lt_of_le_of_ne (not_lt.1 h) hdqstar
            exact div_pos_of_neg_of_neg (by linarith) hlt
        let lam' : Fin m → ℝ := fun q => lam q - t * d q
        have hlam'_01 : ∀ q ∈ S, 0 ≤ lam' q ∧ lam' q ≤ 1 := by
          intro q hqS
          by_cases hqNZ : q ∈ NZ
          · have hqF : q ∈ F := (Finset.mem_filter.1 hqNZ).1
            have hdq : d q ≠ 0 := (Finset.mem_filter.1 hqNZ).2
            have hqb := (Finset.mem_filter.1 hqF).2
            have hle : t ≤ step q := hmin q hqNZ
            dsimp [step] at hle
            dsimp [lam']
            split_ifs at hle with hpos
            · have h1 : t * d q ≤ lam q := (le_div_iff₀ hpos).1 hle
              constructor <;> nlinarith
            · have hlt : d q < 0 := lt_of_le_of_ne (not_lt.1 hpos) hdq
              have hneg : 0 < -d q := neg_pos.2 hlt
              have hle' : t ≤ (1 - lam q) / (-d q) := by
                have heq : (lam q - 1) / d q = (1 - lam q) / (-d q) := by
                  field_simp [hdq]; ring
                rwa [← heq]
              have h1 : t * (-d q) ≤ 1 - lam q := (le_div_iff₀ hneg).1 hle'
              constructor <;> nlinarith
          · have hdq0 : d q = 0 := by
              by_cases hqF : q ∈ F
              · exact not_not.1 fun hne => hqNZ (Finset.mem_filter.2 ⟨hqF, hne⟩)
              · simp [d, hqF]
            simp only [lam', hdq0, mul_zero, sub_zero]
            exact h01 q hqS
        have hlam'_sum : ∑ q ∈ S, lam' q = c := by
          simp only [lam', Finset.sum_sub_distrib, ← Finset.mul_sum, hsum, hd_sum, mul_zero,
            sub_zero]
        have hlam'_vec : ∑ q ∈ S, lam' q • w q = 0 := by
          simp only [lam', sub_smul, Finset.sum_sub_distrib]
          have h1 : ∑ q ∈ S, (t * d q) • w q = t • ∑ q ∈ S, d q • w q := by
            rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun q _ => by rw [mul_smul]
          rw [h1, hvec, hd_vec, smul_zero, sub_zero]
        have hqstar_not : qstar ∉ frac lam' := by
          simp only [frac, Finset.mem_filter, not_and, not_lt]
          intro _
          dsimp [lam', t, step]
          split_ifs with h
          · rw [div_mul_cancel₀ _ hdqstar, sub_self]; intro h0; linarith
          · rw [div_mul_cancel₀ _ hdqstar]; intro _; linarith
        have hsub : frac lam' ⊆ F.erase qstar := by
          intro q hq
          have hqS := (Finset.mem_filter.1 hq).1
          have hqb := (Finset.mem_filter.1 hq).2
          refine Finset.mem_erase.2 ⟨fun heq => hqstar_not (heq ▸ hq), ?_⟩
          by_contra hnotF
          have hdq0 : d q = 0 := by simp [d, hnotF]
          have hlamq : lam' q = lam q := by simp [lam', hdq0]
          exact hnotF (Finset.mem_filter.2 ⟨hqS, hlamq ▸ hqb⟩)
        have hcard' : (frac lam').card ≤ n := by
          have hlt := Finset.card_erase_lt_of_mem hqstarF
          have hle_c := Finset.card_le_card hsub
          omega
        exact ih lam' hcard' hlam'_01 hlam'_sum hlam'_vec
  obtain ⟨lam, h01, hsum, hvec⟩ := hfeas
  exact hind S.card lam (Finset.card_filter_le _ _) h01 hsum hvec

/-- **Grinberg–Sevastyanov Steinitz's Lemma for `{0, 1}^r` vectors**: given `m > 0` vectors
`v_0, ..., v_{m-1} ∈ {0, 1}^r`, there exists a permutation `π` of `Fin m` such that every prefix
sum stays within `ℓ_∞`-distance `r` of the proportional average `(p / m) ∑_q v_q`. -/
theorem steinitz_zero_one {r m : ℕ} (hm : 0 < m) (v : Fin m → (Fin r → ℕ))
    (hv : ∀ q i, v q i ≤ 1) :
    ∃ π : Equiv.Perm (Fin m), ∀ p ≤ m, ∀ i : Fin r,
      |(∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), (v (π q) i : ℝ)) -
        ((p : ℝ) / (m : ℝ)) * (∑ q : Fin m, (v q i : ℝ))| ≤ (r : ℝ) := by
  classical
  let μ : Fin r → ℝ := fun i => (∑ q : Fin m, (v q i : ℝ)) / (m : ℝ)
  let w : Fin m → (Fin r → ℝ) := fun q i => (v q i : ℝ) - μ i
  have hmR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hw_sum : ∑ q : Fin m, w q = 0 := by
    ext i
    simp only [Finset.sum_apply, Pi.zero_apply, w, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, μ]
    field_simp [hmR.ne']
    ring
  have hw_norm : ∀ q i, |w q i| ≤ 1 := by
    intro q i
    have hμ0 : 0 ≤ μ i := div_nonneg (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _) hmR.le
    have hμ1 : μ i ≤ 1 := by
      dsimp [μ]
      rw [div_le_one hmR]
      calc ∑ q' : Fin m, (v q' i : ℝ)
          ≤ ∑ _q' : Fin m, (1 : ℝ) := Finset.sum_le_sum fun q' _ => by exact_mod_cast hv q' i
        _ = (m : ℝ) := by simp
    have hv0 : (0 : ℝ) ≤ (v q i : ℝ) := Nat.cast_nonneg _
    have hv1 : (v q i : ℝ) ≤ 1 := by exact_mod_cast hv q i
    rw [abs_le]; dsimp [w]; constructor <;> linarith
  by_cases hmr : m ≤ r
  · refine ⟨Equiv.refl (Fin m), fun p hp i => ?_⟩
    have heq : (∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), (v q i : ℝ)) -
        ((p : ℝ) / (m : ℝ)) * (∑ q : Fin m, (v q i : ℝ)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), w q i := by
      have hcard : (Finset.univ.filter (fun q : Fin m => q.val < p)).card = p := by
        have hbij : (Finset.univ.filter (fun q : Fin m => q.val < p)).card =
            (Finset.range p).card :=
          Finset.card_bij (fun q _ => q.val)
            (fun q hq => Finset.mem_range.2 (Finset.mem_filter.1 hq).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.1 ha) hp⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ha⟩, rfl⟩)
        simpa using hbij
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, μ]
      ring
    simp only [Equiv.refl_apply, heq]
    calc |∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), w q i|
        ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), |w q i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), (1 : ℝ) :=
          Finset.sum_le_sum fun q _ => hw_norm q i
      _ ≤ (m : ℝ) := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast (Finset.card_filter_le _ _).trans (by simp)
      _ ≤ (r : ℝ) := by exact_mod_cast hmr
  · have hrm : r ≤ m := by omega
    have hchain : ∀ d (hd : d ≤ m - r),
        ∃ (S : Finset (Fin m)) (lam : Fin m → ℝ) (tail : List (Fin m)),
          S.card = m - d ∧ tail.length = d ∧ tail.Nodup ∧ (∀ q ∈ tail, q ∉ S) ∧
          (∀ q ∈ S, 0 ≤ lam q ∧ lam q ≤ 1) ∧
          (∑ q ∈ S, lam q = ((m - d - r : ℕ) : ℝ)) ∧
          (∑ q ∈ S, lam q • w q = 0) ∧
          (∀ j (hj : j < d), ∀ i : Fin r,
            |∑ q ∈ S ∪ (tail.take j).toFinset, w q i| ≤ (r : ℝ)) := by
      intro d
      induction d with
      | zero =>
        intro _
        refine ⟨Finset.univ, fun _ => ((m - r : ℕ) : ℝ) / (m : ℝ), [], by simp, rfl,
          List.nodup_nil, (fun _ h => by cases h), fun _ _ => ?_, ?_, ?_, fun _ hj => by omega⟩
        · constructor
          · exact div_nonneg (Nat.cast_nonneg _) hmR.le
          · rw [div_le_one hmR]; exact_mod_cast Nat.sub_le m r
        · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            Nat.sub_zero]
          field_simp [hmR.ne']
        · rw [← Finset.smul_sum, hw_sum, smul_zero]
      | succ d ih =>
        intro hd
        obtain ⟨S, lam, tail, hScard, htlen, htnodup, htdisj, h01, hsum, hvec, htail_bd⟩ :=
          ih (by omega)
        have hp_gt : r < m - d := by omega
        let c' : ℝ := ((m - (d + 1) - r : ℕ) : ℝ)
        let c0 : ℝ := ((m - d - r : ℕ) : ℝ)
        have hc0_pos : 0 < c0 := by dsimp [c0]; exact_mod_cast (show 0 < m - d - r by omega)
        have hc'_le : c' ≤ c0 := by
          dsimp [c', c0]; exact_mod_cast (show m - (d + 1) - r ≤ m - d - r by omega)
        let lam_init : Fin m → ℝ := fun q => (c' / c0) * lam q
        have hfeas : ∃ lam' : Fin m → ℝ, (∀ q ∈ S, 0 ≤ lam' q ∧ lam' q ≤ 1) ∧
            (∑ q ∈ S, lam' q = c') ∧ (∑ q ∈ S, lam' q • w q = 0) := by
          refine ⟨lam_init, fun q hq => ?_, ?_, ?_⟩
          · have hfac0 : 0 ≤ c' / c0 := div_nonneg (Nat.cast_nonneg _) hc0_pos.le
            have hfac1 : c' / c0 ≤ 1 := (div_le_one hc0_pos).2 hc'_le
            exact ⟨mul_nonneg hfac0 (h01 q hq).1,
              (mul_le_mul hfac1 (h01 q hq).2 (h01 q hq).1 zero_le_one).trans (by norm_num)⟩
          · simp only [lam_init, ← Finset.mul_sum, hsum]
            change c' / c0 * c0 = c'
            field_simp [hc0_pos.ne']
          · have : ∑ q ∈ S, lam_init q • w q = (c' / c0) • ∑ q ∈ S, lam q • w q := by
              rw [Finset.smul_sum]
              refine Finset.sum_congr rfl fun q _ => by simp [lam_init, mul_smul]
            rw [this, hvec, smul_zero]
        obtain ⟨lam', h01', hsum', hvec', hfrac⟩ := exists_few_fractional w S c' hfeas
        have hex0 : ∃ q₀ ∈ S, lam' q₀ = 0 := by
          by_contra hno
          push Not at hno
          let Ones := S.filter fun q => lam' q = 1
          let Frac := S.filter fun q => 0 < lam' q ∧ lam' q < 1
          have hFrac_le : Frac.card ≤ r + 1 := hfrac
          have hdisj : Disjoint Ones Frac := Finset.disjoint_filter.2 fun _ _ h1 h2 => by linarith
          have hunion : Ones ∪ Frac = S := by
            ext q
            simp only [Ones, Frac, Finset.mem_union, Finset.mem_filter]
            refine ⟨fun h => h.elim And.left And.left, fun hq => ?_⟩
            have hb := h01' q hq
            have hne := hno q hq
            rcases eq_or_lt_of_le hb.2 with h1 | hlt1
            · exact Or.inl ⟨hq, h1⟩
            · exact Or.inr ⟨hq, lt_of_le_of_ne hb.1 hne.symm, hlt1⟩
          have hcard_sum : Ones.card + Frac.card = m - d := by
            rw [← Finset.card_union_of_disjoint hdisj, hunion, hScard]
          have hsum_split : ∑ q ∈ S, lam' q =
              (Ones.card : ℝ) + ∑ q ∈ Frac, lam' q := by
            rw [← hunion, Finset.sum_union hdisj]
            congr 1
            rw [Finset.sum_congr rfl fun q hq => (Finset.mem_filter.1 hq).2]
            simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
            rfl
          by_cases hFe : Frac.Nonempty
          · have hFpos : 0 < ∑ q ∈ Frac, lam' q :=
              Finset.sum_pos (fun q hq => (Finset.mem_filter.1 hq).2.1) hFe
            have hcard_ge : m - (d + 1) - r ≤ Ones.card := by omega
            have hcard_geR : c' ≤ (Ones.card : ℝ) := by dsimp [c']; exact_mod_cast hcard_ge
            linarith
          · have hF0 : Frac.card = 0 :=
              Finset.card_eq_zero.2 (Finset.not_nonempty_iff_eq_empty.1 hFe)
            have hOnes_eq : Ones.card = m - d := by omega
            have hsum_ge : ((m - d : ℕ) : ℝ) ≤ c' := by
              rw [Finset.not_nonempty_iff_eq_empty.1 hFe, Finset.sum_empty, add_zero,
                hOnes_eq] at hsum_split
              linarith
            have hnat_ge : m - d ≤ m - (d + 1) - r := by
              dsimp [c'] at hsum_ge; exact_mod_cast hsum_ge
            omega
        obtain ⟨q₀, hq₀S, hq₀0⟩ := hex0
        let S' := S.erase q₀
        have hS'card : S'.card = m - (d + 1) := by
          rw [Finset.card_erase_of_mem hq₀S, hScard]; omega
        have hS'01 : ∀ q ∈ S', 0 ≤ lam' q ∧ lam' q ≤ 1 := fun q hq =>
          h01' q (Finset.mem_of_mem_erase hq)
        have hS'sum : ∑ q ∈ S', lam' q = c' := by
          rw [← Finset.add_sum_erase S lam' hq₀S, hq₀0, zero_add] at hsum'; exact hsum'
        have hS'vec : ∑ q ∈ S', lam' q • w q = 0 := by
          rw [← Finset.add_sum_erase S (fun q => lam' q • w q) hq₀S, hq₀0, zero_smul,
            zero_add] at hvec'
          exact hvec'
        have hS'_bd : ∀ i : Fin r, |∑ q ∈ S', w q i| ≤ (r : ℝ) := by
          intro i
          have hzero : ∑ q ∈ S', lam' q * w q i = 0 := by
            have := congrFun hS'vec i
            simpa [Finset.sum_apply] using this
          have heq : ∑ q ∈ S', w q i = ∑ q ∈ S', (1 - lam' q) * w q i := by
            simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hzero, sub_zero]
          rw [heq]
          calc |∑ q ∈ S', (1 - lam' q) * w q i|
              ≤ ∑ q ∈ S', |(1 - lam' q) * w q i| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ q ∈ S', (1 - lam' q) := by
                refine Finset.sum_le_sum fun q hq => ?_
                rw [abs_mul, abs_of_nonneg (by linarith [(hS'01 q hq).2])]
                exact mul_le_of_le_one_right (by linarith [(hS'01 q hq).2]) (hw_norm q i)
            _ = (S'.card : ℝ) - c' := by
                rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hS'sum]
            _ = (r : ℝ) := by
                rw [hS'card]
                have h1 : (m - (d + 1) - r : ℕ) + r = m - (d + 1) := by omega
                have h2 : c' + (r : ℝ) = ((m - (d + 1) : ℕ) : ℝ) := by
                  dsimp [c']; exact_mod_cast h1
                linarith
        refine ⟨S', lam', q₀ :: tail, hS'card, by simp [htlen],
          List.nodup_cons.2 ⟨fun h => htdisj q₀ h hq₀S, htnodup⟩, ?_, hS'01, hS'sum, hS'vec, ?_⟩
        · intro q hq hqS'
          rcases List.mem_cons.1 hq with rfl | hqt
          · exact Finset.notMem_erase q S hqS'
          · exact htdisj q hqt (Finset.mem_of_mem_erase hqS')
        · intro j hj i
          cases j with
          | zero => simpa using hS'_bd i
          | succ j =>
            have hset : S' ∪ ((q₀ :: tail).take (j + 1)).toFinset = S ∪ (tail.take j).toFinset := by
              ext q
              simp only [List.take_succ_cons, List.toFinset_cons, Finset.mem_union,
                Finset.mem_insert, S', Finset.mem_erase]
              by_cases hq : q = q₀
              · subst hq; simp [hq₀S]
              · simp [hq]
            rw [hset]
            exact htail_bd j (by omega) i
    obtain ⟨S0, _, tail, hS0card, htlen, htnodup, htdisj, _, _, _, htail_bd⟩ :=
      hchain (m - r) le_rfl
    have hS0r : S0.card = r := by omega
    let e0 : Fin r ≃ S0 := (Fintype.equivFinOfCardEq (Fintype.card_coe S0 |>.trans hS0r)).symm
    let f : Fin m → Fin m := fun j =>
      if hj : j.val < r then (e0 ⟨j.val, hj⟩).val
      else tail[j.val - r]'(by omega)
    have hf_inj : Function.Injective f := by
      intro a b hab
      dsimp only [f] at hab
      split_ifs at hab with ha hb hb
      · have h1 := e0.injective (Subtype.ext hab)
        exact Fin.ext (by simpa using congrArg Fin.val h1)
      · exfalso
        exact htdisj (tail[b.val - r]'(by omega)) (List.getElem_mem _) (hab ▸ (e0 ⟨a.val, ha⟩).2)
      · exfalso
        exact htdisj (tail[a.val - r]'(by omega)) (List.getElem_mem _)
          (hab.symm ▸ (e0 ⟨b.val, hb⟩).2)
      · have h1 := (List.nodup_iff_injective_getElem.1 htnodup)
          (a₁ := ⟨a.val - r, by omega⟩) (a₂ := ⟨b.val - r, by omega⟩) hab
        have hval := congrArg Fin.val h1
        dsimp at hval
        exact Fin.ext (by omega)
    let π : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    refine ⟨π, fun p hp i => ?_⟩
    have heq_w : (∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), (v (π q) i : ℝ)) -
        ((p : ℝ) / (m : ℝ)) * (∑ q : Fin m, (v q i : ℝ)) =
        ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), w (π q) i := by
      have hcard : (Finset.univ.filter (fun q : Fin m => q.val < p)).card = p := by
        have hbij : (Finset.univ.filter (fun q : Fin m => q.val < p)).card =
            (Finset.range p).card :=
          Finset.card_bij (fun q _ => q.val)
            (fun q hq => Finset.mem_range.2 (Finset.mem_filter.1 hq).2)
            (fun _ _ _ _ h => Fin.ext h)
            (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.1 ha) hp⟩,
              Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ha⟩, rfl⟩)
        simpa using hbij
      simp only [w, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, μ]
      ring
    rw [heq_w]
    by_cases hpr : p < r
    · calc |∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), w (π q) i|
          ≤ ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), |w (π q) i| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), (1 : ℝ) :=
            Finset.sum_le_sum fun q _ => hw_norm (π q) i
        _ = (p : ℝ) := by
            have hcard : (Finset.univ.filter (fun q : Fin m => q.val < p)).card = p := by
              have hbij : (Finset.univ.filter (fun q : Fin m => q.val < p)).card =
                  (Finset.range p).card :=
                Finset.card_bij (fun q _ => q.val)
                  (fun q hq => Finset.mem_range.2 (Finset.mem_filter.1 hq).2)
                  (fun _ _ _ _ h => Fin.ext h)
                  (fun a ha => ⟨⟨a, lt_of_lt_of_le (Finset.mem_range.1 ha) hp⟩,
                    Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 ha⟩, rfl⟩)
              simpa using hbij
            simp [hcard]
        _ ≤ (r : ℝ) := by exact_mod_cast hpr.le
    · by_cases hpm : p = m
      · subst p
        have hall : (Finset.univ.filter fun q : Fin m => q.val < m) = Finset.univ :=
          Finset.filter_true_of_mem fun q _ => q.2
        rw [hall, Equiv.sum_comp π (fun x => w x i)]
        have h0 : ∑ x : Fin m, w x i = 0 := by
          have := congrFun hw_sum i; simpa [Finset.sum_apply] using this
        rw [h0, abs_zero]
        exact Nat.cast_nonneg r
      · have hjlt : p - r < m - r := by omega
        have himg : (Finset.univ.filter (fun q : Fin m => q.val < p)).image π =
            S0 ∪ (tail.take (p - r)).toFinset := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, List.mem_toFinset]
          constructor
          · rintro ⟨q, hqp, rfl⟩
            change f q ∈ S0 ∨ f q ∈ tail.take (p - r)
            dsimp [f]
            split_ifs with hqr
            · exact Or.inl (e0 ⟨q.val, hqr⟩).2
            · right
              rw [List.mem_iff_getElem]
              refine ⟨q.val - r, ?_, ?_⟩
              · rw [List.length_take]; omega
              · rw [List.getElem_take]
          · rintro (hxS0 | hxt)
            · let idx : Fin r := e0.symm ⟨x, hxS0⟩
              have hidx_lt : idx.val < r := idx.2
              refine ⟨⟨idx.val, lt_of_lt_of_le hidx_lt hrm⟩, by dsimp; omega, ?_⟩
              change f ⟨idx.val, _⟩ = x
              simp [f, hidx_lt, idx]
            · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hxt
              rw [List.length_take] at hidx
              have hidx_lt : idx < p - r := lt_of_lt_of_le hidx (Nat.min_le_left _ _)
              refine ⟨⟨r + idx, by omega⟩, by dsimp; omega, ?_⟩
              change f ⟨r + idx, _⟩ = _
              have hnot : ¬ r + idx < r := by omega
              simp [f, hnot, List.getElem_take]
        have hsum_eq : ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), w (π q) i =
            ∑ x ∈ S0 ∪ (tail.take (p - r)).toFinset, w x i := by
          rw [← himg, Finset.sum_image fun a _ b _ h => π.injective h]
        rw [hsum_eq]
        exact htail_bd (p - r) hjlt i

/-! ### Pure-Integer Tube-BFS: Soundness, Completeness, and State-Space Bound -/

/-- Pure-integer tube grid around the diagonal from `0` to `b'` at resolution `M ≥ 1`:
points `s ≤ b'` staying within `(r + 1)` grid cells of `(t / M) b'` for some integer `t ≤ M`. -/
@[expose] def InTubeGrid {r : ℕ} (b' : Fin r → ℕ) (M : ℕ) (s : Fin r → ℕ) : Prop :=
  (∀ i, s i ≤ b' i) ∧
    ∃ t ≤ M, ∀ i : Fin r, Int.natAbs ((M : ℤ) * (s i : ℤ) - (t : ℤ) * (b' i : ℤ)) ≤ (r + 1) * M

theorem inTubeGrid_iff {r : ℕ} (b' : Fin r → ℕ) (M : ℕ) (s : Fin r → ℕ) :
    InTubeGrid b' M s ↔
      (∀ i, s i ≤ b' i) ∧
        ∃ t ≤ M, ∀ i : Fin r,
          Int.natAbs ((M : ℤ) * (s i : ℤ) - (t : ℤ) * (b' i : ℤ)) ≤ (r + 1) * M := Iff.rfl

/-- Finite enumeration of all candidate grid points around the diagonal `(t / M) b'`,
indexed by `(t, δ) ∈ Fin (M + 1) × (Fin r → Fin (2 * r + 3))`. -/
@[expose] def tubeGridCandidate {r : ℕ} (b' : Fin r → ℕ) (M : ℕ)
    (td : Fin (M + 1) × (Fin r → Fin (2 * r + 3))) : Fin r → ℕ :=
  fun i => td.1.val * b' i / M + (td.2 i).val - (r + 1)

/-- Explicit finite set containing every point of `InTubeGrid b' M`, of cardinality at most
`(M + 1) * (2 * r + 3)^r`. -/
def tubeGridFinset {r : ℕ} (b' : Fin r → ℕ) (M : ℕ) : Finset (Fin r → ℕ) :=
  Finset.univ.image (tubeGridCandidate b' M)

theorem card_tubeGridFinset_le {r : ℕ} (b' : Fin r → ℕ) (M : ℕ) :
    (tubeGridFinset b' M).card ≤ (M + 1) * (2 * r + 3) ^ r := by
  calc (tubeGridFinset b' M).card
      ≤ (Finset.univ : Finset (Fin (M + 1) × (Fin r → Fin (2 * r + 3)))).card :=
        Finset.card_image_le
    _ = (M + 1) * (2 * r + 3) ^ r := by simp

theorem mem_tubeGridFinset_of_inTubeGrid {r : ℕ} {b' : Fin r → ℕ} {M : ℕ} (hM : 1 ≤ M)
    {s : Fin r → ℕ} (hs : InTubeGrid b' M s) : s ∈ tubeGridFinset b' M := by
  obtain ⟨_, t, htM, hdist⟩ := hs
  have hcoord : ∀ i : Fin r, ∃ δ : Fin (2 * r + 3),
      t * b' i / M + δ.val - (r + 1) = s i := by
    intro i
    have hd := hdist i
    have habs : -(((r + 1) * M : ℕ) : ℤ) ≤ (M : ℤ) * (s i : ℤ) - (t : ℤ) * (b' i : ℤ) ∧
        (M : ℤ) * (s i : ℤ) - (t : ℤ) * (b' i : ℤ) ≤ (((r + 1) * M : ℕ) : ℤ) := by
      have h1 : |(M : ℤ) * (s i : ℤ) - (t : ℤ) * (b' i : ℤ)| ≤ (((r + 1) * M : ℕ) : ℤ) := by
        rw [← Int.natCast_natAbs]; exact_mod_cast hd
      exact abs_le.1 h1
    set c := t * b' i / M with hc_def
    have hc_le : M * c ≤ t * b' i := Nat.mul_div_le (t * b' i) M
    have hc_lt : t * b' i < M * (c + 1) := by
      have hmod := Nat.mod_lt (t * b' i) (show 0 < M by omega)
      have hdm : M * c + t * b' i % M = t * b' i := by
        rw [hc_def]; exact Nat.div_add_mod (t * b' i) M
      nlinarith
    have hlow : c ≤ s i + (r + 1) := by
      have : (M : ℤ) * (c : ℤ) ≤ (M : ℤ) * ((s i + (r + 1) : ℕ) : ℤ) := by
        have h1 : (M : ℤ) * (c : ℤ) ≤ (t : ℤ) * (b' i : ℤ) := by exact_mod_cast hc_le
        push_cast at habs ⊢; nlinarith
      have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
      have h2 : (c : ℤ) ≤ ((s i + (r + 1) : ℕ) : ℤ) := le_of_mul_le_mul_left this hM_pos
      exact_mod_cast h2
    have hhigh : s i ≤ c + (r + 1) := by
      have : (M : ℤ) * (s i : ℤ) < (M : ℤ) * ((c + r + 2 : ℕ) : ℤ) := by
        have h1 : (t : ℤ) * (b' i : ℤ) < (M : ℤ) * ((c + 1 : ℕ) : ℤ) := by exact_mod_cast hc_lt
        push_cast at habs ⊢; nlinarith
      have hM_pos : (0 : ℤ) < (M : ℤ) := by exact_mod_cast (show 0 < M by omega)
      have h2 : (s i : ℤ) < ((c + r + 2 : ℕ) : ℤ) := lt_of_mul_lt_mul_left this hM_pos.le
      have h3 : s i < c + r + 2 := by exact_mod_cast h2
      omega
    refine ⟨⟨s i + (r + 1) - c, by omega⟩, by dsimp; omega⟩
  choose δ hδ using hcoord
  exact Finset.mem_image.2 ⟨(⟨t, by omega⟩, δ), Finset.mem_univ _, funext hδ⟩

/-- `TubeReachable A b' M d s` holds when `s` is reachable from `0` in at most `d` column-addition
steps staying inside `InTubeGrid b' M`. -/
@[expose] def TubeReachable {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℕ) (b' : Fin r → ℕ) (M : ℕ) :
    ℕ → (Fin r → ℕ) → Prop
  | 0, s => s = 0
  | d + 1, s =>
    TubeReachable A b' M d s ∨
      (InTubeGrid b' M s ∧ ∃ s' j, TubeReachable A b' M d s' ∧ ∀ i, s i = s' i + A i j)

/-- **Tube-BFS Soundness**: any point reachable by Tube-BFS is a nonnegative integer combination
`A *ᵥ y` of the columns of `A`. -/
theorem tubeReachable_sound {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℕ) (b' : Fin r → ℕ) (M d : ℕ)
    {s : Fin r → ℕ} (h : TubeReachable A b' M d s) :
    ∃ y : Fin k → ℕ, ∀ i : Fin r, ∑ j : Fin k, A i j * y j = s i := by
  induction d generalizing s with
  | zero =>
    subst h
    exact ⟨0, fun i => by simp⟩
  | succ d ih =>
    rcases h with hprev | ⟨_, s', j₀, hprev, hstep⟩
    · exact ih hprev
    · obtain ⟨y, hy⟩ := ih hprev
      refine ⟨fun j => y j + if j = j₀ then 1 else 0, fun i => ?_⟩
      simp only [mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hy i, hstep i]

/-- **Tube-BFS Completeness**: if `A ∈ {0, 1}^{r × k}` has a bounded solution `y : Fin k → ℕ`
with `A *ᵥ y = b'` and `M = max 1 (sup b')`, then `b'` is reached inside `InTubeGrid b' M` in
`∑_j y_j` steps. -/
theorem tubeReachable_complete {r k : ℕ} (A : Matrix (Fin r) (Fin k) ℕ)
    (hA : ∀ i j, A i j ≤ 1) (b' : Fin r → ℕ) {y : Fin k → ℕ}
    (hy : ∀ i : Fin r, ∑ j : Fin k, A i j * y j = b' i) :
    let M := max 1 (Finset.univ.sup b')
    TubeReachable A b' M (∑ j : Fin k, y j) b' := by
  classical
  intro M
  have hM_pos : 1 ≤ M := le_max_left _ _
  have hb'_le_M : ∀ i : Fin r, b' i ≤ M := fun i =>
    (Finset.le_sup (f := b') (Finset.mem_univ i)).trans (le_max_right _ _)
  set m := ∑ j : Fin k, y j with hm_def
  by_cases hm0 : m = 0
  · have hy0 : ∀ j, y j = 0 := fun j =>
      (Finset.sum_eq_zero_iff.1 hm0) j (Finset.mem_univ j)
    have hb0 : b' = 0 := funext fun i => by rw [← hy i]; simp [hy0]
    rw [hm0, hb0]; rfl
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
    let colList : List (Fin k) := (List.finRange k).flatMap fun j => List.replicate (y j) j
    have hperm_k : (Finset.univ : Finset (Fin k)).toList.Perm (List.finRange k) :=
      (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange k)).2 fun _ => by
        simp
    have hsum_finRange : ∀ g : Fin k → ℕ, ((List.finRange k).map g).sum = ∑ j : Fin k, g j :=
      fun g => by
        rw [← (hperm_k.map g).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
        rfl
    have hcl_len : colList.length = m := by
      rw [List.length_flatMap]
      simp only [List.length_replicate, hm_def]
      exact hsum_finRange y
    let idxOf : Fin m → Fin k := fun q => colList[q.val]'(by omega)
    let v : Fin m → (Fin r → ℕ) := fun q i => A i (idxOf q)
    have hv_le1 : ∀ q i, v q i ≤ 1 := fun q i => hA i (idxOf q)
    have hv_sum : ∀ i : Fin r, ∑ q : Fin m, v q i = b' i := by
      intro i
      rw [← hy i]
      have hcount : ∀ j : Fin k, (Finset.univ.filter fun q : Fin m => idxOf q = j).card = y j := by
        intro j
        have h1 : colList.count j = y j := by
          dsimp [colList]
          rw [List.count_flatMap]
          have hstep : ∀ j' : Fin k, (List.replicate (y j') j').count j =
              if j' = j then y j' else 0 := fun j' => by
            by_cases hjj : j' = j
            · subst hjj; simp
            · simp [hjj, List.count_replicate]
          have hmap : List.map (List.count j ∘ fun j' => List.replicate (y j') j')
              (List.finRange k) = List.map (fun j' => if j' = j then y j' else 0)
              (List.finRange k) :=
            List.map_congr_left fun j' _ => hstep j'
          rw [hmap, hsum_finRange]
          simp
        rw [← h1]
        have hperm : (List.finRange m).map idxOf = colList := by
          refine List.ext_getElem (by simp [hcl_len]) fun a ha1 ha2 => ?_
          simp [idxOf]
        rw [← hperm, List.count_eq_length_filter, List.filter_map, List.length_map]
        have hperm_m : (Finset.univ : Finset (Fin m)).toList.Perm (List.finRange m) :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _) (List.nodup_finRange m)).2 fun _ =>
            by simp
        have hpm' := hperm_m.filter (fun q => decide (idxOf q = j))
        have heq_f : (Finset.univ.filter fun q : Fin m => idxOf q = j).toList.Perm
            ((Finset.univ : Finset (Fin m)).toList.filter fun q => decide (idxOf q = j)) :=
          (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
            ((Finset.nodup_toList _).filter _)).2 fun _ => by simp
        have hfilt_eq : (List.finRange m).filter (fun q => decide (idxOf q = j)) =
            (List.finRange m).filter ((fun x => x == j) ∘ idxOf) :=
          List.filter_congr fun q _ => by by_cases h : idxOf q = j <;> simp [h]
        rw [← Finset.length_toList, (heq_f.trans hpm').length_eq, hfilt_eq]
      calc ∑ q : Fin m, A i (idxOf q)
          = ∑ j : Fin k, ∑ q ∈ Finset.univ.filter (fun q : Fin m => idxOf q = j), A i (idxOf q) :=
            (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
        _ = ∑ j : Fin k, A i j * y j := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_congr rfl fun q hq => by rw [(Finset.mem_filter.1 hq).2]]
            rw [Finset.sum_const, hcount j, smul_eq_mul, mul_comm]
    obtain ⟨π, hπ⟩ := steinitz_zero_one hm_pos v hv_le1
    let pref : ℕ → (Fin r → ℕ) := fun p i =>
      ∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p), v (π q) i
    have hpref_reach : ∀ p ≤ m, TubeReachable A b' M p (pref p) := by
      intro p
      induction p with
      | zero =>
        intro _
        have h0 : pref 0 = 0 := funext fun i => by simp [pref]
        rw [h0]; rfl
      | succ p ih =>
        intro hp
        right
        refine ⟨?_, pref p, idxOf (π ⟨p, by omega⟩), ih (by omega), fun i => ?_⟩
        · refine ⟨fun i => ?_, ?_⟩
          · have hsub : (Finset.univ.filter fun q : Fin m => q.val < p + 1) ⊆ Finset.univ :=
              Finset.subset_univ _
            calc pref (p + 1) i
                ≤ ∑ q : Fin m, v (π q) i :=
                  Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Nat.zero_le _
              _ = ∑ q : Fin m, v q i := Equiv.sum_comp π (fun q => v q i)
              _ = b' i := hv_sum i
          · let tR : ℝ := ((p + 1 : ℕ) : ℝ) / (m : ℝ) * (M : ℝ)
            have htR_nn : 0 ≤ tR := by positivity
            have htR_le : tR ≤ (M : ℝ) := by
              have hdiv : ((p + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 :=
                (div_le_one (by exact_mod_cast hm_pos)).2 (by exact_mod_cast hp)
              dsimp [tR]
              exact mul_le_of_le_one_left (Nat.cast_nonneg M) hdiv
            let t : ℕ := Nat.floor tR
            have ht_le_M : t ≤ M := Nat.floor_le_of_le htR_le
            have ht_diff : |tR - (t : ℝ)| ≤ 1 := by
              have h1 : (t : ℝ) ≤ tR := Nat.floor_le htR_nn
              have h2 : tR < (t : ℝ) + 1 := Nat.lt_floor_add_one tR
              rw [abs_le]; constructor <;> linarith
            refine ⟨t, ht_le_M, fun i => ?_⟩
            have hst := hπ (p + 1) hp i
            have hsum_cast : (∑ q : Fin m, (v q i : ℝ)) = (b' i : ℝ) := by
              rw [← Nat.cast_sum, hv_sum i]
            have hpref_cast : (∑ q ∈ Finset.univ.filter (fun q : Fin m => q.val < p + 1),
                (v (π q) i : ℝ)) = (pref (p + 1) i : ℝ) := by
              simp [pref]
            rw [hsum_cast, hpref_cast] at hst
            have hreal : |(M : ℝ) * (pref (p + 1) i : ℝ) - (t : ℝ) * (b' i : ℝ)| ≤
                (((r + 1) * M : ℕ) : ℝ) := by
              have hsplit : (M : ℝ) * (pref (p + 1) i : ℝ) - (t : ℝ) * (b' i : ℝ) =
                  (M : ℝ) * ((pref (p + 1) i : ℝ) - ((p + 1 : ℕ) : ℝ) / (m : ℝ) * (b' i : ℝ)) +
                    (tR - (t : ℝ)) * (b' i : ℝ) := by
                dsimp [tR]; ring
              rw [hsplit]
              calc |(M : ℝ) * ((pref (p + 1) i : ℝ) - ((p + 1 : ℕ) : ℝ) / (m : ℝ) * (b' i : ℝ)) +
                    (tR - (t : ℝ)) * (b' i : ℝ)|
                  ≤ |(M : ℝ) * ((pref (p + 1) i : ℝ) - ((p + 1 : ℕ) : ℝ) / (m : ℝ) * (b' i : ℝ))| +
                      |(tR - (t : ℝ)) * (b' i : ℝ)| := abs_add_le _ _
                _ = (M : ℝ) * |(pref (p + 1) i : ℝ) - ((p + 1 : ℕ) : ℝ) / (m : ℝ) * (b' i : ℝ)| +
                      |tR - (t : ℝ)| * (b' i : ℝ) := by
                    simp only [abs_mul, Nat.abs_cast]
                _ ≤ (M : ℝ) * (r : ℝ) + 1 * (M : ℝ) := by
                    have hbM : (b' i : ℝ) ≤ (M : ℝ) := by exact_mod_cast hb'_le_M i
                    have h1 := mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg M)
                    have h2 := mul_le_mul ht_diff hbM (Nat.cast_nonneg _) zero_le_one
                    linarith
                _ = (((r + 1) * M : ℕ) : ℝ) := by push_cast; ring
            have hcast_eq : (Int.natAbs ((M : ℤ) * (pref (p + 1) i : ℤ) -
                (t : ℤ) * (b' i : ℤ)) : ℝ) =
                |(M : ℝ) * (pref (p + 1) i : ℝ) - (t : ℝ) * (b' i : ℝ)| := by
              rw [← Int.cast_natCast (R := ℝ), Int.natCast_natAbs, Int.cast_abs]
              push_cast; rfl
            have hcast : (Int.natAbs ((M : ℤ) * (pref (p + 1) i : ℤ) -
                (t : ℤ) * (b' i : ℤ)) : ℝ) ≤ (((r + 1) * M : ℕ) : ℝ) :=
              hcast_eq ▸ hreal
            exact_mod_cast hcast
        · have hfilt : (Finset.univ.filter fun q : Fin m => q.val < p + 1) =
              insert ⟨p, by omega⟩ (Finset.univ.filter fun q : Fin m => q.val < p) := by
            ext q
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.ext_iff]
            omega
          have hnot : (⟨p, by omega⟩ : Fin m) ∉
              Finset.univ.filter (fun q : Fin m => q.val < p) := by simp
          dsimp [pref]
          rw [hfilt, Finset.sum_insert hnot, add_comm]
    have hpref_m : pref m = b' := funext fun i => by
      have hall : (Finset.univ.filter fun q : Fin m => q.val < m) = Finset.univ :=
        Finset.filter_true_of_mem fun q _ => q.2
      dsimp [pref]
      rw [hall, Equiv.sum_comp π (fun q => v q i), hv_sum i]
    simpa [hpref_m] using hpref_reach m le_rfl

/-! ### Proposition 6 (`prop:ilp-fpt`), Theorem 7 (`thm:runtime`), and Theorem 1 (`mainthm`) -/

/-- Exact upper bound on the number of arithmetic/table operations of our Cramer + Tube-BFS
binary ILP solver on a reduced `r × k` (`r ≤ k`) binary linear system of encoding length
`L_bits`. -/
@[expose] noncomputable def ilpOpCount (k L_bits : ℕ) : ℝ :=
  ((4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ 2 +
    (2 * (k : ℝ) ^ 2 * (k.factorial : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ k * (k : ℝ) ^ 2) *
    (L_bits : ℝ)

/-- Total operation count of Algorithm 1 on an `n`-vertex DAG with parameter `k` and maximum
flow bit-length `λ`. -/
@[expose] noncomputable def algMainCost (k n lam : ℕ) : ℝ :=
  (√(k : ℝ) * (4 : ℝ) ^ (k ^ 2) * (649 / 1000 : ℝ) ^ k / (k.factorial : ℝ)) *
    ((k : ℝ) ^ 3 * (n : ℝ) + ilpOpCount k (k ^ 2 * lam))

private lemma factorial_le_pow (k : ℕ) : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by
  exact_mod_cast Nat.factorial_le_pow k

private lemma pow_div_factorial_le_exp (k : ℕ) :
    (k : ℝ) ^ k / (k.factorial : ℝ) ≤ (Real.exp 1) ^ k := by
  rw [← Real.exp_nat_mul, mul_one, div_le_iff₀ (by positivity)]
  have h1 := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg k) (k + 1)
  have hterm : (k : ℝ) ^ k / (k.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (k + 1), (k : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i => (k : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self k))
  have h2 : (k : ℝ) ^ k / (k.factorial : ℝ) ≤ Real.exp (k : ℝ) := hterm.trans h1
  rwa [div_le_iff₀ (by positivity)] at h2

private lemma tendsto_log_poly_exp_div_mul_log {C B : ℝ} (hC : 0 < C) (hB : 0 < B) (d : ℕ) :
    Tendsto (fun k : ℕ => Real.log (C * (k : ℝ) ^ d * B ^ k) / ((k : ℝ) * Real.log (k : ℝ)))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun k : ℕ => Real.log C / ((k : ℝ) * Real.log (k : ℝ))) atTop (nhds 0) := by
    refine tendsto_const_nhds.div_atTop ?_
    have hk : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    have hlog : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp hk
    exact hk.atTop_mul_atTop₀ hlog
  have h2 : Tendsto (fun k : ℕ => (d : ℝ) / (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun k : ℕ => Real.log B / Real.log (k : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hsum : Tendsto (fun k : ℕ => Real.log C / ((k : ℝ) * Real.log (k : ℝ)) +
      (d : ℝ) / (k : ℝ) + Real.log B / Real.log (k : ℝ)) atTop (nhds (0 + 0 + 0)) :=
    (h1.add h2).add h3
  rw [add_zero, add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with k hk
  have hk0 : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hlog0 : (0 : ℝ) < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul hC.ne' (by positivity), Real.log_pow, Real.log_pow]
  field_simp [hk0.ne', hlog0.ne']

/-- Explicit upper bound on `ilpOpCount k L_bits` for `k ≥ 2`. -/
private lemma ilpOpCount_le_explicit {k : ℕ} (hk : 2 ≤ k) (L_bits : ℕ) :
    ilpOpCount k L_bits ≤
      (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (4 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k) * (L_bits : ℝ) := by
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hfact : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := factorial_le_pow k
  have h2k3 : (2 * (k : ℝ) + 3) ^ k ≤ (4 : ℝ) ^ k * (k : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by linarith) k
  have hk2k_le : (k : ℝ) ^ k * (k : ℝ) ^ k ≤ (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) := by
    rw [← pow_add, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le hk1 ?_
    push_cast; linarith
  have h1 : (4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ 2 ≤
      (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * ((k : ℝ) ^ 4 * (4 : ℝ) ^ k) := by
    have hkk : (k : ℝ) ^ k ≤ (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hk1 (by linarith)
    have h4 : (k : ℝ) ^ 2 ≤ (k : ℝ) ^ 4 := pow_le_pow_right₀ hk1 (by omega)
    calc (4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ 2
        ≤ (4 : ℝ) ^ k * (k : ℝ) ^ k * (k : ℝ) ^ 4 := by gcongr
      _ ≤ (4 : ℝ) ^ k * (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (k : ℝ) ^ 4 := by gcongr
      _ = (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * ((k : ℝ) ^ 4 * (4 : ℝ) ^ k) := by ring
  have h2 : (2 * (k : ℝ) ^ 2 * (k.factorial : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ k * (k : ℝ) ^ 2 ≤
      (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (3 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k) := by
    have hcoef : 2 * (k : ℝ) ^ 2 * (k.factorial : ℝ) + 1 ≤ 3 * (k : ℝ) ^ 2 * (k : ℝ) ^ k := by
      have hkpow : (1 : ℝ) ≤ (k : ℝ) ^ k := one_le_pow₀ hk1
      have hge1 : (1 : ℝ) ≤ (k : ℝ) ^ 2 * (k : ℝ) ^ k := by nlinarith
      nlinarith
    calc (2 * (k : ℝ) ^ 2 * (k.factorial : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ k * (k : ℝ) ^ 2
        ≤ (3 * (k : ℝ) ^ 2 * (k : ℝ) ^ k) * ((4 : ℝ) ^ k * (k : ℝ) ^ k) * (k : ℝ) ^ 2 := by
          gcongr
      _ = ((k : ℝ) ^ k * (k : ℝ) ^ k) * (3 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k) := by ring
      _ ≤ (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (3 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k) := by gcongr
  dsimp [ilpOpCount]
  have hsum : (4 : ℝ) ^ k * (k.factorial : ℝ) * (k : ℝ) ^ 2 +
      (2 * (k : ℝ) ^ 2 * (k.factorial : ℝ) + 1) * (2 * (k : ℝ) + 3) ^ k * (k : ℝ) ^ 2 ≤
      (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (4 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k) := by linarith
  exact mul_le_mul_of_nonneg_right hsum (Nat.cast_nonneg L_bits)

/-- **Proposition 6 (`prop:ilp-fpt`, `main.tex:570-574`)**: our Cramer + Steinitz Tube-BFS binary
ILP solver runs in `O(k^{2.5k + o(k)} |L|)` operations (in fact `k^{2k + o(k)} |L|`). -/
theorem prop_ilp_fpt :
    ∃ g : ℕ → ℝ, (∀ k, 2 ≤ k → 0 < g k) ∧
      Tendsto (fun k : ℕ => Real.log (g k) / ((k : ℝ) * Real.log (k : ℝ))) atTop (nhds 0) ∧
      ∀ k, 2 ≤ k → ∀ L_bits : ℕ,
        ilpOpCount k L_bits ≤ (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * g k * (L_bits : ℝ) :=
  ⟨fun k => 4 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k, fun _ _ => by positivity,
    tendsto_log_poly_exp_div_mul_log (by norm_num) (by norm_num) 4,
    fun _ hk L_bits => ilpOpCount_le_explicit hk L_bits⟩

/-- **Combined DP table size bound (`main.tex:588-592`)**: for every `k ≥ 2` and DP stage `i`,
table `T_i` has at most `√k · 4^{k^2} · 0.649^k / k!` entries. -/
theorem card_dpTable_le_main {V A : Type*} [Fintype V] [Fintype A] [DecidableEq V] [DecidableEq A]
    (G : StDAG V A) (ord : G.TopOrder) (f : StFlow G) {k : ℕ} (hk : 2 ≤ k) (i : ℕ) :
    ((dpTable G ord f k i).ncard : ℝ) ≤
      √(k : ℝ) * (4 : ℝ) ^ (k ^ 2) * (649 / 1000 : ℝ) ^ k / (k.factorial : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have h1 : ((dpTable G ord f k i).ncard : ℝ) ≤
      (Fintype.card (Routing G ord i k) : ℝ) * ((dpSystems G ord f k i).ncard : ℝ) := by
    exact_mod_cast ncard_dpTable_le G ord f k i
  have h2 := card_routing_le G ord i hk
  have h3 := card_dpSystems_le G ord f (show 1 ≤ k by omega) i
  calc ((dpTable G ord f k i).ncard : ℝ)
      ≤ (Fintype.card (Routing G ord i k) : ℝ) * ((dpSystems G ord f k i).ncard : ℝ) := h1
    _ ≤ (√(k : ℝ) * ((649 / 1000 : ℝ) * (k : ℝ)) ^ k) *
          ((4 : ℝ) ^ (k ^ 2) / ((k.factorial : ℝ) * (k : ℝ) ^ k)) := by gcongr
    _ = √(k : ℝ) * (4 : ℝ) ^ (k ^ 2) * (649 / 1000 : ℝ) ^ k / (k.factorial : ℝ) := by
        rw [mul_pow]
        field_simp [hk_pos.ne']

/-- Explicit Algorithm 1 runtime upper bound used by both Theorem 7 and Theorem 1. -/
private lemma algMainCost_le_explicit {k : ℕ} (hk : 2 ≤ k) (n lam : ℕ) :
    algMainCost k n lam ≤
      (4 : ℝ) ^ (k ^ 2) * (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
        (1765 / 1000 : ℝ) ^ k * (5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k) * ((n : ℝ) + (lam : ℝ)) := by
  have he_lt : (649 / 1000 : ℝ) * Real.exp 1 ≤ 1765 / 1000 := by
    have h := Real.exp_one_lt_d9; linarith
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hsqrt_le : √(k : ℝ) ≤ (k : ℝ) := by rw [Real.sqrt_le_left hk_pos.le]; nlinarith
  have hilp : ilpOpCount k (k ^ 2 * lam) ≤
      (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (4 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) * (lam : ℝ) := by
    have h0 := ilpOpCount_le_explicit hk (k ^ 2 * lam)
    push_cast at h0
    linarith [show (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (4 * (k : ℝ) ^ 4 * (4 : ℝ) ^ k) *
        ((k : ℝ) ^ 2 * (lam : ℝ)) =
        (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (4 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) * (lam : ℝ) by ring]
  have hilp_nn : 0 ≤ ilpOpCount k (k ^ 2 * lam) := by dsimp [ilpOpCount]; positivity
  have hinner : (k : ℝ) ^ 3 * (n : ℝ) + ilpOpCount k (k ^ 2 * lam) ≤
      (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (5 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) *
        ((n : ℝ) + (lam : ℝ)) := by
    have hk_pow_ge1 : (1 : ℝ) ≤ (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) :=
      Real.one_le_rpow hk1 (by positivity)
    have h4_ge1 : (1 : ℝ) ≤ (4 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    have hk3_le : (k : ℝ) ^ 3 ≤
        (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (5 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) := by
      have hk36 : (k : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := pow_le_pow_right₀ hk1 (by omega)
      have hk36' : (k : ℝ) ^ 3 ≤ 5 * (k : ℝ) ^ 6 := by nlinarith
      calc (k : ℝ) ^ 3 ≤ 5 * (k : ℝ) ^ 6 := hk36'
        _ ≤ 5 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k := le_mul_of_one_le_right (by positivity) h4_ge1
        _ ≤ (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (5 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) :=
            le_mul_of_one_le_left (by positivity) hk_pow_ge1
    have h1 := mul_le_mul_of_nonneg_right hk3_le (Nat.cast_nonneg n)
    have h2 : (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (4 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) * (lam : ℝ) ≤
        (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (5 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) * (lam : ℝ) := by
      gcongr; norm_num
    linarith
  have hrpow_split : (k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) =
      (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) * (k : ℝ) ^ k := by
    rw [← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_add hk_pos]
    congr 1; ring
  have hbase_le : (649 / 1000 : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ)) ≤
      (1765 / 1000 : ℝ) ^ k := by
    calc (649 / 1000 : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))
        ≤ (649 / 1000 : ℝ) ^ k * (Real.exp 1) ^ k := by gcongr; exact pow_div_factorial_le_exp k
      _ = ((649 / 1000 : ℝ) * Real.exp 1) ^ k := (mul_pow _ _ k).symm
      _ ≤ (1765 / 1000 : ℝ) ^ k := pow_le_pow_left₀ (by positivity) he_lt k
  dsimp [algMainCost]
  calc (√(k : ℝ) * (4 : ℝ) ^ (k ^ 2) * (649 / 1000 : ℝ) ^ k / (k.factorial : ℝ)) *
        ((k : ℝ) ^ 3 * (n : ℝ) + ilpOpCount k (k ^ 2 * lam))
      ≤ ((k : ℝ) * (4 : ℝ) ^ (k ^ 2) * (649 / 1000 : ℝ) ^ k / (k.factorial : ℝ)) *
          ((k : ℝ) ^ ((5 / 2 : ℝ) * (k : ℝ)) * (5 * (k : ℝ) ^ 6 * (4 : ℝ) ^ k) *
            ((n : ℝ) + (lam : ℝ))) := by gcongr
    _ = (4 : ℝ) ^ (k ^ 2) * (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
          ((649 / 1000 : ℝ) ^ k * ((k : ℝ) ^ k / (k.factorial : ℝ))) *
          (5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k) * ((n : ℝ) + (lam : ℝ)) := by
        rw [hrpow_split]; ring
    _ ≤ (4 : ℝ) ^ (k ^ 2) * (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
          (1765 / 1000 : ℝ) ^ k * (5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k) * ((n : ℝ) + (lam : ℝ)) := by
        gcongr

/-- **Theorem 7 (`thm:runtime`, `main.tex:580-604`)**: Algorithm 1 solves `k`-Flow Decomposition
in `4^{k^2} k^{1.5k} 1.765^k k^{o(k)} (n + λ)` operations, where `λ` is the maximum flow
bit-length. -/
theorem thm_runtime :
    ∃ g : ℕ → ℝ, (∀ k, 2 ≤ k → 0 < g k) ∧
      Tendsto (fun k : ℕ => Real.log (g k) / ((k : ℝ) * Real.log (k : ℝ))) atTop (nhds 0) ∧
      ∀ k, 2 ≤ k → ∀ n lam : ℕ,
        algMainCost k n lam ≤
          (4 : ℝ) ^ (k ^ 2) * (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
            (1765 / 1000 : ℝ) ^ k * g k * ((n : ℝ) + (lam : ℝ)) :=
  ⟨fun k => 5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k, fun _ _ => by positivity,
    tendsto_log_poly_exp_div_mul_log (by norm_num) (by norm_num) 7,
    fun _ hk n lam => algMainCost_le_explicit hk n lam⟩

/-- **Theorem 1 (`mainthm`, `main.tex:125-130`) asymptotic form**: `algMainCost k n λ` is
`2^{O(k^2)} (n + λ)` (explicitly `≤ 2^{16 k^2} (n + λ)` for all `k ≥ 2`). -/
theorem thm_main_exp_sq :
    ∃ C : ℝ, 0 < C ∧ ∀ k, 2 ≤ k → ∀ n lam : ℕ,
      algMainCost k n lam ≤ (2 : ℝ) ^ (C * (k : ℝ) ^ 2) * ((n : ℝ) + (lam : ℝ)) := by
  refine ⟨16, by norm_num, fun k hk n lam => ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by linarith
  have hk_le_2k : (k : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.le_of_lt (Nat.lt_two_pow_self (n := k)))
  have hrt := algMainCost_le_explicit hk n lam
  have hcoef : (4 : ℝ) ^ (k ^ 2) * (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
      (1765 / 1000 : ℝ) ^ k * (5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k) ≤
      (2 : ℝ) ^ ((16 : ℝ) * (k : ℝ) ^ 2) := by
    have h4sq : (4 : ℝ) ^ (k ^ 2) = (2 : ℝ) ^ (2 * k ^ 2) := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
    have hk32 : (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) ≤ (2 : ℝ) ^ (2 * k ^ 2) := by
      have h1 : (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) ≤ (k : ℝ) ^ (2 * k) := by
        rw [← Real.rpow_natCast]
        refine Real.rpow_le_rpow_of_exponent_le hk1 ?_; push_cast; linarith
      calc (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ))
          ≤ (k : ℝ) ^ (2 * k) := h1
        _ ≤ ((2 : ℝ) ^ k) ^ (2 * k) := pow_le_pow_left₀ hk_pos.le hk_le_2k _
        _ = (2 : ℝ) ^ (2 * k ^ 2) := by rw [← pow_mul]; congr 1; ring
    have h1765 : (1765 / 1000 : ℝ) ^ k ≤ (2 : ℝ) ^ k :=
      pow_le_pow_left₀ (by positivity) (by norm_num) k
    have h5k7 : 5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k ≤ (2 : ℝ) ^ (11 * k ^ 2) := by
      have h5 : (5 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by
        have h4 : 4 ≤ k ^ 2 := by nlinarith
        have h16 : (16 : ℝ) ≤ (2 : ℝ) ^ (k ^ 2) := by
          exact_mod_cast (show 2 ^ 4 ≤ 2 ^ (k ^ 2) from Nat.pow_le_pow_right (by omega) h4)
        linarith
      have hk7 : (k : ℝ) ^ 7 ≤ (2 : ℝ) ^ (7 * k) := by
        calc (k : ℝ) ^ 7 ≤ ((2 : ℝ) ^ k) ^ 7 := pow_le_pow_left₀ hk_pos.le hk_le_2k 7
          _ = (2 : ℝ) ^ (7 * k) := by rw [← pow_mul]; congr 1; ring
      have h4k : (4 : ℝ) ^ k = (2 : ℝ) ^ (2 * k) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]
      calc 5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k
          ≤ (2 : ℝ) ^ (k ^ 2) * (2 : ℝ) ^ (7 * k) * (2 : ℝ) ^ (2 * k) := by
            rw [h4k]; gcongr
        _ = (2 : ℝ) ^ (k ^ 2 + 9 * k) := by rw [← pow_add, ← pow_add]; congr 1; ring
        _ ≤ (2 : ℝ) ^ (11 * k ^ 2) := by
            refine pow_le_pow_right₀ (by norm_num) ?_; nlinarith
    have hpow_nat : (2 : ℝ) ^ ((16 : ℝ) * (k : ℝ) ^ 2) = (2 : ℝ) ^ (16 * k ^ 2) := by
      rw [show (16 : ℝ) * (k : ℝ) ^ 2 = ((16 * k ^ 2 : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_natCast]
    rw [hpow_nat]
    calc (4 : ℝ) ^ (k ^ 2) * (k : ℝ) ^ ((3 / 2 : ℝ) * (k : ℝ)) *
          (1765 / 1000 : ℝ) ^ k * (5 * (k : ℝ) ^ 7 * (4 : ℝ) ^ k)
        ≤ (2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ (2 * k ^ 2) * (2 : ℝ) ^ k * (2 : ℝ) ^ (11 * k ^ 2) := by
          rw [h4sq]; gcongr
      _ = (2 : ℝ) ^ (15 * k ^ 2 + k) := by
          rw [← pow_add, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ (2 : ℝ) ^ (16 * k ^ 2) := by
          refine pow_le_pow_right₀ (by norm_num) ?_; nlinarith
  exact hrt.trans (mul_le_mul_of_nonneg_right hcoef (by positivity))

end Papers.arxiv_1706_07851
