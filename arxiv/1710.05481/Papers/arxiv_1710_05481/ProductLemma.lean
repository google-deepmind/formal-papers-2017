module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suryajith Chillara, Nutan Limaye, Srikanth
   Srinivasan, "Small-depth Multilinear Formula Lower Bounds for Iterated Matrix Multiplication,
   with Applications", arXiv:1710.05481, https://arxiv.org/abs/1710.05481. Original paper
   copyright (c) 2017 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1710_05481.MultilinearFormula
public import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The Product Lemma for Small-Depth Syntactically Multilinear Formulas

This module formalizes Section 4 (`sec:mainpf`, Step 1) of Chillara, Limaye, and Srinivasan
(`arXiv:1710.05481`):

## Main definitions

* `Papers.arxiv_1710_05481.Layer2VarsBounded`: predicate asserting that every layer-2 product
  gate `Φ` in a `(ΣΠ)^Δ Σ` formula satisfies `|Vars(Φ)| ≤ p`.

## Main results

* `Papers.arxiv_1710_05481.product_lemma_bounded_layer2`: **Lemma 15 (`lem:prod-depth`)**,
  showing that if every layer-2 product gate of a syntactically multilinear `(ΣΠ)^Δ Σ` formula
  satisfies `|Vars(Φ)| ≤ p` (`2 ≤ Δ ≤ 2 log₂(n / p)`), then `f` is a sum of at most `s` many
  `T`-product polynomials with `T = ⌊Δ (n / p)^{1 / (Δ - 1)} / 100⌋`.
* `Papers.arxiv_1710_05481.product_lemma`: **Lemma 14 (`lem:prod`)**, showing that for
  `1 ≤ Δ ≤ log₂ d` and `n ≥ 2 d`, any polynomial computed by a syntactically multilinear
  `(ΣΠ)^Δ Σ` formula of size `≤ s` is the sum of at most `s` many `t`-product polynomials and
  at most `s` many `t`-simple polynomials with `t = max 1 ⌊Δ d^{1/Δ} / 1000⌋`.
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Circuits Cslib.Circuits.Arithmetic

/-! ### Real-analytic inequalities for the Product Lemma -/

section AnalyticHelpers

/-- The induction target `t(n, Δ) = (Δ - 1) * ((n / p) ^ (1 / (Δ - 1)) - 1)`. -/
private noncomputable def depthTarget (n p : ℝ) (Δ : ℕ) : ℝ :=
  ((Δ : ℝ) - 1) * ((n / p) ^ (1 / ((Δ : ℝ) - 1)) - 1)

/-- **Weighted AM-GM step** in Lemma 15 (`lem:prod-depth`): for `Δ ≥ 3`, `n > 0`, `p > 0`,
`k ≥ 1`, `t(n / k, Δ - 1) + k ≥ t(n, Δ) + 1`. -/
private theorem depthTarget_step {n p k : ℝ} {Δ : ℕ} (hΔ : 3 ≤ Δ) (hn : 0 < n) (hp : 0 < p)
    (hk : 0 < k) :
    depthTarget n p Δ + 1 ≤ depthTarget (n / k) p (Δ - 1) + k := by
  have hd1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hd2 : (0 : ℝ) < (Δ : ℝ) - 2 := by
    have : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hcast : ((Δ - 1 : ℕ) : ℝ) - 1 = (Δ : ℝ) - 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one]; ring
  unfold depthTarget
  rw [hcast]
  set w1 : ℝ := ((Δ : ℝ) - 2) / ((Δ : ℝ) - 1)
  set w2 : ℝ := 1 / ((Δ : ℝ) - 1)
  set a : ℝ := (n / k / p) ^ (1 / ((Δ : ℝ) - 2))
  have hw1 : 0 ≤ w1 := div_nonneg hd2.le hd1.le
  have hw2 : 0 ≤ w2 := div_nonneg zero_le_one hd1.le
  have hw12 : w1 + w2 = 1 := by
    dsimp only [w1, w2]
    rw [← add_div]
    have hnum : (Δ : ℝ) - 2 + 1 = (Δ : ℝ) - 1 := by ring
    rw [hnum, div_self hd1.ne']
  have ha : 0 ≤ a := Real.rpow_nonneg (by positivity) _
  have hamgm := Real.geom_mean_le_arith_mean2_weighted hw1 hw2 ha hk.le hw12
  have hgeom : a ^ w1 * k ^ w2 = (n / p) ^ (1 / ((Δ : ℝ) - 1)) := by
    have ha_pow : a ^ w1 = (n / k / p) ^ (1 / ((Δ : ℝ) - 1)) := by
      dsimp only [a, w1]
      rw [← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [hd1.ne', hd2.ne']
    rw [ha_pow, ← Real.mul_rpow (by positivity) hk.le]
    congr 1
    field_simp [hp.ne', hk.ne']
  rw [hgeom] at hamgm
  have hmul := mul_le_mul_of_nonneg_left hamgm hd1.le
  have hlhs : ((Δ : ℝ) - 1) * (w1 * a + w2 * k) = ((Δ : ℝ) - 2) * a + k := by
    dsimp only [w1, w2]
    field_simp [hd1.ne']
  rw [hlhs] at hmul
  linarith

/-- If `2 ≤ Δ ≤ 2 * log₂(n / p)` (with `n > 0, p > 0`), then
`depthTarget n p Δ ≥ Δ * (n / p) ^ (1 / (Δ - 1)) / 100`. -/
private theorem depthTarget_ge_div_hundred {n p : ℝ} {Δ : ℕ} (hΔ : 2 ≤ Δ) (hn : 0 < n) (hp : 0 < p)
    (hlog : (Δ : ℝ) ≤ 2 * Real.logb 2 (n / p)) :
    (Δ : ℝ) * (n / p) ^ (1 / ((Δ : ℝ) - 1)) / 100 ≤ depthTarget n p Δ := by
  have hd : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  have hd1 : (0 : ℝ) < (Δ : ℝ) - 1 := by linarith
  have hnp_pos : 0 < n / p := div_pos hn hp
  have hlog_ge : (Δ : ℝ) / 2 ≤ Real.logb 2 (n / p) := by linarith
  have h2pow : (2 : ℝ) ^ ((Δ : ℝ) / 2) ≤ n / p := by
    rw [← Real.rpow_logb two_pos (by norm_num) hnp_pos]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hlog_ge
  have hx_ge : (2 : ℝ) ^ ((1 : ℝ) / 2) ≤ (n / p) ^ (1 / ((Δ : ℝ) - 1)) := by
    calc (2 : ℝ) ^ ((1 : ℝ) / 2)
        ≤ (2 : ℝ) ^ (((Δ : ℝ) / 2) * (1 / ((Δ : ℝ) - 1))) := by
          refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
          rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by norm_num) (by positivity)]
          linarith
      _ = ((2 : ℝ) ^ ((Δ : ℝ) / 2)) ^ (1 / ((Δ : ℝ) - 1)) := by
          rw [Real.rpow_mul (by norm_num)]
      _ ≤ (n / p) ^ (1 / ((Δ : ℝ) - 1)) :=
          Real.rpow_le_rpow (by positivity) h2pow (by positivity)
  have h11 : (11 : ℝ) / 8 ≤ (2 : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.sqrt_eq_rpow]
    refine Real.le_sqrt_of_sq_le ?_
    norm_num
  have hX : (11 : ℝ) / 8 ≤ (n / p) ^ (1 / ((Δ : ℝ) - 1)) := h11.trans hx_ge
  unfold depthTarget
  have hd_half : (Δ : ℝ) / 2 ≤ (Δ : ℝ) - 1 := by linarith
  have hsub : (n / p) ^ (1 / ((Δ : ℝ) - 1)) / 5 ≤ (n / p) ^ (1 / ((Δ : ℝ) - 1)) - 1 := by
    linarith
  nlinarith

/-- For `Δ ≥ 2`, `(Δ : ℝ) ^ (1 / ((Δ : ℝ) - 1)) ≤ 2`. -/
private theorem nat_rpow_inv_sub_one_le_two {Δ : ℕ} (hΔ : 2 ≤ Δ) :
    (Δ : ℝ) ^ (1 / ((Δ : ℝ) - 1)) ≤ 2 := by
  have hpow : Δ ≤ 2 ^ (Δ - 1) := by
    induction Δ with
    | zero => omega
    | succ k ih =>
      rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk
      · decide
      · have hk2 : 2 ≤ k := by omega
        have hih := ih hk2
        have hsub : k = (k - 1) + 1 := by omega
        calc k + 1 ≤ k + k := by omega
          _ = 2 * k := by ring
          _ ≤ 2 * 2 ^ (k - 1) := Nat.mul_le_mul_left 2 hih
          _ = 2 ^ ((k - 1) + 1) := by rw [pow_succ']
          _ = 2 ^ k := by rw [← hsub]
  have hd1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ
    linarith
  have hpowR : (Δ : ℝ) ≤ (2 : ℝ) ^ ((Δ : ℝ) - 1) := by
    have hcast : (Δ : ℝ) ≤ ((2 ^ (Δ - 1) : ℕ) : ℝ) := by exact_mod_cast hpow
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast,
      Nat.cast_sub (by omega : 1 ≤ Δ), Nat.cast_one] at hcast
    exact hcast
  calc (Δ : ℝ) ^ (1 / ((Δ : ℝ) - 1))
      ≤ ((2 : ℝ) ^ ((Δ : ℝ) - 1)) ^ (1 / ((Δ : ℝ) - 1)) :=
        Real.rpow_le_rpow (Nat.cast_nonneg Δ) hpowR (by positivity)
    _ = 2 := by
        rw [← Real.rpow_mul (by norm_num), mul_one_div_cancel hd1.ne', Real.rpow_one]

/-- For `d ≥ 16` and `2 ≤ Δ ≤ log₂ d`, `Δ * d ^ (1 / Δ) ≤ 2 * √d`. -/
private theorem mul_rpow_inv_le_two_sqrt {d Δ : ℕ} (hd : 16 ≤ d) (hΔ2 : 2 ≤ Δ)
    (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d) :
    (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) ≤ 2 * √(d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := by positivity
  have hΔ_pos : (0 : ℝ) < Δ := by positivity
  -- Note `g(x) = x * d ^ (1/x)` satisfies `log₂ g(x) = log₂ x + (log₂ d) / x`.
  -- We compare directly using `2 ^ Δ ≤ d` and splitting at `Δ = 2` vs `Δ ≥ 3`:
  -- Wait: even simpler! Show `(Δ / 2) ^ Δ * d ≤ d ^ (Δ / 2)`? No, `2 ^ (Δ - 1) ≥ Δ`, wait:
  -- Better: show `Δ ≤ √d` (for `d ≥ 16`, `log₂ d ≤ √d`) and split `Δ = 2`, `Δ = 3`, `Δ ≥ 4`!
  rcases eq_or_lt_of_le hΔ2 with rfl | hΔ3
  · rw [Nat.cast_ofNat, ← Real.sqrt_eq_rpow]
  · rcases eq_or_lt_of_le (show 3 ≤ Δ by omega) with rfl | hΔ4
    · -- `Δ = 3`: `(3 * d^(1/3))^6 = 729 * d^2 ≤ 64 * d^3 = (2 * √d)^6` since `d ≥ 16 ≥ 12`!
      have h6 : ((3 : ℝ) * (d : ℝ) ^ (1 / (3 : ℝ))) ^ 6 ≤ (2 * √(d : ℝ)) ^ 6 := by
        have h1 : ((3 : ℝ) * (d : ℝ) ^ (1 / (3 : ℝ))) ^ 6 = 729 * (d : ℝ) ^ 2 := by
          rw [mul_pow, ← Real.rpow_natCast ((d : ℝ) ^ _), ← Real.rpow_mul hd_pos.le]
          norm_num
        have h2 : (2 * √(d : ℝ)) ^ 6 = 64 * (d : ℝ) ^ 3 := by
          rw [mul_pow, show (6 : ℕ) = 2 * 3 by norm_num, pow_mul (√(d : ℝ)),
            Real.sq_sqrt hd_pos.le]
          norm_num
        rw [h1, h2]
        have hd16 : (16 : ℝ) ≤ d := by exact_mod_cast hd
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num : 6 ≠ 0) (by positivity) h6
    · have hΔ4' : (4 : ℝ) ≤ Δ := by exact_mod_cast hΔ4
      set t : ℝ := (Δ : ℝ) / 2
      set s : ℝ := Real.logb 2 d / 2
      have ht2 : (2 : ℝ) ≤ t := by dsimp only [t]; linarith
      have hts : t ≤ s := by dsimp only [t, s]; linarith
      have ht_pow : t ≤ (2 : ℝ) ^ (t - 1) := by
        have hu : 0 ≤ t - 2 := by linarith
        have hexp : 1 + (t - 2) * Real.log 2 ≤ Real.exp ((t - 2) * Real.log 2) := by
          linarith [Real.add_one_le_exp ((t - 2) * Real.log 2)]
        have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
          have := Real.log_two_gt_d9
          linarith
        have h2u : (2 : ℝ) ^ (t - 1) = 2 * Real.exp ((t - 2) * Real.log 2) := by
          rw [Real.rpow_def_of_pos two_pos, show Real.log 2 * (t - 1) =
            Real.log 2 + (t - 2) * Real.log 2 by ring, Real.exp_add, Real.exp_log two_pos]
        rw [h2u]
        nlinarith
      have hlog_t : Real.logb 2 t ≤ t - 1 := by
        rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
        exact ht_pow
      have hkey : Real.logb 2 (Δ : ℝ) + Real.logb 2 d / (Δ : ℝ) ≤ Real.logb 2 d / 2 + 1 := by
        have hΔeq : (Δ : ℝ) = 2 * t := by dsimp only [t]; ring
        have hlogΔ : Real.logb 2 (Δ : ℝ) = 1 + Real.logb 2 t := by
          rw [hΔeq, Real.logb_mul two_ne_zero (by positivity), Real.logb_self_eq_one one_lt_two]
        have hdiv : Real.logb 2 d / (Δ : ℝ) = s / t := by
          dsimp only [s, t]; field_simp
        rw [hlogΔ, hdiv]
        have h1 : Real.logb 2 t + s / t ≤ s := by
          rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity : (0 : ℝ) < t)]
          nlinarith
        dsimp only [s] at h1 ⊢
        linarith
      have hrhs : (2 : ℝ) * √(d : ℝ) = (2 : ℝ) ^ (Real.logb 2 d / 2 + 1) := by
        rw [Real.rpow_add two_pos, Real.rpow_one, Real.sqrt_eq_rpow]
        conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hd_pos]
        rw [← Real.rpow_mul two_pos.le]
        ring_nf
      have hlhs : (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) =
          (2 : ℝ) ^ (Real.logb 2 (Δ : ℝ) + Real.logb 2 d / (Δ : ℝ)) := by
        rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hΔ_pos]
        congr 1
        conv_lhs => rw [← Real.rpow_logb two_pos (by norm_num) hd_pos]
        rw [← Real.rpow_mul two_pos.le]
        congr 1; ring
      rw [hlhs, hrhs]
      exact Real.rpow_le_rpow_of_exponent_le one_le_two hkey

end AnalyticHelpers

/-! ### Lemma 15 (`lem:prod-depth`): Depth-dependent Product Lemma -/

section LemmaProdDepth

variable {K : Type*} {N : ℕ}

/-- Every layer-2 product gate `Φ` in a `(ΣΠ)^Δ Σ` formula (with ambient variable set `S`)
satisfies `|Vars(Φ)| ≤ p`. -/
def Layer2VarsBounded (p : ℕ) : (Δ : ℕ) → Finset (Fin N) → SPFormula K N → Prop
  | 0, _, _ => True
  | 1, S, .gate (.add m _) _ => 1 ≤ m → S.card ≤ p
  | Δ + 2, S, .gate (.add _ _) args =>
      ∀ j, match args j with
        | .gate (.mul _) ch =>
            ∀ l, Layer2VarsBounded p (Δ + 1) (mulChildVars S ch l) (ch l)
        | _ => False
  | _ + 1, _, _ => False

/-- Inductive core of **Lemma 15 (`lem:prod-depth`)**: for every `Δ ≥ 2`, `p ≥ 1`, and
syntactically multilinear `(ΣΠ)^Δ Σ` formula `F` with `Supp(F) ⊆ S` (`S.Nonempty`) and
`Layer2VarsBounded p Δ S F`, `F.polynomial` is a sum of at most `F.nodeCount` polynomials, each
an `M`-product polynomial over `S` for some `M ≥ 1` with `depthTarget S.card p Δ + 1 ≤ M`. -/
private theorem prod_depth_core [CommSemiring K] {p : ℕ} (hp : 1 ≤ p) :
    ∀ Δ : ℕ, 2 ≤ Δ →
      ∀ (S : Finset (Fin N)) (F : SPFormula K N),
        S.Nonempty →
        IsSyntacticMultilinear F →
        IsSigmaPiSigma Δ F →
        formulaSupp F ⊆ S →
        Layer2VarsBounded p Δ S F →
        ∃ (L : List (MvPolynomial (Fin N) K)),
          L.length ≤ F.nodeCount ∧
          F.polynomial = L.sum ∧
          ∀ h ∈ L, ∃ M : ℕ, 1 ≤ M ∧ depthTarget (S.card : ℝ) (p : ℝ) Δ + 1 ≤ (M : ℝ) ∧
            IsTProduct M S h := by
  classical
  intro Δ hΔ
  induction Δ using Nat.strong_induction_on with
  | _ Δ ih =>
    intro S F hSne hsyn hsig hsupp hbd
    have hpR : (0 : ℝ) < p := by positivity
    have hSR : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
    -- Extract the root sum gate `F = add c args`.
    cases F with
    | input _ => cases Δ <;> cases hsig
    | gate op args =>
      cases op with
      | const _ => cases Δ <;> cases hsig
      | mul _ => cases Δ <;> cases hsig
      | add r c =>
        -- Decompose each top product gate `args i` into a list of at most `(args i).nodeCount`
        -- summands, then concatenate!
        have hchild : ∀ i : Fin r, ∃ (Li : List (MvPolynomial (Fin N) K)),
            Li.length ≤ (args i).nodeCount ∧
            C (c i) * SPFormula.polynomial (args i) = Li.sum ∧
            ∀ h ∈ Li, ∃ M : ℕ, 1 ≤ M ∧ depthTarget (S.card : ℝ) (p : ℝ) Δ + 1 ≤ (M : ℝ) ∧
              IsTProduct M S h := by
          intro i
          obtain ⟨Δ', rfl⟩ : ∃ Δ', Δ = Δ' + 2 := ⟨Δ - 2, by omega⟩
          have hpi : IsPiSigma (Δ' + 1) (args i) := hsig i
          have hsyn_i : IsSyntacticMultilinear (args i) := hsyn i
          have hsupp_i : formulaSupp (args i) ⊆ S :=
            (Finset.subset_biUnion_of_mem (fun j => formulaSupp (args j)) (Finset.mem_univ i)).trans
              hsupp
          have hbd_i := hbd i
          cases hargi : args i with
          | input _ => rw [hargi] at hpi; cases hpi
          | gate op' ch =>
            rw [hargi] at hpi hsyn_i hsupp_i hbd_i
            cases op' with
            | const _ => cases hpi
            | add _ _ => cases hpi
            | mul k =>
              have hk1 : 1 ≤ k := hpi.1
              have hpart := mulChildVars_partition hk1 hsyn_i.1 hsupp_i
              let V : Fin k → Finset (Fin N) := mulChildVars S ch
              let J : Finset (Fin k) := Finset.univ.filter fun l => (V l).Nonempty
              let Z : Finset (Fin k) := Finset.univ.filter fun l => V l = ∅
              have hJ_ne : J.Nonempty := by
                obtain ⟨v, hv⟩ := hSne
                rw [← hpart.2.2] at hv
                obtain ⟨l, _, hvl⟩ := Finset.mem_biUnion.mp hv
                exact ⟨l, Finset.mem_filter.mpr ⟨Finset.mem_univ l, ⟨v, hvl⟩⟩⟩
              have hJZ_disj : Disjoint J Z := by
                rw [Finset.disjoint_left]
                intro l h1 h2
                exact (Finset.mem_filter.mp h1).2.ne_empty (Finset.mem_filter.mp h2).2
              have hJZ_union : J ∪ Z = Finset.univ := by
                ext l; simp only [J, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
                  true_and, Finset.nonempty_iff_ne_empty]; tauto
              have hJ_union : J.biUnion V = S := by
                rw [← hpart.2.2]
                ext v
                simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, J, Finset.mem_filter]
                exact ⟨fun ⟨l, _, hvl⟩ => ⟨l, hvl⟩, fun ⟨l, hvl⟩ => ⟨l, ⟨v, hvl⟩, hvl⟩⟩
              -- All `l ∈ Z` have `formulaSupp (ch l) = ∅`, hence compute a constant polynomial!
              let cConst : K := c i * ∏ l ∈ Z, (SPFormula.polynomial (ch l)).coeff 0
              have hZ_prod : (∏ l ∈ Z, SPFormula.polynomial (ch l)) =
                  C (∏ l ∈ Z, (SPFormula.polynomial (ch l)).coeff 0) := by
                rw [map_prod]
                refine Finset.prod_congr rfl fun l hl => ?_
                have hvars0 : (SPFormula.polynomial (ch l)).vars = ∅ := by
                  have hsub : (SPFormula.polynomial (ch l)).vars ⊆ V l :=
                    (vars_polynomial_subset_formulaSupp (ch l)).trans (hpart.1 l)
                  rw [(Finset.mem_filter.mp hl).2] at hsub
                  exact Finset.subset_empty.mp hsub
                exact vars_eq_empty_iff_eq_C.mp hvars0
              have hpoly_eq : C (c i) * (SPFormula.mul ch).polynomial =
                  C cConst * ∏ l ∈ J, SPFormula.polynomial (ch l) := by
                rw [SPFormula.polynomial_mul, ← hJZ_union, Finset.prod_union hJZ_disj,
                  hZ_prod, map_mul]
                ring
              -- Split base case `Δ' = 0` (`Δ = 2`) vs inductive step `Δ' ≥ 1` (`Δ ≥ 3`)!
              cases Δ' with
              | zero =>
                -- `Δ = 2`: check if any `ch l` (`l ∈ J`) is an empty `Σ` gate (polynomial `0`).
                by_cases hzero : ∃ l ∈ J, SPFormula.polynomial (ch l) = 0
                · obtain ⟨l₀, hl₀, h0⟩ := hzero
                  have hP0 : C (c i) * (SPFormula.mul ch).polynomial = 0 := by
                    rw [hpoly_eq, Finset.prod_eq_zero hl₀ h0, mul_zero]
                  refine ⟨[0], ?_, ?_, ?_⟩
                  · simp only [List.length_singleton]
                    exact Formula.nodeCount_pos _
                  · rw [List.sum_singleton]
                    exact hP0
                  · intro h hh
                    rw [List.mem_singleton.mp hh]
                    refine ⟨S.card, Finset.card_pos.mpr hSne, ?_,
                      isTProduct_zero (Finset.card_pos.mpr hSne) le_rfl⟩
                    unfold depthTarget
                    have h1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
                    rw [h1, div_one, Real.rpow_one]
                    have hdiv : (S.card : ℝ) / (p : ℝ) ≤ (S.card : ℝ) :=
                      div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hp)
                    linarith
                · -- Every `ch l` (`l ∈ J`) has fan-in ≥ 1, so `(V l).card ≤ p`.
                  have hV_le : ∀ l ∈ J, (V l).card ≤ p := by
                    intro l hl
                    have hsig_l : IsSigmaPiSigma 1 (ch l) := hpi.2 l
                    have hbd_l := hbd_i l
                    cases hchl : ch l with
                    | input _ => rw [hchl] at hsig_l; cases hsig_l
                    | gate op'' args'' =>
                      rw [hchl] at hsig_l hbd_l
                      cases op'' with
                      | const _ => cases hsig_l
                      | mul _ => cases hsig_l
                      | add m'' c'' =>
                        by_cases hm0 : m'' = 0
                        · subst hm0
                          exfalso
                          apply hzero
                          refine ⟨l, hl, ?_⟩
                          rw [hchl]
                          change (SPFormula.add c'' args'').polynomial = 0
                          simp [SPFormula.polynomial_add]
                        · exact hbd_l (Nat.pos_of_ne_zero hm0)
                  have hcard_le : S.card ≤ J.card * p := by
                    rw [← hJ_union, Finset.card_biUnion (fun a _ b _ hab => hpart.2.1 hab)]
                    exact (Finset.sum_le_card_nsmul _ _ _ fun l hl => hV_le l hl).trans (by simp)
                  -- Build a `J.card`-product polynomial on `S`!
                  let eJ : Fin J.card ≃ J := J.equivFin.symm
                  have hprod_tp : IsTProduct J.card S (∏ l ∈ J, SPFormula.polynomial (ch l)) := by
                    refine ⟨fun r => V (eJ r).1, fun r => SPFormula.polynomial (ch (eJ r).1),
                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                    · intro a b hab
                      exact hpart.2.1 (fun h => hab (eJ.injective (Subtype.ext h)))
                    · rw [← hJ_union]
                      ext v
                      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                      exact ⟨fun ⟨r, hr⟩ => ⟨(eJ r).1, (eJ r).2, hr⟩,
                        fun ⟨l, hl, hv⟩ => ⟨eJ.symm ⟨l, hl⟩, by simpa using hv⟩⟩
                    · intro r; exact (Finset.mem_filter.mp (eJ r).2).2
                    · intro r; exact (hsyn_i.2 (eJ r).1).isMultilinear_polynomial
                    · intro r
                      exact (vars_polynomial_subset_formulaSupp _).trans (hpart.1 (eJ r).1)
                    · exact ((eJ.prod_comp fun l : J => SPFormula.polynomial (ch l.1)).trans
                        (Finset.prod_coe_sort J fun l => SPFormula.polynomial (ch l))).symm
                  have hscaled := hprod_tp.C_mul (Finset.card_pos.mpr hJ_ne) cConst
                  rw [← hpoly_eq] at hscaled
                  refine ⟨[C (c i) * (SPFormula.mul ch).polynomial], ?_, by simp, ?_⟩
                  · simp only [List.length_singleton]
                    exact Formula.nodeCount_pos _
                  · intro h hh
                    rw [List.mem_singleton.mp hh]
                    refine ⟨J.card, Finset.card_pos.mpr hJ_ne, ?_, hscaled⟩
                    unfold depthTarget
                    have h1 : ((2 : ℕ) : ℝ) - 1 = 1 := by norm_num
                    rw [h1, div_one, Real.rpow_one]
                    have hleR : (S.card : ℝ) ≤ (J.card : ℝ) * (p : ℝ) := by exact_mod_cast hcard_le
                    have hdiv : (S.card : ℝ) / (p : ℝ) ≤ (J.card : ℝ) :=
                      (div_le_iff₀ hpR).mpr hleR
                    linarith
              | succ d' =>
                -- `Δ = d' + 3 ≥ 3`: pick `l₀ ∈ J` maximizing `(V l).card`.
                obtain ⟨l₀, hl₀, hmax⟩ := Finset.exists_max_image J (fun l => (V l).card) hJ_ne
                have hS_le : S.card ≤ J.card * (V l₀).card := by
                  rw [← hJ_union, Finset.card_biUnion (fun a _ b _ hab => hpart.2.1 hab)]
                  exact (Finset.sum_le_card_nsmul _ _ _ fun l hl => hmax l hl).trans (by simp)
                have hVl₀_ne : (V l₀).Nonempty := (Finset.mem_filter.mp hl₀).2
                obtain ⟨L₀, hL₀_len, hL₀_sum, hL₀_prop⟩ :=
                  ih (d' + 2) (by omega) (by omega) (V l₀) (ch l₀) hVl₀_ne
                    (hsyn_i.2 l₀) (hpi.2 l₀) (hpart.1 l₀) (hbd_i l₀)
                let Jrest : Finset (Fin k) := J.erase l₀
                let restPoly : MvPolynomial (Fin N) K :=
                  ∏ l ∈ Jrest, SPFormula.polynomial (ch l)
                refine ⟨L₀.map fun h => C cConst * (h * restPoly), ?_, ?_, ?_⟩
                · rw [List.length_map]
                  have hch_le : (ch l₀).nodeCount ≤ (SPFormula.mul ch).nodeCount := by
                    rw [SPFormula.mul, Formula.nodeCount_gate]
                    have h1 := Finset.single_le_sum (f := fun j => (ch j).nodeCount)
                      (fun _ _ => Nat.zero_le _) (Finset.mem_univ l₀)
                    exact h1.trans (Nat.le_succ _)
                  exact hL₀_len.trans hch_le
                · rw [hpoly_eq, ← Finset.mul_prod_erase J (fun l => SPFormula.polynomial (ch l))
                    hl₀, hL₀_sum, List.sum_map_mul_left, List.sum_map_mul_right]
                  simp [restPoly, Jrest]
                · intro g hg
                  obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hg
                  obtain ⟨M₀, hM₀1, hM₀_ge, hM₀_tp⟩ := hL₀_prop h hh
                  have hJ_card_pos : (0 : ℝ) < J.card := by
                    exact_mod_cast Finset.card_pos.mpr hJ_ne
                  have hVl₀_ge : (S.card : ℝ) / (J.card : ℝ) ≤ (V l₀).card := by
                    rw [div_le_iff₀ hJ_card_pos]
                    have : (S.card : ℝ) ≤ (J.card : ℝ) * (V l₀).card := by exact_mod_cast hS_le
                    linarith
                  have hmono_dt : depthTarget ((S.card : ℝ) / (J.card : ℝ)) (p : ℝ) (d' + 2) ≤
                      depthTarget ((V l₀).card : ℝ) (p : ℝ) (d' + 2) := by
                    unfold depthTarget
                    have hd1 : (0 : ℝ) < ((d' + 2 : ℕ) : ℝ) - 1 := by
                      have : (2 : ℝ) ≤ (d' + 2 : ℕ) := by exact_mod_cast (show 2 ≤ d' + 2 by omega)
                      linarith
                    refine mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ 1) hd1.le
                    exact Real.rpow_le_rpow (by positivity)
                      (div_le_div_of_nonneg_right hVl₀_ge hpR.le) (by positivity)
                  have hstep := depthTarget_step (n := S.card) (p := p) (k := J.card)
                    (Δ := d' + 3) (by omega) hSR hpR hJ_card_pos
                  have hstep' : depthTarget (S.card : ℝ) (p : ℝ) (d' + 3) ≤
                      depthTarget ((S.card : ℝ) / (J.card : ℝ)) (p : ℝ) (d' + 2) +
                        (J.card : ℝ) - 1 := by
                    have h31 : d' + 3 - 1 = d' + 2 := rfl
                    rw [h31] at hstep
                    linarith
                  have hM_bound : depthTarget (S.card : ℝ) (p : ℝ) (d' + 3) + 1 ≤
                      ((M₀ + Jrest.card : ℕ) : ℝ) := by
                    have hJc : J.card = Jrest.card + 1 := (Finset.card_erase_add_one hl₀).symm
                    have hJcR : (J.card : ℝ) = (Jrest.card : ℝ) + 1 := by exact_mod_cast hJc
                    push_cast
                    linarith
                  refine ⟨M₀ + Jrest.card, by omega, hM_bound, ?_⟩
                  by_cases hJrest : Jrest = ∅
                  · have hS_eq : V l₀ = S := by
                      rw [← hJ_union]
                      have hJeq : J = {l₀} := by
                        rw [← Finset.insert_erase hl₀]
                        change insert l₀ Jrest = {l₀}
                        simp [hJrest]
                      simp [hJeq]
                    have hrest1 : restPoly = 1 := by simp [restPoly, hJrest]
                    rw [hJrest, Finset.card_empty, add_zero, hrest1, mul_one]
                    rw [hS_eq] at hM₀_tp
                    exact hM₀_tp.C_mul hM₀1 cConst
                  · let eR : Fin Jrest.card ≃ Jrest := Jrest.equivFin.symm
                    have hrest_tp : IsTProduct Jrest.card (Jrest.biUnion V) restPoly := by
                      refine ⟨fun q => V (eR q).1, fun q => SPFormula.polynomial (ch (eR q).1),
                        ?_, ?_, ?_, ?_, ?_, ?_⟩
                      · intro a b hab
                        exact hpart.2.1 (fun h => hab (eR.injective (Subtype.ext h)))
                      · ext v
                        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
                        exact ⟨fun ⟨q, hq⟩ => ⟨(eR q).1, (eR q).2, hq⟩,
                          fun ⟨l, hl, hv⟩ => ⟨eR.symm ⟨l, hl⟩, by simpa using hv⟩⟩
                      · intro q
                        exact (Finset.mem_filter.mp (Finset.mem_of_mem_erase (eR q).2)).2
                      · intro q; exact (hsyn_i.2 (eR q).1).isMultilinear_polynomial
                      · intro q
                        exact (vars_polynomial_subset_formulaSupp _).trans (hpart.1 (eR q).1)
                      · exact ((eR.prod_comp fun l : Jrest => SPFormula.polynomial (ch l.1)).trans
                          (Finset.prod_coe_sort Jrest fun l => SPFormula.polynomial (ch l))).symm
                    have hdisj_l0 : Disjoint (V l₀) (Jrest.biUnion V) := by
                      rw [Finset.disjoint_biUnion_right]
                      intro l hl
                      exact hpart.2.1 (Finset.ne_of_mem_erase hl).symm
                    have hunion_l0 : V l₀ ∪ Jrest.biUnion V = S := by
                      rw [← Finset.biUnion_insert, Finset.insert_erase hl₀, hJ_union]
                    have hmul := hM₀_tp.mul_disjoint hdisj_l0 hrest_tp
                    rw [hunion_l0] at hmul
                    exact hmul.C_mul (by omega) cConst
        choose Li hLi_len hLi_sum hLi_prop using hchild
        let Lall : List (MvPolynomial (Fin N) K) := (List.ofFn Li).flatten
        refine ⟨Lall, ?_, ?_, ?_⟩
        · rw [List.length_flatten, List.map_ofFn, List.sum_ofFn, Formula.nodeCount_gate]
          exact (Finset.sum_le_sum fun i _ => hLi_len i).trans (Nat.le_succ _)
        · change (SPFormula.add c args).polynomial = Lall.sum
          rw [SPFormula.polynomial_add, List.sum_flatten, List.map_ofFn, List.sum_ofFn]
          exact Finset.sum_congr rfl fun i _ => hLi_sum i
        · intro h hh
          rw [List.mem_flatten] at hh
          obtain ⟨l, hl, hhl⟩ := hh
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hl
          exact hLi_prop i h hhl

/-- **Lemma 15 (`lem:prod-depth`)**: let `2 ≤ Δ ≤ 2 log₂(n / p)` (`p ≥ 1`, `n = S.card`). If `f`
is computed by a syntactically multilinear `(ΣΠ)^Δ Σ` formula `F` of size at most `s` over `S`
such that every layer-2 product gate satisfies `|Vars(Φ)| ≤ p`, then `f` is a sum of at most `s`
many `T`-product polynomials over `S`, where `T = max 1 ⌊Δ * (n / p) ^ (1 / (Δ - 1)) / 100⌋`. -/
theorem product_lemma_bounded_layer2 [CommSemiring K] {p Δ s : ℕ} (hp : 1 ≤ p) (hΔ : 2 ≤ Δ)
    (S : Finset (Fin N)) (hSne : S.Nonempty)
    (hlog : (Δ : ℝ) ≤ 2 * Real.logb 2 ((S.card : ℝ) / (p : ℝ)))
    (F : SPFormula K N) (hsyn : IsSyntacticMultilinear F) (hsig : IsSigmaPiSigma Δ F)
    (hsupp : formulaSupp F ⊆ S) (hbd : Layer2VarsBounded p Δ S F) (hs : F.nodeCount ≤ s) :
    let T := max 1 (Nat.floor ((Δ : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) / 100))
    ∃ (L : List (MvPolynomial (Fin N) K)),
      L.length ≤ s ∧
      F.polynomial = L.sum ∧
      ∀ h ∈ L, IsTProduct T S h := by
  intro T
  obtain ⟨L, hlen, hsum, hprop⟩ := prod_depth_core hp Δ hΔ S F hSne hsyn hsig hsupp hbd
  refine ⟨L, hlen.trans hs, hsum, fun h hh => ?_⟩
  obtain ⟨M, hM1, hMge, hMtp⟩ := hprop h hh
  have hSR : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
  have hpR : (0 : ℝ) < p := by positivity
  have hdt := depthTarget_ge_div_hundred hΔ hSR hpR hlog
  have hT_le_M : T ≤ M := by
    dsimp only [T]
    refine max_le hM1 ?_
    have hfl : (Nat.floor ((Δ : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) / 100) : ℝ) ≤
        (Δ : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) / 100 :=
      Nat.floor_le (by positivity)
    have hleR : (Nat.floor ((Δ : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) / 100) : ℝ) ≤
        (M : ℝ) := by linarith
    exact_mod_cast hleR
  exact hMtp.mono (le_max_left _ _) hT_le_M

end LemmaProdDepth

/-! ### Lemma 14 (`lem:prod`): The Product Lemma -/

section LemmaProd

variable {K : Type*} {N : ℕ}

/-- Strip constant-support children from a single layer-2 `ΠΣ` gate of fan-in `≥ 2`. -/
private noncomputable def stripConstLayer2Child [CommSemiring K] (G : SPFormula K N) :
    SPFormula K N :=
  match G with
  | .gate (.mul k) ch =>
    if 2 ≤ k then
      let nonEmpty : Finset (Fin k) :=
        Finset.univ.filter fun l => (formulaSupp (ch l)).Nonempty
      let emptyIdx : Finset (Fin k) := Finset.univ.filter fun l => formulaSupp (ch l) = ∅
      if hne : nonEmpty.Nonempty then
        let cProd : K := ∏ l ∈ emptyIdx, (SPFormula.polynomial (ch l)).coeff 0
        let eNE : Fin nonEmpty.card ≃ nonEmpty := nonEmpty.equivFin.symm
        let r₀ : Fin nonEmpty.card := ⟨0, Finset.card_pos.mpr hne⟩
        SPFormula.mul fun r =>
          if r = r₀ then
            match ch (eNE r).1 with
            | .gate (.add _ c') ch' => SPFormula.add (fun a => cProd * c' a) ch'
            | G' => G'
          else ch (eNE r).1
      else
        let cProd : K := ∏ l : Fin k, (SPFormula.polynomial (ch l)).coeff 0
        SPFormula.mul (fun _ : Fin 1 =>
          SPFormula.add (fun _ : Fin 1 => (1 : K)) (fun _ => SPFormula.const cProd))
    else G
  | G => G

/-- Remove constant-support (`formulaSupp = ∅`) children from every layer-2 product gate of fan-in
`≥ 2` in a `(ΣΠ)^Δ Σ` formula, absorbing their product into a surviving child (or collapsing an
all-constant product gate to a single constant child). -/
private noncomputable def stripConstLayer2 [CommSemiring K] :
    (Δ : ℕ) → SPFormula K N → SPFormula K N
  | 0, F => F
  | 1, .gate (.add _ c) args =>
      SPFormula.add c fun j => stripConstLayer2Child (args j)
  | Δ + 2, .gate (.add _ c) args =>
      SPFormula.add c fun j =>
        match args j with
        | .gate (.mul _) ch => SPFormula.mul fun l => stripConstLayer2 (Δ + 1) (ch l)
        | G => G
  | _ + 1, F => F

/-- Property: every layer-2 product gate of fan-in `≥ 2` has all children with nonempty
`formulaSupp`. -/
private def Layer2NonEmptyChildren : (Δ : ℕ) → SPFormula K N → Prop
  | 0, _ => True
  | 1, .gate (.add _ _) args =>
      ∀ j, match args j with
        | .gate (.mul k) ch => 2 ≤ k → ∀ l, (formulaSupp (ch l)).Nonempty
        | _ => True
  | Δ + 2, .gate (.add _ _) args =>
      ∀ j, match args j with
        | .gate (.mul _) ch => ∀ l, Layer2NonEmptyChildren (Δ + 1) (ch l)
        | _ => True
  | _ + 1, _ => True

/-- `stripConstLayer2` preserves `(ΣΠ)^Δ Σ`, syntactic multilinearity, polynomial, support
inclusion, does not increase `nodeCount`, and enforces `Layer2NonEmptyChildren`. -/
private theorem stripConstLayer2_spec [CommSemiring K] :
    ∀ (Δ : ℕ) (F : SPFormula K N),
      IsSigmaPiSigma Δ F →
      IsSyntacticMultilinear F →
      IsSigmaPiSigma Δ (stripConstLayer2 Δ F) ∧
      IsSyntacticMultilinear (stripConstLayer2 Δ F) ∧
      (stripConstLayer2 Δ F).polynomial = F.polynomial ∧
      formulaSupp (stripConstLayer2 Δ F) ⊆ formulaSupp F ∧
      (stripConstLayer2 Δ F).nodeCount ≤ F.nodeCount ∧
      Layer2NonEmptyChildren Δ (stripConstLayer2 Δ F) := by
  classical
  intro Δ
  induction Δ with
  | zero =>
    intro F hsig hsyn
    exact ⟨hsig, hsyn, rfl, Finset.Subset.refl _, le_rfl, trivial⟩
  | succ Δ ih =>
    cases Δ with
    | zero =>
      intro F hsig hsyn
      cases F with
      | input _ => cases hsig
      | gate op args =>
        cases op with
        | const _ => cases hsig
        | mul _ => cases hsig
        | add m c =>
          -- Handle each child `args j` (a `ΠΣ` gate) individually.
          have hchild : ∀ j : Fin m,
              let G := stripConstLayer2Child (args j)
              IsPiSigma 0 G ∧
              IsSyntacticMultilinear G ∧
              G.polynomial = SPFormula.polynomial (args j) ∧
              formulaSupp G ⊆ formulaSupp (args j) ∧
              G.nodeCount ≤ (args j).nodeCount ∧
              (match G with
                | .gate (.mul k') ch' => 2 ≤ k' → ∀ l, (formulaSupp (ch' l)).Nonempty
                | _ => True) := by
            intro j
            have hpi := hsig j
            have hsyn_j := hsyn j
            cases harg : args j with
            | input _ => rw [harg] at hpi; cases hpi
            | gate op' ch =>
              rw [harg] at hpi hsyn_j
              cases op' with
              | const _ => cases hpi
              | add _ _ => cases hpi
              | mul k =>
                dsimp only [stripConstLayer2Child]
                split_ifs with hk hne
                · -- `2 ≤ k` and `nonEmpty.Nonempty`
                  set nonEmpty : Finset (Fin k) :=
                    Finset.univ.filter fun l => (formulaSupp (ch l)).Nonempty
                  set emptyIdx : Finset (Fin k) :=
                    Finset.univ.filter fun l => formulaSupp (ch l) = ∅
                  set cProd : K := ∏ l ∈ emptyIdx, (SPFormula.polynomial (ch l)).coeff 0
                  set eNE : Fin nonEmpty.card ≃ nonEmpty := nonEmpty.equivFin.symm
                  set r₀ : Fin nonEmpty.card := ⟨0, Finset.card_pos.mpr hne⟩
                  let newCh : Fin nonEmpty.card → SPFormula K N := fun r =>
                    if r = r₀ then
                      match ch (eNE r).1 with
                      | .gate (.add _ c') ch' => SPFormula.add (fun a => cProd * c' a) ch'
                      | G => G
                    else ch (eNE r).1
                  have hnew_spec : ∀ r : Fin nonEmpty.card,
                      IsSigmaPiSigma 0 (newCh r) ∧
                      IsSyntacticMultilinear (newCh r) ∧
                      formulaSupp (newCh r) = formulaSupp (ch (eNE r).1) ∧
                      (newCh r).nodeCount = (ch (eNE r).1).nodeCount ∧
                      (newCh r).polynomial =
                        (if r = r₀ then C cProd else 1) * SPFormula.polynomial (ch (eNE r).1) := by
                    intro r
                    dsimp only [newCh]
                    split_ifs with hr
                    · have hsig_r := hpi.2 (eNE r).1
                      have hsyn_r := hsyn_j.2 (eNE r).1
                      cases hchr : ch (eNE r).1 with
                      | input _ => rw [hchr] at hsig_r; cases hsig_r
                      | gate op'' ch'' =>
                        rw [hchr] at hsig_r hsyn_r
                        cases op'' with
                        | const _ => cases hsig_r
                        | mul _ => cases hsig_r
                        | add m' c' =>
                          refine ⟨hsig_r, hsyn_r, rfl, rfl, ?_⟩
                          change (SPFormula.add (fun a => cProd * c' a) ch'').polynomial =
                            C cProd * (SPFormula.add c' ch'').polynomial
                          simp only [SPFormula.polynomial_add, Finset.mul_sum, map_mul, mul_assoc]
                    · exact ⟨hpi.2 _, hsyn_j.2 _, rfl, rfl, by simp⟩
                  refine ⟨⟨Finset.card_pos.mpr hne, fun r => (hnew_spec r).1⟩, ?_, ?_, ?_, ?_, ?_⟩
                  · refine ⟨fun r₁ r₂ hrr => ?_, fun r => (hnew_spec r).2.1⟩
                    rw [Function.onFun, (hnew_spec r₁).2.2.1, (hnew_spec r₂).2.2.1]
                    exact hsyn_j.1 (fun h => hrr (eNE.injective (Subtype.ext h)))
                  · change (SPFormula.mul newCh).polynomial = (SPFormula.mul ch).polynomial
                    rw [SPFormula.polynomial_mul, SPFormula.polynomial_mul]
                    have hZ_prod : (∏ l ∈ emptyIdx, SPFormula.polynomial (ch l)) = C cProd := by
                      rw [map_prod]
                      refine Finset.prod_congr rfl fun l hl => ?_
                      have hv0 : (SPFormula.polynomial (ch l)).vars = ∅ := by
                        have := vars_polynomial_subset_formulaSupp (ch l)
                        rw [(Finset.mem_filter.mp hl).2] at this
                        exact Finset.subset_empty.mp this
                      exact vars_eq_empty_iff_eq_C.mp hv0
                    have hunion : nonEmpty ∪ emptyIdx = Finset.univ := by
                      ext l; simp only [nonEmpty, emptyIdx, Finset.mem_union, Finset.mem_filter,
                        Finset.mem_univ, true_and, Finset.nonempty_iff_ne_empty]; tauto
                    have hdisj : Disjoint nonEmpty emptyIdx := by
                      rw [Finset.disjoint_left]
                      intro l h1 h2
                      exact (Finset.mem_filter.mp h1).2.ne_empty (Finset.mem_filter.mp h2).2
                    rw [← hunion, Finset.prod_union hdisj, hZ_prod, mul_comm]
                    rw [← Finset.mul_prod_erase Finset.univ (fun r => (newCh r).polynomial)
                      (Finset.mem_univ r₀)]
                    rw [(hnew_spec r₀).2.2.2.2]
                    simp only [↓reduceIte, mul_assoc]
                    congr 1
                    have hrest : ∏ r ∈ Finset.univ.erase r₀, (newCh r).polynomial =
                        ∏ r ∈ Finset.univ.erase r₀, SPFormula.polynomial (ch (eNE r).1) :=
                      Finset.prod_congr rfl fun r hr => by
                        rw [(hnew_spec r).2.2.2.2,
                          ite_eq_right (Finset.ne_of_mem_erase hr), one_mul]
                    rw [hrest, Finset.mul_prod_erase Finset.univ
                      (fun r => SPFormula.polynomial (ch (eNE r).1)) (Finset.mem_univ r₀)]
                    exact (eNE.prod_comp fun l : nonEmpty => SPFormula.polynomial (ch l.1)).trans
                      (Finset.prod_coe_sort nonEmpty fun l => SPFormula.polynomial (ch l))
                  · rw [formulaSupp_mul, formulaSupp_mul]
                    intro x hx
                    obtain ⟨r, _, hxr⟩ := Finset.mem_biUnion.mp hx
                    rw [(hnew_spec r).2.2.1] at hxr
                    exact Finset.mem_biUnion.mpr ⟨(eNE r).1, Finset.mem_univ _, hxr⟩
                  · rw [SPFormula.mul, Formula.nodeCount_gate, Formula.nodeCount_gate]
                    refine Nat.add_le_add_right ?_ 1
                    have h1 : ∑ r : Fin nonEmpty.card, (newCh r).nodeCount =
                        ∑ l ∈ nonEmpty, (ch l).nodeCount := by
                      calc ∑ r : Fin nonEmpty.card, (newCh r).nodeCount
                          = ∑ r : Fin nonEmpty.card, (ch (eNE r).1).nodeCount :=
                            Finset.sum_congr rfl fun r _ => (hnew_spec r).2.2.2.1
                        _ = ∑ l ∈ nonEmpty, (ch l).nodeCount :=
                            (eNE.sum_comp fun l : nonEmpty => (ch l.1).nodeCount).trans
                              (Finset.sum_coe_sort nonEmpty fun l => (ch l).nodeCount)
                    rw [h1]
                    exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
                  · intro _ r
                    rw [(hnew_spec r).2.2.1]
                    exact (Finset.mem_filter.mp (eNE r).2).2
                · -- `2 ≤ k` and `nonEmpty = ∅`: all children have `formulaSupp = ∅`!
                  have hall0 : ∀ l : Fin k, formulaSupp (ch l) = ∅ := by
                    intro l
                    by_contra hne'
                    exact hne ⟨l, Finset.mem_filter.mpr
                      ⟨Finset.mem_univ l, Finset.nonempty_iff_ne_empty.mpr hne'⟩⟩
                  refine ⟨⟨le_rfl, fun _ _ => trivial⟩,
                    ⟨fun a b hab => absurd (Subsingleton.elim a b) hab, fun _ _ => trivial⟩,
                    ?_, by simp, ?_, fun h => by omega⟩
                  · change (SPFormula.mul _).polynomial = (SPFormula.mul ch).polynomial
                    simp only [SPFormula.polynomial_mul, SPFormula.polynomial_add,
                      SPFormula.polynomial_const, Finset.univ_unique, Finset.prod_singleton,
                      Finset.sum_singleton, map_one, one_mul, map_prod]
                    refine Finset.prod_congr rfl fun l _ => ?_
                    have hv0 : (SPFormula.polynomial (ch l)).vars = ∅ := by
                      have := vars_polynomial_subset_formulaSupp (ch l)
                      rw [hall0 l] at this
                      exact Finset.subset_empty.mp this
                    exact (vars_eq_empty_iff_eq_C.mp hv0).symm
                  · have hsum : 2 ≤ ∑ l : Fin k, (ch l).nodeCount := by
                      calc 2 ≤ k := hk
                        _ = ∑ _ : Fin k, 1 := by simp
                        _ ≤ ∑ l : Fin k, (ch l).nodeCount :=
                          Finset.sum_le_sum fun l _ => Formula.nodeCount_pos (ch l)
                    have hconst : (SPFormula.const (n := N) (∏ l : Fin k,
                        (SPFormula.polynomial (ch l)).coeff 0)).nodeCount = 1 := by
                      simp [SPFormula.const, Formula.nodeCount_gate]
                    simp only [SPFormula.mul, SPFormula.add, Formula.nodeCount_gate,
                      SigmaPiOp.arity, Finset.univ_unique, Finset.sum_singleton, hconst]
                    omega
                · -- `k < 2`: unchanged!
                  refine ⟨hpi, hsyn_j, rfl, Finset.Subset.refl _, le_rfl, fun h => by omega⟩
          refine ⟨fun j => (hchild j).1, fun j => (hchild j).2.1, ?_, ?_, ?_,
            fun j => (hchild j).2.2.2.2.2⟩
          · simp only [stripConstLayer2, SPFormula.polynomial_add]
            exact Finset.sum_congr rfl fun j _ => by rw [(hchild j).2.2.1]
          · simp only [stripConstLayer2, formulaSupp_add]
            exact Finset.biUnion_mono fun j _ => (hchild j).2.2.2.1
          · simp only [stripConstLayer2, SPFormula.add, Formula.nodeCount_gate]
            exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => (hchild j).2.2.2.2.1) 1
    | succ d' =>
      intro F hsig hsyn
      cases F with
      | input _ => cases hsig
      | gate op args =>
        cases op with
        | const _ => cases hsig
        | mul _ => cases hsig
        | add m c =>
          have hchild : ∀ j : Fin m,
              let G := match args j with
                | .gate (.mul k) ch => SPFormula.mul fun l => stripConstLayer2 (d' + 1) (ch l)
                | G => G
              IsPiSigma (d' + 1) G ∧
              IsSyntacticMultilinear G ∧
              G.polynomial = SPFormula.polynomial (args j) ∧
              formulaSupp G ⊆ formulaSupp (args j) ∧
              G.nodeCount ≤ (args j).nodeCount ∧
              (match G with
                | .gate (.mul _) ch' => ∀ l, Layer2NonEmptyChildren (d' + 1) (ch' l)
                | _ => True) := by
            intro j
            have hpi := hsig j
            have hsyn_j := hsyn j
            cases harg : args j with
            | input _ => rw [harg] at hpi; cases hpi
            | gate op' ch =>
              rw [harg] at hpi hsyn_j
              cases op' with
              | const _ => cases hpi
              | add _ _ => cases hpi
              | mul k =>
                have hih := fun l => ih (ch l) (hpi.2 l) (hsyn_j.2 l)
                refine ⟨⟨hpi.1, fun l => (hih l).1⟩, ?_, ?_, ?_, ?_,
                  fun l => (hih l).2.2.2.2.2⟩
                · refine ⟨fun l₁ l₂ hl =>
                      Disjoint.mono (hih l₁).2.2.2.1 (hih l₂).2.2.2.1 (hsyn_j.1 hl),
                    fun l => (hih l).2.1⟩
                · simp only [SPFormula.polynomial_mul]
                  exact Finset.prod_congr rfl fun l _ => (hih l).2.2.1
                · simp only [formulaSupp_mul]
                  exact Finset.biUnion_mono fun l _ => (hih l).2.2.2.1
                · simp only [SPFormula.mul, Formula.nodeCount_gate]
                  exact Nat.add_le_add_right (Finset.sum_le_sum fun l _ => (hih l).2.2.2.2.1) 1
          refine ⟨fun j => (hchild j).1, fun j => (hchild j).2.1, ?_, ?_, ?_,
            fun j => (hchild j).2.2.2.2.2⟩
          · simp only [stripConstLayer2, SPFormula.polynomial_add]
            exact Finset.sum_congr rfl fun j _ => by rw [(hchild j).2.2.1]
          · simp only [stripConstLayer2, formulaSupp_add]
            exact Finset.biUnion_mono fun j _ => (hchild j).2.2.2.1
          · simp only [stripConstLayer2, SPFormula.add, Formula.nodeCount_gate]
            exact Nat.add_le_add_right (Finset.sum_le_sum fun j _ => (hchild j).2.2.2.2.1) 1

/-- Deleting a chosen layer-2 product gate from a `(ΣΠ)^Δ Σ` formula (`Δ ≥ 1`) produces a
`(ΣΠ)^Δ Σ` formula `B` of strictly smaller `nodeCount` (`B.nodeCount < F.nodeCount`) together with
a multilinear factor `A` supported on `S \ V` such that `F.polynomial = A * Φ.polynomial +
B.polynomial`, where `Φ` is the deleted layer-2 product gate and `V` is its `Vars(Φ)`. -/
private theorem exists_peel_bad_layer2 [CommSemiring K] (t p : ℕ) :
    ∀ (Δ : ℕ) (S : Finset (Fin N)) (F : SPFormula K N),
      1 ≤ Δ →
      IsSigmaPiSigma Δ F →
      IsSyntacticMultilinear F →
      formulaSupp F ⊆ S →
      Layer2NonEmptyChildren Δ F →
      (∃ (A : MvPolynomial (Fin N) K) (B : SPFormula K N) (k : ℕ)
          (ch : Fin k → SPFormula K N) (V : Finset (Fin N)),
        1 ≤ k ∧
        V ⊆ S ∧
        IsSyntacticMultilinear (SPFormula.mul ch) ∧
        (∀ l, IsSigmaPiSigma 0 (ch l)) ∧
        formulaSupp (SPFormula.mul ch) ⊆ V ∧
        (2 ≤ k → ∀ l, (formulaSupp (ch l)).Nonempty) ∧
        (t ≤ k ∨ p < V.card) ∧
        IsMultilinear A ∧
        A.vars ⊆ S \ V ∧
        IsSigmaPiSigma Δ B ∧
        IsSyntacticMultilinear B ∧
        formulaSupp B ⊆ S ∧
        Layer2NonEmptyChildren Δ B ∧
        B.nodeCount < F.nodeCount ∧
        F.polynomial = A * (SPFormula.mul ch).polynomial + B.polynomial) ∨
      Layer2VarsBounded p Δ S F := by
  classical
  intro Δ
  induction Δ with
  | zero => intro _ _ hΔ; omega
  | succ Δ ih =>
    cases Δ with
    | zero =>
      -- `Δ = 1`: `F = add c args`, each `args j` is a layer-2 `ΠΣ` gate with `Vars = S`!
      intro S F _ hsig hsyn hsupp hne
      cases F with
      | input _ => cases hsig
      | gate op args =>
        cases op with
        | const _ => cases hsig
        | mul _ => cases hsig
        | add m c =>
          by_cases hbad : ∃ j : Fin m,
              (match args j with
                | .gate (.mul k) _ => t ≤ k
                | _ => False) ∨ p < S.card
          · left
            obtain ⟨j₀, hj₀⟩ := hbad
            have hm_pos : 0 < m := Fin.pos j₀
            obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
            let B : SPFormula K N := SPFormula.add (c ∘ j₀.succAbove) (args ∘ j₀.succAbove)
            have hpi := hsig j₀
            have hsyn_j := hsyn j₀
            have hne_j := hne j₀
            have hsupp_j : formulaSupp (args j₀) ⊆ S :=
              (Finset.subset_biUnion_of_mem (fun j => formulaSupp (args j))
                (Finset.mem_univ j₀)).trans hsupp
            cases harg : args j₀ with
            | input _ => rw [harg] at hpi; cases hpi
            | gate op' ch =>
              rw [harg] at hpi hsyn_j hne_j hsupp_j hj₀
              cases op' with
              | const _ => cases hpi
              | add _ _ => cases hpi
              | mul k =>
                refine ⟨C (c j₀), B, k, ch, S, hpi.1, Finset.Subset.refl S, hsyn_j, hpi.2,
                  hsupp_j, hne_j, hj₀, isMultilinear_C _, by simp,
                  fun j => hsig (j₀.succAbove j), fun j => hsyn (j₀.succAbove j), ?_,
                  fun j => hne (j₀.succAbove j), ?_, ?_⟩
                · simp only [B, formulaSupp_add, Function.comp_apply]
                  exact Finset.biUnion_subset.mpr fun j _ =>
                    (Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i))
                      (Finset.mem_univ (j₀.succAbove j))).trans hsupp
                · simp only [B, SPFormula.add, Formula.nodeCount_gate, Function.comp_apply]
                  have hsum_eq := Fin.sum_univ_succAbove (fun j => (args j).nodeCount) j₀
                  have hpos := Formula.nodeCount_pos (args j₀)
                  change (∑ x : Fin m', (args (j₀.succAbove x)).nodeCount) + 1 <
                    (∑ x : Fin (m' + 1), (args x).nodeCount) + 1
                  omega
                · simp only [B, SPFormula.polynomial_add, Function.comp_apply]
                  rw [Fin.sum_univ_succAbove _ j₀, harg]
          · right
            intro hm1
            push Not at hbad
            have hm_pos : 0 < m := by omega
            exact (hbad ⟨0, hm_pos⟩).2
    | succ d' =>
      -- `Δ = d' + 2`: `F = add c args`, each `args j = mul ch`.
      intro S F _ hsig hsyn hsupp hne
      cases F with
      | input _ => cases hsig
      | gate op args =>
        cases op with
        | const _ => cases hsig
        | mul _ => cases hsig
        | add m c =>
          -- Check if any child `(j, l)` has a peelable layer-2 gate.
          have hstep : ∀ j : Fin m,
              (∃ (A : MvPolynomial (Fin N) K) (Bj : SPFormula K N) (k : ℕ)
                  (ch : Fin k → SPFormula K N) (V : Finset (Fin N)),
                1 ≤ k ∧ V ⊆ S ∧ IsSyntacticMultilinear (SPFormula.mul ch) ∧
                (∀ l, IsSigmaPiSigma 0 (ch l)) ∧ formulaSupp (SPFormula.mul ch) ⊆ V ∧
                (2 ≤ k → ∀ l, (formulaSupp (ch l)).Nonempty) ∧
                (t ≤ k ∨ p < V.card) ∧ IsMultilinear A ∧ A.vars ⊆ S \ V ∧
                IsPiSigma (d' + 1) Bj ∧ IsSyntacticMultilinear Bj ∧ formulaSupp Bj ⊆ S ∧
                (match Bj with
                  | .gate (.mul _) ch' => ∀ l, Layer2NonEmptyChildren (d' + 1) (ch' l)
                  | _ => True) ∧
                Bj.nodeCount < (args j).nodeCount ∧
                SPFormula.polynomial (args j) = A * (SPFormula.mul ch).polynomial + Bj.polynomial) ∨
              (match args j with
                | .gate (.mul _) ch =>
                    ∀ l, Layer2VarsBounded p (d' + 1) (mulChildVars S ch l) (ch l)
                | _ => False) := by
            intro j
            have hpi := hsig j
            have hsyn_j := hsyn j
            have hne_j := hne j
            have hsupp_j : formulaSupp (args j) ⊆ S :=
              (Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i))
                (Finset.mem_univ j)).trans hsupp
            cases harg : args j with
            | input _ => rw [harg] at hpi; cases hpi
            | gate op' ch =>
              rw [harg] at hpi hsyn_j hne_j hsupp_j
              cases op' with
              | const _ => cases hpi
              | add _ _ => cases hpi
              | mul r =>
                have hpart := mulChildVars_partition hpi.1 hsyn_j.1 hsupp_j
                by_cases hall : ∀ l : Fin r,
                    Layer2VarsBounded p (d' + 1) (mulChildVars S ch l) (ch l)
                · exact Or.inr hall
                · left
                  push Not at hall
                  obtain ⟨l₀, hl₀⟩ := hall
                  have hor := ih (mulChildVars S ch l₀) (ch l₀) (by omega)
                    (hpi.2 l₀) (hsyn_j.2 l₀) (hpart.1 l₀) (hne_j l₀)
                  rcases hor with ⟨A', B', k, ch', V, hk1, hV_sub, hsyn_ch', hsig_ch', hsupp_ch',
                      hne_ch', hbad', hA'ml, hA'vars, hB'sig, hB'syn, hB'supp, hB'ne, hB'nc,
                      hB'eq⟩ | hgood
                  · let Sj := mulChildVars S ch l₀
                    have hsub_all : ∀ l : Fin r, mulChildVars S ch l ⊆ S := fun l =>
                      (Finset.subset_biUnion_of_mem (mulChildVars S ch) (Finset.mem_univ l)).trans
                        (le_of_eq hpart.2.2)
                    have hSj_sub : Sj ⊆ S := hsub_all l₀
                    let P : MvPolynomial (Fin N) K :=
                      ∏ l ∈ Finset.univ.erase l₀, SPFormula.polynomial (ch l)
                    have hPml : IsMultilinear P := by
                      refine IsMultilinear.prod_of_pairwise_disjoint_vars (Finset.univ.erase l₀)
                        (fun l _ => (hsyn_j.2 l).isMultilinear_polynomial) ?_
                      intro a _ b _ hab
                      exact Disjoint.mono (vars_polynomial_subset_formulaSupp (ch a))
                        (vars_polynomial_subset_formulaSupp (ch b)) (hsyn_j.1 hab)
                    have hPvars : P.vars ⊆ S \ Sj := by
                      refine (vars_prod _).trans (Finset.biUnion_subset.mpr fun l hl => ?_)
                      have hsubl := (vars_polynomial_subset_formulaSupp (ch l)).trans (hpart.1 l)
                      rw [Finset.subset_sdiff]
                      exact ⟨hsubl.trans (hsub_all l),
                        Disjoint.mono_left hsubl (hpart.2.1 (Finset.ne_of_mem_erase hl))⟩
                    have hA'disj : Disjoint A'.vars P.vars :=
                      Disjoint.mono hA'vars hPvars
                        (Disjoint.mono_left Finset.sdiff_subset disjoint_sdiff_self_right)
                    let chNew : Fin r → SPFormula K N := Function.update ch l₀ B'
                    refine ⟨A' * P, SPFormula.mul chNew, k, ch', V, hk1, hV_sub.trans hSj_sub,
                      hsyn_ch', hsig_ch', hsupp_ch', hne_ch', hbad',
                      hA'ml.mul_of_disjoint_vars hPml hA'disj, ?_, ⟨hpi.1, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
                    · refine (vars_mul _ _).trans (Finset.union_subset ?_ ?_)
                      · exact hA'vars.trans
                          (Finset.sdiff_subset_sdiff hSj_sub (Finset.Subset.refl _))
                      · exact hPvars.trans (Finset.sdiff_subset_sdiff (Finset.Subset.refl S) hV_sub)
                    · intro l; dsimp only [chNew]
                      by_cases hll : l = l₀
                      · subst hll; simp [hB'sig]
                      · simp [Function.update_of_ne hll, hpi.2 l]
                    · refine ⟨fun a b hab => ?_, fun l => ?_⟩
                      · have hsub_new : ∀ l, formulaSupp (chNew l) ⊆ mulChildVars S ch l := by
                          intro l; dsimp only [chNew]
                          by_cases hll : l = l₀
                          · subst hll; simpa using hB'supp
                          · rw [Function.update_of_ne hll]; exact hpart.1 l
                        exact Disjoint.mono (hsub_new a) (hsub_new b) (hpart.2.1 hab)
                      · dsimp only [chNew]
                        by_cases hll : l = l₀
                        · subst hll; simp [hB'syn]
                        · simp [Function.update_of_ne hll, hsyn_j.2 l]
                    · rw [formulaSupp_mul]
                      refine Finset.biUnion_subset.mpr fun l _ => ?_
                      dsimp only [chNew]
                      by_cases hll : l = l₀
                      · subst hll; simp [hB'supp.trans hSj_sub]
                      · rw [Function.update_of_ne hll]
                        exact (hpart.1 l).trans (hsub_all l)
                    · intro l; dsimp only [chNew]
                      by_cases hll : l = l₀
                      · subst hll; simp [hB'ne]
                      · simp [Function.update_of_ne hll, hne_j l]
                    · simp only [SPFormula.mul, Formula.nodeCount_gate]
                      refine Nat.add_lt_add_right ?_ 1
                      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l₀),
                        ← Finset.add_sum_erase _ _ (Finset.mem_univ l₀)]
                      have hrest_nc : ∑ l ∈ Finset.univ.erase l₀, (chNew l).nodeCount =
                          ∑ l ∈ Finset.univ.erase l₀, (ch l).nodeCount :=
                        Finset.sum_congr rfl fun l hl => by
                          simp [chNew, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
                      rw [hrest_nc]
                      simp only [chNew, Function.update_self]
                      omega
                    · change (SPFormula.mul ch).polynomial =
                          (A' * P) * (SPFormula.mul ch').polynomial +
                            (SPFormula.mul chNew).polynomial
                      rw [SPFormula.polynomial_mul, SPFormula.polynomial_mul,
                        SPFormula.polynomial_mul,
                        ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀),
                        ← Finset.mul_prod_erase _ _ (Finset.mem_univ l₀)]
                      have hrest_p : ∏ l ∈ Finset.univ.erase l₀, (chNew l).polynomial = P :=
                        Finset.prod_congr rfl fun l hl => by
                          simp [chNew, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
                      rw [hrest_p]
                      simp only [chNew, Function.update_self, hB'eq, SPFormula.polynomial_mul]
                      ring
                  · exact absurd hgood hl₀
          by_cases hall : ∀ j : Fin m, match args j with
              | .gate (.mul _) ch =>
                  ∀ l, Layer2VarsBounded p (d' + 1) (mulChildVars S ch l) (ch l)
              | _ => False
          · exact Or.inr hall
          · left
            push Not at hall
            obtain ⟨j₀, hj₀⟩ := hall
            rcases hstep j₀ with ⟨A, Bj, k, ch, V, hk1, hV_sub, hsyn_ch, hsig_ch, hsupp_ch,
                hne_ch, hbad', hAml, hAvars, hBjsig, hBjsyn, hBjsupp, hBjne, hBjnc, hBjeq⟩ | hgood
            · let argsNew : Fin m → SPFormula K N := Function.update args j₀ Bj
              refine ⟨C (c j₀) * A, SPFormula.add c argsNew, k, ch, V, hk1, hV_sub, hsyn_ch,
                hsig_ch, hsupp_ch, hne_ch, hbad', hAml.C_mul (c j₀),
                (vars_mul _ _).trans (by simpa [vars_C] using hAvars), ?_, ?_, ?_, ?_, ?_, ?_⟩
              · intro j; dsimp only [argsNew]
                by_cases hjj : j = j₀
                · subst hjj; simp [hBjsig]
                · simp [Function.update_of_ne hjj, hsig j]
              · intro j; dsimp only [argsNew]
                by_cases hjj : j = j₀
                · subst hjj; simp [hBjsyn]
                · simp [Function.update_of_ne hjj, hsyn j]
              · rw [formulaSupp_add]
                refine Finset.biUnion_subset.mpr fun j _ => ?_
                dsimp only [argsNew]
                by_cases hjj : j = j₀
                · subst hjj; simpa using hBjsupp
                · rw [Function.update_of_ne hjj]
                  exact (Finset.subset_biUnion_of_mem (fun i => formulaSupp (args i))
                    (Finset.mem_univ j)).trans hsupp
              · intro j; dsimp only [argsNew]
                by_cases hjj : j = j₀
                · subst hjj
                  simp only [Function.update_self]
                  cases Bj with
                  | input _ => trivial
                  | gate op'' ch'' => cases op'' <;> exact hBjne
                · simp [Function.update_of_ne hjj, hne j]
              · simp only [SPFormula.add, Formula.nodeCount_gate]
                refine Nat.add_lt_add_right ?_ 1
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
                have hrest_nc : ∑ j ∈ Finset.univ.erase j₀, (argsNew j).nodeCount =
                    ∑ j ∈ Finset.univ.erase j₀, (args j).nodeCount :=
                  Finset.sum_congr rfl fun j hj => by
                    simp [argsNew, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest_nc]
                simp only [argsNew, Function.update_self]
                omega
              · change (SPFormula.add c args).polynomial =
                  (C (c j₀) * A) * (SPFormula.mul ch).polynomial +
                    (SPFormula.add c argsNew).polynomial
                rw [SPFormula.polynomial_add, SPFormula.polynomial_add,
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀),
                  ← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
                have hrest_p : ∑ j ∈ Finset.univ.erase j₀, C (c j) * (argsNew j).polynomial =
                    ∑ j ∈ Finset.univ.erase j₀, C (c j) * SPFormula.polynomial (args j) :=
                  Finset.sum_congr rfl fun j hj => by
                    simp [argsNew, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
                rw [hrest_p]
                simp only [argsNew, Function.update_self, hBjeq]
                ring
            · exact absurd hgood hj₀

/-- **Lemma 14 (`lem:prod`, The Product Lemma)**: let `d ≥ 1`, `1 ≤ Δ ≤ log₂ d`, and `S` be a set
of at least `2 * d` variables. If `f` is computed by a syntactically multilinear `(ΣΠ)^Δ Σ`
formula `F` of size at most `s` with `Supp(F) ⊆ S`, then `f` is the sum of at most `s` many
`t`-product polynomials and at most `s` many `t`-simple polynomials over `S`, where
`t = max 1 ⌊Δ * d ^ (1 / Δ) / 1000⌋`. -/
theorem product_lemma [CommSemiring K] {d Δ s : ℕ} (hd : 1 ≤ d) (hΔ1 : 1 ≤ Δ)
    (hΔlog : (Δ : ℝ) ≤ Real.logb 2 d) (S : Finset (Fin N)) (hS : 2 * d ≤ S.card)
    (F : SPFormula K N) (hsyn : IsSyntacticMultilinear F) (hsig : IsSigmaPiSigma Δ F)
    (hsupp : formulaSupp F ⊆ S) (hs : F.nodeCount ≤ s) :
    let t := max 1 (Nat.floor ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 1000))
    ∃ (P Q : List (MvPolynomial (Fin N) K)),
      P.length ≤ s ∧ Q.length ≤ s ∧
      F.polynomial = P.sum + Q.sum ∧
      (∀ f ∈ P, IsTProduct t S f) ∧
      (∀ g ∈ Q, IsRSimple t S g) := by
  classical
  intro t
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have h1_le_s : 1 ≤ s := le_trans (Formula.nodeCount_pos F) hs
  -- Case A: `t = 1` (small `d`): `F.polynomial` itself is a single `1`-product polynomial!
  by_cases ht1 : t ≤ 1
  · have hteq : t = 1 := le_antisymm ht1 (le_max_left _ _)
    rw [hteq]
    refine ⟨[F.polynomial], [], by simpa using h1_le_s, by simp, by simp, ?_, by simp⟩
    intro f hf
    rw [List.mem_singleton.mp hf]
    exact isTProduct_one hSne hsyn.isMultilinear_polynomial
      ((vars_polynomial_subset_formulaSupp F).trans hsupp)
  · -- Case B: `t ≥ 2`, so `2000 ≤ Δ * d ^ (1 / Δ)`!
    have ht2 : 2 ≤ t := by omega
    have hfl_eq : t = Nat.floor ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 1000) := by
      dsimp only [t]; omega
    have hdd : (2000 : ℝ) ≤ (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) := by
      have h2le : (2 : ℝ) ≤ Nat.floor ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 1000) := by
        exact_mod_cast (hfl_eq ▸ ht2)
      have hfl := Nat.floor_le (a := (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 1000) (by positivity)
      linarith
    -- Check `d ≥ 16` (in fact `d ≥ 2000` since `Δ * d^(1/Δ) ≤ d` for `1 ≤ Δ ≤ log₂ d`!):
    have hd16 : 16 ≤ d := by
      by_contra hlt
      push Not at hlt
      have hd_le15 : (d : ℝ) ≤ 15 := by exact_mod_cast (show d ≤ 15 by omega)
      have hlog15 : Real.logb 2 d ≤ 4 := by
        rw [Real.logb_le_iff_le_rpow one_lt_two (by positivity)]
        norm_num; linarith
      have hΔ_le4 : (Δ : ℝ) ≤ 4 := hΔlog.trans hlog15
      have hd_rpow : (d : ℝ) ^ (1 / (Δ : ℝ)) ≤ 15 := by
        calc (d : ℝ) ^ (1 / (Δ : ℝ)) ≤ (15 : ℝ) ^ (1 / (Δ : ℝ)) :=
              Real.rpow_le_rpow (Nat.cast_nonneg _) hd_le15 (by positivity)
          _ ≤ (15 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num)
                (div_le_one_of_le₀ (by exact_mod_cast hΔ1) (by positivity))
          _ = 15 := Real.rpow_one _
      nlinarith
    let p : ℕ := Nat.floor ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)))
    have hp_ge : 400 * t ≤ p := by
      have h1 : (t : ℝ) ≤ (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) / 1000 := by
        rw [hfl_eq]; exact Nat.floor_le (by positivity)
      have h2 : (400 * t : ℝ) ≤ (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) := by linarith
      exact Nat.le_floor (by exact_mod_cast h2)
    have hp_pos : 1 ≤ p := by omega
    have hp_le_real : (p : ℝ) ≤ (Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)) :=
      Nat.floor_le (by positivity)
    -- Strong induction on `n = F.nodeCount`!
    suffices hind : ∀ n : ℕ, ∀ F : SPFormula K N,
        F.nodeCount ≤ n →
        IsSyntacticMultilinear F →
        IsSigmaPiSigma Δ F →
        formulaSupp F ⊆ S →
        ∃ (P Q : List (MvPolynomial (Fin N) K)),
          P.length + Q.length ≤ F.nodeCount ∧
          F.polynomial = P.sum + Q.sum ∧
          (∀ f ∈ P, IsTProduct t S f) ∧
          (∀ g ∈ Q, IsRSimple t S g) by
      obtain ⟨P, Q, hlen, hsum, hP, hQ⟩ := hind F.nodeCount F le_rfl hsyn hsig hsupp
      exact ⟨P, Q, by omega, by omega, hsum, hP, hQ⟩
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro F hFnc hFsyn hFsig hFsupp
      -- Strip constant layer-1 children first.
      obtain ⟨h1sig, h1syn, h1poly, h1supp, h1nc, h1ne⟩ := stripConstLayer2_spec Δ F hFsig hFsyn
      set F₁ := stripConstLayer2 Δ F
      rcases exists_peel_bad_layer2 t p Δ S F₁ hΔ1 h1sig h1syn (h1supp.trans hFsupp) h1ne with
        ⟨A, B, k, ch, V, hk1, hVsub, hch_syn, hch_sig, hch_supp, hch_ne, hbad,
          hAml, hAvars, hBsig, hBsyn, hBsupp, _, hBnc, hBeq⟩ | hbd
      · -- Peel `A * (mul ch).polynomial` and recurse on `B`.
        obtain ⟨P', Q', hPQ_len, hBsum, hP', hQ'⟩ :=
          ih B.nodeCount (by omega) B le_rfl hBsyn hBsig hBsupp
        have hpart := mulChildVars_partition hk1 hch_syn.1 hch_supp
        have hsub_V : ∀ l : Fin k, mulChildVars V ch l ⊆ V := fun l =>
          (Finset.subset_biUnion_of_mem (mulChildVars V ch) (Finset.mem_univ l)).trans
            (le_of_eq hpart.2.2)
        by_cases hkt : t ≤ k
        · -- Case 1: fan-in `k ≥ t ≥ 2`, so `A * (mul ch).polynomial` is a `t`-product polynomial!
          have hk2 : 2 ≤ k := by omega
          have hch_nonempty : ∀ l : Fin k, (mulChildVars V ch l).Nonempty := fun l =>
            (hch_ne hk2 l).mono (hpart.1 l)
          let lastL : Fin k := ⟨k - 1, by omega⟩
          let X : Fin k → Finset (Fin N) := fun l =>
            if l = lastL then mulChildVars V ch l ∪ (S \ V) else mulChildVars V ch l
          let fs : Fin k → MvPolynomial (Fin N) K := fun l =>
            if l = lastL then A * (ch l).polynomial else (ch l).polynomial
          have htp_k : IsTProduct k S (A * (SPFormula.mul ch).polynomial) := by
            refine ⟨X, fs, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · intro a b hab
              dsimp only [Function.onFun, X]
              have hdisj_SV : ∀ l : Fin k, Disjoint (mulChildVars V ch l) (S \ V) := fun l =>
                Disjoint.mono_left (hsub_V l) disjoint_sdiff_self_right
              split_ifs with ha hb hb
              · exact absurd (ha.trans hb.symm) hab
              · rw [Finset.disjoint_union_left]
                exact ⟨hpart.2.1 hab, (hdisj_SV b).symm⟩
              · rw [Finset.disjoint_union_right]
                exact ⟨hpart.2.1 hab, hdisj_SV a⟩
              · exact hpart.2.1 hab
            · ext v
              simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, X]
              constructor
              · rintro ⟨l, hl⟩
                split_ifs at hl
                · rcases Finset.mem_union.mp hl with hv1 | hv2
                  · exact hVsub (hsub_V l hv1)
                  · exact (Finset.mem_sdiff.mp hv2).1
                · exact hVsub (hsub_V l hl)
              · intro hv
                by_cases hvV : v ∈ V
                · rw [← hpart.2.2] at hvV
                  obtain ⟨l, _, hvl⟩ := Finset.mem_biUnion.mp hvV
                  refine ⟨l, ?_⟩
                  split_ifs
                  · exact Finset.mem_union_left _ hvl
                  · exact hvl
                · refine ⟨lastL, ?_⟩
                  simp only [↓reduceIte]
                  exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hv, hvV⟩)
            · intro l
              dsimp only [X]
              split_ifs
              · exact (hch_nonempty l).mono Finset.subset_union_left
              · exact hch_nonempty l
            · intro l
              dsimp only [fs]
              split_ifs
              · refine hAml.mul_of_disjoint_vars (hch_syn.2 l).isMultilinear_polynomial ?_
                exact Disjoint.mono hAvars ((vars_polynomial_subset_formulaSupp _).trans
                  ((hpart.1 l).trans (hsub_V l))) disjoint_sdiff_self_left
              · exact (hch_syn.2 l).isMultilinear_polynomial
            · intro l
              dsimp only [X, fs]
              split_ifs
              · refine (vars_mul _ _).trans (Finset.union_subset
                  (hAvars.trans Finset.subset_union_right)
                  (((vars_polynomial_subset_formulaSupp _).trans (hpart.1 l)).trans
                    Finset.subset_union_left))
              · exact (vars_polynomial_subset_formulaSupp _).trans (hpart.1 l)
            · rw [SPFormula.polynomial_mul,
                ← Finset.mul_prod_erase Finset.univ fs (Finset.mem_univ lastL),
                ← Finset.mul_prod_erase Finset.univ (fun l => (ch l).polynomial)
                  (Finset.mem_univ lastL)]
              have hrest : ∏ l ∈ Finset.univ.erase lastL, fs l =
                  ∏ l ∈ Finset.univ.erase lastL, (ch l).polynomial :=
                Finset.prod_congr rfl fun l hl => by
                  simp [fs, ite_eq_right (Finset.ne_of_mem_erase hl)]
              rw [hrest]
              simp only [fs, ↓reduceIte, mul_assoc]
          have htp_t := htp_k.mono (by omega) hkt
          refine ⟨(A * (SPFormula.mul ch).polynomial) :: P', Q', ?_, ?_, ?_, hQ'⟩
          · simp only [List.length_cons]; omega
          · rw [← h1poly, hBeq, hBsum, List.sum_cons, add_assoc]
          · intro f hf
            rcases List.mem_cons.mp hf with rfl | hf'
            · exact htp_t
            · exact hP' f hf'
        · -- Case 2: `k < t` and `p < V.card`, so `A * (mul ch).polynomial` is `t`-simple!
          have hpV : p < V.card := hbad.resolve_left hkt
          have hrsimp : IsRSimple t S (A * (SPFormula.mul ch).polynomial) := by
            refine ⟨k, mulChildVars V ch, S \ V, fun l => (ch l).polynomial, A,
              by omega, hpart.2.1, ?_, ?_, ?_, ?_, ?_, hAml, hAvars, ?_⟩
            · intro l
              exact Disjoint.mono_left (hsub_V l) disjoint_sdiff_self_right
            · rw [hpart.2.2, Finset.union_sdiff_of_subset hVsub]
            · rw [hpart.2.2]; omega
            · intro l; exact (hch_sig l).totalDegree_le_one_of_zero
            · intro l; exact (vars_polynomial_subset_formulaSupp _).trans (hpart.1 l)
            · rw [SPFormula.polynomial_mul, mul_comm]
          refine ⟨P', (A * (SPFormula.mul ch).polynomial) :: Q', ?_, ?_, hP', ?_⟩
          · simp only [List.length_cons]; omega
          · rw [← h1poly, hBeq, hBsum, List.sum_cons]; ring
          · intro g hg
            rcases List.mem_cons.mp hg with rfl | hg'
            · exact hrsimp
            · exact hQ' g hg'
      · -- Case 3: `Layer2VarsBounded p Δ S F₁` holds!
        by_cases hΔ2 : Δ = 1
        · -- If `Δ = 1`, top `Σ` MUST have fan-in `0` (since `p ≤ d < 2d ≤ S.card`)!
          subst hΔ2
          have hp_le_d : p ≤ d := by
            have h1 : (p : ℝ) ≤ (1 : ℝ) * (d : ℝ) ^ (1 / (1 : ℝ)) := by simpa using hp_le_real
            rw [one_mul, div_one, Real.rpow_one] at h1
            exact_mod_cast h1
          have hF1_zero : F₁.polynomial = 0 := by
            cases hF1 : F₁ with
            | input _ => rw [hF1] at h1sig; cases h1sig
            | gate op args =>
              rw [hF1] at h1sig hbd
              cases op with
              | const _ => cases h1sig
              | mul _ => cases h1sig
              | add m c =>
                by_cases hm : m = 0
                · subst hm; change (SPFormula.add c args).polynomial = 0
                  simp [SPFormula.polynomial_add]
                · exfalso; have := hbd (Nat.pos_of_ne_zero hm); omega
          have ht_le_S : t ≤ S.card := by omega
          have hlen_one : ([0] : List (MvPolynomial (Fin N) K)).length +
              ([] : List (MvPolynomial (Fin N) K)).length ≤ F.nodeCount := by
            simp only [List.length_cons, List.length_nil, zero_add, add_zero]
            exact Nat.succ_le_of_lt (Formula.nodeCount_pos F)
          refine ⟨[0], [], hlen_one, by rw [← h1poly, hF1_zero]; simp, ?_, by simp⟩
          intro f hf
          rw [List.mem_singleton.mp hf]
          exact isTProduct_zero (by omega) ht_le_S
        · -- `Δ ≥ 2`: apply Lemma 15 (`product_lemma_bounded_layer2`)!
          have hΔ_ge2 : 2 ≤ Δ := by omega
          have hp_le_2sqrt : (p : ℝ) ≤ 2 * √(d : ℝ) :=
            hp_le_real.trans (mul_rpow_inv_le_two_sqrt hd16 hΔ_ge2 hΔlog)
          have hsqrt_le_div : √(d : ℝ) ≤ (S.card : ℝ) / (p : ℝ) := by
            have hd_pos : (0 : ℝ) < d := by positivity
            have hpR : (0 : ℝ) < p := by positivity
            rw [le_div_iff₀ hpR]
            have h2d : 2 * (d : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hS
            calc √(d : ℝ) * (p : ℝ) ≤ √(d : ℝ) * (2 * √(d : ℝ)) :=
                  mul_le_mul_of_nonneg_left hp_le_2sqrt (Real.sqrt_nonneg _)
              _ = 2 * (√(d : ℝ) * √(d : ℝ)) := by ring
              _ = 2 * (d : ℝ) := by rw [Real.mul_self_sqrt hd_pos.le]
              _ ≤ (S.card : ℝ) := h2d
          have hlog_cond : (Δ : ℝ) ≤ 2 * Real.logb 2 ((S.card : ℝ) / (p : ℝ)) := by
            have h1 : Real.logb 2 (√(d : ℝ)) ≤ Real.logb 2 ((S.card : ℝ) / (p : ℝ)) :=
              Real.logb_le_logb_of_le one_lt_two (by positivity) hsqrt_le_div
            have h2 : Real.logb 2 (√(d : ℝ)) = Real.logb 2 d / 2 := by
              rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos (by positivity)]
              ring
            linarith
          obtain ⟨L, hLlen, hLsum, hLtp⟩ :=
            product_lemma_bounded_layer2 hp_pos hΔ_ge2 S hSne hlog_cond F₁ h1syn h1sig
              (h1supp.trans hFsupp) hbd le_rfl
          -- Show `t ≤ T = max 1 ⌊Δ * (S.card / p) ^ (1 / (Δ - 1)) / 100⌋`!
          have ht_le_T : t ≤ max 1
              (Nat.floor ((Δ : ℝ) * ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) / 100)) := by
            refine le_max_of_le_right ?_
            rw [hfl_eq]
            refine Nat.floor_mono ?_
            have hd_pos : (0 : ℝ) < d := by positivity
            have hpR : (0 : ℝ) < p := by positivity
            have hΔ_pos : (0 : ℝ) < Δ := by positivity
            have hd1 : (0 : ℝ) < (Δ : ℝ) - 1 := by
              have : (2 : ℝ) ≤ Δ := by exact_mod_cast hΔ_ge2
              linarith
            have hratio : (d : ℝ) / ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ))) ≤
                (S.card : ℝ) / (p : ℝ) := by
              calc (d : ℝ) / ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)))
                  ≤ (d : ℝ) / (p : ℝ) :=
                    div_le_div_of_nonneg_left hd_pos.le hpR hp_le_real
                _ ≤ (S.card : ℝ) / (p : ℝ) :=
                    div_le_div_of_nonneg_right (by exact_mod_cast (show d ≤ S.card by omega))
                      hpR.le
            have hrpow_id :
                ((d : ℝ) / ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)))) ^ (1 / ((Δ : ℝ) - 1)) =
                (d : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) ^ (1 / ((Δ : ℝ) - 1)) := by
              have h1 : (d : ℝ) / ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ))) =
                  ((d : ℝ) ^ (1 - 1 / (Δ : ℝ))) / (Δ : ℝ) := by
                rw [Real.rpow_sub hd_pos, Real.rpow_one, div_div, mul_comm (Δ : ℝ)]
              rw [h1, Real.div_rpow (by positivity) hΔ_pos.le, ← Real.rpow_mul hd_pos.le]
              congr 2
              field_simp [hΔ_pos.ne', hd1.ne']
            have hΔpow := nat_rpow_inv_sub_one_le_two hΔ_ge2
            have hstep1 : (d : ℝ) ^ (1 / (Δ : ℝ)) / 2 ≤
                ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) := by
              calc (d : ℝ) ^ (1 / (Δ : ℝ)) / 2
                  ≤ (d : ℝ) ^ (1 / (Δ : ℝ)) / (Δ : ℝ) ^ (1 / ((Δ : ℝ) - 1)) :=
                    div_le_div_of_nonneg_left (by positivity) (by positivity) hΔpow
                _ = ((d : ℝ) / ((Δ : ℝ) * (d : ℝ) ^ (1 / (Δ : ℝ)))) ^ (1 / ((Δ : ℝ) - 1)) :=
                    hrpow_id.symm
                _ ≤ ((S.card : ℝ) / (p : ℝ)) ^ (1 / ((Δ : ℝ) - 1)) :=
                    Real.rpow_le_rpow (by positivity) hratio (by positivity)
            nlinarith
          refine ⟨L, [], by simp; omega, by rw [← h1poly, hLsum]; simp,
            fun f hf => (hLtp f hf).mono (by omega) ht_le_T, by simp⟩

end LemmaProd

end Papers.arxiv_1710_05481
