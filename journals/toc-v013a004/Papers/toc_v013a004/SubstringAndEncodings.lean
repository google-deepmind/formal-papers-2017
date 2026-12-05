module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cody D. Murray and R. Ryan Williams, "On the
   (Non) NP-Hardness of Computing Circuit Complexity", toc-v013a004, DOI:
   https://doi.org/10.4086/toc.2017.v013a004. Original paper copyright (c) the author(s), licensed
   under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.toc_v013a004.Defs
import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp
import CslibFrontier.Computability.Circuit.Boolean.Word
import CslibFrontier.Foundations.Data.BitString.BitVec
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Håstad's `AC0` Lower Bound and Substring Circuit Complexity (Section 2)

This module proves the two foundational circuit-complexity results from Section 2 of Murray and
Williams (2017):

* **Theorem 2.1** (Håstad): sharp and asymptotic depth-`k` `AC0` lower bounds for `PARITY`,
  recalled from `CslibFrontier.Computability.Circuit.Boolean.Hastad.Sharp`.
* **Lemma 2.3**: for every binary string `T` and every substring `S = (T.drop a).take m`,
  `stringCC S ≤ stringCC T + 19 * Nat.clog 2 T.length + 5`, proved directly via
  `Cslib.Circuits.Synthesis` and `CslibFrontier.Computability.Circuit.Boolean.Word`.
* **Lupanov upper bound**: for all sufficiently large `ℓ`, every `ℓ`-input Boolean function has
  circuit complexity at most `2 ^ ℓ` (used in Proposition 2.2 / A.1).

## Main results

* `Papers.«toc-v013a004».hastad_parity_lower_bound`: quantitative Håstad bound for `PARITY.slice`.
* `Papers.«toc-v013a004».not_frequently_subexp_ac0_parity`: `PARITY` cannot even be computed
  infinitely often by depth-`k` circuits of size `2 ^ (o(n ^ (1 / (k - 1))))`.
* `Papers.«toc-v013a004».theorem_2_1_hastad`: Theorem 2.1 (no eventually-valid subexponential
  depth-`k` circuit family computes `PARITY`).
* `Papers.«toc-v013a004».lemma_2_3_substring_complexity`: Lemma 2.3 (`CC(f_S) ≤ CC(f_T) +
  19 * Nat.clog 2 |T| + 5`).
* `Papers.«toc-v013a004».exists_lupanov_le_two_pow`: threshold `m₀ ≥ 2` above which
  `complexity interpretation (single f) ≤ 2 ^ ℓ`.
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter

/-! ### Theorem 2.1: Håstad's `AC0` lower bound for `PARITY` -/

/-- Quantitative Håstad lower bound for `PARITY.slice n` (Section 2, Theorem 2.1). -/
theorem hastad_parity_lower_bound {n d : ℕ} {C : Circuit Unbounded.signature n 1}
    (hC : C.Computes Unbounded.interpretation (single (PARITY.slice n)))
    (hd₂ : 2 ≤ d) (hd : C.depthWith Unbounded.andOrCost ≤ d) (hn : 34 ^ (d - 1) ≤ n) :
    (2 : ℝ) ^ ((n : ℝ) ^ (((d - 1 : ℕ) : ℝ)⁻¹) / 17) ≤ 2 * (C.size : ℝ) := by
  have hslice : PARITY.slice n = Cslib.parity n := by
    funext x
    exact congrFun (Language.slice_ofSlices Cslib.parity n) x
  rw [hslice] at hC
  exact Unbounded.two_rpow_le_two_mul_size_of_computes_parity hC hd₂ hd hn

/-- Stronger infinitely-often form of Theorem 2.1: for any constant `k ≥ 2` and any size bound
`s(n) = 2 ^ (o(n ^ (1 / (k - 1))))`, `PARITY` is not even infinitely often computable by
unbounded fan-in depth-`k` circuits of size `s(n)`. -/
theorem not_frequently_subexp_ac0_parity (k : ℕ) (hk : 2 ≤ k) (s : ℕ → ℕ)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (s n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ)⁻¹))) :
    ¬ (∃ᶠ n in atTop, ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (PARITY.slice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ k ∧ C.size ≤ s n) := by
  intro hfreq
  have hε := hs (1 / 34) (by norm_num)
  have hlarge : ∀ᶠ n in atTop, max (34 ^ (k - 1)) (68 ^ (k - 1)) ≤ n :=
    Filter.eventually_ge_atTop _
  have hcomb : ∀ᶠ n in atTop,
      max (34 ^ (k - 1)) (68 ^ (k - 1)) ≤ n ∧
      (s n : ℝ) ≤ (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ)⁻¹)) :=
    hlarge.and hε
  obtain ⟨n, ⟨⟨C, hC, hd, hsize⟩, ⟨hn, hsn⟩⟩⟩ := (hfreq.and_eventually hcomb).exists
  have hn34 : 34 ^ (k - 1) ≤ n := le_trans (le_max_left _ _) hn
  have hn68 : 68 ^ (k - 1) ≤ n := le_trans (le_max_right _ _) hn
  have hlow := hastad_parity_lower_bound hC hk hd hn34
  set e : ℝ := ((k - 1 : ℕ) : ℝ)⁻¹
  have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by
    have : 0 < k - 1 := by omega
    exact_mod_cast this
  have he_pos : 0 < e := inv_pos.mpr hk1_pos
  have h68_le : (68 : ℝ) ≤ (n : ℝ) ^ e := by
    have h68' : ((68 : ℝ) ^ (k - 1 : ℕ)) ≤ (n : ℝ) := by exact_mod_cast hn68
    have hpow : ((68 : ℝ) ^ ((k - 1 : ℕ) : ℝ)) ^ e ≤ (n : ℝ) ^ e := by
      rw [Real.rpow_natCast]
      exact Real.rpow_le_rpow (by positivity) h68' he_pos.le
    rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hk1_pos.ne', Real.rpow_one] at hpow
    exact hpow
  have h2_lt : (2 : ℝ) < (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ e) := by
    have hexp : (1 : ℝ) < (1 / 34 : ℝ) * (n : ℝ) ^ e := by linarith
    simpa [Real.rpow_one] using Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1 : ℝ) < 2) hexp
  have hC_le : (C.size : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsize
  have hprod : 2 * (C.size : ℝ) <
      (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ e) * (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ e) := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ e) := by positivity
    nlinarith
  have hadd : (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ e) * (2 : ℝ) ^ ((1 / 34 : ℝ) * (n : ℝ) ^ e) =
      (2 : ℝ) ^ ((n : ℝ) ^ e / 17) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  linarith

/-- **Theorem 2.1** (Håstad, Section 2): for every constant `k ≥ 2`, `PARITY` cannot be computed
by unbounded fan-in depth-`k` circuits of size `2 ^ (o(n ^ (1 / (k - 1))))`. -/
theorem theorem_2_1_hastad (k : ℕ) (hk : 2 ≤ k) (s : ℕ → ℕ)
    (hs : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      (s n : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ (((k - 1 : ℕ) : ℝ)⁻¹))) :
    ¬ (∀ᶠ n in atTop, ∃ C : Circuit Unbounded.signature n 1,
      C.Computes Unbounded.interpretation (single (PARITY.slice n)) ∧
      C.depthWith Unbounded.andOrCost ≤ k ∧ C.size ≤ s n) :=
  fun hev => not_frequently_subexp_ac0_parity k hk s hs hev.frequently

/-! ### Lemma 2.3: Circuit complexity of substrings -/

private theorem toNat_setWidth_equivBitVec {ℓ' ℓ : ℕ} (hle : ℓ' ≤ ℓ) (x : BitString ℓ') :
    ((BitString.equivBitVec x).setWidth ℓ).toNat = (BitString.equivFin ℓ' x).val := by
  rw [BitVec.toNat_setWidth, BitString.toNat_equivBitVec_eq_equivFin]
  have hlt : (BitString.equivFin ℓ' x).val < 2 ^ ℓ :=
    lt_of_lt_of_le (BitString.equivFin ℓ' x).isLt (Nat.pow_le_pow_right (by norm_num) hle)
  exact Nat.mod_eq_of_lt hlt

private def andTwoCircuit : Circuit signature (1 + 1) 1 :=
  Circuit.oneGate .and (fun i => if i.val = 0 then (0 : Fin (1 + 1)) else 1)

private theorem size_andTwoCircuit : andTwoCircuit.size = 1 := by
  simp [andTwoCircuit, Circuit.size_oneGate]

private theorem eval_andTwoCircuit (a b : Bool) :
    andTwoCircuit.eval interpretation (Fin.append (fun _ : Fin 1 => a) (fun _ : Fin 1 => b)) 0 =
      (a && b) := by
  simp [andTwoCircuit, Circuit.eval_oneGate, Boolean.interpretation]
  rfl

/-- **Lemma 2.3** (Section 2): for every binary string `T` and every contiguous substring
`S = (T.drop a).take m` (with `a + m ≤ T.length`), the De Morgan circuit complexity satisfies
`CC(f_S) ≤ CC(f_T) + 19 * Nat.clog 2 T.length + 5`. -/
theorem lemma_2_3_substring_complexity (T : List Bool) (a m : ℕ) (h : a + m ≤ T.length) :
    stringCC ((T.drop a).take m) ≤ stringCC T + 19 * Nat.clog 2 T.length + 5 := by
  set S := (T.drop a).take m
  set ℓ := Nat.clog 2 T.length
  set ℓ' := Nat.clog 2 S.length
  have hSlen : S.length = m := by
    simp only [S, List.length_take, List.length_drop]
    omega
  have hTle : T.length ≤ 2 ^ ℓ := Nat.le_pow_clog (by norm_num) T.length
  have hle_len : S.length ≤ T.length := by omega
  have hℓ'le : ℓ' ≤ ℓ := Nat.clog_mono_right 2 hle_len
  by_cases hm_eq : m = 2 ^ ℓ
  · have ha0 : a = 0 := by omega
    have hmT : m = T.length := by omega
    have hST : S = T := by simp [S, ha0, hmT]
    rw [hST]
    omega
  · have hm_lt : m < 2 ^ ℓ := by omega
    let xVec : BitString ℓ' → BitVec ℓ := fun x => (BitString.equivBitVec x).setWidth ℓ
    let aVec : BitVec ℓ := BitVec.ofNat ℓ a
    let mVec : BitVec ℓ := BitVec.ofNat ℓ m
    let ltM : BooleanFunction ℓ' := fun x => (xVec x).ult mVec
    let sumVec : BitString ℓ' → BitVec ℓ := fun x => xVec x + aVec
    -- Step 1: synthesize false constant (1 gate) so `wordWires xVec` is available.
    have hfalse : Synthesis interpretation (inputs ℓ') {fun _ : BitString ℓ' => false} 1 :=
      Synthesis.const false
    let s₁ : Set (BooleanFunction ℓ') := inputs ℓ' ∪ {fun _ => false}
    have hxVec : wordWires xVec ⊆ s₁ := by
      refine wordWires_setWidth_subset (value := BitString.equivBitVec) ?_ (Or.inr rfl)
      rintro _ ⟨i, rfl⟩
      dsimp only
      have hbit : (fun x : BitString ℓ' => (BitString.equivBitVec x).getLsbD i.val) =
          fun x => x i := by
        funext x; exact BitString.getLsbD_equivBitVec x i
      rw [hbit]
      exact Or.inl ⟨i, rfl⟩
    -- Step 2: synthesize constants `aVec` and `mVec` (`ℓ + ℓ` gates).
    have hconst_am : Synthesis interpretation s₁
        (wordWires (fun _ : BitString ℓ' => aVec) ∪ wordWires (fun _ : BitString ℓ' => mVec))
        (ℓ + ℓ) :=
      (Synthesis.word_const (s := s₁) aVec).union (Synthesis.word_const (s := s₁) mVec)
    let s₂ := s₁ ∪ (wordWires (fun _ : BitString ℓ' => aVec) ∪
      wordWires (fun _ : BitString ℓ' => mVec))
    -- Step 3: synthesize `ltM` (`5 * ℓ + 2` gates) and `sumVec` (`12 * ℓ + 1` gates).
    have hltM : Synthesis interpretation s₂ {ltM} (5 * ℓ + 2) :=
      Synthesis.word_ult (s := s₂) xVec (fun _ => mVec)
        (fun i => Or.inl (hxVec ⟨i, rfl⟩))
        (fun i => Or.inr (Or.inr ⟨i, rfl⟩))
    have hsum : Synthesis interpretation s₂ (wordWires sumVec) (12 * ℓ + 1) :=
      Synthesis.word_add (s := s₂) xVec (fun _ => aVec)
        (fun i => Or.inl (hxVec ⟨i, rfl⟩))
        (fun i => Or.inr (Or.inl ⟨i, rfl⟩))
    have hboth : Synthesis interpretation (inputs ℓ') ({ltM} ∪ wordWires sumVec)
        (19 * ℓ + 4) := by
      have h12 := hfalse.comp hconst_am
      have h34 := (hltM.union hsum).mono (s' := inputs ℓ' ∪ ({fun _ => false} ∪
        (wordWires (fun _ : BitString ℓ' => aVec) ∪ wordWires (fun _ : BitString ℓ' => mVec))))
        (by
          intro f hf
          rcases hf with (hf | hf) | hf
          · exact Or.inl hf
          · exact Or.inr (Or.inl hf)
          · exact Or.inr (Or.inr hf))
        Set.Subset.rfl le_rfl
      have hall := h12.trans h34
      exact hall.mono Set.Subset.rfl Set.Subset.rfl (by omega)
    -- Step 4: extract multi-output circuit `D : Circuit signature ℓ' (1 + ℓ)`.
    let outFns : Fin (1 + ℓ) → BooleanFunction ℓ' :=
      Fin.addCases (fun _ => ltM) (fun j => fun x => (sumVec x).getLsbD j.val)
    have hrange : Set.range outFns ⊆ {ltM} ∪ wordWires sumVec := by
      rintro _ ⟨idx, rfl⟩
      refine Fin.addCases (fun _ => ?_) (fun j => ?_) idx
      · exact Or.inl (by simp [outFns])
      · exact Or.inr ⟨j, by simp [outFns]⟩
    obtain ⟨D, hDcomp, hDsize⟩ :=
      (hboth.mono Set.Subset.rfl hrange le_rfl).exists_circuit_outputs
    -- Step 5: obtain minimal circuit `C_T` for `padFunction T` and wire `ltM && C_T(sumVec)`.
    obtain ⟨C_T, hCTcomp, hCTsize⟩ := complexity_le_iff.1 (le_refl (stringCC T))
    let E : Circuit signature (1 + ℓ) (1 + 1) :=
      (Circuit.wiring signature (fun _ : Fin 1 => (0 : Fin (1 + ℓ)))).append
        (C_T.mapInputs (Fin.natAdd 1))
    let F : Circuit signature ℓ' 1 := andTwoCircuit.comp (E.comp D)
    have hFsize : F.size ≤ stringCC T + 19 * ℓ + 5 := by
      have hEsize : E.size = C_T.size := by
        simp [E, Circuit.size_append, Circuit.size_wiring]
      simp only [F, Circuit.size_comp, size_andTwoCircuit, hEsize]
      omega
    have hFcomp : F.Computes interpretation (single (padFunction S)) := by
      refine Circuit.computes_single_iff.2 fun x => ?_
      have hDx : D.eval interpretation x =
          Fin.append (fun _ : Fin 1 => ltM x) (fun j : Fin ℓ => (sumVec x).getLsbD j.val) := by
        funext idx
        have h1 := congrFun (hDcomp x) idx
        rw [h1]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
        · simp [outFns, Fin.append_left]
        · simp [outFns, Fin.append_right]
      have hEx : E.eval interpretation (D.eval interpretation x) =
          Fin.append (fun _ : Fin 1 => ltM x)
            (fun _ : Fin 1 => padFunction T (fun j : Fin ℓ => (sumVec x).getLsbD j.val)) := by
        rw [hDx]
        funext idx
        simp only [E, Circuit.eval_append, Circuit.eval_wiring, Circuit.eval_mapInputs]
        refine Fin.addCases (fun j => ?_) (fun j => ?_) idx
        · have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          simp only [Fin.append_left]
          exact Fin.append_left (fun _ : Fin 1 => ltM x)
            (fun j : Fin ℓ => (sumVec x).getLsbD j.val) 0
        · have hj0 : j = 0 := Fin.eq_zero j
          subst hj0
          simp only [Fin.append_right]
          have hcomp_nat : Fin.append (fun _ : Fin 1 => ltM x)
              (fun j : Fin ℓ => (sumVec x).getLsbD j.val) ∘ Fin.natAdd 1 =
              fun j : Fin ℓ => (sumVec x).getLsbD j.val := by
            funext j; simp [Fin.append_right]
          rw [hcomp_nat, Circuit.computes_single_iff.1 hCTcomp]
      have hFx : F.eval interpretation x 0 =
          (ltM x && padFunction T (fun j : Fin ℓ => (sumVec x).getLsbD j.val)) := by
        simp only [F, Circuit.eval_comp, hEx]
        exact eval_andTwoCircuit _ _
      rw [hFx]
      set i := (BitString.equivFin ℓ' x).val
      have hxVec_toNat : (xVec x).toNat = i := toNat_setWidth_equivBitVec hℓ'le x
      have hlt_eq : ltM x = decide (i < m) := by
        simp only [ltM, BitVec.ult, hxVec_toNat, mVec, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt hm_lt]
      rw [hlt_eq]
      by_cases hi : i < m
      · simp only [hi, decide_true, Bool.true_and]
        have hai_lt : a + i < 2 ^ ℓ := by omega
        have ha_lt : a < 2 ^ ℓ := by omega
        have hsum_val : (BitString.equivFin ℓ (fun j : Fin ℓ => (sumVec x).getLsbD j.val)).val =
            i + a := by
          rw [← BitString.toNat_equivBitVec_eq_equivFin, BitString.equivBitVec_getLsbD]
          simp only [sumVec, BitVec.toNat_add, hxVec_toNat, aVec,
            BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha_lt]
          exact Nat.mod_eq_of_lt (by omega)
        simp only [padFunction_eval]
        rw [hsum_val]
        have hi_S : i < S.length := by omega
        have hai_T : a + i < T.length := by omega
        have hidx_S : (BitString.equivFin (Nat.clog 2 S.length) x).val = i := rfl
        rw [hidx_S]
        simp only [List.getD_eq_getElem?_getD, show i + a = a + i by omega,
          List.getElem?_eq_getElem hai_T, List.getElem?_eq_getElem hi_S, Option.getD_some]
        simp [S]
      · simp only [hi, decide_false, Bool.false_and]
        simp only [padFunction_eval]
        have hge_S : S.length ≤ i := by omega
        have hidx_S : (BitString.equivFin (Nat.clog 2 S.length) x).val = i := rfl
        rw [hidx_S]
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge_S]
    exact complexity_le_iff.2 ⟨F, hFcomp, hFsize⟩

/-! ### Lupanov upper bound for `MCSPBinary → MCSPUnary` -/

/-- By Lupanov's theorem, there exists a universal threshold `m₀ ≥ 2` such that every Boolean
function on `ℓ ≥ m₀` variables has De Morgan circuit complexity at most `2 ^ ℓ`. -/
theorem exists_lupanov_le_two_pow :
    ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ ℓ ≥ m₀, ∀ f : BooleanFunction ℓ,
      complexity interpretation (single f) ≤ 2 ^ ℓ := by
  obtain ⟨m, hm⟩ := Lupanov.complexity_le (1 / 2) (by norm_num)
  refine ⟨max m 2, le_max_right _ _, fun ℓ hℓ f => ?_⟩
  have h1 := hm ℓ (le_trans (le_max_left _ _) hℓ) f
  have hℓ2 : (2 : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hℓ
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ ℓ := by positivity
  have h2 : (1 + (1 / 2 : ℝ)) * (2 : ℝ) ^ ℓ / (ℓ : ℝ) ≤ (2 : ℝ) ^ ℓ := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hle_real : (complexity interpretation (single f) : ℝ) ≤ ((2 ^ ℓ : ℕ) : ℝ) := by
    simpa using h1.trans h2
  exact_mod_cast hle_real

end Papers.toc_v013a004
