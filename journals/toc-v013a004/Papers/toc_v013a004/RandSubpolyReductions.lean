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
public import Papers.toc_v013a004.DetSubpolyReductions
public import Papers.toc_v013a004.UniformZeroInsertion
import Papers.toc_v013a004.DepthThreeAndAjtai
import Papers.toc_v013a004.SubstringAndEncodings
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomized Subpolynomial-Time Non-Hardness of MCSP (Section 3.2)

This module proves **Claim 3.5** and **Theorem 1.5** of Murray and Williams (2017):

* `Papers.«toc-v013a004».claim_3_5_naturalize_rand_parity_reduction`: **Claim 3.5** (for every
  `0 < c < 1`, any `TIME(n ^ c)` randomized local reduction from `PARITY` to `MCSPUnary`
  naturalizes via Proposition 3.4 to fixed output length `L_n` and size parameter
  `k_n = Õ(n ^ (c / (1 - c)))` with error `p' < 1 / 2`).
* `Papers.«toc-v013a004».theorem_1_5_no_rand_subpoly_parity_reduction`: **Theorem 1.5** (for every
  `δ < 1 / 5`, there is no `TIME(n ^ δ)` randomized local reduction from `PARITY` to `MCSPUnary`).
-/

public section

namespace Papers.toc_v013a004

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter Finset

attribute [local instance] TimeReduction.finState TimeReduction.decState
  RandTimeReduction.finState RandTimeReduction.decState
  NaturalRandReduction.finState NaturalRandReduction.decState

/-! ### Part 3: Claim 3.5 and Theorem 1.5 -/

private theorem ncard_setOf_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop)
    [DecidablePred P] :
    {a : α | P a}.ncard = (Finset.univ.filter P).card := by
  have hcoe : ((Finset.univ.filter P : Finset α) : Set α) = {a : α | P a} := by
    ext a; simp
  rw [← hcoe, Set.ncard_coe_finset]

private theorem ncard_bitString_cast {a b : ℕ} (h : a = b) (P : List Bool → Prop) :
    {r : BitString a | P (List.ofFn r)}.ncard = {r : BitString b | P (List.ofFn r)}.ncard := by
  subst h; rfl

private theorem outLen_unifZeroInsert_eq {t : ℕ → ℕ} {L L' : Language Bool}
    (R : RandTimeReduction t L L') {n q : ℕ} (r₁ : BitString (R.randBits (n * 2 ^ q)))
    (r₂ : Fin (2 ^ q)) (x : List Bool) (hx : x.length = n)
    (havoid : ∀ a ∈
      (Finset.range (n * 2 ^ q)) ∩
        (R.machine.queries (listOracle (List.replicate (n * 2 ^ q) false))
            (List.ofFn r₁ ++ fixedBits (indexWidth R.polyExp (n * 2 ^ q))
              (R.outLen (List.replicate (n * 2 ^ q) false)))
            (R.timeConst * t (n * 2 ^ q) + R.timeConst) ∪
          if 0 < R.outLen (List.replicate (n * 2 ^ q) false) then
            R.machine.queries (listOracle (List.replicate (n * 2 ^ q) false))
              (List.ofFn r₁ ++ fixedBits (indexWidth R.polyExp (n * 2 ^ q))
                (R.outLen (List.replicate (n * 2 ^ q) false) - 1))
              (R.timeConst * t (n * 2 ^ q) + R.timeConst)
          else ∅),
      a % 2 ^ q ≠ r₂.val) :
    R.outLen (unifZeroInsert x q r₂.val) = R.outLen (List.replicate (n * 2 ^ q) false) := by
  let N := n * 2 ^ q
  let z₀ := List.replicate N false
  let L₀ := R.outLen z₀
  let w := indexWidth R.polyExp N
  let T := R.timeConst * t N + R.timeConst
  let x' := unifZeroInsert x q r₂.val
  have hx'len : x'.length = N := by simp [x', N, hx]
  have hz0len : z₀.length = N := List.length_replicate
  have hL0_lt : L₀ < 2 ^ w :=
    lt_of_le_of_lt (by simpa [hz0len] using R.outLen_le z₀) (le_two_pow_indexWidth R.polyExp_pos)
  have hagree_of : ∀ (aux : List Bool),
      (∀ a ∈ (Finset.range N) ∩ R.machine.queries (listOracle z₀) aux T, a % 2 ^ q ≠ r₂.val) →
      R.machine.run (listOracle x') aux T = R.machine.run (listOracle z₀) aux T := by
    intro aux hq
    refine (R.machine.runFrom_congr_of_queriesFrom T (R.machine.initCfg aux) fun a ha => ?_).1.symm
    by_cases hlt : a < N
    · have hne : a % 2 ^ q ≠ r₂.val := hq a (Finset.mem_inter.2 ⟨Finset.mem_range.2 hlt, ha⟩)
      have hdiv : a / 2 ^ q < x.length := by
        rw [hx]
        exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos q)).2 hlt
      simp only [listOracle_eq_getElem?, x', z₀, getElem?_unifZeroInsert x r₂.isLt,
        List.getElem?_eq_getElem hdiv, Option.map_some, hne, ↓reduceIte,
        List.getElem?_replicate, hlt]
    · have hdiv : x.length ≤ a / 2 ^ q := by
        rw [hx]
        exact (Nat.le_div_iff_mul_le (Nat.two_pow_pos q)).2 (Nat.le_of_not_lt hlt)
      simp only [listOracle_eq_getElem?, x', z₀, getElem?_unifZeroInsert x r₂.isLt,
        List.getElem?_eq_none hdiv, Option.map_none, List.getElem?_replicate, hlt, ↓reduceIte]
  have hrunL : R.machine.run (listOracle x') (List.ofFn r₁ ++ fixedBits w L₀) T =
      R.machine.run (listOracle z₀) (List.ofFn r₁ ++ fixedBits w L₀) T := by
    refine hagree_of _ fun a ha => havoid a (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1,
      Finset.mem_union_left _ (Finset.mem_inter.1 ha).2⟩)
  have hcast_ofFn : ∀ {a b : ℕ} (h : a = b) (v : BitString b),
      List.ofFn (fun i : Fin a => v (Fin.cast h i)) = List.ofFn v := by
    intro a b h; subst h; intro _; rfl
  have hspecL_z0 := R.halts_spec z₀ (fun i => r₁ (Fin.cast (congrArg R.randBits hz0len) i)) L₀
    (by simpa [hz0len] using hL0_lt)
  rw [hcast_ofFn, hz0len] at hspecL_z0
  change (if L₀ < L₀ then _ else _) at hspecL_z0
  simp only [lt_self_iff_false, ↓reduceIte] at hspecL_z0
  have hspecL_x' := R.halts_spec x' (fun i => r₁ (Fin.cast (congrArg R.randBits hx'len) i)) L₀
    (by simpa [hx'len] using hL0_lt)
  rw [hcast_ofFn, hx'len] at hspecL_x'
  have hle : R.outLen x' ≤ L₀ := by
    by_contra hgt
    have hlt : L₀ < R.outLen x' := by omega
    simp only [hlt, ↓reduceIte] at hspecL_x'
    obtain ⟨b, hb⟩ := hspecL_x'
    change R.machine.halt (R.machine.run (listOracle x') (List.ofFn r₁ ++ fixedBits w L₀) T).state =
      some (.bit b) at hb
    rw [hrunL] at hb
    change R.machine.halt (R.machine.run (listOracle z₀) (List.ofFn r₁ ++ fixedBits w L₀) T).state =
      some .oob at hspecL_z0
    rw [hspecL_z0] at hb
    cases hb
  rcases Nat.eq_zero_or_pos L₀ with h0 | hpos
  · change R.outLen x' = L₀; omega
  · have hrunP : R.machine.run (listOracle x') (List.ofFn r₁ ++ fixedBits w (L₀ - 1)) T =
        R.machine.run (listOracle z₀) (List.ofFn r₁ ++ fixedBits w (L₀ - 1)) T := by
      refine hagree_of _ fun a ha => havoid a (Finset.mem_inter.2 ⟨(Finset.mem_inter.1 ha).1,
        Finset.mem_union_right _ (by
          have hpos' : 0 < R.outLen (List.replicate (n * 2 ^ q) false) := hpos
          simp only [hpos', ↓reduceIte]
          exact (Finset.mem_inter.1 ha).2)⟩)
    have hPm_lt : L₀ - 1 < 2 ^ w := lt_of_lt_of_le (by omega) hL0_lt.le
    have hspecP_z0 := R.halts_spec z₀ (fun i => r₁ (Fin.cast (congrArg R.randBits hz0len) i))
      (L₀ - 1) (by simpa [hz0len] using hPm_lt)
    rw [hcast_ofFn, hz0len] at hspecP_z0
    change (if L₀ - 1 < L₀ then _ else _) at hspecP_z0
    simp only [show L₀ - 1 < L₀ by omega, ↓reduceIte] at hspecP_z0
    have hspecP_x' := R.halts_spec x' (fun i => r₁ (Fin.cast (congrArg R.randBits hx'len) i))
      (L₀ - 1) (by simpa [hx'len] using hPm_lt)
    rw [hcast_ofFn, hx'len] at hspecP_x'
    have hge : L₀ ≤ R.outLen x' := by
      by_contra hlt
      have hnot : ¬ (L₀ - 1 < R.outLen x') := by omega
      simp only [hnot, ↓reduceIte] at hspecP_x'
      obtain ⟨b, hb⟩ := hspecP_z0
      change R.machine.halt (R.machine.run (listOracle x')
        (List.ofFn r₁ ++ fixedBits w (L₀ - 1)) T).state = some .oob at hspecP_x'
      rw [hrunP] at hspecP_x'
      change R.machine.halt (R.machine.run (listOracle z₀)
        (List.ofFn r₁ ++ fixedBits w (L₀ - 1)) T).state = some (.bit b) at hb
      rw [hspecP_x'] at hb
      cases hb
    change R.outLen x' = L₀; omega

/-- **Claim 3.5**: for any `0 < c < 1` and any `TIME(n ^ c)` randomized local reduction `R` from
`PARITY` to `MCSPUnary`, uniform zero-insertion (Proposition 3.4) yields a natural randomized
reduction with fixed output length `L_n`, running time `Õ(n ^ (c / (1 - c)))`, fixed threshold
`k_n = unaryThreshold L_n ≤ Õ(n ^ (c / (1 - c)))`, and error probability `p' < 1 / 2`. -/
theorem claim_3_5_naturalize_rand_parity_reduction {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1)
    (R : RandTimeReduction (fun n => ⌊(n : ℝ) ^ c⌋₊) PARITY MCSPUnary) :
    ∃ (M C_k : ℕ) (p' : ℝ), 1 ≤ M ∧ 0 ≤ p' ∧ p' < 1 / 2 ∧
      ∀ n : ℕ, 1 ≤ n →
        let q := Nat.clog 2 (M * Nat.ceil ((n : ℝ) ^ (c / (1 - c))) + 1)
        let N := n * 2 ^ q
        let T := R.timeConst * ⌊(N : ℝ) ^ c⌋₊ + R.timeConst
        let w := indexWidth R.polyExp N
        let L := R.outLen (List.replicate N false)
        T ≤ (2 * R.timeConst + 1) * (4 * M + 4) * (Nat.ceil ((n : ℝ) ^ (c / (1 - c))) + 1) ∧
        2 ≤ L ∧ L ≤ N ^ R.polyExp + R.polyExp ∧
        unaryThreshold L ≤
          C_k * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) + 19 * w + 5 ∧
        (∀ x : List Bool, x.length = n → x ∈ PARITY →
          (1 - p') * (Fintype.card (BitString (R.randBits N) × Fin (2 ^ q)) : ℝ) ≤
            ({p : BitString (R.randBits N) × Fin (2 ^ q) |
              R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
                w T L ∈ MCSPUnary}.ncard : ℝ)) ∧
        (∀ x : List Bool, x.length = n → x ∉ PARITY →
          ({p : BitString (R.randBits N) × Fin (2 ^ q) |
            R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
              w T L ∈ MCSPUnary}.ncard : ℝ) ≤
            p' * (Fintype.card (BitString (R.randBits N) × Fin (2 ^ q)) : ℝ)) := by
  classical
  obtain ⟨C_M, hCC⟩ := stringCC_outputWord_prefix_le R.machine
  set gap : ℝ := (1 / 2 - R.errProb) / 2
  have hgap : 0 < gap := by dsimp only [gap]; linarith [R.errProb_lt]
  set p' : ℝ := R.errProb + gap
  have hp'0 : 0 ≤ p' := by dsimp only [p', gap]; linarith [R.errProb_nonneg, R.errProb_lt]
  have hp'lt : p' < 1 / 2 := by dsimp only [p', gap]; linarith [R.errProb_lt]
  have h1c : 0 < 1 - c := by linarith
  set α : ℝ := c / (1 - c)
  have hα : 0 < α := div_pos hc0 h1c
  -- Choose `M ≥ 1` so `2 * (2 * R.timeConst + 1) / M ^ (1 - c) ≤ gap`
  have htendM : Tendsto (fun m : ℕ => (m : ℝ) ^ (1 - c)) atTop atTop :=
    (tendsto_rpow_atTop h1c).comp tendsto_natCast_atTop_atTop
  obtain ⟨M, hM1, hM_pow⟩ :=
    (Filter.eventually_ge_atTop 1 |>.and
      (htendM.eventually (eventually_ge_atTop ((2 * (2 * (R.timeConst : ℝ) + 1)) / gap)))).exists
  refine ⟨M, C_M, p', hM1, hp'0, hp'lt, fun n hn => ?_⟩
  intro q N T w L
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hnα_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1 hα.le
  have hq_pos : 1 ≤ q := by
    have harg : 2 ≤ M * Nat.ceil ((n : ℝ) ^ α) + 1 := by
      have hceil : 1 ≤ Nat.ceil ((n : ℝ) ^ α) :=
        Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
      nlinarith
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans (Nat.clog_mono_right 2 harg)
  have h2q_ge_nat : M * Nat.ceil ((n : ℝ) ^ α) + 1 ≤ 2 ^ q := Nat.le_pow_clog (by norm_num) _
  have h2q_ge : (M : ℝ) * (n : ℝ) ^ α ≤ (2 ^ q : ℝ) := by
    have h1 : (M : ℝ) * (n : ℝ) ^ α ≤ (M : ℝ) * (Nat.ceil ((n : ℝ) ^ α) : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg M)
    have h2 : (M : ℝ) * (Nat.ceil ((n : ℝ) ^ α) : ℝ) ≤ ((2 ^ q : ℕ) : ℝ) := by
      exact_mod_cast (show M * Nat.ceil ((n : ℝ) ^ α) ≤ 2 ^ q by omega)
    simpa using h1.trans h2
  have h2q_le_nat : 2 ^ q ≤ 2 * (M * Nat.ceil ((n : ℝ) ^ α) + 1) := by
    have hlt : 2 ^ (q - 1) < M * Nat.ceil ((n : ℝ) ^ α) + 1 := by
      by_contra hge
      have hle : q ≤ q - 1 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_not_lt hge)
      omega
    have hmul : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq_pos]
    omega
  -- Upper bound `T ≤ (2 * R.timeConst + 1) * (4 * M + 4) * (⌈n ^ α⌉₊ + 1)`
  have hN_pos : 1 ≤ N := by
    have : 1 ≤ 2 ^ q := Nat.one_le_two_pow
    dsimp only [N]; nlinarith
  have hT_le_real : (T : ℝ) ≤ (2 * (R.timeConst : ℝ) + 1) * (N : ℝ) ^ c := by
    have hfl : (⌊(N : ℝ) ^ c⌋₊ : ℝ) ≤ (N : ℝ) ^ c :=
      Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) c)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) ^ c := Real.one_le_rpow (by exact_mod_cast hN_pos) hc0.le
    have hrc : (0 : ℝ) ≤ (R.timeConst : ℝ) := Nat.cast_nonneg _
    dsimp only [T]; push_cast; nlinarith
  have hT_bound : T ≤ (2 * R.timeConst + 1) * (4 * M + 4) * (Nat.ceil ((n : ℝ) ^ α) + 1) := by
    have h2q_le_r : (2 ^ q : ℝ) ≤ (4 * (M : ℝ) + 4) * (n : ℝ) ^ α := by
      have hceil_lt : (Nat.ceil ((n : ℝ) ^ α) : ℝ) < (n : ℝ) ^ α + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hnat_r : ((2 ^ q : ℕ) : ℝ) ≤ ((2 * (M * Nat.ceil ((n : ℝ) ^ α) + 1) : ℕ) : ℝ) := by
        exact_mod_cast h2q_le_nat
      push_cast at hnat_r
      nlinarith
    have hN_le_r : (N : ℝ) ≤ (4 * (M : ℝ) + 4) * (n : ℝ) ^ (1 / (1 - c)) := by
      have hadd : (1 : ℝ) + α = 1 / (1 - c) := by
        dsimp only [α]; field_simp [h1c.ne']; ring
      have hN_eq : (N : ℝ) = (n : ℝ) * (2 ^ q : ℝ) := by simp [N]
      rw [hN_eq]
      calc (n : ℝ) * (2 ^ q : ℝ)
          ≤ (n : ℝ) * ((4 * (M : ℝ) + 4) * (n : ℝ) ^ α) := by gcongr
        _ = (4 * (M : ℝ) + 4) * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ α) := by rw [Real.rpow_one]; ring
        _ = (4 * (M : ℝ) + 4) * (n : ℝ) ^ (1 / (1 - c)) := by rw [← Real.rpow_add hn_pos, hadd]
    have hNc_le : (N : ℝ) ^ c ≤ (4 * (M : ℝ) + 4) * (n : ℝ) ^ α := by
      have h1 : (N : ℝ) ^ c ≤ ((4 * (M : ℝ) + 4) * (n : ℝ) ^ (1 / (1 - c))) ^ c :=
        Real.rpow_le_rpow (Nat.cast_nonneg N) hN_le_r hc0.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le] at h1
      have hexp : 1 / (1 - c) * c = α := by dsimp only [α]; ring
      rw [hexp] at h1
      have hC_le : (4 * (M : ℝ) + 4) ^ c ≤ 4 * (M : ℝ) + 4 := by
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le
            (show (1 : ℝ) ≤ 4 * (M : ℝ) + 4 by linarith [Nat.cast_nonneg (α := ℝ) M]) hc1.le
      exact h1.trans (mul_le_mul_of_nonneg_right hC_le (by positivity))
    have hTr : (T : ℝ) ≤
      (((2 * R.timeConst + 1) * (4 * M + 4) * (Nat.ceil ((n : ℝ) ^ α) + 1) : ℕ) : ℝ) := by
      push_cast
      have hceil_ge : (n : ℝ) ^ α ≤ (Nat.ceil ((n : ℝ) ^ α) : ℝ) + 1 := by
        linarith [Nat.le_ceil ((n : ℝ) ^ α)]
      calc (T : ℝ) ≤ (2 * (R.timeConst : ℝ) + 1) * (N : ℝ) ^ c := hT_le_real
        _ ≤ (2 * (R.timeConst : ℝ) + 1) * ((4 * (M : ℝ) + 4) * (n : ℝ) ^ α) := by gcongr
        _ ≤ (2 * (R.timeConst : ℝ) + 1) *
              ((4 * (M : ℝ) + 4) * ((Nat.ceil ((n : ℝ) ^ α) : ℝ) + 1)) := by gcongr
        _ = (2 * (R.timeConst : ℝ) + 1) * (4 * (M : ℝ) + 4) *
              ((Nat.ceil ((n : ℝ) ^ α) : ℝ) + 1) := by ring
    exact_mod_cast hTr
  -- Union bound ratio: `2 * T ≤ gap * 2 ^ q`
  have h2T_gap : (2 * T : ℝ) ≤ gap * (2 ^ q : ℝ) := by
    have h2q_pow : (M : ℝ) ^ (1 - c) * (n : ℝ) ^ c ≤ (2 ^ q : ℝ) ^ (1 - c) := by
      have h1 := Real.rpow_le_rpow (by positivity) h2q_ge h1c.le
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn_pos.le] at h1
      have hmul : α * (1 - c) = c := div_mul_cancel₀ c h1c.ne'
      rwa [hmul] at h1
    have hNc_eq : (N : ℝ) ^ c = (n : ℝ) ^ c * (2 ^ q : ℝ) ^ c := by
      have hN_eq : (N : ℝ) = (n : ℝ) * (2 ^ q : ℝ) := by simp [N]
      rw [hN_eq, Real.mul_rpow hn_pos.le (by positivity)]
    have h2q_split : (2 ^ q : ℝ) ^ (1 - c) * (2 ^ q : ℝ) ^ c = (2 ^ q : ℝ) := by
      rw [← Real.rpow_add (by positivity), sub_add_cancel, Real.rpow_one]
    have hM_mul : 2 * (2 * (R.timeConst : ℝ) + 1) ≤ gap * (M : ℝ) ^ (1 - c) := by
      rw [div_le_iff₀ hgap] at hM_pow
      linarith
    calc (2 * T : ℝ)
        ≤ 2 * ((2 * (R.timeConst : ℝ) + 1) * (N : ℝ) ^ c) := by linarith
      _ = (2 * (2 * (R.timeConst : ℝ) + 1)) * (n : ℝ) ^ c * (2 ^ q : ℝ) ^ c := by
            rw [hNc_eq]; ring
      _ ≤ (gap * (M : ℝ) ^ (1 - c)) * (n : ℝ) ^ c * (2 ^ q : ℝ) ^ c := by gcongr
      _ = gap * ((M : ℝ) ^ (1 - c) * (n : ℝ) ^ c) * (2 ^ q : ℝ) ^ c := by ring
      _ ≤ gap * (2 ^ q : ℝ) ^ (1 - c) * (2 ^ q : ℝ) ^ c := by gcongr
      _ = gap * ((2 ^ q : ℝ) ^ (1 - c) * (2 ^ q : ℝ) ^ c) := by ring
      _ = gap * (2 ^ q : ℝ) := by rw [h2q_split]
  -- Core counting lemma for any `x` of length `n`
  set R₁ := BitString (R.randBits N)
  set R₂ := Fin (2 ^ q)
  set z₀ := List.replicate N false
  let Qfn (r₁ : R₁) : Finset ℕ :=
    (Finset.range N) ∩
      (R.machine.queries (listOracle z₀) (List.ofFn r₁ ++ fixedBits w L) T ∪
        if 0 < L then R.machine.queries (listOracle z₀) (List.ofFn r₁ ++ fixedBits w (L - 1)) T
        else ∅)
  let Good (p : R₁ × R₂) : Prop := ∀ a ∈ Qfn p.1, a % 2 ^ q ≠ p.2.val
  have hBad_card : (#{p : R₁ × R₂ | ¬ Good p} : ℝ) ≤ gap * (Fintype.card (R₁ × R₂) : ℝ) := by
    have hQ_le : ∀ r₁ : R₁, (Qfn r₁).card ≤ 2 * T := fun r₁ => by
      calc (Qfn r₁).card
          ≤ (R.machine.queries (listOracle z₀) (List.ofFn r₁ ++ fixedBits w L) T ∪
              if 0 < L then
                R.machine.queries (listOracle z₀) (List.ofFn r₁ ++ fixedBits w (L - 1)) T
              else ∅).card := Finset.card_le_card Finset.inter_subset_right
        _ ≤ T + T := (Finset.card_union_le _ _).trans (Nat.add_le_add
              (R.machine.card_queries_le _ _ _)
              (by by_cases h : 0 < L <;> simp [h, R.machine.card_queries_le]))
        _ = 2 * T := by omega
    have hnat : #{p : R₁ × R₂ | ¬ Good p} ≤ Fintype.card R₁ * (2 * T) := by
      have hsum_eq : #{p : R₁ × R₂ | ¬ Good p} =
          ∑ r₁ : R₁, #{r₂ : R₂ | ¬ Good (r₁, r₂)} := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun r₁ _ => ?_
        rw [Finset.card_filter]
      rw [hsum_eq]
      calc ∑ r₁ : R₁, #{r₂ : R₂ | ¬ Good (r₁, r₂)}
          ≤ ∑ r₁ : R₁, (Qfn r₁).card := by
            refine Finset.sum_le_sum fun r₁ _ => ?_
            have hsub : (univ.filter fun r₂ : R₂ => ¬ Good (r₁, r₂)) ⊆
                (Qfn r₁).image (fun a => ⟨a % 2 ^ q, Nat.mod_lt a (Nat.two_pow_pos q)⟩) := by
              intro r₂ hr₂
              simp only [mem_filter, mem_univ, true_and, Good, not_forall, not_not] at hr₂
              obtain ⟨a, ha, hmod⟩ := hr₂
              exact Finset.mem_image.2 ⟨a, ha, Fin.ext hmod⟩
            exact (Finset.card_le_card hsub).trans Finset.card_image_le
        _ ≤ ∑ _r₁ : R₁, (2 * T) := Finset.sum_le_sum fun r₁ _ => hQ_le r₁
        _ = Fintype.card R₁ * (2 * T) := by simp
    have hnat_r : (#{p : R₁ × R₂ | ¬ Good p} : ℝ) ≤ (Fintype.card R₁ : ℝ) * (2 * T : ℝ) := by
      exact_mod_cast hnat
    have hcard_prod : (Fintype.card (R₁ × R₂) : ℝ) = (Fintype.card R₁ : ℝ) * (2 ^ q : ℝ) := by
      simp [R₂, Fintype.card_prod]
    rw [hcard_prod]
    calc (#{p : R₁ × R₂ | ¬ Good p} : ℝ)
        ≤ (Fintype.card R₁ : ℝ) * (2 * T : ℝ) := hnat_r
      _ ≤ (Fintype.card R₁ : ℝ) * (gap * (2 ^ q : ℝ)) := by gcongr
      _ = gap * ((Fintype.card R₁ : ℝ) * (2 ^ q : ℝ)) := by ring
  have hcomplete : ∀ x : List Bool, x.length = n → x ∈ PARITY →
      (1 - p') * (Fintype.card (R₁ × R₂) : ℝ) ≤
        (#{p : R₁ × R₂ |
          R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
            w T L ∈ MCSPUnary} : ℝ) := by
    intro x hxn hxpar
    let E_nat := univ.filter fun p : R₁ × R₂ =>
      R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
        w T L ∈ MCSPUnary
    let E_orig := univ.filter fun p : R₁ × R₂ =>
      R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
        w T (R.outLen (unifZeroInsert x q p.2.val)) ∈ MCSPUnary
    have hsub : E_orig ⊆ E_nat ∪ univ.filter (fun p : R₁ × R₂ => ¬ Good p) := by
      intro p hp
      by_cases hg : Good p
      · refine Finset.mem_union_left _ ?_
        have hout := outLen_unifZeroInsert_eq R p.1 p.2 x hxn hg
        simp only [E_orig, E_nat, mem_filter, mem_univ, true_and] at hp ⊢
        rwa [hout] at hp
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_univ _, hg⟩)
    have hcard_le : (E_orig.card : ℝ) ≤ (E_nat.card : ℝ) + (#{p : R₁ × R₂ | ¬ Good p} : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hE_orig_ge : (1 - R.errProb) * (Fintype.card (R₁ × R₂) : ℝ) ≤ (E_orig.card : ℝ) := by
      have hsum : (E_orig.card : ℝ) = ∑ r₂ : R₂,
          (#{r₁ : R₁ | R.machine.outputWord (listOracle (unifZeroInsert x q r₂.val))
            (List.ofFn r₁) w T (R.outLen (unifZeroInsert x q r₂.val)) ∈ MCSPUnary} : ℝ) := by
        have hnat : E_orig.card = ∑ r₂ : R₂,
            #{r₁ : R₁ | R.machine.outputWord (listOracle (unifZeroInsert x q r₂.val))
              (List.ofFn r₁) w T (R.outLen (unifZeroInsert x q r₂.val)) ∈ MCSPUnary} := by
          simp only [E_orig, Finset.card_filter, Fintype.sum_prod_type_right]
        exact_mod_cast hnat
      rw [hsum]
      have heach : ∀ r₂ : R₂, (1 - R.errProb) * (2 : ℝ) ^ R.randBits N ≤
          (#{r₁ : R₁ | R.machine.outputWord (listOracle (unifZeroInsert x q r₂.val))
            (List.ofFn r₁) w T (R.outLen (unifZeroInsert x q r₂.val)) ∈ MCSPUnary} : ℝ) := by
        intro r₂
        have hx'len : (unifZeroInsert x q r₂.val).length = N := by simp [N, hxn]
        have hx'par : unifZeroInsert x q r₂.val ∈ PARITY :=
          (unifZeroInsert_mem_PARITY_iff x r₂.isLt).2 hxpar
        have hcomp := R.complete (unifZeroInsert x q r₂.val) hx'par
        have hw' : indexWidth R.polyExp (unifZeroInsert x q r₂.val).length = w := by
          dsimp only [w]; rw [hx'len]
        have hT' : R.timeConst * ⌊((unifZeroInsert x q r₂.val).length : ℝ) ^ c⌋₊ + R.timeConst =
            T := by dsimp only [T]; rw [hx'len]
        have hrb' : R.randBits (unifZeroInsert x q r₂.val).length = R.randBits N :=
          congrArg R.randBits hx'len
        rw [hw', hT', hrb', ncard_setOf_eq_card_filter] at hcomp
        exact hcomp
      have htot := Finset.sum_le_sum (s := (univ : Finset R₂)) fun r₂ _ => heach r₂
      have hcard_prod : (Fintype.card (R₁ × R₂) : ℝ) = (2 ^ q : ℝ) * (2 : ℝ) ^ R.randBits N := by
        simp [R₁, R₂, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm]
      rw [hcard_prod]
      simpa [R₂, mul_assoc, mul_left_comm, mul_comm] using htot
    change (1 - p') * (Fintype.card (R₁ × R₂) : ℝ) ≤ (E_nat.card : ℝ)
    dsimp only [p']
    linarith
  have hsound : ∀ x : List Bool, x.length = n → x ∉ PARITY →
      (#{p : R₁ × R₂ |
        R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
          w T L ∈ MCSPUnary} : ℝ) ≤ p' * (Fintype.card (R₁ × R₂) : ℝ) := by
    intro x hxn hxnot
    let E_nat := univ.filter fun p : R₁ × R₂ =>
      R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
        w T L ∈ MCSPUnary
    let E_orig := univ.filter fun p : R₁ × R₂ =>
      R.machine.outputWord (listOracle (unifZeroInsert x q p.2.val)) (List.ofFn p.1)
        w T (R.outLen (unifZeroInsert x q p.2.val)) ∈ MCSPUnary
    have hsub : E_nat ⊆ E_orig ∪ univ.filter (fun p : R₁ × R₂ => ¬ Good p) := by
      intro p hp
      by_cases hg : Good p
      · refine Finset.mem_union_left _ ?_
        have hout := outLen_unifZeroInsert_eq R p.1 p.2 x hxn hg
        simp only [E_orig, E_nat, mem_filter, mem_univ, true_and] at hp ⊢
        rwa [hout]
      · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨mem_univ _, hg⟩)
    have hcard_le : (E_nat.card : ℝ) ≤ (E_orig.card : ℝ) + (#{p : R₁ × R₂ | ¬ Good p} : ℝ) := by
      exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have hE_orig_le : (E_orig.card : ℝ) ≤ R.errProb * (Fintype.card (R₁ × R₂) : ℝ) := by
      have hsum : (E_orig.card : ℝ) = ∑ r₂ : R₂,
          (#{r₁ : R₁ | R.machine.outputWord (listOracle (unifZeroInsert x q r₂.val))
            (List.ofFn r₁) w T (R.outLen (unifZeroInsert x q r₂.val)) ∈ MCSPUnary} : ℝ) := by
        have hnat : E_orig.card = ∑ r₂ : R₂,
            #{r₁ : R₁ | R.machine.outputWord (listOracle (unifZeroInsert x q r₂.val))
              (List.ofFn r₁) w T (R.outLen (unifZeroInsert x q r₂.val)) ∈ MCSPUnary} := by
          simp only [E_orig, Finset.card_filter, Fintype.sum_prod_type_right]
        exact_mod_cast hnat
      rw [hsum]
      have heach : ∀ r₂ : R₂,
          (#{r₁ : R₁ | R.machine.outputWord (listOracle (unifZeroInsert x q r₂.val))
            (List.ofFn r₁) w T (R.outLen (unifZeroInsert x q r₂.val)) ∈ MCSPUnary} : ℝ) ≤
          R.errProb * (2 : ℝ) ^ R.randBits N := by
        intro r₂
        have hx'len : (unifZeroInsert x q r₂.val).length = N := by simp [N, hxn]
        have hx'not : unifZeroInsert x q r₂.val ∉ PARITY :=
          fun h => hxnot ((unifZeroInsert_mem_PARITY_iff x r₂.isLt).1 h)
        have hsnd := R.sound (unifZeroInsert x q r₂.val) hx'not
        have hw' : indexWidth R.polyExp (unifZeroInsert x q r₂.val).length = w := by
          dsimp only [w]; rw [hx'len]
        have hT' : R.timeConst * ⌊((unifZeroInsert x q r₂.val).length : ℝ) ^ c⌋₊ + R.timeConst =
            T := by dsimp only [T]; rw [hx'len]
        have hrb' : R.randBits (unifZeroInsert x q r₂.val).length = R.randBits N :=
          congrArg R.randBits hx'len
        rw [hw', hT', hrb', ncard_setOf_eq_card_filter] at hsnd
        exact hsnd
      have htot := Finset.sum_le_sum (s := (univ : Finset R₂)) fun r₂ _ => heach r₂
      have hcard_prod : (Fintype.card (R₁ × R₂) : ℝ) = (2 ^ q : ℝ) * (2 : ℝ) ^ R.randBits N := by
        simp [R₁, R₂, Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, mul_comm]
      rw [hcard_prod]
      simpa [R₂, mul_assoc, mul_left_comm, mul_comm] using htot
    change (E_nat.card : ℝ) ≤ p' * (Fintype.card (R₁ × R₂) : ℝ)
    dsimp only [p']
    linarith
  have hL_le : L ≤ N ^ R.polyExp + R.polyExp := by simpa [z₀] using R.outLen_le z₀
  have hcard_pos : (0 : ℝ) < (Fintype.card (R₁ × R₂) : ℝ) := by
    have : Nonempty (R₁ × R₂) := ⟨(fun _ => false, ⟨0, Nat.two_pow_pos q⟩)⟩
    exact_mod_cast Fintype.card_pos (α := R₁ × R₂)
  have hL2 : 2 ≤ L := by
    obtain ⟨x₁, hx₁len, hx₁par⟩ := exists_mem_PARITY hn
    have hge := hcomplete x₁ hx₁len hx₁par
    have hpos_card : 0 < #{p : R₁ × R₂ |
        R.machine.outputWord (listOracle (unifZeroInsert x₁ q p.2.val)) (List.ofFn p.1)
          w T L ∈ MCSPUnary} := by
      have : (0 : ℝ) < (#{p : R₁ × R₂ |
          R.machine.outputWord (listOracle (unifZeroInsert x₁ q p.2.val)) (List.ofFn p.1)
            w T L ∈ MCSPUnary} : ℝ) := lt_of_lt_of_le (by nlinarith) hge
      exact_mod_cast this
    obtain ⟨p, hp⟩ := Finset.card_pos.1 hpos_card
    have hmem := (Finset.mem_filter.1 hp).2
    simpa [mem_MCSPUnary_iff] using hmem.1
  have hk_bound : unaryThreshold L ≤
      C_M * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) + 19 * w + 5 := by
    have hsnd0 := hsound (List.replicate n false) (List.length_replicate)
      (replicate_false_notMem_PARITY n)
    have hlt_all : #{p : R₁ × R₂ |
        R.machine.outputWord (listOracle (unifZeroInsert (List.replicate n false) q p.2.val))
          (List.ofFn p.1) w T L ∈ MCSPUnary} < Fintype.card (R₁ × R₂) := by
      have : (#{p : R₁ × R₂ |
          R.machine.outputWord (listOracle (unifZeroInsert (List.replicate n false) q p.2.val))
            (List.ofFn p.1) w T L ∈ MCSPUnary} : ℝ) < (Fintype.card (R₁ × R₂) : ℝ) := by
        nlinarith
      exact_mod_cast this
    have hex_no : ∃ r₁ : R₁, R.machine.outputWord (listOracle z₀) (List.ofFn r₁) w T L ∉
        MCSPUnary := by
      by_contra hall; push Not at hall
      have heq : (univ.filter fun p : R₁ × R₂ =>
          R.machine.outputWord (listOracle (unifZeroInsert (List.replicate n false) q p.2.val))
            (List.ofFn p.1) w T L ∈ MCSPUnary) = univ := by
        ext p; simp [unifZeroInsert_replicate_false, z₀, N, hall p.1]
      rw [heq, Finset.card_univ] at hlt_all
      exact lt_irrefl _ hlt_all
    obtain ⟨r₁_star, hr₁_star⟩ := hex_no
    have hcc_gt : unaryThreshold L <
        stringCC ((R.machine.outputWord (listOracle z₀) (List.ofFn r₁_star) w T L).take
          (prefixPow2 L)) := by
      by_contra hle; push Not at hle
      exact hr₁_star ⟨by simpa using hL2, by simpa [unaryThreshold_eq] using hle⟩
    have hLw : L ≤ 2 ^ w := (lt_of_le_of_lt hL_le (le_two_pow_indexWidth R.polyExp_pos)).le
    have hpf := hCC N T w L (prefixPow2 L) (List.ofFn r₁_star) hLw (prefixPow2_lt hL2).le
    dsimp only [z₀] at hcc_gt
    omega
  refine ⟨hT_bound, hL2, hL_le, hk_bound, ?_, ?_⟩
  · intro x hxn hxpar
    rw [ncard_setOf_eq_card_filter]
    exact hcomplete x hxn hxpar
  · intro x hxn hxnot
    rw [ncard_setOf_eq_card_filter]
    exact hsound x hxn hxnot

private theorem exponent_bound_rand (C_k pExp K_T K_N k₀ C_p n N F_n k T w ℓ S₃ : ℕ)
    (hn2 : 2 ≤ n) (hFn1 : 1 ≤ F_n) (hFn_lin : F_n ≤ n + 2)
    (hT_le : T ≤ K_T * F_n) (hN_le : N + 2 ≤ K_N * (n + 2) ^ 2)
    (hw_eq : w = 2 * pExp * Nat.clog 2 (N + 2)) (hℓ_le : ℓ ≤ w)
    (hk_bd : k ≤ C_k * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) + 19 * w + 5)
    (hS3_le : S₃ ≤ 2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T +
      Nat.clog 2 (n + 2) + 3)) :
    let C_clN := Nat.clog 2 K_N + 4
    let C_clT := Nat.clog 2 (2 * K_T + 2) + 2
    let A_k := C_k * (K_T + 1) * (C_clT + C_clN + 2) + 38 * pExp * C_clN + 6
    let C_logk := Nat.clog 2 (2 * pExp * C_clN + 4 * A_k + 4) + 4
    let A_E := 3 * (A_k + 1) * (C_logk + 3) + 2 * pExp * C_clN + K_T + (k₀ + 4) + 2
    let B_E := Nat.clog 2 (C_p + 1) + Nat.clog 2 (k₀ + 1) + 6 * C_logk + 25
    1 + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
        (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)) + n ≤
      2 ^ (A_E * F_n * (Nat.clog 2 (n + 2) + 1) ^ 2 + B_E) := by
  intro C_clN C_clT A_k C_logk A_E B_E
  set cl := Nat.clog 2 (n + 2) + 1
  have hcl_ge1 : 1 ≤ cl := by omega
  have hFncl1 : 1 ≤ F_n * cl := Nat.mul_le_mul hFn1 hcl_ge1
  have hcl_sq : Nat.clog 2 ((n + 2) ^ 2) ≤ 2 * Nat.clog 2 (n + 2) := by
    rw [sq]; have := clog_two_mul_le (n + 2) (n + 2); omega
  have hclogN : Nat.clog 2 (N + 2) ≤ C_clN * cl := by
    have h1 : Nat.clog 2 (N + 2) ≤ Nat.clog 2 K_N + 2 * Nat.clog 2 (n + 2) :=
      (Nat.clog_mono_right 2 hN_le).trans
        ((clog_two_mul_le K_N _).trans (Nat.add_le_add_left hcl_sq _))
    calc Nat.clog 2 (N + 2) ≤ Nat.clog 2 K_N * 1 + 4 * cl := by dsimp only [cl]; omega
      _ ≤ Nat.clog 2 K_N * cl + 4 * cl := Nat.add_le_add_right (Nat.mul_le_mul_left _ hcl_ge1) _
      _ = C_clN * cl := by dsimp only [C_clN]; ring
  have hw_le : w ≤ 2 * pExp * C_clN * cl := by
    rw [hw_eq]
    calc 2 * pExp * Nat.clog 2 (N + 2)
        ≤ 2 * pExp * (C_clN * cl) := Nat.mul_le_mul_left _ hclogN
      _ = 2 * pExp * C_clN * cl := by ring
  have hclogT : Nat.clog 2 (T + 2) ≤ C_clT * cl := by
    have hlin : T + 2 ≤ (2 * K_T + 2) * (n + 2) := by
      calc T + 2 ≤ K_T * (n + 2) + 2 :=
        Nat.add_le_add_right (hT_le.trans (Nat.mul_le_mul_left K_T hFn_lin)) 2
        _ ≤ K_T * (n + 2) + 2 * (n + 2) := Nat.add_le_add_left (by omega) _
        _ ≤ (2 * K_T + 2) * (n + 2) := by
            have : K_T * (n + 2) + 2 * (n + 2) = (K_T + 2) * (n + 2) := by ring
            rw [this]; exact Nat.mul_le_mul_right _ (by omega)
    have h1 : Nat.clog 2 (T + 2) ≤ Nat.clog 2 (2 * K_T + 2) + Nat.clog 2 (n + 2) :=
      (Nat.clog_mono_right 2 hlin).trans (clog_two_mul_le _ _)
    calc Nat.clog 2 (T + 2) ≤ Nat.clog 2 (2 * K_T + 2) * 1 + 2 * cl := by dsimp only [cl]; omega
      _ ≤ Nat.clog 2 (2 * K_T + 2) * cl + 2 * cl :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcl_ge1) _
      _ = C_clT * cl := by dsimp only [C_clT]; ring
  have hk_le : k ≤ A_k * F_n * cl := by
    have hsum : Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1 ≤ (C_clT + C_clN + 1) * cl := by
      calc Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1
          ≤ C_clT * cl + C_clN * cl + cl := by omega
        _ = (C_clT + C_clN + 1) * cl := by ring
    have hmul : T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1 ≤
        (K_T + 1) * (C_clT + C_clN + 2) * F_n * cl := by
      have h1 : T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) ≤
          (K_T * F_n) * ((C_clT + C_clN + 1) * cl) := Nat.mul_le_mul hT_le hsum
      have hcoef : K_T * (C_clT + C_clN + 1) + 1 ≤ (K_T + 1) * (C_clT + C_clN + 2) := by
        have : (K_T + 1) * (C_clT + C_clN + 2) =
            K_T * (C_clT + C_clN + 1) + K_T + C_clT + C_clN + 2 := by ring
        omega
      calc T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1
          ≤ (K_T * F_n) * ((C_clT + C_clN + 1) * cl) + 1 := Nat.add_le_add_right h1 1
        _ ≤ K_T * (C_clT + C_clN + 1) * (F_n * cl) + 1 * (F_n * cl) := by
            have : (K_T * F_n) * ((C_clT + C_clN + 1) * cl) =
                K_T * (C_clT + C_clN + 1) * (F_n * cl) := by ring
            rw [this]; omega
        _ = (K_T * (C_clT + C_clN + 1) + 1) * (F_n * cl) := by ring
        _ ≤ (K_T + 1) * (C_clT + C_clN + 2) * (F_n * cl) := Nat.mul_le_mul_right _ hcoef
        _ = (K_T + 1) * (C_clT + C_clN + 2) * F_n * cl := by ring
    have h19w : 19 * w + 5 ≤ (38 * pExp * C_clN + 6) * F_n * cl := by
      have hw1 : w ≤ 2 * pExp * C_clN * (F_n * cl) := by
        calc w ≤ 2 * pExp * C_clN * cl := hw_le
          _ = 2 * pExp * C_clN * (1 * cl) := by ring
          _ ≤ 2 * pExp * C_clN * (F_n * cl) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_right cl hFn1)
      calc 19 * w + 5 ≤ 19 * (2 * pExp * C_clN * (F_n * cl)) + 6 * (F_n * cl) := by omega
        _ = (38 * pExp * C_clN + 6) * F_n * cl := by ring
    calc k ≤ C_k * (T * (Nat.clog 2 (T + 2) + Nat.clog 2 (N + 2) + 1) + 1) + (19 * w + 5) := by
          omega
      _ ≤ C_k * ((K_T + 1) * (C_clT + C_clN + 2) * F_n * cl) +
            (38 * pExp * C_clN + 6) * F_n * cl :=
          Nat.add_le_add (Nat.mul_le_mul_left C_k hmul) h19w
      _ = A_k * F_n * cl := by dsimp only [A_k]; ring
  have hlogk : Nat.clog 2 (ℓ + k + 2) + 2 ≤ (C_logk + 2) * cl := by
    have hcl_lin : cl ≤ 2 * (n + 2) := by
      have h1 : Nat.clog 2 (n + 2) ≤ n + 2 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_lt Nat.lt_two_pow_self)
      dsimp only [cl]; omega
    have hn2_ge1 : 1 ≤ n + 2 := by omega
    have hsq_ge1 : 1 ≤ (n + 2) ^ 2 := by rw [sq]; exact Nat.mul_le_mul hn2_ge1 hn2_ge1
    have hcl_sq_le : cl ≤ 2 * (n + 2) ^ 2 := by
      calc cl ≤ 2 * (n + 2) := hcl_lin
        _ = 2 * ((n + 2) * 1) := by ring
        _ ≤ 2 * ((n + 2) * (n + 2)) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left _ hn2_ge1)
        _ = 2 * (n + 2) ^ 2 := by ring
    have hFncl_le : F_n * cl ≤ 2 * (n + 2) ^ 2 := by
      calc F_n * cl ≤ (n + 2) * (2 * (n + 2)) := Nat.mul_le_mul hFn_lin hcl_lin
        _ = 2 * (n + 2) ^ 2 := by ring
    have harg : ℓ + k + 2 ≤ 2 * ((2 * pExp * C_clN + 4 * A_k + 4) * (n + 2) ^ 2) := by
      have hℓ1 : ℓ ≤ 4 * pExp * C_clN * (n + 2) ^ 2 := by
        calc ℓ ≤ 2 * pExp * C_clN * cl := hℓ_le.trans hw_le
          _ ≤ 2 * pExp * C_clN * (2 * (n + 2) ^ 2) := Nat.mul_le_mul_left _ hcl_sq_le
          _ = 4 * pExp * C_clN * (n + 2) ^ 2 := by ring
      have hk1 : k ≤ 2 * A_k * (n + 2) ^ 2 := by
        calc k ≤ A_k * (F_n * cl) := by rw [← mul_assoc]; exact hk_le
          _ ≤ A_k * (2 * (n + 2) ^ 2) := Nat.mul_le_mul_left A_k hFncl_le
          _ = 2 * A_k * (n + 2) ^ 2 := by ring
      have hcoef : 4 * pExp * C_clN + 2 * A_k + 2 ≤ 2 * (2 * pExp * C_clN + 4 * A_k + 4) := by
        have : 4 * pExp * C_clN = 2 * (2 * pExp * C_clN) := by ring
        omega
      calc ℓ + k + 2
          ≤ 4 * pExp * C_clN * (n + 2) ^ 2 + 2 * A_k * (n + 2) ^ 2 + 2 * (n + 2) ^ 2 := by omega
        _ = (4 * pExp * C_clN + 2 * A_k + 2) * (n + 2) ^ 2 := by ring
        _ ≤ (2 * (2 * pExp * C_clN + 4 * A_k + 4)) * (n + 2) ^ 2 := Nat.mul_le_mul_right _ hcoef
        _ = 2 * ((2 * pExp * C_clN + 4 * A_k + 4) * (n + 2) ^ 2) := by ring
    have hcl_arg : Nat.clog 2 (ℓ + k + 2) ≤
        1 + Nat.clog 2 (2 * pExp * C_clN + 4 * A_k + 4) + 2 * Nat.clog 2 (n + 2) := by
      have h1 := (Nat.clog_mono_right 2 harg).trans (clog_two_mul_le 2 _)
      have h2 : Nat.clog 2 2 = 1 := by decide
      have h3 := (clog_two_mul_le (2 * pExp * C_clN + 4 * A_k + 4) ((n + 2) ^ 2)).trans
        (Nat.add_le_add_left hcl_sq _)
      omega
    calc Nat.clog 2 (ℓ + k + 2) + 2
        ≤ (Nat.clog 2 (2 * pExp * C_clN + 4 * A_k + 4) + 4) * 1 + 2 * cl := by
            dsimp only [cl]; omega
      _ ≤ (Nat.clog 2 (2 * pExp * C_clN + 4 * A_k + 4) + 4) * cl + 2 * cl :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hcl_ge1) _
      _ = (C_logk + 2) * cl := by dsimp only [C_logk]; ring
  set E₃ := 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T + Nat.clog 2 (n + 2) + 3
  set E_poly :=
    Nat.clog 2 (C_p + 1) + Nat.clog 2 (k₀ + 1) + (k₀ + 3) * Nat.clog 2 (n + 2) + 8
  have houter :
      1 + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) * (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)) +
        n ≤ 2 ^ (E₃ + E_poly) := by
    have h2_n2 : n + 2 ≤ 2 ^ Nat.clog 2 (n + 2) := Nat.le_pow_clog (by norm_num) (n + 2)
    have h2_Cp : C_p + 1 ≤ 2 ^ Nat.clog 2 (C_p + 1) := Nat.le_pow_clog (by norm_num) _
    have h2_k0 : k₀ + 1 ≤ 2 ^ Nat.clog 2 (k₀ + 1) := Nat.le_pow_clog (by norm_num) _
    have h2_cl : Nat.clog 2 (n + 2) + 3 ≤ 4 * (n + 2) := by
      have h1 : Nat.clog 2 (n + 2) ≤ n + 2 :=
        (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_lt Nat.lt_two_pow_self)
      omega
    have hE3_ge1 : 1 ≤ 2 ^ E₃ := Nat.one_le_two_pow
    have hinner1 : 1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃ ≤
        8 * (k₀ + 1) * (n + 2) * 2 ^ E₃ := by
      have h1 : k₀ * (Nat.clog 2 (n + 2) + 3) ≤ 4 * (k₀ + 1) * (n + 2) := by
        calc k₀ * (Nat.clog 2 (n + 2) + 3) ≤ (k₀ + 1) * (4 * (n + 2)) :=
              Nat.mul_le_mul (Nat.le_succ k₀) h2_cl
          _ = 4 * (k₀ + 1) * (n + 2) := by ring
      have h2 : k₀ * (Nat.clog 2 (n + 2) + 3) * S₃ ≤ 4 * (k₀ + 1) * (n + 2) * 2 ^ E₃ :=
        Nat.mul_le_mul h1 hS3_le
      have h3 : 1 ≤ (k₀ + 1) * (n + 2) * 2 ^ E₃ :=
        Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hE3_ge1
      calc 1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃
          ≤ (k₀ + 1) * (n + 2) * 2 ^ E₃ + 4 * (k₀ + 1) * (n + 2) * 2 ^ E₃ := Nat.add_le_add h3 h2
        _ ≤ 8 * (k₀ + 1) * (n + 2) * 2 ^ E₃ := by
            have : (k₀ + 1) * (n + 2) * 2 ^ E₃ + 4 * (k₀ + 1) * (n + 2) * 2 ^ E₃ =
                5 * ((k₀ + 1) * (n + 2) * 2 ^ E₃) := by ring
            have h8 : 8 * (k₀ + 1) * (n + 2) * 2 ^ E₃ = 8 * ((k₀ + 1) * (n + 2) * 2 ^ E₃) := by ring
            rw [this, h8]; exact Nat.mul_le_mul_right _ (by decide)
    have hinner2 : 1 + C_p * (n + 2) ^ (k₀ + 1) * (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃) ≤
        16 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃ := by
      have h1 : C_p * (n + 2) ^ (k₀ + 1) * (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃) ≤
          (C_p + 1) * (n + 2) ^ (k₀ + 1) * (8 * (k₀ + 1) * (n + 2) * 2 ^ E₃) :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ C_p)) hinner1
      have h2 : (C_p + 1) * (n + 2) ^ (k₀ + 1) * (8 * (k₀ + 1) * (n + 2) * 2 ^ E₃) =
          8 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃) := by
        rw [pow_succ]; ring
      have h3 : 1 ≤ (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃ :=
        Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (Nat.pow_pos (by omega)))
          hE3_ge1
      calc 1 + C_p * (n + 2) ^ (k₀ + 1) * (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)
          ≤ (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃ +
              8 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃) :=
            Nat.add_le_add h3 (h2 ▸ h1)
        _ = 9 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃) := by ring
        _ ≤ 16 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 16 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃ := by ring
    have hfull :
        1 + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
          (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)) + n ≤
          32 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃ := by
      have h1 : (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
            (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)) ≤
          16 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃) := by
        calc (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
                (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃))
            ≤ (n + 2) * (16 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 2) * 2 ^ E₃) :=
              Nat.mul_le_mul_left _ hinner2
          _ = 16 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃) := by
              rw [pow_succ]; ring
      have h2 : 1 + n ≤ (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃ := by
        have hpow : 1 + n ≤ (n + 2) ^ (k₀ + 3) :=
          (by omega : 1 + n ≤ n + 2).trans (le_self_pow₀ (by omega) (by omega))
        calc 1 + n = 1 * 1 * (1 + n) * 1 := by ring
          _ ≤ (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃ :=
              Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hpow) hE3_ge1
      calc 1 + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
              (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)) + n
          = (1 + n) + (n + 2) * (1 + C_p * (n + 2) ^ (k₀ + 1) *
              (1 + k₀ * (Nat.clog 2 (n + 2) + 3) * S₃)) := by ring
        _ ≤ (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃ +
              16 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃) := Nat.add_le_add h2 h1
        _ = 17 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃) := by ring
        _ ≤ 32 * ((C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃) :=
            Nat.mul_le_mul_right _ (by decide)
        _ = 32 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃ := by ring
    have hpow_rhs : 32 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃ ≤
        2 ^ (E₃ + E_poly) := by
      have hnp : (n + 2) ^ (k₀ + 3) ≤ 2 ^ ((k₀ + 3) * Nat.clog 2 (n + 2)) := by
        calc (n + 2) ^ (k₀ + 3)
            ≤ (2 ^ Nat.clog 2 (n + 2)) ^ (k₀ + 3) := Nat.pow_le_pow_left h2_n2 _
          _ = 2 ^ ((k₀ + 3) * Nat.clog 2 (n + 2)) := by rw [← pow_mul, Nat.mul_comm]
      calc 32 * (C_p + 1) * (k₀ + 1) * (n + 2) ^ (k₀ + 3) * 2 ^ E₃
          ≤ 2 ^ 8 * 2 ^ Nat.clog 2 (C_p + 1) * 2 ^ Nat.clog 2 (k₀ + 1) *
              2 ^ ((k₀ + 3) * Nat.clog 2 (n + 2)) * 2 ^ E₃ :=
            Nat.mul_le_mul_right _
              (Nat.mul_le_mul
                (Nat.mul_le_mul (Nat.mul_le_mul (by decide) h2_Cp) h2_k0) hnp)
        _ = 2 ^ (E₃ + E_poly) := by
            simp only [E_poly, ← pow_add]; congr 1; ring
    exact hfull.trans hpow_rhs
  refine houter.trans (Nat.pow_le_pow_right (by norm_num) ?_)
  have hmain : 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) ≤
      3 * (A_k + 1) * (C_logk + 2) * F_n * cl ^ 2 := by
    have hk1 : k + 1 ≤ (A_k + 1) * F_n * cl := by
      calc k + 1 ≤ A_k * (F_n * cl) + 1 * (F_n * cl) := by rw [← mul_assoc]; omega
        _ = (A_k + 1) * F_n * cl := by ring
    calc 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2)
        ≤ 3 * ((A_k + 1) * F_n * cl) * ((C_logk + 2) * cl) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 3 hk1) hlogk
      _ = 3 * (A_k + 1) * (C_logk + 2) * F_n * cl ^ 2 := by ring
  have hcl_le_sq : cl ≤ cl ^ 2 := by rw [sq]; exact Nat.le_mul_of_pos_right cl (by omega)
  have hcl_sq_ge1 : 1 ≤ cl ^ 2 := hcl_ge1.trans hcl_le_sq
  have hcl_le_Fncl2 : cl ≤ F_n * cl ^ 2 := by
    calc cl = 1 * cl := by ring
      _ ≤ F_n * cl ^ 2 := Nat.mul_le_mul hFn1 hcl_le_sq
  have hFn_le_Fncl2 : F_n ≤ F_n * cl ^ 2 := Nat.le_mul_of_pos_right F_n (by omega)
  have htail : ℓ + T + Nat.clog 2 (n + 2) + 3 + E_poly ≤
      (2 * pExp * C_clN + K_T + (k₀ + 4) + 2) * F_n * cl ^ 2 + B_E := by
    have hℓ_bd : ℓ ≤ 2 * pExp * C_clN * (F_n * cl ^ 2) :=
      (hℓ_le.trans hw_le).trans (Nat.mul_le_mul_left _ hcl_le_Fncl2)
    have hT_bd : T ≤ K_T * (F_n * cl ^ 2) := hT_le.trans (Nat.mul_le_mul_left K_T hFn_le_Fncl2)
    have hcl_n : Nat.clog 2 (n + 2) ≤ F_n * cl ^ 2 :=
      (by dsimp only [cl]; omega : _ ≤ cl).trans hcl_le_Fncl2
    have h6 : (k₀ + 3) * Nat.clog 2 (n + 2) ≤ (k₀ + 4) * (F_n * cl ^ 2) :=
      Nat.mul_le_mul (by omega) hcl_n
    have hB : 3 + Nat.clog 2 (C_p + 1) + Nat.clog 2 (k₀ + 1) + 8 ≤ B_E := by
      dsimp only [B_E]; omega
    calc ℓ + T + Nat.clog 2 (n + 2) + 3 + E_poly
        = ℓ + T + Nat.clog 2 (n + 2) + (k₀ + 3) * Nat.clog 2 (n + 2) +
            (3 + Nat.clog 2 (C_p + 1) + Nat.clog 2 (k₀ + 1) + 8) := by dsimp only [E_poly]; ring
      _ ≤ 2 * pExp * C_clN * (F_n * cl ^ 2) + K_T * (F_n * cl ^ 2) +
            2 * (F_n * cl ^ 2) + (k₀ + 4) * (F_n * cl ^ 2) + B_E := by omega
      _ = (2 * pExp * C_clN + K_T + (k₀ + 4) + 2) * F_n * cl ^ 2 + B_E := by ring
  have hA_eq : 3 * (A_k + 1) * (C_logk + 2) + (2 * pExp * C_clN + K_T + (k₀ + 4) + 2) ≤ A_E := by
    have h1 : 3 * (A_k + 1) * (C_logk + 2) ≤ 3 * (A_k + 1) * (C_logk + 3) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    have h2 : A_E = 3 * (A_k + 1) * (C_logk + 3) + (2 * pExp * C_clN + K_T + (k₀ + 4) + 2) := by
      dsimp only [A_E]; ring
    rw [h2]; exact Nat.add_le_add_right h1 _
  calc E₃ + E_poly
      = 3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + (ℓ + T + Nat.clog 2 (n + 2) + 3 + E_poly) := by
          dsimp only [E₃]; ring
    _ ≤ 3 * (A_k + 1) * (C_logk + 2) * F_n * cl ^ 2 +
          ((2 * pExp * C_clN + K_T + (k₀ + 4) + 2) * F_n * cl ^ 2 + B_E) :=
        Nat.add_le_add hmain htail
    _ = (3 * (A_k + 1) * (C_logk + 2) + (2 * pExp * C_clN + K_T + (k₀ + 4) + 2)) *
          (F_n * cl ^ 2) + B_E := by ring
    _ ≤ A_E * (F_n * cl ^ 2) + B_E := Nat.add_le_add_right (Nat.mul_le_mul_right _ hA_eq) B_E
    _ = A_E * F_n * cl ^ 2 + B_E := by ring

/-- **Theorem 1.5**: for every `δ < 1 / 5`, there is no `TIME(n ^ δ)` randomized local reduction
from `PARITY` to `MCSPUnary`. -/
theorem theorem_1_5_no_rand_subpoly_parity_reduction {δ : ℝ} (hδ : δ < 1 / 5) :
    ¬ IsRandTimeReduction (fun n => ⌊(n : ℝ) ^ δ⌋₊) PARITY MCSPUnary := by
  classical
  rintro ⟨R⟩
  -- Lift `δ` to `c := max δ (1 / 10) ∈ (0, 1 / 5)` so `0 < c < 1` and `c / (1 - c) < 1 / 4`
  set c : ℝ := max δ (1 / 10)
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) (le_max_right δ _)
  have hc5 : c < 1 / 5 := max_lt hδ (by norm_num)
  have hc1 : c < 1 := by linarith
  set α : ℝ := c / (1 - c)
  have hα0 : 0 < α := div_pos hc0 (by linarith)
  have hα4 : α < 1 / 4 := by
    dsimp only [α]
    rw [div_lt_iff₀ (by linarith)]
    linarith
  -- Upgrade `R` to a `TIME(n ^ c)` randomized reduction (since `n ≥ 1 → n ^ δ ≤ n ^ c`;
  -- at `n = 0`, `⌊0 ^ δ⌋₊ ≤ 1` so increasing `timeConst` by 1 covers `n = 0` as well).
  let R' : RandTimeReduction (fun n => ⌊(n : ℝ) ^ c⌋₊) PARITY MCSPUnary :=
    { tapes := R.tapes
      State := R.State
      finState := R.finState
      decState := R.decState
      machine := R.machine
      polyExp := R.polyExp
      polyExp_pos := R.polyExp_pos
      timeConst := 2 * R.timeConst + 1
      errProb := R.errProb
      errProb_nonneg := R.errProb_nonneg
      errProb_lt := R.errProb_lt
      randBits := R.randBits
      randBits_le := fun n => by
        have hle : R.timeConst * ⌊(n : ℝ) ^ δ⌋₊ + R.timeConst ≤
            (2 * R.timeConst + 1) * ⌊(n : ℝ) ^ c⌋₊ + (2 * R.timeConst + 1) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · have h0 : ⌊((0 : ℕ) : ℝ) ^ δ⌋₊ ≤ 1 := by
              simp only [Nat.cast_zero]
              by_cases hδ0 : δ = 0
              · subst hδ0; simp
              · rw [Real.zero_rpow hδ0]; simp
            nlinarith
          · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
            have hpow : (n : ℝ) ^ δ ≤ (n : ℝ) ^ c :=
              Real.rpow_le_rpow_of_exponent_le h1 (le_max_left δ _)
            have hfl : ⌊(n : ℝ) ^ δ⌋₊ ≤ ⌊(n : ℝ) ^ c⌋₊ :=
              Nat.floor_mono hpow
            nlinarith
        exact (R.randBits_le n).trans hle
      outLen := R.outLen
      outLen_le := R.outLen_le
      halts_spec := fun x r i hi => by
        set T₁ := R.timeConst * ⌊(x.length : ℝ) ^ δ⌋₊ + R.timeConst
        set T₂ := (2 * R.timeConst + 1) * ⌊(x.length : ℝ) ^ c⌋₊ + (2 * R.timeConst + 1)
        have hTle : T₁ ≤ T₂ := by
          rcases Nat.eq_zero_or_pos x.length with h0 | hn
          · have h0' : ⌊((0 : ℕ) : ℝ) ^ δ⌋₊ ≤ 1 := by
              simp only [Nat.cast_zero]
              by_cases hδ0 : δ = 0
              · subst hδ0; simp
              · rw [Real.zero_rpow hδ0]; simp
            dsimp only [T₁, T₂]; rw [h0]; nlinarith
          · have hfl : ⌊(x.length : ℝ) ^ δ⌋₊ ≤ ⌊(x.length : ℝ) ^ c⌋₊ :=
              Nat.floor_mono
                (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left δ _))
            dsimp only [T₁, T₂]; nlinarith
        have hspec := R.halts_spec x r i hi
        have hrun_eq :
            R.machine.run (listOracle x)
              (List.ofFn r ++ fixedBits (indexWidth R.polyExp x.length) i) T₂ =
            R.machine.run (listOracle x)
              (List.ofFn r ++ fixedBits (indexWidth R.polyExp x.length) i) T₁ := by
          rw [show T₂ = T₁ + (T₂ - T₁) by omega, RATM.run_eq_runFrom, RATM.runFrom_add]
          by_cases hil : i < R.outLen x
          · simp only [hil, ↓reduceIte] at hspec; obtain ⟨b, hb⟩ := hspec
            exact R.machine.runFrom_of_halt _ hb _
          · simp only [hil, ↓reduceIte] at hspec
            exact R.machine.runFrom_of_halt _ hspec _
        simpa only [hrun_eq] using hspec
      complete := fun x hx => by
        have hEq : ∀ r : BitString (R.randBits x.length),
            R.machine.outputWord (listOracle x) (List.ofFn r) (indexWidth R.polyExp x.length)
              ((2 * R.timeConst + 1) * ⌊(x.length : ℝ) ^ c⌋₊ + (2 * R.timeConst + 1)) (R.outLen x) =
            R.machine.outputWord (listOracle x) (List.ofFn r) (indexWidth R.polyExp x.length)
              (R.timeConst * ⌊(x.length : ℝ) ^ δ⌋₊ + R.timeConst) (R.outLen x) := by
          intro r; apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            have hiL : i < R.outLen x := by simpa using hi1
            have hiW : i < 2 ^ indexWidth R.polyExp x.length :=
              lt_of_lt_of_le (lt_of_lt_of_le hiL (R.outLen_le x))
                (le_two_pow_indexWidth R.polyExp_pos).le
            have hspec := R.halts_spec x r i hiW
            simp only [hiL, ↓reduceIte] at hspec; obtain ⟨b, hb⟩ := hspec
            set T₁ := R.timeConst * ⌊(x.length : ℝ) ^ δ⌋₊ + R.timeConst
            set T₂ := (2 * R.timeConst + 1) * ⌊(x.length : ℝ) ^ c⌋₊ + (2 * R.timeConst + 1)
            have hTle : T₁ ≤ T₂ := by
              rcases Nat.eq_zero_or_pos x.length with h0 | hn
              · have h0' : ⌊((0 : ℕ) : ℝ) ^ δ⌋₊ ≤ 1 := by
                  simp only [Nat.cast_zero]
                  by_cases hδ0 : δ = 0
                  · subst hδ0; simp
                  · rw [Real.zero_rpow hδ0]; simp
                dsimp only [T₁, T₂]; rw [h0]; nlinarith
              · have hfl : ⌊(x.length : ℝ) ^ δ⌋₊ ≤ ⌊(x.length : ℝ) ^ c⌋₊ :=
                  Nat.floor_mono
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left δ _))
                dsimp only [T₁, T₂]; nlinarith
            have hrun_eq :
                R.machine.run (listOracle x)
                  (List.ofFn r ++ fixedBits (indexWidth R.polyExp x.length) i) T₂ =
                R.machine.run (listOracle x)
                  (List.ofFn r ++ fixedBits (indexWidth R.polyExp x.length) i) T₁ := by
              rw [show T₂ = T₁ + (T₂ - T₁) by omega, RATM.run_eq_runFrom, RATM.runFrom_add]
              exact R.machine.runFrom_of_halt _ hb _
            simp only [RATM.outputWord_eq_ofFn, List.getElem_ofFn]
            exact congrArg (fun cfg => match R.machine.halt cfg.state with
              | some (.bit b) => b | _ => false) hrun_eq
        simpa only [hEq] using R.complete x hx
      sound := fun x hx => by
        have hEq : ∀ r : BitString (R.randBits x.length),
            R.machine.outputWord (listOracle x) (List.ofFn r) (indexWidth R.polyExp x.length)
              ((2 * R.timeConst + 1) * ⌊(x.length : ℝ) ^ c⌋₊ + (2 * R.timeConst + 1)) (R.outLen x) =
            R.machine.outputWord (listOracle x) (List.ofFn r) (indexWidth R.polyExp x.length)
              (R.timeConst * ⌊(x.length : ℝ) ^ δ⌋₊ + R.timeConst) (R.outLen x) := by
          intro r; apply List.ext_getElem
          · simp
          · intro i hi1 hi2
            have hiL : i < R.outLen x := by simpa using hi1
            have hiW : i < 2 ^ indexWidth R.polyExp x.length :=
              lt_of_lt_of_le (lt_of_lt_of_le hiL (R.outLen_le x))
                (le_two_pow_indexWidth R.polyExp_pos).le
            have hspec := R.halts_spec x r i hiW
            simp only [hiL, ↓reduceIte] at hspec; obtain ⟨b, hb⟩ := hspec
            set T₁ := R.timeConst * ⌊(x.length : ℝ) ^ δ⌋₊ + R.timeConst
            set T₂ := (2 * R.timeConst + 1) * ⌊(x.length : ℝ) ^ c⌋₊ + (2 * R.timeConst + 1)
            have hTle : T₁ ≤ T₂ := by
              rcases Nat.eq_zero_or_pos x.length with h0 | hn
              · have h0' : ⌊((0 : ℕ) : ℝ) ^ δ⌋₊ ≤ 1 := by
                  simp only [Nat.cast_zero]
                  by_cases hδ0 : δ = 0
                  · subst hδ0; simp
                  · rw [Real.zero_rpow hδ0]; simp
                dsimp only [T₁, T₂]; rw [h0]; nlinarith
              · have hfl : ⌊(x.length : ℝ) ^ δ⌋₊ ≤ ⌊(x.length : ℝ) ^ c⌋₊ :=
                  Nat.floor_mono
                    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (le_max_left δ _))
                dsimp only [T₁, T₂]; nlinarith
            have hrun_eq :
                R.machine.run (listOracle x)
                  (List.ofFn r ++ fixedBits (indexWidth R.polyExp x.length) i) T₂ =
                R.machine.run (listOracle x)
                  (List.ofFn r ++ fixedBits (indexWidth R.polyExp x.length) i) T₁ := by
              rw [show T₂ = T₁ + (T₂ - T₁) by omega, RATM.run_eq_runFrom, RATM.runFrom_add]
              exact R.machine.runFrom_of_halt _ hb _
            simp only [RATM.outputWord_eq_ofFn, List.getElem_ofFn]
            exact congrArg (fun cfg => match R.machine.halt cfg.state with
              | some (.bit b) => b | _ => false) hrun_eq
        simpa only [hEq] using R.sound x hx }
  obtain ⟨M, C_k, p', hM1, hp'0, hp'lt, hnat⟩ :=
    claim_3_5_naturalize_rand_parity_reduction hc0 hc1 R'
  obtain ⟨k₀, C_p, hk₀, hamp⟩ := exists_depth_five_circuit_of_any_gap hp'0 hp'lt
  -- Asymptotic exponent bound for the depth-5 circuit size
  let K_T : ℕ := (2 * R'.timeConst + 1) * (4 * M + 4) * 2
  let K_N : ℕ := 2 * M + 4
  let C_clN : ℕ := Nat.clog 2 K_N + 4
  let C_clT : ℕ := Nat.clog 2 (2 * K_T + 2) + 2
  let A_k : ℕ := C_k * (K_T + 1) * (C_clT + C_clN + 2) + 38 * R'.polyExp * C_clN + 6
  let C_logk : ℕ := Nat.clog 2 (2 * R'.polyExp * C_clN + 4 * A_k + 4) + 4
  let A_E : ℕ :=
    3 * (A_k + 1) * (C_logk + 3) + 2 * R'.polyExp * C_clN + K_T + (k₀ + 4) + 2
  let B_E : ℕ := Nat.clog 2 (C_p + 1) + Nat.clog 2 (k₀ + 1) + 6 * C_logk + 25
  let Efn : ℕ → ℕ := fun n =>
    A_E * (⌊((1 * n : ℕ) : ℝ) ^ α⌋₊ + 1) * (Nat.clog 2 (n + 2) + 1) ^ 2 + B_E
  have hbuild : ∀ᶠ n : ℕ in atTop,
      ∃ C : Circuit Unbounded.signature n 1,
        C.Computes Unbounded.interpretation (single (PARITY.slice n)) ∧
        C.depthWith Unbounded.andOrCost ≤ 5 ∧
        C.size ≤ 2 ^ Efn n := by
    filter_upwards [eventually_ge_atTop 2] with n hn2
    have hnat_n := hnat n (by omega)
    set q := Nat.clog 2 (M * Nat.ceil ((n : ℝ) ^ α) + 1)
    set N := n * 2 ^ q
    set T := R'.timeConst * ⌊(N : ℝ) ^ c⌋₊ + R'.timeConst
    set w := indexWidth R'.polyExp N
    set L := R'.outLen (List.replicate N false)
    rcases hnat_n with ⟨hT_bd, hL2, hL_le, hk_bd, hcomp_n, hsnd_n⟩
    set P := prefixPow2 L
    set ℓ := Nat.clog 2 P
    set k := unaryThreshold L
    set Coin := BitString (R'.randBits N) × Fin (2 ^ q)
    have hPlt : P < L := prefixPow2_lt hL2
    -- Build depth-3 OR-AND-OR formula `F coin` for each `coin = (r₁, r₂)`
    have hexF : ∀ coin : Coin, ∃ G : AltFormula n 3,
        AltFormula.size G ≤
          1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2) ∧
        ∀ x : BitString n, AltFormula.eval .or G x =
          decide (R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
            (List.ofFn coin.1) w T L ∈ MCSPUnary) := by
      intro coin
      let table : BitString n → List Bool := fun x =>
        (R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
          (List.ofFn coin.1) w T L).take P
      have hlen : ∀ x, (table x).length = P := fun x => by simp [table, hPlt.le]
      have hcnf : ∀ (i : Fin P) (b : Bool), ∃ F2 : AltFormula n 2,
          AltFormula.size F2 ≤ 2 ^ T + 1 ∧
          ∀ x, AltFormula.eval .and F2 x = decide ((table x).getD i.val false = b) := by
        intro i b
        let pred : RATM.Cfg R'.tapes R'.State → Bool := fun cfg =>
          decide ((match R'.machine.halt cfg.state with | some (.bit b') => b' | _ => false) = b)
        refine ⟨ratmCNFProj R'.machine (unifZeroInsertProj q coin.2.val n) pred T
            (R'.machine.initCfg (List.ofFn coin.1 ++ fixedBits w i.val)),
          size_ratmCNFProj_le _ _ _ _ _, fun x => ?_⟩
        rw [eval_ratmCNFProj, projOracle_unifZeroInsertProj q coin.2.val n coin.2.isLt]
        have hiL : i.val < L := lt_trans i.isLt hPlt
        have hget : (table x).getD i.val false =
            (match R'.machine.halt (R'.machine.run
                (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
                (List.ofFn coin.1 ++ fixedBits w i.val) T).state with
              | some (.bit b') => b' | _ => false) := by
          simp only [table, List.getD_eq_getElem?_getD, List.getElem?_take, i.isLt, ↓reduceIte,
            RATM.outputWord_eq_ofFn, List.getElem?_ofFn, hiL, ↓reduceDIte, Option.getD_some]
          rfl
        rw [hget]; rfl
      obtain ⟨G, hG_sz, hG_ev⟩ := exists_depth_three_stringCC_le table hlen rfl hcnf
      refine ⟨G, hG_sz, fun x => ?_⟩
      rw [hG_ev x]
      refine decide_eq_decide.2 ?_
      have hL2' : 2 ≤ L := hL2
      change stringCC (table x) ≤ k ↔
        2 ≤ (R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
          (List.ofFn coin.1) w T L).length ∧
        stringCC ((R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
          (List.ofFn coin.1) w T L).take
          (prefixPow2 (R'.machine.outputWord
            (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
            (List.ofFn coin.1) w T L).length)) ≤
          (R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
            (List.ofFn coin.1) w T L).length -
            prefixPow2 (R'.machine.outputWord
              (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
              (List.ofFn coin.1) w T L).length
      simp only [RATM.length_outputWord, hL2', true_and, P, k, unaryThreshold_eq, table]
    choose F hF_sz hF_ev using hexF
    have hNonempty : Nonempty Coin := ⟨(fun _ => false, ⟨0, Nat.two_pow_pos q⟩)⟩
    set S₃ := 1 + (5 * (ℓ + k + 1) ^ 2) ^ (k + 1) * (1 + 2 ^ ℓ * max (2 ^ T + 1) 2)
    have hYes : ∀ x : BitString n, PARITY.slice n x = true →
        (1 - p') * (Fintype.card Coin : ℝ) ≤
          (#{coin : Coin | AltFormula.eval .or (F coin) x = true} : ℝ) := by
      intro x hx
      have hpar : List.ofFn x ∈ PARITY := by simpa [Language.slice] using hx
      have hset : (univ.filter fun coin : Coin => AltFormula.eval .or (F coin) x = true) =
          univ.filter fun coin : Coin =>
            R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
              (List.ofFn coin.1) w T L ∈ MCSPUnary := by
        ext coin; simp [hF_ev]
      rw [hset, ← ncard_setOf_eq_card_filter]
      exact hcomp_n (List.ofFn x) (List.length_ofFn) hpar
    have hNo : ∀ x : BitString n, PARITY.slice n x = false →
        (#{coin : Coin | AltFormula.eval .or (F coin) x = true} : ℝ) ≤
          p' * (Fintype.card Coin : ℝ) := by
      intro x hx
      have hnot : List.ofFn x ∉ PARITY := by
        intro hp; have : PARITY.slice n x = true := by simpa [Language.slice] using hp
        rw [hx] at this; exact Bool.noConfusion this
      have hset : (univ.filter fun coin : Coin => AltFormula.eval .or (F coin) x = true) =
          univ.filter fun coin : Coin =>
            R'.machine.outputWord (listOracle (unifZeroInsert (List.ofFn x) q coin.2.val))
              (List.ofFn coin.1) w T L ∈ MCSPUnary := by
        ext coin; simp [hF_ev]
      rw [hset, ← ncard_setOf_eq_card_filter]
      exact hsnd_n (List.ofFn x) (List.length_ofFn) hnot
    obtain ⟨C, hC_comp, hC_dep, hC_sz⟩ := hamp (PARITY.slice n) F hF_sz hYes hNo
    refine ⟨C, hC_comp, hC_dep, hC_sz.trans ?_⟩
    -- Bound the depth-5 circuit size by `2 ^ Efn n`
    set F_n := ⌊((1 * n : ℕ) : ℝ) ^ α⌋₊ + 1
    set cl := Nat.clog 2 (n + 2) + 1
    have hcl_ge1 : 1 ≤ cl := by omega
    have hF_ge1 : 1 ≤ F_n := by omega
    have hceil_le_Fn : Nat.ceil ((n : ℝ) ^ α) ≤ F_n := by
      have h1 : (n : ℝ) ^ α < (F_n : ℝ) := by
        have := Nat.lt_floor_add_one ((n : ℝ) ^ α)
        simpa [F_n] using this
      exact Nat.ceil_le.2 h1.le
    have hT_le_Fn : T ≤ K_T * F_n := by
      have h1 : Nat.ceil ((n : ℝ) ^ α) + 1 ≤ 2 * F_n := by omega
      calc T ≤ (2 * R'.timeConst + 1) * (4 * M + 4) * (Nat.ceil ((n : ℝ) ^ α) + 1) := hT_bd
        _ ≤ (2 * R'.timeConst + 1) * (4 * M + 4) * (2 * F_n) := Nat.mul_le_mul_left _ h1
        _ = K_T * F_n := by dsimp only [K_T]; ring
    have hFn_lin : F_n ≤ n + 2 := by
      have h1 : ((1 * n : ℕ) : ℝ) ^ α ≤ (n : ℝ) := by
        simp only [one_mul]
        simpa [Real.rpow_one] using
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ n by omega))
            (by linarith : α ≤ 1)
      have hfl : (⌊((1 * n : ℕ) : ℝ) ^ α⌋₊ : ℝ) ≤ (n : ℝ) :=
        (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) α)).trans h1
      have hnat : ⌊((1 * n : ℕ) : ℝ) ^ α⌋₊ ≤ n := by exact_mod_cast hfl
      dsimp only [F_n]; omega
    have hN_le : N + 2 ≤ K_N * (n + 2) ^ 2 := by
      have hq_pos : 1 ≤ q := by
        have harg : 2 ≤ M * Nat.ceil ((n : ℝ) ^ α) + 1 := by
          have hc_pos : 1 ≤ Nat.ceil ((n : ℝ) ^ α) :=
            Nat.one_le_iff_ne_zero.2 (Nat.ceil_pos.2 (by positivity)).ne'
          nlinarith
        exact (show 1 ≤ Nat.clog 2 2 by decide).trans (Nat.clog_mono_right 2 harg)
      have h2q_le : 2 ^ q ≤ 2 * (M * F_n + 1) := by
        have hlt : 2 ^ (q - 1) < M * Nat.ceil ((n : ℝ) ^ α) + 1 := by
          by_contra hge
          have hle : q ≤ q - 1 :=
            (Nat.clog_le_iff_le_pow (by norm_num)).2 (Nat.le_of_not_lt hge)
          omega
        have hmul : 2 ^ q = 2 * 2 ^ (q - 1) := by rw [← pow_succ', Nat.sub_add_cancel hq_pos]
        have hM_le : M * Nat.ceil ((n : ℝ) ^ α) ≤ M * F_n := Nat.mul_le_mul_left M hceil_le_Fn
        omega
      have h1 : 2 ^ q ≤ (2 * M + 2) * (n + 2) := by
        calc 2 ^ q ≤ 2 * (M * F_n + 1) := h2q_le
          _ ≤ 2 * (M * (n + 2) + (n + 2)) :=
              Nat.mul_le_mul_left 2 (Nat.add_le_add (Nat.mul_le_mul_left M hFn_lin) (by omega))
          _ = (2 * M + 2) * (n + 2) := by ring
      have h2 : n * 2 ^ q ≤ (2 * M + 2) * (n + 2) ^ 2 := by
        calc n * 2 ^ q ≤ (n + 2) * ((2 * M + 2) * (n + 2)) := Nat.mul_le_mul (by omega) h1
          _ = (2 * M + 2) * (n + 2) ^ 2 := by ring
      have h3 : 2 ≤ 2 * (n + 2) ^ 2 := by
        have hsq : 1 ≤ (n + 2) ^ 2 := Nat.pow_pos (by omega)
        exact Nat.mul_le_mul_left 2 hsq
      calc N + 2 = n * 2 ^ q + 2 := rfl
        _ ≤ (2 * M + 2) * (n + 2) ^ 2 + 2 * (n + 2) ^ 2 := Nat.add_le_add h2 h3
        _ = K_N * (n + 2) ^ 2 := by dsimp only [K_N]; ring
    have hℓ_le : ℓ ≤ w := by
      refine (Nat.clog_le_iff_le_pow (by norm_num)).2 ?_
      exact hPlt.le.trans (lt_of_le_of_lt hL_le (le_two_pow_indexWidth R'.polyExp_pos)).le
    have hS3_le : S₃ ≤ 2 ^ (3 * (k + 1) * (Nat.clog 2 (ℓ + k + 2) + 2) + ℓ + T +
        Nat.clog 2 (n + 2) + 3) :=
      (Nat.le_add_right S₃ n).trans (depth_three_size_le_two_pow ℓ k T n)
    exact exponent_bound_rand C_k R'.polyExp K_T K_N k₀ C_p n N F_n k T w ℓ S₃
      hn2 hF_ge1 hFn_lin hT_le_Fn hN_le rfl hℓ_le hk_bd hS3_le
  have hs_small : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      ((2 ^ Efn n : ℕ) : ℝ) ≤ (2 : ℝ) ^ (ε * (n : ℝ) ^ (((5 - 1 : ℕ) : ℝ)⁻¹)) := by
    intro ε hε
    have hev := eventually_polylog_rpow_le (δ := α) (α := ((5 - 1 : ℕ) : ℝ)⁻¹)
      (by norm_num; linarith) (by norm_num) A_E B_E 1 2 hε
    filter_upwards [hev] with n hn
    have hE_le : (Efn n : ℝ) ≤ ε * (n : ℝ) ^ (((5 - 1 : ℕ) : ℝ)⁻¹) := by
      have hcast : (Efn n : ℝ) =
          (A_E : ℝ) * ((⌊((1 * n : ℕ) : ℝ) ^ α⌋₊ : ℝ) + 1) *
            ((Nat.clog 2 (n + 2) : ℝ) + 1) ^ 2 + (B_E : ℝ) := by
        simp only [Efn]; push_cast; rfl
      rw [hcast]; exact hn
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hE_le
  exact not_frequently_subexp_ac0_parity 5 (by norm_num) (fun n => 2 ^ Efn n) hs_small
    hbuild.frequently

end Papers.toc_v013a004
