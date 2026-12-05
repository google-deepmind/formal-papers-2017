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

public import Papers.arxiv_1710_05481.RandomRestriction
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Probabilistic Rank Upper Bounds Under Random Restrictions

This module formalizes Parts 2 and 3 of Lemma 17 (`lem:rand-rest`) together with Claims 18
(`cl:many-color-paths`) and 20 (`cl:many-variables`) from Section 4 (`sec:mainpf`) of Chillara,
Limaye, and Srinivasan (`arXiv:1710.05481`).

## Main definitions

* `Papers.arxiv_1710_05481.pathColors`: the set `C_π^d` of colors encountered along the path `π`.

## Main results

* `Papers.arxiv_1710_05481.prob_pathColors_le`: **Claim 18 (`cl:many-color-paths`)**.
* `Papers.arxiv_1710_05481.prob_tProduct_high_rank_le`: **Lemma 17, Part 2 (`lem:rand-rest`)**.
* `Papers.arxiv_1710_05481.prob_restricted_vars_le`: **Claim 20 (`cl:many-variables`)**.
* `Papers.arxiv_1710_05481.prob_rSimple_high_rank_le`: **Lemma 17, Part 3 (`lem:rand-rest`)**.
-/

public section

namespace Papers.arxiv_1710_05481

open Function MvPolynomial Cslib.Probability

/-! ### Self-Contained Finite Uniform Hoeffding Lower Tail -/

section FiniteHoeffding

/-- **Hoeffding's lemma for a Bernoulli variable**: for `0 ≤ p ≤ 1` and `s ≥ 0`,
`(1 - p) * exp (s * p) + p * exp (s * (p - 1)) ≤ exp (s ^ 2 / 8)`. -/
private theorem hoeffding_bernoulli_mgf {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) :
    (1 - p) * Real.exp (s * p) + p * Real.exp (s * (p - 1)) ≤ Real.exp (s ^ 2 / 8) := by
  by_cases hp0' : p = 0
  · subst hp0'
    simp only [sub_zero, mul_zero, Real.exp_zero, mul_one, zero_mul, add_zero, Real.one_le_exp_iff]
    positivity
  · by_cases hp1' : p = 1
    · subst hp1'
      simp only [sub_self, zero_mul, zero_add, one_mul, mul_zero, Real.exp_zero,
        Real.one_le_exp_iff]
      positivity
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp0')
      have h1p_pos : 0 < 1 - p := sub_pos.mpr (lt_of_le_of_ne hp1 hp1')
      let D : ℝ → ℝ := fun u => (1 - p) + p * Real.exp (-u)
      have hD_pos : ∀ u : ℝ, 0 < D u := fun u => by
        dsimp only [D]; positivity
      let φ : ℝ → ℝ := fun u => u * p + Real.log (D u)
      let φ' : ℝ → ℝ := fun u => p - p * Real.exp (-u) / D u
      have hD_deriv : ∀ u : ℝ, HasDerivAt D (-(p * Real.exp (-u))) u := fun u => by
        have h1 : HasDerivAt (fun x => -x) (-1) u := (hasDerivAt_id u).neg
        have h2 : HasDerivAt (fun x => Real.exp (-x)) (Real.exp (-u) * (-1)) u := h1.exp
        have h3 : HasDerivAt (fun x => p * Real.exp (-x)) (p * (Real.exp (-u) * (-1))) u :=
          h2.const_mul p
        have h4 : HasDerivAt D (p * (Real.exp (-u) * (-1))) u := h3.const_add (1 - p)
        convert h4 using 1; ring
      have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := fun u => by
        have hlin : HasDerivAt (fun x => x * p) p u := by
          simpa using (hasDerivAt_id u).mul_const p
        have hlog : HasDerivAt (fun x => Real.log (D x)) (-(p * Real.exp (-u)) / D u) u :=
          (hD_deriv u).log (hD_pos u).ne'
        convert hlin.add hlog using 1
        dsimp only [φ']; ring
      have hφ'_deriv : ∀ u : ℝ,
          HasDerivAt φ' (p * (1 - p) * Real.exp (-u) / (D u) ^ 2) u := fun u => by
        have hnum : HasDerivAt (fun x => p * Real.exp (-x)) (-(p * Real.exp (-u))) u := by
          have h1 : HasDerivAt (fun x => -x) (-1) u := (hasDerivAt_id u).neg
          have h2 : HasDerivAt (fun x => p * Real.exp (-x)) (p * (Real.exp (-u) * (-1))) u :=
            h1.exp.const_mul p
          convert h2 using 1; ring
        have hdiv := hnum.div (hD_deriv u) (hD_pos u).ne'
        have hsub := (hasDerivAt_const u p).sub hdiv
        convert hsub using 1
        dsimp only [D]; ring
      have hφ''_le : ∀ u : ℝ, p * (1 - p) * Real.exp (-u) / (D u) ^ 2 ≤ 1 / 4 := fun u => by
        have hDne : D u ≠ 0 := (hD_pos u).ne'
        let q := p * Real.exp (-u) / D u
        have h1q : 1 - q = (1 - p) / D u := by
          dsimp only [q, D]; field_simp [hDne]; ring
        have hmul : q * (1 - q) = p * (1 - p) * Real.exp (-u) / (D u) ^ 2 := by
          rw [h1q]; dsimp only [q]; field_simp [hDne]
        rw [← hmul]
        nlinarith [sq_nonneg (q - 1 / 2)]
      -- Step 1: `g u = u / 4 - φ' u` is nondecreasing on `[0, ∞)` with `g 0 = 0`.
      let g : ℝ → ℝ := fun u => u / 4 - φ' u
      have hg_deriv : ∀ u : ℝ, HasDerivAt g (1 / 4 - p * (1 - p) * Real.exp (-u) / (D u) ^ 2) u :=
        fun u => by
          have h1 : HasDerivAt (fun x => x / 4) (1 / 4) u := by
            simpa using (hasDerivAt_id u).div_const 4
          exact h1.sub (hφ'_deriv u)
      have hg_mono : MonotoneOn g (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hg_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hg_deriv u).differentiableAt.differentiableWithinAt)
          (fun u _ => by rw [(hg_deriv u).deriv]; linarith [hφ''_le u])
      have hg_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ g u := fun u hu => by
        have hg0 : g 0 = 0 := by simp [g, φ', D]
        rw [← hg0]
        exact hg_mono (le_refl (0 : ℝ)) hu hu
      -- Step 2: `h u = u ^ 2 / 8 - φ u` is nondecreasing on `[0, ∞)` with `h 0 = 0`.
      let h : ℝ → ℝ := fun u => u ^ 2 / 8 - φ u
      have hh_deriv : ∀ u : ℝ, HasDerivAt h (g u) u := fun u => by
        have h1 : HasDerivAt (fun x => x ^ 2 / 8) (2 * u / 8) u := by
          have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u ^ (2 - 1)) u := hasDerivAt_pow 2 u
          simpa using hsq.div_const 8
        have hsub := h1.sub (hφ_deriv u)
        convert hsub using 1
        dsimp only [g]; ring
      have hh_mono : MonotoneOn h (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ => (hh_deriv u).continuousAt.continuousWithinAt)
          (fun u _ => (hh_deriv u).differentiableAt.differentiableWithinAt)
          (fun u hu => by
            rw [interior_Ici] at hu
            rw [(hh_deriv u).deriv]
            exact hg_nonneg u hu.le)
      have hφ_le : φ s ≤ s ^ 2 / 8 := by
        have hh0 : h 0 = 0 := by simp [h, φ, D]
        have hle := hh_mono (le_refl (0 : ℝ)) hs hs
        rw [hh0] at hle
        dsimp only [h] at hle
        linarith
      have hexp_φ : Real.exp (φ s) = (1 - p) * Real.exp (s * p) + p * Real.exp (s * (p - 1)) := by
        dsimp only [φ, D]
        rw [Real.exp_add, Real.exp_log (hD_pos s), mul_add, mul_comm (Real.exp (s * p)) (1 - p)]
        congr 1
        rw [← mul_assoc, mul_comm (Real.exp (s * p)) p, mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [← hexp_φ]
      exact Real.exp_le_exp.mpr hφ_le

/-- **Hoeffding lower tail for a finite product of uniform distributions**: for independent
uniform coordinates `f : ∀ i : ι, α i` and scores `score i : α i → [0, 1]` with coordinate means
`μ i`, the probability that `∑ i, score i (f i) ≤ ∑ i, μ i - |ι| * γ` is at most
`exp (-2 * |ι| * γ ^ 2)`. -/
private theorem hoeffding_uniform_pi_lower_tail {ι : Type*} [Fintype ι] [DecidableEq ι]
    {α : ι → Type*} [∀ i, Fintype (α i)] [∀ i, Nonempty (α i)]
    (score : ∀ i, α i → ℝ) (hscore : ∀ i x, 0 ≤ score i x ∧ score i x ≤ 1)
    {γ : ℝ} (hγ : 0 ≤ γ) :
    ((PMF.uniformOfFintype (∀ i, α i)).toOuterMeasure
      {f | ∑ i, score i (f i) ≤
        (∑ i, ∑ x : α i, (PMF.uniformOfFintype (α i) x).toReal * score i x) -
          (Fintype.card ι : ℝ) * γ}).toReal ≤
      Real.exp (-2 * (Fintype.card ι : ℝ) * γ ^ 2) := by
  classical
  let μ : ι → ℝ := fun i => ∑ x : α i, (PMF.uniformOfFintype (α i) x).toReal * score i x
  have hμ_eq : ∀ i, μ i = (∑ x : α i, score i x) / (Fintype.card (α i) : ℝ) := fun i => by
    simp only [μ, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, div_eq_inv_mul]
  have hμ_bounds : ∀ i, 0 ≤ μ i ∧ μ i ≤ 1 := fun i => by
    rw [hμ_eq i]
    have hcard_pos : (0 : ℝ) < Fintype.card (α i) := by exact_mod_cast Fintype.card_pos (α := α i)
    refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => (hscore i x).1) hcard_pos.le, ?_⟩
    rw [div_le_one hcard_pos]
    exact (Finset.sum_le_card_nsmul Finset.univ _ 1 fun x _ => (hscore i x).2).trans (by simp)
  let s : ℝ := 4 * γ
  have hs : 0 ≤ s := by dsimp only [s]; positivity
  -- Single-coordinate MGF bound via convexity of `exp` and `hoeffding_bernoulli_mgf`.
  have hcoord_mgf : ∀ i : ι,
      (∑ x : α i, Real.exp (-s * (score i x - μ i))) / (Fintype.card (α i) : ℝ) ≤
        Real.exp (s ^ 2 / 8) := fun i => by
    have hcard_pos : (0 : ℝ) < Fintype.card (α i) := by exact_mod_cast Fintype.card_pos (α := α i)
    have hpt : ∀ x : α i,
        Real.exp (-s * (score i x - μ i)) ≤
          (1 - score i x) * Real.exp (s * μ i) + score i x * Real.exp (s * (μ i - 1)) := fun x => by
      have h0 := (hscore i x).1
      have h1 := (hscore i x).2
      have hconv := convexOn_exp.2 (Set.mem_univ (s * μ i)) (Set.mem_univ (s * (μ i - 1)))
        (sub_nonneg.mpr h1) h0 (by ring : (1 - score i x) + score i x = 1)
      have harg : (1 - score i x) • (s * μ i) + score i x • (s * (μ i - 1)) =
          -s * (score i x - μ i) := by
        simp only [smul_eq_mul]; ring
      rw [harg] at hconv
      simpa [smul_eq_mul] using hconv
    have hsum_le : (∑ x : α i, Real.exp (-s * (score i x - μ i))) / (Fintype.card (α i) : ℝ) ≤
        (1 - μ i) * Real.exp (s * μ i) + μ i * Real.exp (s * (μ i - 1)) := by
      rw [div_le_iff₀ hcard_pos]
      calc ∑ x : α i, Real.exp (-s * (score i x - μ i))
          ≤ ∑ x : α i, ((1 - score i x) * Real.exp (s * μ i) +
              score i x * Real.exp (s * (μ i - 1))) := Finset.sum_le_sum fun x _ => hpt x
        _ = ((Fintype.card (α i) : ℝ) - ∑ x : α i, score i x) * Real.exp (s * μ i) +
              (∑ x : α i, score i x) * Real.exp (s * (μ i - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
              Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
        _ = ((1 - μ i) * Real.exp (s * μ i) + μ i * Real.exp (s * (μ i - 1))) *
              (Fintype.card (α i) : ℝ) := by
            rw [hμ_eq i]
            field_simp [hcard_pos.ne']
    exact hsum_le.trans (hoeffding_bernoulli_mgf (hμ_bounds i).1 (hμ_bounds i).2 hs)
  -- Product over all coordinates `i : ι`.
  have hprod_mgf :
      (∑ f : ∀ i, α i, Real.exp (-s * ((∑ i, score i (f i)) - ∑ i, μ i))) /
        (Fintype.card (∀ i, α i) : ℝ) ≤
      Real.exp ((Fintype.card ι : ℝ) * (s ^ 2 / 8)) := by
    have hsplit : ∀ f : ∀ i, α i,
        Real.exp (-s * ((∑ i, score i (f i)) - ∑ i, μ i)) =
          ∏ i : ι, Real.exp (-s * (score i (f i) - μ i)) := fun f => by
      rw [← Real.exp_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    simp_rw [hsplit]
    have hps := (Fintype.prod_sum (fun i x => Real.exp (-s * (score i x - μ i)))).symm
    rw [hps, Fintype.card_pi, Nat.cast_prod, ← Finset.prod_div_distrib]
    calc ∏ i : ι, ((∑ x : α i, Real.exp (-s * (score i x - μ i))) / (Fintype.card (α i) : ℝ))
        ≤ ∏ _ : ι, Real.exp (s ^ 2 / 8) :=
          Finset.prod_le_prod₀ (fun i _ => div_nonneg
            (Finset.sum_nonneg fun x _ => (Real.exp_pos _).le) (Nat.cast_nonneg _))
            (fun i _ => hcoord_mgf i)
      _ = Real.exp ((Fintype.card ι : ℝ) * (s ^ 2 / 8)) := by
          rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  -- Apply Markov's inequality on the bad event.
  let E : Set (∀ i, α i) :=
    {f | ∑ i, score i (f i) ≤ (∑ i, μ i) - (Fintype.card ι : ℝ) * γ}
  let Efin : Finset (∀ i, α i) := Finset.univ.filter (· ∈ E)
  have hprob : ((PMF.uniformOfFintype (∀ i, α i)).toOuterMeasure E).toReal =
      (Efin.card : ℝ) / (Fintype.card (∀ i, α i) : ℝ) := by
    rw [PMF.toOuterMeasure_uniformOfFintype_toReal]
  rw [hprob]
  have hcard_tot_pos : (0 : ℝ) < Fintype.card (∀ i, α i) := by
    exact_mod_cast Fintype.card_pos (α := ∀ i, α i)
  have hmarkov : (Efin.card : ℝ) * Real.exp (s * ((Fintype.card ι : ℝ) * γ)) ≤
      ∑ f : ∀ i, α i, Real.exp (-s * ((∑ i, score i (f i)) - ∑ i, μ i)) := by
    calc (Efin.card : ℝ) * Real.exp (s * ((Fintype.card ι : ℝ) * γ))
        = ∑ _ ∈ Efin, Real.exp (s * ((Fintype.card ι : ℝ) * γ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ f ∈ Efin, Real.exp (-s * ((∑ i, score i (f i)) - ∑ i, μ i)) := by
          refine Finset.sum_le_sum fun f hf => Real.exp_le_exp.mpr ?_
          have hmem : ∑ i, score i (f i) ≤ (∑ i, μ i) - (Fintype.card ι : ℝ) * γ :=
            (Finset.mem_filter.mp hf).2
          nlinarith
      _ ≤ ∑ f : ∀ i, α i, Real.exp (-s * ((∑ i, score i (f i)) - ∑ i, μ i)) :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => (Real.exp_pos _).le
  have hdiv : (Efin.card : ℝ) / (Fintype.card (∀ i, α i) : ℝ) *
      Real.exp (s * ((Fintype.card ι : ℝ) * γ)) ≤
      Real.exp ((Fintype.card ι : ℝ) * (s ^ 2 / 8)) := by
    rw [div_mul_eq_mul_div]
    exact (div_le_div_of_nonneg_right hmarkov hcard_tot_pos.le).trans hprod_mgf
  calc (Efin.card : ℝ) / (Fintype.card (∀ i, α i) : ℝ)
      ≤ Real.exp ((Fintype.card ι : ℝ) * (s ^ 2 / 8)) /
          Real.exp (s * ((Fintype.card ι : ℝ) * γ)) :=
        (le_div_iff₀ (Real.exp_pos _)).mpr hdiv
    _ = Real.exp ((Fintype.card ι : ℝ) * (s ^ 2 / 8) - s * ((Fintype.card ι : ℝ) * γ)) :=
        (Real.exp_sub _ _).symm
    _ = Real.exp (-2 * (Fintype.card ι : ℝ) * γ ^ 2) := by
        congr 1; dsimp only [s]; ring

end FiniteHoeffding

/-! ### Independent Block Projection for Same-Parity Layers -/

section ParityBlocks

/-- Set of coordinates of `π` read by layer `i`. -/
private def blockCoords {d : ℕ} (i : Fin d) : Finset (Fin d) :=
  if h : i.val = 0 then {i} else {⟨i.val - 1, by omega⟩, i}

/-- Coordinate type for layer `i`: assignments `blockCoords i → Fin 2`. -/
private abbrev BlockTy {d : ℕ} (i : Fin d) : Type :=
  blockCoords i → Fin 2

/-- Read the coordinate(s) of `π` determining the edge `(π(i-1), π(i))` at layer `i`. -/
private def blockRead {d : ℕ} (π : Fin d → Fin 2) (i : Fin d) : BlockTy i :=
  fun j => π j.1

/-- Reconstruct the path edge `(π(i-1), π(i))` from `blockRead π i`. -/
private def blockEdge {d : ℕ} (i : Fin d) (b : BlockTy i) : Fin 2 × Fin 2 :=
  if h : i.val = 0 then
    (0, b ⟨i, by simp [blockCoords, h]⟩)
  else
    (b ⟨⟨i.val - 1, by omega⟩, by simp [blockCoords, h]⟩, b ⟨i, by simp [blockCoords, h]⟩)

private theorem blockEdge_blockRead {d : ℕ} (π : Fin d → Fin 2) (i : Fin d) :
    blockEdge i (blockRead π i) = (pathVertex π i.castSucc, pathVertex π i.succ) := by
  dsimp only [blockEdge, blockRead]
  split_ifs with h
  · have hi0 : i.castSucc = 0 := Fin.ext h
    rw [hi0, pathVertex_zero, pathVertex_succ]
  · have hic : i.castSucc = (⟨i.val - 1, by omega⟩ : Fin d).succ := by
      ext; simp; omega
    rw [hic, pathVertex_succ, pathVertex_succ]

private theorem card_blockCoords_le_two {d : ℕ} (i : Fin d) : (blockCoords i).card ≤ 2 := by
  dsimp only [blockCoords]
  split_ifs
  · simp
  · exact Finset.card_le_two

private theorem disjoint_blockCoords_of_same_parity {d : ℕ} {par : ℕ} {i₁ i₂ : Fin d}
    (h1 : i₁.val % 2 = par) (h2 : i₂.val % 2 = par) (hne : i₁ ≠ i₂) :
    Disjoint (blockCoords i₁) (blockCoords i₂) := by
  rw [Finset.disjoint_left]
  intro j hj₁ hj₂
  have hval : ∀ {i : Fin d},
      j ∈ blockCoords i → j.val = i.val ∨ (0 < i.val ∧ j.val + 1 = i.val) := by
    intro i hj
    dsimp only [blockCoords] at hj
    split_ifs at hj with hi
    · left; exact congrArg Fin.val (Finset.mem_singleton.mp hj)
    · rcases Finset.mem_insert.mp hj with h' | h'
      · right; refine ⟨by omega, ?_⟩
        have := congrArg Fin.val h'; simp at this; omega
      · left; exact congrArg Fin.val (Finset.mem_singleton.mp h')
  rcases hval hj₁ with e1 | ⟨p1, e1⟩ <;> rcases hval hj₂ with e2 | ⟨p2, e2⟩
  · exact hne (Fin.ext (by omega))
  · omega
  · omega
  · exact hne (Fin.ext (by omega))

/-- For any set `J` of layers of the same parity, the tuple `(blockRead π i)_{i ∈ J}` is
uniformly distributed on `(i : J) → BlockTy i.1`. -/
private theorem uniform_map_blockRead {d : ℕ} {par : ℕ} (J : Finset (Fin d))
    (hpar : ∀ i ∈ J, i.val % 2 = par) :
    (PMF.uniformOfFintype (Fin d → Fin 2)).map (fun π (i : J) => blockRead π i.1) =
      PMF.uniformOfFintype ((i : J) → BlockTy i.1) := by
  classical
  have hdisj : (J : Set (Fin d)).Pairwise (Disjoint on blockCoords) := fun i₁ hi₁ i₂ hi₂ hne =>
    disjoint_blockCoords_of_same_parity (hpar i₁ hi₁) (hpar i₂ hi₂) hne
  let U : Finset (Fin d) := J.biUnion blockCoords
  have hmemU : ∀ (i : J) (j : Fin d), j ∈ blockCoords i.1 → j ∈ U := fun i j hj =>
    Finset.mem_biUnion.mpr ⟨i.1, i.2, hj⟩
  let toBlocks : (U → Fin 2) → ((i : J) → BlockTy i.1) := fun f i j =>
    f ⟨j.1, hmemU i j.1 j.2⟩
  have hbij : Function.Bijective toBlocks := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro f₁ f₂ heq
      funext ⟨j, hj⟩
      obtain ⟨i, hiJ, hji⟩ := Finset.mem_biUnion.mp hj
      exact congrFun (congrFun heq ⟨i, hiJ⟩) ⟨j, hji⟩
    · rw [Fintype.card_fun, Fintype.card_pi, Fintype.card_coe, Fintype.card_fin]
      have hcardU : U.card = ∑ i ∈ J, (blockCoords i).card := Finset.card_biUnion hdisj
      rw [hcardU, Finset.prod_coe_sort J (fun i => Fintype.card (BlockTy i)),
        ← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp [BlockTy]
  let e : (U → Fin 2) ≃ ((i : J) → BlockTy i.1) := Equiv.ofBijective toBlocks hbij
  have hcomp : (fun (π : Fin d → Fin 2) (i : J) => blockRead π i.1) = e ∘ U.restrict := rfl
  rw [hcomp, ← _root_.PMF.map_comp, PMF.uniformOfFintype_pi_map_restrict U,
    PMF.uniformOfFintype_map_equiv e]

/-- Witness block assignment achieving a specific reachable edge `(u, v)` at layer `i`. -/
private def hitBlock {d : ℕ} (i : Fin d) (u v : Fin 2) : BlockTy i :=
  fun j => if j.1 = i then v else u

private theorem blockEdge_hitBlock {d : ℕ} (i : Fin d) (u v : Fin 2)
    (hreach : i.val = 0 → u = 0) : blockEdge i (hitBlock i u v) = (u, v) := by
  by_cases h : i.val = 0
  · simp [blockEdge, hitBlock, h, hreach h]
  · have hne : (⟨i.val - 1, by omega⟩ : Fin d) ≠ i := by
      intro heq; have := congrArg Fin.val heq; simp at this; omega
    simp [blockEdge, hitBlock, h, hne]

/-- Probability of hitting a specific reachable edge `(u, v)` at layer `i` under
`uniformOfFintype (BlockTy i)` is at least `1/4`. -/
private theorem mean_hit_edge_ge_quarter {d : ℕ} (i : Fin d) (u v : Fin 2)
    (hreach : i.val = 0 → u = 0) :
    (1 : ℝ) / 4 ≤ ∑ b : BlockTy i,
      (PMF.uniformOfFintype (BlockTy i) b).toReal *
        (if blockEdge i b = (u, v) then (1 : ℝ) else 0) := by
  have hle := Finset.single_le_sum
    (f := fun b : BlockTy i =>
      (PMF.uniformOfFintype (BlockTy i) b).toReal *
        (if blockEdge i b = (u, v) then (1 : ℝ) else 0))
    (fun b _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    (Finset.mem_univ (hitBlock i u v))
  conv_lhs at hle =>
    rw [blockEdge_hitBlock i u v hreach]
    simp only [↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hcard : Fintype.card (BlockTy i) ≤ 4 := by
    simp only [BlockTy, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    calc 2 ^ (blockCoords i).card
        ≤ 2 ^ 2 := Nat.pow_le_pow_right (by decide) (card_blockCoords_le_two i)
      _ = 4 := by norm_num
  have hpos : (0 : ℝ) < Fintype.card (BlockTy i) := by
    exact_mod_cast Fintype.card_pos (α := BlockTy i)
  have hinv : (1 : ℝ) / 4 ≤ (Fintype.card (BlockTy i) : ℝ)⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) hpos]
    exact_mod_cast hcard
  exact hinv.trans hle

/-- Probability of hitting a specific reachable edge `(u, v)` AND `a_i = true` under
`uniformOfFintype (BlockTy i × Bool)` is at least `1/8`. -/
private theorem mean_hit_edge_active_ge_eighth {d : ℕ} (i : Fin d) (u v : Fin 2)
    (hreach : i.val = 0 → u = 0) :
    (1 : ℝ) / 8 ≤ ∑ ba : BlockTy i × Bool,
      (PMF.uniformOfFintype (BlockTy i × Bool) ba).toReal *
        (if blockEdge i ba.1 = (u, v) ∧ ba.2 = true then (1 : ℝ) else 0) := by
  have hle := Finset.single_le_sum
    (f := fun ba : BlockTy i × Bool =>
      (PMF.uniformOfFintype (BlockTy i × Bool) ba).toReal *
        (if blockEdge i ba.1 = (u, v) ∧ ba.2 = true then (1 : ℝ) else 0))
    (fun ba _ => mul_nonneg ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
    (Finset.mem_univ (hitBlock i u v, true))
  conv_lhs at hle =>
    rw [blockEdge_hitBlock i u v hreach]
    simp only [and_self, ↓reduceIte, mul_one, PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast]
  have hcard : Fintype.card (BlockTy i × Bool) ≤ 8 := by
    rw [Fintype.card_prod, Fintype.card_bool]
    simp only [BlockTy, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
    have h1 : 2 ^ (blockCoords i).card ≤ 2 ^ 2 :=
      Nat.pow_le_pow_right (by decide) (card_blockCoords_le_two i)
    omega
  have hpos : (0 : ℝ) < Fintype.card (BlockTy i × Bool) := by
    exact_mod_cast Fintype.card_pos (α := BlockTy i × Bool)
  have hinv : (1 : ℝ) / 8 ≤ (Fintype.card (BlockTy i × Bool) : ℝ)⁻¹ := by
    rw [one_div, inv_le_inv₀ (by norm_num) hpos]
    exact_mod_cast hcard
  exact hinv.trans hle

end ParityBlocks

/-! ### Claim 18 (`cl:many-color-paths`) and Lemma 17, Part 2 (`sec:p2`) -/

section Part2TProduct

/-- The set `C_π^d` of colors appearing along the path defined by `π`. -/
def pathColors {d t : ℕ} (χ : Fin d × Fin 2 × Fin 2 → Fin t) (π : Fin d → Fin 2) :
    Finset (Fin t) :=
  Finset.univ.image fun i : Fin d => χ (i, pathVertex π i.castSucc, pathVertex π i.succ)

/-- **Claim 18 (`cl:many-color-paths`)**: for any surjective coloring `χ : X → Fin t` (`d ≥ 1`),
the probability over uniform `π : Fin d → Fin 2` that `|C_π^d| ≤ t / 100` is at most
`exp(-(32 / 5625) * t)`. -/
theorem prob_pathColors_le {d t : ℕ} (hd : 1 ≤ d)
    (χ : Fin d × Fin 2 × Fin 2 → Fin t) (hsurj : Function.Surjective χ) :
    ((PMF.uniformOfFintype (Fin d → Fin 2)).toOuterMeasure
      {π | ((pathColors χ π).card : ℝ) ≤ (t : ℝ) / 100}).toReal ≤
      Real.exp (-(32 / 5625 : ℝ) * t) := by
  classical
  by_cases ht100 : t < 100
  · have hempty : {π : Fin d → Fin 2 | ((pathColors χ π).card : ℝ) ≤ (t : ℝ) / 100} = ∅ := by
      ext π
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
      have hne : (pathColors χ π).Nonempty :=
        ⟨χ (⟨0, hd⟩, pathVertex π (⟨0, hd⟩ : Fin d).castSucc,
            pathVertex π (⟨0, hd⟩ : Fin d).succ),
          Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have h1 : (1 : ℝ) ≤ (pathColors χ π).card := by exact_mod_cast Finset.card_pos.mpr hne
      have htR : (t : ℝ) < 100 := by exact_mod_cast ht100
      linarith
    have h0 : (PMF.uniformOfFintype (Fin d → Fin 2)).toOuterMeasure ∅ = 0 :=
      MeasureTheory.OuterMeasure.empty _
    rw [hempty, h0, ENNReal.toReal_zero]
    exact (Real.exp_pos _).le
  · push Not at ht100
    let R : Finset (Fin d × Fin 2 × Fin 2) :=
      Finset.univ.filter fun x => x.1.val = 0 → x.2.1 = 0
    have hR_compl : (Finset.univ \ R).card ≤ 2 := by
      let bad : Finset (Fin d × Fin 2 × Fin 2) :=
        {(⟨0, hd⟩, 1, 0), (⟨0, hd⟩, 1, 1)}
      have hsub : Finset.univ \ R ⊆ bad := by
        intro ⟨i, u, v⟩ h
        simp only [R, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
          not_forall] at h
        obtain ⟨hi0, hu0⟩ := h
        have hi : i = ⟨0, hd⟩ := Fin.ext hi0
        have hu : u = 1 := by fin_cases u <;> simp_all
        subst hi; subst hu
        fin_cases v <;> simp [bad]
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
    have hR_colors : t - 2 ≤ (R.image χ).card := by
      have hall : Finset.univ.image χ = (Finset.univ : Finset (Fin t)) := by
        ext c; simp only [Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨fun _ => trivial, fun _ => hsurj c⟩
      have hunion : R ∪ (Finset.univ \ R) = Finset.univ := Finset.union_sdiff_of_subset
        (Finset.subset_univ _)
      have h1 : t ≤ (R.image χ).card + ((Finset.univ \ R).image χ).card := by
        calc t = (Finset.univ : Finset (Fin t)).card := by simp
          _ = (Finset.univ.image χ).card := by rw [hall]
          _ = ((R ∪ (Finset.univ \ R)).image χ).card := by rw [hunion]
          _ = (R.image χ ∪ (Finset.univ \ R).image χ).card := by rw [Finset.image_union]
          _ ≤ (R.image χ).card + ((Finset.univ \ R).image χ).card := Finset.card_union_le _ _
      have h2 : ((Finset.univ \ R).image χ).card ≤ 2 :=
        Finset.card_image_le.trans hR_compl
      omega
    let R0 := R.filter fun x => x.1.val % 2 = 0
    let R1 := R.filter fun x => x.1.val % 2 = 1
    have hR_split : R = R0 ∪ R1 := by
      ext x; simp only [R0, R1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hx; rcases Nat.mod_two_eq_zero_or_one x.1.val with h | h <;> simp [hx, h]
      · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    have hpar_ex : ∃ par : ℕ, par < 2 ∧
        t - 2 ≤ 2 * ((R.filter fun x => x.1.val % 2 = par).image χ).card := by
      have hsum : (R.image χ).card ≤ (R0.image χ).card + (R1.image χ).card := by
        rw [hR_split, Finset.image_union]; exact Finset.card_union_le _ _
      by_cases hle : (R1.image χ).card ≤ (R0.image χ).card
      · exact ⟨0, by omega, by change t - 2 ≤ 2 * (R0.image χ).card; omega⟩
      · exact ⟨1, by omega, by change t - 2 ≤ 2 * (R1.image χ).card; omega⟩
    obtain ⟨par, _, hCpar⟩ := hpar_ex
    let Rp := R.filter fun x => x.1.val % 2 = par
    let Cpar := Rp.image χ
    have hmin_layer : ∀ c ∈ Cpar, ∃ i : Fin d,
        (∃ u v, (i, u, v) ∈ Rp ∧ χ (i, u, v) = c) ∧
        ∀ i' : Fin d, (∃ u v, (i', u, v) ∈ Rp ∧ χ (i', u, v) = c) → i ≤ i' := by
      intro c hc
      let S_c : Finset (Fin d) :=
        Finset.univ.filter fun i => ∃ u v, (i, u, v) ∈ Rp ∧ χ (i, u, v) = c
      have hne : S_c.Nonempty := by
        obtain ⟨⟨i, u, v⟩, hx, rfl⟩ := Finset.mem_image.mp hc
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, v, hx, rfl⟩⟩
      obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S_c id hne
      exact ⟨i, (Finset.mem_filter.mp hi).2, fun i' hi' =>
        hmin i' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)⟩
    let firstLayer : Cpar → Fin d := fun c => (hmin_layer c.1 c.2).choose
    let J : Finset (Fin d) := Finset.univ.image firstLayer
    have hJ_par : ∀ i ∈ J, i.val % 2 = par := by
      intro i hi
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hi
      obtain ⟨⟨u, v, hRp, _⟩, _⟩ := (hmin_layer c.1 c.2).choose_spec
      exact (Finset.mem_filter.mp hRp).2
    have hJ_card : t - 2 ≤ 8 * J.card := by
      have hfiber : ∀ i ∈ J, (Finset.univ.filter fun c : Cpar => firstLayer c = i).card ≤ 4 := by
        intro i _
        let layerColors : Finset (Fin t) :=
          (Finset.univ : Finset (Fin 2 × Fin 2)).image fun uv => χ (i, uv.1, uv.2)
        have hsub : (Finset.univ.filter fun c : Cpar => firstLayer c = i).image Subtype.val ⊆
            layerColors := by
          intro c hc
          obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hc
          have hfl : firstLayer c' = i := (Finset.mem_filter.mp hc').2
          obtain ⟨⟨u, v, _, hχ⟩, _⟩ := (hmin_layer c'.1 c'.2).choose_spec
          rw [show (hmin_layer c'.1 c'.2).choose = i from hfl] at hχ
          exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, hχ⟩
        calc (Finset.univ.filter fun c : Cpar => firstLayer c = i).card
            = ((Finset.univ.filter fun c : Cpar => firstLayer c = i).image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ layerColors.card := Finset.card_le_card hsub
          _ ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card := Finset.card_image_le
          _ = 4 := by decide
      have hC_le : Cpar.card ≤ 4 * J.card := by
        calc Cpar.card = (Finset.univ : Finset Cpar).card := by simp
          _ = ∑ i ∈ J, (Finset.univ.filter fun c : Cpar => firstLayer c = i).card := by
              rw [Finset.card_eq_sum_card_fiberwise (fun c _ =>
                Finset.mem_image_of_mem firstLayer (Finset.mem_univ c))]
          _ ≤ ∑ _ ∈ J, 4 := Finset.sum_le_sum fun i hi => hfiber i hi
          _ = 4 * J.card := by simp [mul_comm]
      change t - 2 ≤ 2 * Cpar.card at hCpar
      omega
    have hpick : ∀ i : J, ∃ (c : Cpar) (u v : Fin 2),
        firstLayer c = i.1 ∧ (i.1, u, v) ∈ Rp ∧ χ (i.1, u, v) = c.1 := by
      intro i
      obtain ⟨c, _, hci⟩ := Finset.mem_image.mp i.2
      obtain ⟨⟨u, v, hRp, hχ⟩, _⟩ := (hmin_layer c.1 c.2).choose_spec
      change firstLayer c = i.1 at hci
      rw [show (hmin_layer c.1 c.2).choose = i.1 from hci] at hRp hχ
      exact ⟨c, u, v, hci, hRp, hχ⟩
    choose γ u v hγ_fl huv_Rp huv_χ using hpick
    have hγ_inj : Function.Injective (fun i : J => (γ i).1) := fun i₁ i₂ heq => by
      have h1 : γ i₁ = γ i₂ := Subtype.ext heq
      exact Subtype.ext ((hγ_fl i₁).symm.trans ((congrArg firstLayer h1).trans (hγ_fl i₂)))
    let score : ∀ i : J, BlockTy i.1 → ℝ := fun i b =>
      if blockEdge i.1 b = (u i, v i) then 1 else 0
    have hscore_sum_le : ∀ π : Fin d → Fin 2,
        ∑ i : J, score i (blockRead π i.1) ≤ (pathColors χ π).card := by
      intro π
      let hit : Finset J := Finset.univ.filter fun i : J =>
        blockEdge i.1 (blockRead π i.1) = (u i, v i)
      have hsum_eq : (∑ i : J, score i (blockRead π i.1)) = (hit.card : ℝ) := by
        simp [score, hit, Finset.sum_boole]
      rw [hsum_eq]
      have hsub : hit.image (fun i : J => (γ i).1) ⊆ pathColors χ π := by
        intro c hc
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hc
        have hedge : (pathVertex π i.1.castSucc, pathVertex π i.1.succ) = (u i, v i) := by
          rw [← blockEdge_blockRead]; exact (Finset.mem_filter.mp hi).2
        have h1 : pathVertex π i.1.castSucc = u i := congrArg Prod.fst hedge
        have h2 : pathVertex π i.1.succ = v i := congrArg Prod.snd hedge
        refine Finset.mem_image.mpr ⟨i.1, Finset.mem_univ _, ?_⟩
        rw [h1, h2, huv_χ i]
      exact_mod_cast (Finset.card_image_of_injective hit hγ_inj).symm.trans_le
        (Finset.card_le_card hsub)
    have hmean : (Fintype.card J : ℝ) / 4 ≤ ∑ i : J, ∑ b : BlockTy i.1,
        (PMF.uniformOfFintype (BlockTy i.1) b).toReal * score i b := by
      calc (Fintype.card J : ℝ) / 4
          = ∑ _ : J, (1 : ℝ) / 4 := by simp [div_eq_mul_inv]
        _ ≤ ∑ i : J, ∑ b : BlockTy i.1,
              (PMF.uniformOfFintype (BlockTy i.1) b).toReal * score i b :=
            Finset.sum_le_sum fun i _ =>
              mean_hit_edge_ge_quarter i.1 (u i) (v i)
                (Finset.mem_filter.mp (Finset.mem_filter.mp (huv_Rp i)).1).2
    have hJ_pos : 13 ≤ J.card := by omega
    have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
    have ht_le_J : (t : ℝ) / 100 ≤ (9 / 100 : ℝ) * (Fintype.card J : ℝ) := by
      rw [hcardJ]
      have h1nat : t ≤ 8 * J.card + 2 := by omega
      have h1 : (t : ℝ) ≤ 8 * (J.card : ℝ) + 2 := by exact_mod_cast h1nat
      have h2 : (13 : ℝ) ≤ (J.card : ℝ) := by exact_mod_cast hJ_pos
      linarith
    have hsub_ev : {π : Fin d → Fin 2 | ((pathColors χ π).card : ℝ) ≤ (t : ℝ) / 100} ⊆
        (fun π (i : J) => blockRead π i.1) ⁻¹'
          {outcome | ∑ i : J, score i (outcome i) ≤
            (∑ i : J, ∑ b : BlockTy i.1,
              (PMF.uniformOfFintype (BlockTy i.1) b).toReal * score i b) -
              (Fintype.card J : ℝ) * (4 / 25 : ℝ)} := by
      intro π hπ
      simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hπ ⊢
      have := hscore_sum_le π
      linarith
    have hmono := MeasureTheory.measure_mono
      (μ := (PMF.uniformOfFintype (Fin d → Fin 2)).toOuterMeasure) hsub_ev
    have hmap : ((PMF.uniformOfFintype (Fin d → Fin 2)).toOuterMeasure
        ((fun π (i : J) => blockRead π i.1) ⁻¹'
          {outcome | ∑ i : J, score i (outcome i) ≤
            (∑ i : J, ∑ b : BlockTy i.1,
              (PMF.uniformOfFintype (BlockTy i.1) b).toReal * score i b) -
              (Fintype.card J : ℝ) * (4 / 25 : ℝ)})) =
        (PMF.uniformOfFintype ((i : J) → BlockTy i.1)).toOuterMeasure
          {outcome | ∑ i : J, score i (outcome i) ≤
            (∑ i : J, ∑ b : BlockTy i.1,
              (PMF.uniformOfFintype (BlockTy i.1) b).toReal * score i b) -
              (Fintype.card J : ℝ) * (4 / 25 : ℝ)} := by
      rw [← uniform_map_blockRead J hJ_par, PMF.toOuterMeasure_map_apply]
    have hhoeff := hoeffding_uniform_pi_lower_tail score
      (fun i b => by dsimp only [score]; split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 4 / 25)
    calc ((PMF.uniformOfFintype (Fin d → Fin 2)).toOuterMeasure
            {π | ((pathColors χ π).card : ℝ) ≤ (t : ℝ) / 100}).toReal
        ≤ ((PMF.uniformOfFintype ((i : J) → BlockTy i.1)).toOuterMeasure
            {outcome | ∑ i : J, score i (outcome i) ≤
              (∑ i : J, ∑ b : BlockTy i.1,
                (PMF.uniformOfFintype (BlockTy i.1) b).toReal * score i b) -
                (Fintype.card J : ℝ) * (4 / 25 : ℝ)}).toReal := by
          rw [← hmap]
          exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmono
      _ ≤ Real.exp (-2 * (Fintype.card J : ℝ) * (4 / 25 : ℝ) ^ 2) := hhoeff
      _ ≤ Real.exp (-(32 / 5625 : ℝ) * t) := by
          refine Real.exp_le_exp.mpr ?_
          rw [hcardJ] at ht_le_J ⊢
          have h1 : (t : ℝ) ≤ 9 * (J.card : ℝ) := by linarith
          linarith

/-- Parity of a `Bool`-valued function on a finite set `P`: `true` iff an odd number of `i ∈ P`
have `a i = true`. -/
private def parityOn {d : ℕ} (P : Finset (Fin d)) (a : Fin d → Bool) : Bool :=
  decide ((P.filter fun i => a i = true).card % 2 = 1)

private theorem parityOn_update {d : ℕ} (P : Finset (Fin d)) {r : Fin d} (hr : r ∈ P)
    (a : Fin d → Bool) (b : Bool) :
    parityOn P (Function.update a r b) = xor b (parityOn (P.erase r) a) := by
  have hcard : ((P.filter fun i => Function.update a r b i = true).card) =
      ((P.erase r).filter fun i => a i = true).card + if b = true then 1 else 0 := by
    have hsplit : P = insert r (P.erase r) := (Finset.insert_erase hr).symm
    have hrest : (P.erase r).filter (fun i => Function.update a r b i = true) =
        (P.erase r).filter (fun i => a i = true) := by
      refine Finset.filter_congr fun i hi => ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    conv_lhs => rw [hsplit, Finset.filter_insert]
    rw [Function.update_self, hrest]
    split_ifs with hb
    · rw [Finset.card_insert_of_notMem (by simp)]
    · simp
  simp only [parityOn, hcard]
  cases b
  · simp
  · simp only [↓reduceIte, Bool.true_xor]
    by_cases h : ((P.erase r).filter fun i => a i = true).card % 2 = 1
    · have h0 : (((P.erase r).filter fun i => a i = true).card + 1) % 2 ≠ 1 := by omega
      simp [h, h0]
    · have h1 : (((P.erase r).filter fun i => a i = true).card + 1) % 2 = 1 := by omega
      simp [h, h1]

/-- For any nonempty pairwise disjoint family of subsets `P : ι → Finset (Fin d)`, the probability
over uniform `a : Fin d → Bool` that at most `Fintype.card ι / 4` of the sets have odd parity is
at most `exp(-(Fintype.card ι) / 8)`. -/
private theorem prob_few_odd_parities_le {d : ℕ} {ι : Type*} [Fintype ι]
    (P : ι → Finset (Fin d)) (hne : ∀ c, (P c).Nonempty)
    (hdisj : Pairwise (Disjoint on P)) :
    ((PMF.uniformOfFintype (Fin d → Bool)).toOuterMeasure
      {a | ((Finset.univ.filter fun c : ι => parityOn (P c) a = true).card : ℝ) ≤
        (Fintype.card ι : ℝ) / 4}).toReal ≤
      Real.exp (-(Fintype.card ι : ℝ) / 8) := by
  classical
  choose rep hrep using hne
  have hrep_inj : Function.Injective rep := fun c₁ c₂ heq => by
    by_contra hne'
    exact Finset.disjoint_left.mp (hdisj hne') (hrep c₁) (heq ▸ hrep c₂)
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun a j =>
    if h : ∃ c : ι, rep c = j then
      xor (a j) (parityOn ((P h.choose).erase j) a)
    else a j
  have hnot_rep : ∀ (c : ι) (j : Fin d), j ∈ (P c).erase (rep c) → ¬ ∃ c' : ι, rep c' = j := by
    rintro c j hj ⟨c', rfl⟩
    by_cases hcc : c' = c
    · subst hcc; exact (Finset.mem_erase.mp hj).1 rfl
    · exact Finset.disjoint_left.mp (hdisj hcc) (hrep c') (Finset.mem_of_mem_erase hj)
  have hφ_nonrep : ∀ a c j, j ∈ (P c).erase (rep c) → φ a j = a j := fun a c j hj => by
    simp [φ, hnot_rep c j hj]
  have hφ_parity_rest : ∀ a c, parityOn ((P c).erase (rep c)) (φ a) =
      parityOn ((P c).erase (rep c)) a := fun a c => by
    have hfilt : ((P c).erase (rep c)).filter (fun j => φ a j = true) =
        ((P c).erase (rep c)).filter (fun j => a j = true) :=
      Finset.filter_congr fun j hj => by rw [hφ_nonrep a c j hj]
    simp only [parityOn, hfilt]
  have hφ_rep : ∀ a c, φ a (rep c) = parityOn (P c) a := fun a c => by
    have hex : ∃ c' : ι, rep c' = rep c := ⟨c, rfl⟩
    have hch : hex.choose = c := hrep_inj hex.choose_spec
    have hupd : Function.update a (rep c) (a (rep c)) = a := Function.update_eq_self _ _
    have hp := parityOn_update (P c) (hrep c) a (a (rep c))
    rw [hupd] at hp
    simp only [φ, hex, ↓reduceDIte, hch]
    exact hp.symm
  have hφ_invol : Function.Involutive φ := fun a => by
    funext j
    by_cases hex : ∃ c : ι, rep c = j
    · obtain ⟨c, rfl⟩ := hex
      have hch : (⟨c, rfl⟩ : ∃ c', rep c' = rep c).choose = c :=
        hrep_inj (⟨c, rfl⟩ : ∃ c', rep c' = rep c).choose_spec
      simp only [φ, show ∃ c', rep c' = rep c from ⟨c, rfl⟩, ↓reduceDIte, hch]
      rw [hφ_parity_rest a c]
      cases a (rep c) <;> cases parityOn ((P c).erase (rep c)) a <;> rfl
    · simp [φ, hex]
  let emb : ι ↪ Fin d := ⟨rep, hrep_inj⟩
  have hpush : (PMF.uniformOfFintype (Fin d → Bool)).map (fun a c => parityOn (P c) a) =
      PMF.uniformOfFintype (ι → Bool) := by
    have hcomp : (fun a c => parityOn (P c) a) = (fun b c => b (emb c)) ∘ hφ_invol.toPerm := by
      funext a c; exact (hφ_rep a c).symm
    rw [hcomp, ← _root_.PMF.map_comp, PMF.uniformOfFintype_map_equiv hφ_invol.toPerm,
      PMF.uniformOfFintype_pi_map_comp_embedding emb]
  let score : ι → Bool → ℝ := fun _ b => if b = true then 1 else 0
  have hmean : ∑ c : ι, ∑ b : Bool,
      (PMF.uniformOfFintype Bool b).toReal * score c b = (Fintype.card ι : ℝ) / 2 := by
    have h1 : ∀ c : ι, ∑ b : Bool, (PMF.uniformOfFintype Bool b).toReal * score c b = 1 / 2 :=
      fun _ => by simp [score, PMF.uniformOfFintype_apply]
    simp_rw [h1]
    simp [div_eq_mul_inv]
  have hev_eq : {a : Fin d → Bool |
        ((Finset.univ.filter fun c : ι => parityOn (P c) a = true).card : ℝ) ≤
          (Fintype.card ι : ℝ) / 4} =
      (fun a c => parityOn (P c) a) ⁻¹'
        {outcome : ι → Bool | ∑ c : ι, score c (outcome c) ≤
          (∑ c : ι, ∑ b : Bool, (PMF.uniformOfFintype Bool b).toReal * score c b) -
            (Fintype.card ι : ℝ) * (1 / 4 : ℝ)} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, hmean]
    have hsum : (∑ c : ι, score c (parityOn (P c) a)) =
        ((Finset.univ.filter fun c : ι => parityOn (P c) a = true).card : ℝ) := by
      simp [score, Finset.sum_boole]
    rw [hsum]
    constructor <;> intro h <;> linarith
  rw [hev_eq, ← PMF.toOuterMeasure_map_apply, hpush]
  have hhoeff := hoeffding_uniform_pi_lower_tail score
    (fun _ b => by dsimp only [score]; split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  exact hhoeff.trans (Real.exp_le_exp.mpr (by ring_nf; linarith))

/-- **Deterministic rank upper bound from imbalanced colors (Section 4, Part 2)**: if a
`t`-product polynomial `f` has `ℓ` factors whose restricted variable sets have odd total size
(`(|Y_i| + |Z_i|) % 2 = 1`), then `rank(M_{(Y, Z)}(f|_ρ)) ≤ 2 ^ (m - (ℓ - 1) / 2)`. -/
private theorem rank_le_of_imbalanced_tProduct {K : Type*} [Field K] {d t : ℕ} (ω : SampleSpace d)
    {X : Fin t → Finset (Fin d × Fin 2 × Fin 2)}
    {fs : Fin t → MvPolynomial (Fin d × Fin 2 × Fin 2) K}
    (hdisj : Pairwise (Disjoint on X)) (hU : Finset.univ.biUnion X = Finset.univ)
    (hvars : ∀ i, (fs i).vars ⊆ X i) :
    let ℓ := (Finset.univ.filter fun i : Fin t => (mappedVars ω (X i)).card % 2 = 1).card
    ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω (∏ i, fs i))).rank : ℝ) ≤
      (2 : ℝ) ^ ((mParam ω : ℝ) - ((ℓ : ℝ) - 1) / 2) := by
  classical
  intro ℓ
  rw [map_prod]
  let MX : Fin t → Finset (Fin d ⊕ Fin d) := fun i => mappedVars ω (X i)
  have hMdisj : ((Finset.univ : Finset (Fin t)) : Set (Fin t)).Pairwise (Disjoint on MX) :=
    fun i _ j _ hij => disjoint_mappedVars ω (hdisj hij)
  have hMunion : Finset.univ.biUnion MX = YSet ω ∪ ZSet ω := by
    rw [← mappedVars_biUnion, hU, mappedVars_univ]
  have hMvars : ∀ i ∈ (Finset.univ : Finset (Fin t)), (applyRestriction ω (fs i)).vars ⊆ MX i :=
    fun i _ => (vars_applyRestriction_subset ω (fs i)).trans
      (Finset.biUnion_subset_biUnion_of_subset_left _ (hvars i))
  rw [rank_partialDerivMatrix_prod Finset.univ hMdisj hMvars
    (by rw [hMunion]; exact Finset.subset_union_left)
    (by rw [hMunion]; exact Finset.subset_union_right)]
  have hYiZi_card : ∀ i : Fin t,
      (YSet ω ∩ MX i).card + (ZSet ω ∩ MX i).card = (MX i).card := fun i => by
    have hd : Disjoint (YSet ω ∩ MX i) (ZSet ω ∩ MX i) :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (disjoint_YSet_ZSet ω)
    rw [← Finset.card_union_of_disjoint hd, ← Finset.union_inter_distrib_right]
    have hsub : MX i ⊆ YSet ω ∪ ZSet ω := by
      rw [← hMunion]; exact Finset.subset_biUnion_of_mem MX (Finset.mem_univ i)
    rw [Finset.inter_eq_right.mpr hsub]
  have hmin_sq : ∀ i : Fin t,
      2 * min (YSet ω ∩ MX i).card (ZSet ω ∩ MX i).card ≤
        (MX i).card - if (MX i).card % 2 = 1 then 1 else 0 := fun i => by
    have hsum := hYiZi_card i
    split_ifs with hodd <;> omega
  have hrank_sq_nat :
      (∏ i : Fin t, (partialDerivMatrix (YSet ω ∩ MX i) (ZSet ω ∩ MX i)
        (applyRestriction ω (fs i))).rank) ^ 2 ≤
      2 ^ (∑ i : Fin t, ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0)) := by
    rw [← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun i _ => ?_
    have hr := rank_partialDerivMatrix_le_min (YSet ω ∩ MX i) (ZSet ω ∩ MX i)
      (applyRestriction ω (fs i))
    calc (partialDerivMatrix (YSet ω ∩ MX i) (ZSet ω ∩ MX i)
            (applyRestriction ω (fs i))).rank ^ 2
        ≤ (2 ^ min (YSet ω ∩ MX i).card (ZSet ω ∩ MX i).card) ^ 2 := Nat.pow_le_pow_left hr 2
      _ = 2 ^ (2 * min (YSet ω ∩ MX i).card (ZSet ω ∩ MX i).card) := by
          rw [← pow_mul, mul_comm]
      _ ≤ 2 ^ ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0) :=
          Nat.pow_le_pow_right (by decide) (hmin_sq i)
  have hsum_MX : ∑ i : Fin t, (MX i).card = (YSet ω).card + (ZSet ω).card := by
    rw [← Finset.card_biUnion
      (fun i _ j _ hij => hMdisj (Finset.mem_univ i) (Finset.mem_univ j) hij),
      hMunion, Finset.card_union_of_disjoint (disjoint_YSet_ZSet ω)]
  have hsum_sub :
      ∑ i : Fin t, ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0) + ℓ =
        (YSet ω).card + (ZSet ω).card := by
    rw [← hsum_MX]
    have hℓ_eq : ℓ = ∑ i : Fin t, if (MX i).card % 2 = 1 then 1 else 0 := by
      simp [ℓ, MX, Finset.sum_boole]
    rw [hℓ_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hodd <;> omega
  have hobs := obs_rho_card ω
  have hYZ_le : (YSet ω).card + (ZSet ω).card ≤ 2 * mParam ω + 1 := by
    have := hobs.2.2.2.2; omega
  have hexp_le :
      ((∑ i : Fin t, ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0) : ℕ) : ℝ) ≤
        2 * ((mParam ω : ℝ) - ((ℓ : ℝ) - 1) / 2) := by
    have h1 : ((∑ i : Fin t, ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0) : ℕ) : ℝ) +
        (ℓ : ℝ) ≤ 2 * (mParam ω : ℝ) + 1 := by
      have : ∑ i : Fin t, ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0) + ℓ ≤
          2 * mParam ω + 1 := by omega
      exact_mod_cast this
    linarith
  have hsqR : ((∏ i : Fin t, (partialDerivMatrix (YSet ω ∩ MX i) (ZSet ω ∩ MX i)
      (applyRestriction ω (fs i))).rank : ℕ) : ℝ) ^ 2 ≤
      ((2 : ℝ) ^ ((mParam ω : ℝ) - ((ℓ : ℝ) - 1) / 2)) ^ 2 := by
    have hnatR : ((∏ i : Fin t, (partialDerivMatrix (YSet ω ∩ MX i) (ZSet ω ∩ MX i)
        (applyRestriction ω (fs i))).rank : ℕ) : ℝ) ^ 2 ≤
        (2 : ℝ) ^ ((∑ i : Fin t,
          ((MX i).card - if (MX i).card % 2 = 1 then 1 else 0) : ℕ) : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hrank_sq_nat
    refine hnatR.trans ?_
    rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), Nat.cast_ofNat, mul_comm]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hexp_le
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) hsqR

/-- **Lemma 17, Part 2 (`lem:rand-rest`)**: for any `t`-product polynomial `f` over `X` (`d ≥ 1`),
the probability under `sampleDist d` that `rank(M_{(Y, Z)}(f|_ρ)) ≥ 2 ^ (m - t / 1000)` is at most
`2 * 2 ^ (-t / 2000)`. -/
theorem prob_tProduct_high_rank_le {K : Type*} [Field K] {d t : ℕ} (hd : 1 ≤ d)
    {f : MvPolynomial (Fin d × Fin 2 × Fin 2) K} (hf : IsTProduct t Finset.univ f) :
    ((sampleDist d).toOuterMeasure
      {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω f)).rank : ℝ)}).toReal ≤
      2 * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
  classical
  by_cases ht2000 : t < 2000
  · have hle1 : ((sampleDist d).toOuterMeasure
        {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) ≤
          ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω f)).rank : ℝ)}).toReal ≤
        1 := by
      have h := PMF.toOuterMeasure_le_one (sampleDist d)
        {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) ≤
          ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω f)).rank : ℝ)}
      exact (ENNReal.toReal_mono ENNReal.one_ne_top h).trans (by simp)
    have hgt1 : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
      have hexp : (0 : ℝ) ≤ 1 + -(t : ℝ) / 2000 := by
        have : (t : ℝ) < 2000 := by exact_mod_cast ht2000
        linarith
      calc (1 : ℝ) = (2 : ℝ) ^ (0 : ℝ) := (Real.rpow_zero 2).symm
        _ ≤ (2 : ℝ) ^ (1 + -(t : ℝ) / 2000) := Real.rpow_le_rpow_of_exponent_le one_le_two hexp
        _ = 2 * (2 : ℝ) ^ (-(t : ℝ) / 2000) := by rw [Real.rpow_add two_pos, Real.rpow_one]
    exact hle1.trans hgt1
  · push Not at ht2000
    obtain ⟨X, fs, hdisj, hU, hne, -, hvars, rfl⟩ := hf
    have hmem_ex : ∀ x : Fin d × Fin 2 × Fin 2, ∃ i : Fin t, x ∈ X i := fun x => by
      have hx : x ∈ Finset.univ.biUnion X := by rw [hU]; exact Finset.mem_univ x
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx
      exact ⟨i, hxi⟩
    let χ : Fin d × Fin 2 × Fin 2 → Fin t := fun x => (hmem_ex x).choose
    have hχ_iff : ∀ x i, χ x = i ↔ x ∈ X i := fun x i => by
      constructor
      · intro h; rw [← h]; exact (hmem_ex x).choose_spec
      · intro hx
        by_contra hne'
        exact Finset.disjoint_left.mp (hdisj hne') (hmem_ex x).choose_spec hx
    have hsurj : Function.Surjective χ := fun i => by
      obtain ⟨x, hx⟩ := hne i
      exact ⟨x, (hχ_iff x i).mpr hx⟩
    have hdist : sampleDist d =
        (PMF.uniformOfFintype (Fin d → Fin 2)).bind fun π =>
          (PMF.uniformOfFintype (Fin d → Bool)).map fun a => (π, a) :=
      sampleDist_eq_bind d
    let pre : Set (Fin d → Fin 2) := {π | (t : ℝ) / 100 < ((pathColors χ π).card : ℝ)}
    let failure : Set (SampleSpace d) :=
      {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (t : ℝ) / 1000) ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω (∏ i, fs i))).rank : ℝ)}
    have hstage2 : ∀ π ∈ (PMF.uniformOfFintype (Fin d → Fin 2)).support, π ∈ pre →
        (((PMF.uniformOfFintype (Fin d → Bool)).map fun a => (π, a)).toOuterMeasure
          failure).toReal ≤ Real.exp (-(t : ℝ) / 800) := by
      intro π _ hπ
      let P : pathColors χ π → Finset (Fin d) := fun c =>
        Finset.univ.filter fun j : Fin d =>
          χ (j, pathVertex π j.castSucc, pathVertex π j.succ) = c.1
      have hP_ne : ∀ c : pathColors χ π, (P c).Nonempty := fun c => by
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp c.2
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
      have hP_disj : Pairwise (Disjoint on P) := fun c₁ c₂ hne' => by
        rw [Function.onFun, Finset.disjoint_left]
        intro j h1 h2
        exact hne' (Subtype.ext
          ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hcard_eq : ∀ (a : Fin d → Bool) (c : pathColors χ π),
          (mappedVars (π, a) (X c.1)).card = ((P c).filter fun j => a j = true).card := by
        intro a c
        let emb : Fin d → Fin d × Fin 2 × Fin 2 := fun j =>
          (j, pathVertex π j.castSucc, pathVertex π j.succ)
        have hbi : mappedVars (π, a) (X c.1) =
            ((P c).filter fun j => a j = true).biUnion fun j =>
              (rhoVar (π, a) (emb j)).toFinset := by
          ext w
          simp only [mem_mappedVars_iff, Finset.mem_biUnion, Option.mem_toFinset, Finset.mem_filter,
            Finset.mem_univ, true_and, P, emb]
          constructor
          · rintro ⟨x, hx, hw⟩
            have hpath := (obs_rho_path_only (K := K) (π, a) x).1.mp (by rw [hw]; rfl)
            have hx_eq : x = (x.1, pathVertex π x.1.castSucc, pathVertex π x.1.succ) :=
              Prod.ext rfl (Prod.ext hpath.2.1 hpath.2.2)
            refine ⟨x.1, ⟨?_, hpath.1⟩, ?_⟩
            · rw [← hx_eq]; exact (hχ_iff x c.1).mpr hx
            · rwa [← hx_eq]
          · rintro ⟨j, ⟨hχj, haj⟩, hw⟩
            exact ⟨emb j, (hχ_iff (emb j) c.1).mp hχj, hw⟩
        rw [hbi, Finset.card_biUnion]
        · have h1 : ∀ j ∈ (P c).filter (fun j => a j = true),
              ((rhoVar (π, a) (emb j)).toFinset).card = 1 := fun j hj => by
            have haj : a j = true := (Finset.mem_filter.mp hj).2
            have hsome : (rhoVar (π, a) (emb j)).isSome :=
              (obs_rho_path_only (K := K) (π, a) (emb j)).1.mpr ⟨haj, rfl, rfl⟩
            cases hr : rhoVar (π, a) (emb j) with
            | none => rw [hr] at hsome; cases hsome
            | some w => simp
          rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
        · intro j₁ _ j₂ _ hne'
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          have heq := obs_rho_inj (π, a) (Option.mem_toFinset.mp hw1) (Option.mem_toFinset.mp hw2)
          exact hne' (congrArg Prod.fst heq)
      have hsub_fail : (fun a => (π, a)) ⁻¹' failure ⊆
          {a : Fin d → Bool |
            ((Finset.univ.filter fun c : pathColors χ π => parityOn (P c) a = true).card : ℝ) ≤
              (Fintype.card (pathColors χ π) : ℝ) / 4} := by
        intro a ha
        by_contra hgt
        simp only [Set.mem_ofPred_eq, not_le] at hgt
        set ℓ := (Finset.univ.filter fun i : Fin t => (mappedVars (π, a) (X i)).card % 2 = 1).card
        have hℓ_ge : ((Finset.univ.filter fun c : pathColors χ π =>
            parityOn (P c) a = true).card) ≤ ℓ := by
          let img := (Finset.univ.filter fun c : pathColors χ π =>
            parityOn (P c) a = true).image Subtype.val
          have hsub : img ⊆ Finset.univ.filter fun i : Fin t =>
              (mappedVars (π, a) (X i)).card % 2 = 1 := by
            intro i hi
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hi
            have hp : parityOn (P c) a = true := (Finset.mem_filter.mp hc).2
            simp only [parityOn, decide_eq_true_eq] at hp
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hcard_eq a c]; exact hp⟩
          rw [← Finset.card_image_of_injective _ Subtype.val_injective]
          exact Finset.card_le_card hsub
        have hℓR : (t : ℝ) / 400 < (ℓ : ℝ) := by
          have hcard : (Fintype.card (pathColors χ π) : ℝ) = ((pathColors χ π).card : ℝ) := by
            rw [Fintype.card_coe]
          have hπ' : (t : ℝ) / 100 < (Fintype.card (pathColors χ π) : ℝ) := by
            rw [hcard]; exact hπ
          have hℓ_geR : ((Finset.univ.filter fun c : pathColors χ π =>
              parityOn (P c) a = true).card : ℝ) ≤ (ℓ : ℝ) := by exact_mod_cast hℓ_ge
          linarith
        have hrank_ub := rank_le_of_imbalanced_tProduct (π, a) hdisj hU hvars
        have hfail : (2 : ℝ) ^ ((mParam (π, a) : ℝ) - (t : ℝ) / 1000) ≤
            ((partialDerivMatrix (YSet (π, a)) (ZSet (π, a))
              (applyRestriction (π, a) (∏ i, fs i))).rank : ℝ) := ha
        have hlt_exp : (mParam (π, a) : ℝ) - ((ℓ : ℝ) - 1) / 2 <
            (mParam (π, a) : ℝ) - (t : ℝ) / 1000 := by
          have htR : (2000 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht2000
          linarith
        have hlt_pow : (2 : ℝ) ^ ((mParam (π, a) : ℝ) - ((ℓ : ℝ) - 1) / 2) <
            (2 : ℝ) ^ ((mParam (π, a) : ℝ) - (t : ℝ) / 1000) :=
          Real.rpow_lt_rpow_of_exponent_lt one_lt_two hlt_exp
        linarith
      rw [PMF.toOuterMeasure_map_apply]
      have h1 := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
        (MeasureTheory.measure_mono (μ := (PMF.uniformOfFintype (Fin d → Bool)).toOuterMeasure)
          hsub_fail)
      have h2 := prob_few_odd_parities_le P hP_ne hP_disj
      refine (h1.trans h2).trans (Real.exp_le_exp.mpr ?_)
      have hcard : (Fintype.card (pathColors χ π) : ℝ) = ((pathColors χ π).card : ℝ) := by
        rw [Fintype.card_coe]
      have hπ' : (t : ℝ) / 100 < (Fintype.card (pathColors χ π) : ℝ) := by
        rw [hcard]; exact hπ
      linarith
    rw [hdist]
    have hbind := PMF.toOuterMeasure_bind_failure_toReal_le
      (PMF.uniformOfFintype (Fin d → Fin 2))
      (fun π => (PMF.uniformOfFintype (Fin d → Bool)).map fun a => (π, a))
      pre failure (error := Real.exp (-(t : ℝ) / 800)) (Real.exp_pos _).le hstage2
    have hpre_compl : preᶜ =
        {π : Fin d → Fin 2 | ((pathColors χ π).card : ℝ) ≤ (t : ℝ) / 100} := by
      ext π; simp [pre]
    rw [hpre_compl] at hbind
    have hstage1 := prob_pathColors_le hd χ hsurj
    have hlog2_lt : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    have hbound1 : Real.exp (-(32 / 5625 : ℝ) * t) ≤ (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    have hbound2 : Real.exp (-(t : ℝ) / 800) ≤ (2 : ℝ) ^ (-(t : ℝ) / 2000) := by
      rw [Real.rpow_def_of_pos two_pos]
      refine Real.exp_le_exp.mpr ?_
      have htR : (0 : ℝ) ≤ t := Nat.cast_nonneg t
      nlinarith
    linarith

end Part2TProduct

/-! ### Claim 20 (`cl:many-variables`) and Lemma 17, Part 3 (`sec:p3`) -/

section Part3RSimple

/-- **Claim 20 (`cl:many-variables`)**: if `U ⊆ X` has cardinality at least `400 * r` (`r ≥ 1`),
then the probability under `sampleDist d` that `|U|_ρ| ≤ 4 * r` is at most
`exp(-(81 / 400) * r)`. -/
theorem prob_restricted_vars_le {d r : ℕ} (hr : 1 ≤ r)
    (U : Finset (Fin d × Fin 2 × Fin 2)) (hU : 400 * r ≤ U.card) :
    ((sampleDist d).toOuterMeasure
      {ω | (mappedVars ω U).card ≤ 4 * r}).toReal ≤
      Real.exp (-(81 / 400 : ℝ) * r) := by
  classical
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    subst hd0
    have : U.card = 0 := Finset.card_eq_zero.mpr (Finset.eq_empty_of_isEmpty U)
    omega
  let Ureach : Finset (Fin d × Fin 2 × Fin 2) := U.filter fun x => x.1.val = 0 → x.2.1 = 0
  have hUreach_card : 400 * r - 2 ≤ Ureach.card := by
    let bad : Finset (Fin d × Fin 2 × Fin 2) := {(⟨0, hd⟩, 1, 0), (⟨0, hd⟩, 1, 1)}
    have hsub : U \ Ureach ⊆ bad := by
      intro ⟨i, u, v⟩ h
      simp only [Ureach, Finset.mem_sdiff, Finset.mem_filter, not_and, not_forall] at h
      obtain ⟨hi0, hu0⟩ := h.2 h.1
      have hi : i = ⟨0, hd⟩ := Fin.ext hi0
      have hu : u = 1 := by fin_cases u <;> simp_all
      subst hi; subst hu
      fin_cases v <;> simp [bad]
    have hbad : (U \ Ureach).card ≤ 2 := (Finset.card_le_card hsub).trans Finset.card_le_two
    have hunion : Ureach ∪ (U \ Ureach) = U :=
      Finset.union_sdiff_of_subset (Finset.filter_subset _ U)
    have hle : U.card ≤ Ureach.card + (U \ Ureach).card := by
      conv_lhs => rw [← hunion]
      exact Finset.card_union_le Ureach (U \ Ureach)
    omega
  let T : Finset (Fin d) := Ureach.image Prod.fst
  have hT_card : 100 * r ≤ T.card := by
    have hle : Ureach.card ≤ 4 * T.card := by
      calc Ureach.card
          = ∑ i ∈ T, (Ureach.filter fun x => x.1 = i).card := by
            rw [Finset.card_eq_sum_card_fiberwise
              (fun x hx => Finset.mem_image_of_mem Prod.fst hx)]
        _ ≤ ∑ _ ∈ T, 4 := Finset.sum_le_sum fun i _ => by
            let emb : Fin 2 × Fin 2 → Fin d × Fin 2 × Fin 2 := fun uv => (i, uv)
            have hsub : (Ureach.filter fun x => x.1 = i) ⊆ Finset.univ.image emb := by
              intro ⟨j, u, v⟩ h
              have hj : j = i := (Finset.mem_filter.mp h).2
              subst hj
              exact Finset.mem_image.mpr ⟨(u, v), Finset.mem_univ _, rfl⟩
            calc (Ureach.filter fun x => x.1 = i).card
                ≤ (Finset.univ.image emb).card := Finset.card_le_card hsub
              _ ≤ (Finset.univ : Finset (Fin 2 × Fin 2)).card := Finset.card_image_le
              _ = 4 := by decide
        _ = 4 * T.card := by simp [mul_comm]
    omega
  have hpar_ex : ∃ par : ℕ, par < 2 ∧ 50 * r ≤ (T.filter fun i => i.val % 2 = par).card := by
    let T0 := T.filter fun i => i.val % 2 = 0
    let T1 := T.filter fun i => i.val % 2 = 1
    have hsplit : T = T0 ∪ T1 := by
      ext i; simp only [T0, T1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hi; rcases Nat.mod_two_eq_zero_or_one i.val with h | h <;> simp [hi, h]
      · rintro (⟨hi, _⟩ | ⟨hi, _⟩) <;> exact hi
    have hsum : T.card ≤ T0.card + T1.card := by rw [hsplit]; exact Finset.card_union_le _ _
    by_cases hle : T1.card ≤ T0.card
    · exact ⟨0, by omega, by change 50 * r ≤ T0.card; omega⟩
    · exact ⟨1, by omega, by change 50 * r ≤ T1.card; omega⟩
  obtain ⟨par, _, hJ_card⟩ := hpar_ex
  let J : Finset (Fin d) := T.filter fun i => i.val % 2 = par
  have hJ_par : ∀ i ∈ J, i.val % 2 = par := fun i hi => (Finset.mem_filter.mp hi).2
  have hpick : ∀ i : J, ∃ u v : Fin 2, (i.1, u, v) ∈ Ureach := fun i => by
    obtain ⟨⟨j, u, v⟩, hx, hj⟩ := Finset.mem_image.mp (Finset.mem_filter.mp i.2).1
    dsimp only at hj
    subst hj
    exact ⟨u, v, hx⟩
  choose u v huv using hpick
  have hpush : (sampleDist d).map (fun ω (i : J) => (blockRead ω.1 i.1, ω.2 i.1)) =
      PMF.uniformOfFintype ((i : J) → BlockTy i.1 × Bool) := by
    let emb : J ↪ Fin d := ⟨Subtype.val, Subtype.val_injective⟩
    have h1 : (sampleDist d).map (fun ω (i : J) => (blockRead ω.1 i.1, ω.2 i.1)) =
        ((PMF.uniformOfFintype (Fin d → Fin 2)).map (fun π (i : J) => blockRead π i.1)).bind
          fun B => ((PMF.uniformOfFintype (Fin d → Bool)).map (fun a (i : J) => a (emb i))).map
            fun A i => (B i, A i) := by
      have hsd : sampleDist d = (PMF.uniformOfFintype (Fin d → Fin 2)).bind fun π =>
          (PMF.uniformOfFintype (Fin d → Bool)).map fun a => (π, a) :=
        sampleDist_eq_bind d
      rw [hsd, PMF.map_bind, PMF.bind_map]
      congr 1; funext π
      dsimp only [Function.comp_apply]
      rw [_root_.PMF.map_comp, _root_.PMF.map_comp]
      rfl
    rw [h1, uniform_map_blockRead J hJ_par, PMF.uniformOfFintype_pi_map_comp_embedding emb]
    let ePair : (((i : J) → BlockTy i.1) × (J → Bool)) ≃ ((i : J) → BlockTy i.1 × Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have h2 : ((PMF.uniformOfFintype ((i : J) → BlockTy i.1)).bind fun B =>
        (PMF.uniformOfFintype (J → Bool)).map fun A i => (B i, A i)) =
        (PMF.uniformOfFintype (((i : J) → BlockTy i.1) × (J → Bool))).map ePair := by
      rw [PMF.uniformOfFintype_bind_map]
      rfl
    rw [h2, PMF.uniformOfFintype_map_equiv ePair]
  let score : ∀ i : J, BlockTy i.1 × Bool → ℝ := fun i ba =>
    if blockEdge i.1 ba.1 = (u i, v i) ∧ ba.2 = true then 1 else 0
  have hscore_le : ∀ ω : SampleSpace d,
      ∑ i : J, score i (blockRead ω.1 i.1, ω.2 i.1) ≤ ((mappedVars ω U).card : ℝ) := by
    intro ω
    let hit : Finset J := Finset.univ.filter fun i : J =>
      blockEdge i.1 (blockRead ω.1 i.1) = (u i, v i) ∧ ω.2 i.1 = true
    have hsum_eq : (∑ i : J, score i (blockRead ω.1 i.1, ω.2 i.1)) = (hit.card : ℝ) := by
      simp [score, hit, Finset.sum_boole]
    rw [hsum_eq]
    have hsub : hit.biUnion (fun i : J => (rhoVar ω (i.1, u i, v i)).toFinset) ⊆
        mappedVars ω U := by
      intro w hw
      obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp hw
      exact Finset.mem_biUnion.mpr ⟨(i.1, u i, v i), (Finset.mem_filter.mp (huv i)).1, hwi⟩
    have hcard_bi : (hit.biUnion fun i : J => (rhoVar ω (i.1, u i, v i)).toFinset).card =
        hit.card := by
      rw [Finset.card_biUnion]
      · have h1 : ∀ i ∈ hit, ((rhoVar ω (i.1, u i, v i)).toFinset).card = 1 := fun i hi => by
          obtain ⟨hedge, hai⟩ := (Finset.mem_filter.mp hi).2
          rw [blockEdge_blockRead] at hedge
          have hsome : (rhoVar ω (i.1, u i, v i)).isSome :=
            (obs_rho_path_only (K := ℚ) ω (i.1, u i, v i)).1.mpr
              ⟨hai, (congrArg Prod.fst hedge).symm, (congrArg Prod.snd hedge).symm⟩
          cases hr' : rhoVar ω (i.1, u i, v i) with
          | none => rw [hr'] at hsome; cases hsome
          | some w => simp
        rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
      · intro i₁ _ i₂ _ hne'
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        have heq := obs_rho_inj ω (Option.mem_toFinset.mp hw1) (Option.mem_toFinset.mp hw2)
        exact hne' (Subtype.ext (congrArg Prod.fst heq))
    exact_mod_cast hcard_bi ▸ Finset.card_le_card hsub
  have hmean : (Fintype.card J : ℝ) / 8 ≤ ∑ i : J, ∑ ba : BlockTy i.1 × Bool,
      (PMF.uniformOfFintype (BlockTy i.1 × Bool) ba).toReal * score i ba := by
    calc (Fintype.card J : ℝ) / 8
        = ∑ _ : J, (1 : ℝ) / 8 := by simp [div_eq_mul_inv]
      _ ≤ ∑ i : J, ∑ ba : BlockTy i.1 × Bool,
            (PMF.uniformOfFintype (BlockTy i.1 × Bool) ba).toReal * score i ba :=
          Finset.sum_le_sum fun i _ =>
            mean_hit_edge_active_ge_eighth i.1 (u i) (v i) (Finset.mem_filter.mp (huv i)).2
  have hcardJ : Fintype.card J = J.card := Fintype.card_coe J
  have hJ_geR : (50 : ℝ) * r ≤ (Fintype.card J : ℝ) := by rw [hcardJ]; exact_mod_cast hJ_card
  have hsub_ev : {ω : SampleSpace d | (mappedVars ω U).card ≤ 4 * r} ⊆
      (fun ω (i : J) => (blockRead ω.1 i.1, ω.2 i.1)) ⁻¹'
        {outcome | ∑ i : J, score i (outcome i) ≤
          (∑ i : J, ∑ ba : BlockTy i.1 × Bool,
            (PMF.uniformOfFintype (BlockTy i.1 × Bool) ba).toReal * score i ba) -
            (Fintype.card J : ℝ) * (9 / 200 : ℝ)} := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq] at hω ⊢
    have hωR : ((mappedVars ω U).card : ℝ) ≤ 4 * (r : ℝ) := by exact_mod_cast hω
    have hsc := hscore_le ω
    linarith
  have hmono := MeasureTheory.measure_mono (μ := (sampleDist d).toOuterMeasure) hsub_ev
  have hhoeff := hoeffding_uniform_pi_lower_tail score
    (fun i ba => by dsimp only [score]; split_ifs <;> norm_num) (by norm_num : (0 : ℝ) ≤ 9 / 200)
  calc ((sampleDist d).toOuterMeasure {ω | (mappedVars ω U).card ≤ 4 * r}).toReal
      ≤ ((PMF.uniformOfFintype ((i : J) → BlockTy i.1 × Bool)).toOuterMeasure
          {outcome | ∑ i : J, score i (outcome i) ≤
            (∑ i : J, ∑ ba : BlockTy i.1 × Bool,
              (PMF.uniformOfFintype (BlockTy i.1 × Bool) ba).toReal * score i ba) -
              (Fintype.card J : ℝ) * (9 / 200 : ℝ)}).toReal := by
        rw [← hpush, PMF.toOuterMeasure_map_apply]
        exact ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hmono
    _ ≤ Real.exp (-2 * (Fintype.card J : ℝ) * (9 / 200 : ℝ) ^ 2) := hhoeff
    _ ≤ Real.exp (-(81 / 400 : ℝ) * r) := by
        refine Real.exp_le_exp.mpr ?_
        linarith

/-- Split any polynomial `L` of total degree at most `1` supported on `Y' ∪ Z'` (disjoint) as
`L = L_Y + L_Z` with `L_Y.vars ⊆ Y'` and `L_Z.vars ⊆ Z'`. -/
private theorem exists_split_linear {K : Type*} [CommSemiring K] {σ : Type*} [DecidableEq σ]
    {Y' Z' : Finset σ} (hYZ : Disjoint Y' Z') {L : MvPolynomial σ K}
    (hdeg : L.totalDegree ≤ 1) (hvars : L.vars ⊆ Y' ∪ Z') :
    ∃ (Ly Lz : MvPolynomial σ K), Ly.vars ⊆ Y' ∧ Lz.vars ⊆ Z' ∧ L = Ly + Lz := by
  classical
  let Ly : MvPolynomial σ K := C (L.coeff 0) + ∑ y ∈ Y', C (L.coeff (Finsupp.single y 1)) * X y
  let Lz : MvPolynomial σ K := ∑ z ∈ Z', C (L.coeff (Finsupp.single z 1)) * X z
  refine ⟨Ly, Lz, ?_, ?_, ?_⟩
  · refine (vars_add_subset _ _).trans (Finset.union_subset (by simp) ?_)
    refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun y hy => ?_)
    exact (vars_mul _ _).trans (Finset.union_subset (by simp)
      ((vars_X_subset_singleton y).trans (Finset.singleton_subset_iff.mpr hy)))
  · refine (vars_sum_subset _ _).trans (Finset.biUnion_subset.mpr fun z hz => ?_)
    exact (vars_mul _ _).trans (Finset.union_subset (by simp)
      ((vars_X_subset_singleton z).trans (Finset.singleton_subset_iff.mpr hz)))
  · ext m
    by_cases hm0 : m = 0
    · subst hm0
      have hne0 : ∀ v : σ, (Finsupp.single v 1 : σ →₀ ℕ) ≠ 0 :=
        fun v => Finsupp.single_ne_zero.mpr one_ne_zero
      simp [Ly, Lz, AddMonoidAlgebra.coeff_add, coeff_C_mul, coeff_X, hne0]
    · by_cases hsupp : m ∈ L.support
      · have hsum_le : m.sum (fun _ k => k) ≤ 1 := (Finset.le_sup hsupp).trans hdeg
        have hne_s : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
        obtain ⟨v, hv⟩ := hne_s
        have hv1 : m v = 1 := by
          have hpos : 0 < m v := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          have hle : m v ≤ m.sum (fun _ k => k) :=
            Finset.single_le_sum (f := fun x => m x) (fun _ _ => Nat.zero_le _) hv
          omega
        have hm_eq : m = Finsupp.single v 1 := by
          ext w
          by_cases hw : w = v
          · subst hw; simp [hv1]
          · simp only [Finsupp.single_apply, Ne.symm hw, ↓reduceIte]
            by_contra hnz
            have hw_mem : w ∈ m.support := Finsupp.mem_support_iff.mpr hnz
            have hpair : m v + m w ≤ m.sum (fun _ k => k) := by
              rw [Finsupp.sum]
              have hsub : ({v, w} : Finset σ) ⊆ m.support := by
                intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx'
                · exact hv
                · rw [Finset.mem_singleton.mp hx']; exact hw_mem
              have := Finset.sum_le_sum_of_subset (f := fun x => m x) hsub
              rwa [Finset.sum_pair (Ne.symm hw)] at this
            have : 0 < m w := Nat.pos_of_ne_zero hnz
            omega
        have hv_vars : v ∈ L.vars :=
          mem_vars_of_mem_support_apply_ne_zero hsupp (by omega)
        subst hm_eq
        have h0ne : (0 : σ →₀ ℕ) ≠ Finsupp.single v 1 :=
          (Finsupp.single_ne_zero.mpr one_ne_zero).symm
        rcases Finset.mem_union.mp (hvars hv_vars) with hvY | hvZ
        · have hvNotZ : v ∉ Z' := Finset.disjoint_left.mp hYZ hvY
          simp only [Ly, Lz, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, h0ne,
            ↓reduceIte, zero_add, coeff_sum, coeff_C_mul, coeff_X]
          have hYsum : ∑ y ∈ Y', L.coeff (Finsupp.single y 1) *
              (if Finsupp.single y 1 = Finsupp.single v 1 then (1 : K) else 0) =
              L.coeff (Finsupp.single v 1) := by
            rw [Finset.sum_eq_single v]
            · simp
            · intro y _ hy
              have : Finsupp.single y 1 ≠ Finsupp.single v 1 := fun h =>
                hy (by have := DFunLike.congr_fun h y; simp [Ne.symm hy] at this)
              simp [this]
            · intro hnot; exact absurd hvY hnot
          have hZsum : ∑ z ∈ Z', L.coeff (Finsupp.single z 1) *
              (if Finsupp.single z 1 = Finsupp.single v 1 then (1 : K) else 0) = 0 := by
            refine Finset.sum_eq_zero fun z hz => ?_
            have hne' : z ≠ v := fun h => hvNotZ (h ▸ hz)
            have : Finsupp.single z 1 ≠ Finsupp.single v 1 := fun h =>
              hne' (by have := DFunLike.congr_fun h z; simp [Ne.symm hne'] at this)
            simp [this]
          rw [hYsum, hZsum, add_zero]
        · have hvNotY : v ∉ Y' := Finset.disjoint_right.mp hYZ hvZ
          simp only [Ly, Lz, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, h0ne,
            ↓reduceIte, zero_add, coeff_sum, coeff_C_mul, coeff_X]
          have hYsum : ∑ y ∈ Y', L.coeff (Finsupp.single y 1) *
              (if Finsupp.single y 1 = Finsupp.single v 1 then (1 : K) else 0) = 0 := by
            refine Finset.sum_eq_zero fun y hy => ?_
            have hne' : y ≠ v := fun h => hvNotY (h ▸ hy)
            have : Finsupp.single y 1 ≠ Finsupp.single v 1 := fun h =>
              hne' (by have := DFunLike.congr_fun h y; simp [Ne.symm hne'] at this)
            simp [this]
          have hZsum : ∑ z ∈ Z', L.coeff (Finsupp.single z 1) *
              (if Finsupp.single z 1 = Finsupp.single v 1 then (1 : K) else 0) =
              L.coeff (Finsupp.single v 1) := by
            rw [Finset.sum_eq_single v]
            · simp
            · intro z _ hz
              have : Finsupp.single z 1 ≠ Finsupp.single v 1 := fun h =>
                hz (by have := DFunLike.congr_fun h z; simp [Ne.symm hz] at this)
              simp [this]
            · intro hnot; exact absurd hvZ hnot
          rw [hYsum, hZsum, zero_add]
      · have hLm : L.coeff m = 0 := notMem_support_iff.mp hsupp
        rw [hLm]
        have h0ne : (0 : σ →₀ ℕ) ≠ m := Ne.symm hm0
        simp only [Ly, Lz, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C, h0ne,
          ↓reduceIte, zero_add, coeff_sum, coeff_C_mul, coeff_X]
        have h0sum : ∀ S : Finset σ, ∑ v ∈ S, L.coeff (Finsupp.single v 1) *
            (if Finsupp.single v 1 = m then (1 : K) else 0) = 0 := fun S =>
          Finset.sum_eq_zero fun v _ => by
            split_ifs with h
            · rw [h, hLm, zero_mul]
            · rw [mul_zero]
        rw [h0sum Y', h0sum Z', add_zero]

/-- **Lemma 17, Part 3 (`lem:rand-rest`)**: for any `r`-simple polynomial `f` over `X` (`r ≥ 1`),
the probability under `sampleDist d` that `rank(M_{(Y, Z)}(f|_ρ)) ≥ 2 ^ (m - r / 2)` is at most
`2 ^ (-r / 4)`. -/
theorem prob_rSimple_high_rank_le {K : Type*} [Field K] {d r : ℕ} (hr : 1 ≤ r)
    {f : MvPolynomial (Fin d × Fin 2 × Fin 2) K} (hf : IsRSimple r Finset.univ f) :
    ((sampleDist d).toOuterMeasure
      {ω | (2 : ℝ) ^ ((mParam ω : ℝ) - (r : ℝ) / 2) ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω) (applyRestriction ω f)).rank : ℝ)}).toReal ≤
      (2 : ℝ) ^ (-(r : ℝ) / 4) := by
  classical
  obtain ⟨r', X, Xg, L, G, hr', hdisjX, hdisjXg, hU, hcardU, hdegL, hvarsL, -, hvarsG, rfl⟩ := hf
  let U : Finset (Fin d × Fin 2 × Fin 2) := Finset.univ.biUnion X
  have hsub_ev : {ω : SampleSpace d | (2 : ℝ) ^ ((mParam ω : ℝ) - (r : ℝ) / 2) ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω)
          (applyRestriction ω ((∏ i, L i) * G))).rank : ℝ)} ⊆
      {ω : SampleSpace d | (mappedVars ω U).card ≤ 4 * r} := by
    intro ω hω
    by_contra hgt
    simp only [Set.mem_ofPred_eq, not_le] at hgt
    set S₁ : Finset (Fin d ⊕ Fin d) := mappedVars ω U
    set S₂ : Finset (Fin d ⊕ Fin d) := mappedVars ω Xg
    have hdisjU : Disjoint U Xg := Finset.disjoint_left.mpr fun x hx1 hx2 => by
      obtain ⟨i, _, hxi⟩ := Finset.mem_biUnion.mp hx1
      exact Finset.disjoint_left.mp (hdisjXg i) hxi hx2
    have hSdisj : Disjoint S₁ S₂ := disjoint_mappedVars ω hdisjU
    have hSunion : S₁ ∪ S₂ = YSet ω ∪ ZSet ω := by
      rw [← mappedVars_union, hU, mappedVars_univ]
    have hLvars : (applyRestriction ω (∏ i, L i)).vars ⊆ S₁ :=
      (vars_applyRestriction_subset ω _).trans
        (Finset.biUnion_subset_biUnion_of_subset_left _
          ((vars_prod L).trans (Finset.biUnion_mono fun i _ => hvarsL i)))
    have hGvars : (applyRestriction ω G).vars ⊆ S₂ :=
      (vars_applyRestriction_subset ω G).trans
        (Finset.biUnion_subset_biUnion_of_subset_left _ hvarsG)
    have hrank_mul : (partialDerivMatrix (YSet ω) (ZSet ω)
          (applyRestriction ω ((∏ i, L i) * G))).rank =
        (partialDerivMatrix (YSet ω ∩ S₁) (ZSet ω ∩ S₁) (applyRestriction ω (∏ i, L i))).rank *
          (partialDerivMatrix (YSet ω ∩ S₂) (ZSet ω ∩ S₂) (applyRestriction ω G)).rank := by
      rw [map_mul]
      exact rank_partialDerivMatrix_mul hLvars hGvars hSdisj
        (by rw [hSunion]; exact Finset.subset_union_left)
        (by rw [hSunion]; exact Finset.subset_union_right)
    set Y' := YSet ω ∩ S₁
    set Z' := ZSet ω ∩ S₁
    have hYZ'_disj : Disjoint Y' Z' :=
      Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (disjoint_YSet_ZSet ω)
    have hsplit_each : ∀ i : Fin r', ∃ Ly Lz : MvPolynomial (Fin d ⊕ Fin d) K,
        Ly.vars ⊆ Y' ∧ Lz.vars ⊆ Z' ∧ applyRestriction ω (L i) = Ly + Lz := fun i => by
      have hv : (applyRestriction ω (L i)).vars ⊆ Y' ∪ Z' := by
        rw [← Finset.union_inter_distrib_right]
        have hsub1 : (applyRestriction ω (L i)).vars ⊆ S₁ :=
          (vars_applyRestriction_subset ω (L i)).trans
            (Finset.biUnion_subset_biUnion_of_subset_left _
              ((hvarsL i).trans (Finset.subset_biUnion_of_mem X (Finset.mem_univ i))))
        have hsub2 : S₁ ⊆ YSet ω ∪ ZSet ω := by rw [← hSunion]; exact Finset.subset_union_left
        rw [Finset.inter_eq_right.mpr hsub2]
        exact hsub1
      exact exists_split_linear hYZ'_disj (totalDegree_applyRestriction_le_one ω (hdegL i)) hv
    choose Ly Lz hLy hLz hLeq using hsplit_each
    have hprod_expand : applyRestriction ω (∏ i : Fin r', L i) =
        ∑ S ∈ (Finset.univ : Finset (Fin r')).powerset,
          (∏ i ∈ S, Ly i) * (∏ i ∈ Finset.univ \ S, Lz i) := by
      rw [map_prod]
      have h1 : ∏ i : Fin r', applyRestriction ω (L i) = ∏ i : Fin r', (Ly i + Lz i) :=
        Finset.prod_congr rfl fun i _ => hLeq i
      rw [h1, Finset.prod_add]
    have hrank_L : (partialDerivMatrix Y' Z' (applyRestriction ω (∏ i, L i))).rank ≤ 2 ^ r := by
      rw [hprod_expand]
      refine (rank_partialDerivMatrix_sum_le Y' Z' _ _).trans ?_
      have hterm : ∀ S ∈ (Finset.univ : Finset (Fin r')).powerset,
          (partialDerivMatrix Y' Z' ((∏ i ∈ S, Ly i) * (∏ i ∈ Finset.univ \ S, Lz i))).rank ≤ 1 :=
        fun S _ => rank_partialDerivMatrix_mul_le_one hYZ'_disj
          ((vars_prod Ly).trans (Finset.biUnion_subset.mpr fun i _ => hLy i))
          ((vars_prod Lz).trans (Finset.biUnion_subset.mpr fun i _ => hLz i))
      calc ∑ S ∈ (Finset.univ : Finset (Fin r')).powerset,
              (partialDerivMatrix Y' Z' ((∏ i ∈ S, Ly i) * (∏ i ∈ Finset.univ \ S, Lz i))).rank
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin r')).powerset, 1 := Finset.sum_le_sum hterm
        _ = 2 ^ r' := by simp
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) hr'
    have hS2_card : (YSet ω ∩ S₂).card + (ZSet ω ∩ S₂).card = S₂.card := by
      have hd : Disjoint (YSet ω ∩ S₂) (ZSet ω ∩ S₂) :=
        Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left (disjoint_YSet_ZSet ω)
      rw [← Finset.card_union_of_disjoint hd, ← Finset.union_inter_distrib_right]
      have hsub : S₂ ⊆ YSet ω ∪ ZSet ω := by rw [← hSunion]; exact Finset.subset_union_right
      rw [Finset.inter_eq_right.mpr hsub]
    have hrank_G_sq : (partialDerivMatrix (YSet ω ∩ S₂) (ZSet ω ∩ S₂)
        (applyRestriction ω G)).rank ^ 2 ≤ 2 ^ S₂.card := by
      have hrG := rank_partialDerivMatrix_le_min (YSet ω ∩ S₂) (ZSet ω ∩ S₂) (applyRestriction ω G)
      calc (partialDerivMatrix (YSet ω ∩ S₂) (ZSet ω ∩ S₂) (applyRestriction ω G)).rank ^ 2
          ≤ (2 ^ min (YSet ω ∩ S₂).card (ZSet ω ∩ S₂).card) ^ 2 := Nat.pow_le_pow_left hrG 2
        _ = 2 ^ (2 * min (YSet ω ∩ S₂).card (ZSet ω ∩ S₂).card) := by rw [← pow_mul, mul_comm]
        _ ≤ 2 ^ S₂.card := Nat.pow_le_pow_right (by decide) (by omega)
    have hS1S2_sum : S₁.card + S₂.card = (YSet ω).card + (ZSet ω).card := by
      rw [← Finset.card_union_of_disjoint hSdisj, hSunion,
        Finset.card_union_of_disjoint (disjoint_YSet_ZSet ω)]
    have hobs := obs_rho_card ω
    have hYZ_le : (YSet ω).card + (ZSet ω).card ≤ 2 * mParam ω + 1 := by
      have := hobs.2.2.2.2; omega
    have htotal_sq : (partialDerivMatrix (YSet ω) (ZSet ω)
        (applyRestriction ω ((∏ i, L i) * G))).rank ^ 2 ≤ 2 ^ (2 * r + S₂.card) := by
      rw [hrank_mul, mul_pow, pow_add, show 2 * r = r * 2 by ring, pow_mul]
      exact Nat.mul_le_mul (Nat.pow_le_pow_left hrank_L 2) hrank_G_sq
    have hexp_lt : ((2 * r + S₂.card : ℕ) : ℝ) < 2 * ((mParam ω : ℝ) - (r : ℝ) / 2) := by
      have h1 : 2 * r + S₂.card + S₁.card ≤ 2 * r + (2 * mParam ω + 1) := by omega
      have h2 : 4 * r + 1 ≤ S₁.card := hgt
      have h3 : 2 * r + S₂.card + r < 2 * mParam ω := by omega
      have h3R : ((2 * r + S₂.card : ℕ) : ℝ) + (r : ℝ) < 2 * (mParam ω : ℝ) := by exact_mod_cast h3
      linarith
    have hlt_sq : ((partialDerivMatrix (YSet ω) (ZSet ω)
        (applyRestriction ω ((∏ i, L i) * G))).rank : ℝ) ^ 2 <
        ((2 : ℝ) ^ ((mParam ω : ℝ) - (r : ℝ) / 2)) ^ 2 := by
      have hnatR : ((partialDerivMatrix (YSet ω) (ZSet ω)
          (applyRestriction ω ((∏ i, L i) * G))).rank : ℝ) ^ 2 ≤
          (2 : ℝ) ^ ((2 * r + S₂.card : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        exact_mod_cast htotal_sq
      refine lt_of_le_of_lt hnatR ?_
      rw [← Real.rpow_natCast ((2 : ℝ) ^ _), ← Real.rpow_mul (by norm_num), Nat.cast_ofNat]
      exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by push_cast at hexp_lt ⊢; linarith)
    have hge_sq : ((2 : ℝ) ^ ((mParam ω : ℝ) - (r : ℝ) / 2)) ^ 2 ≤
        ((partialDerivMatrix (YSet ω) (ZSet ω)
          (applyRestriction ω ((∏ i, L i) * G))).rank : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hω 2
    linarith
  have h1 := ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _)
    (MeasureTheory.measure_mono (μ := (sampleDist d).toOuterMeasure) hsub_ev)
  have h2 := prob_restricted_vars_le hr U hcardU
  refine (h1.trans h2).trans ?_
  rw [Real.rpow_def_of_pos two_pos]
  refine Real.exp_le_exp.mpr ?_
  have hlog2 : Real.log 2 < 81 / 100 := by
    have := Real.log_two_lt_d9
    linarith
  have hrR : (0 : ℝ) ≤ r := Nat.cast_nonneg r
  nlinarith

end Part3RSimple

end Papers.arxiv_1710_05481
