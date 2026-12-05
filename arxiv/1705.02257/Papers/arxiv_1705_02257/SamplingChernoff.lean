module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Axtmann, Sascha Witt, Daniel
   Ferizovic, Peter Sanders, "In-place Parallel Super Scalar Samplesort (IPS$^4$o)",
   arXiv:1705.02257, https://arxiv.org/abs/1705.02257. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.Chernoff
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fin.Tuple.Sort
public import Papers.arxiv_1705_02257.Defs
import CslibFrontier.Probability.PMF.Event
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Chernoff Sampling Balance and Recursion Depth Analysis

This module formalizes the probabilistic sampling and recursion-depth analysis from Appendix B
(`main.tex:697-701`) and Section 4.6 (`main.tex:482`) of Axtmann, Witt, Ferizovic, and Sanders,
*In-place Parallel Super Scalar Samplesort (IPS$^4$o)* (`arXiv:1705.02257`), reusing the
multiplicative Chernoff lower-tail bound `Cslib.Probability.PMF.pi_sum_le_one_sub_mul` from
`CslibFrontier.Probability.Chernoff`:

* **Arbitrary inputs with duplicates**: Using `Tuple.sort`, we construct the equidistant splitters
  from `α * k - 1` i.i.d. uniform draws from `Fin N` and define the `k` strict non-equality
  buckets (`main.tex:227-229`, `main.tex:436-440`).
* **Deterministic rank-grid reduction**: Every non-equality bucket receives strictly fewer than
  `α` sample draws (`sample_hits_nonEqBucket_lt`), and any non-equality bucket of size at least
  `(3 / 2) * (N / k)` contains one of `9 * k` fixed rank-grid intervals of size `11 * ⌊N / (8k)⌋`.
* **Chernoff + union bound (`sampling_balanced_prob_le`, `sampling_balanced_whp_of_log_kt`)**:
  Under `2 ≤ k`, `88 * k ≤ N`, and `10 ≤ α`, the probability that any non-equality bucket has
  size `≥ (3 / 2) * (N / k)` is at most `9 * k * exp (-α / 144)`. When `α = Ω(log (k * t))`
  (`main.tex:699`), this failure probability is at most `(k * t) ^ (-c)`.
* **Recursion depth (`recursion_depth_le_log`, `parallel_recursion_depth_le_log`)**: Since
  `(3 / (2 * k)) ^ 3 ≤ 1 / k` for all `k ≥ 2`, balanced splits reach base-case size `n₀` within
  `3 * (Nat.log k (n / n₀) + 1) ≤ 3 * Real.logb k (n / n₀) + 3` levels (`main.tex:700-701`) and
  reach parallel threshold `β * n / t` within `O(log_k (t / β))` levels (`main.tex:482`).

## Main definitions

* `Papers.arxiv_1705_02257.samplePMF`: i.i.d. uniform product PMF on `Fin (α * k - 1) → Fin N`.
* `Papers.arxiv_1705_02257.equidistantSplitter`, `nonEqBucket`: equidistant splitters and
  strict non-equality buckets from a random sample.

## Main results

* `Papers.arxiv_1705_02257.sample_hits_nonEqBucket_lt`: every non-equality bucket contains at
  most `α - 1` sample elements.
* `Papers.arxiv_1705_02257.sampling_balanced_prob_le`,
  `Papers.arxiv_1705_02257.sampling_balanced_whp_of_log_kt`: multiplicative Chernoff tail
  bound for balanced non-equality buckets on arbitrary inputs (including duplicate keys).
* `Papers.arxiv_1705_02257.recursion_depth_le_log`,
  `Papers.arxiv_1705_02257.parallel_recursion_depth_le_log`: `O(log_k (n / n₀))` total depth
  and `O(log_k (t / β))` parallel depth bounds.
-/

public section

namespace Papers.arxiv_1705_02257

open Cslib.Probability.PMF

/-! ### Sampling Distribution, Equidistant Splitters, and Non-Equality Buckets -/

/-- Independent uniform sampling distribution of `oversamp * k - 1` indices from `Fin N`
(`main.tex:227`). -/
@[expose] noncomputable def samplePMF (N k oversamp : ℕ) (hN : 0 < N) :
    PMF (Fin (oversamp * k - 1) → Fin N) :=
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  Cslib.Probability.PMF.pi (fun _ : Fin (oversamp * k - 1) ↦
    Cslib.Probability.PMF.uniformOfFintype (Fin N))

/-- Sorted sample values `y_0 ≤ y_1 ≤ ... ≤ y_{S-1}` induced by `Tuple.sort` on `A ∘ ω`. -/
@[expose] def sortedSample {α : Type*} [LinearOrder α] {N S : ℕ} (A : Fin N → α)
    (ω : Fin S → Fin N) :
    Fin S → α :=
  (A ∘ ω) ∘ Tuple.sort (A ∘ ω)

/-- `sortedSample A ω` is monotone. -/
theorem sortedSample_monotone {α : Type*} [LinearOrder α] {N S : ℕ} (A : Fin N → α)
    (ω : Fin S → Fin N) : Monotone (sortedSample A ω) :=
  Tuple.monotone_sort (A ∘ ω)

/-- The `r`-th equidistant splitter (`0 ≤ r < k - 1`) picked from the sorted sample of size
`oversamp * k - 1`, namely `sortedSample ((r + 1) * oversamp - 1)` (`main.tex:227-228`). -/
@[expose] def equidistantSplitter {α : Type*} [LinearOrder α] {N k oversamp : ℕ}
    (ha : 1 ≤ oversamp) (A : Fin N → α) (ω : Fin (oversamp * k - 1) → Fin N)
    (r : Fin (k - 1)) : α :=
  sortedSample A ω ⟨(r.1 + 1) * oversamp - 1, by
    have hr : r.1 + 1 ≤ k - 1 := r.2
    have hmul : (r.1 + 1) * oversamp ≤ (k - 1) * oversamp := Nat.mul_le_mul_right oversamp hr
    have hprod : (k - 1) * oversamp + oversamp = oversamp * k := by
      have hk1 : 1 ≤ k := by omega
      calc
        (k - 1) * oversamp + oversamp = (k - 1 + 1) * oversamp := by ring
        _ = k * oversamp := by rw [Nat.sub_add_cancel hk1]
        _ = oversamp * k := Nat.mul_comm _ _
    have hpos : 1 ≤ (r.1 + 1) * oversamp := Nat.mul_pos (by omega) ha
    omega⟩

/-- The `j`-th strict non-equality bucket (`j : Fin k`, `main.tex:436-440`, `main.tex:699`):
* `j = 0`: `{idx | A idx < s_0}`
* `0 < j < k - 1`: `{idx | s_{j-1} < A idx ∧ A idx < s_j}`
* `j = k - 1`: `{idx | s_{k-2} < A idx}`. -/
@[expose] def nonEqBucket {α : Type*} [LinearOrder α] {N k oversamp : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ oversamp) (A : Fin N → α) (ω : Fin (oversamp * k - 1) → Fin N)
    (j : Fin k) : Finset (Fin N) :=
  Finset.univ.filter fun idx ↦
    (∀ (hj : 0 < j.1), equidistantSplitter ha A ω ⟨j.1 - 1, by omega⟩ < A idx) ∧
    (∀ (hj : j.1 < k - 1), A idx < equidistantSplitter ha A ω ⟨j.1, hj⟩)

/-- **Deterministic Sample-Count Bound (`main.tex:228`, `main.tex:699`)**:
For every input `A : Fin N → α` (with arbitrary duplicates), every sample outcome `ω`, and every
bucket `j : Fin k`, strictly fewer than `oversamp` sample draws land in `nonEqBucket A ω j`. -/
theorem sample_hits_nonEqBucket_lt {α : Type*} [LinearOrder α] {N k oversamp : ℕ}
    (hk : 2 ≤ k) (ha : 1 ≤ oversamp) (A : Fin N → α) (ω : Fin (oversamp * k - 1) → Fin N)
    (j : Fin k) :
    (Finset.univ.filter (fun i : Fin (oversamp * k - 1) ↦
      ω i ∈ nonEqBucket hk ha A ω j)).card ≤ oversamp - 1 := by
  classical
  let σ := Tuple.sort (A ∘ ω)
  have hmono : Monotone (sortedSample A ω) := sortedSample_monotone A ω
  have hcard_bij :
      (Finset.univ.filter (fun i : Fin (oversamp * k - 1) ↦
        ω i ∈ nonEqBucket hk ha A ω j)).card =
      (Finset.univ.filter (fun p : Fin (oversamp * k - 1) ↦
        ω (σ p) ∈ nonEqBucket hk ha A ω j)).card := by
    refine Finset.card_bij (fun i _ ↦ σ.symm i) ?_ ?_ ?_
    · intro i hi
      rw [Finset.mem_filter] at hi ⊢
      exact ⟨Finset.mem_univ _, by simpa using hi.2⟩
    · intro i₁ _ i₂ _ h
      exact σ.symm.injective h
    · intro p hp
      rw [Finset.mem_filter] at hp
      exact ⟨σ p, Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2⟩, σ.symm_apply_apply p⟩
  rw [hcard_bij]
  have hsub : Finset.univ.filter (fun p : Fin (oversamp * k - 1) ↦
        ω (σ p) ∈ nonEqBucket hk ha A ω j) ⊆
      Finset.univ.filter (fun p : Fin (oversamp * k - 1) ↦
        j.1 * oversamp ≤ p.1 ∧ p.1 < j.1 * oversamp + (oversamp - 1)) := by
    intro p hp
    rw [Finset.mem_filter] at hp ⊢
    refine ⟨Finset.mem_univ _, ?_, ?_⟩
    · by_cases hj0 : j.1 = 0
      · simp [hj0]
      · have hjpos : 0 < j.1 := by omega
        have hlt_val := ((Finset.mem_filter.1 hp.2).2.1 hjpos)
        change sortedSample A ω ⟨(j.1 - 1 + 1) * oversamp - 1, _⟩ < sortedSample A ω p at hlt_val
        have hlt_idx : (j.1 - 1 + 1) * oversamp - 1 < p.1 := by
          by_contra hge
          have hle : p ≤ ⟨(j.1 - 1 + 1) * oversamp - 1, by
              have : (j.1 - 1 + 1) * oversamp ≤ (k - 1) * oversamp :=
                Nat.mul_le_mul_right oversamp (by omega)
              have hprod : (k - 1) * oversamp + oversamp = oversamp * k := by
                have hk1 : 1 ≤ k := by omega
                calc
                  (k - 1) * oversamp + oversamp = (k - 1 + 1) * oversamp := by ring
                  _ = k * oversamp := by rw [Nat.sub_add_cancel hk1]
                  _ = oversamp * k := Nat.mul_comm _ _
              have hpos : 1 ≤ (j.1 - 1 + 1) * oversamp := Nat.mul_pos (by omega) ha
              omega⟩ := by
            change p.1 ≤ (j.1 - 1 + 1) * oversamp - 1
            omega
          exact not_lt_of_ge (hmono hle) hlt_val
        have hrew : (j.1 - 1 + 1) * oversamp = j.1 * oversamp := by rw [Nat.sub_add_cancel hjpos]
        rw [hrew] at hlt_idx
        have hpos : 1 ≤ j.1 * oversamp := Nat.mul_pos hjpos ha
        omega
    · by_cases hjtop : j.1 < k - 1
      · have hlt_val := ((Finset.mem_filter.1 hp.2).2.2 hjtop)
        change sortedSample A ω p < sortedSample A ω ⟨(j.1 + 1) * oversamp - 1, _⟩ at hlt_val
        have hlt_idx : p.1 < (j.1 + 1) * oversamp - 1 := by
          by_contra hge
          have hle : (⟨(j.1 + 1) * oversamp - 1, by
              have : (j.1 + 1) * oversamp ≤ (k - 1) * oversamp :=
                Nat.mul_le_mul_right oversamp (by omega)
              have hprod : (k - 1) * oversamp + oversamp = oversamp * k := by
                have hk1 : 1 ≤ k := by omega
                calc
                  (k - 1) * oversamp + oversamp = (k - 1 + 1) * oversamp := by ring
                  _ = k * oversamp := by rw [Nat.sub_add_cancel hk1]
                  _ = oversamp * k := Nat.mul_comm _ _
              have hpos : 1 ≤ (j.1 + 1) * oversamp := Nat.mul_pos (by omega) ha
              omega⟩ : Fin (oversamp * k - 1)) ≤ p := by
            change (j.1 + 1) * oversamp - 1 ≤ p.1
            omega
          exact not_lt_of_ge (hmono hle) hlt_val
        have hmul : (j.1 + 1) * oversamp = j.1 * oversamp + oversamp := by ring
        omega
      · have hj_eq : j.1 = k - 1 := by omega
        have hp_lt : p.1 < oversamp * k - 1 := p.2
        have hprod : j.1 * oversamp + oversamp = oversamp * k := by
          rw [hj_eq]
          have hk1 : 1 ≤ k := by omega
          calc
            (k - 1) * oversamp + oversamp = (k - 1 + 1) * oversamp := by ring
            _ = k * oversamp := by rw [Nat.sub_add_cancel hk1]
            _ = oversamp * k := Nat.mul_comm _ _
        omega
  calc
    (Finset.univ.filter (fun p : Fin (oversamp * k - 1) ↦
        ω (σ p) ∈ nonEqBucket hk ha A ω j)).card
        ≤ (Finset.univ.filter (fun p : Fin (oversamp * k - 1) ↦
            j.1 * oversamp ≤ p.1 ∧ p.1 < j.1 * oversamp + (oversamp - 1))).card :=
          Finset.card_le_card hsub
    _ ≤ (Finset.Ico (j.1 * oversamp) (j.1 * oversamp + (oversamp - 1))).card := by
          refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
          · intro p hp
            have ⟨h1, h2⟩ := (Finset.mem_filter.1 hp).2
            exact Finset.mem_Ico.2 ⟨h1, h2⟩
          · intro p₁ _ p₂ _ h
            exact Fin.ext h
    _ = oversamp - 1 := by simp [Nat.card_Ico]

/-! ### Fixed Rank-Grid Covering of Non-Equality Buckets -/

/-- The `r`-th rank-grid interval of `11 * (N / (8 * k))` elements in `Tuple.sort A`. -/
@[expose] def gridInterval {α : Type*} [LinearOrder α] {N : ℕ} (A : Fin N → α) (k r : ℕ) :
    Finset (Fin N) :=
  let g := N / (8 * k)
  let τ := Tuple.sort A
  Finset.univ.filter fun idx ↦ r * g ≤ (τ.symm idx).1 ∧ (τ.symm idx).1 < (r + 11) * g

/-- Whenever `(r + 11) * (N / (8 * k)) ≤ N`, `gridInterval A k r` has cardinality exactly
`11 * (N / (8 * k))`. -/
theorem gridInterval_card {α : Type*} [LinearOrder α] {N k r : ℕ} (A : Fin N → α)
    (hbound : (r + 11) * (N / (8 * k)) ≤ N) :
    (gridInterval A k r).card = 11 * (N / (8 * k)) := by
  set g := N / (8 * k)
  set τ := Tuple.sort A
  have hbij : (gridInterval A k r).card = (Finset.Ico (r * g) ((r + 11) * g)).card := by
    refine Finset.card_bij (fun idx _ ↦ (τ.symm idx).1) ?_ ?_ ?_
    · intro idx hidx
      have ⟨h1, h2⟩ := (Finset.mem_filter.1 hidx).2
      exact Finset.mem_Ico.2 ⟨h1, h2⟩
    · intro i₁ _ i₂ _ h
      exact τ.symm.injective (Fin.ext h)
    · intro m hm
      have ⟨h1, h2⟩ := Finset.mem_Ico.1 hm
      refine ⟨τ ⟨m, lt_of_lt_of_le h2 hbound⟩, ?_, by simp⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by
        rw [Equiv.symm_apply_apply]
        exact ⟨h1, h2⟩⟩
  rw [hbij, Nat.card_Ico]
  have : (r + 11) * g - r * g = 11 * g := by
    rw [Nat.add_mul]
    omega
  exact this

/-- **Deterministic Rank-Grid Covering Lemma**:
When `2 ≤ k` and `88 * k ≤ N`, any non-equality bucket of size at least `(3 * N : ℝ) / (2 * k)`
contains some valid rank-grid interval `gridInterval A k r` with `r < 9 * k` and
`(r + 11) * (N / (8 * k)) ≤ N`. -/
theorem exists_gridInterval_subset_nonEqBucket {α : Type*} [LinearOrder α] {N k oversamp : ℕ}
    (hk : 2 ≤ k) (hN : 88 * k ≤ N) (ha : 1 ≤ oversamp)
    (A : Fin N → α) (ω : Fin (oversamp * k - 1) → Fin N) {j : Fin k}
    (hbig : (3 * N : ℝ) / (2 * k) ≤ ((nonEqBucket hk ha A ω j).card : ℝ)) :
    ∃ r : Fin (9 * k), (r.1 + 11) * (N / (8 * k)) ≤ N ∧
      gridInterval A k r.1 ⊆ nonEqBucket hk ha A ω j := by
  set g := N / (8 * k)
  set τ := Tuple.sort A
  have hg_ge : 11 ≤ g := by
    have h8k : 0 < 8 * k := by omega
    exact (Nat.le_div_iff_mul_le h8k).2 (by omega)
  have h8kg_le : 8 * k * g ≤ N := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self N (8 * k)
  have hcard_ge_12g : 12 * g ≤ (nonEqBucket hk ha A ω j).card := by
    have h2k_pos : (0 : ℝ) < 2 * (k : ℝ) := by positivity
    have hreal : (3 * (N : ℝ)) ≤ ((nonEqBucket hk ha A ω j).card : ℝ) * (2 * (k : ℝ)) :=
      (div_le_iff₀ h2k_pos).1 hbig
    have hnat : 3 * N ≤ (nonEqBucket hk ha A ω j).card * (2 * k) := by exact_mod_cast hreal
    have h24 : 2 * k * (12 * g) ≤ 3 * N := by
      calc
        2 * k * (12 * g) = 3 * (8 * k * g) := by ring
        _ ≤ 3 * N := Nat.mul_le_mul_left 3 h8kg_le
    have hmul : (12 * g) * (2 * k) ≤ (nonEqBucket hk ha A ω j).card * (2 * k) := by linarith
    exact Nat.le_of_mul_le_mul_right hmul (by omega)
  have hne : (nonEqBucket hk ha A ω j).Nonempty :=
    Finset.card_pos.1 (by omega)
  let R : Finset ℕ := (nonEqBucket hk ha A ω j).image (fun idx ↦ (τ.symm idx).1)
  have hR_ne : R.Nonempty := hne.image _
  have hR_card : R.card = (nonEqBucket hk ha A ω j).card := by
    refine Finset.card_image_of_injective _ fun i₁ i₂ h ↦ ?_
    exact τ.symm.injective (Fin.ext h)
  let minR := R.min' hR_ne
  let maxR := R.max' hR_ne
  have hmin_mem : minR ∈ R := Finset.min'_mem R hR_ne
  have hmax_mem : maxR ∈ R := Finset.max'_mem R hR_ne
  rcases Finset.mem_image.1 hmin_mem with ⟨idxMin, hidxMin_mem, hidxMin_eq⟩
  rcases Finset.mem_image.1 hmax_mem with ⟨idxMax, hidxMax_mem, hidxMax_eq⟩
  have hR_sub : R ⊆ Finset.Icc minR maxR := fun m hm ↦
    Finset.mem_Icc.2 ⟨Finset.min'_le R m hm, Finset.le_max' R m hm⟩
  have hspan : 12 * g ≤ maxR + 1 - minR := by
    have hle := Finset.card_le_card hR_sub
    rw [Nat.card_Icc, hR_card] at hle
    omega
  have hmax_lt : maxR < N := by
    rw [← hidxMax_eq]
    exact (τ.symm idxMax).2
  let rNat := ceilDiv minR g
  have hr_lo : minR ≤ rNat * g := le_ceilDiv_mul (by omega)
  have hr_hi : rNat * g < minR + g := by
    rcases eq_or_ne minR 0 with h0 | hpos
    · simp [rNat, h0]; omega
    · exact ceilDiv_mul_lt (Nat.pos_of_ne_zero hpos) (by omega)
  have hr11_le : (rNat + 11) * g ≤ maxR + 1 := by
    rw [Nat.add_mul]
    omega
  have hr11_N : (rNat + 11) * g ≤ N := hr11_le.trans (by omega)
  have hr_lt_9k : rNat < 9 * k := by
    have hN_lt : N < 8 * k * (g + 1) := by
      have h8k : 0 < 8 * k := by omega
      have hmod : 8 * k * g + N % (8 * k) = N := Nat.div_add_mod N (8 * k)
      have hlt := Nat.mod_lt N h8k
      have : 8 * k * (g + 1) = 8 * k * g + 8 * k := by ring
      omega
    have h9kg : 8 * k * (g + 1) ≤ 9 * k * g := by
      have h1 : 8 * k ≤ k * g := by
        calc
          8 * k = k * 8 := Nat.mul_comm _ _
          _ ≤ k * g := Nat.mul_le_mul_left k (by omega)
      have h2 : 8 * k * (g + 1) = 8 * k * g + 8 * k := by ring
      have h3 : 9 * k * g = 8 * k * g + k * g := by ring
      omega
    have hprod_lt : rNat * g < 9 * k * g := by
      have : rNat * g ≤ (rNat + 11) * g := Nat.mul_le_mul_right g (by omega)
      omega
    exact Nat.lt_of_mul_lt_mul_right hprod_lt
  refine ⟨⟨rNat, hr_lt_9k⟩, hr11_N, ?_⟩
  intro idx hidx
  have ⟨h1, h2⟩ := (Finset.mem_filter.1 hidx).2
  change rNat * g ≤ (τ.symm idx).1 at h1
  change (τ.symm idx).1 < (rNat + 11) * g at h2
  have hmonoA : Monotone (A ∘ τ) := Tuple.monotone_sort A
  have hle_lo : A idxMin ≤ A idx := by
    have hord : τ.symm idxMin ≤ τ.symm idx := by
      change (τ.symm idxMin).1 ≤ (τ.symm idx).1
      rw [hidxMin_eq]
      omega
    have h := hmonoA hord
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  have hle_hi : A idx ≤ A idxMax := by
    have hord : τ.symm idx ≤ τ.symm idxMax := by
      change (τ.symm idx).1 ≤ (τ.symm idxMax).1
      rw [hidxMax_eq]
      omega
    have h := hmonoA hord
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  have hMinB := (Finset.mem_filter.1 hidxMin_mem).2
  have hMaxB := (Finset.mem_filter.1 hidxMax_mem).2
  exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
    fun hj ↦ lt_of_lt_of_le (hMinB.1 hj) hle_lo,
    fun hj ↦ lt_of_le_of_lt hle_hi (hMaxB.2 hj)⟩

/-! ### Multiplicative Chernoff Bound via `CslibFrontier.Probability.Chernoff` -/

/-- Lower-tail Chernoff bound for a single fixed subset `I ⊆ Fin N` of size at least
`5 * N / (4 * k)`: under `S = oversamp * k - 1` i.i.d. uniform draws (`2 ≤ k`, `10 ≤ oversamp`),
the probability that at most `oversamp - 1` draws hit `I` is at most `exp (-oversamp / 144)`. -/
theorem sample_subset_low_hits_prob_le {N k oversamp : ℕ} (hN : 0 < N) (hk : 2 ≤ k)
    (ha : 10 ≤ oversamp) (I : Finset (Fin N)) (hI : 5 * N ≤ 4 * k * I.card) :
    ((samplePMF N k oversamp hN).toOuterMeasure
      {ω | (Finset.univ.filter (fun i : Fin (oversamp * k - 1) ↦ ω i ∈ I)).card ≤
        oversamp - 1}).toReal ≤ Real.exp (-(oversamp : ℝ) / 144) := by
  classical
  let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  set S := oversamp * k - 1
  let p : Fin S → PMF (Fin N) := fun _ ↦ Cslib.Probability.PMF.uniformOfFintype (Fin N)
  let score : Fin S → Fin N → ℝ := fun _ x ↦ if x ∈ I then (1 : ℝ) else 0
  have hscore : ∀ i x, x ∈ (p i).support → score i x ∈ Set.Icc (0 : ℝ) 1 := by
    intro _ x _
    dsimp only [score]
    split_ifs <;> norm_num
  have hmean_eq : ∑ i : Fin S, ∑ x : Fin N, (p i x).toReal * score i x =
      (S : ℝ) * ((I.card : ℝ) / (N : ℝ)) := by
    have hinner : ∀ i : Fin S, ∑ x : Fin N, (p i x).toReal * score i x =
        (I.card : ℝ) / (N : ℝ) := by
      intro i
      have hp_val : ∀ x : Fin N, (p i x).toReal = (N : ℝ)⁻¹ := by
        intro x
        simp [p, Cslib.Probability.PMF.uniformOfFintype_apply]
      simp_rw [hp_val, score, ← Finset.mul_sum]
      rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      ring
    simp_rw [hinner]
    simp [Finset.sum_const]
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.2 hN
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hratio : (5 : ℝ) / (4 * (k : ℝ)) ≤ (I.card : ℝ) / (N : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hN_pos]
    have hI_real : (5 : ℝ) * (N : ℝ) ≤ 4 * (k : ℝ) * (I.card : ℝ) := by exact_mod_cast hI
    linarith
  have hS_cast : (S : ℝ) = (oversamp : ℝ) * (k : ℝ) - 1 := by
    have h1 : 1 ≤ oversamp * k := by nlinarith
    simp only [S, Nat.cast_sub h1, Nat.cast_mul, Nat.cast_one]
  have hmu_le : (9 : ℝ) / 8 * (oversamp : ℝ) ≤
      ∑ i : Fin S, ∑ x : Fin N, (p i x).toReal * score i x := by
    rw [hmean_eq]
    have hS_nonneg : (0 : ℝ) ≤ (S : ℝ) := Nat.cast_nonneg S
    have h1 : (S : ℝ) * ((5 : ℝ) / (4 * (k : ℝ))) ≤ (S : ℝ) * ((I.card : ℝ) / (N : ℝ)) :=
      mul_le_mul_of_nonneg_left hratio hS_nonneg
    have h2 : (9 : ℝ) / 8 * (oversamp : ℝ) ≤ (S : ℝ) * ((5 : ℝ) / (4 * (k : ℝ))) := by
      rw [hS_cast]
      have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have ha10 : (10 : ℝ) ≤ (oversamp : ℝ) := by exact_mod_cast ha
      have hrew : ((oversamp : ℝ) * (k : ℝ) - 1) * (5 / (4 * (k : ℝ))) =
          (((oversamp : ℝ) * (k : ℝ) - 1) * 5) / (4 * (k : ℝ)) := by ring
      rw [hrew, le_div_iff₀ (by positivity)]
      nlinarith
    exact h2.trans h1
  have hchernoff := Cslib.Probability.PMF.pi_sum_le_one_sub_mul p score hscore
    (μ := (9 : ℝ) / 8 * (oversamp : ℝ)) (δ := (1 : ℝ) / 9) hmu_le (by norm_num)
  have hexp_eq : -((1 / 9 : ℝ) ^ 2 * ((9 : ℝ) / 8 * (oversamp : ℝ)) / 2) =
      -(oversamp : ℝ) / 144 := by ring
  rw [hexp_eq] at hchernoff
  have hsub_ev :
      {ω : Fin S → Fin N |
        (Finset.univ.filter (fun i : Fin S ↦ ω i ∈ I)).card ≤ oversamp - 1} ⊆
      {ω : Fin S → Fin N |
        ∑ i : Fin S, score i (ω i) ≤ (1 - (1 : ℝ) / 9) * ((9 : ℝ) / 8 * (oversamp : ℝ))} := by
    intro ω hω
    have hω' : (Finset.univ.filter (fun i : Fin S ↦ ω i ∈ I)).card ≤ oversamp - 1 := hω
    change ∑ i : Fin S, (if ω i ∈ I then (1 : ℝ) else 0) ≤ _
    rw [Finset.sum_boole]
    have hle1 : ((Finset.univ.filter (fun i : Fin S ↦ ω i ∈ I)).card : ℝ) ≤ (oversamp : ℝ) := by
      have : (Finset.univ.filter (fun i : Fin S ↦ ω i ∈ I)).card ≤ oversamp := by omega
      exact_mod_cast this
    linarith
  have hmono :=
    MeasureTheory.measure_mono (μ := (Cslib.Probability.PMF.pi p).toOuterMeasure) hsub_ev
  have htoReal : ((Cslib.Probability.PMF.pi p).toOuterMeasure
      {ω | (Finset.univ.filter (fun i : Fin S ↦ ω i ∈ I)).card ≤ oversamp - 1}).toReal ≤
      ((Cslib.Probability.PMF.pi p).toOuterMeasure
        {ω | ∑ i : Fin S, score i (ω i) ≤
          (1 - (1 : ℝ) / 9) * ((9 : ℝ) / 8 * (oversamp : ℝ))}).toReal :=
    ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) hmono
  exact htoReal.trans hchernoff

/-- **Chernoff Balanced-Bucket Theorem (`main.tex:698-700`)**:
For any input array `A : Fin N → α` (with arbitrary duplicate keys), `2 ≤ k` buckets, `88 * k ≤ N`,
and oversampling factor `10 ≤ oversamp`, the probability under `samplePMF N k oversamp` that any
non-equality bucket has cardinality at least `(3 * N) / (2 * k)` is at most
`9 * k * exp (-oversamp / 144)`. -/
theorem sampling_balanced_prob_le {α : Type*} [LinearOrder α] {N k oversamp : ℕ}
    (hk : 2 ≤ k) (hN : 88 * k ≤ N) (ha : 10 ≤ oversamp) (A : Fin N → α) :
    let hNpos : 0 < N := by omega
    ((samplePMF N k oversamp hNpos).toOuterMeasure
      {ω | ∃ j : Fin k,
        (3 * (N : ℝ)) / (2 * (k : ℝ)) ≤ ((nonEqBucket hk (by omega) A ω j).card : ℝ)}).toReal ≤
      9 * (k : ℝ) * Real.exp (-(oversamp : ℝ) / 144) := by
  classical
  dsimp only
  have hNpos : 0 < N := by omega
  set g := N / (8 * k)
  have hg_ge : 11 ≤ g := (Nat.le_div_iff_mul_le (by omega)).2 (by omega)
  set μ := (samplePMF N k oversamp hNpos).toOuterMeasure
  let badGrid (r : Fin (9 * k)) : Set (Fin (oversamp * k - 1) → Fin N) :=
    if (r.1 + 11) * g ≤ N then
      {ω | (Finset.univ.filter (fun i ↦ ω i ∈ gridInterval A k r.1)).card ≤ oversamp - 1}
    else ∅
  have hcover :
      {ω | ∃ j : Fin k,
        (3 * (N : ℝ)) / (2 * (k : ℝ)) ≤ ((nonEqBucket hk (by omega) A ω j).card : ℝ)} ⊆
      ⋃ r : Fin (9 * k), badGrid r := by
    intro ω ⟨j, hbig⟩
    rcases exists_gridInterval_subset_nonEqBucket hk hN (by omega) A ω hbig with
      ⟨r, hrbound, hrsub⟩
    refine Set.mem_iUnion.2 ⟨r, ?_⟩
    have hrbound' : (r.1 + 11) * g ≤ N := hrbound
    have hbg : badGrid r =
        {ω | (Finset.univ.filter (fun i ↦ ω i ∈ gridInterval A k r.1)).card ≤ oversamp - 1} := by
      simp [badGrid, hrbound']
    rw [hbg]
    have hle_hits :
        (Finset.univ.filter (fun i ↦ ω i ∈ gridInterval A k r.1)).card ≤
        (Finset.univ.filter (fun i ↦ ω i ∈ nonEqBucket hk (by omega) A ω j)).card :=
      Finset.card_le_card fun i hi ↦
        Finset.mem_filter.2 ⟨Finset.mem_univ _, hrsub (Finset.mem_filter.1 hi).2⟩
    exact hle_hits.trans (sample_hits_nonEqBucket_lt hk (by omega) A ω j)
  have hle_union : μ {ω | ∃ j : Fin k,
      (3 * (N : ℝ)) / (2 * (k : ℝ)) ≤ ((nonEqBucket hk (by omega) A ω j).card : ℝ)} ≤
      ∑ r : Fin (9 * k), μ (badGrid r) := by
    calc
      μ _ ≤ μ (⋃ r : Fin (9 * k), badGrid r) := MeasureTheory.measure_mono hcover
      _ ≤ ∑' r : Fin (9 * k), μ (badGrid r) := MeasureTheory.measure_iUnion_le _
      _ = ∑ r : Fin (9 * k), μ (badGrid r) := tsum_fintype _
  have hsum_ne_top : ∑ r : Fin (9 * k), μ (badGrid r) ≠ ⊤ :=
    ENNReal.sum_ne_top.2 fun r _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have htoReal : (μ {ω | ∃ j : Fin k,
      (3 * (N : ℝ)) / (2 * (k : ℝ)) ≤ ((nonEqBucket hk (by omega) A ω j).card : ℝ)}).toReal ≤
      ∑ r : Fin (9 * k), (μ (badGrid r)).toReal := by
    calc
      (μ _).toReal ≤ (∑ r : Fin (9 * k), μ (badGrid r)).toReal :=
        ENNReal.toReal_mono hsum_ne_top hle_union
      _ = ∑ r : Fin (9 * k), (μ (badGrid r)).toReal :=
        ENNReal.toReal_sum fun r _ ↦ Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
  have hterm : ∀ r : Fin (9 * k), (μ (badGrid r)).toReal ≤ Real.exp (-(oversamp : ℝ) / 144) := by
    intro r
    dsimp only [badGrid]
    split_ifs with hrbound
    · have hcard : (gridInterval A k r.1).card = 11 * g := gridInterval_card A hrbound
      have h5N : 5 * N ≤ 4 * k * (gridInterval A k r.1).card := by
        rw [hcard]
        have hN_lt : N < 8 * k * (g + 1) := by
          have h8k : 0 < 8 * k := by omega
          have hmod : 8 * k * g + N % (8 * k) = N := Nat.div_add_mod N (8 * k)
          have hlt := Nat.mod_lt N h8k
          have : 8 * k * (g + 1) = 8 * k * g + 8 * k := by ring
          omega
        have h1 : 5 * N ≤ 5 * (8 * k * (g + 1)) := by omega
        have h2 : 40 * k ≤ 4 * k * g := by
          calc
            40 * k = 4 * k * 10 := by ring
            _ ≤ 4 * k * g := Nat.mul_le_mul_left _ (by omega)
        have h3 : 5 * (8 * k * (g + 1)) = 40 * k * g + 40 * k := by ring
        have h4 : 4 * k * (11 * g) = 40 * k * g + 4 * k * g := by ring
        omega
      exact sample_subset_low_hits_prob_le hNpos hk ha (gridInterval A k r.1) h5N
    · simp only [MeasureTheory.measure_empty, ENNReal.toReal_zero]
      exact (Real.exp_pos _).le
  calc
    (μ _).toReal ≤ ∑ r : Fin (9 * k), (μ (badGrid r)).toReal := htoReal
    _ ≤ ∑ _ : Fin (9 * k), Real.exp (-(oversamp : ℝ) / 144) :=
        Finset.sum_le_sum fun r _ ↦ hterm r
    _ = 9 * (k : ℝ) * Real.exp (-(oversamp : ℝ) / 144) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, Nat.cast_ofNat]

/-- **High-Probability Corollary under `α = Ω(log (k * t))` (`main.tex:698-701`)**:
For any target polynomial exponent `c : ℝ`, when `10 ≤ oversamp` and
`oversamp ≥ 144 * ((c + 1) * Real.log (k * t) + Real.log 9)`, the failure probability that any
non-equality bucket exceeds `(3 / 2) * (N / k)` is at most `((k * t : ℝ) ^ c)⁻¹`. -/
theorem sampling_balanced_whp_of_log_kt {α : Type*} [LinearOrder α] {N k t oversamp : ℕ}
    (hk : 2 ≤ k) (ht : 1 ≤ t) (hN : 88 * k ≤ N) (ha : 10 ≤ oversamp)
    {c : ℝ}
    (halpha : 144 * ((c + 1) * Real.log ((k * t : ℕ) : ℝ) + Real.log 9) ≤ (oversamp : ℝ))
    (A : Fin N → α) :
    let hNpos : 0 < N := by omega
    ((samplePMF N k oversamp hNpos).toOuterMeasure
      {ω | ∃ j : Fin k,
        (3 * (N : ℝ)) / (2 * (k : ℝ)) ≤ ((nonEqBucket hk (by omega) A ω j).card : ℝ)}).toReal ≤
      (((k * t : ℕ) : ℝ) ^ c)⁻¹ := by
  dsimp only
  refine (sampling_balanced_prob_le hk hN ha A).trans ?_
  have hkt_pos : (0 : ℝ) < ((k * t : ℕ) : ℝ) := by positivity
  have hk_le_kt : (k : ℝ) ≤ ((k * t : ℕ) : ℝ) := by
    have : k ≤ k * t := Nat.le_mul_of_pos_right k ht
    exact_mod_cast this
  have hexp_le : Real.exp (-(oversamp : ℝ) / 144) ≤
      Real.exp (-((c + 1) * Real.log ((k * t : ℕ) : ℝ) + Real.log 9)) := by
    apply Real.exp_le_exp.2
    linarith
  have hexp_eval : Real.exp (-((c + 1) * Real.log ((k * t : ℕ) : ℝ) + Real.log 9)) =
      (9 : ℝ)⁻¹ * (((k * t : ℕ) : ℝ) ^ (c + 1))⁻¹ := by
    rw [neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
      Real.exp_log (by norm_num : (0 : ℝ) < 9), mul_comm]
    congr 2
    rw [Real.rpow_def_of_pos hkt_pos, mul_comm]
  calc
    9 * (k : ℝ) * Real.exp (-(oversamp : ℝ) / 144)
        ≤ 9 * ((k * t : ℕ) : ℝ) *
            Real.exp (-((c + 1) * Real.log ((k * t : ℕ) : ℝ) + Real.log 9)) := by
          have h1 : 9 * (k : ℝ) ≤ 9 * ((k * t : ℕ) : ℝ) := by linarith
          exact mul_le_mul h1 hexp_le (Real.exp_pos _).le (by positivity)
    _ = 9 * ((k * t : ℕ) : ℝ) * ((9 : ℝ)⁻¹ * (((k * t : ℕ) : ℝ) ^ (c + 1))⁻¹) := by
          rw [hexp_eval]
    _ = (((k * t : ℕ) : ℝ) ^ c)⁻¹ := by
          rw [Real.rpow_add hkt_pos, Real.rpow_one]
          have hpow_ne : ((k * t : ℕ) : ℝ) ^ c ≠ 0 := (Real.rpow_pos_of_pos hkt_pos c).ne'
          have hkt_ne : ((k * t : ℕ) : ℝ) ≠ 0 := hkt_pos.ne'
          field_simp

/-! ### Recursion Depth Bounds (`main.tex:700-701`, `main.tex:482`) -/

/-- Three levels of `(3 / (2 * k))`-factor shrinkage reduce size by at least a factor of `1 / k`
for every `k ≥ 2` (since `27 ≤ 32 ≤ 8 * k ^ 2`). -/
theorem shrink_factor_cube_le_inv {k : ℕ} (hk : 2 ≤ k) :
    ((3 : ℝ) / (2 * (k : ℝ))) ^ 3 ≤ ((k : ℝ))⁻¹ := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  rw [div_pow, inv_eq_one_div, div_le_div_iff₀ (by positivity) hk_pos]
  have hcube : (2 * (k : ℝ)) ^ 3 = 8 * (k : ℝ) ^ 2 * (k : ℝ) := by ring
  have hk2 : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
  rw [hcube]
  nlinarith

/-- **Recursion Depth Bound (`main.tex:700-701`)**:
If each balanced level reduces non-equality subproblem sizes by a factor of at most `3 / (2 * k)`
(with `2 ≤ k`), then after `L = 3 * (Nat.log k (n / n₀) + 1)` levels starting from size `n`
(`0 < n₀ ≤ n`), the maximum subproblem size is strictly below `n₀`, and
`(L : ℝ) ≤ 3 * Real.logb k (n / n₀) + 3 = O(log_k (n / n₀))`. -/
theorem recursion_depth_le_log {n n₀ k : ℕ} (hk : 2 ≤ k) (hn₀ : 0 < n₀) (hle : n₀ ≤ n) :
    let L := 3 * (Nat.log k (n / n₀) + 1)
    (n : ℝ) * ((3 : ℝ) / (2 * (k : ℝ))) ^ L < (n₀ : ℝ) ∧
    (L : ℝ) ≤ 3 * Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 3 := by
  dsimp only
  set m := Nat.log k (n / n₀)
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hk_gt1 : (1 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.2 hn₀
  have hpow_lt : n / n₀ < k ^ (m + 1) := Nat.lt_pow_succ_log_self (by omega) (n / n₀)
  have hn_lt : n < n₀ * k ^ (m + 1) := by
    have hdiv := Nat.div_add_mod n n₀
    have hmod := Nat.mod_lt n hn₀
    have h1 : n / n₀ + 1 ≤ k ^ (m + 1) := hpow_lt
    have h2 : n₀ * (n / n₀ + 1) ≤ n₀ * k ^ (m + 1) := Nat.mul_le_mul_left n₀ h1
    nlinarith
  have h1 : (n : ℝ) * ((3 : ℝ) / (2 * (k : ℝ))) ^ (3 * (m + 1)) < (n₀ : ℝ) := by
    have hcube := shrink_factor_cube_le_inv hk
    have hpow_le : (((3 : ℝ) / (2 * (k : ℝ))) ^ 3) ^ (m + 1) ≤ ((k : ℝ)⁻¹) ^ (m + 1) :=
      pow_le_pow_left₀ (by positivity) hcube (m + 1)
    rw [← pow_mul] at hpow_le
    calc
      (n : ℝ) * ((3 : ℝ) / (2 * (k : ℝ))) ^ (3 * (m + 1))
          ≤ (n : ℝ) * ((k : ℝ)⁻¹) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n)
      _ = (n : ℝ) / ((k : ℝ) ^ (m + 1)) := by rw [inv_pow, div_eq_mul_inv]
      _ < (n₀ : ℝ) := by
            rw [div_lt_iff₀ (pow_pos hk_pos _)]
            exact_mod_cast hn_lt
  have h2 : ((3 * (m + 1) : ℕ) : ℝ) ≤ 3 * Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) + 3 := by
    have hdiv_pos : 0 < n / n₀ := Nat.div_pos hle hn₀
    have hpow_le_div : k ^ m ≤ n / n₀ := Nat.pow_log_le_self k (Nat.ne_of_gt hdiv_pos)
    have hpow_le_real : (k : ℝ) ^ m ≤ (n : ℝ) / (n₀ : ℝ) := by
      rw [le_div_iff₀ hn₀_pos]
      have hmul : k ^ m * n₀ ≤ n := by
        calc
          k ^ m * n₀ ≤ (n / n₀) * n₀ := Nat.mul_le_mul_right n₀ hpow_le_div
          _ ≤ n := Nat.div_mul_le_self n n₀
      exact_mod_cast hmul
    have hm_le : (m : ℝ) ≤ Real.logb (k : ℝ) ((n : ℝ) / (n₀ : ℝ)) := by
      have hdiv_pos_r : (0 : ℝ) < (n : ℝ) / (n₀ : ℝ) :=
        div_pos (Nat.cast_pos.2 (lt_of_lt_of_le hn₀ hle)) hn₀_pos
      rw [Real.le_logb_iff_rpow_le hk_gt1 hdiv_pos_r]
      simpa using hpow_le_real
    push_cast
    linarith
  exact ⟨h1, h2⟩

/-- **Parallel Recursion Depth Bound (`main.tex:482`)**:
With `2 ≤ k` buckets, `1 ≤ t` threads, and positive overpartitioning parameter `β ≥ 1`,
`L_par = 3 * (Nat.log k (ceilDiv t β) + 1)` balanced parallel levels suffice to shrink every
non-equality subproblem below `β * n / t`, with `L_par ≤ 3 * log_k (ceilDiv t β) + 3`. -/
theorem parallel_recursion_depth_le_log {n t β k : ℕ} (hk : 2 ≤ k) (ht : 1 ≤ t) (hβ : 1 ≤ β)
    (hn : 0 < n) :
    let q := max 1 (ceilDiv t β)
    let L := 3 * (Nat.log k q + 1)
    (n : ℝ) * ((3 : ℝ) / (2 * (k : ℝ))) ^ L < ((β : ℝ) * (n : ℝ)) / (t : ℝ) ∧
    (L : ℝ) ≤ 3 * Real.logb (k : ℝ) (q : ℝ) + 3 := by
  dsimp only
  set q := max 1 (ceilDiv t β)
  have hq_pos : 0 < q := by omega
  have hdepth := recursion_depth_le_log (n := q) (n₀ := 1) hk (by decide) hq_pos
  simp only [Nat.div_one, Nat.cast_one, div_one] at hdepth
  have hq_ge : (t : ℝ) / (β : ℝ) ≤ (q : ℝ) := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : t ≤ ceilDiv t β * β := le_ceilDiv_mul hβ
    have h2 : ceilDiv t β ≤ q := le_max_right _ _
    have h3 : t ≤ q * β := h1.trans (Nat.mul_le_mul_right β h2)
    exact_mod_cast h3
  have ht_pos : (0 : ℝ) < (t : ℝ) := by positivity
  have hβ_pos : (0 : ℝ) < (β : ℝ) := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
  have hq_pos_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.2 hq_pos
  have hshrink : ((3 : ℝ) / (2 * (k : ℝ))) ^ (3 * (Nat.log k q + 1)) < (β : ℝ) / (t : ℝ) := by
    have h1 : ((3 : ℝ) / (2 * (k : ℝ))) ^ (3 * (Nat.log k q + 1)) < 1 / (q : ℝ) := by
      rw [lt_div_iff₀ hq_pos_r, mul_comm]
      exact hdepth.1
    have h2 : 1 / (q : ℝ) ≤ (β : ℝ) / (t : ℝ) := by
      rw [div_le_div_iff₀ hq_pos_r ht_pos]
      have := (div_le_iff₀ hβ_pos).1 hq_ge
      linarith
    exact lt_of_lt_of_le h1 h2
  refine ⟨?_, hdepth.2⟩
  calc
    (n : ℝ) * ((3 : ℝ) / (2 * (k : ℝ))) ^ (3 * (Nat.log k q + 1))
        < (n : ℝ) * ((β : ℝ) / (t : ℝ)) := mul_lt_mul_of_pos_left hshrink hn_pos
    _ = ((β : ℝ) * (n : ℝ)) / (t : ℝ) := by ring

end Papers.arxiv_1705_02257
