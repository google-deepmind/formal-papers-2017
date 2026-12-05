module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Laura Nenzi, Luca Bortolussi,
   Vincenzo Ciancia, Michele Loreti, and Mieke Massink, "Qualitative and Quantitative Monitoring
   of Spatio-Temporal Properties with SSTL", arXiv:1706.09334v4,
   https://arxiv.org/abs/1706.09334v4, LMCS 14(4:2), 2018, doi:10.23638/LMCS-14(4:2)2018.
   Original paper copyright (c) 2018 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md in this package.
-/

public import Papers.arxiv_1706_09334.Semantics

import Mathlib.Tactic.Linarith

/-!
# Boolean Monitoring Algorithms for SSTL

Formalizes the Boolean interval-covering framework (`arXiv:1706.09334v4`, Section 4.1,
Definition 4.1) and the iterative Boolean monitoring algorithm for the bounded surrounded
operator (`Algorithm 1`, `boolSurround`), together with its exact correctness theorem
(`Theorem 4.2`, `boolSurround_eq_true_iff`).

## Main declarations

- `Papers.arxiv_1706_09334.IsIntervalCovering`, `Papers.arxiv_1706_09334.IsMinimalIntervalCovering`:
  finite left-closed right-open interval coverings consistent with a finite family of Boolean
  temporal signals, and minimality by interval count.
- `Papers.arxiv_1706_09334.positiveCovering`, `Papers.arxiv_1706_09334.negativeCovering`: positive
  and negative sub-coverings $\mathcal{I}^+_s$ and $\mathcal{I}^-_s$ of a Boolean signal `s`, with
  disjoint partition lemmas.
- `Papers.arxiv_1706_09334.boolSurroundStep`, `Papers.arxiv_1706_09334.boolSurroundIter`,
  `Papers.arxiv_1706_09334.boolSurround`: iterative fixed-point Boolean monitoring procedure for
  $\varphi_1 \mathbin{\mathcal{S}_{[d_1, d_2]}} \varphi_2$.
- `Papers.arxiv_1706_09334.boolSurround_stabilizes`: stabilization of `boolSurroundIter` within
  `Fintype.card L + 1` iterations.
- `Papers.arxiv_1706_09334.boolSurround_eq_true_iff`: proves that on each interval $I_i$ of a
  consistent interval covering over $L^{\ell}_{[0, d_2]}$, `boolSurround` returns `true` if and
  only if $(\vec{x}, t, \ell) \models \varphi_1 \mathcal{S}_{[d_1,d_2]} \varphi_2$ for all
  $t \in I_i$.

## Source correspondence

- `algo.tex`, Section 4.1 (Definition 4.1):
  `IsIntervalCovering`, `IsMinimalIntervalCovering`, `positiveCovering`, `negativeCovering`.
- `algo.tex`, Section 4.1 (Algorithm 1):
  `boolSurroundStep`, `boolSurroundIter`, `boolSurround`.
- `algo.tex`, Section 4.1 and `appendix.tex`, Section A.1 (Theorem 4.2):
  `boolSurround_eq_true_iff`.
-/

public section

namespace Papers.arxiv_1706_09334

section IntervalCovering

/-- An interval covering of `I : Set ℝ` consistent with a finite family of Boolean signals
`signals : ι → ℝ → Bool` is a list of pairs `(a, b)` representing nonempty left-closed
right-open intervals `Set.Ico a b` that partition `I` and on each of which every signal in the
family is constant. -/
@[expose] def IsIntervalCovering {ι : Type*} (I : Set ℝ) (signals : ι → ℝ → Bool)
    (cov : List (ℝ × ℝ)) : Prop :=
  (∀ p ∈ cov, p.1 < p.2) ∧
    (⋃ p ∈ cov, Set.Ico p.1 p.2) = I ∧
    cov.Pairwise (fun p q ↦ Disjoint (Set.Ico p.1 p.2) (Set.Ico q.1 q.2)) ∧
    ∀ p ∈ cov, ∀ i : ι, ∀ t₁ ∈ Set.Ico p.1 p.2, ∀ t₂ ∈ Set.Ico p.1 p.2,
      signals i t₁ = signals i t₂

/-- Minimal interval covering consistent with `signals` on `I`: shortest consistent covering by
number of intervals. -/
@[expose] def IsMinimalIntervalCovering {ι : Type*} (I : Set ℝ) (signals : ι → ℝ → Bool)
    (cov : List (ℝ × ℝ)) : Prop :=
  IsIntervalCovering I signals cov ∧
    ∀ cov' : List (ℝ × ℝ), IsIntervalCovering I signals cov' → cov.length ≤ cov'.length

/-- Positive interval covering $\mathcal{I}^+_s$ of a Boolean signal `s` with respect to an
interval covering `cov`. -/
@[expose] noncomputable def positiveCovering (s : ℝ → Bool) (cov : List (ℝ × ℝ)) :
    List (ℝ × ℝ) := by
  classical
  exact cov.filter (fun p ↦ ∀ t ∈ Set.Ico p.1 p.2, s t = true)

/-- Negative interval covering $\mathcal{I}^-_s$ of a Boolean signal `s` with respect to an
interval covering `cov`. -/
@[expose] noncomputable def negativeCovering (s : ℝ → Bool) (cov : List (ℝ × ℝ)) :
    List (ℝ × ℝ) := by
  classical
  exact cov.filter (fun p ↦ ∀ t ∈ Set.Ico p.1 p.2, s t = false)

@[simp]
lemma mem_positiveCovering_iff {s : ℝ → Bool} {cov : List (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ positiveCovering s cov ↔ p ∈ cov ∧ ∀ t ∈ Set.Ico p.1 p.2, s t = true := by
  classical
  simp [positiveCovering]

@[simp]
lemma mem_negativeCovering_iff {s : ℝ → Bool} {cov : List (ℝ × ℝ)} {p : ℝ × ℝ} :
    p ∈ negativeCovering s cov ↔ p ∈ cov ∧ ∀ t ∈ Set.Ico p.1 p.2, s t = false := by
  classical
  simp [negativeCovering]

/-- Every interval in a consistent covering of a single Boolean signal `s` belongs to either
`positiveCovering s cov` or `negativeCovering s cov`. -/
theorem mem_positiveCovering_or_negativeCovering {I : Set ℝ} {s : ℝ → Bool}
    {cov : List (ℝ × ℝ)} (hcov : IsIntervalCovering I (fun _ : Unit ↦ s) cov)
    {p : ℝ × ℝ} (hp : p ∈ cov) :
    p ∈ positiveCovering s cov ∨ p ∈ negativeCovering s cov := by
  have hlt : p.1 < p.2 := hcov.1 p hp
  have hp1 : p.1 ∈ Set.Ico p.1 p.2 := ⟨le_rfl, hlt⟩
  cases hs : s p.1
  · right
    refine mem_negativeCovering_iff.mpr ⟨hp, fun t ht ↦ ?_⟩
    exact (hcov.2.2.2 p hp () t ht p.1 hp1).trans hs
  · left
    refine mem_positiveCovering_iff.mpr ⟨hp, fun t ht ↦ ?_⟩
    exact (hcov.2.2.2 p hp () t ht p.1 hp1).trans hs

/-- `positiveCovering s cov` and `negativeCovering s cov` are disjoint whenever every interval
in `cov` is nonempty. -/
theorem disjoint_positiveCovering_negativeCovering {I : Set ℝ} {s : ℝ → Bool}
    {cov : List (ℝ × ℝ)} (hcov : IsIntervalCovering I (fun _ : Unit ↦ s) cov)
    {p : ℝ × ℝ} :
    ¬ (p ∈ positiveCovering s cov ∧ p ∈ negativeCovering s cov) := by
  rintro ⟨hp1, hp2⟩
  rw [mem_positiveCovering_iff] at hp1
  rw [mem_negativeCovering_iff] at hp2
  have hp_mem : p.1 ∈ Set.Ico p.1 p.2 := ⟨le_rfl, hcov.1 p hp1.1⟩
  have htrue := hp1.2 p.1 hp_mem
  have hfalse := hp2.2 p.1 hp_mem
  rw [htrue] at hfalse
  cases hfalse

end IntervalCovering

section BoolSurroundAlgorithm

variable {L : Type*} [Fintype L]

/-- One iteration of the Boolean surrounded monitoring `while` loop: given the target boundary
set `Q` and current pair `(V, W)`, removes `N = {v ∈ V | ∃ w ∈ W, w E v}` from `V` and sets
the new worklist `W' = N \ Q`. -/
@[expose] noncomputable def boolSurroundStep (G : WeightedSpace L) (Q : Finset L)
    (st : Finset L × Finset L) : Finset L × Finset L := by
  classical
  let N := st.1.filter (fun v ↦ ∃ w ∈ st.2, G.graph.Adj w v)
  exact (st.1 \ N, N \ Q)

/-- State `(V_k, W_k)` after `k` iterations of `boolSurroundStep`, starting from `V₀`, `Q`, and
`W₀ = B⁺(Q ∪ V₀)`. -/
@[expose] noncomputable def boolSurroundIter (G : WeightedSpace L) (V₀ Q : Finset L) :
    ℕ → Finset L × Finset L
  | 0 => by classical exact (V₀, G.externalBoundaryFinset (Q ∪ V₀))
  | k + 1 => boolSurroundStep G Q (boolSurroundIter G V₀ Q k)

/-- Output `Bool` of the Boolean surrounded monitor for target location `ℓ`, initial `φ₁`-set
`V₀`, and `φ₂`-boundary set `Q`: returns `true` if and only if `ℓ` survives in `V` after
`Fintype.card L + 1` iterations. -/
@[expose] noncomputable def boolSurround (G : WeightedSpace L) (V₀ Q : Finset L) (ℓ : L) :
    Bool := by
  classical
  exact decide (ℓ ∈ (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1)

lemma boolSurround_eq_true_iff_mem (G : WeightedSpace L) (V₀ Q : Finset L) (ℓ : L) :
    boolSurround G V₀ Q ℓ = true ↔
      ℓ ∈ (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1 := by
  classical
  simp [boolSurround]

private lemma boolSurroundIter_antitone_V (G : WeightedSpace L) (V₀ Q : Finset L) (k : ℕ) :
    (boolSurroundIter G V₀ Q (k + 1)).1 ⊆ (boolSurroundIter G V₀ Q k).1 := by
  classical
  simp only [boolSurroundIter, boolSurroundStep]
  exact Finset.sdiff_subset

private lemma boolSurroundIter_V_subset_init (G : WeightedSpace L) (V₀ Q : Finset L) :
    ∀ k : ℕ, (boolSurroundIter G V₀ Q k).1 ⊆ V₀
  | 0 => Finset.Subset.rfl
  | k + 1 => (boolSurroundIter_antitone_V G V₀ Q k).trans (boolSurroundIter_V_subset_init G V₀ Q k)

private lemma boolSurroundIter_V_mono (G : WeightedSpace L) (V₀ Q : Finset L)
    {a b : ℕ} (hab : a ≤ b) :
    (boolSurroundIter G V₀ Q b).1 ⊆ (boolSurroundIter G V₀ Q a).1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => exact Finset.Subset.rfl
  | succ d ih =>
    rw [← Nat.add_assoc]
    exact (boolSurroundIter_antitone_V G V₀ Q (a + d)).trans (ih (Nat.le_add_right a d))

private lemma boolSurroundIter_disjoint_Q_W (G : WeightedSpace L) (V₀ Q : Finset L) :
    ∀ k : ℕ, Disjoint Q (boolSurroundIter G V₀ Q k).2
  | 0 => by
    classical
    rw [Finset.disjoint_left]
    intro x hxQ hxW
    simp only [boolSurroundIter, WeightedSpace.mem_externalBoundaryFinset] at hxW
    exact hxW.1 (Finset.mem_union_left V₀ hxQ)
  | k + 1 => by
    classical
    rw [Finset.disjoint_left]
    intro x hxQ hxW
    simp only [boolSurroundIter, boolSurroundStep, Finset.mem_sdiff] at hxW
    exact hxW.2 hxQ

private lemma boolSurroundIter_empty_W_fixed (G : WeightedSpace L) (V₀ Q : Finset L) {k : ℕ}
    (hW : (boolSurroundIter G V₀ Q k).2 = ∅) :
    ∀ m ≥ k, boolSurroundIter G V₀ Q m = boolSurroundIter G V₀ Q k := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => rfl
  | succ d ih =>
    have hstep : boolSurroundIter G V₀ Q (k + d + 1) =
        boolSurroundStep G Q (boolSurroundIter G V₀ Q (k + d)) := rfl
    rw [← Nat.add_assoc, hstep, ih (Nat.le_add_right k d)]
    classical
    simp only [boolSurroundStep, hW, Finset.notMem_empty, false_and, exists_false]
    ext <;> simp [hW]

/-- `boolSurroundIter` reaches `W_k = ∅` and stabilizes within `Fintype.card L + 1` steps. -/
theorem boolSurround_stabilizes (G : WeightedSpace L) (V₀ Q : Finset L) :
    (boolSurroundIter G V₀ Q (Fintype.card L + 1)).2 = ∅ ∧
      ∀ k ≥ Fintype.card L + 1,
        boolSurroundIter G V₀ Q k = boolSurroundIter G V₀ Q (Fintype.card L + 1) := by
  classical
  have hex : ∃ k ≤ Fintype.card L + 1, (boolSurroundIter G V₀ Q k).2 = ∅ := by
    by_contra hnone
    push Not at hnone
    have hdec : ∀ k ≤ Fintype.card L,
        (boolSurroundIter G V₀ Q (k + 1)).1.card < (boolSurroundIter G V₀ Q k).1.card := by
      intro k hk
      have hWne : (boolSurroundIter G V₀ Q k).2.Nonempty := hnone k (Nat.le_succ_of_le hk)
      by_cases hNne : ((boolSurroundIter G V₀ Q k).1.filter
          (fun v ↦ ∃ w ∈ (boolSurroundIter G V₀ Q k).2, G.graph.Adj w v)).Nonempty
      · simp only [boolSurroundIter, boolSurroundStep]
        refine Finset.card_lt_card ?_
        rw [Finset.ssubset_iff_of_subset Finset.sdiff_subset]
        obtain ⟨v, hv⟩ := hNne
        refine ⟨v, (Finset.mem_filter.mp hv).1, ?_⟩
        rw [Finset.mem_sdiff]
        exact fun h ↦ h.2 hv
      · rw [Finset.not_nonempty_iff_eq_empty] at hNne
        have hW1 : (boolSurroundIter G V₀ Q (k + 1)).2 = ∅ := by
          simp only [boolSurroundIter, boolSurroundStep]
          rw [hNne, Finset.empty_sdiff]
        exact absurd hW1 (hnone (k + 1) (Nat.succ_le_succ hk)).ne_empty
    have hbound : ∀ k ≤ Fintype.card L + 1,
        (boolSurroundIter G V₀ Q k).1.card + k ≤ V₀.card := by
      intro k hk
      induction k with
      | zero => simp [boolSurroundIter]
      | succ k ih =>
        have hk' := hdec k (Nat.succ_le_succ_iff.mp hk)
        have ih' := ih (Nat.le_of_succ_le hk)
        omega
    have hfin := hbound (Fintype.card L + 1) le_rfl
    have hVle : V₀.card ≤ Fintype.card L := Finset.card_le_univ V₀
    omega
  obtain ⟨k, hk, hWk⟩ := hex
  have hst := boolSurroundIter_empty_W_fixed G V₀ Q hWk (Fintype.card L + 1) hk
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [hst, hWk]
  · rw [hst]
    exact boolSurroundIter_empty_W_fixed G V₀ Q hWk j (hk.trans hj)

private lemma mem_Q_of_mem_externalBoundary_final (G : WeightedSpace L) (V₀ Q : Finset L) :
    let Vf := (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1
    ∀ y ∈ G.externalBoundaryFinset Vf, y ∈ Q := by
  classical
  intro Vf y hy
  rw [WeightedSpace.mem_externalBoundaryFinset] at hy
  rcases hy with ⟨hyVf, x, hxVf, hadj⟩
  have hfixed := (boolSurround_stabilizes G V₀ Q).2
  by_cases hyV0 : y ∈ V₀
  · by_contra hyQ
    let P := {k : ℕ | y ∉ (boolSurroundIter G V₀ Q (k + 1)).1}
    have hP_ne : P.Nonempty := ⟨Fintype.card L, fun hmem ↦ hyVf hmem⟩
    have hk₀_notin : y ∉ (boolSurroundIter G V₀ Q (Nat.find hP_ne + 1)).1 :=
      Nat.find_spec hP_ne
    have hk₀_in : y ∈ (boolSurroundIter G V₀ Q (Nat.find hP_ne)).1 := by
      cases hk : Nat.find hP_ne with
      | zero => simpa [boolSurroundIter] using hyV0
      | succ m =>
        by_contra hnot
        have hm : m < Nat.find hP_ne := by omega
        exact Nat.find_min hP_ne hm hnot
    have hyW : y ∈ (boolSurroundIter G V₀ Q (Nat.find hP_ne + 1)).2 := by
      change y ∈ (boolSurroundStep G Q (boolSurroundIter G V₀ Q (Nat.find hP_ne))).2
      change ¬ y ∈ (boolSurroundStep G Q (boolSurroundIter G V₀ Q (Nat.find hP_ne))).1 at hk₀_notin
      simp only [boolSurroundStep, Finset.mem_sdiff, Finset.mem_filter] at hk₀_notin ⊢
      refine ⟨⟨hk₀_in, ?_⟩, hyQ⟩
      by_contra hnone
      exact hk₀_notin ⟨hk₀_in, fun ⟨_, h⟩ ↦ hnone h⟩
    have hx_in_k1 : x ∈ (boolSurroundIter G V₀ Q (Nat.find hP_ne + 1)).1 := by
      by_cases hle : Nat.find hP_ne + 1 ≤ Fintype.card L + 1
      · exact boolSurroundIter_V_mono G V₀ Q hle hxVf
      · have hgt : Fintype.card L + 1 ≤ Nat.find hP_ne + 1 := Nat.le_of_not_ge hle
        have hx' : x ∈ (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1 := hxVf
        rw [← hfixed (Nat.find hP_ne + 1) hgt] at hx'
        exact hx'
    have hx_notin_k2 : x ∉ (boolSurroundIter G V₀ Q (Nat.find hP_ne + 2)).1 := by
      change ¬ x ∈ (boolSurroundStep G Q (boolSurroundIter G V₀ Q (Nat.find hP_ne + 1))).1
      simp only [boolSurroundStep, Finset.mem_sdiff, Finset.mem_filter]
      intro h
      exact h.2 ⟨hx_in_k1, ⟨y, hyW, hadj.symm⟩⟩
    have hx_notin_final : x ∉ Vf := by
      intro hmem
      change x ∈ (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1 at hmem
      by_cases hle : Nat.find hP_ne + 2 ≤ Fintype.card L + 1
      · exact hx_notin_k2 (boolSurroundIter_V_mono G V₀ Q hle hmem)
      · have hgt : Fintype.card L + 1 ≤ Nat.find hP_ne + 2 := Nat.le_of_not_ge hle
        rw [← hfixed (Nat.find hP_ne + 2) hgt] at hmem
        exact hx_notin_k2 hmem
    exact hx_notin_final hxVf
  · by_contra hyQ
    have hyW0 : y ∈ (boolSurroundIter G V₀ Q 0).2 := by
      simp only [boolSurroundIter, WeightedSpace.mem_externalBoundaryFinset]
      refine ⟨fun h ↦ (Finset.mem_union.mp h).elim hyQ hyV0, x, ?_, hadj⟩
      exact Finset.mem_union_right Q
        (boolSurroundIter_V_subset_init G V₀ Q (Fintype.card L + 1) hxVf)
    have hx_in_0 : x ∈ (boolSurroundIter G V₀ Q 0).1 :=
      boolSurroundIter_V_subset_init G V₀ Q (Fintype.card L + 1) hxVf
    have hx_notin_1 : x ∉ (boolSurroundIter G V₀ Q 1).1 := by
      change ¬ x ∈ (boolSurroundStep G Q (boolSurroundIter G V₀ Q 0)).1
      simp only [boolSurroundStep, Finset.mem_sdiff, Finset.mem_filter]
      intro h
      exact h.2 ⟨hx_in_0, ⟨y, hyW0, hadj.symm⟩⟩
    have hx_notin_final : x ∉ Vf := by
      intro hmem
      change x ∈ (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1 at hmem
      exact hx_notin_1 (boolSurroundIter_V_mono G V₀ Q (Nat.succ_le_succ (Nat.zero_le _)) hmem)
    exact hx_notin_final hxVf

private lemma witness_subset_boolSurroundIter (G : WeightedSpace L) (V₀ Q A : Finset L)
    (hAV : A ⊆ V₀) (hBQ : G.externalBoundaryFinset A ⊆ Q) :
    ∀ k : ℕ, A ⊆ (boolSurroundIter G V₀ Q k).1 ∧ Disjoint A (boolSurroundIter G V₀ Q k).2
  | 0 => by
    classical
    refine ⟨hAV, ?_⟩
    rw [Finset.disjoint_left]
    intro a ha haW
    simp only [boolSurroundIter, WeightedSpace.mem_externalBoundaryFinset] at haW
    exact haW.1 (Finset.mem_union_right Q (hAV ha))
  | k + 1 => by
    classical
    obtain ⟨ihV, ihW⟩ := witness_subset_boolSurroundIter G V₀ Q A hAV hBQ k
    have hdisjN : Disjoint A ((boolSurroundIter G V₀ Q k).1.filter
        (fun v ↦ ∃ w ∈ (boolSurroundIter G V₀ Q k).2, G.graph.Adj w v)) := by
      rw [Finset.disjoint_left]
      intro a ha haN
      rw [Finset.mem_filter] at haN
      obtain ⟨w, hwW, hadj⟩ := haN.2
      have hw_notin_A : w ∉ A := (Finset.disjoint_left.mp ihW.symm) hwW
      have hw_in_B : w ∈ G.externalBoundaryFinset A := by
        rw [WeightedSpace.mem_externalBoundaryFinset]
        exact ⟨hw_notin_A, a, ha, hadj.symm⟩
      have hwQ : w ∈ Q := hBQ hw_in_B
      exact (Finset.disjoint_left.mp (boolSurroundIter_disjoint_Q_W G V₀ Q k)) hwQ hwW
    refine ⟨?_, ?_⟩
    · simp only [boolSurroundIter, boolSurroundStep]
      intro a ha
      rw [Finset.mem_sdiff]
      exact ⟨ihV ha, (Finset.disjoint_left.mp hdisjN) ha⟩
    · simp only [boolSurroundIter, boolSurroundStep]
      exact Finset.disjoint_of_subset_right Finset.sdiff_subset hdisjN

/-- Correctness of the Boolean surrounded monitor:
given a weighted space `G`, formulas `φ₁, φ₂`, trace `x`, location `ℓ`, and interval covering
`cov` consistent with the Boolean satisfaction signals of `φ₁` and `φ₂` across `G.distBand ℓ 0 d₂`,
for every interval `[a, b)` in `cov` (with representative time `t₀ ∈ [a, b)`),
`boolSurround G V₀ Q ℓ = true` if and only if `(x, t, ℓ) ⊨ φ₁ 𝒮_{[d₁, d₂]} φ₂` for all
`t ∈ [a, b)`. -/
theorem boolSurround_eq_true_iff {α D : Type*} (G : WeightedSpace L) (interp : α → D → ℝ)
    (x : ℝ → L → D) (ℓ : L) (d₁ d₂ : ℝ) (φ₁ φ₂ : Formula α)
    (I : Set ℝ) (cov : List (ℝ × ℝ))
    (hcov : IsIntervalCovering I (fun p : Bool × {ℓ' : L // ℓ' ∈ G.distBand ℓ 0 d₂} ↦ fun t ↦
      by classical exact decide (if p.1 then boolSat G interp x t p.2.1 φ₁
        else boolSat G interp x t p.2.1 φ₂)) cov)
    {p : ℝ × ℝ} (hp : p ∈ cov) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Ico p.1 p.2) :
    let V₀ := by classical exact (G.distBandFinset ℓ 0 d₂).filter (fun ℓ' ↦
      boolSat G interp x t₀ ℓ' φ₁)
    let Q := by classical exact (G.distBandFinset ℓ d₁ d₂).filter (fun ℓ' ↦
      boolSat G interp x t₀ ℓ' φ₂)
    boolSurround G V₀ Q ℓ = true ↔
      ∀ t ∈ Set.Ico p.1 p.2, boolSat G interp x t ℓ (.surrounded d₁ d₂ φ₁ φ₂) := by
  classical
  intro V₀ Q
  have hconst₁ : ∀ ℓ' ∈ G.distBandFinset ℓ 0 d₂, ∀ t ∈ Set.Ico p.1 p.2,
      boolSat G interp x t ℓ' φ₁ ↔ boolSat G interp x t₀ ℓ' φ₁ := by
    intro ℓ' hℓ' t ht
    have hmem : ℓ' ∈ G.distBand ℓ 0 d₂ := (WeightedSpace.mem_distBandFinset G).mp hℓ'
    have hdec := hcov.2.2.2 p hp (true, ⟨ℓ', hmem⟩) t ht t₀ ht₀
    simpa using congrArg (· = true) hdec
  have hconst₂ : ∀ ℓ' ∈ G.distBandFinset ℓ d₁ d₂, ∀ t ∈ Set.Ico p.1 p.2,
      boolSat G interp x t ℓ' φ₂ ↔ boolSat G interp x t₀ ℓ' φ₂ := by
    intro ℓ' hℓ' t ht
    have hmem' : ℓ' ∈ G.distBand ℓ d₁ d₂ := (WeightedSpace.mem_distBandFinset G).mp hℓ'
    have hmem : ℓ' ∈ G.distBand ℓ 0 d₂ :=
      ⟨hmem'.1,
        SimpleGraph.weightedDist_nonneg (fun _ _ h ↦ G.posEdgeWeight.nonneg h) ℓ ℓ',
        hmem'.2.2⟩
    have hdec := hcov.2.2.2 p hp (false, ⟨ℓ', hmem⟩) t ht t₀ ht₀
    simpa using congrArg (· = true) hdec
  rw [boolSurround_eq_true_iff_mem]
  constructor
  · intro hmem t ht
    let Vf := (boolSurroundIter G V₀ Q (Fintype.card L + 1)).1
    rw [boolSat_surrounded_finset_iff]
    refine ⟨Vf, ?_, hmem, ?_, ?_, ?_⟩
    · intro ℓ' hℓ'
      have hV0 := boolSurroundIter_V_subset_init G V₀ Q (Fintype.card L + 1) hℓ'
      simp only [V₀] at hV0
      rw [Finset.mem_filter, WeightedSpace.mem_distBandFinset] at hV0
      exact hV0.1
    · intro ℓ' hℓ'
      have hV0 := boolSurroundIter_V_subset_init G V₀ Q (Fintype.card L + 1) hℓ'
      simp only [V₀] at hV0
      rw [Finset.mem_filter] at hV0
      exact (hconst₁ ℓ' hV0.1 t ht).mpr hV0.2
    · intro ℓ'' hℓ''
      have hQ : ℓ'' ∈ Q := mem_Q_of_mem_externalBoundary_final G V₀ Q ℓ''
        ((WeightedSpace.mem_externalBoundaryFinset G).mpr hℓ'')
      simp only [Q] at hQ
      rw [Finset.mem_filter, WeightedSpace.mem_distBandFinset] at hQ
      exact hQ.1
    · intro ℓ'' hℓ''
      have hQ : ℓ'' ∈ Q := mem_Q_of_mem_externalBoundary_final G V₀ Q ℓ'' hℓ''
      simp only [Q] at hQ
      rw [Finset.mem_filter] at hQ
      exact (hconst₂ ℓ'' hQ.1 t ht).mpr hQ.2
  · intro hsat
    have hsat₀ := hsat t₀ ht₀
    rw [boolSat_surrounded_finset_iff] at hsat₀
    rcases hsat₀ with ⟨A, hsub1, hℓA, h1, hsub2, h2⟩
    have hAV : A ⊆ V₀ := by
      intro ℓ' hℓ'
      simp only [V₀]
      rw [Finset.mem_filter, WeightedSpace.mem_distBandFinset]
      exact ⟨hsub1 hℓ', h1 ℓ' hℓ'⟩
    have hBQ : G.externalBoundaryFinset A ⊆ Q := by
      intro ℓ'' hℓ''
      simp only [Q]
      rw [Finset.mem_filter, WeightedSpace.mem_distBandFinset]
      have hℓ''_set : ℓ'' ∈ G.externalBoundary (A : Set L) := by
        rw [← WeightedSpace.coe_externalBoundaryFinset]
        exact hℓ''
      exact ⟨hsub2 hℓ''_set, h2 ℓ'' hℓ''⟩
    exact (witness_subset_boolSurroundIter G V₀ Q A hAV hBQ (Fintype.card L + 1)).1 hℓA

end BoolSurroundAlgorithm

end Papers.arxiv_1706_09334
