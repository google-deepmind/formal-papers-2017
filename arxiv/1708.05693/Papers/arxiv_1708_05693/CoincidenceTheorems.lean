module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. K. Patel, P. R. Patle, L. Budhia,
   D. Gopal, "Coincidence point results involving a generalized class of simulation functions",
   arXiv:1708.05693 (v1), https://arxiv.org/abs/1708.05693. Original paper copyright (c) 2017 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (Section 5; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_1708_05693.Contractions

import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Coincidence and Common Fixed-Point Theorems (`arXiv:1708.05693v1`)

Main coincidence and common fixed-point theorems of Section 3 of D. K. Patel, P. R. Patle,
L. Budhia, and D. Gopal, *Coincidence point results involving a generalized class of simulation
functions* (`arXiv:1708.05693v1`, `main.tex`), together with the
Remark 4.1 $C_G$-simulation function witness.

## Main declarations

- `existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_isComplete`:
  Theorem 3.1 (`TheoremC1`) — unique point of coincidence for Suzuki type generalized
  $(Z_G, g)$-contractions when $f(X) \subseteq g(X)$ and $g(X)$ or $f(X)$ is complete.
- `existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_continuous_commute`:
  Theorem 3.2 (`TheoremC2`) — unique point of coincidence on a complete metric space when
  $f(X) \subseteq g(X)$, $g$ is continuous, and $f, g$ commute.
- `existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_isComplete`:
  Theorem 3.3 (`TheoremA1`) — unique point of coincidence for Suzuki type $(Z_G, g)$-contractions
  when $f(X) \subseteq g(X)$ and $g(X)$ or $f(X)$ is complete.
- `existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_continuous_commute`:
  Theorem 3.4 (`TheoremA2`) — unique point of coincidence on a complete metric space for Suzuki
  type $(Z_G, g)$-contractions when $f(X) \subseteq g(X)$, $g$ is continuous, and $f, g$ commute.
- `existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_isComplete`,
  `existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_continuous_commute`,
  `existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_isComplete`,
  `existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute`:
  Theorem 3.5 (`TheoremB`) — unique common fixed point under weak compatibility across all four
  variants.
- `existsUnique_fixedPt_of_isSuzukiZContractionWith`: Corollary 3.6 (`corollaryA1A2B`) —
  Kumam–Gopal–Budhia fixed-point theorem for Suzuki type $\mathcal{Z}$-contractions.
- `isCGSimulationFunction_div_one_add_sub`: Remark 4.1 witness $\zeta(t, s) = s / (s + 1) - t$.

## Source correspondence

- Theorem 3.1 (`main.tex`, lines 186–260):
  `existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_isComplete`
- Theorem 3.2 (`main.tex`, lines 261–295):
  `existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_continuous_commute`
- Theorem 3.3 (`main.tex`, lines 297–329):
  `existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_isComplete`
- Theorem 3.4 (`main.tex`, lines 331–342):
  `existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_continuous_commute`
- Theorem 3.5 (`main.tex`, lines 343–350):
  `existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_isComplete`,
  `existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_continuous_commute`,
  `existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_isComplete`,
  `existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute`
- Corollary 3.6 (`main.tex`, lines 352–356):
  `existsUnique_fixedPt_of_isSuzukiZContractionWith`
- Remark 4.1 (`main.tex`, lines 551–557): `isCGSimulationFunction_div_one_add_sub`

## Formalization notes

None for the statements formalized in this module; see `README.md` (`## Formalization Notes`) for
Theorem 4.1 and Examples 3.1 and 4.1.
-/

@[expose] public section

namespace Papers.arxiv_1708_05693

section CoincidenceHelpers

open Filter
open scoped Topology

private lemma pointOfCoincidence_unique_of_suzuki {X : Type*} [MetricSpace X]
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X} {S : X → X → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ)
    (hS_coinc : ∀ v₁ v₂, Function.IsCoincidencePt f g v₁ → Function.IsCoincidencePt f g v₂ →
      S v₁ v₂ = dist (g v₁) (g v₂))
    (hcontr : ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (S x y))
    {u₁ u₂ : X} (hu₁ : Function.IsPointOfCoincidence f g u₁)
    (hu₂ : Function.IsPointOfCoincidence f g u₂) : u₁ = u₂ := by
  by_contra hne
  obtain ⟨v₁, hv₁f, hv₁g⟩ := hu₁
  obtain ⟨v₂, hv₂f, hv₂g⟩ := hu₂
  have hne_g : g v₁ ≠ g v₂ := by rwa [hv₁g, hv₂g]
  have hpos : 0 < dist u₁ u₂ := dist_pos.mpr hne
  have hhalf : (1 / 2 : ℝ) * dist (g v₁) (f v₁) < dist (g v₁) (g v₂) := by
    rw [hv₁g, hv₁f, dist_self, mul_zero, hv₂g]
    exact hpos
  have hc := hcontr v₁ v₂ hne_g hhalf
  have hSc : S v₁ v₂ = dist (g v₁) (g v₂) :=
    hS_coinc v₁ v₂ (hv₁f.trans hv₁g.symm) (hv₂f.trans hv₂g.symm)
  rw [hSc, hv₁f, hv₂f, hv₁g, hv₂g] at hc
  have hlt := hζ.lt_cClass hpos hpos
  have hle := hζ.hasCGProperty.self_le (dist_nonneg (x := u₁) (y := u₂))
  linarith

private lemma suzuki_step_dist_lt {X : Type*} [MetricSpace X]
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X} {S : X → X → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ)
    (hS_ge : ∀ x y, dist (g x) (g y) ≤ S x y)
    (hS_step : ∀ x y z, f x = g y → f y = g z →
      S x y ≤ max (dist (g x) (g y)) (dist (g y) (g z)))
    (hcontr : ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (S x y))
    {x x' x'' : X} (hx : f x = g x') (hx' : f x' = g x'')
    (hne₁ : g x ≠ g x') (hne₂ : g x' ≠ g x'') :
    dist (g x') (g x'') < dist (g x) (g x') := by
  have hpos₁ : 0 < dist (g x) (g x') := dist_pos.mpr hne₁
  have hpos₂ : 0 < dist (f x) (f x') := by
    rw [hx, hx']
    exact dist_pos.mpr hne₂
  have hhalf : (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g x') := by
    rw [hx]
    linarith
  have hlt : dist (f x) (f x') < S x x' :=
    hζ.lt_left_of_gt_cG hpos₂ (lt_of_lt_of_le hpos₁ (hS_ge x x')) (hcontr x x' hne₁ hhalf)
  have hmax := hS_step x x' x'' hx hx'
  rw [hx, hx'] at hlt
  rcases max_choice (dist (g x) (g x')) (dist (g x') (g x'')) with hmax_eq | hmax_eq <;> linarith

private lemma suzuki_dichotomy_pair {X : Type*} [MetricSpace X] {a₀ a₁ a₂ p : X}
    (hdec : dist a₁ a₂ < dist a₀ a₁) :
    (a₀ ≠ p ∧ (1 / 2 : ℝ) * dist a₀ a₁ < dist a₀ p) ∨
      (a₁ ≠ p ∧ (1 / 2 : ℝ) * dist a₁ a₂ < dist a₁ p) := by
  have h01 : 0 < dist a₀ a₁ := lt_of_le_of_lt dist_nonneg hdec
  by_cases h0p : a₀ = p
  · right
    refine ⟨?_, ?_⟩
    · intro h1p
      rw [h0p, h1p, dist_self] at h01
      exact lt_irrefl _ h01
    · rw [← h0p, dist_comm a₁ a₀]
      linarith
  · by_cases h1p : a₁ = p
    · exact Or.inl ⟨h0p, by rw [← h1p]; linarith⟩
    · by_cases hlt0 : (1 / 2 : ℝ) * dist a₀ a₁ < dist a₀ p
      · exact Or.inl ⟨h0p, hlt0⟩
      · right
        refine ⟨h1p, ?_⟩
        have htri := dist_triangle a₀ p a₁
        rw [dist_comm p a₁] at htri
        linarith

private lemma suzuki_picard_cauchy_or_coincidence {X : Type*} [MetricSpace X] (x₀ : X)
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X} {S : X → X → ℝ}
    (hζ : IsCGSimulationFunction G cG ζ)
    (hS_ge : ∀ x y, dist (g x) (g y) ≤ S x y)
    (hS_le : ∀ x y, S x y ≤ ciricCoincidenceMax f g x y)
    (hS_step : ∀ x y z, f x = g y → f y = g z →
      S x y ≤ max (dist (g x) (g y)) (dist (g y) (g z)))
    (hcontr : ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (S x y))
    (hsub : Set.range f ⊆ Set.range g) :
    (∃ v : X, Function.IsCoincidencePt f g v) ∨
      ∃ x : ℕ → X, x 0 = x₀ ∧ (∀ n, f (x n) = g (x (n + 1))) ∧
        CauchySeq (fun n ↦ f (x n)) ∧ (∀ n, f (x n) ≠ f (x (n + 1))) ∧
        ∀ n, dist (f (x (n + 1))) (f (x (n + 2))) < dist (f (x n)) (f (x (n + 1))) := by
  classical
  let sel : X → X := fun w ↦
    if hw : w ∈ Set.range f then Classical.choose (hsub hw) else x₀
  have hgsel : ∀ w, g (sel (f w)) = f w := fun w ↦ by
    dsimp only [sel]
    split_ifs with hw
    · exact Classical.choose_spec (hsub hw)
    · exact False.elim (hw (Set.mem_range_self w))
  let x : ℕ → X := Nat.rec x₀ fun _ xk ↦ sel (f xk)
  have hstep_eq : ∀ n, f (x n) = g (x (n + 1)) := fun n ↦ (hgsel (x n)).symm
  let y : ℕ → X := fun n ↦ f (x n)
  by_cases hhit : ∃ n, y n = y (n + 1)
  · left
    obtain ⟨n, hn⟩ := hhit
    dsimp only [y] at hn
    exact ⟨x (n + 1), by rw [Function.isCoincidencePt_iff, ← hstep_eq n, hn]⟩
  · push Not at hhit
    have hdec : ∀ n, dist (y (n + 1)) (y (n + 2)) < dist (y n) (y (n + 1)) := fun n ↦ by
      have h1 : g (x (n + 1)) ≠ g (x (n + 2)) := by
        rw [← hstep_eq n, ← hstep_eq (n + 1)]
        exact hhit n
      have h2 : g (x (n + 2)) ≠ g (x (n + 3)) := by
        rw [← hstep_eq (n + 1), ← hstep_eq (n + 2)]
        exact hhit (n + 1)
      have hlt := suzuki_step_dist_lt hζ hS_ge hS_step hcontr
        (hstep_eq (n + 1)) (hstep_eq (n + 2)) h1 h2
      simpa only [y, hstep_eq n, hstep_eq (n + 1), hstep_eq (n + 2)] using hlt
    have hanti : Antitone (fun n ↦ dist (y n) (y (n + 1))) :=
      antitone_nat_of_succ_le fun n ↦ (hdec n).le
    have hbdd : BddBelow (Set.range fun n ↦ dist (y n) (y (n + 1))) :=
      ⟨0, by rintro _ ⟨n, rfl⟩; exact dist_nonneg⟩
    let l : ℝ := ⨅ n, dist (y n) (y (n + 1))
    have hl_lim : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (𝓝 l) :=
      tendsto_atTop_ciInf hanti hbdd
    have hl_nn : 0 ≤ l := le_ciInf fun _ ↦ dist_nonneg
    have hstep_zero : Tendsto (fun n ↦ dist (y n) (y (n + 1))) atTop (𝓝 0) := by
      rcases eq_or_lt_of_le hl_nn with hl0 | hl_pos
      · rwa [← hl0] at hl_lim
      · exfalso
        let t : ℕ → ℝ := fun n ↦ dist (y (n + 1)) (y (n + 2))
        let s : ℕ → ℝ := fun n ↦ S (x (n + 1)) (x (n + 2))
        have ht_pos : ∀ n, 0 < t n := fun n ↦ dist_pos.mpr (hhit (n + 1))
        have hs_eq : ∀ n, s n = dist (y n) (y (n + 1)) := fun n ↦ by
          refine le_antisymm ?_ ?_
          · have hmax := hS_step (x (n + 1)) (x (n + 2)) (x (n + 3))
              (hstep_eq (n + 1)) (hstep_eq (n + 2))
            rw [← hstep_eq n, ← hstep_eq (n + 1), ← hstep_eq (n + 2)] at hmax
            have hle : dist (y (n + 1)) (y (n + 2)) ≤ dist (y n) (y (n + 1)) := (hdec n).le
            rwa [max_eq_left hle] at hmax
          · have hge := hS_ge (x (n + 1)) (x (n + 2))
            rwa [← hstep_eq n, ← hstep_eq (n + 1)] at hge
        have hs_pos : ∀ n, 0 < s n := fun n ↦ by rw [hs_eq]; exact dist_pos.mpr (hhit n)
        have ht_lim : Tendsto t atTop (𝓝 l) := (tendsto_add_atTop_iff_nat 1).mpr hl_lim
        have hs_lim : Tendsto s atTop (𝓝 l) := hl_lim.congr fun n ↦ (hs_eq n).symm
        have hts : ∀ n, t n < s n := fun n ↦ by rw [hs_eq]; exact hdec n
        obtain ⟨b, hbc, hb_ev⟩ :=
          hζ.eventually_le_of_tendsto ht_pos hs_pos hl_pos ht_lim hs_lim hts
        obtain ⟨N, hN⟩ := eventually_atTop.mp hb_ev
        have hcontr_n : cG ≤ ζ (t N) (s N) := by
          have h1 : g (x (N + 1)) ≠ g (x (N + 2)) := by
            rw [← hstep_eq N, ← hstep_eq (N + 1)]; exact hhit N
          have hhalf : (1 / 2 : ℝ) * dist (g (x (N + 1))) (f (x (N + 1))) <
              dist (g (x (N + 1))) (g (x (N + 2))) := by
            rw [hstep_eq (N + 1)]
            linarith [dist_pos.mpr h1]
          exact hcontr (x (N + 1)) (x (N + 2)) h1 hhalf
        linarith [hN N le_rfl, hcontr_n]
    have hy_cauchy : CauchySeq y := by
      by_contra hnot
      obtain ⟨ε, hε, m, n, hm_mono, hn_mono, hinfo, hmn, hmn1, hm1n, hm1n1, hm1n1'⟩ :=
        exists_subseq_five_dist_tendsto_of_not_cauchySeq hstep_zero hnot
      have hm_step : Tendsto (fun k ↦ dist (y (m k)) (y (m k + 1))) atTop (𝓝 0) :=
        hstep_zero.comp hm_mono.tendsto_atTop
      have hn_step : Tendsto (fun k ↦ dist (y (n k)) (y (n k + 1))) atTop (𝓝 0) :=
        hstep_zero.comp hn_mono.tendsto_atTop
      have hm1n0 : Tendsto (fun k ↦ dist (y (n k)) (y (m k + 1))) atTop (𝓝 ε) := by
        have hlow : Tendsto (fun k ↦ dist (y (m k)) (y (n k)) -
            dist (y (m k)) (y (m k + 1))) atTop (𝓝 ε) := by
          simpa using hmn.sub hm_step
        have hup : Tendsto (fun k ↦ dist (y (m k)) (y (n k)) +
            dist (y (m k)) (y (m k + 1))) atTop (𝓝 ε) := by
          simpa using hmn.add hm_step
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup (fun k ↦ ?_) (fun k ↦ ?_)
        · have htri := dist_triangle (y (m k)) (y (m k + 1)) (y (n k))
          rw [dist_comm (y (m k + 1)) (y (n k))] at htri
          linarith
        · have htri := dist_triangle (y (n k)) (y (m k)) (y (m k + 1))
          rw [dist_comm (y (n k)) (y (m k))] at htri
          linarith
      have hM_lim : Tendsto (fun k ↦ ciricCoincidenceMax f g (x (m k + 1)) (x (n k + 1)))
          atTop (𝓝 ε) := by
        have havg : Tendsto (fun k ↦ (dist (g (x (m k + 1))) (f (x (n k + 1))) +
            dist (g (x (n k + 1))) (f (x (m k + 1)))) / 2) atTop (𝓝 ε) := by
          have hsum := (hmn1.add hm1n0).div_const (2 : ℝ)
          convert hsum using 1
          · ext k; simp only [y, hstep_eq]
          · ring_nf
        have h1' : Tendsto (fun k ↦ max (dist (g (x (m k + 1))) (g (x (n k + 1))))
            (dist (g (x (m k + 1))) (f (x (m k + 1))))) atTop (𝓝 ε) := by
          have hlim := hmn.max hm_step
          convert hlim using 1
          · ext k; simp only [y, hstep_eq]
          · simp [hε.le]
        have h2' : Tendsto (fun k ↦ max (dist (g (x (n k + 1))) (f (x (n k + 1))))
            ((dist (g (x (m k + 1))) (f (x (n k + 1))) +
              dist (g (x (n k + 1))) (f (x (m k + 1)))) / 2)) atTop (𝓝 ε) := by
          have hlim := hn_step.max havg
          convert hlim using 1
          · ext k; simp only [y, hstep_eq]
          · simp [hε.le]
        have hlim := h1'.max h2'
        simpa [ciricCoincidenceMax_apply] using hlim
      have hS_lim : Tendsto (fun k ↦ S (x (m k + 1)) (x (n k + 1))) atTop (𝓝 ε) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmn hM_lim (fun k ↦ ?_)
          (fun k ↦ hS_le _ _)
        simpa only [y, hstep_eq] using hS_ge (x (m k + 1)) (x (n k + 1))
      obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp (hm_step.eventually (Iio_mem_nhds hε))
      obtain ⟨N₂, hN₂⟩ :=
        eventually_atTop.mp (hm1n1'.eventually (Ioi_mem_nhds (half_lt_self hε)))
      let K₀ := max N₁ N₂
      let t : ℕ → ℝ := fun k ↦ dist (y (m (k + K₀) + 1)) (y (n (k + K₀) + 1))
      let s : ℕ → ℝ := fun k ↦ S (x (m (k + K₀) + 1)) (x (n (k + K₀) + 1))
      have ht_pos : ∀ k, 0 < t k := fun k ↦
        lt_trans (half_pos hε) (hN₂ (k + K₀) (le_trans (le_max_right _ _) (Nat.le_add_left _ _)))
      have hs_pos : ∀ k, 0 < s k := fun k ↦ by
        have hge : ε ≤ s k := le_trans (hinfo (k + K₀)).2.2 (by
          simpa only [y, hstep_eq] using hS_ge (x (m (k + K₀) + 1)) (x (n (k + K₀) + 1)))
        exact lt_of_lt_of_le hε hge
      have hc_sub : ∀ k, cG ≤ ζ (t k) (s k) := fun k ↦ by
        have hne_g : g (x (m (k + K₀) + 1)) ≠ g (x (n (k + K₀) + 1)) := by
          intro heq
          have hdist0 : dist (y (m (k + K₀))) (y (n (k + K₀))) = 0 := by
            dsimp only [y]
            rw [hstep_eq, hstep_eq, heq, dist_self]
          linarith [(hinfo (k + K₀)).2.2]
        have hhalf : (1 / 2 : ℝ) * dist (g (x (m (k + K₀) + 1))) (f (x (m (k + K₀) + 1))) <
            dist (g (x (m (k + K₀) + 1))) (g (x (n (k + K₀) + 1))) := by
          have hm_lt : dist (y (m (k + K₀))) (y (m (k + K₀) + 1)) < ε :=
            hN₁ (k + K₀) (le_trans (le_max_left _ _) (Nat.le_add_left _ _))
          have hmn_ge : ε ≤ dist (y (m (k + K₀))) (y (n (k + K₀))) := (hinfo (k + K₀)).2.2
          dsimp only [y] at hm_lt hmn_ge
          rw [hstep_eq (m (k + K₀))] at hm_lt hmn_ge
          rw [hstep_eq (n (k + K₀))] at hmn_ge
          linarith [dist_nonneg (x := g (x (m (k + K₀) + 1)))
            (y := f (x (m (k + K₀) + 1)))]
        exact hcontr _ _ hne_g hhalf
      have hts : ∀ k, t k < s k := fun k ↦
        hζ.lt_left_of_gt_cG (ht_pos k) (hs_pos k) (hc_sub k)
      have ht_lim : Tendsto t atTop (𝓝 ε) := (tendsto_add_atTop_iff_nat K₀).mpr hm1n1'
      have hs_lim : Tendsto s atTop (𝓝 ε) := (tendsto_add_atTop_iff_nat K₀).mpr hS_lim
      obtain ⟨b, hbc, hb_ev⟩ :=
        hζ.eventually_le_of_tendsto ht_pos hs_pos hε ht_lim hs_lim hts
      obtain ⟨N, hN⟩ := eventually_atTop.mp hb_ev
      linarith [hN N le_rfl, hc_sub N]
    exact Or.inr ⟨x, rfl, hstep_eq, hy_cauchy, hhit, hdec⟩

private lemma coincidence_of_suzuki_generalized_seq {X : Type*} [MetricSpace X]
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X}
    (hζ : IsCGSimulationFunction G cG ζ)
    (hcontr : ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (ciricCoincidenceMax f g x y))
    {u : ℕ → X} {z : X}
    (hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g z)))
    (hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (g z)))
    (hstep_eq : ∀ n, f (u n) = g (u (n + 1)))
    (hdec : ∀ n, dist (g (u (n + 1))) (f (u (n + 1))) < dist (g (u n)) (f (u n))) :
    f z = g z := by
  classical
  by_contra hne
  have hL : 0 < dist (g z) (f z) := dist_pos.mpr (Ne.symm hne)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hfu.eventually (isOpen_ne.mem_nhds (Ne.symm hne)))
  let selIdx : ℕ → ℕ := fun n ↦
    if (1 / 2 : ℝ) * dist (g (u (n + N))) (f (u (n + N))) < dist (g (u (n + N))) (g z) ∧
        g (u (n + N)) ≠ g z then
      n + N
    else
      n + N + 1
  have hsel_ge : ∀ n, n + N ≤ selIdx n := fun n ↦ by
    dsimp only [selIdx]
    split_ifs <;> omega
  have hsel_top : Tendsto selIdx atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ le_trans hn (le_trans (Nat.le_add_right _ _)
      (hsel_ge n))⟩
  have hsel_prop : ∀ n, g (u (selIdx n)) ≠ g z ∧
      (1 / 2 : ℝ) * dist (g (u (selIdx n))) (f (u (selIdx n))) < dist (g (u (selIdx n))) (g z) := by
    intro n
    have hpair := suzuki_dichotomy_pair (a₀ := g (u (n + N))) (a₁ := g (u (n + N + 1)))
      (a₂ := f (u (n + N + 1))) (p := g z) (by
        simpa only [hstep_eq] using hdec (n + N))
    dsimp only [selIdx]
    split_ifs with h
    · exact ⟨h.2, h.1⟩
    · rcases hpair with ⟨hne0, hlt0⟩ | ⟨hne1, hlt1⟩
      · exfalso
        exact h ⟨by simpa only [hstep_eq] using hlt0, hne0⟩
      · exact ⟨hne1, hlt1⟩
  let t : ℕ → ℝ := fun n ↦ dist (f (u (selIdx n))) (f z)
  let s : ℕ → ℝ := fun n ↦ ciricCoincidenceMax f g (u (selIdx n)) z
  have ht_pos : ∀ n, 0 < t n := fun n ↦
    dist_pos.mpr (hN (selIdx n) (le_trans (Nat.le_add_left N n) (hsel_ge n)))
  have hs_pos : ∀ n, 0 < s n := fun n ↦
    lt_of_lt_of_le (dist_pos.mpr (hsel_prop n).1) (dist_le_ciricCoincidenceMax _ _ _ _)
  have hc_sub : ∀ n, cG ≤ ζ (t n) (s n) := fun n ↦
    hcontr (u (selIdx n)) z (hsel_prop n).1 (hsel_prop n).2
  have hts : ∀ n, t n < s n := fun n ↦ hζ.lt_left_of_gt_cG (ht_pos n) (hs_pos n) (hc_sub n)
  have hgu_sel : Tendsto (fun n ↦ g (u (selIdx n))) atTop (𝓝 (g z)) := hgu.comp hsel_top
  have hfu_sel : Tendsto (fun n ↦ f (u (selIdx n))) atTop (𝓝 (g z)) := hfu.comp hsel_top
  have ht_lim : Tendsto t atTop (𝓝 (dist (g z) (f z))) :=
    hfu_sel.dist (tendsto_const_nhds (x := f z))
  have hs_lim : Tendsto s atTop (𝓝 (dist (g z) (f z))) := by
    have h1 : Tendsto (fun n ↦ dist (g (u (selIdx n))) (g z)) atTop (𝓝 0) := by
      simpa using hgu_sel.dist (tendsto_const_nhds (x := g z))
    have h2 : Tendsto (fun n ↦ dist (g (u (selIdx n))) (f (u (selIdx n)))) atTop (𝓝 0) := by
      simpa using hgu_sel.dist hfu_sel
    have h4 : Tendsto (fun n ↦ (dist (g (u (selIdx n))) (f z) +
        dist (g z) (f (u (selIdx n)))) / 2) atTop (𝓝 (dist (g z) (f z) / 2)) := by
      have hlim := ((hgu_sel.dist (tendsto_const_nhds (x := f z))).add
        ((tendsto_const_nhds (x := g z)).dist hfu_sel)).div_const (2 : ℝ)
      simpa [add_zero, dist_self] using hlim
    have hs_max := (h1.max h2).max ((tendsto_const_nhds (x := dist (g z) (f z))).max h4)
    have hmax_eq : max (max (0 : ℝ) 0) (max (dist (g z) (f z)) (dist (g z) (f z) / 2)) =
        dist (g z) (f z) := by
      simp [hL.le]
    simpa [s, ciricCoincidenceMax_apply, hmax_eq] using hs_max
  obtain ⟨b, hbc, hb_ev⟩ :=
    hζ.eventually_le_of_tendsto ht_pos hs_pos hL ht_lim hs_lim hts
  obtain ⟨M, hM⟩ := eventually_atTop.mp hb_ev
  linarith [hM M le_rfl, hc_sub M]

private lemma coincidence_of_suzuki_seq {X : Type*} [MetricSpace X]
    {G : ℝ → ℝ → ℝ} {cG : ℝ} {ζ : ℝ → ℝ → ℝ} {f g : X → X}
    (hζ : IsCGSimulationFunction G cG ζ)
    (hcontr : ∀ x y : X, g x ≠ g y → (1 / 2 : ℝ) * dist (g x) (f x) < dist (g x) (g y) →
      cG ≤ ζ (dist (f x) (f y)) (dist (g x) (g y)))
    {u : ℕ → X} {z : X}
    (hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g z)))
    (hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (g z)))
    (hstep_eq : ∀ n, f (u n) = g (u (n + 1)))
    (hdec : ∀ n, dist (g (u (n + 1))) (f (u (n + 1))) < dist (g (u n)) (f (u n))) :
    f z = g z := by
  classical
  by_contra hne
  let selIdx : ℕ → ℕ := fun n ↦
    if (1 / 2 : ℝ) * dist (g (u n)) (f (u n)) < dist (g (u n)) (g z) ∧ g (u n) ≠ g z then
      n
    else
      n + 1
  have hsel_top : Tendsto selIdx atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun n hn ↦ by dsimp only [selIdx]; split_ifs <;> omega⟩
  have hlt_dist : ∀ n, dist (f (u (selIdx n))) (f z) ≤ dist (g (u (selIdx n))) (g z) := by
    intro n
    have hpair := suzuki_dichotomy_pair (a₀ := g (u n)) (a₁ := g (u (n + 1)))
      (a₂ := f (u (n + 1))) (p := g z) (by simpa only [hstep_eq] using hdec n)
    have hprop : g (u (selIdx n)) ≠ g z ∧
        (1 / 2 : ℝ) * dist (g (u (selIdx n))) (f (u (selIdx n))) <
          dist (g (u (selIdx n))) (g z) := by
      dsimp only [selIdx]
      split_ifs with h
      · exact ⟨h.2, h.1⟩
      · rcases hpair with ⟨hne0, hlt0⟩ | ⟨hne1, hlt1⟩
        · exfalso
          exact h ⟨by simpa only [hstep_eq] using hlt0, hne0⟩
        · exact ⟨hne1, hlt1⟩
    by_cases heq : f (u (selIdx n)) = f z
    · rw [heq, dist_self]; exact dist_nonneg
    · exact (hζ.lt_left_of_gt_cG (dist_pos.mpr heq) (dist_pos.mpr hprop.1)
        (hcontr _ _ hprop.1 hprop.2)).le
  have hgu_sel : Tendsto (fun n ↦ g (u (selIdx n))) atTop (𝓝 (g z)) := hgu.comp hsel_top
  have hfu_sel : Tendsto (fun n ↦ f (u (selIdx n))) atTop (𝓝 (g z)) := hfu.comp hsel_top
  have hzero : Tendsto (fun n ↦ dist (f (u (selIdx n))) (f z)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hgu_sel.dist (tendsto_const_nhds (x := g z))) (fun _ ↦ dist_nonneg) hlt_dist
  have hfz : Tendsto (fun n ↦ f (u (selIdx n))) atTop (𝓝 (f z)) :=
    tendsto_iff_dist_tendsto_zero.mpr hzero
  exact hne (tendsto_nhds_unique hfz hfu_sel)

private lemma exists_tendsto_of_isComplete_or {X : Type*} [MetricSpace X] {f g : X → X}
    {y : ℕ → X} (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f))
    (hy_mem : ∀ n, y n ∈ Set.range f) (hy_cauchy : CauchySeq y) :
    ∃ z : X, Tendsto y atTop (𝓝 (g z)) := by
  rcases hcomp with hg_comp | hf_comp
  · obtain ⟨u, ⟨z, rfl⟩, hz⟩ :=
      cauchySeq_tendsto_of_isComplete hg_comp (fun n ↦ hsub (hy_mem n)) hy_cauchy
    exact ⟨z, hz⟩
  · obtain ⟨u, hu_mem, hu⟩ := cauchySeq_tendsto_of_isComplete hf_comp hy_mem hy_cauchy
    obtain ⟨z, rfl⟩ := hsub hu_mem
    exact ⟨z, hu⟩

end CoincidenceHelpers

section MainResults

open Filter
open scoped Topology

/-- **Theorem 3.1 (`TheoremC1`)**: let $(X, d)$ be a nonempty metric space, $f, g : X \to X$ be
self-mappings with $f$ a Suzuki type generalized $(Z_G, g)$-contraction, $f(X) \subseteq g(X)$,
and $g(X)$ or $f(X)$ complete. Then $f$ and $g$ have a unique point of coincidence. -/
theorem existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_isComplete
    {X : Type*} [MetricSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (hcontr : IsSuzukiGeneralizedZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f)) :
    ∃! u : X, Function.IsPointOfCoincidence f g u := by
  obtain ⟨ζ, hζ, hbound⟩ := hcontr
  have huniq : ∀ {u₁ u₂}, Function.IsPointOfCoincidence f g u₁ →
      Function.IsPointOfCoincidence f g u₂ → u₁ = u₂ :=
    pointOfCoincidence_unique_of_suzuki hζ
      (fun _ _ ↦ ciricCoincidenceMax_eq_dist_of_isCoincidencePt) hbound
  rcases suzuki_picard_cauchy_or_coincidence (Classical.arbitrary X) hζ
      (dist_le_ciricCoincidenceMax f g) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ ciricCoincidenceMax_picard_step_le) hbound hsub with
    ⟨v, hv⟩ | ⟨x, _, hstep_eq, hy_cauchy, _, hdec⟩
  · exact ⟨f v, hv.isPointOfCoincidence_left, fun w hw ↦ huniq hw hv.isPointOfCoincidence_left⟩
  · obtain ⟨z, hz⟩ := exists_tendsto_of_isComplete_or hsub hcomp
      (fun n ↦ Set.mem_range_self (x n)) hy_cauchy
    have hgu : Tendsto (fun n ↦ g (x (n + 1))) atTop (𝓝 (g z)) :=
      hz.congr fun n ↦ hstep_eq n
    have hfu : Tendsto (fun n ↦ f (x (n + 1))) atTop (𝓝 (g z)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hz
    have hfzg : f z = g z := coincidence_of_suzuki_generalized_seq hζ hbound hgu hfu
      (fun n ↦ hstep_eq (n + 1)) (fun n ↦ by simpa only [← hstep_eq] using hdec n)
    have hcoinc : Function.IsCoincidencePt f g z := hfzg
    exact ⟨g z, hcoinc.isPointOfCoincidence_right,
      fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_right⟩

/-- **Theorem 3.2 (`TheoremC2`)**: let $(X, d)$ be a nonempty complete metric space, $f, g : X \to
X$ be commuting self-mappings with $f$ a Suzuki type generalized $(Z_G, g)$-contraction,
$f(X) \subseteq g(X)$, and $g$ continuous. Then $f$ and $g$ have a unique point of coincidence.
-/
theorem existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_continuous_commute
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ}
    {f g : X → X} (hcontr : IsSuzukiGeneralizedZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g) (hg : Continuous g) (hcomm : Function.Commute f g) :
    ∃! u : X, Function.IsPointOfCoincidence f g u := by
  obtain ⟨ζ, hζ, hbound⟩ := hcontr
  have huniq : ∀ {u₁ u₂}, Function.IsPointOfCoincidence f g u₁ →
      Function.IsPointOfCoincidence f g u₂ → u₁ = u₂ :=
    pointOfCoincidence_unique_of_suzuki hζ
      (fun _ _ ↦ ciricCoincidenceMax_eq_dist_of_isCoincidencePt) hbound
  rcases suzuki_picard_cauchy_or_coincidence (Classical.arbitrary X) hζ
      (dist_le_ciricCoincidenceMax f g) (fun _ _ ↦ le_rfl)
      (fun _ _ _ ↦ ciricCoincidenceMax_picard_step_le) hbound hsub with
    ⟨v, hv⟩ | ⟨x, _, hstep_eq, hy_cauchy, _, _⟩
  · exact ⟨f v, hv.isPointOfCoincidence_left, fun w hw ↦ huniq hw hv.isPointOfCoincidence_left⟩
  · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hy_cauchy
    let u : ℕ → X := fun n ↦ g (x (n + 1))
    have hu_step : ∀ n, f (u n) = g (u (n + 1)) := fun n ↦ by
      dsimp only [u]
      rw [hcomm.eq, hstep_eq (n + 1)]
    by_cases hhit : ∃ k, Function.IsCoincidencePt f g (u k)
    · obtain ⟨k, hk⟩ := hhit
      exact ⟨f (u k), hk.isPointOfCoincidence_left,
        fun w hw ↦ huniq hw hk.isPointOfCoincidence_left⟩
    · push Not at hhit
      have hne_g : ∀ n, g (u n) ≠ g (u (n + 1)) := fun n heq ↦
        hhit n (by rw [Function.isCoincidencePt_iff, hu_step n, heq])
      have hdec_u : ∀ n, dist (g (u (n + 1))) (f (u (n + 1))) < dist (g (u n)) (f (u n)) :=
        fun n ↦ by
          have hlt := suzuki_step_dist_lt hζ (dist_le_ciricCoincidenceMax f g)
            (fun _ _ _ ↦ ciricCoincidenceMax_picard_step_le) hbound
            (hu_step n) (hu_step (n + 1)) (hne_g n) (hne_g (n + 1))
          simpa only [hu_step] using hlt
      have hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g z)) :=
        (hg.continuousAt.tendsto).comp (hz.congr fun n ↦ hstep_eq n)
      have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (g z)) :=
        ((hg.continuousAt.tendsto).comp ((tendsto_add_atTop_iff_nat 1).mpr hz)).congr
          fun n ↦ (hcomm.eq (x (n + 1))).symm
      have hfzg : f z = g z :=
        coincidence_of_suzuki_generalized_seq hζ hbound hgu hfu hu_step hdec_u
      have hcoinc : Function.IsCoincidencePt f g z := hfzg
      exact ⟨g z, hcoinc.isPointOfCoincidence_right,
        fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_right⟩

/-- **Theorem 3.3 (`TheoremA1`)**: let $(X, d)$ be a nonempty metric space, $f, g : X \to X$ be
self-mappings with $f$ a Suzuki type $(Z_G, g)$-contraction, $f(X) \subseteq g(X)$, and $g(X)$ or
$f(X)$ complete. Then $f$ and $g$ have a unique point of coincidence. -/
theorem existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_isComplete
    {X : Type*} [MetricSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (hcontr : IsSuzukiZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f)) :
    ∃! u : X, Function.IsPointOfCoincidence f g u := by
  obtain ⟨ζ, hζ, hbound⟩ := hcontr
  have huniq : ∀ {u₁ u₂}, Function.IsPointOfCoincidence f g u₁ →
      Function.IsPointOfCoincidence f g u₂ → u₁ = u₂ :=
    pointOfCoincidence_unique_of_suzuki hζ (fun _ _ _ _ ↦ rfl) hbound
  rcases suzuki_picard_cauchy_or_coincidence (Classical.arbitrary X) hζ
      (fun _ _ ↦ le_rfl) (dist_le_ciricCoincidenceMax f g)
      (fun _ _ _ _ _ ↦ le_max_left _ _) hbound hsub with
    ⟨v, hv⟩ | ⟨x, _, hstep_eq, hy_cauchy, _, hdec⟩
  · exact ⟨f v, hv.isPointOfCoincidence_left, fun w hw ↦ huniq hw hv.isPointOfCoincidence_left⟩
  · obtain ⟨z, hz⟩ := exists_tendsto_of_isComplete_or hsub hcomp
      (fun n ↦ Set.mem_range_self (x n)) hy_cauchy
    have hgu : Tendsto (fun n ↦ g (x (n + 1))) atTop (𝓝 (g z)) :=
      hz.congr fun n ↦ hstep_eq n
    have hfu : Tendsto (fun n ↦ f (x (n + 1))) atTop (𝓝 (g z)) :=
      (tendsto_add_atTop_iff_nat 1).mpr hz
    have hfzg : f z = g z := coincidence_of_suzuki_seq hζ hbound hgu hfu
      (fun n ↦ hstep_eq (n + 1)) (fun n ↦ by simpa only [← hstep_eq] using hdec n)
    have hcoinc : Function.IsCoincidencePt f g z := hfzg
    exact ⟨g z, hcoinc.isPointOfCoincidence_right,
      fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_right⟩

/-- **Theorem 3.4 (`TheoremA2`)**: let $(X, d)$ be a nonempty complete metric space, $f, g : X \to
X$ be commuting self-mappings with $f$ a Suzuki type $(Z_G, g)$-contraction, $f(X) \subseteq g(X)$,
and $g$ continuous. Then $f$ and $g$ have a unique point of coincidence. -/
theorem existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_continuous_commute
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ}
    {f g : X → X} (hcontr : IsSuzukiZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g) (hg : Continuous g) (hcomm : Function.Commute f g) :
    ∃! u : X, Function.IsPointOfCoincidence f g u := by
  obtain ⟨ζ, hζ, hbound⟩ := hcontr
  have huniq : ∀ {u₁ u₂}, Function.IsPointOfCoincidence f g u₁ →
      Function.IsPointOfCoincidence f g u₂ → u₁ = u₂ :=
    pointOfCoincidence_unique_of_suzuki hζ (fun _ _ _ _ ↦ rfl) hbound
  rcases suzuki_picard_cauchy_or_coincidence (Classical.arbitrary X) hζ
      (fun _ _ ↦ le_rfl) (dist_le_ciricCoincidenceMax f g)
      (fun _ _ _ _ _ ↦ le_max_left _ _) hbound hsub with
    ⟨v, hv⟩ | ⟨x, _, hstep_eq, hy_cauchy, _, _⟩
  · exact ⟨f v, hv.isPointOfCoincidence_left, fun w hw ↦ huniq hw hv.isPointOfCoincidence_left⟩
  · obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete hy_cauchy
    let u : ℕ → X := fun n ↦ g (x (n + 1))
    have hu_step : ∀ n, f (u n) = g (u (n + 1)) := fun n ↦ by
      dsimp only [u]
      rw [hcomm.eq, hstep_eq (n + 1)]
    by_cases hhit : ∃ k, Function.IsCoincidencePt f g (u k)
    · obtain ⟨k, hk⟩ := hhit
      exact ⟨f (u k), hk.isPointOfCoincidence_left,
        fun w hw ↦ huniq hw hk.isPointOfCoincidence_left⟩
    · push Not at hhit
      have hne_g : ∀ n, g (u n) ≠ g (u (n + 1)) := fun n heq ↦
        hhit n (by rw [Function.isCoincidencePt_iff, hu_step n, heq])
      have hdec_u : ∀ n, dist (g (u (n + 1))) (f (u (n + 1))) < dist (g (u n)) (f (u n)) :=
        fun n ↦ by
          have hlt := suzuki_step_dist_lt hζ (fun _ _ ↦ le_rfl) (fun _ _ _ _ _ ↦ le_max_left _ _)
            hbound (hu_step n) (hu_step (n + 1)) (hne_g n) (hne_g (n + 1))
          simpa only [hu_step] using hlt
      have hgu : Tendsto (fun n ↦ g (u n)) atTop (𝓝 (g z)) :=
        (hg.continuousAt.tendsto).comp (hz.congr fun n ↦ hstep_eq n)
      have hfu : Tendsto (fun n ↦ f (u n)) atTop (𝓝 (g z)) :=
        ((hg.continuousAt.tendsto).comp ((tendsto_add_atTop_iff_nat 1).mpr hz)).congr
          fun n ↦ (hcomm.eq (x (n + 1))).symm
      have hfzg : f z = g z :=
        coincidence_of_suzuki_seq hζ hbound hgu hfu hu_step hdec_u
      have hcoinc : Function.IsCoincidencePt f g z := hfzg
      exact ⟨g z, hcoinc.isPointOfCoincidence_right,
        fun w hw ↦ huniq hw hcoinc.isPointOfCoincidence_right⟩

/-- **Theorem 3.5 (`TheoremB`, Theorem 3.1 variant)**: adding weak compatibility of $f$ and $g$
to Theorem 3.1 yields a unique common fixed point of $f$ and $g$. -/
theorem existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_isComplete
    {X : Type*} [MetricSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (hcontr : IsSuzukiGeneralizedZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f))
    (hw : Function.AreWeaklyCompatible f g) :
    ∃! xStar : X, Function.IsFixedPt f xStar ∧ Function.IsFixedPt g xStar :=
  hw.existsUnique_common_fixedPt
    (existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_isComplete
      hcontr hsub hcomp)

/-- **Theorem 3.5 (`TheoremB`, Theorem 3.2 variant)**: adding weak compatibility of $f$ and $g$
to Theorem 3.2 yields a unique common fixed point of $f$ and $g$. -/
theorem existsUnique_common_fixedPt_of_isSuzukiGeneralizedZGContraction_of_continuous_commute
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ}
    {f g : X → X} (hcontr : IsSuzukiGeneralizedZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g) (hg : Continuous g) (hcomm : Function.Commute f g)
    (hw : Function.AreWeaklyCompatible f g) :
    ∃! xStar : X, Function.IsFixedPt f xStar ∧ Function.IsFixedPt g xStar :=
  hw.existsUnique_common_fixedPt
    (existsUnique_isPointOfCoincidence_of_isSuzukiGeneralizedZGContraction_of_continuous_commute
      hcontr hsub hg hcomm)

/-- **Theorem 3.5 (`TheoremB`, Theorem 3.3 variant)**: adding weak compatibility of $f$ and $g$
to Theorem 3.3 yields a unique common fixed point of $f$ and $g$. -/
theorem existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_isComplete
    {X : Type*} [MetricSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ} {f g : X → X}
    (hcontr : IsSuzukiZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g)
    (hcomp : IsComplete (Set.range g) ∨ IsComplete (Set.range f))
    (hw : Function.AreWeaklyCompatible f g) :
    ∃! xStar : X, Function.IsFixedPt f xStar ∧ Function.IsFixedPt g xStar :=
  hw.existsUnique_common_fixedPt
    (existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_isComplete hcontr hsub hcomp)

/-- **Theorem 3.5 (`TheoremB`, Theorem 3.4 variant)**: adding weak compatibility of $f$ and $g$
to Theorem 3.4 yields a unique common fixed point of $f$ and $g$. -/
theorem existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {G : ℝ → ℝ → ℝ} {cG : ℝ}
    {f g : X → X} (hcontr : IsSuzukiZGContraction G cG f g)
    (hsub : Set.range f ⊆ Set.range g) (hg : Continuous g) (hcomm : Function.Commute f g)
    (hw : Function.AreWeaklyCompatible f g) :
    ∃! xStar : X, Function.IsFixedPt f xStar ∧ Function.IsFixedPt g xStar :=
  hw.existsUnique_common_fixedPt
    (existsUnique_isPointOfCoincidence_of_isSuzukiZGContraction_of_continuous_commute
      hcontr hsub hg hcomm)

/-- **Corollary 3.6 (`corollaryA1A2B`, Kumam–Gopal–Budhia)**: every Suzuki type
$\mathcal{Z}$-contraction $f : X \to X$ with respect to $\zeta$ on a nonempty complete metric
space admits a unique fixed point $x^* \in X$. -/
theorem existsUnique_fixedPt_of_isSuzukiZContractionWith
    {X : Type*} [MetricSpace X] [CompleteSpace X] [Nonempty X] {ζ : ℝ → ℝ → ℝ} {f : X → X}
    (hf : IsSuzukiZContractionWith ζ f) :
    ∃! xStar : X, Function.IsFixedPt f xStar := by
  have huniq :=
    existsUnique_common_fixedPt_of_isSuzukiZGContraction_of_continuous_commute
      (G := fun s t ↦ s - t) (cG := 0) (f := f) (g := id) ⟨ζ, hf⟩
      (by simp) continuous_id (fun _ ↦ rfl)
      (Function.areWeaklyCompatible_id_right f)
  obtain ⟨xStar, ⟨hfx, _⟩, hle⟩ := huniq
  exact ⟨xStar, hfx, fun y hy ↦ hle y ⟨hy, rfl⟩⟩

/-- **Remark 4.1**: $\zeta(t, s) = \frac{s}{s + 1} - t$ is a $C_G$-simulation function for
$G(s, t) = s - t$ and $c_G = 0$. -/
theorem isCGSimulationFunction_div_one_add_sub :
    IsCGSimulationFunction (fun s t : ℝ ↦ s - t) 0 (fun t s : ℝ ↦ s / (s + 1) - t) :=
  isCGSimulationFunction_sub_zero_iff.mpr isSimulationFunction_div_one_add_sub

end MainResults

end Papers.arxiv_1708_05693
